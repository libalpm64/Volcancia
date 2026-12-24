"""Run from the repository root. Only the publish step has a GitHub token."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
import zipfile

HERE = Path(__file__).resolve().parent
OUT = Path("target/dist")
FORMAT = re.compile(r"v?(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)")
VERSION_FILES = ["Cargo.toml", "Cargo.lock", "README.md"]


def run(*args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, encoding="utf-8").strip()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def numbers(version):
    match = FORMAT.fullmatch(version)
    require(match, "Enter a stable version such as 0.2.0 or v0.2.0")
    return tuple(map(int, match.groups()))


def workspace_version():
    return tomllib.loads(Path("Cargo.toml").read_text("utf-8"))["workspace"]["package"]["version"]


def prepare(version):
    old = workspace_version()
    requested = numbers(version)
    require(requested > numbers(old), f"Choose a version newer than {old}")
    for tag in run("git", "tag", "--list", "v*").splitlines():
        if FORMAT.fullmatch(tag):
            require(requested > numbers(tag), f"Choose a version newer than {tag}")
    require(not run("git", "status", "--porcelain", "--", *VERSION_FILES),
            "Release metadata already has local edits")
    # Leave all external dependency versions and checksums intact.
    replacements = {
        "Cargo.toml": (r'(\[workspace\.package\]\s+version = ")', '"'),
        "Cargo.lock": (r'(name = "volcanica(?:-[a-z0-9-]+)?"\s+version = ")', '"'),
        "README.md": (r'(/releases/tag/v)', r'\)'),
    }
    for name, (prefix, suffix) in replacements.items():
        path = Path(name)
        updated, count = re.subn(prefix + re.escape(old) + "(?=" + suffix + ")",
                                 r"\g<1>" + version, path.read_text("utf-8"))
        require(count > 0, f"Missing version {old} in {name}")
        path.write_text(updated, encoding="utf-8", newline="\n")
    print(f"Prepared {old} -> {version}")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def notices():
    text = (HERE / "THIRD-PARTY-NOTICES.txt").read_text("utf-8")
    tree = run("cargo", "tree", "--locked", "--prefix", "none", "--edges", "normal,build")
    for name, version in re.findall(r"^([\w-]+) v(\S+)", tree, re.MULTILINE):
        if name != "volcanica" and not name.startswith("volcanica-"):
            label = f"{name} {version}"
            require(label in text, f"Update third-party notices for {label}")
    return text


def package(version, archive, repo):
    exe = Path("target/release/volcanica.exe")
    require(run(exe, "--version") == f"volcanica {version}", "Unexpected CLI version")
    rust = Path(run("rustc", "--print", "sysroot")) / "share/doc/rust/COPYRIGHT.html"
    folder = archive.stem
    guide = f"https://github.com/{repo}/blob/v{version}/docs"
    readme = f"""Volcanica {version} for Windows x64

Extract the ZIP, open PowerShell in this directory and try these examples.

    .\\volcanica.exe --version
    .\\volcanica.exe eval .\\examples\\queries\\word_sum.vc --set a=3 --set b=4
    .\\volcanica.exe verify .\\examples\\programs\\dynamic_copy.vc --args 8193
    .\\volcanica.exe --help

The sum should be 7. The copy should return 8193.
This research preview checks supported code offline. Bounded replay only
covers the inputs tested. See the guides for details and limitations.

{guide}/language.md
{guide}/verified-scripts.md
"""
    with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED) as z:
        z.write(exe, f"{folder}/volcanica.exe")
        z.write("LICENSE", f"{folder}/LICENSE")
        z.write(rust, f"{folder}/Rust-library-notices.html")
        z.writestr(f"{folder}/THIRD-PARTY-NOTICES.txt", notices())
        z.writestr(f"{folder}/README.txt", readme)
        for area in ("queries", "passes", "programs"):
            for path in sorted(Path("examples", area).glob("*.vc")):
                z.write(path, f"{folder}/{path.as_posix()}")

    # Use a new directory so missing examples cannot resolve against the checkout.
    with tempfile.TemporaryDirectory() as temp:
        with zipfile.ZipFile(archive) as z:
            z.extractall(temp)
        root = Path(temp) / folder
        cli = root / "volcanica.exe"
        require(run(cli, "--version", cwd=root) == f"volcanica {version}", "ZIP version mismatch")
        total = run(cli, "eval", "examples/queries/word_sum.vc", "--set", "a=3", "--set", "b=4", cwd=root)
        require("reduced: u32 = 7" in total, "Word sum failed")
        report = json.loads(run(cli, "verify", "examples/programs/dynamic_copy.vc",
                                "--args", "8193", "--json", cwd=root))
        require(report["status"] == "passed" and report["execution"]["result"] == 8193,
                "Dynamic copy failed")
    checksum = f"{digest(archive)}  {archive.name}\n"
    (archive.parent / "SHA256SUMS.txt").write_bytes(checksum.encode())
    print(checksum)


def publish(version, archive, repo):
    tag = f"v{version}"
    sums = archive.parent / "SHA256SUMS.txt"
    require(sums.read_text().strip() == f"{digest(archive)}  {archive.name}", "ZIP changed after testing")
    require(run("git", "rev-parse", "HEAD") == os.environ["GITHUB_SHA"], "Checkout changed")
    require(set(run("git", "diff", "--name-only", "HEAD").splitlines()) == set(VERSION_FILES),
            "Unexpected changes to tracked files")
    tags = run("git", "tag", "--merged", "HEAD", "--list", "v*").splitlines()
    previous = max((t for t in tags if FORMAT.fullmatch(t)), key=numbers, default=None)
    history = f"{previous}..HEAD" if previous else "HEAD"
    link = f"compare/{previous}...{tag}" if previous else f"commits/{tag}/"
    summary = HERE / f"{tag}.md"
    changes = (summary.read_text("utf-8").strip() if summary.exists() else
               run("git", "log", "-50", "--no-merges", "--format=- %s (%h)", history))
    notes = archive.parent / "notes.md"
    notes.write_text(changes + f"\n\n[Full changelog](https://github.com/{repo}/{link})\n",
                     encoding="utf-8")
    run("git", "config", "user.name", "github-actions[bot]")
    run("git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    run("git", "commit", "-m", f"Release Volcanica {tag}", "--", *VERSION_FILES)
    run("git", "tag", tag)
    run("gh", "auth", "setup-git")
    # A competing main update or tag must fail the entire push.
    run("git", "push", "--atomic", "origin", "HEAD:refs/heads/main", f"refs/tags/{tag}")
    url = run("gh", "release", "create", tag, archive, sums, "--repo", repo, "--verify-tag",
              "--latest", "--title", f"Volcanica {tag}", "--notes-file", notes)
    print(url)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary_file:
        print(f"[Download Volcanica {tag}]({url})", file=summary_file)


if __name__ == "__main__":
    step = sys.argv[1]
    raw = os.environ["RELEASE_VERSION"]
    numbers(raw)
    version = raw.removeprefix("v")
    if step == "prepare":
        prepare(version)
    else:
        require(version == workspace_version(), "Version mismatch")
        repo = os.environ["GITHUB_REPOSITORY"]
        archive = OUT / f"v{version}" / f"volcanica-v{version}-windows-x86_64.zip"
        archive.parent.mkdir(parents=True, exist_ok=True)
        {"package": package, "publish": publish}[step](version, archive, repo)
