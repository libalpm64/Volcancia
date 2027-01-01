//! Preserve every rejection from the range compiler for assertion diagnostics.
use volcanica::codegen::framed::{CompiledRange, FixedBody, RangeCompiler};
use volcanica::ir;

type Rejections = Vec<(&'static str, String)>;

pub fn traced(
    compiler: &RangeCompiler<'_, '_>,
    pc: u32,
) -> (anyhow::Result<CompiledRange>, Rejections) {
    let mut trace = Vec::new();
    let result = compiler.compile_traced(pc, |stage, e| trace.push((stage, format!("{e:#}"))));
    (result, trace)
}

#[track_caller]
pub fn fixed(compiler: &RangeCompiler<'_, '_>, pc: u32) -> Box<FixedBody<ir::Function>> {
    let (result, trace) = traced(compiler, pc);
    match result {
        Ok(CompiledRange::Fixed(body)) => body,
        Ok(_) => panic!("expected fixed SSA at {pc:#x}, rejected stages {trace:?}"),
        Err(e) => panic!("failed to compile {pc:#x}: {e:#}, rejected stages {trace:?}"),
    }
}
