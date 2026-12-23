use super::{BTreeSet, Control, Exit, Function, Recurrence, Value};
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum LoopKind {
    Natural,
    MultiEntry,
}

#[derive(Debug, Serialize)]
pub struct Loop {
    pub kind: LoopKind,
    pub header: Option<u32>,
    pub parent: Option<usize>,
    pub blocks: BTreeSet<u32>,
    pub entries: BTreeSet<u32>,
    pub incoming: Vec<usize>,
    pub back_edges: Vec<usize>,
    pub exits: Vec<usize>,
    /// Instruction RVAs that can stop the analysis inside this region.
    pub stops: Vec<u32>,
    /// SSA IDs of ordered loads, stores and fences. Order is per block.
    pub effects: Vec<Value>,
    pub state: Vec<Recurrence>,
    pub memory_state: Vec<super::MemoryRecurrence>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub counted_exit: Option<super::CountedExit>,
    pub predicates: BTreeMap<u32, super::Update>,
    pub state_limited: bool,
}

impl Control {
    // Iterative Kosaraju on an induced graph. Recursing into each region
    // with its entries removed reveals nested loops without DFS recursion.
    pub(super) fn components(
        &self,
        nodes: &BTreeSet<u32>,
        include_singletons: bool,
    ) -> Vec<BTreeSet<u32>> {
        let mut seen = BTreeSet::new();
        let mut order = Vec::new();
        for &root in nodes {
            if seen.contains(&root) {
                continue;
            }
            let mut todo = vec![(root, false)];
            while let Some((at, done)) = todo.pop() {
                if done {
                    order.push(at);
                } else if seen.insert(at) {
                    todo.push((at, true));
                    for &id in &self.outgoing[&at] {
                        let to = self.edges[id].to;
                        if nodes.contains(&to) {
                            todo.push((to, false));
                        }
                    }
                }
            }
        }
        let mut regions = vec![];
        while let Some(root) = order.pop() {
            if !seen.contains(&root) {
                continue;
            }
            let mut component = BTreeSet::new();
            let mut todo = vec![root];
            while let Some(at) = todo.pop() {
                if seen.remove(&at) {
                    component.insert(at);
                    todo.extend(self.incoming[&at].iter().map(|&i| self.edges[i].from));
                }
            }
            if include_singletons
                || component.len() > 1
                || self.outgoing[&root]
                    .iter()
                    .any(|&i| self.edges[i].to == root)
            {
                regions.push(component);
            }
        }
        regions
    }

    pub(super) fn regions(&mut self, f: &Function, memory: &super::MemorySsa) {
        let mut todo = vec![(None, f.blocks.keys().copied().collect(), 0usize)];
        let mut work = 4_000_000usize;
        while let Some((parent, nodes, depth)) = todo.pop() {
            for blocks in self.components(&nodes, false) {
                let mut entries = BTreeSet::new();
                let mut incoming = vec![];
                let mut exits = vec![];
                let mut stops = vec![];
                let mut effects = vec![];
                if blocks.contains(&self.entry) {
                    entries.insert(self.entry);
                }
                for &at in &blocks {
                    let b = &f.blocks[&at];
                    for &id in &self.incoming[&at] {
                        if !blocks.contains(&self.edges[id].from) {
                            entries.insert(at);
                            incoming.push(id);
                        }
                    }
                    exits.extend(
                        self.outgoing[&at]
                            .iter()
                            .copied()
                            .filter(|&id| !blocks.contains(&self.edges[id].to)),
                    );
                    if matches!(
                        b.exit,
                        Exit::Finding { .. } | Exit::UnknownTarget { .. } | Exit::Return { .. }
                    ) {
                        stops.push(b.exit_rva);
                    }
                    effects.extend(
                        b.definitions
                            .iter()
                            .filter(|d| d.op.is_memory_effect())
                            .map(|d| d.value),
                    );
                }
                let header = (entries.len() == 1).then(|| *entries.first().unwrap());
                let mut back_edges = vec![];
                if let Some(header) = header {
                    for &id in &self.incoming[&header] {
                        if blocks.contains(&self.edges[id].from) {
                            self.edges[id].back_edge = true;
                            back_edges.push(id);
                        }
                    }
                }
                let inner: BTreeSet<_> = blocks.difference(&entries).copied().collect();
                let mut region = Loop {
                    kind: if header.is_some() {
                        LoopKind::Natural
                    } else {
                        LoopKind::MultiEntry
                    },
                    header,
                    parent,
                    blocks,
                    entries,
                    incoming,
                    back_edges,
                    exits,
                    stops,
                    effects,
                    state: vec![],
                    memory_state: vec![],
                    counted_exit: None,
                    predicates: BTreeMap::new(),
                    state_limited: false,
                };
                if header.is_some()
                    && super::recurrence::solve(f, self, memory, &mut region, &mut work).is_none()
                {
                    region.state_limited = true;
                }
                if !inner.is_empty() {
                    if depth < 31 && !region.entries.is_empty() {
                        todo.push((Some(self.loops.len()), inner, depth + 1));
                    } else {
                        self.nesting_limited = true;
                    }
                }
                self.loops.push(region);
            }
        }
    }
}
