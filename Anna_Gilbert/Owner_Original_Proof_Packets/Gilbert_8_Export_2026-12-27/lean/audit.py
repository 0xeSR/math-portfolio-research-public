"""Generate an import audit, then enforce an exact axiom allowlist for every named proof."""
import os, re, subprocess, sys
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
def declarations():
    out={}
    for p in sorted(Path('.').glob('*.lean')):
        if p.name=='Audit.lean': continue
        source=p.read_text()
        if re.search(r'\b(?:sorry|admit|native_decide|proof_wanted|sorryAx)\b|^(?:opaque|axiom|unsafe)\s',source,re.M):
            raise SystemExit('Review placeholder or trusted declaration in '+p.name)
        scopes=re.findall(r'^namespace (\S+)',source,re.M)
        if len(scopes)!=1: raise SystemExit('Check namespace in '+p.name)
        for item in re.findall(r'^(?:theorem|lemma)\s+(\S+)',source,re.M):
            decl=scopes[0]+'.'+item
            if decl in out: raise SystemExit('Duplicate '+decl)
            out[decl]=p.stem
    return out

# One or more representative theorem signatures for each original question.
CLAIMS = [
    ['PlaneEuler.reduction','PlaneMatrix.transfer', 'PlaneBasis.planar_reduction', 'PlaneSparse.certificate', 'PlaneBasis.basis','SixLayout.subcubic','SixReduction.reduction','SixPotential.on_graph','SixLower.local_charge','SixLower.strip_charge','LightPaths.trivial_repair','LightPaths.light_test','StripAssembly.assembly','Bivalued.reduction_value', 'Bivalued.reduction_value_strip', 'ConnectorCount.single_strip'],
    ['TraceGap.pair','JointLemma.switches','JointWord.centers', 'JointExtremum.lemma_two', 'JointThreshold.threshold', 'JointStrict.demand', 'JointStrict.dist','RailReduction.reduction', 'RailGraph.bridge', 'RailLower.necessity', 'RailUpper.sufficiency', 'RailWidth.tree', 'RailWidth.chain', 'ProfileSemantics.upper','ProfileSemantics.lower','ProfileSemantics.slide','PrefixPruning.prefixes','RailCycles.partition_iff', 'DisjointTraces.corrected', 'OffsetCount.profile_count'],
    ['Metered.complete','GreedyCost.measured_ok','ListWork.extra','RepairOutput.correct', 'ExecutableBounds.solve', 'GreedyWidth.compiled', 'IntegerDP.implements', 'TableBounds.bounds', 'RecoveryWork.overhead', 'RecoverySize.all', 'WidthProgram.evaluator','WidthProgram.compile_plan','BagDecision.root_test','MergeIntervals.rows','IntervalWork.polynomial','GraphDecision.graph_decision'],
    ['BitResults.clique','CliqueDriver.transfer', 'CliqueDriver.solves', 'SlotDecode.builds','CliqueMatrix.cell_iff', 'CliqueOutput.transfer', 'OrdinaryClique.reduce','CliqueTransfer.query','CliqueTransfer.fpt','PositiveReduction.positive_reduction', 'ReductionSize.vertex_count'],
    ['BitResults.cut','DemandThreshold.quantitative', 'DemandDriver.transfer', 'DemandCost.computed', 'DemandCost.price','DemandMatrix.entry', 'DemandMatrix.matrix_size', 'DemandProjection.reduction','DemandProjection.projection','MulticutTransfer.transfer','Applications.cut_iff_hit', 'GreedyFamily.greedy', 'GreedyFamily.unbounded'],
    ['ERComplete.sparse','ERPaths.average','ERPaths.exists_system', 'ERLarge.linear', 'ERGrowth.whp', 'ERExpansion.failure', 'ERMeet.meeting', 'ERComplete.far_pairs', 'ERComplete.diam', 'ERWitness.comparison','ERFinal.from_counts','ERGeometry.large','ERGeometry.far_bound','ERCounts.effects','ERLaw.probability', 'ERLaw.giant_max', 'ERTransfer.reduction', 'GiantLimit.limit','GiantLimit.transfer','SphereDecay.estimate','TriangleMeans.lower', 'TriangleMeans.upper', 'Applications.slim_limit'],
    ['FiniteLadder.finite_obstruction', 'ScaledLadder.bounded_slim_linear_error'],
    ['FiniteLadder.uniform_expanders'],
]

def generate():
    decls=declarations()
    data=''.join('import '+name+'\n' for name in sorted(set(decls.values())))
    data+='\n-- All explicit theorem and lemma declarations in the accompanying files.\n'
    data+=''.join('#print axioms '+d+'\n' for d in decls)
    for q,group in enumerate(CLAIMS,1):
        data+=f'\n-- Q{q} selected theorem statements\n'
        for name in group:
            if 'Gilbert.'+name not in decls: raise SystemExit('Missing '+name)
            data+='#check Gilbert.'+name+'\n'
    return data

def check():
    if Path('Audit.lean').read_text()!=generate():
        raise SystemExit('Stale Audit.lean. Regenerate it and rebuild.')
    out=Path('logs/Audit.txt').read_text()
    if 'sorryAx' in out or 'error:' in out: raise SystemExit('Audit failed')
    rows={}
    for d,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out):
        rows[d]=set(s.strip() for s in ax.split(',') if s.strip())
    for d in re.findall(r"'([^']+)' does not depend on any axioms",out):
        rows[d]=set()
    decls=declarations()
    if rows.keys()!=decls.keys(): raise SystemExit('Audit labels differ: '+str(rows.keys()^decls.keys()))
    allowed={'propext','Classical.choice','Quot.sound'}
    for d,ax in rows.items():
        if not ax<=allowed: raise SystemExit('Unexpected axioms for '+d+': '+str(ax-allowed))
    summary='\n'.join(f'{m}.lean  {sum(t==m for t in decls.values())} proofs' for m in sorted(set(decls.values())))
    summary+='\nPASS '+str(len(rows))+' explicitly named proofs in '+str(len(set(decls.values())))+' modules.\n'
    summary+='Axioms used: '+', '.join(sorted(set().union(*rows.values())))+'\n'
    lines=out.splitlines()
    index=next(i for i,t in enumerate(lines) if t.startswith('Gilbert.'+CLAIMS[0][0]))
    statements='\n'.join(lines[index:])+'\n'
    names=re.findall(r'^Gilbert\.([A-Za-z0-9_]+\.[A-Za-z0-9_]+)',statements,re.M)
    if names != sum(CLAIMS,[]): raise SystemExit('Unexpected #check output '+repr(names))
    for q,group in enumerate(CLAIMS,1):
        statements=statements.replace('Gilbert.'+group[0],f'\nQ{q}\nGilbert.'+group[0],1)
    Path('logs/statements.txt').write_text(statements.lstrip())
    Path('logs/summary.txt').write_text(summary)
    print(summary)
if __name__=='__main__':
    if sys.argv[1:]==['--generate']: Path('Audit.lean').write_text(generate())
    else: check()
