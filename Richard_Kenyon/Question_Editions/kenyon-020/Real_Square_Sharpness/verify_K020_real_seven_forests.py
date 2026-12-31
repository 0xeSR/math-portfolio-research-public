"""Independent subset-based network enumeration; no determinant arithmetic."""
from itertools import combinations, combinations_with_replacement
from collections import Counter

def comps(n, edges):
    parent=list(range(n))
    def root(a):
        while parent[a]!=a:
            a=parent[a]
        return a
    for u,v in edges:
        u,v=root(u),root(v)
        if u==v:return None # forest test, parallel edges distinct
        parent[u]=v
    return [root(i) for i in range(n)]

def tree_count(n,E):
    # Acyclic n-1 edge subsets on n labeled vertices are spanning trees.
    return sum(comps(n,F) is not None for F in combinations(E,n-1))

def separating_counts(n,E):
    # Acyclic n-2 edge subsets have exactly two components.
    F={pair:0 for pair in combinations(range(n),2)}
    for forest in combinations(E,n-2):
        roots=comps(n,forest)
        if roots is not None:
            for u,v in F:
                F[u,v]+=roots[u]!=roots[v]
    return F
stats=Counter();found=[]
for n in range(2,7):
    types=list(combinations(range(n),2))
    for m in range(n,7): # tree cases have integer resistance
        for E in combinations_with_replacement(types,m):
            T=tree_count(n,E)
            if T==0:continue
            stats['connected']+=1
            if T%8 and T%7:continue
            stats['candidate']+=1
            for uv,F in separating_counts(n,E).items():
                stats['terminal_pairs']+=1
                if 8*F==7*T or 7*F==8*T:found.append((n,m,E,uv,F,T))
assert not found,found
assert stats['connected']==14060 and stats['candidate']==539,stats
print('Independent subset count:',dict(stats),'forbidden ratios found:',len(found))
