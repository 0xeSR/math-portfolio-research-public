"""Exact data for all cases of Conjecture 5.7 in the normalisation: c = k + sigma0 (sigma0 = 1/2 for inverse left peaks, else 0),
x scaled so that D(c,x) = 1 - c x - sum_l E_l(c) x^l, and beta_l(eps) = eps^l E_l(1/eps) = sum over polynomials in eps with rational coefficients.
case = (type, m, a, stat); type: mono, dec, ch, tr (2134..m), tl (12..(m-2)m(m-1)); stat: ides, ipk, ilpk"""
from fractions import Fraction as Fr
from functools import lru_cache
def padd(p,q,f=1):
    n=max(len(p),len(q)); return [(p[i] if i<len(p) else 0)+f*(q[i] if i<len(q) else 0) for i in range(n)]
@lru_cache(None)
def bino(l,d):         # eps^l * binom(1/eps + l-1-d, l)
    p=[Fr(1)]
    for i in range(l):
        s=l-1-d-i; q=[Fr(0)]*(len(p)+1)
        for j,v in enumerate(p): q[j]+=v; q[j+1]+=v*s
        p=[v/(i+1) for v in q]
    while len(p)>1 and p[-1]==0: p.pop()
    return p
@lru_cache(None)
def gam(s2,l):         # scaled g_{s,l}, s = s2/2 ; (l+1) g_{l+1} = g_l + (l-1-2s) eps^2/4 g_{l-1}
    if l<=1: return [Fr(1)]
    a=gam(s2,l-1); b=gam(s2,l-2); f=Fr(l-2-s2,4)
    return [v/l for v in padd(a,[Fr(0),Fr(0)]+[f*z for z in b])]
def block(st,l,d):
    return bino(l,d) if st=="ides" else gam(2*d,l) if st=="ipk" else gam(2*d-1,l)
def tr_clusters(ty,m,st,J):
    """list over j of (l, {d: number of clusters with statistic d}).  letters per k: ides '+', ipk/ilpk pairs (-,+) or (+,-)"""
    # sequences f on letters, stored as numerators over (1-t)^e
    def mul(num,e,al,be):      # multiply f(k) by al*k+be : (al t d/dt + be)
        q=[0]*(len(num)+1)
        for i,v in enumerate(num): q[i]+=v*(al*i+be); q[i+1]+=v*(al*(e-i)-be)
        return q
    def add(p,q): return padd(p,q)
    sh=lambda p:[0]+list(p)
    one=lambda p:[a-b for a,b in zip(list(p)+[0],[0]+list(p))]    # times (1-t)
    out=[]
    if st=="ides":
        num=[0,1]; e=1
        for j in range(1,J+1):
            if ty=="tr": num=mul(num,e,1,-1); e+=1+m-2
            else: raise ValueError
            out.append((num[:],e))
    else:
        # ipk: order (-,+) for tr ; (+,-) for tl.  ilpk: first letter 0(+), then (-,+): tr (tl is the same by symmetry)
        # f1 = first letter of the pair, f2 = second.  k>=1 ; for ilpk the extra letter 0 is the '+' of the pair k=0
        first=-1 if (ty=="tr" or st=="ilpk") else 1
        z=1 if st=="ilpk" else 0
        A=[0,1]; B=[1] if z else [0,1]; e=1             # sum_k f(k) t^k = A/(1-t)
        for j in range(1,J+1):
            # leaf factor: number of letters y<x or (y=x, sign -) :  index of x in the list, plus 1 if sign -
            # (-,+): '-' of pair k: 2(k-1)+z +1 ; '+' of pair k: 2(k-1)+1+z   -> both 2k-1+z ; (for z: letter 0 gives 0 = 2*0-1+1)
            # (+,-): '+' of pair k: 2(k-1) ; '-' : 2(k-1)+1+1=2k
            if first==-1: A=mul(A,e,2,-1+z); B=mul(B,e,2,-1+z)
            else: A=mul(A,e,2,-2); B=mul(B,e,2,0)
            e+=1
            for _ in range(m-2):
                # up step: new(x) = sum_{y<x} f(y) + [sign +] f(x) ; S(k)=sum over pairs <=k ; generating function tot/(1-t)^(e+1)
                T=add(A,B)
                if first==-1: nA=sh(T); nB=add(sh(T),one(T))            # '-': pairs <k ; '+': pairs<k + f(k-)+f(k+)
                else: nA=add(sh(T),one(A)); nB=add(sh(T),one(A))        # '+': pairs<k + f(k+) ; '-': pairs<k + f(k+)
                A,B=nA,nB; e+=1
            out.append((add(A,B),e))
    res=[]
    for j,(num,e) in enumerate(out,1):
        l=(m-1)*j+1; assert e==l
        num=list(num); C={}
        if st=="ides":
            C={i-1:v for i,v in enumerate(num) if v}
        else:
            base=1 if st=="ipk" else 0           # sum = C_d 1/2 (4t)^(d+1)(1+t)^(l-1-2d)  or C_d (4t)^d (1+t)^(l-2d)
            from math import comb
            d=0; r=num+[0]*(l+2-len(num))
            while any(r):
                p=d+base; ex=l-base-2*d; f=4**p//(2 if base else 1)
                v=r[p]
                if v:
                    assert ex>=0 and v%f==0,(ty,st,m,j,d,v,f); v//=f; C[d]=v
                    for i in range(ex+1): r[p+i]-=v*f*comb(ex,i)
                d+=1
        res.append((l,C))
    return res
def betas(case,L):
    """dict l -> polynomial in eps (list of Fractions), 2<=l<=L ; D = 1 - y - sum beta_l y^l ;  and dict l -> list of (weight, d) of the blocks"""
    ty,m,a,st=case; out={}; bl={}
    if ty in("mono","dec"):
        for l in range(2,L+1):
            if l%m>1: continue
            sg=-1 if l%m==0 else 1
            if st=="ides": p=bino(l,0) if ty=="mono" else bino(l,l-1)
            elif st=="ipk": p=gam(0,l)
            else: p=gam(-1 if ty=="mono" else 1,l)
            out[l]=[sg*v for v in p]
        return out
    if ty=="ch":
        ov=min(a,m-a); c={(1,m):1}
        while c:
            for (j,l),v in c.items():
                if l<=L: out[l]=padd(out.get(l,[]),block(st,l,j),(-1)**j*v)
            e={}
            for (j,l),v in c.items():
                for i in range(1,ov+1):
                    if l+m-i<=L: e[j+1,l+m-i]=e.get((j+1,l+m-i),0)+v
            c=e
        return out
    for j,(l,C) in enumerate(tr_clusters(ty,m,st,(L-1)//(m-1)),1):
        p=[]
        for d,v in C.items(): p=padd(p,block(st,l,d),(-1)**j*v)
        out[l]=p
    return out
if __name__=="__main__":
    # check against direct counting of clusters by words
    import sys; from math import prod
    sys.path.insert(0,sys.argv[1]); import sgn2
    def ev(p,e): return sum(v*e**i for i,v in enumerate(p))
    cases=[("mono",3,0),("mono",4,0),("dec",3,0),("dec",4,0),("ch",5,2),("ch",6,3),("ch",7,2),("tr",3,0),("tr",4,0),("tr",5,0),("tl",4,0),("tl",5,0),("tl",3,0)]
    N=0
    for c in cases:
        for st in("ides","ipk","ilpk"):
            if c[0]=="tl" and st=="ides": continue
            L=26 if c[0]!="ch" else 22
            if c[0]=="tl" and st=="ilpk": b=betas(("tr",)+c[1:]+(st,),L)
            else: b=betas(c+(st,),L)
            for k in range(1,9):
                h=1 if st=="ides" else 2; cc=Fr(k) if st!="ilpk" else Fr(2*k+1,2)
                d=sgn2.D((c[0],c[1])+((c[2],) if c[0]=="ch" else ()),"ides+" if st=="ides" else st,k,L)
                for l in range(2,L+1):
                    want=Fr(-d[l],h**l); got=ev(b[l],1/cc)*cc**l if l in b else 0
                    assert want==got,(c,st,k,l,want,got); N+=1
            if c[0]=="tr":
                C=tr_clusters("tr",c[1],st,6)
                for j,(l,D) in enumerate(C,1): assert sum(D.values())==prod(i*(c[1]-1)+1 for i in range(1,j))
    print("all",N,"values agree; cluster numbers prod(i(m-1)+1) agree")
