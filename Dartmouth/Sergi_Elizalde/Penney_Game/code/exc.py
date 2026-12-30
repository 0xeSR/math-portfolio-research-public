import subprocess
from math import comb, factorial
from spec import N, rot, near
dig=lambda x: str(x) if x<10 else chr(ord('a')+x-10)
S=lambda A:''.join(dig(x) for x in A)
def fam_a(k): return tuple(range(2,k+1))+(1,)
def fam_b(k):
    m=(k+1)//2; w=[]
    for i in range(1,m): w+=[i,m+i]
    return tuple(w+[m])
def claim_a(k): return (k,)+tuple(range(1,k))
def claim_b(k):
    R=rot(fam_b(k)); m=(k+1)//2; return tuple(m+1 if a==m else m if a==m+1 else a for a in R)
def exact(A,claim):
    k=len(A); r=[1.0]
    for j in range(1,k): r.append(r[-1]/(k+j))
    q=2*(k-1)/factorial(k); e=q/(1-q)
    out=subprocess.run(['./cl',str(k),str(k-1),S(A)],capture_output=True,text=True).stdout.split('\n'); I={}
    byname={S(B):B for B in near(A)}
    for l in out:
        if not l.strip(): continue
        t=l.split(); i=t.index('|'); a=[int(z) for z in t[4:i]]; b=[int(z) for z in t[i+3:]]; B=byname[t[0]]
        ka=1-sum(n*c for n,c in zip(a,r[1:])); kb=1-sum(n*c for n,c in zip(b,r[1:]))
        ea=e*(1+sum((N(A,A,j)+N(B,A,j))*r[j] for j in range(1,k))); eb=e*(1+sum((N(A,B,j)+N(B,B,j))*r[j] for j in range(1,k)))
        I[B]=((kb-eb)/(ka+ea),(kb+eb)/(ka-ea))
    aa=sum(N(A,A,j)*r[j] for j in range(1,k)); s=aa+sum(comb(2*j,j)*r[j] for j in range(2,k)); t=2*sum(comb(2*j,j)*r[j] for j in range(1,k))
    far=(1+e*(1+t))/(1-s-e*(1+s)) if 1-s-e*(1+s)>0 else float('inf')
    lo=I[claim][0]; o=max((v[1],b) for b,v in I.items() if b!=claim)
    print(k,'A',S(A),'reply',S(claim),'odds in [%.6f,%.6f]'%I[claim],'| rotation <= %.6f'%I[rot(A)][1],'| best other near %s <= %.6f'%(S(o[1]),o[0]),'| far <= %.6f'%far,'PROVED' if lo>max(o[0],far) else 'UNDECIDED',flush=True)
def analytic(k):
    """margins (must be >0) of the hand inequalities, k>=9"""
    x=1/(k+1); r=[1.0]
    for j in range(1,k+40): r.append(r[-1]/(k+j))
    q=2*(k-1)/factorial(k); e=q/(1-q); T=lambda f,a:sum(f(j)*r[j] for j in range(a,k+39))
    d=2*sum(comb(2*j,j)*r[j] for j in range(k-2,k))+e*(1+2*sum(comb(2*j,j)*r[j] for j in range(1,k)))
    C=lambda j:comb(2*j,j); M=lambda p,q_,s,t:p*q_-s*t   # lower(K_D)*lower(K_A^B) - upper(K_B)*upper(K_A^D)
    a_D=1-x-4*r[2]-9*r[3]+d; out=[]
    out.append(M(1-d,1-x-3*r[2]-4*r[3]-T(lambda j:j+1,4)-d,1+d,a_D)/r[2])
    out.append(M(1-d,1-2*x-d,1-x+d,a_D)/r[2]); out.append(M(1-d,1-T(C,2)-d,1+d,a_D)/x)
    if k%2:
        b_D=1-x-2*r[2]-3*r[3]+d; g=lambda j:(comb(j,j//2) if j%2==0 else (j+1)//2*comb(j,j//2))
        out.append(M(1-d,1-x-2*r[2]-2*r[3]-T(g,4)-d,1+d,b_D)/r[3])
        h=lambda j:comb(j,j//2) if j%2==0 else comb(j+1,(j+1)//2)
        out.append(M(1-d,1-2*x-T(h,3)-d,1-x+d,b_D)/r[2])
        out.append(M(1-d,1-T(C,2)-T(lambda j:comb(j,j//2) if j%2==0 else 0,2)-d,1+d,b_D)/x)
    return out
if __name__=='__main__':
    for k in (6,7,8,9): exact(fam_a(k),claim_a(k))
    for k in (7,9): exact(fam_b(k),claim_b(k))
    for k in list(range(9,16))+[20,21,25,30,31,50,51,100,101,150,151]: print(k,' '.join('%.4f'%v for v in analytic(k)))
