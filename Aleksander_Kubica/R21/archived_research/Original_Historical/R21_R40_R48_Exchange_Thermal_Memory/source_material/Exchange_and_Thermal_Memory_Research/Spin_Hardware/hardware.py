"""Exact pulse identity over Q(sqrt(2),sqrt(3),i), plus an explicit BCH check.
Only Python integers and standard library. Wire order A3 A2 A1 B1 B2 B3.
The control sequence is Fong & Wandzura, arXiv:1102.2909, Fig. 1.
"""
from math import comb
from fractions import Fraction as F
import csv,sys
from pathlib import Path

# Bit mask basis 1, r2, r3, r6, i, i*r2, i*r3, i*r6
def mon(j,c=1):return tuple(c if k==j else 0 for k in range(8))
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(c,x):return tuple(c*a for a in x)
def mul(x,y):
    z=[0]*8
    for a,r in enumerate(x):
        if not r:continue
        for b,s in enumerate(y):
            if s:
                h=a&b
                z[a^b]+=r*s*(2 if h&1 else 1)*(3 if h&2 else 1)*(-1 if h&4 else 1)
    return tuple(z)
Z=mon(0,0)
phases={'1':(mon(0,-1),1), 'h':(mon(4),1), '-h':(mon(4,-1),1),
        'p':(plus(mon(2,-1),mon(7)),3), '-p':(plus(mon(2,-1),mon(7,-1)),3),
        'q':(plus(mon(1,2),mon(4)),3),'1-q':(plus(mon(1,-2),mon(4)),3)}
layers=[[(3,'p')],[(2,'h'),(4,'q')],[(3,'1')],[(2,'-h'),(4,'-h')],
        [(1,'1'),(3,'-h')],[(2,'-h'),(4,'1')],[(1,'-h'),(3,'h')],
        [(2,'-h'),(4,'1')],[(1,'1'),(3,'-h')],[(2,'-h'),(4,'-h')],
        [(3,'1')],[(2,'h'),(4,'1-q')],[(3,'-p')]]
def enc(l,g):
    # each column multiplied by sqrt(6)
    return [{2:mon(2),4:mon(2,-1)},{3:mon(2),5:mon(2,-1)},
            {1:mon(0,2),2:mon(0,-1),4:mon(0,-1)},
            {3:mon(0),5:mon(0),6:mon(0,-2)}][2*l+g]
def both(a,b,g,h):
    v=[Z]*64
    for i,x in enc(a,g).items():
        for j,y in enc(b,h).items():
            u=int(f'{i:03b}'[::-1],2)
            v[8*u+j]=scale((-1)**(a+b),mul(x,y))
    return v
def run(v):
    den=1
    for layer in layers:
        for edge,kind in layer:
            c,d=phases[kind]
            l=plus(mon(0,d),c);r=plus(mon(0,d),scale(-1,c))
            t=4-edge
            def perm(x):return x^(3<<t) if ((x>>t)^(x>>(t+1)))&1 else x
            v=[plus(mul(l,v[i]),mul(r,v[perm(i)])) for i in range(64)]
            den*=2*d
    return v,den
def require(x,msg):
    if not x: raise ArithmeticError(msg)

def pulse_test():
    # Our logical 1 has the opposite sign to the two displayed CG columns.
    for a in range(2):
        for b in range(2):
            for g in range(2):
                for h in range(2):
                    v,D=run(both(a,b,g,h))
                    w=both(a,b^a,g,h)
                    require(v==[scale(D,x) for x in w], 'pulse identity')
    print('Exact six-spin CNOT, 16 columns x 64 amplitudes, no logical or gauge phase')
    print('22 exchanges in 13 slots, with all negative powers taken modulo 2')

def gf_mul(x,y):
    # Polynomial basis mod X^7 + X + 1
    r=0
    while y:
        if y&1:r^=x
        x<<=1
        if x&128:x^=131
        y>>=1
    return r

def rank(rows):
    piv={}
    for v in rows:
        while v:
            h=v.bit_length()
            if h not in piv:
                piv[h]=v
                break
            v^=piv[h]
    return len(piv)

def bch():
    ex=[1]
    for _ in range(127):ex.append(gf_mul(ex[-1],2))
    require(ex[-1]==1 and len(set(ex[:-1]))==127,'primitive')
    rows=[sum(((ex[(i*j)%127]>>k)&1)<<j for j in range(127))
          for i in range(1,15) for k in range(7)]
    require(rank(rows)==49,'rank')
    require(all((x&y).bit_count()%2==0 for x in rows for y in rows),'orthogonality')
    sel=[]
    for r in rows:
        if rank(sel+[r])>len(sel):sel.append(r)
    print('GF(128) primitive element verified. CSS check rank',len(sel),'per side, k =',127-2*len(sel))
    print('8-location failure upper bound for action 1/50 =',float(F(comb(127,8),50**16)))
    require(comb(127,8)*10**16<9*50**16,'tail')
    return sel

def export():
    root=Path(__file__).resolve().parent
    labels=['A3','A2','A1','B1','B2','B3']
    powers={'h':'1/2','-h':'3/2','p':'p','-p':'2-p','q':'q','1-q':'1-q','1':'1'}
    with (root/'schedule.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['slot','wire_1','wire_2','exchange_area_over_pi'])
        for t,layer in enumerate(layers):
            for i,k in layer:w.writerow([t+1,labels[i],labels[i+1],powers[k]])
    with (root/'links.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['wire_1','wire_2','role','active'])
        for port in ['A','B']:
            for name in labels:
                w.writerow([port+'0',name,'interface','always' if name[0]==port else 'matching_window'])
        for i in range(5):w.writerow([labels[i],labels[i+1],'exchange','scheduled_or_local_control'])
    return root

if __name__=='__main__':
    pulse_test()
    rows=bch()
    if '--export' in sys.argv:
        root=export()
        (root/'bch_checks.txt').write_text(''.join(f'{r:0127b}'[::-1]+'\n' for r in rows))

