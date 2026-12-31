"""Numerical diagnostic only: exact source finite-product vs signed alias lattice."""
import numpy as np
import math
B=-1.0
for q in [11,21,41,81]:
    p=q+1; m=q**3; n=m+q*q; b=.5
    h=2*np.pi*q**1.5*np.sqrt(n)/m
    s=q-1; r=q
    xi=s/q
    kk=np.arange(-m//2+1,m//2+1,dtype=float)
    z0=np.exp(B/q - n*np.log((1-b*np.exp(2j*np.pi*kk/m))/(1-b)))
    for sigma,tau in [(0,0),(0,1)]:
        z=(-1)**tau*z0
        S=[h*np.log(np.abs(1-z)).sum(),-h/q*np.real(z/(1-z)).sum(),-h/q**2*np.real(z/(1-z)**2).sum()]
        eta=(-1)**(sigma*p+tau*q); zeta=(-1)**(sigma*r+tau*s)
        F=[0.,0.,0.]
        for a in range(-120,121):
            k0=math.floor(-a*xi)+1
            for k in range(k0,k0+70):
                t=k+a*xi
                if t<=0:continue
                w=-math.sqrt(math.pi)*(eta**k)*(zeta**a)*t**(-1.5)*math.exp(B*t-(math.pi*a/h)**2/t)
                for l in range(3): F[l]+=w*t**l
        print(q,tau,'actual minus lattice',*[float(f'{x-y:.4g}') for x,y in zip(S,F)])
