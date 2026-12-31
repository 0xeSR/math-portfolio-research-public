"""Diagnostics only; theorem proofs are symbolic in adjacent notes."""
import math
import mpmath as mp
import numpy as np
mp.mp.dps=55
print("Matched central positive branch: normalized Stirling error vs predicted asymptotic.")
ell=8;a=mp.mpf("0.25")
for n in [1000,2000,4000,10000]:
    lam=mp.mpf(n)**(-a); A=mp.exp(-lam)
    cutoff=int(45/lam)+1
    # exact selected-ray mass ratio P(X_{nj}=nj)/Gaussian
    err=mp.mpf(0)
    for j in range(1,cutoff+1):
        N=mp.mpf(n*j)
        ratio=mp.exp(mp.loggamma(2*N+1)-2*mp.loggamma(N+1)-2*N*mp.log(2)+mp.log(mp.pi*N)/2)
        err += mp.sqrt(mp.pi) * A**j * mp.mpf(j)**(ell-mp.mpf("1.5"))*(1-ratio)
    expected=mp.sqrt(mp.pi)*mp.gamma(ell-mp.mpf("1.5"))*lam**(-(ell-mp.mpf("1.5")))/(8*n)
    print(n, "error",float(err),"predicted",float(expected),"ratio",float(err/expected))
print("Uniform cubic replacement diagnostic (exact product excluding same O(1) exceptional nodes)")
for n in [1000,4000,16000,64000]:
  q=max(1,int(n**.22));m=n
  for b,L,sig,tau in [(0.63,.2,0,0),(.43,0.,1,0),(.5,.8,0,1)]:
    ep=2*math.pi**2*n*b/(m*m*(1-b)**2)
    g=math.sqrt(ep);h=q**1.5*g;beta=n*b/(m*(1-b))
    k=np.arange(-m//2,m-m//2,dtype=float)+sig/2;t=g*k
    theta=2*np.pi*k/m
    G=-n*(np.log(1-b*np.exp(1j*theta))-math.log(1-b))
    # exact G's phase can be large; only compare outside exceptional region
    z0=(-1)**tau*np.exp(L-t*t+2j*np.pi*beta*k)
    z=(-1)**tau*np.exp(L+G)
    mask=np.abs(np.abs(t)-math.sqrt(L))>10*g
    kap=-math.sqrt(2)/3*(1+b)/math.sqrt(b)
    exact=np.log(np.abs(1-z[mask]))
    approx=np.log(np.abs(1-z0[mask]))+np.real(-z0[mask]*(1j*kap*t[mask]**3/math.sqrt(n))/(1-z0[mask]))
    print(n,b,L,sig,tau,"h",h,"scaled-error",float(h*np.sum(exact-approx)),"sum-abs-error",float(np.sum(np.abs(exact-approx))))
