"""Checks the eight curvatures, the full bit-lifted plan and the limiting matching probability."""
import math
import numpy as np
from itertools import product
a = np.array([[1,0],[0,1],[-1,0],[0,-1]])
b = a + np.roll(a,-1,axis=0)
J = np.array([[0,-1],[1,0]])
dx = (b-np.roll(b,1,axis=0)) @ J.T
dy = (np.roll(a,-1,axis=0)-a) @ J.T
derivs = dx @ dy.T
G = (a @ b.T == 1)
assert G.sum()==8
print('model coefficients',derivs[G])
assert np.all(derivs[G]==2)
assert (np.sum(((derivs*((-1)**np.add.outer(np.arange(4),np.arange(4))))[G])<0)==4)
for i in range(4):
    assert (b[i]-b[i-1])@dx[i]==0 and (a[(i+1)%4]-a[i])@dy[i]==0
speed=np.array([.1,10,10,10])
h = (dx*speed[:,None]) @ (dy*speed[:,None]).T / 2
odds = ((1+math.exp(-.01))*(1+math.exp(-100))/(1+math.exp(-1))**2)**.25
for t, expected in ((1,odds/(1+odds)),(0,.5)):
    K=np.zeros((8,8))
    for k,l in product(range(8),repeat=2):
        i,A=divmod(k,2)
        j,B=divmod(l,2)
        if G[i,j]:
            K[k,l]=math.exp(-t*h[i,j]*(A-B)**2)
    for it in range(2000):
        K /= 8*K.sum(axis=0)[None,:]
        K /= 8*K.sum(axis=1)[:,None]
        if max(abs(K.sum(axis=0)-1/8)) < 1e-15:
            break
    assert np.max(abs(K.sum(axis=0)-.125))<2e-15
    match=K.reshape(4,2,4,2).sum(axis=(1,3)).trace()
    assert abs(match-expected)<1e-13
    # Verify all 16 entries, including which off-diagonal matching is used.
    reduced = K.reshape(4,2,4,2).sum(axis=(1,3))
    target = (expected*np.eye(4)+(1-expected)*np.roll(np.eye(4),1,axis=0))/4
    np.testing.assert_allclose(reduced, target, atol=1e-13, rtol=0)
    np.testing.assert_allclose(K, K[np.arange(8)^1][:,np.arange(8)^1], atol=1e-14)
    print('probability',match,'analytic',expected)
