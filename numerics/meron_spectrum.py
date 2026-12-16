import numpy as np, itertools
from fractions import Fraction as Fr
def spin(l):
    m=np.arange(l,-l-1,-1); d=len(m); Lp=np.zeros((d,d),complex)
    for i in range(1,d): Lp[i-1,i]=np.sqrt(l*(l+1)-m[i]*(m[i]+1))
    return [(Lp+Lp.conj().T)/2,(Lp-Lp.conj().T)/(2j),np.diag(m).astype(complex)]
eps=np.zeros((3,3,3))
for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]: eps[i,j,k]=1; eps[j,i,k]=-1
# adjoint action of quaternion units e_a on imaginary quaternions (as R^3): ad(e_a) e_b = 2 eps_abc e_c -> matrix (ad e_a)_{cb} = 2 eps_abc
ad=[np.array([[2*eps[a,b,c] for b in range(3)] for c in range(3)],float) for a in range(3)]
def ops(l,kap):
    L=spin(l); d=L[0].shape[0]; I_d=np.eye(d); I3=np.eye(3)
    X=[np.kron(-2j*L[a],I3) for a in range(3)]           # on V_l (x) adj
    D=[X[a]+kap*np.kron(I_d,ad[a]) for a in range(3)]   # covariant derivative on adjoint scalars
    n=3*d
    L0=-sum(Da@Da for Da in D)                            # scalar adjoint Laplacian
    # adjoint-valued 1-forms: frame index d in {0,1,2} outer
    Z=np.zeros((n,n),complex)
    P=np.block([[sum(eps[dd,b,a]*D[b] for b in range(3)) for a in range(3)] for dd in range(3)])
    curl=P-2*np.eye(3*n)
    G=np.vstack(D); Dv=np.hstack(D)
    F=lambda b,dd: 2*(kap**2-kap)*sum(eps[a,b,dd]*np.kron(I_d,ad[a]) for a in range(3))  # ad F(X_b,X_d)
    R=np.block([[F(b,dd) for b in range(3)] for dd in range(3)])   # (R f)_d = sum_b [F_bd, f_b]
    L1=curl@curl-G@Dv+R
    return L0,L1
for kap in [0.0,0.5,1.0]:
    print('kappa',kap)
    for l in [0,0.5,1,1.5,2,2.5]:
        L0,L1=ops(l,kap)
        for name,M in [('L0',L0),('L1',L1)]:
            assert np.allclose(M,M.conj().T)
            ev=np.round(np.linalg.eigvalsh(M),6); v,c=np.unique(ev,return_counts=True)
            print('  l=',l,name,dict(zip(v.tolist(),c.tolist())))

print('---- families for meron, per single copy of V_l')
data={}
for twol in range(0,21):
    l=twol/2
    L0,L1=ops(l,0.5)
    for name,M in [('L0',L0),('L1',L1)]:
        ev=np.round(np.linalg.eigvalsh(M),6); v,c=np.unique(ev,return_counts=True)
        data[(name,twol)]=list(zip(v.tolist(),c.tolist()))
for name in ['L0','L1']:
    for twol in [8,9,10,11,12,13,14,20]:
        print(name,twol/2,data[(name,twol)])

print('---- operator identity test')
for l in [0,0.5,1,1.5,2,3.5]:
    Ls=spin(l); d=Ls[0].shape[0]; I_d=np.eye(d); I3=np.eye(3)
    L0,L1=ops(l,0.5)
    X=[np.kron(np.kron(I3,-2j*Ls[a]),I3) for a in range(3)]    # frame (x) V_l (x) adj ordering must match ops(): ops uses frame outer, then V_l (x) adj
    A=[np.kron(np.kron(I3,I_d),ad[a]) for a in range(3)]
    B=[np.kron(np.kron(ad[a],I_d),I3) for a in range(3)]
    M=-sum((X[a]+0.5*A[a]+0.5*B[a])@(X[a]+0.5*A[a]+0.5*B[a]) for a in range(3)) - 0.25*sum((A[a]+B[a])@(A[a]+B[a]) for a in range(3)) - 2*np.eye(9*d)
    print(l, np.allclose(L1,M), np.round(np.linalg.norm(L1-M),6))
