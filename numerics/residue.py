from fractions import Fraction as F
# polynomial in k as dict power->coef ; shift to (k+alpha)
def shift(P,alpha):
    # P(k) with k = x - alpha ; return coefficients in x=(k+alpha)
    from math import comb
    out={}
    for p,c in P.items():
        for i in range(p+1):
            out[i]=out.get(i,0)+c*comb(p,i)*(-alpha)**(p-i)
    return out
def res(P,alpha,beta):
    c=shift(P,alpha)
    return c.get(0,0)*F(beta)/4 - c.get(2,0)*F(beta)**2/16
def mul(*Ps):
    out={0:F(1)}
    for P in Ps:
        new={}
        for a,ca in out.items():
            for b,cb in P.items(): new[a+b]=new.get(a+b,0)+ca*cb
        out=new
    return out
k1={0:F(1),1:F(1)}   # k+1
lin=lambda c0,c1:{0:F(c0),1:F(c1)}
# meron (kappa=1/2): (degeneracy poly, alpha, beta)
L0m=[(mul(k1,lin(-1,1)),0,-2),(mul(k1,k1),1,-3),(mul(k1,lin(3,1)),2,-2)]
L1m=[(mul(k1,lin(-3,1)),-1,1),(mul(k1,lin(-2,2)),0,-2),(mul(k1,lin(3,3)),1,-3),(mul(k1,lin(6,2)),2,-2),(mul(k1,lin(5,1)),3,1)]
# vacuum
L0v=[(mul(k1,lin(3,3)),1,-1)]
L1v=[(mul(k1,lin(9,3)),2,0),(mul(k1,lin(3,3)),1,-1),(mul(k1,lin(-3,3)),0,0)]
R=lambda L:sum(res(P,a,b) for P,a,b in L)
Rm=R(L1m)-R(L0m); Rv=R(L1v)-R(L0v)
print('Res meron',Rm,'Res vacuum',Rv,'diff',Rm-Rv)
b0=-F(8,3)*(Rm-Rv); print('b0 =',b0, ' (expected 22/3 =',F(22,3),')')
# split: L1 only vs L0 only
print('L1 diff',R(L1m)-R(L1v),' L0 diff',R(L0m)-R(L0v))
