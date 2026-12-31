"""Local confirmations of both four-entry ties without the C++ tangent test.

Run beside the production Python verifiers. The test uses the bounded
polynomial tubes, not the floating-point estimates in the illustrations.
"""
import verify_course as c
import verify_profile as v
from verify_unique import exp
from verify_information import I, S, require
from verify_profile import ceiling


def tube(mode,p,seed,rule):
    c.mode = mode
    eps,n = S//10**29,7
    X,det,A = c.newton(seed,p)
    q = c.predict(X,det,A,n)
    require(c.segment(q,0,det,A,eps,n,rule) is not False,"strict local tube")
    # At radius zero a first-order residual gives direct derivative bounds.
    slope = [row[1] for row in c.residual(q,0,1,eps,0)]
    con = c.norm2(q,0,eps,A,det)
    m = max(max(abs(b) for b in c.dot(row,slope)) for row in A)
    require(con<det,"contracting derivative")
    r = ceiling(S*m,det-con)
    return [(I(row[0]-eps,row[0]+eps),I(row[1]-r,row[1]+r)) for row in q[:4]]


def locate(mode,seed,p,target):
    c.mode = mode
    seed = [a*S//100000 for a in seed]
    for _ in range(4):
        X,det,A = c.newton(seed,p)
        coeff = c.predict(X,det,A,2)
        p -= (X[3]-target)*S//coeff[3][1]
        seed = X[:4]
    unit = S//10**19
    lo,hi = (p//unit-1)*unit,(p//unit+2)*unit
    L,D = tube(mode,lo,seed,'down')[3]
    H,E = tube(mode,hi,seed,'down')[3]
    require(L.l>target>H.h and D.h<0 and E.h<0,"transverse signs")
    if mode==3:
        require(lo>259368*S//10**5 and hi<259369*S//10**5,"A in stated interval")
        u = (I(lo,hi).square()-1)/I(125*S)-1
        print("largest tie: p in",I(lo,hi).show(19),"u in",u.show(19))
    else:
        require(lo>-600200*S//10**6 and hi<-600198*S//10**6,"B in stated interval")
        print("smallest tie: u in",I(lo,hi).show(19))
    print("slope enclosures at the two endpoints",D.show(15),E.show(15))


def origin_slopes():
    # Independent companion-paper numbers for Gamma_n and beta_n.
    for n,g,b in [(3,7082965876357849475177134593,70520868154458676623966295),
                  (4,10028809672762913941225344823,100671502807179344689800815)]:
        if n==4:
            seed = [a*S//100000 for a in [60469,100288,45507,75191]]
            slope = tube(0,0,seed,'up')[1][1]
        else:
            X,det,A = v.newton([a*S//100000 for a in [68819,70830,77322]],0,0)
            q = v.predict(X,det,A,7,0)
            eps = S//10**29
            require(v.segment(q,0,det,A,0,eps,7),"three-entry local tube")
            box = [I(row[0])+v.halo(eps) for row in q[:3]]+[v.zero]
            den = det-v.contraction(box,det,A,0)
            _,err = v.residual_adjusted(q,0,eps,7,0,A)
            r = ceiling(S*err,den)
            slope = I(q[1][1])+v.halo(r)
        gamma=I(g*S//10**28,(g+1)*S//10**28)
        beta=I(b*S//10**26,(b+1)*S//10**26)
        expected=beta-gamma
        require(expected.l<=slope.h and slope.l<=expected.h,"origin intervals meet")
        require(slope.h<0 if n==3 else slope.l>0,"origin sign")
        print("z' at zero for",n,"entries in",slope.show(20))


def bars():
    for mode,p,seed,rule,rounded in [
      (3,S,[397150,2198274,37200,5930],'up',[491,112,9,388]),
      (0,-8*S//10,[96180,100400,15440,122548],'down',[338,150,121,392]),
      (0,0,[60469,100288,45507,75191],'up',[258,186,216,340]),
      (2,0,[58214,100440,60827,60827],'even',[237,189,237,338])]:
        vals = tube(mode,p,[v*S//100000 for v in seed],rule)
        L,z,t,v = [a for a,_ in vals]
        shape = [0,t,1,v] if mode==3 else [t,1,v,0]
        A = [exp(-L*r) for r in shape]
        for a,r in zip(A,rounded):
            probability = a/sum(A)
            require(probability.l*2000>(2*r-1)*S and probability.h*2000<(2*r+1)*S,
                    "bar label rounded to nearest thousandth")
    print("All sixteen illustrated probabilities round correctly.")


if __name__=="__main__":
    locate(3,[220000,2205000,55600,0],2593685*S//10**6,0)
    locate(0,[75659,100226,25442,100000],-600199*S//10**6,S)
    origin_slopes()
    bars()
