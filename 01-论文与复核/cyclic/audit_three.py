"""Secondary three-variable check. Replace the hand-written Jacobian by
interval differentiation of the Taylor code, and change the subdivisions.
Run in the same directory as verify_profile.py and verify_unique.py.
"""
import inspect
import verify_profile as vp
import verify_unique as vu


def autodiff(box,mode,jac):
    if mode<2:
        L,z,t,u=box
        a=1-2*u+(1-4*z)*u.square()
        if a.l<=vu.S//10:
            return None,None
    inputs=[vp.Jet([v]) for v in box]
    F=[row[0] for row in vp.equations(inputs,mode)]
    if not jac:
        return F,None
    if any(v.l>0 or v.h<0 for v in F):
        return False,None
    cols=[]
    for j in range(4):
        inputs=[vp.Jet([v,vu.one if i==j else vu.zero]) for i,v in enumerate(box)]
        cols.append([row[1] for row in vp.equations(inputs,mode)])
    return F,[list(row) for row in zip(*cols)]


if __name__=="__main__":
    vu.evaluate=autodiff
    ns=vars(vu).copy()
    source=inspect.getsource(vu.check)
    source=source.replace("[2,4,3,[5,2,1][mode]]","[3,5,4,[6,3,2][mode]]")
    source=source.replace("18*norm(box)","17*norm(box)")
    exec(source,ns)
    for m in (2,1,0):
        ns["check"](m)
