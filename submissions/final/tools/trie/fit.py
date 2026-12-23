from model import *
def fit(cap,price):
    cuts=[0,29,57,86,114,143,200,257,342,485]
    p=Policy(cap,cuts,price)
    out,_=p.measure()
    return dict(**out,cap=cap,price=price,cuts=cuts,first=p.solve(0,cap)[1])
if __name__=='__main__':
    cap=int(sys.argv[1]);price=float(sys.argv[2]);best=fit(cap,price)
    print(json.dumps(best),flush=True)
    (root/'fits').mkdir(exist_ok=True)
    (root/'fits'/f'{cap}-{price:g}.json').write_text(json.dumps(best,indent=2)+'\n')
