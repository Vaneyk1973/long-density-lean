"""Re-derive every matrix and optimum independently of generate.py and check.py.
This is a numerical cross-check, not a proof of the analytic reduction in Lean.
"""
from pathlib import Path
import json, re, hashlib, csv
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

def digest(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()

def validate(ok, detail):
    if not ok: raise ValueError(detail)

def bits(n):
    if n<2: return 0
    k=n.bit_length()-1
    r=n-(1<<k)
    return k*(1<<(k-1))+r+bits(r)

@lru_cache(None)
def psi(z,d):
    total=0
    for i in range(d):
        x=min(z,1-z)
        total+=x/2**i
        z=2*x
    x=min(z,1-z)
    return total+min(2*x,1-x)/2**d

average=[Q(0)]+[Q(2*bits(j),j) for j in range(1,513)]
@lru_cache(None)
def term(j,cut,c):
    factor=Q(max(0,min(cut,2*cut-j)),cut)
    return (1-factor*c)*average[j]/j-Q(2,max(j,cut))

@lru_cache(None)
def tail(a,n):
    return max([Q(0),(a+7)/512]+[(a+average[j]-2)/j for j in range(n,513)])

def leaves(root,H,w):
    # Recover coordinate bounds from the complete list of ancestor inequalities.
    pending=[(root,(), '')]
    while pending:
        t,steps,path=pending.pop()
        if t[0]:
            j,s,x,y=t
            validate(1<=j<=H and 0<s<w-1,'bad node')
            pending.append((y,steps+((j,s,'R'),),path+'R'))
            pending.append((x,steps+((j,s,'L'),),path+'L'))
            continue
        lo=[max([0]+[v for k,v,side in steps if k<=j and side=='R']) for j in range(1,H+1)]
        hi=[min([w-1]+[v for k,v,side in steps if k>=j and side=='L']) for j in range(1,H+1)]
        yield path,lo,hi,list(zip(t[1::2],t[2::2],strict=True))

def parse_module(module):
    src=Path(module+'.lean').read_text()
    expected='import LongDP\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 65536\nnamespace LongReplay\n'
    validate(src.startswith(expected) and src.endswith('\nend LongReplay\n'),module)
    parts=src[len(expected):-len('\nend LongReplay\n')].strip().split('\n\n')
    for part in parts:
        a,proof=part.split('\ntheorem leaf_')
        match=re.fullmatch(r'noncomputable def m_(\w+) : List \(Nat × Nat × List Int\) := (\[.*\])',a,re.S)
        validate(match is not None,module)
        key=match[1]
        rows=json.loads(match[2].replace('(','[').replace(')',']'))
        x=re.fullmatch(key+r' : Verified m_'+key+r' (\d+) \((-?\d+)\) \((-?\d+)\) (\d+) (\d+) (\d+) :=\n  ⟨by rfl, by decide, by decide, by decide⟩\n#print axioms leaf_'+key,proof)
        validate(x is not None,'bad proof '+key)
        yield key,rows,tuple(map(int,x.groups()))

def sources(inv):
    for b in inv['batches']:
        name=b['module']
        validate(b['sha']==digest(name+'.lean'),name)
        found=[]
        for k,r,p in parse_module(name):
            found.append(k)
            yield name,k,r,p
        validate(found==b['keys'],name)

def check_one(a,c,H,z,cor,S,cut,L,U,raw,proof,cap):
    width,dp,offset,scale,num,den=proof
    validate(width==len(z) and scale>0 and (num,den)==(cap.numerator,cap.denominator),'statement')
    total=sum(v for _,v in cut)
    stop=min(512,max(H,2*max(k for k,_ in cut)-1))
    vals=[a/j+sum(w*term(j,k,c) for k,w in cut)/total for j in range(1,stop+1)]
    M=max([tail(a,stop+1)]+vals[H:])
    validate(offset*S==M*z[-1]*scale,'offset')
    vals=vals[:H]+[M]
    signs=[Q(sum(w for k,w in cut if k<=j),total*j*(j+1)) for j in range(1,H+1)]
    T=lcm(*(x.denominator for x in vals+signs))
    best=[0]*width
    validate(len(raw)==H,'height')
    for i in reversed(range(H)):
        lo,hi,line=raw[i]
        validate((lo,hi)==(L[i],U[i]) and len(line)==width,'bounds')
        b=int((vals[i]-vals[i+1])*T)
        u=int(signs[i]*T)
        suffix=None
        for j in reversed(range(width)):
            delta=b*z[j]-u*cor[j]
            validate(line[j]*S*T==delta*scale,'entry')
            if lo<=j<=hi and best[j] is not None:
                candidate=best[j]+delta
                if suffix is None or candidate>suffix:suffix=candidate
            best[j]=suffix
    validate(best[0] is not None and best[0]*scale==dp*S*T,'reverse maximum')
    score=M*z[-1]/S+Q(best[0],S*T)
    validate(score==Q(dp+offset,scale) and score<=cap,'cap')
    return score

def main():
    inv=json.loads(Path('inventory.json').read_text())
    cert=json.loads(Path('certificate.json').read_text())
    validate(inv['certificate']==digest('certificate.json')=='4634a1ab12975e62f68d3b737bf26834effc8f892a381ed59610c53c506f83eb','wrong input')
    specs=[('A','4/3','67/2000','0','1/3'),('B','1/3','1/100','0','1/3'),
           ('C','7/3','139/1000','0','1/3'),('D','1/3','7/1000','7/24','1/3'),
           ('E','7/3','63/500','0','3/10'),('G','4/3','11/400','3/10','7/24')]
    src=sources(inv); entries=[]; out={}; cells=0; rowIndex=0
    for (tag,a,limit,low,end),table in zip(specs,cert,strict=True):
        a,cap,low,end=map(Q,(a,limit,low,end))
        items=[]
        for number,(right,d,H,tree) in enumerate(table,1):
            h=Q(right); m=6*(1<<d)
            grid=[Q(t,m) for t in range(m+1) if t%6 not in (1,5)]
            c=min([Q(1)]+[psi(x,d)/x for x in grid+[1-low] if 0<x<=1-low])
            knots=[x for x in grid if x<h]+[h]
            S=lcm(*(x.denominator for x in knots),*(psi(x,d).denominator for x in knots))
            z=[int(S*x) for x in knots]
            correction=[int(S*psi(x,d))-2*y for x,y in zip(knots,z)]
            validate(min(correction)>=0,'profile')
            values=[]; label=f'{tag}{number:02}'
            for num,(path,L,U,cut) in enumerate(leaves(tree,H,len(z))):
                name,key,raw,proof=next(src)
                validate(key==f'{label}_{num:04}',key)
                try:score=check_one(a,c,H,z,correction,S,cut,L,U,raw,proof,cap)
                except Exception as e:raise ValueError((key,path,str(e))) from e
                cols,dp,offset,scale,_,_=proof
                rec=dict(key=key,path=path,row=label,module=name,height=H,width=cols,
                         result=dp,offset=offset,scale=scale,score=str(score),cap=str(cap))
                validate(rec==inv['leaves'][len(entries)],key)
                entries.append(rec); cells+=H*cols; values.append(score)
            validate(inv['rows'][rowIndex]==dict(row=label,count=len(values),height=H,width=len(z),
                  maximum=str(max(values)),ratio=str(c),right=right),'row metadata')
            rowIndex+=1
            items.append(dict(right=right,low=str(low),leaves=len(values),maximum=str(max(values))))
            low=h
        validate(low==end,tag)
        n=sum(r['leaves'] for r in items)
        out[tag]=dict(leaves=n,limit=limit,ranges=items)
        print(tag,n,'ok',flush=True)
    validate(next(src,None) is None and len(entries)==len(inv['leaves'])==2573 and cells==6458598 and rowIndex==len(inv['rows'])==58,'coverage')
    with open('leaves.csv','w') as f:
        writer=csv.DictWriter(f,fieldnames=list(entries[0]))
        writer.writeheader();writer.writerows(entries)
    Path('inputs-audit.json').write_text(json.dumps(dict(inventory=digest('inventory.json'),
        certificate=inv['certificate'],tables=out,rows=rowIndex,cells=cells,leaves=len(entries)),indent=1)+'\n')
    print('all matrix entries, path bounds and optimal values match',flush=True)

if __name__=='__main__':main()
