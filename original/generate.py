"""Generate exact integer DP obligations for Long 2612.08301v2, section 8."""
import hashlib, json, math, sys
from pathlib import Path
from fractions import Fraction as Q

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def require(ok,reason):
    if not ok: raise ValueError(reason)

def put(path,text):
    path=Path(path)
    tmp=path.with_suffix(path.suffix+'.tmp')
    tmp.write_text(text)
    tmp.replace(path)

def save(file,x):
    put(file,json.dumps(x,ensure_ascii=False,indent=1)+'\n')

SPECS=[('A','4/3','67/2000','0','1/3',671),('B','1/3','1/100','0','1/3',1653),
       ('C','7/3','139/1000','0','1/3',52),('D','1/3','7/1000','7/24','1/3',48),
       ('E','7/3','63/500','0','3/10',12),('G','4/3','11/400','3/10','7/24',137)]
CERT='4634a1ab12975e62f68d3b737bf26834effc8f892a381ed59610c53c506f83eb'
CHECK='ad5e296df8b40ddd62abd05b7bcd165f5d9f11795c45c0444a39c6c2f8da4608'

def walk(node,lo,hi,path=''):
    if node[0]==0:
        require(len(node)>=3 and len(node)%2==1 and all(type(x)==int and x>0 for x in node[1:]),'weights')
        w=dict(zip(node[1::2],node[2::2]))
        require(2*len(w)+1==len(node) and max(w)<=512,'invalid cut')
        yield path,lo,hi,w
    else:
        j,s,left,right=node
        require(1<=j<=len(lo) and lo[j-1]<s<hi[j-1],'invalid split')
        yield from walk(left,lo,[min(x,s) for x in hi[:j]]+hi[j:],path+'L')
        yield from walk(right,lo[:j-1]+[max(x,s) for x in lo[j-1:]],hi,path+'R')

def emit_leaf(key,lo,hi,vals,result,offset,scale,cap):
    mat=',\n'.join('  ('+str(l)+','+str(h)+',['+','.join(map(str,row))+'])' for l,h,row in zip(lo,hi,vals,strict=True))
    return f"""noncomputable def m_{key} : List (Nat × Nat × List Int) := [
{mat}]
theorem leaf_{key} : Verified m_{key} {len(vals[0])} ({result}) ({offset}) {scale} {cap.numerator} {cap.denominator} :=
  ⟨by rfl, by decide, by decide, by decide⟩
#print axioms leaf_{key}
"""

def exact(x):
    require(x.denominator==1,'inexact scale')
    return x.numerator

def generate():
    require(sha('check.py')==CHECK and sha('certificate.json')==CERT,'input version')
    import check as c
    tables=json.loads(Path('certificate.json').read_bytes())
    batches=[]; records=[]; rows=[]
    for spec,table in zip(SPECS,tables,strict=True):
        tag,aa,cc,lower,upper,total=spec
        start=len(records)
        a,cap,prev,end=map(Q,(aa,cc,lower,upper))
        for index,(right,depth,h,tree) in enumerate(table,1):
            ident=f'{tag}{index:02}'
            top=Q(right)
            require((index==1 or top>prev) and 0<top<=Q(1,3) and 0<h<512 and 0<=depth<=10,'range')
            grid=[x for x in c.grid(depth) if x<top]+[top]
            defect=[c.profile(x,depth)-2*x for x in grid]
            require(min(defect)>=0,'negative defect')
            ratio=c.ratio(prev,depth)
            zscale=math.lcm(*(x.denominator for x in grid+defect))
            z=[exact(x*zscale) for x in grid]; d=[exact(x*zscale) for x in defect]
            n=len(z)
            group=max(1,min(24,16000//(h*n)))
            leaves=list(walk(tree,[0]*h,[n-1]*h))
            scores=[]
            for pos in range(0,len(leaves),group):
                module=f'Block{ident}_{pos:04}'
                data=['import LongDP','set_option maxHeartbeats 6000000','set_option maxRecDepth 65536','namespace LongReplay']
                keys=[]
                for no,(path,L,R,w) in enumerate(leaves[pos:pos+group],pos):
                    key=f'{ident}_{no:04}'
                    M,terms=c.coefficients(a,ratio,w,h)
                    t=math.lcm(M.denominator,*(x.denominator for pair in terms for x in pair))
                    scale=zscale*t
                    offset=exact(M*t)*z[-1]
                    best=[0]*n
                    matrix=[]
                    for (b,e),l,r in zip(terms,L,R,strict=True):
                        b,e=exact(b*t),exact(e*t)
                        line=[b*x-e*y for x,y in zip(z,d)]
                        matrix.append(line)
                        acc=None
                        for j,num in enumerate(line):
                            if l<=j<=r and best[j] is not None:
                                val=best[j]+num
                                if acc is None or val>acc: acc=val
                            best[j]=acc
                    result=best[-1]
                    require(result is not None,'infeasible leaf '+key)
                    score=Q(result+offset,scale)
                    require(score<=cap,'budget '+key)
                    scores.append(score); keys.append(key)
                    data.append(emit_leaf(key,L,R,matrix,result,offset,scale,cap))
                    records.append(dict(key=key,path=path,row=ident,module=module,height=h,width=n,
                        result=result,offset=offset,scale=scale,score=str(score),cap=str(cap)))
                filename=module+'.lean'
                put(filename,'\n'.join(data)+'\nend LongReplay\n')
                batches.append(dict(module=module,sha=sha(filename),keys=keys,cells=h*n*len(keys)))
            rows.append(dict(row=ident,count=len(scores),height=h,width=n,maximum=str(max(scores)),ratio=str(ratio),right=right))
            prev=top
        require(prev==end and len(records)-start==total,'table '+tag)
        print(tag,total,'leaves',len(batches),'blocks so far',flush=True)
    require(len(rows)==58 and len(records)==len({r['key'] for r in records})==2573,'inventory')
    require(sum(b['cells'] for b in batches)==6458598,'size')
    save('inventory.json',dict(certificate=CERT,checker=CHECK,base=sha('LongDP.lean'),rows=rows,leaves=records,batches=batches))

if __name__=='__main__':generate()
