from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

def tile(h):
    return (0,*range(h+2,2*h+2),3*h+3)

def cyclic(h,L,centers):
    occupied={ (x+y)%L for x in centers for y in tile(h) }
    return len(occupied)==(h+2)*len(centers)

def future_graph(h):
    shape=sum(1<<v for v in tile(h))
    masks=[0]; ids={0:0}; all_edges=[]
    for i,m in enumerate(masks):
        steps=[(m,0)]
        if m&shape==0: steps.append((m|shape,1))
        for bits,weight in steps:
            after=bits>>1
            if after not in ids:
                ids[after]=len(masks);masks.append(after)
            all_edges.append((i,ids[after],weight))
    return len(masks),all_edges

def max_mean(h):
    count,edges=future_graph(h)
    s0=[-1]*count;s0[0]=0
    scores=[s0]
    for _ in range(count):
        prev=scores[-1]; nxt=[-1]*count
        for a,b,w in edges:
            if prev[a]>=0:nxt[b]=max(nxt[b],prev[a]+w)
        scores.append(nxt)
    largest=Fraction(-1)
    for state,total in enumerate(scores[-1]):
        low=None
        for k,row in enumerate(scores[:-1]):
            if row[state]>=0:
                pair=(total-row[state],count-k)
                if low is None or pair[0]*low[1]<low[0]*pair[1]: low=pair
        if low is not None and total>=0: largest=max(largest,Fraction(*low))
    u,v=largest.numerator,largest.denominator
    potential=[0]*count
    for _ in range(count):
        changed=False
        for a,b,w in edges:
            t=potential[a]+v*w-u
            if t>potential[b]:potential[b]=t;changed=True
        if not changed:break
    assert all(potential[b]>=potential[a]+v*w-u for a,b,w in edges)
    return largest,count

def slack_vectors(total,n):
    if n==1: yield (total,);return
    for z in range(total+1):
        for tail in slack_vectors(total-z,n-1):
            yield (z,)+tail

def minimum_seams(h,word):
    q=2*h+2
    inner=[(0,h) if x=="A" else (0,h+1,2*h+2) for x in word]
    base=sum(x[-1]+q for x in inner)
    for slack in range(len(word)*(3*h+4-q)+1):
        length=base+slack
        for extras in slack_vectors(slack,len(word)):
            coords=[]; start=0
            for group,e in zip(inner,extras):
                coords.extend(start+t for t in group)
                start+=group[-1]+q+e
            if cyclic(h,length,coords):return length
    raise AssertionError

def max_centers_on_ring(L,h=4):
    shape=tile(h)
    tiles=[{(x+y)%L for y in shape} for x in range(L)]
    if len(tiles[0])!=len(shape):return 0
    adj=[sum(1<<j for j in range(L) if v.isdisjoint(tiles[j])) for v in tiles]
    best=1
    def expand(mask,size):
        nonlocal best
        if not mask:
            best=max(best,size);return
        vertices=[];bounds=[];uncolored=mask; shade=0
        while uncolored:
            shade+=1
            available=uncolored
            while available:
                bit=available&-available
                j=bit.bit_length()-1
                uncolored^=bit;available&=~(bit|adj[j])
                vertices.append(j);bounds.append(shade)
        for j,bound in zip(reversed(vertices),reversed(bounds)):
            if size+bound<=best:return
            expand(mask&adj[j],size+1);mask^=1<<j
    expand(adj[0],1)
    return best

def main():
    lines=[]
    def log(s):
        print(s,flush=True);lines.append(s)
    densities=[]
    for h in range(2,25):
        d,size=max_mean(h)
        target=max(Fraction(2,3*h+2),Fraction(3,4*h+5))
        assert d==target and cyclic(h,3*h+2,[0,h]) and cyclic(h,4*h+5,[0,h+1,2*h+2])
        densities.append(f"{h}: {d} ({size} states)")
    log("Exact densities from the future-cell graph, maximum cycle mean and edge-potential check: "+", ".join(densities))
    count=0
    for h in range(2,11):
        for m in range(1,6):
            for word in product("AC",repeat=m):
                ac=sum(word[i]=="A" and word[(i+1)%m]=="C" for i in range(m))
                actual=minimum_seams(h,word)
                assert actual==(3*h+2)*word.count("A")+(4*h+5)*word.count("C")+3*ac,(h,word,actual)
                count+=1
    log(f"Literal modular tile intersections and exhaustive separator search: {count} prescribed cyclic words with parameters (h=2..10, 1..5 blocks); all minima agree.")
    minima=[]
    alpha={}
    L=0
    while len(minima)<12:
        L+=1
        alpha[L]=max_centers_on_ring(L)
        while len(minima)<min(alpha[L],12):minima.append(L)
    assert minima==[7*n+(0,3,0,0,0,2)[n%6] for n in range(1,13)]
    assert cyclic(4,37,[0,11,16,21,32]) and cyclic(4,38,[0,4,16,21,26])
    assert alpha[35]==4 and alpha[36]==4 and alpha[37]==5
    log("Full ring clique search using only literal translated tiles: L4(1..12)="+str(minima))
    log("Maximum centers on rings 35, 36, 37: "+str([alpha[k] for k in (35,36,37)]))
    log("Both printed five-center witnesses checked by direct union cardinality (30 distinct residues each).")
    Path(__file__).with_suffix(".txt").write_text("\n".join(lines)+"\n",encoding="utf-8")
if __name__=="__main__":main()
