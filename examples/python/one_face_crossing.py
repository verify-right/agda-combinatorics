import itertools,random
def matchings(l):
    if not l: yield []; return
    a=l[0]
    for i in range(1,len(l)):
        for m in matchings(l[1:i]+l[i+1:]): yield [(a,l[i])]+m
def faces(n,pairs):
    # positions 0..n-1 cyclic; vertex has rotation; darts=positions; partner map; face perm: d -> next(partner d)
    pr={}
    for a,b in pairs: pr[a]=b; pr[b]=a
    seen=set();f=0
    for d in range(n):
        if d in seen: continue
        f+=1;x=d
        while x not in seen:
            seen.add(x); x=(pr[x]+1)%n
    return f
def crossing(pairs):
    for (a,b),(c,d) in itertools.combinations(pairs,2):
        a,b=sorted((a,b));c,d=sorted((c,d))
        if a<c<b<d or c<a<d<b: return (a,b,c,d)
for E in range(1,7):
    n=2*E;bad=0;tot=0;bad2=0
    for m in matchings(list(range(n))):
        if faces(n,m)!=1: continue
        tot+=1
        cr=crossing(m)
        if not cr: bad+=1;continue
        a,b,c,d=cr
        # order positions a<c<b<d after normalising
        s=sorted([a,b,c,d]);p1,p2,p3,p4=s
        keep=[i for i in range(n) if i not in s]
        idx={p:i for i,p in enumerate(keep)}
        rest=[(x,y) for x,y in m if x not in s and y not in s]
        rest=[(idx[x],idx[y]) for x,y in rest]
        if faces(n-4,rest)!=1: bad2+=1
    print(E,tot,bad,bad2)
