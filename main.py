"""Fastest Python maze shortest-path solver.

Adaptive portfolio, chosen per maze from cheap C-speed features
(wall fraction, average open-cell degree from a bigint bitmask,
sampled wall-row/column fractions):

- tree-like mazes (perfect / single-width serpentine): plain BFS
- dense or lightly looped mazes: bidirectional BFS (smaller frontier)
- serpentine bands: plain BFS
- open / pillar / heavily looped mazes: A* (Manhattan, deepest-first
  tie-break) with a deterministic expansion cap
- everything else: bitset BFS over Python bigints (one level per
  bigint dilation), with a deterministic level cap
- a bounded bidirectional probe first catches enclosed exits and
  small components; caps fall back to plain/bidirectional BFS

Deterministic, standard library only. Reads /input/<id>.in (or
$MAKEFUN_INPUT_DIR) and writes /output/<id>.out (or
$MAKEFUN_OUTPUT_DIR), one answer line per maze.
"""
import os
from _heapq import heappush, heappop
from array import array

TABLE=bytearray(b'0'*256)
for _c in b'.SE': TABLE[_c]=49
TABLE=bytes(TABLE)

def parse(maze):
    nl=maze.find(b'\n')
    C=nl if nl>=0 else len(maze)
    W=C+1
    grid=bytearray(b'#'*W+maze+b'\n'+b'#'*W)
    return grid,W,grid.find(83),grid.find(69)

def plain(maze):
    grid,W,s,e=parse(maze); grid[s]=35
    q=[s,-1]; d=0; added=False; app=q.append
    for p in q:
        if p<0:
            if not added: break
            d+=1; added=False; app(-1); continue
        n=p-1; v=grid[n]
        if v>35:
            if v==69: return d+1
            grid[n]=35; app(n); added=True
        n=p+1; v=grid[n]
        if v>35:
            if v==69: return d+1
            grid[n]=35; app(n); added=True
        n=p-W; v=grid[n]
        if v>35:
            if v==69: return d+1
            grid[n]=35; app(n); added=True
        n=p+W; v=grid[n]
        if v>35:
            if v==69: return d+1
            grid[n]=35; app(n); added=True
    return -1

def bidir(maze, budget=None, use_list=True):
    grid,W,s,e=parse(maze); size=len(grid)
    if use_list:
        distA=[0]*size; distB=[0]*size
    else:
        distA=array('i',[0])*size; distB=array('i',[0])*size
    grid[s]=1; grid[e]=2
    fa=[s]; fb=[e]; da=0; db=0; expanded=0
    while fa and fb:
        if budget is not None and expanded>budget: return None
        if len(fa)<=len(fb):
            expanded+=len(fa); da+=1; nf=[]; app=nf.append; best=1<<30
            for p in fa:
                n=p-1; v=grid[n]
                if v>35: grid[n]=1; distA[n]=da; app(n)
                elif v==2:
                    cand=da+distB[n]
                    if cand<best: best=cand
                n=p+1; v=grid[n]
                if v>35: grid[n]=1; distA[n]=da; app(n)
                elif v==2:
                    cand=da+distB[n]
                    if cand<best: best=cand
                n=p-W; v=grid[n]
                if v>35: grid[n]=1; distA[n]=da; app(n)
                elif v==2:
                    cand=da+distB[n]
                    if cand<best: best=cand
                n=p+W; v=grid[n]
                if v>35: grid[n]=1; distA[n]=da; app(n)
                elif v==2:
                    cand=da+distB[n]
                    if cand<best: best=cand
            if best<1<<30: return best
            fa=nf
        else:
            expanded+=len(fb); db+=1; nf=[]; app=nf.append; best=1<<30
            for p in fb:
                n=p-1; v=grid[n]
                if v>35: grid[n]=2; distB[n]=db; app(n)
                elif v==1:
                    cand=db+distA[n]
                    if cand<best: best=cand
                n=p+1; v=grid[n]
                if v>35: grid[n]=2; distB[n]=db; app(n)
                elif v==1:
                    cand=db+distA[n]
                    if cand<best: best=cand
                n=p-W; v=grid[n]
                if v>35: grid[n]=2; distB[n]=db; app(n)
                elif v==1:
                    cand=db+distA[n]
                    if cand<best: best=cand
                n=p+W; v=grid[n]
                if v>35: grid[n]=2; distB[n]=db; app(n)
                elif v==1:
                    cand=db+distA[n]
                    if cand<best: best=cand
            if best<1<<30: return best
            fb=nf
    return -1

def bitset(maze, O, W, s_idx, e_idx, cap):
    L=len(maze)
    target=1<<(L-1-e_idx); f=1<<(L-1-s_idx)
    unvis=O ^ f; d=0
    while f:
        d+=1
        if d>cap: return None
        f=((f<<1)|(f>>1)|(f<<W)|(f>>W)) & unvis
        if f & target: return d
        unvis ^= f
    return -1

def astar(maze, cap):
    grid,W,s,e=parse(maze); size=len(grid)
    er,ec=divmod(e,W); sr,sc=divmod(s,W)
    if size>=524288: return None
    dist=array('i',[1<<29])*size; dist[s]=0
    heap=[((abs(sr-er)+abs(sc-ec))<<38)|(524287<<19)|s]
    push=heappush; pop=heappop; exp=0
    while heap:
        key=pop(heap); p=key&524287; g=524287-((key>>19)&524287)
        if g!=dist[p]: continue
        if p==e: return g
        exp+=1
        if exp>cap: return None
        grid[p]=35
        r,c=divmod(p,W); h=(key>>38)-g; g1=g+1
        base=(524287-g1)<<19
        n=p+1
        if grid[n]>35 and g1<dist[n]:
            dist[n]=g1; push(heap,((g1+h+(-1 if c<ec else 1))<<38)|base|n)
        n=p-1
        if grid[n]>35 and g1<dist[n]:
            dist[n]=g1; push(heap,((g1+h+(-1 if c>ec else 1))<<38)|base|n)
        n=p+W
        if grid[n]>35 and g1<dist[n]:
            dist[n]=g1; push(heap,((g1+h+(-1 if r<er else 1))<<38)|base|n)
        n=p-W
        if grid[n]>35 and g1<dist[n]:
            dist[n]=g1; push(heap,((g1+h+(-1 if r>er else 1))<<38)|base|n)
    return -1

def solve(maze):
    nl=maze.find(b'\n'); C=nl if nl>=0 else len(maze); W=C+1
    R=(len(maze)+1)//W; N=R*C
    s_idx=maze.find(83); e_idx=maze.find(69)
    sr,sc=divmod(s_idx,W); er,ec=divmod(e_idx,W)
    manh=abs(sr-er)+abs(sc-ec)
    if manh==1: return 1
    if N<=3600:
        O=int(maze.translate(TABLE),2)
        r=bitset(maze,O,W,s_idx,e_idx,cap=max(3*manh+100,300))
        return r if r is not None else plain(maze)
    walls=maze.count(35); wf=walls/N; open_cells=N-walls
    O=int(maze.translate(TABLE),2)
    avgdeg=2*((O&(O<<1)).bit_count()+(O&(O<<W)).bit_count())/open_cells
    # serpentine / wall-line features (sampled rows/cols) when avgdeg high
    row_wall_frac=0.0; col_wall_frac=0.0; rowmax=0.0; colmax=0.0
    if avgdeg>2.35 and R>4 and C>4:
        ns=min(R-2,96)
        cnt=0; mx=0
        for i in range(ns):
            r=1+(i*37)%(R-2)
            w=maze[r*W:r*W+C].count(35)
            if w>mx: mx=w
            if w*10>C*9: cnt+=1
        rowmax=mx/C; row_wall_frac=cnt/ns
        ns=min(C-2,96)
        cnt=0; mx=0
        for i in range(ns):
            c=1+(i*37)%(C-2)
            w=maze[c::W].count(35)
            if w>mx: mx=w
            if w*10>R*9: cnt+=1
        colmax=mx/R; col_wall_frac=cnt/ns
        if row_wall_frac>=0.05 or col_wall_frac>=0.05:
            return plain(maze)  # serpentine bands
    if avgdeg<1.95:
        return bidir(maze)
    if avgdeg<=2.03:
        return plain(maze)  # perfect / tree
    if avgdeg<2.12:
        return bidir(maze)  # lightly looped
    # avgdeg >= 2.12: bitset-friendly unless A* clearly favoured
    probe_budget=max(300,min(1500,N//96))
    # A* favoured cases
    astar_cap=None
    if wf<=0.03:
        astar_cap=4*manh+1000
    elif rowmax>0.55 and wf>0.33:
        astar_cap=4*manh+500  # heavily looped maze (rowmax high), not random
    elif 0.45<rowmax<0.60 and 0.45<colmax<0.60 and wf>0.20:
        astar_cap=2*manh+500  # pillars
    if astar_cap is not None:
        r=bidir(maze,probe_budget,use_list=False)
        if r is not None: return r
        r=astar(maze,astar_cap)
        if r is not None: return r
    else:
        r=bidir(maze,probe_budget,use_list=False)
        if r is not None: return r
    cap=int(1800*open_cells/N)+300
    if manh<=cap:
        r=bitset(maze,O,W,s_idx,e_idx,cap=cap)
        if r is not None: return r
    return bidir(maze) if wf>0.35 else plain(maze)

def main():
    in_dir=os.environ.get("MAKEFUN_INPUT_DIR","/input")
    out_dir=os.environ.get("MAKEFUN_OUTPUT_DIR","/output")
    for name in sorted(os.listdir(in_dir)):
        if not name.endswith(".in"):
            continue
        with open(os.path.join(in_dir,name),"rb") as fh:
            data=fh.read()
        mazes=data.rstrip(b"\n").split(b"\n\n") if data.strip() else []
        answers=[str(solve(maze)) for maze in mazes]
        with open(os.path.join(out_dir,name[:-3]+".out"),"w") as fh:
            fh.write("\n".join(answers)+"\n" if answers else "")

if __name__=="__main__":
    main()
