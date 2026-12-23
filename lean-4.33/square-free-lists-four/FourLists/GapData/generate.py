#!/usr/bin/env python3
"""Writes the Lean files of this folder: words that show the gaps, further lower entries, and ratio rows.
usage: generate.py DIR [modules for lower entries] [modules for short lengths]
DIR holds q4relaxed.py and q4relaxed.json. Reads ../FeeData/Rows.lean and ../Data/Exchange*.lean to divide the work.
Words are numbers in base 4, last letter lowest."""
import sys,os,json,glob,re,ast
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import q4relaxed as c,lean_module
OUT=os.path.dirname(os.path.abspath(__file__));LONG=int(sys.argv[2]) if len(sys.argv)>2 else 5
SHORT=int(sys.argv[3]) if len(sys.argv)>3 else 6
c.setup(json.load(open(os.path.join(sys.argv[1],'q4relaxed.json'))));D=c.D;O=3;SHIFT=4
row=lambda l:sum(x<<(40*j) for j,x in enumerate(l))
num=lambda w:sum(x*4**(len(w)-1-i) for i,x in enumerate(w))
L=lambda x:str(x).replace(' ','')
new=lambda w:tuple(0 if x==O else x+1 for x in w)           # names of the Lean files: 0 is the new letter
back=lambda w:c.can(tuple(w)[::-1])
def put(name,imports,doc,body):
    lean_module.write(OUT+'/%s.lean'%name,''.join('import FourLists.%s\n'%m for m in imports)
      +"\n/-!\n%s\n\nWritten by `generate.py`.\n-/\n\nnamespace LargeLists.Check.Data\n\nset_option maxRecDepth 100000\n\n%s\nend LargeLists.Check.Data\n"%(doc,body))

# ---- rows and words for 3 to 9 letters
rows=[row([c.rlo(i,n) if n<=i else 0 for n in range(-SHIFT,9)]) for i in range(45)]
rows=[sum(min((r>>(40*(n+SHIFT)))&((1<<40)-1),D*D//c.cl(D,c.rhi(min(i-n,44),-n)) if n<0 else D)<<(40*(n+SHIFT)) for n in range(-SHIFT,9))
  for i,r in enumerate(rows)]
types=[S for n in range(3,10) for S in c.tern(n) if len(set(S))==3 and c.liv(S)]
W=lambda ps:[(len(p),num(new(p))) for p in ps]
los=[(new(S),W(c.GAP[S,()])) for S in types]
ctxs=sorted({c.ctxo(C) for C in c.contexts()},key=lambda x:(len(x),x))
l7=[(new(x),W(c.GAP[c.S7,x])) for x in ctxs]
lst=lambda xs:'[ '+',\n    '.join('(%s, %s)'%(L(list(a)),L(b)) for a,b in xs)+']'
put('Gaps',['CheckGap','Data.Rest','Data.Wide'],"""# Words that show the gaps

`gapRows`: row `i`, field `n+4` bounds `D W (i-n) / W i` from below, `-4 ≤ n ≤ 8`. `loses` has for each word `S` with
three to nine letters, not dead, words `c` such that `S 0 c` is square-free and `0 S 0 c` is not; `losesSeven` has
such words for `1213121` and each possible end of the history before `0 1213121`.""","""def gapRows : List Nat :=
  %s

theorem gapRows_length : gapRows.length = 45 := by decide +kernel

theorem gapRows_ok : ∀ i < 45, (∀ n < 9, n ≤ i → fld (gapRows.getD i 0) (n+4) ≤ fld (wide.getD i (0, 0)).2 n) ∧
    ∀ n < 5, 1 ≤ n → fld (gapRows.getD i 0) (4-n) * fld (wide.getD (min (i+n) 44) (0, 0)).1 n ≤ D * D := by
  decide +kernel

def loses : List (List Nat × Words) :=
  %s

theorem loses_ok : loses.all (fun e =>
    loseOk D lower gapRows firstW [] e.1 e.2 (feeAt e.1.length (ofLetters e.1))) = true := by decide +kernel

/-- Every type is listed. -/
theorem loses_cover : coverOk (loses.map Prod.fst) 9 1 [(1, 2)] = true := by decide +kernel

def losesSeven : List (List Nat × Words) :=
  %s

theorem losesSeven_ok : losesSeven.all (fun e =>
    loseOk D lower gapRows firstW e.1 [1,2,1,3,1,2,1] e.2 (rowAt ctxRows e.1)) = true := by decide +kernel
"""%(L(rows).replace(',',',\n   '),lst(los),lst(l7)))
print(len(los),'types',len(l7),'contexts')

# ---- lower entries for the words U 0 E
Es=[Y for k in (1,2,3) for Y in __import__('itertools').product(range(3),repeat=k) if c.sf(Y)]
M=9;ent={}
for U in c.tern(9):
    for Y in Es:
        w=c.can(U+(O,)+Y)
        if U[-len(Y):]!=Y and w not in ent:ent[w]=min(c.low1(w,i,M) for i in range(45))-2000
ents=sorted((back(w),(num(back(w)[::-1]),len(w),v,M)) for w,v in ent.items())
def fulltrie(rs):
    pres={k[:i] for k in rs for i in range(len(k)+1)}
    f=lambda p:'.nil' if p not in pres else '(.node %d %s)'%(rs.get(p,0),' '.join(f(p+(x,)) for x in range(4)))
    return f(())
n=(len(ents)+LONG-1)//LONG;parts=[ents[i:i+n] for i in range(0,len(ents),n)]
for f in glob.glob(OUT+'/Long[0-9]*.lean'):os.remove(f)
for k,p in enumerate(parts,1):
    put('Long%d'%k,['Data.Upper'],'Lower entries for words of 11 to 13 letters, part %d of %d.'%(k,len(parts)),
      'def long%d : List (Nat × Nat × Nat × Nat) :=\n  [%s]\n\ntheorem long%d_ok : lowerOk long%d = true := by decide +kernel\n'%(k,',\n   '.join(L(x) for _,x in p),k,k))
ks=range(1,len(parts)+1)
ev=lambda m:min(c.LO[U+(O,)][0] for U in c.tern(m))
PB,G1,G2,cl=c.PB,c.G1,c.G2,c.cl
nine=ev(9)-cl(PB[11],G2)-PB[11]-10;eight=ev(8)-cl(PB[10],G2)-PB[6]-10
loss=[cl(PB[11+m],G2)+cl(PB[11-m],G1)+D//3+10 for m in (1,2,3)]
chain=lambda m:'[(1, 2)]' if m==1 else 'longer %d (%s)'%(m-1,chain(m-1))
put('Ends',['CheckGap','Data.Rest','GapData.Gaps']+['GapData.Long%d'%k for k in ks],"""# Long words

`lowerLong` has the lower entries for the words `U 0 E`, `U` with nine letters and `E` with at most three. The other
statements compare the fees for words with at least nine letters with the gaps.""","""def lowerLong : Trie :=
  %s

def longAll : List (List (Nat × Nat × Nat × Nat)) :=
  [%s]

theorem longAll_ok : ∀ l ∈ longAll, lowerOk l = true := by
  intro l hl
  simp only [longAll, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with %s
%s

theorem long_link : linkOk D (lowerLong.flat 0 0 []) longAll.flatten = true := by decide +kernel

theorem long_good : lowerLong.all (fun x n v => match Nat.beq v 0 with | true => true | false => isGood x n) 0 0 = true := by
  decide +kernel

/-- The words of eight and of nine letters over 1, 2, 3, with the number of letters plus 1. -/
def eightWords : Words := %s
def nineWords : Words := longer 8 eightWords

/-- Lower entries for all words `U 0`. -/
def eightValue : Nat := %d
def nineValue : Nat := %d

theorem eight_ok : endsOk lower 8 eightValue eightWords = true := by decide +kernel
theorem nine_ok : endsOk lower 9 nineValue nineWords = true := by decide +kernel

/-- The same less what squares cost that begin further left. -/
def eightGap : Nat := %d
def nineGap : Nat := %d

theorem one_fee : ∀ i < 45, D * oneRow.getD i 0 ≤ (if 2 ≤ i then fld (gapRows.getD i 0) 6 * nineGap else 0) ∧
    D * liveRow.getD i 0 ≤ (if 2 ≤ i then 2 * (fld (gapRows.getD i 0) 6 * nineGap) else 0) := by decide +kernel

theorem deadAll_fee : ∀ i < 45, deadAllRow.getD i 0 ≤ eightGap := by decide +kernel

/-- The square-free words with at most three letters over 1, 2, 3. -/
def endWords : Words := %s

theorem endWords_ok : (endWords.all fun e => isGood e.2 e.1 && (lets e.1 e.2).all fun a => !Nat.beq a 0) = true := by
  decide +kernel

theorem endWords_low : (endWords.all fun e => Nat.beq (low e.2 e.1) e.2) = true := by decide +kernel
theorem endWords_length : ∀ e ∈ endWords, 1 ≤ e.1 ∧ e.1 ≤ 3 := by decide +kernel
theorem endWords_nodup : endWords.Nodup := by decide +kernel

/-- What is lost for `E` with one, two, three letters. -/
def deadLoss (m : Nat) : Nat := %s.getD (m-1) D

theorem dead_ok : deadOk D lowerLong gapRows (fun i => deadRow.getD (min i 44) 0) deadLoss endWords nineWords = true := by
  decide +kernel

/-- Fees are small enough for a letter of `S`. -/
theorem live_small : ∀ i < 45, liveRow.getD i 0 ≤ 400000000 := by decide +kernel
"""%(fulltrie({b:x[2] for b,x in ents}),', '.join('long%d'%k for k in ks),' | '.join(['rfl']*len(parts)),'\n'.join('  · exact long%d_ok'%k for k in ks),
     chain(8),ev(8),ev(9),eight,nine,L([(len(Y),num(new(Y))) for Y in Es]),L(loss)))
print(len(ents),'long entries',len(parts),'modules; nineGap',nine,'eightGap',eight,'loss',loss)

# ---- the exchange table with fees
s=open(OUT+'/../FeeData/Rows.lean').read()
tab=lambda n:{tuple(a):b for a,b in ast.literal_eval(re.search(r'def %s [^\n]*:=\s*(\[.*?\])\s*(?=\n\n)'%n,s,re.S).group(1))}
kept,recv=tab('keptRows'),tab('recvRows');live=ast.literal_eval(re.search(r'def liveRow [^\n]*:=\s*(\[.*?\])',s,re.S).group(1))
cnt=[]
for f in sorted(glob.glob(OUT+'/../Data/Exchange[0-9]*.lean'),key=lambda f:int(re.findall(r'\d+',f)[-1])):
    cnt+=ast.literal_eval(re.search(r':=\s*(\[.*?\])\s*(?=\n\ntheorem)',open(f).read(),re.S).group(1))
work=[]
for n,x,y,_,_ in cnt:
    S=tuple((x>>(2*(n-1-i)))&3 for i in range(n));k=tuple(a+1 for a in c.can(S))
    fee=[a+b for a,b in zip(kept[k],recv[k])] if k in kept else live if n>8 else [0]*45;t=0
    for j in range(n,10):
        if D*c.cntup(c.can(S+(y,))[-9:],j)+fee[j-n]*c.W[j-n]>c.LO.get(c.can(S+(0,)),(0,))[0]*c.W[j]:
            t+=c.cnt(c.can(S+(y,)),j)+c.cnt(c.can(S+(0,)),j)
    work.append(t+50)
PARTS=6                                         # theorems for each file; a smaller number needs more memory
def divide(l,n):                                # first index and length of at most n parts with about the same work
    r=[];acc=0;start=l[0];lim=sum(work[i] for i in l)/n
    for i in l:
        if acc and acc+work[i]>lim*1.05 and len(r)<n-1:r.append((start,i-start));start=i;acc=0
        acc+=work[i]
    return r+[(start,l[-1]+1-start)]
def join(r,names):                              # the proof for neighbouring parts together
    if len(r)==1:return names[0]
    return 'shortPart_append %d %d %d %s <|\n    %s'%(r[0][0],r[0][1],sum(x[1] for x in r[1:]),names[0],join(r[1:],names[1:]))
for f in glob.glob(OUT+'/Short[0-9]*.lean'):os.remove(f)
put('ShortParts',['CheckGap','Data.ExchangeKeys'],'The exchange with fee, at most nine letters to come, is checked in parts.',
"""/-- The check for `n` entries of the exchange table, from number `a` on. -/
def shortPart (a n : Nat) : Bool :=
  ((exchangeAll.flatten.drop a).take n).all (shortEntry D counts lower firstW)

theorem shortPart_append (a m n : Nat) (h1 : shortPart a m = true)
    (h2 : shortPart (a+m) n = true) : shortPart a (m+n) = true := by
  unfold shortPart at *
  rw [List.take_add, List.all_append, h1, List.drop_drop, h2]
  rfl
""")
files=divide(range(len(work)),SHORT);SHORT=len(files)
for k,(a,n) in enumerate(files,1):
    r=divide(range(a,a+n),PARTS);names=['short%d_%d'%(k,i) for i in range(1,len(r)+1)]
    put('Short%d'%k,['GapData.ShortParts'],'The exchange with fee, at most nine letters to come, file %d of %d.'%(k,SHORT),
      'set_option Elab.async false -- one computation at a time, to save memory\n\n'
      +''.join('theorem %s : shortPart %d %d = true := by decide +kernel\n\n'%((x,)+y) for x,y in zip(names,r))
      +'theorem short%d_ok : shortPart %d %d = true :=\n  %s\n'%(k,a,n,join(r,names)))
put('ExchangeFee',['Data.Wide']+['GapData.Short%d'%k for k in range(1,SHORT+1)],'The margins of the exchange table cover the fees.',
"""theorem exchange_length : exchangeAll.flatten.length = %d := by decide +kernel

theorem exchange_short : exchangeAll.flatten.all (shortEntry D counts lower firstW) = true := by
  have h : shortPart 0 %d = true :=
    %s
  unfold shortPart at h
  rwa [List.drop_zero, List.take_of_length_le (Nat.le_of_eq exchange_length)] at h

theorem exchange_long_fee :
    exchangeAll.flatten.all (longEntry D fun j => (wide.getD (min j 44) (0, 0)).1) = true := by decide +kernel
"""%(len(work),len(work),join(files,['short%d_ok'%k for k in range(1,SHORT+1)])))
print('short: counts',sum(work),'files',files)
