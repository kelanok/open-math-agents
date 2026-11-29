from pathlib import Path
from subprocess import run
import sys
smoke='smoke' in sys.argv
Path('Tree.lean').write_text('''import FullBridge
/-! Emit the untrusted replay tree. -/
open SharpCheck
def children (s : FeFast.State) : List FeFast.State := Id.run do
  let (a,b,ts,h,v) := s
  let c := FeCand.C
  if c.tnum*b ≤ a*c.tden then return []
  let d := max h (a*c.tden / (c.tnum*b-a*c.tden))
  let some e := findEnd c a b ts.length v 128 (max d (2*ts.length+1)) | return []
  let n := min (c.B-1) (8*e)
  let cs := sortCands (FeCheck.successors ts d n (c.v-v))
  let ps := ts.map (fun t => parentsOf t cs)
  return (cs.takeWhile (fun (p,_,_) => p ≤ e && !(attachCut c a b v ps n (p-1) || forcesNext c a b ts.length v (p-1)))).map
    (fun (p,g,j) => (a*(p+1),b*p,TernaryCheck.update ts g p,p,v+j))
def visit : Nat → Nat → FeFast.State → IO Unit
  | 0,_,_ => throw (IO.userError "depth")
  | n+1,i,s => do
    let (a,b,ts,h,v) := s
    IO.println s!"{i} ({a},{b},[{String.intercalate "," (ts.map toString)}],{h},{v})"
    if s != FeCand.skip17 then
      for x in children s do visit n (i+1) x
def main (args : List String) := visit 96 0 (if args.isEmpty then FeCand.hard else (14120386560,7744251515,[71,37,31,13,11],71,4))
''')
with open('nodes','w') as f:run(['lean','-j1','--run','Tree.lean']+(['smoke'] if smoke else []),stdout=f,check=True)
states=[]; kids=[]; stack=[]
for line in Path('nodes').read_text().splitlines():
 depth,s=line.split(' ',1);depth=int(depth);i=len(states)
 stack=stack[:depth]
 if stack:kids[stack[-1]].append(i)
 stack.append(i);states.append(s);kids.append([])
assert len(states)==(4 if smoke else 431865)
size=[1]*len(states)
for i in reversed(range(len(states))):size[i]+=sum(size[j] for j in kids[i])
skip='(145152,85085,[17,13,11,5],17,4)'
blocks=[]
def split(i):
 if states[i]==skip:return -1
 fr=kids[i].copy()
 for _ in range(0 if smoke else 54):
  cand=[k for k in fr if states[k]!=skip]
  if not cand:break
  j=min(cand,key=size.__getitem__);fr.remove(j);fr.extend(kids[j])
 ds=[split(k) for k in fr];j=len(blocks);blocks.append((i,ds));return j
root=split(0)
def ref(i):return 'FeCand.out0' if i<0 else f'r{i}'
def state(i):return 'FeCand.skip17' if i<0 else states[blocks[i][0]]
for g in range((len(blocks)+23)//24):
 ids=range(24*g,min(24*g+24,len(blocks)))
 deps=sorted({k//24 for i in ids for k in blocks[i][1] if k>=0 and k//24<g})
 lines=([Path('Glue.lean').read_text()] if smoke else ['import Glue'])+[f'import G{k}' for k in deps]+['/-! Checked replay blocks. -/','namespace Replayed']
 for i in ids:
  ds=blocks[i][1];fr='['+','.join(map(state,ds))+']'
  conj='⟨'+','.join([*map(ref,ds),'trivial'])+'⟩' if ds else 'trivial'
  lines+=['set_option maxHeartbeats 10000000 in','set_option maxRecDepth 32768 in',f'theorem r{i} : FeSplit.RefutedP FeCand.Q FeCand.C {state(i)} := FeCand.refP (fr:={fr}) (by decide +kernel) {conj}']
 lines+=['end Replayed']
 if smoke:lines += [f'#print axioms Replayed.r{root}', '#print axioms OMA.from_replay']
 f=f'G{g}';Path(f+'.lean').write_text('\n'.join(lines)+'\n')
 run(['lean','-j1','-o',f+'.olean',f+'.lean'],check=True)
if not smoke:
 t=Path('Glue.lean').read_text().split('theorem OMA.from_replay')[1].split(') : ')[1].split(' := by')[0]
 Path('Final.lean').write_text(f'import G{root//24}\ntheorem OMA.solution : {t} := OMA.from_replay Replayed.r{root}\n#print axioms OMA.solution\n')
 run(['lean','-j1','Final.lean'],check=True)
