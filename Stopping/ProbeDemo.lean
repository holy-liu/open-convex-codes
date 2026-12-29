import PrefixShift

/-! A small executable interface to the checked finite node predicates. -/
namespace ProbeDemo

def bits (s : String) : Option (List Bool) :=
  if s = "_" then some [] else
    s.toList.mapM fun c =>
      if c = '0' then some false else if c = '1' then some true else none

def parse (args : List String) : Option Bool := do
  match args with
  | ["delay",i,k,x] =>
    return DelayedTree.node (← i.toNat?) (← k.toNat?) (← bits x)
  | ["tag",i,w,x] =>
    return PrefixShift.check (← bits w) (← i.toNat?) (← bits x)
  | _ => none

def checkArgs (args : List String) : IO UInt32 := do
  match parse args with
  | some b =>
    IO.println (if b then "accepted node" else "rejected node")
    return 0
  | none =>
    IO.eprintln "Use delay PROGRAM K BITS or tag PROGRAM MARKER BITS. Write _ for the empty string."
    return 2

end ProbeDemo

def main (args : List String) : IO UInt32 := do
  if args == ["demo"] then
    let p := toString (RealDec.packN Nat.Partrec.Code.zero)
    for xs in [["delay",p,"2","11"], ["delay",p,"2","111"],
      ["tag",p,"0000","11"], ["tag",p,"0000","1111"],
      ["tag",p,"0000","0000"], ["tag",p,"0000","00001"]] do
      IO.print (String.intercalate " " xs ++ "  ")
      let code ← ProbeDemo.checkArgs xs
      if code != 0 then return code
    return 0
  ProbeDemo.checkArgs args
