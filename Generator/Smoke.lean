import Run

/-! Regression cases for the command-line parser and checked kernel. -/

open NC

private def cases : List (List String) :=
  [["graph","0","1,3","3,1"],["graph","0","1,1","2,2"],
   ["graph","0"],["graph","1","0,0"],["graph","0","0,0"],
   ["stage","0","0"],["stage","0","1"],["stage","11","40"],
   ["stage","10","1"],["stage","10","8"],["pad","2","4","3"],
   ["assemble","2","2","2","_/1,5","0,2/3"],["assemble","2","0","0","-","_/0,1"]]

#eval show IO Unit from do
  for a in cases do
    match runRequest a with
    | some txt => IO.println txt
    | none => throw (IO.userError "invalid smoke input")
  for a in [["graph","x"],["graph","0","3"],["stage","-1","0"],
      ["assemble","1","2","3","9","-"],["assemble","1","2","3","-","3"]] do
    if (runRequest a).isSome then throw (IO.userError "input should be rejected")
  for i in List.range 72 do
    for t in List.range 7 do
      IO.println s!"{i} {t} {survivesAt i t}"

