import Mathlib.Computability.PartrecCode
import Mathlib.Data.List.Sublists

/-! # Runnable kernel for graph, stage and finite table requests

This module needs only the two Mathlib imports above. RuntimeProof
checks the connection to the full geometric development.
-/
namespace NC
abbrev Instance := ℕ × List (List ℕ)

def yesCode : Instance := (4, ([0,1,2,3] : List ℕ).sublists'.filter (fun l => l.length < 4))
def noCode : Instance := (3, [[0,1],[0,2]])

def generate (b : Bool) : Instance := if b then yesCode else noCode


abbrev Graph := List (ℕ × ℕ)

def go (G : Graph) (q : ℕ) (b : Bool) : ℕ :=
  let v := G.getD q (G.length,G.length)
  bif b then v.2 else v.1

def safe (G : Graph) (q : ℕ) (L : List Bool) := L.foldl (go G) q < G.length

def prune (G : Graph) (V : List ℕ) :=
  V.filter fun q => decide (go G q false ∈ V ∨ go G q true ∈ V)

def viable (G : Graph) : ℕ → List ℕ
  | 0 => List.range G.length
  | n+1 => prune G (viable G n)

def core (G : Graph) := viable G G.length

def graphCode (G : Graph) (q : ℕ) := generate (decide (q ∈ core G))

def chooseBit (G : Graph) (q : ℕ) : Bool := decide (go G q true ∈ core G)

def walk (G : Graph) (q : ℕ) (n : ℕ) : ℕ :=
  Nat.rec q (fun _ s => go G s (chooseBit G s)) n

def route (G : Graph) (q : ℕ) (n : ℕ) := chooseBit G (walk G q n)


def passes (i t : ℕ) (L : List Bool) :=
  (Nat.Partrec.Code.evaln t ((Encodable.decode i).getD default) (Encodable.encode L)).isNone

def search (i t : ℕ) : ℕ → List Bool → Bool
  | 0, L => passes i t L
  | n+1, L => if t ≤ Encodable.encode L then true else
      passes i t L && (search i t n (L ++ [false]) || search i t n (L ++ [true]))

def survivesAt (i t : ℕ) := search i t t []
def stageCode (i t : ℕ) := generate (survivesAt i t)

def padding (b w : ℕ) := 6 * w * b + 1
def layer (b w i : ℕ) := Nat.pair i (padding b w)

def repeatWord (b h e : ℕ) (l : List ℕ) :=
  (List.range (b + (e+1)*h)).filter fun i =>
    decide ((if i < b then i else b + (i-b)%h) ∈ l)

def assemble (b h e : ℕ) (inside outside : List (List ℕ)) : Instance :=
  (b + (e+1)*h, inside ++ outside.map (repeatWord b h e))

end NC

/-! # Plain argument parser and JSON output for the checked functions -/
open NC

private def usage := "graph START [ZERO,ONE ...]  |  stage PROGRAM FUEL  |  pad BASE OUTER PROGRAM  |  assemble BASE SLOT LAYER INSIDE OUTSIDE\nEach table uses / between words and , between labels. Use - for an empty table and _ for an empty word."

private def pairArg (s : String) : Option (ℕ × ℕ) := do
  let [a,b] := s.splitOn "," | none
  return (← a.toNat?, ← b.toNat?)

private def tableArg (s : String) : Option (List (List ℕ)) :=
  if s == "-" then some [] else
    (s.splitOn "/").mapM fun w => if w == "_" then some [] else
      (w.splitOn ",").mapM String.toNat?

private def codeText (p : NC.Instance) : String :=
  s!"\"labels\":{p.1},\"words\":{p.2}"

def runRequest (args : List String) : Option String := do
  match args with
  | "graph" :: start :: edges =>
    let G ← edges.mapM pairArg
    let q ← start.toNat?
    let ok := decide (q ∈ core G)
    let bits := if ok then (List.range (2*G.length+1)).map (fun i => (route G q i).toNat) else []
    return "{" ++ s!"\"mode\":\"graph\",\"nonempty\":{ok},\"viable\":{core G},\"pathPrefix\":{bits}," ++
      codeText (graphCode G q) ++ "}"
  | ["stage",a,b] =>
    let i ← a.toNat?
    let t ← b.toNat?
    let status := if survivesAt i t then "undetermined" else "empty"
    return "{" ++ s!"\"mode\":\"stage\",\"program\":{i},\"fuel\":{t},\"status\":\"{status}\"," ++
      codeText (stageCode i t) ++ "}"
  | ["pad",a,b,c] =>
    let n ← a.toNat?
    let w ← b.toNat?
    let i ← c.toNat?
    return "{" ++ s!"\"mode\":\"pad\",\"padding\":{padding n w},\"layer\":{layer n w i}" ++ "}"
  | ["assemble",a,b,c,x,y] =>
    let n ← a.toNat?
    let h ← b.toNat?
    let e ← c.toNat?
    let I ← tableArg x
    let W ← tableArg y
    guard (I.all fun l => l.all (fun i => i < n+(e+1)*h))
    guard (W.all fun l => l.all (fun i => i < n+h))
    return "{\"mode\":\"assemble\"," ++ codeText (assemble n h e I W) ++ "}"
  | _ => none

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  match runRequest args with
  | some s =>
    IO.println s
    return 0
  | none =>
    IO.eprintln usage
    return 2

