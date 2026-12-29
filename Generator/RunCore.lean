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

