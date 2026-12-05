import OMAStatements.S_mo_125751
import Mathlib
namespace OMA.S_mo_125751
private def pairings : Nat → List Nat → List (List (Nat × Nat))
| 0, _ => [[]]
| _+1, [] => [[]]
| n+1, a::xs => xs.flatMap fun b => (pairings n (xs.erase b)).map ((a,b) :: ·)
private def diagrams (k : Nat) := (pairings k (List.range (2*k))).map fun p => (List.range (2*k)).map fun i => ((p ++ p.map Prod.swap).lookup i).getD 0
private def maskD (k : Nat) (d : List Nat) := (List.finRange 5).foldl (fun m i => if Holds k d i then m + 2^i.val else m) 0
private def searchTable : List (Nat × List Nat × List Nat) := Id.run do
  let mut t := Array.replicate 32 (0,[],[])
  for k in [3,4,5,6] do
    let ds := (diagrams k).map fun d => (d,maskD k d)
    for (u,mu) in ds do
      for (l,ml) in ds do
        let both := mu &&& ml
        let mut needed := false
        for s in [1:31] do
          if t[s]!.1 == 0 && (s &&& both) == s then needed := true
        if needed then
          let out := maskD k (compose k u l)
          for s in [1:31] do
            if t[s]!.1 == 0 && (s &&& both) == s && (s &&& out) != s then t := t.set! s (k,u,l)
          if (List.range 30).all (fun i => t[i+1]!.1 != 0) then return t.toList
  return t.toList
private def tbl : List (Nat × List Nat × List Nat) := eval% searchTable
private def idx (s : Finset (Fin 5)) := (List.finRange 5).foldl (fun m i => if i ∈ s then m + 2^i.val else m) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert : ∀ s : Finset (Fin 5), s.Nonempty → s ≠ Finset.univ →
  let w := tbl[idx s]!
  IsMatching w.1 w.2.1 = true ∧ IsMatching w.1 w.2.2 = true ∧ (∀ c ∈ s, Holds w.1 w.2.1 c = true ∧ Holds w.1 w.2.2 c = true) ∧ ∃ c ∈ s, Holds w.1 (compose w.1 w.2.1 w.2.2) c = false := by decide +kernel
end OMA.S_mo_125751
open OMA.S_mo_125751 in
theorem OMA.solution : type_of% @OMA.S_mo_125751.main := by
  intro s hs hn
  exact ⟨_,_,_,cert s hs hn⟩