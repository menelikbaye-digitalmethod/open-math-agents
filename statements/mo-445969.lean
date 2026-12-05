import Mathlib
/-! # Dimension of a kernel of a cocycle map
https://mathoverflow.net/questions/445969

Use coefficient coordinates in the positive-composition bases. Compute reachable
syndromes one monomial at a time by union with a translate.
-/
namespace OMA.S_mo_445969
abbrev C (k n : ℕ) := {a : Fin k → Fin (n+1) // (∀ i, 0 < (a i).val) ∧ ∑ i, (a i).val = n}
def entry {k n : ℕ} (b : C (k+1) n) (a : C k n) : ZMod 2 := ∑ i : Fin k, if ∀ j : Fin k, (a.val j).val = (if j < i then (b.val j.castSucc).val else if i = j then (b.val j.castSucc).val + (b.val j.succ).val else (b.val j.succ).val) then ((b.val i.castSucc).val + (b.val i.succ).val).choose (b.val i.castSucc).val else 0
def differential (k n : ℕ) := Matrix.mulVecLin (Matrix.of (entry (k:=k) (n:=n)))
def table {A V : Type} [Add V] [Zero V] [DecidableEq V] (v : A → V) : List A → Finset V
| [] => {0}
| i :: l => let s := table v l; s ∪ s.image (fun x => v i + x)
theorem main : ∀ k n (l : List (C k n)), l.Nodup → (∀ a, a ∈ l) → Module.finrank (ZMod 2) (LinearMap.ker (differential k n)) = l.length - Nat.log 2 (table (fun a b => entry b a) l).card := by sorry
end OMA.S_mo_445969
