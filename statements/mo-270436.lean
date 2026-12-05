import Mathlib
/-! # For which groups is (non-)left orderability decidable?
https://mathoverflow.net/questions/270436

Use any effective enumeration of words (with repetitions), `w` giving their values.
At stage n test all comparison tables on the first n entries. The table test uses
only word equality and group operations; in particular it works on representative words
with equality supplied by the word algorithm.
-/
namespace OMA.S_mo_270436
variable {G : Type} [Group G]
def Good (w : ℕ → G) (n : ℕ) (r : Fin n → Fin n → Bool) : Prop :=
  (∀ i j : Fin n, (r i j = true ∧ r j i = true) ↔ w i = w j) ∧
  (∀ i j : Fin n, r i j = true ∨ r j i = true) ∧
  (∀ i j k : Fin n, r i j = true → r j k = true → r i k = true) ∧
  (∀ i j k l : Fin n, (w i)⁻¹ * w j = (w k)⁻¹ * w l → r i j = r k l)
instance [DecidableEq G] (w : ℕ → G) (n : ℕ) (r : Fin n → Fin n → Bool) : Decidable (Good w n r) := by unfold Good; infer_instance
def rejects [DecidableEq G] (w : ℕ → G) (n : ℕ) : Bool := decide (¬ ∃ r, Good w n r)
def LO (G : Type) [Group G] := ∃ o : LinearOrder G, ∀ a b c : G, o.le b c → o.le (a*b) (a*c)
theorem main : ∀ {G : Type} [Group G] [DecidableEq G] (w : ℕ → G), Function.Surjective w → (¬ LO G ↔ ∃ n, rejects w n = true) := by sorry
end OMA.S_mo_270436
