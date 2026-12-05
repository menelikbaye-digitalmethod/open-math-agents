import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic

namespace OMA.S_mo_350107

open Finset

abbrev Blocks (m k : ℕ) := Fin m → Fin k → Bool
abbrev Signature (m k : ℕ) := Fin m → Fin (k+1) × Fin (k+1)

def hamming {k : ℕ} (x y : Fin k → Bool) : ℕ :=
  (univ.filter fun i => x i ≠ y i).card

def Fits {m : ℕ} (p q : Fin m → ℕ) (a b c : ℕ) : Prop :=
  (∑ i, p i) = a ∧ (∑ i, q i) = b ∧
    (univ.filter fun i => 0 < p i).card ≤ c ∧
    (univ.filter fun i => 0 < q i).card ≤ c

noncomputable def answerCount {m k : ℕ} (x y : Blocks m k) (a b c : ℕ) : ℕ := by
  classical
  exact (univ.filter fun z : Blocks m k =>
    Fits (fun i => hamming (x i) (z i)) (fun i => hamming (y i) (z i)) a b c).card

/-- The per-block counts are flips on disagreeing and agreeing coordinates. -/
noncomputable def countFromDistances (k : ℕ) {m : ℕ} (r : Fin m → ℕ) (a b c : ℕ) : ℕ := by
  classical
  exact ∑ s : Signature m k with
    Fits (fun i => (s i).1.val + (s i).2.val)
      (fun i => r i - (s i).1.val + (s i).2.val) a b c,
    ∏ i, (r i).choose (s i).1.val * (k-r i).choose (s i).2.val

/-- A blockwise binomial count with both Hamming totals and both block bounds. -/
theorem main :
    ∀ (m k : ℕ) (x y : Blocks m k) (a b c : ℕ),
      answerCount x y a b c = countFromDistances k (fun i => hamming (x i) (y i)) a b c := by
  sorry

end OMA.S_mo_350107
