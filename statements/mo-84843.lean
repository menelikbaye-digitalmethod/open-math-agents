import Mathlib

/-! # Questions on a Certain Branched Cover of the Two-sphere
https://mathoverflow.net/questions/84843

We use the branch-cycle description of compact covers of the Riemann sphere
(Riemann existence theorem). Four positively oriented puncture loops have
product one. Transitivity means that no proper nonempty subset of sheets is
invariant. Filling in a puncture adds one point per cycle, including fixed
points. Thus the Euler characteristic is -2n plus the four cycle counts.
-/
namespace OMA.S_mo_84843

/-- Number of cycles, counting each by its least sheet. The first n iterates
visit the entire cycle of any sheet. -/
def fibers {n : ℕ} (s : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun x : Fin n => ∀ k : Fin n, x ≤ (s ^ k.val) x)).card

/-- Monodromy is transitive precisely when there is no nontrivial invariant subset. -/
def connected {n : ℕ} (s : Fin 4 → Equiv.Perm (Fin n)) : Prop :=
  ∀ t : Finset (Fin n), (∀ i x, x ∈ t → s i x ∈ t) → t = ∅ ∨ t = Finset.univ

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (s : Fin 4 → Equiv.Perm (Fin n)),
    s 0 * s 1 * s 2 * s 3 = 1 → (∀ i, s i ≠ 1) → connected s →
    ∀ g : ℕ, 2 - 2 * (g : ℤ) = -2 * (n : ℤ) + ∑ i, (fibers (s i) : ℤ) →
      g = n - 1 := by sorry

end OMA.S_mo_84843
