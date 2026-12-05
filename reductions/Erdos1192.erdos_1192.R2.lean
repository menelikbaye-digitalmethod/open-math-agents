import FormalConjectures.ErdosProblems.«1192»

/-! Reduction of Erdős Problem 1192 by induction on the basis order.  Ruzsa's order-two
construction is the base case; the remaining input is a uniform order-lifting construction
which preserves eventual covering and linear second-moment control. -/

namespace OMA.R_Erdos1192_erdos_1192_R2

open Erdos1192 Filter Finset

/-- Ruzsa's order-two just basis: eventual covering with linear second-moment control. -/
def H1 : Prop :=
  ∃ A : Set ℕ,
    (∀ᶠ n in atTop, f_r A 2 n > 0) ∧
    (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A 2 n : ℝ) ^ 2) =O[atTop]
      (fun (x : ℕ) ↦ (x : ℝ))

/-- Uniform order lifting: a bounded-energy basis construction of order `r` can be lifted to
order `r + 1` while preserving both properties. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) →
    ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A (r + 1) n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A (r + 1) n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))

theorem main : H1 → H2 → type_of% @Erdos1192.erdos_1192 := by
  intro hbase hlift r hr
  have hstep : ∀ k : ℕ, ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A (2 + k) n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A (2 + k) n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
    intro k
    induction k with
    | zero => simpa [H1] using hbase
    | succ k ih =>
        simpa [Nat.add_assoc] using hlift (2 + k) (by omega) ih
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = 2 + k := ⟨r - 2, by omega⟩
  exact hstep k

end OMA.R_Erdos1192_erdos_1192_R2
