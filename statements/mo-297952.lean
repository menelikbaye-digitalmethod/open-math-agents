import Mathlib

/-!
# Bounded aperiodic functions from an iteration-closed class

Source: https://mathoverflow.net/questions/297952
Credit: @petepp2

Let `S` be the smallest class of functions `ℕ → ℕ` (with `0 ∈ ℕ`) containing the constants `0` and
`1`, the identity and the successor function, and closed under `(f, g, h) ↦ (n ↦ f^{g(n)}(h(n)))`.
Is there a function in `S` which is bounded but not eventually periodic? The poser suspects that
there is (and proposes a candidate).

We state the existence of such a function. `S` is defined as the intersection of all classes
containing the four basic functions and closed under the construction.
-/

namespace OMA.S_mo_297952

/-- `P` contains the basic functions and is closed under `(f, g, h) ↦ (n ↦ f^[g n] (h n))`. -/
def Closed (P : (ℕ → ℕ) → Prop) : Prop :=
  P (fun _ => 0) ∧ P (fun _ => 1) ∧ P id ∧ P Nat.succ ∧
    ∀ f g h, P f → P g → P h → P (fun n => f^[g n] (h n))

/-- `f` belongs to the class `S`. -/
def InS (f : ℕ → ℕ) : Prop := ∀ P : (ℕ → ℕ) → Prop, Closed P → P f

/-- `f` is eventually periodic. -/
def EventuallyPeriodic (f : ℕ → ℕ) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, f (n + p) = f n

/-- MathOverflow 297952: some function in `S` is bounded but not eventually periodic. -/
theorem main : ∃ f : ℕ → ℕ, InS f ∧ (∃ B, ∀ n, f n ≤ B) ∧ ¬ EventuallyPeriodic f := by
  sorry

end OMA.S_mo_297952
