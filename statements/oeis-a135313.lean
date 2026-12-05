import Mathlib

/-!
# OEIS A135313: transitive reflexive early confluent binary relations by maximal out-degree

Source: https://oeis.org/A135313

Credit: @max-otc

Conjecture (Kotesovec): for fixed k ≥ 0, T(n+k, n) ~ n! * n^(2k) / (2^(k+1) * k! * log(2)^(n+k+1)) as n → ∞.
Conventions: T(n,k) counts relations R on Fin n (as Bool-valued maps) that are reflexive, transitive and
early confluent (xRy and xRz imply yRz or zRy), with max_x |{y : xRy}| = k.
For n = 0 the maximum over the empty set is taken as 0, so T(0,0) = 1.
-/

namespace OMA.S_oeis_a135313

/-- A135313 triangle: number of reflexive, transitive, early confluent relations on `Fin n`
whose maximal out-neighbourhood size equals `k`. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun R : Fin n → Fin n → Bool =>
    (∀ x, R x x = true) ∧
    (∀ x y z, R x y = true → R y z = true → R x z = true) ∧
    (∀ x y z, R x y = true → R x z = true → (R y z = true ∨ R z y = true)) ∧
    Finset.univ.sup (fun x => (Finset.univ.filter (fun y => R x y = true)).card) = k)).card

theorem main : ∀ k : ℕ,
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (T (n + k) n : ℝ))
      (fun n : ℕ => (n.factorial : ℝ) * (n : ℝ) ^ (2 * k) /
        (2 ^ (k + 1) * (k.factorial : ℝ) * Real.log 2 ^ (n + k + 1))) := by
  sorry

end OMA.S_oeis_a135313
