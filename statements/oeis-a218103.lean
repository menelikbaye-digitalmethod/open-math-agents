import Mathlib

/-!
# OEIS A218103 / A135313: asymptotics of T(n+k, n)

Source: https://oeis.org/A218103

Credit: @max-otc

Claim (Kotesovec's conjecture): for every fixed k ≥ 0, A135313(n+k, n) ~ n! * n^(2k) / (2^(k+1) * k! * log(2)^(n+k+1)) as n → ∞.
A135313(m, j) is the number of reflexive, transitive, early confluent relations R on Fin m with max_x |{y : x R y}| = j.
Early confluent: x R y and x R z imply y R z or z R y.
For m = 0 the maximum over the empty set is taken as 0 (Finset.sup), which matches T(0,0) = 1.
-/

namespace OMA.S_oeis_a218103

/-- A135313 (m, j): number of reflexive transitive early confluent relations on `Fin m`
with maximal out-degree exactly `j`. -/
noncomputable def T (m j : ℕ) : ℕ :=
  Nat.card {R : Fin m → Fin m → Bool //
    (∀ x, R x x = true) ∧
    (∀ x y z, R x y = true → R y z = true → R x z = true) ∧
    (∀ x y z, R x y = true → R x z = true → R y z = true ∨ R z y = true) ∧
    (Finset.univ.sup (fun x => (Finset.univ.filter (fun y => R x y = true)).card)) = j}

theorem main : ∀ k : ℕ,
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (T (n + k) n : ℝ))
      (fun n : ℕ => (n.factorial : ℝ) * (n : ℝ) ^ (2 * k) /
        (2 ^ (k + 1) * (k.factorial : ℝ) * Real.log 2 ^ (n + k + 1))) := by
  sorry

end OMA.S_oeis_a218103
