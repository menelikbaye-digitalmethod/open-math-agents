import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2002_12874

/-- Vertical coordinate after the first `k` steps of a path of semilength `n`. -/
def height {n : ℕ} (steps : Fin (2 * n) → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin (2 * n), if i.val < k then (if steps i then 1 else -1) else 0

def IsDyck {n : ℕ} (steps : Fin (2 * n) → Bool) : Prop :=
  height steps (2 * n) = 0 ∧ ∀ k ≤ 2 * n, 0 ≤ height steps k

/-- A left-half step is symmetric if both its endpoints match the reflected
endpoints of the opposite step in the right half. -/
noncomputable def symmetryDegree {n : ℕ} (steps : Fin (2 * n) → Bool) : ℕ :=
  (Finset.range n |>.filter fun k =>
    height steps k = height steps (2 * n - k) ∧
    height steps (k + 1) = height steps (2 * n - (k + 1))).card

abbrev Weight := Polynomial ℚ

/-- `D(s,z)` with `s` the coefficient-ring variable and `z` the series variable. -/
noncomputable def dyckSeries : PowerSeries Weight := PowerSeries.mk fun n => by
  classical
  exact ∑ steps ∈ Finset.univ.filter (IsDyck (n := n)),
    Polynomial.X ^ symmetryDegree steps

/-- Conjecture 6.2 of Elizalde. Polynomial coefficients in `s,z` suffice
after clearing denominators in the coefficient field of any equation.
Source: https://arxiv.org/html/2002.12874 -/
theorem main :
    (∃ a : Fin 6 → Polynomial Weight,
      a 5 ≠ 0 ∧ (∀ i, (a i).natDegree ≤ 27) ∧
      (∑ i : Fin 6, (a i).toPowerSeries *
        (fun f => PowerSeries.derivative Weight f)^[i.val] dyckSeries) = 0) ∧
    ¬ ∃ p : Polynomial (Polynomial Weight),
      p ≠ 0 ∧ p.eval₂ Polynomial.coeToPowerSeries.ringHom dyckSeries = 0 := by
  sorry

end OMA.S_arxiv_2002_12874
