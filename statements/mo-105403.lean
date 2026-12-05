import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi

namespace OMA.S_mo_105403

open Finset MvPolynomial

abbrev Active {n : ℕ} (q : Fin n → ℕ) := {i : Fin n // 0 < q i}

noncomputable def remainder {n : ℕ} (q : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.onFinset univ (fun i => q i-1) (by simp)

noncomputable def routeNext {n : ℕ} (q : Fin n → ℕ) (f : Active q → Fin n) : Fin n →₀ ℕ :=
  remainder q + ∑ i : Active q, Finsupp.single (f i) 1

noncomputable def routeMass {n : ℕ} (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ)
    (f : Active q → Fin n) : ℝ :=
  ∏ i : Active q, P i.val (f i)

noncomputable def transition {n : ℕ} (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ)
    (s : Fin n →₀ ℕ) : ℝ := by
  classical
  exact ∑ f : Active q → Fin n with routeNext q f = s, routeMass q P f

noncomputable def stepPGF {n : ℕ} (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  monomial (remainder q) 1 *
    ∏ i : Active q, ∑ j : Fin n, monomial (Finsupp.single j 1) (P i.val j)

noncomputable def mean {n : ℕ} (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ)
    (j : Fin n) : ℝ :=
  ∑ f : Active q → Fin n, ((routeNext q f) j : ℝ)*routeMass q P f

/-- The synchronous update sends one walker from each occupied vertex.
The product PGF gives the conditional transition law and the conditional
mean adds the routing probabilities to the walkers that remain. -/
theorem main :
    ∀ (n : ℕ) (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ),
      (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
      (∀ s : Fin n →₀ ℕ, (stepPGF q P).coeff s = transition q P s ∧ 0 ≤ transition q P s) ∧
      (∑ f : Active q → Fin n, routeMass q P f) = 1 ∧
      (∀ j : Fin n, mean q P j = ((q j-1 : ℕ) : ℝ) + ∑ i : Active q, P i.val j) := by
  sorry

end OMA.S_mo_105403
