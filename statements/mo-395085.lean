import Mathlib

/-!
# MathOverflow 395085
Source: https://mathoverflow.net/questions/395085
Credit: @ruben-deev

The question assigns zero lower limits to the iterated integrals. We use the
ordinary improper-integral interpretation, with no subtraction at the pole.
For each order and permutation the integrand is real; the complex factor is
applied when forming the Magnus series. A common positive cutoff is used
before passing to zero. Already the first coefficient obstructs existence.
-/

open Filter MeasureTheory
open scoped Topology BigOperators

namespace OMA.S_mo_395085

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def kernel (z : ℝ) : Mat := fun i j =>
  if i = 0 ∧ j = 1 then 1 / z
  else if i = 1 ∧ j = 0 then 1 / (2 * (z - 1)^2) else 0

noncomputable def simplex (a : ℝ) :
    (n : ℕ) → ℝ → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | n + 1, b, f => ∫ t in a..b, simplex a n t (fun ts => f (Fin.cons t ts))

noncomputable def cutoff {n : ℕ} (a z : ℝ) (σ : Equiv.Perm (Fin n)) : Mat :=
  fun i j => simplex a n z (fun ts =>
    (List.ofFn (fun k : Fin n => kernel (ts (σ k)))).prod i j)

def descents {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun ij : Fin n × Fin n =>
    ij.2.val = ij.1.val + 1 ∧ σ ij.2 < σ ij.1)).card

noncomputable def weight {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℂ :=
  (-Complex.I / (Real.sqrt 2 : ℂ)) ^ n * (-1 : ℂ) ^ descents σ /
    ((n : ℂ) * (Nat.choose (n - 1) (descents σ) : ℂ))

def HasOrdinarySum (z : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ M : (r : ℕ) → Equiv.Perm (Fin (r + 1)) → Mat,
    (∀ r σ i j, Tendsto (fun a => cutoff a z σ i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (M r σ i j))) ∧
    ∀ i j, HasSum (fun r : ℕ => ∑ σ : Equiv.Perm (Fin (r + 1)),
      weight σ * (M r σ i j : ℂ)) (S i j)

theorem main : ∀ z : ℝ, 0 < z → z < 1 → ¬ ∃ S, HasOrdinarySum z S := by
  sorry

end OMA.S_mo_395085
