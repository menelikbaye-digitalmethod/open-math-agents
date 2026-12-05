import Mathlib

open scoped BigOperators NNReal Matrix.Norms.Operator
open Matrix NormedSpace MeasureTheory ProbabilityTheory

namespace OMA.S_mo_266038

variable {I : Type}

noncomputable def exitRate [Fintype I] [DecidableEq I] (k : Matrix I I ℝ) (i : I) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, k i j

noncomputable def jumpAction (k : Matrix I I ℝ) (i j : I) : ℝ :=
  Real.log (k i j) - Real.log (k j i)

noncomputable def clockTransition [Fintype I] [DecidableEq I] (k : Matrix I I ℝ)
    (Λ : ℝ) : Matrix I I ℝ :=
  fun i j ↦ if i = j then 1 - exitRate k i / Λ else k i j / Λ

noncomputable def action [DecidableEq I] (w : I → I → ℝ) (i j : I) : ℝ :=
  if i = j then 0 else w i j

noncomputable def tiltedStep [DecidableEq I] (P : Matrix I I ℝ) (w : I → I → ℝ)
    (lam : ℝ) : Matrix I I ℝ :=
  fun i j ↦ P i j * Real.exp (-lam * action w i j)

noncomputable def tiltedGenerator [Fintype I] [DecidableEq I] (k : Matrix I I ℝ)
    (w : I → I → ℝ) (lam : ℝ) : Matrix I I ℝ :=
  fun i j ↦ if i = j then -exitRate k i else k i j * Real.exp (-lam * w i j)

noncomputable def pathProbability (P : Matrix I I ℝ) : (n : ℕ) → I → (Fin n → I) → ℝ
  | 0, _, _ => 1
  | n+1, i, s => P i (s 0) * pathProbability P n (s 0) (Fin.tail s)

noncomputable def pathAction (w : I → I → ℝ) : (n : ℕ) → I → (Fin n → I) → ℝ
  | 0, _, _ => 0
  | n+1, i, s => w i (s 0) + pathAction w n (s 0) (Fin.tail s)

def terminal : (n : ℕ) → I → (Fin n → I) → I
  | 0, i, _ => i
  | n+1, _, s => terminal n (s 0) (Fin.tail s)

noncomputable def stepExpectation [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)
    (w : I → I → ℝ) (lam : ℝ) (f : I → ℝ) (n : ℕ) (i : I) : ℝ :=
  ∑ s : Fin n → I, pathProbability P n i s * Real.exp (-lam * pathAction (action w) n i s) *
    f (terminal n i s)

noncomputable def pathExpectation [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)
    (w : I → I → ℝ) (lam : ℝ) (f : I → ℝ) (r : ℝ≥0) : I → ℝ :=
  ∫ n, stepExpectation P w lam f n ∂(poissonMeasure r)

theorem main : ∀ {I : Type} [Fintype I] [DecidableEq I]
    (k : Matrix I I ℝ) (w : I → I → ℝ) (lam : ℝ) (Λ : ℝ≥0),
    (∀ i j, i ≠ j → 0 ≤ k i j) → 0 < Λ → (∀ i, exitRate k i ≤ Λ) →
    (∀ i j, 0 ≤ clockTransition k Λ i j) ∧
    (∀ i, ∑ j, clockTransition k Λ i j = 1) ∧
    (∀ n i, ∑ s : Fin n → I, pathProbability (clockTransition k Λ) n i s = 1) ∧
    (∀ (f : I → ℝ) n,
      stepExpectation (clockTransition k Λ) w lam f n =
        (tiltedStep (clockTransition k Λ) w lam)^n *ᵥ f) ∧
    (∀ (f : I → ℝ) (t : ℝ≥0),
      Integrable (stepExpectation (clockTransition k Λ) w lam f) (poissonMeasure (Λ*t)) ∧
      pathExpectation (clockTransition k Λ) w lam f (Λ*t) =
        exp ((t : ℝ) • tiltedGenerator k w lam) *ᵥ f) ∧
    (∀ (f : I → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ exp (s • tiltedGenerator k w lam) *ᵥ f)
        (tiltedGenerator k w lam *ᵥ (exp (t • tiltedGenerator k w lam) *ᵥ f)) t) ∧
    (∀ (g : I → ℝ) i,
      (tiltedGenerator k w lam *ᵥ g) i =
        ∑ j ∈ Finset.univ.erase i,
          (k i j * Real.exp (-lam*w i j) * g j - k i j * g i)) ∧
    (∀ f : I → ℝ, pathExpectation (clockTransition k Λ) w lam f 0 = f) := by
  sorry

end OMA.S_mo_266038

