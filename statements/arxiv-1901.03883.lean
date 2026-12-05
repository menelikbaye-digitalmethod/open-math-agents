import Mathlib

/-!
# On power bounded operators with holomorphic eigenvectors, II

Source: https://arxiv.org/abs/1901.03883 (Maria F. Gamal'), Introduction
Credit: @journeyseeker29-dotcom

Uchiyama's criterion: let T be a contraction on a Hilbert space H and let X : H → H² be a
quasiaffinity (injective, dense range) with X T = S X, where S is the unilateral shift on the
Hardy space H². Then T* X* h_λ = conj λ · X* h_λ for the reproducing kernels
h_λ(z) = 1 / (1 - conj λ z), and ‖X* h_λ‖ ≤ ‖X‖ (1 - |λ|²)^(-1/2) always. If in addition
‖X* h_λ‖ ≥ c (1 - |λ|²)^(-1/2) for some c > 0 and all λ in the open unit disc, then T is
similar to S. The paper shows this fails for power bounded operators and states that it
remains open whether the criterion generalizes to polynomially bounded operators.

Claim (positive answer to the open question): the same implication holds for every
polynomially bounded operator T.

Conventions / reading choices:
* H² is modelled isometrically by its Taylor coefficient space ℓ²(ℕ, ℂ) (`lp (fun _ => ℂ) 2`);
  S is the right shift on coefficients, and the kernel h_λ has coefficients (conj λ)^n.
* The intertwining relations X T = S X and Y T = S Y are written coefficientwise.
* ‖X* h_λ‖ = sup over ‖x‖ ≤ 1 of |⟨X x, h_λ⟩| = sup over ‖x‖ ≤ 1 of |∑ (X x)_n λ^n|;
  since c > 0 is existentially quantified, the lower bound on the supremum is equivalent to
  asking for some x in the closed unit ball attaining the bound.
* Polynomially bounded: ‖p(T)‖ ≤ C · max over |z| ≤ 1 of |p(z)| for every complex polynomial p,
  written with an arbitrary upper bound M of |p| on the closed disc.
* Similarity: a bounded linear isomorphism Y : H → H² (bounded inverse) with Y T = S Y.
-/

namespace OMA.S_arxiv_1901_03883

/-- T is polynomially bounded. -/
def PolyBounded {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : Polynomial ℂ) (M : ℝ),
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ M) → ‖Polynomial.aeval T p‖ ≤ C * M

/-- The map f satisfies f ∘ T = S ∘ f, with S the unilateral shift on coefficients. -/
def ShiftIntertwines {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (f : H → lp (fun _ : ℕ => ℂ) 2) : Prop :=
  ∀ x : H, f (T x) 0 = 0 ∧ ∀ n : ℕ, f (T x) (n + 1) = f x n

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (X : H →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
    PolyBounded T →
    Function.Injective X → DenseRange X →
    ShiftIntertwines T X →
    (∃ c : ℝ, 0 < c ∧ ∀ l : ℂ, ‖l‖ < 1 → ∃ x : H, ‖x‖ ≤ 1 ∧
      c / Real.sqrt (1 - ‖l‖ ^ 2) ≤ ‖∑' n : ℕ, X x n * l ^ n‖) →
    ∃ Y : H ≃L[ℂ] lp (fun _ : ℕ => ℂ) 2, ShiftIntertwines T Y := by
  sorry

end OMA.S_arxiv_1901_03883
