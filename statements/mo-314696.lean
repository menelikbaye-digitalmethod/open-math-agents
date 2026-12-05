import Mathlib

/-!
# Compact embedding between parabolic Hölder spaces

Source: https://mathoverflow.net/questions/314696

The question asks whether the inclusion from
$C^{2+\sigma,1+\sigma/2}_{x,t}$ into $C^{\sigma,\sigma/2}_{x,t}$ is compact
on an open bounded spatial interval over a finite time interval. The conclusion
states that no further condition on this rectangle is needed.
A disproof would give such a rectangle and an upper-norm-bounded sequence
with no subsequence converging in the lower norm.

Formalization notes:
* The domains are $(a,b)\times(0,T)$ with $a<b$ and $T>0$, and $0<\sigma<1$.
  Functions are represented on the ambient plane but all hypotheses and
  convergence are restricted to the open rectangle.
* Each of the three terms in the lower norm (supremum and the two separate
  Hölder seminorms) is bounded by the same constant. The seminorm bounds are
  cross multiplied, so the inequalities also hold trivially at equal points.
  Bounding each of finitely many nonnegative terms is equivalent to bounding
  their sum up to a fixed factor, both for boundedness and for convergence.
* The upper norm uses these three bounds on $u$, $u_x$, $u_{xx}$, and $u_t$,
  as in the question. The separate derivative existence conditions ensure
  that the derivatives in these bounds are genuine derivatives on the domain.
* Compactness is expressed by a convergent subsequence of each sequence
  bounded in the upper norm, with its limit in the lower space.
-/

namespace OMA.S_mo_314696

open Set

def rectangle (a b T : ℝ) : Set (ℝ × ℝ) :=
  Ioo a b ×ˢ Ioo 0 T

def holderBound (a b T α β C : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ rectangle a b T, |f p| ≤ C) ∧
  (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
    |f (x, t) - f (y, t)| ≤ C * |x - y| ^ α) ∧
  (∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T,
    |f (x, t) - f (x, s)| ≤ C * |t - s| ^ β)

noncomputable def spaceDeriv (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => f (x, p.2)) p.1

noncomputable def timeDeriv (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t => f (p.1, t)) p.2

def upperBound (a b T α β C : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ rectangle a b T,
    DifferentiableAt ℝ (fun x => f (x, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun x => spaceDeriv f (x, p.2)) p.1 ∧
    DifferentiableAt ℝ (fun t => f (p.1, t)) p.2) ∧
  holderBound a b T α β C f ∧
  holderBound a b T α β C (spaceDeriv f) ∧
  holderBound a b T α β C (spaceDeriv (spaceDeriv f)) ∧
  holderBound a b T α β C (timeDeriv f)

theorem main :
    ∀ (a b T σ : ℝ), a < b → 0 < T → 0 < σ → σ < 1 →
    ∀ (u : ℕ → ℝ × ℝ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ n, upperBound a b T σ (σ / 2) C (u n)) →
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → ℝ), StrictMono φ ∧
      (∃ D : ℝ, 0 ≤ D ∧ holderBound a b T σ (σ / 2) D v) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        holderBound a b T σ (σ / 2) ε (fun p => u (φ n) p - v p) := by
  sorry

end OMA.S_mo_314696
