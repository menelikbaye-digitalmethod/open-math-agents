import Mathlib

/-!
# Uniform L2 boundedness of an oscillatory integral operator

Source: https://mathoverflow.net/questions/254834 (asked 15 Nov 2016)

## The problem (as the source states it)

Let $\phi(t,s)$ be a real-valued function smooth away from the diagonal, and equal to $0$ on the
diagonal. Assume that $0 \le \phi(t,s) \le |t-s|$ for $t,s \in \mathbb{R}$. Let
$$T_\lambda f(t) = \int \frac{\sin(\lambda\phi(t,s))}{|t-s|} f(s)\,ds,\ \lambda \gg 1.$$
Does the uniform bound $\|T_\lambda\|_{L^2[0,1] \to L^2[0,1]} \le C$ hold for some constant $C$
independent of $\lambda$?

## Formalization notes

* Smoothness away from the diagonal is stated via `ContDiffOn ℝ (⊤ : ℕ∞) φ {p : ℝ × ℝ | p.1 ≠ p.2}`.
* `T_lam f t` on `[0, 1]` is `∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lam * φ (t, s)) / |t - s|) * f s`.
* The uniform bound for `lam ≫ 1` is stated as: there exist `C : ℝ` and `Λ : ℝ` such that for
  all `lam ≥ Λ` and all measurable square-integrable `f : ℝ → ℝ` on `[0, 1]`, the `L^2([0, 1])`
  squared norm of `T_lam f` is at most `C ^ 2` times the `L^2([0, 1])` squared norm of `f`.
-/

namespace OMA.S_mo_254834

open MeasureTheory

/-- Question: for every function `φ : ℝ × ℝ → ℝ` that is smooth off the diagonal, vanishes on the
diagonal, and satisfies `0 ≤ φ (t, s) ≤ |t - s|`, is the oscillatory integral operator with
kernel `sin (lam * φ (t, s)) / |t - s|` uniformly bounded on `L^2([0, 1])` for large `lam`? -/
theorem main :
    ∀ φ : ℝ × ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) φ {p : ℝ × ℝ | p.1 ≠ p.2} →
      (∀ t : ℝ, φ (t, t) = 0) →
      (∀ t s : ℝ, 0 ≤ φ (t, s) ∧ φ (t, s) ≤ |t - s|) →
      ∃ C : ℝ, ∃ Λ : ℝ, ∀ lam : ℝ, Λ ≤ lam →
        ∀ f : ℝ → ℝ, Measurable f → IntegrableOn (fun s => (f s) ^ 2) (Set.Icc (0 : ℝ) 1) →
          ∫ t in Set.Icc (0 : ℝ) 1,
            (∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lam * φ (t, s)) / |t - s|) * f s) ^ 2 ≤
            C ^ 2 * ∫ s in Set.Icc (0 : ℝ) 1, (f s) ^ 2 := by
  sorry

end OMA.S_mo_254834
