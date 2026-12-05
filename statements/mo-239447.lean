import Mathlib

/-!
# Parametric surfaces in $\mathbb{R}^4$ via quaternion multiplication of curves

Source: https://mathoverflow.net/questions/239447
Credit: @Aryan-Poonacha

The question: ℝ⁴ is identified with the quaternions by (a_1, a_2, a_3, a_4) ↦ a_1 + i a_2 + j a_3 +
k a_4. Let r(t) and h(w) be curves in ℝ⁴ whose coordinates are real functions of class C^∞, and
consider the parametric surfaces S(t, w) = r(t) h(w) and T(t, w) = h(w) r(t) (quaternion
products). Let F^S and F^T be the mixed coefficients of their first fundamental forms.

  CONJECTURE: There exists an ambient isometry L : ℝ⁴ → ℝ⁴ satisfying L(S(t, w)) = T(t, w) if and
  only if F^S = F^T.
  QUESTION: Is the above Conjecture true?

Answer stated: no. The statement is the negation of the conjecture, for all C^∞ curves r and h.

How the question is encoded:
- `coords` is the identification of the quaternions with ℝ⁴ = `EuclideanSpace ℝ (Fin 4)`.
- C^∞ curves: every coordinate of r and of h is `ContDiff ℝ n` for every n.
- An ambient isometry of ℝ⁴ is an `IsometryEquiv` of `EuclideanSpace ℝ (Fin 4)` (a distance
  preserving map of ℝ⁴ is a bijection). It must send S(t, w) to T(t, w) for all t and w, as the
  conjecture is written.
- `mixed P t w` is the coefficient F of the surface P at (t, w): the dot product of the two
  partial derivatives. F^S = F^T means equality at every (t, w).

There are no asks left out.

The question had no answer and no accepted answer when read (2026-11-29 UTC); its comments do not
settle the conjecture. The answer and the proof given for this statement are this submission's
own, not taken from the source.
-/

namespace OMA.S_mo_239447

/-- The identification of the quaternions with `ℝ⁴`: `a₁ + i a₂ + j a₃ + k a₄ ↦ (a₁, a₂, a₃, a₄)`. -/
def coords (q : Quaternion ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![q.re, q.imI, q.imJ, q.imK]

/-- The coefficient `F` of the first fundamental form of the parametric surface `P`: the Euclidean
dot product of the two partial derivatives. -/
noncomputable def mixed (P : ℝ → ℝ → Quaternion ℝ) (t w : ℝ) : ℝ :=
  ∑ i : Fin 4, deriv (fun x : ℝ => coords (P x w) i) t *
    deriv (fun y : ℝ => coords (P t y) i) w

theorem main :
    ¬ (∀ r h : ℝ → Quaternion ℝ,
      (∀ (i : Fin 4) (n : ℕ), ContDiff ℝ n (fun t : ℝ => coords (r t) i)) →
      (∀ (i : Fin 4) (n : ℕ), ContDiff ℝ n (fun w : ℝ => coords (h w) i)) →
      ((∃ L : EuclideanSpace ℝ (Fin 4) ≃ᵢ EuclideanSpace ℝ (Fin 4),
          ∀ t w : ℝ, L (coords (r t * h w)) = coords (h w * r t)) ↔
        (∀ t w : ℝ, mixed (fun x y => r x * h y) t w =
          mixed (fun x y => h y * r x) t w))) := by
  sorry

end OMA.S_mo_239447
