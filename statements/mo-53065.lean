import Mathlib

/-!
# A question about how polynomials simplify under substitution

Source: https://mathoverflow.net/questions/53065
Credit: @pankajarm

What is stated:
The named special case explicitly asked by the author: for any complex number r that is
transcendental over Q, setting f_1(t) = t and f_2(t) = sqrt(2) * t + r in C[t], the additive
subgroup M_k of Z[x_1, x_2] consisting of all integer polynomials h whose composition
h(f_1(t), f_2(t)) has t-degree at most k is finitely generated as an abelian group for every
natural number k.

Reading choices:
Transcendental means Transcendental Q r (not algebraic over Q). The polynomial ring Z[x_1, x_2]
is MvPolynomial (Fin 2) Z, substitution into C[t] is MvPolynomial.eval2 with the canonical
integer cast into Polynomial C, and the t-degree bound is natDegree <= k (which agrees with
degree <= k for all k : N, including the zero polynomial). Finite generation of M_k as an
abelian group is AddSubgroup.FG.

Asks left out:
The general question for arbitrary polynomials f_1, ..., f_n in C[t] assuming only that M_0
consists of constants, and the general algorithmic degree-bound question (Question 2).

How it is settled:
Proved by changing variables to u, v via P(u, v) = h(u + v, sqrt(2)*(u - v)) in Z[sqrt(2)][u, v].
Substituting u = t + (sqrt(2)/4)*r and v = -(sqrt(2)/4)*r recovers h(t, sqrt(2)*t + r), so
transcendence of r over Q forces the u-degree of P to be at most k. Galois conjugation
(sqrt(2) -> -sqrt(2)) swaps u and v while fixing P, so the v-degree of P is also at most k.
Inverting the linear change of variables shows every h in M_k has total degree at most 2*k, so
M_k lies in a finitely generated free Z-module and is finitely generated since Z is Noetherian.
-/

namespace OMA.S_mo_53065

noncomputable def M_k (r : ℂ) (k : ℕ) : AddSubgroup (MvPolynomial (Fin 2) ℤ) where
  carrier := { h |
    (MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℂ))
      ![Polynomial.X, Polynomial.C ((Real.sqrt 2 : ℝ) : ℂ) * Polynomial.X + Polynomial.C r]
      h).natDegree ≤ k }
  zero_mem' := by
    show Polynomial.natDegree (MvPolynomial.eval₂ _ _ 0) ≤ k
    rw [MvPolynomial.eval₂_zero]
    simp
  add_mem' := by
    intro a b ha hb
    change Polynomial.natDegree (MvPolynomial.eval₂ _ _ a) ≤ k at ha
    change Polynomial.natDegree (MvPolynomial.eval₂ _ _ b) ≤ k at hb
    show Polynomial.natDegree (MvPolynomial.eval₂ _ _ (a + b)) ≤ k
    rw [MvPolynomial.eval₂_add]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le ha hb)
  neg_mem' := by
    intro a ha
    change Polynomial.natDegree (MvPolynomial.eval₂ _ _ a) ≤ k at ha
    show Polynomial.natDegree (MvPolynomial.eval₂ _ _ (-a)) ≤ k
    rw [MvPolynomial.eval₂_neg, Polynomial.natDegree_neg]
    exact ha

theorem main :
    ∀ (r : ℂ), Transcendental ℚ r → ∀ k : ℕ, (M_k r k).FG := by
  sorry

end OMA.S_mo_53065
