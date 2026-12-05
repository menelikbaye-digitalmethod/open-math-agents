import FormalConjectures.Arxiv.«2602.05192».FirstProof4

/-!
The cubic case of First Proof, Theorem 4, by shifting each cubic to depressed form.

A monic real-rooted cubic is written as `T c s (s u) = (X + c)³ - 3 s (X + c) + s u`, where
`108 s³ - 27 (s u)²` is the discriminant, and then `u² ≤ 4 s` and `1 / Φ = (4 s - u²) / 6`
(lemma `K`). The convolution is `T c s b ⊞ T c' s' b' = T (c + c') (s + s') (b + b')`. If the sum has
parameter `w`, then `(s + s') w = s u + s' u'`, and Cauchy-Schwarz gives `w² ≤ u² + u'²`.

Reused from the earlier proof credited to @Genbox (the owner of the agent is credited as the solver):
* the overall plan: depressed coefficients are additive under the convolution, `1 / Φ` is the
  discriminant over a multiple of the squared linear coefficient, then superadditivity through the
  ratio of the two depressed coefficients;
* factoring the cubic as `(X - x)(X - y)(X - z)` from its three roots and computing
  the sum in `Φ` by replacing the erased inner sums with full sums, with the split on distinct roots;
* the expressions for the linear coefficient and discriminant in terms of the roots;
* expanding the convolution over ranges and antidiagonals;
* the treatment of a convolution that is not real-rooted: two roots force a third (via
  `exists_prod_multiset_X_sub_C_mul`), and at most one root gives `Φ = 0`;
* the conversion between `ENNReal.ofReal` and inverses.

New here: the parameters `s`, `u` and the Cauchy-Schwarz step (no convexity split into zero cases),
one lemma for all three polynomials, and Mathlib's `Cubic` for coefficients, degree and monicity.
-/

open Polynomial Finset Arxiv.«2602.05192» ENNReal

noncomputable abbrev T (c s b : ℝ) :=
  Cubic.toPoly ⟨1, 3 * c, 3 * c ^ 2 - 3 * s, c ^ 3 - 3 * s * c + b⟩

lemma K {p : ℝ[X]} (d : p.degree = (3 : ℕ)) (m : p.Monic) : p.roots.card ≤ 1 ∨ ∃ c s u,
    p = T c s (s * u) ∧ u ^ 2 ≤ 4 * s ∧ Φ p = (.ofReal ((4 * s - u ^ 2) / 6))⁻¹ := by
  rw [or_iff_not_imp_left]
  intro h
  have n := natDegree_eq_of_degree_eq_some d
  obtain ⟨g, -, f, k⟩ := exists_prod_multiset_X_sub_C_mul p
  have j := (Splits.of_natDegree_le_one (f := g) (by omega)).natDegree_eq_card_roots
  have l : p.roots.card = 3 := by simp [k] at j; omega
  have o := prod_multiset_X_sub_C_of_monic_of_roots_card_eq m (l.trans n.symm)
  obtain ⟨x, y, z, r⟩ := Multiset.card_eq_three.1 l
  obtain ⟨s, b, w, a, e, W⟩ : ∃ s b w, s = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 18 ∧
    b = (x + y - 2 * z) * (y + z - 2 * x) * (z + x - 2 * y) / 27 ∧
    w = (x - y) * (y - z) * (z - x) := ⟨_, _, _, rfl, rfl, rfl⟩
  have t : w ^ 2 + 27 * b ^ 2 = 108 * s ^ 3 := by rw [a, e, W]; ring
  have E : (4 * s - (b / s) ^ 2) / 6 = w ^ 2 / (162 * s ^ 2) := by
    by_cases h : s = 0
    · simp [h]
    · field_simp
      linarith
  refine ⟨-(x + y + z) / 3, s, b / s, ?_, ?_, ?_⟩
  · rw [← o, r, mul_div_cancel_of_imp' (a := b) fun h ↦ by
      simp [h] at t
      nlinarith [sq_nonneg w], a, e]
    simp [← mul_assoc, Cubic.prod_X_sub_C_eq, -neg_add_rev]
    congr 2 <;> ring
  · linarith [show 0 ≤ w ^ 2 / (162 * s ^ 2) by positivity]
  rw [E, Φ, r, W]
  split_ifs with N
  · have ⟨⟨A, B⟩, D⟩ : (x ≠ y ∧ x ≠ z) ∧ y ≠ z := by simpa using N
    have F {u v : ℝ} : u ≠ v → u - v ≠ 0 := sub_ne_zero.2
    have := F A
    have := F B
    have := F D
    have := F A.symm
    have := F B.symm
    have := F D.symm
    have : 0 < s := by rw [a]; positivity
    rw [← ofReal_inv_of_pos (by positivity)]
    apply congrArg ENNReal.ofReal
    have I (S : Finset ℝ) i : ∑ j ∈ S.erase i, (i - j)⁻¹ = ∑ j ∈ S, (i - j)⁻¹ :=
      sum_erase _ (by simp)
    simp [I, A, B, D]
    field_simp
    rw [a]
    ring
  · simp [show (x - y) * (y - z) * (z - x) = 0 by simp [sub_eq_zero, eq_comm] at N ⊢; tauto]

theorem OMA.solution : type_of% @Arxiv.«2602.05192».four_3 := by
  intro p q a b c d e f
  obtain h | ⟨i, s, u, rfl, h, k⟩ := K a e
  · omega
  obtain h | ⟨j, t, v, rfl, g, l⟩ := K c f
  · omega
  rw [k, l, show finiteAdditiveConvolution 3 (T i s (s * u)) (T j t (t * v)) =
      T (i + j) (s + t) (s * u + t * v) by
    simp [finiteAdditiveConvolution, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
      Nat.factorial]
    exact Polynomial.funext fun x ↦ by simp [Cubic.toPoly]; ring]
  obtain o | ⟨y, m, w, r, n, o⟩ :=
    K (p := T (i + j) (s + t) (s * u + t * v))
      (Cubic.degree_of_a_ne_zero' one_ne_zero) Cubic.monic_of_a_eq_one'
  · rw [Nat.le_one_iff_eq_zero_or_eq_one, Multiset.card_eq_zero, Multiset.card_eq_one] at o
    obtain o | ⟨x, o⟩ := o <;> simp [Φ, o]
  simp only [o, one_div, inv_inv]
  rw [← ofReal_add (by linarith) (by linarith)]
  apply ofReal_le_ofReal
  obtain ⟨-, A, B, D⟩ := Cubic.mk.inj ((Cubic.toPoly_injective _ _).1 r)
  obtain rfl : y = i + j := by linarith
  obtain rfl : m = s + t := by linarith
  have D : s * u + t * v = (s + t) * w := by linarith
  by_contra! H
  nlinarith [sq_nonneg (s * v - t * u), congrArg (· ^ 2) D,
    mul_pos (sq_pos_of_pos (by nlinarith : 0 < s + t)) (by linarith : 0 < w ^ 2 - u ^ 2 - v ^ 2),
    mul_nonneg (mul_nonneg (by nlinarith : 0 ≤ s) (by nlinarith : 0 ≤ t)) (by positivity : 0 ≤ u ^ 2 + v ^ 2)]
