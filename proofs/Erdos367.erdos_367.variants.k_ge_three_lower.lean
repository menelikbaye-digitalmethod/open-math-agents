import FormalConjectures.ErdosProblems.«367»

/-! Reused from the incumbent proof (credited there to @philipsaint): the Pell construction
`u² = 2v² + 1`, `n = v(6v+4u)`, `n + 1 = (u+2v)²`, `n + 2 = 2(u+v)²`; the starting solution `(3, 2)`,
the doubling of Pell solutions, the growing power of two dividing `v`, the linear-in-the-exponent bound
on the logarithm via `log x ≤ x - 1`, the lemma `d² ∣ m → d² ≤ B₂(m)` proved by comparing filtered prime
exponents term by term, and the final combination of the three bounds with `nlinarith`.

Changes: the lemma is a direct termwise product comparison over the support of `m`. The explicit sequence
is replaced by an existential statement proved by recursion, which doubles twice per step, so that `d²`
(with `d` doubling) divides `v`; this removes the parity argument, the powers of two and the separate size
estimates. The invariant `log ((u+2v)²) ≤ 48 d²` is carried directly, with the step following
from a polynomial inequality with nonnegative coefficients. -/

open Finset Real Erdos367

lemma b {m d : ℕ} (i : m ≠ 0) (h : d ^ 2 ∣ m) : d ^ 2 ≤ B 2 m := by
  have j := ne_zero_of_dvd_ne_zero i h
  have t := (Nat.factorization_le_iff_dvd j i).2 h
  refine (Nat.prod_factorization_pow_eq_self j).ge.trans ?_
  rw [B, prod_filter, Finsupp.prod_of_support_subset _ (Finsupp.support_mono t) _ (by simp)]
  refine prod_le_prod' fun p q => ?_
  have := t p
  split_ifs
  · exact Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors q) this
  · simp [show d.factorization p = 0 by simp at *; omega]

theorem OMA.solution : type_of% @Erdos367.erdos_367.variants.k_ge_three_lower := by
  refine ⟨1 / 96, by simp, Filter.frequently_atTop.2 fun a => ?_⟩
  have ⟨d, u, v, h, g, e, l⟩ : ∃ d u v : ℕ, a < v ∧ d ^ 2 ∣ v ∧ (u + 1) ^ 2 = 2 * v ^ 2 + 1 ∧
      log ((u + 1 + 2 * v) ^ 2) ≤ 48 * d ^ 2 :=
    a.rec ⟨1, 2, 2, by simp, by simp, by simp, (log_le_sub_one_of_pos (by positivity)).trans (by norm_num)⟩
      fun a ⟨d, u, v, h, g, e, l⟩ =>
        ⟨2 * d, 16 * (u + 1) ^ 2 * v ^ 2, 2 ^ 2 * v * ((u + 1) * (4 * v ^ 2 + 1)), by grind,
          mul_pow 2 d 2 ▸ (mul_dvd_mul_left _ g).mul_right _, by grind,
          (log_le_log (by positivity) (sub_nonneg.1 (by push_cast; ring_nf; positivity) :
            _ ≤ ((u + 1 + 2 * v : ℝ) ^ 2) ^ 4)).trans (by rw [log_pow]; push_cast; linarith)⟩
  let n := v * (6 * v + 4 * (u + 1))
  have E : (u + 1 + 2 * v) ^ 2 = n + 1 := by grind
  have F : (u + 1 + v) ^ 2 * 2 = n + 2 := by grind
  have k : a < n := by grind
  have P := Nat.mul_le_mul_right 2 (mul_le_mul' (mul_le_mul' (b k.pos.ne' (g.mul_right _))
    (b (by simp) E.dvd)) (b (by simp) (Dvd.intro _ F)))
  rw [E, mul_assoc, F] at P
  refine ⟨n, k.le, ?_⟩
  simp [prod_Ico_succ_top]
  rify at P
  nlinarith [(log_le_log (Nat.cast_pos.2 k.pos) (by norm_cast; omega)).trans l, sq_nonneg (n : ℝ)]
