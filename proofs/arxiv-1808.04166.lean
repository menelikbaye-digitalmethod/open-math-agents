import OMAStatements.S_arxiv_1808_04166
import Mathlib

/-!
# Disproof of Conjecture 1.3 of arXiv 1808.04166

Take `n = m = 3`, `r = 2` and the coins `{0, 1}, {0, 1}, {0, 2}`, with degrees `3, 2, 1`. Of its
eight orientations, `X = 1, 2, 3` occur `1, 5, 2` times. For any family with counts `c_k`
summing to `N = 2^3`, the entropy is `log₂ N - log₂ (∏ c_k^{c_k}) / N`, so maximal entropy means
minimal `∏ c_k^{c_k}`. A kernel check over all 216 coin configurations shows that this product
is at least `5^5 * 2^2 = 12500`, attained by the witness. So the witness maximises entropy,
yet its degrees `3` and `1` differ by two. (The only balanced configuration, the triangle, has
counts `0, 6, 2` and strictly smaller entropy.)

The witness and the outline of this argument follow the kernel-checked refutation
`D5/S0/Certificates/Hypergraphs/OrientationEntropyBalance` in the repository
the-omega-institute/trureturing (Copyright the Omega Institute contributors, Apache-2.0),
used under Apache-2.0 and adapted to this statement.
-/

namespace OMA.P_arxiv_1808_04166

open OMA.S_arxiv_1808_04166

theorem negMulLog2_div (c N : ℕ) (hN : 0 < N) :
    -((c : ℝ) / N) * Real.logb 2 ((c : ℝ) / N) =
      ((c : ℝ) * Real.logb 2 N - Real.logb 2 (c ^ c : ℕ)) / N := by
  by_cases hc : c = 0
  · simp [hc]
  · have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Real.logb_div hcR hNR, Nat.cast_pow, Real.logb_pow]
    ring

theorem sum_entropy_formula {α : Type*}
    (s : Finset α) (c : α → ℕ) (N : ℕ) (hN : 0 < N) (hsum : ∑ i ∈ s, c i = N) :
    (∑ i ∈ s, -((c i : ℝ) / N) * Real.logb 2 ((c i : ℝ) / N)) =
      Real.logb 2 N - Real.logb 2 (∏ i ∈ s, c i ^ c i : ℕ) / N := by
  classical
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp : ∀ i ∈ s, ((c i ^ c i : ℕ) : ℝ) ≠ 0 := by
    intro i _
    exact_mod_cast (Nat.pow_self_pos (n := c i)).ne'
  have hlog : Real.logb 2 (∏ i ∈ s, c i ^ c i : ℕ) =
      ∑ i ∈ s, Real.logb 2 (c i ^ c i : ℕ) := by
    simpa only [Nat.cast_prod] using Real.logb_prod s (fun i => (c i ^ c i : ℕ)) hp
  have hsumR : (∑ i ∈ s, (c i : ℝ)) = N := by exact_mod_cast hsum
  simp_rw [negMulLog2_div _ _ hN]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumR, ← hlog]
  field_simp

def count {n m : ℕ} (E : Fin m → Finset (Fin n)) (k : ℕ) : ℕ :=
  ((Fintype.piFinset E).filter fun o => hits o = k).card

def countProduct {n m : ℕ} (E : Fin m → Finset (Fin n)) : ℕ :=
  ∏ k ∈ Finset.range (n + 1), count E k ^ count E k

def witness : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 1}, {0, 2}]

theorem witness_counts : ∀ k : Fin 4, count witness k = (![0, 1, 5, 2] : Fin 4 → ℕ) k := by
  decide

theorem witness_uniform : ∀ i, (witness i).card = 2 := by decide

theorem witness_degrees : ∀ v : Fin 3, deg witness v = (![3, 2, 1] : Fin 3 → ℕ) v := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem all_counts_certificate : ∀ E : Fin 3 → Finset (Fin 3),
    (∀ i, (E i).card = 2) →
      (∑ k ∈ Finset.range 4, count E k) = 8 ∧ 12500 ≤ countProduct E := by
  decide

theorem witness_product : countProduct witness = 12500 := by
  have h0 := witness_counts 0
  have h1 := witness_counts 1
  have h2 := witness_counts 2
  have h3 := witness_counts 3
  change count witness 0 = 0 at h0
  change count witness 1 = 1 at h1
  change count witness 2 = 5 at h2
  change count witness 3 = 2 at h3
  norm_num [countProduct, Finset.prod_range_succ, h0, h1, h2, h3]

theorem countProduct_pos {n m : ℕ} (E : Fin m → Finset (Fin n)) : 0 < countProduct E :=
  Finset.prod_pos fun k _ => Nat.pow_self_pos (n := count E k)

theorem entropy_product_formula {n m : ℕ} (r : ℕ) (E : Fin m → Finset (Fin n))
    (hN : 0 < r ^ m) (hsum : ∑ k ∈ Finset.range (n + 1), count E k = r ^ m) :
    entropy r E = Real.logb 2 (r ^ m : ℕ) -
      Real.logb 2 (countProduct E : ℕ) / (r : ℝ) ^ m := by
  simpa only [entropy, prob, count, countProduct, Nat.cast_pow] using
    sum_entropy_formula (Finset.range (n + 1)) (count E) (r ^ m) hN hsum

theorem entropy_le_of_product_le {n m : ℕ} (r : ℕ)
    (E F : Fin m → Finset (Fin n)) (hN : 0 < r ^ m)
    (hE : ∑ k ∈ Finset.range (n + 1), count E k = r ^ m)
    (hF : ∑ k ∈ Finset.range (n + 1), count F k = r ^ m)
    (hprod : countProduct E ≤ countProduct F) : entropy r F ≤ entropy r E := by
  rw [entropy_product_formula r E hN hE, entropy_product_formula r F hN hF]
  have hp : (0 : ℝ) < countProduct E := by exact_mod_cast countProduct_pos E
  have ho : (countProduct E : ℝ) ≤ countProduct F := by exact_mod_cast hprod
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp ho
  have hd : (0 : ℝ) < (r : ℝ) ^ m := by exact_mod_cast hN
  exact sub_le_sub_left (div_le_div_of_nonneg_right hl hd.le) _

theorem witness_maximises : ∀ F : Fin 3 → Finset (Fin 3),
    (∀ i, (F i).card = 2) → entropy 2 F ≤ entropy 2 witness := by
  intro F hF
  apply entropy_le_of_product_le 2 witness F (by decide)
  · exact (all_counts_certificate witness witness_uniform).1
  · exact (all_counts_certificate F hF).1
  · rw [witness_product]
    exact (all_counts_certificate F hF).2

end OMA.P_arxiv_1808_04166

open OMA.P_arxiv_1808_04166 OMA.S_arxiv_1808_04166 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1808_04166.main) := by
  intro h
  have hb := h 3 3 2 (by decide) (by decide) (by decide)
    witness witness_uniform witness_maximises 0 2
  have hd0 := witness_degrees 0
  have hd2 := witness_degrees 2
  change deg witness 0 = 3 at hd0
  change deg witness 2 = 1 at hd2
  rw [hd0, hd2] at hb
  norm_num at hb
