import OMAStatements.S_mo_191274
import Mathlib

namespace W220C
open OMA.S_mo_191274

lemma p_ge_two (i : ℕ) : (2 : ℝ) ≤ p i := by
  unfold p
  exact_mod_cast (Nat.prime_nth_prime i).two_le

lemma b_pos (i : ℕ) : 1 ≤ b i := by
  unfold b
  split <;> omega

lemma a_ge (m : ℕ) : (2 : ℝ) ^ m ≤ a m := by
  unfold a
  calc (2 : ℝ) ^ m = ∏ _i ∈ Finset.range m, (2 : ℝ) := by simp
    _ ≤ ∏ i ∈ Finset.range m, p i ^ b i := by
      apply Finset.prod_le_prod
      · intros; norm_num
      · intro i _
        calc (2 : ℝ) ≤ p i := p_ge_two i
          _ ≤ p i ^ b i := le_self_pow₀ (by linarith [p_ge_two i]) (by have := b_pos i; omega)

lemma product_pos (m : ℕ) (inc : Option ℕ) : 0 < product m inc := by
  unfold product
  apply Finset.prod_pos
  intro i _
  have h2 := p_ge_two i
  have : p i ≤ p i ^ (b i + 1 + if inc = some i then 1 else 0) :=
    le_self_pow₀ (by linarith) (by omega)
  linarith

lemma rhs_ge_one (m : ℕ) (inc : Option ℕ) (hm : m ≠ 0) : 1 ≤ rhs m inc := by
  have hP := product_pos m inc
  show 1 ≤ (1 + (product m inc) ^ (1 / (m : ℝ))) ^ m / product m inc
  rw [le_div_iff₀ hP, one_mul]
  have hx : 0 ≤ (product m inc) ^ (1 / (m : ℝ)) := Real.rpow_nonneg hP.le _
  calc product m inc = ((product m inc) ^ (1 / (m : ℝ))) ^ m := by
        rw [one_div, Real.rpow_inv_natCast_pow hP.le hm]
    _ ≤ (1 + (product m inc) ^ (1 / (m : ℝ))) ^ m :=
        pow_le_pow_left₀ hx (by linarith) m

end W220C

open Filter OMA.S_mo_191274 W220C in
theorem OMA.solution : type_of% @OMA.S_mo_191274.main := by
  intro c m hm _ _
  set E : ℝ := Real.exp (2 * |c| + 1) with hE
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ := ⌈E / Real.log 2⌉₊ + 1 with hK
  filter_upwards [hm.eventually_ge_atTop K] with n hn q _ _
  have hK1 : 1 ≤ K := by omega
  have hmn : m n ≠ 0 := by omega
  have hapos : 0 < a (m n) := lt_of_lt_of_le (by positivity) (a_ge (m n))
  set L := Real.log (a (m n)) with hL
  have hLge : (m n : ℝ) * Real.log 2 ≤ L := by
    rw [hL, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (a_ge _)
  have hKE : E < (K : ℝ) * Real.log 2 := by
    have h1 : E / Real.log 2 < (K : ℝ) := by
      rw [hK]; push_cast
      linarith [Nat.le_ceil (E / Real.log 2)]
    rwa [div_lt_iff₀ hl2] at h1
  have hmK : (K : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hn
  have hLE : E < L := by nlinarith
  have hEpos : 0 < E := Real.exp_pos _
  have hLpos : 0 < L := by linarith
  have hlogL : 2 * |c| + 1 < Real.log L := by
    rw [Real.lt_log_iff_exp_lt hLpos]; exact hLE
  have habs := abs_nonneg c
  have hcle := le_abs_self c
  constructor
  · have hpq : 0 ≤ Real.log (p q) := Real.log_nonneg (by linarith [p_ge_two q])
    have hD : Real.log L ≤ Real.log (L + Real.log (p q)) :=
      Real.log_le_log hLpos (by linarith)
    have : c / Real.log (L + Real.log (p q)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith [rhs_ge_one (m n) (some q) hmn]
  · have hP := p_ge_two (m n)
    have hpq : 0 ≤ Real.log (p (m n)) := Real.log_nonneg (by linarith)
    have hD : Real.log L ≤ Real.log (L + Real.log (p (m n))) :=
      Real.log_le_log hLpos (by linarith)
    have hr : p (m n) / (p (m n) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hr0 : 0 ≤ p (m n) / (p (m n) - 1) := div_nonneg (by linarith) (by linarith)
    have h3 : p (m n) / (p (m n) - 1) * c ≤ 2 * |c| := by
      calc p (m n) / (p (m n) - 1) * c ≤ p (m n) / (p (m n) - 1) * |c| :=
            mul_le_mul_of_nonneg_left hcle hr0
        _ ≤ 2 * |c| := mul_le_mul_of_nonneg_right hr habs
    have : p (m n) / (p (m n) - 1) * c / Real.log (L + Real.log (p (m n))) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith [rhs_ge_one (m n + 1) none (by omega)]
