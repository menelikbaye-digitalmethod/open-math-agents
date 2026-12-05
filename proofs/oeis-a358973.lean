import OMAStatements.S_oeis_a358973
import Mathlib

namespace OMA.A358973Proof
open Finset OMA.S_oeis_a358973

theorem block_bound (i : ℕ) :
    i * #{p ∈ Ico (2 ^ i) (2 ^ (i + 1)) | p.Prime} ≤ 2 ^ (i + 2) := by
  set S := {p ∈ Ico (2 ^ i) (2 ^ (i + 1)) | p.Prime} with hS
  have h1 : (2 ^ i) ^ #S ≤ ∏ p ∈ S, p := by
    apply Finset.pow_card_le_prod
    intro x hx
    simp only [hS, mem_filter, mem_Ico] at hx
    exact hx.1.1
  have h2 : ∏ p ∈ S, p ≤ primorial (2 ^ (i + 1)) := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro x hx
      simp only [hS, mem_filter, mem_Ico] at hx
      simp only [mem_filter, mem_range]
      exact ⟨by omega, hx.2⟩
    · intro x hx _
      simp only [mem_filter, mem_range] at hx
      exact hx.2.one_lt.le
  have h3 := primorial_le_four_pow (2 ^ (i + 1))
  have h4 : (4 : ℕ) ^ (2 ^ (i + 1)) = 2 ^ (2 ^ (i + 2)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  have h5 : 2 ^ (i * #S) ≤ 2 ^ (2 ^ (i + 2)) := by
    rw [pow_mul]
    omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h5

theorem sum_omega_eq (X : ℕ) :
    ∑ m ∈ Ioc 0 X, #m.primeFactors = ∑ p ∈ {p ∈ Ioc 0 X | p.Prime}, X / p := by
  set P := {p ∈ Ioc 0 X | p.Prime} with hP
  have h1 : ∀ m ∈ Ioc 0 X, m.primeFactors = {p ∈ P | p ∣ m} := by
    intro m hm
    simp only [mem_Ioc] at hm
    ext p
    simp only [Nat.mem_primeFactors, hP, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hp, hd, _⟩
      exact ⟨⟨⟨hp.pos, (Nat.le_of_dvd hm.1 hd).trans hm.2⟩, hp⟩, hd⟩
    · rintro ⟨⟨_, hp⟩, hd⟩
      exact ⟨hp, hd, by omega⟩
  rw [sum_congr rfl (fun m hm => by rw [h1 m hm])]
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← card_filter, Nat.Ioc_filter_dvd_card_eq_div]

theorem sum_div_le (K : ℕ) :
    ∑ p ∈ {p ∈ Ioc 0 (2 ^ K) | p.Prime}, 2 ^ K / p ≤
      ∑ i ∈ range (K + 1), #{p ∈ Ico (2 ^ i) (2 ^ (i + 1)) | p.Prime} * 2 ^ (K - i) := by
  rw [← sum_fiberwise_of_maps_to (g := Nat.log 2) (t := range (K + 1))]
  · apply sum_le_sum
    intro i hi
    simp only [mem_range] at hi
    calc ∑ p ∈ {p ∈ {p ∈ Ioc 0 (2 ^ K) | p.Prime} | Nat.log 2 p = i}, 2 ^ K / p
        ≤ ∑ p ∈ {p ∈ {p ∈ Ioc 0 (2 ^ K) | p.Prime} | Nat.log 2 p = i}, 2 ^ (K - i) := by
          apply sum_le_sum
          intro p hp
          simp only [mem_filter, mem_Ioc] at hp
          have hpi : 2 ^ i ≤ p := by
            rw [← hp.2]; exact Nat.pow_log_le_self 2 (by omega)
          calc 2 ^ K / p ≤ 2 ^ K / 2 ^ i := Nat.div_le_div_left hpi (by positivity)
            _ = 2 ^ (K - i) := by rw [Nat.pow_div (by omega) (by norm_num)]
      _ = #{p ∈ {p ∈ Ioc 0 (2 ^ K) | p.Prime} | Nat.log 2 p = i} * 2 ^ (K - i) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ #{p ∈ Ico (2 ^ i) (2 ^ (i + 1)) | p.Prime} * 2 ^ (K - i) := by
          apply Nat.mul_le_mul_right
          apply card_le_card
          intro p hp
          simp only [mem_filter, mem_Ioc] at hp
          simp only [mem_filter, mem_Ico]
          refine ⟨⟨?_, ?_⟩, hp.1.2⟩
          · rw [← hp.2]; exact Nat.pow_log_le_self 2 (by omega)
          · rw [← hp.2]; exact Nat.lt_pow_succ_log_self (by norm_num) p
  · intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    simp only [mem_range]
    have := Nat.log_mono_right (b := 2) hp.1.2
    rw [Nat.log_pow (by norm_num)] at this
    omega

theorem sum_blocks_le (K : ℕ) :
    ((∑ i ∈ range (K + 1), #{p ∈ Ico (2 ^ i) (2 ^ (i + 1)) | p.Prime} * 2 ^ (K - i) : ℕ) : ℝ)
      ≤ 4 * 2 ^ K * (1 + Real.log K) := by
  rw [sum_range_succ']
  have h0 : #{p ∈ Ico (2 ^ 0) (2 ^ (0 + 1)) | p.Prime} = 0 := by decide
  rw [h0, zero_mul, add_zero]
  have hterm : ∀ i ∈ range K, ((#{p ∈ Ico (2 ^ (i + 1)) (2 ^ (i + 1 + 1)) | p.Prime} *
      2 ^ (K - (i + 1)) : ℕ) : ℝ) ≤ 4 * 2 ^ K * ((↑(i + 1) : ℝ))⁻¹ := by
    intro i hi
    simp only [mem_range] at hi
    have hb := block_bound (i + 1)
    have hk : 2 ^ (i + 1 + 2) * 2 ^ (K - (i + 1)) = 4 * 2 ^ K := by
      rw [← pow_add, show i + 1 + 2 + (K - (i + 1)) = K + 2 by omega, pow_add]; ring
    have h2 : (i + 1) * (#{p ∈ Ico (2 ^ (i + 1)) (2 ^ (i + 1 + 1)) | p.Prime} *
      2 ^ (K - (i + 1))) ≤ 4 * 2 ^ K := by
      rw [← hk, ← mul_assoc]; exact Nat.mul_le_mul_right _ hb
    have h3 : ((i + 1 : ℕ) : ℝ) * ((#{p ∈ Ico (2 ^ (i + 1)) (2 ^ (i + 1 + 1)) | p.Prime} *
      2 ^ (K - (i + 1)) : ℕ) : ℝ) ≤ 4 * 2 ^ K := by exact_mod_cast h2
    have hpos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    rw [le_mul_inv_iff₀ hpos]
    linarith
  calc _ ≤ ∑ i ∈ range K, 4 * 2 ^ K * ((↑(i + 1) : ℝ))⁻¹ := by
          push_cast
          push_cast at hterm
          exact sum_le_sum hterm
    _ = 4 * 2 ^ K * (harmonic K : ℝ) := by
          rw [← mul_sum]; simp [harmonic]
    _ ≤ 4 * 2 ^ K * (1 + Real.log K) := by
          gcongr; exact harmonic_le_one_add_log K

theorem sum_omega_le (K : ℕ) :
    ((∑ m ∈ Ioc 0 (2 ^ K), #m.primeFactors : ℕ) : ℝ) ≤ 4 * 2 ^ K * (1 + Real.log K) := by
  rw [sum_omega_eq]
  exact le_trans (by exact_mod_cast sum_div_le K) (sum_blocks_le K)

theorem count_bound [DecidablePred IsTerm] (K L : ℕ) (hL : 8 * (1 + Real.log K) ≤ L + 1) :
    2 ^ K ≤ 2 * (L + 1) * Nat.count IsTerm (2 ^ K + L + 1) := by
  set X := 2 ^ K with hX
  set W := ∑ m ∈ Ioc 0 X, #m.primeFactors with hW
  set B := {m ∈ Ioc 0 X | L < #m.primeFactors} with hB
  set G := {m ∈ Ioc 0 X | ¬ L < #m.primeFactors} with hG
  set T := G.image (fun m => m + #m.primeFactors) with hT
  have hWr : (W : ℝ) ≤ 4 * X * (1 + Real.log K) := by
    have h := sum_omega_le K
    have hXr : ((X : ℕ) : ℝ) = (2 : ℝ) ^ K := by simp [hX]
    rw [hXr]; exact h
  have hBW : (L + 1) * #B ≤ W := by
    have := card_nsmul_le_sum B (fun m => #m.primeFactors) (L + 1) (by
      intro m hm; simp only [hB, mem_filter] at hm; omega)
    rw [smul_eq_mul, mul_comm] at this
    refine this.trans ?_
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hB2 : 2 * #B ≤ X := by
    have h1 : ((L + 1 : ℕ) : ℝ) * (2 * #B) ≤ ((L + 1 : ℕ) : ℝ) * X := by
      have : ((L + 1 : ℕ) : ℝ) * #B ≤ W := by exact_mod_cast hBW
      have hX0 : (0 : ℝ) ≤ X := by positivity
      push_cast at *
      nlinarith
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    exact_mod_cast h2
  have hGB : #G + #B = X := by
    rw [add_comm, hB, hG, card_filter_add_card_filter_not]
    simp
  have hGT : #G ≤ (L + 1) * #T := by
    apply card_le_mul_card_image
    intro b _
    calc #{a ∈ G | a + #a.primeFactors = b} ≤ #(Icc (b - L) b) := by
          apply card_le_card
          intro a ha
          simp only [hG, mem_filter, mem_Ioc] at ha
          simp only [mem_Icc]
          omega
      _ ≤ L + 1 := by simp; omega
  have hTc : #T ≤ Nat.count IsTerm (X + L + 1) := by
    rw [Nat.count_eq_card_filter_range]
    apply card_le_card
    intro t ht
    simp only [hT, mem_image, hG, mem_filter, mem_Ioc] at ht
    obtain ⟨m, ⟨⟨hm0, hmX⟩, hmL⟩, rfl⟩ := ht
    simp only [mem_filter, mem_range]
    exact ⟨by omega, m, hm0, rfl⟩
  have : X ≤ 2 * #G := by omega
  calc X ≤ 2 * #G := this
    _ ≤ 2 * ((L + 1) * #T) := by omega
    _ ≤ 2 * ((L + 1) * Nat.count IsTerm (X + L + 1)) := by gcongr
    _ = _ := by ring

theorem a_lt [DecidablePred IsTerm] (n Y : ℕ) (h : n < Nat.count IsTerm Y) : a n < Y := by
  unfold a
  exact Nat.nth_lt_of_lt_count (by omega)

theorem pointwise (n : ℕ) (hn2 : 2 ≤ n) (h58 : 58 ≤ Real.log (Real.log n))
    (hbig : 8 * Real.log (Real.log n) + 58 ≤ n) :
    (a n : ℝ) ≤ 45 * n * Real.log (Real.log n) := by
  classical
  set ℓ := Real.log (Real.log n) with hℓ
  set L := ⌈8 * ℓ + 56⌉₊ with hLdef
  have hL1 : 8 * ℓ + 56 ≤ (L : ℝ) := Nat.le_ceil _
  have hL2 : (L : ℝ) < 8 * ℓ + 56 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hLn : L + 1 ≤ n := by
    have : (L : ℝ) + 1 ≤ n := by linarith
    exact_mod_cast this
  set N := 2 * n * (L + 1) with hN
  have hN0 : N ≠ 0 := by positivity
  set K := Nat.log 2 N + 1 with hK
  have hK1 : N < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) N
  have hK2 : 2 ^ (K - 1) ≤ N := by
    rw [show K - 1 = Nat.log 2 N by omega]; exact Nat.pow_log_le_self 2 hN0
  have hNn : N ≤ n ^ 3 := by
    rw [hN]
    have : 2 * (L + 1) ≤ n * n := by nlinarith
    calc 2 * n * (L + 1) = n * (2 * (L + 1)) := by ring
      _ ≤ n * (n * n) := Nat.mul_le_mul_left _ this
      _ = n ^ 3 := by ring
  have hnpos : (0 : ℝ) < n := by positivity
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hll : ℓ ≤ Real.log n - 1 := Real.log_le_sub_one_of_pos hlogn
  have hKlog : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ 3 * Real.log n := by
    have h1 : ((2 ^ (K - 1) : ℕ) : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) := by exact_mod_cast hK2.trans hNn
    push_cast at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    push_cast at h2 ⊢
    linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hKr : (K : ℝ) ≤ 7 * Real.log n := by
    have hK1' : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hK1'] at hKlog
    have hKge : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    nlinarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hlogK : Real.log K ≤ 6 + ℓ := by
    have h1 := Real.log_le_log hKpos hKr
    rw [Real.log_mul (by norm_num) hlogn.ne'] at h1
    have h7 : Real.log 7 ≤ 7 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hcond : 8 * (1 + Real.log K) ≤ (L : ℝ) + 1 := by linarith
  have hc := count_bound K L (by exact_mod_cast hcond)
  have hcount : n < Nat.count IsTerm (2 ^ K + L + 1) := by
    by_contra hcon
    rw [not_lt] at hcon
    have : 2 * (L + 1) * Nat.count IsTerm (2 ^ K + L + 1) ≤ 2 * (L + 1) * n :=
      Nat.mul_le_mul_left _ hcon
    have : N = 2 * (L + 1) * n := by rw [hN]; ring
    omega
  have han := a_lt n _ hcount
  have hpowK : 2 ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1
  have han2 : a n ≤ 5 * n * (L + 1) := by
    have : L ≤ n * (L + 1) := by nlinarith
    have : N = 2 * n * (L + 1) := hN
    nlinarith
  have han3 : (a n : ℝ) ≤ 5 * n * ((L : ℝ) + 1) := by exact_mod_cast han2
  have : (L : ℝ) + 1 ≤ 9 * ℓ := by linarith
  calc (a n : ℝ) ≤ 5 * n * ((L : ℝ) + 1) := han3
    _ ≤ 5 * n * (9 * ℓ) := by gcongr
    _ = 45 * n * ℓ := by ring

theorem eventually_main : ∀ᶠ n : ℕ in Filter.atTop,
    (a n : ℝ) ≤ 45 * n * Real.log (Real.log n) := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have e1 : ∀ᶠ n : ℕ in Filter.atTop, (58 : ℝ) ≤ Real.log (Real.log n) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hnat)).eventually_ge_atTop 58
  have e2 : ∀ᶠ n : ℕ in Filter.atTop, Real.log n ≤ 1 / 16 * n := by
    have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 16 by norm_num)
    have h' : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ 1 / 16 * x := by
      filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have h0 : 0 ≤ Real.log x := Real.log_nonneg hx1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, id,
        abs_of_nonneg (by linarith)] at hx
      exact hx
    exact hnat.eventually h'
  have e3 : ∀ᶠ n : ℕ in Filter.atTop, (116 : ℝ) ≤ n := hnat.eventually_ge_atTop 116
  filter_upwards [e1, e2, e3, Filter.eventually_ge_atTop 2] with n h1 h2 h3 h4
  apply pointwise n h4 h1
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have := Real.log_le_sub_one_of_pos hlogn
  linarith

end OMA.A358973Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a358973.main := by
  exact ⟨45, OMA.A358973Proof.eventually_main⟩
