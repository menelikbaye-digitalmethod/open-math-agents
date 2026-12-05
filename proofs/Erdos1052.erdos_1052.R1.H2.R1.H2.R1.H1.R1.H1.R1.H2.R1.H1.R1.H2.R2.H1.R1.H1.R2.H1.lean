import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H1.R1.H1.R2
-- Credit: @benjorgensen02-glitch
-- The product formula prod (1 + p ^ e) = 2 * n is the theorem prod_eq_two_mul from the merged
-- reduction Erdos1052.erdos_1052.R1 by @adammcarter, used here through the imports.
-- The argument was first proposed by Gemini (written proof) and checked in Lean here.

namespace J115
def Pset (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2).filter (fun p => ¬ p ^ 2 ∣ n)
def Qset (n : ℕ) : Finset ℕ := (Pset n).filter (fun q => 19423 < q)
def Term (n : ℕ) : Finset ℕ := (Qset n).filter (fun q => ∀ r ∈ Qset n, ¬ r ∣ q + 1)
def F0 : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423}
def U0 : Finset ℕ := {223, 3967, 8191, 19423}
def odd2 (m : ℕ) : ℕ := m / 2 ^ m.factorization 2
def TF0 (n : ℕ) : Finset ℕ := (Term n).filter (fun q => ∃ u ∈ U0, u ∣ q + 1)
def TM (n : ℕ) : Finset ℕ :=
  ((Term n).filter (fun q => ¬ ∃ u ∈ U0, u ∣ q + 1)).filter (fun q => odd2 (q + 1) = 1)
def TP (n : ℕ) : Finset ℕ :=
  ((Term n).filter (fun q => ¬ ∃ u ∈ U0, u ∣ q + 1)).filter (fun q => odd2 (q + 1) ≠ 1)
end J115




namespace J115

theorem bernoulli_lower {α : Type*} (I : Finset α) (a : α → ℚ) (h : ∀ i ∈ I, 0 ≤ a i) :
    1 + ∑ i ∈ I, a i ≤ ∏ i ∈ I, (1 + a i) := by
  classical
  revert h
  refine Finset.induction_on I ?_ ?_
  · intro _; simp
  · intro x s hx ih h
    have ihs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax := h x (Finset.mem_insert_self _ _)
    have hs : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => h i (Finset.mem_insert_of_mem hi))
    nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ 1 + a x) (sub_nonneg.2 ihs), mul_nonneg hax hs]

theorem prod_one_sub_ge {α : Type*} (I : Finset α) (a : α → ℚ) (h0 : ∀ i ∈ I, 0 ≤ a i)
    (h1 : ∑ i ∈ I, a i < 1) : 1 - ∑ i ∈ I, a i ≤ ∏ i ∈ I, (1 - a i) := by
  classical
  revert h0 h1
  refine Finset.induction_on I ?_ ?_
  · intro _ _; simp
  · intro x s hx ih h0 h1
    have h0s : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hax := h0 x (Finset.mem_insert_self _ _)
    have hs : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg h0s
    rw [Finset.sum_insert hx] at h1
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have ihs := ih h0s (by linarith)
    nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ 1 - a x) (sub_nonneg.2 ihs), mul_nonneg hax hs]

theorem prod_one_add_le_inv {α : Type*} (I : Finset α) (a : α → ℚ) (h0 : ∀ i ∈ I, 0 ≤ a i)
    (h1 : ∑ i ∈ I, a i < 1) : ∏ i ∈ I, (1 + a i) ≤ 1 / (1 - ∑ i ∈ I, a i) := by
  classical
  revert h0 h1
  refine Finset.induction_on I ?_ ?_
  · intro _ _; simp
  · intro x s hx ih h0 h1
    have h0s : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hax := h0 x (Finset.mem_insert_self _ _)
    have hs : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg h0s
    rw [Finset.sum_insert hx] at h1
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hD : 0 < 1 - ∑ i ∈ s, a i := by linarith
    have hD' : 0 < 1 - (a x + ∑ i ∈ s, a i) := by linarith
    have ihs := ih h0s (by linarith)
    rw [le_div_iff₀ hD] at ihs
    have hP1 : 1 ≤ ∏ i ∈ s, (1 + a i) := by
      have := bernoulli_lower s a h0s
      linarith
    rw [le_div_iff₀ hD']
    nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ 1 + a x)
        (sub_nonneg.2 ihs),
      mul_nonneg (mul_nonneg hax (by linarith : (0:ℚ) ≤ 1 + a x)) (sub_nonneg.2 hP1)]

private theorem W1_geom_aux (k0 m : ℕ) :
    ∑ k ∈ Finset.Ico k0 (k0 + m), (1 : ℚ) / 2 ^ k = 2 / 2 ^ k0 - 2 / 2 ^ (k0 + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k0 m), ih]
    have h2 : (2:ℚ) ^ (k0 + m + 1) = 2 ^ (k0 + m) * 2 := pow_succ _ _
    have ht : (0:ℚ) < 2 ^ (k0 + m) := by positivity
    rw [h2]
    first
      | (field_simp; ring)
      | field_simp

theorem geom_any (K : Finset ℕ) (k0 : ℕ) (hK : ∀ k ∈ K, k0 ≤ k) :
    ∑ k ∈ K, (1 : ℚ) / 2 ^ k ≤ 2 / 2 ^ k0 := by
  have hsub : K ⊆ Finset.Ico k0 (k0 + (K.sup id + 1)) := by
    intro k hk
    have h1 := hK k hk
    have h2 : k ≤ K.sup id := Finset.le_sup (f := id) hk
    rw [Finset.mem_Ico]
    omega
  calc ∑ k ∈ K, (1 : ℚ) / 2 ^ k
      ≤ ∑ k ∈ Finset.Ico k0 (k0 + (K.sup id + 1)), (1 : ℚ) / 2 ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = 2 / 2 ^ k0 - 2 / 2 ^ (k0 + (K.sup id + 1)) := W1_geom_aux _ _
    _ ≤ 2 / 2 ^ k0 := by
        have : (0:ℚ) ≤ 2 / 2 ^ (k0 + (K.sup id + 1)) := by positivity
        linarith

private theorem W1_geom_par_aux (k0 m : ℕ) :
    ∑ j ∈ Finset.range m, (1 : ℚ) / 2 ^ (k0 + 2 * j)
      = (4 / 3) / 2 ^ k0 - (4 / 3) / 2 ^ (k0 + 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h4 : (2:ℚ) ^ (k0 + 2 * (m + 1)) = 2 ^ (k0 + 2 * m) * 4 := by
      rw [show k0 + 2 * (m + 1) = (k0 + 2 * m) + 2 by ring, pow_add]
      norm_num
    have ht : (0:ℚ) < 2 ^ (k0 + 2 * m) := by positivity
    rw [h4]
    first
      | (field_simp; ring)
      | field_simp

/-- same parity as k0 (so k = k0 + 2j) -/
theorem geom_par (K : Finset ℕ) (k0 : ℕ) (hK : ∀ k ∈ K, k0 ≤ k ∧ (k - k0) % 2 = 0) :
    ∑ k ∈ K, (1 : ℚ) / 2 ^ k ≤ (4 / 3) / 2 ^ k0 := by
  have hsub : K ⊆ (Finset.range (K.sup id + 1)).image (fun j => k0 + 2 * j) := by
    intro k hk
    have h1 := hK k hk
    have h2 : k ≤ K.sup id := Finset.le_sup (f := id) hk
    rw [Finset.mem_image]
    refine ⟨(k - k0) / 2, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega
  calc ∑ k ∈ K, (1 : ℚ) / 2 ^ k
      ≤ ∑ k ∈ (Finset.range (K.sup id + 1)).image (fun j => k0 + 2 * j), (1 : ℚ) / 2 ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = ∑ j ∈ Finset.range (K.sup id + 1), (1 : ℚ) / 2 ^ (k0 + 2 * j) :=
        Finset.sum_image (by
          intro x _ y _ hxy
          have hxy' : k0 + 2 * x = k0 + 2 * y := hxy
          omega)
    _ = (4 / 3) / 2 ^ k0 - (4 / 3) / 2 ^ (k0 + 2 * (K.sup id + 1)) := W1_geom_par_aux _ _
    _ ≤ (4 / 3) / 2 ^ k0 := by
        have : (0:ℚ) ≤ (4 / 3) / 2 ^ (k0 + 2 * (K.sup id + 1)) := by positivity
        linarith

theorem prod_F0 : ∏ p ∈ F0, (1 + 1 / (p : ℚ)) = 281474976710656 / 140740892133313 := by
  first
    | (simp only [F0]; norm_num [Finset.prod_insert]; done)
    | (simp [F0]; norm_num; done)
    | (unfold F0; decide)

theorem T_le (S : Finset ℕ) (hpos : ∀ z ∈ S, 0 < z) (h : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) :
    ∑ z ∈ S, 1 / (z : ℚ) ≤ 1 / 25000 := by
  have hb : 1 + ∑ z ∈ S, 5 / (z : ℚ) ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) :=
    bernoulli_lower S (fun z : ℕ => 5 / (z : ℚ)) (fun z _ => (by positivity : (0:ℚ) ≤ 5 / (z : ℚ)))
  have e : ∑ z ∈ S, 5 / (z : ℚ) = 5 * ∑ z ∈ S, 1 / (z : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [e] at hb
  linarith

theorem S_prod_bound (S : Finset ℕ) (e : ℕ → ℕ) (h25 : ∀ z ∈ S, 25000 ≤ z) (he : ∀ z ∈ S, 2 ≤ e z)
    (hT : ∑ z ∈ S, 1 / (z : ℚ) ≤ 1 / 25000) :
    ∏ z ∈ S, (1 + 1 / ((z : ℚ) ^ (e z))) ≤ 625000000 / 624999999 := by
  have hterm : ∀ z ∈ S, 1 / ((z : ℚ) ^ (e z)) ≤ (1 / 25000) * (1 / (z : ℚ)) := by
    intro z hz
    have hz25 : (25000 : ℚ) ≤ z := by exact_mod_cast h25 z hz
    have hz1 : (1 : ℚ) ≤ z := by linarith
    have hzpos : (0 : ℚ) < z := by linarith
    have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ (e z) := pow_le_pow_right₀ hz1 (he z hz)
    have hle : 25000 * (z : ℚ) ≤ (z : ℚ) ^ (e z) := by
      nlinarith [mul_nonneg hzpos.le (sub_nonneg.2 hz25)]
    have := one_div_le_one_div_of_le (by linarith : (0:ℚ) < 25000 * (z : ℚ)) hle
    have hzne : (z : ℚ) ≠ 0 := hzpos.ne'
    calc 1 / ((z : ℚ) ^ (e z)) ≤ 1 / (25000 * (z : ℚ)) := this
      _ = (1 / 25000) * (1 / (z : ℚ)) := by field_simp
  have hsum : ∑ z ∈ S, 1 / ((z : ℚ) ^ (e z)) ≤ 1 / 625000000 := by
    calc ∑ z ∈ S, 1 / ((z : ℚ) ^ (e z)) ≤ ∑ z ∈ S, (1 / 25000) * (1 / (z : ℚ)) :=
          Finset.sum_le_sum hterm
      _ = (1 / 25000) * ∑ z ∈ S, 1 / (z : ℚ) := by rw [Finset.mul_sum]
      _ ≤ (1 / 25000) * (1 / 25000) := mul_le_mul_of_nonneg_left hT (by norm_num)
      _ = 1 / 625000000 := by norm_num
  have h0 : ∀ z ∈ S, 0 ≤ 1 / ((z : ℚ) ^ (e z)) := fun z _ => by positivity
  have hlt : ∑ z ∈ S, 1 / ((z : ℚ) ^ (e z)) < 1 := by linarith
  have hfin : ∏ z ∈ S, (1 + 1 / ((z : ℚ) ^ (e z))) ≤ 1 / (1 - ∑ z ∈ S, 1 / ((z : ℚ) ^ (e z))) :=
    prod_one_add_le_inv S (fun z : ℕ => 1 / ((z : ℚ) ^ (e z))) h0 hlt
  refine hfin.trans ?_
  have hpos : (0 : ℚ) < 1 - 1 / 625000000 := by norm_num
  have h2 := one_div_le_one_div_of_le hpos
    (by linarith : 1 - 1 / 625000000 ≤ 1 - ∑ z ∈ S, 1 / ((z : ℚ) ^ (e z)))
  refine h2.trans ?_
  norm_num

theorem two_pow_bound (a : ℕ) (ha : 48 ≤ a) : (1 : ℚ) + 1 / 2 ^ a ≤ 1 + 1 / 10 ^ 14 := by
  have h1 : (10 : ℚ) ^ 14 ≤ 2 ^ a :=
    calc (10 : ℚ) ^ 14 ≤ 2 ^ 48 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have := one_div_le_one_div_of_le (by positivity) h1
  linarith

theorem lower_chain (Y Z W : ℚ) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W)
    (hZ' : Z ≤ 1 + 1 / 10 ^ 14) (hW' : W ≤ 625000000 / 624999999)
    (h : (281474976710656 / 140740892133313 : ℚ) * Y * Z * W = 2) : 1 + 2417 / 10 ^ 8 < Y := by
  by_contra hcon
  have hle : Y ≤ 1 + 2417 / 10 ^ 8 := not_lt.1 hcon
  have hZW : Z * W ≤ (1 + 1 / 10 ^ 14) * (625000000 / 624999999) :=
    mul_le_mul hZ' hW' hW.le (by norm_num)
  have hYZW : Y * (Z * W) ≤ (1 + 2417 / 10 ^ 8) * ((1 + 1 / 10 ^ 14) * (625000000 / 624999999)) :=
    mul_le_mul hle hZW (mul_pos hZ hW).le (by norm_num)
  have hc : (0 : ℚ) ≤ 281474976710656 / 140740892133313 := by norm_num
  have h2 := mul_le_mul_of_nonneg_left hYZW hc
  have h3 : (281474976710656 / 140740892133313 : ℚ) * (Y * (Z * W)) = 2 := by
    calc (281474976710656 / 140740892133313 : ℚ) * (Y * (Z * W))
        = (281474976710656 / 140740892133313 : ℚ) * Y * Z * W := by ring
      _ = 2 := h
  have hnum : (281474976710656 / 140740892133313 : ℚ) *
      ((1 + 2417 / 10 ^ 8) * ((1 + 1 / 10 ^ 14) * (625000000 / 624999999))) < 2 := by
    norm_num
  linarith

theorem final_chain (Y A : ℚ) (hA0 : 0 ≤ A) (hA : A ≤ 2059 / 10 ^ 8) (hY : Y ≤ 1 / (1 - A))
    (hlow : 1 + 2417 / 10 ^ 8 < Y) : False := by
  have hpos : (0 : ℚ) < 1 - 2059 / 10 ^ 8 := by norm_num
  have h1 := one_div_le_one_div_of_le hpos (by linarith : 1 - 2059 / 10 ^ 8 ≤ 1 - A)
  have h2 : (1 : ℚ) / (1 - 2059 / 10 ^ 8) < 1 + 2417 / 10 ^ 8 := by norm_num
  linarith

theorem tf0_sum (T : Finset ℕ) (hc : T.card ≤ 4) (h : ∀ q ∈ T, 18000000 ≤ q) :
    ∑ q ∈ T, (2 : ℚ) / ((q : ℚ) - 1) ≤ 45 / 10 ^ 8 := by
  have hterm : ∀ q ∈ T, (2 : ℚ) / ((q : ℚ) - 1) ≤ 2 / 17999999 := by
    intro q hq
    have h1 : (18000000 : ℚ) ≤ q := by exact_mod_cast h q hq
    have hq' : (17999999 : ℚ) ≤ (q : ℚ) - 1 := by linarith
    first
      | exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq'
      | (rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith)
  have h1 : ∑ q ∈ T, (2 : ℚ) / ((q : ℚ) - 1) ≤ (T.card : ℚ) * (2 / 17999999) := by
    calc ∑ q ∈ T, (2 : ℚ) / ((q : ℚ) - 1) ≤ ∑ q ∈ T, (2 : ℚ) / 17999999 :=
          Finset.sum_le_sum hterm
      _ = (T.card : ℚ) * (2 / 17999999) := by simp
  have h2 : (T.card : ℚ) ≤ 4 := by exact_mod_cast hc
  have h3 : (T.card : ℚ) * (2 / 17999999) ≤ 4 * (2 / 17999999) :=
    mul_le_mul_of_nonneg_right h2 (by norm_num)
  have h4 : (4 : ℚ) * (2 / 17999999) ≤ 45 / 10 ^ 8 := by norm_num
  linarith

theorem card_T_bound (S : Finset ℕ) (h : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    (S.card : ℚ) * ∑ z ∈ S, 1 / (z : ℚ) < 4 / 2097 := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    simp
  · obtain ⟨c, hcdef⟩ : ∃ c : ℚ, c = (S.card : ℚ) := ⟨_, rfl⟩
    rw [← hcdef] at hprod ⊢
    have hc0 : (0 : ℚ) ≤ c := by rw [hcdef]; positivity
    have hzc : ∀ z ∈ S, c + 3 ≤ (z : ℚ) := by
      intro z hz
      have h' : ((S.card + 3 : ℕ) : ℚ) ≤ z := by exact_mod_cast h z hz
      push_cast at h'
      linarith
    have hnn : ∀ z : ℕ, 0 ≤ (c + 3) / (z : ℚ) := fun z =>
      div_nonneg (by linarith) (Nat.cast_nonneg z)
    have hterm : ∀ z ∈ S, 1 + (c + 3) / (z : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - c) := by
      intro z hz
      have hz3 := hzc z hz
      have hzpos : (0 : ℚ) < z := by linarith
      have hzne : (z : ℚ) ≠ 0 := hzpos.ne'
      have hd : (0 : ℚ) < (z : ℚ) - 2 - c := by linarith
      rw [le_div_iff₀ hd]
      have hu0 : 0 ≤ (c + 3) / (z : ℚ) := hnn z
      have huz : (c + 3) / (z : ℚ) * (z : ℚ) = c + 3 := by field_simp
      nlinarith [mul_nonneg hu0 hc0]
    have hprod2 : ∏ z ∈ S, (1 + (c + 3) / (z : ℚ)) ≤ 2101 / 2097 := by
      refine le_trans ?_ hprod
      exact Finset.prod_le_prod (fun z _ => by have := hnn z; linarith) hterm
    have hb : 1 + ∑ z ∈ S, (c + 3) / (z : ℚ) ≤ ∏ z ∈ S, (1 + (c + 3) / (z : ℚ)) :=
      bernoulli_lower S (fun z : ℕ => (c + 3) / (z : ℚ)) (fun z _ => hnn z)
    have e : ∑ z ∈ S, (c + 3) / (z : ℚ) = (c + 3) * ∑ z ∈ S, 1 / (z : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [e] at hb
    have hTpos : 0 < ∑ z ∈ S, 1 / (z : ℚ) := by
      apply Finset.sum_pos _ hS
      intro z hz
      have := hzc z hz
      have : (0 : ℚ) < z := by linarith
      positivity
    nlinarith

/-- the quadratic cap (115.5) -/
theorem quad_cap (S : Finset ℕ) (h25 : ∀ z ∈ S, 25000 ≤ z)
    (hT : ∑ z ∈ S, 1 / (z : ℚ) ≤ 1 / 25000)
    (hcard : (S.card : ℚ) * ∑ z ∈ S, 1 / (z : ℚ) < 4 / 2097) :
    (∑ z ∈ S, 1 / (z : ℚ)) / 3 + ∑ z ∈ S.filter (fun z => 9000000 < z), 1 / (z : ℚ)
      + (∑ z ∈ S.filter (fun z => 4500000 < z ∧ z ≤ 9000000), 1 / (z : ℚ)) / 3 ≤ 2000 / 10 ^ 8 := by
  have e1 : ∑ z ∈ S.filter (fun z => 9000000 < z), 1 / (z : ℚ)
      = ∑ z ∈ S, (if 9000000 < z then 1 / (z : ℚ) else 0) := Finset.sum_filter _ _
  have e2 : ∑ z ∈ S.filter (fun z => 4500000 < z ∧ z ≤ 9000000), 1 / (z : ℚ)
      = ∑ z ∈ S, (if 4500000 < z ∧ z ≤ 9000000 then 1 / (z : ℚ) else 0) := Finset.sum_filter _ _
  have hTnn : 0 ≤ ∑ z ∈ S, 1 / (z : ℚ) := Finset.sum_nonneg (fun z _ => by positivity)
  have hX9nn : 0 ≤ ∑ z ∈ S, (if 9000000 < z then 1 / (z : ℚ) else 0) := by
    rw [← e1]; exact Finset.sum_nonneg (fun z _ => by positivity)
  have hXmnn : 0 ≤ ∑ z ∈ S, (if 4500000 < z ∧ z ≤ 9000000 then 1 / (z : ℚ) else 0) := by
    rw [← e2]; exact Finset.sum_nonneg (fun z _ => by positivity)
  have hsub : (∑ z ∈ S, (if 9000000 < z then 1 / (z : ℚ) else 0))
      + (∑ z ∈ S, (if 4500000 < z ∧ z ≤ 9000000 then 1 / (z : ℚ) else 0))
      ≤ ∑ z ∈ S, 1 / (z : ℚ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z hz
    have h25' : (25000 : ℚ) ≤ z := by exact_mod_cast h25 z hz
    have hzq : (0 : ℚ) < z := by linarith
    have hpos : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
    by_cases h1 : 9000000 < z
    · have h2 : ¬ (4500000 < z ∧ z ≤ 9000000) := by omega
      rw [if_pos h1, if_neg h2]
      linarith
    · by_cases h2 : 4500000 < z ∧ z ≤ 9000000
      · rw [if_neg h1, if_pos h2]
        linarith
      · rw [if_neg h1, if_neg h2]
        linarith
  have hkey : 4500000 * (2 * (∑ z ∈ S, (if 9000000 < z then 1 / (z : ℚ) else 0))
      + ∑ z ∈ S, (if 4500000 < z ∧ z ≤ 9000000 then 1 / (z : ℚ) else 0)) ≤ (S.card : ℚ) := by
    have e3 : 2 * (∑ z ∈ S, (if 9000000 < z then 1 / (z : ℚ) else 0))
        + ∑ z ∈ S, (if 4500000 < z ∧ z ≤ 9000000 then 1 / (z : ℚ) else 0)
        = ∑ z ∈ S, (2 * (if 9000000 < z then 1 / (z : ℚ) else 0)
          + (if 4500000 < z ∧ z ≤ 9000000 then 1 / (z : ℚ) else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [e3, Finset.mul_sum]
    have hc1 : (S.card : ℚ) = ∑ z ∈ S, (1 : ℚ) := by simp
    rw [hc1]
    apply Finset.sum_le_sum
    intro z hz
    have h25' : (25000 : ℚ) ≤ z := by exact_mod_cast h25 z hz
    have hzq : (0 : ℚ) < z := by linarith
    by_cases h1 : 9000000 < z
    · have h2 : ¬ (4500000 < z ∧ z ≤ 9000000) := by omega
      rw [if_pos h1, if_neg h2]
      have h1' : (9000000 : ℚ) < z := by exact_mod_cast h1
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 9000000) h1'.le
      linarith
    · by_cases h2 : 4500000 < z ∧ z ≤ 9000000
      · rw [if_neg h1, if_pos h2]
        have h2' : (4500000 : ℚ) < z := by exact_mod_cast h2.1
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4500000) h2'.le
        linarith
      · rw [if_neg h1, if_neg h2]
        norm_num
  rw [e1, e2]
  clear e1 e2
  generalize hTdef : ∑ z ∈ S, 1 / (z : ℚ) = T at *
  generalize hX9 : ∑ z ∈ S, (if 9000000 < z then 1 / (z : ℚ) else 0) = X9 at *
  generalize hXm : ∑ z ∈ S, (if 4500000 < z ∧ z ≤ 9000000 then 1 / (z : ℚ) else 0) = Xm at *
  by_cases hcase : T ≤ 1500 / 10 ^ 8
  · linarith
  · push_neg at hcase
    have hTpos : 0 < T := by linarith
    have hprod : 4500000 * ((2 * X9 + Xm) * T) < 4 / 2097 := by
      have h1 := mul_le_mul_of_nonneg_right hkey hTnn
      nlinarith
    have hT4 : T ≤ 4000 / 10 ^ 8 := by linarith
    by_contra hcon
    push_neg at hcon
    have hu : 2000 / 10 ^ 8 - T / 3 < (2 * X9 + Xm) / 2 := by linarith
    have hm := mul_pos (sub_pos.2 hu) hTpos
    nlinarith [mul_pos (by linarith : (0:ℚ) < T - 1500 / 10 ^ 8)
      (by linarith : (0:ℚ) < 4500 / 10 ^ 8 - T)]

/-- final arithmetic of 115.5 step 4: alpha * 2000e-8 + 1e-8 + 45e-8 + 12e-8 + ... bookkeeping:
 given F <= 2000/10^8, alpha*F + 1/10^8 + 45/10^8 + 12/10^8 <= 2059/10^8 -/
theorem total_bound (F x1 x2 x3 : ℚ) (hF : F ≤ 2000 / 10 ^ 8) (h1 : x1 ≤ 45 / 10 ^ 8)
    (h2 : x2 ≤ 12 / 10 ^ 8) (h3 : x3 ≤ (18000001 / 17999999) * F + 1 / 10 ^ 8) (hF0 : 0 ≤ F) :
    x1 + x2 + x3 ≤ 2059 / 10 ^ 8 := by
  have h4 := mul_le_mul_of_nonneg_left hF (by norm_num : (0 : ℚ) ≤ 18000001 / 17999999)
  have h5 : (18000001 / 17999999 : ℚ) * (2000 / 10 ^ 8) + 58 / 10 ^ 8 ≤ 2059 / 10 ^ 8 := by
    norm_num
  linarith

end J115



namespace J115


theorem Q_mem {n q : ℕ} :
    q ∈ Qset n ↔ q ∈ n.primeFactors ∧ q ≠ 2 ∧ ¬ q ^ 2 ∣ n ∧ 19423 < q := by
  simp only [Qset, Pset, Finset.mem_filter, Finset.mem_erase]
  tauto

theorem Q_simple {n q : ℕ} (hq : q ∈ Qset n) :
    q.Prime ∧ q % 2 = 1 ∧ n.factorization q = 1 ∧ 19423 < q ∧ q ∈ n.primeFactors := by
  obtain ⟨hpf, h2, hsq, hbig⟩ := Q_mem.mp hq
  have hp : q.Prime := Nat.prime_of_mem_primeFactors hpf
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hpf).2.2
  have hodd : q % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have hfac : n.factorization q = 1 := by
    have hpos : 0 < n.factorization q :=
      hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpf)
    by_contra hne
    apply hsq
    exact (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
  exact ⟨hp, hodd, hfac, hbig, hpf⟩

theorem qplus_dvd {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hq1 : n.factorization q = 1) : q + 1 ∣ 2 * n := by
  have h := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hd : (1 + q ^ n.factorization q) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  rw [h, hq1, pow_one] at hd
  have e : q + 1 = 1 + q := add_comm _ _
  rw [e]
  exact hd

theorem single_use {n r q q' : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrn : n.factorization r = 1) (hq : q ∈ n.primeFactors) (hq' : q' ∈ n.primeFactors)
    (hq1 : n.factorization q = 1) (hq1' : n.factorization q' = 1)
    (h1 : r ∣ q + 1) (h2 : r ∣ q' + 1) : q = q' := by
  by_contra hne
  have hn0 : n ≠ 0 := by
    have := hn.2
    omega
  have h := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hq'e : q' ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hq'⟩
  have e1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hq
  have e2 := Finset.mul_prod_erase (n.primeFactors.erase q)
    (fun p => 1 + p ^ n.factorization p) hq'e
  have hdvd : (q + 1) * (q' + 1) ∣ 2 * n := by
    refine ⟨∏ p ∈ (n.primeFactors.erase q).erase q', (1 + p ^ n.factorization p), ?_⟩
    rw [← h, ← e1, ← e2]
    simp only [hq1, hq1', pow_one]
    ring
  have hr2' : r ^ 2 ∣ (q + 1) * (q' + 1) := by
    rw [pow_two]
    exact mul_dvd_mul h1 h2
  have hr2n : r ^ 2 ∣ 2 * n := hr2'.trans hdvd
  have hcop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
  have hrn2 : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hr2n
  have := (hr.pow_dvd_iff_le_factorization hn0).mp hrn2
  omega

theorem Q_single {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∀ r ∈ Qset n, ∀ q ∈ Qset n, ∀ q' ∈ Qset n, r ∣ q + 1 → r ∣ q' + 1 → q = q' := by
  intro r hr q hq q' hq' h1 h2
  obtain ⟨hrp, hro, hrf, -, -⟩ := Q_simple hr
  obtain ⟨-, -, hqf, -, hqm⟩ := Q_simple hq
  obtain ⟨-, -, hqf', -, hqm'⟩ := Q_simple hq'
  exact single_use hn hrp (by omega) hrf hqm hqm' hqf hqf' h1 h2

theorem TM_pow2 (n : ℕ) : ∀ q ∈ TM n, ∃ k : ℕ, q + 1 = 2 ^ k := by
  intro q hq
  have h : odd2 (q + 1) = 1 := (Finset.mem_filter.mp hq).2
  refine ⟨(q + 1).factorization 2, ?_⟩
  have := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
  unfold odd2 at h
  rw [h, mul_one] at this
  exact this.symm

theorem W2_F0_facts {p : ℕ} (hp : p ∈ F0) : p.Prime ∧ p ≠ 2 ∧ p ≤ 19423 := by
  simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem F0_simple {n : ℕ} (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h25 : ∀ z ∈ S, 25000 ≤ z) (hdiv : ∀ p ∈ F0, p ∣ n) (hn0 : n ≠ 0) :
    ∀ p ∈ F0, p.Prime ∧ p ∈ n.primeFactors ∧ n.factorization p = 1 := by
  intro p hp
  obtain ⟨hpp, hp2, hple⟩ := W2_F0_facts hp
  have hpd := hdiv p hp
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hn0⟩
  refine ⟨hpp, hpf, ?_⟩
  have hpos : 0 < n.factorization p := hpp.factorization_pos_of_dvd hn0 hpd
  by_contra hne
  have h2 : p ^ 2 ∣ n := (hpp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
  have hmem : p ∈ S := (hS p).mpr ⟨hpp, hp2, h2⟩
  have := h25 p hmem
  omega

theorem W2_small_nodvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hF : ∀ p ∈ F0, p.Prime ∧ p ∈ n.primeFactors ∧ n.factorization p = 1)
    {q p : ℕ} (hq : q ∈ Qset n)
    (hp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 607) : ¬ p ∣ q + 1 := by
  obtain ⟨-, -, hqf, hqbig, hqm⟩ := Q_simple hq
  intro hd
  have hpF : p ∈ F0 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [F0]
  obtain ⟨p', hp'F, hp'd⟩ : ∃ p' ∈ F0, p ∣ p' + 1 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨5, by simp [F0], by norm_num⟩
    · exact ⟨19, by simp [F0], by norm_num⟩
    · exact ⟨223, by simp [F0], by norm_num⟩
    · exact ⟨607, by simp [F0], by norm_num⟩
    · exact ⟨3967, by simp [F0], by norm_num⟩
    · exact ⟨19423, by simp [F0], by norm_num⟩
  obtain ⟨hpp, hpm, hpf⟩ := hF p hpF
  obtain ⟨hp'p, hp'm, hp'f⟩ := hF p' hp'F
  have hpne : p ≠ 2 := (W2_F0_facts hpF).2.1
  have h := single_use hn hpp hpne hpf hqm hp'm hqf hp'f hd hp'd
  have := (W2_F0_facts hp'F).2.2
  omega

theorem Q_mod3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h25 : ∀ z ∈ S, 25000 ≤ z)
    (hdiv : ∀ p ∈ F0, p ∣ n) : ∀ q ∈ Qset n, q % 3 = 1 := by
  intro q hq
  have hn0 : n ≠ 0 := by
    have := hn.2
    omega
  have hF := F0_simple S hS h25 hdiv hn0
  have h3 := W2_small_nodvd hn hF hq (p := 3) (Or.inl rfl)
  obtain ⟨hqp, -, -, hqbig, -⟩ := Q_simple hq
  have h30 : ¬ 3 ∣ q := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp hd
    omega
  omega

theorem TF0_card {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h25 : ∀ z ∈ S, 25000 ≤ z)
    (hdiv : ∀ p ∈ F0, p ∣ n) : (TF0 n).card ≤ 4 := by
  have hn0 : n ≠ 0 := by
    have := hn.2
    omega
  have hF := F0_simple S hS h25 hdiv hn0
  have hUF : ∀ u ∈ U0, u ∈ F0 := by
    intro u hu
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp [F0]
  have hsub : TF0 n ⊆ U0.biUnion (fun u => (TF0 n).filter (fun q => u ∣ q + 1)) := by
    intro q hq
    obtain ⟨u, hu, hd⟩ := (Finset.mem_filter.mp hq).2
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hq, hd⟩⟩
  have hone : ∀ u ∈ U0, ((TF0 n).filter (fun q => u ∣ q + 1)).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨haT, had⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbT, hbd⟩ := Finset.mem_filter.mp hb
    have haQ : a ∈ Qset n := (Finset.mem_filter.mp (Finset.mem_filter.mp haT).1).1
    have hbQ : b ∈ Qset n := (Finset.mem_filter.mp (Finset.mem_filter.mp hbT).1).1
    obtain ⟨hup, hum, huf⟩ := hF u (hUF u hu)
    obtain ⟨-, -, haf, -, ham⟩ := Q_simple haQ
    obtain ⟨-, -, hbf, -, hbm⟩ := Q_simple hbQ
    exact single_use hn hup (W2_F0_facts (hUF u hu)).2.1 huf ham hbm haf hbf had hbd
  calc (TF0 n).card
      ≤ (U0.biUnion (fun u => (TF0 n).filter (fun q => u ∣ q + 1))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ U0, ((TF0 n).filter (fun q => u ∣ q + 1)).card := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ U0, 1 := Finset.sum_le_sum hone
    _ = 4 := by first | rfl | decide | simp [U0]

theorem TP_facts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h25 : ∀ z ∈ S, 25000 ≤ z)
    (hdiv : ∀ p ∈ F0, p ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191 ∨ q = 19423) :
    ∀ q ∈ TP n, 1 < odd2 (q + 1) ∧ ∀ p : ℕ, p.Prime → p ∣ odd2 (q + 1) → p ∈ S := by
  intro q hq
  have hn0 : n ≠ 0 := by
    have := hn.2
    omega
  have hF := F0_simple S hS h25 hdiv hn0
  have h1 := Finset.mem_filter.mp hq
  have h2 := Finset.mem_filter.mp h1.1
  have hqT : q ∈ Term n := h2.1
  have hnoU : ¬ ∃ u ∈ U0, u ∣ q + 1 := h2.2
  have hne1 : odd2 (q + 1) ≠ 1 := h1.2
  have hqQ : q ∈ Qset n := (Finset.mem_filter.mp hqT).1
  have hqterm : ∀ r ∈ Qset n, ¬ r ∣ q + 1 := (Finset.mem_filter.mp hqT).2
  obtain ⟨-, -, hqf, -, hqm⟩ := Q_simple hqQ
  have hq1n : q + 1 ∣ 2 * n := qplus_dvd hn hqm hqf
  have hq0 : q + 1 ≠ 0 := Nat.succ_ne_zero q
  have hodd2pos : 0 < odd2 (q + 1) := by
    unfold odd2
    exact Nat.ordCompl_pos 2 hq0
  have hnodd2 : ¬ 2 ∣ odd2 (q + 1) := by
    unfold odd2
    exact Nat.not_dvd_ordCompl Nat.prime_two hq0
  have hodd2dvd : odd2 (q + 1) ∣ q + 1 := by
    unfold odd2
    exact Nat.ordCompl_dvd _ _
  refine ⟨by omega, ?_⟩
  intro p hp hpd
  have hpq : p ∣ q + 1 := hpd.trans hodd2dvd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hnodd2 hpd
  have hpn : p ∣ n := by
    have : p ∣ 2 * n := hpq.trans hq1n
    rcases (Nat.Prime.dvd_mul hp).mp this with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
    · exact h
  rw [hS]
  refine ⟨hp, hp2, ?_⟩
  by_contra hsq
  rcases Nat.lt_or_ge 19423 p with hbig | hsmall19
  · have hpQ : p ∈ Qset n :=
      Q_mem.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩, hp2, hsq, hbig⟩
    exact hqterm p hpQ hpq
  · have hcases := hsmall p hp hpn hsq (by omega)
    by_cases hU : p ∈ U0
    · exact hnoU ⟨p, hU, hpq⟩
    · have h6 : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 607 := by
        simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hU
        omega
      exact W2_small_nodvd hn hF hqQ h6 hpq

/-- the forest inequality (pure combinatorics) -/
theorem forest (Q : Finset ℕ) (hodd : ∀ q ∈ Q, 3 ≤ q ∧ q % 2 = 1)
    (hsingle : ∀ r ∈ Q, ∀ q ∈ Q, ∀ q' ∈ Q, r ∣ q + 1 → r ∣ q' + 1 → q = q') :
    ∏ q ∈ Q, (1 + 1 / (q : ℚ)) ≤
      ∏ q ∈ Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q + 1), (1 + 2 / ((q : ℚ) - 1)) := by
  revert hodd hsingle
  refine Finset.induction_on_min Q ?_ ?_
  · intro _ _
    simp
  · intro t Q' hlt ih hodd hsingle
    have htQ : t ∉ Q' := fun h => lt_irrefl _ (hlt t h)
    have hodd' : ∀ q ∈ Q', 3 ≤ q ∧ q % 2 = 1 :=
      fun q hq => hodd q (Finset.mem_insert_of_mem hq)
    have hsingle' : ∀ r ∈ Q', ∀ q ∈ Q', ∀ q' ∈ Q', r ∣ q + 1 → r ∣ q' + 1 → q = q' :=
      fun r hr q hq q' hq' => hsingle r (Finset.mem_insert_of_mem hr) q
        (Finset.mem_insert_of_mem hq) q' (Finset.mem_insert_of_mem hq')
    have ih' := ih hodd' hsingle'
    obtain ⟨ht3, hto⟩ := hodd t (Finset.mem_insert_self t Q')
    have htQ3 : (3 : ℚ) ≤ t := by exact_mod_cast ht3
    have hf0 : ∀ q ∈ Q', (0 : ℚ) ≤ 1 + 2 / ((q : ℚ) - 1) := by
      intro q hq
      have h3 : (3 : ℚ) ≤ q := by exact_mod_cast (hodd' q hq).1
      have h1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have h2 : (0 : ℚ) < 2 / ((q : ℚ) - 1) := div_pos (by norm_num) h1
      linarith
    have hA0 : (0 : ℚ) ≤ ∏ q ∈ Q', (1 + 1 / (q : ℚ)) :=
      Finset.prod_nonneg (fun q _ => by positivity)
    have ht0 : (0 : ℚ) ≤ 1 + 1 / (t : ℚ) := by positivity
    -- t is a terminal of insert t Q'
    have ht' : ∀ r, r = t ∨ r ∈ Q' → ¬ r ∣ t + 1 := by
      intro r hr hdvd
      rcases hr with hrt | hr'
      · rw [hrt] at hdvd
        have h1 : t ∣ 1 := (Nat.dvd_add_right (dvd_refl t)).mp hdvd
        have h2 := Nat.le_of_dvd one_pos h1
        omega
      · have hrle : r ≤ t + 1 := Nat.le_of_dvd (by omega) hdvd
        have hrgt := hlt r hr'
        have hro := (hodd' r hr').2
        omega
    have hC' : (∃ q1 ∈ Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1), t ∣ q1 + 1) ∨
        ¬ (∃ q1 ∈ Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1), t ∣ q1 + 1) := em _
    rcases hC' with hC | hC
    · -- case B
      obtain ⟨q1, hq1, hdt⟩ := hC
      have hq1' := Finset.mem_filter.mp hq1
      have hTQ_eq : (insert t Q').filter (fun q => ∀ r ∈ insert t Q', ¬ r ∣ q + 1) =
          insert t ((Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1)).erase q1) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hq | hq, H⟩
          · exact Or.inl hq
          · refine Or.inr ⟨?_, hq, fun r hr => H r (Or.inr hr)⟩
            intro h
            rw [h] at H
            exact H t (Or.inl rfl) hdt
        · rintro (hq | ⟨hne, hq, H⟩)
          · exact ⟨Or.inl hq, by rw [hq]; exact ht'⟩
          · refine ⟨Or.inr hq, ?_⟩
            intro r hr
            rcases hr with hr | hr
            · rw [hr]
              intro hdq
              exact hne (hsingle t (Finset.mem_insert_self t Q') q (Finset.mem_insert_of_mem hq)
                q1 (Finset.mem_insert_of_mem hq1'.1) hdq hdt)
            · exact H r hr
      have htnot : t ∉ (Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1)).erase q1 :=
        fun h => htQ (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      have hR0 : (0 : ℚ) ≤ ∏ q ∈ (Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1)).erase q1,
          (1 + 2 / ((q : ℚ) - 1)) :=
        Finset.prod_nonneg (fun q hq =>
          hf0 q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)
      have hsplit := Finset.mul_prod_erase (Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1))
        (fun q : ℕ => (1 + 2 / ((q : ℚ) - 1))) hq1
      rw [← hsplit] at ih'
      rw [Finset.prod_insert htQ, hTQ_eq, Finset.prod_insert htnot]
      -- q1 >= 2t - 1
      have hq1odd := (hodd' q1 hq1'.1).2
      have hq13 := (hodd' q1 hq1'.1).1
      have hge : 2 * t ≤ q1 + 1 := by
        obtain ⟨m, hm⟩ := hdt
        have hm2 : 2 ≤ m := by
          by_contra hlt2
          have : m = 0 ∨ m = 1 := by omega
          rcases this with h0 | h0 <;> rw [h0] at hm <;> omega
        have := Nat.mul_le_mul_left t hm2
        omega
      have hge' : (2 : ℚ) * t ≤ q1 + 1 := by exact_mod_cast hge
      have hq1ge : (3 : ℚ) ≤ q1 := by exact_mod_cast hq13
      have hx : 2 / ((q1 : ℚ) - 1) ≤ 1 / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have hy : (1 + 1 / (t : ℚ)) * (1 + 1 / ((t : ℚ) - 1)) = 1 + 2 / ((t : ℚ) - 1) := by
        have h1 : (t : ℚ) ≠ 0 := by intro h; rw [h] at htQ3; norm_num at htQ3
        have h2 : (t : ℚ) - 1 ≠ 0 := by intro h; linarith
        first | (field_simp; ring) | field_simp
      have hkey : (1 + 1 / (t : ℚ)) * (1 + 2 / ((q1 : ℚ) - 1)) ≤ 1 + 2 / ((t : ℚ) - 1) := by
        calc (1 + 1 / (t : ℚ)) * (1 + 2 / ((q1 : ℚ) - 1))
            ≤ (1 + 1 / (t : ℚ)) * (1 + 1 / ((t : ℚ) - 1)) := by
              apply mul_le_mul_of_nonneg_left _ ht0
              linarith
          _ = 1 + 2 / ((t : ℚ) - 1) := hy
      calc (1 + 1 / (t : ℚ)) * ∏ q ∈ Q', (1 + 1 / (q : ℚ))
          ≤ (1 + 1 / (t : ℚ)) * ((1 + 2 / ((q1 : ℚ) - 1)) *
              ∏ q ∈ (Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1)).erase q1,
                (1 + 2 / ((q : ℚ) - 1))) := mul_le_mul_of_nonneg_left ih' ht0
        _ = ((1 + 1 / (t : ℚ)) * (1 + 2 / ((q1 : ℚ) - 1))) *
              ∏ q ∈ (Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1)).erase q1,
                (1 + 2 / ((q : ℚ) - 1)) := by ring
        _ ≤ (1 + 2 / ((t : ℚ) - 1)) *
              ∏ q ∈ (Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1)).erase q1,
                (1 + 2 / ((q : ℚ) - 1)) := mul_le_mul_of_nonneg_right hkey hR0
    · -- case A
      have hC'' : ∀ q1 ∈ Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1), ¬ t ∣ q1 + 1 :=
        fun q1 h hd => hC ⟨q1, h, hd⟩
      have hTQ_eq : (insert t Q').filter (fun q => ∀ r ∈ insert t Q', ¬ r ∣ q + 1) =
          insert t (Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hq | hq, H⟩
          · exact Or.inl hq
          · exact Or.inr ⟨hq, fun r hr => H r (Or.inr hr)⟩
        · rintro (hq | ⟨hq, H⟩)
          · exact ⟨Or.inl hq, by rw [hq]; exact ht'⟩
          · refine ⟨Or.inr hq, ?_⟩
            intro r hr
            rcases hr with hr | hr
            · rw [hr]
              exact hC'' q (Finset.mem_filter.mpr ⟨hq, H⟩)
            · exact H r hr
      have htnot : t ∉ Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1) :=
        fun h => htQ (Finset.mem_filter.mp h).1
      rw [Finset.prod_insert htQ, hTQ_eq, Finset.prod_insert htnot]
      have hft0 : (0 : ℚ) ≤ 1 + 2 / ((t : ℚ) - 1) := by
        have h1 : (0 : ℚ) < (t : ℚ) - 1 := by linarith
        have h2 : (0 : ℚ) < 2 / ((t : ℚ) - 1) := div_pos (by norm_num) h1
        linarith
      have hle : 1 + 1 / (t : ℚ) ≤ 1 + 2 / ((t : ℚ) - 1) := by
        have : 1 / (t : ℚ) ≤ 2 / ((t : ℚ) - 1) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
        linarith
      calc (1 + 1 / (t : ℚ)) * ∏ q ∈ Q', (1 + 1 / (q : ℚ))
          ≤ (1 + 2 / ((t : ℚ) - 1)) * ∏ q ∈ Q', (1 + 1 / (q : ℚ)) :=
            mul_le_mul_of_nonneg_right hle hA0
        _ ≤ (1 + 2 / ((t : ℚ) - 1)) *
              ∏ q ∈ Q'.filter (fun q => ∀ r ∈ Q', ¬ r ∣ q + 1), (1 + 2 / ((q : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left ih' hft0


end J115



namespace J115


/-! ### comp_expansion -/

theorem W3_smooth_sum (S : Finset ℕ) (hp : ∀ z ∈ S, z.Prime) (M' : Finset ℕ)
    (hM' : ∀ m ∈ M', ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S) :
    ∑ m ∈ M', (1 : ℝ) / (m : ℝ) ≤ ∏ z ∈ S, (1 + 1 / ((z : ℝ) - 1)) := by
  classical
  obtain ⟨f, hf_def⟩ : ∃ f : ℕ →* ℝ, ∀ m, f m = ((m : ℝ))⁻¹ :=
    ⟨{ toFun := fun m => ((m : ℝ))⁻¹
       map_one' := by simp
       map_mul' := by
         intro a b
         show ((a * b : ℕ) : ℝ)⁻¹ = ((a : ℝ))⁻¹ * ((b : ℝ))⁻¹
         rw [Nat.cast_mul, mul_inv] }, fun m => rfl⟩
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hpp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hp0 : (0 : ℝ) < ((p : ℝ))⁻¹ := inv_pos.2 (by linarith)
    rw [hf_def, Real.norm_eq_abs, abs_of_pos hp0]
    exact inv_lt_one_of_one_lt₀ h1
  obtain ⟨_, hsum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hf S
  have hmem : ∀ m ∈ M', m ∈ Nat.factoredNumbers S :=
    fun m hm => Nat.mem_factoredNumbers'.2 (hM' m hm)
  have hle := sum_le_hasSum (M'.subtype (· ∈ Nat.factoredNumbers S))
    (fun i _ => by show 0 ≤ f (i : ℕ); rw [hf_def]; positivity) hsum
  have e : ∑ i ∈ M'.subtype (· ∈ Nat.factoredNumbers S), f (i : ℕ) = ∑ m ∈ M', f m :=
    Finset.sum_subtype_of_mem (fun m => f m) hmem
  have hprod : ∏ p ∈ S with p.Prime, (1 - f p)⁻¹ = ∏ z ∈ S, (1 + 1 / ((z : ℝ) - 1)) := by
    rw [Finset.filter_true_of_mem (fun z hz => hp z hz)]
    apply Finset.prod_congr rfl
    intro z hz
    have h1 : (1 : ℝ) < z := by exact_mod_cast (hp z hz).one_lt
    have h2 : (z : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < z - 1).ne'
    have h3 : (z : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < z).ne'
    rw [hf_def]
    have key : (1 - ((z : ℝ))⁻¹) * (1 + 1 / ((z : ℝ) - 1)) = 1 := by
      field_simp
      ring
    exact inv_eq_of_mul_eq_one_right key
  calc ∑ m ∈ M', (1 : ℝ) / (m : ℝ) = ∑ m ∈ M', f m :=
        Finset.sum_congr rfl (fun m _ => by rw [hf_def, one_div])
    _ ≤ ∏ p ∈ S with p.Prime, (1 - f p)⁻¹ := e.symm.le.trans hle
    _ = _ := hprod

theorem comp_expansion (S : Finset ℕ) (hp : ∀ z ∈ S, z.Prime) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 1 < m ∧ ¬ m.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S) :
    1 + ∑ z ∈ S, 1 / (z : ℚ) + ∑ m ∈ M, 1 / (m : ℚ) ≤ ∏ z ∈ S, (1 + 1 / ((z : ℚ) - 1)) := by
  classical
  have h1S : (1 : ℕ) ∉ S ∪ M := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact absurd (hp 1 h) Nat.not_prime_one
    · exact absurd (hM 1 h).1 (lt_irrefl 1)
  have hdisj : Disjoint S M := by
    rw [Finset.disjoint_left]
    intro z hz hzM
    exact (hM z hzM).2.1 (hp z hz)
  have H := W3_smooth_sum S hp (insert 1 (S ∪ M)) (by
    intro m hm p hpp hpd
    rcases Finset.mem_insert.1 hm with hm1 | hm
    · exfalso
      rw [hm1] at hpd
      exact hpp.one_lt.ne' (Nat.dvd_one.1 hpd)
    · rcases Finset.mem_union.1 hm with hm | hm
      · have := (Nat.prime_dvd_prime_iff_eq hpp (hp m hm)).1 hpd
        rw [this]
        exact hm
      · exact (hM m hm).2.2 p hpp hpd)
  rw [Finset.sum_insert h1S, Finset.sum_union hdisj] at H
  have H2 : (((1 + ∑ z ∈ S, 1 / (z : ℚ) + ∑ m ∈ M, 1 / (m : ℚ) : ℚ)) : ℝ) ≤
      ((∏ z ∈ S, (1 + 1 / ((z : ℚ) - 1)) : ℚ) : ℝ) := by
    push_cast
    simpa [add_assoc] using H
  exact Rat.cast_le.1 H2

/-! ### mersenne_sum -/

theorem mersenne_sum (T : Finset ℕ) (h : ∀ q ∈ T, 18000000 ≤ q ∧ ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∑ q ∈ T, (2 : ℚ) / ((q : ℚ) - 1) ≤ 12 / 10 ^ 8 := by
  classical
  have hk : ∀ q ∈ T, q + 1 = 2 ^ (Nat.log 2 (q + 1)) := by
    intro q hq
    obtain ⟨_, k, hk⟩ := h q hq
    rw [hk, Nat.log_pow (by norm_num : 1 < 2)]
  have h25 : ∀ q ∈ T, 25 ≤ Nat.log 2 (q + 1) := by
    intro q hq
    by_contra hlt
    push Not at hlt
    have h1 := hk q hq
    have h2 : 2 ^ (Nat.log 2 (q + 1)) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
    have h4 := (h q hq).1
    omega
  have hterm : ∀ q ∈ T, (2 : ℚ) / ((q : ℚ) - 1) ≤
      (33554432 / 16777215 : ℚ) * (1 / 2 ^ (Nat.log 2 (q + 1))) := by
    intro q hq
    have h1 : ((q : ℚ) + 1) = 2 ^ (Nat.log 2 (q + 1)) := by exact_mod_cast hk q hq
    have h2 : (2 : ℚ) ^ 25 ≤ 2 ^ (Nat.log 2 (q + 1)) := pow_le_pow_right₀ (by norm_num) (h25 q hq)
    have h2' : (33554432 : ℚ) ≤ (q : ℚ) + 1 := by
      rw [h1]
      calc (33554432 : ℚ) = 2 ^ 25 := by norm_num
        _ ≤ _ := h2
    have hq0 : (18000000 : ℚ) ≤ q := by exact_mod_cast (h q hq).1
    rw [← h1, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hinj : Set.InjOn (fun q => Nat.log 2 (q + 1)) (T : Set ℕ) := by
    intro a ha b hb hab
    have hab' : Nat.log 2 (a + 1) = Nat.log 2 (b + 1) := hab
    have e : a + 1 = b + 1 := by
      calc a + 1 = 2 ^ (Nat.log 2 (a + 1)) := hk a ha
        _ = 2 ^ (Nat.log 2 (b + 1)) := by rw [hab']
        _ = b + 1 := (hk b hb).symm
    omega
  calc ∑ q ∈ T, (2 : ℚ) / ((q : ℚ) - 1)
      ≤ ∑ q ∈ T, (33554432 / 16777215 : ℚ) * (1 / 2 ^ (Nat.log 2 (q + 1))) :=
        Finset.sum_le_sum hterm
    _ = (33554432 / 16777215 : ℚ) * ∑ q ∈ T, (1 : ℚ) / 2 ^ (Nat.log 2 (q + 1)) := by
        rw [Finset.mul_sum]
    _ = (33554432 / 16777215 : ℚ) *
          ∑ k ∈ T.image (fun q => Nat.log 2 (q + 1)), (1 : ℚ) / 2 ^ k := by
        rw [Finset.sum_image (f := fun k : ℕ => (1 : ℚ) / 2 ^ k) hinj]
    _ ≤ (33554432 / 16777215 : ℚ) * (2 / 2 ^ 25) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply geom_any
        intro k hk'
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk'
        exact h25 q hq
    _ ≤ 12 / 10 ^ 8 := by norm_num

/-! ### pureS_sum -/

theorem W3_par_gen (K : Finset ℕ) (L : ℕ) (hK : ∀ k ∈ K, L ≤ k)
    (hpar : ∀ k ∈ K, ∀ k' ∈ K, k % 2 = k' % 2) :
    ∑ k ∈ K, (1 : ℚ) / 2 ^ k ≤ (4 / 3) / 2 ^ L := by
  by_cases hall : ∀ k ∈ K, k % 2 = L % 2
  · exact geom_par K L (fun k hk => ⟨hK k hk, by have := hall k hk; omega⟩)
  · push Not at hall
    obtain ⟨k1, hk1, hk1'⟩ := hall
    have h := geom_par K (L + 1) (fun k hk => by
      have h1 := hK k hk
      have h2 := hpar k hk k1 hk1
      omega)
    refine h.trans ?_
    have hx : (0 : ℚ) < 2 ^ L := by positivity
    rw [pow_succ, div_le_div_iff₀ (by positivity) hx]
    nlinarith

theorem W3_fiber (Fm : Finset ℕ) (m L : ℕ)
    (hfac : ∀ q ∈ Fm, q + 1 = 2 ^ ((q + 1).factorization 2) * m)
    (hL : ∀ q ∈ Fm, L ≤ (q + 1).factorization 2)
    (hpar : ∀ q ∈ Fm, ∀ q' ∈ Fm, (q + 1).factorization 2 % 2 = (q' + 1).factorization 2 % 2) :
    ∑ q ∈ Fm, (1 : ℚ) / 2 ^ ((q + 1).factorization 2) ≤ (4 / 3) / 2 ^ L := by
  classical
  have hinj : Set.InjOn (fun q => (q + 1).factorization 2) (Fm : Set ℕ) := by
    intro a ha b hb hab
    have hab' : (a + 1).factorization 2 = (b + 1).factorization 2 := hab
    have e : a + 1 = b + 1 := by
      calc a + 1 = 2 ^ ((a + 1).factorization 2) * m := hfac a ha
        _ = 2 ^ ((b + 1).factorization 2) * m := by rw [hab']
        _ = b + 1 := (hfac b hb).symm
    omega
  have e : ∑ q ∈ Fm, (1 : ℚ) / 2 ^ ((q + 1).factorization 2) =
      ∑ k ∈ Fm.image (fun q => (q + 1).factorization 2), (1 : ℚ) / 2 ^ k :=
    (Finset.sum_image (f := fun k : ℕ => (1 : ℚ) / 2 ^ k) hinj).symm
  rw [e]
  apply W3_par_gen
  · intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
    exact hL q hq
  · intro k hk k' hk'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hk'
    exact hpar q hq q' hq'

theorem W3_pow2_mod3 (k : ℕ) : (k % 2 = 0 → 2 ^ k % 3 = 1) ∧ (k % 2 = 1 → 2 ^ k % 3 = 2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := ih
    constructor <;> intro h <;> omega

theorem W3_k_parity (k m N : ℕ) (hN : N = 2 ^ k * m) (h3 : N % 3 = 2)
    (hm : m % 3 = 1 ∨ m % 3 = 2) : (k % 2 = 0 ↔ m % 3 = 2) := by
  have h2k := W3_pow2_mod3 k
  have hmul : (2 ^ k * m) % 3 = ((2 ^ k % 3) * (m % 3)) % 3 := Nat.mul_mod _ _ _
  rw [← hN, h3] at hmul
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [h2k.1 hk] at hmul
    rcases hm with hm | hm <;> rw [hm] at hmul <;> omega
  · rw [h2k.2 hk] at hmul
    rcases hm with hm | hm <;> rw [hm] at hmul <;> omega

theorem W3_klow2 (q m k : ℕ) (hq : 18000000 ≤ q) (e : q + 1 = 2 ^ k * m) (hk1 : 1 ≤ k)
    (hm : m ≤ 9000000) : 2 ≤ k := by
  by_contra hlt
  have hk : k = 1 := by omega
  rw [hk] at e
  norm_num at e
  omega

theorem W3_klow3 (q m k : ℕ) (hq : 18000000 ≤ q) (e : q + 1 = 2 ^ k * m) (hk1 : 1 ≤ k)
    (hm : m ≤ 4500000) : 3 ≤ k := by
  by_contra hlt
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with hk | hk <;> rw [hk] at e <;> norm_num at e <;> omega

/-- weight of a prime `z ∈ S` -/
def W3_w (z : ℕ) : ℚ :=
  1 / 3 + (if 9000000 < z then 1 else 0) + (if 4500000 < z ∧ z ≤ 9000000 then 1 / 3 else 0)

theorem W3_w_nonneg (z : ℕ) : 0 ≤ W3_w z := by
  unfold W3_w
  split_ifs <;> norm_num

theorem W3_inv_sub (z : ℚ) (hz : 25000 ≤ z) : 1 / (z - 1) ≤ (25000 / 24999) * (1 / z) := by
  have hz0 : 0 < z := by linarith
  have hz1 : 0 < z - 1 := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ hz1 (mul_pos (by norm_num) hz0)]
  nlinarith

theorem W3_comp_sum (S : Finset ℕ) (hp : ∀ z ∈ S, z.Prime) (h25 : ∀ z ∈ S, 25000 ≤ z)
    (hT : ∑ z ∈ S, 1 / (z : ℚ) ≤ 1 / 25000) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 1 < m ∧ ¬ m.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S) :
    ∑ m ∈ M, 1 / (m : ℚ) ≤ 1 / 312475000 := by
  have hce := comp_expansion S hp M hM
  have hT0 : 0 ≤ ∑ z ∈ S, 1 / (z : ℚ) := Finset.sum_nonneg (fun z _ => by positivity)
  have hz25 : ∀ z ∈ S, (25000 : ℚ) ≤ z := fun z hz => by exact_mod_cast h25 z hz
  have hAnn : ∀ z ∈ S, 0 ≤ 1 / ((z : ℚ) - 1) := fun z hz => by
    have := hz25 z hz
    have : (0 : ℚ) < (z : ℚ) - 1 := by linarith
    exact one_div_nonneg.2 this.le
  have hAle : ∑ z ∈ S, 1 / ((z : ℚ) - 1) ≤ (25000 / 24999) * ∑ z ∈ S, 1 / (z : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun z hz => W3_inv_sub z (hz25 z hz))
  have hA1 : ∑ z ∈ S, 1 / ((z : ℚ) - 1) < 1 := by linarith
  have hprod := prod_one_add_le_inv S (fun z => 1 / ((z : ℚ) - 1)) hAnn hA1
  have hA0 : 0 ≤ ∑ z ∈ S, 1 / ((z : ℚ) - 1) := Finset.sum_nonneg hAnn
  set T := ∑ z ∈ S, 1 / (z : ℚ) with hTdef
  set A := ∑ z ∈ S, 1 / ((z : ℚ) - 1) with hAdef
  have hpos : (0 : ℚ) < 1 - 25000 / 24999 * T := by linarith
  have hinv : 1 / (1 - A) ≤ 1 / (1 - 25000 / 24999 * T) :=
    one_div_le_one_div_of_le hpos (by linarith)
  have hkey : 1 / (1 - 25000 / 24999 * T) ≤ 1 + T + 1 / 312475000 := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg hT0 (sub_nonneg.2 hT)]
  linarith

theorem pureS_sum (S : Finset ℕ) (hp : ∀ z ∈ S, z.Prime) (h25 : ∀ z ∈ S, 25000 ≤ z)
    (hT : ∑ z ∈ S, 1 / (z : ℚ) ≤ 1 / 25000) (TP : Finset ℕ)
    (hTP : ∀ q ∈ TP, 18000000 ≤ q ∧ q % 3 = 1 ∧ q % 2 = 1 ∧ 1 < odd2 (q + 1) ∧
      ∀ p : ℕ, p.Prime → p ∣ odd2 (q + 1) → p ∈ S) :
    ∑ q ∈ TP, (2 : ℚ) / ((q : ℚ) - 1) ≤
      (18000001 / 17999999) * ((∑ z ∈ S, 1 / (z : ℚ)) / 3
        + ∑ z ∈ S.filter (fun z => 9000000 < z), 1 / (z : ℚ)
        + (∑ z ∈ S.filter (fun z => 4500000 < z ∧ z ≤ 9000000), 1 / (z : ℚ)) / 3) + 1 / 10 ^ 8 := by
  classical
  -- identity for the weights
  have hw : ∑ z ∈ S, W3_w z / (z : ℚ) = (∑ z ∈ S, 1 / (z : ℚ)) / 3
        + ∑ z ∈ S.filter (fun z => 9000000 < z), 1 / (z : ℚ)
        + (∑ z ∈ S.filter (fun z => 4500000 < z ∧ z ≤ 9000000), 1 / (z : ℚ)) / 3 := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    unfold W3_w
    split_ifs <;> ring
  -- basic facts
  have hfac : ∀ q ∈ TP, q + 1 = 2 ^ ((q + 1).factorization 2) * odd2 (q + 1) :=
    fun q _ => (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm
  have hk1 : ∀ q ∈ TP, 1 ≤ (q + 1).factorization 2 := by
    intro q hq
    have := (hTP q hq).2.2.1
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (by omega)
  have hm3 : ∀ q ∈ TP, ¬ 3 ∣ odd2 (q + 1) := by
    intro q hq h
    have h1 := (hTP q hq).2.2.2.2 3 Nat.prime_three h
    have := h25 3 h1
    omega
  have hmod : ∀ q ∈ TP, ((q + 1).factorization 2 % 2 = 0 ↔ odd2 (q + 1) % 3 = 2) := by
    intro q hq
    have h3 : (q + 1) % 3 = 2 := by have := (hTP q hq).2.1; omega
    have hm' : odd2 (q + 1) % 3 = 1 ∨ odd2 (q + 1) % 3 = 2 := by
      have := hm3 q hq; omega
    exact W3_k_parity _ _ _ (hfac q hq) h3 hm'
  -- the fibre sums
  have hfib : ∀ m ∈ TP.image (fun q => odd2 (q + 1)),
      ∑ q ∈ TP.filter (fun q => odd2 (q + 1) = m), (1 : ℚ) / 2 ^ ((q + 1).factorization 2) ≤
        (if m.Prime then W3_w m / 2 else 2 / 3) := by
    intro m hm
    obtain ⟨q0, hq0, hq0m⟩ := Finset.mem_image.1 hm
    have hfacF : ∀ q ∈ TP.filter (fun q => odd2 (q + 1) = m),
        q + 1 = 2 ^ ((q + 1).factorization 2) * m := by
      intro q hq
      have hq' := Finset.mem_filter.1 hq
      have := hfac q hq'.1
      rw [hq'.2] at this
      exact this
    have hparF : ∀ q ∈ TP.filter (fun q => odd2 (q + 1) = m),
        ∀ q' ∈ TP.filter (fun q => odd2 (q + 1) = m),
        (q + 1).factorization 2 % 2 = (q' + 1).factorization 2 % 2 := by
      intro q hq q' hq'
      have hq1 := Finset.mem_filter.1 hq
      have hq2 := Finset.mem_filter.1 hq'
      have h1 := hmod q hq1.1
      have h2 := hmod q' hq2.1
      rw [hq1.2] at h1
      rw [hq2.2] at h2
      omega
    have hk1F : ∀ q ∈ TP.filter (fun q => odd2 (q + 1) = m), 1 ≤ (q + 1).factorization 2 :=
      fun q hq => hk1 q (Finset.mem_filter.1 hq).1
    by_cases hmp : m.Prime
    · rw [if_pos hmp]
      have hmS : m ∈ S := (hTP q0 hq0).2.2.2.2 m hmp (dvd_of_eq hq0m.symm)
      by_cases c1 : 9000000 < m
      · have hw1 : W3_w m = 4 / 3 := by
          unfold W3_w
          rw [if_pos c1, if_neg (show ¬ (4500000 < m ∧ m ≤ 9000000) by omega)]
          norm_num
        have := W3_fiber _ m 1 hfacF hk1F hparF
        exact this.trans (by norm_num [hw1])
      · by_cases c2 : 4500000 < m
        · have hw1 : W3_w m = 2 / 3 := by
            unfold W3_w
            rw [if_neg c1, if_pos ⟨c2, by omega⟩]
            norm_num
          have hL2 : ∀ q ∈ TP.filter (fun q => odd2 (q + 1) = m), 2 ≤ (q + 1).factorization 2 := by
            intro q hq
            have := Finset.mem_filter.1 hq
            exact W3_klow2 q m _ (hTP q this.1).1 (hfacF q hq) (hk1F q hq) (by omega)
          have := W3_fiber _ m 2 hfacF hL2 hparF
          exact this.trans (by norm_num [hw1])
        · have hw1 : W3_w m = 1 / 3 := by
            unfold W3_w
            rw [if_neg c1, if_neg (show ¬ (4500000 < m ∧ m ≤ 9000000) by omega)]
            norm_num
          have hL3 : ∀ q ∈ TP.filter (fun q => odd2 (q + 1) = m), 3 ≤ (q + 1).factorization 2 := by
            intro q hq
            have := Finset.mem_filter.1 hq
            exact W3_klow3 q m _ (hTP q this.1).1 (hfacF q hq) (hk1F q hq) (by omega)
          have := W3_fiber _ m 3 hfacF hL3 hparF
          exact this.trans (by norm_num [hw1])
    · rw [if_neg hmp]
      have := W3_fiber _ m 1 hfacF hk1F hparF
      exact this.trans (by norm_num)
  -- the termwise bound
  obtain ⟨fq, hfq⟩ : ∃ fq : ℕ → ℚ,
      ∀ q, fq q = 1 / 2 ^ ((q + 1).factorization 2) * (1 / (odd2 (q + 1) : ℚ)) :=
    ⟨_, fun _ => rfl⟩
  have hterm : ∀ q ∈ TP, (2 : ℚ) / ((q : ℚ) - 1) ≤ (18000001 / 17999999) * 2 * fq q := by
    intro q hq
    have hq1 := (hTP q hq).1
    have e : ((q : ℚ) + 1) = 2 ^ ((q + 1).factorization 2) * (odd2 (q + 1) : ℚ) := by
      exact_mod_cast hfac q hq
    have e2 : fq q = 1 / ((q : ℚ) + 1) := by
      rw [hfq, e, div_mul_div_comm, one_mul]
    have hq0 : (18000000 : ℚ) ≤ q := by exact_mod_cast hq1
    rw [e2, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hA : ∑ q ∈ TP, (2 : ℚ) / ((q : ℚ) - 1) ≤ (18000001 / 17999999) * 2 * ∑ q ∈ TP, fq q := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  -- group by m
  have hmaps : ∀ q ∈ TP, odd2 (q + 1) ∈ TP.image (fun q => odd2 (q + 1)) :=
    fun q hq => Finset.mem_image_of_mem _ hq
  have hfw : ∑ m ∈ TP.image (fun q => odd2 (q + 1)),
      ∑ q ∈ TP.filter (fun q => odd2 (q + 1) = m), fq q = ∑ q ∈ TP, fq q :=
    Finset.sum_fiberwise_of_maps_to (g := fun q => odd2 (q + 1)) hmaps fq
  have hinner : ∀ m ∈ TP.image (fun q => odd2 (q + 1)),
      ∑ q ∈ TP.filter (fun q => odd2 (q + 1) = m), fq q ≤
        (if m.Prime then W3_w m / 2 else 2 / 3) * (1 / (m : ℚ)) := by
    intro m hm
    have e : ∑ q ∈ TP.filter (fun q => odd2 (q + 1) = m), fq q =
        (∑ q ∈ TP.filter (fun q => odd2 (q + 1) = m), (1 : ℚ) / 2 ^ ((q + 1).factorization 2))
          * (1 / (m : ℚ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      rw [hfq, (Finset.mem_filter.1 hq).2]
    rw [e]
    exact mul_le_mul_of_nonneg_right (hfib m hm) (by positivity)
  -- split into prime and non-prime m
  set Mset := TP.image (fun q => odd2 (q + 1)) with hMset
  have hsplit := Finset.sum_filter_add_sum_filter_not Mset (fun m => m.Prime)
    (fun m => ∑ q ∈ TP.filter (fun q => odd2 (q + 1) = m), fq q)
  have hPsub : Mset.filter (fun m => m.Prime) ⊆ S := by
    intro m hm
    obtain ⟨hm1, hmp⟩ := Finset.mem_filter.1 hm
    obtain ⟨q0, hq0, hq0m⟩ := Finset.mem_image.1 hm1
    exact (hTP q0 hq0).2.2.2.2 m hmp (dvd_of_eq hq0m.symm)
  have hP : ∑ m ∈ Mset.filter (fun m => m.Prime),
      ∑ q ∈ TP.filter (fun q => odd2 (q + 1) = m), fq q ≤ (1 / 2) * ∑ z ∈ S, W3_w z / (z : ℚ) := by
    calc ∑ m ∈ Mset.filter (fun m => m.Prime),
          ∑ q ∈ TP.filter (fun q => odd2 (q + 1) = m), fq q
        ≤ ∑ m ∈ Mset.filter (fun m => m.Prime), (W3_w m / 2) * (1 / (m : ℚ)) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨hm1, hmp⟩ := Finset.mem_filter.1 hm
          have := hinner m hm1
          rwa [if_pos hmp] at this
      _ ≤ ∑ z ∈ S, (W3_w z / 2) * (1 / (z : ℚ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hPsub
          intro z _ _
          exact mul_nonneg (div_nonneg (W3_w_nonneg z) (by norm_num)) (by positivity)
      _ = (1 / 2) * ∑ z ∈ S, W3_w z / (z : ℚ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          ring
  have hC : ∑ m ∈ Mset.filter (fun m => ¬ m.Prime),
      ∑ q ∈ TP.filter (fun q => odd2 (q + 1) = m), fq q ≤ (2 / 3) * (1 / 312475000) := by
    have hcs := W3_comp_sum S hp h25 hT (Mset.filter (fun m => ¬ m.Prime)) (by
      intro m hm
      obtain ⟨hm1, hmp⟩ := Finset.mem_filter.1 hm
      obtain ⟨q0, hq0, hq0m⟩ := Finset.mem_image.1 hm1
      refine ⟨?_, hmp, fun p hpp hpd => ?_⟩
      · rw [← hq0m]; exact (hTP q0 hq0).2.2.2.1
      · exact (hTP q0 hq0).2.2.2.2 p hpp (by rw [hq0m]; exact hpd))
    calc ∑ m ∈ Mset.filter (fun m => ¬ m.Prime),
          ∑ q ∈ TP.filter (fun q => odd2 (q + 1) = m), fq q
        ≤ ∑ m ∈ Mset.filter (fun m => ¬ m.Prime), (2 / 3) * (1 / (m : ℚ)) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨hm1, hmp⟩ := Finset.mem_filter.1 hm
          have := hinner m hm1
          rwa [if_neg hmp] at this
      _ = (2 / 3) * ∑ m ∈ Mset.filter (fun m => ¬ m.Prime), 1 / (m : ℚ) := by
          rw [Finset.mul_sum]
      _ ≤ (2 / 3) * (1 / 312475000) := by
          apply mul_le_mul_of_nonneg_left hcs (by norm_num)
  linarith [hA, hfw, hsplit, hP, hC, hw]

end J115

namespace J115

theorem term_sum (n : ℕ) (f : ℕ → ℚ) :
    ∑ q ∈ Term n, f q = ∑ q ∈ TF0 n, f q + ∑ q ∈ TM n, f q + ∑ q ∈ TP n, f q := by
  have h1 := Finset.sum_filter_add_sum_filter_not (Term n) (fun q => ∃ u ∈ U0, u ∣ q + 1) f
  have h2 := Finset.sum_filter_add_sum_filter_not
    ((Term n).filter (fun q => ¬ ∃ u ∈ U0, u ∣ q + 1)) (fun q => odd2 (q + 1) = 1) f
  unfold TF0 TM TP
  linarith

theorem TF0_sub (n : ℕ) : TF0 n ⊆ Term n := Finset.filter_subset _ _
theorem TM_sub (n : ℕ) : TM n ⊆ Term n := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
theorem TP_sub (n : ℕ) : TP n ⊆ Term n := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

set_option maxHeartbeats 4000000 in
theorem main_j115 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) → ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 → 4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) → 16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n → ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) → 8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n → (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191 ∨ q = 19423) → let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
  (∀ q, extra q → 126943 ≤ q) → let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
  let Q := P.filter (fun q => 19423 < q)
  let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
  ∃ q ∈ terminals, q < 18000000 := by
  intro n hn _hnsq S hS hS128 hSprod _h4 h3 h5 h7 h19 _hN _h16 _h64 h31 h223 h607 h3967 h48 hS5 h25
    h8191 _h7933 _h16381 h19423 hsmall extra _hextra P Q terminals
  show ∃ q ∈ Term n, q < 18000000
  clear terminals Q P _hextra extra _hN _hnsq
  by_contra hcon
  push_neg at hcon
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdiv : ∀ p ∈ F0, p ∣ n := by
    intro p hp
    simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  clear h3 h5 h7 h19 h31 h223 h607 h3967 h8191 h19423 _h4 _h16 _h64
  have hSprime : ∀ z ∈ S, z.Prime := fun z hz => ((hS z).1 hz).1
  have hSpos : ∀ z ∈ S, 0 < z := fun z hz => (hSprime z hz).pos
  have hT := T_le S hSpos hS5
  have hcard := card_T_bound S (fun z hz => (hS128 z hz).2) hSprod
  have hTermQ : ∀ q ∈ Term n, q ∈ Qset n := fun q hq => (Finset.mem_filter.mp hq).1
  -- the three sums
  have hTF0 : ∑ q ∈ TF0 n, (2 : ℚ) / ((q : ℚ) - 1) ≤ 45 / 10 ^ 8 :=
    tf0_sum _ (TF0_card hn S hS h25 hdiv) (fun q hq => hcon q (TF0_sub n hq))
  have hTM : ∑ q ∈ TM n, (2 : ℚ) / ((q : ℚ) - 1) ≤ 12 / 10 ^ 8 :=
    mersenne_sum _ (fun q hq => ⟨hcon q (TM_sub n hq), TM_pow2 n q hq⟩)
  have hTPs := pureS_sum S hSprime h25 hT (TP n) (fun q hq => by
    have hqT := TP_sub n hq
    have hqQ := hTermQ q hqT
    obtain ⟨_, hodd, _, _, _⟩ := Q_simple hqQ
    have hf := TP_facts hn S hS h25 hdiv hsmall q hq
    exact ⟨hcon q hqT, Q_mod3 hn S hS h25 hdiv q hqQ, hodd, hf.1, hf.2⟩)
  have hF := quad_cap S h25 hT hcard
  have hF0 : 0 ≤ (∑ z ∈ S, 1 / (z : ℚ)) / 3 + ∑ z ∈ S.filter (fun z => 9000000 < z), 1 / (z : ℚ)
      + (∑ z ∈ S.filter (fun z => 4500000 < z ∧ z ≤ 9000000), 1 / (z : ℚ)) / 3 := by positivity
  have hTot := total_bound _ _ _ _ hF hTF0 hTM hTPs hF0
  have hsum : ∑ q ∈ Term n, (2 : ℚ) / ((q : ℚ) - 1) =
      ∑ q ∈ TF0 n, (2 : ℚ) / ((q : ℚ) - 1) + ∑ q ∈ TM n, (2 : ℚ) / ((q : ℚ) - 1)
        + ∑ q ∈ TP n, (2 : ℚ) / ((q : ℚ) - 1) := term_sum n _
  have hnn : ∀ q ∈ Term n, 0 ≤ (2 : ℚ) / ((q : ℚ) - 1) := by
    intro q hq
    have : (18000000 : ℚ) ≤ q := by exact_mod_cast hcon q hq
    exact div_nonneg (by norm_num) (by linarith)
  have hA0 : 0 ≤ ∑ q ∈ Term n, (2 : ℚ) / ((q : ℚ) - 1) := Finset.sum_nonneg hnn
  have hA : ∑ q ∈ Term n, (2 : ℚ) / ((q : ℚ) - 1) ≤ 2059 / 10 ^ 8 := by
    rw [hsum]; exact hTot
  have hprodT : ∏ q ∈ Term n, (1 + (2 : ℚ) / ((q : ℚ) - 1)) ≤
      1 / (1 - ∑ q ∈ Term n, (2 : ℚ) / ((q : ℚ) - 1)) :=
    prod_one_add_le_inv (Term n) (fun q => (2 : ℚ) / ((q : ℚ) - 1)) hnn (by linarith)
  have hodd : ∀ q ∈ Qset n, 3 ≤ q ∧ q % 2 = 1 := fun q hq =>
    ⟨le_trans (by norm_num) (Q_simple hq).2.2.2.1.le, (Q_simple hq).2.1⟩
  have hf := forest (Qset n) hodd (Q_single hn)
  have hforest : ∏ q ∈ Qset n, (1 + 1 / (q : ℚ)) ≤ ∏ q ∈ Term n, (1 + 2 / ((q : ℚ) - 1)) := hf
  -- the product identity
  have hfd : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hid : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ (n.factorization p))) = 2 := by
    have h1 := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have h2 := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    have h1q : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ (n.factorization p)) = 2 * n := by
      exact_mod_cast h1
    have h2q : ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) = n := by
      exact_mod_cast h2
    have hpos : ∀ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) ≠ 0 := fun p hp =>
      pow_ne_zero _ (by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne')
    have hrw : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ (n.factorization p))) =
        ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ (n.factorization p)) / (p : ℚ) ^ (n.factorization p)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [one_add_div (hpos p hp), add_comm]
    rw [hrw, Finset.prod_div_distrib, h1q, h2q]
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  -- decomposition of the prime factors
  have hF0simple := F0_simple S hS h25 hdiv hn0
  have h2n : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by rw [hfd]; omega)
  have hset : n.primeFactors = insert 2 ((F0 ∪ Qset n) ∪ S) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inl h2
      · right
        have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
        have hpn : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
        by_cases hsq : p ^ 2 ∣ n
        · right; exact (hS p).2 ⟨hpp, h2, hsq⟩
        · left
          by_cases hle : p ≤ 19423
          · left
            have := hsmall p hpp hpn hsq (by omega)
            simp only [F0, Finset.mem_insert, Finset.mem_singleton]
            omega
          · right
            exact Q_mem.mpr ⟨hp, h2, hsq, by omega⟩
    · rintro (rfl | (hp | hp) | hp)
      · exact h2n
      · exact (hF0simple p hp).2.1
      · exact (Q_simple hp).2.2.2.2
      · exact Nat.mem_primeFactors.mpr ⟨((hS p).1 hp).1,
          (dvd_pow_self p two_ne_zero).trans ((hS p).1 hp).2.2, hn0⟩
  have hd1 : Disjoint F0 (Qset n) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have := (Q_simple hq).2.2.2.1
    simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  have hd2 : Disjoint (F0 ∪ Qset n) S := by
    rw [Finset.disjoint_left]
    intro p hp hpS
    rcases Finset.mem_union.mp hp with h | h
    · simp only [F0, Finset.mem_insert, Finset.mem_singleton] at h
      have := h25 p hpS
      omega
    · exact (Q_mem.mp h).2.2.1 ((hS p).1 hpS).2.2
  have h2not : 2 ∉ (F0 ∪ Qset n) ∪ S := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨by simp [F0], fun h => (Q_mem.mp h).2.1 rfl⟩, fun h => ((hS 2).1 h).2.1 rfl⟩
  have e1 : ∏ p ∈ F0, (1 + 1 / ((p : ℚ) ^ (n.factorization p))) = ∏ p ∈ F0, (1 + 1 / (p : ℚ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(hF0simple p hp).2.2, pow_one]
  have e2 : ∏ p ∈ Qset n, (1 + 1 / ((p : ℚ) ^ (n.factorization p))) =
      ∏ p ∈ Qset n, (1 + 1 / (p : ℚ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(Q_simple hp).2.2.1, pow_one]
  have hdecomp : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ (n.factorization p))) =
      (1 + 1 / (2 : ℚ) ^ (padicValNat 2 n)) * ((∏ p ∈ F0, (1 + 1 / (p : ℚ))) *
        (∏ q ∈ Qset n, (1 + 1 / (q : ℚ))) *
        ∏ z ∈ S, (1 + 1 / ((z : ℚ) ^ (n.factorization z)))) := by
    rw [hset, Finset.prod_insert h2not, Finset.prod_union hd2, Finset.prod_union hd1, e1, e2]
    simp [hfd]
  have hXv : ∏ p ∈ F0, (1 + 1 / (p : ℚ)) = 281474976710656 / 140740892133313 := prod_F0
  have hSpr : ∏ z ∈ S, (1 + 1 / ((z : ℚ) ^ (n.factorization z))) ≤ 625000000 / 624999999 :=
    S_prod_bound S (fun z => n.factorization z) h25
      (fun z hz => ((hSprime z hz).pow_dvd_iff_le_factorization hn0).mp ((hS z).1 hz).2.2) hT
  have hZ := two_pow_bound (padicValNat 2 n) h48
  have hYpos : 0 < ∏ q ∈ Qset n, (1 + 1 / (q : ℚ)) :=
    Finset.prod_pos (fun q _ => by positivity)
  have hWpos : 0 < ∏ z ∈ S, (1 + 1 / ((z : ℚ) ^ (n.factorization z))) :=
    Finset.prod_pos (fun q _ => by positivity)
  have hlow := lower_chain (∏ q ∈ Qset n, (1 + 1 / (q : ℚ))) (1 + 1 / (2 : ℚ) ^ (padicValNat 2 n))
    (∏ z ∈ S, (1 + 1 / ((z : ℚ) ^ (n.factorization z)))) hYpos (by positivity) hWpos hZ hSpr
    (by
      have := hid
      rw [hdecomp, hXv] at this
      linarith)
  exact final_chain _ _ hA0 hA (hforest.trans hprodT) hlow

end J115


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R2.H1 := J115.main_j115
