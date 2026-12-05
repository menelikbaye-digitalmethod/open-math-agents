import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1_H1

open Finset

private lemma congruence_count (M T q a : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun u => M * (u + 1) ≡ a [MOD q])).card ≤ T / q + 1 := by
  classical
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun u => u / q)
  · intro u hu
    have hu' := mem_range.mp (mem_filter.mp hu).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro u hu v hv heq
    have he := ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm).cancel_left_of_coprime hq
    have hmod : u % q = v % q := Nat.ModEq.add_right_cancel' 1 he
    have hu' := Nat.mod_add_div u q
    have hv' := Nat.mod_add_div v q
    change u / q = v / q at heq
    rw [heq, hmod] at hu'
    omega

private lemma congruence_count_real {M T q a : ℕ} (hq : q.Coprime M) (hqT : q ≤ T) (hq0 : 0 < q) :
    (((range T).filter (fun u => M * (u + 1) ≡ a [MOD q])).card : ℝ) ≤ 2 * (T : ℝ) / q := by
  have h1 : ((range T).filter (fun u => M * (u + 1) ≡ a [MOD q])).card ≤ T / q + 1 :=
    congruence_count M T q a hq
  have h2 : 1 ≤ T / q := Nat.div_pos hqT hq0
  have h3 : ((range T).filter (fun u => M * (u + 1) ≡ a [MOD q])).card ≤ 2 * (T / q) := by omega
  have h4 : (T / q) * q ≤ T := Nat.div_mul_le_self T q
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  rw [le_div_iff₀ hqR]
  have h5 : ((range T).filter (fun u => M * (u + 1) ≡ a [MOD q])).card * q ≤ 2 * T := by
    calc ((range T).filter (fun u => M * (u + 1) ≡ a [MOD q])).card * q
        ≤ 2 * (T / q) * q := Nat.mul_le_mul_right q h3
      _ = 2 * ((T / q) * q) := by ring
      _ ≤ 2 * T := Nat.mul_le_mul_left 2 h4
  exact_mod_cast h5

private lemma mod_set_count_real {M T q : ℕ} {S : Finset ℕ}
    (hM : 1 < M) (hq : q.Coprime M) (hqT : q ≤ T) (hq0 : 0 < q) :
    (((range T).filter (fun u => (M * (u + 1) - 1) % q ∈ S)).card : ℝ) ≤
      (S.card : ℝ) * (2 * (T : ℝ) / q) := by
  classical
  have hsub :
      (range T).filter (fun u => (M * (u + 1) - 1) % q ∈ S) ⊆
        S.biUnion (fun r => (range T).filter (fun u => M * (u + 1) ≡ r + 1 [MOD q])) := by
    intro u hu
    rw [mem_filter] at hu
    refine mem_biUnion.mpr ⟨(M * (u + 1) - 1) % q, hu.2, mem_filter.mpr ⟨hu.1, ?_⟩⟩
    have hge : 1 ≤ M * (u + 1) := by
      have : 1 ≤ u + 1 := Nat.succ_pos u
      nlinarith
    have hmod : M * (u + 1) - 1 ≡ (M * (u + 1) - 1) % q [MOD q] := (Nat.mod_modEq _ _).symm
    have hadd := hmod.add_right 1
    rwa [Nat.sub_add_cancel hge] at hadd
  have hle :
      ((range T).filter (fun u => (M * (u + 1) - 1) % q ∈ S)).card ≤
        ∑ r ∈ S, ((range T).filter (fun u => M * (u + 1) ≡ r + 1 [MOD q])).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hleR :
      (((range T).filter (fun u => (M * (u + 1) - 1) % q ∈ S)).card : ℝ) ≤
        ∑ r ∈ S, (((range T).filter (fun u => M * (u + 1) ≡ r + 1 [MOD q])).card : ℝ) := by
    exact_mod_cast hle
  calc (((range T).filter (fun u => (M * (u + 1) - 1) % q ∈ S)).card : ℝ)
      ≤ ∑ r ∈ S, (((range T).filter (fun u => M * (u + 1) ≡ r + 1 [MOD q])).card : ℝ) := hleR
    _ ≤ ∑ _r ∈ S, (2 * (T : ℝ) / q) :=
        sum_le_sum (fun r _ => congruence_count_real hq hqT hq0)
    _ = (S.card : ℝ) * (2 * (T : ℝ) / q) := by simp

private lemma digit_high_implies_carry {p n j : ℕ} (hp : 0 < p) (hj : 1 ≤ j)
    (hdig : p ≤ 2 * ((n / p ^ (j - 1)) % p)) :
    p ^ j ≤ 2 * (n % p ^ j) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hdig
  have hpm : 0 < p ^ m := pow_pos hp m
  have hdiv : (n % (p ^ m * p)) / p ^ m = (n / p ^ m) % p := by
    have h1 : n = n % (p ^ m * p) + (p ^ m * p) * (n / (p ^ m * p)) := by
      have := Nat.div_add_mod n (p ^ m * p)
      linarith
    have h2 : n / p ^ m = (n % (p ^ m * p)) / p ^ m + p * (n / (p ^ m * p)) := by
      conv_lhs => rw [h1]
      rw [show (p ^ m * p) * (n / (p ^ m * p)) = p ^ m * (p * (n / (p ^ m * p))) by ring]
      rw [Nat.add_mul_div_left _ _ hpm]
    rw [h2, Nat.add_mul_mod_self_left]
    exact (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
      rw [mul_comm]
      exact Nat.mod_lt n (mul_pos hp hpm)))).symm
  have hle : ((n / p ^ m) % p) * p ^ m ≤ n % (p ^ m * p) := by
    rw [← hdiv]
    exact Nat.div_mul_le_self _ _
  have hpow : p ^ (m + 1) = p * p ^ m := by rw [pow_succ']
  rw [pow_succ]
  calc p ^ m * p = p * p ^ m := by ring
    _ ≤ 2 * ((n / p ^ m) % p) * p ^ m := Nat.mul_le_mul_right _ hdig
    _ = 2 * (((n / p ^ m) % p) * p ^ m) := by ring
    _ ≤ 2 * (n % (p ^ m * p)) := Nat.mul_le_mul_left 2 hle

private lemma digit_mod_pow {n p L s : ℕ} (hp : 0 < p) (hs : s < L) :
    ((n % p ^ L) / p ^ s) % p = (n / p ^ s) % p := by
  have hps : 0 < p ^ s := pow_pos hp s
  have hsplit : p ^ L = p ^ s * (p * p ^ (L - s - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have h1 : n = n % p ^ L + p ^ s * (p * (p ^ (L - s - 1) * (n / p ^ L))) := by
    have hdm := Nat.div_add_mod n (p ^ L)
    rw [show p ^ s * (p * (p ^ (L - s - 1) * (n / p ^ L))) = p ^ L * (n / p ^ L) by rw [hsplit]; ring]
    omega
  have h2 : n / p ^ s = (n % p ^ L) / p ^ s + p * (p ^ (L - s - 1) * (n / p ^ L)) := by
    conv_lhs => rw [h1]
    rw [Nat.add_mul_div_left _ _ hps]
  rw [h2, Nat.add_mul_mod_self_left]

private lemma digit_div_pow {r p v s : ℕ} :
    ((r / p ^ v) / p ^ s) % p = (r / p ^ (v + s)) % p := by
  rw [Nat.div_div_eq_div_mul, pow_add]

private lemma six_pow_le_factor (d : ℕ) :
    6 ^ d ≤ 6 * 7 ^ (d / 5) * 5 ^ d := by
  have hdiv : d = 5 * (d / 5) + d % 5 := (Nat.div_add_mod d 5).symm
  have hrem : d % 5 < 5 := Nat.mod_lt d (by norm_num)
  have h5 : 6 ^ 5 ≤ 7 * 5 ^ 5 := by norm_num
  have hr : 6 ^ (d % 5) ≤ 6 * 5 ^ (d % 5) := by
    interval_cases (d % 5) <;> norm_num
  calc 6 ^ d = 6 ^ (5 * (d / 5) + d % 5) := by rw [← hdiv]
    _ = (6 ^ 5) ^ (d / 5) * 6 ^ (d % 5) := by rw [pow_add, pow_mul]
    _ ≤ (7 * 5 ^ 5) ^ (d / 5) * (6 * 5 ^ (d % 5)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h5 _) hr
    _ = 6 * 7 ^ (d / 5) * ((5 ^ 5) ^ (d / 5) * 5 ^ (d % 5)) := by rw [mul_pow]; ring
    _ = 6 * 7 ^ (d / 5) * 5 ^ (5 * (d / 5) + d % 5) := by rw [pow_add, pow_mul]
    _ = 6 * 7 ^ (d / 5) * 5 ^ d := by rw [← hdiv]

private lemma log_two_n_ge {k M T d p u : ℕ}
    (hk : 2 ≤ k) (hM : k + 1 < M) (hT : 1 < T) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpT : p ^ (2 * d + 1) ≤ T) (hu : T * 5 ^ d / 6 ^ d ≤ u) :
    Nat.log p T - d / 5 ≤ Nat.log p (2 * (M * (u + 1) - 1)) := by
  have hm_ge : 2 * d + 1 ≤ Nat.log p T := Nat.le_log_of_pow_le hp.one_lt hpT
  have hm_le : p ^ Nat.log p T ≤ T := Nat.pow_log_le_self p (by omega)
  have h6u : T * 5 ^ d < 6 ^ d * (u + 1) := by
    have h1 : T * 5 ^ d < (T * 5 ^ d / 6 ^ d + 1) * 6 ^ d := by
      have := Nat.div_add_mod (T * 5 ^ d) (6 ^ d)
      have hlt := Nat.mod_lt (T * 5 ^ d) (by positivity : 0 < 6 ^ d)
      nlinarith
    have h2 : (T * 5 ^ d / 6 ^ d + 1) * 6 ^ d ≤ (u + 1) * 6 ^ d :=
      Nat.mul_le_mul_right _ (by omega)
    linarith [mul_comm (u + 1) (6 ^ d)]
  have h2n : 6 * (u + 1) ≤ 2 * (M * (u + 1) - 1) := by
    have : 4 ≤ M := by omega
    have hMu : 4 * (u + 1) ≤ M * (u + 1) := Nat.mul_le_mul_right _ this
    omega
  have h6fac : 6 ^ d ≤ 6 * p ^ (d / 5) * 5 ^ d :=
    (six_pow_le_factor d).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp7 _)))
  have hsub : Nat.log p T - d / 5 + d / 5 = Nat.log p T := by omega
  have hmul : 6 ^ d * p ^ (Nat.log p T - d / 5) ≤ 6 ^ d * (2 * (M * (u + 1) - 1)) := by
    calc 6 ^ d * p ^ (Nat.log p T - d / 5)
        ≤ (6 * p ^ (d / 5) * 5 ^ d) * p ^ (Nat.log p T - d / 5) := Nat.mul_le_mul_right _ h6fac
      _ = 6 * 5 ^ d * (p ^ (Nat.log p T - d / 5) * p ^ (d / 5)) := by ring
      _ = 6 * 5 ^ d * p ^ Nat.log p T := by rw [← pow_add, hsub]
      _ ≤ 6 * 5 ^ d * T := Nat.mul_le_mul_left _ hm_le
      _ = 6 * (T * 5 ^ d) := by ring
      _ ≤ 6 * (6 ^ d * (u + 1)) := Nat.mul_le_mul_left 6 (le_of_lt h6u)
      _ = 6 ^ d * (6 * (u + 1)) := by ring
      _ ≤ 6 ^ d * (2 * (M * (u + 1) - 1)) := Nat.mul_le_mul_left _ h2n
  have hpow : p ^ (Nat.log p T - d / 5) ≤ 2 * (M * (u + 1) - 1) :=
    Nat.le_of_mul_le_mul_left hmul (by positivity)
  exact Nat.le_log_of_pow_le hp.one_lt hpow

private def digitWeight (p d : ℕ) (a b : ℝ) : ℝ :=
  if p ≤ 2 * d then b else a

private lemma sum_prod_digits {p : ℕ} (hp : 0 < p) (a b : ℝ) (m : ℕ) :
    ∑ x ∈ range (p ^ m), (∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) a b) =
      (∑ d ∈ range p, digitWeight p d a b) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ]
    have hbij :
        ∑ x ∈ range (p * p ^ m), (∏ s ∈ range (m + 1), digitWeight p ((x / p ^ s) % p) a b) =
          ∑ qr ∈ range (p ^ m) ×ˢ range p,
            (∏ s ∈ range (m + 1), digitWeight p (((qr.2 + p * qr.1) / p ^ s) % p) a b) := by
      symm
      refine Finset.sum_nbij (fun qr => qr.2 + p * qr.1) ?_ ?_ ?_ ?_
      · intro qr hqr
        rw [mem_product, mem_range, mem_range] at hqr
        rw [mem_range]
        nlinarith
      · intro qr1 hqr1 qr2 hqr2 heq
        simp only [mem_coe, mem_product, mem_range] at hqr1 hqr2
        dsimp only at heq
        have hmod : (qr1.2 + p * qr1.1) % p = (qr2.2 + p * qr2.1) % p := by rw [heq]
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hqr1.2, Nat.mod_eq_of_lt hqr2.2] at hmod
        have hdiv : (qr1.2 + p * qr1.1) / p = (qr2.2 + p * qr2.1) / p := by rw [heq]
        rw [Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
          Nat.div_eq_of_lt hqr1.2, Nat.div_eq_of_lt hqr2.2, zero_add, zero_add] at hdiv
        exact Prod.ext hdiv hmod
      · intro x hx
        simp only [mem_coe, mem_range] at hx
        refine ⟨(x / p, x % p), ?_, ?_⟩
        · simp only [mem_coe, mem_product, mem_range]
          exact ⟨Nat.div_lt_of_lt_mul hx, Nat.mod_lt x hp⟩
        · exact Nat.mod_add_div x p
      · intro _ _; rfl
    rw [hbij, sum_product]
    have hterm : ∀ q ∈ range (p ^ m), ∀ r ∈ range p,
        (∏ s ∈ range (m + 1), digitWeight p (((r + p * q) / p ^ s) % p) a b) =
          (∏ s ∈ range m, digitWeight p ((q / p ^ s) % p) a b) * digitWeight p r a b := by
      intro q _ r hr
      rw [mem_range] at hr
      rw [prod_range_succ']
      congr 1
      · refine prod_congr rfl (fun s _ => ?_)
        congr 1
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
          Nat.div_eq_of_lt hr, zero_add]
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    calc ∑ q ∈ range (p ^ m), ∑ r ∈ range p,
          (∏ s ∈ range (m + 1), digitWeight p (((r + p * q) / p ^ s) % p) a b)
        = ∑ q ∈ range (p ^ m), ∑ r ∈ range p,
            ((∏ s ∈ range m, digitWeight p ((q / p ^ s) % p) a b) * digitWeight p r a b) := by
          refine sum_congr rfl (fun q hq => sum_congr rfl (fun r hr => hterm q hq r hr))
      _ = (∑ q ∈ range (p ^ m), ∏ s ∈ range m, digitWeight p ((q / p ^ s) % p) a b) *
            (∑ r ∈ range p, digitWeight p r a b) := by
          rw [sum_mul]
          refine sum_congr rfl (fun q _ => by rw [← mul_sum])
      _ = (∑ d ∈ range p, digitWeight p d a b) ^ m * (∑ r ∈ range p, digitWeight p r a b) := by
          rw [ih]

private lemma sum_digitWeight_low {p : ℕ} (hp7 : 7 ≤ p) :
    ∑ d ∈ range p, digitWeight p d 1 0 ≤ (4 : ℝ) / 7 * p := by
  have hsum : ∑ d ∈ range p, digitWeight p d 1 0 =
      (((range p).filter (fun d => ¬ p ≤ 2 * d)).card : ℝ) := by
    simp only [digitWeight, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hsub : (range p).filter (fun d => ¬ p ≤ 2 * d) ⊆ range ((p + 1) / 2) := by
    intro d hd
    rw [mem_filter, mem_range] at hd
    rw [mem_range]
    omega
  have hcard : ((range p).filter (fun d => ¬ p ≤ 2 * d)).card ≤ (p + 1) / 2 :=
    (card_le_card hsub).trans (by simp)
  have h7 : 7 * ((p + 1) / 2) ≤ 4 * p := by omega
  have h7' : 7 * ((range p).filter (fun d => ¬ p ≤ 2 * d)).card ≤ 4 * p :=
    (Nat.mul_le_mul_left 7 hcard).trans h7
  have hR : (7 : ℝ) * (((range p).filter (fun d => ¬ p ≤ 2 * d)).card : ℝ) ≤ 4 * (p : ℝ) := by
    exact_mod_cast h7'
  linarith

private lemma sum_digitWeight_tilt {p : ℕ} (hp7 : 7 ≤ p) :
    ∑ d ∈ range p, digitWeight p d 2 1 ≤ (11 : ℝ) / 7 * p := by
  have hsplit : ∀ d, digitWeight p d 2 1 = 1 + digitWeight p d 1 0 := by
    intro d
    dsimp [digitWeight]
    split_ifs <;> norm_num
  calc ∑ d ∈ range p, digitWeight p d 2 1
      = ∑ d ∈ range p, ((1 : ℝ) + digitWeight p d 1 0) :=
        sum_congr rfl (fun d _ => hsplit d)
    _ = (p : ℝ) + ∑ d ∈ range p, digitWeight p d 1 0 := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    _ ≤ (p : ℝ) + (4 : ℝ) / 7 * p := by linarith [sum_digitWeight_low hp7]
    _ = (11 : ℝ) / 7 * p := by ring

private lemma bad_digits_zero_bound {p m : ℕ} (hp7 : 7 ≤ p) :
    (((range (p ^ m)).filter (fun x =>
        ((range m).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card = 0)).card : ℝ) ≤
      ((4 : ℝ) / 7 * p) ^ m := by
  have hp0 : 0 < p := by omega
  let S := (range (p ^ m)).filter (fun x =>
    ((range m).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card = 0)
  have h1 : (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
  have h2 : ∑ _x ∈ S, (1 : ℝ) ≤
      ∑ x ∈ S, (∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 1 0) := by
    refine sum_le_sum (fun x hx => ?_)
    have hcard0 : ((range m).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card = 0 :=
      (mem_filter.mp hx).2
    have hprod1 : ∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 1 0 = 1 := by
      refine prod_eq_one (fun s hs => ?_)
      have hns : ¬ p ≤ 2 * ((x / p ^ s) % p) := by
        intro hge
        have hpos : 0 < ((range m).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card :=
          card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, hge⟩⟩
        omega
      simp [digitWeight, hns]
    rw [hprod1]
  have h3 : ∑ x ∈ S, (∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 1 0) ≤
      ∑ x ∈ range (p ^ m), (∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 1 0) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => ?_)
    refine prod_nonneg (fun s _ => ?_)
    dsimp [digitWeight]
    split_ifs <;> norm_num
  have h4 : (∑ d ∈ range p, digitWeight p d 1 0) ^ m ≤ ((4 : ℝ) / 7 * p) ^ m := by
    refine pow_le_pow_left₀ ?_ (sum_digitWeight_low hp7) m
    refine sum_nonneg (fun d _ => ?_)
    dsimp [digitWeight]
    split_ifs <;> norm_num
  calc (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := h1
    _ ≤ ∑ x ∈ S, (∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 1 0) := h2
    _ ≤ ∑ x ∈ range (p ^ m), (∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 1 0) := h3
    _ = (∑ d ∈ range p, digitWeight p d 1 0) ^ m := sum_prod_digits hp0 1 0 m
    _ ≤ ((4 : ℝ) / 7 * p) ^ m := h4

private lemma bad_digits_tilt_bound {p m t : ℕ} (hp7 : 7 ≤ p) (ht : t ≤ m) :
    (((range (p ^ m)).filter (fun x =>
        ((range m).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card ≤ t)).card : ℝ) ≤
      ((11 : ℝ) / 14) ^ m * (2 : ℝ) ^ t * (p : ℝ) ^ m := by
  have hp0 : 0 < p := by omega
  let S := (range (p ^ m)).filter (fun x =>
    ((range m).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card ≤ t)
  have hlow : ∀ x ∈ S, (2 : ℝ) ^ (m - t) ≤
      ∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 2 1 := by
    intro x hx
    have hcard : ((range m).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card ≤ t :=
      (mem_filter.mp hx).2
    let hi := (range m).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))
    let lo := (range m).filter (fun s => ¬ p ≤ 2 * ((x / p ^ s) % p))
    have hpart : hi.card + lo.card = m := by
      have := card_filter_add_card_filter_not (s := range m)
        (p := fun s => p ≤ 2 * ((x / p ^ s) % p))
      simpa [hi, lo] using this
    have hlo_ge : m - t ≤ lo.card := by dsimp [hi] at hpart; omega
    have hprod_ge : (2 : ℝ) ^ lo.card ≤
        ∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 2 1 := by
      have h1 : ∏ s ∈ lo, digitWeight p ((x / p ^ s) % p) 2 1 = (2 : ℝ) ^ lo.card := by
        calc ∏ s ∈ lo, digitWeight p ((x / p ^ s) % p) 2 1
            = ∏ _s ∈ lo, (2 : ℝ) := prod_congr rfl (fun s hs => by simp [digitWeight, (mem_filter.mp hs).2])
          _ = (2 : ℝ) ^ lo.card := by simp
      have h1_pos : (0 : ℝ) ≤ ∏ s ∈ lo, digitWeight p ((x / p ^ s) % p) 2 1 := by
        rw [h1]; positivity
      have hlo_sub : lo ⊆ range m := filter_subset _ _
      rw [← h1, ← prod_sdiff hlo_sub]
      refine le_mul_of_one_le_left h1_pos ?_
      have hge1 : ∀ s : ℕ, (1 : ℝ) ≤ digitWeight p ((x / p ^ s) % p) 2 1 := by
        intro s; dsimp [digitWeight]; split_ifs <;> norm_num
      calc (1 : ℝ) = ∏ _s ∈ range m \ lo, (1 : ℝ) := by simp
        _ ≤ ∏ s ∈ range m \ lo, digitWeight p ((x / p ^ s) % p) 2 1 :=
            prod_le_prod (fun _ _ => by norm_num) (fun s _ => hge1 s)
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlo_ge).trans hprod_ge
  have hsum_le : (2 : ℝ) ^ (m - t) * (S.card : ℝ) ≤
      ∑ x ∈ range (p ^ m), (∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 2 1) := by
    calc (2 : ℝ) ^ (m - t) * (S.card : ℝ)
        = ∑ _x ∈ S, (2 : ℝ) ^ (m - t) := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, (∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 2 1) := sum_le_sum hlow
      _ ≤ ∑ x ∈ range (p ^ m), (∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 2 1) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => ?_)
          refine prod_nonneg (fun s _ => ?_)
          dsimp [digitWeight]
          split_ifs <;> norm_num
  have htot : ∑ x ∈ range (p ^ m), (∏ s ∈ range m, digitWeight p ((x / p ^ s) % p) 2 1) ≤
      ((11 : ℝ) / 7 * p) ^ m := by
    rw [sum_prod_digits hp0 2 1 m]
    refine pow_le_pow_left₀ ?_ (sum_digitWeight_tilt hp7) m
    refine sum_nonneg (fun d _ => ?_)
    dsimp [digitWeight]
    split_ifs <;> norm_num
  have hcomb : (2 : ℝ) ^ (m - t) * (S.card : ℝ) ≤ ((11 : ℝ) / 7 * p) ^ m := hsum_le.trans htot
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - t) := by positivity
  have hpow_split : (2 : ℝ) ^ (m - t) * (2 : ℝ) ^ t = (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  have hmul : (2 : ℝ) ^ (m - t) * (S.card : ℝ) ≤
      (2 : ℝ) ^ (m - t) * (((11 : ℝ) / 14) ^ m * (2 : ℝ) ^ t * (p : ℝ) ^ m) := by
    calc (2 : ℝ) ^ (m - t) * (S.card : ℝ)
        ≤ ((11 : ℝ) / 7 * p) ^ m := hcomb
      _ = ((11 : ℝ) / 14) ^ m * (2 : ℝ) ^ m * (p : ℝ) ^ m := by
          have h11 : (11 : ℝ) / 7 = (11 : ℝ) / 14 * 2 := by norm_num
          rw [h11, mul_pow, mul_pow]
      _ = ((11 : ℝ) / 14) ^ m * ((2 : ℝ) ^ (m - t) * (2 : ℝ) ^ t) * (p : ℝ) ^ m := by
          rw [hpow_split]
      _ = (2 : ℝ) ^ (m - t) * (((11 : ℝ) / 14) ^ m * (2 : ℝ) ^ t * (p : ℝ) ^ m) := by ring
  exact le_of_mul_le_mul_left hmul hpos

private lemma sum_inv_sq_le (Q : ℕ) :
    ∑ n ∈ Icc 7 Q, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 6 := by
  have htele : ∀ n : ℕ, 7 ≤ n →
      (1 : ℝ) / (n : ℝ) ^ 2 ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have heq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    rw [heq, div_sub_div _ _ (by linarith) hn0.ne']
    have hden : ((n : ℝ) - 1) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hnum : (1 : ℝ) * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
    rw [hnum]
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hn0) hden
  have hsum_eq : ∀ N : ℕ, 6 ≤ N →
      ∑ n ∈ Icc 7 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) = 1 / 6 - 1 / (N : ℝ) := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases hN6 : N < 6
      · have h6 : N + 1 = 6 := by omega
        rw [h6]
        have hemp : Icc 7 6 = ∅ := Icc_eq_empty (by omega)
        rw [hemp]; norm_num
      · have hNge : 6 ≤ N := by omega
        have hsplit : Icc 7 (N + 1) = insert (N + 1) (Icc 7 N) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hsplit, sum_insert (by simp), ih hNge]
        simp only [Nat.add_sub_cancel]
        ring
  have hsum : ∑ n ∈ Icc 7 Q, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) ≤ 1 / 6 := by
    by_cases hQ6 : Q < 6
    · have hemp : Icc 7 Q = ∅ := Icc_eq_empty (by omega)
      rw [hemp]; norm_num
    · rw [hsum_eq Q (by omega)]
      have : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
      linarith
  exact (sum_le_sum (fun n hn => htele n (mem_Icc.mp hn).1)).trans hsum

private lemma dyadic_prime_recip_le {a : ℕ} (ha : 2 ≤ a) :
    ∑ p ∈ (Ico (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 / (a : ℝ) := by
  let n := 2 ^ a
  let P := (Ico n (2 * n)).filter Nat.Prime
  have hPeq : (Ico (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime = P := by
    dsimp [P, n]; rw [pow_succ']
  rw [hPeq]
  have hn_pos : 0 < n := by positivity
  have hdvd_each : ∀ p ∈ P, p ∣ Nat.choose (2 * n) n := by
    intro p hp
    rw [mem_filter, mem_Ico] at hp
    have hne : p ≠ n := by
      intro hpeq
      have h2dvd : 2 ∣ n := dvd_pow_self 2 (by omega : a ≠ 0)
      have h2p : 2 ∣ p := hpeq ▸ h2dvd
      have := (Nat.dvd_prime hp.2).mp h2p
      have h4 : 4 ≤ n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      omega
    have hngt : n < p := by omega
    have hfac1 : p ∣ (2 * n).factorial := Nat.dvd_factorial hp.2.pos (by omega)
    have hfac2 : ¬ p ∣ n.factorial := by
      intro hd
      have := hp.2.dvd_factorial.mp hd
      omega
    have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hmul
    rw [← hmul] at hfac1
    have h1 := hp.2.dvd_mul.mp hfac1
    rcases h1 with h1 | h2
    · exact (hp.2.dvd_mul.mp h1).resolve_right hfac2
    · exact absurd h2 hfac2
  have hprod_dvd : ∏ p ∈ P, p ∣ Nat.choose (2 * n) n :=
    Finset.prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime) hdvd_each
  have hch_pos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  have hprod_le : ∏ p ∈ P, p ≤ Nat.choose (2 * n) n := Nat.le_of_dvd hch_pos hprod_dvd
  have hch_le : Nat.choose (2 * n) n ≤ 2 ^ (2 * n) := by
    have hsum := Nat.sum_range_choose (2 * n)
    have hmem : n ∈ range (2 * n + 1) := mem_range.mpr (by omega)
    exact (single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans hsum.le
  have hpow_le : (2 ^ a) ^ P.card ≤ ∏ p ∈ P, p := by
    calc (2 ^ a) ^ P.card = ∏ _p ∈ P, n := by simp [n]
      _ ≤ ∏ p ∈ P, p := prod_le_prod' (fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1)
  have hexp_le : 2 ^ (a * P.card) ≤ 2 ^ (2 * n) := by
    rw [pow_mul]
    exact hpow_le.trans (hprod_le.trans hch_le)
  have hcard_le : a * P.card ≤ 2 * n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hexp_le
  have hsum_le : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ (P.card : ℝ) / (n : ℝ) := by
    calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ P, (1 : ℝ) / (n : ℝ) := by
          refine sum_le_sum (fun p hp => ?_)
          have hpge : n ≤ p := (mem_Ico.mp (mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le (by exact_mod_cast hn_pos) (by exact_mod_cast hpge)
      _ = (P.card : ℝ) / (n : ℝ) := by simp [div_eq_mul_inv]
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hcardR : (a : ℝ) * (P.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcard_le
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
      ≤ (P.card : ℝ) / (n : ℝ) := hsum_le
    _ ≤ 2 / (a : ℝ) := by
        rw [div_le_div_iff₀ hnR haR]
        linarith

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnonneg : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg (fun b _ => hf b)
      linarith
    linarith

private lemma prime_recip_log_slice {T m : ℕ} (hm : 3 ≤ m) (hT : 1 < T) :
    ∑ p ∈ (Icc 7 T).filter (fun p => p.Prime ∧ Nat.log p T = m), (1 : ℝ) / (p : ℝ) ≤ 4 := by
  let K := Nat.log 2 T
  let S := (Icc 7 T).filter (fun p => p.Prime ∧ Nat.log p T = m)
  let A := (Icc 2 (K / m)).filter (fun a => K < (a + 1) * (m + 1))
  have hsub : S ⊆ A.biUnion (fun a => (Ico (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime) := by
    intro p hp
    rw [mem_filter, mem_Icc] at hp
    let a := Nat.log 2 p
    have ha2 : 2 ≤ a := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ p)
    have hpa1 : 2 ^ a ≤ p := Nat.pow_log_le_self 2 (by omega)
    have hpa2 : p < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hpm1 : p ^ m ≤ T := hp.2.2 ▸ Nat.pow_log_le_self p (by omega)
    have hpm2 : T < p ^ (m + 1) := hp.2.2 ▸ Nat.lt_pow_succ_log_self hp.2.1.one_lt T
    have hK1 : 2 ^ K ≤ T := Nat.pow_log_le_self 2 (by omega)
    have hK2 : T < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
    have ham : a * m ≤ K := by
      have h1 : 2 ^ (a * m) < 2 ^ (K + 1) := by
        rw [pow_mul]
        exact (Nat.pow_le_pow_left hpa1 m).trans_lt (hpm1.trans_lt hK2)
      have h2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
      omega
    have hKam : K < (a + 1) * (m + 1) := by
      have h1 : 2 ^ K < 2 ^ ((a + 1) * (m + 1)) := by
        rw [pow_mul]
        exact hK1.trans_lt (hpm2.trans (Nat.pow_lt_pow_left hpa2 (by omega)))
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
    have ha_div : a ≤ K / m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr ham
    refine mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha2, ha_div⟩, hKam⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hpa1, hpa2⟩, hp.2.1⟩
  have h1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      ∑ a ∈ A, ∑ p ∈ (Ico (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ A.biUnion (fun a => (Ico (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ a ∈ A, ∑ p ∈ (Ico (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          sum_biUnion_le_nonneg (fun _ => by positivity)
  have h2 : ∑ a ∈ A, ∑ p ∈ (Ico (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ a ∈ A, 2 / (a : ℝ) :=
    sum_le_sum (fun a ha => dyadic_prime_recip_le (mem_Icc.mp (mem_filter.mp ha).1).1)
  by_cases hA : A.Nonempty
  · let a0 := A.min' hA
    have ha0_mem : a0 ∈ A := min'_mem A hA
    have ha0_ge2 : 2 ≤ a0 := (mem_Icc.mp (mem_filter.mp ha0_mem).1).1
    have hK_lt : K < (a0 + 1) * (m + 1) := (mem_filter.mp ha0_mem).2
    have hA_sub : A ⊆ Icc a0 (2 * a0) := by
      intro a ha
      have ha_ge : a0 ≤ a := min'_le A a ha
      have ha_le_div : a ≤ K / m := (mem_Icc.mp (mem_filter.mp ha).1).2
      have ham : a * m ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp ha_le_div
      have h2a0 : (a0 + 1) * (m + 1) ≤ (2 * a0 + 1) * m := by nlinarith
      have ha_le : a ≤ 2 * a0 := by nlinarith
      exact mem_Icc.mpr ⟨ha_ge, ha_le⟩
    have hA_card : A.card ≤ 2 * a0 := by
      calc A.card ≤ (Icc a0 (2 * a0)).card := card_le_card hA_sub
        _ = 2 * a0 + 1 - a0 := Nat.card_Icc _ _
        _ ≤ 2 * a0 := by omega
    have ha0R : (0 : ℝ) < (a0 : ℝ) := by exact_mod_cast (show 0 < a0 by omega)
    have h3 : ∑ a ∈ A, 2 / (a : ℝ) ≤ (A.card : ℝ) * (2 / (a0 : ℝ)) := by
      calc ∑ a ∈ A, 2 / (a : ℝ)
          ≤ ∑ _a ∈ A, 2 / (a0 : ℝ) := by
            refine sum_le_sum (fun a ha => ?_)
            have hge : a0 ≤ a := min'_le A a ha
            exact div_le_div_of_nonneg_left (by norm_num) ha0R (by exact_mod_cast hge)
        _ = (A.card : ℝ) * (2 / (a0 : ℝ)) := by simp
    have h4 : (A.card : ℝ) * (2 / (a0 : ℝ)) ≤ 4 := by
      have hA_cardR : (A.card : ℝ) ≤ 2 * (a0 : ℝ) := by exact_mod_cast hA_card
      calc (A.card : ℝ) * (2 / (a0 : ℝ))
          ≤ (2 * (a0 : ℝ)) * (2 / (a0 : ℝ)) :=
            mul_le_mul_of_nonneg_right hA_cardR (by positivity)
        _ = 4 := by field_simp; ring
    exact h1.trans (h2.trans (h3.trans h4))
  · have hAemp := not_nonempty_iff_eq_empty.mp hA
    rw [hAemp, sum_empty] at h1
    linarith

private lemma geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ range N, r ^ j ≤ 1 / (1 - r) := by
  have h1 : (1 - r) * (∑ j ∈ range N, r ^ j) = 1 - r ^ N := by
    have := geom_sum_mul r N
    linarith
  have hpos : 0 < 1 - r := by linarith
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [le_div_iff₀ hpos]
  linarith

private lemma regime2a_const (d : ℕ) (hd : 1 ≤ d) :
    (1 : ℝ) / 3 * ((1 : ℝ) / 7) ^ (max 2 (d / 2 + 1) - 2) ≤ ((5 : ℝ) / 6) ^ d := by
  by_cases h1 : d = 1
  · subst h1; norm_num
  by_cases h2 : d = 2
  · subst h2; norm_num
  by_cases h3 : d = 3
  · subst h3; norm_num
  have hd4 : 4 ≤ d := by omega
  have hmax : max 2 (d / 2 + 1) - 2 = d / 2 - 1 := by omega
  rw [hmax]
  -- (1/3) * (1/7)^(d/2 - 1) <= (5/6)^d for d >= 4
  have h7 : ((1 : ℝ) / 7) ^ (d / 2 - 1) = 7 * ((1 : ℝ) / 7) ^ (d / 2) := by
    have hge : 1 ≤ d / 2 := by omega
    conv_rhs => rw [← Nat.sub_add_cancel hge, pow_succ]
    ring
  rw [h7]
  -- Need (7/3) * (1/7)^(d/2) <= (5/6)^d, i.e., 7/3 * (6/5)^d <= 7^(d/2)
  -- Since (6/5)^2 = 36/25 < 7 and for d=4: (7/3)*(1/49) = 1/21 <= (5/6)^4 = 625/1296
  -- and for d=5: (7/3)*(1/49) = 1/21 <= (5/6)^5 = 3125/7776
  have hstep : ∀ n : ℕ, 4 ≤ n →
      (7 : ℝ) / 3 * ((1 : ℝ) / 7) ^ (n / 2) ≤ ((5 : ℝ) / 6) ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn4
      by_cases h4 : n = 4
      · subst h4; norm_num
      by_cases h5 : n = 5
      · subst h5; norm_num
      have hn6 : 6 ≤ n := by omega
      have hprev := ih (n - 2) (by omega) (by omega)
      have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
      have hpow : n = (n - 2) + 2 := by omega
      rw [hdiv, pow_succ]
      conv_rhs => rw [hpow, pow_add]
      calc (7 : ℝ) / 3 * (((1 : ℝ) / 7) ^ ((n - 2) / 2) * ((1 : ℝ) / 7))
          = ((7 : ℝ) / 3 * ((1 : ℝ) / 7) ^ ((n - 2) / 2)) * ((1 : ℝ) / 7) := by ring
        _ ≤ ((5 : ℝ) / 6) ^ (n - 2) * ((1 : ℝ) / 7) :=
            mul_le_mul_of_nonneg_right hprev (by norm_num)
        _ ≤ ((5 : ℝ) / 6) ^ (n - 2) * ((5 : ℝ) / 6) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hfin := hstep d hd4
  linarith

private lemma main_proof : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro k M B Q T d hk hM hB hBQ hT hQT hsm
  let E := (range T).filter fun u =>
    let n := M * (u + 1) - 1
    ∃ p ∈ Ioc B Q, p.Prime ∧ ∃ i ≤ k,
      p ∣ n - i ∧
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card <
        padicValNat p (n - i)
  change 6 ^ d * E.card ≤ 160 * (k + 1) * 5 ^ d * T
  by_cases hd0 : d = 0
  · subst hd0
    have hET : E.card ≤ T := (card_le_card (filter_subset _ _)).trans (by simp)
    have h1 : 1 ≤ 160 * (k + 1) := by omega
    calc 6 ^ 0 * E.card = E.card := by simp
      _ ≤ T := hET
      _ ≤ 160 * (k + 1) * 5 ^ 0 * T := by
          simpa using Nat.mul_le_mul_right T h1
  have hd : 1 ≤ d := by omega
  let cut := T * 5 ^ d / 6 ^ d
  let E_small := E.filter (fun u => u < cut)
  let E_big := E.filter (fun u => cut ≤ u)
  have hE_split : E.card ≤ E_small.card + E_big.card := by
    have hsub : E ⊆ E_small ∪ E_big := by
      intro u hu
      by_cases h : u < cut
      · exact mem_union_left _ (mem_filter.mpr ⟨hu, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hu, by omega⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hSmall : (E_small.card : ℝ) ≤ ((5 : ℝ) / 6) ^ d * (T : ℝ) := by
    have h1 : E_small.card ≤ cut := by
      have hsub : E_small ⊆ range cut := fun u hu => mem_range.mpr (mem_filter.mp hu).2
      exact (card_le_card hsub).trans (by simp)
    have h2 : 6 ^ d * E_small.card ≤ 5 ^ d * T := by
      calc 6 ^ d * E_small.card ≤ 6 ^ d * cut := Nat.mul_le_mul_left _ h1
        _ = cut * 6 ^ d := by ring
        _ ≤ T * 5 ^ d := Nat.div_mul_le_self _ _
        _ = 5 ^ d * T := by ring
    have h2R : (6 : ℝ) ^ d * (E_small.card : ℝ) ≤ (5 : ℝ) ^ d * (T : ℝ) := by exact_mod_cast h2
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (6 : ℝ) ^ d)]
    linarith
  -- Per-i bound on E_big
  let E_big_i (i : ℕ) := (range T).filter fun u =>
    cut ≤ u ∧
    let n := M * (u + 1) - 1
    ∃ p ∈ Ioc B Q, p.Prime ∧
      p ∣ n - i ∧
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card <
        padicValNat p (n - i)
  have hBig_union : E_big ⊆ (range (k + 1)).biUnion E_big_i := by
    intro u hu
    rw [mem_filter] at hu
    have huE := mem_filter.mp hu.1
    obtain ⟨p, hpI, hp, i, hik, hdvd, hlt⟩ := huE.2
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega),
      mem_filter.mpr ⟨huE.1, hu.2, p, hpI, hp, hdvd, hlt⟩⟩
  have hBig_i_bound : ∀ i ∈ range (k + 1),
      (E_big_i i).card ≤ (21 : ℝ) * ((5 : ℝ) / 6) ^ d * (T : ℝ) := by
    intro i hi
    have hik : i ≤ k := by have := mem_range.mp hi; omega
    let v0 := max 2 (d / 2 + 1)
    let P_all := (Ioc B Q).filter Nat.Prime
    -- Split E_big_i i into 3 regimes: v = 1, 2 <= v <= d/2, v >= v0
    let R1 (p : ℕ) := (range T).filter fun u =>
      cut ≤ u ∧
      let n := M * (u + 1) - 1
      p ∣ n - i ∧ padicValNat p (n - i) = 1 ∧
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card = 0
    let R2a (p : ℕ) := (range T).filter fun u =>
      M * (u + 1) ≡ i + 1 [MOD p ^ v0]
    let R2b (p v : ℕ) := (range T).filter fun u =>
      cut ≤ u ∧
      let n := M * (u + 1) - 1
      p ^ v ∣ n - i ∧
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤ v - 1
    have hsplit : E_big_i i ⊆
        P_all.biUnion R1 ∪
        P_all.biUnion R2a ∪
        P_all.biUnion (fun p => (Icc 2 (d / 2)).biUnion (R2b p)) := by
      intro u hu
      rw [mem_filter] at hu
      obtain ⟨huT, hucut, p, hpI, hp, hdvd, hlt⟩ := hu
      have hpP : p ∈ P_all := mem_filter.mpr ⟨hpI, hp⟩
      let n := M * (u + 1) - 1
      have hni_pos : 0 < n - i := by
        have hM1 : k + 2 ≤ M := by omega
        have hMu : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (by omega)
        dsimp [n]; omega
      have hv_pos : 1 ≤ padicValNat p (n - i) := by
        haveI : Fact p.Prime := ⟨hp⟩
        exact one_le_padicValNat_of_dvd hni_pos.ne' hdvd
      by_cases hv1 : padicValNat p (n - i) = 1
      · refine mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨p, hpP, ?_⟩))
        exact mem_filter.mpr ⟨huT, hucut, hdvd, hv1, by dsimp [n] at hv1; omega⟩
      · by_cases hv_big : v0 ≤ padicValNat p (n - i)
        · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p, hpP, ?_⟩))
          rw [mem_filter]
          refine ⟨huT, ?_⟩
          haveI : Fact p.Prime := ⟨hp⟩
          have hpow_dvd : p ^ v0 ∣ n - i :=
            (padicValNat_dvd_iff_le hni_pos.ne').mpr hv_big
          have hge : i + 1 ≤ M * (u + 1) := by
            have : k + 2 ≤ M := by omega
            have : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (by omega)
            omega
          have hni_eq : n - i = M * (u + 1) - (i + 1) := by dsimp [n]; omega
          rw [hni_eq] at hpow_dvd
          exact ((Nat.modEq_iff_dvd' hge).mpr hpow_dvd).symm
        · refine mem_union_right _ (mem_biUnion.mpr ⟨p, hpP, ?_⟩)
          let v := padicValNat p (n - i)
          have hv2 : 2 ≤ v := by omega
          have hvd2 : v ≤ d / 2 := by dsimp [v, v0] at hv_big ⊢; omega
          refine mem_biUnion.mpr ⟨v, mem_Icc.mpr ⟨hv2, hvd2⟩, mem_filter.mpr ⟨huT, hucut, ?_, by dsimp [v, n]; omega⟩⟩
          haveI : Fact p.Prime := ⟨hp⟩
          exact (padicValNat_dvd_iff_le hni_pos.ne').mpr le_rfl
    -- Helper facts for p in P_all
    have hp_facts : ∀ p ∈ P_all,
        p.Prime ∧ 7 ≤ p ∧ p ≤ Q ∧ p.Coprime M ∧ p ^ (2 * d + 1) ≤ T ∧
        2 * d + 1 ≤ Nat.log p T ∧ p ≤ T := by
      intro p hpP
      have hpI := (mem_filter.mp hpP).1
      have hp := (mem_filter.mp hpP).2
      have hpB : B < p := (mem_Ioc.mp hpI).1
      have hpQ : p ≤ Q := (mem_Ioc.mp hpI).2
      have hp7 : 7 ≤ p := by
        have h6 : 6 ≤ p := by omega
        by_contra hlt
        have hp6 : p = 6 := by omega
        subst hp6
        exact absurd hp (by decide)
      have hcop : p.Coprime M := (hp.coprime_iff_not_dvd).mpr (fun hd => by
        have := hsm p hp hd; omega)
      have hpT : p ^ (2 * d + 1) ≤ T := (Nat.pow_le_pow_left hpQ _).trans hQT
      have hlog : 2 * d + 1 ≤ Nat.log p T := Nat.le_log_of_pow_le hp.one_lt hpT
      have hpleT : p ≤ T := (Nat.le_self_pow (by omega : 2 * d + 1 ≠ 0) p).trans hpT
      exact ⟨hp, hp7, hpQ, hcop, hpT, hlog, hpleT⟩
    -- Bound 1: P_all.biUnion R1 <= 19 * (5/6)^d * T
    have hR1_each : ∀ p ∈ P_all,
        ((R1 p).card : ℝ) ≤ 2 * (T : ℝ) / (p : ℝ) * ((4 : ℝ) / 7) ^ (Nat.log p T - d / 5 - 1) := by
      intro p hpP
      obtain ⟨hp, hp7, _, hcop, hpT, hlog, _⟩ := hp_facts p hpP
      let m := Nat.log p T
      let L := m - d / 5
      have hL_ge : 2 ≤ L := by dsimp [L, m]; omega
      have hL_le : L ≤ m := Nat.sub_le _ _
      have hpL_leT : p ^ L ≤ T :=
        (Nat.pow_le_pow_right hp.pos hL_le).trans (Nat.pow_log_le_self p (by omega))
      let Sx := (range (p ^ (L - 1))).filter (fun x =>
        ((range (L - 1)).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card = 0)
      let Sr := Sx.image (fun x => i + p * x)
      have hR1_sub : R1 p ⊆ (range T).filter (fun u => (M * (u + 1) - 1) % p ^ L ∈ Sr) := by
        intro u hu
        rw [mem_filter] at hu
        obtain ⟨huT, hucut, hdvd, _, hcarry0⟩ := hu
        rw [mem_filter]
        refine ⟨huT, ?_⟩
        let n := M * (u + 1) - 1
        let r := n % p ^ L
        have hL_log : L ≤ Nat.log p (2 * n) := log_two_n_ge hk hM hT hp hp7 hpT hucut
        have hri : r % p = i := by
          have hpB : B < p := (mem_Ioc.mp (mem_filter.mp hpP).1).1
          have hi_lt : i < p := by omega
          have hge : i ≤ n := by
            have : k + 2 ≤ M := by omega
            have : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (by omega)
            dsimp [n]; omega
          have hmod_n : n % p = i := by
            have h1 := ((Nat.modEq_iff_dvd' hge).mpr hdvd).symm
            simpa [Nat.ModEq, Nat.mod_eq_of_lt hi_lt] using h1
          have hp_dvd : p ∣ p ^ L := dvd_pow_self p (by omega)
          rw [← hmod_n]
          exact Nat.mod_mod_of_dvd n hp_dvd
        have hx_lt : r / p < p ^ (L - 1) := by
          have hr_lt : r < p ^ L := Nat.mod_lt n (pow_pos hp.pos L)
          have hpow : p ^ L = p * p ^ (L - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
          rw [hpow] at hr_lt
          exact Nat.div_lt_of_lt_mul hr_lt
        have hr_eq : i + p * (r / p) = r := by
          rw [← hri, Nat.mod_add_div]
        refine mem_image.mpr ⟨r / p, mem_filter.mpr ⟨mem_range.mpr hx_lt, ?_⟩, hr_eq⟩
        rw [card_eq_zero, filter_eq_empty_iff]
        intro s hs hdig
        rw [mem_range] at hs
        have hdig_r : p ≤ 2 * ((r / p ^ (s + 1)) % p) := by
          rwa [show (r / p) / p ^ s = r / p ^ (s + 1) by rw [Nat.div_div_eq_div_mul, pow_succ']] at hdig
        have hdig_n : p ≤ 2 * ((n / p ^ (s + 1)) % p) := by
          rwa [digit_mod_pow hp.pos (by omega : s + 1 < L)] at hdig_r
        have hcarry := digit_high_implies_carry hp.pos (by omega : 1 ≤ s + 2)
          (by simpa using hdig_n)
        have hmem_c : s + 2 ∈ (Icc 1 (Nat.log p (2 * n))).filter
            (fun j => p ^ j ≤ 2 * (n % p ^ j)) :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hcarry⟩
        have hpos := card_pos.mpr ⟨s + 2, hmem_c⟩
        dsimp [n] at hpos
        omega
      have hSr_card : (Sr.card : ℝ) ≤ ((4 : ℝ) / 7 * (p : ℝ)) ^ (L - 1) := by
        have h1 : Sr.card ≤ Sx.card := card_image_le
        exact (by exact_mod_cast h1 : (Sr.card : ℝ) ≤ (Sx.card : ℝ)).trans
          (bad_digits_zero_bound hp7)
      have hcnt := mod_set_count_real (S := Sr) (by omega : 1 < M) (hcop.pow_left L) hpL_leT (pow_pos hp.pos L)
      have hR1_le : ((R1 p).card : ℝ) ≤ (Sr.card : ℝ) * (2 * (T : ℝ) / (p ^ L : ℕ)) :=
        (by exact_mod_cast card_le_card hR1_sub : ((R1 p).card : ℝ) ≤ _).trans hcnt
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hpow_eq : ((p ^ L : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) ^ (L - 1) := by
        push_cast
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
      calc ((R1 p).card : ℝ)
          ≤ (Sr.card : ℝ) * (2 * (T : ℝ) / ((p ^ L : ℕ) : ℝ)) := hR1_le
        _ ≤ ((4 : ℝ) / 7 * (p : ℝ)) ^ (L - 1) * (2 * (T : ℝ) / ((p : ℝ) * (p : ℝ) ^ (L - 1))) := by
            rw [hpow_eq]
            exact mul_le_mul_of_nonneg_right hSr_card (by positivity)
        _ = 2 * (T : ℝ) / (p : ℝ) * ((4 : ℝ) / 7) ^ (L - 1) := by
            rw [mul_pow]
            field_simp [hpR.ne']
    have hR1_tot : ((P_all.biUnion R1).card : ℝ) ≤ 19 * ((5 : ℝ) / 6) ^ d * (T : ℝ) := by
      have h1 : ((P_all.biUnion R1).card : ℝ) ≤ ∑ p ∈ P_all, ((R1 p).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      have h2 : ∑ p ∈ P_all, ((R1 p).card : ℝ) ≤
          ∑ p ∈ P_all, (2 * (T : ℝ) / (p : ℝ) * ((4 : ℝ) / 7) ^ (Nat.log p T - d / 5 - 1)) :=
        sum_le_sum (fun p hpP => hR1_each p hpP)
      let M_set := Icc (2 * d + 1) (Nat.log 2 T)
      have hP_sub : P_all ⊆ M_set.biUnion (fun m =>
          (Icc 7 T).filter (fun p => p.Prime ∧ Nat.log p T = m)) := by
        intro p hpP
        obtain ⟨hp, hp7, _, _, _, hlog, hpleT⟩ := hp_facts p hpP
        have hlog_le : Nat.log p T ≤ Nat.log 2 T := Nat.log_anti_left (by norm_num) (by omega)
        exact mem_biUnion.mpr ⟨Nat.log p T, mem_Icc.mpr ⟨hlog, hlog_le⟩,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨hp7, hpleT⟩, hp, rfl⟩⟩
      have h3 : ∑ p ∈ P_all, (2 * (T : ℝ) / (p : ℝ) * ((4 : ℝ) / 7) ^ (Nat.log p T - d / 5 - 1)) ≤
          ∑ m ∈ M_set, ∑ p ∈ (Icc 7 T).filter (fun p => p.Prime ∧ Nat.log p T = m),
            (2 * (T : ℝ) / (p : ℝ) * ((4 : ℝ) / 7) ^ (Nat.log p T - d / 5 - 1)) := by
        calc _ ≤ ∑ p ∈ M_set.biUnion (fun m => (Icc 7 T).filter (fun p => p.Prime ∧ Nat.log p T = m)),
                (2 * (T : ℝ) / (p : ℝ) * ((4 : ℝ) / 7) ^ (Nat.log p T - d / 5 - 1)) :=
              sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)
          _ ≤ _ := sum_biUnion_le_nonneg (fun _ => by positivity)
      have h4 : ∑ m ∈ M_set, ∑ p ∈ (Icc 7 T).filter (fun p => p.Prime ∧ Nat.log p T = m),
            (2 * (T : ℝ) / (p : ℝ) * ((4 : ℝ) / 7) ^ (Nat.log p T - d / 5 - 1)) ≤
          ∑ m ∈ M_set, 8 * (T : ℝ) * ((4 : ℝ) / 7) ^ (m - d / 5 - 1) := by
        refine sum_le_sum (fun m hm => ?_)
        have hm3 : 3 ≤ m := by have := (mem_Icc.mp hm).1; omega
        have hrew : ∑ p ∈ (Icc 7 T).filter (fun p => p.Prime ∧ Nat.log p T = m),
              (2 * (T : ℝ) / (p : ℝ) * ((4 : ℝ) / 7) ^ (Nat.log p T - d / 5 - 1)) =
            (2 * (T : ℝ) * ((4 : ℝ) / 7) ^ (m - d / 5 - 1)) *
              ∑ p ∈ (Icc 7 T).filter (fun p => p.Prime ∧ Nat.log p T = m), (1 : ℝ) / (p : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl (fun p hp => ?_)
          rw [(mem_filter.mp hp).2.2]
          ring
        rw [hrew]
        have hrec := prime_recip_log_slice hm3 hT
        calc (2 * (T : ℝ) * ((4 : ℝ) / 7) ^ (m - d / 5 - 1)) *
              ∑ p ∈ (Icc 7 T).filter (fun p => p.Prime ∧ Nat.log p T = m), (1 : ℝ) / (p : ℝ)
            ≤ (2 * (T : ℝ) * ((4 : ℝ) / 7) ^ (m - d / 5 - 1)) * 4 :=
              mul_le_mul_of_nonneg_left hrec (by positivity)
          _ = 8 * (T : ℝ) * ((4 : ℝ) / 7) ^ (m - d / 5 - 1) := by ring
      -- Bound geometric sum over M_set
      have h5 : ∑ m ∈ M_set, ((4 : ℝ) / 7) ^ (m - d / 5 - 1) ≤
          (7 : ℝ) / 3 * ((4 : ℝ) / 7) ^ (2 * d - d / 5) := by
        let N := Nat.log 2 T + 1 - (2 * d + 1)
        have hbij : ∑ m ∈ M_set, ((4 : ℝ) / 7) ^ (m - d / 5 - 1) =
            ((4 : ℝ) / 7) ^ (2 * d - d / 5) * ∑ j ∈ range N, ((4 : ℝ) / 7) ^ j := by
          rw [mul_sum]
          refine Finset.sum_nbij (fun m => m - (2 * d + 1)) ?_ ?_ ?_ ?_
          · intro m hm; rw [mem_Icc] at hm; rw [mem_range]; omega
          · intro m1 hm1 m2 hm2 heq
            simp only [M_set, mem_coe, mem_Icc] at hm1 hm2; dsimp only at heq; omega
          · intro j hj
            simp only [mem_coe, mem_range] at hj
            exact ⟨2 * d + 1 + j, by simp only [M_set, mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
          · intro m hm
            rw [mem_Icc] at hm
            rw [← pow_add]
            congr 1
            omega
        rw [hbij]
        have hgeom := geom_sum_le (r := (4 : ℝ) / 7) (by norm_num) (by norm_num) N
        have hval : (1 : ℝ) / (1 - (4 : ℝ) / 7) = 7 / 3 := by norm_num
        rw [hval] at hgeom
        calc ((4 : ℝ) / 7) ^ (2 * d - d / 5) * ∑ j ∈ range N, ((4 : ℝ) / 7) ^ j
            ≤ ((4 : ℝ) / 7) ^ (2 * d - d / 5) * (7 / 3) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = 7 / 3 * ((4 : ℝ) / 7) ^ (2 * d - d / 5) := by ring
      have h6 : ((4 : ℝ) / 7) ^ (2 * d - d / 5) ≤ ((5 : ℝ) / 6) ^ d := by
        calc ((4 : ℝ) / 7) ^ (2 * d - d / 5)
            ≤ ((4 : ℝ) / 7) ^ d :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : d ≤ 2 * d - d / 5)
          _ ≤ ((5 : ℝ) / 6) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      have h7 : ∑ m ∈ M_set, 8 * (T : ℝ) * ((4 : ℝ) / 7) ^ (m - d / 5 - 1) ≤
          19 * ((5 : ℝ) / 6) ^ d * (T : ℝ) := by
        rw [← mul_sum]
        calc 8 * (T : ℝ) * ∑ m ∈ M_set, ((4 : ℝ) / 7) ^ (m - d / 5 - 1)
            ≤ 8 * (T : ℝ) * (7 / 3 * ((4 : ℝ) / 7) ^ (2 * d - d / 5)) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ ≤ 8 * (T : ℝ) * (7 / 3 * ((5 : ℝ) / 6) ^ d) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (by norm_num)) (by positivity)
          _ ≤ 19 * ((5 : ℝ) / 6) ^ d * (T : ℝ) := by
              have hpos : 0 ≤ ((5 : ℝ) / 6) ^ d * (T : ℝ) := by positivity
              nlinarith
      exact h1.trans (h2.trans (h3.trans (h4.trans h7)))
    -- Bound 2: P_all.biUnion R2a <= 1 * (5/6)^d * T
    have hR2a_tot : ((P_all.biUnion R2a).card : ℝ) ≤ 1 * ((5 : ℝ) / 6) ^ d * (T : ℝ) := by
      have hv0_le : v0 ≤ 2 * d + 1 := by dsimp [v0]; omega
      have hv0_ge : 2 ≤ v0 := le_max_left 2 _
      have h1 : ((P_all.biUnion R2a).card : ℝ) ≤ ∑ p ∈ P_all, ((R2a p).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      have h2 : ∑ p ∈ P_all, ((R2a p).card : ℝ) ≤
          ∑ p ∈ P_all, (2 * (T : ℝ) * ((1 : ℝ) / 7) ^ (v0 - 2)) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        refine sum_le_sum (fun p hpP => ?_)
        obtain ⟨hp, hp7, _, hcop, hpT, _, _⟩ := hp_facts p hpP
        have hpv0_le : p ^ v0 ≤ T := (Nat.pow_le_pow_right hp.pos hv0_le).trans hpT
        have hcnt := congruence_count_real (a := i + 1) (hcop.pow_left v0) hpv0_le (pow_pos hp.pos v0)
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have h7le : (7 : ℝ) ^ (v0 - 2) ≤ (p : ℝ) ^ (v0 - 2) :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp7) _
        have hsplit : ((p ^ v0 : ℕ) : ℝ) = (p : ℝ) ^ 2 * (p : ℝ) ^ (v0 - 2) := by
          push_cast; rw [← pow_add, Nat.add_sub_of_le hv0_ge]
        calc ((R2a p).card : ℝ) ≤ 2 * (T : ℝ) / ((p ^ v0 : ℕ) : ℝ) := hcnt
          _ = 2 * (T : ℝ) / ((p : ℝ) ^ 2 * (p : ℝ) ^ (v0 - 2)) := by rw [hsplit]
          _ ≤ 2 * (T : ℝ) / ((p : ℝ) ^ 2 * (7 : ℝ) ^ (v0 - 2)) := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              exact mul_le_mul_of_nonneg_left h7le (by positivity)
          _ = (2 * (T : ℝ) * ((1 : ℝ) / 7) ^ (v0 - 2)) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
              rw [one_div_pow]; field_simp
      have hP_sub : P_all ⊆ Icc 7 Q := fun p hpP => by
        obtain ⟨_, hp7, hpQ, _, _, _, _⟩ := hp_facts p hpP
        exact mem_Icc.mpr ⟨hp7, hpQ⟩
      have h3 : ∑ p ∈ P_all, ((1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / 6 :=
        (sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)).trans (sum_inv_sq_le Q)
      calc ((P_all.biUnion R2a).card : ℝ)
          ≤ ∑ p ∈ P_all, (2 * (T : ℝ) * ((1 : ℝ) / 7) ^ (v0 - 2)) * ((1 : ℝ) / (p : ℝ) ^ 2) :=
            h1.trans h2
        _ = (2 * (T : ℝ) * ((1 : ℝ) / 7) ^ (v0 - 2)) * ∑ p ∈ P_all, ((1 : ℝ) / (p : ℝ) ^ 2) := by
            rw [← mul_sum]
        _ ≤ (2 * (T : ℝ) * ((1 : ℝ) / 7) ^ (v0 - 2)) * (1 / 6) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ((1 : ℝ) / 3 * ((1 : ℝ) / 7) ^ (v0 - 2)) * (T : ℝ) := by ring
        _ ≤ ((5 : ℝ) / 6) ^ d * (T : ℝ) :=
            mul_le_mul_of_nonneg_right (regime2a_const d hd) (by positivity)
        _ = 1 * ((5 : ℝ) / 6) ^ d * (T : ℝ) := by ring
    -- Bound 3: P_all.biUnion (fun p => (Icc 2 (d/2)).biUnion (R2b p)) <= 1 * (5/6)^d * T
    have hR2b_each : ∀ p ∈ P_all, ∀ v ∈ Icc 2 (d / 2),
        ((R2b p v).card : ℝ) ≤
          2 * (T : ℝ) * ((5 : ℝ) / 6) ^ d * ((2 : ℝ) ^ (v - 1) / (7 : ℝ) ^ (v - 2)) *
            ((1 : ℝ) / (p : ℝ) ^ 2) := by
      intro p hpP v hv
      obtain ⟨hp, hp7, _, hcop, hpT, hlog, _⟩ := hp_facts p hpP
      have hv2 : 2 ≤ v := (mem_Icc.mp hv).1
      have hvd2 : v ≤ d / 2 := (mem_Icc.mp hv).2
      let m := Nat.log p T
      let L := m - d / 5
      have hL_le : L ≤ m := Nat.sub_le _ _
      have hpL_leT : p ^ L ≤ T :=
        (Nat.pow_le_pow_right hp.pos hL_le).trans (Nat.pow_log_le_self p (by omega))
      have hMd : d ≤ L - v := by dsimp [L, m]; omega
      have hv_lt_L : v ≤ L := by omega
      have hvt : v - 1 ≤ L - v := by omega
      let Sx := (range (p ^ (L - v))).filter (fun x =>
        ((range (L - v)).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card ≤ v - 1)
      let Sr := Sx.image (fun x => i + p ^ v * x)
      have hR2b_sub : R2b p v ⊆ (range T).filter (fun u => (M * (u + 1) - 1) % p ^ L ∈ Sr) := by
        intro u hu
        rw [mem_filter] at hu
        obtain ⟨huT, hucut, hpvdvd, hcarry_le⟩ := hu
        rw [mem_filter]
        refine ⟨huT, ?_⟩
        let n := M * (u + 1) - 1
        let r := n % p ^ L
        have hL_log : L ≤ Nat.log p (2 * n) := log_two_n_ge hk hM hT hp hp7 hpT hucut
        have hri : r % p ^ v = i := by
          have hpB : B < p := (mem_Ioc.mp (mem_filter.mp hpP).1).1
          have hi_lt : i < p ^ v := by
            have : p ≤ p ^ v := Nat.le_self_pow (by omega) p
            omega
          have hge : i ≤ n := by
            have : k + 2 ≤ M := by omega
            have : M ≤ M * (u + 1) := Nat.le_mul_of_pos_right M (by omega)
            dsimp [n]; omega
          have hmod_n : n % p ^ v = i := by
            have h1 := ((Nat.modEq_iff_dvd' hge).mpr hpvdvd).symm
            simpa [Nat.ModEq, Nat.mod_eq_of_lt hi_lt] using h1
          have hpv_dvd : p ^ v ∣ p ^ L := Nat.pow_dvd_pow p hv_lt_L
          rw [← hmod_n]
          exact Nat.mod_mod_of_dvd n hpv_dvd
        have hx_lt : r / p ^ v < p ^ (L - v) := by
          have hr_lt : r < p ^ L := Nat.mod_lt n (pow_pos hp.pos L)
          have hpow : p ^ L = p ^ v * p ^ (L - v) := by
            rw [← pow_add, Nat.add_sub_of_le hv_lt_L]
          rw [hpow] at hr_lt
          exact Nat.div_lt_of_lt_mul hr_lt
        have hr_eq : i + p ^ v * (r / p ^ v) = r := by
          rw [← hri, Nat.mod_add_div]
        refine mem_image.mpr ⟨r / p ^ v, mem_filter.mpr ⟨mem_range.mpr hx_lt, ?_⟩, hr_eq⟩
        -- Inject high digits s in range (L - v) into carry indices j = v + s + 1 in Icc 1 (log p (2n))
        have hinj :
            ((range (L - v)).filter (fun s => p ≤ 2 * (((r / p ^ v) / p ^ s) % p))).card ≤
              ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
          refine card_le_card_of_injOn (fun s => v + s + 1) ?_ ?_
          · intro s hs
            simp only [mem_coe, mem_filter, mem_range] at hs
            simp only [mem_coe, mem_filter, mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hdig_r : p ≤ 2 * ((r / p ^ (v + s)) % p) := by
              have hs2 := hs.2
              rwa [digit_div_pow] at hs2
            have hdig_n : p ≤ 2 * ((n / p ^ (v + s)) % p) := by
              rwa [digit_mod_pow hp.pos (by omega : v + s < L)] at hdig_r
            exact digit_high_implies_carry hp.pos (by omega : 1 ≤ v + s + 1)
              (by simpa using hdig_n)
          · intro s1 _ s2 _ heq; dsimp only at heq; omega
        exact hinj.trans hcarry_le
      have hSr_card : (Sr.card : ℝ) ≤
          ((11 : ℝ) / 14) ^ (L - v) * (2 : ℝ) ^ (v - 1) * (p : ℝ) ^ (L - v) := by
        have h1 : Sr.card ≤ Sx.card := card_image_le
        exact (by exact_mod_cast h1 : (Sr.card : ℝ) ≤ (Sx.card : ℝ)).trans
          (bad_digits_tilt_bound hp7 hvt)
      have hcnt := mod_set_count_real (S := Sr) (by omega : 1 < M) (hcop.pow_left L) hpL_leT (pow_pos hp.pos L)
      have hR2b_le : ((R2b p v).card : ℝ) ≤ (Sr.card : ℝ) * (2 * (T : ℝ) / ((p ^ L : ℕ) : ℝ)) :=
        (by exact_mod_cast card_le_card hR2b_sub : ((R2b p v).card : ℝ) ≤ _).trans hcnt
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hpow_L : ((p ^ L : ℕ) : ℝ) = (p : ℝ) ^ (L - v) * ((p : ℝ) ^ 2 * (p : ℝ) ^ (v - 2)) := by
        push_cast
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le hv2, Nat.sub_add_cancel hv_lt_L]
      have h11 : ((11 : ℝ) / 14) ^ (L - v) ≤ ((5 : ℝ) / 6) ^ d := by
        calc ((11 : ℝ) / 14) ^ (L - v)
            ≤ ((11 : ℝ) / 14) ^ d :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hMd
          _ ≤ ((5 : ℝ) / 6) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      have h7le : (7 : ℝ) ^ (v - 2) ≤ (p : ℝ) ^ (v - 2) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp7) _
      calc ((R2b p v).card : ℝ)
          ≤ (Sr.card : ℝ) * (2 * (T : ℝ) / ((p ^ L : ℕ) : ℝ)) := hR2b_le
        _ ≤ (((11 : ℝ) / 14) ^ (L - v) * (2 : ℝ) ^ (v - 1) * (p : ℝ) ^ (L - v)) *
              (2 * (T : ℝ) / ((p : ℝ) ^ (L - v) * ((p : ℝ) ^ 2 * (p : ℝ) ^ (v - 2)))) := by
            rw [hpow_L]
            exact mul_le_mul_of_nonneg_right hSr_card (by positivity)
        _ = 2 * (T : ℝ) * ((11 : ℝ) / 14) ^ (L - v) * ((2 : ℝ) ^ (v - 1) / (p : ℝ) ^ (v - 2)) *
              ((1 : ℝ) / (p : ℝ) ^ 2) := by
            field_simp [hpR.ne']
        _ ≤ 2 * (T : ℝ) * ((5 : ℝ) / 6) ^ d * ((2 : ℝ) ^ (v - 1) / (7 : ℝ) ^ (v - 2)) *
              ((1 : ℝ) / (p : ℝ) ^ 2) := by
            have hfrac : (2 : ℝ) ^ (v - 1) / (p : ℝ) ^ (v - 2) ≤
                (2 : ℝ) ^ (v - 1) / (7 : ℝ) ^ (v - 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h7le
            have hA : 2 * (T : ℝ) * ((11 : ℝ) / 14) ^ (L - v) ≤
                2 * (T : ℝ) * ((5 : ℝ) / 6) ^ d :=
              mul_le_mul_of_nonneg_left h11 (by positivity)
            have hB : 2 * (T : ℝ) * ((11 : ℝ) / 14) ^ (L - v) *
                  ((2 : ℝ) ^ (v - 1) / (p : ℝ) ^ (v - 2)) ≤
                2 * (T : ℝ) * ((5 : ℝ) / 6) ^ d * ((2 : ℝ) ^ (v - 1) / (7 : ℝ) ^ (v - 2)) :=
              mul_le_mul hA hfrac (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hB (by positivity)
    have hR2b_tot :
        ((P_all.biUnion (fun p => (Icc 2 (d / 2)).biUnion (R2b p))).card : ℝ) ≤
          1 * ((5 : ℝ) / 6) ^ d * (T : ℝ) := by
      have h1 : ((P_all.biUnion (fun p => (Icc 2 (d / 2)).biUnion (R2b p))).card : ℝ) ≤
          ∑ p ∈ P_all, ∑ v ∈ Icc 2 (d / 2), ((R2b p v).card : ℝ) := by
        have ha : (P_all.biUnion (fun p => (Icc 2 (d / 2)).biUnion (R2b p))).card ≤
            ∑ p ∈ P_all, ((Icc 2 (d / 2)).biUnion (R2b p)).card := card_biUnion_le
        have hb : ∑ p ∈ P_all, ((Icc 2 (d / 2)).biUnion (R2b p)).card ≤
            ∑ p ∈ P_all, ∑ v ∈ Icc 2 (d / 2), (R2b p v).card :=
          sum_le_sum (fun p _ => card_biUnion_le)
        exact_mod_cast ha.trans hb
      have h2 : ∑ p ∈ P_all, ∑ v ∈ Icc 2 (d / 2), ((R2b p v).card : ℝ) ≤
          (2 * (T : ℝ) * ((5 : ℝ) / 6) ^ d) *
            (∑ v ∈ Icc 2 (d / 2), (2 : ℝ) ^ (v - 1) / (7 : ℝ) ^ (v - 2)) *
            (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ^ 2) := by
        have hle := sum_le_sum (fun p hpP => sum_le_sum (fun v hv => hR2b_each p hpP v hv))
        refine hle.trans (le_of_eq ?_)
        rw [mul_sum]
        refine sum_congr rfl (fun p _ => ?_)
        rw [mul_sum, sum_mul]
      have hv_sum : ∑ v ∈ Icc 2 (d / 2), (2 : ℝ) ^ (v - 1) / (7 : ℝ) ^ (v - 2) ≤ 3 := by
        let N := d / 2 + 1 - 2
        have hbij : ∑ v ∈ Icc 2 (d / 2), (2 : ℝ) ^ (v - 1) / (7 : ℝ) ^ (v - 2) =
            2 * ∑ j ∈ range N, ((2 : ℝ) / 7) ^ j := by
          rw [mul_sum]
          refine Finset.sum_nbij (fun v => v - 2) ?_ ?_ ?_ ?_
          · intro v hv; rw [mem_Icc] at hv; rw [mem_range]; omega
          · intro v1 hv1 v2 hv2 heq; simp only [mem_coe, mem_Icc] at hv1 hv2; dsimp only at heq; omega
          · intro j hj; simp only [mem_coe, mem_range] at hj
            exact ⟨j + 2, by simp only [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
          · intro v hv
            rw [mem_Icc] at hv
            rw [div_pow, show v - 1 = (v - 2) + 1 by omega, pow_succ']
            ring
        rw [hbij]
        have hgeom := geom_sum_le (r := (2 : ℝ) / 7) (by norm_num) (by norm_num) N
        have hval : (1 : ℝ) / (1 - (2 : ℝ) / 7) = 7 / 5 := by norm_num
        rw [hval] at hgeom
        linarith
      have hP_sub : P_all ⊆ Icc 7 Q := fun p hpP => by
        obtain ⟨_, hp7, hpQ, _, _, _, _⟩ := hp_facts p hpP
        exact mem_Icc.mpr ⟨hp7, hpQ⟩
      have hp_sum : ∑ p ∈ P_all, ((1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / 6 :=
        (sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)).trans (sum_inv_sq_le Q)
      calc ((P_all.biUnion (fun p => (Icc 2 (d / 2)).biUnion (R2b p))).card : ℝ)
          ≤ (2 * (T : ℝ) * ((5 : ℝ) / 6) ^ d) *
              (∑ v ∈ Icc 2 (d / 2), (2 : ℝ) ^ (v - 1) / (7 : ℝ) ^ (v - 2)) *
              (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ^ 2) := h1.trans h2
        _ ≤ (2 * (T : ℝ) * ((5 : ℝ) / 6) ^ d) * 3 * (1 / 6) := by
            have hA : (2 * (T : ℝ) * ((5 : ℝ) / 6) ^ d) *
                  (∑ v ∈ Icc 2 (d / 2), (2 : ℝ) ^ (v - 1) / (7 : ℝ) ^ (v - 2)) ≤
                (2 * (T : ℝ) * ((5 : ℝ) / 6) ^ d) * 3 :=
              mul_le_mul_of_nonneg_left hv_sum (by positivity)
            exact mul_le_mul hA hp_sum (by positivity) (by positivity)
        _ = 1 * ((5 : ℝ) / 6) ^ d * (T : ℝ) := by ring
    -- Combine 3 regimes
    have hcard_comb : ((E_big_i i).card : ℝ) ≤
        ((P_all.biUnion R1).card : ℝ) +
        ((P_all.biUnion R2a).card : ℝ) +
        ((P_all.biUnion (fun p => (Icc 2 (d / 2)).biUnion (R2b p))).card : ℝ) := by
      have h1 : (E_big_i i).card ≤
          (P_all.biUnion R1).card + (P_all.biUnion R2a).card +
          (P_all.biUnion (fun p => (Icc 2 (d / 2)).biUnion (R2b p))).card := by
        calc (E_big_i i).card
            ≤ (P_all.biUnion R1 ∪ P_all.biUnion R2a ∪
                P_all.biUnion (fun p => (Icc 2 (d / 2)).biUnion (R2b p))).card :=
              card_le_card hsplit
          _ ≤ (P_all.biUnion R1 ∪ P_all.biUnion R2a).card +
              (P_all.biUnion (fun p => (Icc 2 (d / 2)).biUnion (R2b p))).card := card_union_le _ _
          _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
      exact_mod_cast h1
    linarith [hcard_comb, hR1_tot, hR2a_tot, hR2b_tot]
  have hBig : (E_big.card : ℝ) ≤ (k + 1 : ℝ) * (21 * ((5 : ℝ) / 6) ^ d * (T : ℝ)) := by
    have h1 : (E_big.card : ℝ) ≤ ∑ i ∈ range (k + 1), ((E_big_i i).card : ℝ) := by
      exact_mod_cast (card_le_card hBig_union).trans card_biUnion_le
    calc (E_big.card : ℝ)
        ≤ ∑ i ∈ range (k + 1), ((E_big_i i).card : ℝ) := h1
      _ ≤ ∑ _i ∈ range (k + 1), (21 * ((5 : ℝ) / 6) ^ d * (T : ℝ)) :=
          sum_le_sum hBig_i_bound
      _ = ((k + 1 : ℕ) : ℝ) * (21 * ((5 : ℝ) / 6) ^ d * (T : ℝ)) := by simp
      _ = (k + 1 : ℝ) * (21 * ((5 : ℝ) / 6) ^ d * (T : ℝ)) := by push_cast; rfl
  have hTotR : (E.card : ℝ) ≤ 160 * ((k + 1 : ℕ) : ℝ) * ((5 : ℝ) / 6) ^ d * (T : ℝ) := by
    have hE_splitR : (E.card : ℝ) ≤ (E_small.card : ℝ) + (E_big.card : ℝ) := by
      exact_mod_cast hE_split
    have hpos : 0 ≤ ((5 : ℝ) / 6) ^ d * (T : ℝ) := by positivity
    have hkR : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    push_cast
    nlinarith
  have hFinalR : (6 : ℝ) ^ d * (E.card : ℝ) ≤ 160 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ d * (T : ℝ) := by
    rw [div_pow] at hTotR
    have h6pos : (0 : ℝ) < (6 : ℝ) ^ d := by positivity
    have hmul := mul_le_mul_of_nonneg_left hTotR h6pos.le
    calc (6 : ℝ) ^ d * (E.card : ℝ)
        ≤ (6 : ℝ) ^ d * (160 * ((k + 1 : ℕ) : ℝ) * ((5 : ℝ) ^ d / (6 : ℝ) ^ d) * (T : ℝ)) := hmul
      _ = 160 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ d * (T : ℝ) := by field_simp [h6pos.ne']
  exact_mod_cast hFinalR

end OMA.P_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1_H1.main_proof
