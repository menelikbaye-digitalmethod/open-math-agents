import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1

open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace OMA.E1052Cyc

lemma prodIcc (n : ℕ) : (1:ℝ)/4 + (1/2)^(n+2) ≤ ∏ b ∈ Finset.Icc 1 (n+1), (1 - (1/2:ℝ)^b) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have h1 : (0:ℝ) < (1/2)^(n+2) := by positivity
    have h2 : (1/2:ℝ)^(n+2) ≤ 1/4 := by
      calc (1/2:ℝ)^(n+2) ≤ (1/2)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1/4 := by norm_num
    have e : (1/2:ℝ)^(n+1+2) = (1/2)^(n+2) * (1/2) := pow_succ _ _
    have e' : (1/2:ℝ)^(n+1+1) = (1/2)^(n+2) := rfl
    rw [e, e']
    have h3 : 0 ≤ 1 - (1/2:ℝ)^(n+2) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ih h3]

lemma prod_ge (n : ℕ) (hn : 0 < n) :
    (1:ℝ)/4 ≤ ∏ b ∈ n.divisors, (1 - (1/2:ℝ)^b) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd => by
    have := Nat.divisor_le hd
    have := Nat.pos_of_mem_divisors hd
    simp only [Finset.mem_Icc]; omega
  have hnn : ∀ b ∈ Finset.Icc 1 n, (0:ℝ) ≤ 1 - (1/2:ℝ)^b := fun b _ => by
    have : (1/2:ℝ)^b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hle : ∏ b ∈ Finset.Icc 1 n \ n.divisors, (1 - (1/2:ℝ)^b) ≤ 1 :=
    Finset.prod_le_one (fun b hb => hnn b (Finset.sdiff_subset hb)) (fun b _ => by
      have : (0:ℝ) ≤ (1/2:ℝ)^b := by positivity
      linarith)
  have hP : 0 ≤ ∏ b ∈ n.divisors, (1 - (1/2:ℝ)^b) :=
    Finset.prod_nonneg (fun b hb => hnn b (hsub hb))
  have := Finset.prod_sdiff hsub (f := fun b => (1 - (1/2:ℝ)^b))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := prodIcc m
  have : (0:ℝ) < (1/2)^(m+2) := by positivity
  nlinarith

noncomputable def r (d : ℕ) : ℝ := (cyclotomic d ℝ).eval 2 / 2 ^ (Nat.totient d)

lemma hprod (n : ℕ) (hn : 0 < n) : ∏ d ∈ n.divisors, r d = 1 - (1/2:ℝ)^n := by
  unfold r
  rw [Finset.prod_div_distrib, ← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one hn,
    Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  have : (0:ℝ) < 2^n := by positivity
  field_simp
  rw [mul_sub, ← mul_pow]; norm_num

lemma r_eq (n : ℕ) (hn : 0 < n) :
    ∏ x ∈ n.divisorsAntidiagonal, (1 - (1/2:ℝ)^x.2) ^ (μ x.1) = r n := by
  have := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero (f := r) (g := fun n => 1 - (1/2:ℝ)^n)
    (fun d _ => by
      unfold r
      have := cyclotomic_pos' d (R := ℝ) (x := 2) (by norm_num)
      positivity)
    (fun d hd => by
      have : (1/2:ℝ)^d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith)).1 hprod n hn
  exact this

lemma zpow_ge (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (z : ℤ) (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    a ≤ a ^ z := by
  rcases hz with rfl | rfl | rfl
  · simpa using h1
  · simp
  · rw [zpow_neg_one]
    calc a ≤ 1 := h1
      _ ≤ a⁻¹ := one_le_inv₀ h0 |>.2 h1

lemma r_ge (n : ℕ) (hn : 0 < n) : (1:ℝ)/4 ≤ r n := by
  rw [← r_eq n hn]
  refine le_trans (prod_ge n hn) ?_
  have e := Nat.prod_divisorsAntidiagonal' (f := fun _ b => (1 - (1/2:ℝ)^b)) (n := n)
  try simp only at e
  rw [← e]
  apply Finset.prod_le_prod
  · intro x hx
    have : (1/2:ℝ)^x.2 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · intro x hx
    have h2 := Nat.snd_mem_divisors_of_mem_antidiagonal hx
    have hp := Nat.pos_of_mem_divisors h2
    have : (1/2:ℝ)^x.2 < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact zpow_ge _ (by linarith) (by linarith [(by positivity : (0:ℝ) < (1/2)^x.2)]) _ (moebius_eq_or _)

lemma odd_tot : ∀ m : ℕ, Odd m → m ≤ Nat.totient m ^ 2 := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro ho
    have hpo : Odd p := (Nat.Odd.of_mul_right (by rw [← pow_succ, Nat.sub_add_cancel hk]; exact ho) : Odd p)
    have hp3 : 3 ≤ p := by
      rcases hpo with ⟨c, hc⟩; have := hp.two_le; omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
    have h2 : p ≤ (p - 1) ^ 2 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
      rw [show q + 3 - 1 = q + 2 by omega]; nlinarith
    calc p ^ (j + 1) = p ^ j * p := pow_succ _ _
      _ ≤ (p ^ j * p ^ j) * (p - 1) ^ 2 := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) h2
      _ = (p ^ j * (p - 1)) ^ 2 := by ring
  | zero => intro h; simp at h
  | one => intro _; simp
  | coprime a b ha hb hab iha ihb =>
    intro ho
    have hoa : Odd a := Nat.Odd.of_mul_left ho
    have hob : Odd b := Nat.Odd.of_mul_right ho
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha hoa) (ihb hob)

lemma tot_bound (n : ℕ) (hn : 0 < n) : n ≤ 2 * Nat.totient n ^ 2 := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)
  rw [Nat.totient_mul hcop, mul_pow]
  have h1 := odd_tot m hm
  have h2 : 2 ^ k ≤ 2 * Nat.totient (2 ^ k) ^ 2 := by
    rcases k with _ | j
    · simp
    · rw [Nat.totient_prime_pow_succ Nat.prime_two]
      simp only [Nat.reduceSub, mul_one]
      rw [pow_succ, ← pow_mul]
      have : 2 ^ j ≤ 2 ^ (j * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  calc 2 ^ k * m ≤ (2 * Nat.totient (2 ^ k) ^ 2) * Nat.totient m ^ 2 := Nat.mul_le_mul h2 h1
    _ = _ := by ring

lemma pow_big : ∀ t, 10 ≤ t → 8 * t ^ 2 < 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have e : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    rw [e]; nlinarith

end OMA.E1052Cyc

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1.H1 := by
  open OMA.E1052Cyc in
  refine ⟨200, fun n hn => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.totient n := ⟨_, rfl⟩
  have hb := tot_bound n (by omega)
  rw [← ht] at hb
  have ht10 : 10 ≤ t := by
    by_contra h
    have : t ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hp := pow_big t ht10
  have hr := r_ge n (by omega)
  have hv : ((((cyclotomic n ℤ).eval 2 : ℤ)) : ℝ) = (cyclotomic n ℝ).eval 2 := by
    have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom ℝ)
    simpa using this.symm
  have hrv : (cyclotomic n ℝ).eval 2 = r n * 2 ^ t := by
    unfold r; rw [← ht]; field_simp
  have hbR : (n:ℝ) ≤ 2 * (t:ℝ) ^ 2 := by exact_mod_cast hb
  have hpR : 8 * (t:ℝ) ^ 2 < 2 ^ t := by exact_mod_cast hp
  have h2 : (0:ℝ) < 2 ^ t := by positivity
  have key : (n:ℝ) < (((cyclotomic n ℤ).eval 2 : ℤ) : ℝ) := by
    rw [hv, hrv]; nlinarith
  have key' : (n:ℤ) < (cyclotomic n ℤ).eval 2 := by exact_mod_cast key
  have := Int.natAbs_of_nonneg (show (0:ℤ) ≤ (cyclotomic n ℤ).eval 2 by omega)
  omega

