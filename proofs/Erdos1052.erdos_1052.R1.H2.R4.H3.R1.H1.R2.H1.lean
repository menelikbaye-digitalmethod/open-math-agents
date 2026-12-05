import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2

open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace E1052Zs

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

variable (b : ℕ)

noncomputable def r (d : ℕ) : ℝ := (cyclotomic d ℝ).eval (b:ℝ) / (b:ℝ) ^ (Nat.totient d)

lemma hprod (hb : 2 ≤ b) (n : ℕ) (hn : 0 < n) : ∏ d ∈ n.divisors, r b d = 1 - (1/(b:ℝ))^n := by
  unfold r
  rw [Finset.prod_div_distrib, ← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one hn,
    Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have : (0:ℝ) < (b:ℝ)^n := by positivity
  field_simp
  have h1 : (b:ℝ)^n * (1/(b:ℝ))^n = 1 := by rw [← mul_pow, mul_one_div_cancel (ne_of_gt hb0), one_pow]
  linear_combination h1

lemma r_eq (hb : 2 ≤ b) (n : ℕ) (hn : 0 < n) :
    ∏ x ∈ n.divisorsAntidiagonal, (1 - (1/(b:ℝ))^x.2) ^ (μ x.1) = r b n := by
  have hb1 : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0:ℝ) < b := by linarith
  have := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero (f := r b) (g := fun n => 1 - (1/(b:ℝ))^n)
    (fun d _ => by
      unfold r
      have := cyclotomic_pos' d (R := ℝ) (x := (b:ℝ)) hb1
      positivity)
    (fun d hd => by
      have : (1/(b:ℝ))^d < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hb0).2 hb1) (by omega)
      linarith)).1 (hprod b hb) n hn
  exact this

lemma zpow_ge (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (z : ℤ) (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    a ≤ a ^ z := by
  rcases hz with rfl | rfl | rfl
  · simpa using h1
  · simp
  · rw [zpow_neg_one]
    calc a ≤ 1 := h1
      _ ≤ a⁻¹ := one_le_inv₀ h0 |>.2 h1

lemma r_ge (hb : 2 ≤ b) (n : ℕ) (hn : 0 < n) : (1:ℝ)/4 ≤ r b n := by
  have hb1 : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0:ℝ) < b := by linarith
  have hb2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hib : 1/(b:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hb2
  have hib1 : 1/(b:ℝ) < 1 := (div_lt_one hb0).2 hb1
  rw [← r_eq b hb n hn]
  refine le_trans (prod_ge n hn) ?_
  refine le_trans (Finset.prod_le_prod (g := fun d => 1 - (1/(b:ℝ))^d) ?_ ?_) ?_
  · intro d hd
    have : (1/2:ℝ)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · intro d hd
    have : (1/(b:ℝ))^d ≤ (1/2)^d := pow_le_pow_left₀ (by positivity) hib d
    linarith
  have e := Nat.prod_divisorsAntidiagonal' (f := fun _ b' => (1 - (1/(b:ℝ))^b')) (n := n)
  try simp only at e
  rw [← e]
  apply Finset.prod_le_prod
  · intro x hx
    have : (1/(b:ℝ))^x.2 ≤ 1 := pow_le_one₀ (by positivity) hib1.le
    linarith
  · intro x hx
    have h2 := Nat.snd_mem_divisors_of_mem_antidiagonal hx
    have hp := Nat.pos_of_mem_divisors h2
    have : (1/(b:ℝ))^x.2 < 1 := pow_lt_one₀ (by positivity) hib1 (by omega)
    exact zpow_ge _ (by linarith) (by linarith [(by positivity : (0:ℝ) < (1/(b:ℝ))^x.2)]) _ (moebius_eq_or _)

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

lemma pow_big3 : ∀ t, 5 ≤ t → 8 * t ^ 2 < 3 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have e : 3 ^ (t + 1) = 3 * 3 ^ t := by ring
    rw [e]; nlinarith

lemma tot_small : ∀ n < 33, 10 ≤ n → n % 4 = 2 → 4 * n < 3 ^ Nat.totient n := by decide +kernel

theorem big (hb : 3 ≤ b) (n : ℕ) (hn : 10 ≤ n) (h4 : n % 4 = 2) :
    n < ((cyclotomic n ℤ).eval (b:ℤ)).natAbs := by
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.totient n := ⟨_, rfl⟩
  have hb' := tot_bound n (by omega)
  rw [← ht] at hb'
  have hp : 4 * n < 3 ^ t := by
    by_cases ht5 : 5 ≤ t
    · have := pow_big3 t ht5; nlinarith
    · have : n < 33 := by
        have : t ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      rw [ht]; exact tot_small n this hn h4
  have hr := r_ge b (by omega) n (by omega)
  have hv : ((((cyclotomic n ℤ).eval (b:ℤ) : ℤ)) : ℝ) = (cyclotomic n ℝ).eval (b:ℝ) := by
    have := cyclotomic.eval_apply (b:ℤ) n (Int.castRingHom ℝ)
    simpa using this.symm
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hrv : (cyclotomic n ℝ).eval (b:ℝ) = r b n * (b:ℝ) ^ t := by
    unfold r; rw [← ht]; field_simp
  have hpR : 4 * (n:ℝ) < 3 ^ t := by exact_mod_cast hp
  have h3b : (3:ℝ) ^ t ≤ (b:ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) t
  have h2 : (0:ℝ) < 3 ^ t := by positivity
  have key : (n:ℝ) < (((cyclotomic n ℤ).eval (b:ℤ) : ℤ) : ℝ) := by
    rw [hv, hrv]; nlinarith
  have key' : (n:ℤ) < (cyclotomic n ℤ).eval (b:ℤ) := by exact_mod_cast key
  have := Int.natAbs_of_nonneg (show (0:ℤ) ≤ (cyclotomic n ℤ).eval (b:ℤ) by omega)
  omega

theorem big6 (hb : 3 ≤ b) : 6 < ((cyclotomic 6 ℤ).eval (b:ℤ)).natAbs := by
  rw [cyclotomic_six]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]
  have : (3:ℤ) ≤ b := by exact_mod_cast hb
  have h : (6:ℤ) < (b:ℤ)^2 - b + 1 := by nlinarith
  omega

theorem codd (hb : Odd b) (e : ℕ) (he : Odd e) (he3 : 3 ≤ e) :
    ¬ 2 ∣ ((cyclotomic (2 * e) ℤ).eval (b:ℤ)).natAbs := by
  have h1 : (cyclotomic (2 * e) ℤ).eval 1 = 1 := by
    apply eval_one_cyclotomic_not_prime_pow
    intro p hp k h
    have h2 : 2 ∣ p ^ k := Dvd.intro e h.symm
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    subst hp2
    rcases k with _ | k
    · simp at h; omega
    rw [pow_succ] at h
    have : e = 2 ^ k := by omega
    rcases k with _ | k
    · simp at this; omega
    rw [pow_succ] at this
    obtain ⟨t, ht⟩ := he
    omega
  have h2 := Polynomial.sub_dvd_eval_sub (b:ℤ) 1 (cyclotomic (2 * e) ℤ)
  rw [h1] at h2
  have h3 : (2:ℤ) ∣ (b:ℤ) - 1 := by
    obtain ⟨t, ht⟩ := hb
    exact ⟨t, by rw [ht]; push_cast; ring⟩
  have h4 := dvd_trans h3 h2
  intro h5
  have h6 : (2:ℤ) ∣ (cyclotomic (2 * e) ℤ).eval (b:ℤ) := Int.natAbs_dvd_natAbs.1 (by simpa using h5)
  omega

theorem sol (hb : 2 ≤ b) (n : ℕ) (hn : 2 < n)
    (hodd : ¬ 2 ∣ ((cyclotomic n ℤ).eval (b:ℤ)).natAbs)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ ((cyclotomic n ℤ).eval (b:ℤ)).natAbs → p ≤ n) :
    ((cyclotomic n ℤ).eval (b:ℤ)).natAbs ∣ n := by
  set c := ((cyclotomic n ℤ).eval (b:ℤ)).natAbs with hc
  have hb1 : (1:ℤ) < b := by exact_mod_cast (by omega : 1 < b)
  have hpos : 0 < (cyclotomic n ℤ).eval (b:ℤ) := cyclotomic_pos' n hb1
  have hc0 : c ≠ 0 := by omega
  have hone : ∀ g, 1 ≤ b ^ g := fun g => Nat.one_le_pow _ _ (by omega)
  have hdvd : ∀ g, g ∣ n → g < n → (b ^ g - 1) * c ∣ b ^ n - 1 := by
    intro g hg hgn
    have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.2 ⟨hg, hgn⟩)
    have h2 := Polynomial.eval_dvd (x := (b:ℤ)) h
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h2
    have h3 := Int.natAbs_dvd_natAbs.2 h2
    rw [Int.natAbs_mul] at h3
    have e1 : ((b:ℤ) ^ g - 1).natAbs = b ^ g - 1 := by
      have : (((b ^ g - 1 : ℕ)) : ℤ) = (b:ℤ) ^ g - 1 := by
        rw [Nat.cast_sub (hone g)]; push_cast; ring
      rw [← this]; simp only [Int.natAbs_natCast]
    have e2 : ((b:ℤ) ^ n - 1).natAbs = b ^ n - 1 := by
      have : (((b ^ n - 1 : ℕ)) : ℤ) = (b:ℤ) ^ n - 1 := by
        rw [Nat.cast_sub (hone n)]; push_cast; ring
      rw [← this]; simp only [Int.natAbs_natCast]
    rwa [e1, e2] at h3
  have hn1 : b ^ n - 1 ≠ 0 := by
    have : 2 ≤ b ^ n := by
      calc 2 ≤ b ^ 1 := by simpa using hb
        _ ≤ b ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [← Nat.factorization_le_iff_dvd hc0 (by omega)]
  intro q
  by_cases hq : q.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  by_cases hqc : q ∣ c
  swap
  · simp [Nat.factorization_eq_zero_of_not_dvd hqc]
  have := Fact.mk hq
  have hcd : c ∣ b ^ n - 1 := dvd_trans (dvd_mul_left c (b ^ 1 - 1)) (hdvd 1 (one_dvd _) (by omega))
  have hqn : q ∣ b ^ n - 1 := dvd_trans hqc hcd
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hodd hqc
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have z1 : (b : ZMod q) ^ n = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ q).2 hqn
    rw [Nat.cast_sub (hone n)] at this
    push_cast at this
    exact sub_eq_zero.1 this
  have h2ne : (b : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at z1
    exact zero_ne_one z1
  have z2 : (b : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  set g := n.gcd (q - 1) with hg
  have zg : (b : ZMod q) ^ g = 1 := pow_gcd_eq_one.2 ⟨z1, z2⟩
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hglt : g < n := by
    rcases (Nat.le_of_dvd (by omega) hgn).lt_or_eq with h | h
    · exact h
    · exfalso
      have : n ∣ q - 1 := h ▸ Nat.gcd_dvd_right n (q - 1)
      have := Nat.le_of_dvd (by have := hq.two_le; omega) this
      have := hsmall q hq hqc
      omega
  have hqg : q ∣ b ^ g - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (hone g)]
    push_cast; rw [zg, sub_self]
  have hgt : 1 < b ^ g := Nat.one_lt_pow (by omega) (by omega)
  have hq2g : ¬ q ∣ b ^ g := by
    intro h
    have := Nat.dvd_sub h hqg
    rw [Nat.sub_sub_self (hone g)] at this
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  have lte := padicValNat.pow_sub_pow (p := q) hqodd (x := b ^ g) (y := 1) hgt (by simpa using hqg) hq2g
    (n := n / g) (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg0; omega)
  rw [one_pow, ← pow_mul, Nat.mul_div_cancel' hgn] at lte
  have hf := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by omega) hc0) hn1).2 (hdvd g hgn hglt) q
  rw [Nat.factorization_mul (by omega) hc0, Finsupp.add_apply] at hf
  simp only [Nat.factorization_def _ hq] at hf ⊢
  rw [lte] at hf
  have hnd : (n / g).factorization q ≤ n.factorization q :=
    (Nat.factorization_le_iff_dvd (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg0; omega)
      (by omega)).2 (Nat.div_dvd_of_dvd hgn) q
  simp only [Nat.factorization_def _ hq] at hnd
  omega

theorem prim (hb : 3 ≤ b) (hbo : Odd b) (e : ℕ) (he : Odd e) (he3 : 3 ≤ e) :
    ∃ q, q.Prime ∧ IsPrimitiveRoot (b : ZMod q) (2 * e) := by
  have hbig : 2 * e < ((cyclotomic (2 * e) ℤ).eval (b:ℤ)).natAbs := by
    by_cases h3 : e = 3
    · subst h3; exact big6 b hb
    · have : 5 ≤ e := by obtain ⟨t, ht⟩ := he; omega
      exact big b hb (2 * e) (by omega) (by obtain ⟨t, ht⟩ := he; omega)
  obtain ⟨q, hq, hnq, hqd⟩ : ∃ q, q.Prime ∧ 2 * e < q ∧
      q ∣ ((cyclotomic (2 * e) ℤ).eval (b:ℤ)).natAbs := by
    by_contra hcon
    push Not at hcon
    have hd := sol b (by omega) (2 * e) (by omega) (codd b hbo e he he3) (fun p hp hd => by
      by_contra h; exact absurd (hcon p hp (by omega)) (not_not.2 hd))
    have := Nat.le_of_dvd (by omega) hd
    omega
  refine ⟨q, hq, ?_⟩
  have := Fact.mk hq
  have hne : NeZero (((2 * e : ℕ)) : ZMod q) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega⟩
  rw [← Polynomial.isRoot_cyclotomic_iff]
  have e' := cyclotomic.eval_apply (b:ℤ) (2 * e) (Int.castRingHom (ZMod q))
  simp only [eq_intCast, Int.cast_natCast] at e'
  rw [IsRoot, e']
  have : (q:ℤ) ∣ (cyclotomic (2 * e) ℤ).eval (b:ℤ) := Int.natCast_dvd.2 hqd
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 this

end E1052Zs

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R2.H1 := by
  intro q e hq hq2 he3 he
  have hb3 : 3 ≤ q := by have := hq.two_le; omega
  obtain ⟨p, hp, hprim⟩ := E1052Zs.prim q hb3 (hq.odd_of_ne_two hq2) e he he3
  have := Fact.mk hp
  have hx1 : (q : ZMod p) ^ e ≠ 1 := by
    intro h
    have := (hprim.pow_eq_one_iff_dvd e).1 h
    have := Nat.le_of_dvd (by omega) this
    omega
  refine ⟨p, hp, ?_, ?_⟩
  · have hx : ((q : ZMod p) ^ e) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact hprim.pow_eq_one
    have hm : (q : ZMod p) ^ e + 1 = 0 := by
      have : ((q : ZMod p) ^ e - 1) * ((q : ZMod p) ^ e + 1) = 0 := by
        linear_combination hx
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hx1
      · exact h
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hm
  · intro j hj0 hje hd
    have hm : (q : ZMod p) ^ j + 1 = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ p).2 hd
      push_cast at this
      exact this
    have hx : (q : ZMod p) ^ (2 * j) = 1 := by
      have : (q : ZMod p) ^ j = -1 := eq_neg_of_add_eq_zero_left hm
      rw [mul_comm, pow_mul, this]; norm_num
    have := (hprim.pow_eq_one_iff_dvd (2 * j)).1 hx
    have := Nat.le_of_dvd (by omega) this
    omega
