import OMAReductions.R_Erdos696_erdos_696_R2
import Mathlib

/-!
# Proof of Erdos696.erdos_696.R2.H1

Elementary upper bound on the divisor-chain function `H(n)`: for all sufficiently large `x`,
at most `1/8` of the natural numbers `n < x` satisfy `2 * Real.iteratedLog n < H n`.

Method:
1. Fix `A0 = 100^4 + 1` and `s(a) = a^(3/4) = a * (1/a)^(1/4)`.
2. Any pair of divisors `a < b` of `n` with `b ≡ 1 [MOD a]` satisfies `Nat.Coprime a b`,
   hence `a * b ∣ n`. Summing `1 / (a * b)` over `a ≥ A0` and `a < b ≤ exp(s(a))` with
   `b ≡ 1 [MOD a]` gives `≤ ∑_{a ≥ A0} (1 + s(a)) / a^2 ≤ 1 / 20` via elementary telescoping.
3. If `n ∈ [x / 20, x)` has no such bad jump above `A0`, then along any valid chain
   `d_0 < d_1 < ... < d_{L-1}` of divisors of `n`, induction yields `d_{A0 + j} ≥ tower (j + 2)^2`,
   forcing `H n ≤ A0 + Real.iteratedLog x ≤ 2 * Real.iteratedLog n` for `x` sufficiently large.

Credit: @Narden91
-/

namespace OMA.Erdos696R2H1

open Filter Set Real Erdos696
open scoped Classical

private noncomputable def tower : ℕ → ℝ
  | 0 => 1
  | k + 1 => Real.exp (tower k)

private lemma tower_pos (k : ℕ) : 0 < tower k := by
  induction k with
  | zero => simp [tower]
  | succ k _ => exact Real.exp_pos _

private lemma tower_one_le (k : ℕ) : 1 ≤ tower k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    simpa [tower] using Real.one_le_exp (le_trans zero_le_one ih)

private lemma tower_lt_succ (k : ℕ) : tower k < tower (k + 1) := by
  have h := Real.add_one_le_exp (tower k)
  linarith [show tower (k + 1) = Real.exp (tower k) from rfl]

private lemma tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ tower_lt_succ

private lemma nat_lt_tower (k : ℕ) : (k : ℝ) < tower k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    have h := Real.add_one_le_exp (tower k)
    push_cast
    linarith [show tower (k + 1) = Real.exp (tower k) from rfl]

private lemma four_le_tower_two : (4 : ℝ) ≤ tower 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 2 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr h1
  have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by nlinarith
  exact h4.trans h2

private lemma tower_two_sq_lt : (tower 2) ^ 2 < (100 ^ 4 + 1 : ℕ) := by
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2 : tower 2 < Real.exp 3 := Real.exp_lt_exp.mpr he1
  have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have h27 : tower 2 < 27 := by nlinarith
  have h0 : 0 < tower 2 := tower_pos 2
  have hsq : (tower 2) ^ 2 < 729 := by nlinarith
  have hcast : (729 : ℝ) < ((100 ^ 4 + 1 : ℕ) : ℝ) := by norm_num
  exact hsq.trans hcast

private lemma le_tower_of_log_iter_le_one :
    ∀ (k : ℕ) (x : ℝ), Real.log^[k] x ≤ 1 → x ≤ tower k := by
  intro k
  induction k with
  | zero => intro x hx; simpa [tower] using hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply] at hx
    have hlog : Real.log x ≤ tower k := ih (Real.log x) hx
    by_cases hx0 : x ≤ 0
    · exact hx0.trans (tower_pos (k + 1)).le
    · push Not at hx0
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log hx0] at this

private lemma exists_log_iter_le_one_of_le_tower :
    ∀ (k : ℕ) (x : ℝ), x ≤ tower k → ∃ m ≤ k, Real.log^[m] x ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ⟨0, le_rfl, by simpa [tower] using hx⟩
  | succ k ih =>
    intro x hx
    by_cases hx1 : x ≤ 1
    · exact ⟨0, Nat.zero_le _, by simpa using hx1⟩
    · push Not at hx1
      have hpos : 0 < x := zero_lt_one.trans hx1
      have hlog : Real.log x ≤ tower k := by
        have := Real.log_le_log hpos hx
        rwa [show tower (k + 1) = Real.exp (tower k) from rfl, Real.log_exp] at this
      obtain ⟨m, hmk, hm⟩ := ih (Real.log x) hlog
      refine ⟨m + 1, Nat.succ_le_succ hmk, ?_⟩
      rwa [Function.iterate_succ_apply]

private lemma exists_log_iter_le_one (x : ℝ) : ∃ m : ℕ, Real.log^[m] x ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  obtain ⟨m, -, hm⟩ := exists_log_iter_le_one_of_le_tower k x (hk.le.trans (nat_lt_tower k).le)
  exact ⟨m, hm⟩

private lemma iteratedLog_le_of_le_tower {k : ℕ} {x : ℝ} (hx : x ≤ tower k) :
    Real.iteratedLog x ≤ k := by
  obtain ⟨m, hmk, hm⟩ := exists_log_iter_le_one_of_le_tower k x hx
  exact (Nat.sInf_le hm).trans hmk

private lemma le_tower_iteratedLog (x : ℝ) : x ≤ tower (Real.iteratedLog x) := by
  have hmem : Real.log^[Real.iteratedLog x] x ≤ 1 := Nat.sInf_mem (exists_log_iter_le_one x)
  exact le_tower_of_log_iter_le_one (Real.iteratedLog x) x hmem

private lemma lt_iteratedLog_of_tower_lt {k : ℕ} {x : ℝ} (hx : tower k < x) :
    k < Real.iteratedLog x := by
  by_contra hle
  push Not at hle
  have h1 : x ≤ tower (Real.iteratedLog x) := le_tower_iteratedLog x
  have h2 : tower (Real.iteratedLog x) ≤ tower k := tower_strictMono.monotone hle
  linarith

private lemma iteratedLog_mono {x y : ℝ} (hxy : x ≤ y) :
    Real.iteratedLog x ≤ Real.iteratedLog y :=
  iteratedLog_le_of_le_tower (hxy.trans (le_tower_iteratedLog y))

private lemma iteratedLog_le_iteratedLog_log_add_one (x : ℝ) :
    Real.iteratedLog x ≤ Real.iteratedLog (Real.log x) + 1 := by
  by_cases hx1 : x ≤ 1
  · rw [Real.iteratedLog_eq_zero_of_le hx1]
    exact Nat.zero_le _
  · push Not at hx1
    have hpos : 0 < x := zero_lt_one.trans hx1
    have hlog : Real.log x ≤ tower (Real.iteratedLog (Real.log x)) :=
      le_tower_iteratedLog (Real.log x)
    have hx : x ≤ tower (Real.iteratedLog (Real.log x) + 1) := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log hpos] at this
    exact iteratedLog_le_of_le_tower hx

private noncomputable def invFourth (a : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (1 / (a : ℝ)))

private noncomputable def sFn (a : ℕ) : ℝ :=
  (a : ℝ) * invFourth a

private lemma invFourth_nonneg (a : ℕ) : 0 ≤ invFourth a :=
  Real.sqrt_nonneg _

private lemma invFourth_pos {a : ℕ} (ha : 1 ≤ a) : 0 < invFourth a := by
  unfold invFourth
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (one_div_pos.mpr ha'))

private lemma invFourth_pow_four {a : ℕ} (ha : 1 ≤ a) :
    (invFourth a) ^ 4 = 1 / (a : ℝ) := by
  unfold invFourth
  have ha' : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
  have h1 : Real.sqrt (Real.sqrt (1 / (a : ℝ))) ^ 2 = Real.sqrt (1 / (a : ℝ)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : Real.sqrt (1 / (a : ℝ)) ^ 2 = 1 / (a : ℝ) := Real.sq_sqrt ha'
  calc
    Real.sqrt (Real.sqrt (1 / (a : ℝ))) ^ 4
        = (Real.sqrt (Real.sqrt (1 / (a : ℝ))) ^ 2) ^ 2 := by ring
    _ = Real.sqrt (1 / (a : ℝ)) ^ 2 := by rw [h1]
    _ = 1 / (a : ℝ) := h2

private lemma invFourth_pow_four_val {B : ℕ} (hB : 1 ≤ B) :
    invFourth (B ^ 4) = 1 / (B : ℝ) := by
  have hpos : 0 ≤ invFourth (B ^ 4) := invFourth_nonneg _
  have hBpos : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
  have h4 : (invFourth (B ^ 4)) ^ 4 = (1 / (B : ℝ)) ^ 4 := by
    rw [invFourth_pow_four (Nat.one_le_pow 4 B hB)]
    push_cast
    ring
  exact (pow_left_inj₀ hpos hBpos (by norm_num : 4 ≠ 0)).mp h4

private lemma sFn_nonneg (a : ℕ) : 0 ≤ sFn a :=
  mul_nonneg (Nat.cast_nonneg a) (invFourth_nonneg a)

private lemma sFn_pow_four {a : ℕ} (ha : 1 ≤ a) : (sFn a) ^ 4 = (a : ℝ) ^ 3 := by
  unfold sFn
  rw [mul_pow, invFourth_pow_four ha]
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  field_simp

private lemma two_mul_le_sFn_of_sq_le {E : ℝ} {a : ℕ} (hE : 4 ≤ E) (ha : E ^ 2 ≤ (a : ℝ)) :
    2 * E ≤ sFn a := by
  have ha1 : 1 ≤ a := by
    have : (1 : ℝ) ≤ (a : ℝ) := by nlinarith
    exact_mod_cast this
  have hpow : (2 * E) ^ 4 ≤ (sFn a) ^ 4 := by
    rw [sFn_pow_four ha1]
    have hE2 : (16 : ℝ) ≤ E ^ 2 := by nlinarith
    have hE6 : (2 * E) ^ 4 ≤ (E ^ 2) ^ 3 := by
      have : (2 * E) ^ 4 = 16 * E ^ 4 := by ring
      have h2 : (E ^ 2) ^ 3 = E ^ 2 * E ^ 4 := by ring
      rw [this, h2]
      exact mul_le_mul_of_nonneg_right hE2 (by positivity)
    exact hE6.trans (pow_le_pow_left₀ (by positivity) ha 3)
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (sFn_nonneg a) hpow

private lemma sFn_div_sq_le_telescope {a : ℕ} (ha : 2 ≤ a) :
    sFn a / (a : ℝ) ^ 2 ≤ 4 * (invFourth (a - 1) - invFourth a) := by
  set u := invFourth (a - 1)
  set v := invFourth a
  have ha1 : 1 ≤ a := by omega
  have ham1 : 1 ≤ a - 1 := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha1
  have hamR : (0 : ℝ) < (a - 1 : ℕ) := by exact_mod_cast ham1
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha1]; norm_num
  have hu : 0 < u := invFourth_pos ham1
  have hv : 0 < v := invFourth_pos ha1
  have hu4 : u ^ 4 = 1 / ((a - 1 : ℕ) : ℝ) := invFourth_pow_four ham1
  have hv4 : v ^ 4 = 1 / (a : ℝ) := invFourth_pow_four ha1
  have hvle : v ≤ u := by
    apply le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hu.le
    rw [hv4, hu4]
    exact one_div_le_one_div_of_le hamR (by rw [hcast]; linarith)
  have hprod4 : (v * u ^ 3 * ((a - 1 : ℕ) : ℝ)) ^ 4 ≤ (1 : ℝ) ^ 4 := by
    have heq : (v * u ^ 3 * ((a - 1 : ℕ) : ℝ)) ^ 4 =
        v ^ 4 * (u ^ 4) ^ 3 * ((a - 1 : ℕ) : ℝ) ^ 4 := by ring
    rw [heq, hv4, hu4]
    have hsimp : 1 / (a : ℝ) * (1 / ((a - 1 : ℕ) : ℝ)) ^ 3 * ((a - 1 : ℕ) : ℝ) ^ 4 =
        ((a - 1 : ℕ) : ℝ) / (a : ℝ) := by
      field_simp
    rw [hsimp, one_pow, div_le_one haR, hcast]
    linarith
  have hprod : v * u ^ 3 * ((a - 1 : ℕ) : ℝ) ≤ 1 :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) zero_le_one hprod4
  have hdiff : u ^ 4 - v ^ 4 = 1 / ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) := by
    rw [hu4, hv4, hcast]
    have hne : (a : ℝ) - 1 ≠ 0 := by linarith [hcast]
    field_simp
    ring
  have hstep1 : v * u ^ 3 / (a : ℝ) ≤ u ^ 4 - v ^ 4 := by
    rw [hdiff, div_le_div_iff₀ haR (mul_pos haR hamR)]
    have : v * u ^ 3 * ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) =
        (v * u ^ 3 * ((a - 1 : ℕ) : ℝ)) * (a : ℝ) := by ring
    rw [this, one_mul]
    simpa using mul_le_mul_of_nonneg_right hprod haR.le
  have hfac : u ^ 4 - v ^ 4 ≤ (u - v) * (4 * u ^ 3) := by
    have hid : u ^ 4 - v ^ 4 = (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := by ring
    rw [hid]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hvle)
    have h1 : u ^ 2 * v ≤ u ^ 3 := by nlinarith
    have h2 : u * v ^ 2 ≤ u ^ 3 := by nlinarith
    have h3 : v ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hv.le hvle 3
    linarith
  have hstep2 : v / (a : ℝ) * u ^ 3 ≤ 4 * (u - v) * u ^ 3 := by
    have : v / (a : ℝ) * u ^ 3 = v * u ^ 3 / (a : ℝ) := by ring
    rw [this]
    linarith [hstep1.trans hfac]
  have hfinal : v / (a : ℝ) ≤ 4 * (u - v) :=
    le_of_mul_le_mul_right hstep2 (pow_pos hu 3)
  have hrew : sFn a / (a : ℝ) ^ 2 = v / (a : ℝ) := by
    unfold sFn
    field_simp
    rfl
  rw [hrew]
  exact hfinal

private lemma one_div_sq_le_telescope {a : ℕ} (ha : 2 ≤ a) :
    1 / (a : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) := by
  have ha1 : 1 ≤ a := by omega
  have ham1 : 1 ≤ a - 1 := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha1
  have hamR : (0 : ℝ) < (a - 1 : ℕ) := by exact_mod_cast ham1
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha1]; norm_num
  have hdiff : 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) = 1 / ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) := by
    field_simp
    rw [hcast]
    ring
  rw [hdiff]
  apply one_div_le_one_div_of_le (mul_pos haR hamR)
  rw [sq, hcast]
  nlinarith

private lemma sum_Ico_sub_le (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k) (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ico a b, (F (k - 1) - F k) ≤ F (a - 1) := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have htel : ∀ m : ℕ, ∑ k ∈ Finset.Ico a (a + m), (F (k - 1) - F k) =
        F (a - 1) - F (a + m - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show a + (m + 1) = (a + m) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : a ≤ a + m), ih]
        have hsub : a + m + 1 - 1 = a + m := by omega
        rw [hsub]
        ring
    rw [htel d]
    linarith [hF (a + d - 1)]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact hF (a - 1)

private lemma harmonic_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1pos : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast (show 0 < m + 1 by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
    rw [Real.log_div hmpos.ne' hm1pos.ne'] at hlog
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have h1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        rw [hcast]
        field_simp
        ring
      linarith
    linarith

private lemma card_filter_dvd_Ico_le (x d : ℕ) (hd : 0 < d) :
    (((Finset.Ico 1 x).filter (fun n => d ∣ n)).card : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  have hcard : ((Finset.Ico 1 x).filter (fun n => d ∣ n)).card ≤ x / d := by
    have hle : ((Finset.Ico 1 x).filter (fun n => d ∣ n)).card ≤
        (Finset.Ico 1 (x / d + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun n => n / d)
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn ⊢
        obtain ⟨⟨hn1, hnx⟩, hdvd⟩ := hn
        have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd
        have hlt : n / d < x / d + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hnx.le)
        exact ⟨hpos, hlt⟩
      · intro n1 hn1 n2 hn2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hn1 hn2
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hn1.2, ← Nat.mul_div_cancel' hn2.2, heq]
    simpa using hle
  calc
    (((Finset.Ico 1 x).filter (fun n => d ∣ n)).card : ℝ)
        ≤ ((x / d : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (x : ℝ) / (d : ℝ) := Nat.cast_div_le

private lemma coprime_mul_add_one (a q : ℕ) : Nat.Coprime a (q * a + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  have h1 : Nat.gcd a (q * a + 1) ∣ a := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd a (q * a + 1) ∣ q * a + 1 := Nat.gcd_dvd_right _ _
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h1 q)).mp h2

private def HasBadJump (A0 n : ℕ) : Prop :=
  ∃ a b : ℕ, A0 ≤ a ∧ a < b ∧ (b : ℝ) ≤ Real.exp (sFn a) ∧ b ≡ 1 [MOD a] ∧ a ∣ n ∧ b ∣ n

private lemma card_badJump_le (B x : ℕ) (hB : 100 ≤ B) :
    (((Finset.Ico 1 x).filter (fun n => HasBadJump (B ^ 4 + 1) n)).card : ℝ) ≤ (x : ℝ) / 20 := by
  set A0 := B ^ 4 + 1
  have hB1 : 1 ≤ B := by omega
  have hA0_2 : 2 ≤ A0 := by
    have h1 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hB1
    omega
  have hA0_1 : 1 ≤ A0 := by omega
  let badSet := (Finset.Ico 1 x).filter (fun n => HasBadJump A0 n)
  let M (a : ℕ) : ℕ := Nat.floor (Real.exp (sFn a))
  let pairSet (a q : ℕ) : Finset ℕ :=
    (Finset.Ico 1 x).filter (fun n => a ∣ n ∧ (q * a + 1) ∣ n)
  let rowSet (a : ℕ) : Finset ℕ :=
    (Finset.Icc 1 (M a)).biUnion (pairSet a)
  have hsub : badSet ⊆ (Finset.Ico A0 x).biUnion rowSet := by
    intro n hn
    obtain ⟨hnIco, hJump⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnx⟩ := Finset.mem_Ico.mp hnIco
    obtain ⟨a, b, haA0, hab, hble, hmod, hadvd, hbdvd⟩ := hJump
    have hax : a < x := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hadvd) hnx
    have ha2 : 2 ≤ a := hA0_2.trans haA0
    have hbmod : b % a = 1 := by
      have := hmod
      change b % a = 1 % a at this
      rwa [Nat.mod_eq_of_lt (by omega : 1 < a)] at this
    set q := b / a
    have hbq : b = q * a + 1 := by
      have hdm : a * q + 1 = b := by
        have := Nat.div_add_mod b a
        rw [hbmod] at this
        exact this
      rw [Nat.mul_comm] at hdm
      exact hdm.symm
    have hq1 : 1 ≤ q := Nat.div_pos hab.le (by omega)
    have hqM : q ≤ M a := by
      apply Nat.le_floor
      have hqb : (q : ℝ) ≤ (b : ℝ) := by
        have : q ≤ b := by rw [hbq]; nlinarith
        exact_mod_cast this
      exact hqb.trans hble
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ico.mpr ⟨haA0, hax⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqM⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn1, hnx⟩, hadvd, hbq ▸ hbdvd⟩
  have hrow_card (a : ℕ) (ha : A0 ≤ a) :
      ((rowSet a).card : ℝ) ≤ (x : ℝ) * ((1 + sFn a) / (a : ℝ) ^ 2) := by
    have ha2 : 2 ≤ a := hA0_2.trans ha
    have ha1 : 1 ≤ a := by omega
    have haR : (0 : ℝ) < a := by exact_mod_cast ha1
    have hM1 : 1 ≤ M a := by
      apply Nat.le_floor
      simpa using Real.one_le_exp (sFn_nonneg a)
    have hMle : ((M a : ℕ) : ℝ) ≤ Real.exp (sFn a) := Nat.floor_le (Real.exp_pos _).le
    have hlogM : Real.log ((M a : ℕ) : ℝ) ≤ sFn a := by
      have hMpos : (0 : ℝ) < M a := by exact_mod_cast hM1
      have := Real.log_le_log hMpos hMle
      rwa [Real.log_exp] at this
    have hpair (q : ℕ) (hq : q ∈ Finset.Icc 1 (M a)) :
        ((pairSet a q).card : ℝ) ≤ (x : ℝ) / (a : ℝ) ^ 2 * ((1 : ℝ) / (q : ℝ)) := by
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
      have hsubp : pairSet a q ⊆ (Finset.Ico 1 x).filter (fun n => (a * (q * a + 1)) ∣ n) := by
        intro n hn
        obtain ⟨hnI, hd1, hd2⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hnI, (coprime_mul_add_one a q).mul_dvd_of_dvd_of_dvd hd1 hd2⟩
      have hc1 : ((pairSet a q).card : ℝ) ≤ (x : ℝ) / ((a * (q * a + 1) : ℕ) : ℝ) := by
        have hle := Finset.card_le_card hsubp
        exact (Nat.cast_le.mpr hle).trans (card_filter_dvd_Ico_le x (a * (q * a + 1)) (by positivity))
      have hden : (a : ℝ) ^ 2 * (q : ℝ) ≤ ((a * (q * a + 1) : ℕ) : ℝ) := by
        push_cast
        nlinarith
      have hinv : (x : ℝ) / ((a * (q * a + 1) : ℕ) : ℝ) ≤ (x : ℝ) / ((a : ℝ) ^ 2 * (q : ℝ)) := by
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg x) (by positivity) hden
      have hrew : (x : ℝ) / ((a : ℝ) ^ 2 * (q : ℝ)) =
          (x : ℝ) / (a : ℝ) ^ 2 * ((1 : ℝ) / (q : ℝ)) := by ring
      exact hc1.trans (hinv.trans_eq hrew)
    have hbi := Finset.card_biUnion_le (s := Finset.Icc 1 (M a)) (t := pairSet a)
    calc
      ((rowSet a).card : ℝ)
          ≤ ((∑ q ∈ Finset.Icc 1 (M a), (pairSet a q).card : ℕ) : ℝ) := by exact_mod_cast hbi
      _ = ∑ q ∈ Finset.Icc 1 (M a), ((pairSet a q).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ q ∈ Finset.Icc 1 (M a), ((x : ℝ) / (a : ℝ) ^ 2 * ((1 : ℝ) / (q : ℝ))) :=
          Finset.sum_le_sum hpair
      _ = (x : ℝ) / (a : ℝ) ^ 2 * ∑ q ∈ Finset.Icc 1 (M a), ((1 : ℝ) / (q : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (x : ℝ) / (a : ℝ) ^ 2 * (1 + Real.log ((M a : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (M a) hM1) (by positivity)
      _ ≤ (x : ℝ) / (a : ℝ) ^ 2 * (1 + sFn a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (x : ℝ) * ((1 + sFn a) / (a : ℝ) ^ 2) := by ring
  have hsum_bound : ∑ a ∈ Finset.Ico A0 x, (1 + sFn a) / (a : ℝ) ^ 2 ≤ 1 / 20 := by
    have hsplit : ∑ a ∈ Finset.Ico A0 x, (1 + sFn a) / (a : ℝ) ^ 2 =
        (∑ a ∈ Finset.Ico A0 x, 1 / (a : ℝ) ^ 2) +
        (∑ a ∈ Finset.Ico A0 x, sFn a / (a : ℝ) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsplit]
    have hA0_mem : ∀ a ∈ Finset.Ico A0 x, 2 ≤ a := fun a ha =>
      hA0_2.trans (Finset.mem_Ico.mp ha).1
    have h1 : ∑ a ∈ Finset.Ico A0 x, 1 / (a : ℝ) ^ 2 ≤ 1 / ((A0 - 1 : ℕ) : ℝ) := by
      calc
        ∑ a ∈ Finset.Ico A0 x, 1 / (a : ℝ) ^ 2
            ≤ ∑ a ∈ Finset.Ico A0 x, (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) :=
              Finset.sum_le_sum fun a ha => one_div_sq_le_telescope (hA0_mem a ha)
        _ ≤ 1 / ((A0 - 1 : ℕ) : ℝ) :=
              sum_Ico_sub_le (fun k => 1 / (k : ℝ)) (fun k => by positivity) A0 x hA0_1
    have h2 : ∑ a ∈ Finset.Ico A0 x, sFn a / (a : ℝ) ^ 2 ≤ 4 * invFourth (A0 - 1) := by
      calc
        ∑ a ∈ Finset.Ico A0 x, sFn a / (a : ℝ) ^ 2
            ≤ ∑ a ∈ Finset.Ico A0 x, (4 * (invFourth (a - 1) - invFourth a)) :=
              Finset.sum_le_sum fun a ha => sFn_div_sq_le_telescope (hA0_mem a ha)
        _ = 4 * ∑ a ∈ Finset.Ico A0 x, (invFourth (a - 1) - invFourth a) := by
              rw [← Finset.mul_sum]
        _ ≤ 4 * invFourth (A0 - 1) :=
              mul_le_mul_of_nonneg_left
                (sum_Ico_sub_le invFourth invFourth_nonneg A0 x hA0_1)
                (by norm_num)
    have hsub1 : A0 - 1 = B ^ 4 := Nat.add_sub_cancel (B ^ 4) 1
    rw [hsub1] at h1 h2
    rw [invFourth_pow_four_val hB1] at h2
    have hBR : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hBinv : (1 : ℝ) / (B : ℝ) ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) hBR
    have hB4inv : (1 : ℝ) / ((B ^ 4 : ℕ) : ℝ) ≤ 1 / 100 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : 100 ≤ B ^ 4 := by
        have h1 : B ≤ B ^ 4 := Nat.le_self_pow (by norm_num : 4 ≠ 0) B
        omega
      exact_mod_cast this
    linarith
  have hbi_all := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    (badSet.card : ℝ)
        ≤ ((∑ a ∈ Finset.Ico A0 x, (rowSet a).card : ℕ) : ℝ) := by exact_mod_cast hbi_all
    _ = ∑ a ∈ Finset.Ico A0 x, ((rowSet a).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ a ∈ Finset.Ico A0 x, ((x : ℝ) * ((1 + sFn a) / (a : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun a ha => hrow_card a (Finset.mem_Ico.mp ha).1
    _ = (x : ℝ) * ∑ a ∈ Finset.Ico A0 x, (1 + sFn a) / (a : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (x : ℝ) * (1 / 20) := mul_le_mul_of_nonneg_left hsum_bound (Nat.cast_nonneg x)
    _ = (x : ℝ) / 20 := by ring

private lemma chain_get_ge_index {s : List ℕ}
    (hch : s.IsChain (fun a b => a < b ∧ b ≡ 1 [MOD a])) :
    ∀ i (hi : i < s.length), i ≤ s[i] := by
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih =>
    intro hi
    have hlt := (List.isChain_iff_getElem.mp hch i hi).1
    have hprev := ih (by omega)
    omega

private lemma chain_len_le_of_no_badJump {A0 x n : ℕ} (hA0 : (tower 2) ^ 2 < (A0 : ℝ))
    (hn1 : 1 ≤ n) (hnx : n < x)
    (hgood : ¬ HasBadJump A0 n) (hK : 2 ≤ Real.iteratedLog (x : ℝ))
    {s : List ℕ} (hs : ValidChain n (fun _ => True) s) :
    s.length ≤ A0 + Real.iteratedLog (x : ℝ) := by
  by_contra hbig
  push Not at hbig
  have hgrowth : ∀ j : ℕ, (hj : A0 + j < s.length) →
      (tower (j + 2)) ^ 2 ≤ (s[A0 + j] : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hidx : A0 ≤ s[A0] := chain_get_ge_index hs.1 A0 (by simpa using hj)
      exact hA0.le.trans (by exact_mod_cast hidx)
    | succ j ih =>
      intro hj
      have hj0 : A0 + j < s.length := by omega
      have hprev : (tower (j + 2)) ^ 2 ≤ (s[A0 + j] : ℝ) := ih hj0
      have hA0_le : A0 ≤ s[A0 + j] := by
        have := chain_get_ge_index hs.1 (A0 + j) hj0
        omega
      have hstep := List.isChain_iff_getElem.mp hs.1 (A0 + j) hj
      have hd1 : s[A0 + j] ∣ n := (hs.2 _ (List.getElem_mem hj0)).1
      have hd2 : s[A0 + j + 1] ∣ n := (hs.2 _ (List.getElem_mem hj)).1
      have hjump : Real.exp (sFn (s[A0 + j])) < (s[A0 + j + 1] : ℝ) := by
        by_contra hle
        push Not at hle
        exact hgood ⟨s[A0 + j], s[A0 + j + 1], hA0_le, hstep.1, hle, hstep.2, hd1, hd2⟩
      have hE4 : 4 ≤ tower (j + 2) :=
        four_le_tower_two.trans (tower_strictMono.monotone (by omega))
      have hsFn_ge : 2 * tower (j + 2) ≤ sFn (s[A0 + j]) :=
        two_mul_le_sFn_of_sq_le hE4 hprev
      have hexp : (tower (j + 3)) ^ 2 ≤ Real.exp (sFn (s[A0 + j])) := by
        have hsq : (tower (j + 3)) ^ 2 = Real.exp (2 * tower (j + 2)) := by
          rw [show tower (j + 3) = Real.exp (tower (j + 2)) from rfl, sq, ← Real.exp_add]
          ring_nf
        rw [hsq]
        exact Real.exp_le_exp.mpr hsFn_ge
      exact hexp.trans hjump.le
  set K := Real.iteratedLog (x : ℝ)
  have hjK : A0 + (K - 2) < s.length := by omega
  have hge := hgrowth (K - 2) hjK
  have hKeq : K - 2 + 2 = K := by omega
  rw [hKeq] at hge
  have hdvd : s[A0 + (K - 2)] ∣ n := (hs.2 _ (List.getElem_mem hjK)).1
  have hle_n : s[A0 + (K - 2)] ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hlt_x : (s[A0 + (K - 2)] : ℝ) < (x : ℝ) := by exact_mod_cast (lt_of_le_of_lt hle_n hnx)
  have hx_le : (x : ℝ) ≤ tower K := le_tower_iteratedLog (x : ℝ)
  have ht1 : 1 ≤ tower K := tower_one_le K
  have hsq_ge : tower K ≤ (tower K) ^ 2 := by nlinarith
  linarith

private lemma H_le_of_no_badJump {A0 x n : ℕ} (hA0 : (tower 2) ^ 2 < (A0 : ℝ))
    (hn1 : 1 ≤ n) (hnx : n < x)
    (hgood : ¬ HasBadJump A0 n) (hK : 2 ≤ Real.iteratedLog (x : ℝ)) :
    H n ≤ A0 + Real.iteratedLog (x : ℝ) := by
  have hzero : ∃ s : List ℕ, s.length = 0 ∧ ValidChain n (fun _ => True) s :=
    ⟨[], rfl, by simp [ValidChain]⟩
  have hspec : ∃ s : List ℕ, s.length = H n ∧ ValidChain n (fun _ => True) s :=
    Nat.findGreatest_spec (P := fun k => ∃ s : List ℕ, s.length = k ∧ ValidChain n (fun _ => True) s)
      (Nat.zero_le n) hzero
  obtain ⟨s, hslen, hvalid⟩ := hspec
  rw [← hslen]
  exact chain_len_le_of_no_badJump hA0 hn1 hnx hgood hK hvalid

private lemma log_le_div_twenty {x : ℕ} (hx : 1600 ≤ x) :
    Real.log (x : ℝ) ≤ (x : ℝ) / 20 := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hx0.le
  have hsqrt_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx0
  have hlog : Real.log (x : ℝ) = 2 * Real.log (Real.sqrt (x : ℝ)) := by
    have := Real.log_sqrt hx0.le
    linarith
  have h1 : Real.log (Real.sqrt (x : ℝ)) ≤ Real.sqrt (x : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  have h40 : (40 : ℝ) ≤ Real.sqrt (x : ℝ) := by
    have : (40 : ℝ) ^ 2 ≤ (x : ℝ) := by
      have : (1600 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)] at this
  have h2 : 2 * Real.sqrt (x : ℝ) ≤ (x : ℝ) / 20 := by
    nlinarith [hsq, h40]
  linarith

private lemma H_zero : H 0 = 0 := by
  simp [H]

private theorem main_proof : OMA.R_Erdos696_erdos_696_R2.H1 := by
  set A0 := 100 ^ 4 + 1
  obtain ⟨X0, hX0⟩ := exists_nat_gt (tower (A0 + 2))
  refine Filter.eventually_atTop.mpr ⟨max 1600 X0, fun x hx => ?_⟩
  have hx1600 : 1600 ≤ x := (le_max_left 1600 X0).trans hx
  have hxX0 : X0 ≤ x := (le_max_right 1600 X0).trans hx
  have hx_pos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hK_gt : A0 + 2 < Real.iteratedLog (x : ℝ) :=
    lt_iteratedLog_of_tower_lt (hX0.trans_le (by exact_mod_cast hxX0))
  have hK2 : 2 ≤ Real.iteratedLog (x : ℝ) := by omega
  let S : Set ℕ := {n : ℕ | 2 * Real.iteratedLog (n : ℝ) < H n}
  let badFin : Finset ℕ := (Finset.Ico 1 x).filter (fun n => HasBadJump A0 n)
  let smallFin : Finset ℕ := Finset.Ico 1 (x / 20 + 1)
  have hsub : (S ∩ Set.univ) ∩ Set.Iio x ⊆ ((smallFin ∪ badFin : Finset ℕ) : Set ℕ) := by
    intro n hn
    obtain ⟨⟨hnS, -⟩, hnx⟩ := hn
    change 2 * Real.iteratedLog (n : ℝ) < H n at hnS
    change n < x at hnx
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, H_zero] at hnS
      omega
    rw [Finset.coe_union, Set.mem_union]
    by_cases hsm : n ∈ smallFin
    · exact Or.inl hsm
    · right
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn1, hnx⟩, ?_⟩)
      by_contra hgood
      have hHle : H n ≤ A0 + Real.iteratedLog (x : ℝ) :=
        H_le_of_no_badJump tower_two_sq_lt hn1 hnx hgood hK2
      have hge_div : x / 20 + 1 ≤ n := by
        simp only [smallFin, Finset.mem_Ico] at hsm
        omega
      have hx20 : (x : ℝ) / 20 ≤ (n : ℝ) := by
        have hnat : x ≤ 20 * n := by omega
        have hreal : (x : ℝ) ≤ 20 * (n : ℝ) := by exact_mod_cast hnat
        linarith
      have hlog_le : Real.log (x : ℝ) ≤ (n : ℝ) :=
        (log_le_div_twenty hx1600).trans hx20
      have hiter : Real.iteratedLog (x : ℝ) ≤ Real.iteratedLog (n : ℝ) + 1 :=
        (iteratedLog_le_iteratedLog_log_add_one (x : ℝ)).trans
          (Nat.add_le_add_right (iteratedLog_mono hlog_le) 1)
      omega
  have hncard_le : (((S ∩ Set.univ) ∩ Set.Iio x).ncard : ℝ) ≤
      (smallFin.card : ℝ) + (badFin.card : ℝ) := by
    have h1 : ((S ∩ Set.univ) ∩ Set.Iio x).ncard ≤ (smallFin ∪ badFin).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (smallFin ∪ badFin).finite_toSet
    have h2 : (smallFin ∪ badFin).card ≤ smallFin.card + badFin.card :=
      Finset.card_union_le smallFin badFin
    exact_mod_cast h1.trans h2
  have hsmall_card : (smallFin.card : ℝ) ≤ (x : ℝ) / 20 := by
    have hc : smallFin.card = x / 20 := by simp [smallFin]
    rw [hc]
    exact Nat.cast_div_le
  have hbad_card : (badFin.card : ℝ) ≤ (x : ℝ) / 20 := card_badJump_le 100 x le_rfl
  have hden : ((Set.univ ∩ Set.Iio x).ncard : ℝ) = (x : ℝ) := by
    have : (Set.univ ∩ Set.Iio x : Set ℕ) = ((Finset.range x : Finset ℕ) : Set ℕ) := by
      ext n
      simp
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  change (((S ∩ Set.univ) ∩ Set.Iio x).ncard : ℝ) / ((Set.univ ∩ Set.Iio x).ncard : ℝ) ≤ 1 / 8
  rw [hden, div_le_iff₀ hx_pos]
  linarith

end OMA.Erdos696R2H1

theorem OMA.solution : OMA.R_Erdos696_erdos_696_R2.H1 := OMA.Erdos696R2H1.main_proof
