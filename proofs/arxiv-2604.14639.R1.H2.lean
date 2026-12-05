import OMAReductions.R_arxiv_2604_14639_R1

/-
Ported from: Zhihong Li, Eventual Log-Concavity of Generalized Glasby-Paseman Sequences:
A Lean-Verified Proof of Byun-Poznanovic Conjecture 1.1(b), version 1.0.0,
Zenodo record 24098463, https://doi.org/10.5281/zenodo.24098463
Author of the Lean source: Zhihong Li (Hainan University).
The original Lean source is licensed under the Apache License, Version 2.0, and is used
here under that licence (http://www.apache.org/licenses/LICENSE-2.0).
Changes: the 26 modules of lean/OpenMath were concatenated in import order, each wrapped in
its own section; import lines, comments and #print commands were removed; references to
Finset.antidiagonal, Finset.mem_antidiagonal, Finset.prod_le_prod with subscript zero and ite_eq_right were
replaced by their names in the pinned Mathlib; the final theorem OMA.solution below
restates byun_poznanovic_conjecture_b for the step H2.
-/

section

namespace OpenMath.Glasby

def term (m l : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  ((m.choose i : ℝ) * a ^ i) ^ l

def numerator (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), term m l a i

def DN (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  numerator r l a r

noncomputable def ratio (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  numerator m l a r / DN l a r

def LogConcaveThrough (f : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < m → f (r - 1) * f (r + 1) ≤ f r ^ 2

def ConjectureB : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ a : ℝ, 0 < a →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m → LogConcaveThrough (ratio m l a) m

def UnimodalThrough (f : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ m ∧
    (∀ r : ℕ, r < j → f r ≤ f (r + 1)) ∧
    (∀ r : ℕ, j ≤ r → r < m → f (r + 1) ≤ f r)

def ConjectureA : Prop :=
  ∀ m l : ℕ, 1 ≤ m → 1 ≤ l → ∀ a : ℝ, 0 < a →
    UnimodalThrough (ratio m l a) m

theorem term_nonneg (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) (i : ℕ) :
    0 ≤ term m l a i := by
  unfold term
  positivity

theorem term_zero (m l : ℕ) (a : ℝ) : term m l a 0 = 1 := by
  simp [term]

theorem numerator_ge_one (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    1 ≤ numerator m l a r := by
  have h := Finset.single_le_sum (fun i _ => term_nonneg m l a ha i)
    (by simp : 0 ∈ Finset.range (r + 1))
  simpa only [numerator, term_zero] using h

theorem DP (l : ℕ) (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    0 < DN l a r :=
  lt_of_lt_of_le (by norm_num) (numerator_ge_one r l a ha r)

theorem ratio_zero (m l : ℕ) (a : ℝ) : ratio m l a 0 = 1 := by
  simp [ratio, DN, numerator, term]

theorem ratio_terminal (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) : ratio m l a m = 1 := by
  exact div_self (DP l a ha m).ne'

end OpenMath.Glasby

end

section

namespace OpenMath.Glasby

open Filter Asymptotics
open scoped Topology

noncomputable def LC (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  (a ^ r / (r.factorial : ℝ)) ^ l

theorem choose_div_power_limit (i r : ℕ) (hir : i ≤ r) :
    Tendsto (fun m : ℕ => (m.choose i : ℝ) / (m : ℝ) ^ r) atTop
      (𝓝 (if i = r then 1 / (i.factorial : ℝ) else 0)) := by
  have heq := (isEquivalent_choose i).div
    (IsEquivalent.refl (u := fun m : ℕ => (m : ℝ) ^ r) (l := atTop))
  apply heq.symm.tendsto_nhds
  by_cases hie : i = r
  · subst i
    simp only [ite_true]
    apply tendsto_congr' (show
      (fun m : ℕ => ((m : ℝ) ^ r / (r.factorial : ℝ)) / (m : ℝ) ^ r)
        =ᶠ[atTop] fun _ => 1 / (r.factorial : ℝ) from ?_) |>.mpr tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp
  · simp only [ite_eq_right_iff.mpr (fun h => False.elim (hie h))]
    have hir' : i < r := lt_of_le_of_ne hir hie
    have hpow := (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) hir').comp
      tendsto_natCast_atTop_atTop
    have hmul := hpow.div_const (i.factorial : ℝ)
    change Tendsto (fun m : ℕ => ((m : ℝ) ^ i / (i.factorial : ℝ)) /
      (m : ℝ) ^ r) atTop (𝓝 0)
    have hfun : (fun m : ℕ => ((m : ℝ) ^ i / (i.factorial : ℝ)) /
        (m : ℝ) ^ r) =
        fun m : ℕ => ((m : ℝ) ^ i / (m : ℝ) ^ r) / (i.factorial : ℝ) := by
      funext m
      ring
    rw [hfun]
    simpa only [zero_div, Function.comp_apply] using hmul

theorem term_normalized_limit (l : ℕ) (hl : 1 ≤ l) (a : ℝ)
    (i r : ℕ) (hir : i ≤ r) :
    Tendsto (fun m : ℕ => term m l a i / (m : ℝ) ^ (r * l)) atTop
      (𝓝 (if i = r then LC l a r else 0)) := by
  have h := ((choose_div_power_limit i r hir).mul_const (a ^ i)).pow l
  have hfun : (fun m : ℕ => term m l a i / (m : ℝ) ^ (r * l)) =
      fun m : ℕ => ((m.choose i : ℝ) / (m : ℝ) ^ r * a ^ i) ^ l := by
    funext m
    simp only [term, pow_mul, mul_pow, div_pow]
    ring
  rw [hfun]
  by_cases hie : i = r
  · subst i
    simpa [LC, div_eq_mul_inv, mul_comm] using h
  · have hl0 : l ≠ 0 := by omega
    simpa [hie, zero_pow hl0] using h

theorem numerator_normalized_limit (l : ℕ) (hl : 1 ≤ l) (a : ℝ) (r : ℕ) :
    Tendsto (fun m : ℕ => numerator m l a r / (m : ℝ) ^ (r * l)) atTop
      (𝓝 (LC l a r)) := by
  have h := tendsto_finsetSum (Finset.range (r + 1))
    (fun i hi => term_normalized_limit l hl a i r (by
      have := Finset.mem_range.mp hi
      omega))
  simpa [numerator, Finset.sum_div] using h

theorem leadingCoefficient_pos (l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) :
    0 < LC l a r := by
  unfold LC
  positivity

theorem leadingCoefficient_succ_mul (l : ℕ) (a : ℝ) (r : ℕ) :
    LC l a (r + 1) * ((r : ℝ) + 1) ^ l =
      LC l a r * a ^ l := by
  simp only [LC, ← mul_pow]
  congr 1
  have hf : (r.factorial : ℝ) ≠ 0 := by positivity
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

theorem leadingCoefficient_balance (l : ℕ) (a : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ((r : ℝ) + 1) ^ l *
      (LC l a (r - 1) * LC l a (r + 1)) =
      (r : ℝ) ^ l * LC l a r ^ 2 := by
  have hprev := leadingCoefficient_succ_mul l a (r - 1)
  have hnext := leadingCoefficient_succ_mul l a r
  have hr' : ((r - 1 : ℕ) : ℝ) + 1 = r := by
    exact_mod_cast (Nat.sub_add_cancel hr)
  rw [Nat.sub_add_cancel hr, hr'] at hprev
  calc
    _ = LC l a (r - 1) *
        (LC l a (r + 1) * ((r : ℝ) + 1) ^ l) := by ring
    _ = LC l a (r - 1) * (LC l a r * a ^ l) :=
      congrArg (fun x => LC l a (r - 1) * x) hnext
    _ = (LC l a (r - 1) * a ^ l) * LC l a r := by ring
    _ = (LC l a r * (r : ℝ) ^ l) * LC l a r := by
      rw [← hprev]
    _ = _ := by ring

theorem fixed_index_determinant_limit (l : ℕ) (hl : 1 ≤ l) (a : ℝ) (r : ℕ) :
    Tendsto (fun m : ℕ =>
      (numerator m l a r / (m : ℝ) ^ (r * l)) ^ 2 *
        (DN l a (r - 1) * DN l a (r + 1)) -
      ((numerator m l a (r - 1) / (m : ℝ) ^ ((r - 1) * l)) *
        (numerator m l a (r + 1) / (m : ℝ) ^ ((r + 1) * l))) *
        DN l a r ^ 2) atTop
      (𝓝 (LC l a r ^ 2 *
        (DN l a (r - 1) * DN l a (r + 1)) -
        (LC l a (r - 1) * LC l a (r + 1)) *
          DN l a r ^ 2)) := by
  exact (((numerator_normalized_limit l hl a r).pow 2).mul_const _).sub
    (((numerator_normalized_limit l hl a (r - 1)).mul
      (numerator_normalized_limit l hl a (r + 1))).mul_const _)

end OpenMath.Glasby

end

section

namespace OpenMath.Glasby

theorem term_pos_of_le (m l : ℕ) (a : ℝ) (ha : 0 < a) {i : ℕ} (hi : i ≤ m) :
    0 < term m l a i := by
  have hc : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  unfold term
  positivity

theorem choose_cross_le (m i r : ℕ) (hir : i ≤ r) (hr : r < m) :
    (m.choose i : ℝ) * m.choose (r + 1) ≤
      (m.choose (i + 1) : ℝ) * m.choose r := by
  have him : i ≤ m := hir.trans hr.le
  have hrm : r ≤ m := hr.le
  have hci : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos him
  have hcr : 0 < (m.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrm
  have hi1 : 0 < (i : ℝ) + 1 := by positivity
  have hr1 : 0 < (r : ℝ) + 1 := by positivity
  have hi : (m.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
      (m.choose i : ℝ) * ((m : ℝ) - i) := by
    have h := Nat.choose_succ_right_eq m i
    exact_mod_cast h
  have hh : (m.choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
      (m.choose r : ℝ) * ((m : ℝ) - r) := by
    have h := Nat.choose_succ_right_eq m r
    exact_mod_cast h
  have hqi : (m.choose (i + 1) : ℝ) / m.choose i =
      ((m : ℝ) - i) / ((i : ℝ) + 1) :=
    (div_eq_div_iff hci.ne' hi1.ne').2 (by nlinarith only [hi])
  have hqr : (m.choose (r + 1) : ℝ) / m.choose r =
      ((m : ℝ) - r) / ((r : ℝ) + 1) :=
    (div_eq_div_iff hcr.ne' hr1.ne').2 (by nlinarith only [hh])
  have hquot : (m.choose (r + 1) : ℝ) / m.choose r ≤
      (m.choose (i + 1) : ℝ) / m.choose i := by
    rw [hqi, hqr, div_le_div_iff₀ hr1 hi1]
    have hir' : (i : ℝ) ≤ r := by exact_mod_cast hir
    have hnonneg := mul_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity)
      (sub_nonneg.mpr hir')
    nlinarith
  have h := (div_le_div_iff₀ hcr hci).mp hquot
  nlinarith

theorem term_cross_le (m l : ℕ) (a : ℝ) (ha : 0 ≤ a)
    {i r : ℕ} (hir : i ≤ r) (hr : r < m) :
    term m l a i * term m l a (r + 1) ≤
      term m l a (i + 1) * term m l a r := by
  have hc := choose_cross_le m i r hir hr
  have hbase : ((m.choose i : ℝ) * a ^ i) *
      ((m.choose (r + 1) : ℝ) * a ^ (r + 1)) ≤
      ((m.choose (i + 1) : ℝ) * a ^ (i + 1)) *
      ((m.choose r : ℝ) * a ^ r) := by
    have h := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ a ^ i * a ^ r * a by positivity)
    simp only [pow_succ]
    nlinarith
  unfold term
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase l

theorem numerator_succ (m l : ℕ) (a : ℝ) (r : ℕ) :
    numerator m l a (r + 1) = numerator m l a r + term m l a (r + 1) := by
  unfold numerator
  exact Finset.sum_range_succ _ _

theorem numerator_strict_logConcave (m l : ℕ) (a : ℝ) (ha : 0 < a)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    numerator m l a (r - 1) * numerator m l a (r + 1) <
      numerator m l a r ^ 2 := by
  have hprev : numerator m l a (r - 1) =
      ∑ i ∈ Finset.range r, term m l a i := by
    unfold numerator
    rw [Nat.sub_add_cancel hr1]
  have hshift : (∑ i ∈ Finset.range r, term m l a (i + 1)) + 1 =
      numerator m l a r := by
    simpa only [numerator, term_zero] using
      (Finset.sum_range_succ' (fun i => term m l a i) r).symm
  have hsum : numerator m l a (r - 1) * term m l a (r + 1) ≤
      (∑ i ∈ Finset.range r, term m l a (i + 1)) * term m l a r := by
    rw [hprev, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    exact term_cross_le m l a ha.le (Finset.mem_range.mp hi).le hrm
  have hpos : 0 < term m l a r := term_pos_of_le m l a ha hrm.le
  have hstrong : numerator m l a (r - 1) * term m l a (r + 1) <
      numerator m l a r * term m l a r := by
    nlinarith
  have hrec : numerator m l a r = numerator m l a (r - 1) + term m l a r := by
    have h := numerator_succ m l a (r - 1)
    simpa only [Nat.sub_add_cancel hr1] using h
  rw [hrec] at hstrong
  rw [numerator_succ, hrec]
  nlinarith

theorem numerator_logConcaveThrough (m l : ℕ) (a : ℝ) (ha : 0 < a) :
    LogConcaveThrough (numerator m l a) m := by
  intro r hr1 hrm
  exact (numerator_strict_logConcave m l a ha hr1 hrm).le

theorem denominator_one (a : ℝ) (r : ℕ) :
    DN 1 a r = (1 + a) ^ r := by
  simpa [DN, numerator, term, add_comm, mul_comm] using
    (add_pow a 1 r).symm

theorem ratio_one_strict_logConcave (m : ℕ) (a : ℝ) (ha : 0 < a)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    ratio m 1 a (r - 1) * ratio m 1 a (r + 1) < ratio m 1 a r ^ 2 := by
  have hb : 0 < 1 + a := by linarith
  have hpow : (1 + a) ^ (r - 1) * (1 + a) ^ (r + 1) =
      ((1 + a) ^ r) ^ 2 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have hnum := numerator_strict_logConcave m 1 a ha hr1 hrm
  unfold ratio
  simp only [denominator_one]
  calc
    numerator m 1 a (r - 1) / (1 + a) ^ (r - 1) *
          (numerator m 1 a (r + 1) / (1 + a) ^ (r + 1)) =
        (numerator m 1 a (r - 1) * numerator m 1 a (r + 1)) /
          ((1 + a) ^ r) ^ 2 := by rw [div_mul_div_comm, hpow]
    _ < numerator m 1 a r ^ 2 / ((1 + a) ^ r) ^ 2 := by
      exact (div_lt_div_iff_of_pos_right (by positivity)).2 hnum
    _ = (numerator m 1 a r / (1 + a) ^ r) ^ 2 := by rw [div_pow]

theorem ratio_one_logConcaveThrough (m : ℕ) (a : ℝ) (ha : 0 < a) :
    LogConcaveThrough (ratio m 1 a) m := by
  intro r hr1 hrm
  exact (ratio_one_strict_logConcave m a ha hr1 hrm).le

end OpenMath.Glasby

end

section

open scoped BigOperators Polynomial

namespace OpenMath.Glasby

private theorem pair_power_strict (A B C : ℝ) (l : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hl : 1 ≤ l) (h : 2 * B < A + C) :
    2 * B ^ l < A ^ l + C ^ l := by
  have hp : (2 * B) ^ l < (A + C) ^ l :=
    pow_lt_pow_left₀ h (by positivity) (by omega)
  have hu := add_pow_le hA hC l
  have ht : (2 : ℝ) ^ l = 2 ^ (l - 1) * 2 := by
    calc
      (2 : ℝ) ^ l = 2 ^ ((l - 1) + 1) := by congr 1; omega
      _ = _ := by rw [pow_succ]
  rw [mul_pow, ht] at hp
  have hh : (2 : ℝ) ^ (l - 1) * (2 * B ^ l) <
      2 ^ (l - 1) * (A ^ l + C ^ l) := by
    nlinarith [hp.trans_le hu]
  exact (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ (l - 1))).mp hh

private theorem pair_balance (r i j b A C : ℝ)
    (hr : 0 < r) (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i + j ≤ r)
    (hb : 0 < b)
    (hA : r * (r + 1 - i) * A = (r + 1) ^ 2 * (r - j) * b)
    (hC : r * (r + 1 - j) * C = (r + 1) ^ 2 * (r - i) * b) :
    2 * (r * b) < A + C := by
  let E := r * (r + 1 - i) * (r + 1 - j)
  let N := (r + 1) ^ 2 * ((r - j) * (r + 1 - j) +
      (r - i) * (r + 1 - i)) - 2 * r ^ 2 * (r + 1 - i) * (r + 1 - j)
  have hri : 0 < r + 1 - i := by linarith
  have hrj : 0 < r + 1 - j := by linarith
  have he : 0 < E := by dsimp [E]; positivity
  have hnid : 2 * N = r * (r + 2) +
      2 * (r ^ 2 + 3 * r + 1) * (r - i - j) +
      (2 * r + 1) * (r - i - j) ^ 2 +
      (2 * r ^ 2 + 2 * r + 1) * (i - j) ^ 2 := by dsimp [N]; ring
  have hh : 0 ≤ r - i - j := by linarith
  have hn : 0 < N := by
    have hz : 0 < 2 * N := by rw [hnid]; positivity
    linarith
  have ha := congrArg (fun z : ℝ => z * (r + 1 - j)) hA
  have hc := congrArg (fun z : ℝ => z * (r + 1 - i)) hC
  have hid : E * (A + C - 2 * (r * b)) = b * N := by
    dsimp [E, N]
    nlinarith [ha, hc]
  have hz : 0 < E * (A + C - 2 * (r * b)) := by rw [hid]; positivity
  have hlast := (mul_pos_iff_of_pos_left he).mp hz
  linarith

private theorem choose_up (r i : ℕ) (hi : i ≤ r + 1) :
    (r.choose i : ℝ) * ((r : ℝ) + 1) =
      ((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i) := by
  have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.choose_mul_succ_eq r i)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi] using h

private theorem choose_down (r j : ℕ) (hr : 1 ≤ r) (hj : j ≤ r) :
    ((r - 1).choose j : ℝ) * (r : ℝ) =
      (r.choose j : ℝ) * ((r : ℝ) - j) := by
  have hnat : (r - 1).choose j * r = r.choose j * (r - j) := by
    simpa only [Nat.sub_add_cancel hr] using Nat.choose_mul_succ_eq (r - 1) j
  have h := congrArg (fun z : ℕ => (z : ℝ)) hnat
  simpa only [Nat.cast_mul, Nat.cast_sub hj] using h

private theorem binomial_pair_strict (r l i j : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hij : i + j ≤ r) :
    2 * ((r : ℝ) * (r.choose i : ℝ) * (r.choose j : ℝ)) ^ l <
      (((r : ℝ) + 1) * ((r + 1).choose i : ℝ) * ((r - 1).choose j : ℝ)) ^ l +
      (((r : ℝ) + 1) * ((r + 1).choose j : ℝ) * ((r - 1).choose i : ℝ)) ^ l := by
  have hir : i ≤ r := by omega
  have hjr : j ≤ r := by omega
  have hi := choose_up r i (by omega)
  have hj := choose_up r j (by omega)
  have hdi := choose_down r i hr hir
  have hdj := choose_down r j hr hjr
  have hbase : 2 * ((r : ℝ) * ((r.choose i : ℝ) * (r.choose j : ℝ))) <
      ((r : ℝ) + 1) * ((r + 1).choose i : ℝ) * ((r - 1).choose j : ℝ) +
      ((r : ℝ) + 1) * ((r + 1).choose j : ℝ) * ((r - 1).choose i : ℝ) := by
    apply pair_balance (r : ℝ) i j ((r.choose i : ℝ) * (r.choose j : ℝ))
    · exact_mod_cast (by omega : 0 < r)
    · positivity
    · positivity
    · exact_mod_cast hij
    · exact mul_pos (by exact_mod_cast Nat.choose_pos hir)
        (by exact_mod_cast Nat.choose_pos hjr)
    · calc
        _ = (((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i)) *
            (((r - 1).choose j : ℝ) * r) * ((r : ℝ) + 1) := by ring
        _ = _ := by rw [← hi, hdj]; ring
    · calc
        _ = (((r + 1).choose j : ℝ) * ((r : ℝ) + 1 - j)) *
            (((r - 1).choose i : ℝ) * r) * ((r : ℝ) + 1) := by ring
        _ = _ := by rw [← hj, hdi]; ring
  have hp := pair_power_strict
    (((r : ℝ) + 1) * ((r + 1).choose i : ℝ) * ((r - 1).choose j : ℝ))
    ((r : ℝ) * (r.choose i : ℝ) * (r.choose j : ℝ))
    (((r : ℝ) + 1) * ((r + 1).choose j : ℝ) * ((r - 1).choose i : ℝ)) l
    (by positivity) (by positivity) (by positivity) hl (by simpa [mul_assoc] using hbase)
  exact hp

noncomputable def turanPoly (l n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i ((n.choose i : ℝ) ^ l)

private theorem turanPoly_coeff (l n k : ℕ) (hl : 1 ≤ l) :
    (turanPoly l n).coeff k = (n.choose k : ℝ) ^ l := by
  classical
  by_cases hk : k < n + 1
  · simp [turanPoly, Polynomial.coeff_monomial, hk]
  · have hnk : n < k := by omega
    simp [turanPoly, Polynomial.coeff_monomial, hk, Nat.choose_eq_zero_of_lt hnk,
      zero_pow (by omega : l ≠ 0)]

private theorem TP (l n : ℕ) (hl : 1 ≤ l) :
    (turanPoly l n).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [turanPoly_coeff l n k hl, Nat.choose_eq_zero_of_lt hk]
  simp [zero_pow (by omega : l ≠ 0)]

private theorem turanPoly_reflect (l n : ℕ) (hl : 1 ≤ l) :
    Polynomial.reflect n (turanPoly l n) = turanPoly l n := by
  ext k
  rw [Polynomial.coeff_reflect, turanPoly_coeff l n _ hl, turanPoly_coeff l n _ hl]
  by_cases hk : k ≤ n
  · rw [Polynomial.revAt_le hk, Nat.choose_symm hk]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : n < k)]

noncomputable def WT (r l : ℕ) : ℝ[X] :=
  Polynomial.C (((r : ℝ) + 1) ^ l) * (turanPoly l (r + 1) * turanPoly l (r - 1)) -
  Polynomial.C ((r : ℝ) ^ l) * (turanPoly l r * turanPoly l r)

private theorem weakTuranPolynomial_coeff_low (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hk : k ≤ r) :
    0 < (WT r l).coeff k := by
  classical
  let f : ℕ × ℕ → ℝ := fun p =>
    ((r : ℝ) * (r.choose p.1 : ℝ) * (r.choose p.2 : ℝ)) ^ l
  let g : ℕ × ℕ → ℝ := fun p =>
    (((r : ℝ) + 1) * ((r + 1).choose p.1 : ℝ) * ((r - 1).choose p.2 : ℝ)) ^ l
  have hp (p : ℕ × ℕ) (hpk : p ∈ Finset.HasAntidiagonal.antidiagonal k) :
      2 * f p < g p + g p.swap := by
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hpk
    exact binomial_pair_strict r l p.1 p.2 hr hl (by omega)
  have hn : (Finset.HasAntidiagonal.antidiagonal k).Nonempty := ⟨(0, k), by simp⟩
  have hs := Finset.sum_lt_sum_of_nonempty hn hp
  rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_swap] at hs
  have hf : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, 2 * f p) =
      2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p := by rw [Finset.mul_sum]
  rw [hf] at hs
  have hfg : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p) <
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, g p := by linarith
  simp only [WT, Polynomial.coeff_sub]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  simp only [Polynomial.coeff_mul, turanPoly_coeff _ _ _ hl]
  apply sub_pos.mpr
  simpa only [f, g, mul_pow, mul_assoc, Finset.mul_sum] using hfg

private theorem weakTuranPolynomial_degree (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) :
    (WT r l).natDegree ≤ 2 * r := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    have h1 := TP l (r + 1) hl
    have h2 := TP l (r - 1) hl
    omega
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    have h1 := TP l r hl
    omega

private theorem weakTuranPolynomial_reflect (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) :
    Polynomial.reflect (2 * r) (WT r l) = WT r l := by
  have hA : Polynomial.reflect (2 * r) (turanPoly l (r + 1) * turanPoly l (r - 1)) =
      turanPoly l (r + 1) * turanPoly l (r - 1) := by
    have he : (r + 1) + (r - 1) = 2 * r := by omega
    rw [← he, Polynomial.reflect_mul _ _ (TP l (r + 1) hl)
      (TP l (r - 1) hl), turanPoly_reflect l (r + 1) hl,
      turanPoly_reflect l (r - 1) hl]
  have hB : Polynomial.reflect (2 * r) (turanPoly l r * turanPoly l r) =
      turanPoly l r * turanPoly l r := by
    rw [two_mul, Polynomial.reflect_mul _ _ (TP l r hl)
      (TP l r hl), turanPoly_reflect l r hl]
  simp only [WT, Polynomial.reflect_sub, Polynomial.reflect_C_mul, hA, hB]

theorem weakTuranPolynomial_coeff_pos (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hk : k ≤ 2 * r) :
    0 < (WT r l).coeff k := by
  by_cases hlow : k ≤ r
  · exact weakTuranPolynomial_coeff_low r l k hr hl hlow
  · have hlow' : 2 * r - k ≤ r := by omega
    have he := congrArg (fun p : ℝ[X] => p.coeff k) (weakTuranPolynomial_reflect r l hr hl)
    simp only [Polynomial.coeff_reflect, Polynomial.revAt_le hk] at he
    rw [← he]
    exact weakTuranPolynomial_coeff_low r l (2 * r - k) hr hl hlow'

private theorem weakTuranPolynomial_coeff_nonneg (r l k : ℕ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) :
    0 ≤ (WT r l).coeff k := by
  by_cases hk : k ≤ 2 * r
  · exact (weakTuranPolynomial_coeff_pos r l k hr hl hk).le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((weakTuranPolynomial_degree r l hr hl).trans_lt (by omega : 2 * r < k))]

private theorem weakTuranPolynomial_eval_pos (r l : ℕ) (x : ℝ)
    (hr : 1 ≤ r) (hl : 1 ≤ l) (hx : 0 ≤ x) :
    0 < (WT r l).eval x := by
  rw [Polynomial.eval_eq_sum_range]
  have h0 : 0 < (WT r l).coeff 0 * x ^ 0 := by
    simpa using weakTuranPolynomial_coeff_pos r l 0 hr hl (by omega)
  apply h0.trans_le
  apply Finset.single_le_sum
    (f := fun k : ℕ => (WT r l).coeff k * x ^ k)
  · intro k _
    exact mul_nonneg (weakTuranPolynomial_coeff_nonneg r l k hr hl) (pow_nonneg hx _)
  · simp

private theorem turanPoly_eval (l n : ℕ) (a : ℝ) :
    (turanPoly l n).eval (a ^ l) = DN l a n := by
  simp only [turanPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    DN, numerator, term, mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, Nat.mul_comm l i]

theorem weak_turan (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) (a : ℝ) (ha : 0 < a) :
    (r : ℝ) ^ l * (DN l a r) ^ 2 <
      ((r : ℝ) + 1) ^ l * DN l a (r - 1) * DN l a (r + 1) := by
  have h := weakTuranPolynomial_eval_pos r l (a ^ l) hr hl (by positivity)
  simp only [WT, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, turanPoly_eval] at h
  nlinarith

end OpenMath.Glasby

end

section

namespace OpenMath.Glasby

open Filter

theorem quotient_logConcave_at
    (N D : ℕ → ℝ) (r : ℕ)
    (hDprev : 0 < D (r - 1)) (hD : 0 < D r) (hDnext : 0 < D (r + 1))
    (hN : N (r - 1) * N (r + 1) ≤ N r ^ 2)
    (hconvex : D r ^ 2 ≤ D (r - 1) * D (r + 1)) :
    (N (r - 1) / D (r - 1)) * (N (r + 1) / D (r + 1)) ≤
      (N r / D r) ^ 2 := by
  rw [div_mul_div_comm, div_pow]
  apply (div_le_div_iff₀ (mul_pos hDprev hDnext) (pow_pos hD 2)).2
  calc
    N (r - 1) * N (r + 1) * D r ^ 2 ≤ N r ^ 2 * D r ^ 2 :=
      mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ ≤ N r ^ 2 * (D (r - 1) * D (r + 1)) :=
      mul_le_mul_of_nonneg_left hconvex (sq_nonneg _)

theorem eventual_row_logConcave_of_bulk_and_fixed
    (f : ℕ → ℕ → ℝ) (R : ℕ)
    (hbulk : ∀ m r : ℕ, R ≤ r → 1 ≤ r → r < m →
      f m (r - 1) * f m (r + 1) ≤ f m r ^ 2)
    (hfixed : ∀ r : ℕ, 1 ≤ r → r < R →
      ∀ᶠ m : ℕ in atTop, f m (r - 1) * f m (r + 1) ≤ f m r ^ 2) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m → LogConcaveThrough (f m) m := by
  have hfinite : ∀ᶠ m : ℕ in atTop, ∀ r ∈ Finset.range R,
      1 ≤ r → f m (r - 1) * f m (r + 1) ≤ f m r ^ 2 := by
    apply (Finset.eventually_all (Finset.range R)).2
    intro r hr
    by_cases hr1 : 1 ≤ r
    · exact (hfixed r hr1 (Finset.mem_range.mp hr)).mono fun m hm _ => hm
    · exact Eventually.of_forall fun _ h => False.elim (hr1 h)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hfinite
  refine ⟨M, fun m hm _ r hr1 hrm => ?_⟩
  by_cases hrR : R ≤ r
  · exact hbulk m r hrR hr1 hrm
  · exact hM m hm r (Finset.mem_range.mpr (lt_of_not_ge hrR)) hr1

theorem eventual_logConcavity_of_denominator_and_fixed
    (l : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hnum : ∀ m : ℕ, LogConcaveThrough (numerator m l a) m)
    (hden : ∀ᶠ r : ℕ in atTop,
      DN l a r ^ 2 ≤ DN l a (r - 1) * DN l a (r + 1))
    (hfixed : ∀ r : ℕ, 1 ≤ r → ∀ᶠ m : ℕ in atTop,
      ratio m l a (r - 1) * ratio m l a (r + 1) ≤ ratio m l a r ^ 2) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 1 ≤ m →
      LogConcaveThrough (ratio m l a) m := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp hden
  apply eventual_row_logConcave_of_bulk_and_fixed (fun m => ratio m l a) R
  · intro m r hrR hr1 hrm
    exact quotient_logConcave_at (numerator m l a) (DN l a) r
      (DP l a ha _) (DP l a ha _)
      (DP l a ha _) (hnum m r hr1 hrm) (hR r hrR)
  · intro r hr1 _
    exact hfixed r hr1

end OpenMath.Glasby

end

section

namespace OpenMath.Glasby

open Filter
open scoped Topology

noncomputable def boundaryLimit (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  LC l a r ^ 2 *
    (DN l a (r - 1) * DN l a (r + 1)) -
  (LC l a (r - 1) * LC l a (r + 1)) *
    DN l a r ^ 2

noncomputable def scaledDeterminant (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
  (numerator m l a r / (m : ℝ) ^ (r * l)) ^ 2 *
    (DN l a (r - 1) * DN l a (r + 1)) -
  ((numerator m l a (r - 1) / (m : ℝ) ^ ((r - 1) * l)) *
    (numerator m l a (r + 1) / (m : ℝ) ^ ((r + 1) * l))) *
    DN l a r ^ 2

theorem boundaryLimit_pos (l : ℕ) (hl : 1 ≤ l) (a : ℝ) (ha : 0 < a)
    (r : ℕ) (hr : 1 ≤ r) : 0 < boundaryLimit l a r := by
  have hmargin := weak_turan r l hr hl a ha
  have hbalance := leadingCoefficient_balance l a r hr
  have hcoef : 0 < LC l a r ^ 2 :=
    pow_pos (leadingCoefficient_pos l a ha r) 2
  have hmul := mul_lt_mul_of_pos_left hmargin hcoef
  have hfactor : 0 < ((r : ℝ) + 1) ^ l := by positivity
  unfold boundaryLimit
  apply sub_pos.mpr
  apply (mul_lt_mul_iff_right₀ hfactor).mp
  calc
    ((r : ℝ) + 1) ^ l *
        ((LC l a (r - 1) * LC l a (r + 1)) *
          DN l a r ^ 2) =
      (((r : ℝ) + 1) ^ l *
        (LC l a (r - 1) * LC l a (r + 1))) *
          DN l a r ^ 2 := by ring
    _ = ((r : ℝ) ^ l * LC l a r ^ 2) *
        DN l a r ^ 2 := by rw [hbalance]
    _ < ((r : ℝ) + 1) ^ l *
        (LC l a r ^ 2 *
          (DN l a (r - 1) * DN l a (r + 1))) := by
      nlinarith only [hmul]

theorem scaledDeterminant_eq (m l : ℕ) (a : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    scaledDeterminant m l a r =
      (numerator m l a r ^ 2 *
        (DN l a (r - 1) * DN l a (r + 1)) -
        (numerator m l a (r - 1) * numerator m l a (r + 1)) *
          DN l a r ^ 2) / ((m : ℝ) ^ (r * l)) ^ 2 := by
  have hidx : (r - 1) + (r + 1) = r + r := by omega
  have he : (r - 1) * l + (r + 1) * l = (r * l) * 2 := by
    rw [← Nat.add_mul, hidx]
    ring
  have hp : (m : ℝ) ^ ((r - 1) * l) * (m : ℝ) ^ ((r + 1) * l) =
      ((m : ℝ) ^ (r * l)) ^ 2 := by
    rw [← pow_add, he, pow_mul]
  unfold scaledDeterminant
  rw [div_pow, div_mul_div_comm, hp]
  ring

theorem fixed_index_eventually_strict_logConcave (l : ℕ) (hl : 1 ≤ l)
    (a : ℝ) (ha : 0 < a) (r : ℕ) (hr : 1 ≤ r) :
    ∀ᶠ m : ℕ in atTop,
      ratio m l a (r - 1) * ratio m l a (r + 1) < ratio m l a r ^ 2 := by
  have hlim : Tendsto (fun m => scaledDeterminant m l a r) atTop
      (𝓝 (boundaryLimit l a r)) := fixed_index_determinant_limit l hl a r
  have hevent := hlim.eventually_const_lt (boundaryLimit_pos l hl a ha r hr)
  filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hscale : 0 < ((m : ℝ) ^ (r * l)) ^ 2 := by positivity
  have hactual : 0 < numerator m l a r ^ 2 *
      (DN l a (r - 1) * DN l a (r + 1)) -
      (numerator m l a (r - 1) * numerator m l a (r + 1)) *
        DN l a r ^ 2 := by
    rw [scaledDeterminant_eq m l a r hr] at hm
    exact (div_pos_iff_of_pos_right hscale).mp hm
  unfold ratio
  rw [div_mul_div_comm, div_pow]
  apply (div_lt_div_iff₀
    (mul_pos (DP l a ha.le _) (DP l a ha.le _))
    (pow_pos (DP l a ha.le _) 2)).2
  exact sub_pos.mp hactual

theorem conjectureB_of_eventual_denominator_logConvex
    (hden : ∀ l : ℕ, 2 ≤ l → ∀ a : ℝ, 0 < a →
      ∀ᶠ r : ℕ in atTop,
        DN l a r ^ 2 ≤
          DN l a (r - 1) * DN l a (r + 1)) : ConjectureB := by
  intro l hl a ha
  by_cases hl1 : l = 1
  · subst l
    exact ⟨0, fun m _ _ => ratio_one_logConcaveThrough m a ha⟩
  · exact eventual_logConcavity_of_denominator_and_fixed l a ha.le
      (fun m => numerator_logConcaveThrough m l a ha)
      (hden l (by omega) a ha)
      (fun r hr => (fixed_index_eventually_strict_logConcave l hl a ha r hr).mono
        fun _ h => h.le)

end OpenMath.Glasby

end

section

noncomputable section

namespace OpenMath.Glasby

open scoped BigOperators

def BF (p t : ℝ) : ℂ :=
  ((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

def SQ {ι : Type*} [Fintype ι] (θ : ι → ℝ) : ℝ :=
  ∑ i, θ i ^ 2

def BP {ι : Type*} [Fintype ι] (p : ℝ) (θ : ι → ℝ) : ℂ :=
  (∏ i, BF p (θ i)) * BF p (-∑ i, θ i)

theorem exp_I_quadratic_local (t : ℝ) (ht : |t| ≤ 1) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤ t ^ 2 := by
  have hz : ‖(t : ℂ) * Complex.I‖ ≤ 1 := by simpa using ht
  simpa using Complex.norm_exp_sub_one_sub_id_le hz

theorem exp_I_quadratic_global (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤ 3 * t ^ 2 := by
  by_cases ht : |t| ≤ 1
  · exact (exp_I_quadratic_local t ht).trans (by nlinarith [sq_nonneg t])
  · have hlarge : 1 ≤ |t| := (lt_of_not_ge ht).le
    have htriangle :
        ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ ≤ 2 + |t| := by
      calc
        _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ + ‖(t : ℂ) * Complex.I‖ :=
          norm_sub_le _ _
        _ ≤ (‖Complex.exp ((t : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) +
            ‖(t : ℂ) * Complex.I‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = 2 + |t| := by norm_num [Complex.norm_exp_ofReal_mul_I]
    exact htriangle.trans (by nlinarith [sq_nonneg (|t| - 1), sq_abs t])

theorem exp_I_cubic_local (t : ℝ) (ht : |t| ≤ 1) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I +
      (t : ℂ) ^ 2 / 2‖ ≤ |t| ^ 3 := by
  have hz : ‖(t : ℂ) * Complex.I‖ ≤ 1 := by simpa using ht
  have h := Complex.exp_bound (x := (t : ℂ) * Complex.I) (n := 3) hz (by decide)
  have hsum : (∑ m ∈ Finset.range 3,
      ((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) =
      1 + (t : ℂ) * Complex.I - (t : ℂ) ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq]
    ring
  rw [hsum] at h
  have hnorm : ‖(t : ℂ) * Complex.I‖ = |t| := by simp
  rw [hnorm] at h
  norm_num [Nat.factorial] at h
  have hrewrite : Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I +
      (t : ℂ) ^ 2 / 2 = Complex.exp ((t : ℂ) * Complex.I) -
      (1 + (t : ℂ) * Complex.I - (t : ℂ) ^ 2 / 2) := by ring
  rw [hrewrite]
  exact h.trans (by nlinarith [pow_nonneg (abs_nonneg t) 3])

theorem bernoulliFactor_norm_le_one (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BF p t‖ ≤ 1 := by
  calc
    _ ≤ ‖((1 - p : ℝ) : ℂ)‖ + ‖(p : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ :=
      norm_add_le _ _
    _ = (1 - p) + p := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp1),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := by ring

theorem bernoulliFactor_norm_sq (p t : ℝ) :
    ‖BF p t‖ ^ 2 = 1 - 2 * p * (1 - p) * (1 - Real.cos t) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [BF, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
    Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im, zero_add]
  have htrig := congrArg (fun z : ℝ => p ^ 2 * z) (Real.sin_sq_add_cos_sq t)
  nlinarith [htrig]

end OpenMath.Glasby

end

end

section

noncomputable section

namespace OpenMath.Glasby

open scoped BigOperators

theorem bernoulliFactor_norm_le_gaussian (p t : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ Real.pi) :
    ‖BF p t‖ ≤
      Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * t ^ 2) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hcos := Real.cos_le_one_sub_mul_cos_sq ht
  have hmul := mul_le_mul_of_nonneg_left hcos
    (by positivity : 0 ≤ 2 * p * (1 - p))
  have hsquare : ‖BF p t‖ ^ 2 ≤
      1 - 4 * p * (1 - p) / Real.pi ^ 2 * t ^ 2 := by
    rw [bernoulliFactor_norm_sq]
    calc
      _ = (1 - 2 * p * (1 - p)) + 2 * p * (1 - p) * Real.cos t := by ring
      _ ≤ (1 - 2 * p * (1 - p)) +
          2 * p * (1 - p) * (1 - 2 / Real.pi ^ 2 * t ^ 2) :=
        add_le_add le_rfl hmul
      _ = _ := by ring
  have hexp := Real.add_one_le_exp (-(4 * p * (1 - p) / Real.pi ^ 2) * t ^ 2)
  have heq :
      (Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * t ^ 2)) ^ 2 =
        Real.exp (-(4 * p * (1 - p) / Real.pi ^ 2) * t ^ 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hbound : ‖BF p t‖ ^ 2 ≤
      (Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * t ^ 2)) ^ 2 := by
    rw [heq]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hbound

theorem bernoulliPhi_norm_le_gaussian {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hθ : ∀ i, |θ i| ≤ Real.pi) :
    ‖BP p θ‖ ≤
      Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * SQ θ) := by
  have hprod : (∏ i, ‖BF p (θ i)‖) ≤
      ∏ i, Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * θ i ^ 2) := by
    apply Finset.prod_le_prod
    · intro i hi
      exact norm_nonneg _
    · intro i hi
      exact bernoulliFactor_norm_le_gaussian p (θ i) hp hp1 (hθ i)
  have hlast := bernoulliFactor_norm_le_one p (-∑ i, θ i) hp hp1
  calc
    ‖BP p θ‖ =
        (∏ i, ‖BF p (θ i)‖) * ‖BF p (-∑ i, θ i)‖ := by
      simp only [BP, norm_mul, norm_prod]
    _ ≤ (∏ i, Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * θ i ^ 2)) * 1 :=
      mul_le_mul hprod hlast (norm_nonneg _) (Finset.prod_nonneg (by
        intro i hi
        exact (Real.exp_pos _).le))
    _ = Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) * SQ θ) := by
      rw [mul_one, ← Real.exp_sum]
      congr 1
      simp only [SQ, Finset.mul_sum]

theorem continuous_bernoulliFactor (p : ℝ) : Continuous (BF p) := by
  unfold BF
  fun_prop

theorem continuous_bernoulliPhi {ι : Type*} [Fintype ι] (p : ℝ) :
    Continuous (BP p : (ι → ℝ) → ℂ) := by
  unfold BP BF
  fun_prop

end OpenMath.Glasby

end

end

section

noncomputable section

namespace OpenMath.Glasby

open scoped BigOperators

def CB (p t : ℝ) : ℂ :=
  Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) * BF p t

theorem centeredBernoulliFactor_eq (p t : ℝ) :
    CB p t =
      ((1 - p : ℝ) : ℂ) * Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) +
      (p : ℂ) * Complex.exp ((((1 - p) * t : ℝ) : ℂ) * Complex.I) := by
  have hexp : Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp ((((1 - p) * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold CB BF
  calc
    _ = ((1 - p : ℝ) : ℂ) * Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) +
        (p : ℂ) * (Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * Complex.I)) := by ring
    _ = _ := by rw [hexp]

theorem centeredBernoulliFactor_norm_le_one (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖CB p t‖ ≤ 1 := by
  rw [CB, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact bernoulliFactor_norm_le_one p t hp hp1

theorem centeredBernoulliFactor_sub_one_le (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖CB p t - 1‖ ≤ 3 * p * (1 - p) * t ^ 2 := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hrewrite : CB p t - 1 =
      ((1 - p : ℝ) : ℂ) *
        (Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) - 1 -
          ((-p * t : ℝ) : ℂ) * Complex.I) +
      (p : ℂ) *
        (Complex.exp ((((1 - p) * t : ℝ) : ℂ) * Complex.I) - 1 -
          (((1 - p) * t : ℝ) : ℂ) * Complex.I) := by
    rw [centeredBernoulliFactor_eq]
    push_cast
    ring
  rw [hrewrite]
  calc
    _ ≤ ‖((1 - p : ℝ) : ℂ) *
        (Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) - 1 -
          ((-p * t : ℝ) : ℂ) * Complex.I)‖ +
      ‖(p : ℂ) *
        (Complex.exp ((((1 - p) * t : ℝ) : ℂ) * Complex.I) - 1 -
          (((1 - p) * t : ℝ) : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ = (1 - p) * ‖Complex.exp (((-p * t : ℝ) : ℂ) * Complex.I) - 1 -
          ((-p * t : ℝ) : ℂ) * Complex.I‖ +
        p * ‖Complex.exp ((((1 - p) * t : ℝ) : ℂ) * Complex.I) - 1 -
          (((1 - p) * t : ℝ) : ℂ) * Complex.I‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, abs_of_nonneg hq]
    _ ≤ (1 - p) * (3 * (-p * t) ^ 2) + p * (3 * ((1 - p) * t) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_I_quadratic_global (-p * t)) hq)
        (mul_le_mul_of_nonneg_left (exp_I_quadratic_global ((1 - p) * t)) hp)
    _ = 3 * p * (1 - p) * t ^ 2 := by ring

theorem norm_prod_sub_one_le_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - 1‖ ≤ ∑ i ∈ s, ‖f i - 1‖ := by
  revert hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hf
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hid : f a * (∏ i ∈ s, f i) - 1 =
        f a * ((∏ i ∈ s, f i) - 1) + (f a - 1) := by ring
    rw [hid]
    calc
      _ ≤ ‖f a * ((∏ i ∈ s, f i) - 1)‖ + ‖f a - 1‖ := norm_add_le _ _
      _ = ‖f a‖ * ‖(∏ i ∈ s, f i) - 1‖ + ‖f a - 1‖ := by rw [norm_mul]
      _ ≤ 1 * (∑ i ∈ s, ‖f i - 1‖) + ‖f a - 1‖ :=
        add_le_add (mul_le_mul ha' hs (norm_nonneg _) (by norm_num)) le_rfl
      _ = _ := by ring

theorem prod_centeredBernoulliFactor {ι : Type*} [Fintype ι]
    (p : ℝ) (t : ι → ℝ) (ht : ∑ i, t i = 0) :
    (∏ i, CB p (t i)) = ∏ i, BF p (t i) := by
  classical
  have htc : (∑ i, (t i : ℂ)) = 0 := by exact_mod_cast ht
  have hsum : (∑ i, (((-p * t i : ℝ) : ℂ) * Complex.I)) = 0 := by
    calc
      _ = ((-p : ℂ) * (∑ i, (t i : ℂ))) * Complex.I := by
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = 0 := by rw [htc]; simp
  simp only [CB, Finset.prod_mul_distrib]
  rw [← Complex.exp_sum, hsum, Complex.exp_zero, one_mul]

def BPs {ι : Type*} [Fintype ι] (θ : ι → ℝ) : Option ι → ℝ
  | none => -∑ i, θ i
  | some i => θ i

theorem bernoulliPhases_sum {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    ∑ i, BPs θ i = 0 := by
  rw [Fintype.sum_option]
  simp [BPs]

theorem bernoulliPhi_eq_prod_centered {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) :
    BP p θ = ∏ i : Option ι, CB p (BPs θ i) := by
  rw [prod_centeredBernoulliFactor p (BPs θ) (bernoulliPhases_sum θ),
    Fintype.prod_option]
  simp only [BP, BPs]
  exact mul_comm _ _

theorem bernoulliPhi_sub_one_le_quadratic {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BP p θ - 1‖ ≤
      3 * p * (1 - p) * (SQ θ + (∑ i, θ i) ^ 2) := by
  classical
  rw [bernoulliPhi_eq_prod_centered]
  calc
    _ ≤ ∑ i : Option ι, ‖CB p (BPs θ i) - 1‖ :=
      norm_prod_sub_one_le_sum Finset.univ _ (fun i hi =>
        centeredBernoulliFactor_norm_le_one p _ hp hp1)
    _ ≤ ∑ i : Option ι, 3 * p * (1 - p) * (BPs θ i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact centeredBernoulliFactor_sub_one_le p _ hp hp1
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.sum_option]
      simp only [BPs, neg_sq, SQ]
      ring

theorem bernoulliPhi_sub_one_le_sumSquares {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BP p θ - 1‖ ≤
      (3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) * SQ θ := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hsq : (∑ i, θ i) ^ 2 ≤ (Fintype.card ι : ℝ) * SQ θ := by
    simpa [SQ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := θ)
  calc
    _ ≤ 3 * p * (1 - p) * (SQ θ + (∑ i, θ i) ^ 2) :=
      bernoulliPhi_sub_one_le_quadratic p θ hp hp1
    _ ≤ 3 * p * (1 - p) *
        (SQ θ + (Fintype.card ι : ℝ) * SQ θ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (by positivity)
    _ = _ := by ring

theorem bernoulliPhi_sub_le_sumSquares {ι : Type*} [Fintype ι]
    (p : ℝ) (θ η : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖BP p θ - BP p η‖ ≤
      (3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) *
        (SQ θ + SQ η) := by
  have hrewrite : BP p θ - BP p η =
      (BP p θ - 1) - (BP p η - 1) := by ring
  rw [hrewrite]
  calc
    _ ≤ ‖BP p θ - 1‖ + ‖BP p η - 1‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (bernoulliPhi_sub_one_le_sumSquares p θ hp hp1)
      (bernoulliPhi_sub_one_le_sumSquares p η hp hp1)
    _ = _ := by ring

end OpenMath.Glasby

end

end

section

namespace OpenMath.Glasby

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem gaussianEnvelope_eq_prod (c : ℝ) (x : ι → ℝ) :
    Real.exp (-c * SQ x) = ∏ i, Real.exp (-c * x i ^ 2) := by
  rw [SQ, Finset.mul_sum, Real.exp_sum]

theorem integrable_gaussianEnvelope (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ι → ℝ => Real.exp (-c * SQ x)) := by
  simp_rw [gaussianEnvelope_eq_prod]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hc)

theorem integrable_coordinate_quartic_gaussian (c : ℝ) (hc : 0 < c) (j : ι) :
    Integrable (fun x : ι → ℝ => x j ^ 4 * Real.exp (-c * SQ x)) := by
  classical
  have hmoment : Integrable (fun t : ℝ => t ^ 4 * Real.exp (-c * t ^ 2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := c) hc (s := (4 : ℕ)) (by norm_num))
  have hprod : Integrable (fun x : ι → ℝ =>
      ∏ i, (if i = j then x i ^ 4 else 1) * Real.exp (-c * x i ^ 2)) := by
    apply Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
      (f := fun i t => (if i = j then t ^ 4 else 1) * Real.exp (-c * t ^ 2))
    intro i
    by_cases hij : i = j
    · simpa only [hij, ite_true] using hmoment
    · simpa only [hij, ite_false, one_mul] using integrable_exp_neg_mul_sq hc
  convert hprod using 1
  funext x
  rw [gaussianEnvelope_eq_prod, Finset.prod_mul_distrib]
  simp

theorem integrable_quartic_gaussianEnvelope (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : ι → ℝ => SQ x ^ 2 * Real.exp (-c * SQ x)) := by
  have hsum : Integrable (fun x : ι → ℝ =>
      (Fintype.card ι : ℝ) * ∑ i, x i ^ 4 * Real.exp (-c * SQ x)) :=
    (integrable_finsetSum Finset.univ
      (fun i _ => integrable_coordinate_quartic_gaussian c hc i)).const_mul _
  apply hsum.mono'
  · have hcont : Continuous (fun x : ι → ℝ =>
        SQ x ^ 2 * Real.exp (-c * SQ x)) := by
      unfold SQ
      fun_prop
    exact hcont.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    have hbound : SQ x ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i, x i ^ 4 := by
      calc
        SQ x ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (x i ^ 2) ^ 2 := by
          simpa only [SQ, Finset.card_univ] using
            (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => x i ^ 2))
        _ = _ := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      SQ x ^ 2 * Real.exp (-c * SQ x) ≤
          ((Fintype.card ι : ℝ) * ∑ i, x i ^ 4) * Real.exp (-c * SQ x) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, Finset.sum_mul]

theorem integrable_double_gaussianEnvelope (c : ℝ) (hc : 0 < c) :
    Integrable (fun z : (ι → ℝ) × (ι → ℝ) =>
      (SQ z.1 + SQ z.2) ^ 2 *
        Real.exp (-c * (SQ z.1 + SQ z.2))) := by
  have hg := integrable_gaussianEnvelope (ι := ι) c hc
  have hq := integrable_quartic_gaussianEnvelope (ι := ι) c hc
  have hmajor : Integrable (fun z : (ι → ℝ) × (ι → ℝ) =>
      2 * ((SQ z.1 ^ 2 * Real.exp (-c * SQ z.1)) *
          Real.exp (-c * SQ z.2) +
        Real.exp (-c * SQ z.1) *
          (SQ z.2 ^ 2 * Real.exp (-c * SQ z.2)))) :=
    ((hq.mul_prod hg).add (hg.mul_prod hq)).const_mul 2
  apply hmajor.mono'
  · have hcont : Continuous (fun z : (ι → ℝ) × (ι → ℝ) =>
        (SQ z.1 + SQ z.2) ^ 2 *
          Real.exp (-c * (SQ z.1 + SQ z.2))) := by
      unfold SQ
      fun_prop
    exact hcont.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hbound : (SQ z.1 + SQ z.2) ^ 2 ≤
        2 * (SQ z.1 ^ 2 + SQ z.2 ^ 2) := by
      nlinarith [sq_nonneg (SQ z.1 - SQ z.2)]
    calc
      (SQ z.1 + SQ z.2) ^ 2 *
          Real.exp (-c * (SQ z.1 + SQ z.2)) ≤
        (2 * (SQ z.1 ^ 2 + SQ z.2 ^ 2)) *
          Real.exp (-c * (SQ z.1 + SQ z.2)) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = _ := by
        rw [show -c * (SQ z.1 + SQ z.2) =
          -c * SQ z.1 + -c * SQ z.2 by ring, Real.exp_add]
        ring

end OpenMath.Glasby

end

section

namespace OpenMath.Glasby

open Filter
open scoped Topology

theorem complex_power_limit_of_scaled_sub {f : ℕ → ℂ} {c : ℂ}
    (hscaled : Tendsto (fun n : ℕ => (n : ℂ) * (f n - 1)) atTop (𝓝 c)) :
    Tendsto (fun n => f n ^ n) atTop (𝓝 (Complex.exp c)) := by
  simpa [add_comm] using
    (Complex.tendsto_one_add_pow_exp_of_tendsto hscaled)

theorem complex_power_pred_limit_of_scaled_sub {f : ℕ → ℂ} {c : ℂ}
    (hscaled : Tendsto (fun n : ℕ => (n : ℂ) * (f n - 1)) atTop (𝓝 c))
    (hf : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun n => f n ^ (n - 1)) atTop (𝓝 (Complex.exp c)) := by
  have hquot := (complex_power_limit_of_scaled_sub hscaled).div hf (by norm_num)
  simp only [div_one] at hquot
  apply (tendsto_congr' (show (fun n => f n ^ (n - 1)) =ᶠ[atTop]
    (fun n => f n ^ n / f n) from ?_)).mpr hquot
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hf.eventually_ne (show (1 : ℂ) ≠ 0 by norm_num)] with n hn hfn
  have hp := pow_succ (f n) (n - 1)
  rw [Nat.sub_add_cancel hn] at hp
  rw [hp]
  exact (mul_div_cancel_right₀ _ hfn).symm

theorem scaled_difference_square_limit {f g : ℕ → ℂ} {c d : ℂ}
    (hf : Tendsto (fun n : ℕ => (n : ℂ) * (f n - 1)) atTop (𝓝 c))
    (hg : Tendsto (fun n : ℕ => (n : ℂ) * (g n - 1)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => ((n : ℂ) * (f n - g n)) ^ 2) atTop (𝓝 ((c - d) ^ 2)) := by
  convert (hf.sub hg).pow 2 using 1
  funext n
  congr 1
  ring

theorem scaled_determinant_pointwise_limit {f g : ℕ → ℂ} {c d : ℂ}
    (hf : Tendsto f atTop (𝓝 1)) (hg : Tendsto g atTop (𝓝 1))
    (hfs : Tendsto (fun n : ℕ => (n : ℂ) * (f n - 1)) atTop (𝓝 c))
    (hgs : Tendsto (fun n : ℕ => (n : ℂ) * (g n - 1)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (f n * g n) ^ (n - 1) *
      ((n : ℂ) * (f n - g n)) ^ 2) atTop
      (𝓝 (Complex.exp (c + d) * (c - d) ^ 2)) := by
  have hprod : Tendsto (fun n : ℕ => (n : ℂ) * (f n * g n - 1)) atTop
      (𝓝 (c + d)) := by
    convert (hfs.mul hg).add hgs using 1
    · funext n
      ring
    · simp
  have hprod1 : Tendsto (fun n => f n * g n) atTop (𝓝 1) := by
    simpa using hf.mul hg
  exact (complex_power_pred_limit_of_scaled_sub hprod hprod1).mul
    (scaled_difference_square_limit hfs hgs)

end OpenMath.Glasby

end

section

namespace OpenMath.Glasby

open Filter MeasureTheory Set
open scoped Topology

noncomputable def RV {ι : Type*} (n : ℕ) (u : ι → ℝ) : ι → ℝ :=
  fun i => u i / Real.sqrt (n : ℝ)

theorem SRV {ι : Type*} [Fintype ι] (n : ℕ) (u : ι → ℝ) :
    SQ (RV n u) = SQ u / (n : ℝ) := by
  simp only [SQ, RV, div_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Finset.sum_div]

noncomputable def RD (ι : Type*) [Fintype ι] (n : ℕ) :
    Set ((ι → ℝ) × (ι → ℝ)) :=
  {z | (∀ i, |RV n z.1 i| ≤ Real.pi) ∧
       (∀ i, |RV n z.2 i| ≤ Real.pi)}

noncomputable def RS {ι : Type*} [Fintype ι]
    (p : ℝ) (n : ℕ) (z : (ι → ℝ) × (ι → ℝ)) : ℂ :=
  (BP p (RV n z.1) * BP p (RV n z.2)) ^ (n - 1) *
    ((n : ℂ) * (BP p (RV n z.1) -
      BP p (RV n z.2))) ^ 2

noncomputable def SF {ι : Type*} [Fintype ι]
    (p : ℝ) (n : ℕ) : ((ι → ℝ) × (ι → ℝ)) → ℂ :=
  (RD ι n).indicator (RS p n)

theorem scaled_phi_difference_norm_le {ι : Type*} [Fintype ι]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hn : 1 ≤ n)
    (u w : ι → ℝ) :
    ‖(n : ℂ) * (BP p (RV n u) -
      BP p (RV n w))‖ ≤
      (3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) *
        (SQ u + SQ w) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := bernoulliPhi_sub_le_sumSquares p (RV n u) (RV n w) hp hp1
  rw [SRV, SRV] at h
  calc
    _ = (n : ℝ) * ‖BP p (RV n u) -
        BP p (RV n w)‖ := by simp only [norm_mul, Complex.norm_natCast]
    _ ≤ (n : ℝ) * ((3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) *
        (SQ u / (n : ℝ) + SQ w / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left h hn0.le
    _ = _ := by field_simp

theorem scaled_phi_power_norm_le {ι : Type*} [Fintype ι]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hn : 2 ≤ n)
    (u w : ι → ℝ)
    (hu : ∀ i, |RV n u i| ≤ Real.pi)
    (hw : ∀ i, |RV n w i| ≤ Real.pi) :
    ‖(BP p (RV n u) *
      BP p (RV n w)) ^ (n - 1)‖ ≤
      Real.exp (-(p * (1 - p) / Real.pi ^ 2) * (SQ u + SQ w)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hs : 0 ≤ SQ u + SQ w := by
    unfold SQ
    positivity
  have hleft := bernoulliPhi_norm_le_gaussian p (RV n u) hp hp1 hu
  have hright := bernoulliPhi_norm_le_gaussian p (RV n w) hp hp1 hw
  have hprod : ‖BP p (RV n u) *
      BP p (RV n w)‖ ≤
      Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) *
        ((SQ u + SQ w) / (n : ℝ))) := by
    calc
      _ = ‖BP p (RV n u)‖ *
          ‖BP p (RV n w)‖ := norm_mul _ _
      _ ≤ Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) *
            SQ (RV n u)) *
          Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) *
            SQ (RV n w)) :=
        mul_le_mul hleft hright (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, SRV, SRV]
        congr 1
        ring
  have hratio : 1 ≤ 2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
    apply (le_div_iff₀ hn0).2
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
    linarith
  have hB : 0 ≤ (p * (1 - p) / Real.pi ^ 2) * (SQ u + SQ w) :=
    mul_nonneg (div_nonneg (mul_nonneg hp hq) (sq_nonneg _)) hs
  have hexp : ((n - 1 : ℕ) : ℝ) *
      (-(2 * p * (1 - p) / Real.pi ^ 2) *
        ((SQ u + SQ w) / (n : ℝ))) ≤
      -(p * (1 - p) / Real.pi ^ 2) * (SQ u + SQ w) := by
    have hmul := mul_le_mul_of_nonneg_right hratio hB
    calc
      _ = -(2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
          (p * (1 - p) / Real.pi ^ 2 * (SQ u + SQ w))) := by ring
      _ ≤ -(1 * (p * (1 - p) / Real.pi ^ 2 * (SQ u + SQ w))) :=
        neg_le_neg hmul
      _ = _ := by ring
  calc
    _ = ‖BP p (RV n u) *
        BP p (RV n w)‖ ^ (n - 1) := norm_pow _ _
    _ ≤ (Real.exp (-(2 * p * (1 - p) / Real.pi ^ 2) *
        ((SQ u + SQ w) / (n : ℝ)))) ^ (n - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hprod _
    _ = Real.exp (((n - 1 : ℕ) : ℝ) *
        (-(2 * p * (1 - p) / Real.pi ^ 2) *
          ((SQ u + SQ w) / (n : ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hexp

theorem scaledFourierIntegrand_norm_le {ι : Type*} [Fintype ι]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hn : 2 ≤ n)
    (z : (ι → ℝ) × (ι → ℝ)) :
    ‖SF p n z‖ ≤
      (3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) ^ 2 *
        (SQ z.1 + SQ z.2) ^ 2 *
          Real.exp (-(p * (1 - p) / Real.pi ^ 2) *
            (SQ z.1 + SQ z.2)) := by
  classical
  by_cases hz : z ∈ RD ι n
  · rw [SF, Set.indicator_of_mem hz, RS,
      norm_mul, norm_pow ((n : ℂ) * (BP p (RV n z.1) -
        BP p (RV n z.2))) 2]
    have hpow := scaled_phi_power_norm_le p hp hp1 n hn z.1 z.2 hz.1 hz.2
    have hdiff := scaled_phi_difference_norm_le p hp hp1 n (by omega) z.1 z.2
    calc
      _ ≤ Real.exp (-(p * (1 - p) / Real.pi ^ 2) * (SQ z.1 + SQ z.2)) *
          ((3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) *
            (SQ z.1 + SQ z.2)) ^ 2 :=
        mul_le_mul hpow (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
          (sq_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  · rw [SF, Set.indicator_of_notMem hz, norm_zero]
    positivity

end OpenMath.Glasby

end

section

noncomputable section

namespace OpenMath.Glasby

open scoped BigOperators Topology
open Filter Asymptotics

theorem exp_I_cubic_global (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I +
      (t : ℂ) ^ 2 / 2‖ ≤ 4 * |t| ^ 3 := by
  by_cases ht : |t| ≤ 1
  · exact (exp_I_cubic_local t ht).trans (by nlinarith [pow_nonneg (abs_nonneg t) 3])
  · have hlarge : 1 ≤ |t| := (lt_of_not_ge ht).le
    have hnorm : ‖(t : ℂ) ^ 2 / 2‖ = t ^ 2 / 2 := by
      simp [norm_pow, sq_abs]
    have htriangle :
        ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I +
          (t : ℂ) ^ 2 / 2‖ ≤ 3 * t ^ 2 + t ^ 2 / 2 := by
      calc
        _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I‖ +
            ‖(t : ℂ) ^ 2 / 2‖ := norm_add_le _ _
        _ ≤ 3 * t ^ 2 + ‖(t : ℂ) ^ 2 / 2‖ :=
          add_le_add (exp_I_quadratic_global t) le_rfl
        _ = _ := by rw [hnorm]
    have hcube : t ^ 2 ≤ |t| ^ 3 := by
      have h := mul_le_mul_of_nonneg_left hlarge (sq_nonneg |t|)
      nlinarith [sq_abs t]
    exact htriangle.trans (by nlinarith [pow_nonneg (abs_nonneg t) 3])

@[simp] theorem centeredBernoulliFactor_zero (p : ℝ) :
    CB p 0 = 1 := by
  simp [CB, BF]

theorem centeredBernoulliFactor_cubic (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖CB p t - 1 +
      ((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2‖ ≤ 4 * |t| ^ 3 := by
  let x : ℝ := -p * t
  let y : ℝ := (1 - p) * t
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hx : |x| ≤ |t| := by
    dsimp [x]
    rw [abs_mul, abs_neg, abs_of_nonneg hp]
    simpa using mul_le_mul_of_nonneg_right hp1 (abs_nonneg t)
  have hy : |y| ≤ |t| := by
    dsimp [y]
    rw [abs_mul, abs_of_nonneg hq]
    simpa using mul_le_mul_of_nonneg_right (by linarith : 1 - p ≤ 1) (abs_nonneg t)
  have hRx : ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I +
      (x : ℂ) ^ 2 / 2‖ ≤ 4 * |t| ^ 3 :=
    (exp_I_cubic_global x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) hx 3) (by norm_num))
  have hRy : ‖Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I +
      (y : ℂ) ^ 2 / 2‖ ≤ 4 * |t| ^ 3 :=
    (exp_I_cubic_global y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg y) hy 3) (by norm_num))
  have hrewrite : CB p t - 1 +
      ((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 =
      ((1 - p : ℝ) : ℂ) *
        (Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I + (x : ℂ) ^ 2 / 2) +
      (p : ℂ) *
        (Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I + (y : ℂ) ^ 2 / 2) := by
    rw [centeredBernoulliFactor_eq]
    dsimp [x, y]
    push_cast
    ring
  rw [hrewrite]
  calc
    _ ≤ ‖((1 - p : ℝ) : ℂ) *
        (Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I + (x : ℂ) ^ 2 / 2)‖ +
      ‖(p : ℂ) *
        (Complex.exp ((y : ℂ) * Complex.I) - 1 - (y : ℂ) * Complex.I + (y : ℂ) ^ 2 / 2)‖ :=
      norm_add_le _ _
    _ = (1 - p) * ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I +
        (x : ℂ) ^ 2 / 2‖ + p * ‖Complex.exp ((y : ℂ) * Complex.I) - 1 -
        (y : ℂ) * Complex.I + (y : ℂ) ^ 2 / 2‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp, abs_of_nonneg hq]
    _ ≤ (1 - p) * (4 * |t| ^ 3) + p * (4 * |t| ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_left hRx hq) (mul_le_mul_of_nonneg_left hRy hp)
    _ = 4 * |t| ^ 3 := by ring

theorem centeredBernoulliFactor_second_order (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (fun t : ℝ => CB p t - 1 +
      ((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
      =o[𝓝 0] (fun t : ℝ => (t : ℂ) ^ 2) := by
  have hbig :
      (fun t : ℝ => CB p t - 1 +
        ((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)
        =O[𝓝 0] (fun t : ℝ => (t : ℂ) ^ 3) := by
    apply Asymptotics.IsBigO.of_bound 4
    filter_upwards [] with t
    simpa using centeredBernoulliFactor_cubic p t hp hp1
  have hsmall : (fun t : ℝ => (t : ℂ) ^ 3) =o[𝓝 0] (fun t : ℝ => (t : ℂ) ^ 2) :=
    (isLittleO_pow_pow (𝕜 := ℂ) (by decide : 2 < 3)).comp_tendsto
      (Complex.continuous_ofReal.tendsto 0)
  exact hbig.trans_isLittleO hsmall

theorem tendsto_nat_mul_prod_sub_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ → ℂ) (a : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1))
    (ha : ∀ i ∈ s, Tendsto (fun n : ℕ => (n : ℂ) * (f i n - 1)) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ => (n : ℂ) * ((∏ i ∈ s, f i n) - 1)) atTop (𝓝 (∑ i ∈ s, a i)) := by
  revert hf ha
  induction s using Finset.induction_on with
  | empty =>
    intro hf ha
    simp
  | @insert b s hb ih =>
    intro hf ha
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hp : Tendsto (fun n : ℕ => ∏ i ∈ s, f i n) atTop (𝓝 1) := by
      simpa using tendsto_finsetProd s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h := ((ha b (Finset.mem_insert_self b s)).mul hp).add hs
    convert h using 1
    · ext n
      rw [Finset.prod_insert hb]
      ring
    · simp [Finset.sum_insert, hb]

end OpenMath.Glasby

end

end

section

noncomputable section

namespace OpenMath.Glasby

open scoped BigOperators

def BQ {ι : Type*} [Fintype ι] (p : ℝ) (θ : ι → ℝ) : ℝ :=
  p * (1 - p) * (SQ θ + (∑ i, θ i) ^ 2)

@[simp] theorem bernoulliQuadratic_zero {ι : Type*} [Fintype ι] (p : ℝ) :
    BQ p (0 : ι → ℝ) = 0 := by
  simp [BQ, SQ]

theorem bernoulliQuadratic_nonneg {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ BQ p θ := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hs : 0 ≤ SQ θ := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  unfold BQ
  positivity

theorem bernoulliQuadratic_lower {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (1 - p) * SQ θ ≤ BQ p θ := by
  unfold BQ
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (mul_nonneg hp (sub_nonneg.mpr hp1))

theorem bernoulliQuadratic_upper {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    BQ p θ ≤
      (p * (1 - p) * ((Fintype.card ι : ℝ) + 1)) * SQ θ := by
  have hsq : (∑ i, θ i) ^ 2 ≤ (Fintype.card ι : ℝ) * SQ θ := by
    simpa [SQ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := θ)
  unfold BQ
  calc
    _ ≤ p * (1 - p) * (SQ θ + (Fintype.card ι : ℝ) * SQ θ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq)
        (mul_nonneg hp (sub_nonneg.mpr hp1))
    _ = _ := by ring

theorem bernoulliQuadratic_pos_of_ne_zero {ι : Type*} [Fintype ι]
    (p : ℝ) (θ : ι → ℝ) (hp : 0 < p) (hp1 : p < 1) (hθ : θ ≠ 0) :
    0 < BQ p θ := by
  classical
  have hex : ∃ i, θ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hθ (funext h)
  obtain ⟨i, hi⟩ := hex
  have hs : 0 < SQ θ := by
    apply Finset.sum_pos'
    · intro j hj
      exact sq_nonneg _
    · exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  unfold BQ
  exact mul_pos (mul_pos hp (sub_pos.mpr hp1))
    (hs.trans_le (le_add_of_nonneg_right (sq_nonneg _)))

theorem continuous_bernoulliQuadratic {ι : Type*} [Fintype ι] (p : ℝ) :
    Continuous (BQ p : (ι → ℝ) → ℝ) := by
  unfold BQ SQ
  fun_prop

end OpenMath.Glasby

end

end

section

noncomputable section

namespace OpenMath.Glasby

open scoped BigOperators Topology
open Filter Asymptotics

@[simp] theorem bernoulliFactor_zero (p : ℝ) : BF p 0 = 1 := by
  unfold BF
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  push_cast
  ring

@[simp] theorem bernoulliPhi_zero {ι : Type*} [Fintype ι] (p : ℝ) :
    BP p (0 : ι → ℝ) = 1 := by
  simp [BP]

theorem continuous_centeredBernoulliFactor (p : ℝ) :
    Continuous (CB p) := by
  unfold CB BF
  fun_prop

theorem tendsto_div_sqrt_nat (u : ℝ) :
    Tendsto (fun n : ℕ => u / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds.mul h)

theorem nat_mul_div_sqrt_sq (u : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * (u / Real.sqrt (n : ℝ)) ^ 2 = u ^ 2 := by
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp [hnpos.ne']

theorem centeredBernoulliFactor_scaled_limit (p u : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      (CB p (u / Real.sqrt (n : ℝ)) - 1)) atTop
      (𝓝 (-(((p * (1 - p) : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2))) := by
  by_cases hu : u = 0
  · subst u
    simp
  let t : ℕ → ℝ := fun n => u / Real.sqrt (n : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_div_sqrt_nat u
  have herr : Tendsto (fun n : ℕ =>
      (CB p (t n) - 1 +
        ((p * (1 - p) : ℝ) : ℂ) * (t n : ℂ) ^ 2 / 2) / (t n : ℂ) ^ 2)
      atTop (𝓝 0) :=
    ((centeredBernoulliFactor_second_order p hp hp1).tendsto_div_nhds_zero).comp ht
  have hlim : Tendsto (fun n : ℕ => (u : ℂ) ^ 2 *
      ((CB p (t n) - 1 +
        ((p * (1 - p) : ℝ) : ℂ) * (t n : ℂ) ^ 2 / 2) / (t n : ℂ) ^ 2) -
        ((p * (1 - p) : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2) atTop
      (𝓝 (-(((p * (1 - p) : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2))) := by
    simpa only [mul_zero, zero_sub] using
      ((tendsto_const_nhds.mul herr).sub tendsto_const_nhds)
  apply (tendsto_congr' ?_).mpr hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have htne : t n ≠ 0 := div_ne_zero hu (Real.sqrt_pos.mpr hnpos).ne'
  have htneC : (t n : ℂ) ≠ 0 := by exact_mod_cast htne
  have hsq : (n : ℂ) * (t n : ℂ) ^ 2 = (u : ℂ) ^ 2 := by
    exact_mod_cast nat_mul_div_sqrt_sq u n hn
  change (n : ℂ) * (CB p (t n) - 1) = _
  rw [← hsq]
  field_simp [htneC]
  ring

theorem bernoulliPhases_div {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (s : ℝ) (i : Option ι) :
    BPs (fun j => u j / s) i = BPs u i / s := by
  cases i with
  | none => simp only [BPs, div_eq_mul_inv, ← Finset.sum_mul, neg_mul]
  | some i => rfl

theorem bernoulliPhi_tendsto_scaled {ι : Type*} [Fintype ι]
    (p : ℝ) (u : ι → ℝ) :
    Tendsto (fun n : ℕ => BP p (fun i => u i / Real.sqrt (n : ℝ)))
      atTop (𝓝 1) := by
  have hscale : Tendsto (fun n : ℕ => fun i => u i / Real.sqrt (n : ℝ))
      atTop (𝓝 (0 : ι → ℝ)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_div_sqrt_nat (u i))
  simpa only [Function.comp_def, bernoulliPhi_zero] using
    ((continuous_bernoulliPhi p).tendsto 0).comp hscale

theorem bernoulliPhi_scaled_sub_limit {ι : Type*} [Fintype ι]
    (p : ℝ) (u : ι → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      (BP p (fun i => u i / Real.sqrt (n : ℝ)) - 1)) atTop
      (𝓝 (-((BQ p u : ℝ) : ℂ) / 2)) := by
  classical
  let f : Option ι → ℕ → ℂ := fun i n =>
    CB p (BPs u i / Real.sqrt (n : ℝ))
  let a : Option ι → ℂ := fun i =>
    -(((p * (1 - p) : ℝ) : ℂ) * (BPs u i : ℂ) ^ 2 / 2)
  have hf : ∀ i ∈ (Finset.univ : Finset (Option ι)), Tendsto (f i) atTop (𝓝 1) := by
    intro i hi
    dsimp [f]
    simpa only [Function.comp_def, centeredBernoulliFactor_zero] using
      ((continuous_centeredBernoulliFactor p).tendsto 0).comp
        (tendsto_div_sqrt_nat (BPs u i))
  have ha : ∀ i ∈ (Finset.univ : Finset (Option ι)),
      Tendsto (fun n : ℕ => (n : ℂ) * (f i n - 1)) atTop (𝓝 (a i)) := by
    intro i hi
    exact centeredBernoulliFactor_scaled_limit p (BPs u i) hp hp1
  have hlim := tendsto_nat_mul_prod_sub_one Finset.univ f a hf ha
  have hsumSquares : (∑ i : Option ι, (BPs u i) ^ 2) =
      SQ u + (∑ i, u i) ^ 2 := by
    rw [Fintype.sum_option]
    simp only [BPs, neg_sq, SQ]
    ring
  have hsum : (∑ i : Option ι, a i) = -((BQ p u : ℝ) : ℂ) / 2 := by
    dsimp [a]
    calc
      _ = (-((p * (1 - p) : ℝ) : ℂ) / 2) *
          (∑ i : Option ι, (BPs u i : ℂ) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (-((p * (1 - p) : ℝ) : ℂ) / 2) *
          ((SQ u + (∑ i, u i) ^ 2 : ℝ) : ℂ) := by
        congr 1
        exact_mod_cast hsumSquares
      _ = _ := by
        unfold BQ
        push_cast
        ring
  rw [hsum] at hlim
  have hprod (n : ℕ) :
      BP p (fun i => u i / Real.sqrt (n : ℝ)) =
        ∏ i : Option ι, f i n := by
    rw [bernoulliPhi_eq_prod_centered]
    apply Finset.prod_congr rfl
    intro i hi
    rw [bernoulliPhases_div]
  apply (tendsto_congr' ?_).mpr hlim
  exact Eventually.of_forall (fun n => congrArg (fun z : ℂ => (n : ℂ) * (z - 1)) (hprod n))

end OpenMath.Glasby

end

end

section

noncomputable section

namespace OpenMath.Glasby

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def GI (p : ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  Real.exp (-(BQ p z.1 + BQ p z.2) / 2) *
    (BQ p z.1 - BQ p z.2) ^ 2

theorem gaussianLimitIntegrand_nonneg (p : ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    0 ≤ GI p z := by
  unfold GI
  positivity

theorem continuous_gaussianLimitIntegrand (p : ℝ) :
    Continuous (GI (ι := ι) p) := by
  unfold GI BQ SQ
  fun_prop

theorem integrable_gaussianLimitIntegrand (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    Integrable (GI (ι := ι) p) := by
  let v : ℝ := p * (1 - p)
  let K : ℝ := v * ((Fintype.card ι : ℝ) + 1)
  have hv : 0 < v := mul_pos hp (sub_pos.mpr hp1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmajor := (integrable_double_gaussianEnvelope (ι := ι) (v / 2)
    (by positivity)).const_mul (K ^ 2)
  apply hmajor.mono'
  · exact (continuous_gaussianLimitIntegrand p).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianLimitIntegrand_nonneg p z)]
    have hu0 := bernoulliQuadratic_nonneg p z.1 hp.le hp1.le
    have hw0 := bernoulliQuadratic_nonneg p z.2 hp.le hp1.le
    have hsu : 0 ≤ SQ z.1 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsw : 0 ≤ SQ z.2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hlu : v * SQ z.1 ≤ BQ p z.1 :=
      bernoulliQuadratic_lower p z.1 hp.le hp1.le
    have hlw : v * SQ z.2 ≤ BQ p z.2 :=
      bernoulliQuadratic_lower p z.2 hp.le hp1.le
    have hhu : BQ p z.1 ≤ K * SQ z.1 :=
      bernoulliQuadratic_upper p z.1 hp.le hp1.le
    have hhw : BQ p z.2 ≤ K * SQ z.2 :=
      bernoulliQuadratic_upper p z.2 hp.le hp1.le
    have hsum : BQ p z.1 + BQ p z.2 ≤
        K * (SQ z.1 + SQ z.2) := by nlinarith
    have hsq : (BQ p z.1 - BQ p z.2) ^ 2 ≤
        K ^ 2 * (SQ z.1 + SQ z.2) ^ 2 := by
      calc
        _ ≤ (BQ p z.1 + BQ p z.2) ^ 2 := by
          nlinarith [mul_nonneg hu0 hw0]
        _ ≤ (K * (SQ z.1 + SQ z.2)) ^ 2 :=
          (sq_le_sq₀ (add_nonneg hu0 hw0) (by positivity)).2 hsum
        _ = _ := by ring
    have hexp :
        Real.exp (-(BQ p z.1 + BQ p z.2) / 2) ≤
        Real.exp (-(v / 2) * (SQ z.1 + SQ z.2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      GI p z ≤
          Real.exp (-(v / 2) * (SQ z.1 + SQ z.2)) *
            (K ^ 2 * (SQ z.1 + SQ z.2) ^ 2) :=
        mul_le_mul hexp hsq (sq_nonneg _) (Real.exp_pos _).le
      _ = K ^ 2 * ((SQ z.1 + SQ z.2) ^ 2 *
          Real.exp (-(v / 2) * (SQ z.1 + SQ z.2))) := by ring

theorem gaussian_limit_integral_pos [Nonempty ι] (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    0 < ∫ z : (ι → ℝ) × (ι → ℝ), GI p z := by
  classical
  let j : ι := Classical.choice inferInstance
  let e : ι → ℝ := Pi.single j 1
  have he : e ≠ 0 := by
    intro h
    have hj := congrFun h j
    simp [e] at hj
  have hQ := bernoulliQuadratic_pos_of_ne_zero p e hp hp1 he
  apply integral_pos_of_integrable_nonneg_nonzero
    (x := ((0 : ι → ℝ), e))
    (continuous_gaussianLimitIntegrand p) (integrable_gaussianLimitIntegrand p hp hp1)
    (fun z => gaussianLimitIntegrand_nonneg p z)
  have hz : 0 < GI p ((0 : ι → ℝ), e) := by
    unfold GI
    simp only [bernoulliQuadratic_zero, zero_add, zero_sub, neg_sq]
    exact mul_pos (Real.exp_pos _) (sq_pos_of_pos hQ)
  exact hz.ne'

end OpenMath.Glasby

end

end

section

namespace OpenMath.Glasby

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} [Fintype ι]

theorem rescaledDoubleCube_measurableSet (n : ℕ) :
    MeasurableSet (RD ι n) := by
  have hleft : MeasurableSet (⋂ i : ι,
      {z : (ι → ℝ) × (ι → ℝ) | |RV n z.1 i| ≤ Real.pi}) := by
    apply MeasurableSet.iInter
    intro i
    apply IsClosed.measurableSet
    apply isClosed_le
    · unfold RV
      fun_prop
    · exact continuous_const
  have hright : MeasurableSet (⋂ i : ι,
      {z : (ι → ℝ) × (ι → ℝ) | |RV n z.2 i| ≤ Real.pi}) := by
    apply MeasurableSet.iInter
    intro i
    apply IsClosed.measurableSet
    apply isClosed_le
    · unfold RV
      fun_prop
    · exact continuous_const
  convert hleft.inter hright using 1
  ext z
  simp [RD]

theorem scaledFourierIntegrand_aestronglyMeasurable (p : ℝ) (n : ℕ) :
    AEStronglyMeasurable (SF (ι := ι) p n) := by
  have hcont : Continuous (RS (ι := ι) p n) := by
    unfold RS RV BP BF
    fun_prop
  exact hcont.aestronglyMeasurable.indicator (rescaledDoubleCube_measurableSet n)

theorem eventually_mem_rescaledDoubleCube (z : (ι → ℝ) × (ι → ℝ)) :
    ∀ᶠ n : ℕ in atTop, z ∈ RD ι n := by
  have hcoord (u : ι → ℝ) (i : ι) :
      ∀ᶠ n : ℕ in atTop, |RV n u i| ≤ Real.pi := by
    have h := (tendsto_div_sqrt_nat (u i)).abs
    have hlt := h.eventually_lt_const (show |(0 : ℝ)| < Real.pi by
      simpa using Real.pi_pos)
    exact hlt.mono fun _ hn => hn.le
  have hleft : ∀ᶠ n : ℕ in atTop, ∀ i ∈ (Finset.univ : Finset ι),
      |RV n z.1 i| ≤ Real.pi :=
    (Finset.eventually_all Finset.univ).2 (fun i _ => hcoord z.1 i)
  have hright : ∀ᶠ n : ℕ in atTop, ∀ i ∈ (Finset.univ : Finset ι),
      |RV n z.2 i| ≤ Real.pi :=
    (Finset.eventually_all Finset.univ).2 (fun i _ => hcoord z.2 i)
  filter_upwards [hleft, hright] with n hn hn'
  exact ⟨fun i => hn i (Finset.mem_univ i), fun i => hn' i (Finset.mem_univ i)⟩

theorem rawScaledDeterminantIntegrand_tendsto (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (z : (ι → ℝ) × (ι → ℝ)) :
    Tendsto (fun n : ℕ => RS p n z) atTop
      (𝓝 ((GI p z : ℂ) / 4)) := by
  have h := scaled_determinant_pointwise_limit
    (bernoulliPhi_tendsto_scaled p z.1) (bernoulliPhi_tendsto_scaled p z.2)
    (bernoulliPhi_scaled_sub_limit p z.1 hp hp1)
    (bernoulliPhi_scaled_sub_limit p z.2 hp hp1)
  have hvalue :
      Complex.exp (-((BQ p z.1 : ℝ) : ℂ) / 2 +
          -((BQ p z.2 : ℝ) : ℂ) / 2) *
        (-((BQ p z.1 : ℝ) : ℂ) / 2 -
          -((BQ p z.2 : ℝ) : ℂ) / 2) ^ 2 =
      (GI p z : ℂ) / 4 := by
    rw [show -((BQ p z.1 : ℝ) : ℂ) / 2 +
        -((BQ p z.2 : ℝ) : ℂ) / 2 =
        ((-(BQ p z.1 + BQ p z.2) / 2 : ℝ) : ℂ) by
      push_cast
      ring]
    rw [← Complex.ofReal_exp]
    unfold GI
    push_cast
    ring
  rw [hvalue] at h
  exact h

theorem scaledFourierIntegrand_tendsto (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (z : (ι → ℝ) × (ι → ℝ)) :
    Tendsto (fun n : ℕ => SF p n z) atTop
      (𝓝 ((GI p z : ℂ) / 4)) := by
  apply (tendsto_congr' ?_).mpr (rawScaledDeterminantIntegrand_tendsto p hp hp1 z)
  exact (eventually_mem_rescaledDoubleCube z).mono fun n hn => by
    simp only [SF, Set.indicator_of_mem hn]

theorem integral_scaledFourierIntegrand_tendsto (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => ∫ z : (ι → ℝ) × (ι → ℝ), SF p n z)
      atTop (𝓝 (∫ z : (ι → ℝ) × (ι → ℝ), (GI p z : ℂ) / 4)) := by
  let c : ℝ := p * (1 - p) / Real.pi ^ 2
  let K : ℝ := 3 * p * (1 - p) * ((Fintype.card ι : ℝ) + 1)
  let H : ((ι → ℝ) × (ι → ℝ)) → ℝ := fun z =>
    K ^ 2 * (SQ z.1 + SQ z.2) ^ 2 *
      Real.exp (-c * (SQ z.1 + SQ z.2))
  have hc : 0 < c := div_pos (mul_pos hp (sub_pos.mpr hp1))
    (sq_pos_of_pos Real.pi_pos)
  have hint : Integrable H := by
    have h := (integrable_double_gaussianEnvelope (ι := ι) c hc).const_mul (K ^ 2)
    simpa only [H, mul_assoc] using h
  apply tendsto_integral_filter_of_dominated_convergence H
  · exact Eventually.of_forall (scaledFourierIntegrand_aestronglyMeasurable p)
  · exact (eventually_ge_atTop (2 : ℕ)).mono fun n hn =>
      Eventually.of_forall (scaledFourierIntegrand_norm_le p hp.le hp1.le n hn)
  · exact hint
  · exact Eventually.of_forall (scaledFourierIntegrand_tendsto p hp.le hp1.le)

end OpenMath.Glasby

end

section

namespace OpenMath.Glasby

open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} [Fintype ι]

theorem integral_gaussian_limit_div_four :
    (∫ z : (ι → ℝ) × (ι → ℝ), (GI p z : ℂ) / 4) =
      (((∫ z : (ι → ℝ) × (ι → ℝ), GI p z) / 4 : ℝ) : ℂ) := by
  rw [integral_div, integral_complex_ofReal]
  push_cast
  rfl

theorem integral_scaledFourierIntegrand_re_tendsto (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ =>
      (∫ z : (ι → ℝ) × (ι → ℝ), SF p n z).re)
      atTop (𝓝 ((∫ z : (ι → ℝ) × (ι → ℝ), GI p z) / 4)) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (integral_scaledFourierIntegrand_tendsto (ι := ι) p hp hp1)
  rw [integral_gaussian_limit_div_four] at h
  simpa only [Function.comp_def, Complex.ofReal_re] using h

theorem eventually_pos_re_integral_scaledFourierIntegrand [Nonempty ι]
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop,
      0 < (∫ z : (ι → ℝ) × (ι → ℝ), SF p n z).re := by
  have hpositive : 0 <
      (∫ z : (ι → ℝ) × (ι → ℝ), GI p z) / 4 :=
    div_pos (gaussian_limit_integral_pos p hp hp1) (by norm_num)
  exact (integral_scaledFourierIntegrand_re_tendsto p hp hp1).eventually_const_lt hpositive

end OpenMath.Glasby

end

section

namespace OpenMath.Glasby

open MeasureTheory

theorem doubleCoordinate_finrank (d : ℕ) :
    Module.finrank ℝ ((Fin d → ℝ) × (Fin d → ℝ)) = 2 * d := by
  simp [Module.finrank_prod, two_mul]

theorem sqrt_pow_double_dimension (n d : ℕ) :
    (Real.sqrt (n : ℝ)) ^ (2 * d) = (n : ℝ) ^ d := by
  rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem integral_rescale_sqrt (d n : ℕ)
    (f : ((Fin d → ℝ) × (Fin d → ℝ)) → ℂ) :
    (∫ z : (Fin d → ℝ) × (Fin d → ℝ), f ((Real.sqrt (n : ℝ))⁻¹ • z)) =
      (n : ℝ) ^ d • ∫ z : (Fin d → ℝ) × (Fin d → ℝ), f z := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Fin d → ℝ)) :=
    isAddHaarMeasure_volume_pi (Fin d)
  have : Measure.IsAddHaarMeasure
      (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin d → ℝ)))
    infer_instance
  have h := Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) f (Real.sqrt_nonneg (n : ℝ))
  simpa only [doubleCoordinate_finrank, sqrt_pow_double_dimension] using h

end OpenMath.Glasby

end

section

noncomputable section

namespace OpenMath.Glasby

open MeasureTheory Set
open scoped BigOperators

def BW (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

def FC (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (-Real.pi) Real.pi)

theorem fourierCube_isCompact (d : ℕ) : IsCompact (FC d) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem integral_integer_character (k : ℤ) :
    (∫ t : ℝ in -Real.pi..Real.pi,
      Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, intervalIntegral.integral_const, Complex.real_smul]
    ring
  · rw [if_neg hk]
    have hki : (k : ℂ) * Complex.I ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have hre : (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) =
        fun t : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ)) := by
      funext t
      congr 1
      ring
    rw [hre, integral_exp_mul_complex hki]
    have hend : Complex.exp (((k : ℂ) * Complex.I) * (Real.pi : ℂ)) =
        Complex.exp (((k : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show ((k : ℂ) * Complex.I) * (Real.pi : ℂ) =
        ((k : ℂ) * (Real.pi : ℂ)) * Complex.I by ring]
      rw [show ((k : ℂ) * Complex.I) * ((-Real.pi : ℝ) : ℂ) =
        (-((k : ℂ) * (Real.pi : ℂ))) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.sin_int_mul_pi,
        neg_zero, zero_mul, add_zero]
    rw [hend, sub_self, zero_div]

theorem bernoulliFactor_pow_expansion (p t : ℝ) (n : ℕ) :
    BF p t ^ n =
      ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) *
        Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) := by
  unfold BF
  rw [add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [BW, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one, mul_pow]
  rw [← Complex.exp_nat_mul]
  push_cast
  simp only [mul_assoc]
  ring

theorem bernoulliFactor_pow_twist_expansion (p t : ℝ) (n k : ℕ) :
    BF p t ^ n *
        Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range (n + 1), (BW n p j : ℂ) *
        Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
  rw [bernoulliFactor_pow_expansion, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem integral_bernoulliFactor_pow_twist (p : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (∫ t : ℝ in -Real.pi..Real.pi,
      BF p t ^ n *
        Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * (BW n p k : ℂ) := by
  simp_rw [bernoulliFactor_pow_twist_expansion]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_integer_character]
    have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    simp [sub_eq_zero, hk', mul_comm]
  · intro j hj
    apply Continuous.intervalIntegrable
    fun_prop

theorem setIntegral_bernoulliFactor_pow_twist (p : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (∫ t : ℝ in Set.Icc (-Real.pi) Real.pi,
      BF p t ^ n *
        Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * (BW n p k : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact integral_bernoulliFactor_pow_twist p n k hk

theorem fourierCube_integral_prod (d : ℕ) (f : ℝ → ℂ) :
    (∫ θ : Fin d → ℝ in FC d, ∏ i, f (θ i)) =
      (∫ t : ℝ in Set.Icc (-Real.pi) Real.pi, f t) ^ d := by
  unfold FC
  change (∫ θ : Fin d → ℝ, ∏ i, f (θ i)
      ∂((Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict
        (Set.univ.pi (fun _ => Set.Icc (-Real.pi) Real.pi)))) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_pow]
  simp

end OpenMath.Glasby

end

end

section

noncomputable section

namespace OpenMath.Glasby

open MeasureTheory Set
open scoped BigOperators

theorem bernoulliPhi_pow_expansion (d : ℕ) (p : ℝ) (θ : Fin d → ℝ) (n : ℕ) :
    BP p θ ^ n =
      ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) *
        ∏ i : Fin d, (BF p (θ i) ^ n *
          Complex.exp (-(k : ℂ) * (θ i : ℂ) * Complex.I)) := by
  unfold BP
  rw [mul_pow, ← Finset.prod_pow, bernoulliFactor_pow_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hexp : Complex.exp ((k : ℂ) * ((-∑ i, θ i : ℝ) : ℂ) * Complex.I) =
      ∏ i : Fin d, Complex.exp (-(k : ℂ) * (θ i : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    simp [Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib, mul_neg, neg_mul]
  rw [hexp, Finset.prod_mul_distrib]
  ring

theorem integral_bernoulliPhi_pow (d n : ℕ) (p : ℝ) :
    (∫ θ : Fin d → ℝ in FC d, BP p θ ^ n) =
      (2 * Real.pi : ℂ) ^ d *
        ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) ^ (d + 1) := by
  have hexpand :
      (∫ θ : Fin d → ℝ in FC d, BP p θ ^ n) =
        ∫ θ : Fin d → ℝ in FC d,
          ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) *
            ∏ i : Fin d, (BF p (θ i) ^ n *
              Complex.exp (-(k : ℂ) * (θ i : ℂ) * Complex.I)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun θ => bernoulliPhi_pow_expansion d p θ n)
  rw [hexpand, integral_finsetSum]
  · calc
      (∑ k ∈ Finset.range (n + 1),
          ∫ θ : Fin d → ℝ in FC d, (BW n p k : ℂ) *
            ∏ i : Fin d, (BF p (θ i) ^ n *
              Complex.exp (-(k : ℂ) * (θ i : ℂ) * Complex.I))) =
          ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) *
            ((2 * Real.pi : ℂ) * (BW n p k : ℂ)) ^ d := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [integral_const_mul, fourierCube_integral_prod d
            (fun t : ℝ => BF p t ^ n *
              Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I)),
          setIntegral_bernoulliFactor_pow_twist p n k
            (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      _ = (2 * Real.pi : ℂ) ^ d *
          ∑ k ∈ Finset.range (n + 1), (BW n p k : ℂ) ^ (d + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [mul_pow, pow_succ]
        ring
  · intro k hk
    have hcont : Continuous (fun θ : Fin d → ℝ => (BW n p k : ℂ) *
        ∏ i : Fin d, (BF p (θ i) ^ n *
          Complex.exp (-(k : ℂ) * (θ i : ℂ) * Complex.I))) := by
      unfold BF
      fun_prop
    exact hcont.continuousOn.integrableOn_compact (fourierCube_isCompact d)

theorem binomialWeight_normalized (n k : ℕ) (a : ℝ)
    (ha : 0 < a) (hk : k ≤ n) :
    BW n (a / (1 + a)) k =
      ((n.choose k : ℝ) * a ^ k) / (1 + a) ^ n := by
  have hb : 1 + a ≠ 0 := by linarith
  have hs : 1 - a / (1 + a) = 1 / (1 + a) := by
    field_simp
    ring
  unfold BW
  rw [hs, div_pow, div_pow, one_pow]
  have hden : (1 + a) ^ k * (1 + a) ^ (n - k) = (1 + a) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← hden]
  field_simp [hb]

theorem sum_binomialWeight_pow (d n : ℕ) (a : ℝ) (ha : 0 < a) :
    (∑ k ∈ Finset.range (n + 1), BW n (a / (1 + a)) k ^ (d + 1)) =
      DN (d + 1) a n / (1 + a) ^ ((d + 1) * n) := by
  calc
    _ = ∑ k ∈ Finset.range (n + 1),
        term n (d + 1) a k / (1 + a) ^ ((d + 1) * n) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [binomialWeight_normalized n k a ha
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), div_pow, ← pow_mul,
        Nat.mul_comm n (d + 1)]
      rfl
    _ = DN (d + 1) a n / (1 + a) ^ ((d + 1) * n) := by
      rw [← Finset.sum_div]
      rfl

theorem denominator_fourier_identity (d n : ℕ) (a : ℝ) (ha : 0 < a) :
    ((DN (d + 1) a n / (1 + a) ^ ((d + 1) * n) : ℝ) : ℂ) =
      (∫ θ : Fin d → ℝ in FC d,
        BP (a / (1 + a)) θ ^ n) / (2 * Real.pi : ℂ) ^ d := by
  have hs : (∑ k ∈ Finset.range (n + 1),
      (BW n (a / (1 + a)) k : ℂ) ^ (d + 1)) =
      ((DN (d + 1) a n / (1 + a) ^ ((d + 1) * n) : ℝ) : ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_binomialWeight_pow d n a ha)
    simpa using h
  have hi := integral_bernoulliPhi_pow d n (a / (1 + a))
  rw [hs] at hi
  have hpi : (2 * Real.pi : ℂ) ^ d ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast Real.two_pi_pos.ne'
  apply (eq_div_iff hpi).2
  simpa only [mul_comm] using hi.symm

end OpenMath.Glasby

end

end

section

noncomputable section

namespace OpenMath.Glasby

open MeasureTheory Set

def UD {ι : Type*} [Fintype ι]
    (p : ℝ) (n : ℕ) (z : (ι → ℝ) × (ι → ℝ)) : ℂ :=
  (BP p z.1 * BP p z.2) ^ (n - 1) *
    (BP p z.1 - BP p z.2) ^ 2

def CF (d n : ℕ) (p : ℝ) :
    ((Fin d → ℝ) × (Fin d → ℝ)) → ℂ :=
  (FC d ×ˢ FC d).indicator (UD p n)

theorem RVeq {ι : Type*} (n : ℕ) (u : ι → ℝ) :
    RV n u = (Real.sqrt (n : ℝ))⁻¹ • u := by
  ext i
  simp [RV, div_eq_mul_inv, smul_eq_mul, mul_comm]

theorem rescaledDoubleCube_eq_preimage (d n : ℕ) :
    RD (Fin d) n =
      (fun z : (Fin d → ℝ) × (Fin d → ℝ) => (Real.sqrt (n : ℝ))⁻¹ • z) ⁻¹'
        (FC d ×ˢ FC d) := by
  have hc (u : Fin d → ℝ) : u ∈ FC d ↔ ∀ i, |u i| ≤ Real.pi := by
    constructor
    · intro hu i
      exact abs_le.mpr (Set.mem_Icc.mp ((Set.mem_pi.mp hu) i (Set.mem_univ i)))
    · intro hu
      exact Set.mem_pi.mpr (fun i _ => Set.mem_Icc.mpr (abs_le.mp (hu i)))
  ext z
  change ((∀ i, |RV n z.1 i| ≤ Real.pi) ∧
      (∀ i, |RV n z.2 i| ≤ Real.pi)) ↔
    ((Real.sqrt (n : ℝ))⁻¹ • z.1 ∈ FC d ∧
      (Real.sqrt (n : ℝ))⁻¹ • z.2 ∈ FC d)
  rw [hc, hc, RVeq n z.1, RVeq n z.2]

theorem scaledFourierIntegrand_eq_cube_rescale (d n : ℕ) (p : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    SF p n z = (n : ℂ) ^ 2 *
      CF d n p ((Real.sqrt (n : ℝ))⁻¹ • z) := by
  classical
  have hmem : z ∈ RD (Fin d) n ↔
      (Real.sqrt (n : ℝ))⁻¹ • z ∈ FC d ×ˢ FC d := by
    rw [rescaledDoubleCube_eq_preimage]
    rfl
  by_cases hz : z ∈ RD (Fin d) n
  · have hz' := hmem.mp hz
    rw [SF, Set.indicator_of_mem hz,
      CF, Set.indicator_of_mem hz']
    have hscale : (Real.sqrt (n : ℝ))⁻¹ • z =
        (RV n z.1, RV n z.2) := by
      rw [RVeq, RVeq]
      rfl
    rw [hscale]
    dsimp [RS, UD]
    rw [mul_pow]
    ring
  · have hz' : (Real.sqrt (n : ℝ))⁻¹ • z ∉ FC d ×ˢ FC d :=
      fun h => hz (hmem.mpr h)
    rw [SF, Set.indicator_of_notMem hz,
      CF, Set.indicator_of_notMem hz', mul_zero]

theorem integral_scaledFourierIntegrand_eq (d n : ℕ) (p : ℝ) :
    (∫ z : (Fin d → ℝ) × (Fin d → ℝ), SF p n z) =
      (n : ℂ) ^ (d + 2) *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
          (BP p z.1 * BP p z.2) ^ (n - 1) *
            (BP p z.1 - BP p z.2) ^ 2 := by
  have hS : MeasurableSet (FC d ×ˢ FC d) :=
    (fourierCube_isCompact d).measurableSet.prod (fourierCube_isCompact d).measurableSet
  calc
    _ = (n : ℂ) ^ 2 *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ),
          CF d n p ((Real.sqrt (n : ℝ))⁻¹ • z) := by
      simp_rw [scaledFourierIntegrand_eq_cube_rescale]
      rw [integral_const_mul]
    _ = (n : ℂ) ^ (d + 2) *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ), CF d n p z := by
      rw [integral_rescale_sqrt]
      simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_natCast, pow_add]
      ring
    _ = _ := by
      congr 1
      change (∫ z : (Fin d → ℝ) × (Fin d → ℝ),
          (FC d ×ˢ FC d).indicator (UD p n) z) =
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
          UD p n z
      exact integral_indicator hS

end OpenMath.Glasby

end

end

section

noncomputable section

namespace OpenMath.Glasby

open MeasureTheory Set

theorem moment_determinant_identity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (φ : α → ℂ)
    (hφ : ∀ k : ℕ, Integrable (fun x => φ x ^ k) μ) (n : ℕ) :
    (∫ x, φ x ^ n ∂μ) * (∫ x, φ x ^ (n + 2) ∂μ) -
        (∫ x, φ x ^ (n + 1) ∂μ) ^ 2 =
      (1 / 2 : ℂ) * ∫ z : α × α,
        (φ z.1 * φ z.2) ^ n * (φ z.1 - φ z.2) ^ 2 ∂μ.prod μ := by
  have hleft := (hφ (n + 2)).mul_prod (hφ n)
  have hright := (hφ n).mul_prod (hφ (n + 2))
  have hmiddle := ((hφ (n + 1)).mul_prod (hφ (n + 1))).const_mul (2 : ℂ)
  have halgebra : (fun z : α × α =>
      (φ z.1 * φ z.2) ^ n * (φ z.1 - φ z.2) ^ 2) =
      fun z => (φ z.1 ^ (n + 2) * φ z.2 ^ n + φ z.1 ^ n * φ z.2 ^ (n + 2)) -
        2 * (φ z.1 ^ (n + 1) * φ z.2 ^ (n + 1)) := by
    funext z
    simp only [mul_pow, pow_succ]
    ring
  have hsub :
      (∫ z : α × α, (φ z.1 ^ (n + 2) * φ z.2 ^ n +
        φ z.1 ^ n * φ z.2 ^ (n + 2)) -
        2 * (φ z.1 ^ (n + 1) * φ z.2 ^ (n + 1)) ∂μ.prod μ) =
      (∫ z : α × α, φ z.1 ^ (n + 2) * φ z.2 ^ n +
        φ z.1 ^ n * φ z.2 ^ (n + 2) ∂μ.prod μ) -
      ∫ z : α × α, 2 * (φ z.1 ^ (n + 1) * φ z.2 ^ (n + 1)) ∂μ.prod μ := by
    simpa only [Pi.add_apply] using integral_sub (hleft.add hright) hmiddle
  have hadd : (∫ z : α × α, φ z.1 ^ (n + 2) * φ z.2 ^ n +
        φ z.1 ^ n * φ z.2 ^ (n + 2) ∂μ.prod μ) =
      (∫ z : α × α, φ z.1 ^ (n + 2) * φ z.2 ^ n ∂μ.prod μ) +
      ∫ z : α × α, φ z.1 ^ n * φ z.2 ^ (n + 2) ∂μ.prod μ := by
    simpa only [Pi.add_apply] using integral_add hleft hright
  rw [halgebra, hsub, hadd, integral_const_mul,
    integral_prod_mul (fun x => φ x ^ (n + 2)) (fun y => φ y ^ n),
    integral_prod_mul (fun x => φ x ^ n) (fun y => φ y ^ (n + 2)),
    integral_prod_mul (fun x => φ x ^ (n + 1)) (fun y => φ y ^ (n + 1))]
  ring

theorem bernoulliPhi_pow_integrableOn (d : ℕ) (p : ℝ) (n : ℕ) :
    IntegrableOn (fun θ : Fin d → ℝ => BP p θ ^ n) (FC d) := by
  have hcont : Continuous (fun θ : Fin d → ℝ => BP p θ ^ n) := by
    unfold BP BF
    fun_prop
  exact hcont.continuousOn.integrableOn_compact (fourierCube_isCompact d)

theorem bernoulliPhi_integral_determinant (d n : ℕ) (p : ℝ) :
    (∫ θ : Fin d → ℝ in FC d, BP p θ ^ n) *
        (∫ θ : Fin d → ℝ in FC d, BP p θ ^ (n + 2)) -
        (∫ θ : Fin d → ℝ in FC d, BP p θ ^ (n + 1)) ^ 2 =
      (1 / 2 : ℂ) *
        ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
          (BP p z.1 * BP p z.2) ^ n *
            (BP p z.1 - BP p z.2) ^ 2
          ∂(volume : Measure (Fin d → ℝ)).prod volume := by
  have h := moment_determinant_identity
    ((volume : Measure (Fin d → ℝ)).restrict (FC d))
    (BP p) (fun k => bernoulliPhi_pow_integrableOn d p k) n
  rw [Measure.prod_restrict] at h
  exact h

end OpenMath.Glasby

end

end

section

noncomputable section

namespace OpenMath.Glasby

open MeasureTheory Set

def ND (l : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  DN l a n / (1 + a) ^ (l * n)

def CD (d : ℕ) (p : ℝ) (n : ℕ) : ℂ :=
  ∫ z : (Fin d → ℝ) × (Fin d → ℝ) in FC d ×ˢ FC d,
    (BP p z.1 * BP p z.2) ^ (n - 1) *
      (BP p z.1 - BP p z.2) ^ 2
    ∂(volume : Measure (Fin d → ℝ)).prod volume

theorem normalizedDenominator_pos (l : ℕ) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    0 < ND l a n := by
  exact div_pos (DP l a ha.le n) (pow_pos (by linarith) _)

theorem normalizedDenominator_fourier_determinant (d n : ℕ) (a : ℝ)
    (ha : 0 < a) (hn : 1 ≤ n) :
    ((ND (d + 1) a (n - 1) *
        ND (d + 1) a (n + 1) -
        ND (d + 1) a n ^ 2 : ℝ) : ℂ) =
      (1 / (2 * (2 * Real.pi : ℂ) ^ (2 * d))) *
        CD d (a / (1 + a)) n := by
  let p : ℝ := a / (1 + a)
  let I : ℕ → ℂ := fun k =>
    ∫ θ : Fin d → ℝ in FC d, BP p θ ^ k
  let J : ℂ := CD d p n
  have hA (k : ℕ) : (ND (d + 1) a k : ℂ) =
      I k / (2 * Real.pi : ℂ) ^ d := by
    simpa only [ND, I, p] using denominator_fourier_identity d k a ha
  have he1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have he2 : n - 1 + 2 = n + 1 := by omega
  have hdet : I (n - 1) * I (n + 1) - I n ^ 2 = (1 / 2 : ℂ) * J := by
    have h := bernoulliPhi_integral_determinant d (n - 1) p
    simpa only [I, J, CD, he1, he2] using h
  have hpow : ((2 * Real.pi : ℂ) ^ d) ^ 2 = (2 * Real.pi : ℂ) ^ (2 * d) := by
    rw [← pow_mul]
    congr 1
    omega
  change ((ND (d + 1) a (n - 1) *
        ND (d + 1) a (n + 1) -
        ND (d + 1) a n ^ 2 : ℝ) : ℂ) =
      (1 / (2 * (2 * Real.pi : ℂ) ^ (2 * d))) * J
  push_cast
  rw [hA (n - 1), hA (n + 1), hA n, div_mul_div_comm, div_pow,
    ← pow_two, ← sub_div, hdet, hpow]
  calc
    ((1 / 2 : ℂ) * J) / (2 * Real.pi : ℂ) ^ (2 * d) =
        (J / 2) / (2 * Real.pi : ℂ) ^ (2 * d) := by congr 1; ring
    _ = J / (2 * (2 * Real.pi : ℂ) ^ (2 * d)) := div_div _ _ _
    _ = (1 / (2 * (2 * Real.pi : ℂ) ^ (2 * d))) * J := by ring

theorem normalizedDenominator_fourier_determinant_re (d n : ℕ) (a : ℝ)
    (ha : 0 < a) (hn : 1 ≤ n) :
    ND (d + 1) a (n - 1) *
        ND (d + 1) a (n + 1) -
        ND (d + 1) a n ^ 2 =
      (1 / (2 * (2 * Real.pi) ^ (2 * d))) *
        (CD d (a / (1 + a)) n).re := by
  have hc : (((1 / (2 * (2 * Real.pi) ^ (2 * d)) : ℝ)) : ℂ) =
      1 / (2 * (2 * Real.pi : ℂ) ^ (2 * d)) := by
    push_cast
    rfl
  have h := normalizedDenominator_fourier_determinant d n a ha hn
  rw [← hc] at h
  have hre := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hre

theorem denominator_determinant_eq_normalized (l n : ℕ) (a : ℝ)
    (ha : 0 < a) (hn : 1 ≤ n) :
    DN l a (n - 1) * DN l a (n + 1) - DN l a n ^ 2 =
      (1 + a) ^ (2 * l * n) *
        (ND l a (n - 1) * ND l a (n + 1) -
          ND l a n ^ 2) := by
  have hb : 1 + a ≠ 0 := by linarith
  have hD (k : ℕ) : DN l a k =
      ND l a k * (1 + a) ^ (l * k) := by
    exact (div_mul_cancel₀ (DN l a k) (pow_ne_zero _ hb)).symm
  have he : (n - 1) + (n + 1) = 2 * n := by omega
  have hexp : l * (n - 1) + l * (n + 1) = 2 * l * n := by
    calc
      _ = l * ((n - 1) + (n + 1)) := by ring
      _ = l * (2 * n) := by rw [he]
      _ = _ := by ring
  have hprod : (1 + a) ^ (l * (n - 1)) * (1 + a) ^ (l * (n + 1)) =
      (1 + a) ^ (2 * l * n) := by rw [← pow_add, hexp]
  have hsq : ((1 + a) ^ (l * n)) ^ 2 = (1 + a) ^ (2 * l * n) := by
    rw [← pow_mul]
    congr 1
    ring
  rw [hD (n - 1), hD (n + 1), hD n]
  calc
    _ = (ND l a (n - 1) * ND l a (n + 1)) *
        ((1 + a) ^ (l * (n - 1)) * (1 + a) ^ (l * (n + 1))) -
        ND l a n ^ 2 * ((1 + a) ^ (l * n)) ^ 2 := by ring
    _ = _ := by rw [hprod, hsq]; ring

theorem denominator_strict_logConvex_of_normalized (l n : ℕ) (a : ℝ)
    (ha : 0 < a) (hn : 1 ≤ n)
    (hpos : 0 < ND l a (n - 1) * ND l a (n + 1) -
      ND l a n ^ 2) :
    DN l a n ^ 2 < DN l a (n - 1) * DN l a (n + 1) := by
  have h := mul_pos (pow_pos (show 0 < 1 + a by linarith) (2 * l * n)) hpos
  rw [← denominator_determinant_eq_normalized l n a ha hn] at h
  exact sub_pos.mp h

theorem denominator_strict_logConvex_of_cube_integral_re_pos (d n : ℕ) (a : ℝ)
    (ha : 0 < a) (hn : 1 ≤ n)
    (hpos : 0 < (CD d (a / (1 + a)) n).re) :
    DN (d + 1) a n ^ 2 <
      DN (d + 1) a (n - 1) * DN (d + 1) a (n + 1) := by
  apply denominator_strict_logConvex_of_normalized (d + 1) n a ha hn
  rw [normalizedDenominator_fourier_determinant_re d n a ha hn]
  exact mul_pos (by positivity) hpos

end OpenMath.Glasby

end

end

section

namespace OpenMath.Glasby

open Filter MeasureTheory
open scoped Topology

theorem cubeDeterminantIntegral_re_pos_of_scaled_integral_re_pos
    (d n : ℕ) (p : ℝ) (hn : 1 ≤ n)
    (hpos : 0 < (∫ z : (Fin d → ℝ) × (Fin d → ℝ),
      SF p n z).re) :
    0 < (CD d p n).re := by
  have hscale :
      (∫ z : (Fin d → ℝ) × (Fin d → ℝ), SF p n z) =
        (((n : ℝ) ^ (d + 2) : ℝ) : ℂ) * CD d p n := by
    simpa only [Measure.volume_eq_prod, Complex.ofReal_pow, Complex.ofReal_natCast,
      CD] using integral_scaledFourierIntegrand_eq d n p
  have hre := congrArg Complex.re hscale
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply (mul_pos_iff_of_pos_left (pow_pos hn0 (d + 2))).mp
  rwa [← hre]

theorem denominator_eventually_strict_logConvex_succ
    (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      DN (d + 1) a n ^ 2 <
        DN (d + 1) a (n - 1) * DN (d + 1) a (n + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hp : 0 < a / (1 + a) := div_pos ha (by linarith)
  have hp1 : a / (1 + a) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hsign := eventually_pos_re_integral_scaledFourierIntegrand
    (ι := Fin d) (a / (1 + a)) hp hp1
  filter_upwards [hsign, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  exact denominator_strict_logConvex_of_cube_integral_re_pos d n a ha hn1
    (cubeDeterminantIntegral_re_pos_of_scaled_integral_re_pos
      d n (a / (1 + a)) hn1 hn)

theorem denominator_eventually_strict_logConvex
    (l : ℕ) (hl : 2 ≤ l) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      DN l a n ^ 2 <
        DN l a (n - 1) * DN l a (n + 1) := by
  have hl' : l - 1 + 1 = l := by omega
  simpa only [hl'] using
    denominator_eventually_strict_logConvex_succ (l - 1) (by omega) a ha

theorem denominator_eventually_logConvex
    (l : ℕ) (hl : 2 ≤ l) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      DN l a n ^ 2 ≤
        DN l a (n - 1) * DN l a (n + 1) :=
  (denominator_eventually_strict_logConvex l hl a ha).mono fun _ hn => hn.le

theorem denominator_strict_logConvex_from
    (l : ℕ) (hl : 2 ≤ l) (a : ℝ) (ha : 0 < a) :
    ∃ R : ℕ, ∀ n : ℕ, R ≤ n →
      DN l a n ^ 2 <
        DN l a (n - 1) * DN l a (n + 1) := by
  exact eventually_atTop.1 (denominator_eventually_strict_logConvex l hl a ha)

end OpenMath.Glasby

end

section

namespace OpenMath.Glasby

theorem byun_poznanovic_conjecture_b : ConjectureB := by
  exact conjectureB_of_eventual_denominator_logConvex
    (fun l hl a ha => denominator_eventually_logConvex l hl a ha)

theorem powered_binomial_ratio_eventual_logConcavity
    (l : ℕ) (hl : 1 ≤ l) (a : ℝ) (ha : 0 < a) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ r : ℕ, 1 ≤ r → r < m →
      ratio m l a (r - 1) * ratio m l a (r + 1) ≤ ratio m l a r ^ 2 := by
  obtain ⟨M, hM⟩ := byun_poznanovic_conjecture_b l hl a ha
  refine ⟨M, fun m hm r hr1 hrm => ?_⟩
  exact hM m hm (by omega) r hr1 hrm

end OpenMath.Glasby

end

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1.H2 := by
  intro l hl a ha
  obtain ⟨M, hM⟩ := OpenMath.Glasby.byun_poznanovic_conjecture_b l hl a ha
  rw [Filter.eventually_atTop]
  refine ⟨max M 1, fun m hm => ?_⟩
  intro i hi him
  exact hM m (le_of_max_le_left hm) (le_of_max_le_right hm) i hi him
