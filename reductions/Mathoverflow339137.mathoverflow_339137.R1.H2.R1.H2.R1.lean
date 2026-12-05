-- Credit: @devallibus
import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1
import Mathlib

-- Reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1 of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Further reduction of the gap case: divisible trinomials, even middle coefficients, and degree 7

The step asks: for normalized monic non-palindromic factors `P`, `Q` (nonnegative coefficients,
constant terms `1`, `7 ≤ deg P < deg Q`) whose product is a `0, 1` polynomial with a zero
coefficient below its degree, `P` is a `0, 1` polynomial.

`main` proves, with no hypothesis:

* **Arbitrary-degree divisible trinomials**: for any `d ≥ 2`, `1 ≤ k < d` with `k ∣ d` or
  `d - k ∣ d`, and `0 < b < 1`, the trinomial `1 + b x^k + x^d` has no monic nonnegative cofactor
  making a `0, 1` product (for `k ∣ d`, induction on `m` shows `0 < Q_(m k) ≤ 1` for all `m k < d`,
  contradicting `b * Q_(d - k) = 0` at degree `d`; `d - k ∣ d` follows by reversal);
* **Arbitrary even-degree middle coefficient**: for any `m ≥ 1` with `deg P = 2 m`, if
  `P_0, ..., P_(m - 1)` lie in `{0, 1}` then so does `P_m`;
* **Degree `7`**: coefficient algebra on the coefficients `1, ..., 13` of `P * Q`, with reversal
  symmetry, proves unconditionally that `P_1` and `P_6` lie in `{0, 1}` (closing all five
  non-trivial support branches up to degree `11`), that a non-binary `P_2` (or `P_5`) forces
  `P` (or its reversal) into the two-parameter even-support family `1 + a x^2 + b x^4 + x^7`
  (`0 < a < 1`, `0 ≤ b < 1`), and that once `P_1, P_2, P_5, P_6 ∈ {0, 1}`, a non-binary `P_3`
  (or `P_4`) closes `1 + b x^3 + x^5 + x^7` at degree `13` and forces `P` (or its reversal) to be
  the trinomial `1 + b x^3 + x^7` (`0 < b < 1`).

What is left:

* `H1`: the degree-7 trinomial `1 + b x^3 + x^7` (`0 < b < 1`);
* `H2`: the degree-7 even-support family `1 + a x^2 + b x^4 + x^7` (`0 < a < 1`, `0 ≤ b < 1`);
* `H3`: non-palindromic pairs with `8 ≤ deg P < deg Q` where `P` is not a divisible trinomial.
-/

open Polynomial Finset

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1

open Mathoverflow339137

/-- The degree-7 trinomial family `1 + b x^3 + x^7`, `0 < b < 1`: with a monic nonnegative
cofactor (constant term `1`, degree above `7`) the product is never a `0, 1` polynomial with a
zero coefficient below its degree. -/
def H1 : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∀ Q : ℝ[X], Q.Monic → (∀ n, 0 ≤ Q.coeff n) → Q.coeff 0 = 1 →
    7 < Q.natDegree → IsZeroOne ((1 + C b * X ^ 3 + X ^ 7) * Q) →
    (∃ k < ((1 + C b * X ^ 3 + X ^ 7) * Q).natDegree,
      ((1 + C b * X ^ 3 + X ^ 7) * Q).coeff k = 0) → False

/-- The degree-7 even-support family `1 + a x^2 + b x^4 + x^7`, `0 < a < 1`, `0 ≤ b < 1`: with a
monic nonnegative cofactor (constant term `1`, degree above `7`) the product is never a `0, 1`
polynomial with a zero coefficient below its degree. -/
def H2 : Prop :=
  ∀ a b : ℝ, 0 < a → a < 1 → 0 ≤ b → b < 1 → ∀ Q : ℝ[X], Q.Monic → (∀ n, 0 ≤ Q.coeff n) →
    Q.coeff 0 = 1 → 7 < Q.natDegree → IsZeroOne ((1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 7) * Q) →
    (∃ k < ((1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 7) * Q).natDegree,
      ((1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 7) * Q).coeff k = 0) → False

/-- The remaining open core: non-palindromic normalized pairs with `8 ≤ deg P < deg Q` whose
smaller factor is not a divisible trinomial `1 + b x^k + x^d` (`k ∣ d` or `d - k ∣ d`). -/
def H3 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 8 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ k, 1 ≤ k → k < P.natDegree → (k ∣ P.natDegree ∨ P.natDegree - k ∣ P.natDegree) →
      ∀ b : ℝ, 0 < b → b < 1 → P ≠ 1 + C b * X ^ k + X ^ P.natDegree) →
    IsZeroOne P

-- Arbitrary-degree divisible trinomials

/-- Coefficient of `(1 + b x^k + x^d) * Q` at index `n < d` with `k ≤ n`. -/
lemma trinomial_coeff_mid {k d n : ℕ} (b : ℝ) (Q : ℝ[X]) (hkn : k ≤ n) (hnd : n < d) :
    ((1 + C b * X ^ k + X ^ d) * Q).coeff n = Q.coeff n + b * Q.coeff (n - k) := by
  have h1 : ¬ d ≤ n := by omega
  simp [add_mul, mul_assoc, coeff_X_pow_mul', hkn, h1]

/-- Coefficient of `(1 + b x^k + x^d) * Q` at index `d` when `k ≤ d`. -/
lemma trinomial_coeff_top {k d : ℕ} (b : ℝ) (Q : ℝ[X]) (hkd : k ≤ d) :
    ((1 + C b * X ^ k + X ^ d) * Q).coeff d = Q.coeff d + b * Q.coeff (d - k) + Q.coeff 0 := by
  simp [add_mul, mul_assoc, coeff_X_pow_mul', hkd]

/-- No divisible trinomial `1 + b x^k + x^d` (`1 ≤ k < d`, `k ∣ d`, `0 < b < 1`) has a nonnegative
cofactor `Q` with `Q_0 = 1` making a `0, 1` product. -/
lemma trinomial_dvd_false {k d : ℕ} {b : ℝ} (hk1 : 1 ≤ k) (hkd : k < d) (hdvd : k ∣ d)
    (hb0 : 0 < b) (hb1 : b < 1) {Q : ℝ[X]} (hq : ∀ n, 0 ≤ Q.coeff n) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, ((1 + C b * X ^ k + X ^ d) * Q).coeff n = 0 ∨
      ((1 + C b * X ^ k + X ^ d) * Q).coeff n = 1) : False := by
  have htop := hR d
  rw [trinomial_coeff_top b Q hkd.le, hq0] at htop
  have hqd := hq d
  have hqdk := hq (d - k)
  have hbq : b * Q.coeff (d - k) = 0 := by
    have := mul_nonneg hb0.le hqdk
    rcases htop with h | h <;> linarith
  have hqdk0 : Q.coeff (d - k) = 0 := (mul_eq_zero.mp hbq).resolve_left hb0.ne'
  have hstep : ∀ m : ℕ, m * k < d → 0 < Q.coeff (m * k) ∧ Q.coeff (m * k) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [hq0]
    | succ m ih =>
      intro hlt
      have hm : m * k < d := by nlinarith
      obtain ⟨hpos, hle1⟩ := ih hm
      have hkn : k ≤ (m + 1) * k := by nlinarith
      have hr := hR ((m + 1) * k)
      rw [trinomial_coeff_mid b Q hkn hlt] at hr
      have hsub : (m + 1) * k - k = m * k := by
        have : (m + 1) * k = m * k + k := by ring
        omega
      rw [hsub] at hr
      have hbp : 0 < b * Q.coeff (m * k) := mul_pos hb0 hpos
      have hblt : b * Q.coeff (m * k) < 1 := by
        calc b * Q.coeff (m * k) ≤ b * 1 := mul_le_mul_of_nonneg_left hle1 hb0.le
          _ = b := mul_one b
          _ < 1 := hb1
      have hqn := hq ((m + 1) * k)
      have heq1 : Q.coeff ((m + 1) * k) + b * Q.coeff (m * k) = 1 := by
        rcases hr with h | h
        · linarith
        · exact h
      exact ⟨by linarith, by linarith⟩
  obtain ⟨q, hqeq⟩ := hdvd
  have hq2 : 2 ≤ q := by
    by_contra hlt
    push Not at hlt
    have h1 : q ≤ 1 := by omega
    nlinarith
  have hmul : (q - 1) * k = d - k := by
    have h1 : (q - 1) * k + k = d := by
      calc (q - 1) * k + k = (q - 1 + 1) * k := by ring
        _ = q * k := by rw [Nat.sub_add_cancel (by omega)]
        _ = k * q := Nat.mul_comm q k
        _ = d := hqeq.symm
    omega
  have hlt : (q - 1) * k < d := by omega
  have hpos := (hstep (q - 1) hlt).1
  rw [hmul, hqdk0] at hpos
  linarith

/-- Reversal of a trinomial `1 + b x^k + x^d` (`1 ≤ k < d`) is `1 + b x^(d - k) + x^d`. -/
lemma trinomial_reverse {k d : ℕ} {b : ℝ} (hk1 : 1 ≤ k) (hkd : k < d) :
    (1 + C b * X ^ k + X ^ d).reverse = 1 + C b * X ^ (d - k) + X ^ d := by
  set P : ℝ[X] := 1 + C b * X ^ k + X ^ d
  have hcoeff : ∀ n, P.coeff n =
      (if n = 0 then 1 else 0) + (if n = k then b else 0) + (if n = d then 1 else 0) := by
    intro n
    simp [P, coeff_one, coeff_X_pow]
  have hp0 : P.coeff 0 = 1 := by
    rw [hcoeff 0]
    have a1 : (0 : ℕ) ≠ k := by omega
    have a2 : (0 : ℕ) ≠ d := by omega
    simp [a1, a2]
  have hpd : P.coeff d = 1 := by
    rw [hcoeff d]
    have a1 : d ≠ 0 := by omega
    have a2 : d ≠ k := by omega
    simp [a1, a2]
  have hdeg : P.natDegree = d := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [hcoeff n]
      have a1 : n ≠ 0 := by omega
      have a2 : n ≠ k := by omega
      have a3 : n ≠ d := by omega
      simp [a1, a2, a3]
    · exact le_natDegree_of_ne_zero (by rw [hpd]; norm_num)
  have hmonic : P.Monic := by
    show P.leadingCoeff = 1
    rw [leadingCoeff, hdeg, hpd]
  obtain ⟨-, -, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hmonic hp0
  ext n
  rcases Nat.lt_or_ge d n with hgt | hle
  · have hr0 : P.reverse.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hr0]
    have a1 : n ≠ 0 := by omega
    have a2 : n ≠ d - k := by omega
    have a3 : n ≠ d := by omega
    simp [coeff_one, coeff_X_pow, a1, a2, a3]
  · rw [hcr n (by omega), hdeg, hcoeff (d - n)]
    simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    have e1 : (d - n = 0) ↔ (n = d) := by omega
    have e2 : (d - n = k) ↔ (n = d - k) := by omega
    have e3 : (d - n = d) ↔ (n = 0) := by omega
    simp only [e1, e2, e3]
    ring

/-- No trinomial `1 + b x^k + x^d` with `d - k ∣ d` (`1 ≤ k < d`, `0 < b < 1`) has a monic
nonnegative cofactor `Q` with `Q_0 = 1` making a `0, 1` product. -/
lemma trinomial_rev_dvd_false {k d : ℕ} {b : ℝ} (hk1 : 1 ≤ k) (hkd : k < d) (hdvd : d - k ∣ d)
    (hb0 : 0 < b) (hb1 : b < 1) {Q : ℝ[X]} (hQ : Q.Monic) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, ((1 + C b * X ^ k + X ^ d) * Q).coeff n = 0 ∨
      ((1 + C b * X ^ k + X ^ d) * Q).coeff n = 1) : False := by
  obtain ⟨-, hqr0, -, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
  have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
  have hRr : ∀ n, ((1 + C b * X ^ (d - k) + X ^ d) * Q.reverse).coeff n = 0 ∨
      ((1 + C b * X ^ (d - k) + X ^ d) * Q.reverse).coeff n = 1 := by
    intro n
    rw [← trinomial_reverse hk1 hkd, ← reverse_mul_of_domain, coeff_reverse]
    exact hR _
  exact trinomial_dvd_false (by omega) (by omega) hdvd hb0 hb1 hqr hqr0 hRr

-- Arbitrary even-degree middle coefficient

/-- For any even degree `2 m`, if `P_0, ..., P_(m - 1)` lie in `{0, 1}` then so does `P_m`. -/
lemma even_middle_zo {m : ℕ} (hm : 1 ≤ m) {P Q : ℝ[X]} (hP : P.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hd : P.natDegree = 2 * m) (hlow : ∀ i < m, P.coeff i = 0 ∨ P.coeff i = 1) :
    P.coeff m = 0 ∨ P.coeff m = 1 := by
  have hqlow : ∀ j < m, Q.coeff j = 0 ∨ Q.coeff j = 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hjm
      have hmem : ((0 : ℕ), j) ∈ antidiagonal j := mem_antidiagonal.mpr (zero_add j)
      have hsplit := Finset.add_sum_erase (antidiagonal j)
        (fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2) hmem
      obtain ⟨s, hs⟩ : ∃ s : ℕ,
          ∑ x ∈ (antidiagonal j).erase (0, j), P.coeff x.1 * Q.coeff x.2 = s := by
        apply OMA.R_Mathoverflow339137_mathoverflow_339137_R1.sum_nat
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := mem_antidiagonal.mp hx1.2
        have hne : x.1 ≠ 0 := by
          intro h0
          apply hx1.1
          exact Prod.ext h0 (by show x.2 = j; omega)
        have hlt1 : x.1 < m := by omega
        have hlt2 : x.2 < j := by omega
        rcases hlow x.1 hlt1 with h1 | h1 <;> rcases ih x.2 hlt2 (by omega) with h2 | h2
        exacts [⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩,
          ⟨1, by simp [h1, h2]⟩]
      have hrj := hR j
      rw [coeff_mul, ← hsplit, hs] at hrj
      simp only [hp0, one_mul] at hrj
      have hqj := hq j
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · subst h0; simpa using hrj
      · left
        have : (1 : ℝ) ≤ s := by exact_mod_cast hpos
        rcases hrj with h | h <;> linarith
  by_contra hne
  push Not at hne
  have hm0 : m ≠ 0 := by omega
  obtain ⟨s, hs⟩ : ∃ s : ℕ,
      ∑ x ∈ ((antidiagonal m).erase (0, m)).erase (m, 0), P.coeff x.1 * Q.coeff x.2 = s := by
    apply OMA.R_Mathoverflow339137_mathoverflow_339137_R1.sum_nat
    intro x hx
    have hx1 := Finset.mem_erase.mp hx
    have hx2 := Finset.mem_erase.mp hx1.2
    have hx3 := mem_antidiagonal.mp hx2.2
    have hne1 : x.1 ≠ 0 := by
      intro h0; apply hx2.1; exact Prod.ext h0 (by show x.2 = m; omega)
    have hne2 : x.2 ≠ 0 := by
      intro h0; apply hx1.1; exact Prod.ext (by show x.1 = m; omega) h0
    rcases hlow x.1 (by omega) with h1 | h1 <;> rcases hqlow x.2 (by omega) with h2 | h2
    exacts [⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩,
      ⟨1, by simp [h1, h2]⟩]
  have hrm := hR m
  rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.coeff_split P Q hm0, hs, hp0, hq0] at hrm
  have hpm_pos : 0 < P.coeff m := lt_of_le_of_ne (hp m) (Ne.symm hne.1)
  have hqm := hq m
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsum1 : P.coeff m + Q.coeff m = 1 := by
    rcases hrm with h | h
    · linarith
    · rcases Nat.eq_zero_or_pos s with h0 | hpos
      · rw [h0, Nat.cast_zero] at h; linarith
      · have : (1 : ℝ) ≤ s := by exact_mod_cast hpos
        linarith
  have hqm_pos : 0 < Q.coeff m := by
    by_contra hle
    push Not at hle
    have hqz : Q.coeff m = 0 := le_antisymm hle hqm
    exact hne.2 (by linarith)
  have hPm2 : P.coeff (2 * m) = 1 := by rw [← hd]; exact hP.coeff_natDegree
  have hne_pair : (2 * m, (0 : ℕ)) ≠ (m, m) := by
    intro h; have := congrArg Prod.snd h; simp only at this; omega
  have hsub : ({(2 * m, (0 : ℕ)), (m, m)} : Finset (ℕ × ℕ)) ⊆ antidiagonal (2 * m) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_antidiagonal.mpr (add_zero _)
    · exact mem_antidiagonal.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2) (fun x _ _ => mul_nonneg (hp _) (hq _))
  rw [Finset.sum_pair hne_pair, ← coeff_mul] at hle
  simp only [hPm2, hq0] at hle
  have hprod : 0 < P.coeff m * Q.coeff m := mul_pos hpm_pos hqm_pos
  rcases hR (2 * m) with h | h <;> linarith

-- Degree 7: coefficient expansions

lemma c9 (P Q : ℝ[X]) :
    (P * Q).coeff 9 = P.coeff 0 * Q.coeff 9 + P.coeff 1 * Q.coeff 8 + P.coeff 2 * Q.coeff 7 +
      P.coeff 3 * Q.coeff 6 + P.coeff 4 * Q.coeff 5 + P.coeff 5 * Q.coeff 4 +
      P.coeff 6 * Q.coeff 3 + P.coeff 7 * Q.coeff 2 + P.coeff 8 * Q.coeff 1 +
      P.coeff 9 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma c10 (P Q : ℝ[X]) :
    (P * Q).coeff 10 = P.coeff 0 * Q.coeff 10 + P.coeff 1 * Q.coeff 9 + P.coeff 2 * Q.coeff 8 +
      P.coeff 3 * Q.coeff 7 + P.coeff 4 * Q.coeff 6 + P.coeff 5 * Q.coeff 5 +
      P.coeff 6 * Q.coeff 4 + P.coeff 7 * Q.coeff 3 + P.coeff 8 * Q.coeff 2 +
      P.coeff 9 * Q.coeff 1 + P.coeff 10 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma c11 (P Q : ℝ[X]) :
    (P * Q).coeff 11 = P.coeff 0 * Q.coeff 11 + P.coeff 1 * Q.coeff 10 + P.coeff 2 * Q.coeff 9 +
      P.coeff 3 * Q.coeff 8 + P.coeff 4 * Q.coeff 7 + P.coeff 5 * Q.coeff 6 +
      P.coeff 6 * Q.coeff 5 + P.coeff 7 * Q.coeff 4 + P.coeff 8 * Q.coeff 3 +
      P.coeff 9 * Q.coeff 2 + P.coeff 10 * Q.coeff 1 + P.coeff 11 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma c13 (P Q : ℝ[X]) :
    (P * Q).coeff 13 = P.coeff 0 * Q.coeff 13 + P.coeff 1 * Q.coeff 12 + P.coeff 2 * Q.coeff 11 +
      P.coeff 3 * Q.coeff 10 + P.coeff 4 * Q.coeff 9 + P.coeff 5 * Q.coeff 8 +
      P.coeff 6 * Q.coeff 7 + P.coeff 7 * Q.coeff 6 + P.coeff 8 * Q.coeff 5 +
      P.coeff 9 * Q.coeff 4 + P.coeff 10 * Q.coeff 3 + P.coeff 11 * Q.coeff 2 +
      P.coeff 12 * Q.coeff 1 + P.coeff 13 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

-- Degree 7: algebraic helpers for seven_p1

/-- If `0 < a < 1`, `0 ≤ x`, `0 ≤ y`, `x + y < 1`, and `a x + y (1 - a) ∈ {0, 1}`, then
`x = 0` and `y = 0`. -/
lemma weighted_pair_zero {a x y : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsum : x + y < 1) (hr : a * x + y * (1 - a) = 0 ∨ a * x + y * (1 - a) = 1) :
    x = 0 ∧ y = 0 := by
  have hle : a * x + y * (1 - a) ≤ x + y := by nlinarith
  have h0 : a * x + y * (1 - a) = 0 := by
    rcases hr with h | h
    · exact h
    · linarith
  have hax : 0 ≤ a * x := mul_nonneg ha.le hx
  have hya : 0 ≤ y * (1 - a) := mul_nonneg hy (by linarith)
  have hx0 : a * x = 0 := by linarith
  have hy0 : y * (1 - a) = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hx0).resolve_left ha.ne', (mul_eq_zero.mp hy0).resolve_right (by linarith)⟩

/-- Branch B2b2 of degree 7 (`p_2 = p_5 = p_6 = 0`, `q_3 = q_4 = q_6 = q_7 = 0`): the algebra. -/
lemma seven_caseB2b2 {a q2 p3 p4 q5 q8 : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hq2 : q2 = 1 - a * (1 - a)) (hp3 : p3 = 1 - a * q2) (hp4 : p4 = 1 - p3 * (1 - a))
    (hq5 : q5 = 1 - p3 * q2 - p4 * (1 - a)) (h6 : a * q5 + p4 * q2 = 1)
    (hq8 : q8 = a - p3 * q5) : 1 < a * q8 + p4 * q5 + q2 := by
  subst hq8; subst hq5; subst hp4; subst hp3; subst hq2
  have ha_half : 1 / 2 < a := by
    by_contra hle
    push Not at hle
    have h0 : 0 ≤ (1 / 2 : ℝ) - a := by linarith
    have hid : 1 - (a * (1 - (1 - a * (1 - a * (1 - a))) * (1 - a * (1 - a)) -
        (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) * (1 - a)) +
        (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) * (1 - a * (1 - a))) =
        (64 : ℝ) * ((1 / 2 : ℝ) - a) ^ 6 +
        (320 : ℝ) * a * ((1 / 2 : ℝ) - a) ^ 5 +
        (704 : ℝ) * a ^ 2 * ((1 / 2 : ℝ) - a) ^ 4 +
        (840 : ℝ) * a ^ 3 * ((1 / 2 : ℝ) - a) ^ 3 +
        (560 : ℝ) * a ^ 4 * ((1 / 2 : ℝ) - a) ^ 2 +
        (192 : ℝ) * a ^ 5 * ((1 / 2 : ℝ) - a) +
        (25 : ℝ) * a ^ 6 := by ring
    have hpos : 0 < (64 : ℝ) * ((1 / 2 : ℝ) - a) ^ 6 +
        (320 : ℝ) * a * ((1 / 2 : ℝ) - a) ^ 5 +
        (704 : ℝ) * a ^ 2 * ((1 / 2 : ℝ) - a) ^ 4 +
        (840 : ℝ) * a ^ 3 * ((1 / 2 : ℝ) - a) ^ 3 +
        (560 : ℝ) * a ^ 4 * ((1 / 2 : ℝ) - a) ^ 2 +
        (192 : ℝ) * a ^ 5 * ((1 / 2 : ℝ) - a) +
        (25 : ℝ) * a ^ 6 := by positivity
    linarith
  have hu : 0 < a - (1 / 2 : ℝ) := by linarith
  have hv : 0 < 1 - a := by linarith
  have hid : a * (a - (1 - a * (1 - a * (1 - a))) *
      (1 - (1 - a * (1 - a * (1 - a))) * (1 - a * (1 - a)) -
        (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) * (1 - a))) +
      (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) *
      (1 - (1 - a * (1 - a * (1 - a))) * (1 - a * (1 - a)) -
        (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) * (1 - a)) +
      (1 - a * (1 - a)) - 1 =
      (9 : ℝ) * (1 - a) ^ 7 +
      (154 : ℝ) * (a - (1 / 2 : ℝ)) * (1 - a) ^ 6 +
      (832 : ℝ) * (a - (1 / 2 : ℝ)) ^ 2 * (1 - a) ^ 5 +
      (2192 : ℝ) * (a - (1 / 2 : ℝ)) ^ 3 * (1 - a) ^ 4 +
      (3232 : ℝ) * (a - (1 / 2 : ℝ)) ^ 4 * (1 - a) ^ 3 +
      (2752 : ℝ) * (a - (1 / 2 : ℝ)) ^ 5 * (1 - a) ^ 2 +
      (1280 : ℝ) * (a - (1 / 2 : ℝ)) ^ 6 * (1 - a) +
      (256 : ℝ) * (a - (1 / 2 : ℝ)) ^ 7 := by ring
  have hpos : 0 < (9 : ℝ) * (1 - a) ^ 7 +
      (154 : ℝ) * (a - (1 / 2 : ℝ)) * (1 - a) ^ 6 +
      (832 : ℝ) * (a - (1 / 2 : ℝ)) ^ 2 * (1 - a) ^ 5 +
      (2192 : ℝ) * (a - (1 / 2 : ℝ)) ^ 3 * (1 - a) ^ 4 +
      (3232 : ℝ) * (a - (1 / 2 : ℝ)) ^ 4 * (1 - a) ^ 3 +
      (2752 : ℝ) * (a - (1 / 2 : ℝ)) ^ 5 * (1 - a) ^ 2 +
      (1280 : ℝ) * (a - (1 / 2 : ℝ)) ^ 6 * (1 - a) +
      (256 : ℝ) * (a - (1 / 2 : ℝ)) ^ 7 := by positivity
  linarith

/-- Branch A2b of degree 7 (`p_3 = p_4 = p_6 = 0`, `q_2 = q_5 = q_6 = q_7 = 0`): the algebra. -/
lemma seven_caseA2b {a p2 q3 q4 p5 q8 q9 : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hp2 : p2 = 1 - a * (1 - a)) (hq3 : q3 = 1 - p2 * (1 - a)) (hq4 : q4 = 1 - a * q3)
    (hp5 : p5 = 1 - a * q4 - p2 * q3) (h6 : p2 * q4 + p5 * (1 - a) = 1)
    (hq8 : q8 = a - p5 * q3) (hq9 : q9 = 1 - a * q8 - p5 * q4) :
    1 < p2 * q9 + q4 := by
  subst hq9; subst hq8; subst hp5; subst hq4; subst hq3; subst hp2
  have ha_half : a < 1 / 2 := by
    by_contra hge
    push Not at hge
    have hu : 0 ≤ a - (1 / 2 : ℝ) := by linarith
    have hv : 0 < 1 - a := by linarith
    have hid : 1 - ((1 - a * (1 - a)) * (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) +
        (1 - a * (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) -
          (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - a))) * (1 - a)) =
        (25 : ℝ) * (1 - a) ^ 6 +
        (192 : ℝ) * (a - (1 / 2 : ℝ)) * (1 - a) ^ 5 +
        (560 : ℝ) * (a - (1 / 2 : ℝ)) ^ 2 * (1 - a) ^ 4 +
        (840 : ℝ) * (a - (1 / 2 : ℝ)) ^ 3 * (1 - a) ^ 3 +
        (704 : ℝ) * (a - (1 / 2 : ℝ)) ^ 4 * (1 - a) ^ 2 +
        (320 : ℝ) * (a - (1 / 2 : ℝ)) ^ 5 * (1 - a) +
        (64 : ℝ) * (a - (1 / 2 : ℝ)) ^ 6 := by ring
    have hpos : 0 < (25 : ℝ) * (1 - a) ^ 6 +
        (192 : ℝ) * (a - (1 / 2 : ℝ)) * (1 - a) ^ 5 +
        (560 : ℝ) * (a - (1 / 2 : ℝ)) ^ 2 * (1 - a) ^ 4 +
        (840 : ℝ) * (a - (1 / 2 : ℝ)) ^ 3 * (1 - a) ^ 3 +
        (704 : ℝ) * (a - (1 / 2 : ℝ)) ^ 4 * (1 - a) ^ 2 +
        (320 : ℝ) * (a - (1 / 2 : ℝ)) ^ 5 * (1 - a) +
        (64 : ℝ) * (a - (1 / 2 : ℝ)) ^ 6 := by positivity
    linarith
  have hv : 0 < (1 / 2 : ℝ) - a := by linarith
  have hid : (1 - a * (1 - a)) * (1 - a * (a -
        (1 - a * (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) -
          (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - a))) *
          (1 - (1 - a * (1 - a)) * (1 - a))) -
      (1 - a * (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) -
        (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - a))) *
        (1 - a * (1 - (1 - a * (1 - a)) * (1 - a)))) +
      (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) - 1 =
      a * ((1536 : ℝ) * ((1 / 2 : ℝ) - a) ^ 9 +
        (12288 : ℝ) * a * ((1 / 2 : ℝ) - a) ^ 8 +
        (42112 : ℝ) * a ^ 2 * ((1 / 2 : ℝ) - a) ^ 7 +
        (82304 : ℝ) * a ^ 3 * ((1 / 2 : ℝ) - a) ^ 6 +
        (101632 : ℝ) * a ^ 4 * ((1 / 2 : ℝ) - a) ^ 5 +
        (82288 : ℝ) * a ^ 5 * ((1 / 2 : ℝ) - a) ^ 4 +
        (43552 : ℝ) * a ^ 6 * ((1 / 2 : ℝ) - a) ^ 3 +
        (14416 : ℝ) * a ^ 7 * ((1 / 2 : ℝ) - a) ^ 2 +
        (2664 : ℝ) * a ^ 8 * ((1 / 2 : ℝ) - a) +
        (202 : ℝ) * a ^ 9) := by ring
  have hpos : 0 < a * ((1536 : ℝ) * ((1 / 2 : ℝ) - a) ^ 9 +
        (12288 : ℝ) * a * ((1 / 2 : ℝ) - a) ^ 8 +
        (42112 : ℝ) * a ^ 2 * ((1 / 2 : ℝ) - a) ^ 7 +
        (82304 : ℝ) * a ^ 3 * ((1 / 2 : ℝ) - a) ^ 6 +
        (101632 : ℝ) * a ^ 4 * ((1 / 2 : ℝ) - a) ^ 5 +
        (82288 : ℝ) * a ^ 5 * ((1 / 2 : ℝ) - a) ^ 4 +
        (43552 : ℝ) * a ^ 6 * ((1 / 2 : ℝ) - a) ^ 3 +
        (14416 : ℝ) * a ^ 7 * ((1 / 2 : ℝ) - a) ^ 2 +
        (2664 : ℝ) * a ^ 8 * ((1 / 2 : ℝ) - a) +
        (202 : ℝ) * a ^ 9) := by positivity
  linarith

/-- Degree 7, first coefficient: `P_1` is always `0` or `1`. -/
lemma seven_p1 {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : ℝ}
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3)
    (hp4 : 0 ≤ p4) (hp4' : p4 ≤ 1) (hp5 : 0 ≤ p5) (hp5' : p5 ≤ 1) (hp6 : 0 ≤ p6)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq3' : q3 ≤ 1)
    (hq4 : 0 ≤ q4) (hq4' : q4 ≤ 1) (hq5 : 0 ≤ q5) (hq5' : q5 ≤ 1)
    (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq8 : 0 ≤ q8) (hq9 : 0 ≤ q9) (hq10 : 0 ≤ q10) (hq11 : 0 ≤ q11)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨
      q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨
      q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨
      q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + 1 = 0 ∨
      q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + 1 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + q1 = 0 ∨
      q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + q1 = 1)
    (r9 : q9 + p1 * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + q2 = 0 ∨
      q9 + p1 * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + q2 = 1)
    (r11 : q11 + p1 * q10 + p2 * q9 + p3 * q8 + p4 * q7 + p5 * q6 + p6 * q5 + q4 = 0 ∨
      q11 + p1 * q10 + p2 * q9 + p3 * q8 + p4 * q7 + p5 * q6 + p6 * q5 + q4 = 1) :
    p1 = 0 ∨ p1 = 1 := by
  have e1 := mul_nonneg hp1 hq6
  have e2 := mul_nonneg hp2 hq5
  have e3 := mul_nonneg hp3 hq4
  have e4 := mul_nonneg hp4 hq3
  have e5 := mul_nonneg hp5 hq2
  have e6 := mul_nonneg hp6 hq1
  have hq7z : q7 = 0 := by rcases r7 with h | h <;> linarith
  have h16 : p1 * q6 = 0 := by rcases r7 with h | h <;> linarith
  have h25 : p2 * q5 = 0 := by rcases r7 with h | h <;> linarith
  have h34 : p3 * q4 = 0 := by rcases r7 with h | h <;> linarith
  have h43 : p4 * q3 = 0 := by rcases r7 with h | h <;> linarith
  have h52 : p5 * q2 = 0 := by rcases r7 with h | h <;> linarith
  have h61 : p6 * q1 = 0 := by rcases r7 with h | h <;> linarith
  by_contra hne
  push Not at hne
  have ha : 0 < p1 := lt_of_le_of_ne hp1 (Ne.symm hne.1)
  have ha1 : p1 < 1 := lt_of_le_of_ne hp1' hne.2
  have hq1v : q1 = 1 - p1 := by rcases r1 with h | h <;> linarith
  have hq1pos : 0 < q1 := by linarith
  have hq1lt : q1 < 1 := by linarith
  have hp6z : p6 = 0 := (mul_eq_zero.mp h61).resolve_right hq1pos.ne'
  have hq6z : q6 = 0 := (mul_eq_zero.mp h16).resolve_left ha.ne'
  have hpq1 : 0 < p1 * q1 := mul_pos ha hq1pos
  have hr2 : q2 + p1 * q1 + p2 = 1 := by
    rcases r2 with h | h
    · linarith
    · exact h
  rcases eq_or_lt_of_le hq2 with hq2z | hq2pos
  · -- Case A: q2 = 0, so p2 = 1 - p1 * q1 > 0 and q5 = 0
    have hp2v : p2 = 1 - p1 * (1 - p1) := by rw [← hq2z, hq1v] at hr2; linarith
    have hp2pos : 0 < p2 := by rw [hp2v]; nlinarith only [ha, ha1]
    have hp2lt : p2 < 1 := by rw [← hq2z] at hr2; linarith
    have hq5z : q5 = 0 := (mul_eq_zero.mp h25).resolve_left hp2pos.ne'
    rcases eq_or_lt_of_le hp4 with hp4z | hp4pos
    · -- A2: p4 = 0
      rcases eq_or_lt_of_le hq4 with hq4z | hq4pos
      · -- A2a: q4 = 0
        have hr3 : q3 + p2 * q1 + p3 = 1 := by
          rw [← hq2z] at r3
          rcases r3 with h | h
          · linarith [mul_pos hp2pos hq1pos]
          · linarith
        have hsum : q3 + p3 < 1 := by linarith [mul_pos hp2pos hq1pos]
        rw [← hq4z, ← hq2z, ← hp4z, hq1v] at r4
        have hr4' : p1 * q3 + p3 * (1 - p1) = 0 ∨ p1 * q3 + p3 * (1 - p1) = 1 := by
          simpa using r4
        obtain ⟨hq3z, hp3z⟩ := weighted_pair_zero ha ha1 hq3 hp3 hsum hr4'
        rw [hq3z, hp3z] at hr3
        nlinarith only [hr3, hp2lt, hq1pos, hq1lt]
      · -- A2b: q4 > 0, so p3 = 0 (Branch 2)
        have hp3z : p3 = 0 := (mul_eq_zero.mp h34).resolve_right hq4pos.ne'
        have hr3 : q3 + p2 * q1 = 1 := by
          rw [← hq2z, hp3z] at r3
          rcases r3 with h | h
          · linarith [mul_pos hp2pos hq1pos]
          · linarith
        have hq3v : q3 = 1 - p2 * (1 - p1) := by rw [hq1v] at hr3; linarith
        have hq3pos : 0 < q3 := by rw [hq3v]; nlinarith only [hp2pos, hp2lt, ha, ha1]
        have hr4 : q4 + p1 * q3 = 1 := by
          rw [← hq2z, hp3z, ← hp4z] at r4
          rcases r4 with h | h
          · linarith [mul_pos ha hq3pos]
          · linarith
        have hq4v : q4 = 1 - p1 * q3 := by linarith
        have hr5 : p1 * q4 + p2 * q3 + p5 = 1 := by
          rw [hq5z, hp3z, ← hq2z, ← hp4z] at r5
          rcases r5 with h | h
          · linarith [mul_pos hp2pos hq3pos, mul_pos ha hq4pos]
          · linarith
        have hp5v : p5 = 1 - p1 * q4 - p2 * q3 := by linarith
        have hr6 : p2 * q4 + p5 * (1 - p1) = 1 := by
          rw [hq6z, hq5z, hp3z, ← hp4z, ← hq2z, hp6z, hq1v] at r6
          rcases r6 with h | h
          · linarith [mul_pos hp2pos hq4pos, mul_nonneg hp5 (sub_pos.mpr ha1).le]
          · linarith
        have hr8 : q8 = p1 - p5 * q3 := by
          rw [hq7z, hq6z, hq5z, ← hp4z, ← hq2z, hp6z, hq1v] at r8
          rcases r8 with h | h
          · linarith [mul_nonneg hp5 hq3]
          · linarith
        have hr9 : q9 = 1 - p1 * q8 - p5 * q4 := by
          rw [hq7z, hq6z, hq5z, ← hp4z, ← hq2z, hp6z] at r9
          rcases r9 with h | h
          · have h5pos : 0 < p5 * q4 + p1 * q8 := by
              by_contra hle
              push Not at hle
              have hp5q4 : p5 * q4 = 0 := by linarith [mul_nonneg hp5 hq4, mul_nonneg hp1 hq8]
              have hp5z : p5 = 0 := (mul_eq_zero.mp hp5q4).resolve_right hq4pos.ne'
              rw [hp5z] at hr6
              nlinarith only [hr6, hp2lt, hq4pos, hq4']
            linarith
          · linarith
        have key := seven_caseA2b ha ha1 hp2v hq3v hq4v hp5v hr6 hr8 hr9
        rw [hq7z, hq6z, hq5z, hp3z, ← hp4z, hp6z] at r11
        have h10nn : 0 ≤ p1 * q10 := mul_nonneg hp1 hq10
        rcases r11 with h | h <;> linarith
    · -- A1: p4 > 0, so q3 = 0
      have hq3z : q3 = 0 := (mul_eq_zero.mp h43).resolve_left hp4pos.ne'
      have hr3 : p2 * q1 + p3 = 1 := by
        rw [hq3z, ← hq2z] at r3
        rcases r3 with h | h
        · linarith [mul_pos hp2pos hq1pos]
        · linarith
      have hp3pos : 0 < p3 := by nlinarith only [hr3, hp2lt, hq1pos, hq1lt]
      have hq4z : q4 = 0 := (mul_eq_zero.mp h34).resolve_left hp3pos.ne'
      have hr5 : p4 * q1 + p5 = 1 := by
        rw [hq5z, hq4z, hq3z, ← hq2z] at r5
        rcases r5 with h | h
        · linarith [mul_pos hp4pos hq1pos]
        · linarith
      rw [hq6z, hq5z, hq4z, hq3z, ← hq2z, hp6z] at r6
      have hp5z : p5 = 0 := by
        have hlt : p5 * q1 < 1 := by nlinarith only [hp5, hp5', hq1pos, hq1lt]
        have h0 : p5 * q1 = 0 := by rcases r6 with h | h <;> linarith
        exact (mul_eq_zero.mp h0).resolve_right hq1pos.ne'
      rw [hp5z] at hr5
      nlinarith only [hr5, hp4, hp4', hq1pos, hq1lt]
  · -- Case B: q2 > 0, so p5 = 0
    have hp5z : p5 = 0 := (mul_eq_zero.mp h52).resolve_right hq2pos.ne'
    have hq2lt : q2 < 1 := by linarith
    rcases eq_or_lt_of_le hp2 with hp2z | hp2pos
    · -- B2: p2 = 0
      have hq2v : q2 = 1 - p1 * (1 - p1) := by rw [← hp2z, hq1v] at hr2; linarith
      rcases eq_or_lt_of_le hp3 with hp3z | hp3pos
      · -- B2a: p3 = 0 (trinomial 1 + p1 x + x^7)
        have hr3 : q3 + p1 * q2 = 1 := by
          rw [← hp2z, ← hp3z] at r3
          rcases r3 with h | h
          · linarith [mul_pos ha hq2pos]
          · linarith
        have hq3pos : 0 < q3 := by nlinarith only [hr3, ha, ha1, hq2pos, hq2lt]
        have hp4z : p4 = 0 := (mul_eq_zero.mp h43).resolve_right hq3pos.ne'
        have hr4 : q4 + p1 * q3 = 1 := by
          rw [← hp2z, ← hp3z, hp4z] at r4
          rcases r4 with h | h
          · linarith [mul_pos ha hq3pos]
          · linarith
        have hq4pos : 0 < q4 := by nlinarith only [hr4, ha, ha1, hq3pos, hq3']
        have hr5 : q5 + p1 * q4 = 1 := by
          rw [← hp2z, ← hp3z, hp4z, hp5z] at r5
          rcases r5 with h | h
          · linarith [mul_pos ha hq4pos]
          · linarith
        have hq5pos : 0 < q5 := by nlinarith only [hr5, ha, ha1, hq4pos, hq4']
        rw [hq6z, ← hp2z, ← hp3z, hp4z, hp5z, hp6z] at r6
        rcases r6 with h | h
        · linarith [mul_pos ha hq5pos]
        · nlinarith only [h, ha, ha1, hq5pos, hq5']
      · -- B2b: p3 > 0, so q4 = 0
        have hq4z : q4 = 0 := (mul_eq_zero.mp h34).resolve_left hp3pos.ne'
        rcases eq_or_lt_of_le hp4 with hp4z | hp4pos
        · -- B2b1: p4 = 0
          have hr3 : q3 + p1 * q2 + p3 = 1 := by
            rw [← hp2z] at r3
            rcases r3 with h | h
            · linarith [mul_pos ha hq2pos]
            · linarith
          have hsum : q3 + p3 < 1 := by linarith [mul_pos ha hq2pos]
          rw [hq4z, ← hp2z, ← hp4z, hq1v] at r4
          have hr4' : p1 * q3 + p3 * (1 - p1) = 0 ∨ p1 * q3 + p3 * (1 - p1) = 1 := by
            simpa using r4
          obtain ⟨-, hp3z⟩ := weighted_pair_zero ha ha1 hq3 hp3 hsum hr4'
          linarith
        · -- B2b2: p4 > 0, so q3 = 0 (Branch 1)
          have hq3z : q3 = 0 := (mul_eq_zero.mp h43).resolve_left hp4pos.ne'
          have hr3 : p1 * q2 + p3 = 1 := by
            rw [hq3z, ← hp2z] at r3
            rcases r3 with h | h
            · linarith [mul_pos ha hq2pos]
            · linarith
          have hp3v : p3 = 1 - p1 * q2 := by linarith
          have hr4 : p3 * (1 - p1) + p4 = 1 := by
            rw [hq4z, hq3z, ← hp2z, hq1v] at r4
            rcases r4 with h | h
            · linarith [mul_pos hp3pos (sub_pos.mpr ha1)]
            · linarith
          have hp4v : p4 = 1 - p3 * (1 - p1) := by linarith
          have hr5 : q5 + p3 * q2 + p4 * (1 - p1) = 1 := by
            rw [hq4z, hq3z, ← hp2z, hp5z, hq1v] at r5
            rcases r5 with h | h
            · linarith [mul_pos hp3pos hq2pos, mul_nonneg hp4 (sub_pos.mpr ha1).le]
            · linarith
          have hq5v : q5 = 1 - p3 * q2 - p4 * (1 - p1) := by linarith
          have hr6 : p1 * q5 + p4 * q2 = 1 := by
            rw [hq6z, ← hp2z, hq3z, hp5z, hp6z] at r6
            rcases r6 with h | h
            · linarith [mul_pos hp4pos hq2pos, mul_nonneg hp1 hq5]
            · linarith
          have hr8 : q8 = p1 - p3 * q5 := by
            rw [hq7z, hq6z, hq4z, hq3z, ← hp2z, hp5z, hp6z, hq1v] at r8
            rcases r8 with h | h
            · linarith [mul_nonneg hp3 hq5]
            · linarith
          have key := seven_caseB2b2 ha ha1 hq2v hp3v hp4v hq5v hr6 hr8
          rw [hq7z, hq6z, hq4z, hq3z, ← hp2z, hp5z, hp6z] at r9
          rcases r9 with h | h <;> linarith
    · -- B1: p2 > 0, so q5 = 0
      have hq5z : q5 = 0 := (mul_eq_zero.mp h25).resolve_left hp2pos.ne'
      have hp2lt : p2 < 1 := by linarith
      rcases eq_or_lt_of_le hp3 with hp3z | hp3pos
      · -- B1a: p3 = 0
        have hr3 : q3 + p1 * q2 + p2 * q1 = 1 := by
          rw [← hp3z] at r3
          rcases r3 with h | h
          · linarith [mul_pos ha hq2pos, mul_pos hp2pos hq1pos]
          · linarith
        have hq3pos : 0 < q3 := by
          by_contra hle
          push Not at hle
          have hq3z : q3 = 0 := le_antisymm hle hq3
          rw [hq3z, hq1v] at hr3
          have hsum : q2 + p2 < 1 := by linarith
          obtain ⟨hq2z, -⟩ := weighted_pair_zero ha ha1 hq2 hp2 hsum (Or.inr (by linarith))
          linarith
        have hp4z : p4 = 0 := (mul_eq_zero.mp h43).resolve_right hq3pos.ne'
        rw [hq6z, hq5z, ← hp3z, hp4z, hp5z, hp6z] at r6
        have hq4z : q4 = 0 := by
          have hlt : p2 * q4 < 1 := by nlinarith only [hp2pos, hp2lt, hq4, hq4']
          have h0 : p2 * q4 = 0 := by rcases r6 with h | h <;> linarith
          exact (mul_eq_zero.mp h0).resolve_left hp2pos.ne'
        rw [hq5z, hq4z, ← hp3z, hp4z, hp5z] at r5
        have hlt : p2 * q3 < 1 := by nlinarith only [hp2pos, hp2lt, hq3pos, hq3']
        rcases r5 with h | h
        · linarith [mul_pos hp2pos hq3pos]
        · linarith
      · -- B1b: p3 > 0, so q4 = 0
        have hq4z : q4 = 0 := (mul_eq_zero.mp h34).resolve_left hp3pos.ne'
        rcases eq_or_lt_of_le hp4 with hp4z | hp4pos
        · -- p4 = 0
          have hp3lt : p3 < 1 := by
            rcases r3 with h | h
            · linarith [mul_pos ha hq2pos, mul_pos hp2pos hq1pos]
            · linarith [mul_pos ha hq2pos, mul_pos hp2pos hq1pos]
          rw [hq6z, hq5z, hq4z, ← hp4z, hp5z, hp6z] at r6
          have hq3z : q3 = 0 := by
            have hlt : p3 * q3 < 1 := by nlinarith only [hp3pos, hp3lt, hq3, hq3']
            have h0 : p3 * q3 = 0 := by rcases r6 with h | h <;> linarith
            exact (mul_eq_zero.mp h0).resolve_left hp3pos.ne'
          rw [hq5z, hq4z, hq3z, ← hp4z, hp5z] at r5
          have hlt : p3 * q2 < 1 := by nlinarith only [hp3pos, hp3lt, hq2pos, hq2lt]
          rcases r5 with h | h
          · linarith [mul_pos hp3pos hq2pos]
          · linarith
        · -- p4 > 0, so q3 = 0
          have hq3z : q3 = 0 := (mul_eq_zero.mp h43).resolve_left hp4pos.ne'
          rw [hq6z, hq5z, hq4z, hq3z, hp5z, hp6z] at r6
          have hlt : p4 * q2 < 1 := by nlinarith only [hp4pos, hp4', hq2pos, hq2lt]
          rcases r6 with h | h
          · linarith [mul_pos hp4pos hq2pos]
          · linarith

/-- Degree 7, second coefficient: once `p1` and `p6` lie in `{0, 1}`, a coefficient `0 < p2 < 1`
forces `p1 = p3 = p5 = p6 = 0` and `p4 < 1`. -/
lemma seven_p2 {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 q7 : ℝ}
    (hp1 : p1 = 0 ∨ p1 = 1) (hp6 : p6 = 0 ∨ p6 = 1)
    (hb : 0 < p2) (hb1 : p2 < 1) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6)
    (hq7 : 0 ≤ q7)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨
      q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨
      q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨
      q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + 1 = 0 ∨
      q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + 1 = 1) :
    p1 = 0 ∧ p3 = 0 ∧ p5 = 0 ∧ p6 = 0 ∧ p4 < 1 := by
  have hp1n : 0 ≤ p1 := by rcases hp1 with rfl | rfl <;> norm_num
  have hp6n : 0 ≤ p6 := by rcases hp6 with rfl | rfl <;> norm_num
  have e1 := mul_nonneg hp1n hq6
  have e2 := mul_nonneg hb.le hq5
  have e3 := mul_nonneg hp3 hq4
  have e4 := mul_nonneg hp4 hq3
  have e5 := mul_nonneg hp5 hq2
  have e6 := mul_nonneg hp6n hq1
  have h16 : p1 * q6 = 0 := by rcases r7 with h | h <;> linarith
  have h25 : p2 * q5 = 0 := by rcases r7 with h | h <;> linarith
  have h43 : p4 * q3 = 0 := by rcases r7 with h | h <;> linarith
  have h52 : p5 * q2 = 0 := by rcases r7 with h | h <;> linarith
  have h61 : p6 * q1 = 0 := by rcases r7 with h | h <;> linarith
  have hq5z : q5 = 0 := (mul_eq_zero.mp h25).resolve_left hb.ne'
  rcases hp1 with hp1z | hp1o
  · subst hp1z
    have hq2v : q2 = 1 - p2 := by rcases r2 with h | h <;> linarith
    have hq2pos : 0 < q2 := by linarith
    have hp5z : p5 = 0 := (mul_eq_zero.mp h52).resolve_right hq2pos.ne'
    have hq1z : q1 = 0 := by
      have hq1' : q1 = 0 ∨ q1 = 1 := by simpa using r1
      rcases hq1' with h | h
      · exact h
      · exfalso
        rw [h] at r3 r4 r5 h61
        have hr3 : q3 + p2 + p3 = 1 := by rcases r3 with h' | h' <;> linarith
        have hr4 : q4 + p2 * q2 + p3 + p4 = 1 := by
          rcases r4 with h' | h'
          · linarith [mul_pos hb hq2pos]
          · linarith
        rcases eq_or_lt_of_le hq3 with hq3z | hq3pos
        · rw [hq5z, hp5z, ← hq3z] at r5
          have hlt5 : p3 * q2 + p4 < 1 := by nlinarith [mul_pos hb hq2pos]
          have h5z : p3 * q2 + p4 = 0 := by rcases r5 with h' | h' <;> linarith
          have hp4z : p4 = 0 := by linarith [mul_nonneg hp3 hq2]
          have hp3z : p3 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hq2pos.ne'
          rw [← hq3z, hp3z] at hr3
          linarith
        · have hp4z : p4 = 0 := (mul_eq_zero.mp h43).resolve_right hq3pos.ne'
          rw [hq5z, hp5z, hp4z] at r5
          have hlt5 : p2 * q3 + p3 * q2 < 1 := by nlinarith
          have h5z : p2 * q3 + p3 * q2 = 0 := by rcases r5 with h' | h' <;> linarith
          linarith [mul_pos hb hq3pos, mul_nonneg hp3 hq2]
    have hp3z : p3 = 0 := by
      by_contra hne
      have hp3pos : 0 < p3 := lt_of_le_of_ne hp3 (Ne.symm hne)
      rw [hq1z] at r3
      have hr3 : q3 + p3 = 1 := by rcases r3 with h | h <;> linarith
      rw [hq5z, hq1z, hp5z] at r5
      rcases eq_or_lt_of_le hq3 with hq3z | hq3pos
      · have hp3o : p3 = 1 := by linarith
        rw [← hq3z, hp3o] at r5
        rcases r5 with h | h <;> linarith
      · have hlt5 : p2 * q3 + p3 * q2 < 1 := by nlinarith
        rcases r5 with h | h
        · linarith [mul_pos hb hq3pos, mul_pos hp3pos hq2pos]
        · linarith
    have hp6z : p6 = 0 := by
      rcases hp6 with h | h
      · exact h
      · exfalso
        rw [h, hq5z, hp3z, hp5z, hq1z] at r6
        have h24 : p2 * q4 = 0 := by
          have := mul_nonneg hb.le hq4
          have := mul_nonneg hp4 hq2
          rcases r6 with h' | h' <;> linarith
        have h42 : p4 * q2 = 0 := by
          have := mul_nonneg hb.le hq4
          have := mul_nonneg hp4 hq2
          rcases r6 with h' | h' <;> linarith
        have hq4z : q4 = 0 := (mul_eq_zero.mp h24).resolve_left hb.ne'
        have hp4z : p4 = 0 := (mul_eq_zero.mp h42).resolve_right hq2pos.ne'
        rw [hq4z, hp3z, hp4z, hq1z] at r4
        rcases r4 with h' | h'
        · linarith [mul_pos hb hq2pos]
        · nlinarith [sq_nonneg (p2 - 1 / 2)]
    have hp4lt : p4 < 1 := by
      rw [hp3z, hq1z] at r4
      rcases r4 with h | h
      · linarith [mul_pos hb hq2pos]
      · linarith [mul_pos hb hq2pos]
    exact ⟨rfl, hp3z, hp5z, hp6z, hp4lt⟩
  · exfalso
    subst hp1o
    have hq1z : q1 = 0 := by rcases r1 with h | h <;> linarith
    have hq6z : q6 = 0 := by simpa using h16
    rw [hq1z] at r2 r3 r4 r5 r6
    have hq2v : q2 = 1 - p2 := by rcases r2 with h | h <;> linarith
    have hq2pos : 0 < q2 := by linarith
    have hp5z : p5 = 0 := (mul_eq_zero.mp h52).resolve_right hq2pos.ne'
    have hr3 : q3 + q2 + p3 = 1 := by rcases r3 with h | h <;> linarith
    have hr4 : q4 + q3 + p2 * q2 + p4 = 1 := by
      rcases r4 with h | h
      · linarith [mul_pos hb hq2pos]
      · linarith
    rw [hq6z, hq5z, hp5z] at r6
    have hp3lt : p3 < 1 := by linarith
    have hsum6 : p2 * q4 + p3 * q3 + p4 * q2 < 1 := by
      have : p2 * q4 + p3 * q3 + p4 * q2 ≤ q4 + q3 + p4 := by nlinarith
      linarith [mul_pos hb hq2pos]
    have hp6z : p6 = 0 := by
      rcases hp6 with h | h
      · exact h
      · rw [h] at r6
        have := mul_nonneg hb.le hq4
        have := mul_nonneg hp3 hq3
        have := mul_nonneg hp4 hq2
        have h24 : p2 * q4 = 0 := by rcases r6 with h' | h' <;> linarith
        have h42 : p4 * q2 = 0 := by rcases r6 with h' | h' <;> linarith
        have hq4z : q4 = 0 := (mul_eq_zero.mp h24).resolve_left hb.ne'
        have hp4z : p4 = 0 := (mul_eq_zero.mp h42).resolve_right hq2pos.ne'
        rw [hq4z, hp4z] at hr4
        nlinarith [sq_nonneg (p2 - 1)]
    rw [hp6z] at r6
    have h6z : p2 * q4 + p3 * q3 + p4 * q2 = 0 := by rcases r6 with h | h <;> linarith
    have h24 : p2 * q4 = 0 := by
      linarith [mul_nonneg hb.le hq4, mul_nonneg hp3 hq3, mul_nonneg hp4 hq2]
    have h42 : p4 * q2 = 0 := by
      linarith [mul_nonneg hb.le hq4, mul_nonneg hp3 hq3, mul_nonneg hp4 hq2]
    have hq4z : q4 = 0 := (mul_eq_zero.mp h24).resolve_left hb.ne'
    have hp4z : p4 = 0 := (mul_eq_zero.mp h42).resolve_right hq2pos.ne'
    rw [hq4z, hp4z] at hr4
    nlinarith [sq_nonneg (p2 - 1)]

/-- Degree 7, third coefficient: once `p1, p2, p5, p6 ∈ {0, 1}`, a coefficient `0 < p3 < 1`
kills `1 + p3 x^3 + x^5 + x^7` at degree `13` and forces `p1 = p2 = p4 = p5 = p6 = 0`. -/
lemma seven_p3 {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 : ℝ}
    (hp1 : p1 = 0 ∨ p1 = 1) (hp2 : p2 = 0 ∨ p2 = 1) (hp5 : p5 = 0 ∨ p5 = 1) (hp6 : p6 = 0 ∨ p6 = 1)
    (hb : 0 < p3) (hb1 : p3 < 1) (hp4 : 0 ≤ p4)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6)
    (hq7 : 0 ≤ q7) (hq8 : 0 ≤ q8) (_hq9 : 0 ≤ q9) (hq10 : 0 ≤ q10) (_hq11 : 0 ≤ q11)
    (_hq12 : 0 ≤ q12) (hq13 : 0 ≤ q13)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + p3 = 0 ∨ q3 + p1 * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨
      q4 + p1 * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨
      q5 + p1 * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨
      q6 + p1 * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + 1 = 0 ∨
      q7 + p1 * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + 1 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + q1 = 0 ∨
      q8 + p1 * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + q1 = 1)
    (r10 : q10 + p1 * q9 + p2 * q8 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + q3 = 0 ∨
      q10 + p1 * q9 + p2 * q8 + p3 * q7 + p4 * q6 + p5 * q5 + p6 * q4 + q3 = 1)
    (r13 : q13 + p1 * q12 + p2 * q11 + p3 * q10 + p4 * q9 + p5 * q8 + p6 * q7 + q6 = 0 ∨
      q13 + p1 * q12 + p2 * q11 + p3 * q10 + p4 * q9 + p5 * q8 + p6 * q7 + q6 = 1) :
    p1 = 0 ∧ p2 = 0 ∧ p4 = 0 ∧ p5 = 0 ∧ p6 = 0 := by
  have hp1n : 0 ≤ p1 := by rcases hp1 with rfl | rfl <;> norm_num
  have hp2n : 0 ≤ p2 := by rcases hp2 with rfl | rfl <;> norm_num
  have hp5n : 0 ≤ p5 := by rcases hp5 with rfl | rfl <;> norm_num
  have hp6n : 0 ≤ p6 := by rcases hp6 with rfl | rfl <;> norm_num
  have e1 := mul_nonneg hp1n hq6
  have e2 := mul_nonneg hp2n hq5
  have e3 := mul_nonneg hb.le hq4
  have e4 := mul_nonneg hp4 hq3
  have e5 := mul_nonneg hp5n hq2
  have e6 := mul_nonneg hp6n hq1
  have hq7z : q7 = 0 := by rcases r7 with h | h <;> linarith
  have h25 : p2 * q5 = 0 := by rcases r7 with h | h <;> linarith
  have h34 : p3 * q4 = 0 := by rcases r7 with h | h <;> linarith
  have h43 : p4 * q3 = 0 := by rcases r7 with h | h <;> linarith
  have h52 : p5 * q2 = 0 := by rcases r7 with h | h <;> linarith
  have hq4z : q4 = 0 := (mul_eq_zero.mp h34).resolve_left hb.ne'
  have hp1z : p1 = 0 := by
    rcases hp1 with h | h
    · exact h
    · exfalso
      subst h
      have hq1z : q1 = 0 := by rcases r1 with h' | h' <;> linarith
      rw [hq1z] at r2 r3 r4
      rcases hp2 with hp2z | hp2o
      · subst hp2z
        have hq2' : q2 = 0 ∨ q2 = 1 := by simpa using r2
        rcases hq2' with hq2z | hq2o
        · rw [hq2z] at r3 r4
          have hq3v : q3 = 1 - p3 := by rcases r3 with h' | h' <;> linarith
          have hp4z : p4 = 0 := (mul_eq_zero.mp h43).resolve_right (by linarith)
          rw [hq4z, hp4z, hq3v] at r4
          rcases r4 with h' | h' <;> linarith
        · rw [hq2o] at r3
          rcases r3 with h' | h' <;> linarith
      · subst hp2o
        have hq2z : q2 = 0 := by rcases r2 with h' | h' <;> linarith
        rw [hq2z] at r3 r4
        have hq3v : q3 = 1 - p3 := by rcases r3 with h' | h' <;> linarith
        have hp4z : p4 = 0 := (mul_eq_zero.mp h43).resolve_right (by linarith)
        rw [hq4z, hp4z, hq3v] at r4
        rcases r4 with h' | h' <;> linarith
  subst hp1z
  have hq1z : q1 = 0 := by
    have hq1' : q1 = 0 ∨ q1 = 1 := by simpa using r1
    rcases hq1' with h | h
    · exact h
    · exfalso
      rw [h] at r2 r3 r4
      rcases hp2 with hp2z | hp2o
      · subst hp2z
        rw [hq4z] at r4
        have hp4v : p4 = 1 - p3 := by rcases r4 with h' | h' <;> linarith
        have hq3z : q3 = 0 := (mul_eq_zero.mp h43).resolve_left (by linarith)
        rw [hq3z] at r3
        rcases r3 with h' | h' <;> linarith
      · subst hp2o
        rcases r3 with h' | h' <;> linarith
  have hp2z : p2 = 0 := by
    rcases hp2 with h | h
    · exact h
    · exfalso
      subst h
      have hq5z : q5 = 0 := by simpa using h25
      have hq2z : q2 = 0 := by rcases r2 with h' | h' <;> linarith
      rw [hq1z] at r3
      have hq3v : q3 = 1 - p3 := by rcases r3 with h' | h' <;> linarith
      rw [hq5z, hq2z, hq1z, hq3v] at r5
      rcases hp5 with hp5z | hp5o
      · subst hp5z; rcases r5 with h' | h' <;> linarith
      · subst hp5o; rcases r5 with h' | h' <;> linarith
  subst hp2z
  rw [hq1z] at r3
  have hq3v : q3 = 1 - p3 := by rcases r3 with h | h <;> linarith
  have hq3pos : 0 < q3 := by linarith
  have hp4z : p4 = 0 := (mul_eq_zero.mp h43).resolve_right hq3pos.ne'
  have hp6z : p6 = 0 := by
    rcases hp6 with h | h
    · exact h
    · exfalso
      subst h
      rw [hq4z, hp4z, hq1z] at r6
      rcases r6 with h' | h' <;> linarith [mul_pos hb hq3pos]
  subst hp6z
  have hp5z : p5 = 0 := by
    rcases hp5 with h | h
    · exact h
    · exfalso
      subst h
      have hq2z : q2 = 0 := by simpa using h52
      rw [hq2z, hp4z, hq1z] at r5
      have hq5z : q5 = 0 := by rcases r5 with h' | h' <;> linarith
      rw [hq4z, hp4z, hq1z, hq3v] at r6
      have hq6v : q6 = 1 - p3 * (1 - p3) := by
        rcases r6 with h' | h'
        · linarith [mul_pos hb (sub_pos.mpr hb1)]
        · linarith
      rw [hq7z, hq5z, hq4z, hp4z, hq2z, hq1z, hq3v] at r8
      have hq8v : q8 = p3 := by rcases r8 with h' | h' <;> linarith
      rw [hq7z, hp4z, hq5z, hq4z, hq3v] at r10
      have hq10v : q10 = p3 := by rcases r10 with h' | h' <;> linarith
      rw [hp4z, hq7z, hq10v, hq8v, hq6v] at r13
      have hsq : 0 < p3 * p3 := mul_pos hb hb
      rcases r13 with h' | h' <;> linarith
  exact ⟨rfl, rfl, hp4z, hp5z, rfl⟩

-- Degree 7: polynomial wrappers and assembly

lemma eq_seven_trinomial {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 7) (h0 : P.coeff 0 = 1)
    (h1 : P.coeff 1 = 0) (h2 : P.coeff 2 = 0) (h4 : P.coeff 4 = 0) (h5 : P.coeff 5 = 0)
    (h6 : P.coeff 6 = 0) :
    P = 1 + C (P.coeff 3) * X ^ 3 + X ^ 7 := by
  have h7 : P.coeff 7 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  ext n
  simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge 7 n with hn | hn
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have a1 : n ≠ 0 := by omega
    have a2 : n ≠ 3 := by omega
    have a3 : n ≠ 7 := by omega
    simp [a1, a2, a3]
  · interval_cases n <;> simp [h0, h1, h2, h4, h5, h6, h7]

lemma eq_seven_even_family {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 7) (h0 : P.coeff 0 = 1)
    (h1 : P.coeff 1 = 0) (h3 : P.coeff 3 = 0) (h5 : P.coeff 5 = 0) (h6 : P.coeff 6 = 0) :
    P = 1 + C (P.coeff 2) * X ^ 2 + C (P.coeff 4) * X ^ 4 + X ^ 7 := by
  have h7 : P.coeff 7 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  ext n
  simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge 7 n with hn | hn
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have a1 : n ≠ 0 := by omega
    have a2 : n ≠ 2 := by omega
    have a3 : n ≠ 4 := by omega
    have a4 : n ≠ 7 := by omega
    simp [a1, a2, a3, a4]
  · interval_cases n <;> simp [h0, h1, h3, h5, h6, h7]

/-- The coefficient equations `1, ..., 11, 13` of a normalized pair with `deg P = 7`. -/
lemma seven_eqs {P Q : ℝ[X]} (hP : P.Monic) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hd : P.natDegree = 7) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) :
    (Q.coeff 1 + P.coeff 1 = 0 ∨ Q.coeff 1 + P.coeff 1 = 1) ∧
    (Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 = 0 ∨
      Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 = 1) ∧
    (Q.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 + P.coeff 3 = 0 ∨
      Q.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 + P.coeff 3 = 1) ∧
    (Q.coeff 4 + P.coeff 1 * Q.coeff 3 + P.coeff 2 * Q.coeff 2 + P.coeff 3 * Q.coeff 1 +
        P.coeff 4 = 0 ∨
      Q.coeff 4 + P.coeff 1 * Q.coeff 3 + P.coeff 2 * Q.coeff 2 + P.coeff 3 * Q.coeff 1 +
        P.coeff 4 = 1) ∧
    (Q.coeff 5 + P.coeff 1 * Q.coeff 4 + P.coeff 2 * Q.coeff 3 + P.coeff 3 * Q.coeff 2 +
        P.coeff 4 * Q.coeff 1 + P.coeff 5 = 0 ∨
      Q.coeff 5 + P.coeff 1 * Q.coeff 4 + P.coeff 2 * Q.coeff 3 + P.coeff 3 * Q.coeff 2 +
        P.coeff 4 * Q.coeff 1 + P.coeff 5 = 1) ∧
    (Q.coeff 6 + P.coeff 1 * Q.coeff 5 + P.coeff 2 * Q.coeff 4 + P.coeff 3 * Q.coeff 3 +
        P.coeff 4 * Q.coeff 2 + P.coeff 5 * Q.coeff 1 + P.coeff 6 = 0 ∨
      Q.coeff 6 + P.coeff 1 * Q.coeff 5 + P.coeff 2 * Q.coeff 4 + P.coeff 3 * Q.coeff 3 +
        P.coeff 4 * Q.coeff 2 + P.coeff 5 * Q.coeff 1 + P.coeff 6 = 1) ∧
    (Q.coeff 7 + P.coeff 1 * Q.coeff 6 + P.coeff 2 * Q.coeff 5 + P.coeff 3 * Q.coeff 4 +
        P.coeff 4 * Q.coeff 3 + P.coeff 5 * Q.coeff 2 + P.coeff 6 * Q.coeff 1 + 1 = 0 ∨
      Q.coeff 7 + P.coeff 1 * Q.coeff 6 + P.coeff 2 * Q.coeff 5 + P.coeff 3 * Q.coeff 4 +
        P.coeff 4 * Q.coeff 3 + P.coeff 5 * Q.coeff 2 + P.coeff 6 * Q.coeff 1 + 1 = 1) ∧
    (Q.coeff 8 + P.coeff 1 * Q.coeff 7 + P.coeff 2 * Q.coeff 6 + P.coeff 3 * Q.coeff 5 +
        P.coeff 4 * Q.coeff 4 + P.coeff 5 * Q.coeff 3 + P.coeff 6 * Q.coeff 2 + Q.coeff 1 = 0 ∨
      Q.coeff 8 + P.coeff 1 * Q.coeff 7 + P.coeff 2 * Q.coeff 6 + P.coeff 3 * Q.coeff 5 +
        P.coeff 4 * Q.coeff 4 + P.coeff 5 * Q.coeff 3 + P.coeff 6 * Q.coeff 2 + Q.coeff 1 = 1) ∧
    (Q.coeff 9 + P.coeff 1 * Q.coeff 8 + P.coeff 2 * Q.coeff 7 + P.coeff 3 * Q.coeff 6 +
        P.coeff 4 * Q.coeff 5 + P.coeff 5 * Q.coeff 4 + P.coeff 6 * Q.coeff 3 + Q.coeff 2 = 0 ∨
      Q.coeff 9 + P.coeff 1 * Q.coeff 8 + P.coeff 2 * Q.coeff 7 + P.coeff 3 * Q.coeff 6 +
        P.coeff 4 * Q.coeff 5 + P.coeff 5 * Q.coeff 4 + P.coeff 6 * Q.coeff 3 + Q.coeff 2 = 1) ∧
    (Q.coeff 10 + P.coeff 1 * Q.coeff 9 + P.coeff 2 * Q.coeff 8 + P.coeff 3 * Q.coeff 7 +
        P.coeff 4 * Q.coeff 6 + P.coeff 5 * Q.coeff 5 + P.coeff 6 * Q.coeff 4 + Q.coeff 3 = 0 ∨
      Q.coeff 10 + P.coeff 1 * Q.coeff 9 + P.coeff 2 * Q.coeff 8 + P.coeff 3 * Q.coeff 7 +
        P.coeff 4 * Q.coeff 6 + P.coeff 5 * Q.coeff 5 + P.coeff 6 * Q.coeff 4 + Q.coeff 3 = 1) ∧
    (Q.coeff 11 + P.coeff 1 * Q.coeff 10 + P.coeff 2 * Q.coeff 9 + P.coeff 3 * Q.coeff 8 +
        P.coeff 4 * Q.coeff 7 + P.coeff 5 * Q.coeff 6 + P.coeff 6 * Q.coeff 5 + Q.coeff 4 = 0 ∨
      Q.coeff 11 + P.coeff 1 * Q.coeff 10 + P.coeff 2 * Q.coeff 9 + P.coeff 3 * Q.coeff 8 +
        P.coeff 4 * Q.coeff 7 + P.coeff 5 * Q.coeff 6 + P.coeff 6 * Q.coeff 5 + Q.coeff 4 = 1) ∧
    (Q.coeff 13 + P.coeff 1 * Q.coeff 12 + P.coeff 2 * Q.coeff 11 + P.coeff 3 * Q.coeff 10 +
        P.coeff 4 * Q.coeff 9 + P.coeff 5 * Q.coeff 8 + P.coeff 6 * Q.coeff 7 + Q.coeff 6 = 0 ∨
      Q.coeff 13 + P.coeff 1 * Q.coeff 12 + P.coeff 2 * Q.coeff 11 + P.coeff 3 * Q.coeff 10 +
        P.coeff 4 * Q.coeff 9 + P.coeff 5 * Q.coeff 8 + P.coeff 6 * Q.coeff 7 + Q.coeff 6 = 1) := by
  have hp7 : P.coeff 7 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  have hp8 : P.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp9 : P.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp10 : P.coeff 10 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp11 : P.coeff 11 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp12 : P.coeff 12 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp13 : P.coeff 13 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := hR 1; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c1, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 2; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c2, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 3; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c3, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 4; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c4, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 5; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c5, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 6; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c6, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 7
    rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c7, hp0, hq0, hp7] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 8
    rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c8, hp0, hq0, hp7, hp8] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 9; rw [c9, hp0, hq0, hp7, hp8, hp9] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 10; rw [c10, hp0, hq0, hp7, hp8, hp9, hp10] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 11; rw [c11, hp0, hq0, hp7, hp8, hp9, hp10, hp11] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e
  · have e := hR 13; rw [c13, hp0, hq0, hp7, hp8, hp9, hp10, hp11, hp12, hp13] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e

/-- Degree 7 with only `H1` (`1 + b x^3 + x^7`) and `H2` (`1 + a x^2 + b x^4 + x^7`) assumed. -/
lemma deg_seven (h1 : H1) (h2 : H2) {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hd : P.natDegree = 7) (hdQ : 7 < Q.natDegree)
    (hgap : ∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by rw [mul_comm]; exact hR
  have hPQ0 : (P * Q).coeff 0 = 1 := by rw [mul_coeff_zero, hp0, hq0, one_mul]
  obtain ⟨-, -, hdPQ, hcPQ⟩ :=
    OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts (hP.mul hQ) hPQ0
  have hgapr : ∃ k < (P.reverse * Q.reverse).natDegree,
      (P.reverse * Q.reverse).coeff k = 0 := by
    obtain ⟨k, hk, hk0⟩ := hgap
    have hkpos : k ≠ 0 := by
      intro h; rw [h, hPQ0] at hk0; exact one_ne_zero hk0
    refine ⟨(P * Q).natDegree - k, ?_, ?_⟩
    · rw [← reverse_mul_of_domain, hdPQ]; omega
    · rw [← reverse_mul_of_domain, hcPQ _ (by omega)]
      rw [show (P * Q).natDegree - ((P * Q).natDegree - k) = k by omega]
      exact hk0
  have hP1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hR
  have hQ1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hP hq hp hRQ
  obtain ⟨hPr, hpr0, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
  obtain ⟨hQr, hqr0, hdqr, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
  have hpr : ∀ n, 0 ≤ P.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hp _
  have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
  have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨ (P.reverse * Q.reverse).coeff n = 1 := by
    intro n; rw [← reverse_mul_of_domain, coeff_reverse]; exact hR _
  have hRrQ : ∀ n, (Q.reverse * P.reverse).coeff n = 0 ∨
      (Q.reverse * P.reverse).coeff n = 1 := by rw [mul_comm]; exact hRr
  have hPr1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQr hpr hqr hRr
  have hQr1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hPr hqr hpr hRrQ
  have hdr7 : P.reverse.natDegree = 7 := by rw [hdr, hd]
  have rc1 : P.reverse.coeff 1 = P.coeff 6 := by rw [hcr 1 (by omega), hd]
  have rc2 : P.reverse.coeff 2 = P.coeff 5 := by rw [hcr 2 (by omega), hd]
  have rc3 : P.reverse.coeff 3 = P.coeff 4 := by rw [hcr 3 (by omega), hd]
  have rc5 : P.reverse.coeff 5 = P.coeff 2 := by rw [hcr 5 (by omega), hd]
  have rc6 : P.reverse.coeff 6 = P.coeff 1 := by rw [hcr 6 (by omega), hd]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r13⟩ := seven_eqs hP hp0 hq0 hd hR
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s13⟩ := seven_eqs hPr hpr0 hqr0 hdr7 hRr
  have hz1 : P.coeff 1 = 0 ∨ P.coeff 1 = 1 :=
    seven_p1 (hp 1) (hP1 1) (hp 2) (hp 3) (hp 4) (hP1 4) (hp 5) (hP1 5) (hp 6)
      (hq 1) (hq 2) (hq 3) (hQ1 3) (hq 4) (hQ1 4) (hq 5) (hQ1 5) (hq 6) (hq 7) (hq 8) (hq 9)
      (hq 10) (hq 11) r1 r2 r3 r4 r5 r6 r7 r8 r9 r11
  have hz6 : P.coeff 6 = 0 ∨ P.coeff 6 = 1 := by
    rw [← rc1]
    exact seven_p1 (hpr 1) (hPr1 1) (hpr 2) (hpr 3) (hpr 4) (hPr1 4) (hpr 5) (hPr1 5) (hpr 6)
      (hqr 1) (hqr 2) (hqr 3) (hQr1 3) (hqr 4) (hQr1 4) (hqr 5) (hQr1 5) (hqr 6) (hqr 7) (hqr 8)
      (hqr 9) (hqr 10) (hqr 11) s1 s2 s3 s4 s5 s6 s7 s8 s9 s11
  have hRzo := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff (P * Q)).mpr hR
  have hRrzo :=
    (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff (P.reverse * Q.reverse)).mpr hRr
  have hz2 : P.coeff 2 = 0 ∨ P.coeff 2 = 1 := by
    by_contra hne
    push Not at hne
    have hb : 0 < P.coeff 2 := lt_of_le_of_ne (hp 2) (Ne.symm hne.1)
    have hb1 : P.coeff 2 < 1 := lt_of_le_of_ne (hP1 2) hne.2
    obtain ⟨e1, e3, e5, e6, h4lt⟩ := seven_p2 hz1 hz6 hb hb1 (hp 3) (hp 4) (hp 5)
      (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7) r1 r2 r3 r4 r5 r6 r7
    have heq := eq_seven_even_family hP hd hp0 e1 e3 e5 e6
    apply h2 (P.coeff 2) (P.coeff 4) hb hb1 (hp 4) h4lt Q hQ hq hq0 hdQ
    · rw [← heq]; exact hRzo
    · rw [← heq]; exact hgap
  have hz5 : P.coeff 5 = 0 ∨ P.coeff 5 = 1 := by
    by_contra hne
    push Not at hne
    have hb : 0 < P.reverse.coeff 2 := by rw [rc2]; exact lt_of_le_of_ne (hp 5) (Ne.symm hne.1)
    have hb1 : P.reverse.coeff 2 < 1 := by rw [rc2]; exact lt_of_le_of_ne (hP1 5) hne.2
    have hz1r : P.reverse.coeff 1 = 0 ∨ P.reverse.coeff 1 = 1 := by rw [rc1]; exact hz6
    have hz6r : P.reverse.coeff 6 = 0 ∨ P.reverse.coeff 6 = 1 := by rw [rc6]; exact hz1
    obtain ⟨e1, e3, e5, e6, h4lt⟩ := seven_p2 hz1r hz6r hb hb1 (hpr 3) (hpr 4) (hpr 5)
      (hqr 1) (hqr 2) (hqr 3) (hqr 4) (hqr 5) (hqr 6) (hqr 7) s1 s2 s3 s4 s5 s6 s7
    have heq := eq_seven_even_family hPr hdr7 hpr0 e1 e3 e5 e6
    apply h2 (P.reverse.coeff 2) (P.reverse.coeff 4) hb hb1 (hpr 4) h4lt Q.reverse hQr hqr hqr0
      (by rw [hdqr]; exact hdQ)
    · rw [← heq]; exact hRrzo
    · rw [← heq]; exact hgapr
  have hz3 : P.coeff 3 = 0 ∨ P.coeff 3 = 1 := by
    by_contra hne
    push Not at hne
    have hb : 0 < P.coeff 3 := lt_of_le_of_ne (hp 3) (Ne.symm hne.1)
    have hb1 : P.coeff 3 < 1 := lt_of_le_of_ne (hP1 3) hne.2
    obtain ⟨e1, e2, e4, e5, e6⟩ := seven_p3 hz1 hz2 hz5 hz6 hb hb1 (hp 4)
      (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7) (hq 8) (hq 9) (hq 10) (hq 11) (hq 12)
      (hq 13) r1 r2 r3 r4 r5 r6 r7 r8 r10 r13
    have heq := eq_seven_trinomial hP hd hp0 e1 e2 e4 e5 e6
    apply h1 (P.coeff 3) hb hb1 Q hQ hq hq0 hdQ
    · rw [← heq]; exact hRzo
    · rw [← heq]; exact hgap
  have hz4 : P.coeff 4 = 0 ∨ P.coeff 4 = 1 := by
    by_contra hne
    push Not at hne
    have hb : 0 < P.reverse.coeff 3 := by rw [rc3]; exact lt_of_le_of_ne (hp 4) (Ne.symm hne.1)
    have hb1 : P.reverse.coeff 3 < 1 := by rw [rc3]; exact lt_of_le_of_ne (hP1 4) hne.2
    have hz1r : P.reverse.coeff 1 = 0 ∨ P.reverse.coeff 1 = 1 := by rw [rc1]; exact hz6
    have hz2r : P.reverse.coeff 2 = 0 ∨ P.reverse.coeff 2 = 1 := by rw [rc2]; exact hz5
    have hz5r : P.reverse.coeff 5 = 0 ∨ P.reverse.coeff 5 = 1 := by rw [rc5]; exact hz2
    have hz6r : P.reverse.coeff 6 = 0 ∨ P.reverse.coeff 6 = 1 := by rw [rc6]; exact hz1
    obtain ⟨e1, e2, e4, e5, e6⟩ := seven_p3 hz1r hz2r hz5r hz6r hb hb1 (hpr 4)
      (hqr 1) (hqr 2) (hqr 3) (hqr 4) (hqr 5) (hqr 6) (hqr 7) (hqr 8) (hqr 9) (hqr 10) (hqr 11)
      (hqr 12) (hqr 13) s1 s2 s3 s4 s5 s6 s7 s8 s10 s13
    have heq := eq_seven_trinomial hPr hdr7 hpr0 e1 e2 e4 e5 e6
    apply h1 (P.reverse.coeff 3) hb hb1 Q.reverse hQr hqr hqr0 (by rw [hdqr]; exact hdQ)
    · rw [← heq]; exact hRrzo
    · rw [← heq]; exact hgapr
  intro n
  rcases Nat.lt_or_ge 7 n with hn | hn
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))
  · have hp7 : P.coeff 7 = 1 := by rw [← hd]; exact hP.coeff_natDegree
    interval_cases n
    · exact Or.inr hp0
    · exact hz1
    · exact hz2
    · exact hz3
    · exact hz4
    · exact hz5
    · exact hz6
    · exact Or.inr hp7

theorem main : H1 → H2 → H3 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.H2 := by
  intro h1 h2 h3 P Q hP hQ hp hq hp0 hq0 h7 hlt hR hgap hPpal hQpal
  have hR' := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hR
  rcases Nat.lt_or_ge P.natDegree 8 with h8 | h8
  · rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff]
    exact deg_seven h1 h2 hP hQ hp hq hp0 hq0 hR' (by omega) (by omega) hgap
  · refine h3 P Q hP hQ hp hq hp0 hq0 h8 hlt hR hgap hPpal hQpal ?_
    intro k hk1 hkd hdvd b hb0 hb1 hPeq
    rw [hPeq] at hR'
    rcases hdvd with hd1 | hd2
    · exact trinomial_dvd_false hk1 hkd hd1 hb0 hb1 hq hq0 hR'
    · exact trinomial_rev_dvd_false hk1 hkd hd2 hb0 hb1 hQ hq hq0 hR'

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1
