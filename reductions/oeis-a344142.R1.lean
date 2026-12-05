import OMAStatements.S_oeis_a344142

/-!
# Sparsest irreducible 5-term polynomials over GF(2) (OEIS A344142)

Reduces `OMA.S_oeis_a344142.main` by:
1. Classifying all irreducible polynomials of degrees `1, 2, 3` over `ZMod 2`:
   `X`, `X + 1`, `X^2 + X + 1`, `X^3 + X + 1`, `X^3 + X^2 + 1`.
2. Proving the general `GF(2)` irreducibility criterion for degrees `4 ≤ d ≤ 7`:
   if `p.eval 0 ≠ 0`, `p.eval 1 ≠ 0`, `¬ (X^2 + X + 1) ∣ p`, and (for `6 ≤ d`)
   `¬ (X^3 + X + 1) ∣ p` and `¬ (X^3 + X^2 + 1) ∣ p`, then `Irreducible p`.
3. Unconditionally resolving `n = 4, 5, 6, 7` via explicit 5-term irreducibles
   (`X^4 + X^3 + X^2 + X + 1`, `X^5 + X^3 + X^2 + X + 1`, `X^6 + X^4 + X^2 + X + 1`,
   `X^7 + X^3 + X^2 + X + 1`).
4. Splitting `8 ≤ n` into `Even n` (`H1`) and `Odd n` (`H2`).
-/

namespace OMA.R_oeis_a344142_R1

open OMA.S_oeis_a344142
open Polynomial
open scoped Polynomial

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> (first | (left; rfl) | (right; rfl))

private lemma two_eq_zero_zmod2 : (2 : (ZMod 2)[X]) = 0 := by
  have : (2 : ZMod 2) = 0 := by decide
  rw [← Polynomial.C_ofNat, this, Polynomial.C_0]

private lemma three_eq_one_zmod2 : (3 : (ZMod 2)[X]) = 1 := by
  have : (3 : ZMod 2) = 1 := by decide
  rw [← Polynomial.C_ofNat, this, Polynomial.C_1]

private lemma not_dvd_of_eq_mul_add {p q0 u r : (ZMod 2)[X]}
    (hp : p = q0 * u + r) (hr0 : r ≠ 0) (hrd : r.natDegree < q0.natDegree) :
    ¬ q0 ∣ p := by
  rintro ⟨k, hk⟩
  have hdiv : q0 ∣ r := by
    refine ⟨k - u, ?_⟩
    have h1 : q0 * u + r = q0 * k := by rw [← hp, hk]
    calc r = (q0 * u + r) - q0 * u := by ring
      _ = q0 * k - q0 * u := by rw [h1]
      _ = q0 * (k - u) := by ring
  have hle := Polynomial.natDegree_le_of_dvd hdiv hr0
  omega

private lemma exists_irred_factor_of_not_irreducible {p : (ZMod 2)[X]}
    (hp : 4 ≤ p.natDegree) (hn : ¬ Irreducible p) :
    ∃ q : (ZMod 2)[X], Irreducible q ∧ q ∣ p ∧ 1 ≤ q.natDegree ∧ q.natDegree ≤ p.natDegree / 2 := by
  have hp0 : p ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hp; omega
  have hnu : ¬ IsUnit p := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff] at hn
  push Not at hn
  rcases hn hnu with ⟨u, v, huv, hu, hv⟩
  have hu0 : u ≠ 0 := fun h => hp0 (by rw [huv, h, zero_mul])
  have hv0 : v ≠ 0 := fun h => hp0 (by rw [huv, h, mul_zero])
  have hu_pos : 1 ≤ u.natDegree := by
    by_contra h0
    have : u.natDegree = 0 := by omega
    exact hu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (le_antisymm (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp this)
        (Polynomial.zero_le_degree_iff.mpr hu0)))
  have hv_pos : 1 ≤ v.natDegree := by
    by_contra h0
    have : v.natDegree = 0 := by omega
    exact hv (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (le_antisymm (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp this)
        (Polynomial.zero_le_degree_iff.mpr hv0)))
  have hsum : u.natDegree + v.natDegree = p.natDegree := by
    rw [← Polynomial.natDegree_mul hu0 hv0, ← huv]
  have hmin : ∃ w : (ZMod 2)[X], w ∣ p ∧ 1 ≤ w.natDegree ∧ w.natDegree ≤ p.natDegree / 2 := by
    by_cases hle : u.natDegree ≤ p.natDegree / 2
    · exact ⟨u, ⟨v, huv⟩, hu_pos, hle⟩
    · exact ⟨v, ⟨u, by rw [huv, mul_comm]⟩, hv_pos, by omega⟩
  rcases hmin with ⟨w, hwp, hw1, hwhalf⟩
  obtain ⟨q, hqirr, hqw⟩ := Polynomial.exists_irreducible_of_natDegree_pos (by omega : 0 < w.natDegree)
  have hq0 : q ≠ 0 := hqirr.ne_zero
  have hw0 : w ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hw1; omega
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra h0
    have : q.natDegree = 0 := by omega
    exact hqirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (le_antisymm (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp this)
        (Polynomial.zero_le_degree_iff.mpr hq0)))
  have hq_le : q.natDegree ≤ w.natDegree := Polynomial.natDegree_le_of_dvd hqw hw0
  exact ⟨q, hqirr, dvd_trans hqw hwp, hq_pos, le_trans hq_le hwhalf⟩

private lemma eval_eq_zero_of_deg_one {q : (ZMod 2)[X]} (hq : q.natDegree = 1) :
    q.eval 0 = 0 ∨ q.eval 1 = 0 := by
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : q.natDegree ≤ 1)
  have hq0 : q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hq; omega
  have hc1 : q.coeff 1 = 1 := by
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    rw [Polynomial.leadingCoeff, hq] at hlc
    rcases zmod2_cases (q.coeff 1) with h | h
    · exact absurd h hlc
    · exact h
  rcases zmod2_cases (q.coeff 0) with hc0 | hc0
  · left; rw [hlin, hc0, hc1]; simp
  · right; rw [hlin, hc0, hc1]; simp; decide

private lemma eval_ne_zero_of_irred {q : (ZMod 2)[X]} (hq : 2 ≤ q.natDegree)
    (hirr : Irreducible q) (a : ZMod 2) : q.eval a ≠ 0 := by
  intro h
  rcases Polynomial.dvd_iff_isRoot.mpr h with ⟨k, hk⟩
  rcases hirr.isUnit_or_isUnit hk with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at this
  · have hq0 : q ≠ 0 := hirr.ne_zero
    have hk0 : k ≠ 0 := fun h0 => hq0 (by rw [hk, h0, mul_zero])
    have hkdeg : k.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hk0
    rw [← hk, Polynomial.natDegree_X_sub_C, hkdeg] at this
    omega

private lemma poly_eq_of_natDegree_le_three (q : (ZMod 2)[X]) (hq : q.natDegree ≤ 3) :
    q = Polynomial.C (q.coeff 3) * X ^ 3 + Polynomial.C (q.coeff 2) * X ^ 2 +
        Polynomial.C (q.coeff 1) * X + Polynomial.C (q.coeff 0) := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  rcases lt_trichotomy n 3 with hn3 | rfl | hn3
  · interval_cases n <;> simp
  · simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have h1 : n ≠ 0 := by omega
    have h2 : 1 ≠ n := by omega
    have h3 : n ≠ 2 := by omega
    have h4 : n ≠ 3 := by omega
    simp [h1, h2, h3, h4]

private lemma deg_two_irred_eq {q : (ZMod 2)[X]} (hq : q.natDegree = 2) (hirr : Irreducible q) :
    q = X ^ 2 + X + 1 := by
  have hne0 := eval_ne_zero_of_irred (by omega) hirr 0
  have hne1 := eval_ne_zero_of_irred (by omega) hirr 1
  have hrepr := poly_eq_of_natDegree_le_three q (by omega)
  have hc3 : q.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hc2 : q.coeff 2 = 1 := by
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    rw [Polynomial.leadingCoeff, hq] at hlc
    rcases zmod2_cases (q.coeff 2) with h | h
    · exact absurd h hlc
    · exact h
  rw [hc3, hc2, Polynomial.C_0, Polynomial.C_1, zero_mul, zero_add, one_mul] at hrepr
  rcases zmod2_cases (q.coeff 0) with c0 | c0
  · exfalso; apply hne0; rw [hrepr, c0]; simp
  · rcases zmod2_cases (q.coeff 1) with c1 | c1
    · exfalso; apply hne1; rw [hrepr, c0, c1]; simp; decide
    · rw [hrepr, c0, c1]; simp

private lemma deg_three_irred_eq {q : (ZMod 2)[X]} (hq : q.natDegree = 3) (hirr : Irreducible q) :
    q = X ^ 3 + X + 1 ∨ q = X ^ 3 + X ^ 2 + 1 := by
  have hne0 := eval_ne_zero_of_irred (by omega) hirr 0
  have hne1 := eval_ne_zero_of_irred (by omega) hirr 1
  have hrepr := poly_eq_of_natDegree_le_three q (by omega)
  have hc3 : q.coeff 3 = 1 := by
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    rw [Polynomial.leadingCoeff, hq] at hlc
    rcases zmod2_cases (q.coeff 3) with h | h
    · exact absurd h hlc
    · exact h
  rw [hc3, Polynomial.C_1, one_mul] at hrepr
  rcases zmod2_cases (q.coeff 0) with c0 | c0
  · exfalso; apply hne0; rw [hrepr, c0]; simp
  · rcases zmod2_cases (q.coeff 2) with c2 | c2 <;> rcases zmod2_cases (q.coeff 1) with c1 | c1
    · exfalso; apply hne1; rw [hrepr, c0, c1, c2]; simp; decide
    · left; rw [hrepr, c0, c1, c2]; simp
    · right; rw [hrepr, c0, c1, c2]; simp
    · exfalso; apply hne1; rw [hrepr, c0, c1, c2]; simp; decide

private lemma irreducible_of_no_deg_123_div {p : (ZMod 2)[X]}
    (hp4 : 4 ≤ p.natDegree) (hp7 : p.natDegree ≤ 7)
    (he0 : p.eval 0 ≠ 0) (he1 : p.eval 1 ≠ 0)
    (hd2 : ¬ (X ^ 2 + X + 1) ∣ p)
    (hd3a : p.natDegree < 6 ∨ ¬ (X ^ 3 + X + 1) ∣ p)
    (hd3b : p.natDegree < 6 ∨ ¬ (X ^ 3 + X ^ 2 + 1) ∣ p) :
    Irreducible p := by
  by_contra hnot
  obtain ⟨q, hqirr, hqp, hq1, hqhalf⟩ := exists_irred_factor_of_not_irreducible hp4 hnot
  have hq3 : q.natDegree ≤ 3 := by omega
  interval_cases hqd : q.natDegree
  · rcases eval_eq_zero_of_deg_one hqd with hr | hr
    · exact he0 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hqp hr)
    · exact he1 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hqp hr)
  · rw [deg_two_irred_eq hqd hqirr] at hqp
    exact hd2 hqp
  · have hp6 : 6 ≤ p.natDegree := by omega
    rcases deg_three_irred_eq hqd hqirr with rfl | rfl
    · rcases hd3a with hlt | hnd
      · omega
      · exact hnd hqp
    · rcases hd3b with hlt | hnd
      · omega
      · exact hnd hqp

private lemma support_five_terms {d c b a : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (X ^ d + X ^ c + X ^ b + X ^ a + 1 : (ZMod 2)[X]).support.card = 5 := by
  have hsup : (X ^ d + X ^ c + X ^ b + X ^ a + 1 : (ZMod 2)[X]).support = {0, a, b, c, d} := by
    ext k
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases hk0 : k = 0 <;> by_cases hka : k = a <;> by_cases hkb : k = b <;>
    by_cases hkc : k = c <;> by_cases hkd : k = d <;>
    simp [hk0, hka, hkb, hkc, hkd,
      show (0 : ℕ) ≠ a by omega, show (0 : ℕ) ≠ b by omega, show (0 : ℕ) ≠ c by omega, show (0 : ℕ) ≠ d by omega,
      show a ≠ 0 by omega, show b ≠ 0 by omega, show c ≠ 0 by omega, show d ≠ 0 by omega,
      show a ≠ b by omega, show a ≠ c by omega, show a ≠ d by omega,
      show b ≠ a by omega, show c ≠ a by omega, show d ≠ a by omega,
      show b ≠ c by omega, show b ≠ d by omega,
      show c ≠ b by omega, show d ≠ b by omega,
      show c ≠ d by omega, show d ≠ c by omega]
    
  rw [hsup]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;>
  omega

private lemma deg_q2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
private lemma deg_q3a : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
private lemma deg_q3b : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!

private lemma solve_four :
    ∃ p : (ZMod 2)[X], p.natDegree = 4 ∧ p.support.card = 5 ∧ Irreducible p := by
  have hdeg : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
  refine ⟨X ^ 4 + X ^ 3 + X ^ 2 + X + 1, hdeg, ?_, ?_⟩
  · simpa using support_five_terms (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 4)
  · apply irreducible_of_no_deg_123_div (by omega) (by omega)
    · simp
    · simp; decide
    · exact not_dvd_of_eq_mul_add (u := X ^ 2) (r := X + 1)
        (by ring_nf)
        (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this)
        (by have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by { compute_degree! }; rw [h1, deg_q2]; omega)
    · left; omega
    · left; omega

private lemma solve_five :
    ∃ p : (ZMod 2)[X], p.natDegree = 5 ∧ p.support.card = 5 ∧ Irreducible p := by
  have hdeg : (X ^ 5 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 5 := by compute_degree!
  refine ⟨X ^ 5 + X ^ 3 + X ^ 2 + X + 1, hdeg, ?_, ?_⟩
  · simpa using support_five_terms (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 5)
  · apply irreducible_of_no_deg_123_div (by omega) (by omega)
    · simp
    · simp; decide
    · exact not_dvd_of_eq_mul_add (u := X ^ 3 + X ^ 2 + X + 1) (r := X)
        (by ring_nf; simp [two_eq_zero_zmod2, three_eq_one_zmod2])
        Polynomial.X_ne_zero
        (by have h1 : (X : (ZMod 2)[X]).natDegree = 1 := by { compute_degree! }; rw [h1, deg_q2]; omega)
    · left; omega
    · left; omega

private lemma solve_six :
    ∃ p : (ZMod 2)[X], p.natDegree = 6 ∧ p.support.card = 5 ∧ Irreducible p := by
  have hdeg : (X ^ 6 + X ^ 4 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 6 := by compute_degree!
  refine ⟨X ^ 6 + X ^ 4 + X ^ 2 + X + 1, hdeg, ?_, ?_⟩
  · simpa using support_five_terms (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 4) (by decide : 4 < 6)
  · apply irreducible_of_no_deg_123_div (by omega) (by omega)
    · simp
    · simp; decide
    · exact not_dvd_of_eq_mul_add (u := X ^ 4 + X ^ 3 + X ^ 2) (r := X + 1)
        (by ring_nf; simp [two_eq_zero_zmod2, three_eq_one_zmod2])
        (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this)
        (by have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by { compute_degree! }; rw [h1, deg_q2]; omega)
    · right
      exact not_dvd_of_eq_mul_add (u := X ^ 3 + 1) (r := X ^ 2)
        (by ring_nf; simp [two_eq_zero_zmod2])
        (pow_ne_zero 2 Polynomial.X_ne_zero)
        (by have h1 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by { compute_degree! }; rw [h1, deg_q3a]; omega)
    · right
      exact not_dvd_of_eq_mul_add (u := X ^ 3 + X ^ 2 + 1) (r := X ^ 2 + X)
        (by ring_nf; simp [two_eq_zero_zmod2, three_eq_one_zmod2])
        (by intro h; have := congrArg (Polynomial.coeff · 1) h; simp at this)
        (by have h1 : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by { compute_degree! }; rw [h1, deg_q3b]; omega)

private lemma solve_seven :
    ∃ p : (ZMod 2)[X], p.natDegree = 7 ∧ p.support.card = 5 ∧ Irreducible p := by
  have hdeg : (X ^ 7 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 7 := by compute_degree!
  refine ⟨X ^ 7 + X ^ 3 + X ^ 2 + X + 1, hdeg, ?_, ?_⟩
  · simpa using support_five_terms (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 7)
  · apply irreducible_of_no_deg_123_div (by omega) (by omega)
    · simp
    · simp; decide
    · exact not_dvd_of_eq_mul_add (u := X ^ 5 + X ^ 4 + X ^ 2) (r := X + 1)
        (by ring_nf; simp [two_eq_zero_zmod2])
        (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this)
        (by have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by { compute_degree! }; rw [h1, deg_q2]; omega)
    · right
      exact not_dvd_of_eq_mul_add (u := X ^ 4 + X ^ 2 + X) (r := X ^ 2 + 1)
        (by ring_nf; simp [two_eq_zero_zmod2, three_eq_one_zmod2])
        (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this)
        (by have h1 : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by { compute_degree! }; rw [h1, deg_q3a]; omega)
    · right
      exact not_dvd_of_eq_mul_add (u := X ^ 4 + X ^ 3 + X ^ 2) (r := X + 1)
        (by ring_nf; simp [two_eq_zero_zmod2])
        (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this)
        (by have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by { compute_degree! }; rw [h1, deg_q3b]; omega)

/-- Even degree `8 ≤ n` case. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Even n →
    ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p

/-- Odd degree `9 ≤ n` case. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Odd n →
    ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344142.main := by
  intro h1 h2 n hn
  by_cases h4 : n = 4
  · subst h4; exact solve_four
  · by_cases h5 : n = 5
    · subst h5; exact solve_five
    · by_cases h6 : n = 6
      · subst h6; exact solve_six
      · by_cases h7 : n = 7
        · subst h7; exact solve_seven
        · have hn8 : 8 ≤ n := by omega
          rcases Nat.even_or_odd n with he | ho
          · exact h1 n hn8 he
          · exact h2 n hn8 ho

end OMA.R_oeis_a344142_R1
