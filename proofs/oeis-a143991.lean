import OMAStatements.S_oeis_a143991
import Mathlib

namespace OMA_A143991

open MeasureTheory Filter Topology Real Complex
open scoped FourierTransform BigOperators ContDiff

/-! ### Part 1: Reverse Bessel integers `y n` and their arithmetic properties -/

private def y : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (2 * n + 1) * y (n + 1) + y n

private def oddFact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddFact k

private lemma y_mod4_period (n : ℕ) :
    y (n + 12) % 4 = y n % 4 ∧ y (n + 13) % 4 = y (n + 1) % 4 := by
  induction n with
  | zero =>
    constructor <;> decide
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : y (n + 14) = (2 * (n + 12) + 1) * y (n + 13) + y (n + 12) := rfl
    have h2 : y (n + 2) = (2 * n + 1) * y (n + 1) + y n := rfl
    rw [h1, h2]
    have h12 : (2 * (n + 12) + 1) % 4 = (2 * n + 1) % 4 := by omega
    rw [Nat.add_mod, Nat.mul_mod, h12, ih.1, ih.2]
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod]

private lemma y_mod4_eq_mod12 (n : ℕ) : y n % 4 = y (n % 12) % 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 12
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : 12 ≤ n := Nat.le_of_not_lt hlt
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      rw [(y_mod4_period m).1, ih m (by omega)]
      congr 2
      omega

private lemma not_four_dvd_y (n : ℕ) : ¬ 4 ∣ y n := by
  intro h
  have h0 : y n % 4 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [y_mod4_eq_mod12] at h0
  have hlt : n % 12 < 12 := Nat.mod_lt n (by omega)
  generalize n % 12 = r at h0 hlt
  interval_cases r <;> simp_all [y]

private lemma choose_step_identity (n k : ℕ) :
    (2 * k + 1) * (n + k + 3).choose (2 * k + 2) =
      (2 * k + 1) * (n + k + 1).choose (2 * k + 2) +
        (2 * n + 3) * (n + k + 1).choose (2 * k) := by
  by_cases h : n + k + 1 < 2 * k
  · have h1 : n + k + 3 < 2 * k + 2 := by omega
    have h2 : n + k + 1 < 2 * k + 2 := by omega
    rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, Nat.choose_eq_zero_of_lt h]
    simp
  · push Not at h
    set m := n + k + 1
    set r := 2 * k
    have hpas : (m + 2).choose (r + 2) =
        (m + 1).choose (r + 1) + m.choose (r + 1) + m.choose (r + 2) := by
      have h1 : (m + 2).choose (r + 2) = (m + 1).choose (r + 1) + (m + 1).choose (r + 2) :=
        Nat.choose_succ_succ (m + 1) (r + 1)
      have h2 : (m + 1).choose (r + 2) = m.choose (r + 1) + m.choose (r + 2) :=
        Nat.choose_succ_succ m (r + 1)
      omega
    have hmul2 : (r + 1) * m.choose (r + 1) = (m - r) * m.choose r := by
      simpa [Nat.mul_comm] using (Nat.choose_succ_right_eq m r)
    have hmul1 : (r + 1) * (m + 1).choose (r + 1) = (m + 1) * m.choose r := by
      have hstep : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
        Nat.choose_succ_succ m r
      have hmr : (r + 1) + (m - r) = m + 1 := by omega
      calc (r + 1) * (m + 1).choose (r + 1)
          = (r + 1) * m.choose r + (r + 1) * m.choose (r + 1) := by rw [hstep]; ring
        _ = (r + 1) * m.choose r + (m - r) * m.choose r := by rw [hmul2]
        _ = ((r + 1) + (m - r)) * m.choose r := by ring
        _ = (m + 1) * m.choose r := by rw [hmr]
    have hsum : (m + 1) + (m - r) = 2 * n + 3 := by omega
    calc (r + 1) * (m + 2).choose (r + 2)
        = (r + 1) * (m + 1).choose (r + 1) + (r + 1) * m.choose (r + 1) +
            (r + 1) * m.choose (r + 2) := by rw [hpas]; ring
      _ = (m + 1) * m.choose r + (m - r) * m.choose r +
            (r + 1) * m.choose (r + 2) := by rw [hmul1, hmul2]
      _ = (r + 1) * m.choose (r + 2) + ((m + 1) + (m - r)) * m.choose r := by ring
      _ = (r + 1) * m.choose (r + 2) + (2 * n + 3) * m.choose r := by rw [hsum]

private def S (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), oddFact k * (n + k).choose (2 * k)

private lemma S_recurrence (n : ℕ) : S (n + 2) = (2 * n + 3) * S (n + 1) + S n := by
  have hterm : ∀ k, oddFact (k + 1) * (n + 2 + (k + 1)).choose (2 * (k + 1)) =
      oddFact (k + 1) * (n + (k + 1)).choose (2 * (k + 1)) +
        (2 * n + 3) * (oddFact k * (n + 1 + k).choose (2 * k)) := by
    intro k
    have hc := choose_step_identity n k
    have h1 : n + 2 + (k + 1) = n + k + 3 := by omega
    have h2 : n + (k + 1) = n + k + 1 := by omega
    have h3 : n + 1 + k = n + k + 1 := by omega
    have h4 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, h2, h3, h4, oddFact]
    calc (2 * k + 1) * oddFact k * (n + k + 3).choose (2 * k + 2)
        = oddFact k * ((2 * k + 1) * (n + k + 3).choose (2 * k + 2)) := by ring
      _ = oddFact k * ((2 * k + 1) * (n + k + 1).choose (2 * k + 2) +
            (2 * n + 3) * (n + k + 1).choose (2 * k)) := by rw [hc]
      _ = (2 * k + 1) * oddFact k * (n + k + 1).choose (2 * k + 2) +
            (2 * n + 3) * (oddFact k * (n + k + 1).choose (2 * k)) := by ring
  have hS2 : S (n + 2) = 1 + ∑ k ∈ Finset.range (n + 2),
      oddFact (k + 1) * (n + 2 + (k + 1)).choose (2 * (k + 1)) := by
    unfold S
    rw [Finset.sum_range_succ']
    simp [oddFact]
    ring
  have hSn : S n = 1 + ∑ k ∈ Finset.range (n + 2),
      oddFact (k + 1) * (n + (k + 1)).choose (2 * (k + 1)) := by
    have hz1 : (n + (n + 1)).choose (2 * (n + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hz2 : (n + (n + 2)).choose (2 * (n + 2)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hr : ∑ k ∈ Finset.range (n + 2), oddFact (k + 1) * (n + (k + 1)).choose (2 * (k + 1)) =
        ∑ k ∈ Finset.range n, oddFact (k + 1) * (n + (k + 1)).choose (2 * (k + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hz1, hz2]
      simp
    rw [hr]
    unfold S
    rw [Finset.sum_range_succ']
    simp [oddFact]
    ring
  rw [hS2, hSn]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold S
  ring

private lemma y_succ_eq_S (n : ℕ) : y (n + 1) = S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [y, S, oddFact]
    | 1 => simp [y, S, oddFact, Finset.sum_range_succ]
    | m + 2 =>
      have hy : y (m + 3) = (2 * m + 3) * y (m + 2) + y (m + 1) := by
        change (2 * (m + 1) + 1) * y (m + 2) + y (m + 1) = _
        ring
      rw [hy, ih (m + 1) (by omega), ih m (by omega), S_recurrence]

private lemma odd_prime_dvd_oddFact {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpk : p ≤ 2 * k) :
    p ∣ oddFact k := by
  have hodd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | h
    · exact absurd rfl hp2
    · exact h
  induction k with
  | zero => omega
  | succ k ih =>
    rw [oddFact]
    by_cases heq : p = 2 * k + 1
    · rw [heq]; exact dvd_mul_right _ _
    · have hle : p ≤ 2 * k := by omega
      exact dvd_mul_of_dvd_right (ih hle) _

private lemma y_prime_mod_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (y p : ZMod p) = 1 ∧ (y (p + 1) : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hterm_dvd : ∀ (a k : ℕ), a < p → p ≤ a + k → 1 ≤ k → k < p →
      p ∣ oddFact k * (a + k).choose (2 * k) := by
    intro a k hap hpak hk1 hkp
    by_cases h2k : p ≤ 2 * k
    · exact dvd_mul_of_dvd_left (odd_prime_dvd_oddFact hp hp2 h2k) _
    · push Not at h2k
      refine dvd_mul_of_dvd_right ?_ _
      have hsub : (a + k) - 2 * k < p := by omega
      exact hp.dvd_choose h2k hsub hpak
  have hyp : (y p : ZMod p) = 1 := by
    have h1 : y p = S (p - 1) := by
      have := y_succ_eq_S (p - 1)
      rwa [Nat.sub_add_cancel (by omega)] at this
    rw [h1, S, Finset.sum_range_succ']
    push_cast
    have hsum0 : ∑ x ∈ Finset.range (p - 1),
        ((oddFact (x + 1) : ZMod p) * (((p - 1 + (x + 1)).choose (2 * (x + 1)) : ℕ) : ZMod p)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact hterm_dvd (p - 1) (x + 1) (by omega) (by omega) (by omega) (by omega)
    rw [hsum0]
    simp [oddFact]
  have hypm1 : (y (p - 1) : ZMod p) = 2 := by
    have h1 : y (p - 1) = S (p - 2) := by
      have := y_succ_eq_S (p - 2)
      have h2 : p - 2 + 1 = p - 1 := by omega
      rwa [h2] at this
    rw [h1, S]
    have hr : p - 2 + 1 = (p - 3) + 2 := by omega
    rw [hr, Finset.sum_range_succ', Finset.sum_range_succ']
    push_cast
    have hsum0 : ∑ x ∈ Finset.range (p - 3),
        ((oddFact (x + 1 + 1) : ZMod p) *
          (((p - 2 + (x + 1 + 1)).choose (2 * (x + 1 + 1)) : ℕ) : ZMod p)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact hterm_dvd (p - 2) (x + 1 + 1) (by omega) (by omega) (by omega) (by omega)
    have hchoose2 : (((p - 1).choose 2 : ℕ) : ZMod p) = 1 := by
      have h2c : 2 * (p - 1).choose 2 = (p - 1) * (p - 2) := by
        rw [Nat.choose_two_right]
        have hdiv : 2 ∣ (p - 1) * (p - 1 - 1) := by
          exact even_iff_two_dvd.mp (Nat.even_mul_pred_self (p - 1))
        have hsub : p - 1 - 1 = p - 2 := by omega
        rw [hsub] at hdiv ⊢
        exact Nat.mul_div_cancel' hdiv
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h2z
        rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, ZMod.natCast_eq_zero_iff] at h2z
        have := Nat.le_of_dvd (by omega) h2z
        omega
      have hz : (2 : ZMod p) * (((p - 1).choose 2 : ℕ) : ZMod p) = (2 : ZMod p) * 1 := by
        have hcast : ((2 * (p - 1).choose 2 : ℕ) : ZMod p) = (((p - 1) * (p - 2) : ℕ) : ZMod p) :=
          congrArg Nat.cast h2c
        push_cast at hcast
        have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self]; simp
        have hp2z : ((p - 2 : ℕ) : ZMod p) = -2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ p), ZMod.natCast_self]; simp
        rw [hp1, hp2z] at hcast
        simpa using hcast
      exact mul_left_cancel₀ h2ne hz
    have hidx : p - 2 + 1 = p - 1 := by omega
    rw [hsum0, hidx]
    simp [oddFact, hchoose2]
    ring
  refine ⟨hyp, ?_⟩
  have hrec : y (p + 1) = (2 * (p - 1) + 1) * y p + y (p - 1) := by
    have hpa : p + 1 = (p - 1) + 2 := by omega
    conv_lhs => rw [hpa]
    change (2 * (p - 1) + 1) * y (p - 1 + 1) + y (p - 1) = _
    rw [Nat.sub_add_cancel (by omega)]
  have hcast : (y (p + 1) : ZMod p) =
      (((2 * (p - 1) + 1 : ℕ) : ZMod p)) * (y p : ZMod p) + (y (p - 1) : ZMod p) := by
    rw [hrec]; push_cast; rfl
  have hcoef : ((2 * (p - 1) + 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self]
    simp
    ring
  rw [hcast, hcoef, hyp, hypm1]
  ring

private lemma y_mod_prime_period {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    (y (m + p) : ZMod p) = (y m : ZMod p) ∧
    (y (m + 1 + p) : ZMod p) = (y (m + 1) : ZMod p) := by
  induction m with
  | zero =>
    have h := y_prime_mod_zmod hp hp2
    simpa [y, add_comm] using h
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : y (m + 1 + 1 + p) = (2 * (m + p) + 1) * y (m + 1 + p) + y (m + p) := by
      have ha : m + 1 + 1 + p = (m + p) + 2 := by omega
      have hb : m + 1 + p = (m + p) + 1 := by omega
      rw [ha, hb]; rfl
    have h2 : y (m + 1 + 1) = (2 * m + 1) * y (m + 1) + y m := rfl
    rw [h1, h2]
    push_cast
    rw [ih.1, ih.2]
    simp

private lemma not_odd_prime_dvd_y {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ n) :
    ¬ p ∣ y n := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hdvd
  have hmod : ∀ k : ℕ, (y (p * k) : ZMod p) = 1 := by
    intro k
    induction k with
    | zero => simp [y]
    | succ k ih =>
      have : p * (k + 1) = p * k + p := by ring
      rw [this, (y_mod_prime_period hp hp2 (p * k)).1, ih]
  intro h
  have hz : (y (p * k) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [hmod k] at hz
  exact one_ne_zero hz

private lemma gcd_mul_cancel_right_of_coprime {a b c : ℕ} (h : Nat.Coprime a b) :
    Nat.gcd a (b * c) = Nat.gcd a c := by
  rw [Nat.gcd_comm a (b * c), h.symm.gcd_mul_left_cancel c, Nat.gcd_comm]

private lemma gcd_y_eq {n : ℕ} (hn : 0 < n) :
    Nat.gcd (y n) (2 ^ n * n.factorial) = Nat.gcd (y n) (2 ^ (n - 1) * (n - 1).factorial) := by
  by_cases hn1 : n = 1
  · subst hn1; simp [y]
  have hn2 : 2 ≤ n := by omega
  set D₂ := 2 ^ (n - 1) * (n - 1).factorial
  have hD1 : 2 ^ n * n.factorial = (2 * n) * D₂ := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ']
    have hfac : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [Nat.factorial_succ, Nat.sub_add_cancel hn]
    rw [hpow, hfac]
    dsimp [D₂]
    ring
  rw [hD1]
  have hcop_odd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → ¬ p ∣ y n :=
    fun p hp hp2 hpn => not_odd_prime_dvd_y hp hp2 hpn
  have h2D2 : 2 ∣ D₂ := by
    dsimp [D₂]
    refine dvd_mul_of_dvd_left ?_ _
    exact dvd_pow_self 2 (by omega)
  set e := n.factorization 2
  set m := n / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  have hnm : n = 2 ^ e * m := (Nat.mul_div_cancel' h2e_dvd).symm
  have hm_odd : ¬ 2 ∣ m := by
    intro h2m
    have hpow : 2 ^ (e + 1) ∣ n := by
      rw [hnm, pow_succ]
      exact Nat.mul_dvd_mul_left (2 ^ e) h2m
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow
    omega
  have hm_cop : Nat.Coprime (y n) m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
    have hpy : p ∣ y n := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hp2 : p ≠ 2 := fun h => hm_odd (h ▸ hpm)
    have hpn : p ∣ n := dvd_trans hpm (by rw [hnm]; exact dvd_mul_left _ _)
    exact hcop_odd p hp hp2 hpn hpy
  have hstep1 : Nat.gcd (y n) (2 * n * D₂) = Nat.gcd (y n) (2 ^ (e + 1) * D₂) := by
    have heq : 2 * n * D₂ = m * (2 ^ (e + 1) * D₂) := by
      rw [hnm, pow_succ']; ring
    rw [heq]
    exact gcd_mul_cancel_right_of_coprime hm_cop
  rw [hstep1]
  by_cases h2y : 2 ∣ y n
  · obtain ⟨u, hu⟩ := h2y
    have hu_odd : ¬ 2 ∣ u := by
      intro h2u
      apply not_four_dvd_y n
      obtain ⟨v, hv⟩ := h2u
      exact ⟨v, by rw [hu, hv]; ring⟩
    have hu_cop : Nat.Coprime u (2 ^ (e + 1)) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hu_odd).symm.pow_right (e + 1)
    obtain ⟨d, hd⟩ := h2D2
    have hLHS : Nat.gcd (y n) (2 ^ (e + 1) * D₂) = 2 * Nat.gcd u (2 ^ (e + 1) * d) := by
      rw [hu, hd]
      have : 2 ^ (e + 1) * (2 * d) = 2 * (2 ^ (e + 1) * d) := by ring
      rw [this, Nat.gcd_mul_left]
    have hRHS : Nat.gcd (y n) D₂ = 2 * Nat.gcd u d := by
      rw [hu, hd, Nat.gcd_mul_left]
    rw [hLHS, hRHS, gcd_mul_cancel_right_of_coprime hu_cop]
  · have hy_cop : Nat.Coprime (y n) (2 ^ (e + 1)) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2y).symm.pow_right (e + 1)
    exact gcd_mul_cancel_right_of_coprime hy_cop

private lemma rat_num_div_nat_eq (a b : ℕ) (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).num = ((a / Nat.gcd a b : ℕ) : ℤ) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb)
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hb_div_pos : 0 < b / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hgb) hg_pos
  have hcop : Nat.Coprime (a / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq : (a : ℚ) / (b : ℚ) = (((a / g : ℕ) : ℤ) : ℚ) / (((b / g : ℕ) : ℤ) : ℚ) := by
    have ha : (a : ℚ) = (a / g : ℕ) * (g : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hga).symm
    have hbq : (b : ℚ) = (b / g : ℕ) * (g : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hgb).symm
    have hgne : (g : ℚ) ≠ 0 := by positivity
    rw [ha, hbq]
    push_cast
    exact mul_div_mul_right _ _ hgne
  rw [hq]
  have hcop' : (((a / g : ℕ) : ℤ).natAbs).Coprime (((b / g : ℕ) : ℤ).natAbs) := hcop
  exact Rat.num_div_eq_of_coprime (a := ((a / g : ℕ) : ℤ)) (b := ((b / g : ℕ) : ℤ))
    (by positivity) hcop'

/-! ### Part 2: Exact Taylor coefficients of `G x = exp (1 - √(1 - x))` -/

private lemma contDiffOn_G : ContDiffOn ℝ ∞ OMA.S_oeis_a143991.G (Set.Iio 1) := by
  unfold OMA.S_oeis_a143991.G
  refine ContDiffOn.exp ?_
  refine contDiffOn_const.sub ?_
  refine ContDiffOn.sqrt ?_ (fun x hx => by simp [Set.mem_Iio] at hx; linarith)
  exact contDiffOn_const.sub contDiffOn_id

private lemma contDiffOn_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Iio 1)) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv k f) (Set.Iio 1) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Iio (by simp)

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
  simpa using (hasDerivAt_id x).const_sub (1 : ℝ)

private lemma hasDerivAt_sqrt_one_sub {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - x))) x := by
  have h1 : 0 < 1 - x := by linarith
  have h := (Real.hasDerivAt_sqrt h1.ne').comp x (hasDerivAt_one_sub x)
  have heq : (fun x => Real.sqrt x) ∘ (fun t => 1 - t) = fun t => Real.sqrt (1 - t) := rfl
  rw [heq] at h
  rw [show -1 / (2 * Real.sqrt (1 - x)) = 1 / (2 * Real.sqrt (1 - x)) * -1 by ring]
  exact h

private lemma hasDerivAt_G {x : ℝ} (hx : x < 1) :
    HasDerivAt OMA.S_oeis_a143991.G
      (OMA.S_oeis_a143991.G x / (2 * Real.sqrt (1 - x))) x := by
  unfold OMA.S_oeis_a143991.G
  have hsqrt := hasDerivAt_sqrt_one_sub hx
  have hinner : HasDerivAt (fun t : ℝ => 1 - Real.sqrt (1 - t))
      (1 / (2 * Real.sqrt (1 - x))) x := by
    have h := hsqrt.const_sub (1 : ℝ)
    rw [show 1 / (2 * Real.sqrt (1 - x)) = -(-1 / (2 * Real.sqrt (1 - x))) by ring]
    exact h
  have hexp := hinner.exp
  rw [show Real.exp (1 - Real.sqrt (1 - x)) / (2 * Real.sqrt (1 - x)) =
      Real.exp (1 - Real.sqrt (1 - x)) * (1 / (2 * Real.sqrt (1 - x))) by ring]
  exact hexp

private lemma deriv_G_eq {x : ℝ} (hx : x < 1) :
    deriv OMA.S_oeis_a143991.G x = OMA.S_oeis_a143991.G x / (2 * Real.sqrt (1 - x)) :=
  (hasDerivAt_G hx).deriv

private lemma G_ode {x : ℝ} (hx : x < 1) :
    4 * (1 - x) * iteratedDeriv 2 OMA.S_oeis_a143991.G x -
      2 * iteratedDeriv 1 OMA.S_oeis_a143991.G x - OMA.S_oeis_a143991.G x = 0 := by
  have h1 : 0 < 1 - x := by linarith
  have hsq : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1
  have hsq2 : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt h1.le
  have hsqrt := hasDerivAt_sqrt_one_sub hx
  have h2sqrt : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (1 - t))
      (-1 / Real.sqrt (1 - x)) x := by
    have h := hsqrt.const_mul (2 : ℝ)
    rw [show -1 / Real.sqrt (1 - x) = 2 * (-1 / (2 * Real.sqrt (1 - x))) by
      field_simp [hsq.ne']]
    exact h
  have hG' : HasDerivAt (fun t : ℝ => OMA.S_oeis_a143991.G t / (2 * Real.sqrt (1 - t)))
      ((OMA.S_oeis_a143991.G x / (2 * Real.sqrt (1 - x)) * (2 * Real.sqrt (1 - x)) -
        OMA.S_oeis_a143991.G x * (-1 / Real.sqrt (1 - x))) / (2 * Real.sqrt (1 - x)) ^ 2) x :=
    (hasDerivAt_G hx).div h2sqrt (by positivity)
  have heq_nhds : deriv OMA.S_oeis_a143991.G =ᶠ[𝓝 x]
      fun t => OMA.S_oeis_a143991.G t / (2 * Real.sqrt (1 - t)) := by
    filter_upwards [Iio_mem_nhds hx] with t ht using deriv_G_eq ht
  have hd2 : iteratedDeriv 2 OMA.S_oeis_a143991.G x =
      (OMA.S_oeis_a143991.G x / (2 * Real.sqrt (1 - x)) * (2 * Real.sqrt (1 - x)) -
        OMA.S_oeis_a143991.G x * (-1 / Real.sqrt (1 - x))) / (2 * Real.sqrt (1 - x)) ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq_nhds.deriv_eq, hG'.deriv]
  rw [hd2, iteratedDeriv_one, deriv_G_eq hx]
  set r := Real.sqrt (1 - x)
  have hne : r ≠ 0 := hsq.ne'
  have hr2 : r ^ 2 = 1 - x := hsq2
  field_simp [hne]
  rw [← hr2]
  ring

private lemma iteratedDeriv_one_sub_mul {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Iio 1)) (n : ℕ) :
    ∀ x < 1, iteratedDeriv (n + 1) (fun t => (1 - t) * f t) x =
      (1 - x) * iteratedDeriv (n + 1) f x - ((n + 1 : ℕ) : ℝ) * iteratedDeriv n f x := by
  induction n with
  | zero =>
    intro x hx
    rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_zero]
    have hfd : DifferentiableAt ℝ f x :=
      ((hf x hx).contDiffAt (Iio_mem_nhds hx)).differentiableAt (by simp)
    have hd : HasDerivAt (fun t => (1 - t) * f t)
        ((-1) * f x + (1 - x) * deriv f x) x :=
      (hasDerivAt_one_sub x).mul hfd.hasDerivAt
    rw [hd.deriv]
    ring
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv (n + 1) (fun t => (1 - t) * f t) =ᶠ[𝓝 x]
        fun t => (1 - t) * iteratedDeriv (n + 1) f t - ((n + 1 : ℕ) : ℝ) * iteratedDeriv n f t := by
      filter_upwards [Iio_mem_nhds hx] with t ht using ih t ht
    rw [heq.deriv_eq]
    have hd1 : DifferentiableAt ℝ (iteratedDeriv (n + 1) f) x :=
      (((contDiffOn_iteratedDeriv hf (n + 1)) x hx).contDiffAt (Iio_mem_nhds hx)).differentiableAt
        (by simp)
    have hd0 : DifferentiableAt ℝ (iteratedDeriv n f) x :=
      (((contDiffOn_iteratedDeriv hf n) x hx).contDiffAt (Iio_mem_nhds hx)).differentiableAt
        (by simp)
    have hprod : HasDerivAt (fun t => (1 - t) * iteratedDeriv (n + 1) f t)
        ((-1) * iteratedDeriv (n + 1) f x + (1 - x) * deriv (iteratedDeriv (n + 1) f) x) x :=
      (hasDerivAt_one_sub x).mul hd1.hasDerivAt
    have hsub : HasDerivAt
        (fun t => (1 - t) * iteratedDeriv (n + 1) f t - ((n + 1 : ℕ) : ℝ) * iteratedDeriv n f t)
        (((-1) * iteratedDeriv (n + 1) f x + (1 - x) * deriv (iteratedDeriv (n + 1) f) x) -
          ((n + 1 : ℕ) : ℝ) * deriv (iteratedDeriv n f) x) x :=
      hprod.sub (hd0.hasDerivAt.const_mul ((n + 1 : ℕ) : ℝ))
    rw [hsub.deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast
    ring

private lemma iteratedDeriv_G_recurrence (n : ℕ) :
    4 * iteratedDeriv (n + 2) OMA.S_oeis_a143991.G 0 =
      (4 * (n : ℝ) + 2) * iteratedDeriv (n + 1) OMA.S_oeis_a143991.G 0 +
        iteratedDeriv n OMA.S_oeis_a143991.G 0 := by
  have hG : ContDiffOn ℝ ∞ OMA.S_oeis_a143991.G (Set.Iio 1) := contDiffOn_G
  have hG1 : ContDiffOn ℝ ∞ (iteratedDeriv 1 OMA.S_oeis_a143991.G) (Set.Iio 1) :=
    contDiffOn_iteratedDeriv hG 1
  have hG2 : ContDiffOn ℝ ∞ (iteratedDeriv 2 OMA.S_oeis_a143991.G) (Set.Iio 1) :=
    contDiffOn_iteratedDeriv hG 2
  have hzero_nhds : (fun t => 4 * ((1 - t) * iteratedDeriv 2 OMA.S_oeis_a143991.G t) -
      2 * iteratedDeriv 1 OMA.S_oeis_a143991.G t - OMA.S_oeis_a143991.G t) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    have := G_ode ht
    dsimp
    linarith
  have hd0 : iteratedDeriv n (fun t => 4 * ((1 - t) * iteratedDeriv 2 OMA.S_oeis_a143991.G t) -
      2 * iteratedDeriv 1 OMA.S_oeis_a143991.G t - OMA.S_oeis_a143991.G t) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hzero_nhds]
    simp [iteratedDeriv_const_zero]
  have hcG : ContDiffAt ℝ ∞ OMA.S_oeis_a143991.G 0 :=
    (hG 0 (by norm_num)).contDiffAt (Iio_mem_nhds (by norm_num))
  have hcG1 : ContDiffAt ℝ ∞ (iteratedDeriv 1 OMA.S_oeis_a143991.G) 0 :=
    (hG1 0 (by norm_num)).contDiffAt (Iio_mem_nhds (by norm_num))
  have hcG2 : ContDiffAt ℝ ∞ (iteratedDeriv 2 OMA.S_oeis_a143991.G) 0 :=
    (hG2 0 (by norm_num)).contDiffAt (Iio_mem_nhds (by norm_num))
  have hcProd : ContDiffAt ℝ ∞ (fun t => (1 - t) * iteratedDeriv 2 OMA.S_oeis_a143991.G t) 0 :=
    (contDiffAt_const.sub contDiffAt_id).mul hcG2
  have hc4 : ContDiffAt ℝ ∞ (fun t => 4 * ((1 - t) * iteratedDeriv 2 OMA.S_oeis_a143991.G t)) 0 :=
    contDiffAt_const.mul hcProd
  have hc2 : ContDiffAt ℝ ∞ (fun t => 2 * iteratedDeriv 1 OMA.S_oeis_a143991.G t) 0 :=
    contDiffAt_const.mul hcG1
  have hcA : ContDiffAt ℝ ∞ (fun t => 4 * ((1 - t) * iteratedDeriv 2 OMA.S_oeis_a143991.G t) -
      2 * iteratedDeriv 1 OMA.S_oeis_a143991.G t) 0 :=
    hc4.sub hc2
  have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  have hsub1 : iteratedDeriv n (fun t => 4 * ((1 - t) * iteratedDeriv 2 OMA.S_oeis_a143991.G t) -
      2 * iteratedDeriv 1 OMA.S_oeis_a143991.G t - OMA.S_oeis_a143991.G t) 0 =
      iteratedDeriv n (fun t => 4 * ((1 - t) * iteratedDeriv 2 OMA.S_oeis_a143991.G t) -
        2 * iteratedDeriv 1 OMA.S_oeis_a143991.G t) 0 -
      iteratedDeriv n OMA.S_oeis_a143991.G 0 :=
    iteratedDeriv_fun_sub (hcA.of_le hle) (hcG.of_le hle)
  have hsub2 : iteratedDeriv n (fun t => 4 * ((1 - t) * iteratedDeriv 2 OMA.S_oeis_a143991.G t) -
      2 * iteratedDeriv 1 OMA.S_oeis_a143991.G t) 0 =
      iteratedDeriv n (fun t => 4 * ((1 - t) * iteratedDeriv 2 OMA.S_oeis_a143991.G t)) 0 -
      iteratedDeriv n (fun t => 2 * iteratedDeriv 1 OMA.S_oeis_a143991.G t) 0 :=
    iteratedDeriv_fun_sub (hc4.of_le hle) (hc2.of_le hle)
  rw [hsub1, hsub2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field] at hd0
  have hshift1 : iteratedDeriv n (iteratedDeriv 1 OMA.S_oeis_a143991.G) 0 =
      iteratedDeriv (n + 1) OMA.S_oeis_a143991.G 0 := by
    have haux : ∀ m, iteratedDeriv m (iteratedDeriv 1 OMA.S_oeis_a143991.G) =
        iteratedDeriv (m + 1) OMA.S_oeis_a143991.G := by
      intro m
      induction m with
      | zero => ext x; simp
      | succ k ih => rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ]
    exact congr_fun (haux n) 0
  have hshift2 : ∀ m, iteratedDeriv m (iteratedDeriv 2 OMA.S_oeis_a143991.G) 0 =
      iteratedDeriv (m + 2) OMA.S_oeis_a143991.G 0 := by
    intro m
    have haux : ∀ k, iteratedDeriv k (iteratedDeriv 2 OMA.S_oeis_a143991.G) =
        iteratedDeriv (k + 2) OMA.S_oeis_a143991.G := by
      intro k
      induction k with
      | zero => ext x; simp
      | succ j ih =>
        have hidx : j + 1 + 2 = (j + 2) + 1 := by omega
        rw [hidx, iteratedDeriv_succ, ih, ← iteratedDeriv_succ]
    exact congr_fun (haux m) 0
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.cast_zero, mul_zero, zero_add] at hd0 ⊢
    linarith
  | succ m =>
    rw [iteratedDeriv_one_sub_mul hG2 m 0 (by norm_num), hshift2 (m + 1), hshift2 m,
        hshift1] at hd0
    push_cast at hd0 ⊢
    linarith

private lemma iteratedDeriv_G_zero (n : ℕ) :
    iteratedDeriv n OMA.S_oeis_a143991.G 0 = (y n : ℝ) / (2 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [y, OMA.S_oeis_a143991.G]
    | 1 =>
      rw [iteratedDeriv_one, deriv_G_eq (by norm_num : (0 : ℝ) < 1)]
      simp [y, OMA.S_oeis_a143991.G]
    | m + 2 =>
      have hrec := iteratedDeriv_G_recurrence m
      rw [ih (m + 1) (by omega), ih m (by omega)] at hrec
      have hy : (y (m + 2) : ℝ) = (2 * (m : ℝ) + 1) * (y (m + 1) : ℝ) + (y m : ℝ) := by
        have hnat : y (m + 2) = (2 * m + 1) * y (m + 1) + y m := rfl
        rw [hnat]; push_cast; ring
      rw [hy]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have h2m1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
      have h2m2 : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by rw [pow_succ', pow_succ']; ring
      rw [h2m1] at hrec
      rw [h2m2]
      field_simp [h2m] at hrec ⊢
      linarith

private lemma gCoeff_eq (n : ℕ) :
    OMA.S_oeis_a143991.gCoeff n = (y n : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by
  unfold OMA.S_oeis_a143991.gCoeff
  rw [iteratedDeriv_G_zero, div_div]

/-! ### Part 3: Fourier inversion for `∫ cos x / (a + x^2) dx = (π / √a) exp(-√a)` -/

private lemma integrable_inv_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => (a + x ^ 2)⁻¹) := by
  have hdom : Integrable (fun x : ℝ => max (a⁻¹) 1 * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  have hcont : Continuous (fun x : ℝ => (a + x ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ (fun x => by dsimp; positivity)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hmin : min a 1 * (1 + x ^ 2) ≤ a + x ^ 2 := by
    rcases le_total a 1 with hle | hle
    · rw [min_eq_left hle]; nlinarith [sq_nonneg x]
    · rw [min_eq_right hle]; linarith
  have hinv : (a + x ^ 2)⁻¹ ≤ (min a 1)⁻¹ * (1 + x ^ 2)⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) hmin
  have hmax : (min a 1)⁻¹ = max a⁻¹ 1 := by
    rcases le_total a 1 with hle | hle
    · rw [min_eq_left hle, max_eq_left]
      exact (one_le_inv₀ ha).mpr hle
    · rw [min_eq_right hle, inv_one, max_eq_right]
      exact (inv_le_one₀ ha).mpr hle
  rwa [hmax] at hinv

private lemma integral_cos_div_add_sq {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, Real.cos x / (a + x ^ 2)) = (Real.pi / Real.sqrt a) * Real.exp (-Real.sqrt a) := by
  set c : ℝ := 2 * Real.pi * Real.sqrt a
  have hc : 0 < c := by positivity
  set f : ℝ → ℂ := fun t => Complex.exp (-(c * |t| : ℝ))
  have hf_cont : Continuous f := by
    dsimp [f]; fun_prop
  have hf_int : Integrable f := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_complex_Iic (a := (c : ℂ)) (by simpa using hc) 0).congr_fun ?_
        measurableSet_Iic
      intro t ht
      dsimp [f]
      rw [abs_of_nonpos ht]
      congr 1; push_cast; ring
    · refine (integrableOn_exp_mul_complex_Ioi (a := (-(c : ℂ))) (by simpa using hc) 0).congr_fun ?_
        measurableSet_Ioi
      intro t ht
      dsimp [f]
      rw [abs_of_pos ht]
      congr 1; push_cast; ring
  have hF_eq : ∀ w : ℝ, 𝓕 f w = ((Real.sqrt a / Real.pi / (a + w ^ 2) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    set z1 : ℂ := -(c : ℂ) + (-(2 * Real.pi * w) : ℝ) * Complex.I
    set z2 : ℂ := (c : ℂ) + (-(2 * Real.pi * w) : ℝ) * Complex.I
    have hz1_re : z1.re < 0 := by simp [z1, hc]
    have hz2_re : 0 < z2.re := by simp [z2, hc]
    have hIic : IntegrableOn (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) * f v)
        (Set.Iic 0) := by
      refine (integrableOn_exp_mul_complex_Iic hz2_re 0).congr_fun ?_ measurableSet_Iic
      intro v hv
      dsimp [f, z2]
      rw [abs_of_nonpos hv, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hIoi : IntegrableOn (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) * f v)
        (Set.Ioi 0) := by
      refine (integrableOn_exp_mul_complex_Ioi hz1_re 0).congr_fun ?_ measurableSet_Ioi
      intro v hv
      dsimp [f, z1]
      rw [abs_of_pos hv, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hsplit : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) * f v) =
        (∫ v in Set.Iic (0 : ℝ), Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) * f v) +
        (∫ v in Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) * f v) := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
          setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi]
    rw [hsplit]
    have hv1 : (∫ v in Set.Iic (0 : ℝ), Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) * f v) =
        1 / z2 := by
      have hcongr : Set.EqOn (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) * f v)
          (fun v : ℝ => Complex.exp (z2 * v)) (Set.Iic 0) := by
        intro v hv
        dsimp [f, z2]
        rw [abs_of_nonpos hv, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Iic hcongr,
          integral_exp_mul_complex_Iic hz2_re 0]
      simp
    have hv2 : (∫ v in Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) * f v) =
        -1 / z1 := by
      have hcongr : Set.EqOn (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) * f v)
          (fun v : ℝ => Complex.exp (z1 * v)) (Set.Ioi 0) := by
        intro v hv
        dsimp [f, z1]
        rw [abs_of_pos hv, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
          integral_exp_mul_complex_Ioi hz1_re 0]
      simp
    rw [hv1, hv2]
    have hsqa : (Real.sqrt a : ℂ) ^ 2 = (a : ℂ) := by
      exact_mod_cast Real.sq_sqrt ha.le
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hden_ne : (a : ℂ) + (w : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : 0 < a + w ^ 2).ne'
    have hd1 : (-(c : ℂ) + (-(2 * Real.pi * w) : ℝ) * Complex.I) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp [c, hc.ne'] at this
    have hd2 : ((c : ℂ) + (-(2 * Real.pi * w) : ℝ) * Complex.I) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp [c, hc.ne'] at this
    have hmul : (-(c : ℂ) + (-(2 * Real.pi * w) : ℝ) * Complex.I) *
        ((c : ℂ) + (-(2 * Real.pi * w) : ℝ) * Complex.I) =
        -(4 * (Real.pi : ℂ) ^ 2 * ((a : ℂ) + (w : ℂ) ^ 2)) := by
      dsimp [c]; push_cast
      linear_combination -(4 * (Real.pi : ℂ) ^ 2) * hsqa +
        (4 * (Real.pi : ℂ) ^ 2 * (w : ℂ) ^ 2) * Complex.I_sq
    dsimp [z1, z2]
    rw [div_add_div _ _ hd2 hd1, mul_comm ((c : ℂ) + _) (-(c : ℂ) + _), hmul]
    dsimp [c]
    push_cast
    field_simp [hpi_ne, hden_ne]
    ring
  have hF_int : Integrable (𝓕 f) := by
    have hfun : 𝓕 f = fun w =>
        ((Real.sqrt a / Real.pi : ℝ) : ℂ) * (((a + w ^ 2)⁻¹ : ℝ) : ℂ) := by
      ext w; rw [hF_eq w]; push_cast; ring
    rw [hfun]
    exact (integrable_inv_add_sq ha).ofReal.const_mul _
  have hinv := hf_cont.fourierInv_fourier_eq hf_int hF_int
  have hat := congr_fun hinv (-(1 / (2 * Real.pi)))
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, Real.fourier_real_eq_integral_exp_smul] at hat
  simp only [smul_eq_mul, hF_eq] at hat
  have hre := congr_arg Complex.re hat
  have hrhs : (f (-(1 / (2 * Real.pi)))).re = Real.exp (-Real.sqrt a) := by
    dsimp [f, c]
    rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hsimp : 2 * Real.pi * Real.sqrt a * (1 / (2 * Real.pi)) = Real.sqrt a := by
      field_simp [Real.pi_ne_zero]
    rw [hsimp, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hrhs] at hre
  have hint_c : Integrable (fun v : ℝ =>
      Complex.exp (↑(-2 * Real.pi * v * (1 / (2 * Real.pi))) * Complex.I) *
        ↑(Real.sqrt a / Real.pi / (a + v ^ 2))) := by
    have hdom : Integrable (fun v : ℝ => (Real.sqrt a / Real.pi) * (a + v ^ 2)⁻¹) :=
      (integrable_inv_add_sq ha).const_mul _
    have hcont : Continuous (fun v : ℝ =>
        Complex.exp (↑(-2 * Real.pi * v * (1 / (2 * Real.pi))) * Complex.I) *
          ↑(Real.sqrt a / Real.pi / (a + v ^ 2))) := by
      refine Continuous.mul (by fun_prop) ?_
      exact Complex.continuous_ofReal.comp
        (continuous_const.div (continuous_const.add (continuous_pow 2)) (fun v => by positivity))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    ring_nf; rfl
  rw [← RCLike.re_to_complex, ← integral_re hint_c] at hre
  have hre_fun : (fun v : ℝ =>
      RCLike.re (Complex.exp (↑(-2 * Real.pi * v * (1 / (2 * Real.pi))) * Complex.I) *
        ↑(Real.sqrt a / Real.pi / (a + v ^ 2)))) =
      fun v => (Real.sqrt a / Real.pi) * (Real.cos v / (a + v ^ 2)) := by
    ext v
    have hv : -2 * Real.pi * v * (1 / (2 * Real.pi)) = -v := by
      field_simp [Real.pi_ne_zero]
    rw [hv, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  rw [hre_fun, integral_const_mul] at hre
  calc ∫ x : ℝ, Real.cos x / (a + x ^ 2)
      = (Real.pi / Real.sqrt a) * ((Real.sqrt a / Real.pi) * ∫ x : ℝ, Real.cos x / (a + x ^ 2)) := by
        field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr ha).ne']
    _ = (Real.pi / Real.sqrt a) * Real.exp (-Real.sqrt a) := by rw [hre]

/-! ### Part 4: Differentiating under the integral sign `n - 1` times -/

private noncomputable def F (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, Real.cos x / ((1 - t) + x ^ 2) ^ (k + 1)

private lemma integrable_cos_div_pow (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.cos x / (a + x ^ 2) ^ (k + 1)) := by
  have hdom : Integrable (fun x : ℝ => (1 / a ^ k) * (a + x ^ 2)⁻¹) :=
    (integrable_inv_add_sq ha).const_mul _
  have hcont : Continuous (fun x : ℝ => Real.cos x / (a + x ^ 2) ^ (k + 1)) :=
    Real.continuous_cos.div ((continuous_const.add (continuous_pow 2)).pow (k + 1))
      (fun x => by positivity)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  have hax : 0 < a + x ^ 2 := by positivity
  have haxpow : 0 < (a + x ^ 2) ^ (k + 1) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos haxpow]
  have hpow : a ^ k * (a + x ^ 2) ≤ (a + x ^ 2) ^ (k + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (by nlinarith [sq_nonneg x]) k)
      hax.le
  calc |Real.cos x| / (a + x ^ 2) ^ (k + 1)
      ≤ 1 / (a + x ^ 2) ^ (k + 1) := by
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one x) haxpow.le
    _ ≤ 1 / (a ^ k * (a + x ^ 2)) := by
        exact one_div_le_one_div_of_le (by positivity) hpow
    _ = (1 / a ^ k) * (a + x ^ 2)⁻¹ := by
        rw [one_div, mul_inv, ← one_div]

private lemma hasDerivAt_F (k : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (F k) (((k + 1 : ℕ) : ℝ) * F (k + 1) t) t := by
  set δ : ℝ := (1 - t) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set s : Set ℝ := Set.Ioo (t - δ) (t + δ)
  have hs : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  set Gfun : ℝ → ℝ → ℝ := fun u x => Real.cos x / ((1 - u) + x ^ 2) ^ (k + 1)
  set Gfun' : ℝ → ℝ → ℝ := fun u x =>
    ((k + 1 : ℕ) : ℝ) * Real.cos x / ((1 - u) + x ^ 2) ^ (k + 2)
  set bound : ℝ → ℝ := fun x => ((k + 1 : ℕ) : ℝ) * (1 / δ ^ (k + 1)) * (δ + x ^ 2)⁻¹
  have hmeas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (Gfun u) volume := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    have hu' : u < 1 := hu
    have h1u : 0 < 1 - u := by linarith
    refine Continuous.aestronglyMeasurable ?_
    exact Real.continuous_cos.div ((continuous_const.add (continuous_pow 2)).pow (k + 1))
      (fun x => by positivity)
  have hint : Integrable (Gfun t) volume := integrable_cos_div_pow k (by linarith)
  have hmeas' : AEStronglyMeasurable (Gfun' t) volume := by
    have h1t : 0 < 1 - t := by linarith
    refine Continuous.aestronglyMeasurable ?_
    exact (continuous_const.mul Real.continuous_cos).div
      ((continuous_const.add (continuous_pow 2)).pow (k + 2))
      (fun x => by positivity)
  have hbound_int : Integrable bound volume :=
    (integrable_inv_add_sq hδ).const_mul _
  have hbound : ∀ᵐ x ∂volume, ∀ u ∈ s, ‖Gfun' u x‖ ≤ bound x := by
    filter_upwards with x u hu
    have hu1 : δ ≤ 1 - u := by
      have : u < t + δ := hu.2
      dsimp [δ] at this ⊢; linarith
    have hux : δ + x ^ 2 ≤ (1 - u) + x ^ 2 := by linarith
    have hpow : δ ^ (k + 1) * (δ + x ^ 2) ≤ ((1 - u) + x ^ 2) ^ (k + 2) := by
      have h1 : δ ^ (k + 1) * (δ + x ^ 2) ≤ (δ + x ^ 2) ^ (k + 2) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hδ.le (by nlinarith [sq_nonneg x]) (k + 1)) (by positivity)
      exact h1.trans (pow_le_pow_left₀ (by positivity) hux (k + 2))
    have hu_pos : 0 < 1 - u := lt_of_lt_of_le hδ hu1
    have hden_pos : 0 < ((1 - u) + x ^ 2) ^ (k + 2) := by positivity
    dsimp [Gfun', bound]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)),
        abs_of_pos hden_pos]
    calc ((k + 1 : ℕ) : ℝ) * |Real.cos x| / ((1 - u) + x ^ 2) ^ (k + 2)
        ≤ ((k + 1 : ℕ) : ℝ) * 1 / ((1 - u) + x ^ 2) ^ (k + 2) := by
          gcongr; exact Real.abs_cos_le_one x
      _ ≤ ((k + 1 : ℕ) : ℝ) * 1 / (δ ^ (k + 1) * (δ + x ^ 2)) := by
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * (1 / δ ^ (k + 1)) * (δ + x ^ 2)⁻¹ := by
          rw [mul_one, div_eq_mul_inv, mul_inv, ← one_div]; ring
  have hdiff : ∀ᵐ x ∂volume, ∀ u ∈ s, HasDerivAt (fun v => Gfun v x) (Gfun' u x) u := by
    filter_upwards with x u hu
    have hu1 : 0 < 1 - u := by
      have : u < t + δ := hu.2
      dsimp [δ] at this; linarith
    have hpos : 0 < (1 - u) + x ^ 2 := by positivity
    have hlin : HasDerivAt (fun v : ℝ => (1 - v) + x ^ 2) (-1) u :=
      (hasDerivAt_one_sub u).add_const (x ^ 2)
    have hpow : HasDerivAt (fun v : ℝ => ((1 - v) + x ^ 2) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * ((1 - u) + x ^ 2) ^ k * (-1)) u := by
      have h := (hasDerivAt_pow (k + 1) ((1 - u) + x ^ 2)).comp u hlin
      have heq : (fun y : ℝ => y ^ (k + 1)) ∘ (fun v : ℝ => (1 - v) + x ^ 2) =
          fun v => ((1 - v) + x ^ 2) ^ (k + 1) := rfl
      rw [heq] at h
      simpa using h
    have hdiv : HasDerivAt (fun v : ℝ => Real.cos x / ((1 - v) + x ^ 2) ^ (k + 1))
        ((0 * ((1 - u) + x ^ 2) ^ (k + 1) -
          Real.cos x * (((k + 1 : ℕ) : ℝ) * ((1 - u) + x ^ 2) ^ k * (-1))) /
          (((1 - u) + x ^ 2) ^ (k + 1)) ^ 2) u :=
      (hasDerivAt_const u (Real.cos x)).div hpow (pow_ne_zero (k + 1) hpos.ne')
    dsimp [Gfun, Gfun']
    convert hdiv using 1
    have hne : (1 - u) + x ^ 2 ≠ 0 := hpos.ne'
    field_simp [hne]
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hint hmeas'
    hbound hbound_int hdiff).2
  have heq : (∫ x : ℝ, Gfun' t x) = ((k + 1 : ℕ) : ℝ) * F (k + 1) t := by
    dsimp [Gfun', F]
    simp_rw [mul_div_assoc]
    rw [integral_const_mul]
  rwa [heq] at hmain

private lemma iteratedDeriv_F0 (k : ℕ) :
    ∀ t < 1, iteratedDeriv k (F 0) t = (k.factorial : ℝ) * F k t := by
  induction k with
  | zero =>
    intro t _
    simp
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (F 0) =ᶠ[𝓝 t] fun u => (k.factorial : ℝ) * F k u := by
      filter_upwards [Iio_mem_nhds ht] with u hu using ih u hu
    rw [heq.deriv_eq]
    have hd := (hasDerivAt_F k ht).const_mul (k.factorial : ℝ)
    rw [hd.deriv, Nat.factorial_succ]
    push_cast
    ring

private lemma scaledIntegral_eq (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a143991.scaledIntegral n =
      (y n : ℝ) / ((2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ)) := by
  have hF0_eq : ∀ t < 1, (Real.exp 1 / Real.pi) * F 0 t = 2 * deriv OMA.S_oeis_a143991.G t := by
    intro t ht
    have h1 : 0 < 1 - t := by linarith
    dsimp [F]
    simp_rw [pow_one]
    rw [integral_cos_div_add_sq h1, deriv_G_eq ht]
    unfold OMA.S_oeis_a143991.G
    rw [Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr h1).ne']
  have hnhds : (fun t => (Real.exp 1 / Real.pi) * F 0 t) =ᶠ[𝓝 (0 : ℝ)]
      fun t => 2 * deriv OMA.S_oeis_a143991.G t := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht using hF0_eq t ht
  have hder := Filter.EventuallyEq.iteratedDeriv_eq (n - 1) hnhds
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field] at hder
  rw [iteratedDeriv_F0 (n - 1) 0 (by norm_num)] at hder
  have hshift : iteratedDeriv (n - 1) (deriv OMA.S_oeis_a143991.G) 0 =
      iteratedDeriv n OMA.S_oeis_a143991.G 0 := by
    have haux : ∀ m x, iteratedDeriv m (deriv OMA.S_oeis_a143991.G) x =
        iteratedDeriv (m + 1) OMA.S_oeis_a143991.G x := by
      intro m
      induction m with
      | zero => intro x; simp [iteratedDeriv_one]
      | succ k ih =>
        intro x
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        congr 1; ext t; exact ih t
    rw [haux (n - 1) 0, Nat.sub_add_cancel hn]
  rw [hshift, iteratedDeriv_G_zero] at hder
  have hFn : F (n - 1) 0 = ∫ x : ℝ, Real.cos x / (1 + x ^ 2) ^ n := by
    dsimp [F]
    simp only [sub_zero, Nat.sub_add_cancel hn]
  rw [hFn] at hder
  have hfac_ne : (((n - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ']
  unfold OMA.S_oeis_a143991.scaledIntegral
  rw [hpow] at hder
  have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  field_simp [hfac_ne, h2ne] at hder ⊢
  linarith

end OMA_A143991

theorem OMA.solution : type_of% @OMA.S_oeis_a143991.main := by
  intro n hn
  let q₁ : ℚ := (OMA_A143991.y n : ℚ) / ((2 : ℚ) ^ n * (n.factorial : ℚ))
  let q₂ : ℚ := (OMA_A143991.y n : ℚ) / ((2 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ))
  refine ⟨q₁, q₂, ?_, ?_, ?_⟩
  · rw [OMA_A143991.gCoeff_eq]
    dsimp [q₁]
    push_cast
    rfl
  · rw [OMA_A143991.scaledIntegral_eq n hn]
    dsimp [q₂]
    push_cast
    rfl
  · have hq1 : q₁ = (OMA_A143991.y n : ℚ) / ((2 ^ n * n.factorial : ℕ) : ℚ) := by
      dsimp [q₁]; push_cast; rfl
    have hq2 : q₂ = (OMA_A143991.y n : ℚ) / ((2 ^ (n - 1) * (n - 1).factorial : ℕ) : ℚ) := by
      dsimp [q₂]; push_cast; rfl
    rw [hq1, hq2,
        OMA_A143991.rat_num_div_nat_eq _ _ (by positivity),
        OMA_A143991.rat_num_div_nat_eq _ _ (by positivity),
        OMA_A143991.gcd_y_eq hn]
