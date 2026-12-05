import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R6.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R6.H3.R3 (bennybuoy, PR 76439).
-- Bang (Zsigmondy) at even indices 2d with d > 3, proved from the cyclotomic polynomial: a prime p dividing
-- Phi_{2d}(2) but not 2d has order 2d mod p and divides 2^d + 1. If every prime factor of Phi_{2d}(2) divided 2d,
-- the order argument forces a single prime p, LTE forces Phi_{2d}(2) = p, and the expansion
-- Phi_{p^(j+1) m}(2) = Phi_m(Y^p) / Phi_m(Y), Y = 2^(p^j), with the totient bounds of Mathlib makes it larger than p.

open Polynomial

namespace E1052D4R59

/-- If a prime `p` divides `Φ_{p^k m}(2)` and `p ∤ m`, then `2` has order `m` modulo `p`. -/
theorem orderOf_two_of_dvd {p k m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m)
    (hdvd : (p : ℤ) ∣ (cyclotomic (p ^ k * m) ℤ).eval 2) :
    orderOf (2 : ZMod p) = m := by
  haveI := Fact.mk hp
  haveI : NeZero ((m : ℕ) : ZMod p) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpm⟩
  have h0 : (((cyclotomic (p ^ k * m) ℤ).eval 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hroot : (cyclotomic (p ^ k * m) (ZMod p)).IsRoot 2 := by
    rw [IsRoot.def]
    have h1 := cyclotomic.eval_apply (2 : ℤ) (p ^ k * m) (Int.castRingHom (ZMod p))
    rw [eq_intCast, Int.cast_ofNat, eq_intCast] at h1
    rw [h1, h0]
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp hroot).eq_orderOf.symm

/-- `Φ_{p^(j+1) m}(x) = Φ_{p m}(x^(p^j))`. -/
theorem eval_cyclotomic_prime_pow_mul {p m : ℕ} (hp : p.Prime) (j : ℕ) :
    ∀ x : ℝ, (cyclotomic (p ^ (j + 1) * m) ℝ).eval x =
      (cyclotomic (p * m) ℝ).eval (x ^ (p ^ j)) := by
  induction j with
  | zero => intro x; simp
  | succ j ih =>
    intro x
    have h := cyclotomic_expand_eq_cyclotomic hp
      (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero j)) m) ℝ
    have e : p ^ (j + 1 + 1) * m = p ^ (j + 1) * m * p := by ring
    rw [e, ← h, expand_eval, ih (x ^ p), ← pow_mul, ← pow_succ']

theorem two_mul_le_pow (Y : ℕ) (hY : 2 ≤ Y) : ∀ q : ℕ, 4 ≤ q → 2 * q ≤ Y ^ (q - 1) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    have : 2 ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left hY 3
    norm_num at this ⊢
    omega
  | succ q hq ih =>
    have e : Y ^ (q + 1 - 1) = Y ^ (q - 1) * Y := by
      rw [show q + 1 - 1 = (q - 1) + 1 by omega, pow_succ]
    rw [e]
    nlinarith

theorem key_nat (p Y : ℕ) (hY : 2 ≤ Y) (h : 4 ≤ p ∨ (p = 3 ∧ 4 ≤ Y)) :
    p * (Y + 1) + 1 ≤ Y ^ p := by
  rcases h with h | ⟨rfl, h⟩
  · have h1 := two_mul_le_pow Y hY p h
    have e : Y ^ p = Y ^ (p - 1) * Y := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [e]
    nlinarith
  · have e : Y ^ 3 = Y * Y * Y := by ring
    rw [e]
    nlinarith

/-- Some prime divides `Φ_{2d}(2)` without dividing `2d`, for `d > 3`. -/
theorem exists_prime_not_dvd (d : ℕ) (hd : 3 < d) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 2 * d ∧ (p : ℤ) ∣ (cyclotomic (2 * d) ℤ).eval 2 := by
  have hn0 : 2 * d ≠ 0 := by omega
  have hΦpos : 0 < (cyclotomic (2 * d) ℤ).eval 2 := cyclotomic_pos (by omega) 2
  have hNΦ : (((cyclotomic (2 * d) ℤ).eval 2).natAbs : ℤ) = (cyclotomic (2 * d) ℤ).eval 2 :=
    Int.natAbs_of_nonneg hΦpos.le
  have hN1 : 1 < ((cyclotomic (2 * d) ℤ).eval 2).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := 2 * d) (q := 2) (by omega) (by norm_num)
    simpa using this
  set N := ((cyclotomic (2 * d) ℤ).eval 2).natAbs with hN
  by_contra hcon
  push_neg at hcon
  have hall : ∀ q, q.Prime → q ∣ N → q ∣ 2 * d := fun q hq hqN => by
    by_contra h
    exact hcon q hq h (by rw [← hNΦ]; exact_mod_cast hqN)
  have info : ∀ q, q.Prime → q ∣ N → q ≠ 2 ∧
      orderOf (2 : ZMod q) = 2 * d / q ^ (2 * d).factorization q ∧
      2 * d / q ^ (2 * d).factorization q ∣ q - 1 := by
    intro q hq hqN
    have hdec : q ^ (2 * d).factorization q * (2 * d / q ^ (2 * d).factorization q) = 2 * d :=
      Nat.ordProj_mul_ordCompl_eq_self (2 * d) q
    have hnd : ¬ q ∣ 2 * d / q ^ (2 * d).factorization q := Nat.not_dvd_ordCompl hq hn0
    have hord : orderOf (2 : ZMod q) = 2 * d / q ^ (2 * d).factorization q := by
      apply orderOf_two_of_dvd hq hnd
      rw [hdec, ← hNΦ]
      exact_mod_cast hqN
    have hpos : 0 < 2 * d / q ^ (2 * d).factorization q := Nat.ordCompl_pos q hn0
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h1 := pow_orderOf_eq_one (2 : ZMod 2)
      rw [hord] at h1
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_pow hpos.ne'] at h1
      exact zero_ne_one h1
    refine ⟨hq2, hord, ?_⟩
    haveI := Fact.mk hq
    rw [← hord]
    apply ZMod.orderOf_dvd_card_sub_one
    intro h0
    have h3 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h3)
  -- the smallest prime factor of N
  set p := N.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  -- every prime factor of N is p
  have hdvd_compl : ∀ q r, q.Prime → r.Prime → q ≠ r → q ∣ N →
      q ∣ 2 * d / r ^ (2 * d).factorization r := by
    intro q r hq hr hne hqN
    have hdec := Nat.ordProj_mul_ordCompl_eq_self (2 * d) r
    have hcop : Nat.Coprime q (r ^ (2 * d).factorization r) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hq hr).mpr hne)
    apply hcop.dvd_of_dvd_mul_left
    rw [hdec]
    exact hall q hq hqN
  have huniq : ∀ {q}, q.Prime → q ∣ N → q = p := by
    intro q hq hqN
    by_contra hne
    obtain ⟨-, -, hq1⟩ := info q hq hqN
    obtain ⟨-, -, hp1⟩ := info p hp hpN
    have hqm := hdvd_compl q p hq hp hne hqN
    have hpm := hdvd_compl p q hp hq (Ne.symm hne) hpN
    have h1 := Nat.le_of_dvd (Nat.ordCompl_pos p hn0) hqm
    have h2 := Nat.le_of_dvd (by have := hp.two_le; omega) hp1
    have h3 := Nat.le_of_dvd (Nat.ordCompl_pos q hn0) hpm
    have h4 := Nat.le_of_dvd (by have := hq.two_le; omega) hq1
    omega
  obtain ⟨L, hNpow⟩ : ∃ L, N = p ^ L :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hd hdN => huniq hd hdN)⟩
  have hNL : N.factorization p = L := by
    rw [hNpow, hp.factorization_pow, Finsupp.single_eq_same]
  obtain ⟨hp2, hpord, hpdvd⟩ := info p hp hpN
  set k := (2 * d).factorization p with hkdef
  set m := 2 * d / p ^ k with hmdef
  have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization hn0).mp (hall p hp hpN)
  have hdec : p ^ k * m = 2 * d := Nat.ordProj_mul_ordCompl_eq_self (2 * d) p
  have hmpos : 0 < m := Nat.ordCompl_pos p hn0
  have hnd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  set n' := p ^ (k - 1) * m with hn'def
  have hnn' : 2 * d = n' * p := by
    rw [← hdec, hn'def]
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  have hn'pos : 0 < n' := by
    rw [hn'def]; exact Nat.mul_pos (pow_pos hp.pos _) hmpos
  -- LTE: the p-adic valuation of N is at most one
  haveI := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpow1 : (2 : ZMod p) ^ n' = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hpord]
    exact Dvd.intro_left _ rfl
  have hpx : p ∣ 2 ^ n' - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [hpow1, sub_self]
  have hpnx : ¬ p ∣ 2 ^ n' := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hlte := padicValNat.pow_sub_pow (p := p) (x := 2 ^ n') (y := 1) hodd
    (Nat.one_lt_two_pow hn'pos.ne') hpx hpnx (n := p) hp.ne_zero
  rw [one_pow, ← pow_mul, ← hnn', padicValNat_self] at hlte
  have hpoly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (d := n') (n := 2 * d)
    (by
      rw [Nat.mem_properDivisors]
      refine ⟨Dvd.intro p hnn'.symm, ?_⟩
      rw [hnn']
      have := hp.two_le
      nlinarith)
  have hev := Polynomial.eval_dvd (x := (2 : ℤ)) hpoly
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hev
  have hevN : (2 ^ n' - 1) * N ∣ 2 ^ (2 * d) - 1 := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_sub Nat.one_le_two_pow, hNΦ]
    push_cast
    exact hev
  have hA0 : 2 ^ n' - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow hn'pos.ne'
    omega
  have hB0 : 2 ^ (2 * d) - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow hn0
    omega
  have hfac := (Nat.factorization_le_iff_dvd (mul_ne_zero hA0 (by omega)) hB0).mpr hevN p
  rw [Nat.factorization_mul hA0 (by omega), Finsupp.add_apply,
    Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    hlte] at hfac
  have hNe1 : N.factorization p ≤ 1 := by
    rw [Nat.factorization_def _ hp]
    omega
  have hNp : N = p := by
    have hpos : 1 ≤ N.factorization p :=
      (hp.dvd_iff_one_le_factorization (by omega)).mp hpN
    rw [hNpow, show L = 1 by omega, pow_one]
  -- size: Φ_{2d}(2) = p is too small
  have hreal : (cyclotomic (2 * d) ℝ).eval 2 = (p : ℝ) := by
    have h1 := cyclotomic.eval_apply (2 : ℤ) (2 * d) (Int.castRingHom ℝ)
    rw [eq_intCast, Int.cast_ofNat, eq_intCast] at h1
    rw [h1, ← hNΦ, hNp]
    push_cast
    rfl
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hj] at hdec
  have hexp1 := eval_cyclotomic_prime_pow_mul (m := m) hp j 2
  rw [hdec, hreal] at hexp1
  set Y : ℝ := (2 : ℝ) ^ (p ^ j) with hY
  have hexp2 := congrArg (eval Y) (cyclotomic_expand_eq_cyclotomic_mul hp hnd ℝ)
  rw [expand_eval, eval_mul, mul_comm m p, ← hexp1] at hexp2
  -- hexp2 : F(Y^p) = p * F(Y)
  have hm2 : 2 ∣ m := by
    have hcop : Nat.Coprime 2 (p ^ (j + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
    apply hcop.dvd_of_dvd_mul_left
    rw [hdec]
    exact dvd_mul_right 2 d
  have hm2' : 2 ≤ m := Nat.le_of_dvd hmpos hm2
  have hmp : m ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hpdvd
  set Yn : ℕ := 2 ^ (p ^ j) with hYn
  have hYY : (Yn : ℝ) = Y := by rw [hYn, hY]; push_cast; rfl
  have hYn2 : 2 ≤ Yn := by
    rw [hYn]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p ^ j) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ hp.pos)
  have hcase : 4 ≤ p ∨ (p = 3 ∧ 4 ≤ Yn) := by
    have hp3 := hp.two_le
    by_cases h4 : 4 ≤ p
    · exact Or.inl h4
    · right
      have hp3' : p = 3 := by
        have : p ≠ 2 := hp2
        omega
      refine ⟨hp3', ?_⟩
      rcases Nat.eq_zero_or_pos j with hj | hj
      · exfalso
        have hm : m = 2 := by omega
        rw [hj, hp3', hm] at hdec
        norm_num at hdec
        omega
      · rw [hYn]
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (p ^ j) := by
            apply Nat.pow_le_pow_right (by norm_num)
            calc 2 ≤ 3 := by norm_num
              _ = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
              _ = p ^ j := by rw [hp3']
  have hkey := key_nat p Yn hYn2 hcase
  have hkeyR : (p : ℝ) * (Y + 1) ≤ Y ^ p - 1 := by
    have : ((p * (Yn + 1) + 1 : ℕ) : ℝ) ≤ ((Yn ^ p : ℕ) : ℝ) := by exact_mod_cast hkey
    push_cast at this
    rw [hYY] at this
    linarith
  have hY1 : 1 < Y := by
    rw [← hYY]; exact_mod_cast hYn2
  have hYp1 : 1 < Y ^ p := one_lt_pow₀ hY1 hp.ne_zero
  have hlow := sub_one_pow_totient_lt_cyclotomic_eval hm2' hYp1
  have hup := cyclotomic_eval_le_add_one_pow_totient hY1 m
  have htot : 1 ≤ Nat.totient m := Nat.totient_pos.mpr hmpos
  have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpp : (p : ℝ) ≤ (p : ℝ) ^ Nat.totient m := le_self_pow₀ hp1R (by omega)
  have hY0 : (0 : ℝ) ≤ Y + 1 := by linarith
  have hchain : (cyclotomic m ℝ).eval (Y ^ p) < (cyclotomic m ℝ).eval (Y ^ p) := by
    calc (cyclotomic m ℝ).eval (Y ^ p) = (p : ℝ) * (cyclotomic m ℝ).eval Y := hexp2
      _ ≤ (p : ℝ) * (Y + 1) ^ Nat.totient m :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ ≤ (p : ℝ) ^ Nat.totient m * (Y + 1) ^ Nat.totient m :=
          mul_le_mul_of_nonneg_right hpp (by positivity)
      _ = ((p : ℝ) * (Y + 1)) ^ Nat.totient m := (mul_pow _ _ _).symm
      _ ≤ (Y ^ p - 1) ^ Nat.totient m :=
          pow_le_pow_left₀ (by positivity) hkeyR _
      _ < (cyclotomic m ℝ).eval (Y ^ p) := hlow
  exact lt_irrefl _ hchain

/-- Bang's theorem at even indices: for `d > 3` some prime divides `2^d + 1` with order `2d`. -/
theorem bang (d : ℕ) (hd : 3 < d) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ d + 1 ∧ orderOf (2 : ZMod p) = 2 * d := by
  obtain ⟨p, hp, hpn, hdvd⟩ := exists_prime_not_dvd d hd
  have hord : orderOf (2 : ZMod p) = 2 * d := by
    apply orderOf_two_of_dvd (k := 0) hp hpn
    simpa using hdvd
  refine ⟨p, hp, ?_, hord⟩
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h1 : ((2 : ZMod p) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hord, pow_orderOf_eq_one]
  have h2 : (2 : ZMod p) ^ d ≠ 1 := by
    intro h
    have h3 := orderOf_dvd_of_pow_eq_one h
    rw [hord] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  have h3 : ((2 : ZMod p) ^ d - 1) * ((2 : ZMod p) ^ d + 1) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) h2
  · exact h

end E1052D4R59

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3.H1 :=
  fun d hd => E1052D4R59.bang d hd
