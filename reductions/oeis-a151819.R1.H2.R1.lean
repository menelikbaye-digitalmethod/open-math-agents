import OMAReductions.R_oeis_a151819_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Bertrand

/-!
A prime in (x/2, x] divides x! exactly once. If its double is at most y,
it divides y! at least twice, which rules out a square sum. Bertrand's
postulate therefore excludes y ≥ 2x. For y = x + 1 the multiplier of x!
is x + 2, so any such prime must be (x + 2)/2. A second prime excludes
this case. The longer gaps retain the divisibility conditions on the
multiplier as well as the bound on the gap.
-/

namespace OMA.R_oeis_a151819_R1_H2_R1

private lemma factorial_valuation_one {x p : ℕ} (hp : p.Prime)
    (hpx : p ≤ x) (hxp : x < 2 * p) : x.factorial.factorization p = 1 := by
  have hp2 := hp.two_le
  have hlog : Nat.log p x < 2 :=
    (Nat.log_lt_iff_lt_pow hp.one_lt (x := 2) (y := x) (hp.pos.trans_le hpx).ne').2 (by nlinarith)
  have hdiv : x / p = 1 := by
    have hl : 1 ≤ x / p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa)
    have hu : x / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).2 hxp
    omega
  rw [Nat.factorization_factorial hp hlog]
  have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  simpa [hIco] using hdiv

private lemma prime_dvd_square_multiplier {x p d n : ℕ} (hp : p.Prime)
    (hpx : p ≤ x) (hxp : x < 2 * p) (hd : d ≠ 0)
    (h : x.factorial * d = n ^ 2) : p ∣ d := by
  by_contra hpd
  have hv := congrArg (fun a : ℕ => a.factorization p) h
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero x) hd, Finsupp.coe_add,
    Pi.add_apply, factorial_valuation_one hp hpx hxp,
    Nat.factorization_eq_zero_of_not_dvd hpd, add_zero, Nat.factorization_pow,
    Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hv
  omega

private lemma double_prime_above {x y n p : ℕ} (hp : p.Prime)
    (hpx : p ≤ x) (hxp : x < 2 * p) (h : x.factorial + y.factorial = n ^ 2) :
    y < 2 * p := by
  by_contra! hpy
  have hpf := hp.dvd_factorial.2 (le_refl p)
  have hy : p ^ 2 ∣ y.factorial := by
    rw [pow_two]
    exact (mul_dvd_mul hpf hpf).trans <|
      (Nat.factorial_mul_factorial_dvd_factorial_add p p).trans <|
        Nat.factorial_dvd_factorial (by omega)
  have hpn : p ∣ n := hp.dvd_of_dvd_pow <| h ▸ Nat.dvd_add (hp.dvd_factorial.2 hpx)
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hy)
  have hn : p ^ 2 ∣ n ^ 2 := pow_dvd_pow_of_dvd hpn 2
  have hs : p ^ 2 ∣ x.factorial + y.factorial := by rwa [h]
  have hx : p ^ 2 ∣ x.factorial := (Nat.dvd_add_iff_left hy).mpr hs
  have hle := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero x)).1 hx
  rw [factorial_valuation_one hp hpx hxp] at hle
  omega

/-- A prime above p and strictly below 2p - 1. For p ≥ 25, Nagura’s bound
q ≤ 6p/5 suffices. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
  ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ 2 * p - 2

/-- Longer gaps for which all primes in (x/2, x] have double above y. -/
def H2 : Prop := ∀ x y n : ℕ, 7 ≤ x → x + 2 ≤ y → y < 2 * x →
  (∀ p : ℕ, p.Prime → p ≤ x → x < 2 * p → y < 2 * p ∧
    p ∣ y.factorial / x.factorial + 1) →
  x.factorial + y.factorial = n ^ 2 → False

theorem main : H1 → H2 → OMA.R_oeis_a151819_R1.H2 := by
  intro h1 h2 x y n hx hxy h
  obtain ⟨p, hp, hpLow, hpHigh⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 2) (by omega)
  have hpx : p ≤ x := by omega
  have hxp : x < 2 * p := by omega
  by_cases hgap : y = x + 1
  · subst y
    have hmul : x.factorial * (x + 2) = n ^ 2 := by
      rw [← h, Nat.factorial_succ]
      ring
    obtain ⟨k, hk⟩ := prime_dvd_square_multiplier hp hpx hxp (by omega) hmul
    have hk2 : k = 2 := by
      have hkle : k ≤ 2 := by
        by_contra! hgt
        have := Nat.mul_le_mul_left p hgt
        omega
      have hkge : 2 ≤ k := by
        by_contra! hlt
        have hmul_le : p * k ≤ p := by
          simpa using Nat.mul_le_mul_left p (show k ≤ 1 by omega)
        omega
      omega
    have heq : x + 2 = 2 * p := by simpa [hk2, Nat.mul_comm] using hk
    obtain ⟨q, hq, hqp, hqx⟩ := h1 p hp (by omega)
    have hqd := prime_dvd_square_multiplier hq (by omega : q ≤ x)
      (by omega : x < 2 * q) (by omega) hmul
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hd | hd
    · have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    · have := Nat.le_of_dvd hp.pos hd
      omega
  · have hnear : ∀ q : ℕ, q.Prime → q ≤ x → x < 2 * q → y < 2 * q :=
      fun _ hq hqx hxq => double_prime_above hq hqx hxq h
    apply h2 x y n hx (by omega) (lt_of_lt_of_le (hnear p hp hpx hxp) (by omega)) _ h
    intro q hq hqx hxq
    refine ⟨hnear q hq hqx hxq, prime_dvd_square_multiplier (n := n) hq hqx hxq (Nat.succ_ne_zero _) ?_⟩
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hxy.le), add_comm]
    exact h

end OMA.R_oeis_a151819_R1_H2_R1
