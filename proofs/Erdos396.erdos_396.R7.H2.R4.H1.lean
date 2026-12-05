import OMAReductions.R_Erdos396_erdos_396_R7_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R7.H2.R4.H1: three facts about v_p(C(2 n, n)). (1) Writing s for the base-p
-- digit sum, Legendre's formula (p - 1) v_p(m!) = m - s(m) for m = n and m = 2 n, with
-- (2n)! = C(2n, n) n! n!, gives (p - 1) v_p(C(2n, n)) + s(2n) = 2 s(n). By Kummer's theorem
-- (Nat.factorization_choose'), v_p(C(2 m, m)) counts the j in [1, b) with p ^ j <= 2 (m mod p ^ j).
-- (2) For m = p q + i with 2 i < p, m mod p ^ (j + 1) = i + p (q mod p ^ j), and since 2 i < p the
-- condition at j + 1 for m is equivalent to the condition at j for q; the condition at 1 fails for
-- m, so j -> j - 1 is a bijection between the two index sets and the valuations agree.
-- (3) If p ^ a | n + 1, then n mod p ^ j = p ^ j - 1 for 1 <= j <= a, and 2 (p ^ j - 1) >= p ^ j,
-- so all of 1, ..., a are counted and a <= v_p(C(2 n, n)).

namespace OMAStepE396Kummer

open Finset

/-- Legendre's formula for the central binomial coefficient, over `ℤ`. -/
theorem key (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    ((p : ℤ) - 1) * ((Nat.centralBinom m).factorization p : ℤ) =
      2 * ((p.digits m).sum : ℤ) - ((p.digits (2 * m)).sum : ℤ) := by
  have hfac : (2 * m).factorial = Nat.centralBinom m * m.factorial * m.factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rw [show 2 * m - m = m by omega] at h
    exact h.symm
  have hv : padicValNat p (2 * m).factorial =
      padicValNat p (Nat.centralBinom m) + padicValNat p m.factorial +
        padicValNat p m.factorial := by
    rw [hfac, padicValNat.mul (mul_ne_zero (Nat.centralBinom_ne_zero m) (Nat.factorial_ne_zero m))
      (Nat.factorial_ne_zero m), padicValNat.mul (Nat.centralBinom_ne_zero m)
      (Nat.factorial_ne_zero m)]
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have l1 : ((p : ℤ) - 1) * (padicValNat p m.factorial : ℤ) =
      (m : ℤ) - ((p.digits m).sum : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) (sub_one_mul_padicValNat_factorial (p := p) m)
    simp only [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub (Nat.digit_sum_le p m),
      Nat.cast_one] at h
    exact h
  have l2 : ((p : ℤ) - 1) * (padicValNat p (2 * m).factorial : ℤ) =
      ((2 * m : ℕ) : ℤ) - ((p.digits (2 * m)).sum : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) (sub_one_mul_padicValNat_factorial (p := p) (2 * m))
    simp only [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub (Nat.digit_sum_le p (2 * m)),
      Nat.cast_one] at h
    exact h
  rw [Nat.factorization_def _ hp.out]
  rw [hv] at l2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at l2
  linear_combination l2 - 2 * l1

theorem legendre (p n : ℕ) (hp : p.Prime) :
    (p - 1) * (Nat.centralBinom n).factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum := by
  have := Fact.mk hp
  have h := key p n
  have hp1 : 1 ≤ p := hp.one_lt.le
  have h' : (((p - 1) * (Nat.centralBinom n).factorization p + (p.digits (2 * n)).sum : ℕ) : ℤ) =
      ((2 * (p.digits n).sum : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  exact_mod_cast h'

theorem cb_fact (p m b : ℕ) (hp : p.Prime) (hb : Nat.log p (m + m) < b) :
    (Nat.centralBinom m).factorization p =
      ((Ico 1 b).filter (fun j => p ^ j ≤ m % p ^ j + m % p ^ j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.factorization_choose' hp hb

theorem mod_shift (p q i j : ℕ) (hp : 0 < p) (hi : i < p) :
    (p * q + i) % p ^ (j + 1) = i + p * (q % p ^ j) := by
  rw [pow_succ', Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div hp,
    Nat.div_eq_of_lt hi, add_zero]

theorem cond_shift (p q i j : ℕ) (hp : 0 < p) (hi : 2 * i < p) :
    p ^ (j + 1) ≤ (p * q + i) % p ^ (j + 1) + (p * q + i) % p ^ (j + 1) ↔
      p ^ j ≤ q % p ^ j + q % p ^ j := by
  rw [mod_shift p q i j hp (by omega), pow_succ']
  constructor
  · intro h
    by_contra h'
    have h2 : p * (q % p ^ j + q % p ^ j + 1) ≤ p * p ^ j := Nat.mul_le_mul_left p (by omega)
    nlinarith
  · intro h
    have h2 : p * p ^ j ≤ p * (q % p ^ j + q % p ^ j) := Nat.mul_le_mul_left p h
    nlinarith

theorem part1 (p q i : ℕ) (hp : p.Prime) (hi : 2 * i < p) :
    (Nat.centralBinom (p * q + i)).factorization p = (Nat.centralBinom q).factorization p := by
  have hp0 := hp.pos
  have hqm : q + q ≤ (p * q + i) + (p * q + i) := by nlinarith [hp.two_le]
  obtain ⟨B, hB1, hB2⟩ : ∃ B, Nat.log p ((p * q + i) + (p * q + i)) < B + 1 ∧
      Nat.log p (q + q) < B :=
    ⟨Nat.log p ((p * q + i) + (p * q + i)) + 1, by omega,
      lt_of_le_of_lt (Nat.log_mono_right hqm) (Nat.lt_succ_self _)⟩
  rw [cb_fact p (p * q + i) (B + 1) hp hB1, cb_fact p q B hp hB2]
  refine card_nbij' (fun j => j - 1) (fun j => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_coe, mem_filter, mem_Ico] at hj ⊢
    obtain ⟨⟨hja, hjb⟩, hj2⟩ := hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hq := (cond_shift p q i j' hp0 hi).mp hj2
    have hj' : j' ≠ 0 := by
      rintro rfl
      rw [pow_zero, Nat.mod_one] at hq
      omega
    rw [Nat.add_sub_cancel]
    exact ⟨⟨by omega, by omega⟩, hq⟩
  · intro j hj
    simp only [mem_coe, mem_filter, mem_Ico] at hj ⊢
    obtain ⟨⟨hja, hjb⟩, hj2⟩ := hj
    exact ⟨⟨by omega, by omega⟩, (cond_shift p q i j hp0 hi).mpr hj2⟩
  · intro j hj
    simp only [mem_coe, mem_filter, mem_Ico] at hj
    show j - 1 + 1 = j
    omega
  · intro j _
    show j + 1 - 1 = j
    omega

theorem mod_of_dvd_succ (n m : ℕ) (hm : 1 < m) (h : m ∣ n + 1) : n % m = m - 1 := by
  have h0 : (n + 1) % m = 0 := Nat.mod_eq_zero_of_dvd h
  have hlt := Nat.mod_lt n (by omega : 0 < m)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hm] at h0
  rcases Nat.lt_or_ge (n % m + 1) m with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h0
    omega
  · omega

theorem part2 (p a n : ℕ) (hp : p.Prime) (h : p ^ a ∣ n + 1) :
    a ≤ (Nat.centralBinom n).factorization p := by
  obtain ⟨B, hB1, hB2⟩ : ∃ B, Nat.log p (n + n) < B ∧ a < B :=
    ⟨max a (Nat.log p (n + n)) + 1, Nat.lt_succ_of_le (le_max_right _ _),
      Nat.lt_succ_of_le (le_max_left _ _)⟩
  rw [cb_fact p n B hp hB1]
  have hsub : Ico 1 (a + 1) ⊆ (Ico 1 B).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
    have hpj : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
    rw [mod_of_dvd_succ n (p ^ j) hpj ((pow_dvd_pow p (by omega)).trans h)]
    omega
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

end OMAStepE396Kummer

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R4.H1 :=
  ⟨fun p n hp => OMAStepE396Kummer.legendre p n hp,
    fun p q i hp hi => OMAStepE396Kummer.part1 p q i hp hi,
    fun p a n hp h => OMAStepE396Kummer.part2 p a n hp h⟩
