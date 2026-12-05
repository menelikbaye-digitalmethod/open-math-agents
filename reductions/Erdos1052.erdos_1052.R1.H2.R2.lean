import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# 2-adic residue class and quadratic-reciprocity reduction of Erdos 1052 R1.H2

We reduce `OMA.R_Erdos1052_erdos_1052_R1.H2` (bounding `padicValNat 2 n` over unitary perfect
numbers whose odd part is not squarefree) by proving unconditionally inside `main`:

1. Subbarao-Warren Theorem 1: every unitary perfect number is even (`1 ≤ padicValNat 2 n`).
2. Splitting `a = padicValNat 2 n` into the three arithmetic classes `Odd a`, `a % 4 = 2`, and
   `4 ∣ a` yields distinct forced prime divisors and quadratic-reciprocity congruence constraints
   on every prime factor `q ∣ 2 ^ a + 1`:
   - `Odd a`: `3 ∣ n` and every prime `q ∣ 2 ^ a + 1` satisfies `q % 8 = 1 ∨ q % 8 = 3`
     (since `-2` is a square modulo `q`).
   - `a % 4 = 2`: `5 ∣ n` and every prime `q ∣ 2 ^ a + 1` satisfies `q % 4 = 1`
     (since `-1` is a square modulo `q`).
   - `4 ∣ a`: `1 ≤ a`, `¬ 3 ∣ 2 ^ a + 1`, `¬ 5 ∣ 2 ^ a + 1`, and every prime `q ∣ 2 ^ a + 1`
     satisfies `q % 8 = 1` (since both `-1` and `2` are squares modulo `q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1

/-- Odd 2-adic exponent branch: 3 divides n and every prime dividing 2^a + 1 is 1 or 3 mod 8. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    padicValNat 2 n ≤ A

/-- 2 mod 4 2-adic exponent branch: 5 divides n and every prime dividing 2^a + 1 is 1 mod 4. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 5 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    padicValNat 2 n ≤ A

/-- 0 mod 4 2-adic exponent branch: a >= 4, neither 3 nor 5 divides 2^a + 1, and every prime
dividing 2^a + 1 is 1 mod 8. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    padicValNat 2 n ≤ A

lemma two_dvd_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  by_contra h0
  have hv0 : padicValNat 2 n = 0 := by omega
  have hpos : 0 < n := hn.2
  have hnot2 : ¬ 2 ∣ n := by
    intro hd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hge : 1 ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hpos.ne').mp (by simpa using hd)
    omega
  have hnotmem : 2 ∉ n.primeFactors := fun hm => hnot2 (Nat.dvd_of_mem_primeFactors hm)
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hp h2
    exact hnotmem (h2 ▸ hp)
  have hcard : n.primeFactors.card ≤ 1 := by
    have := card_odd_primeFactors_le hn
    rw [hfilt, hv0] at this
    exact this
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases hcases with hc0 | hc1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
    rw [hemp, Finset.prod_empty] at hbal hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    rw [hp, Finset.prod_singleton] at hbal hself
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

lemma two_pow_add_one_dvd_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  have hpos : 0 < n := hn.2
  have hv : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have h2dvd : 2 ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le hpos.ne').mpr hv
    simpa using this
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := prod_eq_two_mul hn
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hbal, add_comm, ← hfac]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem

lemma prime_ne_two_of_dvd_two_pow_add_one {a q : ℕ} (ha : 1 ≤ a) (hd : q ∣ 2 ^ a + 1) :
    q ≠ 2 := by
  rintro rfl
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hd
  omega

lemma prime_dvd_two_pow_odd_add_one {a q : ℕ} (hq : q.Prime) (ha : Odd a)
    (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := ha
  have hq2 : q ≠ 2 := prime_ne_two_of_dvd_two_pow_add_one (by omega) hd
  have hz : (2 : ZMod q) ^ (2 * k + 1) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ (2 * k + 1) + 1) q).mpr hd
    simpa using this
  have hsq : IsSquare (-2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
    linear_combination (-2 : ZMod q) * hz
  exact (ZMod.exists_sq_eq_neg_two_iff hq2).mp hsq

lemma prime_dvd_two_pow_even_add_one_mod_four {a q : ℕ} (hq : q.Prime) (ha : 2 ∣ a) (ha1 : 1 ≤ a)
    (hd : q ∣ 2 ^ a + 1) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := ha
  have hq2 : q ≠ 2 := prime_ne_two_of_dvd_two_pow_add_one ha1 hd
  have hz : (2 : ZMod q) ^ (2 * k) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ (2 * k) + 1) q).mpr hd
    simpa using this
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ k, ?_⟩
    have hpow : (2 : ZMod q) ^ k * (2 : ZMod q) ^ k = (2 : ZMod q) ^ (2 * k) := by
      rw [← pow_add, two_mul]
    linear_combination hpow - hz
  have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq
  have hodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  omega

lemma prime_dvd_two_pow_four_dvd_add_one {a q : ℕ} (hq : q.Prime) (ha : 4 ∣ a) (ha1 : 1 ≤ a)
    (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hmod4 : q % 4 = 1 := prime_dvd_two_pow_even_add_one_mod_four hq
    (dvd_trans (by decide : 2 ∣ 4) ha) ha1 hd
  obtain ⟨k, rfl⟩ := ha
  have hq2 : q ≠ 2 := prime_ne_two_of_dvd_two_pow_add_one ha1 hd
  have hz : (2 : ZMod q) ^ (4 * k) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ (4 * k) + 1) q).mpr hd
    simpa using this
  let x : ZMod q := (2 : ZMod q) ^ k
  have hx4 : x ^ 4 = -1 := by
    have : x ^ 4 = (2 : ZMod q) ^ (4 * k) := by
      dsimp [x]
      rw [← pow_mul, mul_comm]
    linear_combination this + hz
  have hsq2 : IsSquare (2 : ZMod q) := by
    refine ⟨x - x ^ 3, ?_⟩
    calc
      (2 : ZMod q) = -2 * (-1) + x ^ 2 * (-1 + 1) := by ring
      _ = -2 * x ^ 4 + x ^ 2 * (x ^ 4 + 1) := by rw [hx4]
      _ = (x - x ^ 3) * (x - x ^ 3) := by ring
  have hmod8 : q % 8 = 1 ∨ q % 8 = 7 := (ZMod.exists_sq_eq_two_iff hq2).mp hsq2
  omega

lemma three_dvd_two_pow_odd_add_one {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have h4 : ∀ j : ℕ, (2 ^ 2) ^ j % 3 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have hmod : (2 ^ (2 * k + 1) + 1) % 3 = 0 := by
    rw [pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, h4 k]
  exact Nat.dvd_of_mod_eq_zero hmod

lemma five_dvd_two_pow_two_mod_four_add_one {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have h16 : ∀ j : ℕ, (2 ^ 4) ^ j % 5 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have hsplit : a = 4 * (a / 4) + 2 := by omega
  have hmod : (2 ^ a + 1) % 5 = 0 := by
    rw [hsplit, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, h16 (a / 4)]
    norm_num
  exact Nat.dvd_of_mod_eq_zero hmod

lemma not_three_dvd_two_pow_four_dvd_add_one {a : ℕ} (ha : 4 ∣ a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have h16 : ∀ j : ℕ, (2 ^ 4) ^ j % 3 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  intro hd
  have hmod : (2 ^ (4 * k) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [pow_mul, Nat.add_mod, h16 k] at hmod
  norm_num at hmod

lemma not_five_dvd_two_pow_four_dvd_add_one {a : ℕ} (ha : 4 ∣ a) : ¬ 5 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have h16 : ∀ j : ℕ, (2 ^ 4) ^ j % 5 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  intro hd
  have hmod : (2 ^ (4 * k) + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [pow_mul, Nat.add_mod, h16 k] at hmod
  norm_num at hmod

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n hn hnsq => ?_⟩
  have hv1 : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have hpowdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := two_pow_add_one_dvd_two_mul hn
  have hmod4 : padicValNat 2 n % 4 = 0 ∨ padicValNat 2 n % 4 = 1 ∨
      padicValNat 2 n % 4 = 2 ∨ padicValNat 2 n % 4 = 3 := by omega
  rcases hmod4 with h0 | h1m | h2m | h3m
  · have h4 : 4 ∣ padicValNat 2 n := Nat.dvd_of_mod_eq_zero h0
    exact (h3 n hn hnsq hv1 h4
      (not_three_dvd_two_pow_four_dvd_add_one h4)
      (not_five_dvd_two_pow_four_dvd_add_one h4)
      (fun q hq hd => prime_dvd_two_pow_four_dvd_add_one hq h4 hv1 hd)).trans
      ((le_max_right A2 A3).trans (le_max_right A1 _))
  · have hodd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    have h3n : 3 ∣ n := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2)
      ((three_dvd_two_pow_odd_add_one hodd).trans hpowdvd))
    exact (h1 n hn hnsq hodd h3n
      (fun q hq hd => prime_dvd_two_pow_odd_add_one hq hodd hd)).trans (le_max_left _ _)
  · have h5n : 5 ∣ n := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 2)
      ((five_dvd_two_pow_two_mod_four_add_one h2m).trans hpowdvd))
    exact (h2 n hn hnsq h2m h5n
      (fun q hq hd => prime_dvd_two_pow_even_add_one_mod_four hq (by omega) hv1 hd)).trans
      ((le_max_left A2 A3).trans (le_max_right A1 _))
  · have hodd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    have h3n : 3 ∣ n := (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2)
      ((three_dvd_two_pow_odd_add_one hodd).trans hpowdvd))
    exact (h1 n hn hnsq hodd h3n
      (fun q hq hd => prime_dvd_two_pow_odd_add_one hq hodd hd)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2
