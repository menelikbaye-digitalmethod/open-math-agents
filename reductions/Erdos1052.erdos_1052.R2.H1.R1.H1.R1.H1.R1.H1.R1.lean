import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R1.H1.R1

Splits primitive repeated odd prime divisors of `2 ^ a + 1` (with `a = n.factorization 2`) in
Erdos problem 1052 by parity and 2-adic residue of `a`:
1. Unconditionally settles `a <= 2` (for `a = 0`, `2^0 + 1 = 2` has no odd prime divisor; for
   `a = 1, 2`, `2^a + 1` is prime so the filtered set has cardinality at most `1`).
2. `H1`: odd `a >= 3`, extracting the cofactor `(2 ^ a + 1) / 3` and lower bound `2 * a + 1 <= p`.
3. `H2`: `a = 2 (mod 4)` with `a >= 6`, applying the Aurifeuillean factorization `L * M = 2 ^ a + 1`
   and congruence `p = 1 (mod 4)`.
4. `H3`: `4 | a` with `a >= 4`, enforcing `p = 1 (mod 8)` and `2 * a + 1 <= p`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R1

theorem odd_mult_one {m : ℕ} (hm : Odd m) : 3 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [← Int.natCast_dvd_natCast]
  push_cast
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hid : (2 : ℤ) ^ (2 * (k + 1) + 1) + 1 =
        (2 : ℤ) ^ 2 * ((2 : ℤ) ^ (2 * k + 1) + 1) - 3 := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_refl 3)

theorem small_a_card_le_one {R : Finset ℕ} {a : ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2) (ha : a ≤ 2) :
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1)).card ≤
      1 := by
  interval_cases a
  · have hemp : R.filter
        (fun p => p ∣ 2 ^ 0 + 1 ∧ orderOf (2 : ZMod p) = 2 * 0 ∧ 2 * 0 ∣ p - 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hpR ⟨hd, _⟩
      obtain ⟨hp, hp2⟩ := hR p hpR
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
    rw [hemp]
    simp
  · have hsub : R.filter
        (fun p => p ∣ 2 ^ 1 + 1 ∧ orderOf (2 : ZMod p) = 2 * 1 ∧ 2 * 1 ∣ p - 1) ⊆ {3} := by
      intro p hp
      obtain ⟨hpR, hd, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_prime, _⟩ := hR p hpR
      rw [Finset.mem_singleton]
      exact (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd |>.resolve_left hp_prime.ne_one
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : R.filter
        (fun p => p ∣ 2 ^ 2 + 1 ∧ orderOf (2 : ZMod p) = 2 * 2 ∧ 2 * 2 ∣ p - 1) ⊆ {5} := by
      intro p hp
      obtain ⟨hpR, hd, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_prime, _⟩ := hR p hpR
      rw [Finset.mem_singleton]
      exact (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hd |>.resolve_left hp_prime.ne_one
    exact (Finset.card_le_card hsub).trans (by simp)

theorem ge_two_mul_add_one_of_dvd {p a : ℕ} (hp : p.Prime) (hd : 2 * a ∣ p - 1) :
    2 * a + 1 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hle : 2 * a ≤ p - 1 := Nat.le_of_dvd (by omega) hd
  omega

theorem odd_a_ge3_cofactor {p a : ℕ} (hp : p.Prime) (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1)
    (hd : p ∣ 2 ^ a + 1) (hd_ord : 2 * a ∣ p - 1) :
    p ∣ (2 ^ a + 1) / 3 ∧ 2 * a + 1 ≤ p := by
  have hle : 2 * a + 1 ≤ p := ge_two_mul_add_one_of_dvd hp hd_ord
  refine ⟨?_, hle⟩
  have hp_ne3 : p ≠ 3 := by omega
  have h3_dvd : 3 ∣ 2 ^ a + 1 := odd_mult_one ⟨a / 2, by omega⟩
  have hmul : p ∣ 3 * ((2 ^ a + 1) / 3) := by
    rwa [Nat.mul_div_cancel' h3_dvd]
  exact (hp.dvd_mul.mp hmul).resolve_left fun hp3 =>
    hp_ne3 ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hp3 |>.resolve_left hp.ne_one)

theorem aurifeuillean_factorization {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) ∧
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) = 2 ^ (4 * k + 2) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle1 : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 := by omega
  refine ⟨hle, ?_⟩
  have h1 : (2 : ℤ) ^ (4 * k + 2) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  have h2 : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  zify [hle1]
  rw [h1]
  linear_combination -h2

theorem aurifeuillean_branch {p a : ℕ} (hp : p.Prime) (ha6 : 6 ≤ a) (ha42 : a % 4 = 2)
    (hd : p ∣ 2 ^ a + 1) (hd_ord : 2 * a ∣ p - 1) :
    (p ∣ 2 ^ (2 * (a / 4) + 1) + 1 - 2 ^ ((a / 4) + 1) ∨
      p ∣ 2 ^ (2 * (a / 4) + 1) + 1 + 2 ^ ((a / 4) + 1)) ∧ p % 4 = 1 := by
  have hk1 : 1 ≤ a / 4 := by omega
  have ha_eq : 4 * (a / 4) + 2 = a := by omega
  obtain ⟨_, hfac⟩ := aurifeuillean_factorization hk1
  rw [ha_eq] at hfac
  have hmul : p ∣ (2 ^ (2 * (a / 4) + 1) + 1 - 2 ^ (a / 4 + 1)) *
      (2 ^ (2 * (a / 4) + 1) + 1 + 2 ^ (a / 4 + 1)) := by
    rwa [hfac]
  refine ⟨hp.dvd_mul.mp hmul, ?_⟩
  have h4a : 4 ∣ 2 * a := ⟨a / 2, by omega⟩
  have h4p : 4 ∣ p - 1 := h4a.trans hd_ord
  have hp2 : 2 ≤ p := hp.two_le
  omega

theorem four_dvd_mod8 {p a : ℕ} (hp : p.Prime) (ha4 : 4 ∣ a) (hd_ord : 2 * a ∣ p - 1) :
    p % 8 = 1 ∧ 2 * a + 1 ≤ p := by
  have hle : 2 * a + 1 ≤ p := ge_two_mul_add_one_of_dvd hp hd_ord
  refine ⟨?_, hle⟩
  have h8a : 8 ∣ 2 * a := by
    obtain ⟨m, rfl⟩ := ha4
    exact ⟨m, by ring⟩
  have h8p : 8 ∣ p - 1 := h8a.trans hd_ord
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- Odd exponent branch `3 <= a`, extracting the cofactor `(2 ^ a + 1) / 3` and `2 * a + 1 <= p`. -/
def H1 : Prop :=
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 3 ≤ a → a % 2 = 1 →
    (R.filter (fun p => p ∣ (2 ^ a + 1) / 3 ∧ orderOf (2 : ZMod p) = 2 * a ∧
      2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)).card ≤ K1

/-- Aurifeuillean exponent branch `a = 2 (mod 4)` with `6 <= a`. -/
def H2 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := a / 4
    let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
    let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
    4 ≤ S.card → 6 ≤ a → a % 4 = 2 →
    (R.filter (fun p => (p ∣ L ∨ p ∣ M) ∧ p % 4 = 1 ∧
      orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1)).card ≤ K2

/-- Divisible-by-4 exponent branch `4 | a` with `4 <= a` and `p = 1 (mod 8)`. -/
def H3 : Prop :=
  ∃ K3 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 4 ≤ a → 4 ∣ a →
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 8 = 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
      2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)).card ≤ K3

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩ ⟨K3, hK3⟩
  refine ⟨max 1 (max K1 (max K2 K3)), fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set a := n.factorization 2
  have hR_prop : ∀ p ∈ R, p.Prime ∧ p ≠ 2 := fun p hpR => by
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hpR
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hp2⟩
  by_cases ha2 : a ≤ 2
  · exact le_trans (small_a_card_le_one hR_prop ha2) (le_max_left _ _)
  · have ha3 : 3 ≤ a := by omega
    by_cases ha_odd : a % 2 = 1
    · have hsub : R.filter
          (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1) ⊆
          R.filter (fun p => p ∣ (2 ^ a + 1) / 3 ∧ orderOf (2 : ZMod p) = 2 * a ∧
            2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p) := by
        intro p hp
        obtain ⟨hpR, hd, hord, hd_ord⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_prime, _⟩ := hR_prop p hpR
        obtain ⟨hd_cof, hle⟩ := odd_a_ge3_cofactor hp_prime ha3 ha_odd hd hd_ord
        exact Finset.mem_filter.mpr ⟨hpR, hd_cof, hord, hd_ord, hle⟩
      have hcard := (Finset.card_le_card hsub).trans (hK1 n hn hS4 ha3 ha_odd)
      exact hcard.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · by_cases ha4 : 4 ∣ a
      · have ha4_le : 4 ≤ a := by
          obtain ⟨m, hm⟩ := ha4
          omega
        have hsub : R.filter
            (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1) ⊆
            R.filter (fun p => p ∣ 2 ^ a + 1 ∧ p % 8 = 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
              2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p) := by
          intro p hp
          obtain ⟨hpR, hd, hord, hd_ord⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp_prime, _⟩ := hR_prop p hpR
          obtain ⟨hmod8, hle⟩ := four_dvd_mod8 hp_prime ha4 hd_ord
          exact Finset.mem_filter.mpr ⟨hpR, hd, hmod8, hord, hd_ord, hle⟩
        have hcard := (Finset.card_le_card hsub).trans (hK3 n hn hS4 ha4_le ha4)
        exact hcard.trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      · have ha6 : 6 ≤ a := by omega
        have ha42 : a % 4 = 2 := by omega
        have hsub : R.filter
            (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1) ⊆
            R.filter (fun p =>
              (p ∣ 2 ^ (2 * (a / 4) + 1) + 1 - 2 ^ (a / 4 + 1) ∨
                p ∣ 2 ^ (2 * (a / 4) + 1) + 1 + 2 ^ (a / 4 + 1)) ∧ p % 4 = 1 ∧
                orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1) := by
          intro p hp
          obtain ⟨hpR, hd, hord, hd_ord⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp_prime, _⟩ := hR_prop p hpR
          obtain ⟨hLM, hmod4⟩ := aurifeuillean_branch hp_prime ha6 ha42 hd hd_ord
          exact Finset.mem_filter.mpr ⟨hpR, hLM, hmod4, hord, hd_ord⟩
        have hcard := (Finset.card_le_card hsub).trans (hK2 n hn hS4 ha6 ha42)
        exact hcard.trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R1
