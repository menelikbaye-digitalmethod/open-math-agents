import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2 (z_bounds dvd_four_pow_add_one_ge)

def H1 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 →
  (∀ q : ℕ, q.Prime → q ∣ 4 ^ p + 1 → q ≠ 5 → q % 3 ≠ 2) →
  ¬ (∃ q r : ℕ, q.Prime ∧ q ≠ 5 ∧ q ∣ 4 ^ p + 1 ∧ r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r % 3 = 2 ∧ r ∣ q + 1) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ),
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

def H2 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 →
  (∀ q : ℕ, q.Prime → q ∣ 4 ^ p + 1 → q ≠ 5 → q % 3 ≠ 2) →
  ∀ q r : ℕ, q.Prime → q ≠ 5 → q ∣ 4 ^ p + 1 →
    r.Prime → r ≠ 2 → r ≠ 5 → r % 3 = 2 → r ∣ q + 1 →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ),
    z = r →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

theorem seed_constraints {p n z : ℕ} (hp : p.Prime) (hp127 : 127 < p)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hz16 : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hm : padicValNat 2 n % 4 = 2) (hpd : p ∣ padicValNat 2 n / 2) :
    (∀ q : ℕ, q.Prime → q ∣ 4 ^ p + 1 → q ≠ 5 → q % 3 ≠ 2) ∧
    (∀ q r : ℕ, q.Prime → q ≠ 5 → q ∣ 4 ^ p + 1 →
      r.Prime → r ≠ 2 → r ≠ 5 → r % 3 = 2 → r ∣ q + 1 → z = r) := by
  have hz := ((hS z).mpr rfl).1
  obtain ⟨hz7, hz331⟩ := z_bounds hz16
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_, _, _, h3⟩ := setup5 hP hz hz7 E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨hclose, hroot, _⟩ := facts hP hK E
  have seed := fun q (hq : Nat.Prime q) (h5 : q ≠ 5) (hd : q ∣ 4 ^ p + 1) => by
    have hge := dvd_four_pow_add_one_ge hp hp127 hq h5 hd
    exact hroot q hq (by omega) (by simpa using (show q ≠ z by omega))
      (hd.trans (odd_half_divisor hm hpd))
  constructor
  · intro q hq hd h5 hmod
    exact h5 (h3 q (seed q hq h5 hd) (by omega))
  · intro q r hq h5 hd hr hr2 hr5 hr3 hrd
    by_contra hne
    have hrP := hclose r hr hr2 (by simpa using Ne.symm hne) q (seed q hq h5 hd) hrd
    exact hr5 (h3 r hrP (by omega))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro left right p hp hlarge hmod
  classical
  by_cases hg : (∀ q : ℕ, q.Prime → q ∣ 4 ^ p + 1 → q ≠ 5 → q % 3 ≠ 2)
  · by_cases he : ∃ q r : ℕ, q.Prime ∧ q ≠ 5 ∧ q ∣ 4 ^ p + 1 ∧ r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r % 3 = 2 ∧ r ∣ q + 1
    · obtain ⟨q, r, hq, h5, hd, hr, hr2, hr5, hr3, hrd⟩ := he
      obtain ⟨A, hA⟩ := right p hp hlarge hmod hg q r hq h5 hd hr hr2 hr5 hr3 hrd
      refine ⟨A, ?_⟩
      intro n hn z hz hs hez h20 h28 hm hpd
      have hzr := (seed_constraints hp hlarge hn hz hs hm hpd).2 q r hq h5 hd hr hr2 hr5 hr3 hrd
      exact hA n hn z hz hzr hs hez h20 h28 hm hpd
    · exact left p hp hlarge hmod hg he
  · refine ⟨0, ?_⟩
    intro n hn z hz hs hez h20 h28 hm hpd
    exact False.elim (hg (seed_constraints hp hlarge hn hz hs hm hpd).1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R1
