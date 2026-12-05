import OMAStatements.S_oeis_a099143
import Mathlib

-- Reduction oeis-a099143.R1 of A099143: S(k) = S(k + 6) has no solution (S the Kempner function).
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A099143 (n = 6) to k and k + 6 both composite
Credit: @loopstudioapp

For a prime p, S(p) = p. If k + 6 is prime then S(k + 6) = k + 6 > k >= S(k).
If k is a prime p >= 5 and S(k + 6) = p, then k + 6 divides p! = p (p - 1)!, and
k + 6 is coprime to p (p does not divide 6), so k + 6 divides (p - 1)!, against
the minimality of S(k + 6). For k = 2, 3: 8 does not divide 2! and 9 does not divide 3!.
What is left is k and k + 6 both not prime (k = 1 is covered since 7 is prime),
split by the parity of k into H1 and H2.
-/

namespace OMA.R_oeis_a099143_R1

open OMA.S_oeis_a099143

/-- Even k with k and k + 6 both not prime. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Even k → ¬ k.Prime → ¬ (k + 6).Prime → kempner k ≠ kempner (k + 6)

/-- Odd k with k and k + 6 both not prime. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Odd k → ¬ k.Prime → ¬ (k + 6).Prime → kempner k ≠ kempner (k + 6)

lemma mem_set {n : ℕ} (hn : 1 ≤ n) : n ∈ {m : ℕ | 1 ≤ m ∧ n ∣ m.factorial} :=
  ⟨hn, Nat.dvd_factorial (by omega) le_rfl⟩

lemma kempner_spec {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ kempner n ∧ n ∣ (kempner n).factorial := by
  have := Nat.sInf_mem ⟨n, mem_set hn⟩
  exact this

lemma kempner_le {n m : ℕ} (hm : 1 ≤ m) (h : n ∣ m.factorial) : kempner n ≤ m :=
  Nat.sInf_le ⟨hm, h⟩

lemma kempner_le_self {n : ℕ} (hn : 1 ≤ n) : kempner n ≤ n :=
  kempner_le hn (Nat.dvd_factorial (by omega) le_rfl)

lemma kempner_prime {p : ℕ} (hp : p.Prime) : kempner p = p := by
  apply le_antisymm (kempner_le_self hp.one_lt.le)
  obtain ⟨_, h⟩ := kempner_spec hp.one_lt.le
  exact (Nat.Prime.dvd_factorial hp).1 h

lemma dvd_of_kempner_eq {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hk : kempner n = p)
    (hcop : Nat.Coprime n p) : False := by
  obtain ⟨_, h⟩ := kempner_spec hn
  rw [hk] at h
  have hp2 := hp.two_le
  have hfac : p.factorial = p * (p - 1).factorial := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega]
    rw [Nat.factorial_succ, show p - 1 + 1 = p by omega]
  rw [hfac] at h
  have h' : n ∣ (p - 1).factorial := hcop.dvd_of_dvd_mul_left h
  have := kempner_le (show 1 ≤ p - 1 by omega) h'
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099143.main := by
  intro h1 h2 k hk heq
  by_cases hk6 : (k + 6).Prime
  · rw [kempner_prime hk6] at heq
    have := kempner_le_self hk
    omega
  by_cases hkp : k.Prime
  · rw [kempner_prime hkp] at heq
    have hk2 := hkp.two_le
    by_cases hk5 : 5 ≤ k
    · apply dvd_of_kempner_eq (show 1 ≤ k + 6 by omega) hkp heq.symm
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hkp]
      intro hd
      have h6 : k ∣ 6 := (Nat.dvd_add_right (dvd_refl k)).1 hd
      have := Nat.le_of_dvd (by norm_num) h6
      interval_cases k
      · norm_num at h6
      · norm_num at hkp
    · obtain ⟨_, h⟩ := kempner_spec (show 1 ≤ k + 6 by omega)
      rw [← heq] at h
      interval_cases k
      · norm_num [Nat.factorial] at h
      · norm_num [Nat.factorial] at h
      · norm_num at hkp
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k hk he hkp hk6 heq
  · exact h2 k hk ho hkp hk6 heq

end OMA.R_oeis_a099143_R1
