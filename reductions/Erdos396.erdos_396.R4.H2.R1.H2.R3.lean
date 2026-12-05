import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1

/-! A density reduction separating the existence of a carry from its multiplicity. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3

/-- Positive upper density of progression points having a higher carry for
every large prime divisor in the window, ignoring its multiplicity. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, ∀ T : ℕ, ∃ N ≥ T, ∃ S : Finset ℕ,
    N < C * S.card ∧ ∀ n ∈ S, n < N ∧ k < n ∧
      (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → 2 * k < p → ∀ i ≤ k, p ∣ n - i →
        ∃ j ≥ 2, j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)

/-- Repeated prime factors with too few higher carries give a density-zero
exception set, even off the progression. -/
def H2 : Prop :=
  ∀ k C : ℕ, ∃ T : ℕ, ∀ N ≥ T, ∀ S : Finset ℕ,
    (∀ n ∈ S, n < N ∧ ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ ∃ i ≤ k,
      p ^ 2 ∣ n - i ∧
      ((Finset.Icc 2 (Nat.log p (2 * n))).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))).card < (n - i).factorization p) →
    C * S.card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1.H2 := by
  intro dense sparse k hk
  obtain ⟨C, hc⟩ := dense k hk
  obtain ⟨T, ht⟩ := sparse k C
  obtain ⟨N, hN, S, hcard, hs⟩ := hc T
  by_contra! hn
  apply (Nat.not_le_of_gt hcard)
  apply ht N hN S
  intro n hns
  obtain ⟨hnN, hkn, hmod, carry⟩ := hs n hns
  refine ⟨hnN, ?_⟩
  have powers (p : ℕ) (hp : p.Prime) (hpk : p ≤ 2 * k) : p ^ (k + 1) ∣ n + 1 :=
    (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpk) _).trans hmod
  have fail := hn n hkn (fun p hp hpk => powers p hp (by omega))
    (fun p hp _ hpk => (dvd_pow_self p (by omega : k + 1 ≠ 0)).trans (powers p hp hpk))
  obtain ⟨p, hp, hpk, i, hi, hbad⟩ := fail
  refine ⟨p, hp, hpk, i, hi, ?_, hbad⟩
  by_contra hsq
  have hle := OMA.R_Erdos396_erdos_396_R4_H2_R1.factorization_le_one_of_not_sq_dvd
    hp (by omega : n - i ≠ 0) hsq
  have hd : p ∣ n - i := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hbad
    omega
  obtain ⟨j, hj, hlog, hcarry⟩ := carry p hp hpk i hi hd
  have hpos : 0 < ((Finset.Icc 2 (Nat.log p (2 * n))).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hlog⟩, hcarry⟩⟩
  omega

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3
