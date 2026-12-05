import OMAReductions.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `PolyTime.isPolyTime_primeFactorsList.R1.H1.R1.H2.R1.H1`

Establishes both equivalences for odd `n ≥ 3`: any nontrivial divisor `2 ≤ d ≤ b` of `n` yields
`n.minFac ≤ d ≤ b` via `Nat.minFac_le_of_dvd`, and conversely `p := n.minFac` is prime (since
`n ≠ 1`), divides `n`, and cannot equal `2` (since `¬ 2 ∣ n`), hence satisfies `3 ≤ p ≤ b`.
-/

theorem OMA.solution :
    OMA.R_PolyTime_isPolyTime_primeFactorsList_R1_H1_R1_H2_R1.H1 := by
  intro n b hn hodd
  have h1 : (∃ d : ℕ, 2 ≤ d ∧ d ≤ b ∧ d ∣ n) ↔ n.minFac ≤ b := by
    constructor
    · rintro ⟨d, hd2, hdb, hdn⟩
      exact (Nat.minFac_le_of_dvd hd2 hdn).trans hdb
    · intro hle
      have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      exact ⟨n.minFac, hp.two_le, hle, Nat.minFac_dvd n⟩
  have h2 : (∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ b ∧ p ∣ n) ↔ n.minFac ≤ b := by
    constructor
    · rintro ⟨p, _, hp3, hpb, hpn⟩
      exact (Nat.minFac_le_of_dvd (by omega) hpn).trans hpb
    · intro hle
      have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hne2 : n.minFac ≠ 2 := fun h => hodd (h ▸ hdvd)
      have hp2 : 2 ≤ n.minFac := hp.two_le
      exact ⟨n.minFac, hp, by omega, hle, hdvd⟩
  exact ⟨h2.trans h1.symm, h1⟩
