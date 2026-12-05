import OMAReductions.R_oeis_a097588_R1

-- Credit: @RGerhardt-Pressmind

namespace OMA.P_oeis_a097588_R1_H1

/-- Beyond 5, a primorial is at least 30 times its largest prime factor. -/
theorem primorial_lower {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : 30*p ≤ primorial p := by
  have cop : p.Coprime 30 := by
    rw [show 30 = 2*3*5 by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
        hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))⟩,
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))⟩
  have dvd30 : 30 ∣ primorial p := (show primorial 5 = 30 by decide) ▸
    primorial_dvd_primorial (show 5 ≤ p by omega)
  exact Nat.le_of_dvd (primorial_pos p) (cop.symm.mul_dvd_of_dvd_of_dvd dvd30 hp.dvd_primorial)

/-- All possible offsets in the proposed window must themselves be primes
strictly larger than the largest prime used to construct the primorial. -/
theorem witness_prime {p m : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hm : 1 < m) (hm8 : m < 8*p) (hq : (primorial p - m).Prime) :
    m.Prime ∧ p < m := by
  have hbig := primorial_lower hp h7
  have hmin := Nat.minFac_prime (show m ≠ 1 by omega)
  have hminlarge : p < m.minFac := by
    by_contra! hle
    have d := Nat.dvd_sub ((hmin.dvd_primorial_iff).mpr hle) (Nat.minFac_dvd m)
    have e := (Nat.prime_dvd_prime_iff_eq hmin hq).mp d
    omega
  have hpr : m.Prime := by
    by_contra hn
    have bound := Nat.minFac_sq_le_self (show 0 < m by omega) hn
    nlinarith [Nat.mul_self_le_mul_self (show p+1 ≤ m.minFac by omega),
      Nat.zero_le ((p-3)^2)]
  exact ⟨hpr, lt_of_lt_of_le hminlarge (Nat.minFac_le (by omega))⟩


theorem proof : OMA.R_oeis_a097588_R1.H1 := by
  intro p hp h7 q hq h8
  have hbig := primorial_lower hp h7
  have hpos : 2 ≤ primorial p - q := by omega
  constructor
  · intro h
    obtain ⟨pq, lt⟩ := witness_prime hp h7 hq h8 h
    refine ⟨pq, lt, ?_⟩
    intro r hr _ hsq hd
    have eq := (Nat.prime_dvd_prime_iff_eq hr h).mp hd
    nlinarith [hr.two_le]
  · rintro ⟨pq, lt, sieve⟩
    by_contra hn
    let d := (primorial p-q).minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have dvd : d ∣ primorial p-q := Nat.minFac_dvd _
    have hs : d^2 ≤ primorial p-q := Nat.minFac_sq_le_self (by omega) hn
    have hl : p < d := by
      by_contra! hle
      have divides := Nat.dvd_sub (hd.dvd_primorial_iff.mpr hle) dvd
      have cut : primorial p - (primorial p - q) = q := by omega
      rw [cut] at divides
      have eq := (Nat.prime_dvd_prime_iff_eq hd pq).mp divides
      omega
    exact sieve d hd hl hs dvd

end OMA.P_oeis_a097588_R1_H1

theorem OMA.solution : OMA.R_oeis_a097588_R1.H1 := OMA.P_oeis_a097588_R1_H1.proof
