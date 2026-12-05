import OMAReductions.R_Erdos366_erdos_366_R2

-- Step Erdos366.erdos_366.R2.H2: hypothesis H2 of reduction Erdos366.erdos_366.R2
-- Credit: @ehsanmok
-- Proof adapted from coprime_split_criterion in the reduction file (by jgx0).

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R2.H2 := by
  intro r s d t hr hs hd ht hc he
  have balance (p : ℕ) : r.factorization p + s.factorization p =
      3 * d.factorization p + 2 * t.factorization p := by
    have h := congrArg (fun z : ℕ => z.factorization p) he
    change (r * s).factorization p = (d ^ 3 * t ^ 2).factorization p at h
    rw [Nat.factorization_mul hr hs, Nat.factorization_mul (pow_ne_zero 3 hd) (pow_ne_zero 2 ht),
      Nat.factorization_pow, Nat.factorization_pow] at h
    exact h
  have separate {p : ℕ} (hp : p.Prime) (hpr : p ∣ r) (hps : p ∣ s) : False := by
    have h := Nat.dvd_gcd hpr hps
    have hg : r.gcd s = 1 := hc
    exact hp.not_dvd_one (hg ▸ h)
  constructor
  · intro p hmem
    obtain ⟨hp, hpr, _⟩ := Nat.mem_primeFactors.mp hmem
    have hz := Nat.factorization_eq_zero_of_not_dvd (separate hp hpr)
    have hlo := (hp.dvd_iff_one_le_factorization hr).mp hpr
    have hbal := balance p
    apply (hp.pow_dvd_iff_le_factorization hr).mpr
    omega
  constructor
  · intro hfull p hp hone
    by_cases hpd : p ∣ d
    · exact Or.inl hpd
    · right
      by_contra hpr
      have hdz := Nat.factorization_eq_zero_of_not_dvd hpd
      have hrz := Nat.factorization_eq_zero_of_not_dvd hpr
      have hbal := balance p
      have hps : p ∣ s := (hp.dvd_iff_one_le_factorization hs).mpr (by omega)
      have hthree := (hp.pow_dvd_iff_le_factorization hs).mp
        (hfull p (Nat.mem_primeFactors.mpr ⟨hp, hps, hs⟩))
      omega
  · intro hfilter p hmem
    obtain ⟨hp, hps, _⟩ := Nat.mem_primeFactors.mp hmem
    have hpr : ¬ p ∣ r := fun h => separate hp h hps
    have hrz := Nat.factorization_eq_zero_of_not_dvd hpr
    have hlo := (hp.dvd_iff_one_le_factorization hs).mp hps
    have hbal := balance p
    apply (hp.pow_dvd_iff_le_factorization hs).mpr
    by_cases hpd : p ∣ d
    · have := (hp.dvd_iff_one_le_factorization hd).mp hpd
      omega
    · have hdz := Nat.factorization_eq_zero_of_not_dvd hpd
      by_contra hbad
      have hone : t.factorization p = 1 := by omega
      exact (hfilter p hp hone).elim hpd hpr
