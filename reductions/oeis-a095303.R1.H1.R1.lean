import OMAReductions.R_oeis_a095303_R1

-- Reduction oeis-a095303.R1.H1.R1 of step oeis-a095303.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a095303_R1_H1_R1

private abbrev cubeRough (v : ℕ) : Prop :=
  2 ≤ v ∧ v < v.minFac ^ 3

private def roughBases (t X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter fun k => cubeRough (k ^ t.factorial - 2)

private def twoPrimeBases (t X : ℕ) : Finset ℕ :=
  (roughBases t X).filter fun k => (k ^ t.factorial - 2).primeFactors.card = 2

/-- At arbitrarily large factorial indices, there is a value with all prime
factors above its cube root. -/
def H1 : Prop :=
  ∀ cutoff : ℕ, ∃ t k : ℕ, cutoff ≤ t ∧ 2 ≤ k ∧ cubeRough (k ^ t.factorial - 2)

/-- At each sufficiently large index, the proportion of rough values with
two distinct prime factors is eventually bounded away from one. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ d X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (d + 1) * (twoPrimeBases t X).card ≤ d * (roughBases t X).card

private lemma card_primeFactors_le_two {v : ℕ} (hv : cubeRough v) :
    v.primeFactors.card ≤ 2 := by
  have hv0 : v ≠ 0 := (lt_of_lt_of_le (by decide) hv.1).ne'
  have hprod : v.minFac ^ v.primeFactorsList.length ≤ v := by
    calc
      _ ≤ v.primeFactorsList.prod :=
        List.pow_card_le_prod _ _ fun p hp =>
          Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
            (Nat.dvd_of_mem_primeFactorsList hp)
      _ = v := Nat.prod_primeFactorsList hv0
  have hlength : v.primeFactorsList.length ≤ 2 := by
    by_contra! h
    exact (not_le_of_gt hv.2)
      ((pow_le_pow_right' (Nat.minFac_pos v) h).trans hprod)
  exact v.primeFactorsList.toFinset_card_le.trans hlength

theorem main : H1 → H2 → OMA.R_oeis_a095303_R1.H1 := by
  intro hrough ⟨T, hcount⟩ cutoff
  obtain ⟨t, k, ht, hk, hkv⟩ := hrough (max cutoff T)
  obtain ⟨d, X₀, hratio⟩ := hcount t ((le_max_right cutoff T).trans ht)
  let X := max X₀ k
  have hkRough : k ∈ roughBases t X := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk, le_max_right X₀ k⟩, hkv⟩
  have hpos : 0 < (roughBases t X).card :=
    Finset.card_pos.mpr ⟨k, hkRough⟩
  have hlt : (twoPrimeBases t X).card < (roughBases t X).card := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left (d + 1) hle
    have hbound := hmul.trans (hratio X (le_max_left X₀ k))
    rw [Nat.add_mul, one_mul] at hbound
    omega
  obtain ⟨a, ha, hanot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have haBounds := Finset.mem_filter.mp ha
  let v := a ^ t.factorial - 2
  have hv : cubeRough v := haBounds.2
  have hcardPos : 0 < v.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hv.1)
  have hcardLe := card_primeFactors_le_two hv
  have hcardNe : v.primeFactors.card ≠ 2 := by
    intro h
    exact hanot (Finset.mem_filter.mpr ⟨ha, h⟩)
  have hpow : IsPrimePow v :=
    isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)
  obtain ⟨p, m, hp, hm, heq⟩ := (isPrimePow_nat_iff v).mp hpow
  refine ⟨t, a, p, m, (le_max_left cutoff T).trans ht,
    (Finset.mem_Icc.mp haBounds.1).1, hp, hm, ?_⟩
  have hvle : 2 ≤ a ^ t.factorial - 2 := hv.1
  change p ^ m = a ^ t.factorial - 2 at heq
  omega

end OMA.R_oeis_a095303_R1_H1_R1
