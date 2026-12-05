import OMAReductions.R_oeis_a386703_R1

-- Reduction oeis-a386703.R1.H1.R1 of step oeis-a386703.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a386703_R1_H1_R1

open OMA.S_oeis_a386703

/-- At pentagonal indices with a common factor, the gcd is a proper divisor of `q n`. -/
def H1 : Prop :=
  ∀ k : ℤ,
    let n := pentagonal k
    7 < n → 1 < (q n).gcd (p n) → (q n).gcd (p n) < q n

/-- In the coprime case, some primary factor of `q n` obstructs the residue `1`. -/
def H2 : Prop :=
  ∀ k : ℤ,
    let n := pentagonal k
    7 < n → (q n).Coprime (p n) →
      ∃ ℓ ∈ (q n).primeFactors,
        ¬ ((ℓ ^ (q n).factorization ℓ : ℕ) : ℤ) ∣ (p n : ℤ) - 1

/-- In the coprime case, some primary factor of `q n` obstructs the residue `-1`. -/
def H3 : Prop :=
  ∀ k : ℤ,
    let n := pentagonal k
    7 < n → (q n).Coprime (p n) →
      ∃ ℓ ∈ (q n).primeFactors,
        ¬ ((ℓ ^ (q n).factorization ℓ : ℕ) : ℤ) ∣ (p n : ℤ) + 1

private theorem one_lt_q {n : ℕ} (hn : 7 < n) : 1 < q n := by
  let pair : n.Partition :=
    { parts := {n - 1, 1}
      parts_pos := by
        intro i hi
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
        omega
      parts_sum := by
        simp
        omega }
  unfold q
  refine Finset.one_lt_card_iff.mpr ⟨Nat.Partition.indiscrete n, pair, ?_, ?_, ?_⟩
  · simp [Nat.Partition.indiscrete_parts (show n ≠ 0 by omega)]
  · simp [pair, show n - 1 ≠ 1 by omega]
  · intro heq
    have hcard := congrArg (fun π : n.Partition => π.parts.card) heq
    simp [pair, Nat.Partition.indiscrete_parts (show n ≠ 0 by omega)] at hcard

private theorem coprime_of_unit_residue {n : ℕ} {r : ℤ} (hr : IsCenteredResidue n r)
    (hu : r.natAbs = 1) : (q n).Coprime (p n) := by
  have hq : ((q n).gcd (p n) : ℤ) ∣ (q n : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hp : ((q n).gcd (p n) : ℤ) ∣ (p n : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hres : ((q n).gcd (p n) : ℤ) ∣ r := by
    simpa only [sub_sub_cancel] using dvd_sub hp (hq.trans hr.1.dvd)
  apply Nat.dvd_one.mp
  simpa only [Int.natAbs_natCast, hu] using Int.natAbs_dvd_natAbs.mpr hres

theorem main : H1 → H2 → H3 → OMA.R_oeis_a386703_R1.H1 := by
  intro hzero hpos hneg n hn hsq r hr
  obtain ⟨k, rfl⟩ := (OMA.R_oeis_a386703_R1.pentagonal_iff_square n).mpr hsq
  let n := pentagonal k
  change 7 < n at hn
  change IsCenteredResidue n r at hr
  by_contra! hsmall
  have hb := abs_le.mp hsmall
  have hc : r = 0 ∨ r = 1 ∨ r = -1 := by omega
  rcases hc with rfl | rfl | rfl
  · have hd : q n ∣ p n := Int.natCast_dvd_natCast.mp (by simpa using hr.1.dvd)
    have hg : (q n).gcd (p n) = q n := Nat.gcd_eq_left_iff_dvd.mpr hd
    have hcommon : 1 < (q n).gcd (p n) := by
      rw [hg]
      exact one_lt_q hn
    have hlt : (q n).gcd (p n) < q n := hzero k hn hcommon
    rw [hg] at hlt
    exact (lt_irrefl (q n)) hlt
  · obtain ⟨ℓ, _, hℓ⟩ := hpos k hn (coprime_of_unit_residue hr (by decide))
    exact hℓ ((Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd (q n) ℓ)).trans hr.1.dvd)
  · obtain ⟨ℓ, _, hℓ⟩ := hneg k hn (coprime_of_unit_residue hr (by decide))
    exact hℓ ((Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd (q n) ℓ)).trans
      (by simpa using hr.1.dvd))

end OMA.R_oeis_a386703_R1_H1_R1
