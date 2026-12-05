import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1

/-! Split the unique donor according to whether it divides the odd cofactor. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ (d : ℕ) (T : Finset ℕ), d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧ d ∉ T ∧
        2 * q ^ j' ∣ 1 + d ∧ T.card + 1 ≤ a + 1 - k₀ ∧
        (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        ∃ c : ℕ, ordCompl[q] (2 ^ a + 1) = d * c ∧ c ∣ ∏ p ∈ T, p ∧
          c * (1 + d) * (∏ p ∈ T, (1 + p)) =
            2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ T, p}.Finite

def H2 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ (d : ℕ) (T : Finset ℕ), d.Prime ∧ d ≠ 2 ∧ d ≠ q ∧ d ∉ T ∧
        2 * q ^ j' ∣ 1 + d ∧ T.card + 1 ≤ a + 1 - k₀ ∧
        (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (∃ r ∈ T, d < r ∧ d ∣ 1 + r) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ T, p ∧
        ordCompl[q] (2 ^ a + 1) * ((1 + d) * ∏ p ∈ T, (1 + p)) =
          2 ^ (a + 1 - k₀) * q ^ j' * (d * ∏ p ∈ T, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ q k v j b hq hn hk hv hj hw hb hd hf
  apply ((h₁ q k v j b hq hn hk hv hj hw hb hd hf).union
    (h₂ q k v j b hq hn hk hv hj hw hb hd hf)).subset
  rintro m ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, S, _, hc, hp,
    ⟨d, hds, hshift, huniq⟩, hdiv, he⟩
  let T := S.erase d
  have hdp := hp d hds
  have hcard : T.card + 1 ≤ b * m + 1 - k := by
    simpa [T, Finset.card_erase_add_one hds] using hc
  have hall : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p := by
    intro p h
    obtain ⟨h₁, h₂, h₃⟩ := hp p (Finset.mem_of_mem_erase h)
    exact ⟨h₁, h₂, h₃, huniq p h⟩
  have hprod := Finset.mul_prod_erase S (fun p : ℕ => p) hds
  have hplus := Finset.mul_prod_erase S (fun p : ℕ => 1 + p) hds
  rw [← hprod] at hdiv he
  rw [← hplus] at he
  let C := ordCompl[q] (2 ^ (b * m) + 1)
  change C ∣ d * ∏ p ∈ T, p at hdiv
  by_cases h : d ∣ C
  · obtain ⟨c, hcc⟩ := h
    left
    refine ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, T, hdp.1,
      hdp.2.1, hdp.2.2, Finset.notMem_erase _ _, hshift, hcard, hall, c, hcc, ?_, ?_⟩
    · rw [hcc] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_left hdp.1.pos hdiv
    · apply Nat.eq_of_mul_eq_mul_left hdp.1.pos
      rw [show ordCompl[q] (2 ^ (b * m) + 1) = d * c from hcc] at he
      convert he using 1 <;> ring
  · right
    have hcross : d ∣ C * ((1 + d) * ∏ p ∈ T, (1 + p)) := by
      change d ∣ ordCompl[q] (2 ^ (b * m) + 1) * ((1 + d) * ∏ p ∈ S.erase d, (1 + p))
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hd1 : ¬ d ∣ 1 + d := by
      intro hx
      exact hdp.1.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl d)).mpr hx)
    have hT := ((hdp.1.dvd_mul.mp ((hdp.1.dvd_mul.mp hcross).resolve_left h)).resolve_left hd1)
    obtain ⟨r, hr, hdr⟩ := (hdp.1.prime.dvd_finsetProd_iff _).mp hT
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + r) hdr
    have hne := Finset.ne_of_mem_erase hr
    have hod := hdp.1.odd_of_ne_two hdp.2.1
    have hor := (hall r hr).1.odd_of_ne_two (hall r hr).2.1
    obtain ⟨x, hx⟩ := hod
    obtain ⟨y, hy⟩ := hor
    exact ⟨hm, ho, hqm, hcop, hka, h5, hval, hgt, hsq, d, T, hdp.1, hdp.2.1,
      hdp.2.2, Finset.notMem_erase _ _, hshift, hcard, hall, ⟨r, hr, by omega, hdr⟩,
      (hdp.1.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hdiv, he⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
