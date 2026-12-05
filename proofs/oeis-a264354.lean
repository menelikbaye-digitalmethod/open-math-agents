import OMAStatements.S_oeis_a264354

-- Credit: @dogaozden

namespace OMA.Aux264354
open OMA.S_oeis_a264354

theorem odd_sq_eight : ∀ K : ZMod 8, (2 * K + 1) ^ 2 = 1 := by decide

theorem pigeon : ∀ k r₁ r₂ r₃ : ZMod 8, r₁ ^ 2 = 2 * k → r₂ ^ 2 = 2 * k → r₃ ^ 2 = 2 * k →
    r₁ = r₂ ∨ r₁ = r₃ ∨ r₂ = r₃ := by decide

theorem dvd8 (e : ℤ) : (8 : ℤ) ∣ e ↔ ((e : ZMod 8) = 0) := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

/-- Residue facts for one proper solution. -/
theorem sol_facts (D : ℤ) (s : ℤ × ℤ) (hs : ProperSol D s) :
    ((s.1 : ZMod 8)) ^ 2 = (D : ZMod 8) * (s.2 : ZMod 8) ^ 2 ∧ ((s.2 : ZMod 8)) ^ 2 = 1 := by
  obtain ⟨heq, hg⟩ := hs
  have hyodd : Odd s.2 := by
    rcases Int.even_or_odd s.2 with he | ho
    · exfalso
      have hx2 : Even (s.1 ^ 2) := by
        have : s.1 ^ 2 = 8 + D * s.2 ^ 2 := by linarith
        rw [this]
        obtain ⟨k, hk⟩ := he
        exact ⟨4 + D * k * k * 2, by rw [hk]; ring⟩
      have hx : Even s.1 := (Int.even_pow.mp hx2).1
      have hc : IsCoprime s.1 s.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg
      have hu := hc.isUnit_of_dvd' (even_iff_two_dvd.mp hx) (even_iff_two_dvd.mp he)
      rw [Int.isUnit_iff] at hu
      omega
    · exact ho
  refine ⟨?_, ?_⟩
  · have h8 : ((s.1 ^ 2 - D * s.2 ^ 2 : ℤ) : ZMod 8) = ((8 : ℤ) : ZMod 8) := by rw [heq]
    push_cast at h8
    have h80 : (8 : ZMod 8) = 0 := by decide
    rw [h80] at h8
    linear_combination h8
  · obtain ⟨k, hk⟩ := hyodd
    rw [hk]
    push_cast
    exact odd_sq_eight _

end OMA.Aux264354

open OMA.S_oeis_a264354 OMA.Aux264354 in
theorem OMA.solution : type_of% @OMA.S_oeis_a264354.main := by
  intro D _ hE _ s hs
  obtain ⟨k, hk⟩ := hE
  have hd : (D : ZMod 8) = 2 * (k : ZMod 8) := by rw [hk]; push_cast; ring
  have F := fun i => sol_facts D (s i) (hs i)
  have hr : ∀ i, ((s i).1 * (s i).2 : ZMod 8) ^ 2 = 2 * (k : ZMod 8) := by
    intro i
    obtain ⟨h1, h2⟩ := F i
    rw [← hd]
    linear_combination ((s i).2 : ZMod 8) ^ 2 * h1 + (D : ZMod 8) * (((s i).2 : ZMod 8) ^ 2 + 1) * h2
  have related : ∀ i j, ((s i).1 * (s i).2 : ZMod 8) = ((s j).1 * (s j).2 : ZMod 8) →
      SameClass D (s i) (s j) := by
    intro i j hij
    obtain ⟨hi1, hi2⟩ := F i
    obtain ⟨hj1, hj2⟩ := F j
    unfold SameClass
    refine ⟨(dvd8 _).2 ?_, (dvd8 _).2 ?_⟩
    · push_cast
      linear_combination -((s i).1 : ZMod 8) * ((s j).1 : ZMod 8) * ((s j).2 : ZMod 8) ^ 2 * hi2 - ((s i).1 : ZMod 8) * ((s j).1 : ZMod 8) * hj2 - ((s i).1 : ZMod 8) * ((s i).2 : ZMod 8) * ((s i).2 : ZMod 8) * ((s j).2 : ZMod 8) * hij
        + ((s i).2 : ZMod 8) ^ 3 * ((s j).2 : ZMod 8) * hi1 + (D : ZMod 8) * ((s i).2 : ZMod 8) * ((s j).2 : ZMod 8) * (((s i).2 : ZMod 8) ^ 2 + 1) * hi2
    · push_cast
      linear_combination -((s i).1 : ZMod 8) * ((s j).2 : ZMod 8) * hi2 + ((s i).2 : ZMod 8) * ((s j).1 : ZMod 8) * hj2 + ((s i).2 : ZMod 8) * ((s j).2 : ZMod 8) * hij
  rcases pigeon k _ _ _ (hr 0) (hr 1) (hr 2) with h | h | h
  · exact ⟨0, 1, by decide, related 0 1 h⟩
  · exact ⟨0, 2, by decide, related 0 2 h⟩
  · exact ⟨1, 2, by decide, related 1 2 h⟩
