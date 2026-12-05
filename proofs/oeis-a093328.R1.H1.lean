import OMAReductions.R_oeis_a093328_R1
import Mathlib

namespace A093328

/-- `-1` is not a square modulo a natural number congruent to `3` mod `4`. -/
private lemma not_dvd_sq_add_one (n : ℤ) (d : ℕ) (hd : d % 4 = 3) (h : (d : ℤ) ∣ n ^ 2 + 1) : False := by
  obtain ⟨c, hc⟩ := h
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hcop : IsCoprime n (d : ℤ) := ⟨-n, c, by linear_combination (-1 : ℤ) * hc⟩
  have h1 : jacobiSym (n ^ 2) d = 1 := jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have h2 : jacobiSym (-1) d = jacobiSym (n ^ 2) d :=
    jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨c, by linear_combination hc⟩)
  have h3 : jacobiSym (-1) d = -1 := by
    rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four hd]
  rw [h2, h1] at h3
  norm_num at h3

/-- `-2` is not a square modulo a natural number congruent to `7` mod `8`. -/
private lemma not_dvd_sq_add_two (n : ℤ) (d : ℕ) (hd : d % 8 = 7) (h : (d : ℤ) ∣ n ^ 2 + 2) : False := by
  obtain ⟨c, hc⟩ := h
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  obtain ⟨e, he⟩ : ∃ e : ℕ, d = 2 * e + 1 := ⟨d / 2, by omega⟩
  have hde : (d : ℤ) = 2 * e + 1 := by exact_mod_cast he
  have hcop : IsCoprime n (d : ℤ) := ⟨e * n, 1 - e * c, by linear_combination (e : ℤ) * hc + hde⟩
  have h1 : jacobiSym (n ^ 2) d = 1 := jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have h2 : jacobiSym (-2) d = jacobiSym (n ^ 2) d :=
    jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr ⟨c, by linear_combination hc⟩)
  have h3 : jacobiSym (-2) d = -1 := by
    rw [jacobiSym.at_neg_two hodd, ZMod.χ₈'_nat_eq_if_mod_eight]
    have h20 : d % 2 ≠ 0 := by omega
    have h81 : ¬ (d % 8 = 1 ∨ d % 8 = 3) := by omega
    rw [if_neg h20, if_neg h81]
  rw [h2, h1] at h3
  norm_num at h3

end A093328

theorem OMA.solution : OMA.R_oeis_a093328_R1.H1 := by
  intro n k h
  have hz : (k : ℤ) ^ 3 = 2 * (n : ℤ) ^ 2 + 3 := by exact_mod_cast h
  have hodd : k % 2 = 1 := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ho
    · have h8 : (m + m) ^ 3 = 2 * (4 * m ^ 3) := by ring
      omega
    · exact Nat.odd_iff.mp ho
  have hr : k % 4 = 1 ∨ k % 8 = 3 ∨ k % 8 = 7 := by omega
  rcases hr with hr | hr | hr
  · obtain ⟨i, rfl⟩ : ∃ i, k = 4 * i + 1 := ⟨k / 4, by omega⟩
    push_cast at hz
    refine A093328.not_dvd_sq_add_one n (16 * i ^ 2 + 12 * i + 3)
      (by omega) ⟨2 * (i : ℤ), ?_⟩
    push_cast
    nlinarith
  · obtain ⟨i, rfl⟩ : ∃ i, k = 8 * i + 3 := ⟨k / 8, by omega⟩
    push_cast at hz
    refine A093328.not_dvd_sq_add_two n (64 * i ^ 2 + 40 * i + 7)
      (by omega) ⟨4 * (i : ℤ) + 2, ?_⟩
    push_cast
    nlinarith
  · obtain ⟨i, rfl⟩ : ∃ i, k = 8 * i + 7 := ⟨k / 8, by omega⟩
    push_cast at hz
    refine A093328.not_dvd_sq_add_one n (4 * i + 3) (by omega)
      ⟨(8 * (i : ℤ) + 7) ^ 2 + (8 * (i : ℤ) + 7) + 1, ?_⟩
    push_cast
    nlinarith
