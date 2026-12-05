import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R1
import Mathlib

namespace OMA.Dir
open Finset

theorem cos_nonneg_of_small {p : ℕ} [Fact p.Prime] (n : ℤ) (h : 4 * |n| ≤ (p : ℤ)) :
    0 ≤ Real.cos (2 * Real.pi * ((((n : ZMod p)).val : ℕ) : ℝ) / (p : ℝ)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (((n : ZMod p).val : ℤ)) = n + p * k := by
    have h0 : ((((n : ZMod p).val : ℤ) - n : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨k, hk⟩ := h0
    exact ⟨k, by linarith⟩
  have e : (((n : ZMod p).val : ℕ) : ℝ) = n + p * k := by exact_mod_cast hk
  rw [e]
  have e2 : 2 * Real.pi * ((n : ℝ) + p * k) / p = 2 * Real.pi * n / p + k * (2 * Real.pi) := by
    field_simp
  rw [e2, Real.cos_add_int_mul_two_pi]
  have h' : (4 : ℝ) * |(n : ℝ)| ≤ p := by exact_mod_cast h
  have hn := abs_le.mp (le_refl |(n : ℝ)|)
  have hpi := Real.pi_pos
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · rw [le_div_iff₀ hp]
    nlinarith
  · rw [div_le_iff₀ hp]
    nlinarith

end OMA.Dir

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R1.H3 := by
  classical
  intro p _ Λ M hM hlt
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set Q := 4 * M with hQ
  have hQ1 : 1 ≤ Q := by omega
  have hltN : Q ^ Λ.card < p := by exact_mod_cast hlt
  have hcard : (Fintype.piFinset (fun _ : {γ // γ ∈ Λ} => range Q)).card <
      (univ : Finset (ZMod p)).card := by
    simpa [ZMod.card] using hltN
  obtain ⟨d₁, -, d₂, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun d γ => (d * γ.1).val * Q / p) (by
      intro d _
      simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_range]
      intro γ
      exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hQ1))
  refine ⟨d₁ - d₂, sub_ne_zero.mpr hne, ?_⟩
  intro j hj γ hγ
  set a := (d₁ * γ).val with ha
  set b := (d₂ * γ).val with hb
  have h : a * Q / p = b * Q / p := congr_fun heq ⟨γ, hγ⟩
  have h1 := Nat.mul_div_le (a * Q) p
  have h2 := Nat.lt_mul_div_succ (a * Q) hp
  have h3 := Nat.mul_div_le (b * Q) p
  have h4 := Nat.lt_mul_div_succ (b * Q) hp
  rw [h] at h1 h2
  rw [mul_add, mul_one] at h2 h4
  have hab : |((a : ℤ) - b)| * Q < p := by
    have h1' : ((p * (b * Q / p) : ℕ) : ℤ) ≤ (a : ℤ) * Q := by exact_mod_cast h1
    have h2' : (a : ℤ) * Q < ((p * (b * Q / p) : ℕ) : ℤ) + p := by exact_mod_cast h2
    have h3' : ((p * (b * Q / p) : ℕ) : ℤ) ≤ (b : ℤ) * Q := by exact_mod_cast h3
    have h4' : (b : ℤ) * Q < ((p * (b * Q / p) : ℕ) : ℤ) + p := by exact_mod_cast h4
    rcases abs_cases ((a : ℤ) - b) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  have ecast : (j : ZMod p) * (d₁ - d₂) * γ = (((j : ℤ) * ((a : ℤ) - b) : ℤ) : ZMod p) := by
    push_cast
    rw [ha, hb, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [ecast]
  apply OMA.Dir.cos_nonneg_of_small
  rw [abs_mul]
  have hj' : |(j : ℤ)| ≤ M := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hj
  have hQ' : (Q : ℤ) = 4 * M := by rw [hQ]; push_cast; ring
  have hnn : 0 ≤ |((a : ℤ) - b)| := abs_nonneg _
  have : |(j : ℤ)| * |((a : ℤ) - b)| ≤ M * |((a : ℤ) - b)| := mul_le_mul_of_nonneg_right hj' hnn
  rw [hQ'] at hab
  nlinarith
