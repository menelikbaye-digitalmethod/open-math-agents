import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H1.R1.H1.R1.H1
-- Credit: @weed1231
-- Reuses our translated-residue argument from the odd-cyclic companion proof.

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R1.H1 := by
  classical
  intro k m hk hm E hE
  letI : NeZero m := ⟨by omega⟩
  let S : Finset ℕ := E.image (fun z => z.val + 1)
  have hinj : Function.Injective (fun z : ZMod m => z.val + 1) := by
    intro x y hxy
    exact ZMod.val_injective m (Nat.add_right_cancel hxy)
  have hcard : S.card = E.card := Finset.card_image_of_injective _ hinj
  have hsub : S ⊆ Finset.Icc 1 m := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have hv := z.val_lt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by omega)
    rintro ⟨a, d, hd, hterms⟩
    have h0 := Finset.mem_Icc.mp (hsub (hterms 0 (by omega)))
    have h1 := Finset.mem_Icc.mp (hsub (hterms 1 (by omega)))
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have hdm : d < m := by omega
    have hdZ : (d : ZMod m) ≠ 0 := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hdm] at hv
      simp only [ZMod.val_zero] at hv
      omega
    apply hE
    refine ⟨(a : ZMod m) - 1, (d : ZMod m), hdZ, ?_⟩
    intro i hi
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (hterms i hi)
    have heZ : z + 1 = (a : ZMod m) + (i : ZMod m) * (d : ZMod m) := by
      have he' := congrArg (fun x : ℕ => (x : ZMod m)) he
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_zmod_val] using he'
    have hz' : (a : ZMod m) - 1 + (i : ZMod m) * (d : ZMod m) = z := by
      linear_combination -heZ
    rwa [hz']
  rw [← hcard]
  exact OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hsub hfree
