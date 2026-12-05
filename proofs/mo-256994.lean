import OMAStatements.S_mo_256994
import Mathlib
open OMA.S_mo_256994

theorem OMA.solution : type_of% @OMA.S_mo_256994.main := by
  intro e he ⟨φ,k,hc,h0,hadd,hd,h1⟩
  let j := k+1
  let z : P := (0, 2*Real.pi/e)
  have hz : φ 1 z = deck j z := by
    rw [h1]; ext <;> simp [standard, deck, z, j] <;> field_simp [he.ne'] <;> ring
  have horb (t : ℝ) : deck k (standard e (φ t z)) = deck j (φ t z) := by
    rw [← h1, ← hadd, add_comm, hadd, hz, hd]
  have hsin (t : ℝ) : Real.sin (φ t z).1 = 0 := by
    have h := congrArg Prod.snd (horb t)
    simp [deck, standard] at h
    aesop
  let f := fun t : ℝ => (φ t z).1
  have cf : Continuous f := continuous_fst.comp (hc z)
  have f0 : f 0 = 0 := by simp [f,h0,z]
  have f1 : f 1 = (j:ℝ)*(2*Real.pi) := by simp [f,hz,deck,z]
  by_cases hj : j = 0
  · let w : P := (0,0)
    have hw : φ 1 w = deck k w := by simp [h1,w,standard,deck]
    have ho (t : ℝ) : deck k (standard e (φ t w)) = deck k (φ t w) := by
      rw [← h1, ← hadd, add_comm, hadd, hw, hd]
    have hs (t : ℝ) : Real.sin (φ t w).1 = 0 := by
      have h := congrArg Prod.snd (ho t); simp [deck,standard] at h; aesop
    have hk : k = -1 := by dsimp [j] at hj; omega
    have H' := intermediate_value_Icc' (a := (0:ℝ)) (b := 1) (by norm_num) (continuous_fst.comp (hc w)).continuousOn
    obtain ⟨t,ht,ht'⟩ := H' (show -Real.pi/2 ∈ Set.Icc ((φ 1 w).1) ((φ 0 w).1) by simp [hw,h0,w,deck,hk]; constructor <;> linarith [Real.pi_pos])
    change (φ t w).1 = _ at ht'
    specialize hs t; rw [ht'] at hs; simp [neg_div] at hs
  · have pos := Real.pi_pos
    rcases lt_or_gt_of_ne hj with hn|hp
    · have hle : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' (a := (0:ℝ)) (b := 1) (by norm_num) cf.continuousOn (show -Real.pi/2 ∈ Set.Icc (f 1) (f 0) by rw [f0,f1]; constructor <;> nlinarith)
      specialize hsin t; change Real.sin (f t) = 0 at hsin; rw [ht'] at hsin; simp [neg_div] at hsin
    · have hle : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1) (by norm_num) cf.continuousOn (show Real.pi/2 ∈ Set.Icc (f 0) (f 1) by rw [f0,f1]; constructor <;> nlinarith)
      specialize hsin t; change Real.sin (f t) = 0 at hsin; rw [ht'] at hsin; simp at hsin
