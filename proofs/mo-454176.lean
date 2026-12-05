import OMAStatements.S_mo_454176
import Mathlib
open scoped TensorProduct
open IsLocalRing
private lemma emb (A : Type*) [CommRing A] [IsLocalRing A] [IsArtinianRing A] : ∃ f : ResidueField A →ₗ[A] A, Function.Injective f := by
  classical
  have hn := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [jacobson_eq_maximalIdeal _ bot_ne_top] at hn
  obtain ⟨n,hn⟩ := hn
  have he : ∃ n : ℕ, maximalIdeal A ^ n = ⊥ := ⟨n,hn⟩
  let k := Nat.find he
  have hk : maximalIdeal A ^ k = ⊥ := Nat.find_spec he
  cases h : k with
  | zero => simp [h] at hk
  | succ j =>
    have hj : maximalIdeal A ^ j ≠ ⊥ := Nat.find_min he (show j < k by omega)
    obtain ⟨a,ha,han⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
    let g := LinearMap.mulLeft A a
    have hh : maximalIdeal A ≤ LinearMap.ker g := by
      intro b hb
      change a*b = 0
      have := Ideal.mul_mem_mul ha hb
      rw [← pow_succ, ← h, hk] at this
      exact this
    let f : ResidueField A →ₗ[A] A := (maximalIdeal A).liftQ g hh
    refine ⟨f, (LinearMap.ker_eq_bot.mp ?_)⟩
    refine le_antisymm ?_ bot_le
    intro b hb
    by_contra h0
    have hb0 : b ≠ 0 := h0
    have hf : f b = 0 := hb
    let v : ResidueField A := (b : ResidueField A)⁻¹
    obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective v
    have heq : c • b = 1 := by change Ideal.Quotient.mk _ c * b = 1; rw [hc]; exact inv_mul_cancel₀ hb0
    have hh1 := congrArg f heq
    rw [map_smul,hf,smul_zero] at hh1
    change 0 = a * 1 at hh1
    exact han (by simpa using hh1.symm)

theorem OMA.solution : type_of% @OMA.S_mo_454176.main := by
  intro A _ _ _ M N _ _ _ _ _ d hs
  obtain ⟨s,hs,hd⟩ := hs
  obtain ⟨f,hf⟩ := emb A
  let e := TensorProduct.lid A M
  refine ⟨e (f.rTensor M s), ?_, ?_⟩
  · exact fun h => hs ((Module.Flat.rTensor_preserves_injective_linearMap f hf) (e.injective (by simpa using h)))
  · have comm : d.comp (e.toLinearMap.comp (f.rTensor M)) = (TensorProduct.lid A N).toLinearMap.comp ((f.rTensor N).comp (d.lTensor _)) := by ext; simp [e]
    have hh := LinearMap.congr_fun comm s
    change d (e (f.rTensor M s)) = (TensorProduct.lid A N) (f.rTensor N (d.lTensor _ s)) at hh
    rw [hd,map_zero,map_zero] at hh
    exact hh
