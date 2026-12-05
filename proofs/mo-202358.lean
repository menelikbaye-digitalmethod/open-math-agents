import OMAStatements.S_mo_202358
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_202358

theorem OMA.solution : type_of% @OMA.S_mo_202358.main := by
  intro k _
  refine ⟨?_, ?_⟩
  · apply (IsFinite.SpecMap_iff _).2
    change (algebraMap k (k × k)).Finite
    exact RingHom.finite_algebraMap.mpr inferInstance
  let a := Spec.map (CommRingCat.ofHom (RingHom.fst k k))
  let b := Spec.map (CommRingCat.ofHom (RingHom.snd k k))
  have hab : a ≠ b := by
    intro h
    have e := Spec.map_injective h
    have he := congrArg (fun f : CommRingCat.of (k × k) ⟶ CommRingCat.of k => f (0,1)) e
    exact zero_ne_one he
  have ha : a ≫ (two k).hom = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl
  have hb : b ≫ (two k).hom = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl
  let p (n i : ℕ) := if i = n then a else b
  let F (n : ℕ) : test k ⟶ two k := Over.homMk (Limits.Sigma.desc (p n)) (by
    apply Sigma.hom_ext
    intro i
    rw [Limits.Sigma.ι_desc_assoc]
    change p n i ≫ _ = _ ≫ Limits.Sigma.desc _
    rw [Limits.Sigma.ι_desc]
    change (if i = n then a else b) ≫ (two k).hom = 𝟙 (base k)
    by_cases h : i = n
    · rw [if_pos h]; exact ha
    · rw [if_neg h]; exact hb)
  apply Infinite.of_injective F
  intro n m e
  by_contra h
  have eq := congrArg (fun f : test k ⟶ two k => Limits.Sigma.ι (fun _ : ℕ => base k) n ≫ f.left) e
  change _ ≫ Limits.Sigma.desc (p n) = _ ≫ Limits.Sigma.desc (p m) at eq
  simp [p, h, hab] at eq
