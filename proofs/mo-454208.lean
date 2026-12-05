import OMAStatements.S_mo_454208
import Mathlib
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_454208

theorem OMA.solution : type_of% @OMA.S_mo_454208.main := by
  intro S G X q p _ a ha hf geo T x y hxy
  let b := pairMap q p a ha
  change Flat b at hf
  have hb1 : b ≫ pullback.fst p p = a := pullback.lift_fst _ _ _
  have hb2 : b ≫ pullback.snd p p = pullback.snd q p := pullback.lift_snd _ _ _
  have hs : Surjective b := by
    constructor
    intro z
    let R := (pullback p p).residueField z
    let K := AlgebraicClosure R
    let e : Spec (CommRingCat.of K) ⟶ Spec R := Scheme.Spec.map (CommRingCat.ofHom (algebraMap R K)).op
    let v := e ≫ (pullback p p).fromSpecResidueField z
    obtain ⟨g,h,hg⟩ := geo K (v ≫ pullback.fst p p) (v ≫ pullback.snd p p) (by simp [Category.assoc, pullback.condition])
    let w := pullback.lift g (v ≫ pullback.snd p p) h
    have hw : w ≫ b = v := by
      apply pullback.hom_ext
      · rw [Category.assoc, hb1]; exact hg
      · rw [Category.assoc, hb2]; exact pullback.lift_snd _ _ _
    let t : (Spec (CommRingCat.of K)).carrier := Classical.arbitrary _
    refine ⟨w t, ?_⟩
    change (w ≫ b) t = z
    rw [hw]
    exact Scheme.fromSpecResidueField_apply z (e t)
  let d := pullback.lift x y hxy
  let f := pullback.snd b d
  let k := pullback.fst b d
  have hd1 : d ≫ pullback.fst p p = x := pullback.lift_fst _ _ _
  have hd2 : d ≫ pullback.snd p p = y := pullback.lift_snd _ _ _
  have hk : k ≫ b = f ≫ d := pullback.condition
  have hx : k ≫ a = f ≫ x := by
    rw [←hb1, ←hd1, ←Category.assoc, hk, Category.assoc]
  have hy : k ≫ pullback.snd q p = f ≫ y := by
    rw [←hb2, ←hd2, ←Category.assoc, hk, Category.assoc]
  have h : (k ≫ pullback.fst q p) ≫ q = (f ≫ y) ≫ p := by
    rw [←hy, Category.assoc, Category.assoc, pullback.condition]
  refine ⟨_, f, inferInstanceAs (Flat (pullback.snd b d)), inferInstanceAs (Surjective (pullback.snd b d)), k ≫ pullback.fst q p, h, ?_⟩
  have he : pullback.lift (k ≫ pullback.fst q p) (f ≫ y) h = k := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · rw [pullback.lift_snd]; exact hy.symm
  rw [he, hx]
