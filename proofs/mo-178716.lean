import OMAStatements.S_mo_178716
import Mathlib
open OMA.S_mo_178716
 theorem OMA.solution : type_of% @OMA.S_mo_178716.main := by
  classical
  intro G W V U _ _ _ _ _ _ _ _ r s t w hw0 hir n m hs ht
  obtain ⟨e,he⟩ := hs
  letI : Nontrivial W := ⟨⟨w,0,hw0⟩⟩
  have sch (A : W →ₗ[ℂ] W) (hA : ∀ g x, A (r g x) = r g (A x)) : ∃ c : ℂ, ∀ x, A x = c • x := by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
    have ht := hir (Module.End.eigenspace A c) (by
      intro g x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [hA,hx,map_smul])
    have htop := ht.resolve_left (Module.End.hasEigenvalue_iff.mp hc)
    exact ⟨c, fun x => Module.End.mem_eigenspace_iff.mp (htop.symm ▸ Submodule.mem_top (x := x))⟩
  let col (i : Fin n) : Hom r s := ⟨e.symm.toLinearMap.comp (LinearMap.single ℂ (fun _ : Fin n => W) i), by
    intro g x; apply e.injective; ext j; rw [he]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.single_apply]; by_cases h : i = j <;> simp [Pi.single_apply,h, eq_comm]⟩
  let b (i : Fin n) : hw r s w := ⟨(col i).val w, ⟨col i,rfl⟩⟩
  have ec (i : Fin n) (x : W) : e ((col i).val x) = Pi.single i x := by simp [col]
  let B : (Fin n → ℂ) →ₗ[ℂ] hw r s w := ∑ i, (LinearMap.proj i).smulRight (b i)
  have coord (a : Fin n → ℂ) (j : Fin n) : e (B a : V) j = a j • w := by
    change ((LinearMap.proj j).comp (e.toLinearMap.comp (hw r s w).subtype)) (B a) = _
    simp [B, LinearMap.sum_apply, map_sum, b, ec, Pi.single_apply, Finset.sum_ite_eq', apply_ite]
  have bij : Function.Bijective B := by
    constructor
    · intro a a' h; funext j; have hh := congrArg (fun z : hw r s w => e z.val j) h; simpa only [coord, smul_left_inj hw0] using hh
    · intro z; obtain ⟨f,hf⟩ := z.property
      have h (i : Fin n) := sch ((LinearMap.proj i).comp (e.toLinearMap.comp f.val)) (by intro g x; change e (f.val (r g x)) i = _; rw [f.property,he]; rfl)
      choose a ha using h
      refine ⟨a, Subtype.ext (e.injective (funext fun j => ?_))⟩
      rw [coord, ← hf]; exact (ha j w).symm
  constructor
  · simpa using (LinearEquiv.ofBijective B bij).finrank_eq.symm
  · intro L
    have hb (i : Fin n) := (L (b i)).property
    choose F hF using hb
    let T : Hom s t := ⟨∑ i, (F i).val.comp ((LinearMap.proj i).comp e.toLinearMap), by intro g x; simp [LinearMap.sum_apply,he,(F _).property]⟩
    have Tb (i : Fin n) : T.val (b i) = (L (b i) : U) := by simp [T,b,LinearMap.sum_apply,ec,Pi.single_apply,apply_ite,hF]
    have extB (x : hw r s w) : T.val x = L x := by
      obtain ⟨a,rfl⟩ := bij.2 x
      change (T.val.comp (hw r s w).subtype) (B a) = (((hw r t w).subtype).comp L) (B a)
      simp [B,LinearMap.sum_apply,map_sum,Tb]
    refine ⟨T,extB,?_⟩
    intro D hD
    have eqcol (i : Fin n) (x : W) : D.val ((col i).val x) = T.val ((col i).val x) := by
      let P := LinearMap.ker ((D.val - T.val).comp (col i).val)
      have hp (z : W) : z ∈ P ↔ D.val ((col i).val z) = T.val ((col i).val z) := sub_eq_zero
      have hh := hir P (by intro g z hz; rw [hp,(col i).property,D.property,T.property,(hp z).mp hz])
      have hwP := (hp w).mpr ((hD (b i)).trans (Tb i).symm)
      rcases hh with h|h
      · exact False.elim (hw0 (by simpa [h] using hwP))
      · exact (hp x).mp (by simp [h])
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have hv : v = ∑ i, (col i).val (e v i) := by
      apply e.injective
      ext j
      simp [map_sum,Finset.sum_apply,ec,Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp [map_sum,eqcol]
