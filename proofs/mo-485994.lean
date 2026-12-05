import OMAStatements.S_mo_485994
import Mathlib
open OMA.S_mo_485994
 theorem OMA.solution : type_of% @OMA.S_mo_485994.main := by
  intro A B _ _ _ _ H J p q hq f g hg hgr k V W
  have lowerMap : lower H k ≤ (lower J k).comap f := by
    apply Algebra.adjoin_le
    rintro x ⟨i, hi, hx⟩
    change f x ∈ lower J k
    apply Algebra.subset_adjoin
    exact ⟨i, hi, hg i ⟨x,hx⟩ ▸ (g i ⟨x,hx⟩).property⟩
  let t := W.proj.comp ((g k).comp V.gen.subtype)
  have comm (x : H k) : t (V.proj x) = W.proj (g k x) := by
    have h : V.proj ((V.proj x : H k) - x) = 0 := by rw [map_sub, V.fixGen, sub_self]
    have hl := lowerMap ((V.kerLower _).mp h)
    have hzero : W.proj (g k ((V.proj x : H k) - x)) = 0 := by
      apply (W.kerLower _).mpr
      rw [hg]
      exact hl
    simpa [map_sub, sub_eq_zero, t] using hzero
  refine ⟨t, comm, ?_⟩
  intro surj
  have gs (i : ℕ) : Function.Surjective (g i) := by
    intro y
    obtain ⟨x,hx⟩ := surj (y : B)
    exact ⟨p i x, (hgr i x).trans (hx ▸ hq i y)⟩
  constructor
  · unfold stage
    rw [AlgHom.map_adjoin]
    apply le_antisymm <;> apply Algebra.adjoin_le
    · rintro _ ⟨x, ⟨i, hi, hx⟩, rfl⟩
      apply Algebra.subset_adjoin
      exact ⟨i, hi, hg i ⟨x,hx⟩ ▸ (g i ⟨x,hx⟩).property⟩
    · rintro y ⟨i,hi,hy⟩
      obtain ⟨x,hx⟩ := gs i ⟨y,hy⟩
      apply Algebra.subset_adjoin
      exact ⟨x, ⟨i,hi,x.property⟩, (hg i x).symm.trans (congrArg Subtype.val hx)⟩
  · intro y
    obtain ⟨x,hx⟩ := gs k y
    exact ⟨V.proj x, (comm x).trans (hx ▸ W.fixGen y)⟩
