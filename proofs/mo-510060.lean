import OMAStatements.S_mo_510060
import Mathlib

open Set
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_510060.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ K hK hmax x
  let C := (fun g : G => g • x) '' (K : Set G)
  have hc : IsCompact C := hK.image (continuous_id.smul continuous_const)
  have hx : x ∈ C := ⟨1, K.one_mem, one_smul G x⟩
  let L := MulAction.stabilizer G C
  have hmem (g : G) : g ∈ L ↔ ∀ y : X, y ∈ C ↔ g • y ∈ C := by
    change g • C = C ↔ _
    constructor
    · intro h y
      conv_rhs => rw [← h]
      simp
    · intro h
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact (h z).mp hz
      · intro hy
        refine ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩
        apply (h _).mpr
        simpa using hy
  have hsub : K ≤ L := by
    intro g hg
    apply (hmem g).mpr
    intro y
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨g*k,K.mul_mem hg hk,mul_smul ..⟩
    · rintro ⟨k,hk,he⟩
      change k • x = g • y at he
      refine ⟨g⁻¹*k,K.mul_mem (K.inv_mem hg) hk, ?_⟩
      change (g⁻¹*k) • x = y
      rw [mul_smul, he, inv_smul_smul]
  have hclosed : IsClosed (L : Set G) := by
    have he : (L : Set G) = ⋂ y ∈ C, ({g : G | g • y ∈ C} ∩ {g : G | g⁻¹ • y ∈ C}) := by
      ext g
      simp only [mem_iInter, mem_inter_iff, mem_setOf_eq]
      constructor
      · intro h y hy
        exact ⟨((hmem g).mp h y).mp hy, ((hmem _).mp (L.inv_mem h) y).mp hy⟩
      · intro h
        apply (hmem g).mpr
        intro y
        exact ⟨fun hy => (h y hy).1, fun hy => by simpa using (h (g • y) hy).2⟩
    rw [he]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => (hc.isClosed.preimage (continuous_id.smul continuous_const)).inter (hc.isClosed.preimage (continuous_inv.smul continuous_const))
  have hb := (ProperSMul.isProperMap_smul_pair (G := G) (X := X)).isCompact_preimage (hc.prod (isCompact_singleton (x := x)))
  have hl : IsCompact (L : Set G) := (hb.image continuous_fst).of_isClosed_subset hclosed (by
    intro g hg
    exact ⟨(g,x), ⟨((hmem g).mp hg x).mp hx, rfl⟩, rfl⟩)
  refine ⟨C,hc,hx,rfl,fun g => ?_⟩
  rw [← hmax L hsub hl]
  exact Iff.rfl
