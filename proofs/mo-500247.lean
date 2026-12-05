import OMAStatements.S_mo_500247
import Mathlib

open scoped BigOperators

namespace OMA.P_mo_500247

open OMA.S_mo_500247

variable {G R : Type} [Group G] [CommRing R] [Algebra ℂ R] [MulSemiringAction G R]
  {H : Subgroup G} [Fintype (G ⧸ H)] {V : Submodule ℂ R}

private theorem smul_product_mem
    (hV : ∀ h : H, ∀ v ∈ V, (h : G) • v ∈ V)
    {r s : G ⧸ H → G} (hr : ∀ q, QuotientGroup.mk (r q) = q)
    (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (a : G) (v : (G ⧸ H) → V) :
    a • (∏ q, r q • (v q : R)) ∈ translatedProduct H V s := by
  let e : (G ⧸ H) ≃ (G ⧸ H) := MulAction.toPerm a
  have hcoset (q : G ⧸ H) :
      (s (e q) : G ⧸ H) = QuotientGroup.mk (a * r q) := by
    rw [hs]
    change a • q = QuotientGroup.mk (a * r q)
    calc
      a • q = a • QuotientGroup.mk (r q) :=
        congrArg (fun x : G ⧸ H => a • x) (hr q).symm
      _ = QuotientGroup.mk (a * r q) := rfl
  let k (q : G ⧸ H) : H := ⟨(s (e q))⁻¹ * (a * r q), QuotientGroup.eq.mp (hcoset q)⟩
  let w (q : G ⧸ H) : V :=
    ⟨(k (e.symm q) : G) • (v (e.symm q) : R), hV _ _ (v (e.symm q)).property⟩
  unfold translatedProduct
  apply Submodule.subset_span
  refine ⟨w, ?_⟩
  change (∏ q, s q • (w q : R)) = a • (∏ q, r q • (v q : R))
  rw [← e.prod_comp (fun q => s q • (w q : R)), Finset.smul_prod']
  refine Finset.prod_congr rfl fun q _ => ?_
  have hw : (w (e q) : R) = (k q : G) • (v q : R) := by simp [w]
  rw [hw, ← mul_smul, ← mul_smul]
  change (s (e q) * ((s (e q))⁻¹ * (a * r q))) • (v q : R) =
    (a * r q) • (v q : R)
  simp

private theorem translatedProduct_le
    (hV : ∀ h : H, ∀ v ∈ V, (h : G) • v ∈ V)
    {r s : G ⧸ H → G} (hr : ∀ q, QuotientGroup.mk (r q) = q)
    (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    translatedProduct H V r ≤ translatedProduct H V s := by
  change Submodule.span ℂ (Set.range (fun v : (G ⧸ H) → V =>
    ∏ q, r q • (v q : R))) ≤ translatedProduct H V s
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  change (∏ q, r q • (v q : R)) ∈ translatedProduct H V s
  have h := smul_product_mem hV hr hs 1 v
  rw [one_smul] at h
  exact h

private theorem translatedProduct_smul_mem [SMulCommClass G ℂ R]
    (hV : ∀ h : H, ∀ v ∈ V, (h : G) • v ∈ V)
    {r : G ⧸ H → G} (hr : ∀ q, QuotientGroup.mk (r q) = q)
    (a : G) (p : R) (hp : p ∈ translatedProduct H V r) :
    a • p ∈ translatedProduct H V r := by
  unfold translatedProduct at hp
  refine Submodule.span_induction
    (p := fun x _ => a • x ∈ translatedProduct H V r) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨v, rfl⟩
    exact smul_product_mem hV hr hr a v
  · rw [smul_zero]
    exact (translatedProduct H V r).zero_mem
  · intro x y _ _ hx hy
    rw [smul_add]
    exact (translatedProduct H V r).add_mem hx hy
  · intro c x _ hx
    rw [smul_comm a c x]
    exact (translatedProduct H V r).smul_mem c hx

private theorem translatedProduct_line [SMulCommClass G ℂ R]
    (r : G ⧸ H → G) (v : R) :
    translatedProduct H (Submodule.span ℂ {v}) r =
      Submodule.span ℂ {∏ q, r q • v} := by
  unfold translatedProduct
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    choose c hc using fun q => Submodule.mem_span_singleton.mp (x q).property
    refine Submodule.mem_span_singleton.mpr ⟨∏ q, c q, ?_⟩
    rw [← Finset.prod_smul]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← smul_comm (r q) (c q) v, hc q]
  · apply Submodule.span_le.mpr
    intro p hp
    obtain rfl : p = ∏ q, r q • v := Set.mem_singleton_iff.mp hp
    exact Submodule.subset_span ⟨fun _ => ⟨v, Submodule.mem_span_singleton_self v⟩, rfl⟩

theorem product_properties [SMulCommClass G ℂ R]
    (hV : ∀ h : H, ∀ v ∈ V, (h : G) • v ∈ V)
    {r s : G ⧸ H → G} (hr : ∀ q, QuotientGroup.mk (r q) = q)
    (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    translatedProduct H V r = translatedProduct H V s ∧
      (∀ (a : G) (p : R), p ∈ translatedProduct H V r → a • p ∈ translatedProduct H V r) ∧
      (∀ v : R, V = Submodule.span ℂ {v} →
        translatedProduct H V r = Submodule.span ℂ {∏ q, r q • v}) := by
  refine ⟨le_antisymm (translatedProduct_le hV hr hs) (translatedProduct_le hV hs hr),
    translatedProduct_smul_mem hV hr, ?_⟩
  intro v hv
  subst V
  exact translatedProduct_line r v

end OMA.P_mo_500247

theorem OMA.solution : type_of% @OMA.S_mo_500247.main := by
  intro G _ _ H R _ _ _ _
  letI := Fintype.ofFinite (G ⧸ H)
  change ∀ V : Submodule ℂ R, _
  intro V hV r s hr hs
  exact OMA.P_mo_500247.product_properties hV hr hs
