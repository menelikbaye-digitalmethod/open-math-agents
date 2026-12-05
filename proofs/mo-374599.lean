import OMAStatements.S_mo_374599
import Mathlib
open OMA.S_mo_374599
private theorem step {R A B D : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] [Module R A] [Module R B] [Module R D] (f : A →ₗ[R] B) (g : B →ₗ[R] D) (hf : Function.Injective f) (hex : Function.Exact f g) {P : Ideal R} (hp : IsAssociatedPrime P B) : IsAssociatedPrime P A ∨ IsAssociatedPrime P D := by
  obtain ⟨hP,x,hx⟩ := isAssociatedPrime_iff.mp hp
  have mem (a : R) : a ∈ P ↔ a • x = 0 := by rw [hx]; simp [Submodule.colon]
  by_cases h : ∀ a : R, a • g x = 0 → a ∈ P
  · right
    apply isAssociatedPrime_iff.mpr
    refine ⟨hP, g x, ?_⟩
    ext a
    simpa [Submodule.colon] using (show a ∈ P ↔ a • g x = 0 from ⟨fun ha => by rw [← g.map_smul, (mem a).mp ha, map_zero], h a⟩)
  · push_neg at h
    obtain ⟨a, ha, hn⟩ := h
    obtain ⟨y, hy⟩ := (hex (a • x)).mp (by simpa using ha)
    left
    apply isAssociatedPrime_iff.mpr
    refine ⟨hP,y,?_⟩
    ext b
    have eqv : b • y = 0 ↔ (b * a) • x = 0 := by
      rw [← hf.eq_iff, map_zero, f.map_smul, hy, mul_smul]
    simpa [Submodule.colon] using (show b ∈ P ↔ b • y = 0 by
      rw [eqv, ← mem]; exact ⟨fun hb => P.mul_mem_right _ hb, fun hab => (hP.mem_or_mem hab).resolve_right hn⟩)
theorem OMA.solution : type_of% @OMA.S_mo_374599.main := by
  intro R _ _ A B D f g hf hg P hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  rcases step _ _ (hf i) (hg i) hi with h | h
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩)
