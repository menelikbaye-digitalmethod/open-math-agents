import OMAStatements.S_mo_370739
import Mathlib

open OMA.S_mo_370739

 theorem OMA.solution : type_of% @OMA.S_mo_370739.main := by
  intro Γ _ _ p _ e hprim
  classical
  rcases hprim with ⟨he0, he, hc, hprimitive⟩
  let b := MonoidAlgebra.of ℚ Γ
  let S := Set.range (fun g : Γ => e * b g)
  let M := projected p e
  let L := LinearMap.mulLeft ℚ e
  have gen (g : Γ) : e * b g ∈ M := Submodule.subset_span ⟨g, rfl⟩
  have hspan : Submodule.span ℚ (M : Set _) = L.range := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      change Submodule.span (LocalInt p) S ≤ L.range.restrictScalars (LocalInt p)
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact ⟨b g, rfl⟩
    · rintro _ ⟨x, rfl⟩
      induction x using MonoidAlgebra.induction_on with
      | of g => exact Submodule.subset_span (gen g)
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  have horder : IsOrder p e M := by
    refine ⟨?_, ?_, Submodule.fg_span (Set.finite_range _), hspan⟩
    · simpa using gen (1 : Γ)
    · intro x hx y hy
      have h : M * M ≤ M := by
        change Submodule.span (LocalInt p) S * Submodule.span (LocalInt p) S ≤ M
        rw [Submodule.span_mul_span, Submodule.span_le]
        rintro z hz
        obtain ⟨_, ⟨g, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ := Set.mem_mul.mp hz
        change (e * b g) * (e * b k) ∈ M
        rw [mul_assoc, ← mul_assoc (b g), ← hc (b g), mul_assoc e (b g), ← mul_assoc, he, ← map_mul]
        exact gen _
      exact h (Submodule.mul_mem_mul hx hy)
  refine ⟨horder, ?_, ?_⟩
  · intro hn hm
    have h1 : (1 : MonoidAlgebra ℚ Γ) ∈ L.range := hspan ▸ Submodule.subset_span hm.1.1
    obtain ⟨x, hx⟩ := h1
    change e * x = 1 at hx
    apply hn
    calc
      e = e * 1 := (mul_one e).symm
      _ = e * (e * x) := by rw [hx]
      _ = e * x := by rw [← mul_assoc, he]
      _ = 1 := hx
  · constructor
    · rintro h ⟨N, ho, hlt⟩
      exact hlt.not_ge (h.2 N ho hlt.le)
    · intro h
      refine ⟨horder, ?_⟩
      intro N ho hle
      by_contra hn
      exact h ⟨N, ho, lt_of_le_not_ge hle hn⟩
