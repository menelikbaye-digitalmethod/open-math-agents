import OMAStatements.S_mo_488413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488413.main := by
  intro F
  let L : F.W →ₗ[ℂ] F.A :=
    ((F.D₂.comp F.s).comp F.W.subtype).codRestrict F.A
      (fun x => Submodule.mem_sup_left ⟨x, x.property, rfl⟩)
  have hs (x : F.C₂) : F.p₂ (F.s x) = x := LinearMap.congr_fun F.lift₂ x
  have hL (x : F.W) : (L x : F.T₃) = F.D₂ (F.s x) := rfl
  have hE : F.E ≤ (F.R.comap F.A.subtype).comap L := by
    intro x hx
    change (x : F.C₂) ∈ F.b₁.range at hx
    obtain ⟨v, hv⟩ := hx
    obtain ⟨u, rfl⟩ := F.lift₁ v
    change (L x : F.T₃) ∈ F.R
    refine ⟨F.s x - F.D₁ u, ?_, ?_⟩
    · change F.p₂ (F.s x - F.D₁ u) = 0
      rw [map_sub, hs, show F.p₂ (F.D₁ u) = F.b₁ (F.p₁ u) from
        LinearMap.congr_fun F.comm₁ u, hv, sub_self]
    · rw [map_sub, show F.D₂ (F.D₁ u) = 0 from LinearMap.congr_fun F.sqD u,
        sub_zero, hL]
  let δ := F.E.mapQ (F.R.comap F.A.subtype) L hE
  have hδ (x : F.W) : δ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (L x) := rfl
  have hz (x : F.W) : δ (Submodule.Quotient.mk x) = 0 ↔ F.D₂ (F.s x) ∈ F.R := by
    rw [hδ, Submodule.Quotient.mk_eq_zero]
    rfl
  have hf (z : F.Z) : F.f (Submodule.Quotient.mk z) = Submodule.Quotient.mk (F.proj z) := rfl
  have hp (z : F.Z) : (F.proj z : F.C₂) = F.p₂ z := rfl
  have hex : Function.Exact F.f δ := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective F.E q
    rw [hz]
    constructor
    · rintro ⟨y, hy, hdy⟩
      let z : F.Z := ⟨F.s x - y, by change F.D₂ (F.s x - y) = 0; rw [map_sub, hdy, sub_self]⟩
      refine ⟨Submodule.Quotient.mk z, ?_⟩
      rw [hf]
      congr 1
      apply Subtype.ext
      change F.p₂ (F.s x - y) = x
      rw [map_sub, hs, show F.p₂ y = 0 from hy, sub_zero]
    · rintro ⟨q, hq⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective F.B q
      have hzero : δ (Submodule.Quotient.mk (F.proj z)) = 0 := by
        apply (hz _).2
        refine ⟨F.s (F.p₂ z) - z, ?_, ?_⟩
        · change F.p₂ (F.s (F.p₂ z) - z) = 0
          rw [map_sub, hs, sub_self]
        · rw [map_sub, show F.D₂ z = 0 from z.property, sub_zero, hp]
      exact (hz x).1 (by rw [← hq, hf, hzero])
  have hsur : Function.Surjective δ := by
    intro q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (F.R.comap F.A.subtype) q
    obtain ⟨v, ⟨x, hx, rfl⟩, w, hw, he⟩ := Submodule.mem_sup.mp a.property
    refine ⟨Submodule.Quotient.mk (⟨x, hx⟩ : F.W), ?_⟩
    rw [hδ, Submodule.Quotient.eq]
    change F.D₂ (F.s x) - (a : F.T₃) ∈ F.R
    rw [← he]
    simpa using F.R.neg_mem hw
  have hcond : Function.Surjective F.f ↔ ∀ x : F.C₂, F.b₂ x = 0 →
      ∃ y : F.T₂, F.p₂ y = 0 ∧ F.D₂ y = F.D₂ (F.s x) := by
    constructor
    · intro h x hx
      exact (hz ⟨x, hx⟩).1 ((hex _).2 (h _))
    · intro h q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective F.E q
      exact (hex _).1 ((hz x).2 (h x x.property))
  refine ⟨δ, fun x => hδ x, hex, hsur, ?_, hcond⟩
  rw [hcond]
  constructor
  · intro h
    apply le_antisymm _ le_sup_right
    apply sup_le _ le_rfl
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  · intro h x hx
    have hm : F.D₂ (F.s x) ∈ F.A := Submodule.mem_sup_left ⟨x, hx, rfl⟩
    rwa [h] at hm
