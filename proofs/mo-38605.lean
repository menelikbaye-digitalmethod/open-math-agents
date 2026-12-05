import OMAStatements.S_mo_38605
import Mathlib

open OMA.S_mo_38605

theorem OMA.solution : type_of% @OMA.S_mo_38605.main := by
  intro k _ G _ A _ _ ρ J C hJ hC hsup hinf
  let φ : Invariants ρ →ₗ[k] InvariantsQuotient ρ J hJ :=
    (J.mkQ ∘ₗ (Invariants ρ).subtype).codRestrict (InvariantsQuotient ρ J hJ) (fun x g => by
      show Submodule.mapQ J J (ρ g) (fun a ha => hJ g a ha) (J.mkQ (x : A)) = J.mkQ (x : A)
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, x.2 g])
  have hker : JInvariants ρ J = LinearMap.ker φ := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      apply Subtype.ext
      show J.mkQ (x : A) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx
    · intro hx
      have : J.mkQ (x : A) = 0 := congrArg Subtype.val hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
      exact this
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective J y
    have ha : a ∈ J ⊔ C := by rw [hsup]; trivial
    obtain ⟨j, hj, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
    have hca : J.mkQ c = J.mkQ (j + c) := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      simpa using J.neg_mem hj
    have hinvc : ∀ g : G, ρ g c = c := by
      intro g
      have h1 : ρ g c - c ∈ C := C.sub_mem (hC g c hc) hc
      have h2 : ρ g c - c ∈ J := by
        have := hy g
        rw [← hca, Submodule.mkQ_apply, Submodule.mapQ_apply] at this
        exact (Submodule.Quotient.eq J).1 this
      have h3 : ρ g c - c ∈ J ⊓ C := ⟨h2, h1⟩
      rw [hinf] at h3
      exact sub_eq_zero.1 ((Submodule.mem_bot k).1 h3)
    refine ⟨⟨c, hinvc⟩, ?_⟩
    apply Subtype.ext
    exact hca
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective φ hsurj)⟩
