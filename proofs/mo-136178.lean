import OMAStatements.S_mo_136178
import Mathlib
universe u
theorem OMA.solution : type_of% @OMA.S_mo_136178.main := by
  intro R _ I _ H _ _ _ j hj hess
  constructor
  · rintro ⟨E, _, _, hE, hI⟩
    letI : Module.Injective R E := hE
    have hann : ∀ a : R, a ∈ I ↔ ∀ e : E, a • e = 0 := by
      intro a
      constructor
      · intro ha e
        exact (hI a).mp ha (LinearMap.toSpanSingleton R E e)
      · intro ha
        apply (hI a).mpr
        intro f
        have hf : f a = a • f 1 := by simpa using f.map_smul a (1 : R)
        rw [hf]
        exact ha (f 1)
    have sep : ∀ x : H, (∀ g : H →ₗ[R] E, g x = 0) → x = 0 := by
      intro x hx
      by_contra hn
      obtain ⟨b, q, hb, hq⟩ := hess x hn
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective q
      have hrI : r ∈ I := by
        apply (hann r).mpr
        intro e
        let f : (R ⧸ I) →ₗ[R] E := I.liftQ (LinearMap.toSpanSingleton R E e) (by
          intro a ha
          exact (hann a).mp ha e)
        obtain ⟨g, hg⟩ := Module.Injective.out j hj f
        have hz : f q = 0 := by
          rw [← hg q, ← hb, map_smul, hx g, smul_zero]
        rw [← hr] at hz
        exact hz
      have : q = 0 := by
        rw [← hr]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hrI
      exact hq (by simp [this])
    intro a ha x
    apply sep
    intro g
    rw [map_smul]
    exact (hann a).mp ha (g x)
  · intro h
    refine ⟨H, inferInstance, inferInstance, inferInstance, ?_⟩
    intro a
    constructor
    · intro ha f
      have hf : f a = a • f 1 := by simpa using f.map_smul a (1 : R)
      rw [hf]
      exact h a ha (f 1)
    · intro ha
      have hz : j (Submodule.Quotient.mk a) = 0 := by
        exact ha (j.comp I.mkQ)
      have hz' : (Submodule.Quotient.mk a : R ⧸ I) = 0 := hj (by simpa using hz)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hz'
