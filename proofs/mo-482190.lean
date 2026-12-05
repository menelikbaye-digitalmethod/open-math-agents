import OMAStatements.S_mo_482190
import Mathlib
open scoped Manifold
open OMA.S_mo_482190

theorem OMA.solution : type_of% @OMA.S_mo_482190.main := by
  intro m n X Y A _ _ _ _ _ _ _ _ _ _ L f he hf himm P
  have hsec (k : ℕ) (s : A → Y → ℂ) (hs : IsSection L k s) :
      IsSection P k (fun i => s i ∘ f) := by
    exact ⟨fun i x hx => (hs.1 i (f x) hx).comp x (hf x),
      fun i j x hi hj => hs.2 i j (f x) hi hj⟩
  have hva (k : ℕ) (h : VeryAmplePower L k) : VeryAmplePower P k := by
    refine ⟨?_, ?_, ?_⟩
    · intro i x hx
      obtain ⟨s, hs, hn⟩ := h.1 i (f x) hx
      exact ⟨fun j => s j ∘ f, hsec k s hs, hn⟩
    · intro i j x y hx hy hxy
      obtain ⟨s, hs, hz, hn⟩ := h.2.1 i j (f x) (f y) hx hy (fun e => hxy (he.injective e))
      exact ⟨fun l => s l ∘ f, hsec k s hs, hz, hn⟩
    · intro i x hx v hv
      have hw : mfderiv 𝓘(ℂ, Model m) 𝓘(ℂ, Model n) f x v ≠ 0 := by
        intro e
        apply hv
        apply himm x
        simpa only [map_zero] using e
      obtain ⟨s, hs, hz, hn⟩ := h.2.2 i (f x) hx _ hw
      refine ⟨fun j => s j ∘ f, hsec k s hs, hz, ?_⟩
      change mfderiv 𝓘(ℂ, Model m) 𝓘(ℂ, ℂ) (s i ∘ f) x v ≠ 0
      rw [mfderiv_comp x (hs.1 i (f x) hx) (hf x)]
      exact hn
  refine ⟨hsec, hva, ?_⟩
  rintro ⟨k, hk, h⟩
  exact ⟨k, hk, hva k h⟩
