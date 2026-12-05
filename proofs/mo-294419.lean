import OMAStatements.S_mo_294419
import Mathlib

-- Problem: mo-294419, an injective ring endomorphism for which the starred condition holds but the ring is not right central reflexive with respect to it
-- Upstream: formal-conjectures statements/mo-294419.lean:0 (declaration OMA.S_mo_294419.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: an explicit example. Let V be the rational vector space of all
-- sequences of rationals and E its ring of linear endomorphisms. E is a prime ring (x E c = 0
-- with c nonzero forces x = 0: choose v with c v nonzero, a linear functional f with
-- f (c v) nonzero, and for every u the map g = f times u; then x g c v = f (c v) x u).
-- V is linearly isomorphic to V x V (split the index set), so there is an injective unital
-- ring homomorphism delta from E x E to E (block diagonal maps, transported to V).
-- Take R = E x E and alpha (r) = (delta r, delta r). Then alpha is injective.
-- The starred condition holds: if a R alpha (b) = 0 and b is nonzero then delta b is nonzero and
-- primeness gives a = 0, so b R a = 0 lies in the centre.
-- R is not right central reflexive for alpha: a = (1, 0), b = (0, 1) satisfy a R b = 0, but
-- b alpha (a) = (0, p) with p = delta (1, 0), and p is not central in E (a central p would give
-- p E (1 - p) = 0, hence p = 0 or p = 1, which contradicts injectivity of delta).
-- The MathOverflow question 294419 had no answer when read through the Stack Exchange API on
-- 2026-11-29. No search of the literature beyond that thread was made, so no claim of priority
-- is made for this example.

namespace OMA.Mo294419

abbrev V : Type := ℕ → ℚ

abbrev E : Type := Module.End ℚ V

noncomputable def iso : (V × V) ≃ₗ[ℚ] V :=
  (LinearEquiv.sumArrowLequivProdArrow ℕ ℕ ℚ ℚ).symm.trans
    (LinearEquiv.funCongrLeft ℚ ℚ Equiv.natSumNatEquivNat.symm)

noncomputable def delta : E × E →+* E :=
  (iso.conjRingEquiv : Module.End ℚ (V × V) ≃+* Module.End ℚ V).toRingHom.comp
    (LinearMap.prodMapRingHom ℚ V V)

theorem delta_inj : Function.Injective delta := by
  intro x y h
  have h2 : LinearMap.prodMapRingHom ℚ V V x = LinearMap.prodMapRingHom ℚ V V y :=
    (iso.conjRingEquiv : Module.End ℚ (V × V) ≃+* Module.End ℚ V).injective h
  refine Prod.ext (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => ?_)
  · have h3 := congrArg (fun T : Module.End ℚ (V × V) => (T (v, 0)).1) h2
    exact h3
  · have h3 := congrArg (fun T : Module.End ℚ (V × V) => (T (0, v)).2) h2
    exact h3

theorem prime_like (x c : E) (hc : c ≠ 0) (h : ∀ g : E, x * g * c = 0) : x = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, c v ≠ 0 := by
    by_contra hcon
    exact hc (LinearMap.ext fun v => by
      by_contra hv
      exact hcon ⟨v, hv⟩)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℚ V, f (c v) ≠ 0 := by
    by_contra hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℚ (c v)).1 fun f => by
      by_contra hf
      exact hcon ⟨f, hf⟩)
  refine LinearMap.ext fun u => ?_
  have h1 := congrArg (fun T : E => T v) (h (f.smulRight u))
  simp only [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul, LinearMap.zero_apply,
    smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 hf
  · simpa using h1

noncomputable def alpha : (E × E) →+* (E × E) := RingHom.prod delta delta

theorem alpha_inj : Function.Injective alpha := by
  intro x y h
  exact delta_inj (congrArg Prod.fst h)

end OMA.Mo294419

theorem OMA.solution : type_of% @OMA.S_mo_294419.main := by
  refine ⟨OMA.Mo294419.E × OMA.Mo294419.E, inferInstance, OMA.Mo294419.alpha,
    OMA.Mo294419.alpha_inj, ?_, ?_⟩
  · intro a b h r
    by_cases hb : b = 0
    · subst hb
      simp
    · have hc : OMA.Mo294419.delta b ≠ 0 := fun h0 =>
        hb (OMA.Mo294419.delta_inj (h0.trans (map_zero OMA.Mo294419.delta).symm))
      have ha1 : a.1 = 0 := OMA.Mo294419.prime_like a.1 (OMA.Mo294419.delta b) hc (fun g => by
        have h1 := congrArg Prod.fst (h (g, 0))
        simpa [OMA.Mo294419.alpha] using h1)
      have ha2 : a.2 = 0 := OMA.Mo294419.prime_like a.2 (OMA.Mo294419.delta b) hc (fun g => by
        have h1 := congrArg Prod.snd (h (0, g))
        simpa [OMA.Mo294419.alpha] using h1)
      have ha : a = 0 := Prod.ext ha1 ha2
      subst ha
      simp
  · intro h
    have h1 := h ((1 : OMA.Mo294419.E), (0 : OMA.Mo294419.E))
      ((0 : OMA.Mo294419.E), (1 : OMA.Mo294419.E)) (by intro r; ext <;> simp) 1
    rw [Subring.mem_center_iff] at h1
    have hcomm : ∀ q : OMA.Mo294419.E,
        q * OMA.Mo294419.delta (1, 0) = OMA.Mo294419.delta (1, 0) * q := fun q => by
      have h2 := congrArg Prod.snd (h1 (0, q))
      simpa [OMA.Mo294419.alpha] using h2
    have hpp : OMA.Mo294419.delta (1, 0) * OMA.Mo294419.delta (1, 0) =
        OMA.Mo294419.delta (1, 0) := by
      rw [← map_mul]
      simp
    have hq : OMA.Mo294419.delta (0, 1) = 1 - OMA.Mo294419.delta (1, 0) := by
      rw [eq_sub_iff_add_eq, ← map_add, ← map_one OMA.Mo294419.delta]
      congr 1
      ext <;> simp
    have hq0 : (1 : OMA.Mo294419.E) - OMA.Mo294419.delta (1, 0) ≠ 0 := by
      rw [← hq]
      intro h0
      have h3 := OMA.Mo294419.delta_inj (h0.trans (map_zero OMA.Mo294419.delta).symm)
      have h4 := congrArg (fun z : OMA.Mo294419.E × OMA.Mo294419.E => z.2 (fun _ => 1) 0) h3
      simp at h4
    have hz : ∀ g : OMA.Mo294419.E,
        OMA.Mo294419.delta (1, 0) * g * (1 - OMA.Mo294419.delta (1, 0)) = 0 := fun g => by
      rw [← hcomm g, mul_assoc, mul_sub, mul_one, hpp, sub_self, mul_zero]
    have hp0 := OMA.Mo294419.prime_like _ _ hq0 hz
    have h3 := OMA.Mo294419.delta_inj (hp0.trans (map_zero OMA.Mo294419.delta).symm)
    have h4 := congrArg (fun z : OMA.Mo294419.E × OMA.Mo294419.E => z.1 (fun _ => 1) 0) h3
    simp at h4
