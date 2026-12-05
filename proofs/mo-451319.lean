import OMAStatements.S_mo_451319
import Mathlib

/-!
Proof for mo-451319: excision of closed sets inside the interior implies excision.

Given `closure Z ⊆ interior A`:
1. `closure Z` is closed and inside `interior A`, so the inclusion of
   `(X \ closure Z, A \ closure Z)` in `(X, A)` induces a bijection (`h1`).
2. In the subspace `Y = X \ Z` with `B = A \ Z`, the set `Z'' = closure Z \ Z` is closed, and it
   lies in the trace of `interior A` on `Y`, which is open in `Y` and inside `B`, hence inside
   the interior of `B` in `Y`. So the inclusion of `(Y \ Z'', B \ Z'')` in `(Y, B)` induces a
   bijection (`h2`).
3. `X \ closure Z` and `Y \ Z''` are the same space up to the mutually inverse maps `e`, `e'`
   (a subtype of a subtype against a subtype), so `e` induces a bijection (`hbe`), by the
   identity and composition laws.
4. The inclusion of `X \ closure Z` in `X` is the composite of `e`, the inclusion of `Y \ Z''`
   in `Y` and the inclusion of `Y` in `X` (`hcomp`). The first two and the composite induce
   bijections, hence so does the third.
-/

namespace Aux451319
open OMA.S_mo_451319

universe u v

theorem key (h : (X : Type u) → [TopologicalSpace X] → Set X → Type v) (F : PairFunctor h)
    (hc : ∀ (X : Type u) [TopologicalSpace X] (A Z : Set X),
      IsClosed Z → Z ⊆ interior A → Excises F A Z)
    (X : Type u) [TopologicalSpace X] (A Z : Set X)
    (hZ : closure Z ⊆ interior A) : Excises F A Z := by
  -- step 1: excise the closed set `closure Z` from `(X, A)`
  have h1 := hc X A (closure Z) isClosed_closure hZ
  -- step 2: excise the closed set `closure Z \ Z` from `(X \ Z, A \ Z)`
  have h2 := hc (↥Zᶜ) (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' closure Z)
    (isClosed_closure.preimage continuous_subtype_val)
    (fun y hy => (interior_maximal (Set.preimage_mono interior_subset)
      (isOpen_interior.preimage continuous_subtype_val)) (hZ hy))
  unfold Excises at h1 h2 ⊢
  -- step 3: the two mutually inverse maps between `X \ closure Z` and `(X \ Z) \ (closure Z \ Z)`
  let e : ↥(closure Z)ᶜ → ↥((Subtype.val : ↥Zᶜ → X) ⁻¹' closure Z)ᶜ :=
    fun x => ⟨⟨x.1, fun hx => x.2 (subset_closure hx)⟩, x.2⟩
  let e' : ↥((Subtype.val : ↥Zᶜ → X) ⁻¹' closure Z)ᶜ → ↥(closure Z)ᶜ :=
    fun y => ⟨y.1.1, y.2⟩
  have he : Continuous e := by fun_prop
  have he' : Continuous e' := by fun_prop
  have me : Set.MapsTo e (Subtype.val ⁻¹' A)
      (Subtype.val ⁻¹' ((Subtype.val : ↥Zᶜ → X) ⁻¹' A)) := fun _ hx => hx
  have me' : Set.MapsTo e' (Subtype.val ⁻¹' ((Subtype.val : ↥Zᶜ → X) ⁻¹' A))
      (Subtype.val ⁻¹' A) := fun _ hx => hx
  have hee' : ∀ b, F.map e he me (F.map e' he' me' b) = b := fun b =>
    (F.map_comp e' e he' he me' me b).symm.trans (F.map_id _ b)
  have he'e : ∀ a, F.map e' he' me' (F.map e he me a) = a := fun a =>
    (F.map_comp e e' he he' me me' a).symm.trans (F.map_id _ a)
  have hbe : Function.Bijective (F.map e he me) :=
    ⟨Function.LeftInverse.injective he'e, Function.RightInverse.surjective hee'⟩
  -- step 4: the inclusion of `X \ closure Z` in `X` factors through `e` and the two inclusions
  have hcomp : ∀ a, F.map (A := Subtype.val ⁻¹' A) (B := A) (Subtype.val : ↥Zᶜ → X)
      continuous_subtype_val (fun _ hx => hx)
      (F.map (Subtype.val : ↥((Subtype.val : ↥Zᶜ → X) ⁻¹' closure Z)ᶜ → ↥Zᶜ)
        continuous_subtype_val (fun _ hx => hx) (F.map e he me a))
      = F.map (A := Subtype.val ⁻¹' A) (B := A) (Subtype.val : ↥(closure Z)ᶜ → X)
        continuous_subtype_val (fun _ hx => hx) a := fun a =>
    ((F.map_comp _ _ _ _ _ _ _).symm.trans (F.map_comp _ _ _ _ _ _ _).symm)
  have h3 := h2.comp hbe
  refine (Function.Bijective.of_comp_iff _ h3).1 ?_
  convert h1 using 1
  funext a
  exact hcomp a

end Aux451319

theorem OMA.solution : type_of% @OMA.S_mo_451319.main := by
  intro h F hc X _ A Z hZ
  exact Aux451319.key h F hc X A Z hZ
