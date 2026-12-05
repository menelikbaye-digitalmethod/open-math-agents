import OMAStatements.S_mo_393697
import Mathlib

/-!
# Disproof for mo-393697: a maximal Cohen-Macaulay module of infinite projective dimension

Counterexample: `R = ZMod 4` and `M = R ⧸ (2)` (the residue field `ZMod 2`).

1. `R` is a Noetherian local ring (its non-units are `0` and `2`), and it is Artinian, so
   `ringKrullDim R = 0`.
2. Every element `r` of the maximal ideal satisfies `r * r = 0`. If `r` were regular on a module
   `N`, then `r • r • m = 0 = r • r • 0` would give `m = 0` for every `m`, so `N = 0`; but a
   regular sequence requires `N ≠ (r, ...) N`, which fails for `N = 0`. Hence no nonempty
   regular sequence lies in the maximal ideal, and `depth R N = 0` for every module `N`.
3. So `R` is Cohen-Macaulay (`depth R R = 0 = dim R`), and `M` is maximal Cohen-Macaulay: it is
   finitely generated and nonzero, so `Module.supportDim R M` is not `⊥` and is at most
   `ringKrullDim R = 0`, hence equals `0 = depth R M`.
4. The ideal `I = (2)` is isomorphic to `M` as an `R`-module: multiplication by `2` maps `R` onto
   `I` with kernel `I`. The short exact sequence `0 → I → R → M → 0` has free (hence projective)
   middle term, so Mathlib's `hasProjectiveDimensionLT_X₃_iff` gives:
   `pd M < n + 2` iff `pd I < n + 1` iff `pd M < n + 1`.
5. By induction, `pd M < n` for some `n` would give `pd M < 1`, i.e. `M` projective. But a
   projective `M` would give a section `h : M → R` of the quotient map; `a = h 1` satisfies
   `2 a = h (2 • 1) = 0`, so `a ∈ (2)` and the image of `a` in `M` is `0`, not `1`.
   Contradiction, so `M` has infinite projective dimension.
-/

open CategoryTheory OMA.S_mo_393697

namespace OMA.P_mo_393697
abbrev R := ZMod 4

instance : Fact (1 < 4) := ⟨by norm_num⟩

lemma cases4 : ∀ a : R, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide

instance : IsLocalRing R := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rcases cases4 a with rfl | rfl | rfl | rfl
  · right; rw [sub_zero]; exact isUnit_one
  · left; exact isUnit_one
  · right; exact isUnit_iff_exists_inv.mpr ⟨(3 : R), by decide⟩
  · left; exact isUnit_iff_exists_inv.mpr ⟨(3 : R), by decide⟩


lemma unit_or_sq (r : R) : IsUnit r ∨ r * r = 0 := by
  rcases cases4 r with rfl | rfl | rfl | rfl
  · right; decide
  · left; exact isUnit_one
  · right; decide
  · left; exact isUnit_iff_exists_inv.mpr ⟨(3 : R), by decide⟩

lemma mem_max_sq {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) : r * r = 0 := by
  rcases unit_or_sq r with h | h
  · exact absurd h ((IsLocalRing.mem_maximalIdeal r).mp hr)
  · exact h

lemma depth_eq_zero (M : Type) [AddCommGroup M] [Module R M] : depth R M = 0 := by
  unfold depth
  refine le_antisymm ?_ (by simp)
  refine iSup_le fun rs => iSup_le fun hrs => iSup_le fun hm => ?_
  cases rs with
  | nil => simp
  | cons r rs =>
    exfalso
    have hw := hrs.toIsWeaklyRegular
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hw
    have hreg : IsSMulRegular M r := hw.1
    have hr2 : r * r = 0 := mem_max_sq (hm r List.mem_cons_self)
    have hsub : Subsingleton M := by
      constructor
      intro a b
      have key : ∀ m : M, m = 0 := by
        intro m
        apply hreg
        apply hreg
        simp [smul_smul, hr2]
      rw [key a, key b]
    exact hrs.top_ne_smul (Subsingleton.elim _ _)

lemma krullDim_R : ringKrullDim R = 0 :=
  (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp inferInstance

abbrev I : Ideal R := Ideal.span {2}

abbrev Q := R ⧸ I

lemma mem_I (r : R) : r ∈ I ↔ 2 * r = 0 := by
  rw [Ideal.mem_span_singleton']
  revert r
  decide

lemma one_not_mem_I : (1 : R) ∉ I := by
  rw [mem_I]; decide

instance : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (by
  intro h; exact one_not_mem_I (h ▸ Submodule.mem_top))

lemma supportDim_Q : Module.supportDim R Q = 0 := by
  have h1 := Module.supportDim_le_ringKrullDim R Q
  have h2 := Module.supportDim_ne_bot_of_nontrivial R Q
  rw [krullDim_R] at h1
  generalize Module.supportDim R Q = x at h1 h2 ⊢
  induction x using WithBot.recBotCoe with
  | bot => exact absurd rfl h2
  | coe a =>
    have : a ≤ 0 := by exact_mod_cast h1
    have : a = 0 := le_antisymm this (by simp)
    simp [this]

lemma cm_R : IsCohenMacaulayLocalRing R := by
  unfold IsCohenMacaulayLocalRing
  rw [depth_eq_zero, krullDim_R]; exact WithBot.coe_zero

lemma mcm_Q : IsMaximalCohenMacaulay R Q := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [depth_eq_zero, supportDim_Q]; exact WithBot.coe_zero
  · rw [supportDim_Q, krullDim_R]

/-- multiplication by two, `R → I`. -/
noncomputable def mul2 : R →ₗ[R] I :=
  LinearMap.codRestrict I (LinearMap.mulLeft R (2 : R)) (fun r => by
    rw [mem_I]; show 2 * (2 * r) = 0
    rw [← mul_assoc]; rw [show (2 : R) * 2 = 0 by decide, zero_mul])

lemma mul2_surj : Function.Surjective mul2 := by
  rintro ⟨x, hx⟩
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  exact ⟨c, rfl⟩

lemma ker_mul2 : LinearMap.ker mul2 = I := by
  ext r
  rw [LinearMap.mem_ker, mem_I]
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

noncomputable def eIQ : Q ≃ₗ[R] I :=
  (Submodule.quotEquivOfEq _ _ ker_mul2.symm).trans (LinearMap.quotKerEquivOfSurjective _ mul2_surj)

noncomputable def S : ShortComplex (ModuleCat.{0} R) :=
  ModuleCat.shortComplexOfCompEqZero (Submodule.subtype I) (Submodule.mkQ I) (by
    ext x; simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.subtype_apply,
      LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero I).mpr x.2)

lemma S_shortExact : S.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · show Function.Exact (Submodule.subtype I) (Submodule.mkQ I)
    exact LinearMap.exact_subtype_mkQ I
  · exact Subtype.val_injective
  · exact Submodule.mkQ_surjective I

lemma not_projective : ¬ Projective (ModuleCat.of R Q) := by
  intro hP
  have : Module.Projective R Q := (IsProjective.iff_projective Q).mpr hP
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (Submodule.mkQ I) (LinearMap.id)
    (Submodule.mkQ_surjective I)
  set a := h (Submodule.Quotient.mk 1) with ha
  have h2 : (2 : R) • (Submodule.Quotient.mk (1 : R) : Q) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
    exact Ideal.mem_span_singleton_self 2
  have h2a : 2 * a = 0 := by
    have := congrArg h h2
    rw [map_smul, map_zero] at this
    exact this
  have haI : a ∈ I := (mem_I a).mpr h2a
  have hq : Submodule.mkQ I a = Submodule.Quotient.mk 1 := by
    have := LinearMap.congr_fun hh (Submodule.Quotient.mk 1)
    simpa [ha] using this
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I).mpr haI] at hq
  exact one_not_mem_I ((Submodule.Quotient.mk_eq_zero I).mp hq.symm)

lemma pd_step (n : ℕ) :
    HasProjectiveDimensionLT (ModuleCat.of R Q) (n + 2) →
      HasProjectiveDimensionLT (ModuleCat.of R Q) (n + 1) := by
  intro h
  have hproj : Projective S.X₂ := ModuleCat.projective_of_free (Module.Basis.singleton Unit R)
  have h1 : HasProjectiveDimensionLT S.X₁ (n + 1) :=
    (S_shortExact.hasProjectiveDimensionLT_X₃_iff n hproj).mp h
  have e : S.X₁ ≅ ModuleCat.of R Q := (LinearEquiv.toModuleIso eIQ).symm
  exact hasProjectiveDimensionLT_of_iso e (n + 1)

lemma not_finite_pd (n : ℕ) : ¬ HasProjectiveDimensionLT (ModuleCat.of R Q) n := by
  intro h
  have h1 : ∀ k, HasProjectiveDimensionLT (ModuleCat.of R Q) (k + 1) → 
      HasProjectiveDimensionLT (ModuleCat.of R Q) 1 := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => intro hk; exact ih (pd_step k hk)
  have : HasProjectiveDimensionLT (ModuleCat.of R Q) (n + 1) :=
    hasProjectiveDimensionLT_of_ge _ n (n + 1) (Nat.le_succ n)
  exact not_projective (projective_iff_hasProjectiveDimensionLT_one.mpr (h1 n this))

end OMA.P_mo_393697

open OMA.P_mo_393697 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393697.main) := by
  intro H
  obtain ⟨n, hn⟩ := H (ZMod 4) cm_R Q mcm_Q
  exact not_finite_pd n hn
