import OMAStatements.S_mo_238817
import Mathlib

-- Problem: mo-238817, can a semigroup with zero be globally isomorphic to a semigroup without zero
-- Upstream: formal-conjectures statements/mo-238817.lean:0 (declaration OMA.S_mo_238817.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: a direct proof that a semigroup globally isomorphic to a semigroup
-- with zero has a zero itself. Let f be a product-preserving bijection from the non-empty
-- subsets of S onto the non-empty subsets of T and let z be the zero of S.
-- 1. The singleton of z is a zero of the power semigroup of S, so its image Z is a zero of the
--    power semigroup of T: Z B = Z = B Z for every non-empty subset B of T.
-- 2. For t in T let U (t) be the subset of S that f sends to the singleton of t; then
--    U (h) U (g) = U (h g). Let W be the union of the sets U (g) over g in Z.
-- 3. For h in Z the map g to h g sends Z onto Z (by 1 with B the singleton of h), hence
--    U (h) W = W, and so h X = X for X = f (W) and every h in Z.
-- 4. Therefore Z X = X, while Z X = Z by 1. So f (W) = Z, which is the image of the singleton
--    of z, and W is the singleton of z.
-- 5. Each U (g) with g in Z is a non-empty subset of W, so it is the singleton of z, and its
--    image, the singleton of g, equals Z. So Z has exactly one element, and by 1 that element
--    is a zero of T.
-- The MathOverflow question 238817 asks exactly this. When read through the Stack Exchange API
-- on 2026-11-29 it had one answer (B. Steinberg), which describes an idea for recovering the
-- minimal ideal and does not claim a complete proof. No search of the literature on power
-- semigroups beyond that thread was made, so no claim of priority is made.

namespace OMA.Mo238817

theorem key (S T : Type) [Semigroup S] [Semigroup T] (hS : OMA.S_mo_238817.HasZero S)
    (hG : OMA.S_mo_238817.GloballyIso S T) : OMA.S_mo_238817.HasZero T := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨f, hf⟩ := hG
  have hmul : ∀ (A B C : {A : Set S // A.Nonempty}), C.1 = Set.image2 (· * ·) A.1 B.1 →
      (f C).1 = Set.image2 (· * ·) (f A).1 (f B).1 := by
    intro A B C hC
    have hCeq : C = ⟨Set.image2 (· * ·) A.1 B.1, A.2.image2 B.2⟩ := Subtype.ext hC
    rw [hCeq]
    exact hf A B
  obtain ⟨zS, hzS⟩ : ∃ zS : {A : Set S // A.Nonempty}, zS.1 = {z} :=
    ⟨⟨{z}, Set.singleton_nonempty z⟩, rfl⟩
  have hZ1 : ∀ B : {B : Set T // B.Nonempty}, Set.image2 (· * ·) (f zS).1 B.1 = (f zS).1 := by
    intro B
    have h1 := hmul zS (f.symm B) zS (by
      rw [hzS]
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb⟩ := (f.symm B).2
        exact ⟨z, rfl, b, hb, ((hz b).1).trans hx.symm⟩
      · rintro ⟨a, ha, b, _, rfl⟩
        rw [Set.mem_singleton_iff] at ha
        rw [ha]
        exact (hz b).1)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  have hZ2 : ∀ B : {B : Set T // B.Nonempty}, Set.image2 (· * ·) B.1 (f zS).1 = (f zS).1 := by
    intro B
    have h1 := hmul (f.symm B) zS zS (by
      rw [hzS]
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb⟩ := (f.symm B).2
        exact ⟨b, hb, z, rfl, ((hz b).2).trans hx.symm⟩
      · rintro ⟨b, _, a, ha, rfl⟩
        rw [Set.mem_singleton_iff] at ha
        rw [ha]
        exact (hz b).2)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  obtain ⟨sg, hsg⟩ : ∃ sg : T → {B : Set T // B.Nonempty}, ∀ t, (sg t).1 = {t} :=
    ⟨fun t => ⟨{t}, Set.singleton_nonempty t⟩, fun _ => rfl⟩
  have hU : ∀ h g : T, Set.image2 (· * ·) (f.symm (sg h)).1 (f.symm (sg g)).1 =
      (f.symm (sg (h * g))).1 := by
    intro h g
    have h1 := hf (f.symm (sg h)) (f.symm (sg g))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hsg, hsg, Set.image2_singleton] at h1
    have h2 : f ⟨Set.image2 (· * ·) (f.symm (sg h)).1 (f.symm (sg g)).1,
        (f.symm (sg h)).2.image2 (f.symm (sg g)).2⟩ = sg (h * g) :=
      Subtype.ext (h1.trans (hsg (h * g)).symm)
    have h3 := congrArg f.symm h2
    rw [Equiv.symm_apply_apply] at h3
    exact congrArg Subtype.val h3
  have hhZ : ∀ h ∈ (f zS).1, ∀ g ∈ (f zS).1, h * g ∈ (f zS).1 := by
    intro h hh g hg
    rw [← hZ1 (f zS)]
    exact ⟨h, hh, g, hg, rfl⟩
  have hsurj : ∀ h : T, ∀ g' ∈ (f zS).1, ∃ g ∈ (f zS).1, h * g = g' := by
    intro h g' hg'
    rw [← hZ2 (sg h), hsg] at hg'
    obtain ⟨a, ha, g, hg, rfl⟩ := hg'
    rw [Set.mem_singleton_iff] at ha
    exact ⟨g, hg, by rw [ha]⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : Set S, σ = ⋃ g ∈ (f zS).1, (f.symm (sg g)).1 := ⟨_, rfl⟩
  have hσne : σ.Nonempty := by
    obtain ⟨g, hg⟩ := (f zS).2
    obtain ⟨s, hs⟩ := (f.symm (sg g)).2
    rw [hσdef]
    exact ⟨s, Set.mem_iUnion₂.2 ⟨g, hg, hs⟩⟩
  have hσ : ∀ h ∈ (f zS).1, Set.image2 (· * ·) (f.symm (sg h)).1 σ = σ := by
    intro h hh
    ext s
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [hσdef] at hb ⊢
      obtain ⟨g, hg, hbg⟩ := Set.mem_iUnion₂.1 hb
      refine Set.mem_iUnion₂.2 ⟨h * g, hhZ h hh g hg, ?_⟩
      rw [← hU h g]
      exact ⟨a, ha, b, hbg, rfl⟩
    · intro hs
      rw [hσdef] at hs
      obtain ⟨g', hg', hsg'⟩ := Set.mem_iUnion₂.1 hs
      obtain ⟨g, hg, rfl⟩ := hsurj h g' hg'
      rw [← hU h g] at hsg'
      obtain ⟨a, ha, b, hb, rfl⟩ := hsg'
      refine ⟨a, ha, b, ?_, rfl⟩
      rw [hσdef]
      exact Set.mem_iUnion₂.2 ⟨g, hg, hb⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ' : {A : Set S // A.Nonempty}, σ'.1 = σ := ⟨⟨σ, hσne⟩, rfl⟩
  have hX : ∀ h ∈ (f zS).1, Set.image2 (· * ·) ({h} : Set T) (f σ').1 = (f σ').1 := by
    intro h hh
    have h1 := hmul (f.symm (sg h)) σ' σ' (by rw [hσ']; exact (hσ h hh).symm)
    rw [Equiv.apply_symm_apply, hsg] at h1
    exact h1.symm
  have hXZ : (f σ').1 = (f zS).1 := by
    rw [← hZ1 (f σ')]
    ext t
    constructor
    · intro ht
      obtain ⟨h, hh⟩ := (f zS).2
      rw [← hX h hh] at ht
      obtain ⟨a, ha, x, hx, rfl⟩ := ht
      rw [Set.mem_singleton_iff] at ha
      exact ⟨a, by rw [ha]; exact hh, x, hx, rfl⟩
    · rintro ⟨h, hh, x, hx, rfl⟩
      rw [← hX h hh]
      exact ⟨h, rfl, x, hx, rfl⟩
  have hσz : σ = {z} := by
    have h1 : f σ' = f zS := Subtype.ext hXZ
    have h2 := congrArg Subtype.val (f.injective h1)
    rw [hσ', hzS] at h2
    exact h2
  have hsing : ∀ g ∈ (f zS).1, (f zS).1 = {g} := by
    intro g hg
    have h1 : (f.symm (sg g)).1 ⊆ {z} := by
      rw [← hσz, hσdef]
      intro s hs
      exact Set.mem_iUnion₂.2 ⟨g, hg, hs⟩
    have h2 : (f.symm (sg g)).1 = {z} := (f.symm (sg g)).2.subset_singleton_iff.1 h1
    have h3 : f.symm (sg g) = zS := Subtype.ext (h2.trans hzS.symm)
    have h4 : sg g = f zS := by rw [← h3, Equiv.apply_symm_apply]
    rw [← h4, hsg]
  obtain ⟨g0, hg0⟩ := (f zS).2
  have hZ0 := hsing g0 hg0
  refine ⟨g0, fun s => ⟨?_, ?_⟩⟩
  · have h1 := hZ1 (sg s)
    rw [hZ0, hsg, Set.image2_singleton] at h1
    exact Set.singleton_eq_singleton_iff.1 h1
  · have h1 := hZ2 (sg s)
    rw [hZ0, hsg, Set.image2_singleton] at h1
    exact Set.singleton_eq_singleton_iff.1 h1

end OMA.Mo238817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238817.main) := by
  rintro ⟨S, T, hS, hT, hz, hnz, hG⟩
  exact hnz (OMA.Mo238817.key S T hz hG)
