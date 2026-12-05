import FormalConjectures.Wikipedia.conjecture_1_3_to_2_3
import Mathlib

/-! # Modular decomposition for the one-third–two-thirds conjecture -/

-- Reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3 of The $\frac 1 3$–$\frac 2 3$ conjecture
-- Credit: @markjspivey-xwisee
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea: modular decomposition.  A module (autonomous set) M of a poset P is a subset such that every
-- element outside M is below all of M, above all of M, or incomparable to all of M.  For x, y in M the
-- probability that x precedes y in a uniform linear extension of P equals the probability in M alone
-- (theorem module_pair_prob below).  So by strong induction on the size, the conjecture only has to
-- be proved for posets in which every proper module is a chain.
-- THIS IS A KNOWN RESULT, formalized here, not a new one: it is the lexicographic-sum statement of
-- Dolores-Cuenca, Guzman-Saenz and Kim, arXiv:2410.12494 (Lemma 2.3 and Corollary 2.7).
-- It refines the two open steps of R1 (thin / fat) by adding the hypothesis `prime`:
--   H1: every proper module is a chain, and the poset is 6-thin
--       (6-thin without `prime` is known in the literature: Peczarski 2008, a computer-assisted
--       proof; Brightwell-Wright 1992 covers 5-thin.  Neither is formalized here.)
--   H2: every proper module is a chain, and some element is incomparable to at least 7 others  (OPEN)
-- The binder name `prime` is loose: chain modules are still allowed, so this is weaker than
-- primality in the sense of modular decomposition.
-- This is independent of R2 (posets with an automorphism swapping two elements): a module need not
-- come with any symmetry, and a swap need not preserve a proper non-chain module.
-- Ordinal-sum and disjoint-union blocks are modules, so `prime` in particular forces
-- ordinal-sum indecomposability up to chains (compare wp-1-3-2-3-conjecture.R1).

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

section Basic

variable {P : Type*} [PartialOrder P] [Finite P]

omit [Finite P] in
theorem linExt_mem_Icc {σ : P →o ℕ} (hσ : σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (a : P) :
    σ a ∈ Set.Icc 1 (Nat.card P) := by
  have hr : Set.range σ = Set.Icc 1 (Nat.card P) := hσ
  rw [← hr]; exact ⟨a, rfl⟩

theorem linExt_injective {σ : P →o ℕ} (hσ : σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) : Function.Injective σ := by
  classical
  have := Fintype.ofFinite P
  have hr : Set.range σ = Set.Icc 1 (Nat.card P) := hσ
  have himg : (Finset.univ.image σ : Finset ℕ) = Finset.Icc 1 (Fintype.card P) := by
    ext k
    have := Set.ext_iff.mp hr k
    simpa [Nat.card_eq_fintype_card] using this
  have hcard : (Finset.univ.image σ : Finset ℕ).card = (Finset.univ : Finset P).card := by
    rw [himg]; simp
  have := Finset.card_image_iff.mp hcard
  simpa using this

theorem linExt_finite : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).Finite := by
  apply Set.Finite.of_finite_image (f := fun σ : P →o ℕ => (σ : P → ℕ))
  · apply Set.Finite.subset
      (Set.Finite.pi (fun _ : P => Set.finite_Icc 1 (Nat.card P)))
    rintro _ ⟨σ, hσ, rfl⟩ x _
    exact linExt_mem_Icc hσ x
  · intro a _ b _ h
    exact DFunLike.coe_injective h

/-- The value of a linear extension at `a` is the number of elements weakly below it. -/
theorem linExt_rank {σ : P →o ℕ} (hσ : σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (a : P) :
    σ a = Nat.card {b : P // σ b ≤ σ a} := by
  classical
  have := Fintype.ofFinite P
  have hinj := linExt_injective hσ
  have hr : Set.range σ = Set.Icc 1 (Nat.card P) := hσ
  have h1 : ((Finset.univ.filter (fun b => σ b ≤ σ a)).image σ) = Finset.Icc 1 (σ a) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(linExt_mem_Icc hσ b).1, hb⟩
    · rintro ⟨hk1, hk2⟩
      have : k ∈ Set.range σ := by
        rw [hr]; exact ⟨hk1, hk2.trans (linExt_mem_Icc hσ a).2⟩
      obtain ⟨b, rfl⟩ := this
      exact ⟨b, hk2, rfl⟩
  have h2 := Finset.card_image_of_injective (Finset.univ.filter (fun b => σ b ≤ σ a)) hinj
  rw [h1, Nat.card_Icc] at h2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa using h2

/-- A linear extension is determined by the order it induces. -/
theorem linExt_eq_of_le_iff {σ τ : P →o ℕ} (hσ : σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (hτ : τ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)})
    (h : ∀ a b, σ a ≤ σ b ↔ τ a ≤ τ b) : σ = τ := by
  ext a
  rw [linExt_rank hσ a, linExt_rank hτ a]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun b => h b a)

/-- Two linear extensions differ by a permutation of the ground set. -/
theorem exists_perm {τ₁ τ₂ : P →o ℕ} (h₁ : τ₁ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (h₂ : τ₂ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) :
    ∃ ρ : Equiv.Perm P, ∀ a, τ₁ (ρ a) = τ₂ a := by
  have hr₁ : Set.range τ₁ = Set.Icc 1 (Nat.card P) := h₁
  have hex : ∀ a, ∃ b, τ₁ b = τ₂ a := by
    intro a
    have : τ₂ a ∈ Set.range τ₁ := by rw [hr₁]; exact linExt_mem_Icc h₂ a
    exact this
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    apply linExt_injective h₂
    rw [← hf a, ← hf b, hab]
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, hf⟩

end Basic

/-- Standardisation: an injective `ℕ`-valued map on a finite type induces a map with
range `{1, …, card}` and the same order pattern. -/
theorem exists_standardize {α : Type*} [Finite α] (f : α → ℕ) (hf : Function.Injective f) :
    ∃ g : α → ℕ, Set.range g = Set.Icc 1 (Nat.card α) ∧ ∀ a b, g a ≤ g b ↔ f a ≤ f b := by
  classical
  have := Fintype.ofFinite α
  set s : Finset ℕ := Finset.univ.image f with hs
  have hcard : s.card = Fintype.card α := by
    rw [hs, Finset.card_image_of_injective _ hf]; rfl
  let iso := s.orderIsoOfFin hcard
  have hmem : ∀ a, f a ∈ s := fun a => Finset.mem_image_of_mem f (Finset.mem_univ a)
  refine ⟨fun a => (iso.symm ⟨f a, hmem a⟩ : ℕ) + 1, ?_, ?_⟩
  · ext k
    simp only [Set.mem_range, Set.mem_Icc, Nat.card_eq_fintype_card]
    constructor
    · rintro ⟨a, rfl⟩
      have := (iso.symm ⟨f a, hmem a⟩).isLt
      omega
    · rintro ⟨hk1, hk2⟩
      have hlt : k - 1 < Fintype.card α := by omega
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (iso ⟨k - 1, hlt⟩).2
      refine ⟨a, ?_⟩
      have : (⟨f a, hmem a⟩ : s) = iso ⟨k - 1, hlt⟩ := Subtype.ext ha
      rw [this, OrderIso.symm_apply_apply]
      simp; omega
  · intro a b
    rw [Nat.add_le_add_iff_right, Fin.val_fin_le, OrderIso.le_iff_le, Subtype.mk_le_mk]

/-- Every finite poset has a linear extension (Szpilrajn, in the pinned encoding). -/
theorem linExt_nonempty (P : Type*) [PartialOrder P] [Finite P] : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).Nonempty := by
  classical
  have : Finite (LinearExtension P) := inferInstanceAs (Finite P)
  have := Fintype.ofFinite (LinearExtension P)
  let e : LinearExtension P ≃o Fin (Fintype.card (LinearExtension P)) :=
    (Fintype.orderIsoFinOfCardEq (LinearExtension P) rfl).symm
  have hc : Nat.card P = Fintype.card (LinearExtension P) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  refine ⟨⟨fun x => (e (toLinearExtension x) : ℕ) + 1, ?_⟩, ?_⟩
  · intro a b hab
    have h1 : toLinearExtension a ≤ toLinearExtension b := toLinearExtension.monotone hab
    have h2 : e (toLinearExtension a) ≤ e (toLinearExtension b) := e.monotone h1
    exact Nat.add_le_add_right (Fin.val_fin_le.mpr h2) 1
  · show Set.range _ = _
    ext k
    simp only [Set.mem_range, Set.mem_Icc, hc]
    constructor
    · rintro ⟨a, rfl⟩
      have := (e (toLinearExtension a)).isLt
      show 1 ≤ (e (toLinearExtension a) : ℕ) + 1 ∧
        (e (toLinearExtension a) : ℕ) + 1 ≤ Fintype.card (LinearExtension P)
      omega
    · rintro ⟨hk1, hk2⟩
      have hlt : k - 1 < Fintype.card (LinearExtension P) := by omega
      refine ⟨(e.symm ⟨k - 1, hlt⟩ : LinearExtension P), ?_⟩
      show ((e (e.symm ⟨k - 1, hlt⟩) : ℕ) + 1 = k)
      rw [OrderIso.apply_symm_apply]
      simp only []
      omega

section Module

variable {P : Type*} [PartialOrder P] [Finite P]

/-- Every linear extension of `P` induces a linear extension of a subset. -/
theorem exists_restrict (M : Set P) {σ : P →o ℕ} (hσ : σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) :
    ∃ τ ∈ {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)}, ∀ a b : M, τ a ≤ τ b ↔ σ a ≤ σ b := by
  obtain ⟨g, hg, hle⟩ := exists_standardize (fun a : M => σ a)
    (fun a b h => Subtype.ext (linExt_injective hσ h))
  refine ⟨⟨g, fun a b hab => (hle a b).mpr (σ.monotone hab)⟩, hg, hle⟩

/-- A restriction map `L(P) → L(M)`. -/
theorem exists_restr (M : Set P) :
    ∃ R : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} → {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)}, ∀ (σ : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (a b : M),
      (R σ).1 a ≤ (R σ).1 b ↔ σ.1 a ≤ σ.1 b := by
  choose τ hτ hle using fun σ : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} => exists_restrict M σ.2
  exact ⟨fun σ => ⟨τ σ, hτ σ⟩, hle⟩

theorem restr_eq_of_le_iff (M : Set P) (R : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} → {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)})
    (hR : ∀ (σ : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (a b : M), (R σ).1 a ≤ (R σ).1 b ↔ σ.1 a ≤ σ.1 b)
    (σ : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (τ : {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)})
    (h : ∀ a b : M, τ.1 a ≤ τ.1 b ↔ σ.1 a ≤ σ.1 b) : R σ = τ := by
  apply Subtype.ext
  apply linExt_eq_of_le_iff (R σ).2 τ.2
  intro a b
  rw [hR, h]

omit [Finite P] in
open Classical in
/-- Re-ordering the elements of a module inside the slots they occupy. -/
theorem exists_twist {M : Set P} (hM : (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z))) {σ : P →o ℕ} (hσ : σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)})
    (ρ : Equiv.Perm M) (hρ : ∀ a b : M, a ≤ b → σ (ρ a) ≤ σ (ρ b)) :
    ∃ σ' ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}, ∀ u, σ' u = σ (Equiv.Perm.ofSubtype ρ u) := by
  have hmono : Monotone fun u => σ (Equiv.Perm.ofSubtype ρ u) := by
    intro u v huv
    by_cases hu : u ∈ M <;> by_cases hv : v ∈ M
    · show σ (Equiv.Perm.ofSubtype ρ u) ≤ σ (Equiv.Perm.ofSubtype ρ v)
      rw [Equiv.Perm.ofSubtype_apply_of_mem ρ hu, Equiv.Perm.ofSubtype_apply_of_mem ρ hv]
      exact hρ ⟨u, hu⟩ ⟨v, hv⟩ huv
    · show σ (Equiv.Perm.ofSubtype ρ u) ≤ σ (Equiv.Perm.ofSubtype ρ v)
      rw [Equiv.Perm.ofSubtype_apply_of_mem ρ hu, Equiv.Perm.ofSubtype_apply_of_not_mem ρ hv]
      have hlt : u < v := lt_of_le_of_ne huv (fun h => hv (h ▸ hu))
      have := ((hM v hv u hu (ρ ⟨u, hu⟩) (ρ ⟨u, hu⟩).2).2).mp hlt
      exact σ.monotone this.le
    · show σ (Equiv.Perm.ofSubtype ρ u) ≤ σ (Equiv.Perm.ofSubtype ρ v)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem ρ hu, Equiv.Perm.ofSubtype_apply_of_mem ρ hv]
      have hlt : u < v := lt_of_le_of_ne huv (fun h => hu (h ▸ hv))
      have := ((hM u hu v hv (ρ ⟨v, hv⟩) (ρ ⟨v, hv⟩).2).1).mp hlt
      exact σ.monotone this.le
    · show σ (Equiv.Perm.ofSubtype ρ u) ≤ σ (Equiv.Perm.ofSubtype ρ v)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem ρ hu, Equiv.Perm.ofSubtype_apply_of_not_mem ρ hv]
      exact σ.monotone huv
  refine ⟨⟨_, hmono⟩, ?_, fun u => rfl⟩
  have hr : Set.range σ = Set.Icc 1 (Nat.card P) := hσ
  show Set.range (fun u => σ (Equiv.Perm.ofSubtype ρ u)) = _
  rw [← hr]
  exact (Equiv.Perm.ofSubtype ρ).surjective.range_comp σ


/-- Fibres of the restriction map inject into one another. -/
theorem fiber_le {M : Set P} (hM : (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z))) (R : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} → {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)})
    (hR : ∀ (σ : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (a b : M), (R σ).1 a ≤ (R σ).1 b ↔ σ.1 a ≤ σ.1 b)
    (τ₁ τ₂ : {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)}) :
    Nat.card {σ : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} // R σ = τ₁} ≤ Nat.card {σ : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} // R σ = τ₂} := by
  classical
  have hfin : Finite ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) := linExt_finite.to_subtype
  obtain ⟨ρ, hρ⟩ := exists_perm τ₁.2 τ₂.2
  have key : ∀ σ : {σ : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} // R σ = τ₁},
      ∃ σ' ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}, ∀ u, σ' u = σ.1.1 (Equiv.Perm.ofSubtype ρ u) := by
    intro σ
    apply exists_twist hM σ.1.2 ρ
    intro a b hab
    have h1 : τ₁.1 (ρ a) ≤ τ₁.1 (ρ b) := by
      rw [hρ a, hρ b]; exact τ₂.1.monotone hab
    have := hR σ.1 (ρ a) (ρ b)
    rw [σ.2] at this
    exact this.mp h1
  choose F hF hFu using key
  have hfib : ∀ σ, R ⟨F σ, hF σ⟩ = τ₂ := by
    intro σ
    apply restr_eq_of_le_iff M R hR
    intro a b
    show τ₂.1 a ≤ τ₂.1 b ↔ F σ a ≤ F σ b
    rw [hFu σ a, hFu σ b, Equiv.Perm.ofSubtype_apply_coe, Equiv.Perm.ofSubtype_apply_coe,
      ← hρ a, ← hρ b]
    have := hR σ.1 (ρ a) (ρ b)
    rw [σ.2] at this
    exact this
  apply Nat.card_le_card_of_injective
    (fun σ => (⟨⟨F σ, hF σ⟩, hfib σ⟩ : {σ : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} // R σ = τ₂}))
  intro σ₁ σ₂ h
  have hF12 : F σ₁ = F σ₂ := congrArg (fun z => z.1.1) h
  apply Subtype.ext
  apply Subtype.ext
  ext u
  have h1 := hFu σ₁ ((Equiv.Perm.ofSubtype ρ).symm u)
  have h2 := hFu σ₂ ((Equiv.Perm.ofSubtype ρ).symm u)
  rw [Equiv.apply_symm_apply] at h1 h2
  rw [← h1, ← h2, hF12]

end Module

/-- Counting through a map all of whose fibres have the same size. -/
theorem card_mul_of_fibers {α β : Type*} [Finite α] [Finite β] (R : α → β)
    (hfib : ∀ b b', Nat.card {a // R a = b} = Nat.card {a // R a = b'}) (p : β → Prop) :
    Nat.card {a // p (R a)} * Nat.card β = Nat.card {b // p b} * Nat.card α := by
  classical
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b0⟩⟩
  · have : IsEmpty α := ⟨fun a => hβ.elim (R a)⟩
    simp
  · have key : ∀ q : β → Prop,
        Nat.card {a // q (R a)} = Nat.card {b // q b} * Nat.card {a // R a = b0} := by
      intro q
      have := Fintype.ofFinite {b // q b}
      rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype R
        (p := fun a => q (R a)) (q := q) (fun _ => Iff.rfl)), Nat.card_sigma]
      simp [hfib _ b0, Nat.card_eq_fintype_card]
    have hα : Nat.card α = Nat.card β * Nat.card {a // R a = b0} := by
      have h := key (fun _ => True)
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
        Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))] at h
      exact h
    rw [key p, hα]; ring


/-- **Module restriction lemma, counting form.**  For `x y` in a module `M` of a finite
poset `P`: `e(P, x<y) · e(M) = e(M, x<y) · e(P)`. -/
theorem module_pair_count {P : Type*} [PartialOrder P] [Finite P]
    (M : Set P) (hM : (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z))) (x y : M) :
    {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard * ({ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)}).ncard
      = {τ ∈ {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)} | τ x < τ y}.ncard * ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard := by
  obtain ⟨R, hR⟩ := exists_restr (P := P) M
  have hfinP : Finite ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) := linExt_finite.to_subtype
  have hfinM : Finite ({ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)}) := linExt_finite.to_subtype
  have h := card_mul_of_fibers R
    (fun b b' => le_antisymm (fiber_le hM R hR b b') (fiber_le hM R hR b' b))
    (fun τ => τ.1 x < τ.1 y)
  have e1 : Nat.card {σ : {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} // (R σ).1 x < (R σ).1 y}
      = {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr ((Equiv.subtypeEquivRight fun σ => ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (fun σ : P →o ℕ => σ x < σ y)))
    rw [← not_le, ← not_le, hR]
  have e2 : Nat.card {τ : {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)} // τ.1 x < τ.1 y}
      = {τ ∈ {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)} | τ x < τ y}.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)}) (fun τ : M →o ℕ => τ x < τ y))
  rw [e1, e2, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  exact h

/-- **Probability form.**  The probability that `x` precedes `y` in a uniform linear
extension of `P` equals the probability in the module `M` alone. -/
theorem module_pair_prob {P : Type*} [PartialOrder P] [Finite P]
    (M : Set P) (hM : (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z))) (x y : M) :
    (({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard : ℚ) / ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard)
      = (({τ ∈ {ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)} | τ x < τ y}.ncard : ℚ) / ({ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)}).ncard) := by
  have h := module_pair_count M hM x y
  have hP : (({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard : ℚ) ≠ 0 := by
    have := (Set.ncard_pos linExt_finite).mpr (linExt_nonempty P)
    exact_mod_cast this.ne'
  have hMne : (({ξ : M →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card M)}).ncard : ℚ) ≠ 0 := by
    have := (Set.ncard_pos linExt_finite).mpr (linExt_nonempty M)
    exact_mod_cast this.ne'
  rw [div_eq_div_iff hP hMne]
  exact_mod_cast h

def H1 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (prime : ∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a)
    (thin : ∀ x : P, Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6)
    (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3)

def H2 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (prime : ∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a)
    (fat : ∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x})
    (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → type_of% @Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3 := by
  intro h1 h2
  have key : ∀ n : ℕ, ∀ (P : Type) [Finite P] [PartialOrder P], Nat.card P = n →
      ¬ Std.Total (α := P) (· ≤ ·) →
      ∃ x y : P, (({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard : ℚ) / ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard)
        ∈ Set.Icc (1/3) (2/3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P _ _ hn not_total
      by_cases hprime : ∀ M : Set P, (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) → M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a
      · by_cases ht : ∀ x : P, Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6
        · exact h1 P not_total hprime ht ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (fun σ => Iff.rfl)
        · rw [not_forall] at ht
          obtain ⟨x, hx⟩ := ht
          exact h2 P not_total hprime ⟨x, by omega⟩ ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}) (fun σ => Iff.rfl)
      · simp only [not_forall, not_or] at hprime
        obtain ⟨M, hM, hne, a, ha, b, hb, hab, hba⟩ := hprime
        have hnt : ¬ Std.Total (α := M) (· ≤ ·) := by
          intro ht
          rcases ht.total ⟨a, ha⟩ ⟨b, hb⟩ with h | h
          · exact hab h
          · exact hba h
        have hlt : Nat.card M < n := by
          rw [← hn, Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hne)
        obtain ⟨x, y, hxy⟩ := ih _ hlt M rfl hnt
        refine ⟨x, y, ?_⟩
        rw [module_pair_prob M hM x y]
        exact hxy
  intro P _ _ not_total total_ext total_ext_def
  have hset : total_ext = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} := Set.ext fun σ => total_ext_def σ
  rw [hset]
  exact key _ P rfl not_total

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3
