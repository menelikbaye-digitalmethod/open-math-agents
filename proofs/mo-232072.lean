import OMAStatements.S_mo_232072
import Mathlib

/-!
Proof for MathOverflow 232072 (Chevalley's theorem over `ℂ`), deduced from Mathlib's
scheme-free Chevalley theorem `PrimeSpectrum.isConstructible_comap_image`.

Points `x ∈ ℂⁿ` are identified with the closed points `pt x` of `Spec ℂ[x]` (Nullstellensatz).
Zariski constructible subsets of `ℂⁿ` are exactly the preimages under `pt` of constructible
subsets of the spectrum, and the polynomial map corresponds to `Spec` of `bind₁ P`, which is of
finite presentation. For the image: a point `y` with `pt y` in the image of `T` gives a nonempty
constructible fibre `T ∩ comap⁻¹ {pt y}`, which contains a closed point because `Spec ℂ[x]` is a
Jacobson space (a constructible set is a finite union of locally closed sets).
-/

open OMA.S_mo_232072 MvPolynomial Topology

/-- The closed point of `Spec ℂ[x]` at `x`. -/
private noncomputable def pt {n : ℕ} (x : Fin n → ℂ) : PrimeSpectrum (MvPolynomial (Fin n) ℂ) :=
  ⟨vanishingIdeal ℂ {x}, inferInstance⟩

private theorem mem_pt {n : ℕ} (x : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    p ∈ (pt x).asIdeal ↔ eval x p = 0 :=
  mem_vanishingIdeal_singleton_iff x p

private theorem pt_injective {n : ℕ} : Function.Injective (pt (n := n)) := by
  intro x y h
  funext i
  have : X i - C (x i) ∈ (pt y).asIdeal := by rw [← h, mem_pt]; simp
  rw [mem_pt] at this
  simp at this
  rw [sub_eq_zero] at this
  exact this.symm

private theorem isClosed_pt {n : ℕ} (x : Fin n → ℂ) : IsClosed ({pt x} : Set _) := by
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  exact (inferInstance : (vanishingIdeal ℂ {x} : Ideal (MvPolynomial (Fin n) ℂ)).IsMaximal)

private theorem eq_pt_of_isClosed {n : ℕ} (q : PrimeSpectrum (MvPolynomial (Fin n) ℂ))
    (hq : IsClosed ({q} : Set _)) : ∃ x, q = pt x := by
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hq
  obtain ⟨x, hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hq
  exact ⟨x, PrimeSpectrum.ext hx⟩

private theorem pt_mem_zeroLocus {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ) :
    pt x ∈ PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ)) ↔
      x ∈ MvPolynomial.zeroLocus ℂ I := by
  rw [PrimeSpectrum.mem_zeroLocus, mem_zeroLocus_iff]
  constructor
  · intro h p hp
    exact (mem_pt x p).1 (h hp)
  · intro h p hp
    exact (mem_pt x p).2 (h p hp)

private theorem isConstructible_closed {n : ℕ} (Z : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)))
    (hZ : IsClosed Z) : IsConstructible Z := by
  rw [← isConstructible_compl]
  exact (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible hZ.isOpen_compl

private theorem comap_pt {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    PrimeSpectrum.comap (bind₁ P).toRingHom (pt x) = pt (fun j => eval x (P j)) := by
  ext q
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, mem_pt, mem_pt]
  have h2 : eval x (bind₁ P q) = eval (fun i => eval x (P i)) q := by
    simpa using aeval_bind₁ x P q
  show (eval x) ((bind₁ P) q) = 0 ↔ _
  rw [h2]

/-- Zariski constructible sets are preimages of constructible sets of the spectrum. -/
private theorem exists_T {n : ℕ} (S : Set (Fin n → ℂ)) (hS : IsZariskiConstructible S) :
    ∃ T : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)), IsConstructible T ∧ S = pt ⁻¹' T := by
  induction hS using BooleanSubalgebra.closure_bot_sup_induction with
  | mem Z hZ =>
    obtain ⟨I, rfl⟩ := hZ
    refine ⟨PrimeSpectrum.zeroLocus (I : Set _), isConstructible_closed _
      (PrimeSpectrum.isClosed_zeroLocus _), ?_⟩
    ext x; exact (pt_mem_zeroLocus I x).symm
  | bot => exact ⟨∅, IsConstructible.empty, by simp⟩
  | sup s _ t _ hs ht =>
    obtain ⟨T1, h1, rfl⟩ := hs
    obtain ⟨T2, h2, rfl⟩ := ht
    exact ⟨T1 ∪ T2, h1.union h2, rfl⟩
  | compl s _ hs =>
    obtain ⟨T1, h1, rfl⟩ := hs
    exact ⟨T1ᶜ, h1.compl, rfl⟩

/-- Preimages of constructible sets of the spectrum are Zariski constructible. -/
private theorem preimage_constructible {n : ℕ} (T : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)))
    (hT : IsConstructible T) : IsZariskiConstructible (pt ⁻¹' T) := by
  induction hT using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff U).1 hU
    have : pt ⁻¹' U = (MvPolynomial.zeroLocus ℂ (Ideal.span s))ᶜ := by
      ext x
      rw [Set.mem_preimage, Set.mem_compl_iff, ← pt_mem_zeroLocus, PrimeSpectrum.zeroLocus_span,
        ← hs, Set.mem_compl_iff, not_not]
    rw [this]
    exact BooleanSubalgebra.compl_mem (BooleanSubalgebra.subset_closure ⟨_, rfl⟩)
  | union s _ t _ hs ht =>
    rw [Set.preimage_union]
    exact BooleanSubalgebra.supClosed _ hs ht
  | compl s _ hs =>
    rw [Set.preimage_compl]
    exact BooleanSubalgebra.compl_mem hs

/-- A finite union of locally closed sets. -/
private def FLC {X : Type} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ l : List (Set X), (∀ t ∈ l, IsLocallyClosed t) ∧ s = {x | ∃ t ∈ l, x ∈ t}

private theorem flc_of_lc {X : Type} [TopologicalSpace X] {s : Set X} (h : IsLocallyClosed s) : FLC s :=
  ⟨[s], by simpa using h, by ext; simp⟩

private theorem flc_union {X : Type} [TopologicalSpace X] {s t : Set X} (hs : FLC s) (ht : FLC t) :
    FLC (s ∪ t) := by
  obtain ⟨l1, h1, rfl⟩ := hs
  obtain ⟨l2, h2, rfl⟩ := ht
  refine ⟨l1 ++ l2, fun u hu => ?_, ?_⟩
  · rcases List.mem_append.1 hu with h | h
    · exact h1 u h
    · exact h2 u h
  · ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
    constructor
    · rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
      · exact ⟨t, Or.inl ht, hx⟩
      · exact ⟨t, Or.inr ht, hx⟩
    · rintro ⟨t, ht | ht, hx⟩
      · exact Or.inl ⟨t, ht, hx⟩
      · exact Or.inr ⟨t, ht, hx⟩

private theorem flc_inter_lc {X : Type} [TopologicalSpace X] {s t : Set X} (hs : FLC s)
    (ht : IsLocallyClosed t) : FLC (s ∩ t) := by
  obtain ⟨l, h, rfl⟩ := hs
  refine ⟨l.map (· ∩ t), fun u hu => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact (h v hv).inter ht
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨⟨v, hv, hx⟩, hxt⟩
      exact ⟨v ∩ t, ⟨v, hv, rfl⟩, hx, hxt⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, hx, hxt⟩
      exact ⟨⟨v, hv, hx⟩, hxt⟩

private theorem flc_inter {X : Type} [TopologicalSpace X] {s t : Set X} (hs : FLC s) (ht : FLC t) :
    FLC (s ∩ t) := by
  obtain ⟨l, h, rfl⟩ := ht
  induction l with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    ext x; simp
  | cons a l ih =>
    have e : s ∩ {x | ∃ u ∈ a :: l, x ∈ u} = (s ∩ a) ∪ (s ∩ {x | ∃ u ∈ l, x ∈ u}) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ⟨hx, u, hu | hu, hxu⟩
        · subst hu; exact Or.inl ⟨hx, hxu⟩
        · exact Or.inr ⟨hx, u, hu, hxu⟩
      · rintro (⟨hx, hxa⟩ | ⟨hx, u, hu, hxu⟩)
        · exact ⟨hx, a, Or.inl rfl, hxa⟩
        · exact ⟨hx, u, Or.inr hu, hxu⟩
    rw [e]
    exact flc_union (flc_inter_lc hs (h a (List.mem_cons_self))) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem flc_compl_lc {X : Type} [TopologicalSpace X] {t : Set X} (ht : IsLocallyClosed t) :
    FLC tᶜ := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := ht
  rw [Set.compl_inter]
  exact flc_union (flc_of_lc hU.isClosed_compl.isLocallyClosed)
    (flc_of_lc hZ.isOpen_compl.isLocallyClosed)

private theorem flc_compl {X : Type} [TopologicalSpace X] {s : Set X} (hs : FLC s) : FLC sᶜ := by
  obtain ⟨l, h, rfl⟩ := hs
  induction l with
  | nil => exact ⟨[Set.univ], by simp [isOpen_univ.isLocallyClosed], by ext; simp⟩
  | cons a l ih =>
    have e : {x | ∃ u ∈ a :: l, x ∈ u}ᶜ = aᶜ ∩ {x | ∃ u ∈ l, x ∈ u}ᶜ := by
      ext x; simp
    rw [e]
    exact flc_inter (flc_compl_lc (h a List.mem_cons_self))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem flc_of_constructible {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsConstructible s) :
    FLC s := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ => exact flc_of_lc hU.isLocallyClosed
  | union s _ t _ hs ht => exact flc_union hs ht
  | compl s _ hs => exact flc_compl hs

private theorem exists_closedPoint {X : Type} [TopologicalSpace X] [JacobsonSpace X] {s : Set X}
    (hs : IsConstructible s) (hne : s.Nonempty) : ∃ x ∈ s, IsClosed ({x} : Set X) := by
  obtain ⟨l, h, rfl⟩ := flc_of_constructible hs
  obtain ⟨x, t, ht, hxt⟩ := hne
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints ⟨x, hxt⟩ (h t ht)
  exact ⟨y, ⟨t, ht, hy⟩, hyc⟩

private theorem final232072 : ∀ (n m : ℕ) (P : Fin m → MvPolynomial (Fin n) ℂ) (S : Set (Fin n → ℂ)),
    IsZariskiConstructible S →
      IsZariskiConstructible ((fun x j => MvPolynomial.eval x (P j)) '' S) := by
  intro n m P S hS
  obtain ⟨T, hT, rfl⟩ := exists_T S hS
  set φ : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin n) ℂ := (bind₁ P).toRingHom with hφ
  have hfp : φ.FinitePresentation := by
    rw [← RingHom.FinitePresentation.of_finiteType]
    have h1 : φ.comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ)) =
        algebraMap ℂ (MvPolynomial (Fin n) ℂ) := (bind₁ P).comp_algebraMap
    have h2 : (algebraMap ℂ (MvPolynomial (Fin n) ℂ)).FiniteType :=
      RingHom.finiteType_algebraMap.2 inferInstance
    rw [← h1] at h2
    exact RingHom.FiniteType.of_comp_finiteType h2
  have hc : IsConstructible (PrimeSpectrum.comap φ '' T) :=
    PrimeSpectrum.isConstructible_comap_image hfp hT
  have himg : (fun x j => eval x (P j)) '' (pt ⁻¹' T) = pt ⁻¹' (PrimeSpectrum.comap φ '' T) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨pt x, hx, comap_pt P x⟩
    · rintro ⟨q, hqT, hq⟩
      have hF : IsConstructible (T ∩ (PrimeSpectrum.comap φ) ⁻¹' {pt y}) :=
        hT.inter (isConstructible_closed _
          ((isClosed_pt y).preimage (PrimeSpectrum.continuous_comap φ)))
      obtain ⟨q', ⟨hq'T, hq'y⟩, hq'c⟩ := exists_closedPoint hF ⟨q, hqT, hq⟩
      obtain ⟨x, rfl⟩ := eq_pt_of_isClosed q' hq'c
      refine ⟨x, hq'T, ?_⟩
      have : pt (fun j => eval x (P j)) = pt y := by rw [← comap_pt]; exact hq'y
      exact pt_injective this
  rw [himg]
  exact preimage_constructible _ hc

theorem OMA.solution : type_of% @OMA.S_mo_232072.main := final232072
