import OMAStatements.S_mo_330178

namespace OMA.X_mo_330178

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

abbrev P : Type u := ULift.{u} ℕ∞

def openP (U : Set P.{u}) : Prop :=
  (∀ a b : P.{u}, a.down ≤ b.down → a ∈ U → b ∈ U) ∧
    (ULift.up ⊤ ∈ U → ∃ n : ℕ, ULift.up (n : ℕ∞) ∈ U)

instance topP : TopologicalSpace P.{u} where
  IsOpen := openP
  isOpen_univ := ⟨fun _ _ _ _ => trivial, fun _ => ⟨0, trivial⟩⟩
  isOpen_inter U V hU hV := ⟨fun a b hab ha => ⟨hU.1 a b hab ha.1, hV.1 a b hab ha.2⟩, fun h => by
      obtain ⟨n, hn⟩ := hU.2 h.1
      obtain ⟨m, hm⟩ := hV.2 h.2
      exact ⟨max n m, hU.1 _ _ (by simp) hn, hV.1 _ _ (by simp) hm⟩⟩
  isOpen_sUnion S hS := ⟨fun a b hab ⟨U, hU, ha⟩ => ⟨U, hU, (hS U hU).1 a b hab ha⟩,
      fun ⟨U, hU, h⟩ => by
        obtain ⟨n, hn⟩ := (hS U hU).2 h
        exact ⟨n, U, hU, hn⟩⟩

lemma isOpen_iff (U : Set P.{u}) : IsOpen U ↔ openP U := Iff.rfl

lemma spec_iff (a b : P.{u}) : a ⤳ b ↔ b.down ≤ a.down := by
  rw [specializes_iff_forall_open]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have hne : a.down ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hU : IsOpen {c : P.{u} | a.down < c.down} := by
      refine ⟨fun x y hxy hx => lt_of_lt_of_le hx hxy, fun _ => ⟨n + 1, ?_⟩⟩
      show a.down < ((n + 1 : ℕ) : ℕ∞)
      rw [← hn]
      exact_mod_cast Nat.lt_succ_self n
    exact lt_irrefl _ (h _ hU hlt)
  · intro h s hs hb
    exact hs.1 b a h hb

instance : NoetherianSpace P.{u} := by
  rw [noetherianSpace_iff_isCompact]
  intro s
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs]; exact isCompact_empty
  obtain ⟨a, ⟨m, hm, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := ℕ∞)).has_min (ULift.down '' s) (hs.image _)
  refine isCompact_of_finite_subcover (fun U hU hcov => ?_)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hm)
  refine ⟨{i}, fun x hx => ?_⟩
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
  have : m.down ≤ x.down := not_lt.mp (hmin _ ⟨x, hx, rfl⟩)
  exact (hU i).1 m x this hi

instance : T0Space P.{u} := by
  rw [t0Space_iff_inseparable]
  intro x y h
  rw [inseparable_iff_specializes_and] at h
  exact ULift.ext _ _ (le_antisymm ((spec_iff _ _).mp h.2) ((spec_iff _ _).mp h.1))

instance : QuasiSober P.{u} := by
  constructor
  intro S hS hC
  have hO : IsOpen Sᶜ := hC.isOpen_compl
  -- S is a lower set
  have hlow : ∀ x y : P.{u}, y.down ≤ x.down → x ∈ S → y ∈ S := by
    intro x y hyx hx
    by_contra hy
    exact hO.1 y x hyx hy hx
  by_cases htop : (ULift.up ⊤ : P.{u}) ∈ S
  · refine ⟨ULift.up ⊤, ?_⟩
    show closure {ULift.up ⊤} = S
    ext y
    rw [← specializes_iff_mem_closure, spec_iff]
    constructor
    · intro _; exact hlow _ _ le_top htop
    · intro _; exact le_top
  · obtain ⟨n, hn⟩ := hO.2 htop
    have hlt : ∀ y ∈ S, y.down < n := by
      intro y hy
      by_contra h
      push_neg at h
      exact (hO.1 _ y h hn) hy
    obtain ⟨y0, hy0⟩ := hS.nonempty
    let T : Set ℕ := {k | ULift.up (k : ℕ∞) ∈ S}
    have hfin : ∀ y ∈ S, ∃ k : ℕ, y = ULift.up (k : ℕ∞) := by
      intro y hy
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt (hlt y hy))
      exact ⟨k, ULift.ext _ _ hk.symm⟩
    have hTne : T.Nonempty := by
      obtain ⟨k, rfl⟩ := hfin y0 hy0
      exact ⟨k, hy0⟩
    have hTbdd : BddAbove T := ⟨n, fun k hk => by
      have := hlt _ hk
      exact_mod_cast this.le⟩
    have hmem : sSup T ∈ T := Nat.sSup_mem hTne hTbdd
    refine ⟨ULift.up ((sSup T : ℕ) : ℕ∞), ?_⟩
    show closure {_} = S
    ext y
    rw [← specializes_iff_mem_closure, spec_iff]
    constructor
    · intro h
      exact hlow _ _ h hmem
    · intro hy
      obtain ⟨k, rfl⟩ := hfin y hy
      show ((k : ℕ) : ℕ∞) ≤ ((sSup T : ℕ) : ℕ∞)
      exact_mod_cast le_csSup hTbdd hy

instance : QuasiSeparatedSpace P.{u} :=
  ⟨fun _ _ _ _ _ _ => NoetherianSpace.isCompact _⟩

instance : CompactSpace P.{u} := ⟨NoetherianSpace.isCompact _⟩

instance : SpectralSpace P.{u} where

noncomputable def X : OMA.S_mo_330178.SpectralObject.{u} where
  space := TopCat.of P.{u}
  noetherian := inferInstanceAs (NoetherianSpace P.{u})
  spectral := inferInstanceAs (SpectralSpace P.{u})

lemma no_homeo (R : Type u) [CommRing R] [IsNoetherianRing R] (f : P.{u} ≃ₜ PrimeSpectrum R) :
    False := by
  let q : PrimeSpectrum R := f (ULift.up 0)
  have hq : q.asIdeal ≠ ⊤ := q.isPrime.ne_top
  have h1 := Ideal.height_ne_top hq
  rw [PrimeSpectrum.height_eq_orderHeight] at h1
  apply h1
  rw [Order.height_eq_top_iff]
  intro n
  -- chain f(up (n - i)) for i = 0..n
  let g : Fin (n + 1) → PrimeSpectrum R := fun i => f (ULift.up ((n - i : ℕ) : ℕ∞))
  have hg : ∀ i : Fin n, g i.castSucc < g i.succ := by
    intro i
    have key : ∀ a b : P.{u}, b.down < a.down → f a < f b := by
      intro a b hab
      rw [lt_iff_le_and_ne]
      constructor
      · rw [PrimeSpectrum.le_iff_specializes, f.isInducing.specializes_iff, spec_iff]
        exact hab.le
      · intro he
        have := f.injective he
        rw [this] at hab
        exact lt_irrefl _ hab
    apply key
    show (((n - (i.succ : ℕ)) : ℕ) : ℕ∞) < (((n - (i.castSucc : ℕ)) : ℕ) : ℕ∞)
    have := i.isLt
    simp only [Fin.val_succ, Fin.val_castSucc]
    exact_mod_cast (by omega)
  refine ⟨⟨n, g, fun i => hg i⟩, ?_, rfl⟩
  show g (Fin.last n) = q
  simp [g, q]

end OMA.X_mo_330178

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_330178.main := by
  rintro ⟨G, hG⟩
  have h1 := Functor.congr_obj hG OMA.X_mo_330178.X
  obtain ⟨R, hR, ⟨e⟩⟩ := (G.obj OMA.X_mo_330178.X).presentation
  have e2 : (OMA.S_mo_330178.inclusion.obj OMA.X_mo_330178.X) ≅ Scheme.forgetToTop.obj (Spec R) :=
    eqToIso h1.symm ≪≫ Scheme.forgetToTop.mapIso e
  exact OMA.X_mo_330178.no_homeo R (TopCat.homeoOfIso e2)
