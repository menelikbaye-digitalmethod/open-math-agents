import FormalConjectures.Wikipedia.VaughtConjecture

/-! Reduction of the first-order Vaught conjecture to Morley's bound and the
remaining case of exactly aleph-one countable model classes. -/

-- Reduction VaughtConjecture.vaught_conjecture.R1
-- Credit: @perturbedmuffin

namespace OMA.R_VaughtConjecture_vaught_conjecture_R1

open FirstOrder FirstOrder.Language VaughtConjecture Cardinal

universe u v u' v' w w'

/-- A countable set of symbols can be recoded into subsets of the naturals. -/
private theorem exists_small_language (L : FirstOrder.Language.{u,v}) (hL : Countable L.Symbols) :
    ∃ L₀ : FirstOrder.Language.{0,0}, Countable L₀.Symbols ∧ Nonempty (L ≃ᴸ L₀) := by
  let _ : Countable L.Symbols := hL
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat L.Symbols
  let functionCode (n : ℕ) (f : L.Functions n) : ℕ := code (Sum.inl ⟨n, f⟩)
  let relationCode (n : ℕ) (r : L.Relations n) : ℕ := code (Sum.inr ⟨n, r⟩)
  let L₀ : FirstOrder.Language.{0,0} :=
    ⟨fun n => Set.range (functionCode n), fun n => Set.range (relationCode n)⟩
  let eFn (n : ℕ) : L.Functions n ≃ L₀.Functions n :=
    Equiv.ofInjective (functionCode n) (fun _ _ h => by
      have hh := Sum.inl_injective (hcode h)
      simpa using hh)
  let eRel (n : ℕ) : L.Relations n ≃ L₀.Relations n :=
    Equiv.ofInjective (relationCode n) (fun _ _ h => by
      have hh := Sum.inr_injective (hcode h)
      simpa using hh)
  let symbolEquiv : L.Symbols ≃ L₀.Symbols :=
    Equiv.sumCongr (Equiv.sigmaCongrRight eFn) (Equiv.sigmaCongrRight eRel)
  refine ⟨L₀, symbolEquiv.symm.injective.countable, ⟨?_⟩⟩
  refine ⟨⟨fun n => eFn n, fun n => eRel n⟩, ⟨fun n => (eFn n).symm, fun n => (eRel n).symm⟩,
    ?_, ?_⟩
  · apply LHom.funext
    · funext n f
      exact (eFn n).symm_apply_apply f
    · funext n r
      exact (eRel n).symm_apply_apply r
  · apply LHom.funext
    · funext n f
      exact (eFn n).apply_symm_apply f
    · funext n r
      exact (eRel n).apply_symm_apply r

private theorem onTheory_complete {L : FirstOrder.Language.{u,v}} {L' : FirstOrder.Language.{u',v'}}
    (e : L ≃ᴸ L') {T : L.Theory} (hT : T.IsComplete) :
    (e.toLHom.onTheory T).IsComplete := by
  have he : e.toLHom.Injective := by
    constructor
    · intro n f g h
      have h' := congrArg (fun s => e.invLHom.onFunction s) h
      change (e.invLHom.comp e.toLHom).onFunction f =
        (e.invLHom.comp e.toLHom).onFunction g at h'
      simpa only [e.left_inv, LHom.id_onFunction, id_eq] using h'
    · intro n f g h
      have h' := congrArg (fun s => e.invLHom.onRelation s) h
      change (e.invLHom.comp e.toLHom).onRelation f =
        (e.invLHom.comp e.toLHom).onRelation g at h'
      simpa only [e.left_inv, LHom.id_onRelation, id_eq] using h'
  refine ⟨(Theory.isSatisfiable_onTheory_iff he).2 hT.1, ?_⟩
  have transfer (ψ : L.Sentence) (hψ : T ⊨ᵇ ψ) :
      e.toLHom.onTheory T ⊨ᵇ e.toLHom.onSentence ψ := by
    apply Theory.models_sentence_iff.mpr
    intro M
    let _ : L.Structure M := e.toLHom.reduct M
    let _ : M ⊨ T := (e.toLHom.onTheory_model T).mp M.is_model
    exact (e.toLHom.realize_onSentence M ψ).mpr (hψ.realize_sentence M)
  intro φ
  obtain ⟨ψ, rfl⟩ := e.onSentence.surjective φ
  exact (hT.2 ψ).imp (transfer ψ) (transfer ψ.not)


/-- Renaming the symbols leaves the countable model classes in bijection. -/
private theorem lift_count_rename {L : FirstOrder.Language.{u,v}}
    {L' : FirstOrder.Language.{u',v'}} (e : L ≃ᴸ L') (T : L.Theory) :
    Cardinal.lift.{max u' v' (w+1)} (numberOfCountableModels.{u,v,w} T) =
      Cardinal.lift.{max u v (w+1)}
        (numberOfCountableModels.{u',v',w} (e.toLHom.onTheory T)) := by
  classical
  let T' := e.toLHom.onTheory T
  have hback : e.invLHom.onTheory T' = T := by
    change e.onSentence.symm '' (e.onSentence '' T) = T
    rw [Set.image_image]
    simp only [e.onSentence.symm_apply_apply, Set.image_id']
  let source : Setoid {M : Theory.ModelType.{u',v',w} T' // Countable M.Carrier} :=
    Setoid.comap (fun M ↦ CategoryTheory.Bundled.mk M.val.Carrier M.val.struc) equivSetoid
  let target : Setoid {M : Theory.ModelType.{u,v,w} T // Countable M.Carrier} :=
    Setoid.comap (fun M ↦ CategoryTheory.Bundled.mk M.val.Carrier M.val.struc) equivSetoid
  let red (M : {M : Theory.ModelType.{u',v',w} T' // Countable M.Carrier}) :
      {M : Theory.ModelType.{u,v,w} T // Countable M.Carrier} :=
    ⟨M.val.reduct e.toLHom, M.property⟩
  have reflectsIso (M N : {M : Theory.ModelType.{u',v',w} T' // Countable M.Carrier})
      (h : target.r (red M) (red N)) : source.r M N := by
    let _ : L.Structure M.val.Carrier := e.toLHom.reduct M.val.Carrier
    let _ : L.Structure N.val.Carrier := e.toLHom.reduct N.val.Carrier
    change Nonempty (FirstOrder.Language.Equiv L M.val.Carrier N.val.Carrier) at h
    change Nonempty (FirstOrder.Language.Equiv L' M.val.Carrier N.val.Carrier)
    obtain ⟨f⟩ := h
    refine ⟨{ toEquiv := f.toEquiv
              map_fun' := fun {n} g x => ?_
              map_rel' := fun {n} r x => ?_ }⟩
    · have hg : e.toLHom.onFunction (e.invLHom.onFunction g) = g :=
        congrArg (fun a : L' →ᴸ L' => a.onFunction g) e.right_inv
      have hf := f.map_fun' (e.invLHom.onFunction g) x
      change f.toEquiv (@Structure.funMap L' _ M.val.struc n
        (e.toLHom.onFunction (e.invLHom.onFunction g)) x) =
          @Structure.funMap L' _ N.val.struc n
            (e.toLHom.onFunction (e.invLHom.onFunction g)) (f.toEquiv ∘ x) at hf
      rw [hg] at hf
      exact hf
    · have hr : e.toLHom.onRelation (e.invLHom.onRelation r) = r :=
        congrArg (fun a : L' →ᴸ L' => a.onRelation r) e.right_inv
      have hf := f.map_rel' (e.invLHom.onRelation r) x
      change @Structure.RelMap L' _ N.val.struc n
        (e.toLHom.onRelation (e.invLHom.onRelation r)) (f.toEquiv ∘ x) ↔
          @Structure.RelMap L' _ M.val.struc n
            (e.toLHom.onRelation (e.invLHom.onRelation r)) x at hf
      rw [hr] at hf
      exact hf
  have preservesIso (M N : {M : Theory.ModelType.{u',v',w} T' // Countable M.Carrier})
      (h : source.r M N) : target.r (red M) (red N) := by
    change Nonempty (FirstOrder.Language.Equiv L' M.val.Carrier N.val.Carrier) at h
    obtain ⟨f⟩ := h
    exact ⟨{ toEquiv := f.toEquiv
             map_fun' := fun {_} g x => f.map_fun' (e.toLHom.onFunction g) x
             map_rel' := fun {_} r x => f.map_rel' (e.toLHom.onRelation r) x }⟩
  let qmap : Quotient source → Quotient target := Quotient.map red preservesIso
  have inj : Function.Injective qmap := by
    intro x y h
    induction x using Quotient.inductionOn with
    | _ M =>
      induction y using Quotient.inductionOn with
      | _ N =>
        exact Quotient.sound (reflectsIso M N (Quotient.exact h))
  have surj : Function.Surjective qmap := by
    intro x
    obtain ⟨M, rfl⟩ := Quotient.exists_rep x
    let _ : L'.Structure M.val.Carrier := e.invLHom.reduct M.val.Carrier
    have hM : (e.invLHom.onTheory T').Model M.val.Carrier := by
      rw [hback]
      exact M.val.is_model
    have hM' : T'.Model M.val.Carrier :=
      (LHom.onTheory_model e.invLHom T').mp hM
    let M' : Theory.ModelType.{u',v',w} T' :=
      { Carrier := M.val.Carrier
        struc := e.invLHom.reduct M.val.Carrier
        is_model := hM'
        nonempty' := M.val.nonempty' }
    refine ⟨Quotient.mk source ⟨M', M.property⟩, Quotient.sound ?_⟩
    change Nonempty (@FirstOrder.Language.Equiv L M.val.Carrier M.val.Carrier
      (e.toLHom.reduct M.val.Carrier) M.val.struc)
    refine ⟨@FirstOrder.Language.Equiv.mk L M.val.Carrier M.val.Carrier
      (e.toLHom.reduct M.val.Carrier) M.val.struc (_root_.Equiv.refl _) ?_ ?_⟩
    · intro n g x
      have hg : e.invLHom.onFunction (e.toLHom.onFunction g) = g :=
        congrArg (fun a : L →ᴸ L => a.onFunction g) e.left_inv
      change @Structure.funMap L M.val.Carrier M.val.struc n
        (e.invLHom.onFunction (e.toLHom.onFunction g)) x =
          @Structure.funMap L M.val.Carrier M.val.struc n g x
      rw [hg]
    · intro n r x
      have hr : e.invLHom.onRelation (e.toLHom.onRelation r) = r :=
        congrArg (fun a : L →ᴸ L => a.onRelation r) e.left_inv
      change @Structure.RelMap L M.val.Carrier M.val.struc n r x ↔
        @Structure.RelMap L M.val.Carrier M.val.struc n
          (e.invLHom.onRelation (e.toLHom.onRelation r)) x
      rw [hr]
  exact Cardinal.lift_mk_eq'.mpr ⟨(_root_.Equiv.ofBijective qmap ⟨inj, surj⟩).symm⟩

/-- A countable carrier can be copied into any universe by an equivalence. -/
private theorem lift_count_carrier_le {L : FirstOrder.Language.{u,v}} (T : L.Theory) :
    Cardinal.lift.{max u v (w' + 1)} (numberOfCountableModels.{u,v,w} T) ≤
      Cardinal.lift.{max u v (w + 1)} (numberOfCountableModels.{u,v,w'} T) := by
  let source : Setoid {M : Theory.ModelType.{u,v,w} T // Countable M.Carrier} :=
    Setoid.comap (fun M ↦ CategoryTheory.Bundled.mk M.val.Carrier M.val.struc) equivSetoid
  let target : Setoid {M : Theory.ModelType.{u,v,w'} T // Countable M.Carrier} :=
    Setoid.comap (fun M ↦ CategoryTheory.Bundled.mk M.val.Carrier M.val.struc) equivSetoid
  let move (M : {M : Theory.ModelType.{u,v,w} T // Countable M.Carrier}) :
      {M : Theory.ModelType.{u,v,w'} T // Countable M.Carrier} := by
    letI : Countable M.val.Carrier := M.property
    letI : Small.{w'} M.val.Carrier := Countable.toSmall M.val.Carrier
    let e := equivShrink.{w',w} M.val.Carrier
    exact ⟨Theory.ModelType.equivInduced (M := M.val) e, Countable.of_equiv M.val.Carrier e⟩
  let moveIso (M : {M : Theory.ModelType.{u,v,w} T // Countable M.Carrier}) :
      @FirstOrder.Language.Equiv L M.val.Carrier (move M).val.Carrier
        M.val.struc (move M).val.struc := by
    letI : Countable M.val.Carrier := M.property
    letI : Small.{w'} M.val.Carrier := Countable.toSmall M.val.Carrier
    exact (equivShrink.{w',w} M.val.Carrier).inducedStructureEquiv (L := L)
  let map : Quotient source → Quotient target :=
    Quotient.lift (Quotient.mk _ ∘ move) fun M N h => by
      apply Quotient.sound
      obtain ⟨e⟩ : Nonempty (@FirstOrder.Language.Equiv L M.val.Carrier N.val.Carrier
        M.val.struc N.val.struc) := h
      exact ⟨(moveIso N).comp (e.comp (moveIso M).symm)⟩
  have inj : Function.Injective map := by
    intro a b h
    induction a using Quotient.inductionOn with
    | _ M =>
      induction b using Quotient.inductionOn with
      | _ N =>
        apply Quotient.sound
        obtain ⟨e⟩ : target.r (move M) (move N) := Quotient.exact h
        exact ⟨(moveIso N).symm.comp (e.comp (moveIso M))⟩
  exact lift_mk_le_lift_mk_of_injective inj

private theorem lift_count_carrier {L : FirstOrder.Language.{u,v}} (T : L.Theory) :
    Cardinal.lift.{max u v (w' + 1)} (numberOfCountableModels.{u,v,w} T) =
      Cardinal.lift.{max u v (w + 1)} (numberOfCountableModels.{u,v,w'} T) :=
  le_antisymm (lift_count_carrier_le.{u,v,w,w'} T) (lift_count_carrier_le.{u,v,w',w} T)

private theorem le_aleph0_of_lift_eq {c : Cardinal.{w}} {d : Cardinal.{w'}}
    (h : Cardinal.lift.{w'} c = Cardinal.lift.{w} d) (hd : d ≤ ℵ₀) : c ≤ ℵ₀ :=
  Cardinal.lift_le_aleph0.mp (h.le.trans (Cardinal.lift_le_aleph0.mpr hd))

private theorem eq_continuum_of_lift_eq {c : Cardinal.{w}} {d : Cardinal.{w'}}
    (h : Cardinal.lift.{w'} c = Cardinal.lift.{w} d) (hd : d = 𝔠) : c = 𝔠 := by
  have hlift : Cardinal.lift.{w'} c = Cardinal.lift.{w'} (𝔠 : Cardinal.{w}) :=
    h.trans (by rw [hd, Cardinal.lift_continuum, Cardinal.lift_continuum])
  exact Cardinal.lift_inj.mp hlift

private theorem cardinal_dichotomy {c : Cardinal.{w}}
    (morley : c ≤ Cardinal.aleph 1 ∨ c = Cardinal.continuum)
    (exclude : (Cardinal.aleph 1 : Cardinal.{w}) < Cardinal.continuum →
      c ≠ Cardinal.aleph 1) :
    c ≤ Cardinal.aleph0 ∨ c = Cardinal.continuum := by
  rcases morley with h | h
  · rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl (Cardinal.lt_aleph_one_iff.mp hlt)
    · have hcontinuum : (Cardinal.aleph 1 : Cardinal.{w}) ≤ Cardinal.continuum :=
        Cardinal.aleph_one_le_continuum
      rcases lt_or_eq_of_le hcontinuum with hlt | hch
      · exact (exclude hlt heq).elim
      · exact Or.inr (heq.trans hch)
  · exact Or.inr h

/-- Morley's bound for countable first-order theories, with symbols and model carriers in Type. -/
def H1 : Prop :=
  ∀ {L : FirstOrder.Language.{0,0}}, Countable L.Symbols → ∀ {T : L.Theory},
    numberOfCountableModels.{0,0,0} T ≤ Cardinal.aleph 1 ∨
      numberOfCountableModels.{0,0,0} T = Cardinal.continuum

/-- When the continuum exceeds ℵ₁, a complete theory cannot have exactly ℵ₁ countable models. -/
def H2 : Prop :=
  ∀ {L : FirstOrder.Language.{0,0}}, Countable L.Symbols → ∀ {T : L.Theory},
    T.IsComplete → Cardinal.aleph 1 < Cardinal.continuum.{1} →
      numberOfCountableModels.{0,0,0} T ≠ Cardinal.aleph 1

theorem main : H1 → H2 → type_of% @VaughtConjecture.vaught_conjecture := by
  intro morley exclude L hL T hT
  obtain ⟨_, hsmall, ⟨e⟩⟩ := exists_small_language L hL
  have hcomplete := onTheory_complete e hT
  have hdichotomy :=
    cardinal_dichotomy (morley hsmall (T := e.toLHom.onTheory T)) (exclude hsmall hcomplete)
  have hrename := lift_count_rename.{_,_,0,0,0} e T
  rcases hdichotomy with hle | heq
  · exact Or.inl (le_aleph0_of_lift_eq (lift_count_carrier T)
      (le_aleph0_of_lift_eq hrename hle))
  · exact Or.inr (eq_continuum_of_lift_eq (lift_count_carrier T)
      (eq_continuum_of_lift_eq hrename heq))

end OMA.R_VaughtConjecture_vaught_conjecture_R1
