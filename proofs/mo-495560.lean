import OMAStatements.S_mo_495560

namespace OMA.S_mo_495560

open FirstOrder
open FirstOrder.Language

/-- The matrix is ∀ a, a = x → ((a = y → ⊤) → ¬ ∀ t, t ∈ a). -/
private abbrev witness : CyclicMatrix 0 :=
  .quantified .all
    (.binary .imp (.equal (.inr 0) (.inl (.inr 0)))
      (.binary .imp
        (.binary .imp (.equal (.inr 0) (.inl (.inr 1))) (.neg .falsum))
        (.neg (.quantified .all (.member (.inr 1) (.inr 0))))))

private abbrev xPosition : Occurrence witness := .inl true

private abbrev yPosition : Occurrence witness := .inr (.inl (.inl true))

private theorem witnessLabels :
    ∀ i : Occurrence witness,
      (freeLabel witness i = some (.inr 0) → i = xPosition) ∧
      (freeLabel witness i = some (.inr 1) → i = yPosition) := by
  have noFreeLabel (i : Occurrence witness) (label : freeLabel witness i = none) :
      (freeLabel witness i = some (.inr 0) → i = xPosition) ∧
      (freeLabel witness i = some (.inr 1) → i = yPosition) := by
    constructor <;> intro h <;> have impossible := label.symm.trans h <;> cases impossible
  intro i
  change Bool ⊕ ((Bool ⊕ Empty) ⊕ Fin 2) at i
  rcases i with i | ((i | i) | i)
  · cases i with
    | false => exact noFreeLabel _ rfl
    | true =>
      refine ⟨fun _ => rfl, fun h => ?_⟩
      have e : (0 : Fin 2) = 1 := Sum.inr.inj (Option.some.inj h)
      exact ((by decide : (0 : Fin 2) ≠ 1) e).elim
  · cases i with
    | false => exact noFreeLabel _ rfl
    | true =>
      refine ⟨fun h => ?_, fun _ => rfl⟩
      have e : (1 : Fin 2) = 0 := Sum.inr.inj (Option.some.inj h)
      exact ((by decide : (1 : Fin 2) ≠ 0) e).elim
  · exact i.elim
  · apply noFreeLabel
    fin_cases i <;> rfl

private def witnessTypes : Occurrence witness → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) Fin.val)

private theorem witnessStratifies : Stratifies witness Fin.elim0 witnessTypes := by
  refine ⟨1, ?_, ⟨?_, trivial⟩, ⟨0, ?_⟩⟩
  · exact ⟨rfl, trivial, rfl⟩
  · exact ⟨rfl, trivial, rfl⟩
  · change (∀ i : Fin 2, _) ∧ _
    rw [Fin.forall_fin_two]
    exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem witnessVariables : HasDistinguishedVariables witness :=
  ⟨⟨xPosition, rfl⟩, ⟨yPosition, rfl⟩⟩

private theorem witnessForcedTypes (σ : Occurrence witness → ℕ)
    (hσ : Stratifies witness Fin.elim0 σ) : σ xPosition = σ yPosition := by
  rcases hσ with ⟨_, hx, ⟨hy, _⟩, _⟩
  exact hx.2.2.symm.trans (hx.1.trans (hy.1.symm.trans hy.2.2))

private theorem witnessAdmissibleOcc : CyclicAdmissibleOcc witness := by
  refine ⟨witnessVariables, ⟨witnessTypes, witnessStratifies⟩, ?_⟩
  intro σ hσ i j hi hj
  rw [(witnessLabels i).1 hi, (witnessLabels j).2 hj]
  exact witnessForcedTypes σ hσ

private theorem witnessAdmissibleSym : CyclicAdmissibleSym witness := by
  refine ⟨witnessVariables, ⟨witnessTypes, fun _ => 1, witnessStratifies, ?_⟩, ?_⟩
  · intro i a hi
    rcases a with a | a
    · exact a.elim0
    · fin_cases a
      · rw [(witnessLabels i).1 hi]
        rfl
      · rw [(witnessLabels i).2 hi]
        rfl
  · intro σ types h
    rw [← h.2 xPosition _ rfl, ← h.2 yPosition _ rfl]
    exact witnessForcedTypes σ h.1

private def HoldsMembership {M : Type} [membershipLanguage.Structure M] (y x : M) : Prop :=
  Structure.RelMap (L := membershipLanguage) SetRelation.mem ![y, x]

private theorem realizeMember {M : Type} [membershipLanguage.Structure M] {α : Type} {n : ℕ}
    (left right : α ⊕ Fin n) (v : α → M) (xs : Fin n → M) :
    (member (urelements := false) left right).Realize v xs ↔
      HoldsMembership (Sum.elim v xs left) (Sum.elim v xs right) := by
  have evaluated :
      (fun i : Fin 2 => Sum.elim v xs (![left, right] i)) =
        ![Sum.elim v xs left, Sum.elim v xs right] := by
    funext i
    fin_cases i <;> rfl
  change Structure.RelMap (L := membershipLanguage) SetRelation.mem
      (fun i => Sum.elim v xs (![left, right] i)) ↔ _
  rw [evaluated, HoldsMembership]

private theorem realizeWitness {M : Type} [membershipLanguage.Structure M]
    (v : Fin 0 ⊕ Fin 2 → M) (xs : Fin 0 → M) :
    witness.toFormula.Realize v xs ↔ ¬ ∀ t : M, HoldsMembership t (v (.inr 0)) := by
  change
    (((Term.bdEqual (.var (.inr 0)) (.var (.inl (.inr 0)))).imp
      (((Term.bdEqual (.var (.inr 0)) (.var (.inl (.inr 1)))).imp ⊤).imp
        (member (urelements := false) (.inr 1) (.inr 0)).all.not)).all.Realize v xs) ↔ _
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_top, BoundedFormula.realize_bdEqual,
    realizeMember, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  change (∀ a : M, a = v (.inr 0) → (a = v (.inr 1) → True) →
    ¬ ∀ t : M, HoldsMembership t a) ↔ _
  exact ⟨fun h => h _ rfl (fun _ => trivial), fun h _ e _ => e.symm ▸ h⟩

private theorem noCyclicModel : ¬ cyclicTheory.IsSatisfiable := by
  rintro ⟨M⟩
  have h : M ⊨ cyclicSentence witness :=
    Theory.realize_sentence_of_mem (M := (M : Type)) (T := cyclicTheory)
      ⟨0, witness, ⟨witnessAdmissibleOcc, witnessAdmissibleSym⟩, rfl⟩
  change Formula.Realize (cyclicSentence witness) (default : Empty → M) at h
  rw [cyclicSentence, closeParameters, BoundedFormula.realize_alls] at h
  specialize h (Fin.elim0 : Fin 0 → M)
  rw [BoundedFormula.realize_relabel, BoundedFormula.realize_ex] at h
  obtain ⟨x, hx⟩ := h
  rw [BoundedFormula.realize_all] at hx
  have toggle (y : M) : HoldsMembership y x ↔ ¬ ∀ t : M, HoldsMembership t x := by
    specialize hx y
    rw [BoundedFormula.realize_iff, realizeMember, BoundedFormula.realize_relabel,
      realizeWitness] at hx
    exact hx
  have notUniversal (universal : ∀ t : M, HoldsMembership t x) : False :=
    (toggle x).mp (universal x) universal
  exact notUniversal (fun t => (toggle t).mpr notUniversal)

private theorem commonSubset (reading : StratificationReading) :
    cyclicTheory ⊆ cyclicTheoryFor reading := by
  rintro s ⟨p, φ, ⟨hOcc, hSym⟩, rfl⟩
  refine ⟨p, φ, ?_, rfl⟩
  cases reading
  · exact hOcc
  · exact hSym

end OMA.S_mo_495560

open OMA.S_mo_495560 FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_495560.main := by
  intro reading
  have noModel : ¬ (cyclicTheoryFor reading).IsSatisfiable :=
    fun h => noCyclicModel (h.mono (commonSubset reading))
  refine ⟨noModel, ?_, ?_⟩
  · intro h
    exact noModel (h.mono Set.subset_union_right)
  · intro h
    exact noModel
      (Theory.isSatisfiable_of_isSatisfiable_onTheory intoNFU (h.mono Set.subset_union_right))
