import OMAStatements.S_mo_474446

open FirstOrder Language OMA.S_mo_474446
open FirstOrder.Ring

namespace OMA.X_mo_474446

private abbrev Extended := Language.ring.sum unaryLang

private abbrev ringInclusion : Language.ring →ᴸ Extended := LHom.sumInl

private def fieldAxioms : Fin 9 → FirstOrder.Field.FieldAxiom :=
  ![.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc, .mulComm, .oneMul,
    .existsInv, .leftDistrib, .existsPairNE]

private lemma fieldAxioms_surjective : Function.Surjective fieldAxioms := by
  intro ax
  cases ax
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩

private noncomputable def fieldClause : Extended.Sentence :=
  Formula.iInf (fun i : Fin 9 => ringInclusion.onSentence (fieldAxioms i).toSentence)

private def marked {n : ℕ} (t : Language.ring.Term (Empty ⊕ Fin n)) :
    Extended.BoundedFormula Empty n :=
  .rel (Sum.inr UnaryRel.r) (fun _ => ringInclusion.onTerm t)

private def variableTerm : Language.ring.Term (Empty ⊕ Fin 1) := .var (.inr 0)

private def characteristicClause : Extended.Sentence :=
  marked 1 ⊓ (marked 0).not ⊓ ((marked variableTerm).imp (marked (variableTerm + 1))).all

private theorem realize_field {K : Type} [Language.ring.Structure K] (S : Set K) :
    letI : unaryLang.Structure K := setStructure S
    K ⊨ fieldClause ↔ (Theory.field : Language.ring.Theory).Model K := by
  letI : unaryLang.Structure K := setStructure S
  have h : K ⊨ fieldClause ↔ ∀ i : Fin 9, K ⊨ (fieldAxioms i).toSentence := by
    unfold fieldClause Sentence.Realize
    simp only [Formula.realize_iInf]
    exact forall_congr' fun i => LHom.realize_onSentence K ringInclusion _
  rw [h, Theory.model_iff, Theory.field]
  simp only [Set.forall_mem_range]
  exact (fieldAxioms_surjective.forall (p := fun ax => K ⊨ ax.toSentence)).symm

private theorem realize_char {K : Type} [Field K]
    [CompatibleRing K] (S : Set K) :
    letI : unaryLang.Structure K := setStructure S
    K ⊨ characteristicClause ↔ 1 ∈ S ∧ 0 ∉ S ∧ ∀ x ∈ S, x + 1 ∈ S := by
  letI : unaryLang.Structure K := setStructure S
  have hm {n : ℕ} (t : Language.ring.Term (Empty ⊕ Fin n))
      (v : Empty → K) (xs : Fin n → K) :
      (marked t).Realize v xs ↔ t.realize (Sum.elim v xs) ∈ S := by
    change (ringInclusion.onTerm t).realize (Sum.elim v xs) ∈ S ↔ _
    rw [LHom.realize_onTerm]
  unfold characteristicClause Sentence.Realize Formula.Realize
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, hm, variableTerm,
    realize_one, realize_zero, realize_add, Term.realize_var, Sum.elim_inr, Fin.snoc_zero]
  tauto

end OMA.X_mo_474446

open OMA.X_mo_474446

theorem OMA.solution : type_of% @OMA.S_mo_474446.main := by
  refine ⟨fieldClause ⊓ characteristicClause, ?_⟩
  intro K _
  constructor
  · rintro ⟨S, hS⟩
    letI : unaryLang.Structure K := setStructure S
    obtain ⟨hf, hc⟩ := (Sentence.realize_inf K).mp hS
    letI : Theory.field.Model K := (realize_field S).mp hf
    letI : Field K := FirstOrder.Field.fieldOfModelField K
    letI : CompatibleRing K := FirstOrder.Field.compatibleRingOfModelField K
    obtain ⟨hone, hz, hs⟩ := (realize_char S).mp hc
    have hpos (n : ℕ) : (((n+1 : ℕ) : K)) ∈ S := by
      induction n with
      | zero => simpa using hone
      | succ n ih => simpa only [Nat.cast_succ] using hs _ ih
    letI : CharZero K := (CharZero.charZero_iff_forall_prime_ne_zero K).mpr (by
      intro p hp h
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      exact hz (h ▸ hpos n))
    infer_instance
  · intro h
    letI : (Theory.fieldOfChar 0).Model K := h
    letI : Theory.field.Model K := (Theory.model_union_iff.mp h).1
    letI : Field K := FirstOrder.Field.fieldOfModelField K
    letI : CompatibleRing K := FirstOrder.Field.compatibleRingOfModelField K
    letI : CharP K 0 := FirstOrder.Field.charP_of_model_fieldOfChar 0 K
    letI : CharZero K := CharP.charP_to_charZero K
    let S : Set K := Set.range fun n : ℕ => (((n+1 : ℕ) : K))
    letI : unaryLang.Structure K := setStructure S
    refine ⟨S, (Sentence.realize_inf K).mpr ⟨(realize_field S).mpr inferInstance,
      (realize_char S).mpr ?_⟩⟩
    refine ⟨⟨0, by norm_num⟩, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hn
    · rintro _ ⟨n, rfl⟩
      exact ⟨n+1, by simp only [Nat.cast_add, Nat.cast_one]⟩
