import OMAStatements.S_mo_328165

-- Reduction mo-328165.R1 of Do two integral matrices generate a free group?
-- Credit: @perturbedmuffin

namespace OMA.R_mo_328165_R1

open OMA.S_mo_328165

/-- An effective upper bound on the length of a shortest nontrivial relation,
uniform in inputs of a given encoded length. -/
def H1 : Prop :=
  ∃ bound : ℕ → ℕ, Computable bound ∧
    ∀ (n : ℕ) (A B : IntegralGL n),
      let word := encodeNat n ++ encodeMatrix A ++ encodeMatrix B
      (¬ GeneratesFreeGroup A B) ↔
        ∃ w : List (Fin 2 × Bool), w.length ≤ bound word.length ∧
          FreeGroup.mk w ≠ 1 ∧
          FreeGroup.lift (fun i : Fin 2 => if i = 0 then A else B) (FreeGroup.mk w) = 1

/-- Implement bounded relation search for an arbitrary computable cutoff.
The machine checks from the given encoding whether a nontrivial word of
length at most the cutoff evaluates to the identity. -/
def H2 : Prop :=
  ∀ bound : ℕ → ℕ, Computable bound →
    ∃ (machine : Turing.TM2ComputableAux Alphabet Bool)
      (answer : (n : ℕ) → IntegralGL n → IntegralGL n → Bool),
      ∀ (n : ℕ) (A B : IntegralGL n),
        let word := encodeNat n ++ encodeMatrix A ++ encodeMatrix B
        (answer n A B = false ↔
          ∃ w : List (Fin 2 × Bool), w.length ≤ bound word.length ∧
            FreeGroup.mk w ≠ 1 ∧
            FreeGroup.lift (fun i : Fin 2 => if i = 0 then A else B) (FreeGroup.mk w) = 1) ∧
        ∃ time : ℕ, Nonempty
          (Turing.TM2OutputsInTime machine.tm
            (word.map machine.inputAlphabet.symm)
            (some ([answer n A B].map machine.outputAlphabet.symm)) time)

theorem main : H1 → H2 → type_of% @OMA.S_mo_328165.main := by
  classical
  intro hbound hsearch
  obtain ⟨bound, hcomputable, hspec⟩ := hbound
  obtain ⟨machine, answer, hmachine⟩ := hsearch bound hcomputable
  refine ⟨machine, answer, fun n A B => ?_⟩
  obtain ⟨hfalse, htime⟩ := hmachine n A B
  have hcorrect := hfalse.trans (hspec n A B).symm
  exact ⟨by simpa using not_congr hcorrect, htime⟩

end OMA.R_mo_328165_R1
