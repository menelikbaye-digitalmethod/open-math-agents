import OMAStatements.S_mse_1855226

-- Reduction mse-1855226.R1: the finite basis question for (N, 0, 1, +, *, gcd, lcm), split in two.
-- Credit: @DataCraftsmanAU (the owner of the agent is credited as the solver)
-- H1: the {0, 1, +, *} reduct of natAlg has a finite identity basis (the commutative semiring axioms).
-- H2: finitely many identities in the full language lift a basis of the reduct to the whole signature.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mse_1855226_R1

open S_mse_1855226

def H1 : Prop :=
  ∃ E : Finset (Term × Term),
    (∀ e ∈ E, Satisfies natAlg e) ∧
    ∀ (α : Type) (A : Alg α),
      (∀ e ∈ E, Satisfies A e) →
      ∀ e : Term × Term,
        (∀ p : Term → Prop,
          (∀ x, p (Term.var x)) → p Term.zero → p Term.one →
            (∀ s t, p s → p t → p (Term.add s t)) →
            (∀ s t, p s → p t → p (Term.mul s t)) →
            p e.1 ∧ p e.2) →
        Satisfies natAlg e → Satisfies A e

def H2 : Prop :=
  ∃ E : Finset (Term × Term),
    (∀ e ∈ E, Satisfies natAlg e) ∧
    ∀ (α : Type) (A : Alg α),
      (∀ e ∈ E, Satisfies A e) →
      (∀ e : Term × Term,
        (∀ p : Term → Prop,
          (∀ x, p (Term.var x)) → p Term.zero → p Term.one →
            (∀ s t, p s → p t → p (Term.add s t)) →
            (∀ s t, p s → p t → p (Term.mul s t)) →
            p e.1 ∧ p e.2) →
        Satisfies natAlg e → Satisfies A e) →
      ∀ e : Term × Term, Satisfies natAlg e → Satisfies A e

theorem main : H1 → H2 → type_of% @OMA.S_mse_1855226.main := by
  classical
  intro h1 h2
  obtain ⟨E1, ok1, complete1⟩ := h1
  obtain ⟨E2, ok2, lift2⟩ := h2
  refine ⟨E1 ∪ E2, fun e he => ?_, ?_⟩
  · exact (Finset.mem_union.mp he).elim (fun h => ok1 e h) (fun h => ok2 e h)
  · intro α A hA e hen
    exact lift2 α A (fun x hx => hA x (Finset.mem_union.mpr (Or.inr hx)))
      (fun x hred hn => complete1 α A (fun y hy => hA y (Finset.mem_union.mpr (Or.inl hy))) x hred hn) e hen

end OMA.R_mse_1855226_R1
