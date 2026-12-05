import OMAStatements.S_mo_334567

open OMA.S_mo_334567

private theorem transport {V P : Type} {a b : P → Type} (ends : P → V × V)
    (e : ∀ p, a p ≃ b p) (slots : ℕ) :
    feasible ends a slots → feasible ends b slots := by
  rintro ⟨f, hf⟩
  let g := Equiv.sigmaCongrRight (fun p => (e p).symm)
  refine ⟨fun x => f (g x), ?_⟩
  intro x y heq hends
  exact g.injective (hf (g x) (g y) heq hends)

theorem OMA.solution : type_of% @OMA.S_mo_334567.main := by
  classical
  intro V P _ _ ends E _ w r slots _
  let eqv (p : P) : (Σ e : E p, Fin (r * w p e)) ≃ Fin (r * ∑ e, w p e) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Finset.mul_sum])
  exact ⟨transport ends eqv slots, transport ends (fun p => (eqv p).symm) slots⟩
