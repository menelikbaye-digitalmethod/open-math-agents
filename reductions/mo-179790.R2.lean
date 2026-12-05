import OMAStatements.S_mo_179790

-- Reduction mo-179790.R2 of Is the fixed point property for posets preserved by products?
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_179790_R2

/-- Roddy's theorem (M. Roddy, Fixed points and products, Order 11 (1994) 11-14; restated as known in
Roddy, Fixed points and products: width 3, Order 19 (2002)): if `P` is finite and `P`, `Q` have the
fixed point property, so does `P × Q`. A known result that still needs a Lean proof. -/
def H1 : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], Finite P →
    OMA.S_mo_179790.FPP P → OMA.S_mo_179790.FPP Q → OMA.S_mo_179790.FPP (P × Q)

/-- The open core: both factors infinite, and neither carries a monotone fixed point operator
`Φ : (X →o X) →o X` with `k (Φ k) = Φ k` for every `k`. With such an operator on one factor, `main`
below proves the product property (Bekić's argument, as in Duffus and Sauer 1980). That case covers,
for example, every chain-complete factor with a least element, through the least fixed point. -/
def H2 : Prop :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], Infinite P → Infinite Q →
    OMA.S_mo_179790.FPP P → OMA.S_mo_179790.FPP Q →
    (¬ ∃ Φ : (P →o P) →o P, ∀ k : P →o P, k (Φ k) = Φ k) →
    (¬ ∃ Φ : (Q →o Q) →o Q, ∀ k : Q →o Q, k (Φ k) = Φ k) →
    OMA.S_mo_179790.FPP (P × Q)

/-- The fixed point property transfers along an order isomorphism. -/
lemma fpp_of_iso {α β : Type} [PartialOrder α] [PartialOrder β] (e : α ≃o β)
    (h : OMA.S_mo_179790.FPP α) : OMA.S_mo_179790.FPP β := by
  intro f
  let g : α →o α :=
    ⟨fun a => e.symm (f (e a)), fun a b hab => e.symm.monotone (f.monotone (e.monotone hab))⟩
  obtain ⟨x, hx⟩ := h g
  refine ⟨e x, ?_⟩
  have hx' : e.symm (f (e x)) = x := hx
  calc f (e x) = e (e.symm (f (e x))) := (e.apply_symm_apply _).symm
    _ = e x := by rw [hx']

/-- Bekić's argument: if `P` has the fixed point property and `Q` has a monotone fixed point operator,
then `P × Q` has the fixed point property. For `h : P × Q →o P × Q` put `F x = Φ (y ↦ (h (x, y)).2)`,
which is monotone in `x`. A fixed point `x₀` of `x ↦ (h (x, F x)).1` gives the fixed point `(x₀, F x₀)`. -/
lemma fpp_prod_of_op {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (hP : OMA.S_mo_179790.FPP P)
    (hQ : ∃ Φ : (Q →o Q) →o Q, ∀ k : Q →o Q, k (Φ k) = Φ k) :
    OMA.S_mo_179790.FPP (P × Q) := by
  obtain ⟨Φ, hΦ⟩ := hQ
  intro h
  let K : P →o (Q →o Q) :=
    { toFun := fun x =>
        ⟨fun y => (h (x, y)).2, fun y y' hy =>
          (Prod.le_def.mp (h.monotone (show (x, y) ≤ (x, y') from ⟨le_rfl, hy⟩))).2⟩
      monotone' := fun x x' hx => OrderHom.le_def.mpr fun y =>
        (Prod.le_def.mp (h.monotone (show (x, y) ≤ (x', y) from ⟨hx, le_rfl⟩))).2 }
  let F : P →o Q := Φ.comp K
  let g : P →o P :=
    { toFun := fun x => (h (x, F x)).1
      monotone' := fun x x' hx =>
        (Prod.le_def.mp (h.monotone (show (x, F x) ≤ (x', F x') from ⟨hx, F.monotone hx⟩))).1 }
  obtain ⟨x₀, hx₀⟩ := hP g
  refine ⟨(x₀, F x₀), ?_⟩
  have h₁ : (h (x₀, F x₀)).1 = x₀ := hx₀
  have h₂ : (h (x₀, F x₀)).2 = F x₀ := hΦ (K x₀)
  exact Prod.ext h₁ h₂

/-- `main` proves the case where either factor has a monotone fixed point operator, uses `H1` when
either factor is finite (by the symmetry `P × Q ≃o Q × P`), and `H2` otherwise. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_179790.main := by
  intro h1 h2 P Q _ _ hP hQ
  by_cases hQs : ∃ Φ : (Q →o Q) →o Q, ∀ k : Q →o Q, k (Φ k) = Φ k
  · exact fpp_prod_of_op hP hQs
  by_cases hPs : ∃ Φ : (P →o P) →o P, ∀ k : P →o P, k (Φ k) = Φ k
  · exact fpp_of_iso (OrderIso.prodComm) (fpp_prod_of_op hQ hPs)
  by_cases hPf : Finite P
  · exact h1 P Q hPf hP hQ
  by_cases hQf : Finite Q
  · exact fpp_of_iso (OrderIso.prodComm) (h1 Q P hQf hQ hP)
  exact h2 P Q (not_finite_iff_infinite.mp hPf) (not_finite_iff_infinite.mp hQf) hP hQ hPs hQs

end OMA.R_mo_179790_R2
