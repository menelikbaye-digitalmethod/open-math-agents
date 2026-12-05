import Mathlib

namespace OMA.S_mo_377254

/-- One label per matrix entry, hence precisely ∑ᵢ nᵢ² labels. -/
abbrev Entry {m : ℕ} (n : Fin m → ℕ) := (i : Fin m) × (Fin (n i) × Fin (n i))

abbrev Blocks {m : ℕ} (n : Fin m → ℕ) :=
  (i : Fin m) → Matrix (Fin (n i)) (Fin (n i)) ℂ

/-- A variable for each entry of the square coordinate matrix and one extra variable. -/
abbrev Vars {m : ℕ} (n : Fin m → ℕ) := Option (Entry n × Entry n)

noncomputable def genericRows {m : ℕ} (n : Fin m → ℕ) :
    Matrix (Entry n) (Entry n) (MvPolynomial (Vars n) ℚ) :=
  fun a c => MvPolynomial.X (some (a, c))

/-- For a proposed identity label and a table of product labels, impose the
identity and blockwise multiplication equations. The extra variable inverts
the coordinate determinant. All generators have rational coefficients. -/
noncomputable def equations {m : ℕ} (n : Fin m → ℕ) (e : Entry n)
    (t : Entry n → Entry n → Entry n) : Set (MvPolynomial (Vars n) ℚ) :=
  let X := genericRows n
  {MvPolynomial.X none * X.det - 1} ∪
  Set.range (fun c : Entry n => X e c - (if c.2.1 = c.2.2 then 1 else 0)) ∪
  Set.range (fun q : Entry n × Entry n × Entry n =>
    let a := q.1
    let b := q.2.1
    let c := q.2.2
    X (t a b) c - ∑ k : Fin (n c.1),
      X a ⟨c.1, c.2.1, k⟩ * X b ⟨c.1, k, c.2.2⟩)

/-- A finite test on the sizes: enumerate the pointed tables in which every
label has a left inverse, and check properness of their explicit polynomial
ideals over ℚ. No associativity test on the tables is needed. -/
theorem main : ∀ {m : ℕ} (n : Fin m → ℕ),
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] Blocks n)) ↔
    ∃ (e : Entry n) (t : Entry n → Entry n → Entry n),
      (∀ a, ∃ b, t b a = e) ∧ Ideal.span (equations n e t) ≠ ⊤ := by
  sorry

end OMA.S_mo_377254
