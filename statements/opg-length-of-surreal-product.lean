import Mathlib

namespace OMA.S_opg_length_of_surreal_product

universe u

open scoped Ordinal

/-- A surreal in its unique sign expansion. -/
structure Surreal where
  len : Ordinal.{u}
  signs : {i : Ordinal.{u} // i < len} → Bool

noncomputable def digit (x : Surreal.{u}) (i : Ordinal.{u}) : ℤ :=
  if h : i < x.len then
    if x.signs ⟨i, h⟩ then 1 else -1
  else 0

/-- At the first disagreement, a missing digit lies between minus and plus. -/
def Less (x y : Surreal.{u}) : Prop :=
  ∃ i : Ordinal.{u}, (∀ j < i, digit x j = digit y j) ∧ digit x i < digit y i

def IsPrefix (x y : Surreal.{u}) : Prop :=
  x.len < y.len ∧ ∀ i < x.len, digit x i = digit y i

abbrev Left (x : Surreal.{u}) := {y : Surreal.{u} // IsPrefix y x ∧ Less y x}
abbrev Right (x : Surreal.{u}) := {y : Surreal.{u} // IsPrefix y x ∧ Less x y}

def Between (L R : Set Surreal.{u}) (x : Surreal.{u}) : Prop :=
  (∀ l ∈ L, Less l x) ∧ ∀ r ∈ R, Less x r

/-- The shortest separator of the left and right options of a Conway cut. -/
noncomputable def simplest (L R : Set Surreal.{u}) : Surreal.{u} := by
  classical
  exact if h : ∃ x, Between L R x ∧ ∀ y, Between L R y → x.len ≤ y.len then
    Classical.choose h
  else
    ⟨0, fun _ => false⟩

def negate (x : Surreal.{u}) : Surreal.{u} :=
  ⟨x.len, fun i => !(x.signs i)⟩

noncomputable def add (x y : Surreal.{u}) : Surreal.{u} :=
  simplest
    {z | (∃ a : Left x, z = add a.val y) ∨ (∃ b : Left y, z = add x b.val)}
    {z | (∃ a : Right x, z = add a.val y) ∨ (∃ b : Right y, z = add x b.val)}
termination_by (x.len, y.len)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.left _ _ a.property.1.1
    | exact Prod.Lex.right _ b.property.1.1

noncomputable def mul (x y : Surreal.{u}) : Surreal.{u} :=
  simplest
    {z | (∃ (a : Left x) (b : Left y), z =
        add (add (mul a.val y) (mul x b.val)) (negate (mul a.val b.val))) ∨
      (∃ (a : Right x) (b : Right y), z =
        add (add (mul a.val y) (mul x b.val)) (negate (mul a.val b.val)))}
    {z | (∃ (a : Left x) (b : Right y), z =
        add (add (mul a.val y) (mul x b.val)) (negate (mul a.val b.val))) ∨
      (∃ (a : Right x) (b : Left y), z =
        add (add (mul a.val y) (mul x b.val)) (negate (mul a.val b.val)))}
termination_by (x.len, y.len)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.left _ _ a.property.1.1
    | exact Prod.Lex.right _ b.property.1.1

/-- Evaluate a list of Cantor monomials after sorting their exponents. -/
noncomputable def fromCantorTerms (terms : List (Ordinal.{u} × Ordinal.{u})) :
    Ordinal.{u} :=
  (terms.mergeSort (fun a b => decide (b.1 ≤ a.1))).foldl
    (fun a t => a + (ω : Ordinal.{u}) ^ t.1 * t.2) 0

noncomputable def naturalSum (a b : Ordinal.{u}) : Ordinal.{u} :=
  fromCantorTerms (Ordinal.CNF ω a ++ Ordinal.CNF ω b)

/-- The Hessenberg product multiplies the Cantor polynomials using natural sums of exponents. -/
noncomputable def naturalProduct (a b : Ordinal.{u}) : Ordinal.{u} :=
  fromCantorTerms ((Ordinal.CNF ω a).flatMap fun s =>
    (Ordinal.CNF ω b).map fun t => (naturalSum s.1 t.1, s.2 * t.2))

theorem main : ∀ x y : Surreal.{u}, (mul x y).len ≤ naturalProduct x.len y.len := by
  sorry

end OMA.S_opg_length_of_surreal_product
