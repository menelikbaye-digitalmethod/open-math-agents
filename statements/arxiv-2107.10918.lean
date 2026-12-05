import Mathlib

/-!
# Independence of the first vector in a plane stabilizer symbol

Avner Ash and Dan Yasaki, *Cohomology of congruence subgroups of SL₃(ℤ), Steinberg
modules, and real quadratic fields*, Lemma 5.9.
https://arxiv.org/abs/2107.10918

Use the modular-symbol presentation of rational Steinberg coinvariants. If a group
element preserves a rational plane and acts by a sign on a vector outside it, the
symbol formed by a nonzero vector of the plane and its translate is independent of
the choice of that vector.
-/

namespace OMA.S_arxiv_2107_10918

abbrev Vectors := Fin 3 → ℚ
abbrev Triples := Fin 3 → Vectors
abbrev IntegralSL := Matrix.SpecialLinearGroup (Fin 3) ℤ
abbrev SymbolSpace := Triples →₀ ℚ

def actVector (g : IntegralSL) (v : Vectors) : Vectors :=
  Matrix.mulVec (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) g)) v

noncomputable def generator (v : Triples) : SymbolSpace := Finsupp.single v 1

inductive Relation (Γ : Subgroup IntegralSL) : SymbolSpace → Prop
  | dependent (v : Triples) (h : ¬ LinearIndependent ℚ v) : Relation Γ (generator v)
  | scale (v : Triples) (i : Fin 3) (r : ℚ) (h : r ≠ 0) :
      Relation Γ (generator v - generator (Function.update v i (r • v i)))
  | swapFirst (x y z : Vectors) : Relation Γ (generator ![x, y, z] + generator ![y, x, z])
  | swapLast (x y z : Vectors) : Relation Γ (generator ![x, y, z] + generator ![x, z, y])
  | pass (x y z w : Vectors) (h : w ≠ 0) :
      Relation Γ (generator ![x, y, z] -
        (generator ![w, y, z] + generator ![x, w, z] + generator ![x, y, w]))
  | orbit (v : Triples) (g : Γ) :
      Relation Γ (generator (actVector g ∘ v) - generator v)

noncomputable def relations (Γ : Subgroup IntegralSL) : Submodule ℚ SymbolSpace :=
  Submodule.span ℚ {r | Relation Γ r}

noncomputable def symbol (Γ : Subgroup IntegralSL) (x y z : Vectors) :=
  (relations Γ).mkQ (generator ![x, y, z])

theorem main : ∀ (Γ : Subgroup IntegralSL) [Γ.FiniteIndex] (x y z : Vectors),
    x ≠ 0 → y ≠ 0 → z ≠ 0 → ∀ (P : Submodule ℚ Vectors),
    Module.finrank ℚ P = 2 → x ∈ P → y ∈ P → z ∉ P →
    ∀ (g : Γ), Set.image (actVector g) (P : Set Vectors) = P →
    (actVector g z = z ∨ actVector g z = -z) →
    symbol Γ x (actVector g x) z = symbol Γ y (actVector g y) z := by
  sorry

end OMA.S_arxiv_2107_10918
