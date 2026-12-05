import Mathlib

namespace OMA.S_mo_333036

open Matrix NumberField
open scoped Pointwise

noncomputable section

abbrev SL (n : ℕ) (K : Type*) [Field K] := SpecialLinearGroup (Fin n) K

/-- A field coefficient is given by its rational coordinates. A move is a row
addition or a determinant-one diagonal change of coordinates. -/
abbrev Move (n d : ℕ) :=
  (Fin n × Fin n × (Fin d → ℚ)) ⊕ (Fin n → Fin d → ℚ)

variable {n d r : ℕ} {K : Type*} [Field K] [CharZero K]

def moveMatrix (a : Module.Basis (Fin d) ℚ K)
    (s : Move n d) : SL n K := by
  classical
  cases s with
  | inl s =>
    exact if h : s.1 ≠ s.2.1 then
      SpecialLinearGroup.transvection h (a.equivFun.symm s.2.2) else 1
  | inr s =>
    let D := diagonal (fun i => a.equivFun.symm (s i))
    exact if h : D.det = 1 then ⟨D, h⟩ else 1


def wordMatrix (a : Module.Basis (Fin d) ℚ K) (w : List (Move n d)) : SL n K :=
  (w.map (moveMatrix a)).prod

/-- Code zero is reserved for the empty word. -/
def wordAt (n d : ℕ) : ℕ → List (Move n d)
  | 0 => []
  | k + 1 => (Encodable.decode (α := List (Move n d)) k).getD []

/-- In the rational basis underlying the additive lattice, check the
denominators of the entries of the change-of-basis matrix. -/
def integralEntries (b : Module.Basis (Fin r) ℚ (Fin n → K)) (g : SL n K) : Prop :=
  ∀ i j : Fin r, (b.repr (g • b i) j).den = 1

/-- The two inclusions needed for equality of the translated lattices. -/
def sameLattice (b : Module.Basis (Fin r) ℚ (Fin n → K)) (g h : SL n K) : Prop :=
  integralEntries b (g⁻¹ * h) ∧ integralEntries b (h⁻¹ * g)

instance (b : Module.Basis (Fin r) ℚ (Fin n → K)) (g h : SL n K) :
    Decidable (sameLattice b g h) := by
  unfold sameLattice integralEntries
  infer_instance

/-- The first word giving the same translated lattice. The search terminates
at or before the code of the input word plus one. -/
def representative (a : Module.Basis (Fin d) ℚ K)
    (b : Module.Basis (Fin r) ℚ (Fin n → K)) (w : List (Move n d)) : SL n K :=
  wordMatrix a (wordAt n d (Nat.find (p := fun k =>
    sameLattice b (wordMatrix a (wordAt n d k)) (wordMatrix a w)) (by
      refine ⟨Encodable.encode w + 1, ?_⟩
      simp [wordAt, sameLattice, integralEntries, Module.Basis.repr_self, Finsupp.single_apply]
      all_goals intros; split <;> simp)))

/-- For each edge in the orbit of the lattice, transport its elementary or
diagonal move back to the original lattice using the two representatives. -/
def generators (a : Module.Basis (Fin d) ℚ K)
    (b : Module.Basis (Fin r) ℚ (Fin n → K)) : Set (SL n K) :=
  {g | ∃ (w : List (Move n d)) (s : Move n d),
    g = (representative a b (s :: w))⁻¹ * moveMatrix a s * representative a b w}

/-- After identifying its generic fiber with Kⁿ, a rank-n projective module
is a full ring-of-integers lattice M in Kⁿ. Its special linear group is
the stabilizer of M in SL(n,K). An integral basis of its additive lattice
always exists, and every such basis gives the explicit Schreier generators. -/
theorem main : ∀ (K : Type*) [Field K] [NumberField K] (n : ℕ)
    (M : Submodule (𝓞 K) (Fin n → K)) [M.IsLattice K],
    (∃ (r : ℕ) (b : Module.Basis (Fin r) ℚ (Fin n → K)),
      Submodule.span ℤ (Set.range b) = M.restrictScalars ℤ) ∧
    ∀ (d r : ℕ) (a : Module.Basis (Fin d) ℚ K)
      (b : Module.Basis (Fin r) ℚ (Fin n → K)),
      Submodule.span ℤ (Set.range b) = M.restrictScalars ℤ →
      Subgroup.closure (generators a b) =
        MulAction.stabilizer (SL n K) (M : Set (Fin n → K)) := by sorry

end

end OMA.S_mo_333036
