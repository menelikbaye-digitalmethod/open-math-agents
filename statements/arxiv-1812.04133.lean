import Mathlib

namespace OMA.S_arxiv_1812_04133

noncomputable section

abbrev RationalCurve := {W : WeierstrassCurve ℚ // W.IsElliptic}

local instance (E : RationalCurve) : E.val.IsElliptic := E.property

abbrev Closure := AlgebraicClosure ℚ

local instance : DecidableEq Closure := Classical.decEq Closure

abbrev GeometricPoint (E : RationalCurve) := (E.val.toAffine.baseChange Closure).Point

abbrev Torsion (E : RationalCurve) (m : ℕ) := {P : GeometricPoint E // m • P = 0}

/-- Every additive permutation of the torsion points is induced by a Galois automorphism. -/
def ModSurjective (E : RationalCurve) (m : ℕ) : Prop :=
  ∀ e : Equiv.Perm (Torsion E m),
    (∀ P Q R : Torsion E m, P.val + Q.val = R.val →
      (e P).val + (e Q).val = (e R).val) →
    ∃ σ : Closure ≃ₐ[ℚ] Closure, ∀ P : Torsion E m,
      WeierstrassCurve.Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom P.val = (e P).val

def HasSerreConstant (E : RationalCurve) (N : ℕ) : Prop :=
  0 < N ∧ ∀ p : ℕ, p.Prime →
    (N.factorization p = 0 ∧ ∀ k : ℕ, 0 < k → ModSurjective E (p ^ k)) ∨
    IsLeast {k : ℕ | 0 < k ∧ ¬ ModSurjective E (p ^ k)} (N.factorization p)

def cmInvariants : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
    -884736000, -147197952000, -262537412640768000}

def OccursAt (j : ℚ) (N : ℕ) : Prop :=
  j ∉ cmInvariants ∧ ∃ E : RationalCurve, E.val.j = j ∧ HasSerreConstant E N

def allConstants : Set ℕ :=
  {N | ∃ j : ℚ, OccursAt j N}

def frequentConstants : Set ℕ :=
  {N | Set.Infinite {j : ℚ | OccursAt j N}}

/-- Conjecture 12 of https://arxiv.org/abs/1812.04133. -/
theorem main :
    allConstants = frequentConstants ∪ ({17, 36, 37, 44, 60, 120, 168} : Set ℕ) := by
  sorry

end

end OMA.S_arxiv_1812_04133
