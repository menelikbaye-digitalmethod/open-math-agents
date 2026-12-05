import Mathlib

namespace OMA.S_mo_402224

open RootPairing

variable {ι V N : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℚ N]
variable (P : RootPairing ι ℚ V N)

/-- The fixed Weyl elements commute with the action of the original involution on roots.
The Weyl group acts faithfully on the roots because they span the root space. -/
noncomputable def fixedWeylGroup (τ : P.Aut) : Subgroup (Equiv.Perm ι) :=
  P.weylGroupToPerm.range ⊓ Subgroup.centralizer {τ.indexEquiv}

/-- An involution has simple-root orbits of the form {i, σ i}, including singletons. -/
def Orbit (b : P.Base) (σ : Equiv.Perm ι) [DecidableEq ι] :=
  Set.range (fun i : b.support ↦ ({i.val, σ i.val} : Finset ι))

/-- Pairs the sum of the roots in one orbit with the sum of the coroots in another. -/
def orbitPairing (I J : Finset ι) : ℚ :=
  ∑ i ∈ I, ∑ j ∈ J, P.pairing i j

/-- The product of the two folded Cartan integers determines the Coxeter exponent.
Normalizing the orbit sums to diagonal Cartan entry two also handles adjacent vertices
in the same orbit. -/
def foldedExponent (I J : Finset ι) : ℕ :=
  let p := orbitPairing P
  let c := 4 * (p I J * p J I) / (p I I * p J J)
  if c = 0 then 2 else if c = 1 then 3 else if c = 2 then 4 else if c = 3 then 6 else 0

/-- The Coxeter matrix of the folded diagram is indexed by the orbits of simple roots. -/
noncomputable def foldedMatrix [DecidableEq ι] (b : P.Base) (σ : Equiv.Perm ι) :
    CoxeterMatrix (Orbit P b σ) := by
  classical
  let m (i j : Orbit P b σ) := if i = j then 1 else foldedExponent P i.val j.val
  exact {
    M := m
    isSymm := by
      ext i j
      change m j i = m i j
      by_cases h : i = j
      · subst j
        rfl
      · simp only [m, h, Ne.symm h, if_false, foldedExponent]
        rw [mul_comm (orbitPairing P j.val i.val) (orbitPairing P i.val j.val),
          mul_comm (orbitPairing P j.val j.val) (orbitPairing P i.val i.val)]
    diagonal := by simp [m]
    off_diagonal := by
      intro i j hij
      simp only [m, hij, if_false, foldedExponent]
      split_ifs <;> decide }

/-- MathOverflow 402224 asks whether the fixed points of an arbitrary involution τ
of a reduced rational root system form the Weyl group of its folded diagram.
The correcting Weyl element w is specified by the condition that wτ preserves the base.
The two actions can differ, as in S. Carmeli's counterexample in the source comments. -/
theorem main :
    ∀ (ι V N : Type) [Fintype ι] [DecidableEq ι]
      [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℚ N]
      (P : RootPairing ι ℚ V N) [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
      (b : P.Base) (τ : P.Aut), τ ^ 2 = 1 →
      ∀ w : P.weylGroup, b.support.map ((w.val * τ).indexEquiv.toEmbedding) = b.support →
        Nonempty (fixedWeylGroup P τ ≃* (foldedMatrix P b (w.val * τ).indexEquiv).Group) := by
  sorry

end OMA.S_mo_402224
