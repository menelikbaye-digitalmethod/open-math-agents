import Mathlib

/-!
# Sum of products of irreducible characters of the symmetric group over a subgroup

Source: https://mathoverflow.net/questions/352373

For complex irreducible characters of the symmetric group on $m$ letters, the question
asks how to evaluate the sum of $χ_μ(πσ) χ_ν(πτ)$ over permutations $π$ of the first
$n$ letters, for arbitrary $σ,τ$ in the larger group.

The answer in `main` compresses the tensor product of the two representation matrices
to the subspace fixed by the diagonal action of the smaller group. The sum equals
$n!$ times the trace of the compression. The projection used in the compression is
specified by linear equations for transpositions.

Formalization notes:
* `Fin m` labels the letters. `initialPerm h` acts by the given permutation on
  `Fin n` and by the identity on the remaining `m - n` letters.
* The irreducible representations are quantified directly, so partitions are needed
  only as labels in the question. Their characters are traces as in Mathlib.
* The projection takes values in the fixed subspace. It is the identity there and
  is unchanged by precomposing with any transposition. These equations specify it
  uniquely. The endomorphism being traced includes the fixed subspace into the
  tensor product, applies the two given matrices on their respective factors, and
  projects back.
-/

namespace OMA.S_mo_352373

open scoped TensorProduct

/-- The copy of the smaller symmetric group fixing the last `m - n` letters. -/
def initialPerm {n m : ℕ} (h : n ≤ m) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m) :=
  let e : Fin n ⊕ Fin (m - n) ≃ Fin m :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le h)).toEquiv
  e.permCongrHom.toMonoidHom.comp
    { toFun := fun π => Equiv.sumCongr π 1
      map_one' := Equiv.Perm.sumCongr_one
      map_mul' := by
        intro π τ
        simpa only [one_mul] using (Equiv.Perm.sumCongr_mul π (1 : Equiv.Perm (Fin (m - n))) τ 1).symm }

theorem main : ∀ (m n : ℕ) (h : n ≤ m)
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (Equiv.Perm (Fin m)) V)
    (η : Representation ℂ (Equiv.Perm (Fin m)) W)
    [ρ.IsIrreducible] [η.IsIrreducible],
    let R : Representation ℂ (Equiv.Perm (Fin n)) (V ⊗[ℂ] W) :=
      (ρ.tprod η).comp (initialPerm h)
    ∃! p : V ⊗[ℂ] W →ₗ[ℂ] R.invariants,
      (∀ x : R.invariants, p x = x) ∧
      (∀ (i j : Fin n) (x : V ⊗[ℂ] W), p (R (Equiv.swap i j) x) = p x) ∧
      ∀ σ τ : Equiv.Perm (Fin m),
        ∑ π : Equiv.Perm (Fin n),
          ρ.character (initialPerm h π * σ) * η.character (initialPerm h π * τ) =
        (n.factorial : ℂ) * LinearMap.trace ℂ R.invariants
          (p.comp ((TensorProduct.map (ρ σ) (η τ)).comp R.invariants.subtype)) := by
  sorry

end OMA.S_mo_352373
