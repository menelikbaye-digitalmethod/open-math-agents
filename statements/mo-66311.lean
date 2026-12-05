import Mathlib

/-!
# Least symmetric group degrees for Schur character independence

Source: https://mathoverflow.net/questions/66311 (John Wiltshire-Gordon, 2011-05-28; CC BY-SA).
Credit: @Toolbloxindex

For each natural number $k$, the conjectured least $n$ making the characters of
$\mathbb{S}_{\lambda} V_n$ linearly independent is $k$ when $\lambda$ ranges over the
partitions of $k$, and $2k$ when $\lambda$ ranges over the partitions of all degrees up to $k$.
The question asks, “Are these patterns correct?”

Conventions: The indices $k$ and $n$ are natural numbers including zero. The group
$S_n$ is `Equiv.Perm (Fin n)` and $V_n$ is the full complex permutation representation
on the coordinate basis indexed by `Fin n`. Mathlib's `Nat.Partition` includes the empty
partition of zero. Its parts are sorted in nonincreasing order for the Jacobi–Trudi
character formula. The degree-$d$ symmetric-power trace counts fixed elements of
`Sym (Fin n) d`. Negative degrees in the determinant give zero, and the empty
determinant gives one. Characters are complex-valued functions on the group, with
complex linear independence expressed by `LinearIndependent` and least degrees by `IsLeast`.

Not stated here: nothing.
-/

namespace OMA.S_mo_66311

/-- The trace on the symmetric power of the permutation representation, extended by
zero to negative degrees for the Jacobi–Trudi formula. -/
def symmetricPowerCharacter {n : ℕ} (σ : Equiv.Perm (Fin n)) (degree : ℤ) : ℤ :=
  if degree < 0 then 0
  else ((Finset.univ : Finset (Sym (Fin n) degree.toNat)).filter
    (fun s => Sym.map σ s = s)).card

/-- The Schur functor character on a permutation, evaluated by the Jacobi–Trudi
formula on the eigenvalues of the permutation representation. -/
def schurCharacter {k n : ℕ} (shape : Nat.Partition k) (σ : Equiv.Perm (Fin n)) : ℤ :=
  let rows := shape.parts.sort (· ≥ ·)
  (Matrix.of fun (i j : Fin rows.length) =>
    symmetricPowerCharacter σ ((rows.get i : ℤ) - (i.val : ℤ) + (j.val : ℤ))).det

theorem main :
    ∀ k : ℕ,
      IsLeast {n : ℕ | LinearIndependent ℂ
        (fun (shape : Nat.Partition k) (σ : Equiv.Perm (Fin n)) =>
          (schurCharacter shape σ : ℂ))} k ∧
      IsLeast {n : ℕ | LinearIndependent ℂ
        (fun (shape : Σ d : Fin (k + 1), Nat.Partition (d : ℕ)) (σ : Equiv.Perm (Fin n)) =>
          (schurCharacter shape.2 σ : ℂ))} (2 * k) := by
  sorry

end OMA.S_mo_66311
