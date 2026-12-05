import Mathlib

/-!
# Rank and determinant of a Schur functor

Source: https://mathoverflow.net/questions/459941.
We give the universal transition-matrix statement, over any field. For a partition
with row lengths λ the Schur module is the image of the antisymmetrization in
the columns followed by projection to the symmetric powers in the rows. This
construction uses no factorial denominators, including in positive characteristic.

The target of that map has the usual monomial coordinates for each symmetric
power. We allow all row multiplicities from 0 to the row length; impossible
multiplicities just give extra zero rows. The tensor basis on the source is
indexed by fillings of all boxes. Its change of coordinates under A is tensor A.

The determinant of a map on an R-dimensional image is its scalar on the top
exterior power. In coordinates the equality on that exterior power says exactly
that every R-row, R-column minor changes by this scalar. Applying the formula to
bundle transition matrices gives det(Sλ E) ≅ (det E)^k and deg(Sλ E) = k deg(E)
for every fixed polarization. On the Grassmannian, det(Uᵛ) is the Plücker bundle.
-/

namespace OMA.S_mo_459941

noncomputable section

abbrev Box {s : ℕ} (lam : Fin s → ℕ) := (i : Fin s) × Fin (lam i)
abbrev Word {s : ℕ} (lam : Fin s → ℕ) (r : ℕ) := Box lam → Fin r
abbrev RowCount {s : ℕ} (lam : Fin s → ℕ) (r : ℕ) :=
  (i : Fin s) → Fin r → Fin (lam i + 1)

/-- The monomial in the row symmetric powers associated to a tensor basis word. -/
def rowCount {s r : ℕ} {lam : Fin s → ℕ} (w : Word lam r) : RowCount lam r :=
  fun i a => ⟨(Finset.univ.filter (fun j : Fin (lam i) => w ⟨i,j⟩ = a)).card, by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin (lam i)))
      (fun j => w ⟨i,j⟩ = a)
    simpa using Nat.lt_succ_of_le this⟩

/-- Antisymmetrize in the columns, then multiply within each row. -/
def schurMap (K : Type*) [CommRing K] {s : ℕ} (lam : Fin s → ℕ) (r : ℕ) :
    Matrix (RowCount lam r) (Word lam r) K := fun u w =>
  ∑ p : Equiv.Perm (Box lam),
    if (∀ b : Box lam, (p b).2.val = b.2.val) ∧ rowCount (w ∘ p) = u
    then ((Equiv.Perm.sign p : ℤ) : K) else 0

def tensor {K : Type*} [CommRing K] {s r : ℕ} (lam : Fin s → ℕ)
    (A : Matrix (Fin r) (Fin r) K) : Matrix (Word lam r) (Word lam r) K :=
  fun v w => ∏ b : Box lam, A (v b) (w b)

def hook {s : ℕ} (lam : Fin s → ℕ) (b : Box lam) : ℕ :=
  (lam b.1 - b.2.val) +
    (Finset.univ.filter (fun i : Fin s => b.1 < i ∧ b.2.val < lam i)).card

/-- Hook-content formula for the rank, integrality of the determinant exponent,
and the action on the top exterior power in arbitrary local coordinates. -/
theorem main : ∀ (K : Type) [Field K] (r s : ℕ), 0 < r →
    ∀ (lam : Fin s → ℕ), Antitone lam →
      let Y := schurMap K lam r
      let R := Y.rank
      let n := ∑ i, lam i
      (R : ℤ) * (∏ b : Box lam, (hook lam b : ℤ)) =
        ∏ b : Box lam, ((r : ℤ) + (b.2.val : ℤ) - (b.1.val : ℤ)) ∧
      r ∣ n * R ∧
      ∀ A : Matrix (Fin r) (Fin r) K, A.det ≠ 0 →
        ∀ (I : Fin R → RowCount lam r) (J : Fin R → Word lam r),
          ((Y * tensor lam A).submatrix I J).det =
            A.det ^ (n * R / r) * (Y.submatrix I J).det := by
  sorry

end

end OMA.S_mo_459941
