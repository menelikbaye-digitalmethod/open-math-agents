import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2208_00577

abbrev Steps (r s : ℕ) := Fin s → Fin (r + 1)

def heightThrough {r s : ℕ} (x : Steps r s) (i : Fin s) : ℕ :=
  ∑ j : Fin s, if j ≤ i then (x j).val else 0

def IsDyck {r s : ℕ} (x : Steps r s) : Prop :=
  (∑ i : Fin s, (x i).val) = r ∧ ∀ i : Fin s, i.val + 1 < s →
    s * heightThrough x i < r * (i.val + 1)

def IsMaximal {r s : ℕ} (x : Steps r s) : Prop :=
  ∃ i : Fin s, i.val + 1 < s ∧ s * heightThrough x i + 1 = r * (i.val + 1)

def triangleCells (r s : ℕ) : ℕ :=
  ∑ i : Fin s, if i.val + 1 < s then r * (i.val + 1) / s else 0

def area {r s : ℕ} (x : Steps r s) : ℕ :=
  triangleCells r s - ∑ i : Fin s, (x i).val * (s - 1 - i.val)

def scaledExcess {r s : ℕ} (x : Steps r s) (i j : Fin s) : ℤ :=
  let z : ℕ := ∑ k : Fin s, if i ≤ k ∧ k ≤ j then (x k).val else 0
  (s : ℤ) * (z : ℤ) - (r : ℤ) * ((j.val : ℤ) - (i.val : ℤ) + 1)

def degree {r s : ℕ} (x : Steps r s) : ℕ :=
  ∑ i : Fin s, ∑ j : Fin s, if 0 < i.val ∧ i ≤ j ∧ j.val + 1 < s then
    let z := scaledExcess x i j
    let prev : Fin s := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    min (if z < 0 then (x prev).val else (x i).val) (z.natAbs / s)
  else 0

def dinv {r s : ℕ} (x : Steps r s) : ℕ := triangleCells r s - degree x - area x

noncomputable def paths (r s : ℕ) : Finset (Steps r s) := by
  classical
  exact Finset.univ.filter IsDyck

noncomputable def maximalPaths (r s : ℕ) : Finset (Steps r s) := by
  classical
  exact (paths r s).filter IsMaximal

abbrev Bivariate := MvPolynomial (Fin 2) ℤ

noncomputable def qtMonomial (a b : ℕ) : Bivariate :=
  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b

noncomputable def symString (a b : ℕ) : Bivariate :=
  if a ≤ b then ∑ k ∈ Finset.Icc a b, qtMonomial k (a + b - k)
  else -(∑ k ∈ Finset.Ioo b a, qtMonomial k (a + b - k))

/-- Conjecture 1, the signed symmetric strings for the rational q,t-Catalan polynomial. -/
theorem main :
    ∀ (r s : ℕ), 1 ≤ r → 2 ≤ s → Nat.Coprime r s →
      (∑ x ∈ paths r s, qtMonomial (area x) (dinv x)) =
        ∑ x ∈ maximalPaths r s, symString (area x) (dinv x) := by
  sorry

end OMA.S_arxiv_2208_00577
