import Mathlib

namespace OMA.S_arxiv_2107_09726

open MvPolynomial

abbrev Degree (n : ℕ) := Fin (n + 1)
abbrev TreePoly (n : ℕ) := MvPolynomial (Degree n) ℤ

/-- The coefficient of a degree histogram counts ordered rooted trees whose height is strictly
    less than the second argument. -/
noncomputable def trees (n : ℕ) : ℕ → TreePoly n
  | 0 => 0
  | h + 1 => ∑ j : Degree n, X j * trees n h ^ j.val

/-- Distinguish one vertex of the indicated outdegree per label. -/
noncomputable def mark {n : ℕ} (d : List (Degree n)) (p : TreePoly n) : TreePoly n :=
  d.foldl (fun q i => pderiv i q) p

/-- Cumulative height probability for the uniform rooted labelled tree of this type. -/
noncomputable def heightCDF {n : ℕ} (d : List (Degree n)) (t : ℝ) : ℝ :=
  if t < 0 then 0 else
    ((coeff 0 (mark d (trees n (⌊t⌋₊ + 1))) : ℤ) : ℝ) / (n - 1).factorial

/-- Split one positive outdegree into two positive parts, using one leaf. -/
def Split {n : ℕ} (d e : List (Degree n)) : Prop :=
  ∃ (a b c : Degree n) (rest : List (Degree n)),
    0 < a.val ∧ 0 < b.val ∧ c.val = a.val + b.val ∧
      d.Perm (c :: 0 :: rest) ∧ e.Perm (a :: b :: rest)

theorem main : ∀ (n : ℕ) (d e : List (Degree n)), 0 < n →
    d.length = n → e.length = n →
    (d.map Fin.val).sum = n - 1 → (e.map Fin.val).sum = n - 1 →
    Relation.ReflTransGen (fun u v => u.Perm v ∨ Split u v) d e → ∀ t : ℝ, heightCDF e t ≤ heightCDF d t := by
  sorry

end OMA.S_arxiv_2107_09726
