import Mathlib

/-!
# Sharp rank and border-rank bounds for merging two tensor factors

Source: SMD, MathOverflow 292971 (2018-02-14), https://mathoverflow.net/questions/292971.
The two chosen legs are named first, of dimensions m and n; all other legs may have
arbitrary positive finite dimensions. Rank sublevel sets consist of sums of pure
tensors; border rank uses their closure in the finite-dimensional complex topology.
For related flattening ranks the source comments cite Carlini and Kleppe,
*Ranks derived from multilinear maps*, DOI 10.1016/j.jpaa.2010.11.010 (2011).
-/
namespace OMA.S_mo_292971
open Finset Set

/-- All rank-at-most-r decompositions of a tensor when the first two legs
are merged. P denotes precisely the allowed pure vectors on the remaining legs;
the inclusion works for any P, including the Segre cone. -/
def Merged (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) : Set (Fin m → Fin n → ι → ℂ) :=
  {T | ∃ (M : Fin r → Fin m → Fin n → ℂ) (v : Fin r → ι → ℂ),
    (∀ a, v a ∈ P) ∧ ∀ i j k, T i j k = ∑ a, M a i j * v a k}

def Split (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) : Set (Fin m → Fin n → ι → ℂ) :=
  {T | ∃ (x : Fin r → Fin m → ℂ) (y : Fin r → Fin n → ℂ) (v : Fin r → ι → ℂ),
    (∀ a, v a ∈ P) ∧ ∀ i j k, T i j k = ∑ a, (x a i * y a j) * v a k}


/-- The pure tensors on all the other legs, including the empty collection. -/
def atoms {s : ℕ} (d : Fin s → ℕ) : Set (((t : Fin s) → Fin (d t)) → ℂ) :=
  {w | ∃ u : (t : Fin s) → Fin (d t) → ℂ, ∀ k, w k = ∏ t, u t (k t)}

/-- Sharp bounds 1 and min(m,n) for the ratio of split to merged rank,
and for border rank. The formulation by sublevel loci avoids division by the
rank of the zero tensor. The last two clauses witness sharpness in each format. -/
theorem main : ∀ (m n s : ℕ), 0 < m → 0 < n → ∀ (d : Fin s → ℕ), (∀ j, 0 < d j) →
    (∀ r : ℕ, Split m n r (atoms d) ⊆ Merged m n r (atoms d) ∧
      Merged m n r (atoms d) ⊆ Split m n (r * min m n) (atoms d) ∧
      closure (Split m n r (atoms d)) ⊆ closure (Merged m n r (atoms d)) ∧
      closure (Merged m n r (atoms d)) ⊆ closure (Split m n (r * min m n) (atoms d))) ∧
    (∃ T ∈ Split m n 1 (atoms d), T ∉ closure (Merged m n 0 (atoms d))) ∧
    (∃ T ∈ Merged m n 1 (atoms d), ∀ r < min m n, T ∉ closure (Split m n r (atoms d))) := by
  sorry

end OMA.S_mo_292971
