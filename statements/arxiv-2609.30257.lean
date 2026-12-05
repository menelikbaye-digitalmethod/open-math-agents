import Mathlib

/-!
# Subword support of fundamental quasisymmetric products

Teddy Gonzales, Tuong Le, and Chayim Lowen,
*A quasisymmetric analog of Grassmannian Schubert varieties*, Proposition 2.4.1.
https://arxiv.org/abs/2609.30257

The shuffle product rule in Section 2.4 encodes support by the existence of a
shuffle with the given descent word. An index in that support contains both
factor indices as subsequences. Permutation letters are indexed from zero.
-/

namespace OMA.S_arxiv_2609_30257

def descents : List ℕ → List Bool
  | a :: b :: rest => decide (b ≤ a) :: descents (b :: rest)
  | _ => []

def fundamentalProductSupport (u v t : List Bool) : Prop :=
  ∃ (m n : ℕ) (σ τ π : List ℕ), 0 < m ∧ 0 < n ∧
    σ.Perm (List.range m) ∧ τ.Perm (List.range n) ∧ π.Perm (List.range (m + n)) ∧
    π.filter (fun i => decide (i < m)) = σ ∧
    π.filter (fun i => decide (m ≤ i)) = τ.map (m + ·) ∧
    descents σ = u ∧ descents τ = v ∧ descents π = t

theorem main : ∀ u v t, fundamentalProductSupport u v t →
    u.Sublist t ∧ v.Sublist t := by
  sorry

end OMA.S_arxiv_2609_30257
