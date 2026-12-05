import Mathlib

/-!
# Fractional Helly for more than one piercing

Source: https://mathoverflow.net/questions/122647 (Ram, 22 February 2013)
Credit: @sobrien032

Now, my question is whether the fractional Helly is true for more than one piercing also?
More precisely, if  at least $0<\alpha'\leq 1$ fraction of ${n \choose k(d+1)}$ sets are
pierced by at most $k$ points, then at least $\beta'n$ sets are pierced by at most $k$ points.
Where $\beta'=\beta'(\alpha',k,d)$ and $\beta'$ approaches to $1$ as $\alpha'$ approaches to $1$.

`main` states the proposed fractional piercing bound together with its limit at 1.

Conventions:
* `EuclideanSpace ℝ (Fin d)` is the real Euclidean space of positive integer dimension `d`.
  The family is indexed by `Fin n` as in the list of sets in the question. Subfamilies
  are finite sets of indices, and each member of the family satisfies `Convex ℝ`.
* A subfamily is pierceable if a finite set of at most `k` points in the ambient space meets
  each of its members. More than one piercing means `k ≥ 2`. The required subfamily size is
  `k * (d + 1)`. The implicit range for the fraction of such subfamilies is
  `n ≥ k * (d + 1)`, where the binomial denominator is positive.
* `goodSubfamilies` filters all subfamilies of the specified size by pierceability.
  Both cardinality bounds compare the count to a real product, with no rounding.
* One positive fraction `β α k d ≤ 1` works for every admissible family and size at fixed
  `α, k, d`. The bound includes `α = 1`. The limit uses the left neighborhood of 1
  because the fractions `α` are at most 1. Values of `β` outside the domain are unused.
* The ordinary one-point fractional Helly theorem is background. Pablo Soberón
  (https://mathoverflow.net/a/204797) explains that a positive fraction exists without the
  limit requirement. The claim here includes the limit. The cross-post note supplies no
  mathematical condition.
-/

namespace OMA.S_mo_122647

open Filter Topology

/-- A finite set of at most `k` points meets each set with an index in `s`. -/
def Pierceable {d n : ℕ} (k : ℕ) (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (s : Finset (Fin n)) : Prop :=
  ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card ≤ k ∧
    ∀ i ∈ s, ∃ p ∈ P, p ∈ C i

open Classical in
/-- All `r`-member subfamilies that can be pierced by at most `k` points. -/
noncomputable def goodSubfamilies {d n : ℕ} (k r : ℕ)
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard r).filter (Pierceable k C)

/-- The proposed extension of fractional Helly, including convergence of the bound. -/
theorem main :
    ∃ β : ℝ → ℕ → ℕ → ℝ, ∀ k d : ℕ, 2 ≤ k → 1 ≤ d →
      Tendsto (fun α => β α k d) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        (0 < β α k d ∧ β α k d ≤ 1) ∧
        ∀ n : ℕ, k * (d + 1) ≤ n →
          ∀ C : Fin n → Set (EuclideanSpace ℝ (Fin d)), (∀ i, Convex ℝ (C i)) →
            α * (n.choose (k * (d + 1)) : ℝ) ≤ (goodSubfamilies k (k * (d + 1)) C).card →
            ∃ s : Finset (Fin n), β α k d * (n : ℝ) ≤ s.card ∧ Pierceable k C s := by
  sorry

end OMA.S_mo_122647
