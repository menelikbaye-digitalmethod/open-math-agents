import Mathlib

/-!
# Measure of a union of well-distributed sets

Source: https://arxiv.org/abs/2103.15003 (Chen An, Rena Chu, Lillian B. Pierce, Counterexamples
for high-degree generalizations of the Schrödinger maximal operator; Lemma 4.1)

> Lemma 4.1. Suppose we have a finite index set $J$ and a collection of measurable sets
> $\{ I_j\}_{j \in J}$ in $\R^m$.
> (i) Suppose the sets $\{I_j\}_{j \in J}$ have bounded overlap, in the sense that there exists a
> universal constant $C_0$ such that every point lying in the union $\Union_{j \in J} I_j$ lies in
> at most $C_0$ of the sets $I_j$. Then $|\Union_{j \in J} I_j| \geq C_0^{-1} \sum_{j \in J} |I_j|.$
> (ii) Suppose the sets $\{I_j\}_{j \in J}$ have comparable sizes, in the sense that for all
> $j \in J$, $B_0 \leq |I_j| \leq B_1$, and that the sets are regularly distributed, in the sense
> that $\# \{ j , j' \in J : I_j \intersect I_{j'} \neq \emptyset \} \leq C_1 |J|.$
> Then $|\Union_{j \in J} I_j| \geq \frac{B_0}{B_1C_1} \sum_{j \in J} |I_j|.$

What is stated: both parts of Lemma 4.1, for an arbitrary finite index type `ι` (the set J) and
measurable sets `I j` in ℝ^m with Lebesgue measure. Part (i) is stated with extended nonnegative
measures (the sets may have infinite measure) and C₀ ∈ [0, ∞]. Part (ii) is stated with real-valued
measures `volume.real` and real constants B₀, B₁, C₁; the count in (ii) is over ordered pairs
(j, j') ∈ J × J, diagonal pairs included, as in the proof of the lemma.

Conventions: ℝ^m is `Fin m → ℝ` with `MeasureTheory.volume` (Lebesgue measure); |A| is
`volume A` in part (i) and `volume.real A` in part (ii); #(·) is `Finset.card`; |J| is
`Fintype.card ι`; real division is Lean's (x / 0 = 0).
-/

open MeasureTheory

namespace OMA.S_arxiv_2103_15003

open Classical in
theorem main :
    (∀ (m : ℕ) (ι : Type) [Fintype ι] (I : ι → Set (Fin m → ℝ)) (C₀ : ENNReal),
      (∀ j, MeasurableSet (I j)) →
      (∀ x ∈ ⋃ j, I j, ((Finset.univ.filter (fun j => x ∈ I j)).card : ENNReal) ≤ C₀) →
      C₀⁻¹ * ∑ j, volume (I j) ≤ volume (⋃ j, I j)) ∧
    (∀ (m : ℕ) (ι : Type) [Fintype ι] (I : ι → Set (Fin m → ℝ)) (B₀ B₁ C₁ : ℝ),
      (∀ j, MeasurableSet (I j)) →
      (∀ j, B₀ ≤ volume.real (I j) ∧ volume.real (I j) ≤ B₁) →
      ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) ≤
        C₁ * Fintype.card ι →
      B₀ / (B₁ * C₁) * ∑ j, volume.real (I j) ≤ volume.real (⋃ j, I j)) := by
  sorry

end OMA.S_arxiv_2103_15003
