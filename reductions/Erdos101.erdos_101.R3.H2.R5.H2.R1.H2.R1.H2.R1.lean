import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R1

/-!
# Uniform three-halves-power bound for four-partite four-point-line systems

The target is step `H2` of reduction `R3.H2.R5.H2.R1.H2.R1` of Erdős 101: for a five-free planar
point set `U` with four pairwise disjoint parts `P 0, …, P 3` of controlled size and algebraic
independence, any family `A'` of four-point lines of `U` that is met by all four `W`-parts and has
linear degree at each `W i`-point must be subquadratic in `|U|`: `|A'| < δ |U|²` for every
`δ > 0` once `|U|` is large.

The quadratic conclusion is the small-`δ` end of a saving over the trivial count. This reduction
isolates the saving in a uniform three-halves-power form:

* `H1` — **uniform three-halves-power bound**: there is one constant `K₁ > 0` such that every such
  four-partite four-point-line system (for every part parameter `K` and every `δ > 0`) has
  `|A'|² ≤ K₁ |U|³`, i.e. `|A'| ≤ √K₁ · |U|^{3/2}`. This is the geometric content: the
  four-partite rainbow structure, the algebraic-independence surplus, and the linear `W`-degree
  force the four-point-line family to be strictly subquadratic, uniformly in `δ`.
* `H2` — the elementary growth fact `K₁ n³ < δ² n⁴` for all sufficiently large `n`.

Given `H1` and `H2`, `main` proves the target: for a given `δ > 0`, once `|U| ≥ N` we get
`|A'|² ≤ K₁ |U|³ < δ² |U|⁴`, hence `|A'| < δ |U|²` since both sides are nonnegative.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- **Uniform three-halves-power bound for four-partite four-point-line systems.** There is
`K₁ > 0` such that for every part parameter `K`, every `δ > 0`, and every configuration of the
structural package (five-free set, four disjoint parts with linear-size and algebraic-independence
control, four `W`-parts, a family of four-point lines meeting all of them, and linear `W`-degree),
the line family has `|A'|² ≤ K₁ |U|³`. -/
def H1 : Prop :=
  ∃ K₁ : ℝ, 0 < K₁ ∧
    ∀ K : ℕ, ∀ δ : ℝ, 0 < δ →
    ∀ U : Finset ℝ²,
    ∀ P : Fin 4 → Finset ℝ²,
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i, Disjoint U (P i)) →
      NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²) →
      (∑ i : Fin 4, (P i).card) ^ 2 ≤ K * U.card →
      (∀ i : Fin 4, (δ / 2) * (U.card : ℝ) ≤ ((P i).card : ℝ) ^ 2) →
      (∀ I ⊆ (univ.biUnion P ×ˢ (univ : Finset (Fin 2))),
        AlgebraicIndependent ℚ (fun z : ↥I => z.val.1 z.val.2) →
        3 * δ * ((∑ i, (P i).card : ℕ) : ℝ) ≤
          (K : ℝ) * (((univ.biUnion P ×ˢ (univ : Finset (Fin 2))) \ I).card : ℝ)) →
      ∀ W : Fin 4 → Finset ℝ²,
        (∀ i, W i ⊆ U) →
        (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
        (∀ i, ∀ q ∈ W i,
          ∃ a ∈ P i, ∃ b ∈ P i, ∃ c ∈ P i, ∃ d ∈ P i,
            a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
            q ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, c, d]) →
        ∀ A' : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ i : Fin 4, ∃ q ∈ W i, q ∈ L) →
          (∀ i : Fin 4, ∀ q ∈ W i, δ * (U.card : ℝ) ≤ ((A'.filter (fun L => q ∈ L)).card : ℝ)) →
          (A'.card : ℝ) ^ 2 ≤ K₁ * (U.card : ℝ) ^ 3

/-- The growth fact behind the three-halves-power saving: for every `K > 0` and every `c > 0`
there is `N` such that `K n ^ 3 < c ^ 2 n ^ 4` for all `n ≥ N`. -/
def H2 : Prop :=
  ∀ K c : ℝ, 0 < K → 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * (n : ℝ) ^ 3 < c ^ 2 * (n : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R1.H2 := by
  intro h1 h2 K δ hδ
  obtain ⟨K₁, hK₁pos, hK₁⟩ := h1
  obtain ⟨N, hN⟩ := h2 K₁ δ hK₁pos hδ
  refine ⟨max N 1, ?_⟩
  intro U hUcard P hPdisj hPU hnc hPsum hPlb hI W hWU hWdisj hWprop A' hA' hA'deg
  have hsq : (A'.card : ℝ) ^ 2 ≤ K₁ * (U.card : ℝ) ^ 3 :=
    hK₁ K δ hδ U P hPdisj hPU hnc hPsum hPlb hI W hWU hWdisj hWprop A' hA' hA'deg
  have hn : N ≤ U.card := le_trans (le_max_left N 1) hUcard
  have hn1 : 1 ≤ U.card := le_trans (le_max_right N 1) hUcard
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
  have hlt : K₁ * (U.card : ℝ) ^ 3 < δ ^ 2 * (U.card : ℝ) ^ 4 := hN U.card hn
  have hsq' : (A'.card : ℝ) ^ 2 < (δ * (U.card : ℝ) ^ 2) ^ 2 := by
    nlinarith [hsq, hlt]
  by_contra hcon
  push_neg at hcon
  have hmono : (δ * (U.card : ℝ) ^ 2) ^ 2 ≤ (A'.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcon 2
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R1_H2_R1
