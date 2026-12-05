import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1_H2_R1

/-!
# Uniform square-root bound for canonical-frame three-focus rainbow quadruple systems

The target is step `H2` of reduction `R4.H2.R1.H2.R1` of Erdős 101: in a five-free planar point
set `V`, canonically normalised so that `(0,0)`, `(1,0)`, `(0,1)` lie in `V0`, no rainbow
collinear quadruple system with injective pair projections can have a common `V2`-neighbourhood
`W2'` outside the three coordinate triangle sides that is large compared to `V`; quantitatively
`|W2'| < c' |V|` for every `c' > 0` once `|V|` is large.

The linear conclusion is the small-`c'` end of a saving over the trivial count. This reduction
isolates the saving in its uniform square-root form:

* `H1` — **uniform square-root bound**: there is one constant `K > 0` such that every such
  canonical-frame three-focus rainbow system, for *every* threshold `c' > 0`, satisfies
  `|W2'|² ≤ K |V|`, i.e. `|W2'| ≤ √K · √|V|`. This is the geometric/incidence content: the six
  injective pair projections of the rainbow quadruple system force the common neighbourhood to be
  sublinear in `|V|`, uniformly in the threshold.
* `H2` — the elementary growth fact `K n < c'² n²` for all sufficiently large `n`.

Given `H1` and `H2`, `main` proves the target: for a given `c' > 0`, once `|V| ≥ N` we have
`|W2'|² ≤ K |V| < c'² |V|²`, hence `|W2'| < c' |V|` because both sides are nonnegative.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1_H2_R1

open EuclideanGeometry

/-- **Uniform square-root bound for canonical-frame three-focus rainbow quadruple systems.** There
is `K > 0` such that for every `c' > 0` and every sufficiently structured configuration (five-free
point set, six pairwise disjoint parts, canonical triangle inside `V0`, rainbow quadruple system
with injective pair projections, and a `V2`-neighbourhood off the coordinate triangle sides), the
neighbourhood has `|W2'|² ≤ K |V|`. -/
def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ c' : ℝ, 0 < c' →
    ∀ V V0 V1 V2 V3 : Finset ℝ², NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      (0 : ℝ²) ∈ V0 →
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∈ V0 →
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∈ V0 →
      ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
          line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          q.2.2.1 ∈ line[ℝ, q.1, q.2.1] ∧ q.2.2.2 ∈ line[ℝ, q.1, q.2.1]) →
        (∀ q ∈ Q, ∀ r ∈ Q, (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
          q = r) →
        ∀ W2' : Finset ℝ², W2' ⊆ V2 →
          (∀ w ∈ W2', w 0 ≠ 0 ∧ w 1 ≠ 0 ∧ w 0 + w 1 ≠ 1 ∧
            (∃ q ∈ Q, q.1 = (0 : ℝ²) ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) ∧ q.2.2.1 = w)) →
          (W2'.card : ℝ) ^ 2 ≤ K * (V.card : ℝ)

/-- The growth fact behind the square-root saving: for every `K > 0` and every `c > 0` there is
`N` such that `K n < c ^ 2 n ^ 2` for all `n ≥ N`. -/
def H2 : Prop :=
  ∀ K c : ℝ, 0 < K → 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * (n : ℝ) < c ^ 2 * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1.H2 := by
  intro h1 h2 c' hc'
  obtain ⟨K, hKpos, hK⟩ := h1
  obtain ⟨N, hN⟩ := h2 K c' hKpos hc'
  refine ⟨max N 1, ?_⟩
  intro V V0 V1 V2 V3 hVcard hnc hV0 hV1 hV2 hV3
    hd01 hd02 hd03 hd12 hd13 hd23 hz hx hy Q hq hQpair W2' hW2 hW2prop
  have hsq : (W2'.card : ℝ) ^ 2 ≤ K * (V.card : ℝ) :=
    hK c' hc' V V0 V1 V2 V3 hnc hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23
      hz hx hy Q hq hQpair W2' hW2 hW2prop
  have hn : N ≤ V.card := le_trans (le_max_left N 1) hVcard
  have hn1 : 1 ≤ V.card := le_trans (le_max_right N 1) hVcard
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (show 0 < V.card by omega)
  have hlt : K * (V.card : ℝ) < c' ^ 2 * (V.card : ℝ) ^ 2 := hN V.card hn
  have hsq' : (W2'.card : ℝ) ^ 2 < (c' * (V.card : ℝ)) ^ 2 := by
    nlinarith [hsq, hlt]
  by_contra hcon
  push_neg at hcon
  have hmono : (c' * (V.card : ℝ)) ^ 2 ≤ (W2'.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcon 2
  linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R1_H2_R1
