import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3

/-!
# Off-Component Witnessing, Steiner Packing, Univariate Bézout, and Star Caps for `Erdos101.R1.H2.R3.H2`

When `S` lies on `F = 0` with no point on any line contained in `F = 0`, every
four-point line `L` of `S` contains a point of `S` and therefore cannot be
contained in `F = 0`, producing an explicit witness `q ∈ L` with `F(q) ≠ 0`.
Combining this reduction with three unconditional invariants (`H1` Steiner
four-line packing, `H2` univariate Bézout restriction, and `H3` incidence sum
and vertex-star cap) reduces `OMA.R_Erdos101_erdos_101_R1_H2_R3.H2` to `H4`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Steiner pair-packing bound for four-point lines of `S`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card

/-- Univariate Bézout root bound along any parameterized line not contained in `F = 0`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d

/-- Point-line incidence total and per-vertex star degree cap on `A`. -/
def H3 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

/-- Line-free curve four-point line bound equipped with off-curve witnesses, Steiner packing,
univariate Bézout restriction, and star invariants. -/
def H4 : Prop :=
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∃ q : ℝ², q ∈ L ∧ eval (fun i => q i) F ≠ 0) →
          12 * A.card ≤ S.card * S.card - S.card →
          ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card →
          (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

lemma off_curve_witness_of_noline {S : Finset ℝ²} {F : MvPolynomial (Fin 2) ℝ}
    (hnoline : ∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
      ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ q : ℝ², q ∈ L ∧ eval (fun i => q i) F ≠ 0 := by
  obtain ⟨⟨x, hxS, y, _, hxy, rfl⟩, -⟩ := hL
  by_contra! hall
  exact hnoline x (Finset.mem_coe.mp hxS) ⟨x, y, hxy, left_mem_affineSpan_pair ℝ x y, hall⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R3.H2 := by
  intro h1 h2 h3 h4 d ε hε
  obtain ⟨N, hN⟩ := h4 h2 d ε hε
  refine ⟨N, fun n hn S hSn hNC F hF h4deg hd hvan hnoline => ?_⟩
  have hfin := OMA.R_Erdos101_erdos_101_R1_H2_R3.split101_lines_finite S
  let A := hfin.toFinset
  have hfour : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => hfin.mem_toFinset.mp hL
  have hAwit : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ q : ℝ², q ∈ L ∧ eval (fun i => q i) F ≠ 0 :=
    fun L hL => ⟨hfour L hL, off_curve_witness_of_noline hnoline (hfour L hL)⟩
  have hst := h1 S A hfour
  obtain ⟨hinc, hcap⟩ := h3 S A hfour
  have hcard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  rw [hcard]
  exact hN n hn S hSn hNC F hF h4deg hd hvan hnoline A hAwit hst hinc hcap

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3
