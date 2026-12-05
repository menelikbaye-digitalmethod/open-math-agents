import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R36 of Erdős Problem 101

/-!
# Desargues Two-Triangle Perspectivity Theorem and Heavy 3-Pencil Core (`R36`)

Complementing Pappus's Hexagon Theorem, we reduce Erdős Problem 101 via **Desargues's Two-Triangle
Theorem** across centrally perspective triangles carried by heavy concurrent 3-pencils of four-point
lines:

1. **Planar Desargues Theorem & 3-Pencil Perspectivity Law (`H1`)**:
   - for any center `o ∈ ℝ²` and three distinct rays carrying `aᵢ, bᵢ ∈ line[ℝ, o, aᵢ]` (`i = 1, 2, 3`)
     with `aᵢ ≠ o`, `bᵢ ≠ o`, `aᵢ ≠ bᵢ`, and pairwise distinct lines `line[ℝ, o, a₁]`, `line[ℝ, o, a₂]`,
     `line[ℝ, o, a₃]`, whenever the three corresponding sideline pairs `(a₁a₂, b₁b₂)`,
     `(a₁a₃, b₁b₃)`, `(a₂a₃, b₂b₃)` intersect at `q₁₂, q₁₃, q₂₃ ∈ ℝ²`, the three Desargues axial
     points `{q₁₂, q₁₃, q₂₃}` are collinear (`Collinear ℝ ({q₁₂, q₁₃, q₂₃} : Set ℝ²)`);
   - consequently, on every concurrent triple of pairwise distinct four-point lines `L₁, L₂, L₃ ∈ B`
     through a vertex `o ∈ S`, every choice of `aᵢ ≠ bᵢ ∈ (S ∩ Lᵢ) \ {o}` (`6³ = 216` perspective
     triangle pairs per 3-pencil) satisfies Desargues axial collinearity.
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Heavy Pencil-Center Extraction (`main`)**:
   - `12 * |B| ≤ |S| * (|S| - 1)` settles all `1 / 12 ≤ ε`;
   - double-counting `∑_{p ∈ S} deg_B(p) = 4 * |B|` with `3 * deg_B(p) ≤ |S| - 1` extracts a linear
     core `S_heavy = {o ∈ S : 2 * ε * |S| ≤ deg_B(o)}` of size `6 * ε * |S| < |S_heavy|` every vertex
     of which centers a large pencil of four-point lines (`deg_B(o) ≥ 2 * ε * |S| ≥ 3`).
-/

namespace OMA.R_Erdos101_erdos_101_R36

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Planar Desargues Perspectivity Theorem from center `o ∈ ℝ²` and specialization to concurrent
triples `(L₁, L₂, L₃)` of four-point lines through `o ∈ S`. -/
def H1 : Prop :=
  (∀ (o a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃ : ℝ²),
    a₁ ≠ o → a₂ ≠ o → a₃ ≠ o →
    b₁ ≠ o → b₂ ≠ o → b₃ ≠ o →
    a₁ ≠ b₁ → a₂ ≠ b₂ → a₃ ≠ b₃ →
    b₁ ∈ line[ℝ, o, a₁] → b₂ ∈ line[ℝ, o, a₂] → b₃ ∈ line[ℝ, o, a₃] →
    line[ℝ, o, a₁] ≠ line[ℝ, o, a₂] →
    line[ℝ, o, a₁] ≠ line[ℝ, o, a₃] →
    line[ℝ, o, a₂] ≠ line[ℝ, o, a₃] →
    q₁₂ ∈ line[ℝ, a₁, a₂] → q₁₂ ∈ line[ℝ, b₁, b₂] →
    q₁₃ ∈ line[ℝ, a₁, a₃] → q₁₃ ∈ line[ℝ, b₁, b₃] →
    q₂₃ ∈ line[ℝ, a₂, a₃] → q₂₃ ∈ line[ℝ, b₂, b₃] →
    Collinear ℝ ({q₁₂, q₁₃, q₂₃} : Set ℝ²)) ∧
  ∀ (S : Finset ℝ²) (o : ℝ²) (L₁ L₂ L₃ : AffineSubspace ℝ ℝ²),
    L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²) →
    L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²) →
    L₃ ∈ linesWithPointsFor 4 (S : Set ℝ²) →
    L₁ ≠ L₂ → L₁ ≠ L₃ → L₂ ≠ L₃ →
    o ∈ L₁ → o ∈ L₂ → o ∈ L₃ →
    ∀ (a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃ : ℝ²),
      a₁ ∈ L₁ → b₁ ∈ L₁ → a₂ ∈ L₂ → b₂ ∈ L₂ → a₃ ∈ L₃ → b₃ ∈ L₃ →
      a₁ ≠ o → b₁ ≠ o → a₂ ≠ o → b₂ ≠ o → a₃ ≠ o → b₃ ≠ o →
      a₁ ≠ b₁ → a₂ ≠ b₂ → a₃ ≠ b₃ →
      q₁₂ ∈ line[ℝ, a₁, a₂] → q₁₂ ∈ line[ℝ, b₁, b₂] →
      q₁₃ ∈ line[ℝ, a₁, a₃] → q₁₃ ∈ line[ℝ, b₁, b₃] →
      q₂₃ ∈ line[ℝ, a₂, a₃] → q₂₃ ∈ line[ℝ, b₂, b₃] →
      Collinear ℝ ({q₁₂, q₁₃, q₂₃} : Set ℝ²)

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|`, a linear set `S_heavy ⊆ S` (`6 * ε * |S| < |S_heavy|`) of heavy pencil
centers (`2 * ε * |S| ≤ deg_B(o)` and `3 ≤ deg_B(o)`), and the Desargues axial collinearity law on
every concurrent triple `(L₁, L₂, L₃)` centered in `S_heavy`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S S_heavy : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      S_heavy ⊆ S →
      6 * ε * (S.card : ℝ) < (S_heavy.card : ℝ) →
      (∀ o ∈ S_heavy,
        2 * ε * (S.card : ℝ) ≤ ((B.filter (fun L => o ∈ L)).card : ℝ) ∧
        3 ≤ (B.filter (fun L => o ∈ L)).card) →
      (∀ o ∈ S_heavy, ∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B,
        L₁ ≠ L₂ → L₁ ≠ L₃ → L₂ ≠ L₃ →
        o ∈ L₁ → o ∈ L₂ → o ∈ L₃ →
        ∀ (a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃ : ℝ²),
          a₁ ∈ L₁ → b₁ ∈ L₁ → a₂ ∈ L₂ → b₂ ∈ L₂ → a₃ ∈ L₃ → b₃ ∈ L₃ →
          a₁ ≠ o → b₁ ≠ o → a₂ ≠ o → b₂ ≠ o → a₃ ≠ o → b₃ ≠ o →
          a₁ ≠ b₁ → a₂ ≠ b₂ → a₃ ≠ b₃ →
          q₁₂ ∈ line[ℝ, a₁, a₂] → q₁₂ ∈ line[ℝ, b₁, b₂] →
          q₁₃ ∈ line[ℝ, a₁, a₃] → q₁₃ ∈ line[ℝ, b₁, b₃] →
          q₂₃ ∈ line[ℝ, a₂, a₃] → q₂₃ ∈ line[ℝ, b₂, b₃] →
          Collinear ℝ ({q₁₂, q₁₃, q₂₃} : Set ℝ²)) →
      False

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma pair_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * B.card ≤ S.card * (S.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (S.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ B, (pairsOf L).card = 12 := by
    intro L hL; dsimp [pairsOf]; rw [Finset.offDiag_card, four_points (hB L hL)]
  have hsub : B.biUnion pairsOf ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * B.card = ∑ L ∈ B, (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := S.offDiag_card
    _ = S.card * (S.card - 1) := (Nat.mul_sub_one S.card S.card).symm

lemma pencil_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {a : ℝ²} (haS : a ∈ S) :
    3 * (B.filter (fun L => a ∈ L)).card ≤ S.card - 1 := by
  let A := B.filter (fun L => a ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase a
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqa, hqL1_f⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hqL2_f⟩ := Finset.mem_erase.mp hq2
    have e1 := line_through (hB L1 (Finset.mem_filter.mp hL1).1)
      (Finset.mem_filter.mp hL1).2 (Finset.mem_filter.mp hqL1_f).2 hqa.symm
    have e2 := line_through (hB L2 (Finset.mem_filter.mp hL2).1)
      (Finset.mem_filter.mp hL2).2 (Finset.mem_filter.mp hqL2_f).2 hqa.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ A, (fib L).card = 3 := by
    intro L hL
    have ha_mem : a ∈ S.filter (fun q => q ∈ L) :=
      Finset.mem_filter.mpr ⟨haS, (Finset.mem_filter.mp hL).2⟩
    have hc4 := four_points (hB L (Finset.mem_filter.mp hL).1)
    have h1 := Finset.card_erase_add_one ha_mem
    dsimp [fib]; omega
  have hsub : A.biUnion fib ⊆ S.erase a := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqa, hqf⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqa, (Finset.mem_filter.mp hqf).1⟩
  calc
    3 * A.card = ∑ L ∈ A, (fib L).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase a).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem haS

lemma sum_deg_eq_four_mul {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∑ p ∈ S, (B.filter (fun L => p ∈ L)).card = 4 * B.card := by
  have hlhs : ∑ p ∈ S, (B.filter (fun L => p ∈ L)).card =
      ∑ p ∈ S, ∑ L ∈ B, (if p ∈ L then 1 else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_boole]; simp
  rw [hlhs, Finset.sum_comm]
  have hrhs : ∀ L ∈ B, ∑ p ∈ S, (if p ∈ L then 1 else 0) = 4 := by
    intro L hL
    rw [Finset.sum_boole]; simp [four_points (hB L hL)]
  rw [Finset.sum_congr rfl hrhs, Finset.sum_const, smul_eq_mul, mul_comm]

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  rintro ⟨_, h1_pen⟩ h2
  apply IsLittleO.of_bound
  intro ε ep
  by_cases hε_ge : (1 / 12 : ℝ) ≤ ε
  · filter_upwards [eventually_ge_atTop 0] with n _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, _cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => hfin.mem_toFinset.mp hL
      have hpair := pair_bound hB_mem
      have hle_n2 : 12 * B.card ≤ n ^ 2 := by
        calc
          12 * B.card ≤ S.card * (S.card - 1) := hpair
          _ ≤ S.card * S.card := Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
          _ = n ^ 2 := by rw [sc, sq]
      have hle_r : 12 * (B.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle_n2
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      change (B.card : ℝ) ≤ ε * (n : ℝ) ^ 2
      have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))
  · push Not at hε_ge
    obtain ⟨N₀, hN₀⟩ := h2 ε ep hε_ge
    let N₁ : ℕ := max (max N₀ 5) (⌈(3 : ℝ) / (2 * ε)⌉₊ + 5)
    filter_upwards [eventually_ge_atTop N₁] with n large
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun _ => hfin.mem_toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => (hB_iff L).mp hL
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      by_contra! hgt
      change ε * (n : ℝ) ^ 2 < (B.card : ℝ) at hgt
      rw [← sc] at hgt
      have hSN₁ : N₁ ≤ S.card := sc ▸ large
      have hSN₀ : N₀ ≤ S.card := (le_max_left _ _).trans ((le_max_left _ _).trans hSN₁)
      have hS5 : 5 ≤ S.card := (le_max_right _ _).trans ((le_max_left _ _).trans hSN₁)
      have hceil_le : ⌈(3 : ℝ) / (2 * ε)⌉₊ + 5 ≤ S.card := (le_max_right _ _).trans hSN₁
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have h3_le_2eS : 3 ≤ 2 * ε * (S.card : ℝ) := by
        have hdiv : (3 : ℝ) / (2 * ε) ≤ (S.card : ℝ) := by
          calc
            (3 : ℝ) / (2 * ε) ≤ (⌈(3 : ℝ) / (2 * ε)⌉₊ : ℝ) := Nat.le_ceil _
            _ ≤ (S.card : ℝ) := by exact_mod_cast (show ⌈(3 : ℝ) / (2 * ε)⌉₊ ≤ S.card by omega)
        have h2ep : (0 : ℝ) < 2 * ε := by positivity
        have h := (div_le_iff₀ h2ep).mp hdiv
        linarith
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      let P_hv : ℝ² → Prop := fun p => 2 * ε * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)
      let S_heavy := S.filter P_hv
      have hheavy_card : 6 * ε * (S.card : ℝ) < (S_heavy.card : ℝ) := by
        have hsum_nat := sum_deg_eq_four_mul hB_mem
        have hsum_r : ∑ p ∈ S, ((B.filter (fun L => p ∈ L)).card : ℝ) = 4 * (B.card : ℝ) := by
          exact_mod_cast hsum_nat
        have hsplit := Finset.sum_filter_add_sum_filter_not S P_hv
          (fun p => ((B.filter (fun L => p ∈ L)).card : ℝ))
        have hlight_le : ∑ p ∈ S.filter (fun p => ¬ P_hv p),
            ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ 2 * ε * (S.card : ℝ) ^ 2 := by
          calc
            ∑ p ∈ S.filter (fun p => ¬ P_hv p), ((B.filter (fun L => p ∈ L)).card : ℝ)
              ≤ ∑ _p ∈ S.filter (fun p => ¬ P_hv p), (2 * ε * (S.card : ℝ)) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hnot := (Finset.mem_filter.mp hp).2
                  dsimp [P_hv] at hnot
                  linarith
            _ = ((S.filter (fun p => ¬ P_hv p)).card : ℝ) * (2 * ε * (S.card : ℝ)) := by simp
            _ ≤ (S.card : ℝ) * (2 * ε * (S.card : ℝ)) := by
                  have hc : ((S.filter (fun p => ¬ P_hv p)).card : ℝ) ≤ (S.card : ℝ) := by
                    exact_mod_cast Finset.card_filter_le S _
                  exact mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 2 * ε * (S.card : ℝ) ^ 2 := by ring
        have hheavy_le : (3 : ℝ) * ∑ p ∈ S_heavy, ((B.filter (fun L => p ∈ L)).card : ℝ) ≤
            (S_heavy.card : ℝ) * (S.card : ℝ) := by
          calc
            (3 : ℝ) * ∑ p ∈ S_heavy, ((B.filter (fun L => p ∈ L)).card : ℝ)
              = ∑ p ∈ S_heavy, (3 * ((B.filter (fun L => p ∈ L)).card : ℝ)) := by
                  rw [Finset.mul_sum]
            _ ≤ ∑ _p ∈ S_heavy, (S.card : ℝ) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hpS := (Finset.mem_filter.mp hp).1
                  have hpen : 3 * (B.filter (fun L => p ∈ L)).card ≤ S.card :=
                    (pencil_bound hB_mem hpS).trans (Nat.sub_le _ 1)
                  exact_mod_cast hpen
            _ = (S_heavy.card : ℝ) * (S.card : ℝ) := by simp
        dsimp [S_heavy] at hheavy_le ⊢
        nlinarith
      have hheavy_deg : ∀ o ∈ S_heavy,
          2 * ε * (S.card : ℝ) ≤ ((B.filter (fun L => o ∈ L)).card : ℝ) ∧
          3 ≤ (B.filter (fun L => o ∈ L)).card := by
        intro o ho
        have hdeg_r : 2 * ε * (S.card : ℝ) ≤ ((B.filter (fun L => o ∈ L)).card : ℝ) :=
          (Finset.mem_filter.mp ho).2
        have h3_r : (3 : ℝ) ≤ ((B.filter (fun L => o ∈ L)).card : ℝ) := h3_le_2eS.trans hdeg_r
        exact ⟨hdeg_r, by exact_mod_cast h3_r⟩
      have hdes_all : ∀ o ∈ S_heavy, ∀ L₁ ∈ B, ∀ L₂ ∈ B, ∀ L₃ ∈ B,
          L₁ ≠ L₂ → L₁ ≠ L₃ → L₂ ≠ L₃ →
          o ∈ L₁ → o ∈ L₂ → o ∈ L₃ →
          ∀ (a₁ a₂ a₃ b₁ b₂ b₃ q₁₂ q₁₃ q₂₃ : ℝ²),
            a₁ ∈ L₁ → b₁ ∈ L₁ → a₂ ∈ L₂ → b₂ ∈ L₂ → a₃ ∈ L₃ → b₃ ∈ L₃ →
            a₁ ≠ o → b₁ ≠ o → a₂ ≠ o → b₂ ≠ o → a₃ ≠ o → b₃ ≠ o →
            a₁ ≠ b₁ → a₂ ≠ b₂ → a₃ ≠ b₃ →
            q₁₂ ∈ line[ℝ, a₁, a₂] → q₁₂ ∈ line[ℝ, b₁, b₂] →
            q₁₃ ∈ line[ℝ, a₁, a₃] → q₁₃ ∈ line[ℝ, b₁, b₃] →
            q₂₃ ∈ line[ℝ, a₂, a₃] → q₂₃ ∈ line[ℝ, b₂, b₃] →
            Collinear ℝ ({q₁₂, q₁₃, q₂₃} : Set ℝ²) := by
        intro o _ L₁ hL₁ L₂ hL₂ L₃ hL₃
        exact h1_pen S o L₁ L₂ L₃ (hB_mem L₁ hL₁) (hB_mem L₂ hL₂) (hB_mem L₃ hL₃)
      exact hN₀ S S_heavy B hSN₀ hnc hB_iff hpair hgt (Finset.filter_subset _ S)
        hheavy_card hheavy_deg hdes_all
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R36
