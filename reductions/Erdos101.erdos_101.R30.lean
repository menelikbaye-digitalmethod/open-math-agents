import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R30 of Erdős Problem 101

/-!
# Arrangement Off-`S` Ghost-Crossing Spectrum and Solymosi–Tardos Multiplicity Accounting (`R30`)

We reduce Erdős Problem 101 via the global transverse off-`S` crossing arrangement of any
four-point line family `B ⊆ linesWithPointsFor 4 S` and its Solymosi–Tardos ghost-point
multiplicity identity:

1. **Sharp Steiner `1 / 12 ≤ ε` Cutoff & Off-`S` Ghost-Point Degree Ceiling (`4 * deg_B(z) ≤ |S|`)**:
   disjoint ordered-pair packing settles all `1 / 12 ≤ ε` unconditionally for all `n ≥ 0`. Moreover,
   unlike on-`S` vertices (`3 * deg_B(p) ≤ |S| - 1`), any off-`S` point `z ∉ S` cuts `B.filter (z ∈ ·)`
   into pairwise disjoint `4`-tuples of `S`, enforcing the sharper ceiling `4 * deg_B(z) ≤ |S|`.
2. **Per-Line Off-`S` Transverse Crossing Lower Bound & Ghost-Multiplicity Identity (`H1`)**:
   extracts the set `Cross ⊆ B ×ˢ B` of ordered line pairs intersecting at a unique off-`S` ghost
   point `g lm ∈ Ghost ⊆ ℝ² \ S`, proving the sharp per-line bound
   `12 * |B| + 64 ≤ 19 * |S| + 12 * |{L₂ ∈ B : (L₁, L₂) ∈ Cross}|` (tight at `|S| = 4, |B| = 1`)
   together with the exact multiplicity identity `∑_{z ∈ Ghost} deg_B(z) * (deg_B(z) - 1) = |Cross|`.
   Combining `H1` with `4 * deg_B(z) ≤ |S|` forces both `|B|² ≤ 2 * |Cross|` and
   `8 * ε² * |S|² < |Ghost|` unconditionally in the dense sub-Steiner regime `0 < ε < 1 / 12`.
-/

namespace OMA.R_Erdos101_erdos_101_R30

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Arrangement off-`S` transverse crossing extraction and Solymosi–Tardos ghost-multiplicity
identity: for any finite four-point line family `B` on `S`, extracts `Cross ⊆ B ×ˢ B`, the unique
intersection map `g : B × B → ℝ²`, and `Ghost ⊆ ℝ² \ S` satisfying the sharp per-line bound
`12 * |B| + 64 ≤ 19 * |S| + 12 * |{L₂ ∈ B : (L₁, L₂) ∈ Cross}|` and the exact multiplicity sum
`∑_{z ∈ Ghost} deg_B(z) * (deg_B(z) - 1) = |Cross|`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (Cross : Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²))
      (g : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → ℝ²)
      (Ghost : Finset ℝ²),
      Cross ⊆ B ×ˢ B ∧
      Disjoint Ghost S ∧
      (∀ lm ∈ Cross,
        lm.1 ≠ lm.2 ∧ g lm ∈ Ghost ∧
        (∀ w : ℝ², (w ∈ lm.1 ∧ w ∈ lm.2) ↔ w = g lm)) ∧
      (∀ L₁ ∈ B,
        12 * B.card + 64 ≤
          19 * S.card + 12 * (B.filter (fun L₂ => (L₁, L₂) ∈ Cross)).card) ∧
      (∀ z ∈ Ghost, 2 ≤ (B.filter (fun L => z ∈ L)).card) ∧
      (∑ z ∈ Ghost,
        (B.filter (fun L => z ∈ L)).card * ((B.filter (fun L => z ∈ L)).card - 1) =
        Cross.card)

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, there are no arbitrarily large five-free
planar sets `S` carrying `ε * |S|² < |B|` together with a transverse off-`S` crossing set
`Cross ⊆ B ×ˢ B` (`|B|² ≤ 2 * |Cross|`, every line having `≥ |B| / 2` off-`S` crossings) and
disjoint ghost locus `Ghost ⊆ ℝ² \ S` satisfying `8 * ε² * |S|² < |Ghost|`,
`2 ≤ deg_B(z)` and `4 * deg_B(z) ≤ |S|` on `Ghost`, and
`∑_{z ∈ Ghost} deg_B(z) * (deg_B(z) - 1) = |Cross|`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S Ghost : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (Cross : Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²))
      (g : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      Cross ⊆ B ×ˢ B →
      Disjoint Ghost S →
      (∀ lm ∈ Cross,
        lm.1 ≠ lm.2 ∧ g lm ∈ Ghost ∧
        (∀ w : ℝ², (w ∈ lm.1 ∧ w ∈ lm.2) ↔ w = g lm)) →
      (∀ L₁ ∈ B, B.card ≤ 2 * (B.filter (fun L₂ => (L₁, L₂) ∈ Cross)).card) →
      B.card * B.card ≤ 2 * Cross.card →
      8 * ε ^ 2 * (S.card : ℝ) ^ 2 < (Ghost.card : ℝ) →
      (∀ z ∈ Ghost,
        2 ≤ (B.filter (fun L => z ∈ L)).card ∧
        4 * (B.filter (fun L => z ∈ L)).card ≤ S.card) →
      (∑ z ∈ Ghost,
        (B.filter (fun L => z ∈ L)).card * ((B.filter (fun L => z ∈ L)).card - 1) =
        Cross.card) →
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

lemma off_s_degree_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {z : ℝ²} (hz : z ∉ S) :
    4 * (B.filter (fun L => z ∈ L)).card ≤ S.card := by
  let Pz := B.filter (fun L => z ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun p => p ∈ L)
  have hdisj : (Pz : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨hpS, hpL1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, hpL2⟩ := Finset.mem_filter.mp hp2
    have hpz : p ≠ z := fun h => hz (h ▸ hpS)
    have e1 := line_through (hB L1 (Finset.mem_filter.mp hL1).1)
      (Finset.mem_filter.mp hL1).2 hpL1 hpz.symm
    have e2 := line_through (hB L2 (Finset.mem_filter.mp hL2).1)
      (Finset.mem_filter.mp hL2).2 hpL2 hpz.symm
    exact hne (e1.symm.trans e2)
  have hcard4 : ∀ L ∈ Pz, (fib L).card = 4 := by
    intro L hL
    exact four_points (hB L (Finset.mem_filter.mp hL).1)
  have hsub : Pz.biUnion fib ⊆ S := by
    intro p hp
    obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpL).1
  calc
    4 * Pz.card = ∑ L ∈ Pz, (fib L).card := by
      rw [Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Pz.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

lemma sum_rows_eq_cross_card {B : Finset (AffineSubspace ℝ ℝ²)}
    {Cross : Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²)}
    (hsub : Cross ⊆ B ×ˢ B) :
    ∑ L₁ ∈ B, (B.filter (fun L₂ => (L₁, L₂) ∈ Cross)).card = Cross.card := by
  have hfilt : (B ×ˢ B).filter (fun lm => lm ∈ Cross) = Cross := by
    ext lm
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  conv_rhs => rw [← hfilt, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun L₁ _ => ?_
  rw [Finset.card_filter]

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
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
    let N₁ : ℕ := max N₀ (⌈4 / ε⌉₊ + 1)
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
      have hSN₀ : N₀ ≤ S.card := (le_max_left _ _).trans hSN₁
      have hceil_le : ⌈4 / ε⌉₊ + 1 ≤ S.card := (le_max_right _ _).trans hSN₁
      have hS_pos : 0 < S.card := by omega
      have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos
      have h4_div : (4 : ℝ) / ε ≤ (S.card : ℝ) := by
        calc
          (4 : ℝ) / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (S.card : ℝ) := by exact_mod_cast (show ⌈4 / ε⌉₊ ≤ S.card by omega)
      have h4_le_eS : (4 : ℝ) ≤ ε * (S.card : ℝ) := by
        have h := (div_le_iff₀ ep).mp h4_div
        linarith
      have h4S_lt_B_r : 4 * (S.card : ℝ) < (B.card : ℝ) := by
        have hmul : 4 * (S.card : ℝ) ≤ (ε * (S.card : ℝ)) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right h4_le_eS hS_pos_r.le
        nlinarith
      have h4S_lt_B : 4 * S.card < B.card := by exact_mod_cast h4S_lt_B_r
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      obtain ⟨Cross, g, Ghost, hCross_sub, hDisj, hCross_spec, hRow, hMult2, hSumMult⟩ :=
        h1 S B hB_mem
      have hRow_half : ∀ L₁ ∈ B,
          B.card ≤ 2 * (B.filter (fun L₂ => (L₁, L₂) ∈ Cross)).card := by
        intro L₁ hL₁
        have hr := hRow L₁ hL₁
        omega
      have hGlobal_cross : B.card * B.card ≤ 2 * Cross.card := by
        calc
          B.card * B.card = ∑ _L₁ ∈ B, B.card := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ L₁ ∈ B, 2 * (B.filter (fun L₂ => (L₁, L₂) ∈ Cross)).card :=
            Finset.sum_le_sum hRow_half
          _ = 2 * ∑ L₁ ∈ B, (B.filter (fun L₂ => (L₁, L₂) ∈ Cross)).card := by
            rw [Finset.mul_sum]
          _ = 2 * Cross.card := by rw [sum_rows_eq_cross_card hCross_sub]
      have hGhost_deg : ∀ z ∈ Ghost,
          2 ≤ (B.filter (fun L => z ∈ L)).card ∧
          4 * (B.filter (fun L => z ∈ L)).card ≤ S.card := by
        intro z hz
        refine ⟨hMult2 z hz, off_s_degree_bound hB_mem (Finset.disjoint_left.mp hDisj hz)⟩
      have h16_cross : 16 * Cross.card ≤ Ghost.card * (S.card * S.card) := by
        calc
          16 * Cross.card
            = 16 * ∑ z ∈ Ghost,
                (B.filter (fun L => z ∈ L)).card * ((B.filter (fun L => z ∈ L)).card - 1) := by
              rw [hSumMult]
          _ = ∑ z ∈ Ghost,
                16 * ((B.filter (fun L => z ∈ L)).card *
                  ((B.filter (fun L => z ∈ L)).card - 1)) := by
              rw [Finset.mul_sum]
          _ ≤ ∑ _z ∈ Ghost, S.card * S.card := by
              refine Finset.sum_le_sum fun z hz => ?_
              let k := (B.filter (fun L => z ∈ L)).card
              have hk4 : 4 * k ≤ S.card := (hGhost_deg z hz).2
              have hkk : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
              calc
                16 * (k * (k - 1)) ≤ 16 * (k * k) := Nat.mul_le_mul_left 16 hkk
                _ = (4 * k) * (4 * k) := by ring
                _ ≤ S.card * S.card := Nat.mul_le_mul hk4 hk4
          _ = Ghost.card * (S.card * S.card) := by
              rw [Finset.sum_const, smul_eq_mul]
      have h8B2_nat : 8 * (B.card * B.card) ≤ Ghost.card * (S.card * S.card) := by omega
      have h8B2_r : 8 * (B.card : ℝ) ^ 2 ≤ (Ghost.card : ℝ) * (S.card : ℝ) ^ 2 := by
        have hcast : (8 * (B.card * B.card) : ℝ) ≤ (Ghost.card * (S.card * S.card) : ℝ) := by
          exact_mod_cast h8B2_nat
        nlinarith [hcast]
      have hB2_gt : (ε * (S.card : ℝ) ^ 2) ^ 2 < (B.card : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hgt (mul_nonneg ep.le (sq_nonneg _)) (by decide)
      have hprod_lt :
          (8 * ε ^ 2 * (S.card : ℝ) ^ 2) * (S.card : ℝ) ^ 2 <
            (Ghost.card : ℝ) * (S.card : ℝ) ^ 2 := by
        calc
          (8 * ε ^ 2 * (S.card : ℝ) ^ 2) * (S.card : ℝ) ^ 2
            = 8 * (ε * (S.card : ℝ) ^ 2) ^ 2 := by ring
          _ < 8 * (B.card : ℝ) ^ 2 := by linarith
          _ ≤ (Ghost.card : ℝ) * (S.card : ℝ) ^ 2 := h8B2_r
      have hGhost_lb : 8 * ε ^ 2 * (S.card : ℝ) ^ 2 < (Ghost.card : ℝ) :=
        lt_of_mul_lt_mul_right hprod_lt (sq_nonneg (S.card : ℝ))
      exact hN₀ S Ghost B Cross g hSN₀ hnc hB_iff hpair hgt hCross_sub hDisj hCross_spec
        hRow_half hGlobal_cross hGhost_lb hGhost_deg hSumMult
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R30
