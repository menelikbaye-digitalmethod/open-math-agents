import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R28 of Erdős Problem 101

/-!
# Generic Linear-Functional Total Order, Canonical Betweenness `(q₀, q₁, q₂, q₃)`, and Directional Rank Fans (`R28`)

We reduce `Erdos101.erdos_101` without losing a single four-point line (`100%` of `B` retained) by
ordering `S` strictly under a generic linear functional `ℓ_c(p) = p₀ + c * p₁` and decomposing
every `L ∈ B` into its canonical geometric betweenness quadruple `(q₀ L, q₁ L, q₂ L, q₃ L)`:

1. **Sharp `1 / 12 ≤ ε` Steiner Cutoff (`n ≥ 0`)**:
   disjoint ordered-pair packing settles all `1 / 12 ≤ ε` unconditionally.
2. **Lossless Canonical Betweenness Parameterization (`H1`)**:
   `H1` produces `c : ℝ` with `ℓ_c` strictly injective on `S` and `q₀, q₁, q₂, q₃ : B → S` such that
   for every `L ∈ B`, `S ∩ L = {q₀ L, q₁ L, q₂ L, q₃ L}` with `ℓ_c(q₀ L) < ℓ_c(q₁ L) < ℓ_c(q₂ L) <
   ℓ_c(q₃ L)` and `q₁ L = lineMap (q₀ L) (q₃ L) t₁`, `q₂ L = lineMap (q₀ L) (q₃ L) t₂` for unique
   `0 < t₁ < t₂ < 1`.
3. **Directional Rank-Constrained Fan Bounds & Extreme-Tail Interior Pinching**:
   for every `p ∈ S`, partitioning `S \ {p}` into `Left(p) = {x ∈ S : ℓ_c(x) < ℓ_c(p)}` and
   `Right(p) = {x ∈ S : ℓ_c(p) < ℓ_c(x)}` yields six unconditional directional degree inequalities:
   - `3 * |{L ∈ B : q₀ L = p}| ≤ |Right(p)|` and `3 * |{L ∈ B : q₃ L = p}| ≤ |Left(p)|`,
   - `2 * |{L ∈ B : q₁ L = p}| ≤ |Right(p)|` and `|{L ∈ B : q₁ L = p}| ≤ |Left(p)|`,
   - `2 * |{L ∈ B : q₂ L = p}| ≤ |Left(p)|` and `|{L ∈ B : q₂ L = p}| ≤ |Right(p)|`.
-/

namespace OMA.R_Erdos101_erdos_101_R28

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Generic injective linear functional `p₀ + c * p₁` on `S` and canonical geometric betweenness
ordering `(q₀ L, q₁ L, q₂ L, q₃ L)` on every four-point line `L ∈ B`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (c : ℝ) (q0 q1 q2 q3 : AffineSubspace ℝ ℝ² → ℝ²),
      Set.InjOn (fun p : ℝ² => p 0 + c * p 1) (S : Set ℝ²) ∧
      ∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q0 L, q1 L, q2 L, q3 L} ∧
        (q0 L) 0 + c * (q0 L) 1 < (q1 L) 0 + c * (q1 L) 1 ∧
        (q1 L) 0 + c * (q1 L) 1 < (q2 L) 0 + c * (q2 L) 1 ∧
        (q2 L) 0 + c * (q2 L) 1 < (q3 L) 0 + c * (q3 L) 1 ∧
        ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
          AffineMap.lineMap (q0 L) (q3 L) t₁ = q1 L ∧
          AffineMap.lineMap (q0 L) (q3 L) t₂ = q2 L

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, there are no arbitrarily large five-free
planar point sets carrying `ε * |S|² < |B|`, a strict linear-functional ordering `p₀ + c * p₁`,
canonical betweenness quadruples `(q₀, q₁, q₂, q₃)` on all of `B`, and all six directional
rank-constrained fan bounds at every `p ∈ S`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (c : ℝ) (q0 q1 q2 q3 : AffineSubspace ℝ ℝ² → ℝ²),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      Set.InjOn (fun p : ℝ² => p 0 + c * p 1) (S : Set ℝ²) →
      (∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q0 L, q1 L, q2 L, q3 L} ∧
        (q0 L) 0 + c * (q0 L) 1 < (q1 L) 0 + c * (q1 L) 1 ∧
        (q1 L) 0 + c * (q1 L) 1 < (q2 L) 0 + c * (q2 L) 1 ∧
        (q2 L) 0 + c * (q2 L) 1 < (q3 L) 0 + c * (q3 L) 1 ∧
        ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
          AffineMap.lineMap (q0 L) (q3 L) t₁ = q1 L ∧
          AffineMap.lineMap (q0 L) (q3 L) t₂ = q2 L) →
      (∀ p ∈ S,
        let LeftP := S.filter (fun x => x 0 + c * x 1 < p 0 + c * p 1)
        let RightP := S.filter (fun x => p 0 + c * p 1 < x 0 + c * x 1)
        LeftP.card + RightP.card + 1 = S.card ∧
        3 * (B.filter (fun L => q0 L = p)).card ≤ RightP.card ∧
        3 * (B.filter (fun L => q3 L = p)).card ≤ LeftP.card ∧
        2 * (B.filter (fun L => q1 L = p)).card ≤ RightP.card ∧
        (B.filter (fun L => q1 L = p)).card ≤ LeftP.card ∧
        2 * (B.filter (fun L => q2 L = p)).card ≤ LeftP.card ∧
        (B.filter (fun L => q2 L = p)).card ≤ RightP.card) →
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

lemma directional_fan_pack {S T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {qi : AffineSubspace ℝ ℝ² → ℝ²} {p : ℝ²} {k : ℕ}
    (hp_mem : ∀ L ∈ B, qi L = p → p ∈ L)
    (fib : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (hfib_sub_L : ∀ L ∈ B, qi L = p → ∀ x ∈ fib L, x ∈ T ∧ x ∈ L ∧ x ≠ p)
    (hfib_card : ∀ L ∈ B, qi L = p → (fib L).card = k) :
    k * (B.filter (fun L => qi L = p)).card ≤ T.card := by
  let Fp := B.filter (fun L => qi L = p)
  have hdisj : (Fp : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 h1 L2 h2 hne
    obtain ⟨hL1B, hq1⟩ := Finset.mem_filter.mp h1
    obtain ⟨hL2B, hq2⟩ := Finset.mem_filter.mp h2
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨_, hxL1, hxp⟩ := hfib_sub_L L1 hL1B hq1 x hx1
    obtain ⟨_, hxL2, _⟩ := hfib_sub_L L2 hL2B hq2 x hx2
    have e1 := line_through (hB L1 hL1B) (hp_mem L1 hL1B hq1) hxL1 hxp.symm
    have e2 := line_through (hB L2 hL2B) (hp_mem L2 hL2B hq2) hxL2 hxp.symm
    exact hne (e1.symm.trans e2)
  have hcard : ∀ L ∈ Fp, (fib L).card = k := fun L hL =>
    hfib_card L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2
  have hsub : Fp.biUnion fib ⊆ T := by
    intro x hx
    obtain ⟨L, hLF, hxL⟩ := Finset.mem_biUnion.mp hx
    exact (hfib_sub_L L (Finset.mem_filter.mp hLF).1 (Finset.mem_filter.mp hLF).2 x hxL).1
  calc
    k * Fp.card = ∑ L ∈ Fp, (fib L).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Fp.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub

lemma directional_rank_bounds {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {c : ℝ} (hinj : Set.InjOn (fun p : ℝ² => p 0 + c * p 1) (S : Set ℝ²))
    {q0 q1 q2 q3 : AffineSubspace ℝ ℝ² → ℝ²}
    (hquad : ∀ L ∈ B,
      S.filter (fun p => p ∈ L) = {q0 L, q1 L, q2 L, q3 L} ∧
      (q0 L) 0 + c * (q0 L) 1 < (q1 L) 0 + c * (q1 L) 1 ∧
      (q1 L) 0 + c * (q1 L) 1 < (q2 L) 0 + c * (q2 L) 1 ∧
      (q2 L) 0 + c * (q2 L) 1 < (q3 L) 0 + c * (q3 L) 1)
    {p : ℝ²} (hpS : p ∈ S) :
    let LeftP := S.filter (fun x => x 0 + c * x 1 < p 0 + c * p 1)
    let RightP := S.filter (fun x => p 0 + c * p 1 < x 0 + c * x 1)
    LeftP.card + RightP.card + 1 = S.card ∧
    3 * (B.filter (fun L => q0 L = p)).card ≤ RightP.card ∧
    3 * (B.filter (fun L => q3 L = p)).card ≤ LeftP.card ∧
    2 * (B.filter (fun L => q1 L = p)).card ≤ RightP.card ∧
    (B.filter (fun L => q1 L = p)).card ≤ LeftP.card ∧
    2 * (B.filter (fun L => q2 L = p)).card ≤ LeftP.card ∧
    (B.filter (fun L => q2 L = p)).card ≤ RightP.card := by
  intro LeftP RightP
  let ℓ : ℝ² → ℝ := fun x => x 0 + c * x 1
  have hmem_all : ∀ L ∈ B,
      (q0 L ∈ S ∧ q0 L ∈ L) ∧ (q1 L ∈ S ∧ q1 L ∈ L) ∧
      (q2 L ∈ S ∧ q2 L ∈ L) ∧ (q3 L ∈ S ∧ q3 L ∈ L) := by
    intro L hL
    have heq := (hquad L hL).1
    have h0 : q0 L ∈ S.filter (fun x => x ∈ L) := by rw [heq]; simp
    have h1 : q1 L ∈ S.filter (fun x => x ∈ L) := by rw [heq]; simp
    have h2 : q2 L ∈ S.filter (fun x => x ∈ L) := by rw [heq]; simp
    have h3 : q3 L ∈ S.filter (fun x => x ∈ L) := by rw [heq]; simp
    exact ⟨Finset.mem_filter.mp h0, Finset.mem_filter.mp h1,
      Finset.mem_filter.mp h2, Finset.mem_filter.mp h3⟩
  have hne_of_lt : ∀ {x y : ℝ²}, ℓ x < ℓ y → x ≠ y := fun hlt heq => by rw [heq] at hlt; linarith
  have hsplit_S : LeftP.card + RightP.card + 1 = S.card := by
    have hdisj : Disjoint LeftP RightP := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have l1 := (Finset.mem_filter.mp hx1).2
      have l2 := (Finset.mem_filter.mp hx2).2
      linarith
    have hunion : LeftP ∪ RightP = S.erase p := by
      ext x
      simp only [LeftP, RightP, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hxS, hlt⟩ | ⟨hxS, hgt⟩)
        · exact ⟨fun e => by rw [e] at hlt; linarith, hxS⟩
        · exact ⟨fun e => by rw [e] at hgt; linarith, hxS⟩
      · rintro ⟨hxp, hxS⟩
        have hne_val : ℓ x ≠ ℓ p := fun heq => hxp (hinj hxS hpS heq)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact Or.inl ⟨hxS, hlt⟩
        · exact Or.inr ⟨hxS, hgt⟩
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc
    have her := Finset.card_erase_add_one hpS
    omega
  refine ⟨hsplit_S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- q0 = p: {q1 L, q2 L, q3 L} ⊆ RightP
    refine directional_fan_pack hB (fun L hL hq => hq ▸ (hmem_all L hL).1.2)
      (fun L => {q1 L, q2 L, q3 L}) ?_ ?_
    · intro L hL hq x hx
      obtain ⟨_, h01, h12, h23⟩ := hquad L hL
      obtain ⟨_, hm1, hm2, hm3⟩ := hmem_all L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨Finset.mem_filter.mpr ⟨hm1.1, by rw [← hq]; linarith⟩, hm1.2,
          (hne_of_lt (by rw [← hq]; linarith)).symm⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hm2.1, by rw [← hq]; linarith⟩, hm2.2,
          (hne_of_lt (by rw [← hq]; linarith)).symm⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hm3.1, by rw [← hq]; linarith⟩, hm3.2,
          (hne_of_lt (by rw [← hq]; linarith)).symm⟩
    · intro L hL _
      obtain ⟨_, _, h12, h23⟩ := hquad L hL
      have hne12 : q1 L ≠ q2 L := hne_of_lt h12
      have hne13 : q1 L ≠ q3 L := hne_of_lt (h12.trans h23)
      have hne23 : q2 L ≠ q3 L := hne_of_lt h23
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  · -- q3 = p: {q0 L, q1 L, q2 L} ⊆ LeftP
    refine directional_fan_pack hB (fun L hL hq => hq ▸ (hmem_all L hL).2.2.2.2)
      (fun L => {q0 L, q1 L, q2 L}) ?_ ?_
    · intro L hL hq x hx
      obtain ⟨_, h01, h12, h23⟩ := hquad L hL
      obtain ⟨hm0, hm1, hm2, _⟩ := hmem_all L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨Finset.mem_filter.mpr ⟨hm0.1, by rw [← hq]; linarith⟩, hm0.2,
          hne_of_lt (by rw [← hq]; linarith)⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hm1.1, by rw [← hq]; linarith⟩, hm1.2,
          hne_of_lt (by rw [← hq]; linarith)⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hm2.1, by rw [← hq]; linarith⟩, hm2.2,
          hne_of_lt (by rw [← hq]; linarith)⟩
    · intro L hL _
      obtain ⟨_, h01, h12, _⟩ := hquad L hL
      have hne01 : q0 L ≠ q1 L := hne_of_lt h01
      have hne02 : q0 L ≠ q2 L := hne_of_lt (h01.trans h12)
      have hne12 : q1 L ≠ q2 L := hne_of_lt h12
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
        Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
  · -- q1 = p (right): {q2 L, q3 L} ⊆ RightP
    refine directional_fan_pack hB (fun L hL hq => hq ▸ (hmem_all L hL).2.1.2)
      (fun L => {q2 L, q3 L}) ?_ ?_
    · intro L hL hq x hx
      obtain ⟨_, _, h12, h23⟩ := hquad L hL
      obtain ⟨_, _, hm2, hm3⟩ := hmem_all L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨Finset.mem_filter.mpr ⟨hm2.1, by rw [← hq]; linarith⟩, hm2.2,
          (hne_of_lt (by rw [← hq]; linarith)).symm⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hm3.1, by rw [← hq]; linarith⟩, hm3.2,
          (hne_of_lt (by rw [← hq]; linarith)).symm⟩
    · intro L hL _
      have hne23 : q2 L ≠ q3 L := hne_of_lt (hquad L hL).2.2.2
      rw [Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  · -- q1 = p (left): {q0 L} ⊆ LeftP
    simpa only [one_mul] using directional_fan_pack (k := 1) hB
      (fun L hL hq => hq ▸ (hmem_all L hL).2.1.2)
      (fun L => {q0 L})
      (fun L hL hq x hx => by
        rw [Finset.mem_singleton.mp hx]
        have h01 := (hquad L hL).2.1
        have hm0 := (hmem_all L hL).1
        exact ⟨Finset.mem_filter.mpr ⟨hm0.1, by rw [← hq]; linarith⟩, hm0.2,
          hne_of_lt (by rw [← hq]; linarith)⟩)
      (fun _ _ _ => Finset.card_singleton _)
  · -- q2 = p (left): {q0 L, q1 L} ⊆ LeftP
    refine directional_fan_pack hB (fun L hL hq => hq ▸ (hmem_all L hL).2.2.1.2)
      (fun L => {q0 L, q1 L}) ?_ ?_
    · intro L hL hq x hx
      obtain ⟨_, h01, h12, _⟩ := hquad L hL
      obtain ⟨hm0, hm1, _, _⟩ := hmem_all L hL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨Finset.mem_filter.mpr ⟨hm0.1, by rw [← hq]; linarith⟩, hm0.2,
          hne_of_lt (by rw [← hq]; linarith)⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hm1.1, by rw [← hq]; linarith⟩, hm1.2,
          hne_of_lt (by rw [← hq]; linarith)⟩
    · intro L hL _
      have hne01 : q0 L ≠ q1 L := hne_of_lt (hquad L hL).2.1
      rw [Finset.card_insert_of_notMem (by simp [hne01]), Finset.card_singleton]
  · -- q2 = p (right): {q3 L} ⊆ RightP
    simpa only [one_mul] using directional_fan_pack (k := 1) hB
      (fun L hL hq => hq ▸ (hmem_all L hL).2.2.1.2)
      (fun L => {q3 L})
      (fun L hL hq x hx => by
        rw [Finset.mem_singleton.mp hx]
        have h23 := (hquad L hL).2.2.2
        have hm3 := (hmem_all L hL).2.2.2
        exact ⟨Finset.mem_filter.mpr ⟨hm3.1, by rw [← hq]; linarith⟩, hm3.2,
          (hne_of_lt (by rw [← hq]; linarith)).symm⟩)
      (fun _ _ _ => Finset.card_singleton _)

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
        fun _ hL => hfin.mem_toFinset.mp hL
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
    filter_upwards [eventually_ge_atTop N₀] with n large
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
      have hSN₀ : N₀ ≤ S.card := sc ▸ large
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      obtain ⟨c, q0, q1, q2, q3, hinj, hquad_full⟩ := h1 S B hB_mem
      have hquad_ord : ∀ L ∈ B,
          S.filter (fun p => p ∈ L) = {q0 L, q1 L, q2 L, q3 L} ∧
          (q0 L) 0 + c * (q0 L) 1 < (q1 L) 0 + c * (q1 L) 1 ∧
          (q1 L) 0 + c * (q1 L) 1 < (q2 L) 0 + c * (q2 L) 1 ∧
          (q2 L) 0 + c * (q2 L) 1 < (q3 L) 0 + c * (q3 L) 1 :=
        fun L hL => ⟨(hquad_full L hL).1, (hquad_full L hL).2.1,
          (hquad_full L hL).2.2.1, (hquad_full L hL).2.2.2.1⟩
      exact hN₀ S B c q0 q1 q2 q3 hSN₀ hnc hB_iff hpair hgt hinj hquad_full
        (fun (p : ℝ²) (hpS : p ∈ S) => directional_rank_bounds hB_mem hinj hquad_ord hpS)
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R28
