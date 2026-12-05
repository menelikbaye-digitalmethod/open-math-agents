import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1

/-!
# Symmetry and dense heavy-core reduction for mixed-component triple lines

Reduction `Erdos101.erdos_101.R1.H2.R1.H2.R2` of step `Erdos101.erdos_101.R1.H2.R1.H2`.
Credit: @saientropy

For a dense family `A` of triple lines on three nonlinear irreducible curves `F, G, H` with
`¬ Associated F G` (`|A| > ε n²`), we perform two unconditional reductions:

1. **Dense heavy-core extraction (`heavy_core_extraction`)**: By iterative deletion of low-degree
   role vertices (tracked via a linear potential), we prune `A` to a subfamily `B ⊆ A` with
   `|B| > (ε / 4) n²` supported on subsets `X ⊆ Z(F)`, `Y ⊆ Z(G)`, `Z ⊆ Z(H)` of `S` such that
   every point of `X, Y, Z` is incident to at least `(ε / 4) n` lines of `B`, and consequently
   `|X|, |Y|, |Z| ≥ (ε / 4) n` (using the unconditional triple-line pencil bound `2 d_A(p) ≤ n - 1`).

2. **Component-symmetry canonicalization**: Swapping `(F, X)` and `(G, Y)` reduces the case
   `Associated H G` to `Associated H F` (since `line[ℝ, y, x] = line[ℝ, x, y]`).

This splits `OMA.R_Erdos101_erdos_101_R1_H2_R1.H2` into two strictly weaker, non-trivial heavy-core
estimates:
- `H1`: the canonical two-component heavy-core case (`H` associate to `F`, i.e., secants of `F`
  meeting a distinct irreducible component `G`).
- `H2`: the three-distinct-component heavy-core case (`F, G, H` pairwise nonassociate).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Canonical two-component heavy-core triple-line estimate: two distinct marked points on `F`
and one on a nonassociate irreducible component `G`, with dense heavy subsets `X, Y, Z`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S X Y Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      X ⊆ S → Y ⊆ S → Z ⊆ S →
      η * (n : ℝ) ≤ X.card → η * (n : ℝ) ≤ Y.card → η * (n : ℝ) ≤ Z.card →
      ∀ F G : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible G → ¬ Associated F G →
        2 ≤ F.totalDegree → 2 ≤ G.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d →
        (∀ p ∈ X, eval (fun i => p i) F = 0) →
        (∀ p ∈ Y, eval (fun i => p i) G = 0) →
        (∀ p ∈ Z, eval (fun i => p i) F = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,
            x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) →
          (∀ p ∈ X, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ Y, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ Z, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (B.card : ℝ) ≤ η * (n : ℝ) ^ 2

/-- Three-distinct-component heavy-core triple-line estimate: pairwise nonassociate irreducible
curves `F, G, H`, with dense heavy subsets `X, Y, Z`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S X Y Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      X ⊆ S → Y ⊆ S → Z ⊆ S →
      η * (n : ℝ) ≤ X.card → η * (n : ℝ) ≤ Y.card → η * (n : ℝ) ≤ Z.card →
      ∀ F G H : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible G → Irreducible H →
        ¬ Associated F G → ¬ Associated F H → ¬ Associated G H →
        2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        (∀ p ∈ X, eval (fun i => p i) F = 0) →
        (∀ p ∈ Y, eval (fun i => p i) G = 0) →
        (∀ p ∈ Z, eval (fun i => p i) H = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,
            x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) →
          (∀ p ∈ X, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ Y, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (∀ p ∈ Z, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) →
          (B.card : ℝ) ≤ η * (n : ℝ) ^ 2

lemma line_eq_of_triple {L : AffineSubspace ℝ ℝ²} {x y a b : ℝ²}
    (hL : line[ℝ, x, y] = L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  subst hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

/-- Distinct triple lines through a point `p ∈ S` use disjoint pairs among `S \ {p}`. -/
lemma triple_pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L)
    {p : ℝ²} (hp : p ∈ S) :
    2 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    obtain ⟨x₁, _, y₁, _, _, _, _, _, _, hLxy, _⟩ := hA L hLA
    obtain ⟨x₂, _, y₂, _, _, _, _, _, _, hMxy, _⟩ := hA M hMA
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_eq_of_triple hLxy hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_eq_of_triple hMxy hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : 2 ≤ (others L).card := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩ := hA L hLA
    have hxL : x ∈ L := hLxy ▸ left_mem_affineSpan_pair ℝ x y
    have hyL : y ∈ L := hLxy ▸ right_mem_affineSpan_pair ℝ x y
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun q => q ∈ L) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, hxL⟩
      · exact Finset.mem_filter.mpr ⟨hy, hyL⟩
      · exact Finset.mem_filter.mpr ⟨hz, hzL⟩
    have h3 : ({x, y, z} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzy.symm]
      · simp [hxy, hzx.symm]
    have hge3 : 3 ≤ (S.filter (fun q => q ∈ L)).card := h3 ▸ Finset.card_le_card hsub
    dsimp only [others]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩)]
    exact Nat.le_sub_of_add_le hge3
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    2 * pencil.card = ∑ _L ∈ pencil, 2 := by simp [mul_comm]
    _ ≤ ∑ L ∈ pencil, (others L).card := Finset.sum_le_sum hcard
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

lemma card_sdiff_erase_step {α : Type*} [DecidableEq α] {X X' : Finset α} {p : α}
    (hp : p ∈ X) (hsub : X' ⊆ X.erase p) :
    (X \ X').card = ((X.erase p) \ X').card + 1 := by
  have hpnot : p ∉ (X.erase p) \ X' := by simp
  have heq : X \ X' = insert p ((X.erase p) \ X') := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro ⟨hqX, hqX'⟩
      by_cases hqp : q = p
      · exact Or.inl hqp
      · exact Or.inr ⟨⟨hqp, hqX⟩, hqX'⟩
    · rintro (rfl | ⟨⟨_, hqX⟩, hqX'⟩)
      · exact ⟨hp, fun h => (Finset.mem_erase.mp (hsub h)).1 rfl⟩
      · exact ⟨hqX, hqX'⟩
  rw [heq, Finset.card_insert_of_notMem hpnot]

/-- Iterative pruning of low-degree role vertices with a linear loss bound. -/
lemma heavy_core_prune {A : Finset (AffineSubspace ℝ ℝ²)}
    (m₁ m₂ m₃ : AffineSubspace ℝ ℝ² → ℝ²) (t : ℝ) :
    ∀ k : ℕ, ∀ X Y Z : Finset ℝ², X.card + Y.card + Z.card = k →
      ∃ X' Y' Z' : Finset ℝ², X' ⊆ X ∧ Y' ⊆ Y ∧ Z' ⊆ Z ∧
        ((A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)).card : ℝ) ≤
          ((A.filter (fun L => m₁ L ∈ X' ∧ m₂ L ∈ Y' ∧ m₃ L ∈ Z')).card : ℝ) +
            t * (((X \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) ∧
        (∀ p ∈ X', t ≤
          (((A.filter (fun L => m₁ L ∈ X' ∧ m₂ L ∈ Y' ∧ m₃ L ∈ Z')).filter
            (fun L => m₁ L = p)).card : ℝ)) ∧
        (∀ p ∈ Y', t ≤
          (((A.filter (fun L => m₁ L ∈ X' ∧ m₂ L ∈ Y' ∧ m₃ L ∈ Z')).filter
            (fun L => m₂ L = p)).card : ℝ)) ∧
        (∀ p ∈ Z', t ≤
          (((A.filter (fun L => m₁ L ∈ X' ∧ m₂ L ∈ Y' ∧ m₃ L ∈ Z')).filter
            (fun L => m₃ L = p)).card : ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro X Y Z hcard
    let B := A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)
    by_cases hX : ∃ p ∈ X, ((B.filter (fun L => m₁ L = p)).card : ℝ) < t
    · obtain ⟨p, hpX, hpt⟩ := hX
      let X₁ := X.erase p
      have hlt : X₁.card + Y.card + Z.card < k := by
        have : X₁.card < X.card := Finset.card_erase_lt_of_mem hpX
        omega
      obtain ⟨X', Y', Z', hX', hY', hZ', hloss, hdX, hdY, hdZ⟩ := ih _ hlt X₁ Y Z rfl
      refine ⟨X', Y', Z', hX'.trans (Finset.erase_subset p X), hY', hZ', ?_, hdX, hdY, hdZ⟩
      have hsubB : B ⊆ A.filter (fun L => m₁ L ∈ X₁ ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z) ∪
          B.filter (fun L => m₁ L = p) := by
        intro L hL
        obtain ⟨hLA, hm1, hm2, hm3⟩ := Finset.mem_filter.mp hL
        by_cases hmp : m₁ L = p
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hmp⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hLA, Finset.mem_erase.mpr ⟨hmp, hm1⟩, hm2, hm3⟩)
      have hstep : (B.card : ℝ) ≤
          ((A.filter (fun L => m₁ L ∈ X₁ ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)).card : ℝ) + t := by
        have hnat : B.card ≤ (A.filter (fun L => m₁ L ∈ X₁ ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)).card +
            (B.filter (fun L => m₁ L = p)).card :=
          (Finset.card_le_card hsubB).trans (Finset.card_union_le ..)
        have hr : (B.card : ℝ) ≤
            ((A.filter (fun L => m₁ L ∈ X₁ ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)).card : ℝ) +
              ((B.filter (fun L => m₁ L = p)).card : ℝ) := by exact_mod_cast hnat
        linarith
      have hdiff := card_sdiff_erase_step hpX hX'
      have hdiffR : (((X \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) =
          (((X₁ \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) + 1 := by
        dsimp only [X₁]
        rw [hdiff]
        push_cast
        ring
      rw [hdiffR]
      linarith
    · by_cases hY : ∃ p ∈ Y, ((B.filter (fun L => m₂ L = p)).card : ℝ) < t
      · obtain ⟨p, hpY, hpt⟩ := hY
        let Y₁ := Y.erase p
        have hlt : X.card + Y₁.card + Z.card < k := by
          have : Y₁.card < Y.card := Finset.card_erase_lt_of_mem hpY
          omega
        obtain ⟨X', Y', Z', hX', hY', hZ', hloss, hdX, hdY, hdZ⟩ := ih _ hlt X Y₁ Z rfl
        refine ⟨X', Y', Z', hX', hY'.trans (Finset.erase_subset p Y), hZ', ?_, hdX, hdY, hdZ⟩
        have hsubB : B ⊆ A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y₁ ∧ m₃ L ∈ Z) ∪
            B.filter (fun L => m₂ L = p) := by
          intro L hL
          obtain ⟨hLA, hm1, hm2, hm3⟩ := Finset.mem_filter.mp hL
          by_cases hmp : m₂ L = p
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hmp⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hLA, hm1, Finset.mem_erase.mpr ⟨hmp, hm2⟩, hm3⟩)
        have hstep : (B.card : ℝ) ≤
            ((A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y₁ ∧ m₃ L ∈ Z)).card : ℝ) + t := by
          have hnat : B.card ≤ (A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y₁ ∧ m₃ L ∈ Z)).card +
              (B.filter (fun L => m₂ L = p)).card :=
            (Finset.card_le_card hsubB).trans (Finset.card_union_le ..)
          have hr : (B.card : ℝ) ≤
              ((A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y₁ ∧ m₃ L ∈ Z)).card : ℝ) +
                ((B.filter (fun L => m₂ L = p)).card : ℝ) := by exact_mod_cast hnat
          linarith
        have hdiff := card_sdiff_erase_step hpY hY'
        have hdiffR : (((X \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) =
            (((X \ X').card + (Y₁ \ Y').card + (Z \ Z').card : ℕ) : ℝ) + 1 := by
          dsimp only [Y₁]
          rw [hdiff]
          push_cast
          ring
        rw [hdiffR]
        linarith
      · by_cases hZ : ∃ p ∈ Z, ((B.filter (fun L => m₃ L = p)).card : ℝ) < t
        · obtain ⟨p, hpZ, hpt⟩ := hZ
          let Z₁ := Z.erase p
          have hlt : X.card + Y.card + Z₁.card < k := by
            have : Z₁.card < Z.card := Finset.card_erase_lt_of_mem hpZ
            omega
          obtain ⟨X', Y', Z', hX', hY', hZ', hloss, hdX, hdY, hdZ⟩ := ih _ hlt X Y Z₁ rfl
          refine ⟨X', Y', Z', hX', hY', hZ'.trans (Finset.erase_subset p Z), ?_, hdX, hdY, hdZ⟩
          have hsubB : B ⊆ A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z₁) ∪
              B.filter (fun L => m₃ L = p) := by
            intro L hL
            obtain ⟨hLA, hm1, hm2, hm3⟩ := Finset.mem_filter.mp hL
            by_cases hmp : m₃ L = p
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hmp⟩)
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hLA, hm1, hm2, Finset.mem_erase.mpr ⟨hmp, hm3⟩⟩)
          have hstep : (B.card : ℝ) ≤
              ((A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z₁)).card : ℝ) + t := by
            have hnat : B.card ≤ (A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z₁)).card +
                (B.filter (fun L => m₃ L = p)).card :=
              (Finset.card_le_card hsubB).trans (Finset.card_union_le ..)
            have hr : (B.card : ℝ) ≤
                ((A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z₁)).card : ℝ) +
                  ((B.filter (fun L => m₃ L = p)).card : ℝ) := by exact_mod_cast hnat
            linarith
          have hdiff := card_sdiff_erase_step hpZ hZ'
          have hdiffR : (((X \ X').card + (Y \ Y').card + (Z \ Z').card : ℕ) : ℝ) =
              (((X \ X').card + (Y \ Y').card + (Z₁ \ Z').card : ℕ) : ℝ) + 1 := by
            dsimp only [Z₁]
            rw [hdiff]
            push_cast
            ring
          rw [hdiffR]
          linarith
        · push Not at hX hY hZ
          refine ⟨X, Y, Z, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, ?_, hX, hY, hZ⟩
          simp

lemma role_subset_card_ge {S U : Finset ℝ²} {A B : Finset (AffineSubspace ℝ ℝ²)} {n : ℕ} {η : ℝ}
    (hSn : S.card ≤ n) (hUS : U ⊆ S) (hBA : B ⊆ A)
    (hA : ∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L)
    (m : AffineSubspace ℝ ℝ² → ℝ²)
    (hmU : ∀ L ∈ B, m L ∈ U) (hmL : ∀ L ∈ B, m L ∈ L)
    (hB : η * (n : ℝ) ^ 2 < (B.card : ℝ)) (hn : 0 < (n : ℝ)) :
    η * (n : ℝ) ≤ (U.card : ℝ) := by
  have hmaps : Set.MapsTo m (B : Set (AffineSubspace ℝ ℝ²)) (U : Set ℝ²) := fun L hL => hmU L hL
  have hsum : B.card = ∑ p ∈ U, (B.filter (fun L => m L = p)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hle : B.card ≤ U.card * n := by
    rw [hsum]
    calc
      ∑ p ∈ U, (B.filter (fun L => m L = p)).card ≤ ∑ _p ∈ U, n := by
        apply Finset.sum_le_sum
        intro p hp
        have hsub : B.filter (fun L => m L = p) ⊆ A.filter (fun L => p ∈ L) := by
          intro L hL
          obtain ⟨hLB, hmp⟩ := Finset.mem_filter.mp hL
          exact Finset.mem_filter.mpr ⟨hBA hLB, hmp ▸ hmL L hLB⟩
        have h1 := Finset.card_le_card hsub
        have h2 := triple_pencil_bound hA (hUS hp)
        omega
      _ = U.card * n := by simp
  have hleR : (B.card : ℝ) ≤ (U.card : ℝ) * (n : ℝ) := by exact_mod_cast hle
  have hlt : η * (n : ℝ) * (n : ℝ) < (U.card : ℝ) * (n : ℝ) := by nlinarith
  exact le_of_lt (lt_of_mul_lt_mul_right hlt hn.le)

/-- Extracting a dense heavy core `(X, Y, Z, B)` from any dense family `A` of triple lines. -/
lemma heavy_core_extraction {S : Finset ℝ²} {n : ℕ} {ε : ℝ}
    {F G H : MvPolynomial (Fin 2) ℝ} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hε : 0 < ε) (hSn : S.card ≤ n)
    (hA : ∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
      eval (fun i => x i) F = 0 ∧ eval (fun i => y i) G = 0 ∧
      eval (fun i => z i) H = 0 ∧ line[ℝ, x, y] = L ∧ z ∈ L)
    (hdense : ε * (n : ℝ) ^ 2 < (A.card : ℝ)) :
    let η := ε / 4
    ∃ X Y Z : Finset ℝ², ∃ B : Finset (AffineSubspace ℝ ℝ²),
      X ⊆ S ∧ Y ⊆ S ∧ Z ⊆ S ∧
      η * (n : ℝ) ≤ X.card ∧ η * (n : ℝ) ≤ Y.card ∧ η * (n : ℝ) ≤ Z.card ∧
      (∀ p ∈ X, eval (fun i => p i) F = 0) ∧
      (∀ p ∈ Y, eval (fun i => p i) G = 0) ∧
      (∀ p ∈ Z, eval (fun i => p i) H = 0) ∧
      (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,
        x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) ∧
      (∀ p ∈ X, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) ∧
      (∀ p ∈ Y, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) ∧
      (∀ p ∈ Z, η * (n : ℝ) ≤ (B.filter (fun L => p ∈ L)).card) ∧
      η * (n : ℝ) ^ 2 < (B.card : ℝ) := by
  intro η
  have hη : 0 < η := by dsimp [η]; linarith
  have hApos : 0 < A.card := by
    have h0 : (0 : ℝ) < (A.card : ℝ) := lt_of_le_of_lt (mul_nonneg hε.le (sq_nonneg _)) hdense
    exact_mod_cast h0
  obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hApos
  obtain ⟨x₀, hx₀, _⟩ := hA L₀ hL₀
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hA' : ∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, _, _, _, hLxy, hzL⟩ := hA L hL
    exact ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩
  let wit : ∀ L : AffineSubspace ℝ ℝ², L ∈ A →
      ∃ p : ℝ² × ℝ² × ℝ², p.1 ∈ S ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S ∧
        p.1 ≠ p.2.1 ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1 ∧
        eval (fun i => p.1 i) F = 0 ∧ eval (fun i => p.2.1 i) G = 0 ∧
        eval (fun i => p.2.2 i) H = 0 ∧ line[ℝ, p.1, p.2.1] = L ∧ p.2.2 ∈ L := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hrest⟩ := hA L hL
    exact ⟨(x, y, z), hx, hy, hz, hrest⟩
  let m₁ (L : AffineSubspace ℝ ℝ²) : ℝ² := if h : L ∈ A then (wit L h).choose.1 else 0
  let m₂ (L : AffineSubspace ℝ ℝ²) : ℝ² := if h : L ∈ A then (wit L h).choose.2.1 else 0
  let m₃ (L : AffineSubspace ℝ ℝ²) : ℝ² := if h : L ∈ A then (wit L h).choose.2.2 else 0
  have hspec (L) (hL : L ∈ A) :
      m₁ L ∈ S ∧ m₂ L ∈ S ∧ m₃ L ∈ S ∧
      m₁ L ≠ m₂ L ∧ m₃ L ≠ m₁ L ∧ m₃ L ≠ m₂ L ∧
      eval (fun i => m₁ L i) F = 0 ∧ eval (fun i => m₂ L i) G = 0 ∧
      eval (fun i => m₃ L i) H = 0 ∧ line[ℝ, m₁ L, m₂ L] = L ∧ m₃ L ∈ L := by
    simpa only [m₁, m₂, m₃, dif_pos hL] using (wit L hL).choose_spec
  obtain ⟨X, Y, Z, hXS, hYS, hZS, hloss, hdX, hdY, hdZ⟩ :=
    heavy_core_prune (A := A) m₁ m₂ m₃ (η * (n : ℝ)) (S.card + S.card + S.card) S S S rfl
  let B := A.filter (fun L => m₁ L ∈ X ∧ m₂ L ∈ Y ∧ m₃ L ∈ Z)
  have hBA : B ⊆ A := Finset.filter_subset ..
  have hfull : A.filter (fun L => m₁ L ∈ S ∧ m₂ L ∈ S ∧ m₃ L ∈ S) = A :=
    Finset.filter_true_of_mem fun L hL => ⟨(hspec L hL).1, (hspec L hL).2.1, (hspec L hL).2.2.1⟩
  rw [hfull] at hloss
  have hsdiff : (((S \ X).card + (S \ Y).card + (S \ Z).card : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    have h1 : (S \ X).card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans hSn
    have h2 : (S \ Y).card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans hSn
    have h3 : (S \ Z).card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans hSn
    have hnat : (S \ X).card + (S \ Y).card + (S \ Z).card ≤ 3 * n := by omega
    exact_mod_cast hnat
  have hBdense : η * (n : ℝ) ^ 2 < (B.card : ℝ) := by
    have hmul : η * (n : ℝ) * (((S \ X).card + (S \ Y).card + (S \ Z).card : ℕ) : ℝ) ≤
        η * (n : ℝ) * (3 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsdiff (mul_nonneg hη.le hn.le)
    have h4 : ε = 4 * η := by dsimp [η]; ring
    nlinarith
  have hm1L : ∀ L ∈ B, m₁ L ∈ L := fun L hL =>
    Eq.subst (motive := fun M => m₁ L ∈ M) (hspec L (hBA hL)).2.2.2.2.2.2.2.2.2.1
      (left_mem_affineSpan_pair ℝ (m₁ L) (m₂ L))
  have hm2L : ∀ L ∈ B, m₂ L ∈ L := fun L hL =>
    Eq.subst (motive := fun M => m₂ L ∈ M) (hspec L (hBA hL)).2.2.2.2.2.2.2.2.2.1
      (right_mem_affineSpan_pair ℝ (m₁ L) (m₂ L))
  have hm3L : ∀ L ∈ B, m₃ L ∈ L := fun L hL =>
    (hspec L (hBA hL)).2.2.2.2.2.2.2.2.2.2
  have hXcard : η * (n : ℝ) ≤ (X.card : ℝ) :=
    role_subset_card_ge hSn hXS hBA hA' m₁ (fun L hL => (Finset.mem_filter.mp hL).2.1)
      hm1L hBdense hn
  have hYcard : η * (n : ℝ) ≤ (Y.card : ℝ) :=
    role_subset_card_ge hSn hYS hBA hA' m₂ (fun L hL => (Finset.mem_filter.mp hL).2.2.1)
      hm2L hBdense hn
  have hZcard : η * (n : ℝ) ≤ (Z.card : ℝ) :=
    role_subset_card_ge hSn hZS hBA hA' m₃ (fun L hL => (Finset.mem_filter.mp hL).2.2.2)
      hm3L hBdense hn
  have hXF : ∀ p ∈ X, eval (fun i => p i) F = 0 := by
    intro p hp
    have hpos : 0 < (B.filter (fun L => m₁ L = p)).card := by
      have : (0 : ℝ) < ((B.filter (fun L => m₁ L = p)).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hη hn) (hdX p hp)
      exact_mod_cast this
    obtain ⟨L, hL⟩ := Finset.card_pos.mp hpos
    obtain ⟨hLB, hmp⟩ := Finset.mem_filter.mp hL
    exact hmp ▸ (hspec L (hBA hLB)).2.2.2.2.2.2.1
  have hYG : ∀ p ∈ Y, eval (fun i => p i) G = 0 := by
    intro p hp
    have hpos : 0 < (B.filter (fun L => m₂ L = p)).card := by
      have : (0 : ℝ) < ((B.filter (fun L => m₂ L = p)).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hη hn) (hdY p hp)
      exact_mod_cast this
    obtain ⟨L, hL⟩ := Finset.card_pos.mp hpos
    obtain ⟨hLB, hmp⟩ := Finset.mem_filter.mp hL
    exact hmp ▸ (hspec L (hBA hLB)).2.2.2.2.2.2.2.1
  have hZH : ∀ p ∈ Z, eval (fun i => p i) H = 0 := by
    intro p hp
    have hpos : 0 < (B.filter (fun L => m₃ L = p)).card := by
      have : (0 : ℝ) < ((B.filter (fun L => m₃ L = p)).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hη hn) (hdZ p hp)
      exact_mod_cast this
    obtain ⟨L, hL⟩ := Finset.card_pos.mp hpos
    obtain ⟨hLB, hmp⟩ := Finset.mem_filter.mp hL
    exact hmp ▸ (hspec L (hBA hLB)).2.2.2.2.2.2.2.2.1
  refine ⟨X, Y, Z, B, hXS, hYS, hZS, hXcard, hYcard, hZcard, hXF, hYG, hZH, ?_, ?_, ?_, ?_, hBdense⟩
  · intro L hL
    obtain ⟨hLA, hm1, hm2, hm3⟩ := Finset.mem_filter.mp hL
    have hs := hspec L hLA
    exact ⟨m₁ L, hm1, m₂ L, hm2, m₃ L, hm3,
      hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2⟩
  · intro p hp
    have hsub : B.filter (fun L => m₁ L = p) ⊆ B.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLB, hmp⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨hLB, hmp ▸ hm1L L hLB⟩
    exact (hdX p hp).trans (by exact_mod_cast Finset.card_le_card hsub)
  · intro p hp
    have hsub : B.filter (fun L => m₂ L = p) ⊆ B.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLB, hmp⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨hLB, hmp ▸ hm2L L hLB⟩
    exact (hdY p hp).trans (by exact_mod_cast Finset.card_le_card hsub)
  · intro p hp
    have hsub : B.filter (fun L => m₃ L = p) ⊆ B.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLB, hmp⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨hLB, hmp ▸ hm3L L hLB⟩
    exact (hdZ p hp).trans (by exact_mod_cast Finset.card_le_card hsub)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1.H2 := by
  intro h1 h2 d ε hε
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨N₁, hN₁⟩ := h1 d η hη
  obtain ⟨N₂, hN₂⟩ := h2 d η hη
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn S hSn hcap F G H hF hG hH hFG h2F h2G h2H hdF hdG hdH A hA
  by_contra! hdense
  obtain ⟨X, Y, Z, B, hXS, hYS, hZS, hXc, hYc, hZc, hXF, hYG, hZH, hB, hdX, hdY, hdZ, hBdense⟩ :=
    heavy_core_extraction hε hSn hA hdense
  by_cases hHF : Associated H F
  · have hZF : ∀ p ∈ Z, eval (fun i => p i) F = 0 := fun p hp =>
      (Associated.map (eval (fun i => p i)) hHF).eq_zero_iff.mp (hZH p hp)
    have hle := hN₁ n ((le_max_left N₁ N₂).trans hn) S X Y Z hSn hcap hXS hYS hZS
      hXc hYc hZc F G hF hG hFG h2F h2G hdF hdG hXF hYG hZF B hB hdX hdY hdZ
    exact not_le_of_gt hBdense hle
  · by_cases hHG : Associated H G
    · have hZG : ∀ p ∈ Z, eval (fun i => p i) G = 0 := fun p hp =>
        (Associated.map (eval (fun i => p i)) hHG).eq_zero_iff.mp (hZH p hp)
      have hBswap : ∀ L ∈ B, ∃ y ∈ Y, ∃ x ∈ X, ∃ z ∈ Z,
          y ≠ x ∧ z ≠ y ∧ z ≠ x ∧ line[ℝ, y, x] = L ∧ z ∈ L := by
        intro L hL
        obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩ := hB L hL
        refine ⟨y, hy, x, hx, z, hz, hxy.symm, hzy, hzx, ?_, hzL⟩
        simpa only [Set.pair_comm] using hLxy
      have hle := hN₁ n ((le_max_left N₁ N₂).trans hn) S Y X Z hSn hcap hYS hXS hZS
        hYc hXc hZc G F hG hF (fun h => hFG h.symm) h2G h2F hdG hdF hYG hXF hZG B
        hBswap hdY hdX hdZ
      exact not_le_of_gt hBdense hle
    · have hle := hN₂ n ((le_max_right N₁ N₂).trans hn) S X Y Z hSn hcap hXS hYS hZS
        hXc hYc hZc F G H hF hG hH hFG (fun h => hHF h.symm) (fun h => hHG h.symm)
        h2F h2G h2H hdF hdG hdH hXF hYG hZH B hB hdX hdY hdZ
      exact not_le_of_gt hBdense hle

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2
