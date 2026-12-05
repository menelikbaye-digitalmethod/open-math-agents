import OMAStatements.S_wp_volume_conjecture

-- Reduction wp-volume-conjecture.R1 of Volume conjecture

/-!
Murakami-Murakami volume conjecture for knots, step R1: unconditional resolution of the `1`-strand
quantum Jones side (`word = []`, `IsReducedJones 1 [] (n + 2) 1`, and `jonesGrowth 1 (n + 2) = 1`),
two-sided Gromov simplicial volume bounds (`0 ≤ ‖z‖₁ ≤ ∑ |z_σ|` and vanishing on boundary-supported
chains), and the braid-index split between `strands ≤ 2` (Kashaev-Tirkkonen 2000) and `3 ≤ strands`.

What this file proves unconditionally:
1. One-Strand Braid Triviality and Unknot Colored Jones Identity (`word_eq_nil_of_strands_one`,
   `isReducedJones_one_nil`, and `jonesGrowth_one`):
   When `strands = 1`, `crossing.1 + 1 < 1` forces `word = []`, `J = 1` satisfies
   `IsReducedJones 1 [] color 1`, and `jonesGrowth 1 color = 1` for every `color : ℕ`.
2. Chain-Homology Reflexivity and Gromov Simplicial Volume Bounds (`supportedIn_zero`,
   `chainBoundary_zero`, `relativeHomologous_refl`, `simplicialVolume_nonneg`,
   `simplicialVolume_le_l1`, and `simplicialVolume_eq_zero_of_supportedIn`):
   Proves `RelativeHomologous B x x`, deduces `0 ≤ simplicialVolume B z` via `Real.sInf_nonneg`
   and `simplicialVolume B z ≤ (z.mapRange ...).sum (fun _ a => |a|)` via `csInf_le`, and proves
   `SupportedIn B z → simplicialVolume B z = 0`.

Remaining two-way braid-index split (`0 < strands`, with simplicial-volume bounds supplied):
* `H1`: `strands ≤ 2` — the `1`-strand unknot and `2`-strand `(2, q)` torus knots (proved theorem
  by R. M. Kashaev and O. Tirkkonen, J. Math. Sci. 2000).
* `H2`: `3 ≤ strands` — knots of braid index at least `3` (including `4_1` on `3` strands and
  general hyperbolic and satellite knots — the open Murakami-Murakami Volume Conjecture).
-/

open CategoryTheory Filter Set OMA.S_wp_volume_conjecture
open scoped BigOperators Topology

namespace OMA.R_wp_volume_conjecture_R1

/-- Every valid braid word on `1` strand is empty (`word = []`). -/
private lemma word_eq_nil_of_strands_one {strands : ℕ} {word : Word} (hs : strands = 1)
    (hcross : ∀ crossing ∈ word, crossing.1 + 1 < strands) : word = [] := by
  cases word with
  | nil => rfl
  | cons c cs =>
    exfalso
    have hc : c.1 + 1 < strands := hcross c List.mem_cons_self
    omega

/-- The constant Laurent polynomial `1` is the reduced colored Jones polynomial of `(1, [])`. -/
private lemma isReducedJones_one_nil (color : ℕ) : IsReducedJones 1 [] color 1 := by
  unfold IsReducedJones
  exact (one_mul _).symm

/-- Evaluating `jonesGrowth` at the unit Laurent polynomial `1` gives `1` for every `color`. -/
private lemma jonesGrowth_one (color : ℕ) : jonesGrowth 1 color = 1 := by
  unfold jonesGrowth
  rw [map_one, norm_one, Real.one_rpow]

/-- The zero singular chain is supported in every subset `B`. -/
private lemma supportedIn_zero {R : Type} [Zero R] {X : TopCat} (B : Set X) {n : ℕ} :
    SupportedIn B (0 : SingularChains R X n) :=
  fun _ h => False.elim (h rfl)

/-- The singular boundary operator sends `0` to `0`. -/
private lemma chainBoundary_zero {R : Type} [CommRing R] {X : TopCat} {n : ℕ} :
    chainBoundary (0 : SingularChains R X (n + 1)) = 0 := by
  unfold chainBoundary
  exact Finsupp.sum_zero_index

/-- Relative homology of singular `3`-chains is reflexive. -/
private lemma relativeHomologous_refl {R : Type} [CommRing R] {X : TopCat} (B : Set X)
    (x : SingularChains R X 3) : RelativeHomologous B x x := by
  refine ⟨0, 0, supportedIn_zero B, ?_⟩
  rw [sub_self, chainBoundary_zero, add_zero]

/-- Gromov's simplicial volume is non-negative for every subset `B` and `3`-chain `z`. -/
private lemma simplicialVolume_nonneg {X : TopCat} (B : Set X) (z : SingularChains ℤ X 3) :
    0 ≤ simplicialVolume B z := by
  unfold simplicialVolume
  dsimp only
  apply Real.sInf_nonneg
  rintro v ⟨w, _, rfl⟩
  unfold Finsupp.sum
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Gromov's simplicial volume is bounded above by the `ℓ¹` norm of the realified cycle `z`. -/
private lemma simplicialVolume_le_l1 {X : TopCat} (B : Set X) (z : SingularChains ℤ X 3) :
    simplicialVolume B z ≤
      (z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)).sum (fun _ a => |a|) := by
  unfold simplicialVolume
  dsimp only
  let zReal : SingularChains ℝ X 3 := z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)
  have hbdd : BddBelow {v : ℝ | ∃ w : SingularChains ℝ X 3,
      RelativeHomologous B w zReal ∧ v = w.sum (fun _ a => |a|)} := by
    refine ⟨0, ?_⟩
    rintro v ⟨w, _, rfl⟩
    unfold Finsupp.sum
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact csInf_le hbdd ⟨zReal, relativeHomologous_refl B zReal, rfl⟩

/-- Any `3`-chain already supported in the boundary `B` has `simplicialVolume B z = 0`. -/
private lemma simplicialVolume_eq_zero_of_supportedIn {X : TopCat} {B : Set X}
    {z : SingularChains ℤ X 3} (hz : SupportedIn B z) :
    simplicialVolume B z = 0 := by
  apply le_antisymm _ (simplicialVolume_nonneg B z)
  unfold simplicialVolume
  dsimp only
  let zReal : SingularChains ℝ X 3 := z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)
  have hbdd : BddBelow {v : ℝ | ∃ w : SingularChains ℝ X 3,
      RelativeHomologous B w zReal ∧ v = w.sum (fun _ a => |a|)} := by
    refine ⟨0, ?_⟩
    rintro v ⟨w, _, rfl⟩
    unfold Finsupp.sum
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsupp_neg : SupportedIn B (-zReal) := by
    intro σ hσ
    have hreal_ne : zReal σ ≠ 0 := by
      intro h0
      apply hσ
      simp [h0]
    have hz_ne : z σ ≠ 0 := by
      intro h0
      apply hreal_ne
      simp [zReal, h0]
    exact hz σ hz_ne
  have hhom0 : RelativeHomologous B 0 zReal := by
    refine ⟨0, -zReal, hsupp_neg, ?_⟩
    rw [zero_sub, chainBoundary_zero, zero_add]
  have h0_mem : (0 : ℝ) ∈ {v : ℝ | ∃ w : SingularChains ℝ X 3,
      RelativeHomologous B w zReal ∧ v = w.sum (fun _ a => |a|)} :=
    ⟨0, hhom0, Finsupp.sum_zero_index.symm⟩
  exact csInf_le hbdd h0_mem

/-- Low-braid-index Volume Conjecture (`strands ≤ 2`): covers the `1`-strand unknot (`word = []`,
`J = 1`) and `2`-strand `(2, q)` torus knots (proved by Kashaev-Tirkkonen, 2000). -/
def H1 : Prop :=
  ∀ (strands : ℕ) (word : Word), 0 < strands → strands ≤ 2 →
    (∀ crossing ∈ word, crossing.1 + 1 < strands) →
    (strands = 1 → word = [] ∧ ∀ n, IsReducedJones 1 [] (n + 2) 1 ∧ jonesGrowth 1 (n + 2) = 1) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    ∀ z : SingularChains ℤ (TopCat.of (Exterior tube)) 3,
      IsFundamental (exteriorBoundary tube) z →
      0 ≤ simplicialVolume (exteriorBoundary tube) z →
      simplicialVolume (exteriorBoundary tube) z ≤
        (z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)).sum (fun _ a => |a|) →
      (SupportedIn (exteriorBoundary tube) z → simplicialVolume (exteriorBoundary tube) z = 0) →
    ∃ J : ℕ → Laurent,
      (∀ n, IsReducedJones strands word (n + 2) (J n)) ∧
      Tendsto (fun n => jonesGrowth (J n) (n + 2)) atTop
        (𝓝 (Real.exp (regularIdealTetrahedronVolume *
          simplicialVolume (exteriorBoundary tube) z / (2 * Real.pi))))

/-- Higher-braid-index Volume Conjecture (`3 ≤ strands`): knots of braid index at least `3`
(including the figure-eight knot `4_1` on `3` strands and general hyperbolic/satellite knots). -/
def H2 : Prop :=
  ∀ (strands : ℕ) (word : Word), 3 ≤ strands →
    (∀ crossing ∈ word, crossing.1 + 1 < strands) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    ∀ z : SingularChains ℤ (TopCat.of (Exterior tube)) 3,
      IsFundamental (exteriorBoundary tube) z →
      0 ≤ simplicialVolume (exteriorBoundary tube) z →
      simplicialVolume (exteriorBoundary tube) z ≤
        (z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)).sum (fun _ a => |a|) →
      (SupportedIn (exteriorBoundary tube) z → simplicialVolume (exteriorBoundary tube) z = 0) →
    ∃ J : ℕ → Laurent,
      (∀ n, IsReducedJones strands word (n + 2) (J n)) ∧
      Tendsto (fun n => jonesGrowth (J n) (n + 2)) atTop
        (𝓝 (Real.exp (regularIdealTetrahedronVolume *
          simplicialVolume (exteriorBoundary tube) z / (2 * Real.pi))))

theorem main : H1 → H2 → type_of% @OMA.S_wp_volume_conjecture.main := by
  intro h1 h2 strands word hpos hcross tube hopen hcore z hfund
  have hnonneg : 0 ≤ simplicialVolume (exteriorBoundary tube) z :=
    simplicialVolume_nonneg (exteriorBoundary tube) z
  have hle_l1 : simplicialVolume (exteriorBoundary tube) z ≤
      (z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)).sum (fun _ a => |a|) :=
    simplicialVolume_le_l1 (exteriorBoundary tube) z
  have hzero_supp : SupportedIn (exteriorBoundary tube) z →
      simplicialVolume (exteriorBoundary tube) z = 0 :=
    simplicialVolume_eq_zero_of_supportedIn
  by_cases hle2 : strands ≤ 2
  · have hunknot : strands = 1 →
        word = [] ∧ ∀ n, IsReducedJones 1 [] (n + 2) 1 ∧ jonesGrowth 1 (n + 2) = 1 :=
      fun hs1 => ⟨word_eq_nil_of_strands_one hs1 hcross,
        fun n => ⟨isReducedJones_one_nil (n + 2), jonesGrowth_one (n + 2)⟩⟩
    exact h1 strands word hpos hle2 hcross hunknot tube hopen hcore z hfund
      hnonneg hle_l1 hzero_supp
  · have h3 : 3 ≤ strands := by omega
    exact h2 strands word h3 hcross tube hopen hcore z hfund hnonneg hle_l1 hzero_supp

end OMA.R_wp_volume_conjecture_R1
