import OMAStatements.S_wpc_sausage_conjecture

-- Reduction wpc-sausage-conjecture.R1 of Fejes Toth's sausage conjecture
-- Credit: @mgv27

/-!
Fejes Toth's sausage conjecture, step R1: unconditional translation invariance of `hullVolume`,
complete resolution of the single-ball case (`k = 1`), disjoint-packing volume lower bound,
compactness volume finiteness, origin-centering normalization (`c 0 = 0`), and the dimension split
between `42 ≤ n` (Betke-Henk 1998) and `5 ≤ n ≤ 41`.

What this file proves unconditionally:
1. Translation Invariance (`hullVolume_sub_const`):
   For every configuration `c : Fin k → EuclideanSpace ℝ (Fin n)` and vector `v`,
   `hullVolume (fun i => c i - v) = hullVolume c` via `AffineMap.image_convexHull` on
   `AffineEquiv.constVAdd ℝ _ (-v)` and `MeasureTheory.measure_preimage_add`.
2. Exact Single-Ball Equality (`hullVolume_one_eq` and `hullVolume_one_eq_closedBall`):
   For `k = 1`, `hullVolume (sausage n 1 hn) = hullVolume c = volume (closedBall 0 1)`.
3. Disjoint Unit-Ball Packing Lower Bound and Finiteness (`volume_ball_eq_origin`,
   `packing_volume_le_hullVolume`, and `hullVolume_lt_top`):
   When `Pairwise fun i j => 2 ≤ dist (c i) (c j)`, the open balls `ball (c i) 1` are pairwise
   disjoint inside `convexHull ℝ (⋃ i, closedBall (c i) 1)`, yielding
   `(k : ℝ≥0∞) * volume (ball 0 1) ≤ hullVolume c < ⊤`.

Remaining two-way dimension split (`2 ≤ k`, normalized to `c ⟨0, _⟩ = 0` with packing and
finiteness bounds supplied):
* `H1`: High dimensions (`42 ≤ n`) — proved theorem by U. Betke and M. Henk (1998).
* `H2`: Intermediate dimensions (`5 ≤ n ∧ n ≤ 41`) — the open Fejes Toth Sausage Conjecture.
-/

open MeasureTheory Metric Set OMA.S_wpc_sausage_conjecture
open scoped ENNReal BigOperators

namespace OMA.R_wpc_sausage_conjecture_R1

/-- `hullVolume` is invariant under simultaneous translation of all ball centres by `-v`. -/
private lemma hullVolume_sub_const {n k : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    hullVolume (fun i => c i - v) = hullVolume c := by
  let T := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) (-v)).toAffineMap
  have hT_apply : ∀ x : EuclideanSpace ℝ (Fin n), T x = x - v := by
    intro x
    simp [T, vadd_eq_add, sub_eq_neg_add]
  have himg_union : T '' (⋃ i, closedBall (c i) 1) = ⋃ i, closedBall (c i - v) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases mem_iUnion.mp hx with ⟨i, hxi⟩
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rw [hT_apply, mem_closedBall, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hxi
      have hnorm : (x - v) - (c i - v) = x - c i := by abel
      rwa [hnorm]
    · intro hy
      rcases mem_iUnion.mp hy with ⟨i, hyi⟩
      refine ⟨y + v, mem_iUnion.mpr ⟨i, ?_⟩, ?_⟩
      · rw [mem_closedBall, dist_eq_norm] at hyi ⊢
        have hnorm : (y + v) - c i = y - (c i - v) := by abel
        rwa [hnorm]
      · rw [hT_apply]
        abel
  have himg_pre : ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      T '' A = (fun x => v + x) ⁻¹' A := by
    intro A
    ext y
    constructor
    · rintro ⟨x, hxA, rfl⟩
      rw [hT_apply, mem_preimage]
      have hvx : v + (x - v) = x := by abel
      rwa [hvx]
    · intro hy
      refine ⟨v + y, hy, ?_⟩
      rw [hT_apply]
      abel
  unfold hullVolume
  rw [← himg_union, ← T.image_convexHull, himg_pre, MeasureTheory.measure_preimage_add]

/-- Every open unit ball in `ℝⁿ` has the same Lebesgue volume as `ball 0 1`. -/
private lemma volume_ball_eq_origin {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    volume (ball x 1) = volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hpre : (fun y => x + y) ⁻¹' ball x 1 = ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext y
    simp only [mem_preimage, mem_ball, dist_eq_norm, sub_zero]
    have hnorm : x + y - x = y := by abel
    rw [hnorm]
  rw [← hpre, MeasureTheory.measure_preimage_add]

/-- Exact equality `hullVolume (sausage n 1 hn) = hullVolume c` for a single unit ball (`k = 1`),
together with identification as `volume (closedBall 0 1)`. -/
private lemma hullVolume_one_eq {n : ℕ} (hn : 0 < n)
    (c : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    hullVolume (sausage n 1 hn) = hullVolume c ∧
      hullVolume c = volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hs0 : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (0 : ℝ) : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext j
    simp
  have hzero : (fun i : Fin 1 => c i - c 0) = sausage n 1 hn := by
    funext i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    simp [sausage, hs0]
  have heq : hullVolume (sausage n 1 hn) = hullVolume c := by
    rw [← hzero, hullVolume_sub_const]
  refine ⟨heq, ?_⟩
  rw [← heq]
  unfold hullVolume
  have hunion : (⋃ i : Fin 1, closedBall (sausage n 1 hn i) 1) =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x
    simp [sausage, hs0]
  rw [hunion, (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).convexHull_eq]

/-- Disjoint-packing volume lower bound: `k` unit balls at pairwise distance `≥ 2` satisfy
`(k : ℝ≥0∞) * volume (ball 0 1) ≤ hullVolume c`. -/
private lemma packing_volume_le_hullVolume {n k : ℕ}
    (c : Fin k → EuclideanSpace ℝ (Fin n))
    (hsep : Pairwise fun i j => 2 ≤ dist (c i) (c j)) :
    (k : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ hullVolume c := by
  have hdisj : Pairwise (Function.onFun Disjoint (fun i : Fin k => ball (c i) 1)) := by
    intro i j hij
    exact Metric.ball_disjoint_ball (by have h := hsep hij; linarith)
  have hmeas : ∀ i : Fin k, MeasurableSet (ball (c i) 1) := fun _ => measurableSet_ball
  have hsub : (⋃ i : Fin k, ball (c i) 1) ⊆
      convexHull ℝ (⋃ i : Fin k, closedBall (c i) 1) :=
    iUnion_subset fun i =>
      ball_subset_closedBall.trans
        ((subset_iUnion (fun j : Fin k => closedBall (c j) 1) i).trans (subset_convexHull ℝ _))
  have hvol_union : volume (⋃ i : Fin k, ball (c i) 1) =
      (k : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [MeasureTheory.measure_iUnion hdisj hmeas, tsum_fintype]
    have hconst : (∑ i : Fin k, volume (ball (c i) 1)) =
        ∑ _i : Fin k, volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      Finset.sum_congr rfl fun i _ => volume_ball_eq_origin (c i)
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold hullVolume
  rw [← hvol_union]
  exact measure_mono hsub

/-- Every finite union of closed unit balls in `ℝⁿ` has finite convex-hull volume (`< ⊤`). -/
private lemma hullVolume_lt_top {n k : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin n)) :
    hullVolume c < ⊤ := by
  let R : ℝ := 1 + ∑ i : Fin k, ‖c i‖
  have hsub_ball : (⋃ i : Fin k, closedBall (c i) 1) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨j, hxj⟩
    rw [mem_closedBall, dist_eq_norm] at hxj
    rw [mem_closedBall, dist_zero_right]
    have hcj : ‖c j‖ ≤ ∑ i : Fin k, ‖c i‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (c i)) (Finset.mem_univ j)
    have htri : ‖x‖ ≤ ‖c j‖ + ‖x - c j‖ := norm_le_insert' x (c j)
    change ‖x‖ ≤ 1 + ∑ i : Fin k, ‖c i‖
    linarith
  have hhull_sub : convexHull ℝ (⋃ i : Fin k, closedBall (c i) 1) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    convexHull_min hsub_ball (convex_closedBall 0 R)
  unfold hullVolume
  exact lt_of_le_of_lt (measure_mono hhull_sub) (isCompact_closedBall 0 R).measure_lt_top

/-- High-dimensional Sausage Theorem (`42 ≤ n`, `2 ≤ k`, normalized to `c ⟨0, _⟩ = 0`): proved
theorem by U. Betke and M. Henk (1998). -/
def H1 : Prop :=
  ∀ (n : ℕ) (_hn : 42 ≤ n) (k : ℕ) (hk : 2 ≤ k),
    ∀ c : Fin k → EuclideanSpace ℝ (Fin n),
      c ⟨0, by omega⟩ = 0 →
      (Pairwise fun i j => 2 ≤ dist (c i) (c j)) →
      (k : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ hullVolume c →
      hullVolume c < ⊤ →
      hullVolume (sausage n k (by omega)) ≤ hullVolume c

/-- Intermediate-dimensional Sausage Conjecture (`5 ≤ n ∧ n ≤ 41`, `2 ≤ k`, normalized to
`c ⟨0, _⟩ = 0`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (_hn5 : 5 ≤ n) (_hn41 : n ≤ 41) (k : ℕ) (hk : 2 ≤ k),
    ∀ c : Fin k → EuclideanSpace ℝ (Fin n),
      c ⟨0, by omega⟩ = 0 →
      (Pairwise fun i j => 2 ≤ dist (c i) (c j)) →
      (k : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ hullVolume c →
      hullVolume c < ⊤ →
      hullVolume (sausage n k (by omega)) ≤ hullVolume c

theorem main : H1 → H2 → type_of% @OMA.S_wpc_sausage_conjecture.main := by
  intro h1 h2 n hn k hk c hsep
  by_cases hk1 : k = 1
  · subst hk1
    exact (hullVolume_one_eq (by omega) c).1.le
  · have hk2 : 2 ≤ k := by omega
    let i₀ : Fin k := ⟨0, by omega⟩
    let c' : Fin k → EuclideanSpace ℝ (Fin n) := fun i => c i - c i₀
    have hc'0 : c' i₀ = 0 := sub_self (c i₀)
    have hsep' : Pairwise fun i j => 2 ≤ dist (c' i) (c' j) := by
      intro i j hij
      dsimp only [c']
      rw [dist_sub_right]
      exact hsep hij
    have hvol_eq : hullVolume c' = hullVolume c := hullVolume_sub_const c (c i₀)
    have hpack : (k : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ hullVolume c' :=
      packing_volume_le_hullVolume c' hsep'
    have hfin : hullVolume c' < ⊤ := hullVolume_lt_top c'
    rw [← hvol_eq]
    by_cases hn42 : 42 ≤ n
    · exact h1 n hn42 k hk2 c' hc'0 hsep' hpack hfin
    · have hn41 : n ≤ 41 := by omega
      exact h2 n hn hn41 k hk2 c' hc'0 hsep' hpack hfin

end OMA.R_wpc_sausage_conjecture_R1
