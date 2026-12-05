import OMAStatements.S_mo_466226
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences

open OMA.S_mo_466226
open scoped ENNReal

private theorem inverseWeight_pos (s : ℝ) (k : ℕ) : 0 < inverseWeight s k :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem chaosDegree_single {n : ℕ} (c : Fin n) (j k : ℕ) :
    chaosDegree (c, Finsupp.single j k) = k := by
  simp [chaosDegree, Finsupp.sum_single_index]

private theorem single_mem_closedBall {n : ℕ} (i : HermiteIndex n) :
    lp.single 2 i (1 : ℝ) ∈ Metric.closedBall (0 : WienerL2 n) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num)]
  simp

private theorem embedding_single {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (i : HermiteIndex n) :
    sobolevEmbedding s hs (lp.single 2 i (1 : ℝ)) =
      lp.single 2 i (inverseWeight s (chaosDegree i)) := by
  apply lp.ext
  funext j
  change inverseWeight s (chaosDegree j) * (lp.single 2 i 1 : WienerL2 n) j =
    (lp.single 2 i (inverseWeight s (chaosDegree i)) : WienerL2 n) j
  by_cases h : j = i
  · subst j
    rw [lp.single_apply_self, lp.single_apply_self, mul_one]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, mul_zero]

private theorem projection_single_of_le {n : ℕ} (N : ℕ) (i : HermiteIndex n)
    (a : ℝ) (hi : N ≤ chaosDegree i) :
    chaosProjection N (lp.single 2 i a) = 0 := by
  apply lp.ext
  funext j
  change (if chaosDegree j < N then (lp.single 2 i a : WienerL2 n) j else 0) = 0
  by_cases h : j = i
  · subst j
    rw [if_neg (not_lt_of_ge hi)]
  · rw [lp.single_apply_ne _ _ _ h, ite_self]

private theorem not_compact_sobolev_ball (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) :
    ¬ IsCompact (closure (sobolevEmbedding s hs '' Metric.closedBall (0 : WienerL2 n) 1)) := by
  let c : Fin n := ⟨0, hn⟩
  let i (j : ℕ) : HermiteIndex n := (c, Finsupp.single j 1)
  let x (j : ℕ) : WienerL2 n := lp.single 2 (i j) (inverseWeight s 1)
  have hi : Function.Injective i := by
    intro j k heq
    by_contra hne
    have hval := congrArg (fun a : HermiteIndex n => a.2 j) heq
    change Finsupp.single j 1 j = Finsupp.single k 1 j at hval
    simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hval
  have hx (j : ℕ) :
      x j ∈ sobolevEmbedding s hs '' Metric.closedBall (0 : WienerL2 n) 1 := by
    refine ⟨lp.single 2 (i j) (1 : ℝ), single_mem_closedBall (i j), ?_⟩
    rw [embedding_single, chaosDegree_single]
  have hdist (j k : ℕ) (hne : j ≠ k) : inverseWeight s 1 ≤ dist (x j) (x k) := by
    rw [dist_eq_norm]
    have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (x j - x k) (i j)
    simpa only [x, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self,
      lp.single_apply_ne _ _ _ (hi.ne hne), sub_zero,
      Real.norm_of_nonneg (inverseWeight_pos s 1).le] using h
  intro hcompact
  obtain ⟨a, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq (fun j => subset_closure (hx j))
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq
    (inverseWeight s 1) (inverseWeight_pos s 1)
  exact (not_lt_of_ge (hdist _ _ (hφ (Nat.lt_succ_self k)).ne'))
    (hk (k + 1) (Nat.le_succ k))

private theorem projection_error_le {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (N : ℕ) (g : WienerL2 n) :
    ‖chaosProjection N (sobolevEmbedding s hs g) - sobolevEmbedding s hs g‖ ≤
      inverseWeight s N * ‖g‖ := by
  calc
    _ ≤ ‖inverseWeight s N • g‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      change ‖(if chaosDegree i < N then inverseWeight s (chaosDegree i) * g i else 0) -
        inverseWeight s (chaosDegree i) * g i‖ ≤ ‖inverseWeight s N * g i‖
      by_cases hi : chaosDegree i < N
      · rw [if_pos hi, sub_self, norm_zero]
        exact norm_nonneg _
      · have hw : inverseWeight s (chaosDegree i) ≤ inverseWeight s N :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (add_le_add (Nat.cast_le.mpr (Nat.le_of_not_gt hi)) le_rfl) (by linarith)
        rw [if_neg hi, zero_sub, norm_neg, norm_mul, norm_mul,
          Real.norm_of_nonneg (inverseWeight_pos s (chaosDegree i)).le,
          Real.norm_of_nonneg (inverseWeight_pos s N).le]
        exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = inverseWeight s N * ‖g‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inverseWeight_pos s N).le]

theorem OMA.solution : type_of% @OMA.S_mo_466226.main := by
  intro n hn s hs
  refine ⟨not_compact_sobolev_ball n hn s hs, ?_⟩
  intro N _
  apply IsGreatest.csSup_eq
  constructor
  · let c : Fin n := ⟨0, hn⟩
    let i : HermiteIndex n := (c, Finsupp.single 0 N)
    have hi : chaosDegree i = N := chaosDegree_single c 0 N
    let g : WienerL2 n := lp.single 2 i 1
    refine ⟨sobolevEmbedding s hs g, ⟨g, single_mem_closedBall i, rfl⟩, ?_⟩
    change ‖chaosProjection N (sobolevEmbedding s hs (lp.single 2 i (1 : ℝ))) -
      sobolevEmbedding s hs (lp.single 2 i (1 : ℝ))‖ = inverseWeight s N
    rw [embedding_single, projection_single_of_le _ _ _ hi.ge, zero_sub, norm_neg,
      lp.norm_single (by norm_num), hi, Real.norm_of_nonneg (inverseWeight_pos s N).le]
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hg' : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hg
    exact (projection_error_le s hs N g).trans
      (mul_le_of_le_one_right (inverseWeight_pos s N).le hg')
