import OMAStatements.S_mo_281596
import Mathlib

/- Levinson asymptotic integration with constant diagonal part. Plan: (B) lemma levinson solves
g' = g alpha - H g near plus infinity with g -> 1 by a contraction for the entrywise integral equation;
(A) lemma globalEx gives global solutions of linear systems (Picard-Lindelof steps glued by uniqueness);
(C) lemma core extends g to the whole line and gets invertibility from the adjoint system. -/

namespace OMA.P_mo_281596

open Filter Topology

/-- the right side X A + B X written entrywise on plain functions -/
noncomputable def vf (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (x : Fin n → Fin n → ℂ) :
    Fin n → Fin n → ℂ := fun i j => ∑ k, x i k * A t k j + ∑ k, B t i k * x k j

lemma entry_bound (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → Fin n → ℂ) (i j : Fin n) :
    ‖∑ k, d i k * A k j + ∑ k, B i k * d k j‖ ≤
      ((∑ k, ∑ l, ‖A k l‖) + (∑ k, ∑ l, ‖B k l‖)) * ‖d‖ := by
  have hd : ∀ p q, ‖d p q‖ ≤ ‖d‖ := fun p q => (norm_le_pi_norm (d p) q).trans (norm_le_pi_norm d p)
  have h1 : ‖∑ k, d i k * A k j‖ ≤ (∑ k, ∑ l, ‖A k l‖) * ‖d‖ := by
    calc ‖∑ k, d i k * A k j‖ ≤ ∑ k, ‖d i k * A k j‖ := norm_sum_le _ _
      _ ≤ ∑ k, (∑ l, ‖A k l‖) * ‖d‖ := by
          apply Finset.sum_le_sum
          intro k _
          rw [norm_mul, mul_comm]
          exact mul_le_mul (Finset.single_le_sum (f := fun l => ‖A k l‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) (hd i k) (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = (∑ k, ∑ l, ‖A k l‖) * ‖d‖ := by rw [Finset.sum_mul]
  have h2 : ‖∑ k, B i k * d k j‖ ≤ (∑ k, ∑ l, ‖B k l‖) * ‖d‖ := by
    calc ‖∑ k, B i k * d k j‖ ≤ ∑ k, ‖B i k * d k j‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖B i k‖ * ‖d‖ := by
          apply Finset.sum_le_sum
          intro k _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hd k j) (norm_nonneg _)
      _ = (∑ k, ‖B i k‖) * ‖d‖ := by rw [Finset.sum_mul]
      _ ≤ (∑ k, ∑ l, ‖B k l‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun k => ∑ l, ‖B k l‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
            (norm_nonneg _)
  calc ‖∑ k, d i k * A k j + ∑ k, B i k * d k j‖
      ≤ ‖∑ k, d i k * A k j‖ + ‖∑ k, B i k * d k j‖ := norm_add_le _ _
    _ ≤ ((∑ k, ∑ l, ‖A k l‖) + (∑ k, ∑ l, ‖B k l‖)) * ‖d‖ := by
        rw [add_mul]
        exact add_le_add h1 h2

/-- size of the coefficients at time t -/
noncomputable def sz (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : ℝ :=
  (∑ k, ∑ l, ‖A t k l‖) + (∑ k, ∑ l, ‖B t k l‖)

lemma sz_cont (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B) :
    Continuous (sz n A B) := by
  unfold sz
  apply Continuous.add
  · exact continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun l _ => (hA.matrix_elem k l).norm))
  · exact continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun l _ => (hB.matrix_elem k l).norm))

lemma vf_lip (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (K : NNReal)
    (hK : sz n A B t ≤ K) : LipschitzWith K (vf n A B t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hnn : 0 ≤ (K : ℝ) * ‖x - y‖ := mul_nonneg K.2 (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro j
  have e : (vf n A B t x - vf n A B t y) i j =
      ∑ k, (x - y) i k * A t k j + ∑ k, B t i k * (x - y) k j := by
    simp only [vf, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (entry_bound n (A t) (B t) (x - y) i j).trans ?_
  exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)

lemma vf_zero (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : vf n A B t 0 = 0 := by
  funext i j
  simp [vf]

lemma vf_cont (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B)
    (x : Fin n → Fin n → ℂ) : Continuous (fun t => vf n A B t x) := by
  unfold vf
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_finsetSum _ fun k _ => continuous_const.mul (hA.matrix_elem k j)).add
    (continuous_finsetSum _ fun k _ => (hB.matrix_elem i k).mul continuous_const)

lemma uniq_Ioo (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B)
    (a b t0 : ℝ) (ht0 : t0 ∈ Set.Ioo a b) (X Y : ℝ → Fin n → Fin n → ℂ)
    (hX : ∀ t ∈ Set.Ioo a b, HasDerivAt X (vf n A B t (X t)) t)
    (hY : ∀ t ∈ Set.Ioo a b, HasDerivAt Y (vf n A B t (Y t)) t)
    (h0 : X t0 = Y t0) : ∀ t ∈ Set.Ioo a b, X t = Y t := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (sz_cont n A B hA hB).continuousOn
  have hv : ∀ s ∈ Set.Ioo a b, LipschitzOnWith K.toNNReal (vf n A B s) Set.univ := by
    intro s hs
    apply (vf_lip n A B s K.toNNReal _).lipschitzOnWith
    exact ((le_abs_self _).trans (hK s ⟨hs.1.le, hs.2.le⟩)).trans (Real.le_coe_toNNReal K)
  have key := ODE_solution_unique_of_mem_Ioo (v := vf n A B) (s := fun _ => Set.univ) hv
    (t₀ := t0) ht0
    (fun s hs => ⟨hX s hs, Set.mem_univ _⟩)
    (fun s hs => ⟨hY s hs, Set.mem_univ _⟩) h0
  exact fun t ht => key ht

lemma localEx (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B)
    (K : NNReal) (hK : ∀ t, sz n A B t ≤ K) (t1 : ℝ) (x1 : Fin n → Fin n → ℂ) :
    ∃ x : ℝ → Fin n → Fin n → ℂ, x t1 = x1 ∧
      ∀ t ∈ Set.Ioo (t1 - 1 / (2 * (K : ℝ) + 1)) (t1 + 1 / (2 * (K : ℝ) + 1)),
        HasDerivAt x (vf n A B t (x t)) t := by
  have hK0 : (0 : ℝ) ≤ K := K.2
  set δ : ℝ := 1 / (2 * (K : ℝ) + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hmem : t1 ∈ Set.Icc (t1 - δ) (t1 + δ) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof (vf n A B) (⟨t1, hmem⟩ : Set.Icc (t1 - δ) (t1 + δ)) x1
      (‖x1‖₊ + 1) 0 (K * (2 * ‖x1‖₊ + 1)) K := by
    refine ⟨fun t _ => (vf_lip n A B t K (hK t)).lipschitzOnWith,
      fun x _ => (vf_cont n A B hA hB x).continuousOn, ?_, ?_⟩
    · intro t _ x hx
      have h1 := (vf_lip n A B t K (hK t)).dist_le_mul x 0
      rw [vf_zero, dist_zero_right, dist_zero_right] at h1
      have h2 : ‖x‖ ≤ 2 * ‖x1‖ + 1 := by
        have h3 : ‖x - x1‖ ≤ ‖x1‖ + 1 := by
          have h5 := Metric.mem_closedBall.1 hx
          rw [dist_eq_norm] at h5
          simpa using h5
        have h4 := norm_le_insert' x x1
        linarith
      refine h1.trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_left h2 hK0
    · have e1 : t1 + δ - t1 = δ := by ring
      have e2 : t1 - (t1 - δ) = δ := by ring
      change ((K * (2 * ‖x1‖₊ + 1) : NNReal) : ℝ) * max (t1 + δ - t1) (t1 - (t1 - δ)) ≤
        ((‖x1‖₊ + 1 : NNReal) : ℝ) - ((0 : NNReal) : ℝ)
      rw [e1, e2, max_self]
      push_cast
      rw [sub_zero, hδ, mul_one_div, div_le_iff₀ (by positivity)]
      have := norm_nonneg x1
      nlinarith
  obtain ⟨x, hx0, hx⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨x, hx0, fun t ht => (hx t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

lemma glue (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (a b c d : ℝ) (hcb : c < b)
    (x y : ℝ → Fin n → Fin n → ℂ)
    (hx : ∀ t ∈ Set.Ioo a b, HasDerivAt x (vf n A B t (x t)) t)
    (hy : ∀ t ∈ Set.Ioo c d, HasDerivAt y (vf n A B t (y t)) t)
    (hxy : ∀ t ∈ Set.Ioo c b, x t = y t) :
    ∃ z : ℝ → Fin n → Fin n → ℂ, (∀ t ∈ Set.Ioo a b, z t = x t) ∧ (∀ t ∈ Set.Ioo c d, z t = y t) ∧
      ∀ t ∈ Set.Ioo a d, HasDerivAt z (vf n A B t (z t)) t := by
  classical
  refine ⟨fun t => if t < b then x t else y t, fun t ht => if_pos ht.2, ?_, ?_⟩
  · intro t ht
    change (if t < b then x t else y t) = y t
    by_cases h : t < b
    · rw [if_pos h]
      exact hxy t ⟨ht.1, h⟩
    · rw [if_neg h]
  · intro t ht
    by_cases h : t < b
    · have he : (fun t => if t < b then x t else y t) =ᶠ[𝓝 t] x := by
        filter_upwards [Iio_mem_nhds h] with s hs
        exact if_pos hs
      have zt : (fun t => if t < b then x t else y t) t = x t := if_pos h
      rw [zt]
      exact (hx t ⟨ht.1, h⟩).congr_of_eventuallyEq he
    · have hct : c < t := lt_of_lt_of_le hcb (not_lt.1 h)
      have he : (fun t => if t < b then x t else y t) =ᶠ[𝓝 t] y := by
        filter_upwards [Ioi_mem_nhds hct] with s hs
        by_cases hsb : s < b
        · rw [if_pos hsb]
          exact hxy s ⟨hs, hsb⟩
        · exact if_neg hsb
      have zt : (fun t => if t < b then x t else y t) t = y t := if_neg h
      rw [zt]
      exact (hy t ⟨hct, ht.2⟩).congr_of_eventuallyEq he

/-- solutions through every point on every interval of half length c -/
def QQ (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (c : ℝ) : Prop :=
  ∀ (t1 : ℝ) (x1 : Fin n → Fin n → ℂ), ∃ x : ℝ → Fin n → Fin n → ℂ, x t1 = x1 ∧
    ∀ t ∈ Set.Ioo (t1 - c) (t1 + c), HasDerivAt x (vf n A B t (x t)) t

lemma ext_step (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B)
    (c : ℝ) (hc : 0 < c) (hQ : QQ n A B c) : QQ n A B (c * (3 / 2)) := by
  intro t1 x1
  obtain ⟨x, hx0, hx⟩ := hQ t1 x1
  obtain ⟨y, hy0, hy⟩ := hQ (t1 + c / 2) (x (t1 + c / 2))
  obtain ⟨w, hw0, hw⟩ := hQ (t1 - c / 2) (x (t1 - c / 2))
  have hxy : ∀ t ∈ Set.Ioo (t1 - c / 2) (t1 + c), x t = y t :=
    uniq_Ioo n A B hA hB (t1 - c / 2) (t1 + c) (t1 + c / 2) ⟨by linarith, by linarith⟩ x y
      (fun t ht => hx t ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => hy t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hy0.symm
  obtain ⟨z1, hz1x, -, hz1⟩ := glue n A B (t1 - c) (t1 + c) (t1 - c / 2) (t1 + c / 2 + c)
    (by linarith) x y hx (fun t ht => hy t ⟨by linarith [ht.1], ht.2⟩) hxy
  have hwz : ∀ t ∈ Set.Ioo (t1 - c) (t1 + c / 2), w t = z1 t :=
    uniq_Ioo n A B hA hB (t1 - c) (t1 + c / 2) (t1 - c / 2) ⟨by linarith, by linarith⟩ w z1
      (fun t ht => hw t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht => hz1 t ⟨ht.1, by linarith [ht.2]⟩)
      (by rw [hw0, hz1x _ ⟨by linarith, by linarith⟩])
  obtain ⟨z, -, hzz1, hz⟩ := glue n A B (t1 - c / 2 - c) (t1 + c / 2) (t1 - c) (t1 + c / 2 + c)
    (by linarith) w z1 (fun t ht => hw t ⟨ht.1, by linarith [ht.2]⟩) hz1 hwz
  refine ⟨z, ?_, fun t ht => hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  rw [hzz1 t1 ⟨by linarith, by linarith⟩, hz1x t1 ⟨by linarith, by linarith⟩, hx0]

lemma bddEx (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B)
    (K : NNReal) (hK : ∀ t, sz n A B t ≤ K) (c : ℝ) : QQ n A B c := by
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hδ : (0 : ℝ) < 1 / (2 * (K : ℝ) + 1) := by positivity
  have hm : ∀ m : ℕ, QQ n A B (1 / (2 * (K : ℝ) + 1) * (3 / 2) ^ m) := by
    intro m
    induction m with
    | zero =>
      intro t1 x1
      obtain ⟨x, hx0, hx⟩ := localEx n A B hA hB K hK t1 x1
      exact ⟨x, hx0, fun t ht => hx t (by simpa using ht)⟩
    | succ m ih =>
      have h := ext_step n A B hA hB _ (by positivity) ih
      rw [pow_succ, ← mul_assoc]
      exact h
  obtain ⟨m, hmc⟩ := pow_unbounded_of_one_lt (c / (1 / (2 * (K : ℝ) + 1))) (by norm_num : (1 : ℝ) < 3 / 2)
  have hc : c < 1 / (2 * (K : ℝ) + 1) * (3 / 2) ^ m := by
    rw [div_lt_iff₀ hδ] at hmc
    linarith
  intro t1 x1
  obtain ⟨x, hx0, hx⟩ := hm m t1 x1
  exact ⟨x, hx0, fun t ht => hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

lemma winEx (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B)
    (t0 : ℝ) (X0 : Fin n → Fin n → ℂ) (N : ℕ) :
    ∃ x : ℝ → Fin n → Fin n → ℂ, x t0 = X0 ∧
      ∀ t ∈ Set.Ioo (t0 - (N + 1)) (t0 + (N + 1)), HasDerivAt x (vf n A B t (x t)) t := by
  have hcl : Continuous (fun t : ℝ => max (t0 - (N + 1)) (min t (t0 + (N + 1)))) :=
    continuous_const.max (continuous_id.min continuous_const)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := t0 - (N + 1)) (b := t0 + (N + 1))).exists_bound_of_continuousOn
    (sz_cont n A B hA hB).continuousOn
  have hKb : ∀ t, sz n (fun t => A (max (t0 - (N + 1)) (min t (t0 + (N + 1)))))
      (fun t => B (max (t0 - (N + 1)) (min t (t0 + (N + 1))))) t ≤ K.toNNReal := by
    intro t
    have hin : max (t0 - (N + 1)) (min t (t0 + (N + 1))) ∈ Set.Icc (t0 - (N + 1)) (t0 + (N + 1)) := by
      refine ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (min_le_right _ _)⟩
    exact ((le_abs_self _).trans (hK _ hin)).trans (Real.le_coe_toNNReal K)
  obtain ⟨x, hx0, hx⟩ := bddEx n _ _ (hA.comp hcl) (hB.comp hcl) K.toNNReal hKb (N + 1) t0 X0
  refine ⟨x, hx0, fun t ht => ?_⟩
  have e : max (t0 - (N + 1)) (min t (t0 + (N + 1))) = t := by
    rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
  have e2 : vf n (fun t => A (max (t0 - (N + 1)) (min t (t0 + (N + 1)))))
      (fun t => B (max (t0 - (N + 1)) (min t (t0 + (N + 1))))) t (x t) = vf n A B t (x t) := by
    unfold vf
    simp only [e]
  rw [← e2]
  exact hx t ht

lemma globalEx_pi (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B)
    (t0 : ℝ) (X0 : Fin n → Fin n → ℂ) :
    ∃ X : ℝ → Fin n → Fin n → ℂ, X t0 = X0 ∧ ∀ t : ℝ, HasDerivAt X (vf n A B t (X t)) t := by
  choose x hx0 hx using winEx n A B hA hB t0 X0
  have hin : ∀ t : ℝ, t ∈ Set.Ioo (t0 - ((⌈|t - t0|⌉₊ : ℕ) + 1)) (t0 + ((⌈|t - t0|⌉₊ : ℕ) + 1)) := by
    intro t
    have h1 := Nat.le_ceil (|t - t0|)
    have h2 := abs_lt.1 (lt_of_le_of_lt h1 (lt_add_one _))
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hagree : ∀ N M : ℕ, N ≤ M → ∀ t ∈ Set.Ioo (t0 - ((N : ℝ) + 1)) (t0 + ((N : ℝ) + 1)),
      x N t = x M t := by
    intro N M hNM
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact uniq_Ioo n A B hA hB _ _ t0 ⟨by linarith, by linarith⟩ (x N) (x M) (hx N)
      (fun t ht => hx M t ⟨by linarith [ht.1], by linarith [ht.2]⟩) ((hx0 N).trans (hx0 M).symm)
  refine ⟨fun t => x ⌈|t - t0|⌉₊ t, hx0 _, fun t => ?_⟩
  have he : (fun t => x ⌈|t - t0|⌉₊ t) =ᶠ[𝓝 t] x ⌈|t - t0|⌉₊ := by
    filter_upwards [Ioo_mem_nhds (hin t).1 (hin t).2] with s hs
    rcases le_total ⌈|s - t0|⌉₊ ⌈|t - t0|⌉₊ with h | h
    · exact hagree _ _ h s (hin s)
    · exact (hagree _ _ h s hs).symm
  exact (hx _ t (hin t)).congr_of_eventuallyEq he

/-- (A) global existence for the linear system X' = X A + B X. -/
lemma globalEx (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B)
    (t0 : ℝ) (X0 : Matrix (Fin n) (Fin n) ℂ) :
    ∃ X : ℝ → Matrix (Fin n) (Fin n) ℂ, X t0 = X0 ∧
      ∀ t : ℝ, ∀ i j, HasDerivAt (fun s => X s i j) ((X t * A t + B t * X t) i j) t := by
  obtain ⟨X, hX0, hX⟩ := globalEx_pi n A B hA hB t0 X0
  refine ⟨X, hX0, fun t i j => ?_⟩
  have h := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hX t) i) j
  exact h

lemma uniq_pi (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B)
    (T t0 : ℝ) (ht0 : T < t0) (X Y : ℝ → Fin n → Fin n → ℂ)
    (hX : ∀ t : ℝ, T < t → HasDerivAt X (vf n A B t (X t)) t)
    (hY : ∀ t : ℝ, T < t → HasDerivAt Y (vf n A B t (Y t)) t)
    (h0 : X t0 = Y t0) : ∀ t : ℝ, T < t → X t = Y t := by
  intro t ht
  have hm : T < min t t0 := lt_min ht ht0
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (T + min t t0) / 2) (b := max t t0 + 1)).exists_bound_of_continuousOn
    (sz_cont n A B hA hB).continuousOn
  have hv : ∀ s ∈ Set.Ioo ((T + min t t0) / 2) (max t t0 + 1),
      LipschitzOnWith K.toNNReal (vf n A B s) Set.univ := by
    intro s hs
    apply (vf_lip n A B s K.toNNReal _).lipschitzOnWith
    exact ((le_abs_self _).trans (hK s ⟨hs.1.le, hs.2.le⟩)).trans (Real.le_coe_toNNReal K)
  have hgt : ∀ s ∈ Set.Ioo ((T + min t t0) / 2) (max t t0 + 1), T < s := by
    intro s hs
    have := hs.1
    linarith
  have h1 := min_le_left t t0
  have h2 := min_le_right t t0
  have h3 := le_max_left t t0
  have h4 := le_max_right t t0
  have key := ODE_solution_unique_of_mem_Ioo (v := vf n A B) (s := fun _ => Set.univ) hv
    (t₀ := t0) ⟨by linarith, by linarith⟩
    (fun s hs => ⟨hX s (hgt s hs), Set.mem_univ _⟩)
    (fun s hs => ⟨hY s (hgt s hs), Set.mem_univ _⟩) h0
  exact key ⟨by linarith, by linarith⟩

/-- uniqueness for the same system on an open half line (Gronwall). -/
lemma uniq (n : ℕ) (A B : ℝ → Matrix (Fin n) (Fin n) ℂ) (hA : Continuous A) (hB : Continuous B)
    (T t0 : ℝ) (ht0 : T < t0) (X Y : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ t : ℝ, T < t → ∀ i j, HasDerivAt (fun s => X s i j) ((X t * A t + B t * X t) i j) t)
    (hY : ∀ t : ℝ, T < t → ∀ i j, HasDerivAt (fun s => Y s i j) ((Y t * A t + B t * Y t) i j) t)
    (h0 : X t0 = Y t0) : ∀ t : ℝ, T < t → X t = Y t := by
  apply uniq_pi n A B hA hB T t0 ht0 X Y _ _ h0
  · intro t ht
    exact hasDerivAt_pi.2 (fun i => hasDerivAt_pi.2 (fun j => by
      simpa [vf, Matrix.mul_apply, Matrix.add_apply] using hX t ht i j))
  · intro t ht
    exact hasDerivAt_pi.2 (fun i => hasDerivAt_pi.2 (fun j => by
      simpa [vf, Matrix.mul_apply, Matrix.add_apply] using hY t ht i j))

section Lev

open MeasureTheory Set

noncomputable def Psi (d : ℂ) (T a : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (d * t) * ((if -a / 2 ≤ d.re then -∫ s in Ioi T, Complex.exp (-d * s) * f s else 0)
     + ∫ s in T..t, Complex.exp (-d * s) * f s)

lemma Psi_deriv (d : ℂ) (T a : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (Psi d T a f) (d * Psi d T a f t + f t) t := by
  have hc : Continuous (fun s : ℝ => Complex.exp (-d * s) * f s) := by fun_prop
  have h1 : HasDerivAt (fun t : ℝ => ∫ s in T..t, Complex.exp (-d * s) * f s)
      (Complex.exp (-d * t) * f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (d * t)) (Complex.exp (d * t) * d) t := by
    have := ((hasDerivAt_id t).ofReal_comp.const_mul d).cexp
    simpa using this
  have hone : Complex.exp (d * t) * Complex.exp (-d * t) = 1 := by
    rw [← Complex.exp_add]
    simp
  have h3 : HasDerivAt (fun t : ℝ => Complex.exp (d * t) *
      ((if -a / 2 ≤ d.re then -∫ s in Ioi T, Complex.exp (-d * s) * f s else 0)
        + ∫ s in T..t, Complex.exp (-d * s) * f s))
      (Complex.exp (d * t) * d * ((if -a / 2 ≤ d.re then -∫ s in Ioi T, Complex.exp (-d * s) * f s else 0)
        + ∫ s in T..t, Complex.exp (-d * s) * f s) +
        Complex.exp (d * t) * (0 + Complex.exp (-d * t) * f t)) t :=
    h2.mul ((hasDerivAt_const t _).add h1)
  have e : d * Psi d T a f t + f t =
      Complex.exp (d * t) * d * ((if -a / 2 ≤ d.re then -∫ s in Ioi T, Complex.exp (-d * s) * f s else 0)
        + ∫ s in T..t, Complex.exp (-d * s) * f s) +
        Complex.exp (d * t) * (0 + Complex.exp (-d * t) * f t) := by
    unfold Psi
    have h4 : Complex.exp (d * t) * (Complex.exp (-d * t) * f t) = f t := by
      rw [← mul_assoc, hone, one_mul]
    rw [zero_add, h4]
    ring
  rw [e]
  exact h3

/-- the pointwise bound behind (S2) -/
lemma kernel_bound (d : ℂ) (a M t s : ℝ) (f : ℝ → ℂ) (hfs : ‖f s‖ ≤ M * Real.exp (-a * s))
    (hsign : (d.re + a / 2) * (t - s) ≤ 0) :
    ‖Complex.exp (d * t) * (Complex.exp (-d * s) * f s)‖ ≤
      M * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * s) := by
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : (d * (t : ℂ)).re = d.re * t := by simp
  have h2 : (-d * (s : ℂ)).re = -d.re * s := by simp
  rw [h1, h2]
  calc Real.exp (d.re * t) * (Real.exp (-d.re * s) * ‖f s‖)
      ≤ Real.exp (d.re * t) * (Real.exp (-d.re * s) * (M * Real.exp (-a * s))) := by gcongr
    _ = M * Real.exp (d.re * t + -d.re * s + -a * s) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ M * Real.exp (-(a / 2) * t + -(a / 2) * s) := by
        have hM : 0 ≤ M := by
          have := (norm_nonneg (f s)).trans hfs
          exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
        apply mul_le_mul_of_nonneg_left _ hM
        apply Real.exp_le_exp.2
        nlinarith
    _ = M * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * s) := by
        rw [Real.exp_add]; ring

lemma maj_int (a M t c : ℝ) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => M * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * s)) (Ioi c) :=
  (integrableOn_exp_mul_Ioi (a := -(a / 2)) (by linarith) c).const_mul _

lemma maj_val (a M t c : ℝ) (ha : 0 < a) :
    ∫ s in Ioi c, M * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * s) =
      M * (2 / a) * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * c) := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (a := -(a / 2)) (by linarith) c]
  field_simp

lemma ker_int (d : ℂ) (a M c : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (ha : 0 < a) (hc : 0 ≤ c)
    (hp : -a / 2 ≤ d.re) (hfb : ∀ s, ‖f s‖ ≤ M * Real.exp (-a * s)) :
    IntegrableOn (fun s : ℝ => Complex.exp (-d * s) * f s) (Ioi c) := by
  have hcont : Continuous (fun s : ℝ => Complex.exp (-d * s) * f s) := by fun_prop
  refine Integrable.mono' (maj_int a M 0 c ha) hcont.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
  have hs0 : 0 ≤ s := hc.trans (le_of_lt hs)
  have h := kernel_bound d a M 0 s f (hfb s) (by nlinarith)
  simpa using h

lemma Psi_bound (d : ℂ) (T a M : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (ha : 0 < a) (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hfb : ∀ s, ‖f s‖ ≤ M * Real.exp (-a * s)) (t : ℝ) (ht : T ≤ t) :
    ‖Psi d T a f t‖ ≤ M * (2 / a) * Real.exp (-(a / 2) * T) * Real.exp (-(a / 2) * t) := by
  have hcont : Continuous (fun s : ℝ => Complex.exp (d * t) * (Complex.exp (-d * s) * f s)) := by
    fun_prop
  unfold Psi
  by_cases hp : -a / 2 ≤ d.re
  · rw [if_pos hp]
    have hsplit := intervalIntegral.integral_interval_add_Ioi
      (ker_int d a M T f hf ha hT hp hfb) (ker_int d a M t f hf ha (hT.trans ht) hp hfb)
    have e : Complex.exp (d * t) * (-(∫ s in Ioi T, Complex.exp (-d * s) * f s) +
        ∫ s in T..t, Complex.exp (-d * s) * f s) =
        -∫ s in Ioi t, Complex.exp (d * t) * (Complex.exp (-d * s) * f s) := by
      rw [MeasureTheory.integral_const_mul, ← hsplit]
      ring
    rw [e, norm_neg]
    have hb : ‖∫ s in Ioi t, Complex.exp (d * t) * (Complex.exp (-d * s) * f s)‖ ≤
        ∫ s in Ioi t, M * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * s) := by
      refine MeasureTheory.norm_integral_le_of_norm_le (maj_int a M t t ha) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
      have hs' : t < s := hs
      exact kernel_bound d a M t s f (hfb s) (by nlinarith)
    rw [maj_val a M t t ha] at hb
    refine hb.trans ?_
    have h1 : Real.exp (-(a / 2) * t) ≤ Real.exp (-(a / 2) * T) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : 0 ≤ M * (2 / a) * Real.exp (-(a / 2) * t) := by positivity
    calc M * (2 / a) * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * t)
        ≤ M * (2 / a) * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * T) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = M * (2 / a) * Real.exp (-(a / 2) * T) * Real.exp (-(a / 2) * t) := by ring
  · rw [if_neg hp, zero_add]
    have e : Complex.exp (d * t) * (∫ s in T..t, Complex.exp (-d * s) * f s) =
        ∫ s in T..t, Complex.exp (d * t) * (Complex.exp (-d * s) * f s) := by
      rw [intervalIntegral.integral_const_mul]
    rw [e]
    have hmajI := maj_int a M t T ha
    have hb : ‖∫ s in T..t, Complex.exp (d * t) * (Complex.exp (-d * s) * f s)‖ ≤
        ∫ s in T..t, M * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ ?_
      · refine Filter.Eventually.of_forall (fun s hs => ?_)
        have hs' : s ≤ t := hs.2
        exact kernel_bound d a M t s f (hfb s) (by nlinarith [not_le.1 hp])
      · exact (by fun_prop : Continuous (fun s : ℝ =>
          M * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * s))).intervalIntegrable _ _
    refine hb.trans ?_
    rw [intervalIntegral.integral_of_le ht]
    have hmono : ∫ s in Ioc T t, M * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * s) ≤
        ∫ s in Ioi T, M * Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * s) := by
      refine MeasureTheory.setIntegral_mono_set hmajI ?_ ?_
      · exact Filter.Eventually.of_forall (fun s => by positivity)
      · exact Filter.Eventually.of_forall (fun s hs => hs.1)
    refine hmono.trans ?_
    rw [maj_val a M t T ha]
    exact le_of_eq (by ring)

lemma Psi_sub (d : ℂ) (T a M : ℝ) (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (ha : 0 < a)
    (hT : 0 ≤ T) (hfb : ∀ s, ‖f s‖ ≤ M * Real.exp (-a * s))
    (hgb : ∀ s, ‖g s‖ ≤ M * Real.exp (-a * s)) (t : ℝ) :
    Psi d T a (fun s => f s - g s) t = Psi d T a f t - Psi d T a g t := by
  unfold Psi
  have hcf : Continuous (fun s : ℝ => Complex.exp (-d * s) * f s) := by fun_prop
  have hcg : Continuous (fun s : ℝ => Complex.exp (-d * s) * g s) := by fun_prop
  have e1 : ∫ s in T..t, Complex.exp (-d * s) * (f s - g s) =
      (∫ s in T..t, Complex.exp (-d * s) * f s) - ∫ s in T..t, Complex.exp (-d * s) * g s := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)
  by_cases hp : -a / 2 ≤ d.re
  · rw [if_pos hp, if_pos hp, if_pos hp]
    have e2 : ∫ s in Ioi T, Complex.exp (-d * s) * (f s - g s) =
        (∫ s in Ioi T, Complex.exp (-d * s) * f s) - ∫ s in Ioi T, Complex.exp (-d * s) * g s := by
      simp_rw [mul_sub]
      exact integral_sub (ker_int d a M T f hf ha hT hp hfb) (ker_int d a M T g hg ha hT hp hgb)
    rw [e1, e2]
    ring
  · rw [if_neg hp, if_neg hp, if_neg hp, e1]
    ring

noncomputable def fu (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (u : ℝ → Fin n → Fin n → ℂ) (k j : Fin n) (s : ℝ) : ℂ :=
  ∑ l, u s k l * (α s l j - H l j) + (α s k j - H k j)

lemma fu_cont (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (hα : Continuous α) (u : ℝ → Fin n → Fin n → ℂ) (hu : Continuous u) (k j : Fin n) :
    Continuous (fu n α H u k j) := by
  unfold fu
  have h1 : ∀ l, Continuous (fun s => u s k l) :=
    fun l => (continuous_apply l).comp ((continuous_apply k).comp hu)
  have h2 : ∀ l j, Continuous (fun s => α s l j) := fun l j => hα.matrix_elem l j
  exact (continuous_finsetSum _ fun l _ => (h1 l).mul ((h2 l j).sub continuous_const)).add
    ((h2 k j).sub continuous_const)

lemma sum_bound (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (C a : ℝ) (hb : ∀ t : ℝ, ∀ i j, ‖α t i j - H i j‖ < C * Real.exp (-a * t))
    (w : Fin n → Fin n → ℂ) (R : ℝ) (hR : ‖w‖ ≤ R) (k j : Fin n) (s : ℝ) :
    ‖∑ l, w k l * (α s l j - H l j)‖ ≤ n * R * (C * Real.exp (-a * s)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  calc ‖∑ l, w k l * (α s l j - H l j)‖ ≤ ∑ l, ‖w k l * (α s l j - H l j)‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin n, R * (C * Real.exp (-a * s)) := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul]
        exact mul_le_mul (((norm_le_pi_norm (w k) l).trans (norm_le_pi_norm w k)).trans hR)
          (hb s l j).le (norm_nonneg _) hR0
    _ = n * R * (C * Real.exp (-a * s)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma fu_bound (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (C a : ℝ) (hb : ∀ t : ℝ, ∀ i j, ‖α t i j - H i j‖ < C * Real.exp (-a * t))
    (u : ℝ → Fin n → Fin n → ℂ) (R : ℝ) (hR : ∀ s, ‖u s‖ ≤ R) (k j : Fin n) (s : ℝ) :
    ‖fu n α H u k j s‖ ≤ (n * R + 1) * C * Real.exp (-a * s) := by
  unfold fu
  calc ‖∑ l, u s k l * (α s l j - H l j) + (α s k j - H k j)‖
      ≤ ‖∑ l, u s k l * (α s l j - H l j)‖ + ‖α s k j - H k j‖ := norm_add_le _ _
    _ ≤ n * R * (C * Real.exp (-a * s)) + C * Real.exp (-a * s) :=
        add_le_add (sum_bound n α H C a hb (u s) R (hR s) k j s) (hb s k j).le
    _ = (n * R + 1) * C * Real.exp (-a * s) := by ring

lemma fu_diff (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (C a : ℝ) (hb : ∀ t : ℝ, ∀ i j, ‖α t i j - H i j‖ < C * Real.exp (-a * t))
    (u v : ℝ → Fin n → Fin n → ℂ) (R : ℝ) (hR : ∀ s, ‖u s - v s‖ ≤ R) (k j : Fin n) (s : ℝ) :
    ‖fu n α H u k j s - fu n α H v k j s‖ ≤ n * R * C * Real.exp (-a * s) := by
  have e : fu n α H u k j s - fu n α H v k j s = ∑ l, (u s - v s) k l * (α s l j - H l j) := by
    unfold fu
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Pi.sub_apply]
    ring
  rw [e]
  refine (sum_bound n α H C a hb (u s - v s) R (hR s) k j s).trans (le_of_eq (by ring))

noncomputable def PhiFun (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (T a : ℝ) (u : ℝ → Fin n → Fin n → ℂ) : ℝ → Fin n → Fin n → ℂ :=
  fun t k j => Psi (H j j - H k k) T a (fu n α H u k j) (max t T)

lemma Psi_cont (d : ℂ) (T a : ℝ) (f : ℝ → ℂ) (hf : Continuous f) : Continuous (Psi d T a f) :=
  continuous_iff_continuousAt.2 fun t => (Psi_deriv d T a f hf t).continuousAt

lemma PhiFun_cont (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (T a : ℝ) (hα : Continuous α) (u : ℝ → Fin n → Fin n → ℂ) (hu : Continuous u) :
    Continuous (PhiFun n α H T a u) :=
  continuous_pi fun k => continuous_pi fun j =>
    (Psi_cont _ T a _ (fu_cont n α H hα u hu k j)).comp (continuous_id.max continuous_const)

lemma exp_le_one' (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) : Real.exp (-(a / 2) * x) ≤ 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.2 (by nlinarith)

lemma PhiFun_bound (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (C a T : ℝ) (hα : Continuous α) (hC : 0 < C) (ha : 0 < a) (hT : 0 ≤ T)
    (hb : ∀ t : ℝ, ∀ i j, ‖α t i j - H i j‖ < C * Real.exp (-a * t))
    (u : ℝ → Fin n → Fin n → ℂ) (hu : Continuous u) (R : ℝ) (hR0 : 0 ≤ R) (hR : ∀ s, ‖u s‖ ≤ R)
    (t : ℝ) : ‖PhiFun n α H T a u t‖ ≤ (n * R + 1) * C * (2 / a) := by
  have hM : 0 ≤ (n * R + 1) * C := by positivity
  have hnn : 0 ≤ (n * R + 1) * C * (2 / a) := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro k
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro j
  have h := Psi_bound (H j j - H k k) T a _ (fu n α H u k j) (fu_cont n α H hα u hu k j) ha hT hM
    (fu_bound n α H C a hb u R hR k j) (max t T) (le_max_right _ _)
  refine h.trans ?_
  have h1 := exp_le_one' a T ha hT
  have h2 := exp_le_one' a (max t T) ha (hT.trans (le_max_right _ _))
  calc (n * R + 1) * C * (2 / a) * Real.exp (-(a / 2) * T) * Real.exp (-(a / 2) * max t T)
      ≤ (n * R + 1) * C * (2 / a) * 1 * 1 := by gcongr
    _ = (n * R + 1) * C * (2 / a) := by ring

lemma PhiFun_diff (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (C a T : ℝ) (hα : Continuous α) (hC : 0 < C) (ha : 0 < a) (hT : 0 ≤ T)
    (hb : ∀ t : ℝ, ∀ i j, ‖α t i j - H i j‖ < C * Real.exp (-a * t))
    (u v : ℝ → Fin n → Fin n → ℂ) (hu : Continuous u) (hv : Continuous v) (R' : ℝ)
    (hRu : ∀ s, ‖u s‖ ≤ R') (hRv : ∀ s, ‖v s‖ ≤ R') (R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∀ s, ‖u s - v s‖ ≤ R) (t : ℝ) :
    ‖PhiFun n α H T a u t - PhiFun n α H T a v t‖ ≤ n * R * C * (2 / a) * Real.exp (-(a / 2) * T) := by
  have hM : 0 ≤ n * R * C := by positivity
  have hnn : 0 ≤ n * R * C * (2 / a) * Real.exp (-(a / 2) * T) := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro k
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro j
  have hcu := fu_cont n α H hα u hu k j
  have hcv := fu_cont n α H hα v hv k j
  have e : (PhiFun n α H T a u t - PhiFun n α H T a v t) k j =
      Psi (H j j - H k k) T a (fun s => fu n α H u k j s - fu n α H v k j s) (max t T) :=
    (Psi_sub (H j j - H k k) T a ((n * R' + 1) * C) _ _ hcu hcv ha hT
      (fu_bound n α H C a hb u R' hRu k j) (fu_bound n α H C a hb v R' hRv k j) _).symm
  rw [e]
  have h := Psi_bound (H j j - H k k) T a _ (fun s => fu n α H u k j s - fu n α H v k j s)
    (hcu.sub hcv) ha hT hM (fu_diff n α H C a hb u v R hR k j) (max t T) (le_max_right _ _)
  refine h.trans ?_
  have h2 := exp_le_one' a (max t T) ha (hT.trans (le_max_right _ _))
  calc n * R * C * (2 / a) * Real.exp (-(a / 2) * T) * Real.exp (-(a / 2) * max t T)
      ≤ n * R * C * (2 / a) * Real.exp (-(a / 2) * T) * 1 := by gcongr
    _ = n * R * C * (2 / a) * Real.exp (-(a / 2) * T) := by ring

/-- (B) Levinson: a solution near plus infinity with limit 1. -/
lemma levinson (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ) (C a : ℝ)
    (hα : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => α t i j)) (hH : H.IsDiag) (hC : 0 < C) (ha : 0 < a)
    (hb : ∀ t : ℝ, ∀ i j, ‖α t i j - H i j‖ < C * Real.exp (-a * t)) :
    ∃ (T : ℝ) (g : ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ t : ℝ, T < t → ∀ i j,
        HasDerivAt (fun s => g s i j) ((g t * α t + (-H) * g t) i j) t) ∧
      Tendsto g atTop (𝓝 1) := by
  have hαc : Continuous α := continuous_matrix (fun i j => (hα i j).continuous)
  obtain ⟨D, rfl⟩ : ∃ D, H = Matrix.diagonal D := ⟨_, hH.diagonal_diag.symm⟩
  set T : ℝ := 8 * n * C / a ^ 2 + 1 with hTdef
  have hT : 0 ≤ T := by positivity
  have hx : 0 < a / 2 * T := by positivity
  have hkey : n * C * (2 / a) * Real.exp (-(a / 2) * T) ≤ 1 / 2 := by
    have h1 : Real.exp (-(a / 2) * T) ≤ (a / 2 * T)⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ hx ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have h2 : n * C * (2 / a) * (a / 2 * T)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx]
      have hq : (n : ℝ) * C * (2 / a) = 2 * (n * C / a) := by ring
      have hx' : a / 2 * T = 4 * (n * C / a) + a / 2 := by
        rw [hTdef]
        field_simp
        ring
      have hq0 : 0 ≤ (n : ℝ) * C / a := by positivity
      rw [hq, hx']
      linarith
    have h3 : 0 ≤ (n : ℝ) * C * (2 / a) := by positivity
    exact (mul_le_mul_of_nonneg_left h1 h3).trans h2
  let Φ : BoundedContinuousFunction ℝ (Fin n → Fin n → ℂ) →
      BoundedContinuousFunction ℝ (Fin n → Fin n → ℂ) := fun u =>
    BoundedContinuousFunction.ofNormedAddCommGroup (PhiFun n α (Matrix.diagonal D) T a u)
      (PhiFun_cont n α _ T a hαc u u.continuous) ((n * ‖u‖ + 1) * C * (2 / a))
      (PhiFun_bound n α _ C a T hαc hC ha hT hb u u.continuous ‖u‖ (norm_nonneg u)
        (fun s => u.norm_coe_le_norm s))
  have hΦ : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    have hd0 : 0 ≤ dist u v := dist_nonneg
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    rw [dist_eq_norm]
    have h := PhiFun_diff n α (Matrix.diagonal D) C a T hαc hC ha hT hb u v u.continuous v.continuous
      (max ‖u‖ ‖v‖) (fun s => (u.norm_coe_le_norm s).trans (le_max_left _ _))
      (fun s => (v.norm_coe_le_norm s).trans (le_max_right _ _)) (dist u v) hd0
      (fun s => by rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist s) t
    refine h.trans ?_
    have h5 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [h5]
    calc n * dist u v * C * (2 / a) * Real.exp (-(a / 2) * T)
        = dist u v * (n * C * (2 / a) * Real.exp (-(a / 2) * T)) := by ring
      _ ≤ dist u v * (1 / 2) := mul_le_mul_of_nonneg_left hkey hd0
      _ = 1 / 2 * dist u v := by ring
  set u := ContractingWith.fixedPoint Φ hΦ with hudef
  have hfix : Φ u = u := hΦ.fixedPoint_isFixedPt
  have hval : ∀ t, u t = PhiFun n α (Matrix.diagonal D) T a u t := by
    intro t
    conv_lhs => rw [← hfix]
    rfl
  have hPsi : ∀ t, T ≤ t → ∀ k j, u t k j =
      Psi (Matrix.diagonal D j j - Matrix.diagonal D k k) T a (fu n α (Matrix.diagonal D) u k j) t := by
    intro t ht k j
    rw [hval t]
    change Psi _ T a _ (max t T) = _
    rw [max_eq_left ht]
  refine ⟨T, fun t => 1 + Matrix.of (u t), ?_, ?_⟩
  · intro t ht k j
    have hP := Psi_deriv (Matrix.diagonal D j j - Matrix.diagonal D k k) T a
      (fu n α (Matrix.diagonal D) u k j) (fu_cont n α _ hαc u u.continuous k j) t
    have he : (fun s => ((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.of (u s)) k j) =ᶠ[𝓝 t]
        fun s => (1 : Matrix (Fin n) (Fin n) ℂ) k j +
          Psi (Matrix.diagonal D j j - Matrix.diagonal D k k) T a
            (fu n α (Matrix.diagonal D) u k j) s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [Matrix.add_apply, Matrix.of_apply, hPsi s (le_of_lt hs) k j]
    have hd := ((hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℂ) k j)).add hP).congr_of_eventuallyEq he
    have hs : ∑ l, u t k l * Matrix.diagonal D l j = u t k j * D j := by
      simp [Matrix.diagonal_apply]
    have hs2 : ∑ l, Matrix.diagonal D k l * u t l j = D k * u t k j := by
      simp [Matrix.diagonal_apply]
    have hv : (((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.of (u t)) * α t +
        (-Matrix.diagonal D) * (1 + Matrix.of (u t))) k j =
        0 + ((Matrix.diagonal D j j - Matrix.diagonal D k k) *
          Psi (Matrix.diagonal D j j - Matrix.diagonal D k k) T a
            (fu n α (Matrix.diagonal D) u k j) t + fu n α (Matrix.diagonal D) u k j t) := by
      rw [← hPsi t (le_of_lt ht) k j, zero_add]
      unfold fu
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
        Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.diagonal_apply_eq, mul_sub, Finset.sum_sub_distrib, hs, hs2]
      try ring
    rw [hv]
    exact hd
  · refine tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun j => ?_
    have hu0 : Tendsto (fun t => u t k j) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun t => (n * ‖u‖ + 1) * C * (2 / a) *
        Real.exp (-(a / 2) * T) * Real.exp (-(a / 2) * t))
      · filter_upwards [eventually_ge_atTop T] with t ht
        rw [hPsi t ht k j]
        exact Psi_bound _ T a _ _ (fu_cont n α _ hαc u u.continuous k j) ha hT (by positivity)
          (fu_bound n α _ C a hb u ‖u‖ (fun s => u.norm_coe_le_norm s) k j) t ht
      · have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (by linarith : -(a / 2) < 0))).const_mul
          ((n * ‖u‖ + 1) * C * (2 / a) * Real.exp (-(a / 2) * T))
        simpa using h
    have h := (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℂ) k j)).add hu0
    simpa using h


end Lev

lemma mul_deriv (n : ℕ) (X Y : ℝ → Matrix (Fin n) (Fin n) ℂ) (X' Y' : Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (hX : ∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t)
    (hY : ∀ i j, HasDerivAt (fun s => Y s i j) (Y' i j) t) :
    ∀ i j, HasDerivAt (fun s => (X s * Y s) i j) ((X' * Y t + X t * Y') i j) t := by
  intro i j
  have h : HasDerivAt (fun s => ∑ k, X s i k * Y s k j)
      (∑ k, (X' i k * Y t k j + X t i k * Y' k j)) t := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (hX i k).mul (hY k j)
  simpa [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using h

lemma core (n : ℕ) (α : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ) (C a : ℝ)
    (hα : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => α t i j)) (hH : H.IsDiag) (hC : 0 < C) (ha : 0 < a)
    (hb : ∀ t : ℝ, ∀ i j, ‖α t i j - H i j‖ < C * Real.exp (-a * t)) :
    ∃ G K : ℝ → Matrix (Fin n) (Fin n) ℂ,
      (∀ t : ℝ, ∀ i j, HasDerivAt (fun s => G s i j) ((G t * α t + (-H) * G t) i j) t) ∧
      (∀ t : ℝ, G t * K t = 1) ∧
      Tendsto G atTop (𝓝 1) := by
  obtain ⟨T, g, hg, hglim⟩ := levinson n α H C a hα hH hC ha hb
  have hαc : Continuous α := continuous_matrix (fun i j => (hα i j).continuous)
  have hHc : Continuous (fun _ : ℝ => H) := continuous_const
  have hnHc : Continuous (fun _ : ℝ => -H) := continuous_const
  have hnαc : Continuous (fun t : ℝ => -α t) := hαc.neg
  have hdet : Tendsto (fun t => (g t).det) atTop (𝓝 (1 : ℂ)) := by
    have h1 : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.det) := continuous_id.matrix_det
    have h2 := (h1.tendsto 1).comp hglim
    simpa [Function.comp_def] using h2
  obtain ⟨t0, ht0T, ht0det⟩ :=
    ((eventually_gt_atTop T).and (hdet.eventually_ne one_ne_zero)).exists
  have hu0 : IsUnit (g t0).det := isUnit_iff_ne_zero.mpr ht0det
  obtain ⟨G, hG0, hG⟩ := globalEx n α (fun _ => -H) hαc hnHc t0 (g t0)
  obtain ⟨K, hK0, hK⟩ := globalEx n (fun _ => H) (fun t => -α t) hHc hnαc t0 (g t0)⁻¹
  have hGg : ∀ t, T < t → G t = g t :=
    uniq n α (fun _ => -H) hαc hnHc T t0 ht0T G g (fun t _ => hG t) hg hG0
  refine ⟨G, K, hG, ?_, ?_⟩
  · intro t
    have hP : ∀ s : ℝ, ∀ i j, HasDerivAt (fun r => (G r * K r) i j)
        (((G s * K s) * H + (-H) * (G s * K s)) i j) s := by
      intro s i j
      have h := mul_deriv n G K _ _ s (hG s) (hK s) i j
      have e : (G s * α s + -H * G s) * K s + G s * (K s * H + -α s * K s) =
          (G s * K s) * H + (-H) * (G s * K s) := by noncomm_ring
      rw [e] at h
      exact h
    have hO : ∀ s : ℝ, ∀ i j, HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin n) (Fin n) ℂ) i j)
        ((1 * H + (-H) * 1 : Matrix (Fin n) (Fin n) ℂ) i j) s := by
      intro s i j
      have e : (1 : Matrix (Fin n) (Fin n) ℂ) * H + (-H) * 1 = 0 := by simp
      rw [e]
      exact hasDerivAt_const _ _
    have h00 : G t0 * K t0 = 1 := by
      rw [hG0, hK0]
      exact Matrix.mul_nonsing_inv _ hu0
    exact uniq n (fun _ => H) (fun _ => -H) hHc hnHc (min t t0 - 1) t0
      (by have := min_le_right t t0; linarith) (fun r => G r * K r) (fun _ => 1)
      (fun s _ => hP s) (fun s _ => hO s) h00 t (by have := min_le_left t t0; linarith)
  · apply hglim.congr'
    filter_upwards [eventually_gt_atTop T] with t ht
    exact (hGg t ht).symm

end OMA.P_mo_281596

theorem OMA.solution : type_of% @OMA.S_mo_281596.main := by
  intro n α H C a hα hH hC ha hb
  obtain ⟨G, K, hd, hK, hlim⟩ := OMA.P_mo_281596.core n α H C a hα hH hC ha hb
  have hu : ∀ t, IsUnit (G t).det := fun t => Matrix.isUnit_det_of_right_inverse (hK t)
  refine ⟨G, fun t => G t * α t + (-H) * G t, hd, hu, ?_, hlim⟩
  intro t
  have e : G t * α t - (G t * α t + -H * G t) = H * G t := by noncomm_ring
  rw [← sub_mul, e, Matrix.mul_nonsing_inv_cancel_right _ _ (hu t)]
