import OMAStatements.S_mo_400921
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace MO400921Proof

open Filter Topology

section Backward

lemma bounded_of_tendsto {S : ℕ → ℝ} {l : ℝ} (hS : Tendsto S atTop (nhds l)) :
    ∃ C : ℝ, ∀ n : ℕ, |S n| ≤ C := by
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hS 1 zero_lt_one
  let C₀ : ℝ := (Finset.range (N₁ + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₁)⟩ (fun n => |S n|)
  refine ⟨max C₀ (|l| + 1), fun n => ?_⟩
  by_cases hn : n ≤ N₁
  · have hmem : n ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    exact le_trans (Finset.le_sup' (fun k => |S k|) hmem) (le_max_left _ _)
  · have hle : N₁ ≤ n := Nat.le_of_not_le hn
    have hdist : dist (S n) l < 1 := hN₁ n hle
    rw [Real.dist_eq] at hdist
    have habs : |S n| ≤ |l| + 1 := by
      have := abs_sub_abs_le_abs_sub (S n) l
      linarith
    exact le_trans habs (le_max_right _ _)

lemma tendsto_of_summable_diff {l : ℕ → ℝ}
    (hBV : Summable (fun n : ℕ => |l (n + 1) - l n|)) :
    ∃ Llim : ℝ, Tendsto l atTop (nhds Llim) := by
  have hsum : Summable (fun n : ℕ => l (n + 1) - l n) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using hBV)
  have hT : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (l (n + 1) - l n)) atTop
      (nhds (∑' n : ℕ, (l (n + 1) - l n))) := hsum.hasSum.tendsto_sum_nat
  have htel : ∀ N : ℕ, l N = l 0 + ∑ n ∈ Finset.range N, (l (n + 1) - l n) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      ring
  refine ⟨l 0 + ∑' n : ℕ, (l (n + 1) - l n), ?_⟩
  exact (hT.const_add (l 0)).congr (fun N => (htel N).symm)

lemma abel_identity (x a l : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (x n * a n) * l n =
      (∑ n ∈ Finset.range N, x n * a n) * l N -
        (∑ n ∈ Finset.range 0, x n * a n) * l 0 -
        ∑ n ∈ Finset.range N, (∑ j ∈ Finset.range (n + 1), x j * a j) * (l (n + 1) - l n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun n => _ * (l (n + 1) - l n)), ih]
    rw [Finset.sum_range_succ (fun j => x j * a j) N]
    ring

lemma backward_dir (k : ℕ) (xs : Fin k → ℕ → ℝ) (y : ℕ → ℝ)
    (h : ∃ (N₀ : ℕ) (L : Fin k → ℕ → ℝ),
      (∀ m : Fin k, Summable (fun n : ℕ => |L m (n + 1) - L m n|)) ∧
        ∀ n : ℕ, N₀ ≤ n → y n = ∑ m : Fin k, xs m n * L m n) :
    (⋂ m : Fin k, OMA.S_mo_400921.A (xs m)) ⊆ OMA.S_mo_400921.A y := by
  rcases h with ⟨N₀, L, hBV, hrep⟩
  intro a ha
  simp only [Set.mem_iInter, OMA.S_mo_400921.A, Set.mem_ofPred_eq] at ha ⊢
  have hterm : ∀ m : Fin k, ∃ lm : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (xs m n * L m n) * a n) atTop (nhds lm) := by
    intro m
    obtain ⟨Sm, hSm⟩ := ha m
    obtain ⟨Lm, hLm⟩ := tendsto_of_summable_diff (hBV m)
    obtain ⟨C, hC⟩ := bounded_of_tendsto hSm
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
    have hprod_sum : Summable (fun n : ℕ =>
        (∑ j ∈ Finset.range (n + 1), xs m j * a j) * (L m (n + 1) - L m n)) := by
      refine Summable.of_norm_bounded (g := fun n => C * |L m (n + 1) - L m n|)
        ((hBV m).mul_left C) (fun n => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC (n + 1)) (abs_nonneg _)
    have hS0 : (∑ j ∈ Finset.range 0, xs m j * a j) * L m 0 = 0 := by simp
    have hlim1 : Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, xs m j * a j) * L m N)
        atTop (nhds (Sm * Lm)) := hSm.mul hLm
    have hlim2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
        (∑ j ∈ Finset.range (n + 1), xs m j * a j) * (L m (n + 1) - L m n))
        atTop (nhds (∑' n : ℕ, (∑ j ∈ Finset.range (n + 1), xs m j * a j) * (L m (n + 1) - L m n))) :=
      hprod_sum.hasSum.tendsto_sum_nat
    refine ⟨Sm * Lm - 0 - ∑' n : ℕ,
        (∑ j ∈ Finset.range (n + 1), xs m j * a j) * (L m (n + 1) - L m n), ?_⟩
    have heq : (fun N : ℕ => ∑ n ∈ Finset.range N, (xs m n * L m n) * a n) =
        fun N : ℕ => (∑ j ∈ Finset.range N, xs m j * a j) * L m N -
          (∑ j ∈ Finset.range 0, xs m j * a j) * L m 0 -
          ∑ n ∈ Finset.range N,
            (∑ j ∈ Finset.range (n + 1), xs m j * a j) * (L m (n + 1) - L m n) := by
      funext N
      calc ∑ n ∈ Finset.range N, (xs m n * L m n) * a n
          = ∑ n ∈ Finset.range N, (xs m n * a n) * L m n := by
            refine Finset.sum_congr rfl (fun n _ => by ring)
        _ = _ := abel_identity (xs m) a (L m) N
    rw [heq]
    simpa [hS0] using (hlim1.sub_const 0).sub hlim2
  choose lvec hlvec using hterm
  have hsum_all : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, (∑ m : Fin k, xs m n * L m n) * a n)
      atTop (nhds (∑ m : Fin k, lvec m)) := by
    have hcongr : (fun N : ℕ => ∑ n ∈ Finset.range N, (∑ m : Fin k, xs m n * L m n) * a n) =
        fun N : ℕ => ∑ m : Fin k, ∑ n ∈ Finset.range N, (xs m n * L m n) * a n := by
      funext N
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hcongr]
    exact tendsto_finsetSum Finset.univ (fun m _ => hlvec m)
  let c₀ : ℝ := ∑ n ∈ Finset.range N₀, (y n - ∑ m : Fin k, xs m n * L m n) * a n
  refine ⟨c₀ + ∑ m : Fin k, lvec m, ?_⟩
  refine (hsum_all.const_add c₀).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  rw [← Finset.sum_range_add_sum_Ico (fun n => y n * a n) hN,
    ← Finset.sum_range_add_sum_Ico (fun n => (∑ m : Fin k, xs m n * L m n) * a n) hN]
  have hIco : ∑ n ∈ Finset.Ico N₀ N, (∑ m : Fin k, xs m n * L m n) * a n =
      ∑ n ∈ Finset.Ico N₀ N, y n * a n := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [hrep n (Finset.mem_Ico.mp hn).1]
  rw [hIco]
  dsimp [c₀]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  ring

end Backward

section Forward

lemma step0_vanish {k : ℕ} (xs : Fin k → ℕ → ℝ) (y : ℕ → ℝ)
    (hsub : (⋂ m : Fin k, OMA.S_mo_400921.A (xs m)) ⊆ OMA.S_mo_400921.A y) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (∀ m : Fin k, xs m n = 0) → y n = 0 := by
  by_contra hnone
  push Not at hnone
  let a : ℕ → ℝ := fun n => if (∀ m : Fin k, xs m n = 0) ∧ y n ≠ 0 then (y n)⁻¹ else 0
  have ha_in : a ∈ ⋂ m : Fin k, OMA.S_mo_400921.A (xs m) := by
    rw [Set.mem_iInter]
    intro m
    refine ⟨0, ?_⟩
    have h0 : ∀ n : ℕ, xs m n * a n = 0 := by
      intro n
      dsimp [a]
      split_ifs with h
      · rw [h.1 m, zero_mul]
      · rw [mul_zero]
    simp [h0]
  obtain ⟨Ly, hLy⟩ := hsub ha_in
  have hdiff : Tendsto (fun n : ℕ => y n * a n) atTop (nhds (Ly - Ly)) := by
    have hS1 : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), y j * a j) atTop (nhds Ly) :=
      hLy.comp (tendsto_add_atTop_nat 1)
    have heq : (fun n : ℕ => y n * a n) =
        fun n => (∑ j ∈ Finset.range (n + 1), y j * a j) - ∑ j ∈ Finset.range n, y j * a j := by
      funext n
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [heq]
    exact hS1.sub hLy
  rw [sub_self] at hdiff
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdiff (1 / 2) (by norm_num)
  obtain ⟨n, hnK, hxs0, hyn⟩ := hnone K
  have hval : y n * a n = 1 := by
    dsimp [a]
    rw [if_pos ⟨hxs0, hyn⟩, mul_inv_cancel₀ hyn]
  have hdist := hK n hnK
  rw [Real.dist_eq, hval, sub_zero, abs_one] at hdist
  linarith

abbrev SeqB := BoundedContinuousFunction ℕ ℝ

noncomputable def mkSeq (f : ℕ → ℝ) (C : ℝ) (hC : ∀ n : ℕ, |f n| ≤ C) : SeqB :=
  BoundedContinuousFunction.ofNormedAddCommGroup f continuous_of_discreteTopology C
    (fun n => by simpa [Real.norm_eq_abs] using hC n)

def ConvSeq : Submodule ℝ SeqB where
  carrier := {f : SeqB | ∃ l : ℝ, Tendsto f atTop (nhds l)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := fun ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ => ⟨l₁ + l₂, h₁.add h₂⟩
  smul_mem' := fun c _ ⟨l, hl⟩ => ⟨c * l, hl.const_smul c⟩

noncomputable instance : SeminormedAddCommGroup ConvSeq := inferInstance
noncomputable instance : NormedSpace ℝ ConvSeq := inferInstance

lemma isClosed_convSeq : IsClosed (ConvSeq : Set SeqB) := by
  refine isClosed_iff_nhds.mpr (fun f hf => ?_)
  have hcauchy : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    obtain ⟨g, hfg, ⟨l, hg⟩⟩ := hf (Metric.ball f (ε / 4)) (Metric.ball_mem_nhds f (by positivity))
    rw [Metric.mem_ball, dist_comm] at hfg
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (ε / 4) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hfm : dist (f m) (g m) < ε / 4 :=
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist m) hfg
    have hgn : dist (g n) (f n) < ε / 4 := by
      rw [dist_comm]
      exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist n) hfg
    have hgm : dist (g m) l < ε / 4 := hN m hm
    have hgn' : dist (g n) l < ε / 4 := hN n hn
    have h1 : dist (f m) (g n) < 3 * ε / 4 := by
      have := dist_triangle (f m) (g m) (g n)
      have := dist_triangle (g m) l (g n)
      rw [dist_comm l (g n)] at this
      linarith
    have := dist_triangle (f m) (g n) (f n)
    linarith
  exact cauchySeq_tendsto_of_complete hcauchy

noncomputable instance : CompleteSpace ConvSeq := isClosed_convSeq.completeSpace_coe

abbrev E (k : ℕ) := Fin k → ConvSeq

noncomputable def evalCLM {k : ℕ} (m : Fin k) (n : ℕ) : E k →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ n).comp
    (ConvSeq.subtypeL.comp (ContinuousLinearMap.proj m))

@[simp]
lemma evalCLM_apply {k : ℕ} (m : Fin k) (n : ℕ) (s : E k) :
    evalCLM m n s = (s m).1 n := rfl

noncomputable def V {k : ℕ} (xs : Fin k → ℕ → ℝ) (N₀ : ℕ) : Submodule ℝ (E k) where
  carrier := {s : E k | (∀ m : Fin k, ∀ n ≤ N₀, evalCLM m n s = 0) ∧
    ∀ n : ℕ, N₀ ≤ n → ∃ c : ℝ, ∀ m : Fin k,
      evalCLM m (n + 1) s - evalCLM m n s = xs m n * c}
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ => ⟨0, fun _ => by simp⟩⟩
  add_mem' := fun {s t} hs ht => by
    refine ⟨fun m n hn => ?_, fun n hn => ?_⟩
    · change evalCLM m n s + evalCLM m n t = 0
      rw [hs.1 m n hn, ht.1 m n hn, zero_add]
    · obtain ⟨cs, hcs⟩ := hs.2 n hn
      obtain ⟨ct, hct⟩ := ht.2 n hn
      refine ⟨cs + ct, fun m => ?_⟩
      simp only [map_add]
      linarith [hcs m, hct m]
  smul_mem' := fun r {s} hs => by
    refine ⟨fun m n hn => ?_, fun n hn => ?_⟩
    · change r * evalCLM m n s = 0
      rw [hs.1 m n hn, mul_zero]
    · obtain ⟨cs, hcs⟩ := hs.2 n hn
      refine ⟨r * cs, fun m => ?_⟩
      simp only [map_smul, smul_eq_mul]
      rw [← mul_sub, hcs m]
      ring

lemma isClosed_V {k : ℕ} (xs : Fin k → ℕ → ℝ) (N₀ : ℕ) : IsClosed (V xs N₀ : Set (E k)) := by
  let S₁ : Set (E k) := ⋂ m : Fin k, ⋂ n : Fin (N₀ + 1),
    {s : E k | evalCLM m n.1 s = 0}
  let cond : ℕ → E k → Prop := fun n s =>
    if h : ∃ m₀ : Fin k, xs m₀ n ≠ 0 then
      let m₀ := Classical.choose h
      ∀ m : Fin k,
        xs m₀ n * (evalCLM m (n + 1) s - evalCLM m n s) =
          xs m n * (evalCLM m₀ (n + 1) s - evalCLM m₀ n s)
    else ∀ m : Fin k, evalCLM m (n + 1) s - evalCLM m n s = 0
  let S₂ : Set (E k) := ⋂ n : ℕ, if _ : N₀ ≤ n then {s : E k | cond n s} else Set.univ
  have hS₁ : IsClosed S₁ := by
    refine isClosed_iInter (fun m => isClosed_iInter (fun n => ?_))
    exact isClosed_eq (evalCLM m n.1).continuous continuous_const
  have hS₂ : IsClosed S₂ := by
    refine isClosed_iInter (fun n => ?_)
    by_cases hn : N₀ ≤ n
    · rw [dif_pos hn]
      dsimp only [cond]
      by_cases hex : ∃ m₀ : Fin k, xs m₀ n ≠ 0
      · simp only [dif_pos hex]
        rw [Set.ofPred_forall]
        refine isClosed_iInter (fun m => ?_)
        exact isClosed_eq
          (continuous_const.mul ((evalCLM m (n + 1)).continuous.sub (evalCLM m n).continuous))
          (continuous_const.mul
            ((evalCLM (Classical.choose hex) (n + 1)).continuous.sub
              (evalCLM (Classical.choose hex) n).continuous))
      · simp only [dif_neg hex]
        rw [Set.ofPred_forall]
        refine isClosed_iInter (fun m => ?_)
        exact isClosed_eq ((evalCLM m (n + 1)).continuous.sub (evalCLM m n).continuous)
          continuous_const
    · rw [dif_neg hn]
      exact isClosed_univ
  have hEq : (V xs N₀ : Set (E k)) = S₁ ∩ S₂ := by
    ext s
    simp only [SetLike.mem_coe, V, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Set.mem_inter_iff, S₁, S₂, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun m n => h1 m n.1 (Nat.lt_succ_iff.mp n.2), fun n => ?_⟩
      by_cases hn : N₀ ≤ n
      · rw [dif_pos hn]
        obtain ⟨c, hc⟩ := h2 n hn
        dsimp only [Set.mem_ofPred_eq, cond]
        by_cases hex : ∃ m₀ : Fin k, xs m₀ n ≠ 0
        · rw [dif_pos hex]
          intro m
          rw [hc m, hc (Classical.choose hex)]
          ring
        · rw [dif_neg hex]
          push Not at hex
          intro m
          rw [hc m, hex m, zero_mul]
      · rw [dif_neg hn]
        trivial
    · rintro ⟨h1, h2⟩
      refine ⟨fun m n hn => h1 m ⟨n, Nat.lt_succ_of_le hn⟩, fun n hn => ?_⟩
      have h2n := h2 n
      rw [dif_pos hn] at h2n
      dsimp only [Set.mem_ofPred_eq, cond] at h2n
      by_cases hex : ∃ m₀ : Fin k, xs m₀ n ≠ 0
      · rw [dif_pos hex] at h2n
        set m₀ := Classical.choose hex
        have hm₀ : xs m₀ n ≠ 0 := Classical.choose_spec hex
        refine ⟨(evalCLM m₀ (n + 1) s - evalCLM m₀ n s) / xs m₀ n, fun m => ?_⟩
        have hrel := h2n m
        calc evalCLM m (n + 1) s - evalCLM m n s
            = (xs m₀ n * (evalCLM m (n + 1) s - evalCLM m n s)) / xs m₀ n := by
              field_simp [hm₀]
          _ = (xs m n * (evalCLM m₀ (n + 1) s - evalCLM m₀ n s)) / xs m₀ n := by
              rw [hrel]
          _ = xs m n * ((evalCLM m₀ (n + 1) s - evalCLM m₀ n s) / xs m₀ n) := by
              ring
      · rw [dif_neg hex] at h2n
        push Not at hex
        refine ⟨0, fun m => ?_⟩
        rw [h2n m, hex m, zero_mul]
  rw [hEq]
  exact hS₁.inter hS₂

noncomputable instance {k : ℕ} (xs : Fin k → ℕ → ℝ) (N₀ : ℕ) : CompleteSpace (V xs N₀) :=
  (isClosed_V xs N₀).completeSpace_coe

noncomputable def stepCoeff {k : ℕ} (xs : Fin k → ℕ → ℝ) (n : ℕ) : E k →L[ℝ] ℝ :=
  if h : ∃ m₀ : Fin k, xs m₀ n ≠ 0 then
    (xs (Classical.choose h) n)⁻¹ •
      (evalCLM (Classical.choose h) (n + 1) + (-1 : ℝ) • evalCLM (Classical.choose h) n)
  else 0

lemma stepCoeff_spec {k : ℕ} (xs : Fin k → ℕ → ℝ) {N₀ : ℕ} (s : V xs N₀) {n : ℕ}
    (hn : N₀ ≤ n) :
    ∀ m : Fin k, evalCLM m (n + 1) s.1 - evalCLM m n s.1 = xs m n * stepCoeff xs n s.1 := by
  intro m
  obtain ⟨c, hc⟩ := s.2.2 n hn
  dsimp only [stepCoeff]
  by_cases hex : ∃ m₀ : Fin k, xs m₀ n ≠ 0
  · rw [dif_pos hex]
    set m₀ := Classical.choose hex
    have hm₀ : xs m₀ n ≠ 0 := Classical.choose_spec hex
    simp only [smul_apply, add_apply, smul_eq_mul]
    have h1 : evalCLM m₀ (n + 1) s.1 + (-1 : ℝ) * evalCLM m₀ n s.1 =
        evalCLM m₀ (n + 1) s.1 - evalCLM m₀ n s.1 := by ring
    rw [h1, hc m₀, hc m]
    field_simp [hm₀]
  · rw [dif_neg hex]
    push Not at hex
    have h := hc m
    rw [hex m, zero_mul] at h
    simpa [evalCLM_apply] using h

noncomputable def singleCoord {k : ℕ} (m : Fin k) (g : ConvSeq) : E k := Pi.single m g

noncomputable def eSeq (j : ℕ) : ConvSeq :=
  ⟨mkSeq (fun i => if i = j then 1 else 0) 1 (fun i => by split_ifs <;> norm_num),
    ⟨0, tendsto_atTop_of_eventually_const (i₀ := j + 1) (fun i hi => by
      dsimp [mkSeq]
      rw [if_neg (by omega)])⟩⟩

noncomputable def uSeq : ConvSeq :=
  ⟨mkSeq (fun _ => 1) 1 (fun _ => by norm_num), ⟨1, tendsto_const_nhds⟩⟩

noncomputable def gSeq {k : ℕ} (xs : Fin k → ℕ → ℝ) (n : ℕ) : E k :=
  fun m =>
    ⟨mkSeq (fun i => if n < i then xs m n else 0) |xs m n| (fun i => by split_ifs <;> simp),
      ⟨xs m n, tendsto_atTop_of_eventually_const (i₀ := n + 1) (fun i hi => by
        dsimp [mkSeq]
        rw [if_pos (by omega)])⟩⟩

lemma gSeq_mem_V {k : ℕ} (xs : Fin k → ℕ → ℝ) {N₀ n : ℕ} (hn : N₀ ≤ n) :
    gSeq xs n ∈ V xs N₀ := by
  refine ⟨fun m i hi => ?_, fun j hj => ?_⟩
  · change (if n < i then xs m n else 0) = 0
    rw [if_neg (by omega)]
  · refine ⟨if j = n then 1 else 0, fun m => ?_⟩
    change (if n < j + 1 then xs m n else 0) - (if n < j then xs m n else 0) =
      xs m j * (if j = n then 1 else 0)
    by_cases hjn : j = n
    · subst hjn; simp
    · have h1 : n < j + 1 ↔ n < j := by omega
      simp [hjn, h1]

lemma gSeq_decomp {k : ℕ} (xs : Fin k → ℕ → ℝ) (n : ℕ) :
    gSeq xs n = ∑ m : Fin k, xs m n • (singleCoord m uSeq -
      ∑ j ∈ Finset.range (n + 1), singleCoord m (eSeq j)) := by
  ext m i
  have hcoord : ∀ m' : Fin k,
      ((singleCoord m' uSeq - ∑ j ∈ Finset.range (n + 1), singleCoord m' (eSeq j)) m).1 i =
        if m = m' then (if n < i then 1 else 0) else 0 := by
    intro m'
    by_cases hmm : m = m'
    · subst hmm
      have hsum_eval : ((∑ j ∈ Finset.range (n + 1), singleCoord m (eSeq j)) m).1 i =
          ∑ j ∈ Finset.range (n + 1), (if i = j then (1 : ℝ) else 0) := by
        simp only [Finset.sum_apply, Submodule.coe_sum, BoundedContinuousFunction.coe_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp [singleCoord, eSeq, mkSeq]
      have hsum_ind : ∑ j ∈ Finset.range (n + 1), (if i = j then (1 : ℝ) else 0) =
          if i ≤ n then 1 else 0 := by
        by_cases hi : i ≤ n
        · rw [if_pos hi, Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
        · rw [if_neg hi, Finset.sum_eq_zero]
          intro j hj
          have := Finset.mem_range.mp hj
          rw [if_neg (by omega)]
      simp only [Pi.sub_apply, Submodule.coe_sub, BoundedContinuousFunction.coe_sub]
      rw [hsum_eval, hsum_ind]
      have hu : ((singleCoord m uSeq) m).1 i = 1 := by simp [singleCoord, uSeq, mkSeq]
      rw [hu]
      by_cases hi : i ≤ n
      · have hlt : ¬ n < i := Nat.not_lt.mpr hi
        simp [hi, hlt]
      · have hlt : n < i := Nat.lt_of_not_ge hi
        simp [hi, hlt]
    · simp [singleCoord, hmm]
  simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
    BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul, smul_eq_mul]
  calc (gSeq xs n m).1 i = if n < i then xs m n else 0 := rfl
    _ = ∑ m' : Fin k, xs m' n * (if m = m' then (if n < i then 1 else 0) else 0) := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hm'; simp [Ne.symm hm']
        · intro hnot; exact absurd (Finset.mem_univ m) hnot
    _ = ∑ m' : Fin k, xs m' n *
        ((singleCoord m' uSeq - ∑ j ∈ Finset.range (n + 1), singleCoord m' (eSeq j)) m).1 i := by
        refine Finset.sum_congr rfl (fun m' _ => ?_)
        rw [hcoord m']

lemma bounded_l1_of_dual {k : ℕ} (Text : StrongDual ℝ (E k)) (m : Fin k) :
    Summable (fun j : ℕ => |Text (singleCoord m (eSeq j))|) := by
  refine summable_of_sum_range_le (c := ‖Text‖) (fun j => abs_nonneg _) (fun K => ?_)
  let sgn : ℕ → ℝ := fun j => if 0 ≤ Text (singleCoord m (eSeq j)) then 1 else -1
  let v : E k := ∑ j ∈ Finset.range K, sgn j • singleCoord m (eSeq j)
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro m'
    change ‖(v m').1‖ ≤ 1
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro i
    have hvm' : (v m').1 i =
        ∑ j ∈ Finset.range K, sgn j * (if m' = m then (if i = j then 1 else 0) else 0) := by
      dsimp [v, singleCoord]
      simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
        BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul, smul_eq_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hmm : m' = m
      · subst hmm
        simp [eSeq, mkSeq]
      · simp [hmm]
    rw [hvm', Real.norm_eq_abs]
    by_cases hmm : m' = m
    · subst hmm
      simp only [↓reduceIte]
      by_cases hiK : i < K
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, mul_one]
          dsimp [sgn]
          split_ifs <;> norm_num
        · intro j _ hji
          simp [Ne.symm hji]
        · intro hi_not
          exact absurd (Finset.mem_range.mpr hiK) hi_not
      · rw [Finset.sum_eq_zero (fun j hj => by
          have hne : i ≠ j := by have := Finset.mem_range.mp hj; omega
          simp [hne])]
        norm_num
    · simp [hmm]
  have hTv : Text v = ∑ j ∈ Finset.range K, |Text (singleCoord m (eSeq j))| := by
    dsimp [v]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, smul_eq_mul]
    dsimp [sgn]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
  rw [← hTv]
  have hle := Text.le_opNorm v
  rw [Real.norm_eq_abs] at hle
  exact le_trans (le_abs_self _) (le_trans hle (mul_le_of_le_one_right (norm_nonneg Text) hv_norm))

lemma forward_dir (k : ℕ) (xs : Fin k → ℕ → ℝ) (y : ℕ → ℝ)
    (hsub : (⋂ m : Fin k, OMA.S_mo_400921.A (xs m)) ⊆ OMA.S_mo_400921.A y) :
    ∃ (N₀ : ℕ) (L : Fin k → ℕ → ℝ),
      (∀ m : Fin k, Summable (fun n : ℕ => |L m (n + 1) - L m n|)) ∧
        ∀ n : ℕ, N₀ ≤ n → y n = ∑ m : Fin k, xs m n * L m n := by
  obtain ⟨N₀, hvan⟩ := step0_vanish xs y hsub
  let TN : ℕ → V xs N₀ →L[ℝ] ℝ := fun N =>
    (∑ n ∈ Finset.Ico N₀ N, y n • stepCoeff xs n).comp (V xs N₀).subtypeL
  have hTN_apply : ∀ (N : ℕ) (s : V xs N₀),
      TN N s = ∑ n ∈ Finset.Ico N₀ N, y n * stepCoeff xs n s.1 := by
    intro N s
    simp [TN]
  have hTN_tendsto : ∀ s : V xs N₀, ∃ l : ℝ, Tendsto (fun N : ℕ => TN N s) atTop (nhds l) := by
    intro s
    let a : ℕ → ℝ := fun n => if N₀ ≤ n then stepCoeff xs n s.1 else 0
    have ha_in : a ∈ ⋂ m : Fin k, OMA.S_mo_400921.A (xs m) := by
      rw [Set.mem_iInter]
      intro m
      obtain ⟨lm, hlm⟩ := (s.1 m).2
      refine ⟨lm, hlm.congr' ?_⟩
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      have hsplit : ∑ n ∈ Finset.range N, xs m n * a n =
          ∑ n ∈ Finset.range N₀, xs m n * a n + ∑ n ∈ Finset.Ico N₀ N, xs m n * a n :=
        (Finset.sum_range_add_sum_Ico (fun n => xs m n * a n) hN).symm
      have hp1 : ∑ n ∈ Finset.range N₀, xs m n * a n = 0 := by
        refine Finset.sum_eq_zero (fun n hn => ?_)
        have hlt : ¬ N₀ ≤ n := Nat.not_le.mpr (Finset.mem_range.mp hn)
        simp [a, hlt]
      have hp2 : ∑ n ∈ Finset.Ico N₀ N, xs m n * a n = (s.1 m).1 N := by
        have hstep : ∑ n ∈ Finset.Ico N₀ N, xs m n * a n =
            ∑ n ∈ Finset.Ico N₀ N, (evalCLM m (n + 1) s.1 - evalCLM m n s.1) := by
          refine Finset.sum_congr rfl (fun n hn => ?_)
          have hge : N₀ ≤ n := (Finset.mem_Ico.mp hn).1
          simp only [a, if_pos hge]
          exact (stepCoeff_spec xs s hge m).symm
        rw [hstep, Finset.sum_Ico_eq_sub _ hN]
        have htel : ∀ M : ℕ, ∑ n ∈ Finset.range M, (evalCLM m (n + 1) s.1 - evalCLM m n s.1) =
            (s.1 m).1 M - (s.1 m).1 0 := by
          intro M
          induction M with
          | zero => simp
          | succ M ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [evalCLM_apply]
            ring
        rw [htel N, htel N₀]
        have hN0_eq : (s.1 m).1 N₀ = 0 := s.2.1 m N₀ le_rfl
        have h0_eq : (s.1 m).1 0 = 0 := s.2.1 m 0 (Nat.zero_le N₀)
        rw [hN0_eq, h0_eq]
        ring
      rw [hsplit, hp1, zero_add, hp2]
    obtain ⟨ly, hly⟩ := hsub ha_in
    refine ⟨ly, hly.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    have hsplit : ∑ n ∈ Finset.range N, y n * a n =
        ∑ n ∈ Finset.range N₀, y n * a n + ∑ n ∈ Finset.Ico N₀ N, y n * a n :=
      (Finset.sum_range_add_sum_Ico (fun n => y n * a n) hN).symm
    have hp1 : ∑ n ∈ Finset.range N₀, y n * a n = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      have hlt : ¬ N₀ ≤ n := Nat.not_le.mpr (Finset.mem_range.mp hn)
      simp [a, hlt]
    have hp2 : ∑ n ∈ Finset.Ico N₀ N, y n * a n = TN N s := by
      rw [hTN_apply]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      simp [a, (Finset.mem_Ico.mp hn).1]
    rw [hsplit, hp1, zero_add, hp2]
  have hTN_bdd : ∀ s : V xs N₀, ∃ C : ℝ, ∀ N : ℕ, ‖TN N s‖ ≤ C := by
    intro s
    obtain ⟨l, hl⟩ := hTN_tendsto s
    obtain ⟨C, hC⟩ := bounded_of_tendsto hl
    exact ⟨C, fun N => by simpa [Real.norm_eq_abs] using hC N⟩
  obtain ⟨M, hM⟩ := banach_steinhaus (E := V xs N₀) (F := ℝ) (𝕜 := ℝ) (𝕜₂ := ℝ) (ι := ℕ)
    (g := TN) hTN_bdd
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (TN 0)) (hM 0)
  let Tval : V xs N₀ → ℝ := fun s => Classical.choose (hTN_tendsto s)
  have hTval : ∀ s : V xs N₀, Tendsto (fun N : ℕ => TN N s) atTop (nhds (Tval s)) :=
    fun s => Classical.choose_spec (hTN_tendsto s)
  let Tlin : V xs N₀ →ₗ[ℝ] ℝ :=
    { toFun := Tval
      map_add' := fun s t => by
        have hadd : Tendsto (fun N => TN N s + TN N t) atTop (nhds (Tval s + Tval t)) :=
          (hTval s).add (hTval t)
        have hst : Tendsto (fun N => TN N s + TN N t) atTop (nhds (Tval (s + t))) := by
          simpa using hTval (s + t)
        exact tendsto_nhds_unique hst hadd
      map_smul' := fun r s => by
        have hsmul : Tendsto (fun N => r * TN N s) atTop (nhds (r * Tval s)) :=
          (hTval s).const_mul r
        have hrs : Tendsto (fun N => r * TN N s) atTop (nhds (Tval (r • s))) := by
          simpa [smul_eq_mul] using hTval (r • s)
        exact tendsto_nhds_unique hrs hsmul }
  let T : StrongDual ℝ (V xs N₀) := LinearMap.mkContinuous Tlin M (fun s => by
    have hle : ∀ N : ℕ, |TN N s| ≤ M * ‖s‖ := fun N => by
      have := (TN N).le_opNorm s
      rw [Real.norm_eq_abs] at this
      exact le_trans this (mul_le_mul_of_nonneg_right (hM N) (norm_nonneg s))
    have habs : Tendsto (fun N => |TN N s|) atTop (nhds |Tval s|) := (hTval s).abs
    simpa [Real.norm_eq_abs, Tlin] using le_of_tendsto habs (Eventually.of_forall hle))
  obtain ⟨Text, hText_ext, _hText_norm⟩ := exists_extension_norm_eq (V xs N₀) T
  let L : Fin k → ℕ → ℝ := fun m n =>
    Text (singleCoord m uSeq) - ∑ j ∈ Finset.range (n + 1), Text (singleCoord m (eSeq j))
  refine ⟨N₀, L, fun m => ?_, fun n hn => ?_⟩
  · have hdiff : (fun n : ℕ => |L m (n + 1) - L m n|) =
        fun n : ℕ => |Text (singleCoord m (eSeq (n + 1)))| := by
      funext n
      have hsubL : L m (n + 1) - L m n = -Text (singleCoord m (eSeq (n + 1))) := by
        dsimp only [L]
        rw [Finset.sum_range_succ]
        ring
      rw [hsubL, abs_neg]
    rw [hdiff]
    exact (summable_nat_add_iff 1).mpr (bounded_l1_of_dual Text m)
  · by_cases hex : ∃ m₀ : Fin k, xs m₀ n ≠ 0
    · let s_n : V xs N₀ := ⟨gSeq xs n, gSeq_mem_V xs hn⟩
      have hTN_sn : ∀ N : ℕ, n < N → TN N s_n = y n := by
        intro N hN
        rw [hTN_apply]
        have hmem_n : n ∈ Finset.Ico N₀ N := Finset.mem_Ico.mpr ⟨hn, hN⟩
        rw [Finset.sum_eq_single n]
        · have hsc : stepCoeff xs n s_n.1 = 1 := by
            dsimp only [stepCoeff]
            rw [dif_pos hex]
            set m₀ := Classical.choose hex
            have hm₀ : xs m₀ n ≠ 0 := Classical.choose_spec hex
            simp only [smul_apply, add_apply, smul_eq_mul, evalCLM_apply]
            change (xs m₀ n)⁻¹ * ((if n < n + 1 then xs m₀ n else 0) +
              (-1 : ℝ) * (if n < n then xs m₀ n else 0)) = 1
            simp [hm₀]
          rw [hsc, mul_one]
        · intro j hj hjn
          have hsc0 : stepCoeff xs j s_n.1 = 0 := by
            dsimp only [stepCoeff]
            split_ifs with hexj
            · set m₀ := Classical.choose hexj
              simp only [smul_apply, add_apply, smul_eq_mul, evalCLM_apply]
              have h1 : n < j + 1 ↔ n < j := by omega
              change (xs m₀ j)⁻¹ * ((if n < j + 1 then xs m₀ n else 0) +
                (-1 : ℝ) * (if n < j then xs m₀ n else 0)) = 0
              simp only [h1]
              split_ifs <;> ring
            · rfl
          rw [hsc0, mul_zero]
        · intro hnot
          exact absurd hmem_n hnot
      have hT_sn : T s_n = y n := by
        have hlim : Tendsto (fun N : ℕ => TN N s_n) atTop (nhds (y n)) :=
          tendsto_atTop_of_eventually_const (i₀ := n + 1) hTN_sn
        exact tendsto_nhds_unique (hTval s_n) hlim
      have hText_sn : Text (gSeq xs n) = ∑ m : Fin k, xs m n * L m n := by
        rw [gSeq_decomp xs n, map_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [map_smul, smul_eq_mul, map_sub, map_sum]
      rw [← hT_sn, ← hText_ext s_n]
      exact hText_sn
    · push Not at hex
      rw [hvan n hn hex]
      simp [hex]

end Forward

theorem main :
    ∀ (k : ℕ) (xs : Fin k → ℕ → ℝ) (y : ℕ → ℝ),
      (⋂ m : Fin k, OMA.S_mo_400921.A (xs m)) ⊆ OMA.S_mo_400921.A y ↔
        ∃ (N₀ : ℕ) (L : Fin k → ℕ → ℝ),
          (∀ m : Fin k, Summable (fun n : ℕ => |L m (n + 1) - L m n|)) ∧
            ∀ n : ℕ, N₀ ≤ n → y n = ∑ m : Fin k, xs m n * L m n := by
  intro k xs y
  exact ⟨forward_dir k xs y, backward_dir k xs y⟩

end MO400921Proof

theorem OMA.solution : type_of% @OMA.S_mo_400921.main := @MO400921Proof.main
