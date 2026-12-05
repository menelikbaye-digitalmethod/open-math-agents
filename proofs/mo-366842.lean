import OMAStatements.S_mo_366842

open Filter MeasureTheory TopologicalSpace
open scoped Topology NNReal ENNReal Function

namespace MO366842Proof

private lemma opens_disjoint_iff {X : Type*} [TopologicalSpace X] {U V : Opens X} :
    Disjoint U V ↔ Disjoint (U : Set X) (V : Set X) := by
  rw [disjoint_iff, Set.disjoint_iff_inter_eq_empty, Opens.ext_iff, Opens.coe_inf, Opens.coe_bot]

structure IsRealContVal {X : Type*} [TopologicalSpace X] (u : Opens X → ℝ) : Prop where
  map_bot : u ⊥ = 0
  modular : ∀ U V : Opens X, u (U ⊔ V) + u (U ⊓ V) = u U + u V
  continuous_iSup : ∀ U : ℕ → Opens X, Monotone U →
    Tendsto (fun n => u (U n)) atTop (nhds (u (⨆ n, U n)))

private lemma isRealContVal_re {X : Type*} [TopologicalSpace X] {v : Opens X → ℂ}
    (hv : OMA.S_mo_366842.IsContinuousValuation v) :
    IsRealContVal (fun U => (v U).re) where
  map_bot := by simp [hv.map_bot]
  modular U V := by
    have h := congrArg Complex.re (hv.modular U V)
    simpa using h
  continuous_iSup U hU := (Complex.continuous_re.continuousAt.tendsto).comp (hv.continuous_iSup U hU)

private lemma isRealContVal_im {X : Type*} [TopologicalSpace X] {v : Opens X → ℂ}
    (hv : OMA.S_mo_366842.IsContinuousValuation v) :
    IsRealContVal (fun U => (v U).im) where
  map_bot := by simp [hv.map_bot]
  modular U V := by
    have h := congrArg Complex.im (hv.modular U V)
    simpa using h
  continuous_iSup U hU := (Complex.continuous_im.continuousAt.tendsto).comp (hv.continuous_iSup U hU)

private lemma isRealContVal_neg {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) : IsRealContVal (fun U => -u U) where
  map_bot := by simp [hu.map_bot]
  modular U V := by linarith [hu.modular U V]
  continuous_iSup U hU := (hu.continuous_iSup U hU).neg

private lemma sum_finset_disjoint {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) {ι : Type*} [DecidableEq ι] (s : Finset ι) (W : ι → Opens X)
    (hdisj : Pairwise (Disjoint on W)) :
    u (s.sup W) = ∑ i ∈ s, u (W i) := by
  induction s using Finset.induction_on with
  | empty => simp [hu.map_bot]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih]
    have hd : W a ⊓ s.sup W = ⊥ := by
      rw [← disjoint_iff]
      exact Finset.disjoint_sup_right.mpr fun b hb => hdisj (fun h => ha (h ▸ hb))
    have hm := hu.modular (W a) (s.sup W)
    rw [hd, hu.map_bot, add_zero] at hm
    exact hm

open Classical in
private lemma summable_nonneg_subset {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) (W : ℕ → Opens X) (hdisj : Pairwise (Disjoint on W))
    (S : Set ℕ) (hnonneg : ∀ n ∈ S, 0 ≤ u (W n)) :
    Summable (fun n => if n ∈ S then u (W n) else 0) := by
  let f : ℕ → ℝ := fun n => if n ∈ S then u (W n) else 0
  let U : ℕ → Opens X := fun N => (Finset.range N).sup (fun n => if n ∈ S then W n else ⊥)
  have hU_mono : Monotone U := fun m n hmn => Finset.sup_mono (Finset.range_mono hmn)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by
    by_cases hn : n ∈ S
    · simp [f, hn, hnonneg n hn]
    · simp [f, hn]
  have hdisj' : Pairwise (Disjoint on fun n => if n ∈ S then W n else ⊥) := by
    intro i j hij
    change Disjoint (if i ∈ S then W i else ⊥) (if j ∈ S then W j else ⊥)
    split_ifs
    · exact hdisj hij
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have hsum_eq : ∀ N, ∑ n ∈ Finset.range N, f n = u (U N) := fun N => by
    have h1 := sum_finset_disjoint hu (Finset.range N) (fun n => if n ∈ S then W n else ⊥) hdisj'
    rw [h1]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n ∈ S
    · simp [f, hn]
    · simp [f, hn, hu.map_bot]
  have htend := hu.continuous_iSup U hU_mono
  have h_bdd : BddAbove (Set.range (fun N => ∑ n ∈ Finset.range N, f n)) := by
    simp_rw [hsum_eq]
    exact htend.bddAbove_range
  exact summable_of_sum_range_le hf_nonneg fun N => le_csSup h_bdd ⟨N, rfl⟩

private lemma summable_disjoint {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) (W : ℕ → Opens X) (hdisj : Pairwise (Disjoint on W)) :
    Summable (fun n => |u (W n)|) := by
  classical
  have hpos := summable_nonneg_subset hu W hdisj {n | 0 ≤ u (W n)} fun _ h => h
  have hneg := summable_nonneg_subset (isRealContVal_neg hu) W hdisj {n | u (W n) < 0}
    fun _ h => le_of_lt (neg_pos.mpr h)
  have hadd := hpos.add hneg
  refine hadd.congr fun n => ?_
  by_cases hn : 0 ≤ u (W n)
  · have hn' : ¬ u (W n) < 0 := not_lt.mpr hn
    simp [Set.mem_ofPred_eq, hn, hn', abs_of_nonneg hn]
  · have hn' : u (W n) < 0 := lt_of_not_ge hn
    simp [Set.mem_ofPred_eq, hn, hn', abs_of_neg hn']

private lemma tendsto_zero_disjoint {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) (W : ℕ → Opens X) (hdisj : Pairwise (Disjoint on W)) :
    Tendsto (fun n => u (W n)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact (summable_disjoint hu W hdisj).tendsto_atTop_zero

noncomputable def var {X : Type*} [TopologicalSpace X] (u : Opens X → ℝ) (U : Opens X) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (W : Fin k → Opens X) (_ : ∀ i, W i ≤ U) (_ : Pairwise (Disjoint on W)),
    ∑ i : Fin k, ENNReal.ofReal |u (W i)|

private lemma var_mono {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ} {U V : Opens X}
    (hUV : U ≤ V) : var u U ≤ var u V := by
  refine iSup₂_le fun k W => iSup₂_le fun hW hdisj => ?_
  exact le_iSup₂_of_le k W (le_iSup₂_of_le (fun i => (hW i).trans hUV) hdisj le_rfl)

private lemma var_union_le {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) (U V : Opens X) :
    var u (U ⊔ V) ≤ 2 * var u U + var u V := by
  refine iSup₂_le fun k W => iSup₂_le fun hW hdisj => ?_
  have h_le : ∀ i : Fin k, ENNReal.ofReal |u (W i)| ≤
      ENNReal.ofReal |u (W i ⊓ U)| + ENNReal.ofReal |u (W i ⊓ V)| +
      ENNReal.ofReal |u (W i ⊓ U ⊓ V)| := fun i => by
    have hsup : (W i ⊓ U) ⊔ (W i ⊓ V) = W i := by
      rw [← inf_sup_left, inf_eq_left.mpr (hW i)]
    have hinf : (W i ⊓ U) ⊓ (W i ⊓ V) = W i ⊓ U ⊓ V := by
      rw [inf_assoc, inf_left_comm U (W i) V, ← inf_assoc, inf_idem, inf_assoc]
    have hm := hu.modular (W i ⊓ U) (W i ⊓ V)
    rw [hsup, hinf] at hm
    have h_abs : |u (W i)| ≤ |u (W i ⊓ U)| + |u (W i ⊓ V)| + |u (W i ⊓ U ⊓ V)| := by
      have h1 : u (W i) = u (W i ⊓ U) + u (W i ⊓ V) - u (W i ⊓ U ⊓ V) := by linarith
      rw [h1]
      calc |u (W i ⊓ U) + u (W i ⊓ V) - u (W i ⊓ U ⊓ V)|
        _ ≤ |u (W i ⊓ U) + u (W i ⊓ V)| + |u (W i ⊓ U ⊓ V)| := abs_sub _ _
        _ ≤ |u (W i ⊓ U)| + |u (W i ⊓ V)| + |u (W i ⊓ U ⊓ V)| := by gcongr; exact abs_add_le _ _
    calc ENNReal.ofReal |u (W i)|
      _ ≤ ENNReal.ofReal (|u (W i ⊓ U)| + |u (W i ⊓ V)| + |u (W i ⊓ U ⊓ V)|) :=
          ENNReal.ofReal_le_ofReal h_abs
      _ = ENNReal.ofReal |u (W i ⊓ U)| + ENNReal.ofReal |u (W i ⊓ V)| +
          ENNReal.ofReal |u (W i ⊓ U ⊓ V)| := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity)]
  have h1 : ∑ i : Fin k, ENNReal.ofReal |u (W i ⊓ U)| ≤ var u U := by
    refine le_iSup₂_of_le k (fun i => W i ⊓ U) (le_iSup₂_of_le (fun _ => inf_le_right) ?_ le_rfl)
    intro i j hij
    exact (hdisj hij).mono inf_le_left inf_le_left
  have h2 : ∑ i : Fin k, ENNReal.ofReal |u (W i ⊓ V)| ≤ var u V := by
    refine le_iSup₂_of_le k (fun i => W i ⊓ V) (le_iSup₂_of_le (fun _ => inf_le_right) ?_ le_rfl)
    intro i j hij
    exact (hdisj hij).mono inf_le_left inf_le_left
  have h3 : ∑ i : Fin k, ENNReal.ofReal |u (W i ⊓ U ⊓ V)| ≤ var u U := by
    refine le_iSup₂_of_le k (fun i => W i ⊓ U ⊓ V)
      (le_iSup₂_of_le (fun _ => inf_le_left.trans inf_le_right) ?_ le_rfl)
    intro i j hij
    exact (hdisj hij).mono (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_left)
  calc ∑ i : Fin k, ENNReal.ofReal |u (W i)|
    _ ≤ ∑ i : Fin k, (ENNReal.ofReal |u (W i ⊓ U)| + ENNReal.ofReal |u (W i ⊓ V)| +
        ENNReal.ofReal |u (W i ⊓ U ⊓ V)|) := Finset.sum_le_sum fun i _ => h_le i
    _ = (∑ i : Fin k, ENNReal.ofReal |u (W i ⊓ U)|) +
        (∑ i : Fin k, ENNReal.ofReal |u (W i ⊓ V)|) +
        (∑ i : Fin k, ENNReal.ofReal |u (W i ⊓ U ⊓ V)|) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ var u U + var u V + var u U := add_le_add (add_le_add h1 h2) h3
    _ = 2 * var u U + var u V := by rw [two_mul]; ring

private lemma var_finset_sup_lt_top {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) {ι : Type*} (s : Finset ι) (B : ι → Opens X)
    (hB : ∀ i ∈ s, var u (B i) < ⊤) :
    var u (s.sup B) < ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    have h0 : var u ⊥ = 0 := by
      refine le_antisymm ?_ bot_le
      refine iSup₂_le fun k W => iSup₂_le fun hW _ => ?_
      have hw0 : ∀ i, W i = ⊥ := fun i => le_bot_iff.mp (hW i)
      simp [hw0, hu.map_bot]
    rw [h0]
    exact ENNReal.zero_lt_top
  | @insert a s ha ih =>
    rw [Finset.sup_insert]
    have ha_lt := hB a (Finset.mem_insert_self a s)
    have hs_lt := ih fun b hb => hB b (Finset.mem_insert_of_mem hb)
    refine lt_of_le_of_lt (var_union_le hu (B a) (s.sup B)) ?_
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) ha_lt, hs_lt⟩

private lemma var_iSup_eq {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) (U : ℕ → Opens X) (hU : Monotone U) :
    var u (⨆ n, U n) = ⨆ n, var u (U n) := by
  refine le_antisymm ?_ (iSup_le fun n => var_mono (le_iSup U n))
  refine iSup₂_le fun k W => iSup₂_le fun hW hdisj => ?_
  have hW_eq : ∀ i : Fin k, W i = ⨆ n, W i ⊓ U n := fun i => by
    ext x
    simp only [Opens.coe_iSup, Opens.coe_inf, Set.mem_iUnion, Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · intro hx
      have hx' : x ∈ ((⨆ n, U n : Opens X) : Set X) := hW i hx
      rw [Opens.coe_iSup, Set.mem_iUnion] at hx'
      rcases hx' with ⟨n, hn⟩
      exact ⟨n, hx, hn⟩
    · rintro ⟨_, hx, _⟩; exact hx
  have htend_each : ∀ i : Fin k,
      Tendsto (fun n => ENNReal.ofReal |u (W i ⊓ U n)|) atTop (nhds (ENNReal.ofReal |u (W i)|)) :=
    fun i => by
      have hm : Monotone (fun n => W i ⊓ U n) := fun _ _ hmn => inf_le_inf_left _ (hU hmn)
      have hc := hu.continuous_iSup (fun n => W i ⊓ U n) hm
      rw [← hW_eq i] at hc
      exact (ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp hc
  have htend_sum :
      Tendsto (fun n => ∑ i : Fin k, ENNReal.ofReal |u (W i ⊓ U n)|) atTop
        (nhds (∑ i : Fin k, ENNReal.ofReal |u (W i)|)) :=
    tendsto_finsetSum Finset.univ fun i _ => htend_each i
  refine le_of_tendsto htend_sum (Eventually.of_forall fun n => ?_)
  refine le_trans ?_ (le_iSup (fun m => var u (U m)) n)
  refine le_iSup₂_of_le k (fun i => W i ⊓ U n) (le_iSup₂_of_le (fun _ => inf_le_right) ?_ le_rfl)
  intro i j hij
  exact (hdisj hij).mono inf_le_left inf_le_left

private lemma exists_fin_disjoint_of_var_gt {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    {U : Opens X} {r : ℝ≥0∞} (hr : r < var u U) :
    ∃ (k : ℕ) (W : Fin k → Opens X), (∀ i, W i ≤ U) ∧ Pairwise (Disjoint on W) ∧
      r < ∑ i : Fin k, ENNReal.ofReal |u (W i)| := by
  simp only [var, lt_iSup_iff] at hr
  rcases hr with ⟨k, W, hW, hdisj, hlt⟩
  exact ⟨k, W, hW, hdisj, hlt⟩

private lemma false_of_disjoint_blocks {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) (P : ℕ → Σ k : ℕ, Fin k → Opens X)
    (hdisj_in : ∀ j, Pairwise (Disjoint on (P j).2))
    (hdisj_betw : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ i₁ i₂, Disjoint ((P j₁).2 i₁) ((P j₂).2 i₂))
    (hone : ∀ j, (1 : ℝ≥0∞) ≤ ∑ i : Fin (P j).1, ENNReal.ofReal |u ((P j).2 i)|) :
    False := by
  let W : ℕ → Opens X := fun m =>
    let p := Nat.unpair m
    if h : p.2 < (P p.1).1 then (P p.1).2 ⟨p.2, h⟩ else ⊥
  have hW_disj : Pairwise (Disjoint on W) := by
    intro m₁ m₂ hm
    change Disjoint (W m₁) (W m₂)
    dsimp only [W]
    split_ifs with h₁ h₂
    · by_cases hj : (Nat.unpair m₁).1 = (Nat.unpair m₂).1
      · have h_eq_fst : ∀ {a b : ℕ} (hab : a = b) (ha : (Nat.unpair m₁).2 < (P a).1)
            (hb : (Nat.unpair m₂).2 < (P b).1) (hne : (Nat.unpair m₁).2 ≠ (Nat.unpair m₂).2),
            Disjoint ((P a).2 ⟨(Nat.unpair m₁).2, ha⟩) ((P b).2 ⟨(Nat.unpair m₂).2, hb⟩) := by
          rintro a _ rfl ha hb hne
          exact hdisj_in a (Fin.ne_of_val_ne hne)
        refine h_eq_fst hj h₁ h₂ (fun heq => hm ?_)
        rw [← Nat.pair_unpair m₁, ← Nat.pair_unpair m₂, hj, heq]
      · exact hdisj_betw _ _ hj _ _
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have hsum := summable_disjoint hu W hW_disj
  have htsum_ge : ∀ N : ℕ, (N : ℝ) ≤ ∑' m, |u (W m)| := fun N => by
    let emb : ∀ j : ℕ, Fin (P j).1 ↪ ℕ := fun j =>
      ⟨fun i => Nat.pair j i.1, fun i₁ i₂ heq => by
        have hp := congrArg Nat.unpair heq
        simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
        exact Fin.ext hp.2⟩
    let S : Finset ℕ := (Finset.range N).biUnion fun j =>
      (Finset.univ : Finset (Fin (P j).1)).map (emb j)
    calc (N : ℝ) = ∑ _ ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ Finset.range N, ∑ i : Fin (P j).1, |u ((P j).2 i)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := hone j
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at hj
          exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp hj
      _ = ∑ m ∈ S, |u (W m)| := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [W, emb]
            change |u ((P j).2 i)| = |u (if h : (Nat.unpair (Nat.pair j i.1)).2 <
              (P (Nat.unpair (Nat.pair j i.1)).1).1 then
              (P (Nat.unpair (Nat.pair j i.1)).1).2 ⟨_, h⟩ else ⊥)|
            rw [Nat.unpair_pair]
            simp [i.isLt]
          · intro j₁ _ j₂ _ hj
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro m hm₁ hm₂
            rw [Finset.mem_map] at hm₁ hm₂
            rcases hm₁ with ⟨i₁, _, rfl⟩
            rcases hm₂ with ⟨i₂, _, heq⟩
            change Nat.pair j₂ i₂.1 = Nat.pair j₁ i₁.1 at heq
            have hp := congrArg Nat.unpair heq
            simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
            exact hj hp.1.symm
      _ ≤ ∑' m, |u (W m)| := hsum.sum_le_tsum S (fun _ _ => abs_nonneg _)
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' m, |u (W m)|)
  linarith [htsum_ge N]

private lemma local_bound_at {X : Type*} [MetricSpace X]
    {u : Opens X → ℝ} (hu : IsRealContVal u) (x₀ : X) :
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (M : ℝ), 0 ≤ M ∧
      ∀ W : Opens X, x₀ ∈ (W : Set X) → (W : Set X) ⊆ Metric.ball x₀ r₀ → |u W| ≤ M := by
  by_contra hno
  push Not at hno
  have hstep : ∀ (n : ℕ), ∃ (W : Opens X), x₀ ∈ (W : Set X) ∧
      (W : Set X) ⊆ Metric.ball x₀ (1 / (n + 1 : ℝ)) ∧ (n : ℝ) < |u W| :=
    fun n => hno (1 / (n + 1 : ℝ)) (by positivity) (n : ℝ) (Nat.cast_nonneg n)
  choose W hW_mem hW_sub hW_gt using hstep
  have hrad : ∀ (k : ℕ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / (k + 1 : ℝ) ∧
      Metric.closedBall x₀ ρ ⊆ (W k : Set X) := fun k => by
    rcases Metric.isOpen_iff.mp (W k).isOpen x₀ (hW_mem k) with ⟨δ, hδ, hδ_sub⟩
    refine ⟨min (δ / 2) (1 / (2 * (k + 1 : ℝ))), by positivity, ?_, ?_⟩
    · refine lt_of_le_of_lt (min_le_right _ _) ?_
      exact div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
    · intro y hy
      apply hδ_sub
      exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
  choose ρ hρ_pos hρ_lt hρ_sub using hrad
  let nextIdx : ℕ → ℕ := fun n => Nat.rec 0 (fun _ prev =>
    Nat.find (exists_nat_one_div_lt (hρ_pos prev))) n
  have hn_rad : ∀ k, 1 / ((nextIdx (k + 1) : ℝ) + 1) < ρ (nextIdx k) := fun k =>
    Nat.find_spec (exists_nat_one_div_lt (hρ_pos (nextIdx k)))
  have h_mono_r : ∀ k, ρ (nextIdx (k + 1)) < ρ (nextIdx k) := fun k =>
    lt_trans (hρ_lt _) (hn_rad k)
  have h_anti_r : ∀ {a b}, a ≤ b → ρ (nextIdx b) ≤ ρ (nextIdx a) := fun {a b} hab => by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans (le_of_lt (h_mono_r _)) ih
  let D : ℕ → Opens X := fun k => ⟨Metric.ball x₀ (ρ (nextIdx k)), Metric.isOpen_ball⟩
  let A : ℕ → Opens X := fun k =>
    ⟨(W (nextIdx k) : Set X) \ Metric.closedBall x₀ (ρ (nextIdx (k + 1))),
      (W (nextIdx k)).isOpen.sdiff Metric.isClosed_closedBall⟩
  have hA_disj : Pairwise (Disjoint on fun k => A (2 * k)) := by
    have hball_step : ∀ k m, k < m →
        (A (2 * m) : Set X) ⊆ Metric.closedBall x₀ (ρ (nextIdx (2 * k + 1))) := fun k m hkm y hy => by
      have hy_ball : y ∈ Metric.ball x₀ (1 / ((nextIdx (2 * m) : ℝ) + 1)) := hW_sub _ hy.1
      have h2m : 2 * m = (2 * m - 1) + 1 := by omega
      have hm_le : 2 * k + 1 ≤ 2 * m - 1 := by omega
      have h1 : 1 / ((nextIdx (2 * m) : ℝ) + 1) ≤ ρ (nextIdx (2 * k + 1)) := by
        rw [h2m]
        exact le_of_lt (lt_of_lt_of_le (hn_rad (2 * m - 1)) (h_anti_r hm_le))
      exact Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hy_ball h1))
    have h_lt : ∀ a b, a < b → Disjoint (A (2 * a)) (A (2 * b)) := fun a b hlt => by
      rw [opens_disjoint_iff, Set.disjoint_left]
      intro y hyi hyj
      exact hyi.2 (hball_step a b hlt hyj)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact h_lt i j h
    · exact (h_lt j i h).symm
  have hAD_eq : ∀ k, A k ⊔ D k = W (nextIdx k) := fun k => by
    ext y
    simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, A, D]
    constructor
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · exact hρ_sub _ (Metric.mem_closedBall.mpr (le_of_lt hy))
    · intro hy
      by_cases hball : dist y x₀ < ρ (nextIdx k)
      · exact Or.inr hball
      · refine Or.inl ⟨hy, ?_⟩
        intro hle
        exact hball (lt_of_le_of_lt hle (h_mono_r k))
  have hAD_inf : ∀ k, A k ⊓ D k = ⟨Metric.ball x₀ (ρ (nextIdx k)) \
      Metric.closedBall x₀ (ρ (nextIdx (k + 1))),
      Metric.isOpen_ball.sdiff Metric.isClosed_closedBall⟩ := fun k => by
    ext y
    simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, A, D]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hρ_sub _ (Metric.mem_closedBall.mpr (le_of_lt h1)), h2⟩, h1⟩
  let E : ℕ → Opens X := fun k => ⟨Metric.ball x₀ (ρ (nextIdx 0)) \
    Metric.closedBall x₀ (ρ (nextIdx (k + 1))),
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall⟩
  have hE_mono : Monotone E := fun a b hab y hy =>
    ⟨hy.1, fun hle => hy.2 (le_trans hle (h_anti_r (Nat.succ_le_succ hab)))⟩
  have hE_union : ∀ k, E k ⊔ D k = D 0 := fun k => by
    ext y
    simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, E, D]
    constructor
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · exact lt_of_lt_of_le hy (h_anti_r (Nat.zero_le k))
    · intro hy
      by_cases hball : dist y x₀ < ρ (nextIdx k)
      · exact Or.inr hball
      · refine Or.inl ⟨hy, ?_⟩
        intro hle
        exact hball (lt_of_le_of_lt hle (h_mono_r k))
  have hE_inf : ∀ k, E k ⊓ D k = A k ⊓ D k := fun k => by
    rw [hAD_inf k]
    ext y
    simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, E, D]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le h1 (h_anti_r (Nat.zero_le k)), h2⟩, h1⟩
  have hu_eq : ∀ k, u (W (nextIdx k)) = u (A k) + u (D 0) - u (E k) := fun k => by
    have h1 := hu.modular (A k) (D k)
    rw [hAD_eq k] at h1
    have h2 := hu.modular (E k) (D k)
    rw [hE_union k, hE_inf k] at h2
    linarith
  have htendA : Tendsto (fun k => u (A (2 * k))) atTop (nhds 0) :=
    tendsto_zero_disjoint hu (fun k => A (2 * k)) hA_disj
  have htendE : Tendsto (fun k => u (E (2 * k))) atTop (nhds (u (⨆ k, E (2 * k)))) :=
    hu.continuous_iSup (fun k => E (2 * k)) fun _ _ hab => hE_mono (Nat.mul_le_mul_left 2 hab)
  have htendW : Tendsto (fun k => u (W (nextIdx (2 * k)))) atTop
      (nhds (0 + u (D 0) - u (⨆ k, E (2 * k)))) := by
    have h := (htendA.add (tendsto_const_nhds (x := u (D 0)))).sub htendE
    simpa [hu_eq] using h
  have hbdd : ∃ C : ℝ, ∀ k, |u (W (nextIdx (2 * k)))| ≤ C := by
    obtain ⟨C, hC⟩ := htendW.abs.bddAbove_range
    exact ⟨C, fun k => hC ⟨k, rfl⟩⟩
  rcases hbdd with ⟨C, hC⟩
  have h_ge : ∀ m, m ≤ nextIdx m := fun m => by
    induction m with
    | zero => exact le_rfl
    | succ m hm =>
      have h1 : 1 / ((nextIdx (m + 1) : ℝ) + 1) < ρ (nextIdx m) := hn_rad m
      have h2 : ρ (nextIdx m) < 1 / ((nextIdx m : ℝ) + 1) := hρ_lt _
      have hlt' : (nextIdx m : ℝ) + 1 < (nextIdx (m + 1) : ℝ) + 1 :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp (lt_trans h1 h2)
      have hlt'' : nextIdx m < nextIdx (m + 1) := by
        exact_mod_cast (by linarith : (↑(nextIdx m) : ℝ) < (↑(nextIdx (m + 1)) : ℝ))
      omega
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have h1 := hW_gt (nextIdx (2 * k))
  have h2 := hC k
  have h3 : (k : ℝ) ≤ (Nat.cast (nextIdx (2 * k)) : ℝ) := by
    exact_mod_cast (le_trans (by omega : k ≤ 2 * k) (h_ge (2 * k)))
  linarith

private lemma var_top_lt_top {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
    {u : Opens X → ℝ} (hu : IsRealContVal u) :
    var u ⊤ < ⊤ := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  by_contra htop
  have hvar_top : var u ⊤ = ⊤ := eq_top_iff.mpr (not_lt.mp htop)
  let K := CompactExhaustion.choice X
  let U_in : ℕ → Opens X := fun n => ⟨interior (K n), isOpen_interior⟩
  let C_out : ℕ → Opens X := fun n => ⟨(K n)ᶜ, (K.isCompact n).isClosed.isOpen_compl⟩
  have hU_in_mono : Monotone U_in := fun _ _ hmn => interior_mono (K.subset hmn)
  have hC_out_anti : Antitone C_out := fun _ _ hmn => Set.compl_subset_compl.mpr (K.subset hmn)
  have h_cover : ∀ n, U_in (n + 1) ⊔ C_out n = ⊤ := fun n => by
    ext x
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ,
      iff_true, SetLike.mem_coe, U_in, C_out]
    by_cases hx : x ∈ K n
    · exact Or.inl (K.subset_interior_succ n hx)
    · exact Or.inr hx
  have h_iSup_U : ⨆ n, U_in n = ⊤ := by
    ext x
    simp only [Opens.coe_iSup, Opens.coe_top, Set.mem_iUnion, Set.mem_univ, iff_true,
      SetLike.mem_coe, U_in]
    obtain ⟨n, hn⟩ := Set.iUnion_eq_univ_iff.mp K.iUnion_eq x
    exact ⟨n + 1, K.subset_interior_succ n hn⟩
  have h_disj_UC : ∀ n, Disjoint (U_in n) (C_out n) := fun n => by
    rw [opens_disjoint_iff, Set.disjoint_left]
    intro x hxU hxC
    exact hxC (interior_subset hxU)
  by_cases h_out : ∀ n, var u (C_out n) = ⊤
  · -- Subcase 1: var u (C_out n) = ⊤ for all n
    have hstep : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ∃ (k : ℕ) (W : Fin k → Opens X),
        (∀ i, W i ≤ U_in m ⊓ C_out n) ∧ Pairwise (Disjoint on W) ∧
        (1 : ℝ≥0∞) ≤ ∑ i : Fin k, ENNReal.ofReal |u (W i)| := fun n => by
      have h_eq : C_out n = ⨆ m, U_in m ⊓ C_out n := by
        calc C_out n = ⊤ ⊓ C_out n := (top_inf_eq _).symm
          _ = (⨆ m, U_in m) ⊓ C_out n := by rw [h_iSup_U]
          _ = ⨆ m, U_in m ⊓ C_out n := by
            ext x; simp [Opens.coe_iSup, Opens.coe_inf, Set.iUnion_inter]
      have h_sup : ⨆ m, var u (U_in m ⊓ C_out n) = ⊤ := by
        rw [← var_iSup_eq hu _ (fun _ _ hab => inf_le_inf_right _ (hU_in_mono hab)), ← h_eq]
        exact h_out n
      have h1 : (1 : ℝ≥0∞) < ⨆ m, var u (U_in m ⊓ C_out n) := by
        rw [h_sup]; exact ENNReal.one_lt_top
      rcases lt_iSup_iff.mp h1 with ⟨m₀, hm₀⟩
      let m := max m₀ (n + 1)
      have hm_lt : (1 : ℝ≥0∞) < var u (U_in m ⊓ C_out n) :=
        lt_of_lt_of_le hm₀ (var_mono (inf_le_inf_right _ (hU_in_mono (le_max_left _ _))))
      rcases exists_fin_disjoint_of_var_gt hm_lt with ⟨k, W, hW, hdisj, hsum⟩
      exact ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _), k, W, hW, hdisj,
        le_of_lt hsum⟩
    choose next_m hnext_lt step_k step_W hstep_sub hstep_disj hstep_one using hstep
    let idx : ℕ → ℕ := fun j => Nat.rec 0 (fun _ prev => next_m prev) j
    have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun j => hnext_lt (idx j)
    let P : ℕ → Σ k : ℕ, Fin k → Opens X := fun j => ⟨step_k (idx j), step_W (idx j)⟩
    refine false_of_disjoint_blocks hu P (fun j => hstep_disj (idx j)) ?_ (fun j => hstep_one (idx j))
    have h_lt : ∀ a b, a < b → ∀ i₁ i₂, Disjoint ((P a).2 i₁) ((P b).2 i₂) := fun a b hlt i₁ i₂ => by
      have h1 : (P a).2 i₁ ≤ U_in (idx (a + 1)) :=
        (hstep_sub (idx a) i₁).trans inf_le_left
      have h2 : (P b).2 i₂ ≤ C_out (idx b) :=
        (hstep_sub (idx b) i₂).trans inf_le_right
      have h3 : C_out (idx b) ≤ C_out (idx (a + 1)) :=
        hC_out_anti (hidx_strict.monotone (Nat.succ_le_of_lt hlt))
      exact (h_disj_UC (idx (a + 1))).mono h1 (h2.trans h3)
    intro j₁ j₂ hj i₁ i₂
    rcases lt_or_gt_of_ne hj with h | h
    · exact h_lt j₁ j₂ h i₁ i₂
    · exact (h_lt j₂ j₁ h i₂ i₁).symm
  · -- Subcase 2: ∃ N, var u (C_out N) < ⊤
    push Not at h_out
    rcases h_out with ⟨N, hN⟩
    have hN_lt : var u (C_out N) < ⊤ := lt_top_iff_ne_top.mpr hN
    let E := U_in (N + 1)
    have hE_top : var u E = ⊤ := by
      by_contra hE
      have hE_lt : var u E < ⊤ := lt_top_iff_ne_top.mpr hE
      have h_le := var_union_le hu E (C_out N)
      rw [h_cover N, hvar_top] at h_le
      have h_rhs_lt : 2 * var u E + var u (C_out N) < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hE_lt, hN_lt⟩
      exact h_rhs_lt.not_ge h_le
    have hx₀_exists : ∃ x₀ ∈ K (N + 1), ∀ r : ℝ, 0 < r →
        var u (E ⊓ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) = ⊤ := by
      by_contra hno
      push Not at hno
      choose rad hrad_pos hrad_lt using hno
      have hcover : K (N + 1) ⊆ ⋃ x : K (N + 1), Metric.ball x.1 (rad x.1 x.2) := fun x hx =>
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos x hx)⟩
      rcases (K.isCompact (N + 1)).elim_finite_subcover
          (fun x : K (N + 1) => Metric.ball x.1 (rad x.1 x.2))
          (fun _ => Metric.isOpen_ball) hcover with ⟨s, hs⟩
      let B : K (N + 1) → Opens X := fun x =>
        E ⊓ ⟨Metric.ball x.1 (rad x.1 x.2), Metric.isOpen_ball⟩
      have hE_le : E ≤ s.sup B := by
        intro y hy
        have hyK : y ∈ K (N + 1) := interior_subset hy
        rcases Set.mem_iUnion₂.mp (hs hyK) with ⟨x, hx, hyx⟩
        exact Finset.le_sup (f := B) hx ⟨hy, hyx⟩
      have h_sup_lt := var_finset_sup_lt_top hu s B fun x _ =>
        lt_top_iff_ne_top.mpr (hrad_lt x.1 x.2)
      have hE_lt := lt_of_le_of_lt (var_mono hE_le) h_sup_lt
      rw [hE_top] at hE_lt
      exact (lt_irrefl (⊤ : ℝ≥0∞)) hE_lt
    rcases hx₀_exists with ⟨x₀, _, hx₀⟩
    obtain ⟨r₀, hr₀_pos, M, hM_nonneg, hM_bdd⟩ := local_bound_at hu x₀
    let V : ℝ → Opens X := fun r =>
      E ⊓ ⟨Metric.ball x₀ r \ {x₀}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
    have hV_lt : ∃ r₁ : ℝ, 0 < r₁ ∧ var u (V r₁) < ⊤ := by
      by_contra hno
      push Not at hno
      have hV_top : ∀ r > 0, var u (V r) = ⊤ := fun r hr => eq_top_iff.mpr (hno r hr)
      have hstep : ∀ r : ℝ, 0 < r → ∃ r' : ℝ, 0 < r' ∧ r' < r ∧
          ∃ (k : ℕ) (W : Fin k → Opens X),
            (∀ i, W i ≤ V r ⊓ ⟨(Metric.closedBall x₀ r')ᶜ,
              Metric.isClosed_closedBall.isOpen_compl⟩) ∧
            Pairwise (Disjoint on W) ∧
            (1 : ℝ≥0∞) ≤ ∑ i : Fin k, ENNReal.ofReal |u (W i)| := fun r hr => by
        let shell : ℕ → Opens X := fun m =>
          V r ⊓ ⟨(Metric.closedBall x₀ (r / (m + 2 : ℝ)))ᶜ,
            Metric.isClosed_closedBall.isOpen_compl⟩
        have hshell_mono : Monotone shell := fun a b hab => by
          refine inf_le_inf_left _ fun y hy => ?_
          intro hle
          apply hy
          exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hle).trans (by gcongr))
        have hshell_sup : ⨆ m, shell m = V r := by
          ext y
          rw [Opens.coe_iSup, Set.mem_iUnion]
          simp only [SetLike.mem_coe, shell, Opens.coe_inf, Set.mem_inter_iff]
          constructor
          · rintro ⟨_, hy, _⟩; exact hy
          · intro hy
            have hyne : y ≠ x₀ := hy.2.2
            have hdist : 0 < dist y x₀ := dist_pos.mpr hyne
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hdist hr)
            refine ⟨m, hy, ?_⟩
            have hlt1 : r / (m + 2 : ℝ) < dist y x₀ := by
              have h1 : 1 / ((m : ℝ) + 1) < dist y x₀ / r := hm
              have h2 : 1 / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
                one_div_lt_one_div_of_lt (by positivity) (by linarith)
              calc r / (m + 2 : ℝ) = r * (1 / ((m : ℝ) + 2)) := by ring
                _ < r * (dist y x₀ / r) := mul_lt_mul_of_pos_left (lt_trans h2 h1) hr
                _ = dist y x₀ := mul_div_cancel₀ _ hr.ne'
            intro hle
            rw [Metric.mem_closedBall] at hle
            linarith
        have h_sup : ⨆ m, var u (shell m) = ⊤ := by
          rw [← var_iSup_eq hu shell hshell_mono, hshell_sup]
          exact hV_top r hr
        have h1 : (1 : ℝ≥0∞) < ⨆ m, var u (shell m) := by rw [h_sup]; exact ENNReal.one_lt_top
        rcases lt_iSup_iff.mp h1 with ⟨m, hm⟩
        rcases exists_fin_disjoint_of_var_gt hm with ⟨k, W, hW, hdisj, hsum⟩
        refine ⟨r / (m + 2 : ℝ), by positivity, div_lt_self hr (by linarith), k, W, hW, hdisj,
          le_of_lt hsum⟩
      let seqSub : ℕ → {r : ℝ // 0 < r} := fun j => Nat.rec ⟨1, one_pos⟩
        (fun _ prev => ⟨(hstep prev.1 prev.2).choose, (hstep prev.1 prev.2).choose_spec.1⟩) j
      have hseq_lt : ∀ j, (seqSub (j + 1)).1 < (seqSub j).1 := fun j =>
        (hstep (seqSub j).1 (seqSub j).2).choose_spec.2.1
      have hseq_anti : ∀ {a b}, a ≤ b → (seqSub b).1 ≤ (seqSub a).1 := fun {a b} hab => by
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact le_trans (le_of_lt (hseq_lt _)) ih
      let P : ℕ → Σ k : ℕ, Fin k → Opens X := fun j =>
        let spec := (hstep (seqSub j).1 (seqSub j).2).choose_spec.2.2
        ⟨spec.choose, spec.choose_spec.choose⟩
      refine false_of_disjoint_blocks hu P ?_ ?_ ?_
      · intro j
        exact (hstep (seqSub j).1 (seqSub j).2).choose_spec.2.2.choose_spec.choose_spec.2.1
      · have h_lt : ∀ a b, a < b → ∀ i₁ i₂, Disjoint ((P a).2 i₁) ((P b).2 i₂) :=
          fun a b hlt i₁ i₂ => by
            have hsub1 := (hstep (seqSub a).1 (seqSub a).2).choose_spec.2.2.choose_spec.choose_spec.1 i₁
            have hsub2 := (hstep (seqSub b).1 (seqSub b).2).choose_spec.2.2.choose_spec.choose_spec.1 i₂
            rw [opens_disjoint_iff, Set.disjoint_left]
            intro y hy1 hy2
            have h_out : ¬ dist y x₀ ≤ (seqSub (a + 1)).1 := (hsub1 hy1).2
            have h_in : dist y x₀ < (seqSub b).1 := (hsub2 hy2).1.2.1
            exact h_out (le_trans (le_of_lt h_in) (hseq_anti (Nat.succ_le_of_lt hlt)))
        intro j₁ j₂ hj i₁ i₂
        rcases lt_or_gt_of_ne hj with h | h
        · exact h_lt j₁ j₂ h i₁ i₂
        · exact (h_lt j₂ j₁ h i₂ i₁).symm
      · intro j
        exact (hstep (seqSub j).1 (seqSub j).2).choose_spec.2.2.choose_spec.choose_spec.2.2
    rcases hV_lt with ⟨r₁, hr₁_pos, hr₁_lt⟩
    let r := min r₀ r₁
    have hr_pos : 0 < r := lt_min hr₀_pos hr₁_pos
    have h_bdd_r : var u (E ⊓ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) ≤
        ENNReal.ofReal M + var u (V r₁) := by
      conv_lhs => unfold var
      refine iSup₂_le fun k W => iSup₂_le fun hW hdisj => ?_
      by_cases hex : ∃ i₀ : Fin k, x₀ ∈ (W i₀ : Set X)
      · rcases hex with ⟨i₀, hi₀⟩
        have h_single : ENNReal.ofReal |u (W i₀)| ≤ ENNReal.ofReal M := by
          refine ENNReal.ofReal_le_ofReal (hM_bdd (W i₀) hi₀ ?_)
          intro y hy
          exact Metric.ball_subset_ball (min_le_left _ _) (hW i₀ hy).2
        have h_rest : ∑ i ∈ Finset.univ.erase i₀, ENNReal.ofReal |u (W i)| ≤ var u (V r₁) := by
          let ef : Fin (k - 1) → Fin k :=
            fun j => if (j : ℕ) < (i₀ : ℕ) then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
          have ef_val : ∀ j : Fin (k - 1),
              (ef j : ℕ) = if (j : ℕ) < (i₀ : ℕ) then j.1 else j.1 + 1 := fun j => by
            by_cases h : (j : ℕ) < (i₀ : ℕ) <;> simp [ef, h]
          have hef_inj : Function.Injective ef := fun a b hab => by
            have ha := ef_val a
            have hb := ef_val b
            rw [hab] at ha
            split_ifs at ha hb <;> exact Fin.ext (by omega)
          have h_sum_eq : ∑ i ∈ Finset.univ.erase i₀, ENNReal.ofReal |u (W i)| =
              ∑ j : Fin (k - 1), ENNReal.ofReal |u (W (ef j))| := by
            symm
            refine Finset.sum_nbij ef ?_ (fun a _ b _ h => hef_inj h) ?_ (fun _ _ => rfl)
            · intro j _
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              intro heq
              have hj := ef_val j
              rw [heq] at hj
              split_ifs at hj <;> omega
            · intro i hi
              rw [Finset.mem_coe, Finset.mem_erase] at hi
              by_cases hlt : (i : ℕ) < (i₀ : ℕ)
              · refine ⟨⟨i.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
                have hj := ef_val ⟨i.1, by omega⟩
                exact Fin.ext (by simp [hlt] at hj; exact hj)
              · have hgt : (i₀ : ℕ) < (i : ℕ) :=
                  lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (Fin.val_ne_of_ne hi.1))
                refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
                have hj := ef_val ⟨i.1 - 1, by omega⟩
                have hnot : ¬ (i.1 - 1 < i₀.1) := by omega
                simp [hnot] at hj
                exact Fin.ext (by omega)
          rw [h_sum_eq]
          refine le_iSup₂_of_le (k - 1) (fun j => W (ef j)) (le_iSup₂_of_le ?_ ?_ le_rfl)
          · intro j y hy
            have hyW := hW (ef j) hy
            refine ⟨hyW.1, Metric.ball_subset_ball (min_le_right _ _) hyW.2, ?_⟩
            intro heq
            subst heq
            have hne : ef j ≠ i₀ := by
              intro h
              have hj := ef_val j
              rw [h] at hj
              split_ifs at hj <;> omega
            exact (opens_disjoint_iff.mp (hdisj hne)).le_bot ⟨hy, hi₀⟩
          · intro a b hab
            exact hdisj (hef_inj.ne hab)
        calc ∑ i : Fin k, ENNReal.ofReal |u (W i)|
          _ = ENNReal.ofReal |u (W i₀)| + ∑ i ∈ Finset.univ.erase i₀, ENNReal.ofReal |u (W i)| :=
              (Finset.add_sum_erase Finset.univ (fun i => ENNReal.ofReal |u (W i)|)
                (Finset.mem_univ i₀)).symm
          _ ≤ ENNReal.ofReal M + var u (V r₁) := add_le_add h_single h_rest
      · push Not at hex
        have h_all : ∑ i : Fin k, ENNReal.ofReal |u (W i)| ≤ var u (V r₁) := by
          refine le_iSup₂_of_le k W (le_iSup₂_of_le ?_ hdisj le_rfl)
          intro i y hy
          have hyW := hW i hy
          refine ⟨hyW.1, Metric.ball_subset_ball (min_le_right _ _) hyW.2, ?_⟩
          intro heq
          subst heq
          exact hex i hy
        exact le_trans h_all le_add_self
    have h_lt_top : var u (E ⊓ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩) < ⊤ :=
      lt_of_le_of_lt h_bdd_r (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hr₁_lt⟩)
    rw [hx₀ r hr_pos] at h_lt_top
    exact (lt_irrefl (⊤ : ℝ≥0∞)) h_lt_top

noncomputable def uPos {X : Type*} [TopologicalSpace X] (u : Opens X → ℝ) (U : Opens X) : ℝ :=
  sSup { r : ℝ | ∃ V : Opens X, V ≤ U ∧ u V = r }

private lemma var_bound_u {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hfin : var u ⊤ < ⊤) (V : Opens X) :
    |u V| ≤ (var u ⊤).toReal := by
  have h1 : ENNReal.ofReal |u V| ≤ var u ⊤ := by
    unfold var
    refine le_iSup₂_of_le 1 (fun _ : Fin 1 => V) ?_
    refine le_iSup₂_of_le (fun _ => le_top) (Subsingleton.pairwise) ?_
    simp
  calc |u V| = (ENNReal.ofReal |u V|).toReal := (ENNReal.toReal_ofReal (abs_nonneg _)).symm
    _ ≤ (var u ⊤).toReal := ENNReal.toReal_mono hfin.ne h1

private lemma uPos_bddAbove {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hfin : var u ⊤ < ⊤) (U : Opens X) :
    BddAbove { r : ℝ | ∃ V : Opens X, V ≤ U ∧ u V = r } :=
  ⟨(var u ⊤).toReal, fun _ ⟨V, _, hr⟩ => hr ▸ (le_abs_self _).trans (var_bound_u hfin V)⟩

private lemma uPos_nonneg {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) (hfin : var u ⊤ < ⊤) (U : Opens X) :
    0 ≤ uPos u U := by
  refine le_csSup (uPos_bddAbove hfin U) ⟨⊥, bot_le, hu.map_bot⟩

private lemma le_uPos {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hfin : var u ⊤ < ⊤) {U V : Opens X} (hVU : V ≤ U) :
    u V ≤ uPos u U :=
  le_csSup (uPos_bddAbove hfin U) ⟨V, hVU, rfl⟩

private lemma uPos_bot {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) : uPos u ⊥ = 0 := by
  have hset : { r : ℝ | ∃ V : Opens X, V ≤ (⊥ : Opens X) ∧ u V = r } = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, le_bot_iff]
    constructor
    · rintro ⟨V, rfl, rfl⟩; exact hu.map_bot
    · rintro rfl; exact ⟨⊥, rfl, hu.map_bot⟩
  rw [uPos, hset, csSup_singleton]

private lemma uPos_mono {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) (hfin : var u ⊤ < ⊤) : Monotone (uPos u) := fun U V hUV => by
  refine csSup_le ⟨0, ⊥, bot_le, hu.map_bot⟩ ?_
  rintro r ⟨W, hWU, rfl⟩
  exact le_uPos hfin (hWU.trans hUV)

private lemma uPos_continuous_iSup {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) (hfin : var u ⊤ < ⊤) (U : ℕ → Opens X) (hU : Monotone U) :
    Tendsto (fun n => uPos u (U n)) atTop (nhds (uPos u (⨆ n, U n))) := by
  have hm : Monotone (fun n => uPos u (U n)) := fun _ _ hmn => uPos_mono hu hfin (hU hmn)
  have hbdd : BddAbove (Set.range (fun n => uPos u (U n))) :=
    ⟨uPos u (⨆ n, U n), fun _ ⟨n, hn⟩ => hn ▸ uPos_mono hu hfin (le_iSup U n)⟩
  refine tendsto_atTop_isLUB hm ?_
  refine ⟨fun _ ⟨n, hn⟩ => hn ▸ uPos_mono hu hfin (le_iSup U n), fun b hb => ?_⟩
  refine csSup_le ⟨0, ⊥, bot_le, hu.map_bot⟩ ?_
  rintro r ⟨V, hV, rfl⟩
  have hV_eq : V = ⨆ n, V ⊓ U n := by
    ext x
    simp only [Opens.coe_iSup, Opens.coe_inf, Set.mem_iUnion, Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · intro hx
      have hx' : x ∈ ⋃ n, (U n : Set X) := by simpa [Opens.coe_iSup] using hV hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx'
      exact ⟨n, hx, hn⟩
    · rintro ⟨_, hx, _⟩; exact hx
  have htend := hu.continuous_iSup (fun n => V ⊓ U n) fun _ _ hmn => inf_le_inf_left _ (hU hmn)
  rw [← hV_eq] at htend
  refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
  exact le_trans (le_uPos hfin inf_le_right) (hb ⟨n, rfl⟩)

private lemma split_open_two {X : Type*} [MetricSpace X]
    {u : Opens X → ℝ} (hu : IsRealContVal u) (hfin : var u ⊤ < ⊤)
    (U V C' D' : Opens X) (hC' : C' ≤ U ⊔ V) (hD' : D' ≤ U ⊓ V) (hDC : D' ≤ C') :
    ∃ A B : Opens X, A ≤ U ∧ B ≤ V ∧ u A + u B = u C' + u D' := by
  by_cases hCU : C' ≤ U
  · exact ⟨C', D', hCU, hD'.trans inf_le_right, rfl⟩
  by_cases hCV : C' ≤ V
  · exact ⟨D', C', hD'.trans inf_le_left, hCV, add_comm _ _⟩
  have hUc_ne : ((U : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    apply hCU
    intro x _
    have hx : x ∉ (U : Set X)ᶜ := by rw [he]; exact id
    simpa using hx
  have hVc_ne : ((V : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    apply hCV
    intro x _
    have hx : x ∉ (V : Set X)ᶜ := by rw [he]; exact id
    simpa using hx
  let dU : X → ℝ := fun x => Metric.infDist x (U : Set X)ᶜ
  let dV : X → ℝ := fun x => Metric.infDist x (V : Set X)ᶜ
  let f : X → ℝ := fun x => dU x / (dU x + dV x)
  have hdU_cont : Continuous dU := Metric.continuous_infDist_pt _
  have hdV_cont : Continuous dV := Metric.continuous_infDist_pt _
  have hd_pos : ∀ x ∈ (C' : Set X), 0 < dU x + dV x := fun x hx => by
    have hUV : x ∈ (U : Set X) ∨ x ∈ (V : Set X) := hC' hx
    rcases hUV with hxU | hxV
    · have hpos : 0 < dU x :=
        (U.isOpen.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (by simpa using hxU)
      exact add_pos_of_pos_of_nonneg hpos Metric.infDist_nonneg
    · have hpos : 0 < dV x :=
        (V.isOpen.isClosed_compl.notMem_iff_infDist_pos hVc_ne).mp (by simpa using hxV)
      exact add_pos_of_nonneg_of_pos Metric.infDist_nonneg hpos
  have hf_cont : ContinuousOn f (C' : Set X) :=
    hdU_cont.continuousOn.div (hdU_cont.continuousOn.add hdV_cont.continuousOn)
      fun x hx => (hd_pos x hx).ne'
  have hsub_open : ∀ {E : Opens X} (hE : E ≤ C') {S : Set ℝ} (hS : IsOpen S),
      IsOpen {x ∈ (E : Set X) | f x ∈ S} := fun {E} hE {S} hS => by
    have hfE : ContinuousOn f (E : Set X) := hf_cont.mono hE
    rw [continuousOn_iff_continuous_domRestrict] at hfE
    have ho : IsOpen ((E : Set X).domRestrict f ⁻¹' S) := hS.preimage hfE
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp ho
    have h_eq : {x ∈ (E : Set X) | f x ∈ S} = (E : Set X) ∩ W := by
      ext x
      constructor
      · intro ⟨hxE, hfx⟩
        have hx' : (⟨x, hxE⟩ : (E : Set X)) ∈ (E : Set X).domRestrict f ⁻¹' S := hfx
        rw [← hW_eq] at hx'
        exact ⟨hxE, hx'⟩
      · rintro ⟨hxE, hxW⟩
        have hx' : (⟨x, hxE⟩ : (E : Set X)) ∈ Subtype.val ⁻¹' W := hxW
        rw [hW_eq] at hx'
        exact ⟨hxE, hx'⟩
    rw [h_eq]
    exact E.isOpen.inter hW_open
  let S_t : ∀ {E : Opens X}, E ≤ C' → ℝ → Opens X := fun {E} hE t =>
    ⟨{x ∈ (E : Set X) | f x ≠ t}, hsub_open hE isOpen_ne⟩
  have h_countable : ∀ {E : Opens X} (hE : E ≤ C'),
      {t ∈ Set.Ioo (0 : ℝ) 1 | u (S_t hE t) ≠ u E}.Countable := fun {E} hE => by
    have h_union : {t ∈ Set.Ioo (0 : ℝ) 1 | u (S_t hE t) ≠ u E} ⊆
        ⋃ N : ℕ, {t ∈ Set.Ioo (0 : ℝ) 1 | (1 : ℝ) / (N + 1) < |u E - u (S_t hE t)|} := by
      intro t ⟨ht, hne⟩
      have hpos : 0 < |u E - u (S_t hE t)| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      exact Set.mem_iUnion.mpr ⟨N, ht, hN⟩
    refine (Set.countable_iUnion fun N => ?_).mono h_union
    refine Set.Finite.countable ?_
    by_contra hinf
    let k : ℕ := Nat.floor (2 * ((N : ℝ) + 1) * (var u ⊤).toReal) + 1
    have hk_gt : (2 * ((N : ℝ) + 1) * (var u ⊤).toReal) < k := by
      push_cast [k]
      exact Nat.lt_floor_add_one _
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf k
    let ts : Fin k → ℝ := s.orderEmbOfFin hs_card
    have hts_strict : StrictMono ts := (s.orderEmbOfFin hs_card).strictMono
    have hts_mem : ∀ i, ts i ∈ Set.Ioo (0 : ℝ) 1 ∧
        (1 : ℝ) / (N + 1) < |u E - u (S_t hE (ts i))| := fun i =>
      hs_sub (s.orderEmbOfFin_mem hs_card i)
    have h_pos_k : 0 < k := by positivity
    have h_off : 2 ≤ k → (Finset.univ : Finset (Fin k)).offDiag.Nonempty := fun hk2 =>
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          fun h => absurd (congrArg Fin.val h) (by norm_num)⟩⟩
    let δ : ℝ :=
      if hk2 : 2 ≤ k then
        ((Finset.univ : Finset (Fin k)).offDiag.inf' (h_off hk2)
          (fun p => |ts p.1 - ts p.2|)) / 3
      else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hk2
      · refine div_pos ?_ (by positivity)
        rw [Finset.lt_inf'_iff]
        intro p hp
        rw [Finset.mem_offDiag] at hp
        exact abs_pos.mpr (sub_ne_zero.mpr (hts_strict.injective.ne hp.2.2))
      · exact one_pos
    have hδ_sep : ∀ i j : Fin k, i ≠ j → 2 * δ < |ts i - ts j| := fun i j hij => by
      dsimp only [δ]
      rw [dif_pos (by
        by_contra hlt
        have : k ≤ 1 := by omega
        have := Fin.eq_of_val_eq (by omega : i.1 = j.1)
        exact hij this)]
      have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k)).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩
      have hle := Finset.inf'_le (fun p : Fin k × Fin k => |ts p.1 - ts p.2|) hmem
      have hpos : 0 < |ts i - ts j| := abs_pos.mpr (sub_ne_zero.mpr (hts_strict.injective.ne hij))
      linarith
    let G : Fin k → Opens X := fun i =>
      ⟨{x ∈ (E : Set X) | f x ∈ Metric.ball (ts i) δ}, hsub_open hE Metric.isOpen_ball⟩
    have hG_disj : Pairwise (Disjoint on G) := fun i j hij => by
      change Disjoint (G i) (G j)
      rw [opens_disjoint_iff, Set.disjoint_left]
      intro x hxi hxj
      have hi1 : dist (f x) (ts i) < δ := hxi.2
      have hj1 : dist (f x) (ts j) < δ := hxj.2
      have htri := dist_triangle_right (ts i) (ts j) (f x)
      simp only [Real.dist_eq] at htri hi1 hj1
      rw [abs_sub_comm (ts i) (f x), abs_sub_comm (ts j) (f x)] at htri
      linarith [hδ_sep i j hij]
    let H : Fin k → ℕ → Opens X := fun i m =>
      ⟨{x ∈ (E : Set X) | f x ∈ (Metric.closedBall (ts i) (1 / (m + 1 : ℝ)))ᶜ},
        hsub_open hE Metric.isClosed_closedBall.isOpen_compl⟩
    have hH_mono : ∀ i, Monotone (H i) := fun i a b hab x hx => ⟨hx.1, fun hle => by
      apply hx.2
      exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hle).trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)))⟩
    have hH_sup : ∀ i, ⨆ m, H i m = S_t hE (ts i) := fun i => by
      ext x
      simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe, H, S_t,
        Set.mem_compl_iff, Metric.mem_closedBall, not_le]
      constructor
      · rintro ⟨m, hxE, hdist⟩
        refine ⟨hxE, fun heq => ?_⟩
        rw [heq, dist_self] at hdist
        linarith [show (0 : ℝ) < 1 / (m + 1 : ℝ) by positivity]
      · rintro ⟨hxE, hne⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
        exact ⟨m, hxE, hm⟩
    have hm_exists : ∀ i : Fin k, ∃ m : ℕ, 1 / (m + 1 : ℝ) < δ ∧
        (1 : ℝ) / (N + 1) < |u (G i) - u (H i m ⊓ G i)| := fun i => by
      have htend := hu.continuous_iSup (H i) (hH_mono i)
      rw [hH_sup i] at htend
      have h_lim : Tendsto (fun m => |u E - u (H i m)|) atTop
          (nhds |u E - u (S_t hE (ts i))|) :=
        (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp htend
      obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hδ_pos
      have hev : ∀ᶠ m in atTop, (1 : ℝ) / (N + 1) < |u E - u (H i m)| :=
        h_lim (Ioi_mem_nhds (hts_mem i).2)
      rw [eventually_atTop] at hev
      rcases hev with ⟨m₁, hm₁⟩
      let m := max m₀ m₁
      have hm_lt : 1 / (m + 1 : ℝ) < δ :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_left m₀ m₁))) hm₀
      have hm_eq : H i m ⊔ G i = E := by
        ext x
        simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, H, G,
          Set.mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball]
        constructor
        · rintro (⟨hxE, _⟩ | ⟨hxE, _⟩) <;> exact hxE
        · intro hxE
          by_cases hlt : dist (f x) (ts i) < δ
          · exact Or.inr ⟨hxE, hlt⟩
          · refine Or.inl ⟨hxE, fun hle => hlt (lt_of_le_of_lt hle hm_lt)⟩
      have hmod := hu.modular (H i m) (G i)
      rw [hm_eq] at hmod
      have hdiff : u E - u (H i m) = u (G i) - u (H i m ⊓ G i) := by linarith
      refine ⟨m, hm_lt, ?_⟩
      rw [← hdiff]
      exact hm₁ m (le_max_right m₀ m₁)
    choose ms _ hms_gt using hm_exists
    have hHG_disj : Pairwise (Disjoint on fun i => H i (ms i) ⊓ G i) := fun i j hij =>
      (hG_disj hij).mono inf_le_right inf_le_right
    have hsum1 : ∑ i : Fin k, |u (G i)| ≤ (var u ⊤).toReal := by
      have h_le : ∑ i : Fin k, ENNReal.ofReal |u (G i)| ≤ var u ⊤ :=
        le_iSup₂_of_le k G (le_iSup₂_of_le (fun _ => le_top) hG_disj le_rfl)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at h_le
      calc ∑ i : Fin k, |u (G i)|
        _ = (ENNReal.ofReal (∑ i : Fin k, |u (G i)|)).toReal :=
            (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm
        _ ≤ (var u ⊤).toReal := ENNReal.toReal_mono hfin.ne h_le
    have hsum2 : ∑ i : Fin k, |u (H i (ms i) ⊓ G i)| ≤ (var u ⊤).toReal := by
      have h_le : ∑ i : Fin k, ENNReal.ofReal |u (H i (ms i) ⊓ G i)| ≤ var u ⊤ :=
        le_iSup₂_of_le k (fun i => H i (ms i) ⊓ G i)
          (le_iSup₂_of_le (fun _ => le_top) hHG_disj le_rfl)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)] at h_le
      calc ∑ i : Fin k, |u (H i (ms i) ⊓ G i)|
        _ = (ENNReal.ofReal (∑ i : Fin k, |u (H i (ms i) ⊓ G i)|)).toReal :=
            (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm
        _ ≤ (var u ⊤).toReal := ENNReal.toReal_mono hfin.ne h_le
    have h_tri : ∑ i : Fin k, (1 / ((N : ℝ) + 1)) <
        ∑ i : Fin k, (|u (G i)| + |u (H i (ms i) ⊓ G i)|) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, h_pos_k⟩, Finset.mem_univ _⟩ fun i _ => ?_
      calc (1 : ℝ) / (N + 1) < |u (G i) - u (H i (ms i) ⊓ G i)| := hms_gt i
        _ ≤ |u (G i)| + |u (H i (ms i) ⊓ G i)| := abs_sub _ _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib] at h_tri
    have h1 : (k : ℝ) * (1 / ((N : ℝ) + 1)) < 2 * (var u ⊤).toReal := by linarith
    have h2 : (k : ℝ) < 2 * ((N : ℝ) + 1) * (var u ⊤).toReal := by
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc (k : ℝ) = ((k : ℝ) * (1 / ((N : ℝ) + 1))) * ((N : ℝ) + 1) := by field_simp
        _ < (2 * (var u ⊤).toReal) * ((N : ℝ) + 1) := mul_lt_mul_of_pos_right h1 hNpos
        _ = 2 * ((N : ℝ) + 1) * (var u ⊤).toReal := by ring
    linarith
  have ht_exists : ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      u (S_t (le_refl C') t) = u C' ∧ u (S_t hDC t) = u D' := by
    have hbad : ({t ∈ Set.Ioo (0 : ℝ) 1 | u (S_t (le_refl C') t) ≠ u C'} ∪
        {t ∈ Set.Ioo (0 : ℝ) 1 | u (S_t hDC t) ≠ u D'}).Countable :=
      (h_countable (le_refl C')).union (h_countable hDC)
    have h_ne : (Set.Ioo (0 : ℝ) 1 \ ({t ∈ Set.Ioo (0 : ℝ) 1 | u (S_t (le_refl C') t) ≠ u C'} ∪
        {t ∈ Set.Ioo (0 : ℝ) 1 | u (S_t hDC t) ≠ u D'})).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro he
      have hsub := Set.sdiff_eq_empty.mp he
      have h_cnt : (Set.Ioo (0 : ℝ) 1).Countable := hbad.mono hsub
      rw [Cardinal.Real.Ioo_countable_iff] at h_cnt
      linarith
    rcases h_ne with ⟨t, ht1, ht2⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at ht2
    exact ⟨t, ht1, ht2.1 ht1, ht2.2 ht1⟩
  rcases ht_exists with ⟨t, ht, hSC, hSD⟩
  let A_t : Opens X := ⟨{x ∈ (C' : Set X) | t < f x}, hsub_open (le_refl C') isOpen_Ioi⟩
  let B_t : Opens X := ⟨{x ∈ (C' : Set X) | f x < t}, hsub_open (le_refl C') isOpen_Iio⟩
  have hAt_le : A_t ≤ U := fun x ⟨hxC, htx⟩ => by
    by_contra hxU
    have hd0 : dU x = 0 := Metric.infDist_zero_of_mem (by simpa using hxU)
    have hf0 : f x = 0 := by simp [f, hd0]
    linarith [ht.1]
  have hBt_le : B_t ≤ V := fun x ⟨hxC, hxt⟩ => by
    by_contra hxV
    have hd0 : dV x = 0 := Metric.infDist_zero_of_mem (by simpa using hxV)
    have hpos : 0 < dU x :=
      (U.isOpen.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp
        (by simpa using (hC' hxC).resolve_right hxV)
    have hf1 : f x = 1 := by simp [f, hd0, hpos.ne']
    linarith [ht.2]
  have hAB_disj : Disjoint A_t B_t := by
    rw [opens_disjoint_iff, Set.disjoint_left]
    intro x ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  have hAB_sup : A_t ⊔ B_t = S_t (le_refl C') t := by
    ext x
    simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, A_t, B_t, S_t]
    constructor
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
      · exact ⟨hx, h.ne'⟩
      · exact ⟨hx, h.ne⟩
    · rintro ⟨hx, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl ⟨hx, hgt⟩
  have hD_sub : S_t hDC t = (D' ⊓ A_t) ⊔ (D' ⊓ B_t) := by
    ext x
    simp only [Opens.coe_sup, Opens.coe_inf, Set.mem_union, Set.mem_inter_iff, SetLike.mem_coe,
      S_t, A_t, B_t]
    constructor
    · rintro ⟨hxD, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hxD, hDC hxD, hlt⟩
      · exact Or.inl ⟨hxD, hDC hxD, hgt⟩
    · rintro (⟨hxD, _, hgt⟩ | ⟨hxD, _, hlt⟩)
      · exact ⟨hxD, hgt.ne'⟩
      · exact ⟨hxD, hlt.ne⟩
  let A := A_t ⊔ (D' ⊓ B_t)
  let B := B_t ⊔ (D' ⊓ A_t)
  refine ⟨A, B, sup_le hAt_le (inf_le_left.trans (hD'.trans inf_le_left)),
    sup_le hBt_le (inf_le_left.trans (hD'.trans inf_le_right)), ?_⟩
  have h_sup : A ⊔ B = S_t (le_refl C') t := by
    rw [← hAB_sup]
    ext x
    simp only [Opens.coe_sup, Opens.coe_inf, Set.mem_union, Set.mem_inter_iff, SetLike.mem_coe,
      A, B]
    tauto
  have h_inf : A ⊓ B = S_t hDC t := by
    rw [hD_sub]
    ext x
    simp only [Opens.coe_sup, Opens.coe_inf, Set.mem_union, Set.mem_inter_iff, SetLike.mem_coe,
      A, B]
    constructor
    · rintro ⟨hxA | ⟨hxD, hxB⟩, hxB' | ⟨hxD', hxA'⟩⟩
      · exact False.elim ((opens_disjoint_iff.mp hAB_disj).le_bot ⟨hxA, hxB'⟩)
      · exact Or.inl ⟨hxD', hxA⟩
      · exact Or.inr ⟨hxD, hxB⟩
      · exact Or.inr ⟨hxD, hxB⟩
    · rintro (⟨hxD, hxA⟩ | ⟨hxD, hxB⟩)
      · exact ⟨Or.inl hxA, Or.inr ⟨hxD, hxA⟩⟩
      · exact ⟨Or.inr ⟨hxD, hxB⟩, Or.inl hxB⟩
  have hmod := hu.modular A B
  rw [h_sup, h_inf, hSC, hSD] at hmod
  exact hmod.symm

private lemma uPos_le {X : Type*} [TopologicalSpace X] {u : Opens X → ℝ}
    (hu : IsRealContVal u) {U : Opens X} {b : ℝ} (hb : ∀ V ≤ U, u V ≤ b) :
    uPos u U ≤ b :=
  csSup_le ⟨0, ⊥, bot_le, hu.map_bot⟩ fun _ ⟨V, hV, hr⟩ => hr ▸ hb V hV

private lemma uPos_modular {X : Type*} [MetricSpace X]
    {u : Opens X → ℝ} (hu : IsRealContVal u) (hfin : var u ⊤ < ⊤)
    (U V : Opens X) :
    uPos u (U ⊔ V) + uPos u (U ⊓ V) = uPos u U + uPos u V := by
  refine le_antisymm ?_ ?_
  · refine add_le_of_le_sub_right ?_
    refine uPos_le hu fun C hC => ?_
    refine le_sub_iff_add_le.mpr ?_
    rw [add_comm]
    refine add_le_of_le_sub_right ?_
    refine uPos_le hu fun D hD => ?_
    refine le_sub_iff_add_le.mpr ?_
    rw [add_comm]
    have hmod := hu.modular C D
    obtain ⟨A, B, hAU, hBV, hAB⟩ := split_open_two hu hfin U V (C ⊔ D) (C ⊓ D)
      (sup_le hC (hD.trans inf_le_left |>.trans le_sup_left))
      (inf_le_right.trans hD) (inf_le_left.trans le_sup_left)
    calc u C + u D = u (C ⊔ D) + u (C ⊓ D) := hmod.symm
      _ = u A + u B := hAB.symm
      _ ≤ uPos u U + uPos u V := add_le_add (le_uPos hfin hAU) (le_uPos hfin hBV)
  · refine add_le_of_le_sub_right ?_
    refine uPos_le hu fun A hAU => ?_
    refine le_sub_iff_add_le.mpr ?_
    rw [add_comm]
    refine add_le_of_le_sub_right ?_
    refine uPos_le hu fun B hBV => ?_
    refine le_sub_iff_add_le.mpr ?_
    rw [add_comm]
    calc u A + u B = u (A ⊔ B) + u (A ⊓ B) := (hu.modular A B).symm
      _ ≤ uPos u (U ⊔ V) + uPos u (U ⊓ V) :=
          add_le_add (le_uPos hfin (sup_le_sup hAU hBV)) (le_uPos hfin (inf_le_inf hAU hBV))

private lemma u_sub_le_uPos {X : Type*} [MetricSpace X]
    {u : Opens X → ℝ} (hu : IsRealContVal u) (hfin : var u ⊤ < ⊤)
    {U V : Opens X} (hVU : V ≤ U) :
    u U - u V ≤ uPos u U := by
  by_cases hVc : ((V : Set X)ᶜ).Nonempty
  · let dV : X → ℝ := fun x => Metric.infDist x (V : Set X)ᶜ
    have hdV_cont : Continuous dV := Metric.continuous_infDist_pt _
    let D : ℕ → Opens X := fun n =>
      ⟨{x ∈ (V : Set X) | (1 : ℝ) / (n + 1) < dV x},
        V.isOpen.inter (isOpen_lt continuous_const hdV_cont)⟩
    let W : ℕ → Opens X := fun n =>
      ⟨{x ∈ (U : Set X) | dV x < (2 : ℝ) / (n + 1)},
        U.isOpen.inter (isOpen_lt hdV_cont continuous_const)⟩
    have hD_mono : Monotone D := fun a b hab x hx => ⟨hx.1, lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)) hx.2⟩
    have hD_sup : ⨆ n, D n = V := by
      ext x
      simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe, D]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx
        have hpos : 0 < dV x :=
          (V.isOpen.isClosed_compl.notMem_iff_infDist_pos hVc).mp (by simpa using hx)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact ⟨n, hx, hn⟩
    have hDW_sup : ∀ n, D n ⊔ W n = U := fun n => by
      ext x
      simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, D, W]
      constructor
      · rintro (⟨hxV, _⟩ | ⟨hxU, _⟩)
        · exact hVU hxV
        · exact hxU
      · intro hxU
        by_cases hlt : dV x < (2 : ℝ) / (n + 1)
        · exact Or.inr ⟨hxU, hlt⟩
        · have hge : (2 : ℝ) / (n + 1) ≤ dV x := not_lt.mp hlt
          have h1 : (1 : ℝ) / (n + 1) < dV x := by
            have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            calc (1 : ℝ) / (n + 1) < 2 / (n + 1) := div_lt_div_of_pos_right (by norm_num) hpos
              _ ≤ dV x := hge
          have hxV : x ∈ (V : Set X) := by
            by_contra hxVc
            have h0 : dV x = 0 := Metric.infDist_zero_of_mem hxVc
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
          exact Or.inl ⟨hxV, h1⟩
    have htend_D : Tendsto (fun n => u (D n)) atTop (nhds (u V)) := by
      have ht := hu.continuous_iSup D hD_mono
      rwa [hD_sup] at ht
    have htend_DW : Tendsto (fun n => u (D n ⊓ W n)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      by_contra hno
      push Not at hno
      let step : ℕ → {n : ℕ // ε ≤ dist (u (D n ⊓ W n)) 0} := fun k => Nat.rec
        (let n₀ := Classical.choose (hno 0)
         ⟨n₀, (Classical.choose_spec (hno 0)).2⟩)
        (fun _ prev =>
         let target := 2 * (prev.1 + 1)
         let n' := Classical.choose (hno target)
         ⟨n', (Classical.choose_spec (hno target)).2⟩) k
      have hstep_gt : ∀ k, 2 * ((step k).1 + 1) ≤ (step (k + 1)).1 := fun k =>
        (Classical.choose_spec (hno (2 * ((step k).1 + 1)))).1
      have hstep_disj : Pairwise (Function.onFun Disjoint fun k => D (step k).1 ⊓ W (step k).1) := by
        have h_anti : ∀ {a b}, a ≤ b →
            ((2 : ℝ) / ((step b).1 + 1) ≤ (1 : ℝ) / ((step a).1 + 1) ∨ a = b) := fun {a b} hab => by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact Or.inr rfl
          · refine Or.inl ?_
            have hle : 2 * ((step a).1 + 1) ≤ (step b).1 := by
              have hsucc : a + 1 ≤ b := hlt
              have h1 : 2 * ((step a).1 + 1) ≤ (step (a + 1)).1 := hstep_gt a
              have hmono : Monotone (fun j => (step j).1) := monotone_nat_of_le_succ fun j => by
                have := hstep_gt j; omega
              exact le_trans h1 (hmono hsucc)
            have ha_pos : (0 : ℝ) < (step a).1 + 1 := by positivity
            have hb_pos : (0 : ℝ) < (step b).1 + 1 := by positivity
            rw [div_le_div_iff₀ hb_pos ha_pos]
            have hleR : 2 * ((step a).1 + 1 : ℝ) ≤ (step b).1 := by exact_mod_cast hle
            linarith
        have h_half : ∀ a b, a < b →
            Disjoint (D (step a).1 ⊓ W (step a).1) (D (step b).1 ⊓ W (step b).1) := fun a b hab => by
          refine disjoint_iff.mpr (Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_))
          rcases hx with ⟨hxa, hxb⟩
          have h1 : (1 : ℝ) / ((step a).1 + 1) < dV x := hxa.1.2
          have h2 : dV x < (2 : ℝ) / ((step b).1 + 1) := hxb.2.2
          rcases h_anti hab.le with hle | heq
          · linarith
          · exact hab.ne heq
        intro i j hij
        rcases lt_or_gt_of_ne hij with h | h
        · exact h_half i j h
        · exact (h_half j i h).symm
      have ht0 := tendsto_zero_disjoint hu
        (fun k => D (step k).1 ⊓ W (step k).1) hstep_disj
      rw [Metric.tendsto_atTop] at ht0
      rcases ht0 ε hε with ⟨K, hK⟩
      linarith [hK K le_rfl, (step K).2]
    have hmod_eq : ∀ n, u (W n) = u U - u (D n) + u (D n ⊓ W n) := fun n => by
      have hm := hu.modular (D n) (W n)
      rw [hDW_sup n] at hm
      linarith
    have htend_W : Tendsto (fun n => u (W n)) atTop (nhds (u U - u V + 0)) := by
      have h := ((tendsto_const_nhds (x := u U)).sub htend_D).add htend_DW
      simpa [hmod_eq] using h
    rw [add_zero] at htend_W
    refine le_of_tendsto htend_W (Eventually.of_forall fun n => ?_)
    exact le_uPos hfin fun _ hx => hx.1
  · rw [Set.not_nonempty_iff_eq_empty] at hVc
    have hUV : U = V := le_antisymm (fun x _ => by
      by_contra hx
      have : x ∈ (V : Set X)ᶜ := hx
      rw [hVc] at this
      exact this) hVU
    rw [hUV, sub_self]
    exact uPos_nonneg hu hfin V

private lemma uPos_sub_uNeg {X : Type*} [MetricSpace X]
    {u : Opens X → ℝ} (hu : IsRealContVal u) (hfin : var u ⊤ < ⊤)
    (hfin_neg : var (fun U => -u U) ⊤ < ⊤) (U : Opens X) :
    uPos u U - uPos (fun V => -u V) U = u U := by
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add]
    refine uPos_le hu fun V hVU => ?_
    have h := u_sub_le_uPos (isRealContVal_neg hu) hfin_neg hVU
    linarith
  · rw [le_sub_iff_add_le]
    refine add_le_of_le_sub_left ?_
    refine uPos_le (isRealContVal_neg hu) fun V hVU => ?_
    have h := u_sub_le_uPos hu hfin hVU
    linarith

private lemma val_finset_sup_le {X : Type*} [TopologicalSpace X] {w : Opens X → ℝ}
    (hw : IsRealContVal w) (hnonneg : ∀ U, 0 ≤ w U) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (U : ι → Opens X) :
    w (s.sup U) ≤ ∑ i ∈ s, w (U i) := by
  induction s using Finset.induction_on with
  | empty => simp [hw.map_bot]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hm := hw.modular (U a) (s.sup U)
    have hn := hnonneg (U a ⊓ s.sup U)
    linarith

private noncomputable def valToOuterMeasure {X : Type*} [TopologicalSpace X]
    {w : Opens X → ℝ} (hw : IsRealContVal w) (hnonneg : ∀ U, 0 ≤ w U)
    (_hmono : Monotone w) : OuterMeasure X where
  measureOf s := ⨅ (U : Opens X) (_ : s ⊆ (U : Set X)), ENNReal.ofReal (w U)
  empty := le_antisymm
    (le_trans (iInf₂_le (⊥ : Opens X) (Set.empty_subset _)) (by simp [hw.map_bot])) bot_le
  mono {s t} hst := le_iInf₂ fun U hU => iInf₂_le U (hst.trans hU)
  iUnion_nat s _ := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h_each : ∀ i : ℕ, ∃ U : Opens X, s i ⊆ (U : Set X) ∧
        ENNReal.ofReal (w U) <
          (⨅ (V : Opens X) (_ : s i ⊆ (V : Set X)), ENNReal.ofReal (w V)) +
          (ε : ℝ≥0∞) / 2 ^ (i + 1) := fun i => by
      have h_lt_top : (⨅ (V : Opens X) (_ : s i ⊆ (V : Set X)), ENNReal.ofReal (w V)) < ⊤ :=
        lt_of_le_of_lt (iInf₂_le (⊤ : Opens X) (Set.subset_univ _)) ENNReal.ofReal_lt_top
      have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 ^ (i + 1) :=
        ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (ENNReal.pow_ne_top (by norm_num))
      have hlt := ENNReal.lt_add_right h_lt_top.ne hpos.ne'
      rcases iInf_lt_iff.mp hlt with ⟨U, hlt'⟩
      rcases iInf_lt_iff.mp hlt' with ⟨hU, hlt''⟩
      exact ⟨U, hU, hlt''⟩
    choose U hU_sub hU_lt using h_each
    let V : ℕ → Opens X := fun N => (Finset.range N).sup U
    have hV_mono : Monotone V := fun a b hab => Finset.sup_mono (Finset.range_mono hab)
    have hV_sup : ⨆ N, V N = ⨆ i, U i := by
      refine le_antisymm (iSup_le fun N => Finset.sup_le fun i _ => le_iSup U i)
        (iSup_le fun i => le_trans
          (Finset.le_sup (f := U) (Finset.mem_range.mpr (Nat.lt_succ_self i)))
          (le_iSup V (i + 1)))
    have hsub_iSup : (⋃ i, s i) ⊆ ((⨆ i, U i : Opens X) : Set X) := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      rw [Opens.coe_iSup]
      exact Set.mem_iUnion.mpr ⟨i, hU_sub i hi⟩
    have htend : Tendsto (fun N => ENNReal.ofReal (w (V N))) atTop
        (nhds (ENNReal.ofReal (w (⨆ i, U i)))) := by
      have h := hw.continuous_iSup V hV_mono
      rw [hV_sup] at h
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    have h_sum_eps : (∑' i : ℕ, (ε : ℝ≥0∞) / 2 ^ (i + 1)) = (ε : ℝ≥0∞) := by
      have hgeo : (∑' i : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (i + 1)) = 1 := by
        simp_rw [pow_succ']
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
          rw [← ENNReal.inv_two_add_inv_two]
          exact ENNReal.add_sub_cancel_right (by norm_num)
        rw [hhalf, inv_inv]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      have h_eq : ∀ i : ℕ, (ε : ℝ≥0∞) / 2 ^ (i + 1) = (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) :=
        fun i => by rw [div_eq_mul_inv, ENNReal.inv_pow]
      simp_rw [h_eq]
      rw [ENNReal.tsum_mul_left, hgeo, mul_one]
    refine le_trans (iInf₂_le (⨆ i, U i) hsub_iSup) ?_
    refine le_of_tendsto htend (Eventually.of_forall fun N => ?_)
    calc ENNReal.ofReal (w (V N))
      _ ≤ ENNReal.ofReal (∑ i ∈ Finset.range N, w (U i)) :=
          ENNReal.ofReal_le_ofReal (val_finset_sup_le hw hnonneg (Finset.range N) U)
      _ = ∑ i ∈ Finset.range N, ENNReal.ofReal (w (U i)) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ => hnonneg (U i)
      _ ≤ ∑' i : ℕ, ENNReal.ofReal (w (U i)) := ENNReal.sum_le_tsum (Finset.range N)
      _ ≤ ∑' i : ℕ, ((⨅ (W : Opens X) (_ : s i ⊆ (W : Set X)), ENNReal.ofReal (w W)) +
            (ε : ℝ≥0∞) / 2 ^ (i + 1)) :=
          ENNReal.tsum_le_tsum fun i => le_of_lt (hU_lt i)
      _ = (∑' i : ℕ, ⨅ (W : Opens X) (_ : s i ⊆ (W : Set X)), ENNReal.ofReal (w W)) +
            ∑' i : ℕ, (ε : ℝ≥0∞) / 2 ^ (i + 1) := ENNReal.tsum_add
      _ = (∑' i : ℕ, ⨅ (W : Opens X) (_ : s i ⊆ (W : Set X)), ENNReal.ofReal (w W)) + ε := by
          rw [h_sum_eps]

private lemma valToOuterMeasure_apply {X : Type*} [TopologicalSpace X]
    {w : Opens X → ℝ} (hw : IsRealContVal w) (hnonneg : ∀ U, 0 ≤ w U)
    (hmono : Monotone w) (s : Set X) :
    valToOuterMeasure hw hnonneg hmono s =
      ⨅ (U : Opens X) (_ : s ⊆ (U : Set X)), ENNReal.ofReal (w U) := rfl

private lemma valToOuterMeasure_apply_open {X : Type*} [TopologicalSpace X]
    {w : Opens X → ℝ} (hw : IsRealContVal w) (hnonneg : ∀ U, 0 ≤ w U) (hmono : Monotone w)
    (U : Opens X) :
    valToOuterMeasure hw hnonneg hmono (U : Set X) = ENNReal.ofReal (w U) := by
  rw [valToOuterMeasure_apply]
  refine le_antisymm (iInf₂_le U Set.Subset.rfl) ?_
  refine le_iInf₂ fun V hUV => ENNReal.ofReal_le_ofReal (hmono hUV)

private lemma borel_le_valToOuterMeasure_caratheodory {X : Type*} [MetricSpace X]
    {w : Opens X → ℝ} (hw : IsRealContVal w) (hnonneg : ∀ U, 0 ≤ w U)
    (hmono : Monotone w) :
    borel X ≤ (valToOuterMeasure hw hnonneg hmono).caratheodory := by
  let m := valToOuterMeasure hw hnonneg hmono
  rw [borel]
  refine MeasurableSpace.generateFrom_le fun S hS => ?_
  let U : Opens X := ⟨S, hS⟩
  rw [OuterMeasure.isCaratheodory_iff_le]
  intro t
  change m (t ∩ S) + m (t \ S) ≤
    ⨅ (W : Opens X) (_ : t ⊆ (W : Set X)), ENNReal.ofReal (w W)
  refine le_iInf₂ fun W htW => ?_
  by_cases hUc : ((U : Set X)ᶜ).Nonempty
  · let dU : X → ℝ := fun x => Metric.infDist x (U : Set X)ᶜ
    have hdU_cont : Continuous dU := Metric.continuous_infDist_pt _
    let D : ℕ → Opens X := fun n =>
      ⟨{x ∈ (W ⊓ U : Set X) | (1 : ℝ) / (n + 1) < dU x},
        (W ⊓ U).isOpen.inter (isOpen_lt continuous_const hdU_cont)⟩
    let V : ℕ → Opens X := fun n =>
      ⟨{x ∈ (W : Set X) | dU x < (1 : ℝ) / (n + 1)},
        W.isOpen.inter (isOpen_lt hdU_cont continuous_const)⟩
    have hD_mono : Monotone D := fun a b hab x hx => ⟨hx.1, lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)) hx.2⟩
    have hD_sup : ⨆ n, D n = W ⊓ U := by
      ext x
      simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe, D]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx
        have hpos : 0 < dU x :=
          (U.isOpen.isClosed_compl.notMem_iff_infDist_pos hUc).mp (by simpa using hx.2)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact ⟨n, hx, hn⟩
    have h_step : ∀ n, ENNReal.ofReal (w (D n)) + m (t \ S) ≤ ENNReal.ofReal (w W) := fun n => by
      have h_sub : t \ S ⊆ (V n : Set X) := fun x ⟨hxt, hxS⟩ =>
        ⟨htW hxt, by
          have h0 : dU x = 0 := Metric.infDist_zero_of_mem hxS
          rw [h0]; positivity⟩
      have hmV : m (t \ S) ≤ ENNReal.ofReal (w (V n)) :=
        (m.mono h_sub).trans_eq (valToOuterMeasure_apply_open hw hnonneg hmono (V n))
      have hDV_disj : D n ⊓ V n = ⊥ := by
        ext x
        simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false,
          iff_false, SetLike.mem_coe, D, V, not_and]
        intro ⟨_, h1⟩ ⟨_, h2⟩
        linarith
      have hDV_le : D n ⊔ V n ≤ W := sup_le (fun _ hx => hx.1.1) (fun _ hx => hx.1)
      have hmod := hw.modular (D n) (V n)
      rw [hDV_disj, hw.map_bot, add_zero] at hmod
      calc ENNReal.ofReal (w (D n)) + m (t \ S)
        _ ≤ ENNReal.ofReal (w (D n)) + ENNReal.ofReal (w (V n)) := add_le_add le_rfl hmV
        _ = ENNReal.ofReal (w (D n) + w (V n)) :=
            (ENNReal.ofReal_add (hnonneg (D n)) (hnonneg (V n))).symm
        _ = ENNReal.ofReal (w (D n ⊔ V n)) := by rw [← hmod]
        _ ≤ ENNReal.ofReal (w W) := ENNReal.ofReal_le_ofReal (hmono hDV_le)
    have htend : Tendsto (fun n => ENNReal.ofReal (w (D n)) + m (t \ S)) atTop
        (nhds (ENNReal.ofReal (w (W ⊓ U)) + m (t \ S))) := by
      have h := hw.continuous_iSup D hD_mono
      rw [hD_sup] at h
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).add tendsto_const_nhds
    have h_lim : ENNReal.ofReal (w (W ⊓ U)) + m (t \ S) ≤ ENNReal.ofReal (w W) :=
      le_of_tendsto htend (Eventually.of_forall h_step)
    have hm_inter : m (t ∩ S) ≤ ENNReal.ofReal (w (W ⊓ U)) :=
      (m.mono (Set.inter_subset_inter_left S htW)).trans_eq
        (valToOuterMeasure_apply_open hw hnonneg hmono (W ⊓ U))
    exact le_trans (add_le_add hm_inter le_rfl) h_lim
  · rw [Set.not_nonempty_iff_eq_empty] at hUc
    have hSU : S = Set.univ := Set.compl_empty_iff.mp hUc
    have hts : t \ S = ∅ := by simp [hSU]
    have hti : t ∩ S = t := by simp [hSU]
    rw [hti, hts, show m ∅ = 0 from m.empty, add_zero]
    change (⨅ (W : Opens X) (_ : t ⊆ (W : Set X)), ENNReal.ofReal (w W)) ≤ ENNReal.ofReal (w W)
    exact iInf₂_le W htW

private lemma real_val_extends {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : Opens X → ℝ} (hu : IsRealContVal u) :
    ∃ s : SignedMeasure X, ∀ U : Opens X, s (U : Set X) = u U := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have hfin : var u ⊤ < ⊤ := var_top_lt_top hu
  have hfin_neg : var (fun U => -u U) ⊤ < ⊤ := var_top_lt_top (isRealContVal_neg hu)
  let wp := uPos u
  let wn := uPos (fun U => -u U)
  have hwp_val : IsRealContVal wp :=
    ⟨uPos_bot hu, uPos_modular hu hfin, uPos_continuous_iSup hu hfin⟩
  have hwn_val : IsRealContVal wn :=
    ⟨uPos_bot (isRealContVal_neg hu), uPos_modular (isRealContVal_neg hu) hfin_neg,
      uPos_continuous_iSup (isRealContVal_neg hu) hfin_neg⟩
  have hwp_nonneg : ∀ U, 0 ≤ wp U := uPos_nonneg hu hfin
  have hwn_nonneg : ∀ U, 0 ≤ wn U := uPos_nonneg (isRealContVal_neg hu) hfin_neg
  have hwp_mono : Monotone wp := uPos_mono hu hfin
  have hwn_mono : Monotone wn := uPos_mono (isRealContVal_neg hu) hfin_neg
  let mp := valToOuterMeasure hwp_val hwp_nonneg hwp_mono
  let mn := valToOuterMeasure hwn_val hwn_nonneg hwn_mono
  have hle_p : ‹MeasurableSpace X› ≤ mp.caratheodory :=
    le_of_eq_of_le BorelSpace.measurable_eq
      (borel_le_valToOuterMeasure_caratheodory hwp_val hwp_nonneg hwp_mono)
  have hle_n : ‹MeasurableSpace X› ≤ mn.caratheodory :=
    le_of_eq_of_le BorelSpace.measurable_eq
      (borel_le_valToOuterMeasure_caratheodory hwn_val hwn_nonneg hwn_mono)
  let μp : Measure X := mp.toMeasure hle_p
  let μn : Measure X := mn.toMeasure hle_n
  have : IsFiniteMeasure μp := ⟨by
    rw [toMeasure_apply mp hle_p MeasurableSet.univ]
    change valToOuterMeasure hwp_val hwp_nonneg hwp_mono Set.univ < ⊤
    rw [valToOuterMeasure_apply]
    exact lt_of_le_of_lt (iInf₂_le (⊤ : Opens X) Set.Subset.rfl) ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μn := ⟨by
    rw [toMeasure_apply mn hle_n MeasurableSet.univ]
    change valToOuterMeasure hwn_val hwn_nonneg hwn_mono Set.univ < ⊤
    rw [valToOuterMeasure_apply]
    exact lt_of_le_of_lt (iInf₂_le (⊤ : Opens X) Set.Subset.rfl) ENNReal.ofReal_lt_top⟩
  refine ⟨μp.toSignedMeasure - μn.toSignedMeasure, fun U => ?_⟩
  rw [sub_apply, Measure.toSignedMeasure_apply_measurable U.isOpen.measurableSet,
    Measure.toSignedMeasure_apply_measurable U.isOpen.measurableSet,
    measureReal_def, measureReal_def,
    toMeasure_apply mp hle_p U.isOpen.measurableSet,
    toMeasure_apply mn hle_n U.isOpen.measurableSet,
    valToOuterMeasure_apply_open hwp_val hwp_nonneg hwp_mono U,
    valToOuterMeasure_apply_open hwn_val hwn_nonneg hwn_mono U,
    ENNReal.toReal_ofReal (hwp_nonneg U), ENNReal.toReal_ofReal (hwn_nonneg U)]
  exact uPos_sub_uNeg hu hfin hfin_neg U

end MO366842Proof

open MO366842Proof in
theorem OMA.solution : type_of% @OMA.S_mo_366842.main := by
  intro X _ _ _ _ _ v hv
  obtain ⟨s_re, hs_re⟩ := real_val_extends (isRealContVal_re hv)
  obtain ⟨s_im, hs_im⟩ := real_val_extends (isRealContVal_im hv)
  refine ⟨s_re.toComplexMeasure s_im, fun U => ?_⟩
  rw [SignedMeasure.toComplexMeasure_apply, hs_re U, hs_im U]

