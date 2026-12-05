import OMAStatements.S_mo_429838

/-!
Proof of `OMA.S_mo_429838.main`: for any finite metric space `X` that embeds isometrically into
`L¹([0, 1])` (`IntervalL1`) and any `0 < α < 1`, `(X, dist^α)` embeds isometrically into `IntervalL1`.

Proof overview:
1. Decompose any `L¹([0, 1])` embedding `f : X → IntervalL1` into a nonnegative combination of
   finite cut semimetrics `dist x y = ∑ S ∈ properCuts X, w S * δ_S x y` by applying the 1D
   threshold cut-interval identity pointwise and integrating over `[0, 1]`.
2. Form the independent Bernoulli parity masks `cMask ξ x ∈ {0, 1}` over `ξ ⊆ supp` with
   `p_S(u) = (1 - exp (-2 * u * w S)) / 2`, yielding
   `∑ ξ, prob u ξ * |cMask ξ x - cMask ξ y| = (1 - exp (-2 * u * dist x y)) / 2`.
3. Integrate against `u ^ (-1 - α)` over `(0, ∞)` (Schoenberg transform) to express
   `(dist x y) ^ α = ∑ ξ ≠ ∅, W ξ * |cMask ξ x - cMask ξ y|` with `W ξ ≥ 0`.
4. Realize this finite nonnegative cut combination in `IntervalL1` via a step function on a
   partition of `[0, 1]` into disjoint subintervals of lengths `W ξ / ∑ W`.
-/

namespace OMA.P_mo_429838

open OMA.S_mo_429838 MeasureTheory Filter

/-! ### Part 1: Finite 1D cut decomposition and `L¹([0, 1])` integration -/

private noncomputable def properCuts (X : Type) [Fintype X] [DecidableEq X] :
    Finset (Finset X) :=
  Finset.univ.filter fun S => S.Nonempty ∧ Sᶜ.Nonempty

private noncomputable def cutWeight {X : Type} [Fintype X] [DecidableEq X] (a : X → ℝ) (S : Finset X) : ℝ :=
  if hS : S.Nonempty ∧ Sᶜ.Nonempty then max 0 (S.inf' hS.1 a - Sᶜ.sup' hS.2 a) else 0

private noncomputable def cutInterval {X : Type} [Fintype X] [DecidableEq X] (a : X → ℝ) (S : Finset X) :
    Set ℝ :=
  if hS : S.Nonempty ∧ Sᶜ.Nonempty then Set.Ico (Sᶜ.sup' hS.2 a) (S.inf' hS.1 a) else ∅

private lemma mem_cutInterval_iff {X : Type} [Fintype X] [DecidableEq X]
    (a : X → ℝ) (S : Finset X) (r : ℝ) :
    r ∈ cutInterval a S ↔ S ∈ properCuts X ∧ (Finset.univ.filter fun x => r < a x) = S := by
  dsimp [cutInterval, properCuts]
  by_cases hS : S.Nonempty ∧ Sᶜ.Nonempty
  · rw [dif_pos hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS, and_self, Set.mem_Ico]
    constructor
    · rintro ⟨hsup, hinf⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hr
        by_contra hx
        have hxc : x ∈ Sᶜ := Finset.mem_compl.mpr hx
        have hle := Finset.le_sup' a hxc
        linarith
      · intro hx
        have hle := Finset.inf'_le a hx
        linarith
    · intro hEq
      constructor
      · refine Finset.sup'_le hS.2 _ fun y hy => ?_
        have hnot : y ∉ Finset.univ.filter (fun x => r < a x) := by
          rw [hEq]; exact Finset.mem_compl.mp hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact hnot
      · refine (Finset.lt_inf'_iff hS.1).mpr fun x hx => ?_
        have hmem : x ∈ Finset.univ.filter (fun z => r < a z) := by rw [hEq]; exact hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
  · rw [dif_neg hS]
    simp [hS]

private lemma cut_indicator_eq {X : Type} [Fintype X] [DecidableEq X]
    (a : X → ℝ) (u v : X) (r : ℝ) :
    (Set.Ico (min (a u) (a v)) (max (a u) (a v))).indicator (fun _ => (1 : ℝ)) r =
      ∑ S ∈ properCuts X,
        (if (u ∈ S) = (v ∈ S) then (0 : ℝ) else 1) *
          (cutInterval a S).indicator (fun _ => (1 : ℝ)) r := by
  let g := Finset.univ.filter fun x => r < a x
  have hg_iff : (u ∈ g) ≠ (v ∈ g) ↔ r ∈ Set.Ico (min (a u) (a v)) (max (a u) (a v)) := by
    simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
    rcases le_total (a u) (a v) with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv]
      constructor
      · intro hne
        by_cases hu : r < a u <;> by_cases hv : r < a v <;> simp_all; linarith
      · rintro ⟨h1, h2⟩
        simp [not_lt.mpr h1, h2]
    · rw [min_eq_right hvu, max_eq_left hvu]
      constructor
      · intro hne
        by_cases hu : r < a u <;> by_cases hv : r < a v <;> simp_all; linarith
      · rintro ⟨h1, h2⟩
        simp [not_lt.mpr h1, h2]
  have hterm : ∀ S ∈ properCuts X,
      (if (u ∈ S) = (v ∈ S) then (0 : ℝ) else 1) *
        (cutInterval a S).indicator (fun _ => (1 : ℝ)) r =
      if S = g then (if (u ∈ g) = (v ∈ g) then (0 : ℝ) else 1) else 0 := by
    intro S hS
    by_cases hr : r ∈ cutInterval a S
    · obtain ⟨_, hEq⟩ := (mem_cutInterval_iff a S r).mp hr
      dsimp [g]
      rw [Set.indicator_of_mem hr, mul_one, if_pos hEq.symm, ← hEq]
    · have hne : S ≠ g := by
        intro hEq
        subst hEq
        exact hr ((mem_cutInterval_iff a g r).mpr ⟨hS, rfl⟩)
      simp [hr, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hI : r ∈ Set.Ico (min (a u) (a v)) (max (a u) (a v))
  · have hdiff : (u ∈ g) ≠ (v ∈ g) := hg_iff.mpr hI
    have hg_mem : g ∈ properCuts X := by
      rw [properCuts, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hu : u ∈ g
      · have hv : v ∉ g := fun h => hdiff (by simp [hu, h])
        exact ⟨⟨u, hu⟩, ⟨v, Finset.mem_compl.mpr hv⟩⟩
      · have hv : v ∈ g := by by_contra h; exact hdiff (by simp [hu, h])
        exact ⟨⟨v, hv⟩, ⟨u, Finset.mem_compl.mpr hu⟩⟩
    rw [Set.indicator_of_mem hI, Finset.sum_eq_single g]
    · simp [hdiff]
    · intro S _ hSg; simp [hSg]
    · intro hg_not; exact absurd hg_mem hg_not
  · have hsame : (u ∈ g) = (v ∈ g) := by
      by_contra hne
      exact hI (hg_iff.mp hne)
    rw [Set.indicator_of_notMem hI]
    simp [hsame]

private lemma integrable_cutInterval_ind {X : Type} [Fintype X] [DecidableEq X]
    (a : X → ℝ) (S : Finset X) :
    Integrable (fun r => (cutInterval a S).indicator (fun _ => (1 : ℝ)) r) volume := by
  dsimp [cutInterval]
  split_ifs with hS
  · exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by simp [Real.volume_Ico]))
  · simp only [Set.indicator_empty]; exact integrable_zero ℝ ℝ volume

private lemma cut_decomp {X : Type} [Fintype X] [DecidableEq X] (a : X → ℝ) (u v : X) :
    |a u - a v| =
      ∑ S ∈ properCuts X,
        cutWeight a S * (if (u ∈ S) = (v ∈ S) then (0 : ℝ) else 1) := by
  have hfn : (fun r => (Set.Ico (min (a u) (a v)) (max (a u) (a v))).indicator (fun _ => (1 : ℝ)) r) =
      fun r => ∑ S ∈ properCuts X,
        (if (u ∈ S) = (v ∈ S) then (0 : ℝ) else 1) *
          (cutInterval a S).indicator (fun _ => (1 : ℝ)) r :=
    funext (cut_indicator_eq a u v)
  have hint := congrArg (fun φ : ℝ → ℝ => ∫ r, φ r ∂volume) hfn
  have hlhs : ∫ r, (Set.Ico (min (a u) (a v)) (max (a u) (a v))).indicator (fun _ => (1 : ℝ)) r =
      |a u - a v| := by
    rw [integral_indicator_const (1 : ℝ) measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul,
      mul_one]
    rcases le_total (a u) (a v) with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv, max_eq_left (sub_nonneg.mpr huv),
        abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    · rw [min_eq_right hvu, max_eq_left hvu, max_eq_left (sub_nonneg.mpr hvu),
        abs_of_nonneg (sub_nonneg.mpr hvu)]
  have hrhs_int : ∀ S ∈ properCuts X,
      Integrable (fun r => (if (u ∈ S) = (v ∈ S) then (0 : ℝ) else 1) *
        (cutInterval a S).indicator (fun _ => (1 : ℝ)) r) volume :=
    fun S _ => (integrable_cutInterval_ind a S).const_mul _
  rw [hlhs, integral_finsetSum _ hrhs_int] at hint
  rw [hint]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_const_mul, mul_comm]
  congr 1
  dsimp [cutInterval, cutWeight]
  split_ifs with hS
  · rw [integral_indicator_const (1 : ℝ) measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul,
      mul_one, max_comm]
  · simp

private lemma aestronglyMeasurable_inf' {X α : Type} [Fintype X] [MeasurableSpace α]
    {μ : Measure α} (s : Finset X) (hs : s.Nonempty) (g : X → α → ℝ)
    (hg : ∀ x, AEStronglyMeasurable (g x) μ) :
    AEStronglyMeasurable (fun t => s.inf' hs fun x => g x t) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x s hx ih =>
    by_cases hsne : s.Nonempty
    · have hfn : (fun t => (insert x s).inf' (Finset.insert_nonempty x s) fun y => g y t) =
          fun t => min (g x t) (s.inf' hsne fun y => g y t) := by
        ext t; exact Finset.inf'_insert _ _
      rw [hfn]
      exact (hg x).inf (ih hsne)
    · rw [Finset.not_nonempty_iff_eq_empty] at hsne
      subst hsne
      simpa using hg x

private lemma aestronglyMeasurable_sup' {X α : Type} [Fintype X] [MeasurableSpace α]
    {μ : Measure α} (s : Finset X) (hs : s.Nonempty) (g : X → α → ℝ)
    (hg : ∀ x, AEStronglyMeasurable (g x) μ) :
    AEStronglyMeasurable (fun t => s.sup' hs fun x => g x t) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x s hx ih =>
    by_cases hsne : s.Nonempty
    · have hfn : (fun t => (insert x s).sup' (Finset.insert_nonempty x s) fun y => g y t) =
          fun t => max (g x t) (s.sup' hsne fun y => g y t) := by
        ext t; exact Finset.sup'_insert _ _
      rw [hfn]
      exact (hg x).sup (ih hsne)
    · rw [Finset.not_nonempty_iff_eq_empty] at hsne
      subst hsne
      simpa using hg x

private lemma l1_cut_decomp {X : Type} [Fintype X] [DecidableEq X] [MetricSpace X]
    (f : X → IntervalL1) (hf : ∀ x y : X, dist (f x) (f y) = dist x y) :
    ∃ w : Finset X → ℝ, (∀ S, 0 ≤ w S) ∧
      ∀ x y : X, dist x y =
        ∑ S ∈ properCuts X, w S * (if (x ∈ S) = (y ∈ S) then (0 : ℝ) else 1) := by
  let g : X → ℝ → ℝ := fun x t => (f x : ℝ → ℝ) t
  let c : Finset X → ℝ → ℝ := fun S t => cutWeight (fun x => g x t) S
  have hc_nonneg : ∀ S t, 0 ≤ c S t := fun S t => by
    dsimp [c, cutWeight]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hc_int : ∀ S, Integrable (c S) intervalMeasure := by
    intro S
    by_cases hS : S.Nonempty ∧ Sᶜ.Nonempty
    · obtain ⟨x0, hx0⟩ := hS.1
      obtain ⟨y0, hy0⟩ := hS.2
      have hmeas : AEStronglyMeasurable (c S) intervalMeasure := by
        have hfn : c S = fun t => max 0
            ((S.inf' hS.1 fun x => g x t) - (Sᶜ.sup' hS.2 fun x => g x t)) := by
          ext t; dsimp [c, cutWeight]; rw [dif_pos hS]
        rw [hfn]
        exact aestronglyMeasurable_const.sup
          ((aestronglyMeasurable_inf' S hS.1 g fun x => (Lp.memLp (f x)).aestronglyMeasurable).sub
            (aestronglyMeasurable_sup' Sᶜ hS.2 g fun x => (Lp.memLp (f x)).aestronglyMeasurable))
      have hbound : Integrable (fun t => |g x0 t - g y0 t|) intervalMeasure :=
        ((L1.integrable_coeFn (f x0)).sub (L1.integrable_coeFn (f y0))).abs
      refine hbound.mono' hmeas (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hc_nonneg S t)]
      dsimp [c, cutWeight]
      rw [dif_pos hS]
      refine max_le (abs_nonneg _) ?_
      have h1 : S.inf' hS.1 (fun x => g x t) ≤ g x0 t := Finset.inf'_le (fun x => g x t) hx0
      have h2 : g y0 t ≤ Sᶜ.sup' hS.2 (fun x => g x t) := Finset.le_sup' (fun x => g x t) hy0
      have h3 : g x0 t - g y0 t ≤ |g x0 t - g y0 t| := le_abs_self _
      linarith
    · have hzero : c S = 0 := by ext t; dsimp [c, cutWeight]; rw [dif_neg hS]
      rw [hzero]
      exact integrable_zero _ _ _
  let w : Finset X → ℝ := fun S => ∫ t, c S t ∂intervalMeasure
  refine ⟨w, fun S => integral_nonneg (hc_nonneg S), fun x y => ?_⟩
  have hdist : dist x y = ∫ t, |g x t - g y t| ∂intervalMeasure := by
    rw [← hf x y, dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (f x) (f y)] with t ht
    rw [ht, Pi.sub_apply, Real.norm_eq_abs]
  rw [hdist]
  have hpt : (fun t => |g x t - g y t|) =
      fun t => ∑ S ∈ properCuts X,
        c S t * (if (x ∈ S) = (y ∈ S) then (0 : ℝ) else 1) :=
    funext fun t => cut_decomp (fun z => g z t) x y
  rw [hpt, integral_finsetSum _ (fun S _ => (hc_int S).mul_const _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_mul_const]

/-! ### Part 2: Bernoulli parity decomposition over cut subsets -/

private noncomputable def cMask {X : Type} [DecidableEq X]
    (ξ : Finset (Finset X)) (x : X) : ℝ :=
  if Odd (ξ.filter fun S => x ∈ S).card then 1 else 0

private lemma abs_cMask_sub {X : Type} [Fintype X] [DecidableEq X]
    {supp ξ : Finset (Finset X)} (hξ : ξ ⊆ supp) (x y : X) :
    |cMask ξ x - cMask ξ y| =
      if Odd (ξ ∩ supp.filter fun S => (x ∈ S) ≠ (y ∈ S)).card then (1 : ℝ) else 0 := by
  let A := ξ.filter fun S => x ∈ S
  let B := ξ.filter fun S => y ∈ S
  have hA : A.card = (A \ B).card + (A ∩ B).card := by
    rw [← Finset.card_sdiff_add_card_inter A B]
  have hB : B.card = (B \ A).card + (A ∩ B).card := by
    rw [Finset.inter_comm A B, ← Finset.card_sdiff_add_card_inter B A]
  have hsymm : (A \ B) ∪ (B \ A) = ξ ∩ supp.filter fun S => (x ∈ S) ≠ (y ∈ S) := by
    ext S
    simp only [A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro (⟨⟨hSξ, hx⟩, hnot⟩ | ⟨⟨hSξ, hy⟩, hnot⟩)
      · exact ⟨hSξ, hξ hSξ, fun heq => hnot ⟨hSξ, heq ▸ hx⟩⟩
      · exact ⟨hSξ, hξ hSξ, fun heq => hnot ⟨hSξ, heq.symm ▸ hy⟩⟩
    · rintro ⟨hSξ, _, hne⟩
      by_cases hx : x ∈ S
      · left; exact ⟨⟨hSξ, hx⟩, fun ⟨_, hy⟩ => hne (by simp [hx, hy])⟩
      · right
        have hy : y ∈ S := by by_contra hy; exact hne (by simp [hx, hy])
        exact ⟨⟨hSξ, hy⟩, fun ⟨_, hx'⟩ => hx hx'⟩
  have hdisj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun S h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard : (ξ ∩ supp.filter fun S => (x ∈ S) ≠ (y ∈ S)).card =
      (A \ B).card + (B \ A).card := by
    rw [← hsymm, Finset.card_union_of_disjoint hdisj]
  have hpar : (Odd A.card ↔ ¬ Odd B.card) ↔
      Odd (ξ ∩ supp.filter fun S => (x ∈ S) ≠ (y ∈ S)).card := by
    rw [hcard, hA, hB]
    simp only [Nat.odd_iff]
    omega
  dsimp [cMask]
  change |(if Odd A.card then (1 : ℝ) else 0) - (if Odd B.card then (1 : ℝ) else 0)| = _
  by_cases hAo : Odd A.card <;> by_cases hBo : Odd B.card
  · have hno : ¬ Odd (ξ ∩ supp.filter fun S => (x ∈ S) ≠ (y ∈ S)).card :=
      fun h => (hpar.mpr h).1 hAo hBo
    rw [if_pos hAo, if_pos hBo, if_neg hno]; norm_num
  · have hyes : Odd (ξ ∩ supp.filter fun S => (x ∈ S) ≠ (y ∈ S)).card :=
      hpar.mp ⟨fun _ => hBo, fun _ => hAo⟩
    rw [if_pos hAo, if_neg hBo, if_pos hyes]; norm_num
  · have hyes : Odd (ξ ∩ supp.filter fun S => (x ∈ S) ≠ (y ∈ S)).card :=
      hpar.mp ⟨fun h => absurd h hAo, fun h => absurd hBo h⟩
    rw [if_neg hAo, if_pos hBo, if_pos hyes]; norm_num
  · have hno : ¬ Odd (ξ ∩ supp.filter fun S => (x ∈ S) ≠ (y ∈ S)).card :=
      fun h => hAo ((hpar.mpr h).mpr hBo)
    rw [if_neg hAo, if_neg hBo, if_neg hno]; norm_num

private lemma bernoulli_sum_prod {ι : Type} [DecidableEq ι]
    (U : Finset ι) (p q f : ι → ℝ) :
    ∑ ξ ∈ U.powerset, (∏ S ∈ ξ, p S) * (∏ S ∈ U \ ξ, q S) * (∏ S ∈ ξ, f S) =
      ∏ S ∈ U, (q S + p S * f S) := by
  induction U using Finset.induction with
  | empty => simp
  | @insert s U hs ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hdisj_ins : ∀ ξ ∈ U.powerset, s ∉ ξ := fun ξ hξ hmem =>
        hs (Finset.mem_powerset.mp hξ hmem)
      have h1 : ∑ ξ ∈ U.powerset, (∏ S ∈ ξ, p S) * (∏ S ∈ insert s U \ ξ, q S) *
          (∏ S ∈ ξ, f S) = q s * ∏ S ∈ U, (q S + p S * f S) := by
        rw [← ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ hξ => ?_
        have hsξ := hdisj_ins ξ hξ
        have hdiff : insert s U \ ξ = insert s (U \ ξ) :=
          Finset.insert_sdiff_of_notMem _ hsξ
        rw [hdiff, Finset.prod_insert (by simp [hs])]
        ring
      have h2 : ∑ ξ ∈ U.powerset.image (insert s),
          (∏ S ∈ ξ, p S) * (∏ S ∈ insert s U \ ξ, q S) * (∏ S ∈ ξ, f S) =
          (p s * f s) * ∏ S ∈ U, (q S + p S * f S) := by
        rw [Finset.sum_image, ← ih, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun ξ hξ => ?_
          have hsξ := hdisj_ins ξ hξ
          have hdiff : insert s U \ insert s ξ = U \ ξ := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hx, fun h => hnot (Or.inr h)⟩
            · rintro ⟨hxU, hxξ⟩
              refine ⟨Or.inr hxU, ?_⟩
              rintro (rfl | hx)
              · exact hs hxU
              · exact hxξ hx
          rw [hdiff, Finset.prod_insert hsξ, Finset.prod_insert hsξ]
          ring
        · intro a ha b hb heq
          have ha_not : s ∉ a := hdisj_ins a ha
          have hb_not : s ∉ b := hdisj_ins b hb
          ext x
          by_cases hx : x = s
          · subst hx; simp [ha_not, hb_not]
          · have := Finset.ext_iff.mp heq x
            simpa [Finset.mem_insert, hx] using this
      rw [h1, h2, Finset.prod_insert hs]
      ring
    · rw [Finset.disjoint_left]
      intro ξ h1 h2
      rw [Finset.mem_image] at h2
      rcases h2 with ⟨η, _, rfl⟩
      exact hs (Finset.mem_powerset.mp h1 (Finset.mem_insert_self s η))

private noncomputable def cutProb {X : Type} [DecidableEq X]
    (supp : Finset (Finset X)) (w : Finset X → ℝ) (u : ℝ) (ξ : Finset (Finset X)) : ℝ :=
  (∏ S ∈ ξ, (1 - Real.exp (-2 * u * w S)) / 2) *
    (∏ S ∈ supp \ ξ, (1 + Real.exp (-2 * u * w S)) / 2)

private lemma prob_parity_eq {X : Type} [Fintype X] [DecidableEq X]
    (supp : Finset (Finset X)) (w : Finset X → ℝ) (u : ℝ)
    (x y : X) (d : ℝ)
    (hd : d = ∑ S ∈ supp, w S * (if (x ∈ S) = (y ∈ S) then (0 : ℝ) else 1)) :
    ∑ ξ ∈ supp.powerset, cutProb supp w u ξ * |cMask ξ x - cMask ξ y| =
      (1 - Real.exp (-2 * u * d)) / 2 := by
  let p : Finset X → ℝ := fun S => (1 - Real.exp (-2 * u * w S)) / 2
  let q : Finset X → ℝ := fun S => (1 + Real.exp (-2 * u * w S)) / 2
  let D : Finset (Finset X) := supp.filter fun S => (x ∈ S) ≠ (y ∈ S)
  let f : Finset X → ℝ := fun S => if S ∈ D then -1 else 1
  have hpq1 : ∀ S, q S + p S * (1 : ℝ) = 1 := fun S => by dsimp [p, q]; ring
  have hpqf : ∀ S, q S + p S * f S = if S ∈ D then Real.exp (-2 * u * w S) else 1 := fun S => by
    dsimp [p, q, f]
    split_ifs <;> ring
  have hsum1 : ∑ ξ ∈ supp.powerset, cutProb supp w u ξ = 1 := by
    have h := bernoulli_sum_prod supp p q (fun _ => 1)
    have h1 : ∏ S ∈ supp, (q S + p S * (fun _ : Finset X => (1 : ℝ)) S) = 1 :=
      Finset.prod_eq_one fun S _ => hpq1 S
    have hmul : ∑ ξ ∈ supp.powerset, (∏ S ∈ ξ, p S) * (∏ S ∈ supp \ ξ, q S) * ∏ S ∈ ξ, (1 : ℝ) =
        ∑ ξ ∈ supp.powerset, cutProb supp w u ξ := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.prod_const_one, mul_one]; rfl
    rw [← hmul, h, h1]
  have hsum2 : ∑ ξ ∈ supp.powerset,
      cutProb supp w u ξ * (-1 : ℝ) ^ (ξ ∩ D).card =
      Real.exp (-2 * u * d) := by
    have hpow : ∀ ξ ∈ supp.powerset, (-1 : ℝ) ^ (ξ ∩ D).card = ∏ S ∈ ξ, f S := by
      intro ξ _
      have hsplit : ∏ S ∈ ξ, f S = ∏ S ∈ ξ, (if S ∈ D then (-1 : ℝ) else 1) := rfl
      rw [hsplit, Finset.prod_ite_mem, Finset.prod_const]
    have h := bernoulli_sum_prod supp p q f
    have hcongr : ∑ ξ ∈ supp.powerset, cutProb supp w u ξ * (-1 : ℝ) ^ (ξ ∩ D).card =
        ∑ ξ ∈ supp.powerset, (∏ S ∈ ξ, p S) * (∏ S ∈ supp \ ξ, q S) * (∏ S ∈ ξ, f S) := by
      refine Finset.sum_congr rfl fun ξ hξ => ?_
      rw [hpow ξ hξ]; rfl
    rw [hcongr, h]
    simp only [hpqf, Finset.prod_ite_mem]
    have hD_sub : supp ∩ D = D := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hD_sub]
    have hexp : ∏ S ∈ D, Real.exp (-2 * u * w S) = Real.exp (∑ S ∈ D, (-2 * u * w S)) := by
      rw [Real.exp_sum]
    rw [hexp]
    congr 1
    rw [hd, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hxy : (x ∈ S) = (y ∈ S)
    · simp [hxy]
    · simp [hxy]
  have hterm : ∀ ξ ∈ supp.powerset,
      cutProb supp w u ξ * |cMask ξ x - cMask ξ y| =
      (cutProb supp w u ξ - cutProb supp w u ξ * (-1 : ℝ) ^ (ξ ∩ D).card) / 2 := by
    intro ξ hξ
    rw [abs_cMask_sub (Finset.mem_powerset.mp hξ) x y]
    change cutProb supp w u ξ * (if Odd (ξ ∩ D).card then (1 : ℝ) else 0) = _
    by_cases ho : Odd (ξ ∩ D).card
    · simp [ho, ho.neg_one_pow]
    · have hev : Even (ξ ∩ D).card := Nat.not_odd_iff_even.mp ho
      simp [ho, hev.neg_one_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib, hsum1, hsum2]

/-! ### Part 3: Schoenberg `u ^ (-1 - α)` integration -/

private lemma cutProb_nonneg {X : Type} [DecidableEq X]
    (supp : Finset (Finset X)) (w : Finset X → ℝ) (hw : ∀ S ∈ supp, 0 ≤ w S)
    {u : ℝ} (hu : 0 ≤ u) (ξ : Finset (Finset X)) (hξ : ξ ⊆ supp) :
    0 ≤ cutProb supp w u ξ := by
  apply mul_nonneg <;> apply Finset.prod_nonneg <;> intro S hS
  · have hwS : 0 ≤ w S := hw S (hξ hS)
    have hexp : Real.exp (-2 * u * w S) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  · have : 0 < Real.exp (-2 * u * w S) := Real.exp_pos _
    linarith

private lemma cutProb_le_one {X : Type} [DecidableEq X]
    (supp : Finset (Finset X)) (w : Finset X → ℝ) (hw : ∀ S ∈ supp, 0 ≤ w S)
    {u : ℝ} (hu : 0 ≤ u) (ξ : Finset (Finset X)) (hξ : ξ ⊆ supp) :
    cutProb supp w u ξ ≤ 1 := by
  apply mul_le_one₀
  · apply Finset.prod_le_one
    · intro S hS
      have hwS : 0 ≤ w S := hw S (hξ hS)
      have hexp : Real.exp (-2 * u * w S) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    · intro S _
      have : 0 < Real.exp (-2 * u * w S) := Real.exp_pos _
      linarith
  · apply Finset.prod_nonneg
    intro S _; have : 0 < Real.exp (-2 * u * w S) := Real.exp_pos _; linarith
  · apply Finset.prod_le_one
    · intro S _; have : 0 < Real.exp (-2 * u * w S) := Real.exp_pos _; linarith
    · intro S hS
      have hwS : 0 ≤ w S := hw S ((Finset.mem_sdiff.mp hS).1)
      have hexp : Real.exp (-2 * u * w S) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith

private lemma cutProb_le_linear {X : Type} [DecidableEq X]
    (supp : Finset (Finset X)) (w : Finset X → ℝ) (hw : ∀ S ∈ supp, 0 ≤ w S)
    {u : ℝ} (hu : 0 ≤ u) {ξ : Finset (Finset X)} (hξ : ξ ⊆ supp)
    {S0 : Finset X} (hS0 : S0 ∈ ξ) :
    cutProb supp w u ξ ≤ u * w S0 := by
  let p : Finset X → ℝ := fun S => (1 - Real.exp (-2 * u * w S)) / 2
  let q : Finset X → ℝ := fun S => (1 + Real.exp (-2 * u * w S)) / 2
  have hp_bd : ∀ S ∈ supp, 0 ≤ p S ∧ p S ≤ 1 := fun S hS => by
    have hwS : 0 ≤ w S := hw S hS
    have h1 : 0 < Real.exp (-2 * u * w S) := Real.exp_pos _
    have h2 : Real.exp (-2 * u * w S) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
  have hq_bd : ∀ S ∈ supp, 0 ≤ q S ∧ q S ≤ 1 := fun S hS => by
    have hwS : 0 ≤ w S := hw S hS
    have h1 : 0 < Real.exp (-2 * u * w S) := Real.exp_pos _
    have h2 : Real.exp (-2 * u * w S) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hprod_q : ∏ S ∈ supp \ ξ, q S ≤ 1 :=
    Finset.prod_le_one (fun S hS => (hq_bd S (Finset.mem_sdiff.mp hS).1).1)
      (fun S hS => (hq_bd S (Finset.mem_sdiff.mp hS).1).2)
  have hprod_p : ∏ S ∈ ξ, p S ≤ p S0 := by
    rw [← Finset.mul_prod_erase ξ p hS0]
    have hrem : ∏ S ∈ ξ.erase S0, p S ≤ 1 :=
      Finset.prod_le_one (fun S hS => (hp_bd S (hξ (Finset.mem_of_mem_erase hS))).1)
        (fun S hS => (hp_bd S (hξ (Finset.mem_of_mem_erase hS))).2)
    have hrem_nn : 0 ≤ ∏ S ∈ ξ.erase S0, p S :=
      Finset.prod_nonneg (fun S hS => (hp_bd S (hξ (Finset.mem_of_mem_erase hS))).1)
    calc p S0 * ∏ S ∈ ξ.erase S0, p S ≤ p S0 * 1 :=
        mul_le_mul_of_nonneg_left hrem (hp_bd S0 (hξ hS0)).1
      _ = p S0 := mul_one _
  have hq_nn : 0 ≤ ∏ S ∈ supp \ ξ, q S :=
    Finset.prod_nonneg (fun S hS => (hq_bd S (Finset.mem_sdiff.mp hS).1).1)
  have hpS0 : p S0 ≤ u * w S0 := by
    have hexp := Real.add_one_le_exp (-2 * u * w S0)
    dsimp [p]
    linarith
  calc cutProb supp w u ξ
      = (∏ S ∈ ξ, p S) * (∏ S ∈ supp \ ξ, q S) := rfl
    _ ≤ (∏ S ∈ ξ, p S) * 1 := mul_le_mul_of_nonneg_left hprod_q
        (Finset.prod_nonneg (fun S hS => (hp_bd S (hξ hS)).1))
    _ = ∏ S ∈ ξ, p S := mul_one _
    _ ≤ p S0 := hprod_p
    _ ≤ u * w S0 := hpS0

private lemma integrableOn_Ioi_of_bounds (f : ℝ → ℝ) (C α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ f u)
    (hf_one : ∀ u ∈ Set.Ioi (0 : ℝ), f u ≤ 1)
    (hf_lin : ∀ u ∈ Set.Ioi (0 : ℝ), f u ≤ C * u) :
    IntegrableOn (fun u => f u * u ^ (-1 - α)) (Set.Ioi 0) volume := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext u
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu; rcases le_or_gt u 1 with h | h <;> [left; right] <;> [exact ⟨hu, h⟩; exact h]
    · rintro (⟨hu, _⟩ | hu) <;> linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun u => f u * u ^ (-1 - α)) (volume.restrict (Set.Ioc 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine hf_cont.mono (fun u hu => hu.1) |>.mul ?_
      intro u hu
      exact (Real.continuousAt_rpow_const u (-1 - α) (Or.inl (ne_of_gt hu.1))).continuousWithinAt
    have hrpow : IntegrableOn (fun u : ℝ => C * u ^ (-α)) (Set.Ioc 0 1) volume := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := -α) (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hi.const_mul C)
    refine hrpow.mono' hmeas ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn u hu0) (Real.rpow_nonneg hu0.le _))]
    calc f u * u ^ (-1 - α)
        ≤ (C * u) * u ^ (-1 - α) := mul_le_mul_of_nonneg_right (hf_lin u hu0) (Real.rpow_nonneg hu0.le _)
      _ = C * (u ^ (1 : ℝ) * u ^ (-1 - α)) := by rw [Real.rpow_one]; ring
      _ = C * u ^ (-α) := by
        rw [← Real.rpow_add hu0]
        ring_nf
  · have hmeas : AEStronglyMeasurable (fun u => f u * u ^ (-1 - α)) (volume.restrict (Set.Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (hf_cont.mono (Set.Ioi_subset_Ioi zero_le_one)).mul ?_
      intro u hu
      exact (Real.continuousAt_rpow_const u (-1 - α)
        (Or.inl (ne_of_gt (lt_trans zero_lt_one hu)))).continuousWithinAt
    have hrpow : IntegrableOn (fun u : ℝ => u ^ (-1 - α)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hrpow.mono' hmeas ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn u hu0) (Real.rpow_nonneg hu0.le _))]
    calc f u * u ^ (-1 - α)
        ≤ 1 * u ^ (-1 - α) := mul_le_mul_of_nonneg_right (hf_one u hu0) (Real.rpow_nonneg hu0.le _)
      _ = u ^ (-1 - α) := one_mul _

private lemma continuous_cutProb {X : Type} [DecidableEq X]
    (supp : Finset (Finset X)) (w : Finset X → ℝ) (ξ : Finset (Finset X)) :
    Continuous (fun u => cutProb supp w u ξ) := by
  dsimp [cutProb]
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun S _ => ?_
    exact ((continuous_const.sub (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const))).div_const 2)
  · refine continuous_finsetProd _ fun S _ => ?_
    exact ((continuous_const.add (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).mul continuous_const))).div_const 2)

private lemma schoenberg_decomp {X : Type} [Fintype X] [DecidableEq X] [MetricSpace X]
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (w : Finset X → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hdist : ∀ x y : X, dist x y =
      ∑ S ∈ properCuts X, w S * (if (x ∈ S) = (y ∈ S) then (0 : ℝ) else 1)) :
    ∃ (M_set : Finset (Finset (Finset X))) (W : Finset (Finset X) → ℝ),
      (∀ ξ ∈ M_set, 0 ≤ W ξ) ∧
      ∀ x y : X, (dist x y) ^ α = ∑ ξ ∈ M_set, W ξ * |cMask ξ x - cMask ξ y| := by
  let supp := (properCuts X).filter fun S => 0 < w S
  have hsupp_dist : ∀ x y : X, dist x y =
      ∑ S ∈ supp, w S * (if (x ∈ S) = (y ∈ S) then (0 : ℝ) else 1) := by
    intro x y
    rw [hdist x y, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hpos : 0 < w S
    · simp [hpos]
    · have hw0 : w S = 0 := le_antisymm (not_lt.mp hpos) (hw S)
      simp [hw0]
  have hw_supp : ∀ S ∈ supp, 0 ≤ w S := fun S _ => hw S
  let M_set := supp.powerset.erase ∅
  have hprob_int : ∀ ξ ∈ M_set,
      IntegrableOn (fun u => cutProb supp w u ξ * u ^ (-1 - α)) (Set.Ioi 0) volume := by
    intro ξ hξ
    have hξp : ξ ∈ supp.powerset := (Finset.mem_erase.mp hξ).2
    have hξne : ξ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hξ).1
    obtain ⟨S0, hS0⟩ := hξne
    exact integrableOn_Ioi_of_bounds (fun u => cutProb supp w u ξ) (w S0) α hα0 hα1
      (continuous_cutProb supp w ξ).continuousOn
      (fun u hu => cutProb_nonneg supp w hw_supp (le_of_lt hu) ξ (Finset.mem_powerset.mp hξp))
      (fun u hu => cutProb_le_one supp w hw_supp (le_of_lt hu) ξ (Finset.mem_powerset.mp hξp))
      (fun u hu => by
        have := cutProb_le_linear supp w hw_supp (le_of_lt hu) (Finset.mem_powerset.mp hξp) hS0
        linarith)
  let K0 : ℝ := ∫ v in Set.Ioi (0 : ℝ), ((1 - Real.exp (-v)) / 2) * v ^ (-1 - α)
  let K : ℝ := 2 ^ α * K0
  have hK0_pos : 0 < K0 := by
    let φ : ℝ → ℝ := fun v => ((1 - Real.exp (-v)) / 2) * v ^ (-1 - α)
    have hcont : ContinuousOn (fun v => (1 - Real.exp (-v)) / 2) (Set.Ioi 0) :=
      ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).div_const 2).continuousOn
    have hnn : ∀ v ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-v)) / 2 := fun v hv => by
      have : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hv])
      linarith
    have hone : ∀ v ∈ Set.Ioi (0 : ℝ), (1 - Real.exp (-v)) / 2 ≤ 1 := fun v _ => by
      have : 0 < Real.exp (-v) := Real.exp_pos _; linarith
    have hlin : ∀ v ∈ Set.Ioi (0 : ℝ), (1 - Real.exp (-v)) / 2 ≤ 1 * v := fun v hv => by
      have hv0 : 0 < v := hv
      have hexp := Real.add_one_le_exp (-v)
      linarith
    have hint_K0 : IntegrableOn φ (Set.Ioi 0) volume :=
      integrableOn_Ioi_of_bounds (fun v => (1 - Real.exp (-v)) / 2) 1 α hα0 hα1 hcont hnn hone hlin
    let c0 : ℝ := ((1 - Real.exp (-1)) / 2) * (2 : ℝ) ^ (-1 - α)
    have hc0_pos : 0 < c0 := by
      have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (-1 - α) := Real.rpow_pos_of_pos (by norm_num) _
      exact mul_pos (by linarith) h2
    have hIcc_sub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hv => lt_of_lt_of_le zero_lt_one hv.1
    have hIcc_int : IntegrableOn (fun _ : ℝ => c0) (Set.Icc 1 2) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hpt : ∀ v ∈ Set.Icc (1 : ℝ) 2, c0 ≤ φ v := fun v hv => by
      have hv1 : 1 ≤ v := hv.1
      have hv2 : v ≤ 2 := hv.2
      have hpart1 : (1 - Real.exp (-1)) / 2 ≤ (1 - Real.exp (-v)) / 2 := by
        have := Real.exp_le_exp.mpr (show -v ≤ -1 by linarith)
        linarith
      have hpart2 : (2 : ℝ) ^ (-1 - α) ≤ v ^ (-1 - α) := by
        have hneg : (-1 - α : ℝ) = -(1 + α) := by ring
        rw [hneg, Real.rpow_neg (by norm_num), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) hv2 (by linarith))
      exact mul_le_mul hpart1 hpart2 (Real.rpow_nonneg (by norm_num) _) (hnn v (hIcc_sub hv))
    have hmono := setIntegral_mono_on hIcc_int (hint_K0.mono_set hIcc_sub)
      measurableSet_Icc hpt
    have hle_all : ∫ v in Set.Icc (1 : ℝ) 2, φ v ≤ K0 :=
      setIntegral_mono_set hint_K0
        ((ae_restrict_mem measurableSet_Ioi).mono fun v hv =>
          mul_nonneg (hnn v hv) (Real.rpow_nonneg (le_of_lt hv) _))
        (LE.le.eventuallyLE hIcc_sub)
    have hval : ∫ _ in Set.Icc (1 : ℝ) 2, c0 = c0 := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
    linarith
  have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hK0_pos
  refine ⟨M_set, fun ξ => (∫ u in Set.Ioi (0 : ℝ), cutProb supp w u ξ * u ^ (-1 - α)) / K, ?_, ?_⟩
  · intro ξ hξ
    refine div_nonneg (setIntegral_nonneg measurableSet_Ioi fun u hu => ?_) hK_pos.le
    exact mul_nonneg (cutProb_nonneg supp w hw_supp (le_of_lt hu) ξ
      (Finset.mem_powerset.mp (Finset.mem_erase.mp hξ).2)) (Real.rpow_nonneg (le_of_lt hu) _)
  · intro x y
    let d := dist x y
    by_cases hd0 : d = 0
    · have hxy : x = y := dist_eq_zero.mp hd0
      subst hxy
      simp [Real.zero_rpow hα0.ne']
    · have hd_pos : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      have hd_eq : d = ∑ S ∈ supp, w S * (if (x ∈ S) = (y ∈ S) then (0 : ℝ) else 1) := hsupp_dist x y
      have hscale : ∫ u in Set.Ioi (0 : ℝ), ((1 - Real.exp (-2 * u * d)) / 2) * u ^ (-1 - α) =
          d ^ α * K := by
        let b : ℝ := 2 * d
        have hb_pos : 0 < b := by positivity
        have hcongr : ∫ u in Set.Ioi (0 : ℝ), ((1 - Real.exp (-2 * u * d)) / 2) * u ^ (-1 - α) =
            ∫ u in Set.Ioi (0 : ℝ),
              b ^ (1 + α) * (((1 - Real.exp (-(b * u))) / 2) * (b * u) ^ (-1 - α)) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          have hu0 : 0 < u := hu
          have hpow : u ^ (-1 - α) = b ^ (1 + α) * (b * u) ^ (-1 - α) := by
            rw [Real.mul_rpow hb_pos.le hu0.le, ← mul_assoc, ← Real.rpow_add hb_pos]
            have h0 : 1 + α + (-1 - α) = 0 := by ring
            rw [h0, Real.rpow_zero, one_mul]
          rw [hpow]
          have h2u : -2 * u * d = -(b * u) := by dsimp [b]; ring
          rw [h2u]
          ring
        rw [hcongr, MeasureTheory.integral_const_mul]
        have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
          (fun v : ℝ => ((1 - Real.exp (-v)) / 2) * v ^ (-1 - α)) 0 hb_pos
        simp only [mul_zero, smul_eq_mul] at hcomp
        rw [hcomp]
        have hpow_mul : b ^ (1 + α) * (b⁻¹ * K0) = b ^ α * K0 := by
          have hb1 : b⁻¹ = b ^ (-1 : ℝ) := (Real.rpow_neg_one b).symm
          rw [← mul_assoc, hb1, ← Real.rpow_add hb_pos]
          have h1 : 1 + α + (-1 : ℝ) = α := by ring
          rw [h1]
        rw [hpow_mul]
        dsimp [b, K]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd_pos.le]
        ring
      have hmul_rew : ∀ ξ : Finset (Finset X),
          (fun u : ℝ => (cutProb supp w u ξ * u ^ (-1 - α)) * |cMask ξ x - cMask ξ y|) =
          fun u : ℝ => (cutProb supp w u ξ * |cMask ξ x - cMask ξ y|) * u ^ (-1 - α) :=
        fun ξ => by funext u; ring
      have hint_sum : (∑ ξ ∈ M_set,
            ∫ u in Set.Ioi (0 : ℝ), (cutProb supp w u ξ * |cMask ξ x - cMask ξ y|) * u ^ (-1 - α)) =
          ∫ u in Set.Ioi (0 : ℝ),
            ∑ ξ ∈ M_set, (cutProb supp w u ξ * |cMask ξ x - cMask ξ y|) * u ^ (-1 - α) := by
        rw [← MeasureTheory.integral_finsetSum]
        intro ξ hξ
        rw [← hmul_rew ξ]
        exact (hprob_int ξ hξ).mul_const |cMask ξ x - cMask ξ y|
      have hintegrand : ∀ u : ℝ,
          ∑ ξ ∈ M_set, (cutProb supp w u ξ * |cMask ξ x - cMask ξ y|) * u ^ (-1 - α) =
          ((1 - Real.exp (-2 * u * d)) / 2) * u ^ (-1 - α) := by
        intro u
        rw [← Finset.sum_mul]
        congr 1
        have hzero : cutProb supp w u ∅ * |cMask (∅ : Finset (Finset X)) x - cMask ∅ y| = 0 := by
          simp [cMask]
        have heq := prob_parity_eq supp w u x y d hd_eq
        rw [← heq]
        have hmem : (∅ : Finset (Finset X)) ∈ supp.powerset :=
          Finset.mem_powerset.mpr (Finset.empty_subset _)
        rw [← Finset.add_sum_erase supp.powerset
          (fun ξ => cutProb supp w u ξ * |cMask ξ x - cMask ξ y|) hmem, hzero, zero_add]
      have hsum_terms : ∑ ξ ∈ M_set,
          (∫ u in Set.Ioi (0 : ℝ), cutProb supp w u ξ * u ^ (-1 - α)) * |cMask ξ x - cMask ξ y| =
          d ^ α * K := by
        calc ∑ ξ ∈ M_set,
              (∫ u in Set.Ioi (0 : ℝ), cutProb supp w u ξ * u ^ (-1 - α)) * |cMask ξ x - cMask ξ y|
            = ∑ ξ ∈ M_set,
                ∫ u in Set.Ioi (0 : ℝ), (cutProb supp w u ξ * u ^ (-1 - α)) * |cMask ξ x - cMask ξ y| := by
              refine Finset.sum_congr rfl fun ξ _ => ?_
              rw [← MeasureTheory.integral_mul_const]
          _ = ∑ ξ ∈ M_set,
                ∫ u in Set.Ioi (0 : ℝ), (cutProb supp w u ξ * |cMask ξ x - cMask ξ y|) * u ^ (-1 - α) := by
              refine Finset.sum_congr rfl fun ξ _ => by rw [hmul_rew ξ]
          _ = ∫ u in Set.Ioi (0 : ℝ),
                ∑ ξ ∈ M_set, (cutProb supp w u ξ * |cMask ξ x - cMask ξ y|) * u ^ (-1 - α) := hint_sum
          _ = ∫ u in Set.Ioi (0 : ℝ), ((1 - Real.exp (-2 * u * d)) / 2) * u ^ (-1 - α) := by
              simp_rw [hintegrand]
          _ = d ^ α * K := hscale
      calc (d ^ α)
          = (d ^ α * K) / K := (mul_div_cancel_right₀ (d ^ α) hK_pos.ne').symm
        _ = (∑ ξ ∈ M_set,
              (∫ u in Set.Ioi (0 : ℝ), cutProb supp w u ξ * u ^ (-1 - α)) * |cMask ξ x - cMask ξ y|) / K := by
            rw [hsum_terms]
        _ = ∑ ξ ∈ M_set,
              ((∫ u in Set.Ioi (0 : ℝ), cutProb supp w u ξ * u ^ (-1 - α)) / K) * |cMask ξ x - cMask ξ y| := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun ξ _ => by ring

/-! ### Part 4: Realizing a finite cut sum in `IntervalL1` -/

private lemma l1_simple_embed {X : Type} [DecidableEq X]
    (M_set : Finset (Finset (Finset X))) (W : Finset (Finset X) → ℝ)
    (hW : ∀ ξ ∈ M_set, 0 ≤ W ξ) :
    ∃ g : X → IntervalL1, ∀ x y : X,
      dist (g x) (g y) = ∑ ξ ∈ M_set, W ξ * |cMask ξ x - cMask ξ y| := by
  let N : ℕ := Fintype.card ↥M_set
  let e : Fin N ≃ ↥M_set := (Fintype.equivFin ↥M_set).symm
  let M : ℝ := ∑ j : Fin N, W (e j).1
  have hW_nn : ∀ j : Fin N, 0 ≤ W (e j).1 := fun j => hW (e j).1 (e j).2
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ => hW_nn j
  have hsum_rew : ∀ x y : X,
      ∑ ξ ∈ M_set, W ξ * |cMask ξ x - cMask ξ y| =
      ∑ j : Fin N, W (e j).1 * |cMask (e j).1 x - cMask (e j).1 y| := by
    intro x y
    rw [← Finset.sum_coe_sort M_set (fun ξ => W ξ * |cMask ξ x - cMask ξ y|)]
    exact (Equiv.sum_comp e (fun ξ : ↥M_set => W ξ.1 * |cMask ξ.1 x - cMask ξ.1 y|)).symm
  by_cases hM0 : M = 0
  · have hWj0 : ∀ j : Fin N, W (e j).1 = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hW_nn i).mp hM0 j (Finset.mem_univ j)
    refine ⟨fun _ => 0, fun x y => ?_⟩
    rw [hsum_rew x y, dist_self]
    symm
    exact Finset.sum_eq_zero fun j _ => by simp [hWj0 j]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    let s : ℕ → ℝ := fun k => ∑ j : Fin N, if (j : ℕ) < k then W (e j).1 / M else 0
    have hs0 : s 0 = 0 := by simp [s]
    have hsN : s N = 1 := by
      have hlt : ∀ j : Fin N, (j : ℕ) < N := fun j => j.isLt
      simp only [s, hlt, ↓reduceIte, ← Finset.sum_div]
      exact div_self hM_pos.ne'
    have hs_step : ∀ j : Fin N, s (j.1 + 1) = s j.1 + W (e j).1 / M := by
      intro j
      have hsplit : ∑ i : Fin N, (if (i : ℕ) < j.1 + 1 then W (e i).1 / M else 0) =
          ∑ i : Fin N, ((if (i : ℕ) < j.1 then W (e i).1 / M else 0) +
            (if i = j then W (e i).1 / M else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (i : ℕ) ≠ j.1 := fun h => hij (Fin.ext h)
          have hiff : (i : ℕ) < j.1 + 1 ↔ (i : ℕ) < j.1 := by omega
          simp [hij, hiff]
      dsimp [s]
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hs_mono : Monotone s := by
      intro a b hab
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hja : (j : ℕ) < a
      · have hjb : (j : ℕ) < b := lt_of_lt_of_le hja hab
        simp [hja, hjb]
      · simp only [hja, ↓reduceIte]
        split_ifs
        · exact div_nonneg (hW_nn j) hM_pos.le
        · exact le_rfl
    have hIco_sub : ∀ j : Fin N, Set.Ico (s j.1) (s (j.1 + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro j t ht
      refine ⟨?_, ?_⟩
      · have h0j : s 0 ≤ s j.1 := hs_mono (Nat.zero_le _)
        linarith [hs0, ht.1]
      · have hjN : s (j.1 + 1) ≤ s N := hs_mono j.isLt
        linarith [hsN, ht.2]
    have hIco_disj : Pairwise fun j1 j2 : Fin N =>
        Disjoint (Set.Ico (s j1.1) (s (j1.1 + 1))) (Set.Ico (s j2.1) (s (j2.1 + 1))) := by
      intro j1 j2 hne
      rw [Set.disjoint_iff]
      intro t ⟨ht1, ht2⟩
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : s (j1.1 + 1) ≤ s j2.1 := hs_mono hlt
        linarith [ht1.2, ht2.1]
      · have hle : s (j2.1 + 1) ≤ s j1.1 := hs_mono hgt
        linarith [ht2.2, ht1.1]
    let f0 : X → ℝ → ℝ := fun x t =>
      ∑ j : Fin N, (Set.Ico (s j.1) (s (j.1 + 1))).indicator (fun _ => M * cMask (e j).1 x) t
    have hmem_ind : ∀ (j : Fin N) (c : ℝ),
        MemLp ((Set.Ico (s j.1) (s (j.1 + 1))).indicator (fun _ => c)) 1 intervalMeasure := by
      intro j c
      refine MeasureTheory.memLp_indicator_const 1 measurableSet_Ico c ?_
      right
      unfold intervalMeasure
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.mpr (hIco_sub j), Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    have hf0_mem : ∀ x : X, MemLp (f0 x) 1 intervalMeasure := by
      intro x
      have h := MeasureTheory.memLp_finsetSum' Finset.univ fun j _ =>
        hmem_ind j (M * cMask (e j).1 x)
      convert h using 1
      ext t
      dsimp [f0]
      rw [Finset.sum_apply]
    let g : X → IntervalL1 := fun x => (hf0_mem x).toLp (f0 x)
    refine ⟨g, fun x y => ?_⟩
    rw [dist_eq_norm, MeasureTheory.L1.norm_eq_integral_norm]
    have hae : ∀ᵐ t ∂intervalMeasure,
        ‖((g x - g y : IntervalL1) : ℝ → ℝ) t‖ =
        ∑ j : Fin N, (Set.Ico (s j.1) (s (j.1 + 1))).indicator
          (fun _ => M * |cMask (e j).1 x - cMask (e j).1 y|) t := by
      have hsub := MeasureTheory.Lp.coeFn_sub (g x) (g y)
      have hx := (hf0_mem x).coeFn_toLp
      have hy := (hf0_mem y).coeFn_toLp
      filter_upwards [hsub, hx, hy] with t ht hxt hyt
      rw [ht, Pi.sub_apply, hxt, hyt, Real.norm_eq_abs]
      by_cases hex : ∃ j0 : Fin N, t ∈ Set.Ico (s j0.1) (s (j0.1 + 1))
      · obtain ⟨j0, hj0⟩ := hex
        have hother : ∀ j : Fin N, j ≠ j0 → t ∉ Set.Ico (s j.1) (s (j.1 + 1)) := by
          intro j hne hj
          exact (Set.disjoint_left.mp (hIco_disj hne)) hj hj0
        have hx0 : f0 x t = M * cMask (e j0).1 x := by
          dsimp [f0]
          rw [Finset.sum_eq_single j0
            (fun j _ hne => Set.indicator_of_notMem (hother j hne) _)
            (fun h => absurd (Finset.mem_univ j0) h)]
          exact Set.indicator_of_mem hj0 _
        have hy0 : f0 y t = M * cMask (e j0).1 y := by
          dsimp [f0]
          rw [Finset.sum_eq_single j0
            (fun j _ hne => Set.indicator_of_notMem (hother j hne) _)
            (fun h => absurd (Finset.mem_univ j0) h)]
          exact Set.indicator_of_mem hj0 _
        have hrhs : (∑ j : Fin N, (Set.Ico (s j.1) (s (j.1 + 1))).indicator
            (fun _ => M * |cMask (e j).1 x - cMask (e j).1 y|) t) =
            M * |cMask (e j0).1 x - cMask (e j0).1 y| := by
          rw [Finset.sum_eq_single j0
            (fun j _ hne => Set.indicator_of_notMem (hother j hne) _)
            (fun h => absurd (Finset.mem_univ j0) h)]
          exact Set.indicator_of_mem hj0 _
        rw [hx0, hy0, hrhs, ← mul_sub, abs_mul, abs_of_pos hM_pos]
      · push Not at hex
        have hx0 : f0 x t = 0 := Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hex j) _
        have hy0 : f0 y t = 0 := Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hex j) _
        have hrhs : (∑ j : Fin N, (Set.Ico (s j.1) (s (j.1 + 1))).indicator
            (fun _ => M * |cMask (e j).1 x - cMask (e j).1 y|) t) = 0 :=
          Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hex j) _
        rw [hx0, hy0, hrhs, sub_zero, abs_zero]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_finsetSum Finset.univ
      fun j _ => MeasureTheory.memLp_one_iff_integrable.mp
        (hmem_ind j (M * |cMask (e j).1 x - cMask (e j).1 y|))]
    rw [hsum_rew x y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
    have hvol : intervalMeasure.real (Set.Ico (s j.1) (s (j.1 + 1))) = W (e j).1 / M := by
      rw [MeasureTheory.measureReal_def]
      unfold intervalMeasure
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.mpr (hIco_sub j), Real.volume_Ico, ENNReal.toReal_ofReal]
      · linarith [hs_step j]
      · have : s j.1 ≤ s (j.1 + 1) := hs_mono (Nat.le_succ _)
        linarith
    rw [hvol]
    have hdiv : (W (e j).1 / M) * (M * |cMask (e j).1 x - cMask (e j).1 y|) =
        W (e j).1 * |cMask (e j).1 x - cMask (e j).1 y| := by
      field_simp [hM_pos.ne']
    exact hdiv

private theorem proof_main :
    ∀ (X : Type) [Fintype X] [MetricSpace X] (α : ℝ),
      0 < α → α < 1 →
      (∃ f : X → IntervalL1, ∀ x y : X, dist (f x) (f y) = dist x y) →
      ∃ g : X → IntervalL1, ∀ x y : X, dist (g x) (g y) = (dist x y) ^ α := by
  intro X _ _ α hα0 hα1 ⟨f, hf⟩
  classical
  obtain ⟨w, hw, hdist⟩ := l1_cut_decomp f hf
  obtain ⟨M_set, W, hW, hschoen⟩ := schoenberg_decomp α hα0 hα1 w hw hdist
  obtain ⟨g, hg⟩ := l1_simple_embed M_set W hW
  exact ⟨g, fun x y => by rw [hg x y, hschoen x y]⟩

end OMA.P_mo_429838

theorem OMA.solution : type_of% @OMA.S_mo_429838.main := OMA.P_mo_429838.proof_main
