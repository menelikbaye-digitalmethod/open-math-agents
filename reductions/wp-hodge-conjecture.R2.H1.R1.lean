import OMAReductions.R_wp_hodge_conjecture_R2
import Mathlib

/-!
Rational Hodge Conjecture — Lefschetz `(1, 1)` Support Step (`OMA.R_wp_hodge_conjecture_R2.H1`):
`k = 0` / curve resolution, finite-vertex algebraic supports, barycentric star-shaped chart cone
Poincaré lemma, and codimension-`1` vs higher-codimension split.

-- Credit: @Hennyrick, @Baseball6438, @AnilAlapati, @matthewalbert-tech

Proves `OMA.R_wp_hodge_conjecture_R2.H1` unconditionally for:
1. all `0`-cycles (`k = 0`) across arbitrary smooth projective dimensions `d` (including all smooth
   projective curves `d = 1`),
2. all `2k`-cycles homologous to `0` in `X` (`∃ b, ChainIn X b ∧ boundary (2 * k) b = c`),
3. all `2k`-cycles carried by a finite subset of `X` across arbitrary `k, d`, and
4. all `2k`-cycles (`1 ≤ k`) carried by a star-shaped holomorphic chart `(U, V, g, h, u₀)` on `X`,
   via an explicit barycentric cone operator `P : Chain r (HSpace n) →ₗ[ℚ] Chain (r + 1) (HSpace n)`
   satisfying `ChainIn X (P c)` and `boundary (2 * k) (P c) = c - P' (boundary (2 * k - 1) c) = c`,
and splits remaining `1 ≤ k` global cycles into codimension-`1` divisors (`H1`, `k + 1 = d`,
classical Lefschetz `(1, 1)` theorem) and higher-codimension supports (`H2`, `k + 2 ≤ d`).
-/

namespace OMA.R_wp_hodge_conjecture_R2_H1_R1

open OMA.S_wp_hodge_conjecture MeasureTheory Set
open scoped BigOperators

private lemma smallSupport_empty (n k : ℕ) : SmallSupport n k ∅ :=
  ⟨OMA.R_wp_hodge_conjecture_R2.projAlg_empty' n,
    fun _ _ => 0,
    fun _ _ hz => False.elim hz⟩

private lemma null_homologous_case {n k : ℕ} {X : Set (HSpace n)}
    (c : Chain (2 * k) (HSpace n))
    (hnull : ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  obtain ⟨b, hbX, hbd⟩ := hnull
  refine ⟨∅, Set.empty_subset X, smallSupport_empty n k,
    0, OMA.R_wp_hodge_conjecture_R2.chainIn_zero' ∅,
    OMA.R_wp_hodge_conjecture_R2.isCycle_zero',
    b, hbX, ?_⟩
  rw [sub_zero]
  exact hbd

private lemma finite_support_case {n k : ℕ} {X : Set (HSpace n)} (hXalg : ProjAlg n X)
    (c : Chain (2 * k) (HSpace n)) (hcC : IsCycle c)
    (hfin : ∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  classical
  obtain ⟨S, hSX, hcS⟩ := hfin
  have hrep : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y := by
    intro y hy
    obtain ⟨_, _, hAlg⟩ := hXalg
    obtain ⟨w, hw, hpw, _⟩ := (hAlg y).mp (hSX (Finset.mem_coe.mpr hy))
    exact ⟨w, hw, hpw⟩
  have hSalg : ProjAlg n (S : Set (HSpace n)) :=
    OMA.R_wp_hodge_conjecture_R2.projAlg_finset S hrep
  choose! r hr0 hrp using hrep
  obtain ⟨v, hv⟩ := OMA.R_wp_hodge_conjecture_R2.exists_dot_ne_zero (S.image r) (by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    exact hr0 y hy)
  refine ⟨(S : Set (HSpace n)), hSX, ⟨hSalg, fun _ => v, ?_⟩, c, hcS, hcC,
    0, OMA.R_wp_hodge_conjecture_R2.chainIn_zero' X, by rw [map_zero, sub_self]⟩
  intro z _ hzS
  refine ⟨0, fun h0 => ?_⟩
  have hy : projPt z ∈ S := Finset.mem_coe.mp hzS
  have hw := hv (r (projPt z)) (Finset.mem_image_of_mem r hy)
  exact hw (OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq
    (hr0 _ hy) (hrp _ hy).symm v h0)

private lemma continuousOn_projPt {n : ℕ} :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [continuousOn_pi]
  intro ij
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (continuous_apply ij.1).continuousOn.mul
      (continuous_star.comp (continuous_apply ij.2)).continuousOn
  · exact continuousOn_finsetSum Finset.univ fun j _ =>
      (continuous_apply j).continuousOn.mul
        (continuous_star.comp (continuous_apply j)).continuousOn
  · intro z hz
    exact OMA.R_wp_hodge_conjecture_R2.normSum_ne_zero' hz

private lemma sum_succ_eq_one_sub {r : ℕ} (t : BarySimplex (r + 1)) :
    (∑ i : Fin (r + 1), t.val i.succ) = 1 - t.val 0 := by
  have hsum : t.val 0 + ∑ i : Fin (r + 1), t.val i.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact t.2.2
  linarith

private lemma one_sub_pos_of_ne_one {r : ℕ} (t : BarySimplex (r + 1)) (ht : t.val 0 ≠ 1) :
    0 < 1 - t.val 0 := by
  have hle : t.val 0 ≤ 1 := _root_.stdSimplex.le_one t 0
  have hlt : t.val 0 < 1 := lt_of_le_of_ne hle ht
  linarith

private lemma tail_mem_stdSimplex {r : ℕ} (t : BarySimplex (r + 1)) (ht : t.val 0 ≠ 1) :
    (fun i : Fin (r + 1) => t.val i.succ / (1 - t.val 0)) ∈
      _root_.stdSimplex ℝ (Fin (r + 1)) := by
  have hpos : 0 < 1 - t.val 0 := one_sub_pos_of_ne_one t ht
  refine ⟨fun i => div_nonneg (t.2.1 i.succ) hpos.le, ?_⟩
  rw [← Finset.sum_div, sum_succ_eq_one_sub t, div_self hpos.ne']

private lemma continuous_cone_map {d r : ℕ} (u₀ : HChartSpace d)
    (σ : C(BarySimplex r, HChartSpace d)) (b₀ : BarySimplex r) :
    Continuous (fun t : BarySimplex (r + 1) =>
      t.val 0 • u₀ + (1 - t.val 0) •
        σ (if h1 : t.val 0 = 1 then b₀ else ⟨fun i => t.val i.succ / (1 - t.val 0),
          tail_mem_stdSimplex t h1⟩)) := by
  let tailFn : BarySimplex (r + 1) → BarySimplex r := fun t =>
    if h1 : t.val 0 = 1 then b₀
    else ⟨fun i => t.val i.succ / (1 - t.val 0), tail_mem_stdSimplex t h1⟩
  let F : BarySimplex (r + 1) → HChartSpace d :=
    fun t => t.val 0 • u₀ + (1 - t.val 0) • σ (tailFn t)
  change Continuous F
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀.val 0 = 1
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hFt₀ : F t₀ = u₀ := by
      dsimp only [F]
      rw [ht₀, one_smul, sub_self, zero_smul, add_zero]
    have hdiff : ∀ t : BarySimplex (r + 1),
        F t - u₀ = (1 - t.val 0) • (σ (tailFn t) - u₀) := by
      intro t
      funext j
      simp only [F, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      push_cast
      ring
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (σ.continuous.sub continuous_const).continuousOn
    have hbound : ∀ t : BarySimplex (r + 1), ‖F t - F t₀‖ ≤ (1 - t.val 0) * M := by
      intro t
      have h1_nn : 0 ≤ 1 - t.val 0 := sub_nonneg.mpr (_root_.stdSimplex.le_one t 0)
      rw [hFt₀, hdiff t, norm_smul, Real.norm_of_nonneg h1_nn]
      exact mul_le_mul_of_nonneg_left (hM (tailFn t) (Set.mem_univ _)) h1_nn
    have hcont_ub : Continuous (fun t : BarySimplex (r + 1) => (1 - t.val 0) * M) :=
      (continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)).mul continuous_const
    have htend_ub : Filter.Tendsto (fun t : BarySimplex (r + 1) => (1 - t.val 0) * M)
        (nhds t₀) (nhds 0) := by
      simpa [ht₀] using (hcont_ub.continuousAt (x := t₀)).tendsto
    exact squeeze_zero (fun t => norm_nonneg _) hbound htend_ub
  · have htail_cont : ContinuousAt tailFn t₀ := by
      rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
      let G : BarySimplex (r + 1) → (Fin (r + 1) → ℝ) :=
        fun t i => t.val i.succ / (1 - t.val 0)
      have hG_cont : ContinuousAt G t₀ := by
        rw [continuousAt_pi]
        intro i
        refine ContinuousAt.div ?_ ?_ (sub_ne_zero.mpr (Ne.symm ht₀))
        · exact ((continuous_apply i.succ).comp continuous_subtype_val).continuousAt
        · exact continuousAt_const.sub
            ((continuous_apply 0).comp continuous_subtype_val).continuousAt
      have hW_open : IsOpen {t : BarySimplex (r + 1) | t.val 0 ≠ 1} :=
        isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
      have heq : G =ᶠ[nhds t₀] (Subtype.val ∘ tailFn) := by
        refine Filter.eventuallyEq_of_mem (hW_open.mem_nhds ht₀) fun t ht => ?_
        change G t = (tailFn t).val
        dsimp only [tailFn]
        rw [dif_neg ht]
      exact hG_cont.congr heq
    have hc0 : ContinuousAt (fun t : BarySimplex (r + 1) => t.val 0) t₀ :=
      ((continuous_apply 0).comp continuous_subtype_val).continuousAt
    exact (hc0.smul continuousAt_const).add
      ((continuousAt_const.sub hc0).smul (σ.continuous.continuousAt.comp htail_cont))

private lemma stdSimplex_map_inj_apply {a b : ℕ} {f : Fin a → Fin b}
    (hf : Function.Injective f) (x : _root_.stdSimplex ℝ (Fin a)) (i : Fin a) :
    (_root_.stdSimplex.map f x).val (f i) = x.val i := by
  change (_root_.stdSimplex.map f x) (f i) = x i
  rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have himem : i ∈ Finset.univ.filter (fun z : Fin a => f z = f i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  exact Finset.sum_eq_single i
    (fun j hj hji => absurd (hf (Finset.mem_filter.mp hj).2) hji)
    (fun hi => absurd himem hi)

private lemma stdSimplex_map_miss_apply {a b : ℕ} (f : Fin a → Fin b)
    (x : _root_.stdSimplex ℝ (Fin a)) (y : Fin b) (hy : ∀ i : Fin a, f i ≠ y) :
    (_root_.stdSimplex.map f x).val y = 0 := by
  change (_root_.stdSimplex.map f x) y = 0
  rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.mp hi).2 (hy i)

private lemma map_succAbove_zero_coords {r : ℕ} (x : BarySimplex r) :
    (_root_.stdSimplex.map (0 : Fin (r + 2)).succAbove x).val 0 = 0 ∧
      ∀ j : Fin (r + 1),
        (_root_.stdSimplex.map (0 : Fin (r + 2)).succAbove x).val j.succ = x.val j := by
  constructor
  · exact stdSimplex_map_miss_apply _ x 0 (Fin.succAbove_ne 0)
  · intro j
    have hj : (0 : Fin (r + 2)).succAbove j = j.succ := congrFun Fin.succAbove_zero j
    rw [← hj]
    exact stdSimplex_map_inj_apply Fin.succAbove_right_injective x j

private lemma map_succAbove_succ_coords {q : ℕ} (p : Fin (q + 2)) (x : BarySimplex (q + 1)) :
    (_root_.stdSimplex.map p.succ.succAbove x).val 0 = x.val 0 ∧
      (_root_.stdSimplex.map p.succ.succAbove x).val p.succ = 0 ∧
      ∀ m : Fin (q + 1),
        (_root_.stdSimplex.map p.succ.succAbove x).val (p.succAbove m).succ = x.val m.succ := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : p.succ.succAbove 0 = 0 := Fin.succ_succAbove_zero p
    rw [← h0]
    exact stdSimplex_map_inj_apply Fin.succAbove_right_injective x 0
  · exact stdSimplex_map_miss_apply _ x p.succ (Fin.succAbove_ne p.succ)
  · intro m
    have hm : p.succ.succAbove m.succ = (p.succAbove m).succ := Fin.succ_succAbove_succ p m
    rw [← hm]
    exact stdSimplex_map_inj_apply Fin.succAbove_right_injective x m.succ

private lemma tail_map_succAbove_succ_eq {q : ℕ} (p : Fin (q + 2))
    (x : BarySimplex (q + 1)) (hx : x.val 0 ≠ 1) :
    let t := _root_.stdSimplex.map p.succ.succAbove x
    have ht : t.val 0 ≠ 1 := (map_succAbove_succ_coords p x).1.symm ▸ hx
    (⟨fun j : Fin (q + 2) => t.val j.succ / (1 - t.val 0), tail_mem_stdSimplex t ht⟩ :
        BarySimplex (q + 1)) =
      _root_.stdSimplex.map p.succAbove
        ⟨fun m : Fin (q + 1) => x.val m.succ / (1 - x.val 0), tail_mem_stdSimplex x hx⟩ := by
  intro t ht
  obtain ⟨ht0, htp, htm⟩ := map_succAbove_succ_coords p x
  apply Subtype.ext
  funext j
  by_cases hjp : j = p
  · subst hjp
    change t.val j.succ / (1 - t.val 0) = (_root_.stdSimplex.map j.succAbove _).val j
    rw [htp, zero_div, stdSimplex_map_miss_apply _ _ j (Fin.succAbove_ne j)]
  · let emb : Fin (q + 1) → {z : Fin (q + 2) // z ≠ p} :=
      fun m => ⟨p.succAbove m, Fin.succAbove_ne p m⟩
    have hemb_inj : Function.Injective emb :=
      fun a b hab => Fin.succAbove_right_injective (congrArg Subtype.val hab)
    have hcard_ne : Fintype.card {z : Fin (q + 2) // z ≠ p} = q + 1 := by
      simp [Fintype.card_subtype, Finset.filter_ne']
    have hemb_bij : Function.Bijective emb :=
      (Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, by simp [hcard_ne]⟩
    obtain ⟨m, hm⟩ := hemb_bij.2 ⟨j, hjp⟩
    have hmj : p.succAbove m = j := congrArg Subtype.val hm
    subst hmj
    change t.val (p.succAbove m).succ / (1 - t.val 0) =
      (_root_.stdSimplex.map p.succAbove _).val (p.succAbove m)
    rw [htm m, ht0, stdSimplex_map_inj_apply Fin.succAbove_right_injective _ m]

private lemma chainIn_finset_sum {r : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {α : Type*} (S : Finset α) (f : α → Chain r E)
    (hf : ∀ a ∈ S, ChainIn X (f a)) : ChainIn X (∑ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact OMA.R_wp_hodge_conjecture_R2.chainIn_zero' X
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact OMA.R_wp_hodge_conjecture_R2.chainIn_add
      (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma chart_cone_aux {n d q : ℕ} {X V : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {h : HSpace n → HChartSpace d}
    {u₀ : HChartSpace d}
    (hg : HolLiftInto X U g) (hstar : StarConvex ℝ u₀ U)
    (himg : (fun u => projPt (g u)) '' U = X ∩ V)
    (hcont_h : ContinuousOn h (X ∩ V)) (hret : ∀ u ∈ U, h (projPt (g u)) = u)
    (c : Chain (q + 1) (HSpace n)) (hcXV : ChainIn (X ∩ V) c) (hbd0 : boundary q c = 0) :
    ∃ b : Chain (q + 2) (HSpace n), ChainIn X b ∧ boundary (q + 1) b = c := by
  classical
  have h_mem_U : ∀ x ∈ X ∩ V, h x ∈ U := by
    intro x hx
    rw [← himg] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [hret u hu]
    exact hu
  have h_right_inv : ∀ x ∈ X ∩ V, projPt (g (h x)) = x := by
    intro x hx
    rw [← himg] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [hret u hu]
  have h_proj_cont : ContinuousOn (fun u => projPt (g u)) U :=
    continuousOn_projPt.comp (hg.2.1.restrictScalars ℝ).continuousOn
      (fun u hu => (hg.2.2 u hu).1)
  let bPt : ∀ r : ℕ, BarySimplex r :=
    fun r => ⟨Pi.single 0 1, _root_.single_mem_stdSimplex ℝ (0 : Fin (r + 1))⟩
  let liftS : ∀ {r : ℕ} (s : Simplex r (HSpace n)),
      (∀ y, s y ∈ X ∩ V) → C(BarySimplex r, HChartSpace d) :=
    fun {_} s hs => ⟨fun y => h (s y), hcont_h.comp_continuous s.continuous hs⟩
  let coneU : ∀ {r : ℕ}, C(BarySimplex r, HChartSpace d) →
      C(BarySimplex (r + 1), HChartSpace d) :=
    fun {r} σ =>
      ⟨fun t => t.val 0 • u₀ + (1 - t.val 0) •
        σ (if h1 : t.val 0 = 1 then bPt r
           else ⟨fun i => t.val i.succ / (1 - t.val 0), tail_mem_stdSimplex t h1⟩),
       continuous_cone_map u₀ σ (bPt r)⟩
  have hconeU_mem : ∀ {r : ℕ} (σ : C(BarySimplex r, HChartSpace d)),
      (∀ y, σ y ∈ U) → ∀ t, coneU σ t ∈ U := by
    intro r σ hσ t
    exact hstar (hσ _) (t.2.1 0) (sub_nonneg.mpr (_root_.stdSimplex.le_one t 0))
      (add_sub_cancel _ _)
  let coneS : ∀ {r : ℕ} (s : Simplex r (HSpace n)),
      (∀ y, s y ∈ X ∩ V) → Simplex (r + 1) (HSpace n) :=
    fun {_} s hs =>
      ⟨fun t => projPt (g (coneU (liftS s hs) t)),
       h_proj_cont.comp_continuous (coneU (liftS s hs)).continuous
         (hconeU_mem (liftS s hs) (fun y => h_mem_U (s y) (hs y)))⟩
  let P : ∀ r : ℕ, Chain r (HSpace n) →ₗ[ℚ] Chain (r + 1) (HSpace n) :=
    fun r => Finsupp.linearCombination ℚ (fun s : Simplex r (HSpace n) =>
      if hs : ∀ y : BarySimplex r, s y ∈ X ∩ V then
        Finsupp.single (coneS s hs) (1 : ℚ)
      else 0)
  have hface0 : ∀ (s : Simplex (q + 1) (HSpace n)) (hs : ∀ y, s y ∈ X ∩ V),
      simplexFace (coneS s hs) 0 = s := by
    intro s hs
    apply ContinuousMap.ext
    intro x
    let t := _root_.stdSimplex.map (0 : Fin (q + 3)).succAbove x
    obtain ⟨ht0, htsucc⟩ := map_succAbove_zero_coords x
    have ht_ne1 : t.val 0 ≠ 1 := by
      change (_root_.stdSimplex.map (0 : Fin (q + 3)).succAbove x).val 0 ≠ 1
      rw [ht0]
      norm_num
    have htail_eq : (⟨fun j => t.val j.succ / (1 - t.val 0),
        tail_mem_stdSimplex t ht_ne1⟩ : BarySimplex (q + 1)) = x := by
      apply Subtype.ext
      funext j
      change (_root_.stdSimplex.map (0 : Fin (q + 3)).succAbove x).val j.succ /
        (1 - (_root_.stdSimplex.map (0 : Fin (q + 3)).succAbove x).val 0) = x.val j
      rw [htsucc j, ht0, sub_zero, div_one]
    change projPt (g (t.val 0 • u₀ + (1 - t.val 0) •
      h (s (if h1 : t.val 0 = 1 then bPt (q + 1)
            else ⟨fun j => t.val j.succ / (1 - t.val 0), tail_mem_stdSimplex t h1⟩)))) = s x
    rw [dif_neg ht_ne1, htail_eq]
    have ht0' : t.val 0 = 0 := ht0
    rw [ht0', zero_smul, sub_zero, one_smul, zero_add]
    exact h_right_inv (s x) (hs x)
  have hface_succ : ∀ (s : Simplex (q + 1) (HSpace n)) (hs : ∀ y, s y ∈ X ∩ V)
      (p : Fin (q + 2)),
      simplexFace (coneS s hs) p.succ =
        coneS (simplexFace s p) (fun z => hs (_root_.stdSimplex.map p.succAbove z)) := by
    intro s hs p
    apply ContinuousMap.ext
    intro x
    let t := _root_.stdSimplex.map p.succ.succAbove x
    have ht0 : t.val 0 = x.val 0 := (map_succAbove_succ_coords p x).1
    change projPt (g (t.val 0 • u₀ + (1 - t.val 0) •
      h (s (if h1 : t.val 0 = 1 then bPt (q + 1)
            else ⟨fun j => t.val j.succ / (1 - t.val 0), tail_mem_stdSimplex t h1⟩)))) =
      projPt (g (x.val 0 • u₀ + (1 - x.val 0) •
        h (simplexFace s p (if h1 : x.val 0 = 1 then bPt q
            else ⟨fun m => x.val m.succ / (1 - x.val 0), tail_mem_stdSimplex x h1⟩))))
    by_cases hx1 : x.val 0 = 1
    · have ht1 : t.val 0 = 1 := ht0.trans hx1
      rw [dif_pos ht1, dif_pos hx1, ht1, hx1, sub_self, zero_smul, zero_smul]
    · have ht1 : t.val 0 ≠ 1 := ht0 ▸ hx1
      rw [dif_neg ht1, dif_neg hx1, tail_map_succAbove_succ_eq p x hx1, ht0]
      rfl
  have hbd_single : ∀ (s : Simplex (q + 1) (HSpace n)) (hs : ∀ y, s y ∈ X ∩ V),
      boundary (q + 1) (P (q + 1) (Finsupp.single s 1)) =
        Finsupp.single s 1 - P q (boundary q (Finsupp.single s 1)) := by
    intro s hs
    have hPs : P (q + 1) (Finsupp.single s 1) = Finsupp.single (coneS s hs) 1 := by
      dsimp only [P]
      rw [Finsupp.linearCombination_single, one_smul, dif_pos hs]
    rw [hPs]
    unfold boundary
    rw [Finsupp.linearCombination_single, one_smul,
      Finsupp.linearCombination_single, one_smul, map_sum,
      Fin.sum_univ_succ, hface0 s hs, Fin.val_zero, pow_zero]
    have hsum_eq :
        (∑ p : Fin (q + 2),
          Finsupp.single (simplexFace (coneS s hs) p.succ) ((-1 : ℚ) ^ (p.succ).val)) =
        - ∑ p : Fin (q + 2),
          P q (Finsupp.single (simplexFace s p) ((-1 : ℚ) ^ p.val)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hs_p : ∀ z : BarySimplex q, simplexFace s p z ∈ X ∩ V :=
        fun z => hs (_root_.stdSimplex.map p.succAbove z)
      have hPq : P q (Finsupp.single (simplexFace s p) ((-1 : ℚ) ^ p.val)) =
          Finsupp.single (coneS (simplexFace s p) hs_p) ((-1 : ℚ) ^ p.val) := by
        dsimp only [P]
        rw [Finsupp.linearCombination_single, dif_pos hs_p, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      rw [hPq, hface_succ s hs p, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]
    rw [hsum_eq, ← sub_eq_add_neg]
  have hc_decomp : (∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ)) = c := by
    conv_rhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨P (q + 1) c, ?_, ?_⟩
  · rw [← hc_decomp, map_sum]
    refine chainIn_finset_sum c.support _ fun s hs_mem => ?_
    have hs : ∀ y, s y ∈ X ∩ V := hcXV s (Finsupp.mem_support_iff.mp hs_mem)
    rw [map_smul]
    have hPs : P (q + 1) (Finsupp.single s 1) = Finsupp.single (coneS s hs) 1 := by
      dsimp only [P]
      rw [Finsupp.linearCombination_single, one_smul, dif_pos hs]
    rw [hPs, Finsupp.smul_single, smul_eq_mul, mul_one]
    intro s' hs'_ne t
    by_cases heq : coneS s hs = s'
    · subst heq
      exact (hg.2.2 _ (hconeU_mem (liftS s hs) (fun y => h_mem_U (s y) (hs y)) t)).2
    · rw [Finsupp.single_apply, if_neg heq] at hs'_ne
      exact absurd rfl hs'_ne
  · conv_lhs => rw [← hc_decomp]
    rw [map_sum, map_sum]
    have hcongr : ∀ s ∈ c.support,
        boundary (q + 1) (P (q + 1) (c s • Finsupp.single s 1)) =
          c s • Finsupp.single s 1 - P q (boundary q (c s • Finsupp.single s 1)) := by
      intro s hs_mem
      have hs : ∀ y, s y ∈ X ∩ V := hcXV s (Finsupp.mem_support_iff.mp hs_mem)
      rw [map_smul, map_smul, hbd_single s hs, smul_sub, map_smul, map_smul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, hc_decomp,
      ← map_sum, ← map_sum, hc_decomp, hbd0, map_zero, sub_zero]

private lemma chart_cone_poincare {n d k : ℕ} (hk1 : 1 ≤ k) {X : Set (HSpace n)}
    (c : Chain (2 * k) (HSpace n)) (hcC : IsCycle c)
    (hchart : ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) :
    ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c := by
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
  obtain ⟨U, V, g, h, u₀, hg, _hu₀, hstar, himg, hcont_h, hret, hcXV⟩ := hchart
  exact chart_cone_aux (q := 2 * k₀ + 1) hg hstar himg hcont_h hret c hcXV hcC

/-- Lefschetz `(1, 1)` divisor case (`k + 1 = d`, `1 ≤ k`) for global non-null-homologous Hodge cycles not supported on a finite vertex set or single star-shaped holomorphic chart. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 1 = d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- Lefschetz `(1, 1)` higher-codimension support case (`k + 2 ≤ d`, `1 ≤ k`) for global non-null-homologous Hodge cycles not supported on a finite vertex set or single star-shaped holomorphic chart. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2.H1 := by
  intro h1 h2 n d X hX k hkd c hcX hcS hcC hper hsupp
  by_cases hk0 : k = 0
  · subst hk0
    exact OMA.R_wp_hodge_conjecture_R2.zero_case n d X hX c hcX hcS
  · have hk1 : 1 ≤ k := by omega
    by_cases hfin : ∃ S : Finset (HSpace n),
        (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c
    · exact finite_support_case hX.1 c hcC hfin
    · by_cases hnull : ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c
      · exact null_homologous_case c hnull
      · by_cases hchart : ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
            (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
            (u₀ : HChartSpace d),
            HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
            (fun u => projPt (g u)) '' U = X ∩ V ∧
            ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
            ChainIn (X ∩ V) c
        · exact null_homologous_case c (chart_cone_poincare hk1 c hcC hchart)
        · by_cases hk_div : k + 1 = d
          · exact h1 n d X hX k hk1 hk_div c hcX hcS hcC hper hfin hnull hchart hsupp
          · exact h2 n d X hX k hk1 (by omega) c hcX hcS hcC hper hfin hnull hchart hsupp

end OMA.R_wp_hodge_conjecture_R2_H1_R1
