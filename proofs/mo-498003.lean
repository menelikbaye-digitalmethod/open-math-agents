import OMAStatements.S_mo_498003

open Filter Function Set
open scoped BigOperators Topology ZeroAtInfty

namespace OMA.S_mo_498003

noncomputable section

private abbrev Word := Σ n : ℕ, Fin n → Bool
private abbrev Branch := ℕ → Bool
private inductive Coordinate
  | left : Word → Coordinate
  | right : Word → Coordinate
  | branch : Branch → Coordinate

local instance : TopologicalSpace Coordinate := ⊥
local instance : DiscreteTopology Coordinate := ⟨rfl⟩
local instance : DecidableEq Coordinate := Classical.decEq _

private abbrev V := C₀(Coordinate, ℚ_[2])

private def word (n : ℕ) (b : Branch) : Word :=
  ⟨n, fun i => b i⟩

private def indicator (w : Word) (b : Branch) : ℚ_[2] := by
  classical
  exact if word w.1 b = w then 1 else 0

private theorem indicator_le (w : Word) (b : Branch) : ‖indicator w b‖ ≤ 1 := by
  classical
  unfold indicator
  split
  · simp
  · simp

private theorem eval_le (x : V) (u : Coordinate) : ‖x u‖ ≤ ‖x‖ :=
  x.toBCF.norm_coe_le_norm u

private theorem cofinite_zero (x : V) : Tendsto x cofinite (𝓝 0) := by
  simpa only [cocompact_eq_cofinite] using zero_at_infty x

private theorem weighted_summable {ι : Type*} {f g : ι → ℚ_[2]}
    (hf : Tendsto f cofinite (𝓝 0)) {C : ℝ} (hg : ∀ i, ‖g i‖ ≤ C) :
    Summable (fun i => f i * g i) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_zero_iff_norm_tendsto_zero.mp hf).mul_const C
  rw [zero_mul] at h
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) h
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg i) (norm_nonneg _)

private theorem series_le {ι : Type*} {f : ι → ℚ_[2]} (h : Summable f)
    {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i, ‖f i‖ ≤ r) : ‖∑' i, f i‖ ≤ r := by
  classical
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) atTop (𝓝 (∑' i, f i)) :=
    h.hasSum
  apply le_of_tendsto' ht.norm
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans (max_le (hf i) ih)

private def point (u : Coordinate) : V := by
  refine ⟨⟨fun v => if v = u then 1 else 0, continuous_of_discreteTopology⟩, ?_⟩
  rw [cocompact_eq_cofinite]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cofinite_ne u] with v hv
  simp [hv]

@[simp]
private theorem point_apply (u v : Coordinate) :
    point u v = (if v = u then 1 else 0 : ℚ_[2]) := rfl

private theorem point_norm_le (u : Coordinate) : ‖point u‖ ≤ 1 := by
  classical
  change ‖(point u).toBCF‖ ≤ 1
  apply (BoundedContinuousFunction.norm_le zero_le_one).2
  intro v
  change ‖point u v‖ ≤ 1
  rw [point_apply]
  split
  · simp
  · simp

private theorem branch_summable (w : Word) (x : V) :
    Summable (fun b => x (.branch b) * indicator w b) :=
  weighted_summable ((cofinite_zero x).comp
    (show Injective Coordinate.branch from fun _ _ h => Coordinate.branch.inj h).tendsto_cofinite)
    (indicator_le w)

private def branches (w : Word) (x : V) : ℚ_[2] :=
  ∑' b, x (.branch b) * indicator w b

private theorem branches_le (w : Word) (x : V) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ b, ‖x (.branch b)‖ ≤ r) : ‖branches w x‖ ≤ r := by
  apply series_le (branch_summable w x) hr
  intro b
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (indicator_le w b) (norm_nonneg _)).trans
    (by simpa using h b)

private def rowValue (w : Word) (x : V) : ℚ_[2] :=
  x (.right w) + branches w x

private theorem rowValue_le (w : Word) (x : V) : ‖rowValue w x‖ ≤ ‖x‖ :=
  (Padic.nonarchimedean _ _).trans
    (max_le (eval_le x _) (branches_le w x (norm_nonneg _) (fun _ => eval_le x _)))

private theorem rowValue_add (w : Word) (x y : V) :
    rowValue w (x + y) = rowValue w x + rowValue w y := by
  simp only [rowValue, branches, ZeroAtInftyContinuousMap.add_apply, add_mul]
  rw [(branch_summable w x).tsum_add (branch_summable w y)]
  abel

private theorem rowValue_smul (w : Word) (a : ℚ_[2]) (x : V) :
    rowValue w (a • x) = a * rowValue w x := by
  simp only [rowValue, branches, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul,
    mul_assoc, tsum_mul_left, mul_add]

private theorem cross_summable (x y : V) :
    Summable (fun w => x (.left w) * rowValue w y) :=
  weighted_summable ((cofinite_zero x).comp
    (show Injective Coordinate.left from fun _ _ h => Coordinate.left.inj h).tendsto_cofinite)
    (fun w => rowValue_le w y)

private def cross (x y : V) : ℚ_[2] :=
  ∑' w, x (.left w) * rowValue w y

private theorem cross_le (x y : V) : ‖cross x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply series_le (cross_summable x y) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [norm_mul]
  exact mul_le_mul (eval_le x _) (rowValue_le w y) (norm_nonneg _) (norm_nonneg _)

private theorem cross_add_left (x y z : V) : cross (x + y) z = cross x z + cross y z := by
  simp only [cross, ZeroAtInftyContinuousMap.add_apply, add_mul]
  exact (cross_summable x z).tsum_add (cross_summable y z)

private theorem cross_add_right (x y z : V) : cross x (y + z) = cross x y + cross x z := by
  simp only [cross, rowValue_add, mul_add]
  exact (cross_summable x y).tsum_add (cross_summable x z)

private theorem cross_smul_left (a : ℚ_[2]) (x y : V) : cross (a • x) y = a * cross x y := by
  simp only [cross, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

private theorem cross_smul_right (a : ℚ_[2]) (x y : V) : cross x (a • y) = a * cross x y := by
  simp only [cross, rowValue_smul, ← tsum_mul_left]
  exact tsum_congr fun w => mul_left_comm (x (.left w)) a _

private def form : V →ₗ[ℚ_[2]] V →ₗ[ℚ_[2]] ℚ_[2] where
  toFun x :=
    { toFun := fun y => cross x y + cross y x
      map_add' := fun y z => by rw [cross_add_right, cross_add_left]; abel
      map_smul' := fun a y => by
        change cross x (a • y) + cross (a • y) x = a * (cross x y + cross y x)
        rw [cross_smul_right, cross_smul_left, mul_add] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change cross (x + y) z + cross z (x + y) = (cross x z + cross z x) + (cross y z + cross z y)
    rw [cross_add_left, cross_add_right]
    abel
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    change cross (a • x) y + cross y (a • x) = a * (cross x y + cross y x)
    rw [cross_smul_left, cross_smul_right, mul_add]

private theorem form_symm (x y : V) : form x y = form y x := add_comm _ _

private theorem form_le (x y : V) : ‖form x y‖ ≤ ‖x‖ * ‖y‖ := by
  exact (Padic.nonarchimedean _ _).trans
    (max_le (cross_le x y) (by simpa only [mul_comm] using cross_le y x))

private theorem form_left (w : Word) (x : V) : form (point (.left w)) x = rowValue w x := by
  classical
  change cross (point (.left w)) x + cross x (point (.left w)) = rowValue w x
  have hz (v : Word) : rowValue v (point (.left w)) = 0 := by
    simp [rowValue, branches]
  have hs : cross (point (.left w)) x = rowValue w x := by
    unfold cross
    rw [tsum_eq_single w]
    · simp
    · intro v hv
      simp [hv]
  rw [hs]
  simp [cross, hz]

private theorem form_right (w : Word) (x : V) : form x (point (.right w)) = x (.left w) := by
  classical
  change cross x (point (.right w)) + cross (point (.right w)) x = x (.left w)
  have hs : cross x (point (.right w)) = x (.left w) := by
    unfold cross
    rw [tsum_eq_single w]
    · simp [rowValue, branches]
    · intro v hv
      simp [rowValue, branches, hv]
  rw [hs]
  simp [cross]

private theorem indicator_eventually_zero (b c : Branch) (h : c ≠ b) :
    ∀ᶠ n in atTop, indicator (word n b) c = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ b k := by
    by_contra! hh
    exact h (funext hh)
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  unfold indicator
  apply if_neg
  intro heq
  have he : (fun i : Fin n => c i) = (fun i : Fin n => b i) := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  exact hk (congrFun he ⟨k, by omega⟩)

private theorem branches_tendsto (x : V) (b : Branch) :
    Tendsto (fun n => branches (word n b) x) atTop (𝓝 (x (.branch b))) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := Metric.tendsto_nhds.mp
    ((cofinite_zero x).comp
      (show Injective Coordinate.branch from fun _ _ h => Coordinate.branch.inj h).tendsto_cofinite)
    (ε / 2) (half_pos hε)
  have hfinite : {c : Branch | ¬ ‖x (.branch c)‖ < ε / 2}.Finite := by
    apply eventually_cofinite.mp
    simpa only [Function.comp_apply, dist_zero_right] using hsmall
  -- A sufficiently long word excludes every other branch with a large coefficient.
  let s := hfinite.toFinset.erase b
  have hvanish : ∀ᶠ n in atTop, ∀ c ∈ s, indicator (word n b) c = 0 := by
    refine (eventually_all_finset s).2 fun c hc => indicator_eventually_zero b c ?_
    exact (Finset.mem_erase.mp hc).1
  filter_upwards [hvanish] with n hn
  let f : Branch → ℚ_[2] := fun c => x (.branch c) * indicator (word n b) c
  let g : Branch → ℚ_[2] := fun c => if c = b then x (.branch b) else 0
  have hg : HasSum g (x (.branch b)) := hasSum_ite_eq b _
  have hf : Summable f := branch_summable (word n b) x
  have hdiff : ‖∑' c, (f c - g c)‖ ≤ ε / 2 := by
    apply series_le (hf.sub hg.summable) (le_of_lt (half_pos hε))
    intro c
    by_cases hc : c = b
    · subst c
      simp [f, g, indicator, word, le_of_lt (half_pos hε)]
    · by_cases hs : c ∈ s
      · simp [f, g, hc, hn c hs, le_of_lt (half_pos hε)]
      · have hlt : ‖x (.branch c)‖ < ε / 2 := by
          by_contra hnlt
          exact hs (Finset.mem_erase.mpr ⟨hc, hfinite.mem_toFinset.mpr hnlt⟩)
        simp only [f, g, if_neg hc, sub_zero, norm_mul]
        exact (mul_le_mul_of_nonneg_left (indicator_le _ _) (norm_nonneg _)).trans
          (by simpa using hlt.le)
  rw [hf.tsum_sub hg.summable, hg.tsum_eq] at hdiff
  exact (show dist (branches (word n b) x) (x (.branch b)) ≤ ε / 2 by
    simpa only [dist_eq_norm, branches, f] using hdiff).trans_lt (half_lt_self hε)

private theorem right_le_of_rows (x : V) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w, ‖rowValue w x‖ ≤ r) :
    (∀ b, ‖x (.branch b)‖ ≤ r) ∧ (∀ w, ‖x (.right w)‖ ≤ r) := by
  have hb (b : Branch) : ‖x (.branch b)‖ ≤ r := by
    have hinj : Injective (fun n => Coordinate.right (word n b)) := by
      intro m n he
      exact congrArg (fun w : Word => w.1) (Coordinate.right.inj he)
    have hzero : Tendsto (fun n => x (.right (word n b))) atTop (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      exact (cofinite_zero x).comp hinj.tendsto_cofinite
    have hlim : Tendsto (fun n => rowValue (word n b) x) atTop (𝓝 (x (.branch b))) := by
      simpa only [rowValue, zero_add] using hzero.add (branches_tendsto x b)
    exact le_of_tendsto' hlim.norm (fun n => h (word n b))
  refine ⟨hb, fun w => ?_⟩
  have he : x (.right w) = rowValue w x + -branches w x := by simp [rowValue]
  rw [he]
  exact (Padic.nonarchimedean _ _).trans (max_le (h w) (by
    simpa only [norm_neg] using branches_le w x hr hb))

private theorem form_norm (x : V) :
    sSup ((fun y => ‖form x y‖) '' {y | ‖y‖ ≤ 1}) = ‖x‖ := by
  let S := (fun y => ‖form x y‖) '' {y | ‖y‖ ≤ 1}
  have hu : ∀ r ∈ S, r ≤ ‖x‖ := by
    rintro _ ⟨y, hy, rfl⟩
    exact (form_le x y).trans (by simpa using mul_le_mul_of_nonneg_left hy (norm_nonneg x))
  have hb : BddAbove S := ⟨‖x‖, hu⟩
  have hzero : 0 ∈ S := ⟨0, by simp, by simp⟩
  have hp (u : Coordinate) : ‖form x (point u)‖ ≤ sSup S :=
    le_csSup hb ⟨point u, point_norm_le u, rfl⟩
  have hr : 0 ≤ sSup S := le_csSup hb hzero
  have hright := right_le_of_rows x hr fun w => by
    rw [← form_left, form_symm]
    exact hp (.left w)
  apply le_antisymm (csSup_le ⟨0, hzero⟩ hu)
  change ‖x.toBCF‖ ≤ sSup S
  apply (BoundedContinuousFunction.norm_le hr).2
  intro u
  change ‖x u‖ ≤ sSup S
  cases u with
  | left w =>
    rw [← form_right]
    exact hp (.right w)
  | right w => exact hright.2 w
  | branch b => exact hright.1 b

private theorem no_expansion {ι : Type} (e : ι → V)
    (hortho : ∀ i j, i ≠ j → form (e i) (e j) = 0)
    (h : ∀ x, ∃ a : ι → ℚ_[2], HasSum (fun i => a i • e i) x) : False := by
  classical
  choose a ha using fun w : Word => h (point (.left w))
  -- A countable set of basis indices suffices for the left coordinate vectors.
  let S := ⋃ w : Word, support (fun i => a w i • e i)
  have hS : S.Countable := countable_iUnion fun w => (ha w).summable.countable_support
  have hz (i : ι) (hi : i ∉ S) (w : Word) : rowValue w (e i) = 0 := by
    let L := (form (e i)).mkContinuous ‖e i‖ (form_le (e i))
    have ht := (ha w).map L L.continuous
    have he : (fun j => L (a w j • e j)) = fun _ => 0 := by
      funext j
      by_cases hj : j = i
      · subst j
        have hn : a w i • e i = 0 := by
          by_contra hne
          exact hi (mem_iUnion.mpr ⟨w, hne⟩)
        rw [hn, map_zero]
      · change form (e i) (a w j • e j) = 0
        rw [map_smul, hortho _ _ (Ne.symm hj), smul_zero]
    have ht' : HasSum (fun _ : ι => (0 : ℚ_[2])) (form (e i) (point (.left w))) := by
      change HasSum (fun j => L (a w j • e j)) (L (point (.left w))) at ht
      rwa [he] at ht
    rw [← form_left, form_symm]
    exact ht'.unique hasSum_zero
  let T : Set Branch := ⋃ i : S, support (fun b => e i.val (.branch b))
  have hT : T.Countable := by
    let _ : Countable S := hS.to_subtype
    refine countable_iUnion fun i => ?_
    apply Summable.countable_support
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    exact (cofinite_zero (e i.val)).comp
      (show Injective Coordinate.branch from fun _ _ h => Coordinate.branch.inj h).tendsto_cofinite
  have hnot : ¬ Countable Branch := by
    intro hc
    let _ : Countable Branch := hc
    obtain ⟨f, hf⟩ := exists_surjective_nat Branch
    obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
    have hd := congrFun hn n
    cases hval : f n n with
    | false => simp [hval] at hd
    | true => simp [hval] at hd
  obtain ⟨b, hb⟩ : ∃ b : Branch, b ∉ T := by
    by_contra! hall
    exact hnot (countable_univ_iff.mp (hT.mono fun b _ => hall b))
  have hcoord (i : ι) : e i (.branch b) = 0 := by
    by_cases hi : i ∈ S
    · by_contra hne
      exact hb (mem_iUnion.mpr ⟨⟨i, hi⟩, hne⟩)
    · apply norm_eq_zero.mp
      exact le_antisymm
        ((right_le_of_rows (e i) le_rfl (fun w => by rw [hz i hi w, norm_zero])).1 b)
        (norm_nonneg _)
  let E : V →ₗ[ℚ_[2]] ℚ_[2] :=
    { toFun := fun x => x (.branch b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := E.mkContinuous 1 (fun x => by simpa [E] using eval_le x (.branch b))
  obtain ⟨d, hd⟩ := h (point (.branch b))
  have ht := hd.map L L.continuous
  have he : (fun j => L (d j • e j)) = fun _ => 0 := by
    funext j
    change (d j • e j) (.branch b) = 0
    rw [ZeroAtInftyContinuousMap.smul_apply, hcoord, smul_zero]
  change HasSum (fun j => L (d j • e j)) (point (.branch b) (.branch b)) at ht
  rw [he] at ht
  have hz' := ht.unique hasSum_zero
  simp at hz'

theorem disprove_main : ¬ (type_of% @OMA.S_mo_498003.main) := by
  intro h
  obtain ⟨ι, e, he, ha⟩ := @h 2 inferInstance Coordinate inferInstance inferInstance
    form form_symm form_norm
  exact no_expansion e he fun x => (ha x).exists

end

end OMA.S_mo_498003

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498003.main) :=
  OMA.S_mo_498003.disprove_main
