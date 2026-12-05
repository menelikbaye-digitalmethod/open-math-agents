import OMAStatements.S_mo_403318

open Set Filter Function
open scoped Topology unitInterval

namespace DendriteConstruction

private abbrev Cube := ℕ → I

/-- The first index of an arm added at stage n. Arm zero is the initial interval. -/
private def start : ℕ → ℕ
  | 0 => 1
  | n+1 => start n + (n+1)

private theorem start_succ (n : ℕ) : start (n+1) = start n + n + 1 := by
  simp only [start]
  omega

private theorem start_strict : StrictMono start :=
  strictMono_nat_of_lt_succ fun n => by rw [start_succ]; omega

private theorem lt_start (n : ℕ) : n < start n := by
  induction n with
  | zero => decide
  | succ n ih => rw [start_succ]; omega

private theorem exists_born (i : ℕ) : ∃ n, i < start (n+1) :=
  ⟨i, (lt_start i).trans (start_strict (Nat.lt_succ_self i))⟩

private def born (i : ℕ) : ℕ := Nat.find (exists_born i)

private theorem born_spec (i : ℕ) : i < start (born i + 1) :=
  Nat.find_spec (exists_born i)

private theorem start_born_le {i : ℕ} (hi : 0 < i) : start (born i) ≤ i := by
  cases hn : born i with
  | zero => change 1 ≤ i; omega
  | succ n =>
    have h : n < Nat.find (exists_born i) := by
      change n < born i
      rw [hn]
      omega
    exact Nat.le_of_not_gt (Nat.find_min (exists_born i) h)

private theorem born_eq {i n : ℕ} (hl : start n ≤ i) (hu : i < start (n+1)) :
    born i = n := by
  have hle : born i ≤ n := Nat.find_min' (exists_born i) hu
  apply le_antisymm hle
  by_contra! h
  exact (not_lt_of_ge ((start_strict.monotone (by omega : born i + 1 ≤ n)).trans hl))
    (born_spec i)

private abbrev RatInside := Ioo (0 : ℚ) 1

private noncomputable def rationalEnum : ℕ ≃ RatInside := by
  letI : Infinite RatInside := Ioo.infinite zero_lt_one
  exact Classical.choice inferInstance

private noncomputable def q (j : ℕ) : I :=
  ⟨(rationalEnum j : ℚ), by
    constructor
    · exact_mod_cast (rationalEnum j).2.1.le
    · exact_mod_cast (rationalEnum j).2.2.le⟩

private theorem q_pos (j : ℕ) : 0 < q j := by
  change (0 : ℝ) < (rationalEnum j : ℚ)
  exact_mod_cast (rationalEnum j).2.1

private theorem q_lt_one (j : ℕ) : q j < 1 := by
  change ((rationalEnum j : ℚ) : ℝ) < 1
  exact_mod_cast (rationalEnum j).2.2

private theorem q_inj : Injective q := by
  intro i j h
  apply rationalEnum.injective
  apply Subtype.ext
  exact Rat.cast_injective (congrArg Subtype.val h)

private theorem q_dense : DenseRange q := by
  apply dense_of_exists_between
  intro a b hab
  change (a : ℝ) < (b : ℝ) at hab
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
  have hr : r ∈ RatInside := by
    constructor
    · exact_mod_cast a.2.1.trans_lt har
    · exact_mod_cast hrb.trans_le b.2.2
  obtain ⟨j, hj⟩ := rationalEnum.surjective ⟨r, hr⟩
  refine ⟨q j, mem_range_self j, ?_⟩
  change (a : ℝ) < (rationalEnum j : ℚ) ∧ ((rationalEnum j : ℚ) : ℝ) < (b : ℝ)
  simpa only [hj] using And.intro har hrb

private def parent (n : ℕ) : ℕ := (Nat.unpair n).1
private def sample (n : ℕ) : ℕ := (Nat.unpair n).2

private theorem parent_lt_start (n : ℕ) : parent n < start n :=
  (Nat.unpair_left_le n).trans_lt (lt_start n)

private theorem parent_lt_index (i : ℕ) (hi : i ≠ 0) : parent (born i) < i :=
  (parent_lt_start (born i)).trans_le (start_born_le (Nat.pos_of_ne_zero hi))

private noncomputable def base (i : ℕ) : Cube :=
  if _hi : i = 0 then ⊥
  else Function.update (base (parent (born i))) (parent (born i)) (q (sample (born i)))
termination_by i
decreasing_by exact parent_lt_index i _hi

private noncomputable def arm (i : ℕ) (t : I) : Cube := Function.update (base i) i t

private noncomputable def site (n : ℕ) : Cube := arm (parent n) (q (sample n))

private theorem base_zero : base 0 = ⊥ := by rw [base]; simp

private theorem base_of_ne_zero {i : ℕ} (hi : i ≠ 0) : base i = site (born i) := by
  rw [base, dif_neg hi]
  rfl

private theorem arm_self (i : ℕ) (t : I) : arm i t i = t := Function.update_self _ _ _

private theorem arm_ne {i j : ℕ} (h : j ≠ i) (t : I) : arm i t j = base i j :=
  Function.update_of_ne h _ _

private theorem base_support {i j : ℕ} (h : i ≤ j) : base i j = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · subst i
      rw [base_zero]
      rfl
    · have hp := parent_lt_index i hi
      rw [base_of_ne_zero hi, site, arm_ne (by omega : j ≠ parent (born i))]
      exact ih _ hp (by omega)

private theorem arm_support {i j : ℕ} (h : i < j) (t : I) : arm i t j = 0 :=
  (arm_ne (Nat.ne_of_gt h) t).trans (base_support h.le)

private theorem arm_zero (i : ℕ) : arm i 0 = base i := by
  conv_lhs => rw [← base_support (le_refl i)]
  exact Function.update_eq_self i (base i)

private theorem site_injective : Injective site := by
  intro n m h
  have hp : parent n = parent m := by
    rcases lt_trichotomy (parent n) (parent m) with hlt | heq | hgt
    · have hc := congrFun h (parent m)
      rw [site, arm_support hlt, site, arm_self] at hc
      exact ((q_pos _).ne hc).elim
    · exact heq
    · have hc := congrFun h (parent n)
      rw [site, arm_self, site, arm_support hgt] at hc
      exact ((q_pos _).ne' hc).elim
  have hs : sample n = sample m := by
    apply q_inj
    have hc := congrFun h (parent n)
    change arm (parent n) (q (sample n)) (parent n) =
      arm (parent m) (q (sample m)) (parent n) at hc
    simpa only [← hp, arm_self] using hc
  calc
    n = Nat.pair (parent n) (sample n) := (Nat.pair_unpair n).symm
    _ = Nat.pair (parent m) (sample m) := by rw [hp, hs]
    _ = m := Nat.pair_unpair m

/-- Projection to the first i coordinates, with later coordinates set to zero. -/
private def cut (i : ℕ) (x : Cube) : Cube := fun j => if j < i then x j else 0

private theorem cut_apply_lt {i j : ℕ} (h : j < i) (x : Cube) : cut i x j = x j := if_pos h
private theorem cut_apply_ge {i j : ℕ} (h : i ≤ j) (x : Cube) : cut i x j = 0 :=
  if_neg (not_lt_of_ge h)

private theorem cut_eq_of_support {i : ℕ} {x : Cube} (h : ∀ j, i ≤ j → x j = 0) :
    cut i x = x := by
  funext j
  by_cases hj : j < i
  · exact cut_apply_lt hj x
  · rw [cut_apply_ge (Nat.le_of_not_gt hj), h j (Nat.le_of_not_gt hj)]

/-- A positive coordinate records travel along its arm. Its earlier coordinates
must then agree with the point at which that arm was attached. -/
private def tree : Set Cube := {x | ∀ i, 0 < x i → cut i x = base i}

private theorem mem_tree {x : Cube} : x ∈ tree ↔ ∀ i, 0 < x i → cut i x = base i := Iff.rfl

private theorem bot_mem_tree : (⊥ : Cube) ∈ tree := fun _ h => (lt_irrefl _ h).elim

private theorem cut_arm_self (i : ℕ) (t : I) : cut i (arm i t) = base i := by
  funext j
  by_cases hj : j < i
  · rw [cut_apply_lt hj, arm_ne hj.ne]
  · rw [cut_apply_ge (Nat.le_of_not_gt hj), base_support (Nat.le_of_not_gt hj)]

private theorem arm_mem_of_base_mem {i : ℕ} (hi : base i ∈ tree) (t : I) : arm i t ∈ tree := by
  intro j hj
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have heb : cut j (arm i t) = cut j (base i) := by
      funext k
      by_cases hk : k < j
      · simp only [cut_apply_lt hk, arm_ne (hk.trans hlt).ne]
      · simp only [cut_apply_ge (Nat.le_of_not_gt hk)]
    rw [heb]
    exact hi j (arm_ne hlt.ne t ▸ hj)
  · exact cut_arm_self _ _
  · exact (lt_irrefl _ (arm_support hgt t ▸ hj)).elim

private theorem base_mem (i : ℕ) : base i ∈ tree := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · simpa only [hi, base_zero] using bot_mem_tree
    · rw [base_of_ne_zero hi]
      exact arm_mem_of_base_mem (ih _ (parent_lt_index i hi)) _

private theorem arm_mem (i : ℕ) (t : I) : arm i t ∈ tree :=
  arm_mem_of_base_mem (base_mem i) t

private theorem cut_succ_arm {x : Cube} (hx : x ∈ tree) {i : ℕ} (hi : 0 < x i) :
    cut (i+1) x = arm i (x i) := by
  funext j
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · rw [cut_apply_lt (by omega), arm_ne hlt.ne, ← hx i hi, cut_apply_lt hlt]
  · rw [cut_apply_lt (Nat.lt_succ_self _), arm_self]
  · rw [cut_apply_ge (by omega), arm_support hgt]

private theorem cut_mem {x : Cube} (hx : x ∈ tree) (n : ℕ) : cut n x ∈ tree := by
  intro i hi
  have hin : i < n := by
    by_contra! h
    rw [cut_apply_ge h] at hi
    exact lt_irrefl _ hi
  have he : cut i (cut n x) = cut i x := by
    funext j
    by_cases hj : j < i
    · rw [cut_apply_lt hj, cut_apply_lt (hj.trans hin), cut_apply_lt hj]
    · simp only [cut_apply_ge (Nat.le_of_not_gt hj)]
  rw [he]
  exact hx i (cut_apply_lt hin x ▸ hi)

private theorem continuous_cut (n : ℕ) : Continuous (cut n) := by
  apply continuous_pi
  intro i
  by_cases hi : i < n
  · simpa only [cut, if_pos hi] using (continuous_apply i : Continuous fun x : Cube => x i)
  · simpa only [cut, if_neg hi] using (continuous_const : Continuous fun _ : Cube => (0 : I))

private theorem tree_closed : IsClosed tree := by
  have he : tree = ⋂ i : ℕ, {x : Cube | x i = 0} ∪ {x : Cube | cut i x = base i} := by
    ext x
    simp only [mem_tree, mem_iInter, mem_union, mem_ofPred_eq]
    exact forall_congr' fun i => Iff.intro
      (fun h => (eq_or_ne (x i) 0).imp_right fun hi => h (bot_lt_iff_ne_bot.mpr hi))
      (fun h hi => h.resolve_left hi.ne')
  rw [he]
  exact isClosed_iInter fun i => (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_cut i) continuous_const)

private theorem continuous_arm (i : ℕ) : Continuous (arm i) := by
  exact (continuous_const : Continuous fun _ : I => base i).update i continuous_id

private theorem cut_tendsto (x : Cube) : Tendsto (fun n => cut n x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_gt_atTop i] with n hn
  exact cut_apply_lt hn x


private def level (n : ℕ) : Set Cube := {x ∈ tree | ∀ j, n ≤ j → x j = 0}

private theorem base_mem_level (n : ℕ) : base n ∈ level n := ⟨base_mem n, fun _ => base_support⟩

private theorem bot_mem_level (n : ℕ) : (⊥ : Cube) ∈ level n := ⟨bot_mem_tree, fun _ _ => rfl⟩

private theorem level_zero : level 0 = {(⊥ : Cube)} := by
  ext x
  constructor
  · intro hx
    exact mem_singleton_iff.mpr (funext fun j => hx.2 j (Nat.zero_le j))
  · rintro rfl
    exact bot_mem_level 0

private theorem level_succ (n : ℕ) : level (n+1) = level n ∪ range (arm n) := by
  ext x
  constructor
  · intro hx
    by_cases hn : x n = 0
    · exact Or.inl ⟨hx.1, fun j hj => by
        rcases eq_or_lt_of_le hj with rfl | hj
        · exact hn
        · exact hx.2 j hj⟩
    · exact Or.inr ⟨x n, (cut_succ_arm hx.1 (bot_lt_iff_ne_bot.mpr hn)).symm.trans
        (cut_eq_of_support hx.2)⟩
  · rintro (hx | ⟨t, rfl⟩)
    · exact ⟨hx.1, fun j hj => hx.2 j (by omega)⟩
    · exact ⟨arm_mem n t, fun j hj => arm_support hj t⟩

private theorem level_preconnected (n : ℕ) : IsPreconnected (level n) := by
  induction n with
  | zero => rw [level_zero]; exact isPreconnected_singleton
  | succ n ih =>
    rw [level_succ]
    exact ih.union (base n) (base_mem_level n) ⟨0, arm_zero n⟩
      (isPreconnected_range (continuous_arm n))

private theorem tree_eq_closure : tree = closure (⋃ n, level n) := by
  apply Subset.antisymm
  · intro x hx
    apply mem_closure_of_tendsto (cut_tendsto x)
    exact Eventually.of_forall fun n => mem_iUnion.mpr
      ⟨n, cut_mem hx n, fun _ h => cut_apply_ge h x⟩
  · exact closure_minimal (iUnion_subset fun n x hx => hx.1) tree_closed

private theorem tree_preconnected : IsPreconnected tree := by
  rw [tree_eq_closure]
  exact (isPreconnected_iUnion ⟨⊥, mem_iInter.mpr bot_mem_level⟩ level_preconnected).closure

private abbrev X := ↥tree

private def root : X := ⟨⊥, bot_mem_tree⟩

private noncomputable def armPoint (i : ℕ) (t : I) : X := ⟨arm i t, arm_mem i t⟩

private noncomputable def vertex (n : ℕ) : X := armPoint (parent n) (q (sample n))

private theorem tree_preconnectedSpace : PreconnectedSpace X :=
  isPreconnected_iff_preconnectedSpace.mp tree_preconnected

private theorem min_mem {x y : Cube} (hx : x ∈ tree) (hy : y ∈ tree) : x ⊓ y ∈ tree := by
  intro i hi
  have hxi : 0 < x i := hi.trans_le (min_le_left _ _)
  have hyi : 0 < y i := hi.trans_le (min_le_right _ _)
  funext j
  by_cases hj : j < i
  · have hxe := congrFun (hx i hxi) j
    have hye := congrFun (hy i hyi) j
    rw [cut_apply_lt hj] at hxe hye ⊢
    change min (x j) (y j) = base i j
    rw [hxe, hye, min_self]
  · rw [cut_apply_ge (Nat.le_of_not_gt hj), base_support (Nat.le_of_not_gt hj)]

private def meet (x y : X) : X := ⟨x.1 ⊓ y.1, min_mem x.2 y.2⟩

private theorem meet_apply (x y : X) (i : ℕ) : (meet x y).1 i = min (x.1 i) (y.1 i) := rfl

private theorem meet_le_left (x y : X) : meet x y ≤ x :=
  fun _ => min_le_left _ _

private theorem meet_le_right (x y : X) : meet x y ≤ y :=
  fun _ => min_le_right _ _

private theorem root_le (x : X) : root ≤ x := fun _ => bot_le

private theorem chain_below {x y z : X} (hy : y ≤ x) (hz : z ≤ x) :
    y ≤ z ∨ z ≤ y := by
  by_cases h : y ≤ z
  · exact Or.inl h
  · right
    change ¬ (∀ i, y.1 i ≤ z.1 i) at h
    simp only [not_forall, not_le] at h
    obtain ⟨i, hi⟩ := h
    intro j
    by_contra! hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hzp : 0 < z.1 j := bot_le.trans_lt hj
      have hxp : 0 < x.1 j := hzp.trans_le (hz j)
      have he := congrFun ((z.2 j hzp).trans (x.2 j hxp).symm) i
      simp only [cut_apply_lt hij] at he
      exact (not_lt_of_ge (hy i)) (he ▸ hi)
    · exact lt_asymm hi hj
    · have hyp : 0 < y.1 i := bot_le.trans_lt hi
      have hxp : 0 < x.1 i := hyp.trans_le (hy i)
      have he := congrFun ((y.2 i hyp).trans (x.2 i hxp).symm) j
      simp only [cut_apply_lt hji] at he
      exact (not_lt_of_ge (hz j)) (he ▸ hj)

/-- Clamp to the ends of an ordered interval. Points below a common upper
bound are comparable, so this coordinatewise operation stays in the tree. -/
private theorem interval_connected {a b : X} (hab : a ≤ b) : IsPreconnected (Icc a b) := by
  let := tree_preconnectedSpace
  let clamp : X → X := fun x => ⟨a.1 ⊔ (meet x b).1, by
    rcases chain_below hab (meet_le_right x b) with h | h
    · rw [sup_eq_right.mpr h]
      exact (meet x b).2
    · rw [sup_eq_left.mpr h]
      exact a.2⟩
  have hc : Continuous clamp := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun x : X => max (a.1 i) (min (x.1 i) (b.1 i)))
    exact continuous_const.max (((continuous_apply i).comp continuous_subtype_val).min continuous_const)
  have hr : range clamp = Icc a b := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change a.1 ≤ a.1 ⊔ (meet y b).1 ∧ a.1 ⊔ (meet y b).1 ≤ b.1
      exact ⟨le_sup_left, sup_le hab (meet_le_right y b)⟩
    · intro hx
      refine ⟨x, Subtype.ext ?_⟩
      change a.1 ⊔ (x.1 ⊓ b.1) = x.1
      rw [inf_eq_left.mpr hx.2, sup_eq_right.mpr hx.1]
  rw [← hr]
  exact isPreconnected_range hc

private theorem connected_between {S : Set X}
    (h : ∀ x ∈ S, ∀ y ∈ S, Icc (meet x y) x ∪ Icc (meet x y) y ⊆ S) :
    IsPreconnected S := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have hx' := meet_le_left x y
  have hy' := meet_le_right x y
  exact ⟨_, h x hx y hy, Or.inl ⟨hx', le_rfl⟩, Or.inr ⟨hy', le_rfl⟩,
    (interval_connected hx').union _ ⟨le_rfl, hx'⟩ ⟨le_rfl, hy'⟩ (interval_connected hy')⟩

private theorem continuous_coord (i : ℕ) : Continuous (fun x : X => x.1 i) :=
  (continuous_apply i).comp continuous_subtype_val


private theorem coord_ball_between {a b c p : I} {r : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ∈ Metric.ball p r) (hc : c ∈ Metric.ball p r) : b ∈ Metric.ball p r := by
  change (a : ℝ) ≤ b at hab
  change (b : ℝ) ≤ c at hbc
  change |(a : ℝ) - p| < r at ha
  change |(c : ℝ) - p| < r at hc
  change |(b : ℝ) - p| < r
  exact abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le (sub_le_sub_right hab _),
    (sub_le_sub_right hbc _).trans_lt (abs_lt.mp hc).2⟩

private theorem tree_locallyConnected : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  have hb := (Filter.hasBasis_pi fun i : ℕ => Metric.nhds_basis_ball (x := x.1 i)).comap
    (Subtype.val : X → Cube)
  rw [← nhds_pi, ← nhds_subtype_eq_comap (h := x.2)] at hb
  obtain ⟨⟨A,r⟩, hAr, hsub⟩ := hb.mem_iff.mp hU
  refine ⟨_, hb.mem_of_mem hAr, ?_, hsub⟩
  apply connected_between
  intro y hy z hz u hu
  have hm (i : ℕ) (hi : i ∈ A) : (meet y z).1 i ∈ Metric.ball (x.1 i) (r i) := by
    rw [meet_apply]
    rcases le_total (y.1 i) (z.1 i) with h | h
    · rw [min_eq_left h]
      exact hy i hi
    · rw [min_eq_right h]
      exact hz i hi
  rcases hu with hu | hu <;> intro i hi
  · exact coord_ball_between (hu.1 i) (hu.2 i) (hm i hi) (hy i hi)
  · exact coord_ball_between (hu.1 i) (hu.2 i) (hm i hi) (hz i hi)

/-- An upward direction from z is indexed by the coordinate that first increases. -/
private def rises (z : X) : Set ℕ :=
  {i | cut i z.1 = base i ∧ (∀ j, i < j → z.1 j = 0) ∧ z.1 i < 1}

private theorem rises_le {z x : X} {i : ℕ} (hi : i ∈ rises z) (hx : z.1 i < x.1 i) :
    z ≤ x := by
  intro j
  rcases lt_trichotomy j i with hj | rfl | hj
  · have h := congrFun (hi.1.trans (x.2 i (bot_le.trans_lt hx)).symm) j
    simpa only [cut_apply_lt hj] using h.le
  · exact hx.le
  · rw [hi.2.1 j hj]
    exact bot_le

private theorem rises_disjoint {z x : X} {i j : ℕ} (hi : i ∈ rises z) (hj : j ∈ rises z)
    (hxi : z.1 i < x.1 i) (hxj : z.1 j < x.1 j) : i = j := by
  suffices h : ∀ {a b}, a ∈ rises z → b ∈ rises z →
      z.1 a < x.1 a → z.1 b < x.1 b → ¬ a < b by
    exact Nat.le_antisymm (Nat.le_of_not_gt (h hj hi hxj hxi))
      (Nat.le_of_not_gt (h hi hj hxi hxj))
  intro a b _ hb hxa hxb hab
  have he := congrFun (hb.1.trans (x.2 b (bot_le.trans_lt hxb)).symm) a
  simp only [cut_apply_lt hab] at he
  exact hxa.ne he

private theorem rises_exists {z x : X} (hle : z ≤ x) (hne : x ≠ z) :
    ∃ i ∈ rises z, z.1 i < x.1 i := by
  classical
  have hex : ∃ i, z.1 i < x.1 i := by
    by_contra! h
    exact hne (le_antisymm h hle)
  let i := Nat.find hex
  have hi : z.1 i < x.1 i := Nat.find_spec hex
  refine ⟨i, ⟨?_, ?_, hi.trans_le le_top⟩, hi⟩
  · rw [← x.2 i (bot_le.trans_lt hi)]
    funext j
    by_cases hj : j < i
    · rw [cut_apply_lt hj, cut_apply_lt hj]
      exact le_antisymm (hle j) (le_of_not_gt (Nat.find_min hex hj))
    · simp only [cut_apply_ge (Nat.le_of_not_gt hj)]
  · intro j hj
    by_contra h
    have hzj : 0 < z.1 j := bot_lt_iff_ne_bot.mpr h
    have he := congrFun ((z.2 j hzj).trans (x.2 j (hzj.trans_le (hle j))).symm) i
    simp only [cut_apply_lt hj] at he
    exact hi.ne he

private abbrev Direction (z : X) := {_u : Unit // z ≠ root} ⊕ ↥(rises z)

/-- Deleting a point leaves a region toward the root when one exists,
and one region for each possible first increase in a coordinate. -/
private def region (z : X) : Direction z → Set X
  | .inl _ => {x | ¬ z ≤ x}
  | .inr i => {x | z.1 i < x.1 i}

private abbrev Puncture (z : X) := ↥({x : X | x ≠ z} : Set X)

private theorem open_region (z : X) (d : Direction z) : IsOpen (region z d) := by
  cases d with
  | inl h =>
    change IsOpen ({x : X | z ≤ x}ᶜ)
    have he : {x : X | z ≤ x} = ⋂ i, {x : X | z.1 i ≤ x.1 i} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq]
      rfl
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_coord i)).isOpen_compl
  | inr i => exact isOpen_lt continuous_const (continuous_coord i)

private theorem region_excludes (z : X) (d : Direction z) : z ∉ region z d := by
  cases d with
  | inl h => exact fun hn => hn le_rfl
  | inr i => exact lt_irrefl (z.1 i)

private theorem region_preconnected (z : X) (d : Direction z) : IsPreconnected (region z d) := by
  apply connected_between
  intro x hx y hy u hu
  cases d with
  | inl h =>
    rcases hu with hu | hu
    · exact fun hz => hx (hz.trans hu.2)
    · exact fun hz => hy (hz.trans hu.2)
  | inr i =>
    have hm : z.1 i < (meet x y).1 i := by
      rw [meet_apply]
      exact lt_min hx hy
    rcases hu with hu | hu <;> exact hm.trans_le (hu.1 i)

private theorem region_nonempty (z : X) (d : Direction z) : (region z d).Nonempty := by
  cases d with
  | inl h => exact ⟨root, fun h' => h.2 (le_antisymm h' (root_le z))⟩
  | inr i => exact ⟨armPoint i 1, by change z.1 i < arm i 1 i; rw [arm_self]; exact i.2.2.2⟩

private theorem region_unique (z : X) {x : X} (hx : x ≠ z) : ∃! d, x ∈ region z d := by
  classical
  by_cases h : z ≤ x
  · obtain ⟨i, hi, hxi⟩ := rises_exists h hx
    refine ⟨Sum.inr ⟨i, hi⟩, hxi, ?_⟩
    rintro (j | j) hj
    · exact (hj h).elim
    · exact congrArg Sum.inr (Subtype.ext (rises_disjoint j.2 hi hj hxi))
  · have hz : z ≠ root := fun he => h (he ▸ root_le x)
    refine ⟨Sum.inl ⟨(), hz⟩, h, ?_⟩
    rintro (j | j) hj
    · exact congrArg Sum.inl (Subtype.ext (Subsingleton.elim _ _))
    · exact (h (rises_le j.2 hj)).elim

private theorem clopen_of_open_partition {A L : Type*} [TopologicalSpace A] (r : L → Set A)
    (ho : ∀ l, IsOpen (r l)) (hu : ∀ a, ∃! l, a ∈ r l) (l : L) : IsClopen (r l) := by
  classical
  choose label hm he using hu
  refine ⟨?_, ho l⟩
  apply isOpen_compl_iff.mp
  have hh : (r l)ᶜ = ⋃ j : {j : L // j ≠ l}, r j := by
    ext a
    simp only [mem_compl_iff, mem_iUnion, Subtype.exists]
    exact ⟨fun h => ⟨label a, fun e => h (e ▸ hm a), hm a⟩,
      fun ⟨j, hj, h⟩ ha => hj ((he a j h).trans (he a l ha).symm)⟩
  rw [hh]
  exact isOpen_iUnion fun j => ho j

private theorem component_labels {A L : Type*} [TopologicalSpace A] (r : L → Set A)
    (ho : ∀ l, IsOpen (r l)) (hc : ∀ l, IsPreconnected (r l))
    (hn : ∀ l, (r l).Nonempty) (hu : ∀ a, ∃! l, a ∈ r l) :
    Nonempty (ConnectedComponents A ≃ L) := by
  classical
  have hcl := clopen_of_open_partition r ho hu
  choose label hm he using hu
  have hsame {a b : A} :
      ConnectedComponents.mk a = ConnectedComponents.mk b ↔ label a = label b := by
    rw [ConnectedComponents.coe_eq_coe']
    constructor
    · intro hab
      exact he a _ ((hcl (label b)).connectedComponent_subset (hm b) hab) |>.symm
    · intro hab
      exact (hc (label b)).subset_connectedComponent (hm b) (hab ▸ hm a)
  let f : ConnectedComponents A → L :=
    Quotient.lift label (fun a b hab => hsame.mp (Quotient.sound hab))
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro c d
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe d
    exact hsame.mpr
  · intro l
    obtain ⟨a, ha⟩ := hn l
    exact ⟨ConnectedComponents.mk a, (he a l ha).symm⟩

private theorem directions_equiv (z : X) :
    Nonempty (ConnectedComponents (Puncture z) ≃ Direction z) := by
  apply component_labels (fun d => Subtype.val ⁻¹' region z d)
  · exact fun d => (open_region z d).preimage continuous_subtype_val
  · intro d
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have he : Subtype.val '' (Subtype.val ⁻¹' region z d : Set (Puncture z)) = region z d := by
      apply image_preimage_eq_of_subset
      intro x hx
      exact ⟨⟨x, fun h => region_excludes z d (h ▸ hx)⟩, rfl⟩
    rw [he]
    exact region_preconnected z d
  · intro d
    obtain ⟨x, hx⟩ := region_nonempty z d
    exact ⟨⟨x, fun h => region_excludes z d (h ▸ hx)⟩, hx⟩
  · exact fun x => region_unique z x.2


private theorem vertex_pos (n : ℕ) : 0 < (vertex n).1 (parent n) := by
  change 0 < arm (parent n) (q (sample n)) (parent n)
  rw [arm_self]
  exact q_pos _

private theorem vertex_ne_root (n : ℕ) : vertex n ≠ root := by
  intro h
  have hp := vertex_pos n
  rw [h] at hp
  exact (lt_irrefl (0 : I)) hp

private theorem base_eq_point_of_zero {z : X} {i : ℕ} (hi : i ∈ rises z) (hz : z.1 i = 0) :
    base i = z.1 := by
  rw [← hi.1]
  exact cut_eq_of_support (fun j hj => (eq_or_lt_of_le hj).elim (fun h => h ▸ hz) (hi.2.1 j))

/-- At an attachment site the upward regions are the continuation of its
original arm and the arms first added at that stage. -/
private theorem rises_vertex (n : ℕ) :
    rises (vertex n) = insert (parent n) (Ico (start n) (start (n+1))) := by
  ext i
  have hp : parent n < start n := parent_lt_start n
  constructor
  · intro hi
    by_cases hz : (vertex n).1 i = 0
    · have hbase := base_eq_point_of_zero hi hz
      have hi0 : i ≠ 0 := by
        intro he
        rw [he, base_zero] at hbase
        exact vertex_ne_root n (Subtype.ext hbase.symm)
      have hb : born i = n := site_injective ((base_of_ne_zero hi0).symm.trans hbase)
      exact Or.inr ⟨hb ▸ start_born_le (Nat.pos_of_ne_zero hi0), hb ▸ born_spec i⟩
    · apply Or.inl
      rcases lt_trichotomy i (parent n) with h | h | h
      · exact (ne_of_gt (vertex_pos n) (hi.2.1 _ h)).elim
      · exact h
      · exact (hz (arm_support h _)).elim
  · rintro (rfl | hi)
    · exact ⟨cut_arm_self _ _, fun j hj => arm_support hj _, by
        change arm (parent n) (q (sample n)) (parent n) < 1
        rw [arm_self]
        exact q_lt_one _⟩
    · have hpi := hp.trans_le hi.1
      rw [mem_Ico] at hi
      have hi0 : i ≠ 0 := by omega
      refine ⟨?_, fun j hj => arm_support (hpi.trans hj) _, ?_⟩
      · rw [base_of_ne_zero hi0, born_eq hi.1 hi.2]
        exact cut_eq_of_support fun j hj => arm_support (hpi.trans_le hj) _
      · change arm (parent n) (q (sample n)) i < 1
        rw [arm_support hpi]
        exact zero_lt_one

private theorem rises_card_vertex (n : ℕ) : (rises (vertex n)).encard = (n : ℕ∞) + 2 := by
  rw [rises_vertex, encard_insert_of_notMem (fun h => (parent_lt_start n).not_ge h.1)]
  have hf : (Ico (start n) (start (n+1))).Finite := Set.finite_Ico _ _
  rw [← hf.cast_ncard_eq, ncard_Ico_nat, show start (n+1) - start n = n+1 by rw [start_succ]; omega]
  simp [add_assoc]; norm_num

private theorem rises_card_le_one {z : X} (hz : z ∉ range vertex) :
    (rises z).encard ≤ 1 := by
  apply (ENat.card_le_one_iff_subsingleton _).mpr
  constructor
  intro i j
  apply Subtype.ext
  by_cases hroot : z = root
  · subst z
    have only_zero (k : ↥(rises root)) : k.1 = 0 := by
      by_contra h
      have hb := (base_of_ne_zero h).symm.trans (base_eq_point_of_zero k.2 rfl)
      exact vertex_ne_root (born k) (Subtype.ext hb)
    exact (only_zero i).trans (only_zero j).symm
  · have hpos (k : ↥(rises z)) : z.1 k ≠ 0 := by
      intro hk
      have hb := base_eq_point_of_zero k.2 hk
      by_cases hk0 : k.1 = 0
      · exact hroot (Subtype.ext (hb.symm.trans (hk0 ▸ base_zero)))
      · exact hz ⟨born k, Subtype.ext ((base_of_ne_zero hk0).symm.trans hb)⟩
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact (hpos j (i.2.2.1 _ h)).elim
    · exact h
    · exact (hpos i (j.2.2.1 _ h)).elim

private noncomputable def punctureCard (z : X) : ℕ∞ := ENat.card (ConnectedComponents (Puncture z))

private theorem punctureCard_vertex (n : ℕ) : punctureCard (vertex n) = ↑(n+3 : ℕ) := by
  obtain ⟨e⟩ := directions_equiv (vertex n)
  have hone : ENat.card {_u : Unit // vertex n ≠ root} = 1 := by
    exact (ENat.card_congr (Equiv.subtypeUnivEquiv fun _ => vertex_ne_root n)).trans (by simp)
  change ENat.card (ConnectedComponents (Puncture (vertex n))) = _
  rw [ENat.card_congr e, ENat.card_sum, hone]
  change 1 + (rises (vertex n)).encard = _
  rw [rises_card_vertex]
  simp [add_left_comm]; norm_num

private theorem punctureCard_le_two {z : X} (hz : z ∉ range vertex) : punctureCard z ≤ 2 := by
  obtain ⟨e⟩ := directions_equiv z
  change ENat.card (ConnectedComponents (Puncture z)) ≤ _
  rw [ENat.card_congr e, ENat.card_sum]
  exact add_le_add ENat.card_le_one (rises_card_le_one hz)

private theorem range_vertex_dense : DenseRange vertex := by
  have hArm (i : ℕ) (t : I) : arm i t ∈ closure (range site) := by
    have hclosed : IsClosed (arm i ⁻¹' closure (range site)) :=
      isClosed_closure.preimage (continuous_arm i)
    apply isClosed_property q_dense hclosed (fun j => ?_) t
    apply subset_closure
    exact ⟨Nat.pair i j, by simp [site, parent, sample]⟩
  have hLev : ∀ n, level n ⊆ closure (range site) := by
    intro n
    induction n with
    | zero =>
      rw [level_zero, singleton_subset_iff]
      simpa only [arm_zero, base_zero] using hArm 0 0
    | succ n ih =>
      rw [level_succ]
      exact union_subset ih (fun _ ⟨t, ht⟩ => ht ▸ hArm n t)
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← range_comp]
  change x.1 ∈ closure (range site)
  apply closure_minimal (iUnion_subset hLev) isClosed_closure
  rw [← tree_eq_closure]
  exact x.2

private abbrev UnitCircle := ↥(Metric.sphere (0 : ℂ) 1)

private theorem circle_puncture_connected (p : UnitCircle) :
    IsPreconnected ({p}ᶜ : Set UnitCircle) := by
  have hp : ‖p.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.2
  let e := stereographic hp
  have he : range e.symm = ({p}ᶜ : Set UnitCircle) := by
    rw [← stereographic_source hp]
    change range e.symm = e.source
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact e.map_target (by trivial)
    · intro hx
      exact ⟨e x, e.left_inv hx⟩
  rw [← he]
  exact isPreconnected_range (continuous_stereoInvFun hp)

private theorem cannot_separate {z x y : X} {i : ℕ} (hi : i ∈ rises z)
    (hx : x ≠ z) (hy : z.1 i < y.1 i) (hx' : x.1 i ≤ z.1 i)
    {S : Set X} (hS : IsPreconnected S) (hxs : x ∈ S) (hys : y ∈ S) :
    z ∈ S := by
  by_contra hz
  let d : Direction z := .inr ⟨i, hi⟩
  have hcl : IsClopen (Subtype.val ⁻¹' region z d : Set (Puncture z)) :=
    clopen_of_open_partition (fun d => Subtype.val ⁻¹' region z d)
      (fun d => (open_region z d).preimage continuous_subtype_val)
      (fun a => region_unique z a.2) d
  have hpre : IsPreconnected (Subtype.val ⁻¹' S : Set (Puncture z)) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset]
    · exact hS
    · intro a ha
      exact ⟨⟨a, fun h => hz (h ▸ ha)⟩, rfl⟩
  have hne : y ≠ z := fun e => hy.ne (congrArg (fun s : X => s.1 i) e).symm
  have hs := hpre.subset_isClopen hcl ⟨⟨y, hne⟩, hys, hy⟩
  exact not_lt_of_ge hx' (hs (show (⟨x, hx⟩ : Puncture z) ∈ Subtype.val ⁻¹' S from hxs))

/-- Two points with distinct values in a coordinate have an intermediate
separator. On a circle, removing such a separator leaves a connected set. -/
private theorem no_circle : ¬ ∃ f : UnitCircle → X, Continuous f ∧ Injective f := by
  rintro ⟨f, hfc, hfi⟩
  let a : UnitCircle := ⟨1, by simp⟩
  let b : UnitCircle := ⟨-1, by simp⟩
  have hab : a ≠ b := by
    intro h
    have h' : (1 : ℂ) = -1 := congrArg Subtype.val h
    norm_num at h'
  have hdiff : ∃ i, (f a).1 i ≠ (f b).1 i := by
    by_contra! h
    exact hab (hfi (Subtype.ext (funext h)))
  obtain ⟨i, hi⟩ := hdiff
  suffices h : ∀ a b : UnitCircle, (f a).1 i < (f b).1 i → False by
    rcases lt_or_gt_of_ne hi with hh | hh
    · exact h a b hh
    · exact h b a hh
  intro u v huv
  obtain ⟨t, hut, htv⟩ := exists_between huv
  let z := armPoint i t
  have hzi : z.1 i = t := arm_self _ _
  have hz : i ∈ rises z :=
    ⟨cut_arm_self _ _, fun _ hj => arm_support hj _, hzi.symm ▸ htv.trans_le le_top⟩
  have hne : f u ≠ z := fun h => hut.ne (congrArg (fun w : X => w.1 i) h |>.trans hzi)
  have hne' : f v ≠ z := fun h => htv.ne (hzi.symm.trans (congrArg (fun w : X => w.1 i) h).symm)
  have hsep {S : Set X} (hs : IsPreconnected S) (hu : f u ∈ S) (hv : f v ∈ S) : z ∈ S :=
    cannot_separate hz hne (hzi.symm ▸ htv) (hzi.symm ▸ hut.le) hs hu hv
  by_cases hmem : z ∈ range f
  · obtain ⟨p, hp⟩ := hmem
    have hnot : z ∉ f '' ({p}ᶜ : Set UnitCircle) := by
      rintro ⟨w, hw, hw'⟩
      exact hw (hfi (hw'.trans hp.symm))
    exact hnot (hsep ((circle_puncture_connected p).image f hfc.continuousOn)
      ⟨u, fun e => hne (e ▸ hp), rfl⟩ ⟨v, fun e => hne' (e ▸ hp), rfl⟩)
  · let : PreconnectedSpace UnitCircle := by
      apply isPreconnected_iff_preconnectedSpace.mp
      exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
    exact hmem (hsep (isPreconnected_range hfc) (mem_range_self u) (mem_range_self v))


private theorem unique_degree (n : ℕ) (hn : 2 < n) : ∃! z : X, punctureCard z = (n : ℕ∞) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨vertex m, punctureCard_vertex m, ?_⟩
  intro z hz
  have hmem : z ∈ range vertex := by
    by_contra h
    have hle := punctureCard_le_two h
    rw [hz] at hle
    norm_cast at hle
  obtain ⟨k, rfl⟩ := hmem
  rw [punctureCard_vertex] at hz
  norm_cast at hz
  exact congrArg vertex (by omega : k = m)

end DendriteConstruction

open DendriteConstruction in
theorem OMA.solution : type_of% @OMA.S_mo_403318.main := by
  let : PreconnectedSpace X := tree_preconnectedSpace
  have hc : ConnectedSpace X := ⟨⟨root⟩⟩
  refine ⟨X, inferInstance, ⟨?_, inferInstance, hc,
    tree_locallyConnected, inferInstance, no_circle⟩, unique_degree, ?_⟩
  · exact isCompact_iff_compactSpace.mp tree_closed.isCompact
  · refine Dense.mono ?_ (show Dense (range vertex) from range_vertex_dense)
    rintro _ ⟨n, rfl⟩
    exact ⟨n+3, by omega, punctureCard_vertex n⟩
