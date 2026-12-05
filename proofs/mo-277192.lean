import OMAStatements.S_mo_277192

-- Problem: A new polygon forcing theorem (MathOverflow 277192).
-- Credit: @changeMa37

namespace OMA.MO277192Geometry

open OMA.S_mo_277192

theorem exposed_independent {S : Set Point}
    (h : ∀ p ∈ S, ∃ f : Point →ₗ[ℝ] ℝ, ∀ q ∈ S, q ≠ p → f p < f q) :
    ConvexIndependent ℝ (Subtype.val : S → Point) := by
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.mpr ?_
  intro p hp hz
  obtain ⟨f, hf⟩ := h p hp
  have hs : S \ {p} ⊆ {q | f p < f q} := fun q hq => hf q hq.1 hq.2
  exact (lt_irrefl (f p)) (convexHull_min hs (convex_halfSpace_gt f.isLinear (f p)) hz)

private def axis (i : Fin 2) : Point →ₗ[ℝ] ℝ := LinearMap.proj i

private def score (s : ℝ) : Point →ₗ[ℝ] ℝ := axis 1 - s • axis 0

@[simp] private theorem score_apply (s : ℝ) (p : Point) : score s p = p 1 - s * p 0 := rfl

private theorem chord_eq {a d : Point} (had : a 0 < d 0) :
    score (slope a d) a = score (slope a d) d := by
  have h : slope a d * (d 0 - a 0) = d 1 - a 1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr had.ne')
  simp only [score_apply]
  linarith only [h]

private theorem score_high {a b d : Point} (hab : a 0 < b 0) (hbd : b 0 < d 0)
    (hcap : slope b d < slope a b) :
    score (slope a d) a < score (slope a d) b := by
  have h := (div_lt_div_iff₀ (sub_pos.mpr hbd) (sub_pos.mpr hab)).mp hcap
  have hs : slope a d * (b 0 - a 0) < b 1 - a 1 := by
    unfold OMA.S_mo_277192.slope
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr (hab.trans hbd))]
    nlinarith only [h]
  simp only [score_apply]
  linarith only [hs]

private theorem score_low {a c d : Point} (hac : a 0 < c 0) (hcd : c 0 < d 0)
    (hcup : slope a c < slope c d) :
    score (slope a d) c < score (slope a d) a := by
  have h := (div_lt_div_iff₀ (sub_pos.mpr hac) (sub_pos.mpr hcd)).mp hcup
  have hs : c 1 - a 1 < slope a d * (c 0 - a 0) := by
    unfold OMA.S_mo_277192.slope
    rw [div_mul_eq_mul_div, lt_div_iff₀ (sub_pos.mpr (hac.trans hcd))]
    nlinarith only [h]
  simp only [score_apply]
  linarith only [hs]

private theorem quad_mem {a b c d p : Point} :
    p ∈ ([a, b, d] ++ [a, c, d]) ↔ p = a ∨ p = b ∨ p = c ∨ p = d := by
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
  tauto

theorem balanced_of_slopes {X : Finset Point} {a b c d : Point}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a 0 < b 0) (hbd : b 0 < d 0) (hac : a 0 < c 0) (hcd : c 0 < d 0)
    (hcap : slope b d < slope a b) (hcup : slope a c < slope c d) :
    HasPolygon X 3 3 := by
  classical
  have had := hab.trans hbd
  have hbc : b ≠ c := fun h => lt_asymm hcap (h ▸ hcup)
  have hEq := chord_eq had
  have hHigh := score_high hab hbd hcap
  have hLow := score_low hac hcd hcup
  refine ⟨[a, b, d], [a, c, d], rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp [IsCap, edgeSlopes, hab, hbd, had, hcap]
  · simp [IsCup, edgeSlopes, hac, hcd, had, hcup]
  · ext p
    simp
    aesop
  · intro p hp
    rcases quad_mem.mp hp with rfl | rfl | rfl | rfl <;> assumption
  · apply exposed_independent
    intro p hp
    rcases quad_mem.mp (List.mem_toFinset.mp hp) with rfl | rfl | rfl | rfl
    · refine ⟨axis 0, ?_⟩
      intro q hq hn
      rcases quad_mem.mp (List.mem_toFinset.mp hq) with rfl | rfl | rfl | rfl <;>
        simp_all [axis]
    · refine ⟨-score (slope a d), ?_⟩
      intro q hq hn
      rcases quad_mem.mp (List.mem_toFinset.mp hq) with rfl | rfl | rfl | rfl <;>
        simp_all only [ne_eq, not_true_eq_false, LinearMap.neg_apply] <;>
        linarith only [hHigh, hLow, hEq]
    · refine ⟨score (slope a d), ?_⟩
      intro q hq hn
      rcases quad_mem.mp (List.mem_toFinset.mp hq) with rfl | rfl | rfl | rfl <;>
        simp_all only [ne_eq, not_true_eq_false] <;>
        linarith only [hHigh, hLow, hEq]
    · refine ⟨-axis 0, ?_⟩
      intro q hq hn
      rcases quad_mem.mp (List.mem_toFinset.mp hq) with rfl | rfl | rfl | rfl <;>
        simp_all [axis]

theorem cup_or_cap_independent (S : Finset Point) (sign : ℝ)
    (hx : Set.InjOn (fun p : Point => p 0) (S : Set Point))
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a 0 < b 0 → b 0 < c 0 →
          sign * slope a b < sign * slope b c) :
    ConvexIndependent ℝ (fun p : (S : Set Point) => (p : Point)) := by
  classical
  refine exposed_independent fun p hp => ?_
  let left := (S.filter (fun q => q 0 < p 0)).image (fun q => sign * slope q p)
  let right := (S.filter (fun q => p 0 < q 0)).image (fun q => sign * slope p q)
  have hne (q : Point) (hq : q ∈ S) (hnq : q ≠ p) : q 0 ≠ p 0 :=
    fun he => hnq (hx hq hp he)
  by_cases hL : left.Nonempty
  · by_cases hR : right.Nonempty
    · have hh : left.max' hL < right.min' hR := by
        obtain ⟨l, hl, hle⟩ := Finset.mem_image.mp (left.max'_mem hL)
        obtain ⟨r, hr, hre⟩ := Finset.mem_image.mp (right.min'_mem hR)
        rw [← hle, ← hre]
        exact h l (Finset.mem_filter.mp hl).1 p hp r (Finset.mem_filter.mp hr).1
          (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2
      obtain ⟨s, hsL, hsR⟩ := exists_between hh
      refine ⟨sign • axis 1 - s • axis 0, fun q hq hqp => ?_⟩
      change sign * p 1 - s * p 0 < sign * q 1 - s * q 0
      rcases lt_or_gt_of_ne (hne q hq hqp) with hqL | hqR
      · have hmem : sign * slope q p ∈ left :=
          Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqL⟩, rfl⟩
        have hqS := (Finset.le_max' left _ hmem).trans_lt hsL
        change sign * ((p 1 - q 1) / (p 0 - q 0)) < s at hqS
        rw [← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr hqL)] at hqS
        linarith only [hqS]
      · have hmem : sign * slope p q ∈ right :=
          Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqR⟩, rfl⟩
        have hqS := hsR.trans_le (Finset.min'_le right _ hmem)
        change s < sign * ((q 1 - p 1) / (q 0 - p 0)) at hqS
        rw [← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hqR)] at hqS
        linarith only [hqS]
    · refine ⟨-axis 0, fun q hq hqp => ?_⟩
      change -p 0 < -q 0
      rw [neg_lt_neg_iff]
      apply lt_of_le_of_ne _ (hne q hq hqp)
      exact le_of_not_gt fun e =>
        hR ⟨_, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, e⟩, rfl⟩⟩
  · refine ⟨axis 0, fun q hq hqp => ?_⟩
    change p 0 < q 0
    apply lt_of_le_of_ne _ (hne q hq hqp).symm
    exact le_of_not_gt fun e =>
      hL ⟨_, Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, e⟩, rfl⟩⟩

private theorem list_ends (L : List Point) (hL : 2 ≤ L.length)
    (hx : L.Pairwise (fun p q => p 0 < q 0)) :
    ∃ a d : Point, (∀ p ∈ [a, d], p ∈ L) ∧ a 0 < d 0 ∧
      L.head? = some a ∧ L.getLast? = some d := by
  cases L with
  | nil => simp at hL
  | cons a tail =>
    have hn : tail ≠ [] := by
      intro he
      simp [he] at hL
    let d := tail.getLast hn
    have hdt : d ∈ tail := List.getLast_mem hn
    refine ⟨a, d, ?_, (List.pairwise_cons.mp hx).1 d hdt, rfl, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl <;> simp [hdt]
    · have hl : tail.getLast? = some d := List.getLast?_eq_some_getLast hn
      simp [List.getLast?_cons, hl]

theorem polygon_of_cup_list {X : Finset Point} {L : List Point} (hL : IsCup L)
    (hlen : 2 ≤ L.length) (hmem : ∀ p ∈ L, p ∈ X)
    (hind : ConvexIndependent ℝ (fun p : (L.toFinset : Set Point) => (p : Point))) :
    HasPolygon X 2 L.length := by
  classical
  obtain ⟨a, d, hEnds, had, hFirst, hLast⟩ := list_ends L hlen hL.1
  have hsub : [a, d].toFinset ⊆ L.toFinset :=
    fun p hp => List.mem_toFinset.mpr (hEnds p (List.mem_toFinset.mp hp))
  refine ⟨[a, d], L, rfl, rfl, ?_, hL, hFirst.symm, hLast.symm, ?_, ?_, ?_⟩
  · simp [IsCap, edgeSlopes, had]
  · simpa using Finset.inter_eq_left.mpr hsub
  · intro p hp
    exact hmem p ((List.mem_append.mp hp).elim (hEnds p) id)
  · have hunion : ([a, d] ++ L).toFinset = L.toFinset := by
      rw [List.toFinset_append, Finset.union_eq_right.mpr hsub]
    exact hunion.symm ▸ hind

theorem polygon_of_cap_list {X : Finset Point} {L : List Point} (hL : IsCap L)
    (hlen : 2 ≤ L.length) (hmem : ∀ p ∈ L, p ∈ X)
    (hind : ConvexIndependent ℝ (fun p : (L.toFinset : Set Point) => (p : Point))) :
    HasPolygon X L.length 2 := by
  classical
  obtain ⟨a, d, hEnds, had, hFirst, hLast⟩ := list_ends L hlen hL.1
  have hsub : [a, d].toFinset ⊆ L.toFinset :=
    fun p hp => List.mem_toFinset.mpr (hEnds p (List.mem_toFinset.mp hp))
  refine ⟨L, [a, d], rfl, rfl, hL, ?_, hFirst, hLast, ?_, ?_, ?_⟩
  · simp [IsCup, edgeSlopes, had]
  · simpa [List.take_one, hFirst, hLast] using Finset.inter_eq_right.mpr hsub
  · intro p hp
    exact hmem p ((List.mem_append.mp hp).elim id (hEnds p))
  · have hunion : (L ++ [a, d]).toFinset = L.toFinset := by
      rw [List.toFinset_append, Finset.union_eq_left.mpr hsub]
    exact hunion.symm ▸ hind

end OMA.MO277192Geometry

/-!
# A polygon-forcing theorem

Source: yberman, https://mathoverflow.net/questions/277192

The cup–cap general-position convention gives the points distinct abscissae
and excludes collinear triples. A set is a cup or cap precisely when its
left-to-right triples all turn the same way. Two opposite turns with common
left and right endpoints give the quadrilateral with a three-point cap and
a three-point cup.
-/

namespace OMA.PolygonForcing

open scoped Classical

open OMA.S_mo_277192

def turn (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

noncomputable def isCupTurn (a b c : Point) : Bool :=
  decide (0 < turn a b c)

theorem turn_ne_zero {X : Finset Point} (hX : GeneralPosition X) {a b c : Point}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    turn a b c ≠ 0 := by
  intro hz
  have hab' : a ≠ b := fun h ↦ hab.ne (congrArg (fun p : Point ↦ p 0) h)
  have hbc' : b ≠ c := fun h ↦ hbc.ne (congrArg (fun p : Point ↦ p 0) h)
  have hac := hab.trans hbc
  have hac' : a ≠ c := fun h ↦ hac.ne (congrArg (fun p : Point ↦ p 0) h)
  have hdx : c 0 - a 0 ≠ 0 := sub_ne_zero.mpr hac.ne'
  let s := (b 0 - a 0) / (c 0 - a 0)
  have hEq : b = s • (c - a) + a := by
    ext i
    fin_cases i
    · change b 0 = s * (c 0 - a 0) + a 0
      dsimp [s]
      rw [div_mul_cancel₀ _ hdx]
      ring
    · change b 1 = s * (c 1 - a 1) + a 1
      dsimp [s]
      field_simp
      unfold turn at hz
      linarith
  have hLine : b ∈ affineSpan ℝ ({a, c} : Set Point) := by
    rw [hEq]
    exact smul_vsub_vadd_mem_affineSpan_pair s a c
  exact hX.2 a ha b hb c hc hab' hac' hbc'
    (by simpa only [Set.insert_comm] using collinear_insert_of_mem_affineSpan_pair hLine)

theorem cupTurn_iff_slope_lt {a b c : Point} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    isCupTurn a b c = true ↔ S_mo_277192.slope a b < S_mo_277192.slope b c := by
  unfold isCupTurn S_mo_277192.slope turn
  rw [decide_eq_true_eq, div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
  constructor <;> intro h <;> linarith only [h]

theorem capTurn_iff_slope_gt {a b c : Point} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hDet : turn a b c ≠ 0) :
    isCupTurn a b c = false ↔ S_mo_277192.slope b c < S_mo_277192.slope a b := by
  unfold isCupTurn S_mo_277192.slope
  rw [decide_eq_false_iff_not, div_lt_div_iff₀ (sub_pos.mpr hbc) (sub_pos.mpr hab)]
  have hcap :
      (c 1 - b 1) * (b 0 - a 0) < (b 1 - a 1) * (c 0 - b 0) ↔ turn a b c < 0 := by
    unfold turn
    constructor <;> intro h <;> linarith only [h]
  rw [hcap]
  exact ⟨fun h ↦ lt_of_le_of_ne (le_of_not_gt h) hDet, fun h ↦ not_lt_of_gt h⟩

theorem slope_lt_from_turn {a b c : Point} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : 0 < turn a b c) :
    S_mo_277192.slope a b < S_mo_277192.slope a c ∧
      S_mo_277192.slope a c < S_mo_277192.slope b c := by
  unfold S_mo_277192.slope turn at *
  constructor
  · rw [div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))]
    linarith only [h]
  · rw [div_lt_div_iff₀ (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr hbc)]
    linarith only [h]

theorem slope_gt_from_turn {a b c : Point} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : turn a b c < 0) :
    S_mo_277192.slope b c < S_mo_277192.slope a c ∧
      S_mo_277192.slope a c < S_mo_277192.slope a b := by
  unfold S_mo_277192.slope turn at *
  constructor
  · rw [div_lt_div_iff₀ (sub_pos.mpr hbc) (sub_pos.mpr (hab.trans hbc))]
    linarith only [h]
  · rw [div_lt_div_iff₀ (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr hab)]
    linarith only [h]

private abbrev Coloring := Point → Point → Point → Bool

/-- All ordered triples of a chain have the same color. -/
def Chain (shade : Point → Point → Point → Bool) (color : Bool) (Y : Finset Point) : Prop :=
  ∀ ⦃a b c : Point⦄, a ∈ Y → b ∈ Y → c ∈ Y → (a 0) < (b 0) → (b 0) < (c 0) →
    shade a b c = color

private theorem chain_subset {shade : Coloring} {color : Bool} {X Y : Finset Point}
    (h : Chain shade color X) (hYX : Y ⊆ X) : Chain shade color Y := by
  intro a b c ha hb hc hab hbc
  exact h (hYX ha) (hYX hb) (hYX hc) hab hbc

private theorem short_chain (shade : Coloring) (color : Bool) (Y : Finset Point)
    (hY : Y.card ≤ 2) : Chain shade color Y := by
  intro a b c ha hb hc hab hbc
  have : 2 < Y.card :=
    Finset.two_lt_card.mpr
      ⟨a, ha, b, hb, c, hc, fun h ↦ hab.ne (congrArg (fun q : Point => q 0) h),
        fun h ↦ (hab.trans hbc).ne (congrArg (fun q : Point => q 0) h),
        fun h ↦ hbc.ne (congrArg (fun q : Point => q 0) h)⟩
  omega

private noncomputable def chainSize (shade : Coloring) (color : Bool) (Y : Finset Point) : ℕ :=
  (Y.powerset.filter (Chain shade color)).sup Finset.card

private theorem card_le_chainSize {shade : Coloring} {color : Bool} {Y T : Finset Point}
    (hTY : T ⊆ Y) (hT : Chain shade color T) : T.card ≤ chainSize shade color Y :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTY, hT⟩)

private theorem chainSize_mono {shade : Coloring} {color : Bool} {X Y : Finset Point}
    (hYX : Y ⊆ X) : chainSize shade color Y ≤ chainSize shade color X := by
  apply Finset.sup_le
  intro T hT
  obtain ⟨hTY, hmono⟩ := Finset.mem_filter.mp hT
  exact card_le_chainSize ((Finset.mem_powerset.mp hTY).trans hYX) hmono

private theorem exists_longest_chain (shade : Coloring) (color : Bool) (Y : Finset Point) :
    ∃ T ⊆ Y, Chain shade color T ∧ T.card = chainSize shade color Y := by
  have h : (Y.powerset.filter (Chain shade color)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), short_chain shade color ∅ (by simp)⟩⟩
  obtain ⟨T, hT, hcard⟩ := Finset.exists_mem_eq_sup _ h Finset.card
  exact ⟨T, Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2,
    hcard.symm⟩

private theorem two_le_chainSize (shade : Coloring) (color : Bool) {Y : Finset Point}
    (hY : 2 ≤ Y.card) : 2 ≤ chainSize shade color Y := by
  obtain ⟨T, hTY, hT⟩ := Finset.exists_subset_card_eq hY
  exact hT ▸ card_le_chainSize hTY (short_chain shade color T hT.le)

private theorem chainSize_le_erase_add_one (shade : Coloring) (color : Bool)
    (Y : Finset Point) (p : Point) :
    chainSize shade color Y ≤ chainSize shade color (Y.erase p) + 1 := by
  obtain ⟨T, hTY, hT, hcard⟩ := exists_longest_chain shade color Y
  have hl := card_le_chainSize (Finset.erase_subset_erase p hTY)
    (chain_subset hT (Finset.erase_subset p T))
  by_cases hp : p ∈ T
  · have h := Finset.card_erase_add_one hp
    omega
  · rw [Finset.erase_eq_of_notMem hp] at hl
    omega

private def Splits (shade : Coloring) (X : Finset Point) : Prop :=
  ∀ Y ⊆ X, 2 < Y.card →
    ∃ p ∈ Y, (∃ a ∈ Y, (a 0) < (p 0)) ∧ (∃ c ∈ Y, (p 0) < (c 0)) ∧
      ∃ color, ∀ ⦃a b c : Point⦄, a ∈ Y → b ∈ Y → c ∈ Y →
        (a 0) < (b 0) → (b 0) < (c 0) → (a 0) < (p 0) → (p 0) < (c 0) → shade a b c = color

private theorem merge_chains {shade : Coloring} {color : Bool}
    {X A B : Finset Point} {p : Point} (hp : p ∈ X)
    (hx : ∀ ⦃a b : Point⦄, a ∈ X → b ∈ X → (a 0) = (b 0) → a = b)
    (hSplit : ∀ ⦃a b c : Point⦄, a ∈ X → b ∈ X → c ∈ X →
      (a 0) < (b 0) → (b 0) < (c 0) → (a 0) < (p 0) → (p 0) < (c 0) → shade a b c = color)
    (hAX : A ⊆ X) (hBX : B ⊆ X)
    (hA : Chain shade color A) (hB : Chain shade color B)
    (hAL : ∀ q ∈ A, (q 0) ≤ (p 0)) (hBR : ∀ q ∈ B, (p 0) ≤ (q 0))
    (hpAgree : p ∈ A ↔ p ∈ B) : Chain shade color (A ∪ B) := by
  have hsub := Finset.union_subset hAX hBX
  have memLeft : ∀ ⦃q : Point⦄, q ∈ A ∪ B → (q 0) ≤ (p 0) → q ∈ A := by
    intro q hq hqp
    rcases Finset.mem_union.mp hq with hq | hq
    · exact hq
    · have : q = p := hx (hBX hq) hp (le_antisymm hqp (hBR q hq))
      subst q
      exact hpAgree.mpr hq
  have memRight : ∀ ⦃q : Point⦄, q ∈ A ∪ B → (p 0) ≤ (q 0) → q ∈ B := by
    intro q hq hqp
    rcases Finset.mem_union.mp hq with hq | hq
    · have : q = p := hx (hAX hq) hp (le_antisymm (hAL q hq) hqp)
      subst q
      exact hpAgree.mp hq
    · exact hq
  intro a b c ha hb hc hab hbc
  by_cases hcp : (c 0) ≤ (p 0)
  · exact hA (memLeft ha ((hab.trans hbc).le.trans hcp))
      (memLeft hb (hbc.le.trans hcp)) (memLeft hc hcp) hab hbc
  by_cases hpa : (p 0) ≤ (a 0)
  · exact hB (memRight ha hpa) (memRight hb (hpa.trans hab.le))
      (memRight hc (hpa.trans (hab.trans hbc).le)) hab hbc
  exact hSplit (hsub ha) (hsub hb) (hsub hc) hab hbc (lt_of_not_ge hpa) (lt_of_not_ge hcp)

private theorem product_bound (shade : Coloring) (X : Finset Point)
    (hX : ∀ ⦃a b : Point⦄, a ∈ X → b ∈ X → (a 0) = (b 0) → a = b)
    (hS : Splits shade X) :
    ∀ Y ⊆ X, 2 ≤ Y.card → 2 * Y.card ≤ chainSize shade true Y * chainSize shade false Y := by
  intro Y
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    intro hYX hY
    have htrue := two_le_chainSize shade true hY
    have hfalse := two_le_chainSize shade false hY
    by_cases hY2 : Y.card = 2
    · rw [hY2]
      exact Nat.mul_le_mul htrue hfalse
    have hY3 : 2 < Y.card := by omega
    obtain ⟨p, hp, ⟨left, hl, hlp⟩, ⟨right, hr, hpr⟩, color, hSplit⟩ := hS Y hYX hY3
    let L := Y.filter (fun q ↦ (q 0) ≤ (p 0))
    let R := Y.filter (fun q ↦ (p 0) ≤ (q 0))
    have hLY : L ⊆ Y := Finset.filter_subset _ _
    have hRY : R ⊆ Y := Finset.filter_subset _ _
    have hLp : p ∈ L := Finset.mem_filter.mpr ⟨hp, le_refl _⟩
    have hRp : p ∈ R := Finset.mem_filter.mpr ⟨hp, le_refl _⟩
    have hL : L ⊂ Y := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hLY, ?_⟩
      intro heq
      have hmem : right ∈ L := heq.symm ▸ hr
      exact (not_le_of_gt hpr) (Finset.mem_filter.mp hmem).2
    have hR : R ⊂ Y := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hRY, ?_⟩
      intro heq
      have hmem : left ∈ R := heq.symm ▸ hl
      exact (not_le_of_gt hlp) (Finset.mem_filter.mp hmem).2
    have hL2 : 2 ≤ L.card := Finset.one_lt_card.mpr
      ⟨left, Finset.mem_filter.mpr ⟨hl, hlp.le⟩, p, hLp,
        fun he ↦ hlp.ne (congrArg (fun q : Point => q 0) he)⟩
    have hR2 : 2 ≤ R.card := Finset.one_lt_card.mpr
      ⟨right, Finset.mem_filter.mpr ⟨hr, hpr.le⟩, p, hRp,
        fun he ↦ hpr.ne (congrArg (fun q : Point => q 0) he).symm⟩
    have hLR : L ∪ R = Y := by
      ext q
      exact ⟨fun hq ↦ Finset.union_subset hLY hRY hq, fun hq ↦ Finset.mem_union.mpr
        ((le_total (q 0) (p 0)).imp (fun h ↦ Finset.mem_filter.mpr ⟨hq, h⟩)
          (fun h ↦ Finset.mem_filter.mpr ⟨hq, h⟩))⟩
    have hInter : L ∩ R = {p} := by
      ext q
      constructor
      · intro hq
        obtain ⟨hqL, hqR⟩ := Finset.mem_inter.mp hq
        exact Finset.mem_singleton.mpr (hX (hYX (hLY hqL)) (hYX hp)
          (le_antisymm (Finset.mem_filter.mp hqL).2 (Finset.mem_filter.mp hqR).2))
      · intro hq
        obtain rfl := Finset.mem_singleton.mp hq
        exact Finset.mem_inter.mpr ⟨hLp, hRp⟩
    have merge {A B : Finset Point} (hAL : A ⊆ L) (hBR : B ⊆ R)
        (hA : Chain shade color A) (hB : Chain shade color B) (hag : p ∈ A ↔ p ∈ B) :
        (A ∪ B).card ≤ chainSize shade color Y :=
      card_le_chainSize (Finset.union_subset (hAL.trans hLY) (hBR.trans hRY))
        (merge_chains hp (by
          intro a b ha hb h
          exact hX (hYX ha) (hYX hb) h) hSplit
          (hAL.trans hLY) (hBR.trans hRY) hA hB
          (fun q hq ↦ (Finset.mem_filter.mp (hAL hq)).2)
          (fun q hq ↦ (Finset.mem_filter.mp (hBR hq)).2) hag)
    have interOne {A B : Finset Point} (hAL : A ⊆ L) (hBR : B ⊆ R) :
        A ∩ B ⊆ {p} := hInter ▸ Finset.inter_subset_inter hAL hBR
    have interEmpty {A B : Finset Point} (hAL : A ⊆ L) (hBR : B ⊆ R)
        (hnot : p ∉ A ∨ p ∉ B) : A ∩ B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain rfl := Finset.mem_singleton.mp (interOne hAL hBR hq)
      exact hnot.elim (fun h ↦ h (Finset.mem_inter.mp hq).1)
        (fun h ↦ h (Finset.mem_inter.mp hq).2)
    have mergeNoPivot :
        chainSize shade color (L.erase p) + chainSize shade color (R.erase p) ≤
          chainSize shade color Y := by
      obtain ⟨A, hA, hmA, hcA⟩ := exists_longest_chain shade color (L.erase p)
      obtain ⟨B, hB, hmB, hcB⟩ := exists_longest_chain shade color (R.erase p)
      have hAL := hA.trans (Finset.erase_subset p L)
      have hBR := hB.trans (Finset.erase_subset p R)
      have hnA : p ∉ A := fun h ↦ Finset.notMem_erase p L (hA h)
      have hnB : p ∉ B := fun h ↦ Finset.notMem_erase p R (hB h)
      have h := merge hAL hBR hmA hmB ⟨fun h ↦ (hnA h).elim, fun h ↦ (hnB h).elim⟩
      have hcard := Finset.card_union_add_card_inter A B
      rw [interEmpty hAL hBR (Or.inl hnA), Finset.card_empty] at hcard
      omega
    have mergeWithPivot :
        chainSize shade color L + chainSize shade color R ≤ chainSize shade color Y + 1 := by
      obtain ⟨A, hA, hmA, hcA⟩ := exists_longest_chain shade color L
      obtain ⟨B, hB, hmB, hcB⟩ := exists_longest_chain shade color R
      by_cases hA' : p ∈ A
      · by_cases hB' : p ∈ B
        · have h := merge hA hB hmA hmB ⟨fun _ ↦ hB', fun _ ↦ hA'⟩
          have hInterCard := Finset.card_le_card (interOne hA hB)
          have hCard := Finset.card_union_add_card_inter A B
          simp only [Finset.card_singleton] at hInterCard
          omega
        · have hA0 := (Finset.erase_subset p A).trans hA
          have hnA : p ∉ A.erase p := Finset.notMem_erase _ _
          have h := merge hA0 hB (chain_subset hmA (Finset.erase_subset p A)) hmB
            ⟨fun hq ↦ (hnA hq).elim, fun hq ↦ (hB' hq).elim⟩
          have hCard := Finset.card_union_add_card_inter (A.erase p) B
          rw [interEmpty hA0 hB (Or.inl hnA), Finset.card_empty] at hCard
          have hErase := Finset.card_erase_add_one hA'
          omega
      · by_cases hB' : p ∈ B
        · have hB0 := (Finset.erase_subset p B).trans hB
          have hnB : p ∉ B.erase p := Finset.notMem_erase _ _
          have h := merge hA hB0 hmA (chain_subset hmB (Finset.erase_subset p B))
            ⟨fun hq ↦ (hA' hq).elim, fun hq ↦ (hnB hq).elim⟩
          have hCard := Finset.card_union_add_card_inter A (B.erase p)
          rw [interEmpty hA hB0 (Or.inl hA'), Finset.card_empty] at hCard
          have hErase := Finset.card_erase_add_one hB'
          omega
        · have h := merge hA hB hmA hmB ⟨fun hq ↦ (hA' hq).elim, fun hq ↦ (hB' hq).elim⟩
          have hCard := Finset.card_union_add_card_inter A B
          rw [interEmpty hA hB (Or.inl hA'), Finset.card_empty] at hCard
          omega
    let C := chainSize shade color Y
    let U := chainSize shade (!color) Y
    have hU : 2 ≤ U := two_le_chainSize shade (!color) hY
    have child (T : Finset Point) (hTY : T ⊂ Y) :
        2 * T.card ≤ chainSize shade color T * U := by
      by_cases hT : 2 ≤ T.card
      · have hind := ih T hTY (hTY.subset.trans hYX) hT
        have hMono : chainSize shade (!color) T ≤ U := chainSize_mono hTY.subset
        have hMul := Nat.mul_le_mul_left (chainSize shade color T) hMono
        cases color <;> simp_all only [Bool.not_true, Bool.not_false] <;>
          exact le_trans (by simpa only [Nat.mul_comm] using hind) hMul
      · have heq : chainSize shade color T = T.card := by
          obtain ⟨A, hA, _, hcA⟩ := exists_longest_chain shade color T
          exact le_antisymm (hcA ▸ Finset.card_le_card hA)
            (card_le_chainSize (Finset.Subset.refl T) (short_chain shade color T (by omega)))
        rw [heq, Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ hU
    have partition (P Q : Finset Point) (hP : P ⊂ Y) (hQ : Q ⊂ Y)
        (hUnion : P ∪ Q = Y) (hSize : chainSize shade color P + chainSize shade color Q ≤ C) :
        2 * Y.card ≤ C * U := by
      calc
        2 * Y.card ≤ 2 * P.card + 2 * Q.card := by
          have hCard := Finset.card_union_le P Q
          rw [hUnion] at hCard
          omega
        _ ≤ chainSize shade color P * U + chainSize shade color Q * U :=
          Nat.add_le_add (child P hP) (child Q hQ)
        _ ≤ C * U := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ hSize
    have hResult : 2 * Y.card ≤ C * U := by
      by_cases hlDrop : chainSize shade color (L.erase p) < chainSize shade color L
      · apply partition (L.erase p) R ((Finset.erase_subset p L).trans_ssubset hL) hR
        · rw [Finset.erase_union_of_mem hRp, hLR]
        · omega
      by_cases hrDrop : chainSize shade color (R.erase p) < chainSize shade color R
      · apply partition L (R.erase p) hL ((Finset.erase_subset p R).trans_ssubset hR)
        · rw [Finset.union_comm L, Finset.erase_union_of_mem hLp, Finset.union_comm R, hLR]
        · omega
      exact partition L R hL hR hLR (by omega)
    cases color <;> simpa only [C, U, Bool.not_true, Bool.not_false, Nat.mul_comm] using hResult

/-- Common extreme points and opposite turns identify a (3,3)-polygon. -/
def BalancedQuad (X : Finset Point) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X,
    a 0 < b 0 ∧ b 0 < d 0 ∧ a 0 < c 0 ∧ c 0 < d 0 ∧
      isCupTurn a b d ≠ isCupTurn a c d

private def heightAboveChord (a c q : Point) : ℝ :=
  (c 0 - a 0) * (q 1 - a 1) - (c 1 - a 1) * (q 0 - a 0)

private theorem geometric_split (X : Finset Point) (hX : GeneralPosition X)
    (hNoQuad : ¬ BalancedQuad X) : Splits isCupTurn X := by
  intro Y hYX hY
  have hne : Y.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨left, hleft, hmin⟩ := Finset.exists_min_image Y (fun p : Point ↦ p 0) hne
  obtain ⟨right, hright, hmax⟩ := Finset.exists_max_image Y (fun p : Point ↦ p 0) hne
  have hnot : ¬ Y ⊆ ({left, right} : Finset Point) := by
    intro hsub
    have hh := Finset.card_le_card hsub
    have hpair : ({left, right} : Finset Point).card ≤ 2 := by
      by_cases heq : left = right <;> simp [heq]
    omega
  obtain ⟨q, hq, hqnot⟩ := Finset.not_subset.mp hnot
  have hlq : left 0 < q 0 := lt_of_le_of_ne (hmin q hq) (fun heq ↦
    hqnot (by simp [← hX.1 (hYX hleft) (hYX hq) heq]))
  have hqr : q 0 < right 0 := lt_of_le_of_ne (hmax q hq) (fun heq ↦
    hqnot (by simp [hX.1 (hYX hq) (hYX hright) heq]))
  have hNZ : heightAboveChord left right q ≠ 0 := by
    have hEq : heightAboveChord left right q = -turn left q right := by
      unfold heightAboveChord turn
      ring
    rw [hEq]
    exact neg_ne_zero.mpr (turn_ne_zero hX (hYX hleft) (hYX hq) (hYX hright) hlq hqr)
  obtain ⟨s, hs, hsq⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * heightAboveChord left right q := by
    rcases lt_or_gt_of_ne hNZ with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  let height : Point → ℝ := fun v ↦ s * heightAboveChord left right v
  have hHeightLeft : height left = 0 := by simp [height, heightAboveChord]
  have hHeightRight : height right = 0 := by
    unfold height heightAboveChord
    ring
  obtain ⟨p, hp, hTop⟩ := Finset.exists_max_image Y height hne
  have hPos : 0 < height p := hsq.trans_le (hTop q hq)
  have hLeft : left 0 < p 0 := lt_of_le_of_ne (hmin p hp) (fun heq ↦ by
    have hh : left = p := hX.1 (hYX hleft) (hYX hp) heq
    simp [← hh, hHeightLeft] at hPos)
  have hRight : p 0 < right 0 := lt_of_le_of_ne (hmax p hp) (fun heq ↦ by
    have hh : p = right := hX.1 (hYX hp) (hYX hright) heq
    simp [hh, hHeightRight] at hPos)
  refine ⟨p, hp, ⟨left, hleft, hLeft⟩, ⟨right, hright, hRight⟩, decide (s < 0), ?_⟩
  intro a b c ha hb hc hab hbc hap hpc
  have hEq : isCupTurn a b c = isCupTurn a p c := by
    by_contra hNe
    exact hNoQuad ⟨a, hYX ha, b, hYX hb, p, hYX hp, c, hYX hc, hab, hbc, hap, hpc, hNe⟩
  rw [hEq]
  have hDetNonzero := turn_ne_zero hX (hYX ha) (hYX hp) (hYX hc) hap hpc
  have hIdentity :
      (c 0 - p 0) * (height p - height a) + (p 0 - a 0) * (height p - height c) =
        -(right 0 - left 0) * (s * turn a p c) := by
    unfold height heightAboveChord turn
    ring
  have hNonneg : 0 ≤ -(right 0 - left 0) * (s * turn a p c) := by
    rw [← hIdentity]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hpc.le) (sub_nonneg.mpr (hTop a ha)))
      (mul_nonneg (sub_nonneg.mpr hap.le) (sub_nonneg.mpr (hTop c hc)))
  have hProd : s * turn a p c ≤ 0 := by
    by_contra! h
    have hneg := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr (hLeft.trans hRight))) h
    exact (not_lt_of_ge hNonneg) hneg
  rcases hs with hs | hs
  · rw [hs, one_mul] at hProd
    have hNeg : turn a p c < 0 := lt_of_le_of_ne hProd hDetNonzero
    simp [isCupTurn, hs, not_lt_of_gt hNeg]
  · rw [hs, neg_one_mul] at hProd
    have hPos : 0 < turn a p c := lt_of_le_of_ne (by linarith) hDetNonzero.symm
    simp [isCupTurn, hs, hPos]

private theorem pairwise_edge_slopes {rel : ℝ → ℝ → Prop} [Trans rel rel rel]
    (L : List Point) (hSorted : L.Pairwise (fun a b ↦ a 0 < b 0))
    (hLocal : ∀ ⦃a b c : Point⦄, a ∈ L → b ∈ L → c ∈ L → a 0 < b 0 → b 0 < c 0 →
      rel (S_mo_277192.slope a b) (S_mo_277192.slope b c)) :
    (edgeSlopes L).Pairwise rel := by
  apply List.isChain_iff_pairwise.mp
  rw [List.isChain_iff_getElem]
  intro i hi
  have h2 : i + 2 < L.length := by
    simp only [edgeSlopes, List.length_map, List.length_zip, List.length_tail] at hi
    omega
  have h1 : i + 1 < L.length := by omega
  have h0 : i < L.length := by omega
  have hs := List.pairwise_iff_getElem.mp hSorted
  have hab := hs i (i + 1) h0 h1 (by omega)
  have hbc := hs (i + 1) (i + 2) h1 h2 (by omega)
  simpa only [edgeSlopes, List.getElem_map, List.getElem_zip, List.getElem_tail] using
    hLocal (List.getElem_mem h0) (List.getElem_mem h1) (List.getElem_mem h2) hab hbc

private theorem exists_sorted_chain {X Y : Finset Point} (hX : GeneralPosition X) (hY : Y ⊆ X)
    (color : Bool) (hChain : Chain isCupTurn color Y) :
    ∃ L : List Point, L.length = Y.card ∧ L.toFinset = Y ∧
      (if color then IsCup L else IsCap L) := by
  let order : {p : Point // p ∈ Y} → {p : Point // p ∈ Y} → Prop :=
    fun a b ↦ a.val 0 ≤ b.val 0
  have hinj {a b : {p : Point // p ∈ Y}} (h : a.val 0 = b.val 0) : a = b :=
    Subtype.ext (hX.1 (hY a.property) (hY b.property) h)
  let _ : DecidableRel order := fun a b ↦ inferInstanceAs (Decidable (a.val 0 ≤ b.val 0))
  let _ : IsTrans _ order := ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₁ h₂⟩
  let _ : Std.Total order := ⟨fun a b ↦ le_total (a.val 0) (b.val 0)⟩
  let _ : Std.Antisymm order := ⟨fun _ _ h₁ h₂ ↦ hinj (le_antisymm h₁ h₂)⟩
  let ordered := Y.attach.sort order
  let L : List Point := ordered.map Subtype.val
  have hLq : ∀ q : Point, q ∈ L ↔ q ∈ Y := by
    intro q
    simp [L, ordered]
  have hCard : L.length = Y.card := by
    simp [L, ordered]
  have hFinset : L.toFinset = Y := by
    ext q
    simpa using hLq q
  have hSorted : L.Pairwise (fun a b ↦ a 0 < b 0) := by
    have hLE : ordered.Pairwise order := Finset.pairwise_sort _ order
    have hNE : ordered.Pairwise (· ≠ ·) := Finset.sort_nodup _ order
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hLE i j hi hj hij)
      (fun h ↦ List.pairwise_iff_getElem.mp hNE i j hi hj hij (hinj h))
  refine ⟨L, hCard, hFinset, ?_⟩
  cases color
  · change IsCap L
    refine ⟨hSorted, pairwise_edge_slopes L hSorted ?_⟩
    intro a b c ha hb hc hab hbc
    have haY := (hLq a).mp ha
    have hbY := (hLq b).mp hb
    have hcY := (hLq c).mp hc
    exact (capTurn_iff_slope_gt hab hbc
      (turn_ne_zero hX (hY haY) (hY hbY) (hY hcY) hab hbc)).mp
      (hChain haY hbY hcY hab hbc)
  · change IsCup L
    refine ⟨hSorted, pairwise_edge_slopes L hSorted ?_⟩
    intro a b c ha hb hc hab hbc
    exact (cupTurn_iff_slope_lt hab hbc).mp
      (hChain ((hLq a).mp ha) ((hLq b).mp hb) ((hLq c).mp hc) hab hbc)


private theorem polygon_of_balanced_quad {X : Finset Point} (hX : GeneralPosition X)
    (hQuad : BalancedQuad X) : HasPolygon X 3 3 := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hbd, hac, hcd, hopposite⟩ := hQuad
  cases hbTurn : isCupTurn a b d <;> cases hcTurn : isCupTurn a c d <;>
    simp only [hbTurn, hcTurn, ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
      not_true_eq_false] at hopposite
  · exact OMA.MO277192Geometry.balanced_of_slopes ha hb hc hd hab hbd hac hcd
      ((capTurn_iff_slope_gt hab hbd (turn_ne_zero hX ha hb hd hab hbd)).mp hbTurn)
      ((cupTurn_iff_slope_lt hac hcd).mp hcTurn)
  · exact OMA.MO277192Geometry.balanced_of_slopes ha hc hb hd hac hcd hab hbd
      ((capTurn_iff_slope_gt hac hcd (turn_ne_zero hX ha hc hd hac hcd)).mp hcTurn)
      ((cupTurn_iff_slope_lt hab hbd).mp hbTurn)

private theorem polygon_of_cup_chain {X Y : Finset Point} (hX : GeneralPosition X) (hY : Y ⊆ X)
    (hChain : Chain isCupTurn true Y) (hLen : 2 ≤ Y.card) : HasPolygon X 2 Y.card := by
  obtain ⟨L, hCard, hSet, hCup⟩ := exists_sorted_chain hX hY true hChain
  have hMem : ∀ p ∈ L, p ∈ X := by
    intro p hp
    exact hY (hSet ▸ List.mem_toFinset.mpr hp)
  have hIndependent := OMA.MO277192Geometry.cup_or_cap_independent Y 1
    (by
      intro a ha b hb heq
      exact hX.1 (hY ha) (hY hb) heq) (by
      intro a ha b hb c hc hab hbc
      simpa only [one_mul] using (cupTurn_iff_slope_lt hab hbc).mp (hChain ha hb hc hab hbc))
  have hPoly := OMA.MO277192Geometry.polygon_of_cup_list hCup (by omega) hMem (by
    rw [hSet]
    exact hIndependent)
  simpa only [hCard] using hPoly

private theorem polygon_of_cap_chain {X Y : Finset Point} (hX : GeneralPosition X) (hY : Y ⊆ X)
    (hChain : Chain isCupTurn false Y) (hLen : 2 ≤ Y.card) : HasPolygon X Y.card 2 := by
  obtain ⟨L, hCard, hSet, hCap⟩ := exists_sorted_chain hX hY false hChain
  have hMem : ∀ p ∈ L, p ∈ X := by
    intro p hp
    exact hY (hSet ▸ List.mem_toFinset.mpr hp)
  have hIndependent := OMA.MO277192Geometry.cup_or_cap_independent Y (-1)
    (by
      intro a ha b hb heq
      exact hX.1 (hY ha) (hY hb) heq) (by
      intro a ha b hb c hc hab hbc
      have h := (capTurn_iff_slope_gt hab hbc
        (turn_ne_zero hX (hY ha) (hY hb) (hY hc) hab hbc)).mp (hChain ha hb hc hab hbc)
      simpa only [neg_one_mul, neg_lt_neg_iff] using h)
  have hPoly := OMA.MO277192Geometry.polygon_of_cap_list hCap (by omega) hMem (by
    rw [hSet]
    exact hIndependent)
  simpa only [hCard] using hPoly

theorem forcing_bound : type_of% @OMA.S_mo_277192.main := by
  intro k l hk hl X hX hSize
  by_cases hQuad : BalancedQuad X
  · exact Or.inr (Or.inl (polygon_of_balanced_quad hX hQuad))
  have hCard : 2 ≤ X.card := by
    have hProd := Nat.mul_le_mul (show 2 ≤ k - 1 by omega) (show 2 ≤ l - 1 by omega)
    omega
  have hBound := product_bound isCupTurn X (by
    intro a b ha hb heq
    exact hX.1 ha hb heq)
    (geometric_split X hX hQuad) X (Finset.Subset.refl X) hCard
  by_cases hCap : k ≤ chainSize isCupTurn false X
  · obtain ⟨T, hTX, hT, hTcard⟩ := exists_longest_chain isCupTurn false X
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq (hTcard.symm ▸ hCap)
    have hPoly := polygon_of_cap_chain hX (hUT.trans hTX) (chain_subset hT hUT) (by omega)
    exact Or.inr (Or.inr (by simpa only [hUcard] using hPoly))
  by_cases hCup : l ≤ chainSize isCupTurn true X
  · obtain ⟨T, hTX, hT, hTcard⟩ := exists_longest_chain isCupTurn true X
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq (hTcard.symm ▸ hCup)
    have hPoly := polygon_of_cup_chain hX (hUT.trans hTX) (chain_subset hT hUT) (by omega)
    exact Or.inl (by simpa only [hUcard] using hPoly)
  have hSmall := Nat.mul_le_mul
    (show chainSize isCupTurn true X ≤ l - 1 by omega)
    (show chainSize isCupTurn false X ≤ k - 1 by omega)
  have hWrong : 2 * X.card ≤ (k - 1) * (l - 1) := by
    simpa only [Nat.mul_comm (l - 1) (k - 1)] using hBound.trans hSmall
  omega

end OMA.PolygonForcing

theorem OMA.solution : type_of% @OMA.S_mo_277192.main := by
  exact OMA.PolygonForcing.forcing_bound
