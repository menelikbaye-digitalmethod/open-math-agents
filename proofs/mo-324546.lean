import OMAStatements.S_mo_324546
import Mathlib

/-! A row recurrence and a sum of Kreweras determinants for the edges in a Young interval. -/

namespace Young324546

open OMA.S_mo_324546

/-- The top row determines which state contains a shape, including the empty state at zero. -/
theorem rowShapes_head {bs : List (ℕ × ℕ)} {j : ℕ} {s : List ℕ} (hs : s ∈ rowShapes bs j) :
    s.headD 0 = j := by
  cases bs with
  | nil =>
    by_cases h : j = 0
    · subst j
      have hz : s = [] := by simpa [rowShapes] using hs
      subst s
      rfl
    · simp [rowShapes, h] at hs
  | cons b bs =>
    obtain ⟨lo, hi⟩ := b
    by_cases h : lo ≤ j ∧ j ≤ hi
    · simp only [rowShapes, if_pos h, Finset.mem_biUnion, Finset.mem_image] at hs
      obtain ⟨_, _, t, _, rfl⟩ := hs
      rfl
    · simp [rowShapes, h] at hs

private theorem cons_states_disjoint (bs : List (ℕ × ℕ)) (j : ℕ) :
    ((Finset.range (j + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun q => (rowShapes bs q).image (List.cons j)) := by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hza
  obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hzb
  have hvu : v = u := (List.cons.inj he).2
  subst v
  exact hab ((rowShapes_head hu).symm.trans (rowShapes_head hv))

/-- Both components of the recurrence count what their states represent. -/
theorem rowDP_correct (bs : List (ℕ × ℕ)) (j : ℕ) :
    (rowDP bs j).1 = (rowShapes bs j).card ∧
    (rowDP bs j).2 = ∑ s ∈ rowShapes bs j, removableCount bs s := by
  induction bs generalizing j with
  | nil =>
    by_cases h : j = 0 <;> simp [rowDP, rowShapes, removableCount, h]
  | cons b bs ih =>
    obtain ⟨lo, hi⟩ := b
    by_cases h : lo ≤ j ∧ j ≤ hi
    · simp only [rowDP, rowShapes, if_pos h]
      constructor
      · rw [Finset.card_biUnion (cons_states_disjoint bs j)]
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.card_image_of_injective _ (List.cons_injective (a := j))]
        exact (ih q).1
      · rw [Finset.sum_biUnion (cons_states_disjoint bs j)]
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_image (List.cons_injective (a := j)).injOn, (ih q).1, (ih q).2]
        have hextra : (∑ t ∈ rowShapes bs q, if lo < j ∧ t.headD 0 < j then 1 else 0) =
            if lo < j ∧ q < j then (rowShapes bs q).card else 0 := by
          trans ∑ _t ∈ rowShapes bs q, (if lo < j ∧ q < j then 1 else 0)
          · exact Finset.sum_congr rfl (fun t ht => by rw [rowShapes_head ht])
          · by_cases hc : lo < j ∧ q < j <;> simp [hc]
        simp only [removableCount, Finset.sum_add_distrib, hextra, Nat.add_comm]
    · simp [rowDP, rowShapes, h]

/-- Distinct top-row states partition the entire interval. -/
theorem interval_corner_sum (bs : List (ℕ × ℕ)) :
    (∑ j ∈ heights bs, (rowDP bs j).2) = ∑ s ∈ intervalRows bs, removableCount bs s := by
  have disj : ((heights bs : Finset ℕ) : Set ℕ).PairwiseDisjoint (rowShapes bs) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr (fun _ ha hb =>
      hab ((rowShapes_head ha).symm.trans (rowShapes_head hb)))
  rw [intervalRows, Finset.sum_biUnion disj]
  exact Finset.sum_congr rfl (fun j _ => (rowDP_correct bs j).2)

end Young324546

namespace Young324546

open OMA.S_mo_324546

private def Fits (bs : List (ℕ × ℕ)) (s : List ℕ) : Prop :=
  s.length = bs.length ∧ (∀ t : ℕ, s.getD (t + 1) 0 ≤ s.getD t 0) ∧
    ∀ t : ℕ, t < bs.length →
      (bs.getD t (0, 0)).1 ≤ s.getD t 0 ∧ s.getD t 0 ≤ (bs.getD t (0, 0)).2

private theorem fits_cons (b : ℕ × ℕ) (j : ℕ) (bs : List (ℕ × ℕ)) (s : List ℕ) :
    Fits (b :: bs) (j :: s) ↔
      (b.1 ≤ j ∧ j ≤ b.2) ∧ s.getD 0 0 ≤ j ∧ Fits bs s := by
  constructor
  · rintro ⟨hlen, hmono, hbounds⟩
    exact ⟨hbounds 0 (by simp), hmono 0, Nat.succ.inj hlen,
      fun t => hmono (t + 1), fun t ht => hbounds (t + 1) (by simpa using ht)⟩
  · rintro ⟨hb, hj, hlen, hmono, hbounds⟩
    refine ⟨congrArg Nat.succ hlen, ?_, ?_⟩
    · intro t
      cases t with
      | zero => exact hj
      | succ t => exact hmono t
    · intro t ht
      cases t with
      | zero => exact hb
      | succ t => exact hbounds t (by simpa using ht)

private theorem mem_rowShapes_coords (bs : List (ℕ × ℕ)) (s : List ℕ) (j : ℕ) :
    s ∈ rowShapes bs j ↔ s.getD 0 0 = j ∧ Fits bs s := by
  induction bs generalizing s j with
  | nil => cases s <;> cases j <;> simp [rowShapes, Fits]
  | cons b bs ih =>
    rcases b with ⟨lo, hi⟩
    cases s with
    | nil => by_cases h : lo ≤ j ∧ j ≤ hi <;> simp [rowShapes, Fits, h]
    | cons i s =>
      by_cases h : lo ≤ j ∧ j ≤ hi
      · simp [rowShapes, h, fits_cons, ih]
        grind
      · simp [rowShapes, h, fits_cons]
        grind

/-- Row lists in the interval are exactly the decreasing lists between its two boundaries. -/
theorem mem_intervalRows_iff_coords (bs : List (ℕ × ℕ)) (s : List ℕ) :
    s ∈ intervalRows bs ↔ s.length = bs.length ∧
      (∀ t : ℕ, s.getD (t + 1) 0 ≤ s.getD t 0) ∧
      ∀ t : ℕ, t < bs.length →
        (bs.getD t (0, 0)).1 ≤ s.getD t 0 ∧ s.getD t 0 ≤ (bs.getD t (0, 0)).2 := by
  change s ∈ intervalRows bs ↔ Fits bs s
  simp only [intervalRows, Finset.mem_biUnion, mem_rowShapes_coords]
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h
  · intro h
    refine ⟨s.getD 0 0, ?_, rfl, h⟩
    cases bs with
    | nil =>
      have hs : s = [] := by simpa using h.1
      subst s
      simp [heights]
    | cons b bs =>
      have hb := (h.2.2 0 (by simp)).2
      simpa [heights] using hb

end Young324546

namespace Young324546

open OMA.S_mo_324546

/-- Interval elements with a removable cell in their zero-based row `i`. -/
def markedShapes (bs : List (ℕ × ℕ)) (i : ℕ) : Finset (List ℕ) :=
  (intervalRows bs).filter fun s =>
    (bs.getD i (0, 0)).1 < s.getD i 0 ∧ s.getD (i + 1) 0 < s.getD i 0

end Young324546

namespace OMA.S_mo_324546

@[simp] theorem shiftBounds_length (bs : List (ℕ × ℕ)) (i : ℕ) :
    (shiftBounds bs i).length = bs.length := by simp [shiftBounds]

theorem shiftBounds_getD (bs : List (ℕ × ℕ)) (i t : ℕ) (ht : t < bs.length) :
    (shiftBounds bs i).getD t (0, 0) =
      shiftBound (bs.getD i (0, 0)) i t (bs.getD t (0, 0)) := by
  rw [List.getD_eq_getElem _ _ (by simpa using ht)]
  simp only [shiftBounds, List.getElem_ofFn]

/-- Both bounding partitions are weakly decreasing on their rows. -/
theorem young_bounds_antitone {bs : List (ℕ × ℕ)} (hbs : IsYoungInterval bs)
    {i j : ℕ} (hij : i ≤ j) (hj : j < bs.length) :
    (bs.getD j (0, 0)).1 ≤ (bs.getD i (0, 0)).1 ∧
      (bs.getD j (0, 0)).2 ≤ (bs.getD i (0, 0)).2 := by
  have hi := hij.trans_lt hj
  have hcoord (f : (ℕ × ℕ) → ℕ) (hp : (bs.map f).Pairwise (fun x y => y ≤ x)) :
      f (bs.getD j (0, 0)) ≤ f (bs.getD i (0, 0)) := by
    rcases eq_or_lt_of_le hij with rfl | h
    · rfl
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      have hp' : bs.Pairwise (fun x y => f y ≤ f x) := List.pairwise_map.mp hp
      exact List.pairwise_iff_getElem.mp hp' i j hi hj h
  exact ⟨hcoord Prod.fst hbs.1, hcoord Prod.snd hbs.2.1⟩

theorem young_bounds_entry {bs : List (ℕ × ℕ)} (hbs : IsYoungInterval bs)
    {t : ℕ} (ht : t < bs.length) : (bs.getD t (0, 0)).1 ≤ (bs.getD t (0, 0)).2 := by
  rw [List.getD_eq_getElem _ _ ht]
  exact hbs.2.2 _ (List.getElem_mem ..)

/-- A nonempty marked-row range gives a genuine Young interval after the prefix shift. -/
theorem isYoungInterval_shiftBounds {bs : List (ℕ × ℕ)} (hbs : IsYoungInterval bs)
    {i : ℕ} (hi : i < bs.length)
    (hroom : (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2) :
    IsYoungInterval (shiftBounds bs i) := by
  let b (t : ℕ) := bs.getD t (0, 0)
  let f (t : Fin bs.length) := shiftBound (b i) i t.val (b t.val)
  have hdown {a c : Fin bs.length} (h : a < c) :
      (f c).1 ≤ (f a).1 ∧ (f c).2 ≤ (f a).2 := by
    have hbase : (b c).1 ≤ (b a).1 ∧ (b c).2 ≤ (b a).2 :=
      young_bounds_antitone hbs (Nat.le_of_lt h) c.isLt
    by_cases ha : a.val ≤ i
    · by_cases hc : c.val ≤ i
      · simp only [f, shiftBound, if_pos ha, if_pos hc]
        exact ⟨max_le_max_left _ (Nat.sub_le_sub_right hbase.1 1), Nat.sub_le_sub_right hbase.2 1⟩
      · have hleft : (b c).1 ≤ (b i).1 :=
          (young_bounds_antitone hbs (Nat.le_of_not_ge hc) c.isLt).1
        have hright : (b i).2 ≤ (b a).2 := (young_bounds_antitone hbs ha hi).2
        simp only [f, shiftBound, if_pos ha, if_neg hc]
        exact ⟨hleft.trans (le_max_left _ _),
          (min_le_left _ _).trans (Nat.sub_le_sub_right hright 1)⟩
    · have hc : ¬ c.val ≤ i := fun ht => ha ((Nat.le_of_lt h).trans ht)
      simp only [f, shiftBound, if_neg ha, if_neg hc]
      exact ⟨hbase.1, min_le_min_left _ hbase.2⟩
  have hentries (t : Fin bs.length) : (f t).1 ≤ (f t).2 := by
    have hb : (b t).1 ≤ (b t).2 := young_bounds_entry hbs t.isLt
    have hp : (b i).1 < (b i).2 := hroom
    by_cases ht : t.val ≤ i
    · have hright : (b i).2 ≤ (b t).2 := (young_bounds_antitone hbs ht hi).2
      simp only [f, shiftBound, if_pos ht, max_le_iff]
      exact ⟨by omega, Nat.sub_le_sub_right hb 1⟩
    · have hleft : (b t).1 ≤ (b i).1 :=
        (young_bounds_antitone hbs (Nat.le_of_not_ge ht) t.isLt).1
      simp only [f, shiftBound, if_neg ht, le_min_iff]
      exact ⟨by omega, hb⟩
  change IsYoungInterval (List.ofFn f)
  unfold IsYoungInterval
  simp only [List.map_ofFn, List.pairwise_ofFn, Function.comp_apply, List.forall_mem_ofFn_iff]
  exact ⟨fun {_ _} h => (hdown h).1, fun {_ _} h => (hdown h).2, hentries⟩

end OMA.S_mo_324546

namespace OMA.S_mo_324546

private def rowsOK : List (ℕ × ℕ) → List ℕ → Prop
  | [], [] => True
  | (l,h) :: bs, j :: ys => l ≤ j ∧ j ≤ h ∧ ys.headD 0 ≤ j ∧ rowsOK bs ys
  | _, _ => False

private theorem rowsOK_mem (bs : List (ℕ × ℕ)) (s : List ℕ) (j : ℕ) :
    s ∈ rowShapes bs j ↔ rowsOK bs s ∧ s.headD 0 = j := by
  induction bs generalizing s j with
  | nil => cases s <;> cases j <;> simp [rowShapes, rowsOK]
  | cons b bs ih =>
    rcases b with ⟨l,h⟩
    cases s with
    | nil =>
      by_cases hj : l ≤ j ∧ j ≤ h <;> simp [rowShapes, rowsOK, hj]
    | cons i s =>
      by_cases hj : l ≤ j ∧ j ≤ h
      · simp [rowShapes, rowsOK, hj, ih]
        grind
      · simp [rowShapes, rowsOK, hj]
        grind

private theorem interval_iff (bs : List (ℕ × ℕ)) (s : List ℕ) :
    s ∈ intervalRows bs ↔ rowsOK bs s := by
  simp only [intervalRows, Finset.mem_biUnion, rowsOK_mem]
  constructor
  · rintro ⟨j, _, hs, _⟩
    exact hs
  · intro hs
    refine ⟨s.headD 0, ?_, hs, rfl⟩
    cases bs with
    | nil => cases s <;> simp_all [heights, rowsOK]
    | cons b bs =>
      rcases b with ⟨l,h⟩
      cases s <;> simp_all [heights, rowsOK]

private theorem row_le_cons {i j : ℕ} {s t : List ℕ} :
    rowLE (i :: s) (j :: t) ↔ i ≤ j ∧ rowLE s t := by
  constructor
  · intro h
    exact ⟨h 0, fun a => h (a + 1)⟩
  · rintro ⟨hi, h⟩ a
    cases a with
    | zero => exact hi
    | succ a => exact h a

private theorem row_le_refl (s : List ℕ) : rowLE s s := fun _ => le_rfl

private theorem row_head_le {s t : List ℕ} (h : rowLE s t) : s.headD 0 ≤ t.headD 0 := by
  have h' := h 0
  cases s <;> cases t <;> exact h'

private theorem row_le_antisymm {bs : List (ℕ × ℕ)} {s t : List ℕ}
    (hs : rowsOK bs s) (ht : rowsOK bs t) (hst : rowLE s t) (hts : rowLE t s) : s = t := by
  induction bs generalizing s t with
  | nil => cases s <;> cases t <;> simp_all [rowsOK]
  | cons b bs ih =>
    rcases b with ⟨l,h⟩
    cases s <;> cases t <;> simp_all only [rowsOK, row_le_cons, List.cons.injEq]
    exact ⟨le_antisymm hst.1 hts.1, ih hs.2.2.2 ht.2.2.2 hst.2 hts.2⟩

/-- In a cover with a changed top row the suffix is fixed. Otherwise it is a cover
    of suffixes. In particular a changed top row loses exactly one square. -/
private theorem hasse_cons {l h p q : ℕ} {bs : List (ℕ × ℕ)} {u v : List ℕ}
    (hp : rowsOK ((l,h)::bs) (p::u)) (hq : rowsOK ((l,h)::bs) (q::v)) :
    IsHasseEdge ((l,h)::bs) (p::u) (q::v) ↔
      (p = q ∧ IsHasseEdge bs u v) ∨ (p + 1 = q ∧ u = v) := by
  change l ≤ p ∧ p ≤ h ∧ u.headD 0 ≤ p ∧ rowsOK bs u at hp
  change l ≤ q ∧ q ≤ h ∧ v.headD 0 ≤ q ∧ rowsOK bs v at hq
  constructor
  · rintro ⟨hne, hle, hc⟩
    obtain ⟨hpq, huv⟩ := row_le_cons.mp hle
    by_cases he : p = q
    · subst q
      left
      refine ⟨rfl, fun huv' => hne (congrArg (List.cons p) huv'), huv, ?_⟩
      intro w hw huw hwv
      have hok : rowsOK ((l,h)::bs) (p::w) :=
        ⟨hp.1, hp.2.1, (row_head_le hwv).trans hq.2.2.1, (interval_iff bs w).mp hw⟩
      rcases hc (p::w) ((interval_iff _ _).mpr hok) (row_le_cons.mpr ⟨le_rfl, huw⟩)
          (row_le_cons.mpr ⟨le_rfl, hwv⟩) with e | e
      · exact Or.inl (List.cons.inj e).2
      · exact Or.inr (List.cons.inj e).2
    · right
      have hok : rowsOK ((l,h)::bs) ((p+1)::u) :=
        ⟨by omega, by omega, by omega, hp.2.2.2⟩
      rcases hc ((p+1)::u) ((interval_iff _ _).mpr hok)
          (row_le_cons.mpr ⟨by omega, row_le_refl u⟩) (row_le_cons.mpr ⟨by omega, huv⟩) with e | e
      · have := (List.cons.inj e).1
        omega
      · exact List.cons.inj e
  · rintro (⟨rfl, hne, huv, hc⟩ | ⟨rfl, rfl⟩)
    · refine ⟨fun e => hne (List.cons.inj e).2, row_le_cons.mpr ⟨le_rfl, huv⟩, ?_⟩
      intro z hz huz hzv
      have zok := (interval_iff _ _).mp hz
      cases z with
      | nil => simp [rowsOK] at zok
      | cons a w =>
        obtain ⟨hpa, huw⟩ := row_le_cons.mp huz
        obtain ⟨hap, hwv⟩ := row_le_cons.mp hzv
        obtain rfl := le_antisymm hap hpa
        rcases hc w ((interval_iff _ _).mpr zok.2.2.2) huw hwv with hw | hw
        · exact Or.inl (congrArg (List.cons _) hw)
        · exact Or.inr (congrArg (List.cons _) hw)
    · refine ⟨?_, row_le_cons.mpr ⟨by omega, row_le_refl _⟩, ?_⟩
      · intro e
        have := (List.cons.inj e).1
        omega
      · intro z hz huz hzv
        have zok := (interval_iff _ _).mp hz
        cases z with
        | nil => simp [rowsOK] at zok
        | cons a w =>
          obtain ⟨hpa, huw⟩ := row_le_cons.mp huz
          obtain ⟨hap, hwu⟩ := row_le_cons.mp hzv
          have hw := row_le_antisymm zok.2.2.2 hp.2.2.2 hwu huw
          subst w
          rcases (show a = p ∨ a = p + 1 by omega) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl

/-- Lower neighbors obtained by shortening one eligible row. -/
private def cornerPreds : List (ℕ × ℕ) → List ℕ → Finset (List ℕ)
  | (l,_) :: bs, q :: v =>
    ((cornerPreds bs v).image (List.cons q)) ∪
      (if l < q ∧ v.headD 0 < q then {(q - 1) :: v} else ∅)
  | _, _ => ∅

private theorem cornerPreds_spec (bs : List (ℕ × ℕ)) (x y : List ℕ) (hy : rowsOK bs y) :
    x ∈ cornerPreds bs y ↔ rowsOK bs x ∧ IsHasseEdge bs x y := by
  induction bs generalizing x y with
  | nil => cases y <;> cases x <;> simp_all [rowsOK, cornerPreds, IsHasseEdge]
  | cons b bs ih =>
    rcases b with ⟨l,h⟩
    cases y with
    | nil => simp [rowsOK] at hy
    | cons q v =>
      change l ≤ q ∧ q ≤ h ∧ v.headD 0 ≤ q ∧ rowsOK bs v at hy
      cases x with
      | nil =>
        by_cases H : l < q ∧ v.headD 0 < q
        · simp only [cornerPreds, if_pos H, rowsOK]
          simp
        · simp only [cornerPreds, if_neg H, rowsOK]
          simp
      | cons p u =>
        have hm : p :: u ∈ cornerPreds ((l,h)::bs) (q::v) ↔
            (p = q ∧ u ∈ cornerPreds bs v) ∨
            ((l < q ∧ v.headD 0 < q) ∧ p = q - 1 ∧ u = v) := by
          by_cases H : l < q ∧ v.headD 0 < q <;> simp [cornerPreds, H] <;> grind
        rw [hm]
        constructor
        · rintro (⟨rfl, hu⟩ | ⟨H, rfl, rfl⟩)
          · obtain ⟨huok, he⟩ := (ih u v hy.2.2.2).mp hu
            have hlow : rowsOK ((l,h)::bs) (p::u) :=
              ⟨hy.1, hy.2.1, (row_head_le he.2.1).trans hy.2.2.1, huok⟩
            exact ⟨hlow, (hasse_cons hlow hy).mpr (Or.inl ⟨rfl, he⟩)⟩
          · have hlow : rowsOK ((l,h)::bs) ((q-1)::u) :=
              ⟨by omega, by omega, by omega, hy.2.2.2⟩
            exact ⟨hlow, (hasse_cons hlow hy).mpr (Or.inr ⟨by omega, rfl⟩)⟩
        · rintro ⟨hx, he⟩
          rcases (hasse_cons hx hy).mp he with hkeep | hstep
          · exact Or.inl ⟨hkeep.1, (ih u v hy.2.2.2).mpr ⟨hx.2.2.2, hkeep.2⟩⟩
          · obtain ⟨hstep, rfl⟩ := hstep
            change l ≤ p ∧ p ≤ h ∧ u.headD 0 ≤ p ∧ rowsOK bs u at hx
            exact Or.inr ⟨⟨by omega, by omega⟩, by omega, rfl⟩

private theorem cornerPreds_card (bs : List (ℕ × ℕ)) (y : List ℕ) :
    (cornerPreds bs y).card = removableCount bs y := by
  induction bs generalizing y with
  | nil => cases y <;> rfl
  | cons b bs ih =>
    rcases b with ⟨l,h⟩
    cases y with
    | nil => rfl
    | cons q v =>
      have hinj : Function.Injective (List.cons q : List ℕ → List ℕ) :=
        fun _ _ e => (List.cons.inj e).2
      by_cases H : l < q ∧ v.headD 0 < q
      · have hne : q ≠ q - 1 := by omega
        have hd : Disjoint ((cornerPreds bs v).image (List.cons q)) {(q-1)::v} := by
          rw [Finset.disjoint_singleton_right]
          simp [hne]
        simp only [cornerPreds, removableCount, if_pos H, Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ hinj, Finset.card_singleton, ih, Nat.add_comm]
      · simp only [cornerPreds, removableCount, if_neg H, Finset.union_empty,
          Finset.card_image_of_injective _ hinj, ih, Nat.zero_add]

/-- Each incoming edge has a unique removed corner of its upper shape. -/
theorem edgeCount_eq_sum_removable (bs : List (ℕ × ℕ)) :
    edgeCount bs = ∑ y ∈ intervalRows bs, removableCount bs y := by
  classical
  have fibers (y : List ℕ) (hy : y ∈ intervalRows bs) :
      ((intervalRows bs).filter (fun x => IsHasseEdge bs x y)) = cornerPreds bs y := by
    ext x
    simp only [Finset.mem_filter, interval_iff, cornerPreds_spec bs x y ((interval_iff _ _).mp hy)]
  calc
    edgeCount bs = ∑ y ∈ intervalRows bs, ∑ x ∈ intervalRows bs,
        if IsHasseEdge bs x y then 1 else 0 := by
      simp only [edgeCount, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [fibers y hy, cornerPreds_card]

end OMA.S_mo_324546

namespace Young324546

open OMA.S_mo_324546

private def cornerFlag (bs : List (ℕ × ℕ)) (s : List ℕ) (i : ℕ) : ℕ :=
  if (bs.getD i (0, 0)).1 < s.getD i 0 ∧ s.getD (i + 1) 0 < s.getD i 0 then 1 else 0

private theorem removableCount_eq_flags (bs : List (ℕ × ℕ)) (s : List ℕ) :
    removableCount bs s = ∑ i ∈ Finset.range bs.length, cornerFlag bs s i := by
  induction bs generalizing s with
  | nil => simp [removableCount]
  | cons b bs ih =>
    rcases b with ⟨lo, hi⟩
    cases s with
    | nil => simp [removableCount, cornerFlag]
    | cons j s =>
      have head : s.getD 0 0 = s.headD 0 := by cases s <;> rfl
      have tailFlag (i : ℕ) : cornerFlag ((lo, hi) :: bs) (j :: s) (i + 1) =
          cornerFlag bs s i := rfl
      have firstFlag : cornerFlag ((lo, hi) :: bs) (j :: s) 0 =
          (if lo < j ∧ s.headD 0 < j then 1 else 0) := by
        change (if lo < j ∧ s.getD 0 0 < j then 1 else 0) = _
        rw [head]
      rw [List.length_cons, Finset.sum_range_succ']
      simp_rw [tailFlag]
      rw [firstFlag, ← ih s]
      simp only [removableCount, Nat.add_comm]

private theorem rowShape_height_le {bs : List (ℕ × ℕ)} {j : ℕ} {s : List ℕ}
    (hs : s ∈ rowShapes bs j) (i : ℕ) : s.getD i 0 ≤ (bs.getD i (0, 0)).2 := by
  induction bs generalizing j s i with
  | nil =>
    by_cases hj : j = 0 <;> simp [rowShapes, hj] at hs
    subst s
    simp
  | cons b bs ih =>
    rcases b with ⟨lo, hi⟩
    by_cases hj : lo ≤ j ∧ j ≤ hi
    · simp only [rowShapes, if_pos hj, Finset.mem_biUnion, Finset.mem_image] at hs
      obtain ⟨q, _, t, ht, rfl⟩ := hs
      cases i with
      | zero => exact hj.2
      | succ i => exact ih ht i
    · simp [rowShapes, hj] at hs

private theorem markedShapes_empty_of_inactive (bs : List (ℕ × ℕ)) (i : ℕ)
    (h : ¬ (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2) :
    markedShapes bs i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hs, hc, _⟩ := Finset.mem_filter.mp hs
  obtain ⟨j, _, hs⟩ := Finset.mem_biUnion.mp hs
  exact h (hc.trans_le (rowShape_height_le hs i))

/-- Count the edges by the row of their unique removed corner. -/
theorem edgeCount_eq_sum_marked_active (bs : List (ℕ × ℕ)) :
    edgeCount bs =
      ∑ i ∈ (Finset.range bs.length).filter
        (fun i => (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2), (markedShapes bs i).card := by
  calc
    _ = ∑ s ∈ intervalRows bs, removableCount bs s := edgeCount_eq_sum_removable bs
    _ = ∑ i ∈ Finset.range bs.length, ∑ s ∈ intervalRows bs, cornerFlag bs s i := by
      simp_rw [removableCount_eq_flags]
      exact Finset.sum_comm
    _ = ∑ i ∈ Finset.range bs.length, (markedShapes bs i).card := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [cornerFlag, markedShapes, Finset.card_filter]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2
      · rw [if_pos h]
      · rw [if_neg h, markedShapes_empty_of_inactive bs i h, Finset.card_empty]

end Young324546

namespace Young324546
open OMA.S_mo_324546

/-- Shorten the rows from the top through the marked row. -/
def lowerPrefix (s : List ℕ) (i : ℕ) : List ℕ :=
  List.ofFn fun t : Fin s.length => if t.val ≤ i then s.getD t.val 0 - 1 else s.getD t.val 0

/-- Restore one cell to each row of the prefix. -/
def raisePrefix (s : List ℕ) (i : ℕ) : List ℕ :=
  List.ofFn fun t : Fin s.length => if t.val ≤ i then s.getD t.val 0 + 1 else s.getD t.val 0

@[simp] private theorem lowerPrefix_len (s : List ℕ) (i : ℕ) :
    (lowerPrefix s i).length = s.length := List.length_ofFn

@[simp] private theorem raisePrefix_len (s : List ℕ) (i : ℕ) :
    (raisePrefix s i).length = s.length := List.length_ofFn

private theorem lowerPrefix_get (s : List ℕ) (i t : ℕ) :
    (lowerPrefix s i).getD t 0 = if t ≤ i then s.getD t 0 - 1 else s.getD t 0 := by
  by_cases ht : t < s.length
  · rw [List.getD_eq_getElem _ _ (by simpa using ht)]
    simp only [lowerPrefix, List.getElem_ofFn]
  · have h₁ : s.length ≤ t := by omega
    rw [List.getD_eq_default _ _ (by simpa using h₁), List.getD_eq_default _ _ h₁]
    simp

private theorem raisePrefix_get (s : List ℕ) (i t : ℕ) (hi : i < s.length) :
    (raisePrefix s i).getD t 0 = if t ≤ i then s.getD t 0 + 1 else s.getD t 0 := by
  by_cases ht : t < s.length
  · rw [List.getD_eq_getElem _ _ (by simpa using ht)]
    simp only [raisePrefix, List.getElem_ofFn]
  · have h₁ : s.length ≤ t := by omega
    rw [List.getD_eq_default _ _ (by simpa using h₁), List.getD_eq_default _ _ h₁,
      if_neg (by omega)]

private theorem eq_of_coords {s t : List ℕ} (h : s.length = t.length)
    (he : ∀ i, s.getD i 0 = t.getD i 0) : s = t := by
  apply List.ext_getElem h
  intro i hi hi'
  simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] using he i

private theorem lower_raise (s : List ℕ) (i : ℕ) (hi : i < s.length) :
    lowerPrefix (raisePrefix s i) i = s := by
  apply eq_of_coords (by simp)
  intro t
  rw [lowerPrefix_get, raisePrefix_get s i t hi]
  by_cases h : t ≤ i <;> simp [h]

private theorem raise_lower (s : List ℕ) (i : ℕ) (hi : i < s.length)
    (hpos : ∀ t ≤ i, 0 < s.getD t 0) : raisePrefix (lowerPrefix s i) i = s := by
  apply eq_of_coords (by simp)
  intro t
  rw [raisePrefix_get _ _ _ (by simpa using hi), lowerPrefix_get]
  by_cases h : t ≤ i
  · simp only [if_pos h]
    have := hpos t h
    omega
  · simp [h]

private theorem lower_mem {bs : List (ℕ × ℕ)} {s : List ℕ} {i : ℕ}
    (hi : i < bs.length) (hs : s ∈ markedShapes bs i) :
    lowerPrefix s i ∈ intervalRows (shiftBounds bs i) := by
  obtain ⟨hs, hroom, hcorner⟩ := Finset.mem_filter.mp hs
  obtain ⟨hlen, hdesc, hb⟩ := (mem_intervalRows_iff_coords _ _).mp hs
  have hmono : Antitone (fun t => s.getD t 0) := antitone_nat_of_succ_le hdesc
  have hp := hb i hi
  apply (mem_intervalRows_iff_coords _ _).mpr
  refine ⟨by simp [hlen], ?_, ?_⟩
  · intro t
    rw [lowerPrefix_get, lowerPrefix_get]
    by_cases lt : t < i
    · simp only [if_pos (show t + 1 ≤ i by omega), if_pos (show t ≤ i by omega)]
      exact Nat.sub_le_sub_right (hdesc t) 1
    · by_cases e : t = i
      · subst t
        simp only [if_neg (show ¬ i + 1 ≤ i by omega), if_pos (Nat.le_refl _)]
        omega
      · simp only [if_neg (show ¬ t + 1 ≤ i by omega), if_neg (show ¬ t ≤ i by omega)]
        exact hdesc t
  · intro t ht
    rw [shiftBounds_length] at ht
    rw [shiftBounds_getD bs i t ht, lowerPrefix_get]
    obtain ⟨hl,hhi⟩ := hb t ht
    by_cases hti : t ≤ i
    · have hgt := hmono hti
      change s.getD i 0 ≤ s.getD t 0 at hgt
      simp only [shiftBound, if_pos hti, max_le_iff]
      omega
    · have hgt := hmono (show i + 1 ≤ t by omega)
      change s.getD t 0 ≤ s.getD (i + 1) 0 at hgt
      simp only [shiftBound, if_neg hti, le_min_iff]
      omega

private theorem raise_mem {bs : List (ℕ × ℕ)} {s : List ℕ} {i : ℕ}
    (hy : IsYoungInterval bs) (hi : i < bs.length)
    (ha : (bs.getD i (0,0)).1 < (bs.getD i (0,0)).2)
    (hs : s ∈ intervalRows (shiftBounds bs i)) : raisePrefix s i ∈ markedShapes bs i := by
  obtain ⟨hlen, hdesc, hb⟩ := (mem_intervalRows_iff_coords _ _).mp hs
  rw [shiftBounds_length] at hlen
  have his : i < s.length := by omega
  have hp := hb i (by simpa using hi)
  rw [shiftBounds_getD bs i i hi] at hp
  simp only [shiftBound, if_pos (Nat.le_refl _), max_le_iff] at hp
  apply Finset.mem_filter.mpr
  constructor
  · apply (mem_intervalRows_iff_coords _ _).mpr
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro t
      rw [raisePrefix_get s i (t+1) his, raisePrefix_get s i t his]
      have h := hdesc t
      split_ifs <;> omega
    · intro t ht
      have ht' := hb t (by simpa using ht)
      rw [shiftBounds_getD bs i t ht] at ht'
      rw [raisePrefix_get s i t his]
      by_cases hti : t ≤ i
      · have H := (young_bounds_antitone hy hti hi).2
        simp only [shiftBound, if_pos hti, max_le_iff] at ht'
        rw [if_pos hti]
        omega
      · simp only [shiftBound, if_neg hti, le_min_iff] at ht'
        rw [if_neg hti]
        exact ⟨ht'.1, ht'.2.2⟩
  · rw [raisePrefix_get s i i his, raisePrefix_get s i (i+1) his,
      if_pos (Nat.le_refl _), if_neg (show ¬ i+1 ≤ i by omega)]
    have h := hdesc i
    omega

/-- Shortening the prefix ending at the marked row gives an ordinary Young interval. -/
def markedShapeEquiv (bs : List (ℕ × ℕ)) (i : ℕ) (hy : IsYoungInterval bs)
    (hi : i < bs.length) (ha : (bs.getD i (0,0)).1 < (bs.getD i (0,0)).2) :
    ↥(markedShapes bs i) ≃ ↥(intervalRows (shiftBounds bs i)) where
  toFun s := ⟨lowerPrefix s.val i, lower_mem hi s.property⟩
  invFun s := ⟨raisePrefix s.val i, raise_mem hy hi ha s.property⟩
  left_inv s := by
    apply Subtype.ext
    obtain ⟨hs, hroom, _⟩ := Finset.mem_filter.mp s.property
    obtain ⟨hlen, hdesc, _⟩ := (mem_intervalRows_iff_coords _ _).mp hs
    apply raise_lower _ _ (by omega)
    intro t ht
    have mono : Antitone (fun t => s.val.getD t 0) := antitone_nat_of_succ_le hdesc
    have hm : s.val.getD i 0 ≤ s.val.getD t 0 := mono ht
    omega
  right_inv s := by
    apply Subtype.ext
    obtain ⟨hlen, _⟩ := (mem_intervalRows_iff_coords _ _).mp s.property
    rw [shiftBounds_length] at hlen
    exact lower_raise _ _ (by omega)

theorem markedShapes_card_shiftBounds (bs : List (ℕ × ℕ)) (i : ℕ) (hy : IsYoungInterval bs)
    (hi : i < bs.length) (ha : (bs.getD i (0,0)).1 < (bs.getD i (0,0)).2) :
    (markedShapes bs i).card = (intervalRows (shiftBounds bs i)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (markedShapeEquiv bs i hy hi ha)

/-- Each row contributes the ordinary cardinality of its shifted interval. -/
theorem edgeCount_eq_sum_shiftBounds (bs : List (ℕ × ℕ)) (hy : IsYoungInterval bs) :
    edgeCount bs = ∑ i ∈ (Finset.range bs.length).filter
      (fun i => (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2),
      (intervalRows (shiftBounds bs i)).card := by
  rw [edgeCount_eq_sum_marked_active]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hbound, hactive⟩ := Finset.mem_filter.mp hi
  exact markedShapes_card_shiftBounds bs i hy (Finset.mem_range.mp hbound) hactive

end Young324546

namespace Young324546

/-- Strictly increasing choices, one entry within each pair of row bounds. -/
noncomputable def increasingBlockCount {l : ℕ} (A B : Fin l → ℕ) : ℕ :=
  Nat.card {x : Fin l → ℕ // (∀ i, A i ≤ x i ∧ x i ≤ B i) ∧ StrictMono x}

/-- An increasing sequence is uniquely determined by the set of its entries. -/
private noncomputable def increasingSubsetEquiv {k : ℕ} (s : Finset ℕ) :
    {f : Fin k → ℕ // (∀ i, f i ∈ s) ∧ StrictMono f} ≃ ↥(s.powersetCard k) where
  toFun f := ⟨Finset.univ.image f.1, Finset.mem_powersetCard.mpr ⟨by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact f.2.1 i, by
    rw [Finset.card_image_of_injective _ f.2.2.injective, Finset.card_univ, Fintype.card_fin]⟩⟩
  invFun t :=
    let h := Finset.mem_powersetCard.mp t.2
    ⟨t.1.orderEmbOfFin h.2, fun i => h.1 (t.1.orderEmbOfFin_mem h.2 i),
      (t.1.orderEmbOfFin h.2).strictMono⟩
  left_inv f := by
    apply Subtype.ext
    symm
    exact Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) f.2.2
  right_inv t := by
    apply Subtype.ext
    exact Finset.image_orderEmbOfFin_univ _ _

/-- A common interval of row lengths gives the binomial coefficient even when the interval is empty. -/
theorem increasingBlockCount_const (a b k : ℕ) :
    increasingBlockCount (fun _ : Fin k => a) (fun _ => b) = (b + 1 - a).choose k := by
  unfold increasingBlockCount
  simp_rw [← Finset.mem_Icc]
  rw [Nat.card_congr (increasingSubsetEquiv (Finset.Icc a b)), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Nat.card_Icc]

/-- For decreasing bounds on a nonempty increasing block, the first lower and last upper bound suffice. -/
theorem increasingBlockCount_eq_choose {n : ℕ} (A B : Fin (n + 1) → ℕ)
    (hA : Antitone A) (hB : Antitone B) :
    increasingBlockCount A B = (B (Fin.last n) + 1 - A 0).choose (n + 1) := by
  have bounds (f : Fin (n + 1) → ℕ) :
      ((∀ i, A i ≤ f i ∧ f i ≤ B i) ∧ StrictMono f) ↔
      ((∀ i, A 0 ≤ f i ∧ f i ≤ B (Fin.last n)) ∧ StrictMono f) := by
    constructor
    · rintro ⟨hf, hm⟩
      exact ⟨fun i => ⟨(hf 0).1.trans (hm.monotone (Fin.zero_le i)),
        (hm.monotone (Fin.le_last i)).trans (hf _).2⟩, hm⟩
    · rintro ⟨hf, hm⟩
      exact ⟨fun i => ⟨(hA (Fin.zero_le i)).trans (hf i).1,
        (hf i).2.trans (hB (Fin.le_last i))⟩, hm⟩
  calc
    increasingBlockCount A B =
        increasingBlockCount (fun _ : Fin (n + 1) => A 0) (fun _ => B (Fin.last n)) :=
      Nat.card_congr (Equiv.subtypeEquivRight bounds)
    _ = _ := increasingBlockCount_const _ _ _

end Young324546

namespace Young324546

/-- Number of weakly decreasing choices from row intervals. -/
noncomputable def decreasingRowCount {N : ℕ} (A B : Fin N → ℕ) : ℕ :=
  Nat.card {x : Fin N → ℕ // (∀ i, A i ≤ x i ∧ x i ≤ B i) ∧ Antitone x}

private def boundedRows {N : ℕ} (A B : Fin N → ℕ) :=
  {x : Fin N → ℕ // ∀ i, A i ≤ x i ∧ x i ≤ B i}

private instance {N : ℕ} (A B : Fin N → ℕ) : Finite (boundedRows A B) :=
  Finite.of_injective (fun x i => (⟨x.val i, by have := (x.property i).2; omega⟩ : Fin (B i+1)))
    (fun _ _ h => Subtype.ext (funext (fun i => congrArg Fin.val (congrFun h i))))

private noncomputable instance {N : ℕ} (A B : Fin N → ℕ) : Fintype (boundedRows A B) := Fintype.ofFinite _

private def downTo {N : ℕ} (x : Fin N → ℕ) (j : ℕ) : Prop :=
  ∀ a b : Fin N, a ≤ b → b.val < j → x b ≤ x a
private def upFrom {N : ℕ} (x : Fin N → ℕ) (j : ℕ) : Prop :=
  ∀ a b : Fin N, a < b → j ≤ a.val → x a < x b
private def splitAtRow {N : ℕ} (x : Fin N → ℕ) (j : ℕ) : Prop := downTo x j ∧ upFrom x j
private def valleyAtRow {N : ℕ} (x : Fin N → ℕ) (j : ℕ) : Prop := downTo x (j+1) ∧ upFrom x j

private theorem split_zero {N : ℕ} (x : Fin N → ℕ) : splitAtRow x 0 ↔ valleyAtRow x 0 := by
  constructor
  · rintro ⟨_, hu⟩
    refine ⟨fun a b hab hb => ?_, hu⟩
    have e : a = b := Fin.ext (by change a.val ≤ b.val at hab; omega)
    simp [e]
  · rintro ⟨_, hu⟩
    exact ⟨fun _ _ _ h => (Nat.not_lt_zero _ h).elim, hu⟩

private theorem split_succ {N : ℕ} (x : Fin N → ℕ) (j : ℕ) (hj : j+1 < N) :
    splitAtRow x (j+1) ↔ valleyAtRow x j ∨ valleyAtRow x (j+1) := by
  let u : Fin N := ⟨j, by omega⟩
  let v : Fin N := ⟨j+1, hj⟩
  constructor
  · rintro ⟨hd, hu⟩
    by_cases H : x u < x v
    · left
      refine ⟨hd, fun a b hab ha => ?_⟩
      by_cases ha' : j+1 ≤ a.val
      · exact hu _ _ hab ha'
      have ea : a = u := Fin.ext (by dsimp [u]; omega)
      subst a
      by_cases eb : b = v
      · simpa [eb] using H
      have hvb : v < b := by
        have hab' : j < b.val := hab
        have hne : b.val ≠ j+1 := fun e => eb (Fin.ext e)
        change j+1 < b.val
        omega
      exact H.trans (hu v b hvb (by rfl))
    · right
      refine ⟨fun a b hab hb => ?_, hu⟩
      by_cases hb' : b.val < j+1
      · exact hd a b hab hb'
      have eb : b = v := Fin.ext (by dsimp [v]; omega)
      subst b
      by_cases ea : a = v
      · simp [ea]
      have hau : a ≤ u := by
        have hne : a.val ≠ j+1 := fun e => ea (Fin.ext e)
        have hab' : a.val ≤ j+1 := hab
        change a.val ≤ j
        omega
      exact (le_of_not_gt H).trans (hd a u hau (by dsimp [u]; omega))
  · rintro (⟨hd,hu⟩ | ⟨hd,hu⟩)
    · exact ⟨hd, fun a b h h' => hu a b h (by omega)⟩
    · exact ⟨fun a b h h' => hd a b h (by omega), hu⟩

private theorem valleys_disjoint {N : ℕ} (x : Fin N → ℕ) (j : ℕ) (hj : j+1 < N) :
    ¬ (valleyAtRow x j ∧ valleyAtRow x (j+1)) := by
  rintro ⟨h,k⟩
  let u : Fin N := ⟨j, by omega⟩
  let v : Fin N := ⟨j+1,hj⟩
  have hlt : x u < x v := h.2 u v (by exact Nat.lt_succ_self j) (by rfl)
  have hle : x v ≤ x u := k.1 u v (by exact Nat.le_succ j) (by dsimp [v]; omega)
  omega

private noncomputable def rowPredicateCount {N : ℕ} (A B : Fin N → ℕ) (p : (Fin N → ℕ) → Prop) : ℕ :=
  Nat.card {x : Fin N → ℕ // (∀ i, A i ≤ x i ∧ x i ≤ B i) ∧ p x}

private theorem rowCount_filter {N : ℕ} (A B : Fin N → ℕ) (p : (Fin N → ℕ) → Prop) :
    rowPredicateCount A B p = (by classical exact (Finset.univ.filter (fun x : boundedRows A B => p x.val)).card) := by
  classical
  rw [rowPredicateCount]
  let e : {x : Fin N → ℕ // (∀ i, A i ≤ x i ∧ x i ≤ B i) ∧ p x} ≃
      ↥(Finset.univ.filter (fun x : boundedRows A B => p x.val)) :=
    { toFun := fun x => ⟨⟨x.val,x.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property.2⟩⟩
      invFun := fun x => ⟨x.val.val,x.val.property,(Finset.mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

private theorem rowCount_congr {N : ℕ} (A B : Fin N → ℕ) {P Q : (Fin N → ℕ) → Prop}
    (h : ∀ x, P x ↔ Q x) : rowPredicateCount A B P = rowPredicateCount A B Q := by
  congr 1
  funext x
  exact propext (h x)

private theorem split_count_succ {N : ℕ} (A B : Fin N → ℕ) (j : ℕ) (hj : j+1 < N) :
    rowPredicateCount A B (splitAtRow · (j+1)) = rowPredicateCount A B (valleyAtRow · j) +
      rowPredicateCount A B (valleyAtRow · (j+1)) := by
  classical
  simp only [rowCount_filter]
  rw [←Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp [split_succ x.val j hj]
  · apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    exact valleys_disjoint x.val j hj ⟨(Finset.mem_filter.mp h₁).2,(Finset.mem_filter.mp h₂).2⟩

private theorem signed_prefix_sum {N : ℕ} (A B : Fin N → ℕ) (j : ℕ) (hj : j < N) :
    (rowPredicateCount A B (valleyAtRow · j) : ℤ) = ∑ i ∈ Finset.range (j+1),
      (-1 : ℤ)^(j-i) * rowPredicateCount A B (splitAtRow · i) := by
  induction j with
  | zero =>
    simpa using congrArg (fun z : ℕ => (z : ℤ)) (rowCount_congr A B fun x => (split_zero x).symm)
  | succ j ih =>
    have h := split_count_succ A B j hj
    rw [Finset.sum_range_succ]
    have E : (∑ i ∈ Finset.range (j+1), (-1 : ℤ)^(j+1-i)*rowPredicateCount A B (splitAtRow · i)) =
        -(∑ i ∈ Finset.range (j+1), (-1 : ℤ)^(j-i)*rowPredicateCount A B (splitAtRow · i)) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ j := by simpa using hi
      rw [show j+1-i = (j-i)+1 by omega, pow_succ]
      ring
    rw [E, ←ih (by omega)]
    simp only [Nat.sub_self, pow_zero, one_mul]
    omega

private def leftIndex {n : ℕ} (j : Fin (n+1)) (i : Fin j.val) : Fin (n+1) :=
  i.castLE (Nat.le_of_lt j.isLt)
private def rightIndex {n : ℕ} (j : Fin (n+1)) (i : Fin (n-j.val+1)) : Fin (n+1) :=
  ⟨j.val+i.val, by have := j.isLt; have := i.isLt; omega⟩

private def cutEquiv {n : ℕ} (j : Fin (n+1)) :
    (Fin (n+1) → ℕ) ≃ (Fin j.val → ℕ) × (Fin (n-j.val+1) → ℕ) where
  toFun x := (x ∘ leftIndex j, x ∘ rightIndex j)
  invFun y i := if h : i.val < j.val then y.1 ⟨i.val,h⟩ else y.2 ⟨i.val-j.val, by have := i.isLt; omega⟩
  left_inv x := by
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · change x (rightIndex j _) = x i
      congr 1
      apply Fin.ext
      dsimp [rightIndex]
      omega
  right_inv y := by
    apply Prod.ext <;> funext i
    · simp [Function.comp, leftIndex, i.isLt]
    · simp [Function.comp, rightIndex]

private theorem split_count_product {n : ℕ} (A B : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    rowPredicateCount A B (splitAtRow · j.val) =
      decreasingRowCount (A ∘ leftIndex j) (B ∘ leftIndex j) *
      increasingBlockCount (A ∘ rightIndex j) (B ∘ rightIndex j) := by
  let D (v : Fin j.val → ℕ) := (∀ i, A (leftIndex j i) ≤ v i ∧ v i ≤ B (leftIndex j i)) ∧ Antitone v
  let U (v : Fin (n-j.val+1) → ℕ) := (∀ i, A (rightIndex j i) ≤ v i ∧ v i ≤ B (rightIndex j i)) ∧ StrictMono v
  have H (x : Fin (n+1) → ℕ) : ((∀ i, A i ≤ x i ∧ x i ≤ B i) ∧ splitAtRow x j.val) ↔
      D ((cutEquiv j x).1) ∧ U ((cutEquiv j x).2) := by
    constructor
    · rintro ⟨bound,hd,hu⟩
      refine ⟨⟨fun i => bound _, fun a b hab => hd _ _ hab b.isLt⟩, ⟨fun i => bound _, fun a b hab => ?_⟩⟩
      exact hu _ _ (show rightIndex j a < rightIndex j b from Nat.add_lt_add_left hab _) (Nat.le_add_right _ _)
    · rintro ⟨⟨bl,hd⟩,⟨br,hu⟩⟩
      have onRight (i : Fin (n+1)) (h : j.val ≤ i.val) :
          rightIndex j ⟨i.val-j.val, by have := i.isLt; omega⟩ = i := Fin.ext (by dsimp [rightIndex]; omega)
      refine ⟨fun i => ?_, fun a b hab hb => ?_, fun a b hab ha => ?_⟩
      · by_cases H : i.val < j.val
        · exact bl ⟨i.val,H⟩
        · have h' : j.val ≤ i.val := by omega
          simpa only [cutEquiv, Equiv.coe_fn_mk, Function.comp_apply, onRight i h'] using br ⟨i.val-j.val, by have := i.isLt; omega⟩
      · have hle : a.val ≤ b.val := hab
        exact @hd ⟨a.val, by omega⟩ ⟨b.val, hb⟩ hle
      · have hab' : a.val < b.val := hab
        have hjb : j.val ≤ b.val := by omega
        have e := @hu ⟨a.val-j.val, by have := a.isLt; omega⟩
          ⟨b.val-j.val, by have := b.isLt; omega⟩ (show a.val-j.val < b.val-j.val by omega)
        simpa only [cutEquiv, Equiv.coe_fn_mk, Function.comp_apply, onRight a ha, onRight b hjb] using e
  let e := ((cutEquiv j).subtypeEquiv (q := fun z => D z.1 ∧ U z.2) H).trans Equiv.subtypeProdEquivProd
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

/-- Last-block recurrence for the number of row sequences of a Young interval. -/
theorem decreasingRowCount_recurrence {n : ℕ} (A B : Fin (n+1) → ℕ) (hA : Antitone A) (hB : Antitone B) :
    (decreasingRowCount A B : ℤ) = ∑ j : Fin (n+1), (-1 : ℤ)^(n-j.val) *
      ((B (Fin.last n)+1-A j).choose (n+1-j.val) : ℤ) *
      (decreasingRowCount (fun t : Fin j.val => A (t.castLE (Nat.le_of_lt j.isLt)))
        (fun t : Fin j.val => B (t.castLE (Nat.le_of_lt j.isLt))) : ℤ) := by
  have close (x : Fin (n+1) → ℕ) : Antitone x ↔ valleyAtRow x n := by
    constructor
    · intro h
      refine ⟨fun a b hab _ => h hab, fun a b hab ha => ?_⟩
      have hh : a.val < b.val := hab
      have := b.isLt
      omega
    · exact fun h a b hab => h.1 a b hab b.isLt
  have eq := signed_prefix_sum A B n (Nat.lt_succ_self n)
  have eq₀ := rowCount_congr A B close
  change (rowPredicateCount A B Antitone : ℤ) = _
  rw [eq₀, eq, ←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [split_count_product]
  have rmono : Monotone (rightIndex j) := fun _ _ h => Nat.add_le_add_left h _
  rw [increasingBlockCount_eq_choose _ _ (hA.comp_monotone rmono) (hB.comp_monotone rmono)]
  have first : rightIndex j 0 = j := Fin.ext (by simp [rightIndex])
  have last : rightIndex j (Fin.last (n-j.val)) = Fin.last n := Fin.ext (by dsimp [rightIndex]; have := j.isLt; omega)
  simp only [Function.comp_apply, first, last, Nat.cast_mul]
  rw [show n-j.val+1 = n+1-j.val by have := j.isLt; omega]
  change _ = _ * _ * (decreasingRowCount (A ∘ leftIndex j) (B ∘ leftIndex j) : ℤ)
  ring

end Young324546

namespace Young324546

open OMA.S_mo_324546

private theorem rowOfFn_get {n : ℕ} (x : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    (List.ofFn x).getD i 0 = x ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_ofFn]

private def listFunctionEquiv (bs : List (ℕ × ℕ)) :
    ↥(intervalRows bs) ≃ {x : Fin bs.length → ℕ //
      (∀ i, (bs.get i).1 ≤ x i ∧ x i ≤ (bs.get i).2) ∧ Antitone x} where
  toFun s := ⟨fun i => s.val.getD i.val 0, by
    obtain ⟨_, hdesc, hb⟩ := (mem_intervalRows_iff_coords _ _).mp s.property
    constructor
    · intro i
      simpa only [List.getD_eq_getElem _ _ i.isLt, List.get_eq_getElem] using hb i.val i.isLt
    · intro i j hij
      have hanti : Antitone (fun t : ℕ => s.val.getD t 0) := antitone_nat_of_succ_le hdesc
      exact hanti (show i.val ≤ j.val from hij)⟩
  invFun x := ⟨List.ofFn x.val, by
    apply (mem_intervalRows_iff_coords _ _).mpr
    refine ⟨List.length_ofFn, ?_, ?_⟩
    · intro i
      by_cases hn : i + 1 < bs.length
      · have hi : i < bs.length := by omega
        rw [rowOfFn_get _ _ hn, rowOfFn_get _ _ hi]
        exact x.property.2 (show (⟨i, hi⟩ : Fin bs.length) ≤ ⟨i+1, hn⟩ by exact Nat.le_succ i)
      · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hn)]
        exact Nat.zero_le _
    · intro i hi
      rw [rowOfFn_get _ _ hi, List.getD_eq_getElem _ _ hi]
      exact x.property.1 ⟨i, hi⟩⟩
  left_inv s := by
    apply Subtype.ext
    obtain ⟨hlen, _⟩ := (mem_intervalRows_iff_coords _ _).mp s.property
    apply List.ext_getElem (by simpa only [List.length_ofFn] using hlen.symm)
    intro i _ hi
    simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ hi]
  right_inv x := by
    apply Subtype.ext
    funext i
    exact rowOfFn_get x.val i.val i.isLt

/-- The ordinary shapes of the bounded row interval are precisely its antitone row vectors. -/
theorem interval_card_eq_decreasingRowCount (bs : List (ℕ × ℕ)) :
    (intervalRows bs).card =
      decreasingRowCount (fun i : Fin bs.length => (bs.get i).1) (fun i => (bs.get i).2) := by
  calc
    _ = Nat.card ↥(intervalRows bs) := by simp
    _ = _ := Nat.card_congr (listFunctionEquiv bs)

end Young324546

namespace Young324546

/-- A trailing lower triangular block with diagonal ones does not change the
determinant when the block above it is zero. -/
private theorem det_trailing_ones {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hd : d ≤ n) (hz : ∀ i j : Fin n, d ≤ j.val → i.val < j.val → A i j = 0)
    (ho : ∀ j : Fin n, d ≤ j.val → A j j = 1) :
    A.det = (A.submatrix (Fin.castLE hd) (Fin.castLE hd)).det := by
  induction n with
  | zero =>
    have h : d = 0 := by omega
    subst d
    rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hd with rfl | hdn
    · rfl
    have hd' : d ≤ n := Nat.le_of_lt_succ hdn
    have hsign : (-1 : ℤ) ^ (n + n) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [Matrix.det_succ_column A (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · rw [ho _ hd', Fin.val_last, hsign, one_mul, one_mul, Fin.succAbove_last]
      exact ih (A.submatrix Fin.castSucc Fin.castSucc) hd'
        (fun i j h₁ h₂ => hz i.castSucc j.castSucc h₁ h₂)
        (fun j hj => ho j.castSucc hj)
    · intro i _ hi
      have hil : i.val < n := Fin.lt_last_iff_ne_last.mpr hi
      rw [hz i (Fin.last n) hd' hil, mul_zero, zero_mul]
    · simp

/-- Expand along the last row of a lower Hessenberg matrix whose first
superdiagonal consists of ones. The term at `j` uses its leading `j`-minor. -/
theorem hessenberg_det {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hz : ∀ i j : Fin (n + 1), i.val + 1 < j.val → A i j = 0)
    (ho : ∀ i j : Fin (n + 1), i.val + 1 = j.val → A i j = 1) :
    A.det = ∑ j : Fin (n + 1), (-1 : ℤ) ^ (n - j.val) * A (Fin.last n) j *
      (A.submatrix (Fin.castLE (Nat.le_of_lt j.isLt))
        (Fin.castLE (Nat.le_of_lt j.isLt))).det := by
  rw [Matrix.det_succ_row A (Fin.last n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hsign : (-1 : ℤ) ^ (n + j.val) = (-1) ^ (n - j.val) := by
    have he : n + j.val = (n - j.val) + 2 * j.val := by omega
    rw [he, pow_add, pow_mul]
    norm_num
  rw [Fin.val_last, hsign, Fin.succAbove_last]
  apply congrArg (fun z : ℤ => (-1 : ℤ) ^ (n - j.val) * A (Fin.last n) j * z)
  let M := A.submatrix Fin.castSucc j.succAbove
  have mz (i k : Fin n) (hk : j.val ≤ k.val) (hik : i.val < k.val) : M i k = 0 := by
    change A i.castSucc (j.succAbove k) = 0
    rw [Fin.succAbove_of_le_castSucc _ _ (show j ≤ k.castSucc from hk)]
    exact hz _ _ (by simpa using hik)
  have mo (k : Fin n) (hk : j.val ≤ k.val) : M k k = 1 := by
    change A k.castSucc (j.succAbove k) = 1
    rw [Fin.succAbove_of_le_castSucc _ _ (show j ≤ k.castSucc from hk)]
    exact ho _ _ rfl
  change M.det = _
  rw [det_trailing_ones M hj mz mo]
  apply congrArg Matrix.det
  ext x y
  change A _ (j.succAbove (Fin.castLE hj y)) = A _ _
  rw [Fin.succAbove_of_castSucc_lt _ _ (show (Fin.castLE hj y).castSucc < j from y.isLt)]
  rfl

end Young324546

namespace Young324546

open OMA.S_mo_324546

/-- The signed last-block recurrence is the Laplace expansion of the binomial
matrix. A leading minor uses the same bounds restricted to the corresponding prefix. -/
private theorem decreasingRowCount_det_bounds {N : ℕ} (A B : Fin N → ℕ)
    (hA : Antitone A) (hB : Antitone B) :
    (decreasingRowCount A B : ℤ) = Matrix.det (fun i j : Fin N => if j.val ≤ i.val + 1 then
      ((B i + 1 - A j).choose (i.val + 1 - j.val) : ℤ) else 0) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero =>
      have bone : decreasingRowCount A B = 1 :=
        Nat.card_of_subsingleton ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      rw [bone, Nat.cast_one]
      exact Matrix.det_fin_zero.symm
    | succ n =>
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun i j =>
        if j.val ≤ i.val + 1 then ((B i + 1 - A j).choose (i.val + 1 - j.val) : ℤ) else 0
      change (decreasingRowCount A B : ℤ) = M.det
      have hz (i j : Fin (n + 1)) (h : i.val + 1 < j.val) : M i j = 0 := by
        simp [M, Nat.not_le_of_lt h]
      have ho (i j : Fin (n + 1)) (h : i.val + 1 = j.val) : M i j = 1 := by
        simp [M, h]
      rw [decreasingRowCount_recurrence A B hA hB, hessenberg_det M hz ho]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm : M (Fin.last n) j = ((B (Fin.last n) + 1 - A j).choose (n + 1 - j.val) : ℤ) := by
        simp [M, Nat.le_of_lt j.isLt]
      rw [hm]
      apply congrArg (fun z : ℤ => (-1 : ℤ) ^ (n - j.val) *
        ((B (Fin.last n) + 1 - A j).choose (n + 1 - j.val) : ℤ) * z)
      exact ih j.val j.isLt _ _ (fun _ _ hij => hA hij) (fun _ _ hij => hB hij)

/-- The number of partitions between the bounds is their Kreweras determinant. -/
theorem decreasingRowCount_eq_krewerasDet (bs : List (ℕ × ℕ)) (hbs : IsYoungInterval bs) :
    (decreasingRowCount (fun i : Fin bs.length => (bs.get i).1)
      (fun i => (bs.get i).2) : ℤ) = (krewerasMatrix bs).det := by
  have hanti (f : ℕ × ℕ → ℕ) (hp : (bs.map f).Pairwise (fun x y => y ≤ x)) :
      Antitone (fun i : Fin bs.length => f (bs.get i)) := by
    intro i j hij
    rcases Fin.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp (List.pairwise_map.mp hp) i j hlt
  exact decreasingRowCount_det_bounds _ _ (hanti Prod.fst hbs.1) (hanti Prod.snd hbs.2.1)

end Young324546

namespace Young324546

open OMA.S_mo_324546

/-- Kreweras's determinant counts the vertices of a Young interval. -/
theorem interval_card_eq_kreweras (bs : List (ℕ × ℕ)) (hbs : IsYoungInterval bs) :
    ((intervalRows bs).card : ℤ) = (krewerasMatrix bs).det := by
  rw [interval_card_eq_decreasingRowCount]
  exact decreasingRowCount_eq_krewerasDet bs hbs

end Young324546

open OMA.S_mo_324546 in
theorem OMA.solution : type_of% @OMA.S_mo_324546.main := by
  intro bs hbs
  constructor
  · exact (edgeCount_eq_sum_removable bs).trans (Young324546.interval_corner_sum bs).symm
  · rw [Young324546.edgeCount_eq_sum_shiftBounds bs hbs, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hactive⟩ := Finset.mem_filter.mp hi
    exact Young324546.interval_card_eq_kreweras _ <|
      isYoungInterval_shiftBounds hbs (Finset.mem_range.mp hi) hactive
