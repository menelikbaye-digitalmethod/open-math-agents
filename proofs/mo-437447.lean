import OMAStatements.S_mo_437447

/-!
# Counting the rows in MO 437447

We encode a row index by its set of occupied binary positions. For a k-element
set V, the row sum equals (k+1)! times the sum over k-element sets U dominated
by V of two plus the least natural number absent from U. Here domination
means that the count for U in each initial interval is at least that for V.
Splitting these sets by their largest element yields the given row recursion.

Summing over V turns the count into a two-path ballot problem. Swapping the
suffixes after the first meeting counts the excluded path pairs. Summing the
remaining binomial coefficients gives the stated closed form.

Source: https://mathoverflow.net/questions/437447
-/

namespace BinCorr
open Finset

/-- Number of members strictly before the cut. -/
def height (U : Finset ℕ) (t : ℕ) : ℕ := (U.filter (· < t)).card

/-- A pair of subset paths that never cross. -/
def orderly (w : Finset ℕ × Finset ℕ) : Prop := ∀ t, height w.2 t ≤ height w.1 t

/-- The first path contains the forced initial segment. -/
def pathPairs (n s a b : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (((range n).powersetCard a).filter (range s ⊆ ·)) ×ˢ ((range n).powersetCard b)

noncomputable def prefixCount (n k s : ℕ) : ℕ := by
  classical
  exact ((pathPairs n s k k).filter orderly).card

lemma mem_pathPairs {n s a b : ℕ} {u v : Finset ℕ} :
    (u,v) ∈ pathPairs n s a b ↔ u ⊆ range n ∧ u.card = a ∧ range s ⊆ u ∧ v ⊆ range n ∧ v.card = b := by
  simp [pathPairs, and_assoc]

lemma height_succ (u : Finset ℕ) (t : ℕ) :
    height u (t+1) = height u t + if t ∈ u then 1 else 0 := by
  by_cases h : t ∈ u
  · have hh : u.filter (· < t+1) = insert t (u.filter (· < t)) := by
      ext j
      simp only [mem_filter, mem_insert]
      constructor <;> intro hs
      · rcases hs with ⟨hm,hl⟩; by_cases he : j = t <;> simp_all <;> omega
      · rcases hs with rfl | ⟨hm,hl⟩ <;> simp_all <;> omega
    unfold height
    rw [hh]
    simp [h]
  · have hh : u.filter (· < t+1) = u.filter (· < t) := by
      ext j
      simp only [mem_filter]
      constructor <;> rintro ⟨hm, hl⟩ <;> refine ⟨hm, ?_⟩
      · have : j ≠ t := fun he => h (he ▸ hm)
        omega
      · omega
    unfold height
    rw [hh]
    simp [h]

private noncomputable def cut (w : Finset ℕ × Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ t, height w.1 t < height w.2 t then Nat.find h else 0

private lemma cut_spec {w : Finset ℕ × Finset ℕ} (h : ¬ orderly w) :
    height w.1 (cut w) < height w.2 (cut w) ∧
      ∀ t < cut w, height w.2 t ≤ height w.1 t := by
  classical
  have hex : ∃ t, height w.1 t < height w.2 t := by simpa [orderly] using h
  simp only [cut, dif_pos hex]
  exact ⟨Nat.find_spec hex, fun t ht => Nat.le_of_not_gt (Nat.find_min hex ht)⟩

private lemma cut_gap {w : Finset ℕ × Finset ℕ} (h : ¬ orderly w) :
    height w.2 (cut w) = height w.1 (cut w) + 1 := by
  obtain ⟨hs, hb⟩ := cut_spec h
  generalize ht : cut w = t at *
  cases t with
  | zero => simp [height] at hs
  | succ t =>
    specialize hb t (by omega)
    rw [height_succ, height_succ] at hs ⊢
    by_cases h1 : t ∈ w.1 <;> by_cases h2 : t ∈ w.2 <;> simp [h1, h2] at hs ⊢ <;> omega

/-- Exchange the two tails from the cut onward. -/
private def splice (u v : Finset ℕ) (c : ℕ) :=
  (u.filter (· < c)) ∪ (v.filter (c ≤ ·))

private lemma mem_splice {i c : ℕ} {u v : Finset ℕ} :
    i ∈ splice u v c ↔ (if i < c then i ∈ u else i ∈ v) := by
  by_cases hi : i < c <;> simp [splice, hi, Nat.not_le.mpr, Nat.le_of_not_gt, *]

private lemma splice_prefix (u v : Finset ℕ) {t c : ℕ} (ht : t ≤ c) :
    height (splice u v c) t = height u t := by
  unfold height
  congr 1
  ext j
  simp only [mem_filter, mem_splice]
  by_cases hj : j < t
  · simp [hj, lt_of_lt_of_le hj ht]
  · simp [hj]

private lemma splice_card (u v : Finset ℕ) (c : ℕ) :
    (splice u v c).card + height v c = height u c + v.card := by
  have hd : Disjoint (u.filter (· < c)) (v.filter (c ≤ ·)) := by
    rw [disjoint_left]; intro i hi hj
    exact (not_lt.mpr (mem_filter.mp hj).2) (mem_filter.mp hi).2
  have hh := card_filter_add_card_filter_not (s := v) (fun i => i < c)
  simp [Nat.not_lt] at hh
  rw [splice, card_union_of_disjoint hd]
  unfold height
  omega

private noncomputable def reflPath (w : Finset ℕ × Finset ℕ) :=
  (splice w.1 w.2 (cut w), splice w.2 w.1 (cut w))

private lemma reflected_cut {w : Finset ℕ × Finset ℕ} (hw : ¬ orderly w) :
    cut (reflPath w) = cut w := by
  classical
  have same (t) (ht : t ≤ cut w) :
      height (reflPath w).1 t = height w.1 t ∧ height (reflPath w).2 t = height w.2 t :=
    ⟨splice_prefix _ _ ht, splice_prefix _ _ ht⟩
  obtain ⟨hc, hmin⟩ := cut_spec hw
  have ex : ∃ t, height (reflPath w).1 t < height (reflPath w).2 t :=
    ⟨cut w, by simpa only [(same _ le_rfl).1, (same _ le_rfl).2] using hc⟩
  simp only [cut, dif_pos ex] at ⊢
  change Nat.find ex = cut w
  apply (Nat.find_eq_iff ex).mpr
  constructor
  · simpa only [(same _ le_rfl).1, (same _ le_rfl).2] using hc
  · intro t ht
    rw [(same _ ht.le).1, (same _ ht.le).2]
    exact not_lt.mpr (hmin t ht)

private lemma reflected_bad {w : Finset ℕ × Finset ℕ} (hw : ¬ orderly w) : ¬ orderly (reflPath w) := by
  intro h
  have hh := h (cut w)
  change height (splice _ _ _) _ ≤ height (splice _ _ _) _ at hh
  rw [splice_prefix _ _ le_rfl, splice_prefix _ _ le_rfl] at hh
  exact (cut_spec hw).1.not_ge hh

private lemma reflected_twice {w : Finset ℕ × Finset ℕ} (hw : ¬ orderly w) :
    reflPath (reflPath w) = w := by
  change (splice _ _ (cut (reflPath w)), splice _ _ (cut (reflPath w))) = w
  rw [reflected_cut hw]
  apply Prod.ext <;> ext i <;> by_cases hi : i < cut w <;> simp only [Prod.fst, Prod.snd, reflPath, mem_splice, hi, if_true, if_false]

lemma height_le (u : Finset ℕ) (t : ℕ) : height u t ≤ t := by
  change (u.filter (· < t)).card ≤ t
  simpa only [card_range] using card_le_card (show u.filter (· < t) ⊆ range t by
    intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2)

lemma height_of_range {u : Finset ℕ} {t : ℕ} (h : range t ⊆ u) : height u t = t := by
  have hh : u.filter (· < t) = range t := by
    ext i
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun hi => h (mem_range.mpr hi))
  rw [height, hh, card_range]

lemma height_full {u : Finset ℕ} {n : ℕ} (h : u ⊆ range n) : height u n = u.card := by
  unfold height
  rw [filter_eq_self.mpr (fun i hi => mem_range.mp (h hi))]

private lemma refl_mem {w : Finset ℕ × Finset ℕ} {n s a b : ℕ}
    (hw : w ∈ pathPairs n s a b) (hb : ¬ orderly w) :
    reflPath w ∈ pathPairs n s (b-1) (a+1) := by
  obtain ⟨u, v⟩ := w
  obtain ⟨hu, huc, hs, hv, hvc⟩ := mem_pathPairs.mp hw
  have hcut : s ≤ cut (u,v) := by
    by_contra! he
    have hh : range (cut (u,v)) ⊆ u := (range_mono he.le).trans hs
    have hg := (cut_spec hb).1
    change height u _ < height v _ at hg
    rw [height_of_range hh] at hg
    exact (height_le v _).not_gt hg
  have hg := cut_gap hb
  change height v _ = height u _ + 1 at hg
  have huc' := splice_card u v (cut (u,v))
  have hvc' := splice_card v u (cut (u,v))
  rw [hvc] at huc'
  rw [huc] at hvc'
  apply mem_pathPairs.mpr
  refine ⟨?_, by dsimp [reflPath]; omega, ?_, ?_, by dsimp [reflPath]; omega⟩
  · intro i hi
    change i ∈ splice _ _ _ at hi
    rw [mem_splice] at hi
    split at hi
    · exact hu hi
    · exact hv hi
  · intro i hi
    apply mem_splice.mpr
    simp [(mem_range.mp hi).trans_le hcut, hs hi]
  · intro i hi
    change i ∈ splice _ _ _ at hi
    rw [mem_splice] at hi
    split at hi
    · exact hv hi
    · exact hu hi

private lemma small_bad {n s k : ℕ} {w : Finset ℕ × Finset ℕ}
    (hw : w ∈ pathPairs n s (k-1) (k+1)) : ¬ orderly w := by
  obtain ⟨u,v⟩ := w
  obtain ⟨hu,huc,_,hv,hvc⟩ := mem_pathPairs.mp hw
  intro h
  have hh := h n
  change height v n ≤ height u n at hh
  rw [height_full hv, height_full hu, huc, hvc] at hh
  omega

private lemma card_paths {n s a b : ℕ} (hs : s ≤ n) (ha : a ≤ n) :
    (pathPairs n s a b).card = n.choose b * (n-s).choose (n-a) := by
  unfold pathPairs
  rw [card_product, card_powersetCard, card_range, mul_comm]
  congr 1
  by_cases h : s ≤ a
  · rw [card_filter_powersetCard_subset _ _ _ (range_mono hs) (by simpa using h)]
    simp only [card_range]
    rw [← Nat.choose_symm (n:=n-s) (k:=a-s) (by omega)]
    congr 1
    omega
  · have he : ((range n).powersetCard a).filter (range s ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw,hsw⟩ := mem_filter.mp hw
      have hcard := card_le_card hsw
      rw [card_range, (mem_powersetCard.mp hw).2] at hcard
      exact h hcard
    rw [he, card_empty, Nat.choose_eq_zero_of_lt (by omega)]

lemma prefixCount_add (n k s : ℕ) (hs : s ≤ k) (hk : k ≤ n) :
    prefixCount n k s + n.choose (k+1) * (n-s).choose (n-k+1) =
      n.choose k * (n-s).choose (n-k) := by
  classical
  have hall := card_filter_add_card_filter_not (s := pathPairs n s k k) orderly
  change prefixCount n k s + _ = _ at hall
  rw [card_paths (hs.trans hk) hk] at hall
  rw [← hall]
  congr 1
  by_cases h0 : k = 0
  · subst k
    have he : (pathPairs n s 0 0).filter (fun w => ¬ orderly w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v⟩ hw
      obtain ⟨hp,hn⟩ := mem_filter.mp hw
      obtain ⟨_,hu,_,_,hv⟩ := mem_pathPairs.mp hp
      rw [card_eq_zero] at hu hv
      subst u; subst v
      exact hn (fun _ => le_rfl)
    rw [he, card_empty, Nat.choose_eq_zero_of_lt (by omega : n-s < n-0+1), mul_zero]
  · have hbij : ((pathPairs n s k k).filter (fun w => ¬ orderly w)).card =
        (pathPairs n s (k-1) (k+1)).card := by
      apply card_nbij' reflPath reflPath
      · intro w hw
        obtain ⟨hw,hb⟩ := mem_filter.mp hw
        exact refl_mem hw hb
      · intro w hw
        have hb := small_bad hw
        apply mem_filter.mpr
        refine ⟨?_, reflected_bad hb⟩
        have hh := refl_mem hw hb
        simpa [show k - 1 + 1 = k by omega] using hh
      · intro w hw
        exact reflected_twice (mem_filter.mp hw).2
      · intro w hw
        exact reflected_twice (small_bad hw)
    rw [hbij, card_paths (hs.trans hk) (by omega)]
    congr 2
    omega

open Finset

def width (V : Finset ℕ) := V.sup (·+1)

lemma lt_width {V : Finset ℕ} {j : ℕ} (hj : j ∈ V) : j < width V :=
  le_sup (f := (·+1)) hj

lemma subset_width (V : Finset ℕ) : V ⊆ range (width V) := fun _ h => mem_range.mpr (lt_width h)

private lemma width_insert {p : ℕ} {V : Finset ℕ} (h : width V ≤ p) :
    width (insert p V) = p+1 := by
  change (insert p V).sup (·+1) = p+1
  rw [Finset.sup_insert]; change max _ (width V) = _
  omega

private lemma exists_miss (U : Finset ℕ) : ∃ n : ℕ, n ∉ U :=
  ⟨width U, fun h => (lt_width h).false⟩

def mex (U : Finset ℕ) := Nat.find (exists_miss U)

lemma mex_not_mem (U : Finset ℕ) : mex U ∉ U := Nat.find_spec (exists_miss U)

lemma range_mex (U : Finset ℕ) : range (mex U) ⊆ U := by
  intro i hi
  by_contra! hh
  exact Nat.find_min (exists_miss U) (mem_range.mp hi) hh

lemma mex_le_card (U : Finset ℕ) : mex U ≤ U.card := by
  simpa using card_le_card (range_mex U)

lemma range_sub_iff_mex (U : Finset ℕ) (s : ℕ) : range s ⊆ U ↔ s ≤ mex U := by
  constructor
  · intro hs
    by_contra! h
    exact mex_not_mem U (hs (mem_range.mpr h))
  · intro h
    exact (range_mono h).trans (range_mex U)

private lemma mex_range (q : ℕ) : mex (range q) = q := by
  apply le_antisymm
  · simpa using mex_le_card (range q)
  · exact (range_sub_iff_mex _ _).mp Subset.rfl

private lemma mex_insert_of_lt {U : Finset ℕ} {t : ℕ} (hto : mex U < t) :
    mex (insert t U) = mex U := by
  apply (Nat.find_eq_iff _).mpr
  refine ⟨by simp [hto.ne, mex_not_mem], ?_⟩
  intro j hj hm
  exact hm (mem_insert_of_mem (range_mex _ (mem_range.mpr hj)))

noncomputable def choices (V : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((range (width V)).powersetCard V.card).filter (fun U => orderly (U,V))

noncomputable def mass (V : Finset ℕ) : ℕ :=
  (V.card+1).factorial * ∑ U ∈ choices V, (mex U + 2)

noncomputable def fill (V : Finset ℕ) : Finset ℕ :=
  if h : (range (width V) \ V).Nonempty then insert ((range (width V) \ V).max' h) V else V

lemma mem_choices {U V : Finset ℕ} :
    U ∈ choices V ↔ U ⊆ range (width V) ∧ U.card = V.card ∧ orderly (U,V) := by
  classical
  simp [choices, and_assoc]

private lemma height_of_above (A : Finset ℕ) {t : ℕ} (h : width A ≤ t) :
    height A t = A.card := height_full ((subset_width A).trans (range_mono h))

private lemma height_insert {A : Finset ℕ} {p : ℕ} (hp : p ∉ A) (t : ℕ) :
    height (insert p A) t = height A t + if p < t then 1 else 0 := by
  classical
  by_cases h : p<t <;> simp [height, filter_insert, h, hp]

private lemma far_insert_iff {A W : Finset ℕ} {p t : ℕ}
    (hp : width A ≤ p) (ht : width A ≤ t) (htp : t ≤ p)
    (hw : W ⊆ range (width A)) (hcard : W.card = A.card) :
    orderly (insert t W, insert p A) ↔ orderly (W,A) := by
  have hn : t ∉ W := fun h => (mem_range.mp (hw h)).not_ge ht
  have pn : p ∉ A := fun h => (lt_width h).not_ge hp
  have hwidth : width W ≤ width A := Finset.sup_le fun j hj => mem_range.mp (hw hj)
  constructor <;> intro h u
  · have H := h u
    change height (insert p A) u ≤ height (insert t W) u at H
    rw [height_insert pn, height_insert hn] at H
    by_cases hu : u ≤ t
    · simpa [not_lt.mpr hu, not_lt.mpr (hu.trans htp)] using H
    · change height A u ≤ height W u
      rw [height_of_above _ (by omega), height_of_above _ (by omega), hcard]
  · have H := h u
    change height A u ≤ height W u at H
    change height (insert p A) u ≤ height (insert t W) u
    rw [height_insert pn, height_insert hn]
    split <;> split <;> omega

private noncomputable def farDomain (A : Finset ℕ) (p : ℕ) := (Icc (width A) p) ×ˢ choices A

private def adjoin (v : ℕ × Finset ℕ) := insert v.1 v.2

private lemma far_image {A : Finset ℕ} {p : ℕ} (hp : width A ≤ p) :
    ((choices (insert p A)).filter (fun U => ¬ U ⊆ range (width A))) =
      (farDomain A p).image adjoin := by
  classical
  have hpn : p ∉ A := fun hh => (lt_width hh).not_ge hp
  ext U
  constructor
  · rintro hu
    obtain ⟨hu, hb⟩ := mem_filter.mp hu
    obtain ⟨hs,hcard,hord⟩ := mem_choices.mp hu
    rw [width_insert hp] at hs
    rw [card_insert_of_notMem hpn] at hcard
    obtain ⟨t,ht,hout⟩ := Finset.not_subset.mp hb
    have htq : width A ≤ t := by simpa using hout
    have htp : t ≤ p := by simpa using hs ht
    let W := U.erase t
    have hwc : W.card = A.card := by simp [W, card_erase_of_mem ht, hcard]
    have hw : W ⊆ range (width A) := by
      have H := hord (width A)
      change height (insert p A) _ ≤ height U _ at H
      rw [height_insert hpn, height_of_above _ le_rfl, if_neg (not_lt.mpr hp), add_zero] at H
      have he : U.filter (· < width A) ⊆ W := by
        intro j hj
        have hjt := (mem_filter.mp hj).2.trans_le htq
        exact mem_erase.mpr ⟨hjt.ne, (mem_filter.mp hj).1⟩
      have heq := Finset.eq_of_subset_of_card_le he (by simpa [hwc, height] using H)
      intro i hi
      rw [← heq] at hi
      exact mem_range.mpr (mem_filter.mp hi).2
    have huform : insert t W = U := insert_erase ht
    refine mem_image.mpr ⟨(t,W), mem_product.mpr ⟨mem_Icc.mpr ⟨htq,htp⟩, ?_⟩, huform⟩
    exact mem_choices.mpr ⟨hw, hwc,
      (far_insert_iff hp htq htp hw hwc).mp (by simpa only [huform] using hord)⟩
  · rintro hx
    obtain ⟨⟨t,W⟩,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,hw⟩ := mem_product.mp hv
    obtain ⟨htq,htp⟩ := mem_Icc.mp ht
    obtain ⟨hw,hwc,hord⟩ := mem_choices.mp hw
    have htn : t ∉ W := fun hh => (mem_range.mp (hw hh)).not_ge htq
    refine mem_filter.mpr ⟨mem_choices.mpr ⟨?_,?_, (far_insert_iff hp htq htp hw hwc).mpr hord⟩, ?_⟩
    · rw [width_insert hp]
      change insert t W ⊆ _
      exact insert_subset (mem_range.mpr (by omega)) (hw.trans (range_mono (by omega)))
    · change (insert t W).card = _
      simp [htn, hpn, hwc]
    · intro hsub
      exact (not_lt.mpr htq) (mem_range.mp (hsub (mem_insert_self t W)))

private lemma adjoin_inj {A : Finset ℕ} {p : ℕ} : Set.InjOn adjoin (farDomain A p) := by
  classical
  rintro ⟨t,W⟩ htw ⟨j,V⟩ hjv he
  obtain ⟨ht,hw⟩ := mem_product.mp htw
  obtain ⟨hj,hv⟩ := mem_product.mp hjv
  have hw := (mem_choices.mp hw).1
  have hv := (mem_choices.mp hv).1
  have hqt := (mem_Icc.mp ht).1
  have hqj := (mem_Icc.mp hj).1
  change insert t W = insert j V at he
  have hin : t ∈ insert j V := he ▸ mem_insert_self t W
  have heq : t = j := (mem_insert.mp hin).resolve_right (fun hh => (mem_range.mp (hv hh)).not_ge hqt)
  subst j
  congr 1
  have htW : t ∉ W := fun hh => (mem_range.mp (hw hh)).not_ge hqt
  have htV : t ∉ V := fun hh => (mem_range.mp (hv hh)).not_ge hqt
  simpa [htW,htV] using congrArg (fun s : Finset ℕ => s.erase t) he

private lemma choices_range (q : ℕ) : choices (range q) = {range q} := by
  classical
  have wq : width (range q) ≤ q := Finset.sup_le (fun j hj => mem_range.mp hj)
  ext U
  rw [mem_choices, mem_singleton]
  constructor
  · intro ⟨hu,hc,_⟩
    exact Finset.eq_of_subset_of_card_le (hu.trans (range_mono wq)) hc.ge
  · rintro rfl
    exact ⟨subset_width _,rfl,fun _ => le_rfl⟩

private lemma near_choices {A : Finset ℕ} {p : ℕ} (hp : width A ≤ p)
    (hm : (range (width A) \ A).Nonempty) :
    ((choices (insert p A)).filter (· ⊆ range (width A))) = choices (fill A) := by
  classical
  let m := (range (width A) \ A).max' hm
  have hm0 : m ∈ range (width A) \ A := max'_mem _ _
  obtain ⟨hmq,hmn⟩ := mem_sdiff.mp hm0
  have hmql := mem_range.mp hmq
  have hpn : p ∉ A := fun h => (lt_width h).not_ge hp
  have hw : width (insert m A) = width A := by
    change (insert m A).sup (·+1) = _
    rw [Finset.sup_insert]
    exact max_eq_right hmql
  have hf : fill A = insert m A := dif_pos hm
  rw [hf]
  ext U
  simp only [mem_filter, mem_choices, hw, width_insert hp, card_insert_of_notMem hmn,
    card_insert_of_notMem hpn]
  constructor
  · rintro ⟨⟨_,hc,ho⟩,hu⟩
    refine ⟨hu, hc, ?_⟩
    intro t
    change height (insert m A) t ≤ height U t
    rw [height_insert hmn]
    by_cases hmt : t ≤ m
    · have H := ho t
      change height (insert p A) _ ≤ _ at H
      rw [height_insert hpn, if_neg (not_lt.mpr (by omega : t ≤ p))] at H
      simpa [not_lt.mpr hmt] using H
    · have tail : U.filter (t ≤ ·) ⊆ A.filter (t ≤ ·) := by
        intro j hj
        obtain ⟨hju,hjt⟩ := mem_filter.mp hj
        refine mem_filter.mpr ⟨?_,hjt⟩
        by_contra hjA
        have hle : j ≤ m := le_max' _ _ (mem_sdiff.mpr ⟨hu hju,hjA⟩)
        omega
      have H1 := card_filter_add_card_filter_not (s := A) (fun j => j<t)
      have H2 := card_filter_add_card_filter_not (s := U) (fun j => j<t)
      change (A.filter (· < t)).card + _ ≤ (U.filter (· < t)).card
      simp only [not_lt] at H1 H2
      have hh := card_le_card tail
      rw [if_pos (by omega : m<t)]
      omega
  · rintro ⟨hu,hc,ho⟩
    refine ⟨⟨hu.trans (range_mono (by omega)),hc,?_⟩,hu⟩
    intro t
    have HH := ho t
    change height (insert m A) t ≤ height U t at HH
    change height (insert p A) t ≤ height U t
    rw [height_insert hpn]
    rw [height_insert hmn] at HH
    split <;> split at HH <;> omega

private lemma near_empty {A : Finset ℕ} {p : ℕ} (hp : width A ≤ p) (hA : A = range (width A)) :
    ((choices (insert p A)).filter (· ⊆ range (width A))) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro U hu
  obtain ⟨hu,hs⟩ := mem_filter.mp hu
  have hc := (mem_choices.mp hu).2.1
  have hpA : p ∉ A := fun h => (lt_width h).not_ge hp
  rw [card_insert_of_notMem hpA] at hc
  have hh := card_le_card hs
  rw [← hA, hc] at hh
  omega

lemma mass_empty : mass ∅ = 2 := by
  rw [mass, show choices ∅ = {∅} by simpa using choices_range 0]
  simp [show mex ∅ = 0 by simpa using mex_range 0]

private lemma far_sum {A : Finset ℕ} {p : ℕ} (hp : width A ≤ p) :
    (∑ U ∈ (choices (insert p A)).filter (fun U => ¬ U ⊆ range (width A)), (mex U + 2)) =
      (p + 1 - width A) * (∑ W ∈ choices A, (mex W + 2)) +
        (if A = range (width A) then 1 else 0) := by
  classical
  let q := width A
  have hpt (v : ℕ × Finset ℕ) (hv : v ∈ farDomain A p) :
      mex (adjoin v) + 2 = (mex v.2 + 2) + (if v = (q, range q) then 1 else 0) := by
    obtain ⟨t,W⟩ := v
    obtain ⟨hti,hW⟩ := mem_product.mp hv
    obtain ⟨hqt,_⟩ := mem_Icc.mp hti
    obtain ⟨hw,_,_⟩ := mem_choices.mp hW
    have hm : mex W ≤ q := (mex_le_card W).trans (by simpa using card_le_card hw)
    by_cases he : (t,W) = (q,range q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [adjoin, ← range_add_one, mex_range]
    · rw [if_neg he, add_zero]
      have hlt : mex W < t := by
        by_contra! h
        have hq : q = t := by omega
        have hm' : mex W = q := by omega
        have hW : W = range q := Subset.antisymm hw (hm' ▸ range_mex W)
        exact he (Prod.ext hq.symm hW)
      simp [adjoin, mex_insert_of_lt hlt]
  have hmem : (q,range q) ∈ farDomain A p ↔ A = range q := by
    constructor
    · intro h
      have hc := (mem_choices.mp (mem_product.mp h).2).2.1
      exact Finset.eq_of_subset_of_card_le (subset_width A) hc.le
    · intro he
      apply mem_product.mpr
      refine ⟨mem_Icc.mpr ⟨le_rfl,hp⟩, ?_⟩
      rw [he,choices_range]; simp
  rw [far_image hp, sum_image (by exact adjoin_inj)]
  rw [sum_congr rfl hpt, sum_add_distrib]
  congr 1
  · simp [farDomain, Finset.sum_product, smul_eq_mul]
  · simp only [Finset.sum_ite_eq', hmem]
    rfl
lemma mass_insert {A : Finset ℕ} {p : ℕ} (hp : width A ≤ p) :
    mass (insert p A) = mass (fill A) + (A.card+2)*(p+1-width A)*mass A := by
  classical
  have hpn : p ∉ A := fun h => (lt_width h).not_ge hp
  have hsplit := sum_filter_add_sum_filter_not (choices (insert p A))
    (fun U => U ⊆ range (width A)) (fun U => mex U + 2)
  rw [far_sum hp] at hsplit
  by_cases hm : (range (width A) \ A).Nonempty
  · have hn : A ≠ range (width A) := by
      rintro he
      obtain ⟨j,hj⟩ := hm
      exact (mem_sdiff.mp hj).2 (he.symm ▸ (mem_sdiff.mp hj).1)
    have hc : (fill A).card = A.card + 1 := by
      rw [fill, dif_pos hm, card_insert_of_notMem]
      exact (mem_sdiff.mp (max'_mem _ hm)).2
    rw [near_choices hp hm, if_neg hn, add_zero] at hsplit
    simp only [mass, hc, card_insert_of_notMem hpn, ← hsplit]
    have hfact := Nat.factorial_succ (A.card+1)
    nlinarith only [show (A.card+1+1).factorial * ((p+1-width A)*(∑ U ∈ choices A, (mex U+2))) =
      (A.card+2)*(p+1-width A)*((A.card+1).factorial*(∑ U ∈ choices A, (mex U+2))) by
        rw [hfact]; ring]
  · have hA : A = range (width A) := by
      apply Subset.antisymm (subset_width A)
      intro j hj
      by_contra hja
      exact hm ⟨j,mem_sdiff.mpr ⟨hj,hja⟩⟩
    have hc : A.card = width A := by
      calc
        A.card = (range (width A)).card := congrArg Finset.card hA
        _ = _ := card_range _
    have hf : fill A = A := dif_neg hm
    have hs : choices A = {A} := by
      calc
        choices A = choices (range (width A)) := congrArg choices hA
        _ = {range (width A)} := choices_range _
        _ = {A} := congrArg singleton hA.symm
    have hmx : mex A = A.card := by
      calc
        mex A = mex (range (width A)) := congrArg mex hA
        _ = _ := (mex_range _).trans hc.symm
    rw [near_empty hp hA, if_pos hA] at hsplit
    simp only [sum_empty, zero_add, hs, sum_singleton, hmx] at hsplit
    simp only [mass, hf, card_insert_of_notMem hpn, ← hsplit, hs, sum_singleton, hmx]
    rw [Nat.factorial_succ (A.card+1)]
    ring

open Classical in
private lemma choices_as_filter {V : Finset ℕ} {n k : ℕ}
    (hV : V ∈ (range n).powersetCard k) :
    choices V = ((range n).powersetCard k).filter (fun U => orderly (U,V)) := by
  classical
  obtain ⟨hVn, hVk⟩ := mem_powersetCard.mp hV
  have hwidth : width V ≤ n := Finset.sup_le fun j hj => mem_range.mp (hVn hj)
  ext U
  rw [mem_choices, mem_filter, mem_powersetCard]
  constructor
  · exact fun ⟨hb,hc,ho⟩ => ⟨⟨hb.trans (range_mono hwidth), hc.trans hVk⟩,ho⟩
  · rintro ⟨⟨_,hc⟩,ho⟩
    have hht := ho (width V)
    change height V (width V) ≤ (U.filter (· < width V)).card at hht
    rw [height_full (subset_width _), hVk, ← hc] at hht
    have heq := Finset.eq_of_subset_of_card_le (filter_subset (· < width V) U) hht
    refine ⟨?_, hc.trans hVk.symm, ho⟩
    intro j hj
    have hj' : j ∈ U.filter (· < width V) := heq.symm ▸ hj
    exact mem_range.mpr (mem_filter.mp hj').2

private lemma prefix_as_sum (n k s : ℕ) :
    prefixCount n k s =
      ∑ V ∈ (range n).powersetCard k, ∑ U ∈ choices V, if range s ⊆ U then 1 else 0 := by
  classical
  unfold prefixCount pathPairs
  rw [card_eq_sum_ones, sum_filter, sum_product, sum_comm]
  apply sum_congr rfl
  intro V hV
  rw [choices_as_filter hV, sum_filter, sum_filter]
  apply sum_congr rfl
  intro U _
  by_cases hp : range s ⊆ U <;> by_cases ho : orderly (U,V) <;> simp [hp,ho]

private lemma prefix_sum_weight (k : ℕ) {U : Finset ℕ} (h : U.card = k) :
    (∑ s ∈ range (k+1), if range s ⊆ U then 1 else 0) = mex U + 1 := by
  classical
  have hm : mex U ≤ k := (mex_le_card U).trans h.le
  have hh : ((range (k+1)).filter (fun s => range s ⊆ U)) = range (mex U+1) := by
    ext s
    simp only [mem_filter, mem_range, range_sub_iff_mex]
    omega
  simp [Finset.sum_boole, hh]

private lemma sum_choices (n k : ℕ) :
    ∑ V ∈ (range n).powersetCard k, ∑ U ∈ choices V, (mex U + 2) =
      prefixCount n k 0 + ∑ s ∈ range (k+1), prefixCount n k s := by
  classical
  simp only [prefix_as_sum]
  rw [sum_comm (s := range (k+1)), ← sum_add_distrib]
  apply sum_congr rfl
  intro V hV
  rw [sum_comm (s := range (k+1)), ← sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  have hc := (mem_choices.mp hU).2.1.trans (mem_powersetCard.mp hV).2
  rw [prefix_sum_weight k hc]
  simp
  omega

lemma grouped_mass (n k : ℕ) :
    ∑ V ∈ (range n).powersetCard k, mass V =
      (k+1).factorial * (prefixCount n k 0 + ∑ s ∈ range (k+1), prefixCount n k s) := by
  rw [← sum_choices, mul_sum]
  exact sum_congr rfl fun V hV => by simp only [mass, (mem_powersetCard.mp hV).2]

private lemma support_below_iff (j n : ℕ) :
    j < 2^n ↔ Finset.equivBitIndices j ⊆ range n := by
  constructor
  · intro h i hi
    have hbit := Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
    have hle : 2^i ≤ j := Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr hbit)
    exact mem_range.mpr (by_contra fun h' => (not_lt_of_ge
      ((Nat.pow_le_pow_right (by omega : 0 < 2) (not_lt.mp h')).trans hle)) h)
  · intro h
    have hl : j ≤ 2^n-1 := Nat.le_of_testBit fun i hi => by
      have hp := mem_range.mp (h (List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr hi)))
      simpa using hp
    have := Nat.two_pow_pos n
    omega

lemma total_mass (n : ℕ) :
    ∑ j ∈ range (2^n), mass (Finset.equivBitIndices j) =
      ∑ k ∈ range (n+1), (k+1).factorial *
        (prefixCount n k 0 + ∑ s ∈ range (k+1), prefixCount n k s) := by
  classical
  have hreindex : ∑ j ∈ range (2^n), mass (Finset.equivBitIndices j) =
      ∑ V ∈ (range n).powerset, mass V := by
    apply sum_equiv Finset.equivBitIndices _ (fun _ _ => rfl)
    intro j
    simpa only [mem_range, mem_powerset] using support_below_iff j n
  rw [hreindex]
  have hmaps (V : Finset ℕ) (h : V ∈ (range n).powerset) : V.card ∈ range (n+1) := by
    have hh := card_le_card (mem_powerset.mp h)
    simpa using hh
  rw [← sum_fiberwise_of_maps_to hmaps mass]
  apply sum_congr rfl
  intro k _
  have hfilter : ((range n).powerset.filter fun V => V.card = k) = (range n).powersetCard k := by
    ext; simp
  rw [hfilter, grouped_mass]

end BinCorr

namespace OMA.S_mo_437447

/-- The integer consisting of w ones has binary length w. -/
private theorem mask_size (w : ℕ) : (2 ^ w - 1).size = w := by
  apply le_antisymm
  · apply Nat.size_le.mpr
    have hp : 0 < 2 ^ w := Nat.two_pow_pos _
    omega
  · cases w with
    | zero => exact Nat.zero_le _
    | succ w =>
      apply Nat.lt_size.mpr
      rw [pow_succ]
      have hp := Nat.two_pow_pos w
      omega

private theorem h_mask (w : ℕ) : h (2 ^ w - 1) = 0 := by
  rw [h]
  split_ifs with hen hones
  · rfl
  · rfl
  · exact (hones (by rw [mask_size])).elim

private theorem s_lt_two_pow {w n : ℕ} (hn : n < 2 ^ w) : s n < 2 ^ w := by
  induction w generalizing n with
  | zero =>
    simp at hn
    subst n
    simp [s, h]
  | succ w ih =>
    by_cases hmask : n = 2 ^ (w+1) - 1
    · subst n
      simpa [s, h_mask] using hn
    by_cases hzero : n = 0
    · subst n
      simpa [s, h] using hn
    by_cases hones : n = 2 ^ n.size - 1
    · have hz : h n = 0 := by rw [h]; split_ifs <;> grind
      simpa [s, hz] using hn
    have hh : h n = h (n / 2) + 1 := by rw [h]; split_ifs <;> grind
    by_cases hhalf : h (n / 2) = 0
    · simp [s, hh, hhalf]
      omega
    · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hhalf
      have hhalfBound : n / 2 < 2 ^ w := by rw [pow_succ] at hn; omega
      have hrec := ih hhalfBound
      simp [s, hh, hb, pow_succ] at hrec ⊢
      omega

theorem f_lt_for_row {n : ℕ} (hn : n ≠ 0) : f n < n := by
  unfold f
  have hp := Nat.two_pow_pos (ell n)
  omega

theorem s_f_lt_for_row {n : ℕ} (hn : n ≠ 0) : s (f n) < n := by
  have ha : 2 ^ ell n ≤ n := Nat.pow_log_le_self 2 hn
  have hb := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hf : f n < 2 ^ ell n := by
    rw [pow_succ] at hb
    change n - 2 ^ Nat.log 2 n < 2 ^ Nat.log 2 n
    omega
  exact (s_lt_two_pow hf).trans_le ha

private theorem row_fuel_stable (n : ℕ) : ∀ j b c : ℕ, n < b → n < c →
    TAux b n j = TAux c n j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j b c hb hc
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    by_cases hj : j = 0
    · simp [TAux, hj]
    by_cases hn : n = 0
    · simp [TAux, hj, hn]
    by_cases hj1 : j = 1
    · simp [TAux, hj, hn, hj1]
    have hf := f_lt_for_row hn
    have hsf := s_f_lt_for_row hn
    simp only [TAux, if_neg hj, if_neg hn, if_neg hj1]
    rw [ih (f n) hf (j-1) b c (by omega) (by omega),
        ih (s (f n)) hsf j b c (by omega) (by omega)]

theorem row_entry_rec {n j : ℕ} (hn : n ≠ 0) (hj : 2 ≤ j) :
    T n j = (wt (f n) + 2) * (g n + 1) * T (f n) (j - 1) + T (s (f n)) j := by
  change TAux (n+1) n j = _
  rw [TAux]
  simp only [if_neg (by omega : j ≠ 0), if_neg hn, if_neg (by omega : j ≠ 1)]
  unfold T
  rw [row_fuel_stable _ _ n (f n+1) (f_lt_for_row hn) (by omega),
      row_fuel_stable _ _ n (s (f n)+1) (s_f_lt_for_row hn) (by omega)]

lemma bits_below {a p : ℕ} (ha : a < 2 ^ p) :
    Finset.equivBitIndices a ⊆ Finset.range p := by
  intro i hi
  have hmem : i ∈ a.bitIndices := List.mem_toFinset.mp hi
  have hbound := (Nat.two_pow_le_of_mem_bitIndices hmem).trans_lt ha
  exact Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hbound)

lemma bits_insert_top {a p : ℕ} (ha : a < 2 ^ p) :
    Finset.equivBitIndices (2 ^ p + a) = insert p (Finset.equivBitIndices a) := by
  apply Finset.equivBitIndices.symm.injective
  rw [Equiv.symm_apply_apply, Finset.equivBitIndices_symm_apply]
  have hp : p ∉ Finset.equivBitIndices a := fun h => (Finset.notMem_range_self) (bits_below ha h)
  rw [Finset.sum_insert hp]
  simp [Finset.equivBitIndices_apply]

lemma wt_eq_bits_card (a : ℕ) : wt a = (Finset.equivBitIndices a).card := by
  rw [wt, Nat.digits_two_eq_bits, Finset.equivBitIndices_apply,
    List.toFinset_card_of_nodup Nat.bitIndices_sorted.nodup]
  induction a using Nat.binaryRecFromOne with
  | zero => simp
  | one => decide
  | bit b n hn ih =>
    rw [Nat.bits_append_bit _ _ fun he => absurd he hn]
    cases b <;> simp [Nat.bitIndices_bit_true, Nat.bitIndices_bit_false, ih] <;> omega

lemma ell_top {p a : ℕ} (ha : a < 2 ^ p) : ell (2 ^ p + a) = p := by
  unfold ell
  apply (Nat.log_eq_iff (Or.inr ⟨Nat.one_lt_two, by positivity⟩)).2
  rw [pow_succ]
  omega

lemma f_top {p a : ℕ} (ha : a < 2 ^ p) : f (2 ^ p + a) = a := by
  simp [f, ell_top ha]

private lemma size_half {a : ℕ} (ha : a ≠ 0) : a.size = (a/2).size + 1 := by
  induction a using Nat.binaryRec' with
  | zero => contradiction
  | bit b n _ ih =>
    rw [Nat.size_bit ha]
    congr 1
    simp [← Nat.div2_val, Nat.div2_bit]

lemma g_top {a p : ℕ} (ha : a < 2 ^ p) : g (2 ^ p + a) + 1 = p + 1 - a.size := by
  induction p generalizing a with
  | zero =>
    simp at ha
    subst a
    change g 1 + 1 = 1
    rw [g]; simp
  | succ p ih =>
    by_cases hzero : a = 0
    · subst a
      have hl : Nat.log 2 (2 ^ (p+1)) = p+1 := Nat.log_pow Nat.one_lt_two _
      rw [Nat.add_zero, g]
      simp [hl]
    · have hpos : 2 ^ (p+1) + a ≠ 0 := by positivity
      have hnot : 2 ^ (p+1) + a ≠ 2 ^ (Nat.log 2 (2 ^ (p+1) + a)) := by
        change _ ≠ 2 ^ ell _
        rw [ell_top ha]
        omega
      have heq : (2 ^ (p+1) + a)/2 = 2 ^ p + a/2 := by rw [pow_succ]; omega
      have hhalf : a/2 < 2 ^ p := by rw [pow_succ] at ha; omega
      rw [g, dif_neg hpos, if_neg hnot, heq, ih hhalf, size_half hzero]
      omega

lemma bits_sup_size (a : ℕ) : (Finset.equivBitIndices a).sup (· + 1) = a.size := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact Finset.mem_range.mp (bits_below (Nat.lt_size_self a) hi)
  · apply Nat.size_le.mpr
    let w := (Finset.equivBitIndices a).sup (· + 1)
    have ht : Finset.equivBitIndices a ⊆ Finset.range w := by
      intro i hi
      exact Finset.mem_range.mpr (Finset.le_sup (f := (· + 1)) hi)
    have hsum : a ≤ ∑ i ∈ Finset.range w, 2 ^ i := by
      calc
        a = ∑ i ∈ Finset.equivBitIndices a, 2 ^ i := by simp [Finset.equivBitIndices_apply]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ht (by intros; exact Nat.zero_le _)
    have hgeom : ∀ d : ℕ, (∑ i ∈ Finset.range d, 2 ^ i) + 1 = 2 ^ d := by
      intro d
      induction d with
      | zero => simp
      | succ d ih => rw [Finset.sum_range_succ, pow_succ]; omega
    change a < 2 ^ w
    exact lt_of_le_of_lt hsum (by have := hgeom w; omega)

private def missingBits (n : ℕ) := 2 ^ n.size - (n+1)

private lemma size_half_step {n : ℕ} (hn : n ≠ 0) :
    n.size = (n/2).size + 1 := by
  have hb : Nat.bit n.bodd n.div2 ≠ 0 := by simpa [Nat.bit_bodd_div2] using hn
  have hs := Nat.size_bit hb
  rw [Nat.bit_bodd_div2] at hs
  exact hs

private lemma h_size_missing (n : ℕ) : h n = (missingBits n).size := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [h, missingBits]
    have hb := Nat.lt_size_self n
    have hzero : missingBits n = 0 ↔ n = 2 ^ n.size - 1 := by unfold missingBits; omega
    by_cases hw : n = 2 ^ n.size - 1
    · conv_lhs => rw [h, dif_neg hn, if_pos hw]
      rw [hzero.mpr hw, Nat.size_zero]
    have hnm : missingBits n ≠ 0 := fun h' => hw (hzero.mp h')
    have hhalf : missingBits n / 2 = missingBits (n/2) := by
      unfold missingBits
      rw [size_half_step hn, pow_succ]
      omega
    conv_lhs => rw [h, dif_neg hn, if_neg hw]
    rw [ih (n/2) (by omega), size_half_step hnm, hhalf]

private lemma missing_support (n : ℕ) :
    Finset.equivBitIndices (missingBits n) = Finset.range n.size \ Finset.equivBitIndices n := by
  ext i
  simp [Finset.equivBitIndices_apply, missingBits, Nat.testBit_two_pow_sub_succ (Nat.lt_size_self n)]

theorem s_support_eq (n : ℕ) :
    let V := Finset.equivBitIndices n
    let W := Finset.range n.size \ V
    Finset.equivBitIndices (s n) = if hw : W.Nonempty then insert (W.max' hw) V else V := by
  let V := Finset.equivBitIndices n
  let W := Finset.range n.size \ V
  change Finset.equivBitIndices (s n) = if hw : W.Nonempty then insert (W.max' hw) V else V
  have hmiss : Finset.equivBitIndices (missingBits n) = W := missing_support n
  by_cases hw : W.Nonempty
  · rw [dif_pos hw]
    have hm : missingBits n ≠ 0 := by
      intro he
      rw [he] at hmiss
      have : W = ∅ := by simpa [Finset.equivBitIndices_apply] using hmiss.symm
      exact (Finset.nonempty_iff_ne_empty.mp hw) this
    let m := missingBits n
    let i := m.size-1
    have hmpos : 0 < m.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hm)
    have his : i+1 = m.size := by dsimp [i]; omega
    have htop : i ∈ W := by
      rw [← hmiss]
      change i ∈ m.bitIndices.toFinset
      rw [List.mem_toFinset, Nat.mem_bitIndices]
      apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      · exact Nat.lt_size.mp (by omega)
      · simpa [his] using Nat.lt_size_self m
    have hmax : W.max' hw = i := by
      apply le_antisymm _ (Finset.le_max' _ _ htop)
      have hwm : W.max' hw ∈ Finset.equivBitIndices (missingBits n) := by
        rw [hmiss]
        exact W.max'_mem hw
      change W.max' hw ∈ m.bitIndices.toFinset at hwm
      have hlt := Nat.lt_size.mpr (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hwm))
      omega
    rw [hmax]
    have hiV := (Finset.mem_sdiff.mp htop).2
    have hs : s n = n + 2^i := by
      unfold s
      rw [h_size_missing, if_pos hmpos]
    apply Finset.equivBitIndices.symm.injective
    rw [Equiv.symm_apply_apply, hs]
    change n + 2 ^ i = ∑ j ∈ insert i V, 2^j
    rw [Finset.sum_insert hiV]
    have hV : (∑ j ∈ V, 2^j) = n := Finset.equivBitIndices.symm_apply_apply n
    rw [hV, Nat.add_comm]
  · rw [dif_neg hw]
    have he : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hw
    have hzero : missingBits n = 0 := by
      apply Finset.equivBitIndices.injective
      simp [hmiss, he, Finset.equivBitIndices_apply]
    have hs : s n = n := by simp [s, h_size_missing, hzero]
    rw [hs]

lemma top_decomp {n : ℕ} (hn : n ≠ 0) :
    2 ^ ell n + f n = n ∧ f n < 2 ^ ell n := by
  have ha : 2 ^ ell n ≤ n := Nat.pow_log_le_self 2 hn
  have hb := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  change n < 2 ^ (ell n + 1) at hb
  rw [pow_succ] at hb
  unfold f
  omega

lemma wt_remove_top {n : ℕ} (hn : n ≠ 0) : wt n = wt (f n) + 1 := by
  obtain ⟨hdec,hlt⟩ := top_decomp hn
  have hs := bits_insert_top hlt
  rw [hdec] at hs
  have hp : ell n ∉ Finset.equivBitIndices (f n) :=
    fun hi => Finset.notMem_range_self (bits_below hlt hi)
  rw [wt_eq_bits_card, wt_eq_bits_card, hs, Finset.card_insert_of_notMem hp]

lemma wt_fill_le (a : ℕ) : wt (s a) ≤ wt a + 1 := by
  rw [wt_eq_bits_card, wt_eq_bits_card, s_support_eq]
  split
  · exact Finset.card_insert_le _ _
  · omega

lemma bits_width (a : ℕ) : BinCorr.width (Finset.equivBitIndices a) = a.size :=
  bits_sup_size a

theorem s_support (a : ℕ) : Finset.equivBitIndices (s a) = BinCorr.fill (Finset.equivBitIndices a) := by
  simpa only [BinCorr.fill, bits_width] using s_support_eq a

def rowMass (n : ℕ) := ∑ j ∈ Finset.Icc 1 (wt n + 2), T n j

private lemma T_col_zero (n : ℕ) : T n 0 = 0 := by simp [T, TAux]

private lemma T_col_one (n : ℕ) : T n 1 = 1 := by simp [T, TAux]

private lemma T_outside (n j : ℕ) (hj : wt n + 2 < j) : T n j = 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have hj' : ¬ j ≤ 2 := by omega
      simp [T, TAux, hj', show j ≠ 0 by omega]
    have hwt := wt_remove_top hn
    have hfill := wt_fill_le (f n)
    rw [row_entry_rec hn (by omega),
      ih (f n) (f_lt_for_row hn) (j-1) (by omega),
      ih (s (f n)) (s_f_lt_for_row hn) j (by omega)]
    simp

private lemma rowMass_pad {n m : ℕ} (hm : wt n + 2 ≤ m) :
    rowMass n = ∑ j ∈ Finset.range (m+1), T n j := by
  apply Finset.sum_subset
  · intro j hj
    have hj' := (Finset.mem_Icc.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  · intro j _ hj
    by_cases he : j = 0
    · subst j
      exact T_col_zero n
    · apply T_outside
      rw [Finset.mem_Icc] at hj
      omega

private lemma rowMass_pad_shift {n m : ℕ} (hm : wt n + 2 ≤ m) :
    rowMass n = ∑ j ∈ Finset.range m, T n (j+1) := by
  rw [rowMass_pad hm, Finset.sum_range_succ', T_col_zero, add_zero]

private lemma T_shift_row {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    T n (j+1) = (wt (f n)+2) * (g n+1) * T (f n) j + T (s (f n)) (j+1) := by
  cases j with
  | zero => simp [T_col_one, T_col_zero]
  | succ j => exact row_entry_rec hn (by omega)

lemma rowMass_zero : rowMass 0 = 2 := by decide

lemma rowMass_rec {n : ℕ} (hn : n ≠ 0) :
    rowMass n = rowMass (s (f n)) + (wt (f n)+2) * (g n+1) * rowMass (f n) := by
  have hwt := wt_remove_top hn
  have hfill := wt_fill_le (f n)
  rw [rowMass_pad_shift (n := n) (m := wt n + 2) le_rfl]
  simp_rw [T_shift_row hn, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← rowMass_pad_shift (n := s (f n)) (m := wt n+2) (by omega),
    show wt n + 2 = (wt (f n) + 2) + 1 by omega,
    ← rowMass_pad (n := f n) le_rfl, Nat.add_comm]

theorem rowMass_eq_mass (n : ℕ) : rowMass n = BinCorr.mass (Finset.equivBitIndices n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa only [rowMass_zero, Finset.equivBitIndices_apply, Nat.bitIndices_zero,
        List.toFinset_nil] using BinCorr.mass_empty.symm
    obtain ⟨hdec, hlt⟩ := top_decomp hn
    have hs := bits_insert_top hlt
    rw [hdec] at hs
    have hg := g_top hlt
    rw [hdec] at hg
    have hw : BinCorr.width (Finset.equivBitIndices (f n)) ≤ ell n := by
      rw [bits_width]
      exact Nat.size_le.mpr hlt
    calc
      rowMass n = rowMass (s (f n)) + (wt (f n) + 2) * (g n + 1) * rowMass (f n) :=
        rowMass_rec hn
      _ = BinCorr.mass (BinCorr.fill (Finset.equivBitIndices (f n))) +
          ((Finset.equivBitIndices (f n)).card + 2) *
            (ell n + 1 - BinCorr.width (Finset.equivBitIndices (f n))) *
              BinCorr.mass (Finset.equivBitIndices (f n)) := by
        rw [ih _ (s_f_lt_for_row hn), ih _ (f_lt_for_row hn), s_support,
          wt_eq_bits_card, hg, bits_width]
      _ = BinCorr.mass (insert (ell n) (Finset.equivBitIndices (f n))) :=
        (BinCorr.mass_insert hw).symm
      _ = BinCorr.mass (Finset.equivBitIndices n) := congrArg _ hs.symm

private def rowCoeff (n j : ℕ) : ℕ := j.factorial * n.choose j

private lemma rowCoeff_succ (n j : ℕ) :
    rowCoeff n (j + 1) = (n - j) * rowCoeff n j := by
  unfold rowCoeff
  rw [Nat.factorial_succ]
  calc
    _ = j.factorial * (n.choose (j + 1) * (j + 1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

private lemma partial_pascal (n k : ℕ) (w : ℕ → ℕ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), w j * rowCoeff n j * (k + 1).choose j) =
      (∑ j ∈ Finset.range (m + 1), w j * rowCoeff n j * k.choose j) +
      ∑ j ∈ Finset.range m, w (j + 1) * rowCoeff n (j + 1) * k.choose j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), ih, Finset.sum_range_succ _ (m + 1),
      Finset.sum_range_succ (fun j => w (j + 1) * rowCoeff n (j + 1) * k.choose j) m, Nat.choose_succ_succ]
    ring

private lemma weighted_pascal (n k : ℕ) (w : ℕ → ℕ) :
    (∑ j ∈ Finset.range (n + 1), w j * rowCoeff n j * (k + 1).choose j) =
    ∑ j ∈ Finset.range (n + 1),
      (w j + (n - j) * w (j + 1)) * rowCoeff n j * k.choose j := by
  rw [partial_pascal]
  have hpad : (∑ j ∈ Finset.range n, w (j + 1) * rowCoeff n (j + 1) * k.choose j) =
      ∑ j ∈ Finset.range (n + 1), w (j + 1) * rowCoeff n (j + 1) * k.choose j := by
    simp [Finset.sum_range_succ, rowCoeff]
  rw [hpad, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [rowCoeff_succ]
  ring

private lemma squared_shift (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (n - j)^2 * rowCoeff n j * n.choose j) =
    ∑ j ∈ Finset.range (n + 1), j * rowCoeff n j * n.choose j := by
  calc
    _ = ∑ j ∈ Finset.range (n + 1), (j+1) * rowCoeff n (j+1) * n.choose (j+1) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [rowCoeff_succ]
      calc
        _ = ((n - j) * rowCoeff n j) * (n.choose j * (n - j)) := by ring
        _ = _ := by rw [← Nat.choose_succ_right_eq]; ring
    _ = ∑ j ∈ Finset.range (n + 1 + 1), j * rowCoeff n j * n.choose j := by
      rw [Finset.sum_range_succ' _ (n+1)]
      simp
    _ = _ := by rw [Finset.sum_range_succ]; simp [rowCoeff]

lemma binomial_shifted_sum (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), j.factorial * n.choose j * (n + 2).choose j) =
      (n + 1) * a n := by
  have h1 := weighted_pascal n (n+1) (fun _ => 1)
  simp only [one_mul, mul_one] at h1
  have h2 := weighted_pascal n n (fun j => 1 + (n-j))
  change (∑ j ∈ Finset.range (n + 1), rowCoeff n j * (n + 2).choose j) = _
  rw [h1, h2]
  have hs : (∑ j ∈ Finset.range (n+1), (1 + (n-j) + (n-j) * (1 + (n-(j+1)))) *
        rowCoeff n j * n.choose j) +
      (∑ j ∈ Finset.range (n+1), j * rowCoeff n j * n.choose j) =
      ((n + 1) * a n) +
      ∑ j ∈ Finset.range (n+1), (n-j)^2 * rowCoeff n j * n.choose j := by
    unfold a
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by simpa using hj
    by_cases heq : j = n
    · subst j
      simp [rowCoeff, Nat.add_mul, Nat.add_comm]
    · have ht : 1 + (n-(j+1)) = n-j := by omega
      rw [ht]
      have hh : n = (n-j)+j := by omega
      unfold rowCoeff
      conv_rhs => arg 1; arg 1; rw [hh]
      ring
  rw [squared_shift] at hs
  exact Nat.add_right_cancel hs

private lemma hockey_down (b m r : ℕ) (hbr : b ≤ r) :
    (∑ i ∈ Finset.range (m + 1), (b + m - i).choose r) =
      (b + m + 1).choose (r + 1) := by
  induction m with
  | zero =>
    simp [Nat.choose_succ_succ', Nat.choose_eq_zero_of_lt (show b < r+1 by omega)]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [ih, Nat.choose_succ_succ' (b+m+1) r]
    exact Nat.add_comm _ _

lemma prefix_mass (n k : ℕ) (hk : k ≤ n) (p : ℕ → ℕ)
    (hp : ∀ s ≤ k, p s + n.choose (k+1) * (n-s).choose (n-k+1) =
      n.choose k * (n-s).choose (n-k)) :
    (k+1) * (p 0 + ∑ s ∈ Finset.range (k+1), p s) =
      2 * n.choose k * (n+2).choose k := by
  let q := n - k
  have hn : q + k = n := by dsimp [q]; omega
  let C := n.choose k
  let D := n.choose (k+1)
  let Q := n.choose (q+1)
  let R := n.choose (q+2)
  have hC : n.choose q = C := Nat.choose_symm_of_eq_add hn.symm
  have hsucc1 : (n+1).choose (q+1) = C + Q := by rw [Nat.choose_succ_succ', hC]
  have hsucc2 : (n+1).choose (q+2) = Q + R := by rw [Nat.choose_succ_succ']
  have hsucc3 : (n+2).choose k = C + 2 * Q + R := by
    rw [Nat.choose_symm_of_eq_add (show n+2 = k+(q+2) by omega),
      Nat.choose_succ_succ', hsucc1, hsucc2]
    ring
  have H1 := hockey_down q k q le_rfl
  have H2 := hockey_down q k (q+1) (Nat.le_succ _)
  rw [hn, hsucc1] at H1
  rw [hn, hsucc2] at H2
  have hsum := Finset.sum_congr (s₁ := Finset.range (k+1)) rfl
    (fun s hs => hp s (Nat.le_of_lt_succ (Finset.mem_range.mp hs)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change (∑ j ∈ Finset.range (k+1), p j) + D * (∑ j ∈ Finset.range (k+1), (n-j).choose (q+1)) =
    C * (∑ j ∈ Finset.range (k+1), (n-j).choose q) at hsum
  rw [H1, H2] at hsum
  have hz := hp 0 (Nat.zero_le _)
  simp only [Nat.sub_zero] at hz
  change p 0 + D * Q = C * n.choose q at hz
  rw [hC] at hz
  let S := p 0 + ∑ s ∈ Finset.range (k+1), p s
  have hmass : S + D * (2*Q+R) = C * (2*C+Q) := by
    unfold S
    linear_combination hz + hsum
  have hD : D*(k+1) = C*q := Nat.choose_succ_right_eq n k
  have hQ : Q*(q+1) = C*k := by
    rw [← hC, ← show n-q = k by omega]
    exact Nat.choose_succ_right_eq n q
  have hR : R*(q+2) + Q = k*Q := by
    have h := Nat.choose_succ_right_eq n (q+1)
    change R*(q+2) = Q*(n-(q+1)) at h
    by_cases hk0 : k = 0
    · have hQ0 : Q = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hk0, hQ0] at h ⊢
      exact h
    · have hk1 : k = n-(q+1)+1 := by omega
      rw [h, hk1]
      ring
  rw [hsucc3]
  change (k+1) * S = 2 * C * (C + 2*Q + R)
  apply Nat.add_right_cancel (m := (k+1) * D * (2*Q+R))
  calc
    _ = (k+1) * (S + D*(2*Q+R)) := by ring
    _ = (k+1) * (C*(2*C+Q)) := by rw [hmass]
    _ = 2*C*(C+2*Q+R) + (D*(k+1))*(2*Q+R) := by
      rw [hD]
      linear_combination 2 * C * hQ.symm + C * hR.symm
    _ = _ := by ring

lemma close_mass_sums (hrow : ∀ x : ℕ,
    (∑ j ∈ Finset.Icc 1 (wt x + 2), T x j) = BinCorr.mass (Finset.equivBitIndices x)) :
    ∀ n : ℕ, (∑ x ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.Icc 1 (wt x + 2), T x j) =
      2 * (n + 1) * a n := by
  intro n
  simp_rw [hrow]
  rw [BinCorr.total_mass]
  calc
    _ = ∑ k ∈ Finset.range (n+1), 2 * (k.factorial * n.choose k * (n+2).choose k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by simpa using hk
      have h := prefix_mass n k hk' (BinCorr.prefixCount n k)
        (fun s hs => BinCorr.prefixCount_add n k s hs hk')
      rw [Nat.factorial_succ, mul_comm (k+1), mul_assoc, h]
      ring
    _ = _ := by rw [← Finset.mul_sum, binomial_shifted_sum]; ring

end OMA.S_mo_437447

open OMA.S_mo_437447 in
theorem OMA.solution : type_of% @OMA.S_mo_437447.main := by
  exact close_mass_sums rowMass_eq_mass
