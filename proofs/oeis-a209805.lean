import OMAStatements.S_oeis_a209805
import Mathlib

/-! Proof of the diagonal T(2n-1, n) = catalan(n-1)^2 of A209805: noncrossing partitions are coded by
  their block-minimum functions, counted through a recurrence on the number of outer bk (Narayana-type
  closed form), and the rotation action on n-block noncrossing partitions of 2n-1 points is free. -/

open Finset

private abbrev FP (m : ℕ) : Type := Finpartition (univ : Finset (Fin m))

private lemma um {α : Type} [Fintype α] (x : α) : x ∈ (Finset.univ : Finset α) := Finset.mem_univ x

private lemma fune {r : ℕ → ℕ} {m t i : ℕ} (h : i ≠ m) : Function.update r m t i = r i := by
  simp [Function.update, h]


namespace A209805H

def Cn (m : ℕ) (r : ℕ → ℕ) : Prop :=
  (∀ i, m ≤ i → r i = i) ∧ ∀ i, i < m → r i ≤ i ∧ r (r i) = r i

def NCr (m : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → d < m → r a = r c → r b = r d → r a = r b

def IsOuter (m : ℕ) (r : ℕ → ℕ) (t : ℕ) : Prop :=
  r t = t ∧ ∀ a b c, a < b → b < c → c < m → r b = t → r a = r c → r a = t

open Classical in
noncomputable def ot (m : ℕ) (r : ℕ → ℕ) : Finset ℕ := (range m).filter (IsOuter m r)

open Classical in
noncomputable def bk (m : ℕ) (r : ℕ → ℕ) : ℕ := ((range m).filter (fun i => r i = i)).card

open Classical in
noncomputable def ext (m : ℕ) (r : ℕ → ℕ) : Finset (ℕ → ℕ) :=
  insert r ((ot m r).image (fun t => Function.update r m t))

open Classical in
noncomputable def A : ℕ → Finset (ℕ → ℕ)
  | 0 => {id}
  | m + 1 => (A m).biUnion (ext m)

lemma mos {m : ℕ} {r : ℕ → ℕ} {t : ℕ} : t ∈ ot m r ↔ t < m ∧ IsOuter m r t := by
  classical
  simp [ot]

lemma update_self_of_canon {m : ℕ} {r : ℕ → ℕ} (h : Cn m r) : Function.update r m m = r := by
  have : r m = m := h.1 m le_rfl
  rw [← this]; simp [this]

lemma canon_succ_of_canon {m : ℕ} {r : ℕ → ℕ} (h : Cn m r) : Cn (m + 1) r := by
  refine ⟨fun i hi => h.1 i (by omega), fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · exact h.2 i hi
  · subst hi; rw [h.1 i le_rfl]; exact ⟨le_rfl, h.1 i le_rfl⟩

lemma ncr_succ_of_new {m : ℕ} {r : ℕ → ℕ} (h : Cn m r) (hn : NCr m r) : NCr (m + 1) r := by
  intro a b c d hab hbc hcd hd hac hbd
  rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | hd
  · exact hn a b c d hab hbc hcd hd hac hbd
  · subst hd
    have h1 := h.1 d le_rfl
    have h2 := (h.2 b (by omega)).1
    omega

lemma canon_update {m : ℕ} {r : ℕ → ℕ} {t : ℕ} (h : Cn m r) (ht : t ∈ ot m r) :
    Cn (m + 1) (Function.update r m t) := by
  rw [mos] at ht
  obtain ⟨htm, hrt, -⟩ := ht
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [fune (by omega)]; exact h.1 i (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [fune (by omega)]
      obtain ⟨h1, h2⟩ := h.2 i hi
      refine ⟨h1, ?_⟩
      rw [fune (by omega)]; exact h2
    · subst hi
      simp only [Function.update_self]
      refine ⟨by omega, ?_⟩
      rw [fune (by omega)]; exact hrt

lemma ncr_update {m : ℕ} {r : ℕ → ℕ} {t : ℕ} (hn : NCr m r) (ht : t ∈ ot m r) :
    NCr (m + 1) (Function.update r m t) := by
  rw [mos] at ht
  obtain ⟨htm, hrt, hout⟩ := ht
  intro a b c d hab hbc hcd hd hac hbd
  rw [fune (by omega), fune (by omega)] at hac
  rw [fune (by omega), fune (by omega)]
  rw [fune (by omega)] at hbd
  rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | hd
  · rw [fune (by omega)] at hbd
    exact hn a b c d hab hbc hcd hd hac hbd
  · subst hd
    simp only [Function.update_self] at hbd
    rw [hbd]; exact hout a b c hab hbc hcd hbd hac

theorem mem_A (m : ℕ) (r : ℕ → ℕ) : r ∈ A m ↔ Cn m r ∧ NCr m r := by
  classical
  induction m generalizing r with
  | zero =>
    simp only [A, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨fun i _ => rfl, fun i hi => absurd hi (by omega)⟩, fun a b c d _ _ _ hd => absurd hd (by omega)⟩
    · rintro ⟨h, -⟩; funext i; exact h.1 i (Nat.zero_le _)
  | succ m ih =>
    simp only [A, mem_biUnion, ext, mem_insert, mem_image]
    constructor
    · rintro ⟨r0, hr0, hr⟩
      rw [ih] at hr0
      rcases hr with rfl | ⟨t, ht, rfl⟩
      · exact ⟨canon_succ_of_canon hr0.1, ncr_succ_of_new hr0.1 hr0.2⟩
      · exact ⟨canon_update hr0.1 ht, ncr_update hr0.2 ht⟩
    · rintro ⟨hc, hn⟩
      refine ⟨Function.update r m m, ?_, ?_⟩
      · rw [ih]
        refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
        · rcases eq_or_ne i m with rfl | hne
          · simp
          · rw [fune hne]; exact hc.1 i (by omega)
        · rw [fune (by omega)]
          obtain ⟨h1, h2⟩ := hc.2 i (by omega)
          refine ⟨h1, ?_⟩
          rw [fune (by omega)]; exact h2
        · intro a b c d hab hbc hcd hd hac hbd
          simp only [fune (show a ≠ m by omega), fune (show b ≠ m by omega),
            fune (show c ≠ m by omega), fune (show d ≠ m by omega)] at hac hbd ⊢
          exact hn a b c d hab hbc hcd (by omega) hac hbd
      · have hrm := (hc.2 m (by omega))
        by_cases hm : r m = m
        · left; funext i
          rcases eq_or_ne i m with rfl | hne
          · simp [hm]
          · rw [fune hne]
        · right
          refine ⟨r m, ?_, ?_⟩
          · rw [mos]
            refine ⟨by omega, ?_, ?_⟩
            · rw [fune (by omega)]; exact hrm.2
            · intro a b c hab hbc hcm hb hac
              simp only [fune (show a ≠ m by omega), fune (show b ≠ m by omega),
                fune (show c ≠ m by omega)] at hb hac ⊢
              rw [← hb]; exact hn a b c m hab hbc hcm (by omega) hac hb
          · funext i
            rcases eq_or_ne i m with rfl | hne
            · simp
            · rw [fune hne, fune hne]

lemma blocks_new {m : ℕ} {r : ℕ → ℕ} (h : Cn m r) : bk (m + 1) r = bk m r + 1 := by
  classical
  unfold bk
  rw [range_add_one, filter_insert, if_pos (h.1 m le_rfl), card_insert_of_notMem (by simp)]

lemma blocks_upd {m : ℕ} {r : ℕ → ℕ} {t : ℕ} (ht : t < m) :
    bk (m + 1) (Function.update r m t) = bk m r := by
  classical
  unfold bk
  rw [range_add_one, filter_insert, if_neg (by simp; omega)]
  congr 1
  apply filter_congr
  intro i hi
  rw [mem_range] at hi
  rw [fune (by omega)]

lemma outer_new {m : ℕ} {r : ℕ → ℕ} (h : Cn m r) : ot (m + 1) r = insert m (ot m r) := by
  ext u
  simp only [mos, mem_insert]
  constructor
  · rintro ⟨hu, hr, ho⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
    · right; exact ⟨hu, hr, fun a b c hab hbc hc => ho a b c hab hbc (by omega)⟩
    · left; exact hu
  · rintro (rfl | ⟨hu, hr, ho⟩)
    · refine ⟨by omega, h.1 _ le_rfl, fun a b c hab hbc hc hb _ => ?_⟩
      have := (h.2 b (by omega)).1; omega
    · refine ⟨by omega, hr, fun a b c hab hbc hc hb hac => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
      · exact ho a b c hab hbc hc hb hac
      · subst hc
        have h1 := h.1 c le_rfl
        have h2 := (h.2 a (by omega)).1
        omega

lemma outer_upd {m : ℕ} {r : ℕ → ℕ} {t : ℕ} (h : Cn m r) (ht : t ∈ ot m r) :
    ot (m + 1) (Function.update r m t) = (ot m r).filter (· ≤ t) := by
  have ht' := ht
  rw [mos] at ht
  obtain ⟨htm, hrt, hto⟩ := ht
  ext u
  simp only [mem_filter, mos]
  constructor
  · rintro ⟨hu, hr, ho⟩
    have hum : u ≠ m := by
      rintro rfl; simp at hr; omega
    rw [fune hum] at hr
    have hu' : u < m := by omega
    have ho' : ∀ a b c, a < b → b < c → c < m → r b = u → r a = r c → r a = u := by
      intro a b c hab hbc hc hb hac
      have := ho a b c hab hbc (by omega)
      simp only [fune (show a ≠ m by omega), fune (show b ≠ m by omega),
        fune (show c ≠ m by omega)] at this
      exact this hb hac
    refine ⟨⟨hu', hr, ho'⟩, ?_⟩
    by_contra hlt
    push Not at hlt
    have key := ho t u m (by omega) (by omega) (by omega)
    simp only [fune (show t ≠ m by omega), fune (show u ≠ m by omega),
      Function.update_self] at key
    have := key hr (by rw [hrt])
    omega
  · rintro ⟨⟨hu, hr, ho⟩, hut⟩
    refine ⟨by omega, by rw [fune (by omega)]; exact hr, fun a b c hab hbc hc hb hac => ?_⟩
    rw [fune (show b ≠ m by omega)] at hb
    rw [fune (show a ≠ m by omega)] at hac ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
    · rw [fune (show c ≠ m by omega)] at hac
      exact ho a b c hab hbc hc hb hac
    · subst hc
      simp only [Function.update_self] at hac
      rcases eq_or_lt_of_le hut with hut | hut
      · rw [hac, hut]
      · exfalso
        have hta := (h.2 a (by omega)).1
        have k := hto u a b (by omega) hab hbc hac (by rw [hr, hb])
        omega

lemma ext_back {m : ℕ} {r r' : ℕ → ℕ} (h : Cn m r) (hr : r' ∈ ext m r) :
    Function.update r' m m = r := by
  classical
  simp only [ext, mem_insert, mem_image] at hr
  rcases hr with rfl | ⟨t, -, rfl⟩
  · exact update_self_of_canon h
  · rw [Function.update_idem]; exact update_self_of_canon h

lemma card_filter_A_succ (m : ℕ) (p : (ℕ → ℕ) → Prop) [DecidablePred p] :
    ((A (m + 1)).filter p).card = ∑ r ∈ A m, ((ext m r).filter p).card := by
  classical
  rw [A, filter_biUnion, card_biUnion]
  intro r1 h1 r2 h2 hne
  rw [Function.onFun]
  apply Disjoint.mono (filter_subset _ _) (filter_subset _ _)
  rw [disjoint_left]
  intro x hx1 hx2
  apply hne
  rw [← ext_back ((mem_A m r1).1 h1).1 hx1, ← ext_back ((mem_A m r2).1 h2).1 hx2]

lemma card_filter_ext {m : ℕ} {r : ℕ → ℕ} (h : Cn m r) (p : (ℕ → ℕ) → Prop) [DecidablePred p] :
    ((ext m r).filter p).card =
      (if p r then 1 else 0) + ((ot m r).filter (fun t => p (Function.update r m t))).card := by
  classical
  unfold ext
  have hnot : r ∉ (ot m r).image (fun t => Function.update r m t) := by
    simp only [mem_image, not_exists, not_and]
    intro t ht he
    have := congrFun he m
    simp only [Function.update_self] at this
    rw [mos] at ht
    have := h.1 m le_rfl
    omega
  rw [filter_insert]
  have himg : ((ot m r).image (fun t => Function.update r m t)).filter p =
      ((ot m r).filter (fun t => p (Function.update r m t))).image (fun t => Function.update r m t) := by
    rw [filter_image]
  have hinj : Set.InjOn (fun t => Function.update r m t) ↑((ot m r).filter (fun t => p (Function.update r m t))) := by
    intro a _ b _ hab
    have := congrFun hab m
    simpa using this
  split_ifs with hp
  · rw [card_insert_of_notMem, himg, card_image_of_injOn hinj]
    · ring
    · intro hm; exact hnot (mem_of_mem_filter _ hm)
  · rw [himg, card_image_of_injOn hinj]; ring

lemma rank_count (O : Finset ℕ) (c : ℕ) :
    (O.filter (fun t => (O.filter (· ≤ t)).card = c)).card = if 1 ≤ c ∧ c ≤ O.card then 1 else 0 := by
  classical
  induction O using Finset.induction_on_max with
  | empty => simp; omega
  | insert a s hs ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (hs a h)
    have h1 : (insert a s).filter (· ≤ a) = insert a s := by
      apply filter_true_of_mem
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact (hs x hx).le
    have h2 : (s.filter fun t => ((insert a s).filter (· ≤ t)).card = c) =
        s.filter fun t => (s.filter (· ≤ t)).card = c := by
      apply filter_congr
      intro t ht
      rw [filter_insert, if_neg (by have := hs t ht; omega)]
    rw [filter_insert, h1, h2, card_insert_of_notMem has]
    by_cases hc : s.card + 1 = c
    · rw [if_pos hc, card_insert_of_notMem (fun h => has (mem_of_mem_filter _ h)), ih, if_neg (by omega),
        if_pos (by omega)]
    · rw [if_neg hc, ih]
      by_cases hc' : 1 ≤ c ∧ c ≤ s.card
      · rw [if_pos hc', if_pos (by omega)]
      · rw [if_neg hc', if_neg (by omega)]

open Classical in
noncomputable def F (m k c : ℕ) : ℕ :=
  ((A m).filter (fun r => bk m r = k ∧ (ot m r).card = c)).card

lemma F_succ (m k c : ℕ) : F (m + 1) k c =
    ((A m).filter (fun r => bk m r + 1 = k ∧ (ot m r).card + 1 = c)).card +
    ((A m).filter (fun r => bk m r = k ∧ 1 ≤ c ∧ c ≤ (ot m r).card)).card := by
  classical
  unfold F
  rw [card_filter_A_succ, card_filter, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hc := ((mem_A m r).1 hr).1
  rw [card_filter_ext hc]
  have hm : m ∉ ot m r := by rw [mos]; omega
  congr 1
  · rw [blocks_new hc, outer_new hc, card_insert_of_notMem hm]
  · have : (ot m r).filter (fun t => bk (m + 1) (Function.update r m t) = k ∧
        (ot (m + 1) (Function.update r m t)).card = c) =
        (ot m r).filter (fun t => bk m r = k ∧ ((ot m r).filter (· ≤ t)).card = c) := by
      apply filter_congr
      intro t ht
      rw [outer_upd hc ht, blocks_upd (mos.1 ht).1]
    rw [this]
    by_cases hb : bk m r = k
    · simp only [hb, true_and]
      rw [rank_count]
    · simp [hb]

end A209805H

open Finset

namespace A209805N

noncomputable def fq (m k c : ℕ) : ℚ :=
  if 1 ≤ c ∧ c ≤ k then (c * (m.choose k) * ((m - 1 - c).choose (k - c)) : ℚ) / m else 0

noncomputable def hq (m k c : ℕ) : ℚ :=
  if 1 ≤ c ∧ c ≤ k then
    (m.choose k : ℚ) * ((m - c).choose (k - c)) * (c + ((k - c : ℕ) : ℚ) / (((m - k : ℕ) : ℚ) + 1)) / m
  else 0

lemma ch1 (a b : ℕ) (h : b ≤ a) : ((a + 1).choose b : ℚ) * ((a - b : ℕ) + 1) = (a.choose b) * (a + 1) := by
  have := Nat.choose_mul_succ_eq a b
  have e : a + 1 - b = (a - b) + 1 := by omega
  rw [e] at this
  exact_mod_cast this.symm

lemma ch2 (a b : ℕ) : (a.choose (b + 1) : ℚ) * (b + 1) = (a.choose b) * ((a - b : ℕ) : ℚ) := by
  exact_mod_cast Nat.choose_succ_right_eq a b

lemma hq_zero_of_lt {m k c : ℕ} (h : m < c) : hq m k c = 0 := by
  unfold hq
  split_ifs with h1
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k)]; simp
  · rfl

lemma fq_val {m k c y z : ℕ} (hc : 1 ≤ c) (hk : k = c + y) (hm : m = c + y + z) :
    fq m k c = c * (m.choose k : ℚ) * ((y + z - 1).choose y) / m := by
  unfold fq
  rw [if_pos ⟨hc, by omega⟩, show m - 1 - c = y + z - 1 by omega, show k - c = y by omega]

lemma hq_val {m k c y z : ℕ} (hc : 1 ≤ c) (hk : k = c + y) (hm : m = c + y + z) :
    hq m k c = (m.choose k : ℚ) * ((y + z).choose y) * (c + (y : ℚ) / ((z : ℚ) + 1)) / m := by
  unfold hq
  rw [if_pos ⟨hc, by omega⟩, show m - c = y + z by omega, show k - c = y by omega, show m - k = z by omega]

lemma fq_out {m k c : ℕ} (h : ¬ (1 ≤ c ∧ c ≤ k)) : fq m k c = 0 := by unfold fq; rw [if_neg h]
lemma hq_out {m k c : ℕ} (h : ¬ (1 ≤ c ∧ c ≤ k)) : hq m k c = 0 := by unfold hq; rw [if_neg h]

lemma fq_big {m k c : ℕ} (h : m < k) : fq m k c = 0 := by
  unfold fq; split_ifs
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  · rfl

lemma hq_big {m k c : ℕ} (h : m < k) : hq m k c = 0 := by
  unfold hq; split_ifs
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  · rfl

lemma I1 (m k c : ℕ) (hc : 1 ≤ c) : hq m k c = fq m k c + hq m k (c + 1) := by
  by_cases hck : c ≤ k
  swap
  · rw [fq_out (by omega), hq_out (by omega), hq_out (by omega)]; ring
  by_cases hkm : k ≤ m
  swap
  · rw [fq_big (by omega), hq_big (by omega), hq_big (by omega)]; ring
  obtain ⟨y, hy⟩ : ∃ y, k = c + y := ⟨k - c, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, m = c + y + z := ⟨m - (c + y), by omega⟩
  have hm0 : (m : ℚ) ≠ 0 := by rw [hz]; push_cast; positivity
  rw [hq_val hc hy hz, fq_val hc hy hz]
  rcases y with _ | y
  · rw [hq_out (by omega)]
    simp only [Nat.choose_zero_right]
    push_cast; field_simp; ring
  · rw [hq_val (y := y) (z := z) (by omega) (by omega) (by omega)]
    have p1 : ((y + 1 + z).choose (y + 1) : ℚ) = (y + z).choose y + (y + z).choose (y + 1) := by
      rw [show y + 1 + z = (y + z) + 1 by omega, Nat.choose_succ_succ']; push_cast; ring
    have hB := ch2 (y + z) y
    rw [show y + z - y = z by omega] at hB
    rw [p1, show y + 1 + z - 1 = y + z by omega]
    have hz1 : ((z : ℚ) + 1) ≠ 0 := by positivity
    have hy1 : ((y : ℚ) + 1) ≠ 0 := by positivity
    have : ((y + z).choose (y + 1) : ℚ) = (y + z).choose y * z / (y + 1) := by
      rw [eq_div_iff hy1]; exact hB
    rw [this]
    push_cast; field_simp; ring

lemma I3 (m k c : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c) : fq (m + 1) k c = fq m (k - 1) (c - 1) + hq m k c := by
  by_cases hck : c ≤ k
  swap
  · rw [fq_out (by omega), fq_out (by omega), hq_out (by omega)]; ring
  by_cases hkm : k ≤ m
  swap
  · rw [hq_big (by omega)]
    rcases Nat.lt_or_ge (m + 1) k with h2 | h2
    · rw [fq_big h2, fq_big (by omega)]; ring
    · obtain rfl : k = m + 1 := by omega
      rcases Nat.lt_or_ge c (m + 1) with h3 | h3
      · rw [fq_val (y := m + 1 - c) (z := 0) hc (by omega) (by omega)]
        rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 - c + 0 - 1 < m + 1 - c)]
        by_cases hc1 : c = 1
        · rw [fq_out (by omega)]; simp
        · rw [fq_val (y := m + 1 - c) (z := 0) (by omega) (by omega) (by omega),
            Nat.choose_eq_zero_of_lt (by omega : m + 1 - c + 0 - 1 < m + 1 - c)]; simp
      · obtain rfl : c = m + 1 := by omega
        rw [fq_val (y := 0) (z := 0) hc (by omega) (by omega),
          fq_val (y := 0) (z := 0) (by omega) (by omega) (by omega)]
        simp only [Nat.choose_self, Nat.add_sub_cancel]
        have : (m : ℚ) ≠ 0 := by positivity
        push_cast; field_simp; simp
  obtain ⟨y, hy⟩ : ∃ y, k = c + y := ⟨k - c, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, m = c + y + z := ⟨m - (c + y), by omega⟩
  have hm0 : (m : ℚ) = c + y + z := by rw [hz]; push_cast; ring
  have hk0 : (k : ℚ) = c + y := by rw [hy]; push_cast; ring
  have hz1 : ((z : ℚ) + 1) ≠ 0 := by positivity
  have hmpos : (m : ℚ) ≠ 0 := by rw [hm0]; positivity
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [fq_val (y := y) (z := z + 1) hc hy (by omega), hq_val hc hy hz, show y + (z + 1) - 1 = y + z by omega]
  have hQ1 := ch1 m k hkm
  rw [show m - k = z by omega] at hQ1
  have hQ1' : ((m + 1).choose k : ℚ) = (m.choose k) * (m + 1) / (z + 1) := by
    rw [eq_div_iff hz1]; exact hQ1
  push_cast
  rw [hQ1']
  by_cases hc1 : c = 1
  · subst hc1
    rw [fq_out (by omega)]
    rw [hm0, hk0] at *
    field_simp; ring
  · rw [fq_val (y := y) (z := z + 1) (by omega) (by omega) (by omega), show y + (z + 1) - 1 = y + z by omega]
    have hQ2 := ch2 m (k - 1)
    rw [show k - 1 + 1 = k by omega, show m - (k - 1) = z + 1 by omega] at hQ2
    have hQ2' : (m.choose (k - 1) : ℚ) = (m.choose k) * k / (z + 1) := by
      have e : ((k - 1 : ℕ) : ℚ) + 1 = k := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e] at hQ2
      push_cast at hQ2
      rw [eq_div_iff hz1]; linarith
    rw [hQ2']
    have hc' : ((c - 1 : ℕ) : ℚ) = c - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ c)]; ring
    rw [hc', hm0, hk0]
    field_simp; ring

lemma sum_range_fq (m k c : ℕ) (hc : 1 ≤ c) (n : ℕ) :
    ∑ i ∈ range n, fq m k (c + i) = hq m k c - hq m k (c + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, I1 m k (c + n) (by omega), show c + (n + 1) = c + n + 1 by ring]; ring

lemma sum_fq (m k c : ℕ) (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    ∑ i ∈ Ico c (m + 1), fq m k i = hq m k c := by
  rw [sum_Ico_eq_sum_range, sum_range_fq m k c hc, show c + (m + 1 - c) = m + 1 by omega,
    hq_zero_of_lt (show m < m + 1 by omega)]; ring

lemma hq_diag (q : ℕ) : hq (2 * q + 1) (q + 1) 1 = (2 * q + 1) * (catalan q : ℚ) ^ 2 := by
  rw [hq_val (y := q) (z := q) le_rfl (by ring) (by ring)]
  have h1 : ((q + 1 : ℕ) : ℚ) * catalan q = (2 * q).choose q := by
    have := succ_mul_catalan_eq_centralBinom q
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have h2 : ((2 * q + 1).choose (q + 1) : ℚ) * (q + 1) = (2 * q + 1) * (2 * q).choose q := by
    have := Nat.add_one_mul_choose_eq (2 * q) q
    have h3 : (((2 * q + 1) * (2 * q).choose q : ℕ) : ℚ) = (((2 * q + 1).choose (q + 1) * (q + 1) : ℕ) : ℚ) := by
      rw [this]
    push_cast at h3; linarith
  rw [show q + q = 2 * q by ring]
  have hq1 : ((q : ℚ) + 1) ≠ 0 := by positivity
  have e1 : ((2 * q).choose q : ℚ) = (q + 1) * catalan q := by rw [← h1]; push_cast; ring
  have e2 : ((2 * q + 1).choose (q + 1) : ℚ) = (2 * q + 1) * catalan q := by
    have := h2; rw [e1] at this
    have h' : ((2 * q + 1).choose (q + 1) : ℚ) * (q + 1) = ((2 * q + 1) * catalan q) * (q + 1) := by
      rw [this]; ring
    exact mul_right_cancel₀ hq1 h'
  rw [e1, e2]
  push_cast; field_simp; ring

end A209805N

namespace A209805H
open A209805N

lemma F_base (k c : ℕ) : F 1 k c = if k = 1 ∧ c = 1 then 1 else 0 := by
  classical
  rw [F_succ]
  have hb : ∀ r, bk 0 r = 0 := fun r => by simp [bk]
  have ho : ∀ r, ot 0 r = ∅ := fun r => by simp [ot]
  simp only [A, hb, ho, card_empty, zero_add]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [filter_false_of_mem (fun x _ => by omega)]
    simp only [card_empty, zero_add]
    rw [filter_false_of_mem (fun x _ => by omega)]
    rfl

lemma outer_le {m : ℕ} (r : ℕ → ℕ) : (ot m r).card ≤ m := by
  classical
  calc (ot m r).card ≤ (range m).card := card_le_card (filter_subset _ _)
    _ = m := card_range m

lemma second_term (m k c : ℕ) (hc : 1 ≤ c) :
    ((A m).filter (fun r => bk m r = k ∧ 1 ≤ c ∧ c ≤ (ot m r).card)).card =
      ∑ c' ∈ Ico c (m + 1), F m k c' := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun r => (ot m r).card) (t := Ico c (m + 1))]
  · apply sum_congr rfl
    intro c' hc'
    rw [mem_Ico] at hc'
    unfold F
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro r _
    constructor
    · rintro ⟨⟨h1, -, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hc, by omega⟩, h2⟩
  · intro r hr
    simp only [mem_coe, mem_filter] at hr
    simp only [mem_coe, mem_Ico]
    exact ⟨hr.2.2.2, Nat.lt_succ_of_le (outer_le r)⟩

lemma first_term (m k c : ℕ) (hk : 1 ≤ k) (hc : 1 ≤ c) :
    ((A m).filter (fun r => bk m r + 1 = k ∧ (ot m r).card + 1 = c)).card = F m (k - 1) (c - 1) := by
  classical
  unfold F
  congr 1
  apply filter_congr
  intro r _
  omega

lemma F_zero_c (m k : ℕ) : F (m + 1) k 0 = 0 := by
  classical
  rw [F_succ]
  rw [filter_false_of_mem (fun x _ => by omega), filter_false_of_mem (fun x _ => by omega)]
  rfl

theorem F_eq (m : ℕ) (hm : 1 ≤ m) : ∀ k c, (F m k c : ℚ) = fq m k c := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro k c
    rw [F_base]
    unfold fq
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h1; simp
    · omega
    · push_cast
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k)]; simp
    · simp
  | succ m hm ih =>
    intro k c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [F_zero_c, fq_out (by omega)]; simp
    rw [F_succ, second_term m k c hc, I3 m k c hm hc]
    push_cast
    have hs : (∑ c' ∈ Ico c (m + 1), (F m k c' : ℚ)) = hq m k c := by
      rw [sum_congr rfl (fun c' _ => ih k c')]
      by_cases hcm : c ≤ m + 1
      · exact sum_fq m k c hc hcm
      · rw [Ico_eq_empty (by omega), hq_zero_of_lt (by omega)]; simp
    rw [hs]
    congr 1
    by_cases hk : 1 ≤ k
    · rw [first_term m k c hk hc, ih]
    · classical
      rw [filter_false_of_mem (fun x _ => by omega), fq_out (by omega)]
      simp

lemma outer_pos {m : ℕ} {r : ℕ → ℕ} (hr : r ∈ A (m + 1)) : 1 ≤ (ot (m + 1) r).card := by
  classical
  by_contra h
  have h0 := F_zero_c m (bk (m + 1) r)
  unfold F at h0
  rw [card_eq_zero, filter_eq_empty_iff] at h0
  exact h0 hr ⟨rfl, by omega⟩

theorem count_eq (m k : ℕ) (hm : 1 ≤ m) :
    (((A m).filter (fun r => bk m r = k)).card : ℚ) = hq m k 1 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have : (A (m + 1)).filter (fun r => bk (m + 1) r = k) =
      (A (m + 1)).filter (fun r => bk (m + 1) r = k ∧ 1 ≤ 1 ∧ 1 ≤ (ot (m + 1) r).card) := by
    apply filter_congr
    intro r hr
    exact ⟨fun h => ⟨h, le_rfl, outer_pos hr⟩, fun h => h.1⟩
  rw [this, second_term _ _ _ le_rfl]
  push_cast
  rw [sum_congr rfl (fun c' _ => F_eq (m + 1) (by omega) k c')]
  exact sum_fq _ _ _ le_rfl (by omega)

theorem count_diag (q : ℕ) :
    ((A (2 * q + 1)).filter (fun r => bk (2 * q + 1) r = q + 1)).card = (2 * q + 1) * (catalan q) ^ 2 := by
  have := count_eq (2 * q + 1) (q + 1) (by omega)
  rw [hq_diag] at this
  exact_mod_cast this

open OMA.S_oeis_a209805

variable {m : ℕ}

noncomputable def rOf (P : FP m) : ℕ → ℕ := fun i =>
  if h : i < m then ((P.part (⟨i, h⟩ : Fin m)).min' (P.part_nonempty.2 (um _))).val else i

lemma rOf_lt (P : FP m) (x : Fin m) :
    rOf P x.val = ((P.part x).min' (P.part_nonempty.2 (um _))).val := by
  unfold rOf; rw [dif_pos x.isLt]

lemma rOf_eq_iff (P : FP m) (x y : Fin m) :
    rOf P x.val = rOf P y.val ↔ P.part x = P.part y := by
  rw [rOf_lt, rOf_lt, Fin.val_inj]
  constructor
  · intro h
    have hx := min'_mem (P.part x) (P.part_nonempty.2 (um _))
    have hy := min'_mem (P.part y) (P.part_nonempty.2 (um _))
    rw [h] at hx
    exact P.eq_of_mem_parts (P.part_mem.2 (um _)) (P.part_mem.2 (um _)) hx hy
  · intro h; simp only [h]

lemma part_min_part (P : FP m) (x : Fin m) :
    P.part ((P.part x).min' (P.part_nonempty.2 (um _))) = P.part x :=
  P.part_eq_of_mem (P.part_mem.2 (um _)) (min'_mem _ _)

lemma canon_rOf (P : FP m) : Cn m (rOf P) := by
  refine ⟨fun i hi => by unfold rOf; rw [dif_neg (by omega)], fun i hi => ?_⟩
  have e := rOf_lt P ⟨i, hi⟩
  simp only at e
  refine ⟨?_, ?_⟩
  · rw [e]
    have := min'_le (P.part (⟨i, hi⟩ : Fin m)) ⟨i, hi⟩ (P.mem_part (um _))
    exact this
  · rw [e, rOf_lt]; simp only [part_min_part]

lemma ncr_rOf (P : FP m) (h : Noncrossing P) : NCr m (rOf P) := by
  intro a b c d hab hbc hcd hd hac hbd
  have ha : a < m := by omega
  have hb : b < m := by omega
  have hc : c < m := by omega
  have e1 := (rOf_eq_iff P ⟨a, ha⟩ ⟨c, hc⟩).1 hac
  have e2 := (rOf_eq_iff P ⟨b, hb⟩ ⟨d, hd⟩).1 hbd
  rw [show a = (⟨a, ha⟩ : Fin m).val from rfl, show b = (⟨b, hb⟩ : Fin m).val from rfl, rOf_eq_iff]
  by_contra hne
  apply h (P.part ⟨a, ha⟩) (P.part_mem.2 (um _)) (P.part ⟨b, hb⟩) (P.part_mem.2 (um _)) hne
    ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ (Fin.mk_lt_mk.2 hab) (Fin.mk_lt_mk.2 hbc) (Fin.mk_lt_mk.2 hcd)
    (P.mem_part (um _))
  · rw [e1]; exact P.mem_part (um _)
  · exact P.mem_part (um _)
  · rw [e2]; exact P.mem_part (um _)

lemma blocks_rOf (P : FP m) : bk m (rOf P) = P.parts.card := by
  classical
  unfold bk
  symm
  apply card_bij (fun B hB => (B.min' (P.nonempty_of_mem_parts hB)).val)
  · intro B hB
    rw [mem_filter, mem_range]
    refine ⟨Fin.isLt _, ?_⟩
    have := P.part_eq_of_mem hB (min'_mem _ (P.nonempty_of_mem_parts hB))
    rw [rOf_lt]; simp only [this]
  · intro B1 h1 B2 h2 he
    rw [Fin.val_inj] at he
    have m1 := min'_mem B1 (P.nonempty_of_mem_parts h1)
    have m2 := min'_mem B2 (P.nonempty_of_mem_parts h2)
    rw [he] at m1
    exact P.eq_of_mem_parts h1 h2 m1 m2
  · intro i hi
    rw [mem_filter, mem_range] at hi
    obtain ⟨hi1, hi2⟩ := hi
    refine ⟨P.part ⟨i, hi1⟩, P.part_mem.2 (um _), ?_⟩
    have := rOf_lt P ⟨i, hi1⟩
    simp only at this
    rw [← this, hi2]

lemma rOf_inj (P Q : FP m) (h : rOf P = rOf Q) : P = Q := by
  have hp : ∀ x : Fin m, P.part x = Q.part x := by
    intro x
    ext y
    constructor
    · intro hy
      have e1 := P.part_eq_of_mem (P.part_mem.2 (um _)) hy
      have := (rOf_eq_iff P y x).2 e1
      rw [h, rOf_eq_iff] at this
      rw [← this]; exact Q.mem_part (um _)
    · intro hy
      have e1 := Q.part_eq_of_mem (Q.part_mem.2 (um _)) hy
      have := (rOf_eq_iff Q y x).2 e1
      rw [← h, rOf_eq_iff] at this
      rw [← this]; exact P.mem_part (um _)
  apply Finpartition.ext
  ext B
  constructor
  · intro hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB hx, hp]; exact Q.part_mem.2 (um _)
  · intro hB
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
    rw [← Q.part_eq_of_mem hB hx, ← hp]; exact P.part_mem.2 (um _)

lemma nc_of_ncr (P : FP m) (h : NCr m (rOf P)) : Noncrossing P := by
  intro B hB C hC hne a b c d hab hbc hcd ha hc hb hd
  apply hne
  have e1 : rOf P a.val = rOf P c.val := by
    rw [rOf_eq_iff, P.part_eq_of_mem hB ha, P.part_eq_of_mem hB hc]
  have e2 : rOf P b.val = rOf P d.val := by
    rw [rOf_eq_iff, P.part_eq_of_mem hC hb, P.part_eq_of_mem hC hd]
  have := h a b c d hab hbc hcd d.isLt e1 e2
  rw [rOf_eq_iff, P.part_eq_of_mem hB ha, P.part_eq_of_mem hC hb] at this
  exact this

def rSetoid (r : ℕ → ℕ) : Setoid (Fin m) where
  r x y := r x.val = r y.val
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

lemma exists_of_r {r : ℕ → ℕ} (hr : Cn m r) :
    ∃ P : FP m, rOf P = r := by
  classical
  refine ⟨Finpartition.ofSetoid (rSetoid r), ?_⟩
  funext i
  by_cases hi : i < m
  · rw [show i = (⟨i, hi⟩ : Fin m).val from rfl, rOf_lt]
    have hmem : ∀ y : Fin m, y ∈ (Finpartition.ofSetoid (rSetoid r)).part ⟨i, hi⟩ ↔ r i = r y.val := by
      intro y
      rw [Finpartition.mem_part_ofSetoid_iff_rel]; rfl
    have hri : r i < m := lt_of_le_of_lt (hr.2 i hi).1 hi
    apply le_antisymm
    · have := min'_le ((Finpartition.ofSetoid (rSetoid r)).part ⟨i, hi⟩) ⟨r i, hri⟩
        ((hmem _).2 (hr.2 i hi).2.symm)
      exact this
    · have hm := min'_mem ((Finpartition.ofSetoid (rSetoid r)).part ⟨i, hi⟩)
        ((Finpartition.ofSetoid (rSetoid r)).part_nonempty.2 (um _))
      have h1 := (hmem _).1 hm
      set y := ((Finpartition.ofSetoid (rSetoid r)).part ⟨i, hi⟩).min'
        ((Finpartition.ofSetoid (rSetoid r)).part_nonempty.2 (um _))
      have h2 := (hr.2 y.val y.isLt).1
      show r i ≤ y.val
      omega
  · unfold rOf; rw [dif_neg hi, hr.1 i (by omega)]

lemma nat_card_NCP (k : ℕ) : Nat.card (NCP m k) = ((A m).filter (fun r => bk m r = k)).card := by
  classical
  unfold NCP
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply card_bij (fun P _ => rOf P)
  · intro P hP
    rw [mem_filter] at hP ⊢
    exact ⟨(mem_A m _).2 ⟨canon_rOf P, ncr_rOf P hP.2.1⟩, by rw [blocks_rOf]; exact hP.2.2⟩
  · intro P1 _ P2 _ h; exact rOf_inj P1 P2 h
  · intro r hr
    rw [mem_filter, mem_A] at hr
    obtain ⟨P, hP⟩ := exists_of_r hr.1.1
    refine ⟨P, ?_, hP⟩
    rw [mem_filter]
    refine ⟨um _, nc_of_ncr P (hP ▸ hr.1.2), ?_⟩
    rw [← blocks_rOf, hP]; exact hr.2

open OMA.S_oeis_a209805

lemma rot_val {m r : ℕ} (i : Fin m) : (rot m r i).val = (i.val + r) % m := rfl

lemma rot_inj (m r : ℕ) : Function.Injective (rot m r) := by
  intro a b h
  have h' : (a.val + r) % m = (b.val + r) % m := congrArg Fin.val h
  have := Nat.ModEq.add_right_cancel' r h'
  ext
  rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
  exact this

lemma rot_surj (m r : ℕ) : Function.Surjective (rot m r) :=
  Finite.surjective_of_injective (rot_inj m r)

lemma rot_rot (m r s : ℕ) (i : Fin m) : rot m r (rot m s i) = rot m (s + r) i := by
  ext; simp only [rot_val]; rw [Nat.mod_add_mod, add_assoc]

lemma rot_mod (m r : ℕ) (i : Fin m) : rot m r i = rot m (r % m) i := by
  ext; simp only [rot_val]; rw [Nat.add_mod_mod]

lemma rot_zero (m : ℕ) (i : Fin m) : rot m 0 i = i := by
  ext; simp only [rot_val, add_zero]; exact Nat.mod_eq_of_lt i.isLt

lemma rot_m (m : ℕ) (i : Fin m) : rot m m i = i := by
  rw [rot_mod, Nat.mod_self, rot_zero]

noncomputable def rotP {m : ℕ} (r : ℕ) (P : FP m) :
    FP m := by
  classical
  exact
  { parts := P.parts.image (fun B => B.image (rot m r))
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro B1 hB1 B2 hB2 hne
      simp only [coe_image, Set.mem_image, mem_coe] at hB1 hB2
      obtain ⟨C1, hC1, rfl⟩ := hB1
      obtain ⟨C2, hC2, rfl⟩ := hB2
      have hC : C1 ≠ C2 := fun h => hne (by rw [h])
      simp only [Function.onFun, id]
      rw [Finset.disjoint_image (rot_inj m r)]
      exact P.disjoint hC1 hC2 hC
    sup_parts := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨y, rfl⟩ := rot_surj m r x
      rw [mem_sup]
      refine ⟨(P.part y).image (rot m r), mem_image_of_mem _ (P.part_mem.2 (um _)), ?_⟩
      exact mem_image_of_mem _ (P.mem_part (um _))
    bot_notMem := by
      simp only [mem_image, not_exists, not_and]
      intro C hC h
      have := P.nonempty_of_mem_parts hC
      rw [← Finset.image_nonempty (f := rot m r), h] at this
      exact Finset.not_nonempty_empty this }

lemma rpp {m : ℕ} (r : ℕ) (P : FP m) :
    (rotP r P).parts = P.parts.image (fun B => B.image (rot m r)) := by
  classical
  unfold rotP; rfl

open OMA.S_oeis_a209805

variable {m : ℕ}

lemma rotP_rotP (r s : ℕ) (P : FP m) :
    rotP r (rotP s P) = rotP (s + r) P := by
  classical
  apply Finpartition.ext
  rw [rpp, rpp, rpp, image_image]
  apply image_congr
  intro B _
  simp only [Function.comp, image_image]
  apply image_congr
  intro x _
  exact rot_rot m r s x

lemma rotP_mod (r : ℕ) (P : FP m) : rotP r P = rotP (r % m) P := by
  classical
  apply Finpartition.ext
  rw [rpp, rpp]
  apply image_congr
  intro B _
  apply image_congr
  intro x _
  exact rot_mod m r x

lemma rotP_zero (P : FP m) : rotP 0 P = P := by
  classical
  apply Finpartition.ext
  rw [rpp]
  have : ∀ B : Finset (Fin m), B.image (rot m 0) = B := by
    intro B
    have : rot m 0 = id := funext (rot_zero m)
    rw [this, image_id]
  simp only [this, image_id']

lemma rotP_mul (r j : ℕ) (P : FP m) (h : rotP r P = P) :
    rotP (r * j) P = P := by
  induction j with
  | zero => rw [mul_zero, rotP_zero]
  | succ j ih => rw [mul_add, mul_one, ← rotP_rotP, ih, h]

lemma rot_mem_of_fixed {s : ℕ} {B : Finset (Fin m)} (hB : B.image (rot m s) = B) {x : Fin m} (hx : x ∈ B) :
    rot m s x ∈ B := by
  classical
  rw [← hB]; exact mem_image_of_mem _ hx

lemma min_lt_of_fixed {s : ℕ} (hs0 : 0 < s) (hs : s < m) {B : Finset (Fin m)} (hne : B.Nonempty)
    (hB : B.image (rot m s) = B) : (B.min' hne).val < s := by
  classical
  by_contra hge
  push Not at hge
  have hmem := min'_mem B hne
  set a := B.min' hne with ha
  have hmem' : a ∈ B.image (rot m s) := by rw [hB]; exact hmem
  rw [mem_image] at hmem'
  obtain ⟨y, hy, hya⟩ := hmem'
  have hle := min'_le B y hy
  have hv := congrArg Fin.val hya
  rw [rot_val] at hv
  rw [Fin.le_def] at hle
  have hy' := y.isLt
  rcases Nat.lt_or_ge (y.val + s) m with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma fixed_unique {s : ℕ} (hs0 : 0 < s) (hs : 2 * s ≤ m) (P : FP m)
    (hP : Noncrossing P) {B1 B2 : Finset (Fin m)} (h1 : B1 ∈ P.parts) (h2 : B2 ∈ P.parts)
    (f1 : B1.image (rot m s) = B1) (f2 : B2.image (rot m s) = B2) : B1 = B2 := by
  classical
  by_contra hne
  have n1 := P.nonempty_of_mem_parts h1
  have n2 := P.nonempty_of_mem_parts h2
  have l1 := min_lt_of_fixed hs0 (by omega) n1 f1
  have l2 := min_lt_of_fixed hs0 (by omega) n2 f2
  have m1 := min'_mem B1 n1
  have m2 := min'_mem B2 n2
  have r1 := rot_mem_of_fixed f1 m1
  have r2 := rot_mem_of_fixed f2 m2
  have v1 : (rot m s (B1.min' n1)).val = (B1.min' n1).val + s := by
    rw [rot_val, Nat.mod_eq_of_lt (by omega)]
  have v2 : (rot m s (B2.min' n2)).val = (B2.min' n2).val + s := by
    rw [rot_val, Nat.mod_eq_of_lt (by omega)]
  have hneq : (B1.min' n1).val ≠ (B2.min' n2).val := by
    intro h
    have : B1.min' n1 = B2.min' n2 := Fin.ext h
    rw [this] at m1
    exact hne (P.eq_of_mem_parts h1 h2 m1 m2)
  rcases Nat.lt_or_gt_of_ne hneq with h | h
  · exact hP B1 h1 B2 h2 hne _ _ _ _ (Fin.lt_def.2 h) (by rw [Fin.lt_def, v1]; omega)
      (by rw [Fin.lt_def, v1, v2]; omega) m1 r1 m2 r2
  · exact hP B2 h2 B1 h1 (Ne.symm hne) _ _ _ _ (Fin.lt_def.2 h) (by rw [Fin.lt_def, v2]; omega)
      (by rw [Fin.lt_def, v1, v2]; omega) m2 r2 m1 r1

lemma image_rot_mem {s : ℕ} {P : FP m} (hfix : rotP s P = P)
    {B : Finset (Fin m)} (hB : B ∈ P.parts) : B.image (rot m s) ∈ P.parts := by
  classical
  have : B.image (rot m s) ∈ (rotP s P).parts := by
    rw [rpp]; exact mem_image_of_mem _ hB
  rwa [hfix] at this

lemma card_modEq_fixed (p : ℕ) [hp : Fact p.Prime] {s : ℕ} (hsp : s * p = m) (hs0 : 0 < s)
    (P : FP m) (hP : Noncrossing P) (hfix : rotP s P = P) :
    ∃ c, c ≤ 1 ∧ P.parts.card ≡ c [MOD p] := by
  classical
  let f : Function.End {B // B ∈ P.parts} := fun B => ⟨B.1.image (rot m s), image_rot_mem hfix B.2⟩
  have hit : ∀ j (B : {B // B ∈ P.parts}), (f^[j] B).1 = B.1.image (rot m (s * j)) := by
    intro j
    induction j with
    | zero =>
      intro B
      have : rot m (s * 0) = id := funext (fun x => by rw [mul_zero]; exact rot_zero m x)
      rw [this, image_id]; rfl
    | succ j ih =>
      intro B
      rw [Function.iterate_succ_apply']
      show ((f^[j] B).1).image (rot m s) = _
      rw [ih, image_image]
      apply image_congr
      intro x _
      simp only [Function.comp]
      rw [rot_rot, mul_add, mul_one]
  have hpow : f ^ p ^ 1 = 1 := by
    rw [pow_one]
    funext B
    show f^[p] B = B
    apply Subtype.ext
    rw [hit, hsp]
    have : rot m m = id := funext (rot_m m)
    rw [this, image_id]
  have hmod := Equiv.Perm.card_fixedPoints_modEq (α := {B // B ∈ P.parts}) (f := f) (n := 1) hpow
  refine ⟨Fintype.card (Function.fixedPoints f), ?_, ?_⟩
  · rw [Fintype.card_le_one_iff]
    intro x y
    apply Subtype.ext
    apply Subtype.ext
    have hx : x.1.1.image (rot m s) = x.1.1 := congrArg Subtype.val x.2
    have hy : y.1.1.image (rot m s) = y.1.1 := congrArg Subtype.val y.2
    have h2 : 2 * s ≤ m := by
      rw [← hsp]
      have := hp.out.two_le
      nlinarith
    exact fixed_unique hs0 h2 P hP x.1.2 y.1.2 hx hy
  · rw [Fintype.card_coe] at hmod; exact hmod

theorem free_diag (n : ℕ) (hn : 1 ≤ n) (hmn : m + 1 = 2 * n) (P : FP m)
    (hP : Noncrossing P) (hk : P.parts.card = n) (r : ℕ) (hfix : rotP r P = P) : r % m = 0 := by
  by_contra h0
  have hm0 : 0 < m := by omega
  obtain ⟨r', hr'⟩ : ∃ r', r' = r % m := ⟨_, rfl⟩
  have hr'lt : r' < m := hr' ▸ Nat.mod_lt _ hm0
  have hr'pos : 0 < r' := by rw [hr']; exact Nat.pos_of_ne_zero h0
  have hfix' : rotP r' P = P := by rw [hr', ← rotP_mod]; exact hfix
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd r' m := ⟨_, rfl⟩
  have hg_le : g ≤ r' := hgdef ▸ Nat.gcd_le_left m hr'pos
  have hg_lt : g < m := by omega
  obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_gcd (k := m) (n := r') (by rw [← hgdef]; exact hg_lt)
  rw [← hgdef] at hj
  have hg : rotP g P = P := by
    rw [← hj, ← rotP_mod]; exact rotP_mul r' j P hfix'
  have hgpos : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_left _ hr'pos
  obtain ⟨d, hd⟩ : g ∣ m := hgdef ▸ Nat.gcd_dvd_right r' m
  have hd1 : d ≠ 1 := by intro h; rw [h, mul_one] at hd; omega
  have hd0 : d ≠ 0 := by intro h; rw [h, mul_zero] at hd; omega
  have hp : d.minFac.Prime := Nat.minFac_prime hd1
  obtain ⟨t, ht⟩ : d.minFac ∣ d := Nat.minFac_dvd d
  obtain ⟨p, hpdef⟩ : ∃ p, p = d.minFac := ⟨_, rfl⟩
  rw [← hpdef] at hp ht
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at ht; omega
    · exact h
  have hsp : (g * t) * p = m := by rw [hd, ht]; ring
  have hs : rotP (g * t) P = P := rotP_mul g t P hg
  have := Fact.mk hp
  obtain ⟨c, hc1, hmod⟩ := card_modEq_fixed p hsp (Nat.mul_pos hgpos ht0) P hP hs
  rw [hk] at hmod
  have hpm : p ∣ m := ⟨g * t, by rw [← hsp]; ring⟩
  have hp1 := hp.one_lt
  rcases Nat.lt_or_ge c 1 with hc | hc
  · obtain rfl : c = 0 := by omega
    have hpn : p ∣ n := (Nat.modEq_zero_iff_dvd).1 hmod
    have h2 : p ∣ 2 * n - m := Nat.dvd_sub (dvd_mul_of_dvd_right hpn 2) hpm
    rw [show 2 * n - m = 1 by omega] at h2
    have := Nat.le_of_dvd one_pos h2
    omega
  · obtain rfl : c = 1 := by omega
    have hpn : p ∣ n - 1 := (Nat.modEq_iff_dvd' hn).1 hmod.symm
    have h2 : p ∣ m - 2 * (n - 1) := Nat.dvd_sub hpm (dvd_mul_of_dvd_right hpn 2)
    rw [show m - 2 * (n - 1) = 1 by omega] at h2
    have := Nat.le_of_dvd one_pos h2
    omega

open OMA.S_oeis_a209805

variable {m : ℕ}

lemma rot1_val (x : Fin m) : (rot m 1 x).val = if x.val + 1 < m then x.val + 1 else 0 := by
  rw [rot_val]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show x.val + 1 = m by have := x.isLt; omega, Nat.mod_self]

lemma nc_rotP1 (P : FP m) (h : Noncrossing P) : Noncrossing (rotP 1 P) := by
  classical
  intro B' hB' C' hC' hne a b c d hab hbc hcd ha hc hb hd
  rw [rpp, mem_image] at hB' hC'
  obtain ⟨B, hB, rfl⟩ := hB'
  obtain ⟨C, hC, rfl⟩ := hC'
  have hBC : B ≠ C := fun e => hne (by rw [e])
  rw [mem_image] at ha hb hc hd
  obtain ⟨a0, ha0, rfl⟩ := ha
  obtain ⟨b0, hb0, rfl⟩ := hb
  obtain ⟨c0, hc0, rfl⟩ := hc
  obtain ⟨d0, hd0, rfl⟩ := hd
  rw [Fin.lt_def, rot1_val, rot1_val] at hab hbc hcd
  have ha' := a0.isLt
  have hb' := b0.isLt
  have hc' := c0.isLt
  have hd' := d0.isLt
  split_ifs at hab hbc hcd <;>
  first
  | omega
  | exact h B hB C hC hBC a0 b0 c0 d0 (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega))
      (Fin.lt_def.2 (by omega)) ha0 hc0 hb0 hd0
  | exact h C hC B hB hBC.symm b0 c0 d0 a0 (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega))
      (Fin.lt_def.2 (by omega)) hb0 hd0 hc0 ha0

lemma nc_rotP (r : ℕ) (P : FP m) (h : Noncrossing P) :
    Noncrossing (rotP r P) := by
  induction r with
  | zero => rw [rotP_zero]; exact h
  | succ r ih => rw [← rotP_rotP]; exact nc_rotP1 _ ih

lemma card_rotP (r : ℕ) (P : FP m) :
    (rotP r P).parts.card = P.parts.card := by
  classical
  rw [rpp, card_image_of_injective _ (Finset.image_injective (rot_inj m r))]

variable {k : ℕ}

noncomputable def rotX (r : ℕ) (P : NCP m k) : NCP m k :=
  ⟨rotP r P.1, nc_rotP r P.1 P.2.1, by rw [card_rotP]; exact P.2.2⟩

lemma rri (P Q : NCP m k) : RotRel m k P Q ↔ ∃ r, Q = rotX r P := by
  unfold RotRel
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, Subtype.ext (Finpartition.ext (by rw [hr]; exact (rpp r P.1).symm))⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, rpp r P.1⟩

lemma rotX_rotX (r s : ℕ) (P : NCP m k) : rotX r (rotX s P) = rotX (s + r) P :=
  Subtype.ext (rotP_rotP r s P.1)

lemma rotX_mod (r : ℕ) (P : NCP m k) : rotX r P = rotX (r % m) P :=
  Subtype.ext (rotP_mod r P.1)

lemma rotX_zero (P : NCP m k) : rotX 0 P = P := Subtype.ext (rotP_zero P.1)

lemma rotX_mul (t : ℕ) (P : NCP m k) : rotX (m * t) P = P := by
  rw [rotX_mod, Nat.mul_mod_right, rotX_zero]

lemma inv_add (hm : 0 < m) (r : ℕ) : r + (m - 1) * r = m * r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

lemma rotRel_equiv (hm : 0 < m) : Equivalence (RotRel m k) where
  refl P := (rri P P).2 ⟨0, (rotX_zero P).symm⟩
  symm {P Q} h := by
    obtain ⟨r, rfl⟩ := (rri P Q).1 h
    exact (rri _ _).2 ⟨(m - 1) * r, by rw [rotX_rotX, inv_add hm, rotX_mul]⟩
  trans {P Q R} h1 h2 := by
    obtain ⟨r, rfl⟩ := (rri _ _).1 h1
    obtain ⟨s, rfl⟩ := (rri _ _).1 h2
    exact (rri _ _).2 ⟨r + s, by rw [rotX_rotX]⟩

theorem card_quot_mul (hm : 0 < m) (hfree : ∀ (P : NCP m k) (r : ℕ), rotX r P = P → r % m = 0) :
    Nat.card (Quot (RotRel m k)) * m = Nat.card (NCP m k) := by
  classical
  have : Fintype (NCP m k) := by unfold NCP; infer_instance
  have : Fintype (Quot (RotRel m k)) := Fintype.ofFinite _
  have heq := rotRel_equiv (k := k) hm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ (α := NCP m k)]
  rw [card_eq_sum_card_fiberwise (f := Quot.mk (RotRel m k)) (t := univ) (fun _ _ => um _)]
  rw [Finset.sum_const_nat (m := m), Finset.card_univ]
  intro q _
  obtain ⟨P, rfl⟩ := Quot.exists_rep q
  have hset : univ.filter (fun Q => Quot.mk (RotRel m k) Q = Quot.mk _ P) = (range m).image (fun r => rotX r P) := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro h
      have h' := (heq.eqvGen_iff).1 (Quot.eqvGen_exact h)
      obtain ⟨r, hr⟩ := (rri _ _).1 (heq.symm h')
      exact ⟨r % m, Nat.mod_lt _ hm, by rw [hr, ← rotX_mod]⟩
    · rintro ⟨r, _, rfl⟩
      exact Quot.sound (heq.symm ((rri _ _).2 ⟨r, rfl⟩))
  rw [hset, card_image_of_injOn, card_range]
  intro r hr s hs hrs
  simp only [coe_range, Set.mem_Iio] at hr hs
  simp only at hrs
  have h1 : rotX ((m - 1) * s) (rotX r P) = P := by
    rw [hrs, rotX_rotX, inv_add hm, rotX_mul]
  rw [rotX_rotX] at h1
  have h2 := hfree P _ h1
  have h3 : (r + (m - 1) * s) % m = (s + (m - 1) * s) % m := by
    rw [h2, inv_add hm, Nat.mul_mod_right]
  have h4 := Nat.ModEq.add_right_cancel' ((m - 1) * s) h3
  rw [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at h4
  exact h4

end A209805H

theorem OMA.solution : type_of% @OMA.S_oeis_a209805.main := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  have hm : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
  rw [hm]
  have h1 := A209805H.card_quot_mul (m := 2 * q + 1) (k := q + 1) (by omega)
    (fun P r h => A209805H.free_diag (q + 1) (by omega) (by omega) P.1 P.2.1 P.2.2 r (congrArg Subtype.val h))
  rw [A209805H.nat_card_NCP, A209805H.count_diag] at h1
  rw [Nat.add_sub_cancel]
  unfold OMA.S_oeis_a209805.T
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 * q + 1 by omega)
  rw [h1]; ring
