import OMAStatements.S_oeis_a215561
import Mathlib
open Finset Filter Topology

namespace LG

variable {r : ℕ}

/-! ### words -/

def vv (i : Fin r) : ℤ := 2 * (i : ℤ) + 1 - r
def HH (l : List (Fin r)) : ℤ := (l.map vv).sum
def Good (l : List (Fin r)) : Prop := ∀ j, HH (l.take j) ≤ 0
def ct (l : List (Fin r)) : Fin r → ℕ := fun i => l.count i

lemma HH_append (a b : List (Fin r)) : HH (a ++ b) = HH a + HH b := by unfold HH; simp
lemma take_app (y w : List (Fin r)) (n j : ℕ) (h : y.length = n) : (y ++ w).take (n + j) = y ++ w.take j := by
  subst h; exact List.take_length_add_append _
lemma HH_nil : HH ([] : List (Fin r)) = 0 := rfl
lemma ct_append (a b : List (Fin r)) : ct (a ++ b) = ct a + ct b := by funext i; simp [ct]
lemma ct_sum (l : List (Fin r)) : ∑ i, ct l i = l.length := by
  induction l with
  | nil => simp [ct]
  | cons a l ih =>
    have : ∀ i, ct (a :: l) i = ct l i + if a = i then 1 else 0 := by
      intro i; unfold ct; rw [List.count_cons]; simp
    simp_rw [this]
    rw [sum_add_distrib, ih]; simp

def words (N : ℕ) : Finset (List (Fin r)) := (univ : Finset (Fin N → Fin r)).image List.ofFn
lemma mem_words (N : ℕ) (l : List (Fin r)) : l ∈ words N ↔ l.length = N := by
  unfold words
  rw [mem_image]
  constructor
  · rintro ⟨f, _, rfl⟩; simp
  · rintro rfl; exact ⟨l.get, mem_univ _, List.ofFn_get l⟩

open Classical in
noncomputable def WS (m : Fin r → ℕ) : Finset (List (Fin r)) := (words (∑ i, m i)).filter (fun l => ct l = m)
lemma mem_WS (m : Fin r → ℕ) (l : List (Fin r)) : l ∈ WS m ↔ ct l = m := by
  unfold WS
  rw [mem_filter, mem_words]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by rw [← h, ct_sum], h⟩

open Classical in
noncomputable def GS (m : Fin r → ℕ) : Finset (List (Fin r)) := (WS m).filter (fun l => Good l ∧ HH l = 0)
open Classical in
noncomputable def ZS (m : Fin r → ℕ) : Finset (List (Fin r)) := (WS m).filter (fun l => HH l = 0)
lemma mem_GS (m : Fin r → ℕ) (l : List (Fin r)) : l ∈ GS m ↔ ct l = m ∧ Good l ∧ HH l = 0 := by
  unfold GS; simp only [mem_filter, mem_WS]
lemma mem_ZS (m : Fin r → ℕ) (l : List (Fin r)) : l ∈ ZS m ↔ ct l = m ∧ HH l = 0 := by unfold ZS; rw [mem_filter, mem_WS]

/-! ### the rotation bijection -/

lemma ex_e (x : List (Fin r)) (hx : HH x = 0) (i : ℕ) (hi : i < x.length) : ∃ e, i < e ∧ HH (x.take e) = 0 := ⟨x.length, hi, by rw [List.take_length]; exact hx⟩

open Classical in
noncomputable def ee (x : List (Fin r)) (i : ℕ) : ℕ := if h : ∃ e, i < e ∧ HH (x.take e) = 0 then Nat.find h else 0

lemma ee_spec (x : List (Fin r)) (hx : HH x = 0) (i : ℕ) (hi : i < x.length) :
    i < ee x i ∧ HH (x.take (ee x i)) = 0 ∧ ee x i ≤ x.length ∧ ∀ e, i < e → e < ee x i → HH (x.take e) ≠ 0 := by
  classical
  have h := ex_e x hx i hi
  have e0 : ee x i = Nat.find h := by unfold ee; rw [dif_pos h]
  rw [e0]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, Nat.find_min' h ⟨hi, by rw [List.take_length]; exact hx⟩, fun e h1 h2 h3 => ?_⟩
  exact Nat.find_min h h2 ⟨h1, h3⟩

def IsTop (u : List (Fin r)) (d : ℕ) : Prop := 1 ≤ d ∧ d ≤ u.length ∧ ∀ j, HH (u.take j) ≤ HH (u.take d)

lemma ex_top (u : List (Fin r)) (hu : HH u = 0) (hne : u ≠ []) : ∃ d, IsTop u d := by
  have hl : 1 ≤ u.length := List.length_pos_iff.2 hne
  obtain ⟨d, hd, hmax⟩ := exists_max_image (Icc 1 u.length) (fun d => HH (u.take d)) ⟨1, mem_Icc.2 ⟨le_rfl, hl⟩⟩
  rw [mem_Icc] at hd
  refine ⟨d, hd.1, hd.2, fun j => ?_⟩
  by_cases h0 : j = 0
  · subst h0
    have := hmax u.length (mem_Icc.2 ⟨hl, le_rfl⟩)
    simp only [List.take_length, hu] at this
    simpa [HH_nil] using this
  · by_cases hj : j ≤ u.length
    · exact hmax j (mem_Icc.2 ⟨by omega, hj⟩)
    · have : u.take j = u.take u.length := by rw [List.take_length, List.take_of_length_le (by omega)]
      rw [this]; exact hmax u.length (mem_Icc.2 ⟨hl, le_rfl⟩)

open Classical in
noncomputable def dd (u : List (Fin r)) : ℕ := if h : ∃ d, IsTop u d then Nat.find h else 0

lemma dd_spec (u : List (Fin r)) (hu : HH u = 0) (hne : u ≠ []) : IsTop u (dd u) ∧ ∀ d, IsTop u d → dd u ≤ d := by
  classical
  have h := ex_top u hu hne
  have e0 : dd u = Nat.find h := by unfold dd; rw [dif_pos h]
  rw [e0]
  exact ⟨Nat.find_spec h, fun d hd => Nat.find_min' h hd⟩

noncomputable def fwd (x : List (Fin r)) (i : ℕ) : List (Fin r) × List (Fin r) := ((x.take (ee x i)).drop i ++ x.take i, x.drop (ee x i))
noncomputable def bwd (u v : List (Fin r)) : List (Fin r) × ℕ := (u.drop (dd u) ++ u.take (dd u) ++ v, u.length - dd u)

/-- the situation: x = y ++ z ++ v with z reaching level 0 first at its end -/
lemma ee_of (y z v : List (Fin r)) (hz : z ≠ []) (h0 : HH y + HH z = 0) (hlt : ∀ j, 0 < j → j < z.length → HH y + HH (z.take j) ≠ 0) (hx : HH (y ++ z ++ v) = 0) :
    ee (y ++ z ++ v) y.length = y.length + z.length := by
  have hl : 1 ≤ z.length := List.length_pos_iff.2 hz
  obtain ⟨h1, h2, h3, h4⟩ := ee_spec (y ++ z ++ v) hx y.length (by simp; omega)
  have hT : HH ((y ++ z ++ v).take (y.length + z.length)) = 0 := by
    rw [← List.length_append, List.take_left', HH_append, h0]; rfl
  refine le_antisymm ?_ ?_
  · by_contra hc
    push Not at hc
    exact h4 _ (by omega) hc hT
  · by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ : ∃ j, ee (y ++ z ++ v) y.length = y.length + j := ⟨_, (Nat.add_sub_cancel' h1.le).symm⟩
    rw [hj] at h2 hc h1
    have : (y ++ z ++ v).take (y.length + j) = y ++ z.take j := by
      rw [List.append_assoc, List.take_length_add_append, List.take_append_of_le_length (by omega)]
    rw [this, HH_append] at h2
    exact hlt j (by omega) (by omega) h2

lemma dd_of (z y : List (Fin r)) (hz : z ≠ []) (hu : HH (z ++ y) = 0) (hle : ∀ j, HH ((z ++ y).take j) ≤ HH z) (hlt : ∀ j, 0 < j → j < z.length → HH (z.take j) < HH z) :
    dd (z ++ y) = z.length := by
  have hl : 1 ≤ z.length := List.length_pos_iff.2 hz
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := dd_spec (z ++ y) hu (by simp [hz])
  have hT : (z ++ y).take z.length = z := List.take_left
  have htop : IsTop (z ++ y) z.length := ⟨hl, by simp, fun j => by rw [hT]; exact hle j⟩
  refine le_antisymm (h4 _ htop) ?_
  by_contra hc
  push Not at hc
  have := h3 z.length
  rw [hT, List.take_append_of_le_length hc.le] at this
  have := hlt _ (by omega) hc
  omega

/-- decomposition of a good word at a position -/
lemma fwd_decomp (x : List (Fin r)) (hx : HH x = 0) (hg : Good x) (i : ℕ) (hi : i < x.length) :
    ∃ y z v, x = y ++ z ++ v ∧ i = y.length ∧ fwd x i = (z ++ y, v) ∧ z ≠ [] ∧ HH y + HH z = 0 ∧
      (∀ j, 0 < j → j < z.length → HH y + HH (z.take j) < 0) ∧ HH (z ++ y) = 0 ∧ (∀ j, HH ((z ++ y).take j) ≤ HH z) ∧ HH v = 0 ∧ Good v := by
  obtain ⟨h1, h2, h3, h4⟩ := ee_spec x hx i hi
  set e := ee x i with he
  have hsplit : x = x.take i ++ (x.take e).drop i ++ x.drop e := by
    have a1 : x.take i = (x.take e).take i := by rw [List.take_take, min_eq_left h1.le]
    rw [a1, List.take_append_drop, List.take_append_drop]
  have hyl : (x.take i).length = i := by rw [List.length_take]; omega
  have hzl : ((x.take e).drop i).length = e - i := by rw [List.length_drop, List.length_take]; omega
  have hyz : x.take i ++ (x.take e).drop i = x.take e := by
    have a1 : x.take i = (x.take e).take i := by rw [List.take_take, min_eq_left h1.le]
    rw [a1, List.take_append_drop]
  have hsum : HH (x.take i) + HH ((x.take e).drop i) = 0 := by rw [← HH_append, hyz, h2]
  have hpre : ∀ j, j ≤ e - i → HH (x.take i) + HH (((x.take e).drop i).take j) = HH (x.take (i + j)) := by
    intro j hj
    rw [← HH_append]
    congr 1
    have : x.take (i + j) = (x.take i ++ (x.take e).drop i ++ x.drop e).take (i + j) := by rw [← hsplit]
    rw [this, List.append_assoc]
    rw [take_app _ _ i j hyl, List.take_append_of_le_length (by rw [hzl]; exact hj)]
  have hv : ∀ j, HH ((x.drop e).take j) = HH (x.take (e + j)) := by
    intro j
    have : x.take (e + j) = x.take e ++ (x.drop e).take j := by
      rw [List.take_add]
    rw [this, HH_append, h2, zero_add]
  refine ⟨x.take i, (x.take e).drop i, x.drop e, hsplit, hyl.symm, rfl, ?_, hsum, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg List.length h0
    rw [hzl] at this; simp at this; omega
  · intro j hj1 hj2
    rw [hzl] at hj2
    rw [hpre j hj2.le]
    exact lt_of_le_of_ne (hg _) (h4 _ (by omega) (by omega))
  · rw [HH_append]; linarith
  · intro j
    by_cases hj : j ≤ ((x.take e).drop i).length
    · rw [List.take_append_of_le_length hj]
      rw [hzl] at hj
      have a := hpre j hj
      have b := hg (i + j)
      linarith
    · obtain ⟨t, ht⟩ : ∃ t, j = ((x.take e).drop i).length + t := ⟨j - ((x.take e).drop i).length, by omega⟩
      rw [ht, List.take_length_add_append, HH_append, List.take_take]
      have := hg (min t i)
      linarith
  · have := hv (x.drop e).length
    rw [List.take_length] at this
    rw [this, List.take_of_length_le (by rw [List.length_drop]; omega)]
    exact hx
  · intro j; rw [hv]; exact hg _

/-- decomposition of a pair -/
lemma bwd_decomp (u v : List (Fin r)) (hu : HH u = 0) (hne : u ≠ []) (hv : Good v) (hv0 : HH v = 0) :
    ∃ z y, u = z ++ y ∧ bwd u v = (y ++ z ++ v, y.length) ∧ z ≠ [] ∧ HH y + HH z = 0 ∧ (∀ j, 0 < j → j < z.length → HH y + HH (z.take j) < 0) ∧
      Good (y ++ z ++ v) ∧ HH (y ++ z ++ v) = 0 := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := dd_spec u hu hne
  set d := dd u with hd
  have hzl : (u.take d).length = d := by rw [List.length_take]; omega
  have hsum : HH (u.drop d) + HH (u.take d) = 0 := by
    have := HH_append (u.take d) (u.drop d)
    rw [List.take_append_drop, hu] at this; linarith
  have hpre : ∀ j, j ≤ d → (u.take d).take j = u.take j := fun j hj => by rw [List.take_take, min_eq_left hj]
  refine ⟨u.take d, u.drop d, (List.take_append_drop _ _).symm, by unfold bwd; rw [← hd, List.length_drop], ?_, hsum, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg List.length h0
    rw [hzl] at this; simp at this; omega
  · intro j hj1 hj2
    rw [hzl] at hj2
    rw [hpre j hj2.le]
    have a := h3 j
    have b : HH (u.take j) ≠ HH (u.take d) := by
      intro hc
      have := h4 j ⟨hj1, by omega, fun t => by rw [hc]; exact h3 t⟩
      omega
    have := lt_of_le_of_ne a b
    linarith
  · intro j
    by_cases hj : j ≤ (u.drop d).length
    · rw [List.append_assoc, List.take_append_of_le_length hj]
      have : u.take (d + j) = u.take d ++ (u.drop d).take j := by rw [List.take_add]
      have a := h3 (d + j)
      rw [this, HH_append] at a
      linarith
    · obtain ⟨t, ht⟩ : ∃ t, j = (u.drop d).length + t := ⟨j - (u.drop d).length, by omega⟩
      rw [ht, List.append_assoc, List.take_length_add_append, HH_append]
      by_cases hj2 : t ≤ (u.take d).length
      · rw [List.take_append_of_le_length hj2, hpre t (by rw [hzl] at hj2; exact hj2)]
        have := h3 t
        linarith
      · obtain ⟨q, hq⟩ : ∃ q, t = (u.take d).length + q := ⟨t - (u.take d).length, by omega⟩
        rw [hq, List.take_length_add_append, HH_append]
        have := hv q
        linarith
  · rw [HH_append, HH_append, hsum, hv0]; rfl

theorem rot (m : Fin r → ℕ) :
    (∑ i, m i) * (GS m).card = ∑ a ∈ (Iic m).filter (fun a => a ≠ 0), (ZS a).card * (GS (m - a)).card := by
  classical
  have hL : (∑ i, m i) * (GS m).card = ((GS m) ×ˢ range (∑ i, m i)).card := by rw [card_product, card_range, mul_comm]
  have hR : ∑ a ∈ (Iic m).filter (fun a => a ≠ 0), (ZS a).card * (GS (m - a)).card =
      (((Iic m).filter (fun a => a ≠ 0)).sigma (fun a => ZS a ×ˢ GS (m - a))).card := by
    rw [card_sigma]; exact sum_congr rfl fun a _ => (card_product _ _).symm
  rw [hL, hR]
  refine card_nbij' (fun p => ⟨ct (fwd p.1 p.2).1, fwd p.1 p.2⟩) (fun q => bwd q.2.1 q.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨x, i⟩ hp
    rw [mem_coe, mem_product, mem_GS, mem_range] at hp
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
    have hi : i < x.length := by rw [← ct_sum, h1]; exact h4
    obtain ⟨y, z, v, e1, e2, e3, hz, hs, hlt, hzy, hle, hv0, hv⟩ := fwd_decomp x h3 h2 i hi
    have hct : ct (z ++ y) + ct v = m := by
      rw [← h1, e1, ct_append, ct_append, ct_append, add_comm (ct z)]
    simp only
    rw [mem_coe, mem_sigma, mem_filter, mem_Iic, e3]
    refine ⟨⟨by rw [← hct]; exact le_self_add, ?_⟩, ?_⟩
    · intro h0
      change ct (z ++ y) = 0 at h0
      have := ct_sum (z ++ y)
      rw [h0] at this
      simp at this
      exact hz (List.length_eq_zero_iff.1 (by omega))
    · rw [mem_product, mem_ZS, mem_GS]
      exact ⟨⟨rfl, hzy⟩, by rw [← hct, add_tsub_cancel_left], hv, hv0⟩
  · rintro ⟨a, u, v⟩ hq
    rw [mem_coe, mem_sigma, mem_filter, mem_Iic, mem_product, mem_ZS, mem_GS] at hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩ := hq
    simp only at h3 h4 h5 h6 h7
    have hne : u ≠ [] := by
      rintro rfl
      apply h2; rw [← h3]; funext i; simp [ct]
    obtain ⟨z, y, e1, e2, hz, hs, hlt, hgd, hh0⟩ := bwd_decomp u v h4 hne h6 h7
    simp only
    rw [e2, mem_coe, mem_product, mem_GS, mem_range]
    have hct : ct (y ++ z ++ v) = m := by
      rw [ct_append, ct_append, add_comm (ct y), ← ct_append, ← e1, h3, h5]
      exact add_tsub_cancel_of_le h1
    refine ⟨⟨hct, hgd, hh0⟩, ?_⟩
    rw [← hct, ct_sum]
    have := List.length_pos_iff.2 hz
    simp; omega
  · rintro ⟨x, i⟩ hp
    rw [mem_coe, mem_product, mem_GS, mem_range] at hp
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
    have hi : i < x.length := by rw [← ct_sum, h1]; exact h4
    obtain ⟨y, z, v, e1, e2, e3, hz, hs, hlt, hzy, hle, hv0, hv⟩ := fwd_decomp x h3 h2 i hi
    simp only
    rw [e3]
    have hd := dd_of z y hz hzy hle (fun j a b => by have := hlt j a b; linarith)
    unfold bwd
    simp only [hd, List.drop_left, List.take_left]
    rw [← e1, e2]; simp
  · rintro ⟨a, u, v⟩ hq
    rw [mem_coe, mem_sigma, mem_filter, mem_Iic, mem_product, mem_ZS, mem_GS] at hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩ := hq
    simp only at h3 h4 h5 h6 h7
    have hne : u ≠ [] := by
      rintro rfl
      apply h2; rw [← h3]; funext i; simp [ct]
    obtain ⟨z, y, e1, e2, hz, hs, hlt, hgd, hh0⟩ := bwd_decomp u v h4 hne h6 h7
    have he := ee_of y z v hz hs (fun j a b => (hlt j a b).ne) hh0
    have hf : fwd (y ++ z ++ v) y.length = (u, v) := by
      unfold fwd
      rw [he, ← List.length_append, List.take_left, List.drop_left, List.drop_left, List.append_assoc, List.take_left, ← e1]
    simp only
    rw [e2]
    simp only [hf]
    rw [h3]

/-! ### sums over words -/

def lev (n : ℕ) : Finset (Fin r → ℕ) := Finset.piAntidiag univ n
lemma mem_lev (n : ℕ) (m : Fin r → ℕ) : m ∈ lev n ↔ ∑ i, m i = n := by unfold lev; rw [mem_piAntidiag]; simp

lemma word_sum {R : Type} [CommSemiring R] (x : Fin r → R) (N : ℕ) : ∑ l ∈ words N, (l.map x).prod = (∑ i, x i) ^ N := by
  unfold words
  rw [sum_image (fun a _ b _ h => List.ofFn_injective h), Fintype.sum_pow]
  refine sum_congr rfl fun f _ => ?_
  rw [List.map_ofFn, List.prod_ofFn]; rfl

lemma prod_ct {R : Type} [CommSemiring R] (x : Fin r → R) (l : List (Fin r)) : (l.map x).prod = ∏ i, x i ^ ct l i := by
  induction l with
  | nil => simp [ct]
  | cons a l ih =>
    have : ∀ i, ct (a :: l) i = ct l i + if a = i then 1 else 0 := by
      intro i; unfold ct; rw [List.count_cons]; simp
    simp_rw [this, pow_add]
    rw [List.map_cons, List.prod_cons, ih, prod_mul_distrib, mul_comm]
    congr 1
    have : ∀ i, x i ^ (if a = i then 1 else 0) = if a = i then x i else 1 := by intro i; split_ifs <;> simp
    simp_rw [this]
    simp

lemma words_fiber (N : ℕ) {M : Type} [AddCommMonoid M] (F : List (Fin r) → M) : ∑ l ∈ words N, F l = ∑ m ∈ lev N, ∑ l ∈ WS m, F l := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := words N) (t := lev N) (g := ct) (fun l hl => by rw [mem_lev, ct_sum]; exact (mem_words N l).1 hl)]
  refine sum_congr rfl fun m hm => sum_congr ?_ fun _ _ => rfl
  ext l
  rw [mem_filter, mem_words, mem_WS]
  rw [mem_lev] at hm
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by rw [← ct_sum, h, hm], h⟩

lemma wpow {R : Type} [CommSemiring R] (x : Fin r → R) (N : ℕ) : (∑ i, x i) ^ N = ∑ m ∈ lev N, ((WS m).card : R) * ∏ i, x i ^ m i := by
  rw [← word_sum, words_fiber]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_congr rfl fun l hl => by rw [prod_ct, (mem_WS m l).1 hl], sum_const, nsmul_eq_mul]

lemma WS_card (m : Fin r → ℕ) : (WS m).card = Nat.multinomial univ m := by
  classical
  have h1 := wpow (R := MvPolynomial (Fin r) ℤ) (fun i => MvPolynomial.X i) (∑ i, m i)
  rw [Finset.sum_pow_eq_sum_piAntidiag] at h1
  have hmon : ∀ k : Fin r → ℕ, ∏ i, (MvPolynomial.X i : MvPolynomial (Fin r) ℤ) ^ k i = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
    intro k
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp
  have h2 := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm m)) h1
  have hc : ∀ (z : ℤ) (k : Fin r → ℕ), MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm m) ((MvPolynomial.C z) * ∏ i, (MvPolynomial.X i : MvPolynomial (Fin r) ℤ) ^ k i) = if k = m then z else 0 := by
    intro z k
    rw [hmon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    by_cases h : k = m
    · rw [if_pos (by rw [h]), if_pos h, mul_one]
    · rw [if_neg (fun h' => h (Finsupp.equivFunOnFinite.symm.injective h')), if_neg h, mul_zero]
  have hC : ∀ n : ℕ, ((n : ℕ) : MvPolynomial (Fin r) ℤ) = MvPolynomial.C (n : ℤ) := by intro n; simp
  simp_rw [hC, MvPolynomial.coeff_sum, hc] at h2
  rw [sum_ite_eq', sum_ite_eq', if_pos (by rw [mem_piAntidiag]; simp), if_pos ((mem_lev _ _).2 rfl)] at h2
  exact_mod_cast h2.symm

noncomputable def pp (m : Fin r → ℕ) : ℝ := ((WS m).card : ℝ) / (r:ℝ) ^ (∑ i, m i)
noncomputable def pz (m : Fin r → ℕ) : ℝ := ((ZS m).card : ℝ) / (r:ℝ) ^ (∑ i, m i)
noncomputable def be (m : Fin r → ℕ) : ℝ := ((GS m).card : ℝ) / (r:ℝ) ^ (∑ i, m i)

lemma pz_nonneg (m : Fin r → ℕ) : 0 ≤ pz m := by unfold pz; positivity
lemma be_nonneg (m : Fin r → ℕ) : 0 ≤ be m := by unfold be; positivity
lemma pz_le (m : Fin r → ℕ) : pz m ≤ pp m := by
  unfold pz pp ZS
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card (filter_subset _ _)
lemma be_le (m : Fin r → ℕ) : be m ≤ pz m := by
  unfold be pz
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.2 (card_le_card fun l hl => ?_)
  rw [mem_GS] at hl; rw [mem_ZS]; exact ⟨hl.1, hl.2.2⟩

lemma pp_eq (hr : 0 < r) (m : Fin r → ℕ) : pp m = ((∑ i, m i).factorial : ℝ) / ((r:ℝ) ^ (∑ i, m i) * ∏ i, ((m i).factorial : ℝ)) := by
  unfold pp
  rw [WS_card]
  have h := Nat.multinomial_spec univ m
  have h' : (∏ i, ((m i).factorial : ℝ)) * (Nat.multinomial univ m : ℝ) = ((∑ i, m i).factorial : ℝ) := by exact_mod_cast h
  have hp : (∏ i, ((m i).factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  have hr' : (r:ℝ) ≠ 0 := by positivity
  rw [← h']; field_simp

/-- the fundamental identity -/
lemma rec_be (hr : 0 < r) (m : Fin r → ℕ) : ((∑ i, m i : ℕ) : ℝ) * be m = ∑ a ∈ (Iic m).filter (fun a => a ≠ 0), pz a * be (m - a) := by
  have h := rot m
  have h' : ((∑ i, m i : ℕ) : ℝ) * ((GS m).card : ℝ) = ∑ a ∈ (Iic m).filter (fun a => a ≠ 0), ((ZS a).card : ℝ) * ((GS (m - a)).card : ℝ) := by exact_mod_cast h
  unfold be pz
  rw [← mul_div_assoc, h', sum_div]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_filter, mem_Iic] at ha
  have hs : ∑ i, m i = ∑ i, a i + ∑ i, (m - a) i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; exact (Nat.add_sub_cancel' (ha.1 i)).symm
  rw [hs, pow_add, div_mul_div_comm]

/-! ### probability of a zero sum -/

lemma int_exp' (k : ℤ) : ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * k * θ) = if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : Complex.I * (k:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have e : Complex.exp (Complex.I * k * ((Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * k * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    rw [e, sub_self, zero_div]

noncomputable def PL (r : ℕ) (n : ℕ) : ℝ := ∑ m ∈ (lev n : Finset (Fin r → ℕ)), pz m
noncomputable def BL (r : ℕ) (n : ℕ) : ℝ := ∑ m ∈ (lev n : Finset (Fin r → ℕ)), be m

noncomputable def CH (r : ℕ) (θ : ℝ) : ℂ := ∑ i : Fin r, Complex.exp (Complex.I * (vv i : ℤ) * θ)
lemma CH_cont (r : ℕ) : Continuous (CH r) := by unfold CH; fun_prop

lemma zero_count (n : ℕ) : 2 * (Real.pi : ℂ) * (∑ m ∈ (lev n : Finset (Fin r → ℕ)), ((ZS m).card : ℂ)) =
    ∫ θ in (-Real.pi)..Real.pi, (∑ i : Fin r, Complex.exp (Complex.I * (vv i : ℤ) * θ)) ^ n := by
  classical
  have h1 : ∀ θ : ℝ, (∑ i : Fin r, Complex.exp (Complex.I * (vv i : ℤ) * θ)) ^ n = ∑ l ∈ words (r := r) n, Complex.exp (Complex.I * (HH l : ℤ) * θ) := by
    intro θ
    rw [← word_sum]
    refine sum_congr rfl fun l hl => ?_
    clear hl
    induction l with
    | nil => simp [HH]
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, ← Complex.exp_add]
      congr 1
      unfold HH; rw [List.map_cons, List.sum_cons]; push_cast; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum fun l _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  simp_rw [int_exp']
  rw [words_fiber n (fun l => if HH l = 0 then 2 * (Real.pi : ℂ) else 0), mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2

lemma vv_val (i : Fin r) : ((vv i : ℤ) : ℝ) = 2 * (i : ℝ) + 1 - r := by unfold vv; push_cast; rfl

lemma char_bound (hr : 2 ≤ r) (θ : ℝ) : ‖∑ i : Fin r, Complex.exp (Complex.I * (vv i : ℤ) * θ)‖ ^ 2 ≤ (r:ℝ) ^ 2 - 4 * Real.sin θ ^ 2 := by
  have h1 : ‖∑ i : Fin r, Complex.exp (Complex.I * (vv i : ℤ) * θ)‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin r, Real.cos (((vv i : ℤ) - (vv j : ℤ) : ℝ) * θ) := by
    have : ((‖∑ i : Fin r, Complex.exp (Complex.I * (vv i : ℤ) * θ)‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin r, ∑ j : Fin r, Complex.exp ((((vv i : ℤ) - (vv j : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
      push_cast
      rw [← Complex.mul_conj', map_sum, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
      ring
    have h2 := congrArg Complex.re this
    rw [Complex.ofReal_re] at h2
    rw [h2, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact sum_congr rfl fun j _ => Complex.exp_ofReal_mul_I_re _
  rw [h1]
  set a : Fin r := ⟨0, by omega⟩
  set b : Fin r := ⟨1, by omega⟩
  have hab : (a, b) ≠ (b, a) := by intro h; have := congrArg (fun x : Fin r × Fin r => (x.1 : ℕ)) h; simp [a, b] at this
  have h3 : ∑ i : Fin r, ∑ j : Fin r, Real.cos (((vv i : ℤ) - (vv j : ℤ) : ℝ) * θ) = ∑ x : Fin r × Fin r, Real.cos (((vv x.1 : ℤ) - (vv x.2 : ℤ) : ℝ) * θ) := by
    rw [Fintype.sum_prod_type]
  have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hcc : ∀ x ∈ ({(a, b), (b, a)} : Finset (Fin r × Fin r)), Real.cos (((vv x.1 : ℤ) - (vv x.2 : ℤ) : ℝ) * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp only [vv_val, a, b]
      rw [← hcos, ← Real.cos_neg]; congr 1; push_cast; ring
    · simp only [vv_val, a, b]
      rw [← hcos]; congr 1; push_cast; ring
  rw [h3, ← sum_add_sum_compl ({(a, b), (b, a)} : Finset (Fin r × Fin r)), sum_congr rfl hcc, sum_const, card_pair hab]
  have h4 : ∑ x ∈ ({(a, b), (b, a)} : Finset (Fin r × Fin r))ᶜ, Real.cos (((vv x.1 : ℤ) - (vv x.2 : ℤ) : ℝ) * θ) ≤ ((({(a, b), (b, a)} : Finset (Fin r × Fin r))ᶜ).card : ℝ) := by
    calc _ ≤ ∑ x ∈ ({(a, b), (b, a)} : Finset (Fin r × Fin r))ᶜ, (1:ℝ) := sum_le_sum fun x _ => Real.cos_le_one _
      _ = _ := by simp
  have h5 : ((({(a, b), (b, a)} : Finset (Fin r × Fin r))ᶜ).card : ℝ) = (r:ℝ) ^ 2 - 2 := by
    rw [card_compl, card_pair hab, Fintype.card_prod, Fintype.card_fin, Nat.cast_sub (by nlinarith)]
    push_cast; ring
  rw [nsmul_eq_mul]; push_cast
  linarith

lemma zero_norm (n : ℕ) : 2 * Real.pi * (∑ m ∈ (lev n : Finset (Fin r → ℕ)), ((ZS m).card : ℝ)) ≤ ∫ θ in (-Real.pi)..Real.pi, ‖CH r θ‖ ^ n := by
  have hpi := Real.pi_pos
  have h3 := congrArg norm (zero_count (r := r) n)
  generalize hX : ∑ m ∈ (lev n : Finset (Fin r → ℕ)), ((ZS m).card : ℝ) = X
  have hX0 : 0 ≤ X := by rw [← hX]; positivity
  have hXc : (∑ m ∈ (lev n : Finset (Fin r → ℕ)), ((ZS m).card : ℂ)) = (X : ℂ) := by rw [← hX]; push_cast; rfl
  have h4 : ‖2 * (Real.pi : ℂ) * (X : ℂ)‖ = 2 * Real.pi * X := by
    have : 2 * (Real.pi : ℂ) * (X : ℂ) = ((2 * Real.pi * X : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hXc, h4] at h3
  rw [h3]
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact norm_pow _ _

lemma PL_bound (hr : 2 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ n → PL r n ≤ C / Real.sqrt n := by
  have hpi := Real.pi_pos
  have hr0 : (0:ℝ) < r := by positivity
  set c : ℝ := 2 / (r:ℝ) ^ 2 * (4 / Real.pi ^ 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨2 * Real.sqrt (Real.pi / c), by positivity, fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set φ : ℝ → ℝ := fun θ => ‖CH r θ‖ ^ n / (r:ℝ) ^ n with hφ
  have hφc : Continuous φ := ((CH_cont r).norm.pow n).div_const _
  have hPL : 2 * Real.pi * PL r n ≤ ∫ θ in (-Real.pi)..Real.pi, φ θ := by
    have h := zero_count (r := r) n
    have h1 : PL r n = (∑ m ∈ (lev n : Finset (Fin r → ℕ)), ((ZS m).card : ℝ)) / (r:ℝ) ^ n := by
      unfold PL
      rw [sum_div]
      refine sum_congr rfl fun m hm => ?_
      rw [mem_lev] at hm
      unfold pz; rw [hm]
    have h2 := zero_norm (r := r) n
    rw [h1, ← mul_div_assoc, hφ, intervalIntegral.integral_div]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have hb : ∀ θ, φ θ ≤ Real.exp (-(2 / (r:ℝ) ^ 2 * n) * Real.sin θ ^ 2) := by
    intro θ
    have h1 : ‖CH r θ‖ ^ 2 ≤ (r:ℝ) ^ 2 - 4 * Real.sin θ ^ 2 := char_bound hr θ
    set q := ‖CH r θ‖ with hq
    have h2 : (q / r) ^ 2 ≤ Real.exp (-(4 / (r:ℝ) ^ 2 * Real.sin θ ^ 2)) := by
      have : (q / r) ^ 2 ≤ 1 - 4 / (r:ℝ) ^ 2 * Real.sin θ ^ 2 := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have : (1 - 4 / (r:ℝ) ^ 2 * Real.sin θ ^ 2) * (r:ℝ) ^ 2 = (r:ℝ) ^ 2 - 4 * Real.sin θ ^ 2 := by field_simp
        rw [this]; exact h1
      have h3 := Real.add_one_le_exp (-(4 / (r:ℝ) ^ 2 * Real.sin θ ^ 2))
      linarith
    have h3 : q / r ≤ Real.exp (-(2 / (r:ℝ) ^ 2 * Real.sin θ ^ 2)) := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (h2.trans (le_of_eq ?_))
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc φ θ = (q / r) ^ n := by rw [hφ, div_pow]
      _ ≤ Real.exp (-(2 / (r:ℝ) ^ 2 * Real.sin θ ^ 2)) ^ n := pow_le_pow_left₀ (by positivity) h3 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  -- periodicity: split into pieces
  have hgauss : ∀ a : ℝ, ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(2 / (r:ℝ) ^ 2 * n) * Real.sin θ ^ 2) ≤ Real.sqrt (Real.pi / (c * n)) := by
    intro _
    have hle : ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), Real.exp (-(2 / (r:ℝ) ^ 2 * n) * Real.sin θ ^ 2) ≤ Real.exp (-(c * n) * θ ^ 2) := by
      intro θ hθ
      rw [Real.exp_le_exp]
      have hab : |θ| ≤ Real.pi / 2 := abs_le.2 ⟨hθ.1, hθ.2⟩
      have h1 := Real.mul_le_sin (abs_nonneg θ) hab
      have h2 : Real.sin |θ| ^ 2 = Real.sin θ ^ 2 := by
        rcases abs_cases θ with ⟨e, _⟩ | ⟨e, _⟩
        · rw [e]
        · rw [e, Real.sin_neg, neg_sq]
      have h3 : (2 / Real.pi * |θ|) ^ 2 ≤ Real.sin |θ| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [h2, mul_pow, sq_abs, div_pow] at h3
      have h4 : (0:ℝ) ≤ 2 / (r:ℝ) ^ 2 * n := by positivity
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      have h6 : c * n * θ ^ 2 = 2 / (r:ℝ) ^ 2 * n * (2 ^ 2 / Real.pi ^ 2 * θ ^ 2) := by rw [hc]; ring
      linarith
    have hi : MeasureTheory.Integrable (fun θ : ℝ => Real.exp (-(c * n) * θ ^ 2)) := integrable_exp_neg_mul_sq (by positivity)
    calc _ ≤ ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.exp (-(c * n) * θ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) hle
      _ ≤ ∫ θ : ℝ, Real.exp (-(c * n) * θ ^ 2) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact MeasureTheory.setIntegral_le_integral hi (Eventually.of_forall fun θ => by positivity)
      _ = _ := integral_gaussian _
  set F : ℝ → ℝ := fun θ => Real.exp (-(2 / (r:ℝ) ^ 2 * n) * Real.sin θ ^ 2) with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hFp : Function.Periodic F Real.pi := by intro θ; simp only [hF]; rw [Real.sin_add_pi, neg_sq]
  have hper : ∫ θ in (-Real.pi)..Real.pi, F θ = 2 * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), F θ := by
    have a1 := hFp.intervalIntegral_add_eq (-Real.pi) (-(Real.pi / 2))
    have a2 := hFp.intervalIntegral_add_eq 0 (-(Real.pi / 2))
    rw [show -Real.pi + Real.pi = 0 by ring, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at a1
    rw [zero_add, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at a2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable (-Real.pi) 0) (hFc.intervalIntegrable 0 Real.pi), a1, a2]; ring
  have hmono : ∫ θ in (-Real.pi)..Real.pi, φ θ ≤ ∫ θ in (-Real.pi)..Real.pi, F θ :=
    intervalIntegral.integral_mono_on (by linarith) (hφc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _) fun θ _ => hb θ
  have hg := hgauss 0
  have hsq : Real.sqrt (Real.pi / (c * n)) = Real.sqrt (Real.pi / c) / Real.sqrt n := by
    rw [← Real.sqrt_div (by positivity), div_div]
  rw [hsq] at hg
  have hfin : 2 * Real.pi * PL r n ≤ 2 * (Real.sqrt (Real.pi / c) / Real.sqrt n) := by linarith
  have hP0 : 0 ≤ PL r n := sum_nonneg fun m _ => pz_nonneg m
  have hpi3 := Real.pi_gt_three
  rw [mul_div_assoc]
  nlinarith

/-! ### uniform bounds -/

noncomputable def sq (n : ℕ) : ℝ := Real.sqrt n
lemma sq_pos (n : ℕ) (h : 1 ≤ n) : 0 < sq n := Real.sqrt_pos.2 (by exact_mod_cast h)
lemma sq_sq (n : ℕ) : sq n * sq n = n := Real.mul_self_sqrt (by positivity)
lemma sq_one (n : ℕ) (h : 1 ≤ n) : 1 ≤ sq n := by unfold sq; rw [Real.one_le_sqrt]; exact_mod_cast h

lemma fac_upper (n : ℕ) (h : 1 ≤ n) : (n.factorial : ℝ) ≤ Real.exp 1 * sq n * (n / Real.exp 1) ^ n := by
  have hn : (0:ℝ) < n := by exact_mod_cast h
  have h1 : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
    simpa [Function.comp, Nat.sub_add_cancel h] using this
  rw [Stirling.stirlingSeq_one] at h1
  unfold Stirling.stirlingSeq at h1
  rw [div_le_iff₀ (by positivity)] at h1
  refine h1.trans (le_of_eq ?_)
  unfold sq
  rw [Real.sqrt_mul (by norm_num)]
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

lemma fac_lower (n : ℕ) (h : 1 ≤ n) : sq (2 * n) * (n / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast h
  have h1 := Stirling.le_factorial_stirling n
  refine le_trans ?_ h1
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold sq
  refine Real.sqrt_le_sqrt ?_
  have := Real.pi_gt_three
  push_cast; nlinarith

lemma logsum (hr : 0 < r) (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i) : ((∑ i, m i : ℕ) : ℝ) ^ (∑ i, m i) ≤ (r:ℝ) ^ (∑ i, m i) * ∏ i, (m i : ℝ) ^ m i := by
  set N := ∑ i, m i with hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hN1 : 1 ≤ N := (hm ⟨0, hr⟩).trans (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have hmp : ∀ i, (0:ℝ) < m i := fun i => by exact_mod_cast hm i
  rw [← Real.log_le_log_iff (by positivity) (mul_pos (by positivity) (prod_pos fun i _ => pow_pos (hmp i) _))]
  rw [Real.log_mul (by positivity) (prod_pos fun i _ => pow_pos (hmp i) _).ne', Real.log_prod (fun i _ => (pow_pos (hmp i) _).ne'), Real.log_pow, Real.log_pow]
  have h1 : ∀ i, (m i : ℝ) * Real.log (N / r) + m i - N / r ≤ Real.log ((m i : ℝ) ^ m i) := by
    intro i
    rw [Real.log_pow]
    have hc : (0:ℝ) < N / r := by positivity
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < N / r / m i from div_pos hc (hmp i))
    rw [Real.log_div hc.ne' (hmp i).ne'] at this
    have h2 := mul_le_mul_of_nonneg_left this (hmp i).le
    have h3 : (m i : ℝ) * (N / r / m i - 1) = N / r - m i := by have := (hmp i).ne'; field_simp
    rw [h3] at h2
    linarith
  have h4 := sum_le_sum (s := univ) fun i _ => h1 i
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 : ∑ i, (m i : ℝ) = N := by rw [hN]; push_cast; rfl
  rw [h5, Real.log_div hN0.ne' hr0.ne'] at h4
  have h6 : (r:ℝ) * (N / r) = N := by field_simp
  rw [h6] at h4
  linarith

lemma sup_A (hr : 2 ≤ r) (m : Fin r → ℕ) (hN : 1 ≤ ∑ i, m i) (hb : ∀ i, ∑ i, m i ≤ 2 * r * m i) :
    pp m ≤ Real.exp 1 * sq r ^ r / sq (∑ i, m i) ^ (r - 1) := by
  set N := ∑ i, m i with hNd
  have hr0 : 0 < r := by omega
  have hm : ∀ i, 1 ≤ m i := by
    intro i
    by_contra hc
    have : m i = 0 := by omega
    have := hb i
    rw [‹m i = 0›] at this; omega
  have hmp : ∀ i, (0:ℝ) < m i := fun i => by exact_mod_cast hm i
  have hE := Real.exp_pos 1
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hrr : (0:ℝ) < r := by exact_mod_cast hr0
  have hsN := sq_pos N hN
  have hsr := sq_pos r hr0
  rw [pp_eq hr0, ← hNd]
  have hfl : ∏ i, (sq N / sq r * (m i / Real.exp 1) ^ m i) ≤ ∏ i, ((m i).factorial : ℝ) := by
    refine prod_le_prod (fun i _ => by have := hmp i; positivity) fun i _ => ?_
    refine le_trans ?_ (fac_lower (m i) (hm i))
    refine mul_le_mul_of_nonneg_right ?_ (by have := hmp i; positivity)
    rw [div_le_iff₀ hsr]
    unfold sq
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have := hb i
    have h2 : (N:ℝ) ≤ 2 * r * m i := by exact_mod_cast this
    push_cast; linarith
  have hprod : ∏ i, (sq N / sq r * ((m i : ℝ) / Real.exp 1) ^ m i) = (sq N / sq r) ^ r * ((∏ i, (m i : ℝ) ^ m i) / Real.exp 1 ^ N) := by
    rw [prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simp_rw [div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum]
  rw [hprod] at hfl
  have hls := logsum hr0 m hm
  rw [← hNd] at hls
  set Pm := ∏ i, (m i : ℝ) ^ m i with hPm
  have hPm0 : 0 < Pm := prod_pos fun i _ => pow_pos (hmp i) _
  have hfu := fac_upper N hN
  have hden : 0 < (r:ℝ) ^ N * ((sq N / sq r) ^ r * (Pm / Real.exp 1 ^ N)) := by positivity
  calc (N.factorial : ℝ) / ((r:ℝ) ^ N * ∏ i, ((m i).factorial : ℝ)) ≤ (Real.exp 1 * sq N * (N / Real.exp 1) ^ N) / ((r:ℝ) ^ N * ((sq N / sq r) ^ r * (Pm / Real.exp 1 ^ N))) := by
        refine div_le_div₀ (by positivity) hfu hden ?_
        exact mul_le_mul_of_nonneg_left hfl (by positivity)
    _ = Real.exp 1 * sq r ^ r * sq N / sq N ^ r * ((N:ℝ) ^ N / ((r:ℝ) ^ N * Pm)) := by
        rw [div_pow, div_pow]; field_simp
    _ ≤ Real.exp 1 * sq r ^ r * sq N / sq N ^ r * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]; exact hls
    _ = _ := by
        obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
        rw [Nat.add_sub_cancel, mul_one, pow_succ (sq N) t]; field_simp

lemma pow_bdd (j : ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n:ℝ) ^ j * ρ ^ n ≤ C := by
  obtain ⟨C, hC⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one j (by rwa [abs_of_nonneg h0])).bddAbove_range
  refine ⟨max 1 C, le_max_left _ _, fun n => le_trans (hC ⟨n, rfl⟩) (le_max_right _ _)⟩

lemma sup_B (hr : 2 ≤ r) : ∃ C : ℝ, 1 ≤ C ∧ ∀ m : Fin r → ℕ, 1 ≤ ∑ i, m i → (∃ i, 2 * r * m i < ∑ i, m i) → pp m ≤ C / sq (∑ i, m i) ^ (r - 1) := by
  have hr0 : 0 < r := by omega
  have hrr : (0:ℝ) < r := by exact_mod_cast hr0
  set ρ : ℝ := 2 * Real.exp (-1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  obtain ⟨C, hC1, hC⟩ := pow_bdd ((r - 1) * r) ρ hρ0.le hρ1
  refine ⟨C, hC1, fun m hN ⟨i, hi⟩ => ?_⟩
  set N := ∑ i, m i with hNd
  have hsN := sq_pos N hN
  have hw := wpow (R := ℝ) (fun j : Fin r => if j = i then 1 / 2 else 1) N
  have hsum : ∑ j : Fin r, (if j = i then (1:ℝ) / 2 else 1) = r - 1 / 2 := by
    have : ∀ j : Fin r, (if j = i then (1:ℝ) / 2 else 1) = 1 - if j = i then 1 / 2 else 0 := by intro j; split_ifs <;> norm_num
    simp_rw [this]
    rw [sum_sub_distrib]; simp
  have hterm : ((WS m).card : ℝ) * (1 / 2) ^ m i ≤ (r - 1 / 2) ^ N := by
    rw [← hsum, hw]
    have hone : ∏ j : Fin r, (if j = i then (1:ℝ) / 2 else 1) ^ m j = (1 / 2) ^ m i := by
      rw [prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [← hone]
    refine single_le_sum (f := fun k : Fin r → ℕ => ((WS k).card : ℝ) * ∏ j : Fin r, (if j = i then (1:ℝ) / 2 else 1) ^ k j) (fun k _ => ?_) ((mem_lev N m).2 rfl)
    refine mul_nonneg (by positivity) (prod_nonneg fun j _ => ?_)
    split_ifs <;> positivity
  have hp : pp m ≤ (1 - 1 / (2 * r)) ^ N * 2 ^ m i := by
    unfold pp
    rw [← hNd, div_le_iff₀ (by positivity)]
    have e : (1 - 1 / (2 * (r:ℝ))) ^ N * 2 ^ m i * (r:ℝ) ^ N = (r - 1 / 2) ^ N * 2 ^ m i := by
      have : (r:ℝ) - 1 / 2 = (1 - 1 / (2 * r)) * r := by field_simp
      rw [this, mul_pow]; ring
    rw [e]
    calc ((WS m).card : ℝ) = ((WS m).card : ℝ) * (1 / 2) ^ m i * 2 ^ m i := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hterm (by positivity)
  have hx0 : (0:ℝ) ≤ 1 - 1 / (2 * r) := by
    have : 1 / (2 * (r:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; have : (2:ℝ) ≤ r := (by exact_mod_cast hr); linarith
    linarith
  have hx1 : (1 - 1 / (2 * (r:ℝ))) ^ (2 * r) ≤ Real.exp (-1) := by
    have h1 := Real.add_one_le_exp (-(1 / (2 * (r:ℝ))))
    calc (1 - 1 / (2 * (r:ℝ))) ^ (2 * r) ≤ Real.exp (-(1 / (2 * (r:ℝ)))) ^ (2 * r) := pow_le_pow_left₀ hx0 (by linarith) _
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have hpp0 : 0 ≤ pp m := by unfold pp; positivity
  have hpow : pp m ^ (2 * r) ≤ ρ ^ N := by
    calc pp m ^ (2 * r) ≤ ((1 - 1 / (2 * (r:ℝ))) ^ N * 2 ^ m i) ^ (2 * r) := pow_le_pow_left₀ hpp0 hp _
      _ = ((1 - 1 / (2 * (r:ℝ))) ^ (2 * r)) ^ N * 2 ^ (2 * r * m i) := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ Real.exp (-1) ^ N * 2 ^ N := mul_le_mul (pow_le_pow_left₀ (by positivity) hx1 _) (pow_le_pow_right₀ (by norm_num) hi.le) (by positivity) (by positivity)
      _ = ρ ^ N := by rw [hρ, mul_pow]; ring
  refine (pow_le_pow_iff_left₀ hpp0 (by positivity) (by omega : 2 * r ≠ 0)).1 (hpow.trans ?_)
  rw [div_pow, le_div_iff₀ (by positivity)]
  have e : (sq N ^ (r - 1)) ^ (2 * r) = (N:ℝ) ^ ((r - 1) * r) := by
    rw [← pow_mul, show (r - 1) * (2 * r) = 2 * ((r - 1) * r) by ring, pow_mul, pow_two, sq_sq]
  rw [e, mul_comm]
  refine (hC N).trans ?_
  calc C = C ^ 1 := (pow_one C).symm
    _ ≤ _ := pow_le_pow_right₀ hC1 (by omega)

lemma sup (hr : 2 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ m : Fin r → ℕ, 1 ≤ ∑ i, m i → pp m ≤ C / sq (∑ i, m i) ^ (r - 1) := by
  obtain ⟨C, hC1, hC⟩ := sup_B hr
  have hsr := sq_pos r (by omega)
  refine ⟨C + Real.exp 1 * sq r ^ r, by positivity, fun m hN => ?_⟩
  have hsN := sq_pos _ hN
  by_cases h : ∃ i, 2 * r * m i < ∑ i, m i
  · refine (hC m hN h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ Real.exp 1 * sq r ^ r := by positivity
    linarith
  · push Not at h
    refine (sup_A hr m hN h).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith

/-! ### total mass of good words -/

lemma BL_rec (hr : 0 < r) (n : ℕ) : (n:ℝ) * BL r n = ∑ l ∈ Icc 1 n, PL r l * BL r (n - l) := by
  classical
  unfold BL PL
  rw [mul_sum]
  have h1 : ∀ m ∈ (lev n : Finset (Fin r → ℕ)), (n:ℝ) * be m = ∑ a ∈ (Iic m).filter (fun a => a ≠ 0), pz a * be (m - a) := by
    intro m hm
    rw [mem_lev] at hm
    rw [← rec_be hr, hm]
  rw [sum_congr rfl h1]
  simp_rw [sum_mul_sum]
  simp_rw [← sum_product']
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨∑ i, x.2 i, (x.2, x.1 - x.2)⟩) (fun y => ⟨y.2.1 + y.2.2, y.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, a⟩ h
    rw [mem_sigma, mem_filter, mem_Iic, mem_lev] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only at h1 h2 h3
    have hsum : ∑ i, a i + ∑ i, (m - a) i = n := by
      rw [← h1, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; exact Nat.add_sub_cancel' (h2 i)
    have hpos : 1 ≤ ∑ i, a i := by
      by_contra hc
      have h0 : ∑ i, a i = 0 := by omega
      apply h3; funext i
      exact (sum_eq_zero_iff.1 h0) i (mem_univ i)
    rw [mem_sigma, mem_Icc, mem_product, mem_lev, mem_lev]
    simp only
    exact ⟨⟨hpos, by omega⟩, by trivial, by omega⟩
  · rintro ⟨l, a, c⟩ h
    rw [mem_sigma, mem_Icc, mem_product, mem_lev, mem_lev] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    simp only at h1 h2 h3 h4
    rw [mem_sigma, mem_filter, mem_Iic, mem_lev]
    simp only
    refine ⟨?_, le_self_add, ?_⟩
    · simp only [Pi.add_apply]; rw [sum_add_distrib, h3, h4]; omega
    · rintro rfl; simp at h3; omega
  · rintro ⟨m, a⟩ h
    rw [mem_sigma, mem_filter, mem_Iic] at h
    simp only
    rw [add_tsub_cancel_of_le h.2.1]
  · rintro ⟨l, a, c⟩ h
    rw [mem_sigma, mem_Icc, mem_product, mem_lev, mem_lev] at h
    simp only
    rw [add_tsub_cancel_left, h.2.1]
  · rintro ⟨m, a⟩ _; rfl

lemma BL_nonneg (n : ℕ) : 0 ≤ BL r n := sum_nonneg fun m _ => be_nonneg m
lemma PL_nonneg (n : ℕ) : 0 ≤ PL r n := sum_nonneg fun m _ => pz_nonneg m

lemma conv_aux (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (M : ℕ) :
    ∑ x ∈ (range (M + 1)).sigma (fun n => Icc 1 n), f x.2 * g (x.1 - x.2) ≤ ∑ x ∈ Icc 1 M ×ˢ range (M + 1), f x.1 * g x.2 := by
  classical
  have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ => (x.2, x.1 - x.2)) ((range (M + 1)).sigma (fun n => Icc 1 n) : Finset _) := by
    rintro ⟨n, l⟩ h ⟨n', l'⟩ h' e
    rw [mem_coe, mem_sigma, mem_Icc] at h h'
    simp only [Prod.mk.injEq] at e h h'
    obtain ⟨rfl, e2⟩ := e
    have : n = n' := by omega
    subst this; rfl
  have h1 : ∑ x ∈ (range (M + 1)).sigma (fun n => Icc 1 n), f x.2 * g (x.1 - x.2) = ∑ y ∈ ((range (M + 1)).sigma (fun n => Icc 1 n)).image (fun x : (_ : ℕ) × ℕ => (x.2, x.1 - x.2)), f y.1 * g y.2 := by
    rw [sum_image hinj]
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => mul_nonneg (hf _) (hg _)
  intro y hy
  rw [mem_image] at hy
  obtain ⟨⟨n, l⟩, h, rfl⟩ := hy
  rw [mem_sigma, mem_range, mem_Icc] at h
  rw [mem_product, mem_Icc, mem_range]
  simp only at h ⊢
  omega

lemma BL_sum (hr : 2 ≤ r) : ∃ B : ℝ, 0 < B ∧ ∀ M, ∑ n ∈ range (M + 1), BL r n ≤ B := by
  obtain ⟨C, hC0, hC⟩ := PL_bound hr
  have hs : Summable (fun n : ℕ => C * (1 / (n:ℝ) ^ ((3:ℝ) / 2))) := (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left C
  set Q0 := ∑' n : ℕ, C * (1 / (n:ℝ) ^ ((3:ℝ) / 2)) with hQ0
  refine ⟨Real.exp Q0 * (BL r 0 + 1), by have := BL_nonneg (r := r) 0; positivity, fun M => ?_⟩
  set T : ℝ → ℝ := fun x => ∑ n ∈ range (M + 1), BL r n * x ^ n with hT
  set Q : ℝ → ℝ := fun x => ∑ l ∈ Icc 1 M, PL r l / l * x ^ l with hQ
  set T' : ℝ → ℝ := fun x => ∑ n ∈ range (M + 1), BL r n * (n * x ^ (n - 1)) with hT'
  set Q' : ℝ → ℝ := fun x => ∑ l ∈ Icc 1 M, PL r l / l * (l * x ^ (l - 1)) with hQ'
  have dT : ∀ x, HasDerivAt T (T' x) x := fun x => HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n x).const_mul _
  have dQ : ∀ x, HasDerivAt Q (Q' x) x := fun x => HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow n x).const_mul _
  have hle : ∀ x, 0 ≤ x → T' x ≤ Q' x * T x := by
    intro x hx
    have e1 : T' x = ∑ n ∈ range (M + 1), ∑ l ∈ Icc 1 n, (PL r l * x ^ (l - 1)) * (BL r (n - l) * x ^ (n - l)) := by
      refine sum_congr rfl fun n _ => ?_
      have := BL_rec (r := r) (by omega) n
      rw [show BL r n * (n * x ^ (n - 1)) = (n * BL r n) * x ^ (n - 1) by ring, this, sum_mul]
      refine sum_congr rfl fun l hl => ?_
      rw [mem_Icc] at hl
      rw [show n - 1 = (l - 1) + (n - l) by omega, pow_add]; ring
    have e2 : Q' x = ∑ l ∈ Icc 1 M, PL r l * x ^ (l - 1) := by
      refine sum_congr rfl fun l hl => ?_
      rw [mem_Icc] at hl
      have : (l:ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
      field_simp
    rw [e1, e2, hT]
    simp only
    rw [sum_mul_sum, ← sum_product', sum_sigma']
    exact conv_aux (fun l => PL r l * x ^ (l - 1)) (fun j => BL r j * x ^ j) (fun l => mul_nonneg (PL_nonneg l) (by positivity)) (fun l => mul_nonneg (BL_nonneg l) (by positivity)) M
  have hanti : AntitoneOn (fun x => T x * Real.exp (-Q x)) (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => T' x * Real.exp (-Q x) + T x * (Real.exp (-Q x) * -Q' x)) (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun x _ => (((dT x).continuousAt).mul ((dQ x).continuousAt.neg.rexp)).continuousWithinAt
    · exact fun x _ => ((dT x).mul ((dQ x).neg.exp)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 := hle x hx.1.le
      have h2 := Real.exp_pos (-Q x)
      nlinarith
  have h01 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only at h01
  have hT1 : T 1 = ∑ n ∈ range (M + 1), BL r n := by simp [hT]
  have hT0 : T 0 = BL r 0 := by
    simp only [hT]
    rw [sum_eq_single 0]
    · simp
    · intro n _ hn; simp [hn]
    · simp
  have hQz : Q 0 = 0 := by
    simp only [hQ]
    refine sum_eq_zero fun l hl => ?_
    rw [mem_Icc] at hl
    rw [zero_pow (by omega), mul_zero]
  have hQ1 : Q 1 ≤ Q0 := by
    simp only [hQ, one_pow, mul_one]
    refine le_trans (sum_le_sum fun l hl => ?_) (hs.sum_le_tsum (Icc 1 M) fun n _ => by positivity)
    rw [mem_Icc] at hl
    have hl0 : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have h1 := hC l hl.1
    rw [div_le_iff₀ hl0]
    refine h1.trans (le_of_eq ?_)
    rw [show (3:ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hl0, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp
  rw [hT0, hQz, neg_zero, Real.exp_zero, mul_one, hT1, Real.exp_neg] at h01
  rw [mul_inv_le_iff₀ (Real.exp_pos _)] at h01
  have hB0 := BL_nonneg (r := r) 0
  have h2 : Real.exp (Q 1) ≤ Real.exp Q0 := Real.exp_le_exp.2 hQ1
  have := Real.exp_pos Q0
  nlinarith

/-! ### summability and the local bound -/

lemma finset_lev (u : Finset (Fin r → ℕ)) : ∃ M, ∀ m ∈ u, ∑ i, m i ≤ M := ⟨u.sup (fun m => ∑ i, m i), fun m hm => le_sup (f := fun m : Fin r → ℕ => ∑ i, m i) hm⟩

lemma fiber_sum (F : (Fin r → ℕ) → ℝ) (hF : ∀ m, 0 ≤ F m) (u : Finset (Fin r → ℕ)) (S : Finset ℕ) (hu : ∀ m ∈ u, ∑ i, m i ∈ S) :
    ∑ m ∈ u, F m ≤ ∑ n ∈ S, ∑ m ∈ lev n, F m := by
  classical
  rw [← sum_fiberwise_of_maps_to hu]
  refine sum_le_sum fun n _ => sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => hF m
  intro m hm
  rw [mem_filter] at hm
  rw [mem_lev]; exact hm.2

lemma be_fin (hr : 2 ≤ r) : ∃ B : ℝ, 0 < B ∧ ∀ u : Finset (Fin r → ℕ), ∑ m ∈ u, be m ≤ B := by
  obtain ⟨B, hB0, hB⟩ := BL_sum hr
  refine ⟨B, hB0, fun u => ?_⟩
  obtain ⟨M, hM⟩ := finset_lev u
  exact (fiber_sum be be_nonneg u (range (M + 1)) fun m hm => mem_range.2 (by have := hM m hm; omega)).trans (hB M)

lemma be_summable (hr : 2 ≤ r) : Summable (be : (Fin r → ℕ) → ℝ) := by
  obtain ⟨B, _, hB⟩ := be_fin hr
  exact summable_of_sum_le be_nonneg hB

lemma sum_inv_sqrt (N : ℕ) : ∑ l ∈ Icc 1 N, 1 / sq l ≤ 2 * sq N := by
  induction N with
  | zero => simp [sq]
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h1 := sq_pos (N + 1) (by omega)
    have h0 : 0 ≤ sq N := Real.sqrt_nonneg _
    have e1 := sq_sq (N + 1)
    have e0 := sq_sq N
    push_cast at e1
    have : 1 / sq (N + 1) ≤ 2 * sq (N + 1) - 2 * sq N := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (sq (N + 1) - sq N)]
    linarith

lemma pz_small (hr : 2 ≤ r) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (u : Finset (Fin r → ℕ)), (∀ a ∈ u, a ≠ 0 ∧ ∑ i, a i ≤ N) → ∑ a ∈ u, pz a ≤ C * sq N := by
  obtain ⟨C, hC0, hC⟩ := PL_bound hr
  refine ⟨2 * C, by positivity, fun N u hu => ?_⟩
  have h1 := fiber_sum pz pz_nonneg u (Icc 1 N) fun a ha => by
    obtain ⟨h2, h3⟩ := hu a ha
    rw [mem_Icc]
    refine ⟨?_, h3⟩
    by_contra hc
    apply h2; funext i
    exact (sum_eq_zero_iff.1 (by omega : ∑ i, a i = 0)) i (mem_univ i)
  refine h1.trans ?_
  calc _ ≤ ∑ l ∈ Icc 1 N, C * (1 / sq l) := sum_le_sum fun l hl => by
        rw [mem_Icc] at hl
        refine (hC l hl.1).trans (le_of_eq ?_)
        unfold sq; ring
    _ = C * ∑ l ∈ Icc 1 N, 1 / sq l := by rw [mul_sum]
    _ ≤ C * (2 * sq N) := mul_le_mul_of_nonneg_left (sum_inv_sqrt N) hC0.le
    _ = _ := by ring

lemma sq_half (N n : ℕ) (hn : 1 ≤ n) (h : N ≤ 2 * n) (hN : 1 ≤ N) (j : ℕ) : 1 / sq n ^ j ≤ 2 ^ j / sq N ^ j := by
  have h1 := sq_pos n hn
  have h2 := sq_pos N hN
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
  refine pow_le_pow_left₀ h2.le ?_ j
  have : sq N ≤ sq (4 * n) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N ≤ 4 * n))
  refine this.trans (le_of_eq ?_)
  unfold sq
  push_cast
  rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma be_round (hr : 2 ≤ r) (t : ℕ) (ht : t ≤ 1) (E : ℝ) (hE : 0 < E) (h : ∀ m : Fin r → ℕ, 1 ≤ ∑ i, m i → be m ≤ E / sq (∑ i, m i) ^ (r - 1 + t)) :
    ∃ E' : ℝ, 0 < E' ∧ ∀ m : Fin r → ℕ, 1 ≤ ∑ i, m i → be m ≤ E' / sq (∑ i, m i) ^ (r - 1 + (t + 1)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := sup hr
  obtain ⟨B, hB0, hB⟩ := be_fin hr
  obtain ⟨D, hD0, hD⟩ := pz_small hr
  refine ⟨C * 2 ^ (r - 1) * B + E * 2 ^ (r - 1 + t) * D, by positivity, fun m hN => ?_⟩
  set N := ∑ i, m i with hNd
  have hsN := sq_pos N hN
  have hs1 := sq_one N hN
  have hrec := rec_be (by omega) m
  rw [← hNd] at hrec
  set U := (Iic m).filter (fun a => a ≠ 0) with hU
  have hsub : ∀ a ∈ U, ∑ i, a i + ∑ i, (m - a) i = N := by
    intro a ha
    rw [hU, mem_filter, mem_Iic] at ha
    rw [hNd, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; exact Nat.add_sub_cancel' (ha.1 i)
  have hbig : ∑ a ∈ U.filter (fun a => N ≤ 2 * ∑ i, a i), pz a * be (m - a) ≤ C * 2 ^ (r - 1) * B / sq N ^ (r - 1) := by
    calc _ ≤ ∑ a ∈ U.filter (fun a => N ≤ 2 * ∑ i, a i), C * (2 ^ (r - 1) / sq N ^ (r - 1)) * be (m - a) := by
          refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ (be_nonneg _)
          rw [mem_filter] at ha
          have h1 : 1 ≤ ∑ i, a i := by omega
          refine ((pz_le a).trans (hC a h1)).trans ?_
          have := sq_half N _ h1 ha.2 hN (r - 1)
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left this hC0.le
      _ = C * (2 ^ (r - 1) / sq N ^ (r - 1)) * ∑ a ∈ U.filter (fun a => N ≤ 2 * ∑ i, a i), be (m - a) := by rw [mul_sum]
      _ ≤ C * (2 ^ (r - 1) / sq N ^ (r - 1)) * B := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sum_image (s := U.filter (fun a => N ≤ 2 * ∑ i, a i)) (g := fun a => m - a) (f := be) ?_]
          · exact hB _
          · intro a ha c hc hac
            rw [mem_coe, mem_filter, hU, mem_filter, mem_Iic] at ha hc
            funext i
            have := congrFun hac i
            simp only [Pi.sub_apply] at this
            have h1 : a i ≤ m i := ha.1.1 i
            have h2 : c i ≤ m i := hc.1.1 i
            omega
      _ = _ := by ring
  have hsmall : ∑ a ∈ U.filter (fun a => ¬ N ≤ 2 * ∑ i, a i), pz a * be (m - a) ≤ E * 2 ^ (r - 1 + t) * D * sq N / sq N ^ (r - 1 + t) := by
    calc _ ≤ ∑ a ∈ U.filter (fun a => ¬ N ≤ 2 * ∑ i, a i), pz a * (E * (2 ^ (r - 1 + t) / sq N ^ (r - 1 + t))) := by
          refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (pz_nonneg _)
          rw [mem_filter] at ha
          have h0 := hsub a ha.1
          have h1 : 1 ≤ ∑ i, (m - a) i := by omega
          refine (h _ h1).trans ?_
          have := sq_half N _ h1 (by omega) hN (r - 1 + t)
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left this hE.le
      _ = (∑ a ∈ U.filter (fun a => ¬ N ≤ 2 * ∑ i, a i), pz a) * (E * (2 ^ (r - 1 + t) / sq N ^ (r - 1 + t))) := by rw [sum_mul]
      _ ≤ (D * sq N) * (E * (2 ^ (r - 1 + t) / sq N ^ (r - 1 + t))) := by
          refine mul_le_mul_of_nonneg_right (hD N _ fun a ha => ?_) (by positivity)
          rw [mem_filter] at ha
          have h0 := hsub a ha.1
          rw [hU, mem_filter] at ha
          exact ⟨ha.1.2, by omega⟩
      _ = _ := by ring
  have htot : (N:ℝ) * be m ≤ C * 2 ^ (r - 1) * B / sq N ^ (r - 1) + E * 2 ^ (r - 1 + t) * D * sq N / sq N ^ (r - 1 + t) := by
    rw [hrec, ← sum_filter_add_sum_filter_not U (fun a => N ≤ 2 * ∑ i, a i)]
    exact add_le_add hbig hsmall
  rw [le_div_iff₀ (by positivity)]
  have e1 : sq N ^ (r - 1 + (t + 1)) = sq N ^ (r - 1) * sq N ^ (t + 1) := pow_add _ _ _
  have e2 : C * 2 ^ (r - 1) * B / sq N ^ (r - 1) * (sq N ^ (r - 1 + (t + 1))) ≤ C * 2 ^ (r - 1) * B * N := by
    rw [e1]
    have : sq N ^ (t + 1) ≤ N := by
      rw [← sq_sq N, ← pow_two]; exact pow_le_pow_right₀ hs1 (by omega)
    calc _ = C * 2 ^ (r - 1) * B * sq N ^ (t + 1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have e3 : E * 2 ^ (r - 1 + t) * D * sq N / sq N ^ (r - 1 + t) * (sq N ^ (r - 1 + (t + 1))) = E * 2 ^ (r - 1 + t) * D * N := by
    rw [← sq_sq N, ← add_assoc, pow_succ]; field_simp
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have h5 := mul_le_mul_of_nonneg_right htot (show 0 ≤ sq N ^ (r - 1 + (t + 1)) by positivity)
  rw [add_mul, e3] at h5
  have h6 : (N:ℝ) * (be m * sq N ^ (r - 1 + (t + 1))) ≤ N * (C * 2 ^ (r - 1) * B + E * 2 ^ (r - 1 + t) * D) := by linarith
  exact le_of_mul_le_mul_left h6 hN0

lemma be_local (hr : 2 ≤ r) : ∃ E : ℝ, 0 < E ∧ ∀ m : Fin r → ℕ, 1 ≤ ∑ i, m i → be m ≤ E / sq (∑ i, m i) ^ (r - 1 + 2) := by
  obtain ⟨C, hC0, hC⟩ := sup hr
  obtain ⟨E1, h1, h1'⟩ := be_round hr 0 (by omega) C hC0 fun m hm => by rw [add_zero]; exact ((be_le m).trans (pz_le m)).trans (hC m hm)
  exact be_round hr 1 le_rfl E1 h1 h1'

/-! ### the diagonal -/

def dg (r k : ℕ) : Fin r → ℕ := fun _ => k
lemma dg_sum (k : ℕ) : ∑ i, dg r k i = r * k := by simp [dg]

lemma HH_ct (l : List (Fin r)) : HH l = ∑ i, (ct l i : ℤ) * vv i := by
  induction l with
  | nil => simp [HH, ct]
  | cons a l ih =>
    have : ∀ i, (ct (a :: l) i : ℤ) = ct l i + if a = i then 1 else 0 := by
      intro i; unfold ct; rw [List.count_cons]; simp
    simp_rw [this, add_mul, sum_add_distrib]
    rw [← ih]
    unfold HH
    simp [add_comm]

lemma dg_zero (k : ℕ) : ∑ i : Fin r, ((dg r k i : ℕ) : ℤ) * vv i = 0 := by
  unfold dg
  rw [← mul_sum]
  have : ∑ i : Fin r, vv i = 0 := by
    unfold vv
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have h := Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℤ)) r
    have h2 : (∑ i ∈ range r, (i : ℤ)) * 2 = r * (r - 1) := by
      have := Finset.sum_range_id_mul_two r
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; simp
      · have h3 : ((∑ i ∈ range r, i : ℕ) : ℤ) * 2 = r * ((r - 1 : ℕ) : ℤ) := by exact_mod_cast this
        rw [Nat.cast_sub h0] at h3; push_cast at h3; exact h3
    rw [h]
    simp
    linarith
  rw [this, mul_zero]

lemma pz_eq (m : Fin r → ℕ) (h : ∑ i, (m i : ℤ) * vv i = 0) : pz m = pp m := by
  unfold pz pp
  congr 3
  ext l
  rw [mem_ZS, mem_WS]
  constructor
  · exact fun h' => h'.1
  · rintro h'; refine ⟨h', ?_⟩; rw [HH_ct, h']; exact h

lemma be_zero (m : Fin r → ℕ) (h : ∑ i, (m i : ℤ) * vv i ≠ 0) : be m = 0 := by
  unfold be
  have : GS m = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro l hl
    rw [mem_GS] at hl
    apply h; rw [← hl.1, ← HH_ct]; exact hl.2.2
  rw [this]; simp

lemma stir_lim : Tendsto Stirling.stirlingSeq atTop (𝓝 (Real.sqrt Real.pi)) := Stirling.tendsto_stirlingSeq_sqrt_pi

lemma fac_stir (n : ℕ) (h : 1 ≤ n) : (n.factorial : ℝ) = Stirling.stirlingSeq n * (Real.sqrt 2 * sq n) * (n / Real.exp 1) ^ n := by
  have hn : (0:ℝ) < n := by exact_mod_cast h
  unfold Stirling.stirlingSeq sq
  rw [Real.sqrt_mul (by norm_num)]
  have h1 : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h3 : 0 < ((n:ℝ) / Real.exp 1) ^ n := by positivity
  field_simp

noncomputable def Lc (r : ℕ) : ℝ := Real.sqrt Real.pi / Real.sqrt Real.pi ^ r * (Real.sqrt 2 * sq r / Real.sqrt 2 ^ r)
lemma Lc_pos (hr : 0 < r) : 0 < Lc r := by
  unfold Lc
  have := Real.pi_pos
  have := sq_pos r hr
  positivity

lemma diag_lim (hr : 0 < r) : Tendsto (fun k => pp (dg r k) * sq k ^ (r - 1)) atTop (𝓝 (Lc r)) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun k : ℕ => Stirling.stirlingSeq (r * k)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    stir_lim.comp (tendsto_id.const_mul_atTop' hr)
  have h2 := (h1.div (stir_lim.pow r) (by positivity)).mul_const (Real.sqrt 2 * sq r / Real.sqrt 2 ^ r)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hrk : 1 ≤ r * k := Nat.mul_pos hr hk
  have hsk := sq_pos k hk
  have hsr := sq_pos r hr
  have hE := Real.exp_pos 1
  have hS : 0 < Stirling.stirlingSeq k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos j
  rw [pp_eq hr, dg_sum]
  have e1 : ∏ i : Fin r, ((dg r k i).factorial : ℝ) = (k.factorial : ℝ) ^ r := by simp [dg]
  rw [e1, fac_stir (r * k) hrk, fac_stir k hk]
  have e2 : sq (r * k) = sq r * sq k := by unfold sq; push_cast; exact Real.sqrt_mul (by positivity) _
  rw [e2]
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have e3 : (((t + 1) * k : ℕ) : ℝ) / Real.exp 1 = ((t + 1 : ℕ) : ℝ) * (k / Real.exp 1) := by push_cast; ring
  rw [e3, mul_pow, Nat.add_sub_cancel, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm k (t + 1), pow_succ (sq k) t]
  have h9 : 0 < ((k:ℝ) / Real.exp 1) ^ ((t + 1) * k) := by positivity
  have h8 : (0:ℝ) < (((t + 1 : ℕ) : ℝ)) ^ ((t + 1) * k) := by positivity
  simp only [Pi.div_apply, Pi.pow_apply]
  generalize ((k:ℝ) / Real.exp 1) ^ ((t + 1) * k) = X at h9 ⊢
  generalize (((t + 1 : ℕ) : ℝ)) ^ ((t + 1) * k) = Y at h8 ⊢
  field_simp

lemma desc_lim (j : ℕ) : Tendsto (fun k : ℕ => (k.descFactorial j : ℝ) / (k:ℝ) ^ j) atTop (𝓝 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Tendsto (fun k : ℕ => 1 - (j:ℝ) / k) atTop (𝓝 (1 - 0)) := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_sub 1
    rw [sub_zero] at h1
    have h2 := h1.mul ih
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with k hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]
    field_simp

lemma ratio_lim (hr : 0 < r) (s : Fin r → ℕ) : Tendsto (fun k => pp (dg r k - s) / pp (dg r k)) atTop (𝓝 1) := by
  set n := ∑ i, s i with hn
  have h1 : Tendsto (fun k : ℕ => ∏ i, ((k.descFactorial (s i) : ℝ) / (k:ℝ) ^ s i)) atTop (𝓝 (∏ _i : Fin r, (1:ℝ))) :=
    tendsto_finsetProd _ fun i _ => desc_lim (s i)
  rw [prod_const_one] at h1
  have h2 : Tendsto (fun k : ℕ => ((r * k).descFactorial n : ℝ) / ((r * k : ℕ) : ℝ) ^ n) atTop (𝓝 1) := (desc_lim n).comp (tendsto_id.const_mul_atTop' hr)
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hsk : ∀ i, s i ≤ k := fun i => (single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (by omega)
  have hnk : n ≤ r * k := by nlinarith
  have hsum : ∑ i, (dg r k - s) i = r * k - n := by
    have : ∑ i, (dg r k - s) i + ∑ i, s i = r * k := by
      rw [← sum_add_distrib, ← dg_sum]
      exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; exact Nat.sub_add_cancel (hsk i)
    omega
  rw [pp_eq hr, pp_eq hr, hsum, dg_sum]
  have f1 : ∀ i, ((k - s i).factorial : ℝ) * (k.descFactorial (s i) : ℝ) = (k.factorial : ℝ) := fun i => by exact_mod_cast Nat.factorial_mul_descFactorial (hsk i)
  have f2 : ((r * k - n).factorial : ℝ) * ((r * k).descFactorial n : ℝ) = ((r * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_mul_descFactorial hnk
  have g1 : ∏ i, ((dg r k i).factorial : ℝ) = (∏ i, (((dg r k - s) i).factorial : ℝ)) * ∏ i, (k.descFactorial (s i) : ℝ) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [Pi.sub_apply]; exact (f1 i).symm
  rw [g1, ← f2]
  have g2 : (r:ℝ) ^ (r * k) = (r:ℝ) ^ (r * k - n) * (r:ℝ) ^ n := by rw [← pow_add]; congr 1; omega
  simp only [Pi.div_apply]
  rw [g2, prod_div_distrib, prod_pow_eq_pow_sum, ← hn]
  have p1 : (∏ i, (((dg r k - s) i).factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  have p2 : ((r * k - n).factorial : ℝ) ≠ 0 := by positivity
  have p3 : ((r * k).descFactorial n : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at f2; exact absurd f2.symm (by positivity)
  have p4 : (k:ℝ) ^ n ≠ 0 := by positivity
  have p5 : (r:ℝ) ^ (r * k - n) ≠ 0 := by positivity
  have p6 : (r:ℝ) ^ n ≠ 0 := by positivity
  push_cast
  rw [mul_pow]
  by_cases p7 : (∏ i, (k.descFactorial (s i) : ℝ)) = 0
  · exfalso
    rw [prod_eq_zero_iff] at p7
    obtain ⟨i, _, hi⟩ := p7
    have := f1 i
    rw [hi, mul_zero] at this
    exact absurd this.symm (by positivity)
  field_simp

/-! ### the main limit -/

noncomputable def BT (r : ℕ) : ℝ := ∑' m : Fin r → ℕ, be m

lemma BT_pos (hr : 2 ≤ r) : 0 < BT r := by
  have h0 : be (0 : Fin r → ℕ) = 1 := by
    unfold be
    have : GS (0 : Fin r → ℕ) = {[]} := by
      ext l
      rw [mem_GS, mem_singleton]
      constructor
      · rintro ⟨h, _⟩
        have := ct_sum l
        rw [h] at this; simp at this
        exact List.length_eq_zero_iff.1 (by omega)
      · rintro rfl
        exact ⟨by funext i; simp [ct], fun j => by simp [HH], rfl⟩
    rw [this]; simp
  have := (be_summable hr).le_tsum (0 : Fin r → ℕ) fun m _ => be_nonneg m
  rw [h0] at this
  unfold BT; linarith

theorem main_lim (hr : 2 ≤ r) : Tendsto (fun k : ℕ => ((r * k : ℕ) : ℝ) * be (dg r k) / pp (dg r k)) atTop (𝓝 (BT r)) := by
  classical
  have hr0 : 0 < r := by omega
  obtain ⟨C, hC0, hC⟩ := sup hr
  obtain ⟨E, hE0, hE⟩ := be_local hr
  obtain ⟨D, hD0, hD⟩ := pz_small hr
  have hL := Lc_pos hr0
  have hlow : ∀ᶠ k in atTop, Lc r / 2 / sq k ^ (r - 1) ≤ pp (dg r k) := by
    filter_upwards [(diag_lim hr0).eventually_const_le (show Lc r / 2 < Lc r by linarith), eventually_ge_atTop 1] with k h1 hk
    have := sq_pos k hk
    rw [div_le_iff₀ (by positivity)]; exact h1
  set F : ℕ → (Fin r → ℕ) → ℝ := fun k s => if s ≤ dg r k ∧ 2 * ∑ i, s i < r * k then be s * (pp (dg r k - s) / pp (dg r k)) else 0 with hF
  set K : ℝ := C * 2 ^ (r - 1) / (Lc r / 2) with hK
  have hK0 : 0 < K := by positivity
  have hdom : ∀ᶠ k in atTop, ∀ s, ‖F k s‖ ≤ K * be s := by
    filter_upwards [hlow, eventually_ge_atTop 1] with k h1 hk s
    have hb := be_nonneg s
    simp only [hF]
    split_ifs with h
    · have hpn : 0 ≤ pp (dg r k - s) := by unfold pp; positivity
      have hs0 := sq_pos k hk
      have hpos : 0 < pp (dg r k) := lt_of_lt_of_le (by positivity) h1
      rw [Real.norm_of_nonneg (mul_nonneg hb (div_nonneg hpn hpos.le)), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hb
      rw [div_le_iff₀ hpos]
      have hsum : ∑ i, (dg r k - s) i + ∑ i, s i = r * k := by
        rw [← sum_add_distrib, ← dg_sum]
        exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; exact Nat.sub_add_cancel (h.1 i)
      have hn1 : 1 ≤ ∑ i, (dg r k - s) i := by omega
      have h2 := hC _ hn1
      have h3 := sq_half k _ hn1 (by nlinarith) hk (r - 1)
      calc pp (dg r k - s) ≤ C * (1 / sq (∑ i, (dg r k - s) i) ^ (r - 1)) := by rw [mul_one_div]; exact h2
        _ ≤ C * (2 ^ (r - 1) / sq k ^ (r - 1)) := mul_le_mul_of_nonneg_left h3 hC0.le
        _ = K * (Lc r / 2 / sq k ^ (r - 1)) := by rw [hK]; field_simp
        _ ≤ K * pp (dg r k) := mul_le_mul_of_nonneg_left h1 hK0.le
    · rw [norm_zero]; positivity
  have hpt : ∀ s, Tendsto (fun k => F k s) atTop (𝓝 (be s)) := by
    intro s
    have h1 := (ratio_lim hr0 s).const_mul (be s)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * ∑ i, s i + 1)] with k hk
    simp only [hF]
    rw [if_pos]
    refine ⟨fun i => ?_, by nlinarith⟩
    have := single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp only [dg]; omega
  have hmain : Tendsto (fun k => ∑' s, F k s) atTop (𝓝 (BT r)) :=
    tendsto_tsum_of_dominated_convergence ((be_summable hr).mul_left K) hpt hdom
  -- the remainder
  set Rm : ℕ → ℝ := fun k => E * 2 ^ (r - 1 + 2) * D * sq r / (Lc r / 2) / sq k with hRm
  have hR0 : Tendsto Rm atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hbounds : ∀ᶠ k in atTop, ∑' s, F k s ≤ ((r * k : ℕ) : ℝ) * be (dg r k) / pp (dg r k) ∧ ((r * k : ℕ) : ℝ) * be (dg r k) / pp (dg r k) ≤ ∑' s, F k s + Rm k := by
    filter_upwards [hlow, eventually_ge_atTop 1] with k h1 hk
    have hs0 := sq_pos k hk
    have hpos : 0 < pp (dg r k) := lt_of_lt_of_le (by positivity) h1
    have hrk : 1 ≤ r * k := Nat.mul_pos hr0 hk
    have hrec := rec_be hr0 (dg r k)
    rw [dg_sum] at hrec
    -- reindex by s = dg - a
    have hre : ∑ a ∈ (Iic (dg r k)).filter (fun a => a ≠ 0), pz a * be (dg r k - a) = ∑ s ∈ (Iic (dg r k)).filter (fun s => s ≠ dg r k), be s * pp (dg r k - s) := by
      refine sum_nbij' (fun a => dg r k - a) (fun s => dg r k - s) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        rw [mem_filter, mem_Iic] at ha ⊢
        refine ⟨tsub_le_self, fun h => ha.2 ?_⟩
        funext i
        have h2 := congrFun h i
        have h3 : a i ≤ dg r k i := ha.1 i
        simp only [Pi.sub_apply, Pi.zero_apply] at h2 ⊢
        omega
      · intro a ha
        rw [mem_filter, mem_Iic] at ha ⊢
        refine ⟨tsub_le_self, fun h => ha.2 ?_⟩
        funext i
        have h2 := congrFun h i
        have h3 : a i ≤ dg r k i := ha.1 i
        simp only [Pi.sub_apply, Pi.zero_apply] at h2 ⊢
        omega
      · intro a ha
        rw [mem_filter, mem_Iic] at ha
        exact tsub_tsub_cancel_of_le ha.1
      · intro a ha
        rw [mem_filter, mem_Iic] at ha
        exact tsub_tsub_cancel_of_le ha.1
      · intro a ha
        rw [mem_filter, mem_Iic] at ha
        rw [tsub_tsub_cancel_of_le ha.1, mul_comm]
        by_cases hz : ∑ i, (((dg r k - a) i : ℕ) : ℤ) * vv i = 0
        · rw [pz_eq a]
          have h2 := dg_zero (r := r) k
          have h3 : ∑ i, ((dg r k i : ℕ) : ℤ) * vv i = ∑ i, (((dg r k - a) i : ℕ) : ℤ) * vv i + ∑ i, (a i : ℤ) * vv i := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [← add_mul, Pi.sub_apply, Nat.cast_sub (ha.1 i), sub_add_cancel]
          linarith
        · rw [be_zero _ hz, zero_mul, zero_mul]
    rw [hrec, hre]
    set V := (Iic (dg r k)).filter (fun s => s ≠ dg r k) with hV
    have hFs : ∑' s, F k s = (∑ s ∈ V.filter (fun s => 2 * ∑ i, s i < r * k), be s * pp (dg r k - s)) / pp (dg r k) := by
      rw [tsum_eq_sum (s := V.filter (fun s => 2 * ∑ i, s i < r * k)), sum_div]
      · refine sum_congr rfl fun s hs => ?_
        rw [mem_filter, hV, mem_filter, mem_Iic] at hs
        simp only [hF]
        rw [if_pos ⟨hs.1.1, hs.2⟩, mul_div_assoc]
      · intro s hs
        simp only [hF]
        rw [if_neg]
        rintro ⟨h2, h3⟩
        apply hs
        rw [mem_filter, hV, mem_filter, mem_Iic]
        refine ⟨⟨h2, ?_⟩, h3⟩
        rintro rfl
        rw [dg_sum] at h3; omega
    have hrest0 : 0 ≤ ∑ s ∈ V.filter (fun s => ¬ 2 * ∑ i, s i < r * k), be s * pp (dg r k - s) :=
      sum_nonneg fun s _ => mul_nonneg (be_nonneg _) (by unfold pp; positivity)
    have hsub : ∀ s ∈ V, ∑ i, (dg r k - s) i + ∑ i, s i = r * k := by
      intro s hs
      rw [hV, mem_filter, mem_Iic] at hs
      rw [← sum_add_distrib, ← dg_sum]
      exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; exact Nat.sub_add_cancel (hs.1 i)
    have hrest : (∑ s ∈ V.filter (fun s => ¬ 2 * ∑ i, s i < r * k), be s * pp (dg r k - s)) / pp (dg r k) ≤ Rm k := by
      have hb : ∑ s ∈ V.filter (fun s => ¬ 2 * ∑ i, s i < r * k), be s * pp (dg r k - s) ≤ (E * 2 ^ (r - 1 + 2) / sq k ^ (r - 1 + 2)) * (D * sq (r * k)) := by
        calc _ ≤ ∑ s ∈ V.filter (fun s => ¬ 2 * ∑ i, s i < r * k), (E * 2 ^ (r - 1 + 2) / sq k ^ (r - 1 + 2)) * pz (dg r k - s) := by
              refine sum_le_sum fun s hs => ?_
              rw [mem_filter] at hs
              have h0 := hsub s hs.1
              have hs1 : 1 ≤ ∑ i, s i := by omega
              by_cases hz : ∑ i, (s i : ℤ) * vv i = 0
              · have h2 := dg_zero (r := r) k
                have hle : s ≤ dg r k := by have := hs.1; rw [hV, mem_filter, mem_Iic] at this; exact this.1
                have h3 : ∑ i, ((dg r k i : ℕ) : ℤ) * vv i = ∑ i, (((dg r k - s) i : ℕ) : ℤ) * vv i + ∑ i, (s i : ℤ) * vv i := by
                  rw [← sum_add_distrib]
                  refine sum_congr rfl fun i _ => ?_
                  rw [← add_mul, Pi.sub_apply, Nat.cast_sub (hle i), sub_add_cancel]
                rw [pz_eq (dg r k - s) (by linarith)]
                refine mul_le_mul_of_nonneg_right ?_ (by unfold pp; positivity)
                refine (hE s hs1).trans ?_
                have := sq_half k _ hs1 (by nlinarith) hk (r - 1 + 2)
                rw [div_eq_mul_one_div, mul_div_assoc]
                exact mul_le_mul_of_nonneg_left this hE0.le
              · rw [be_zero s hz, zero_mul]
                exact mul_nonneg (by positivity) (pz_nonneg _)
          _ = (E * 2 ^ (r - 1 + 2) / sq k ^ (r - 1 + 2)) * ∑ s ∈ V.filter (fun s => ¬ 2 * ∑ i, s i < r * k), pz (dg r k - s) := by rw [mul_sum]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← sum_image (s := V.filter (fun s => ¬ 2 * ∑ i, s i < r * k)) (g := fun s => dg r k - s) (f := pz) ?_]
              · refine hD (r * k) _ fun a ha => ?_
                rw [mem_image] at ha
                obtain ⟨s, hs, rfl⟩ := ha
                rw [mem_filter] at hs
                have h0 := hsub s hs.1
                refine ⟨fun h => ?_, by omega⟩
                have h5 := hs.1
                rw [hV, mem_filter, mem_Iic] at h5
                apply h5.2; funext i
                have h2 := congrFun h i
                have h3 : s i ≤ dg r k i := h5.1 i
                simp only [Pi.sub_apply, Pi.zero_apply] at h2
                omega
              · intro a ha c hc hac
                rw [mem_coe, mem_filter, hV, mem_filter, mem_Iic] at ha hc
                funext i
                have := congrFun hac i
                simp only [Pi.sub_apply] at this
                have h1 : a i ≤ dg r k i := ha.1.1 i
                have h2 : c i ≤ dg r k i := hc.1.1 i
                omega
      rw [div_le_iff₀ hpos]
      refine hb.trans ?_
      have e2 : sq (r * k) = sq r * sq k := by unfold sq; push_cast; exact Real.sqrt_mul (by positivity) _
      have hsr := sq_pos r hr0
      calc (E * 2 ^ (r - 1 + 2) / sq k ^ (r - 1 + 2)) * (D * sq (r * k)) = Rm k * (Lc r / 2 / sq k ^ (r - 1)) := by
            rw [e2]; simp only [hRm]; rw [pow_add (sq k)]; field_simp
        _ ≤ Rm k * pp (dg r k) := mul_le_mul_of_nonneg_left h1 (by simp only [hRm]; positivity)
    have hall : (∑ s ∈ V, be s * pp (dg r k - s)) / pp (dg r k) = ∑' s, F k s + (∑ s ∈ V.filter (fun s => ¬ 2 * ∑ i, s i < r * k), be s * pp (dg r k - s)) / pp (dg r k) := by
      rw [hFs, ← add_div, sum_filter_add_sum_filter_not]
    rw [hall]
    have := div_nonneg hrest0 hpos.le
    constructor <;> linarith
  have hup := hmain.add hR0
  rw [add_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hup (hbounds.mono fun k h => h.1) (hbounds.mono fun k h => h.2)

/-! ### connection with the statement -/

lemma ct_ofFn (N : ℕ) (w : Fin N → Fin r) (i : Fin r) : ct (List.ofFn w) i = (univ.filter (fun t => w t = i)).card := by
  classical
  unfold ct
  rw [card_filter]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.sum_univ_succ, add_comm]
    simp

lemma HH_take (N : ℕ) (w : Fin N → Fin r) : ∀ j ≤ N, HH ((List.ofFn w).take j) = 2 * (OMA.S_oeis_a215561.prefixSum w j : ℤ) - j * (r + 1) := by
  intro j
  induction j with
  | zero => intro _; simp [HH, OMA.S_oeis_a215561.prefixSum]
  | succ j ih =>
    intro hj
    have hl : j < (List.ofFn w).length := by simp; omega
    rw [List.take_succ_eq_append_getElem hl, HH_append, ih (by omega)]
    have hps : OMA.S_oeis_a215561.prefixSum w (j + 1) = OMA.S_oeis_a215561.prefixSum w j + ((w ⟨j, by omega⟩ : ℕ) + 1) := by
      unfold OMA.S_oeis_a215561.prefixSum
      have : univ.filter (fun t : Fin N => t.val < j + 1) = insert ⟨j, by omega⟩ (univ.filter (fun t : Fin N => t.val < j)) := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [this, sum_insert (by simp), add_comm]
    rw [hps]
    simp only [HH, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.getElem_ofFn]
    unfold vv; push_cast; ring

lemma A_eq (k : ℕ) : OMA.S_oeis_a215561.A r k = (GS (dg r k)).card := by
  classical
  unfold OMA.S_oeis_a215561.A
  refine card_bij (fun w _ => List.ofFn w) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw
    obtain ⟨_, h1, h2⟩ := hw
    have hct : ct (List.ofFn w) = dg r k := by funext i; rw [ct_ofFn]; change _ = k; convert h1 i
    rw [mem_GS]
    refine ⟨hct, fun j => ?_, by rw [HH_ct, hct]; exact dg_zero k⟩
    by_cases hj : j ≤ r * k
    · rw [HH_take _ _ j hj]
      have := h2 j hj
      have h3 : (2 * (OMA.S_oeis_a215561.prefixSum w j : ℤ)) ≤ j * (r + 1) := by exact_mod_cast this
      linarith
    · rw [List.take_of_length_le (by simp; omega), HH_ct, hct, dg_zero]
  · intro w _ w' _ h; exact List.ofFn_injective h
  · intro l hl
    rw [mem_GS] at hl
    have hlen : l.length = r * k := by rw [← ct_sum, hl.1, dg_sum]
    obtain ⟨w, rfl⟩ : ∃ w : Fin (r * k) → Fin r, List.ofFn w = l := by
      have : l ∈ words (r * k) := (mem_words _ _).2 hlen
      unfold words at this
      rw [mem_image] at this
      obtain ⟨w, _, hw⟩ := this
      exact ⟨w, hw⟩
    refine ⟨w, ?_, rfl⟩
    rw [mem_filter]
    refine ⟨mem_univ _, fun i => ?_, fun j hj => ?_⟩
    · have := congrFun hl.1 i
      rw [ct_ofFn] at this
      change _ = k at this; convert this
    · have := hl.2.1 j
      rw [HH_take _ _ j hj] at this
      have h3 : (2 * (OMA.S_oeis_a215561.prefixSum w j : ℤ)) ≤ j * (r + 1) := by linarith
      exact_mod_cast h3
end LG

open LG Finset Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a215561.main := by
  intro r hr
  have hr2 : 2 ≤ r := hr
  have hr0 : 0 < r := by omega
  have hpi := Real.pi_pos
  have hrr : (0:ℝ) < r := by exact_mod_cast hr0
  have hL := Lc_pos hr0
  have hB := BT_pos hr2
  set π' : ℝ := Real.pi ^ (((r : ℝ) - 1) / 2) with hπ'
  have hπ0 : 0 < π' := by positivity
  refine ⟨BT r * Lc r / r * π', ?_⟩
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h := ((main_lim hr2).mul (diag_lim hr0)).mul_const (1 / (BT r * Lc r))
  have e1 : BT r * Lc r * (1 / (BT r * Lc r)) = 1 := by field_simp
  rw [e1] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1, (diag_lim hr0).eventually_const_lt hL] with k hk hpp
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hs := sq_pos k hk
  have hpp0 : pp (dg r k) ≠ 0 := by rintro h0; rw [h0, zero_mul] at hpp; exact lt_irrefl _ hpp
  have hA : (OMA.S_oeis_a215561.A r k : ℝ) = be (dg r k) * (r:ℝ) ^ (r * k) := by
    rw [A_eq]; unfold be
    rw [dg_sum]
    field_simp
  have hpow : (k:ℝ) ^ (((r : ℝ) + 1) / 2) = k * LG.sq k ^ (r - 1) := by
    have : ((r:ℝ) + 1) / 2 = 1 + 1 / 2 * ((r - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, Real.rpow_add hk0, Real.rpow_one, Real.rpow_mul hk0.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    rfl
  simp only [Pi.div_apply]
  rw [hA, hpow]
  push_cast
  field_simp
