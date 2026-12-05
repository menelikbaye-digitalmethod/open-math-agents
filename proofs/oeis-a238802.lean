import OMAStatements.S_oeis_a238802
import Mathlib

open Finset Filter Topology

namespace YT

/-! ### Young's lattice -/

abbrev Sh := ℕ → ℕ
def up (l : Sh) (i : ℕ) : Sh := fun t => if t = i then l t + 1 else l t
def dn (l : Sh) (i : ℕ) : Sh := fun t => if t = i then l t - 1 else l t
def Adm (l : Sh) (i : ℕ) : Prop := i = 0 ∨ l i < l (i - 1)
instance (l : Sh) : DecidablePred (Adm l) := fun i => by unfold Adm; infer_instance
def AddS (B : ℕ) (l : Sh) : Finset ℕ := (range B).filter (Adm l)
def RemS (B : ℕ) (l : Sh) : Finset ℕ := (range B).filter (fun j => l (j + 1) < l j)

lemma mem_Add (B : ℕ) (l : Sh) (i : ℕ) : i ∈ AddS B l ↔ i < B ∧ (i = 0 ∨ l i < l (i - 1)) := by
  unfold AddS; rw [mem_filter, mem_range]; rfl
lemma mem_Rem (B : ℕ) (l : Sh) (j : ℕ) : j ∈ RemS B l ↔ j < B ∧ l (j + 1) < l j := by
  unfold RemS; rw [mem_filter, mem_range]

/-- number of valid paths of length `m` from `l` using rows below `B` -/
def cnt (B : ℕ) : ℕ → Sh → ℕ
  | 0, _ => 1
  | m + 1, l => ∑ i ∈ AddS B l, cnt B m (up l i)

lemma up_dn (l : Sh) (i : ℕ) : dn (up l i) i = l := by
  funext t; simp only [dn, up]; split_ifs <;> omega
lemma dn_up (l : Sh) (i : ℕ) (h : 0 < l i) : up (dn l i) i = l := by
  funext t; simp only [dn, up]; split_ifs with h1
  · subst h1; omega
  · rfl
lemma comm_ud (l : Sh) (i j : ℕ) (h : i ≠ j) : dn (up l i) j = up (dn l j) i := by
  funext t; simp only [dn, up]
  split_ifs <;> first | omega | rfl

lemma up_anti (l : Sh) (hl : Antitone l) (i : ℕ) (hi : Adm l i) : Antitone (up l i) := by
  refine antitone_nat_of_succ_le fun t => ?_
  have h1 := hl (Nat.le_succ t)
  unfold up
  rcases hi with rfl | hi
  · split_ifs <;> simp_all <;> omega
  · split_ifs with h2 h3 h3
    · omega
    · rw [← h2, Nat.add_sub_cancel] at hi; rw [← h2] at *; simp only [Nat.succ_eq_add_one] at *; omega
    · simp only [Nat.succ_eq_add_one] at *; omega
    · exact h1
lemma dn_anti (l : Sh) (hl : Antitone l) (j : ℕ) (hj : l (j + 1) < l j) : Antitone (dn l j) := by
  refine antitone_nat_of_succ_le fun t => ?_
  have h1 := hl (Nat.le_succ t)
  simp only [Nat.succ_eq_add_one] at h1
  unfold dn
  split_ifs with h2 h3 h3
  · omega
  · omega
  · subst h3; omega
  · exact h1

lemma card_add (B : ℕ) (hB : 1 ≤ B) (l : Sh) (hl : l (B - 1) = 0) : (AddS B l).card = (RemS B l).card + 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hl
  have h1 : AddS (b + 1) l = insert 0 ((RemS (b + 1) l).image (fun j => j + 1)) := by
    ext i
    simp only [mem_Add, mem_Rem, mem_insert, mem_image]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · left; exact h2
      · by_cases h0 : i = 0
        · left; exact h0
        · right; refine ⟨i - 1, ⟨by omega, ?_⟩, by omega⟩
          rw [Nat.sub_add_cancel (by omega)]; exact h2
    · rintro (h | ⟨j, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨by omega, Or.inl h⟩
      · refine ⟨?_, Or.inr (by rw [Nat.add_sub_cancel]; exact h2)⟩
        by_contra hc
        have : j = b := by omega
        rw [this, hl] at h2; omega
  rw [h1, card_insert_of_notMem (by simp), card_image_of_injective _ (add_left_injective 1)]

lemma swap (B : ℕ) (hB : 1 ≤ B) (l : Sh) (hl : Antitone l) (hz : l (B - 1) = 0) (F : Sh → ℕ) :
    ∑ i ∈ AddS B l, ∑ j ∈ RemS B (up l i), F (dn (up l i) j) = ∑ j ∈ RemS B l, ∑ i ∈ AddS B (dn l j), F (up (dn l j) i) + F l := by
  classical
  have hL : ∀ i ∈ AddS B l, ∑ j ∈ RemS B (up l i), F (dn (up l i) j) = F l + ∑ j ∈ (RemS B (up l i)).erase i, F (dn (up l i) j) := by
    intro i hi
    have hmem : i ∈ RemS B (up l i) := by
      rw [mem_Add] at hi
      rw [mem_Rem]
      refine ⟨hi.1, ?_⟩
      unfold up
      rw [if_neg (by omega), if_pos rfl]
      have := hl (Nat.le_succ i)
      simp only [Nat.succ_eq_add_one] at this; omega
    rw [← add_sum_erase _ _ hmem, up_dn]
  have hR : ∀ j ∈ RemS B l, ∑ i ∈ AddS B (dn l j), F (up (dn l j) i) = F l + ∑ i ∈ (AddS B (dn l j)).erase j, F (up (dn l j) i) := by
    intro j hj
    rw [mem_Rem] at hj
    have hmem : j ∈ AddS B (dn l j) := by
      rw [mem_Add]
      refine ⟨hj.1, ?_⟩
      unfold dn
      by_cases h0 : j = 0
      · left; exact h0
      · right
        rw [if_pos rfl, if_neg (by omega)]
        have := hl (Nat.sub_le j 1)
        omega
    rw [← add_sum_erase _ _ hmem, dn_up _ _ (by omega)]
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_add B hB l hz, smul_eq_mul, smul_eq_mul]
  have hoff : ∑ i ∈ AddS B l, ∑ j ∈ (RemS B (up l i)).erase i, F (dn (up l i) j) = ∑ j ∈ RemS B l, ∑ i ∈ (AddS B (dn l j)).erase j, F (up (dn l j) i) := by
    refine (sum_comm' (s := AddS B l) (t := fun i => (RemS B (up l i)).erase i) (t' := RemS B l) (s' := fun j => (AddS B (dn l j)).erase j) (fun i j => ?_)).trans ?_
    · simp only [mem_Add, mem_Rem, mem_erase, up, dn]
      have h1 := hl (Nat.le_succ j)
      have h2 := hl (Nat.sub_le i 1)
      simp only [Nat.succ_eq_add_one] at h1
      by_cases hij : i = j
      · subst hij; simp
      · by_cases h3 : i = j + 1
        · subst h3
          simp only [if_true, Nat.add_sub_cancel, if_neg hij, if_neg (Ne.symm hij)]
          constructor
          · rintro ⟨⟨a1, a2⟩, a3, a4, a5⟩; exact ⟨⟨hij, a1, Or.inr (by omega)⟩, a4, by omega⟩
          · rintro ⟨⟨a1, a2, a3⟩, a4, a5⟩; exact ⟨⟨a2, Or.inr (by omega)⟩, Ne.symm hij, a4, by omega⟩
        · have e1 : (if j + 1 = i then l (j + 1) + 1 else l (j + 1)) = l (j + 1) := if_neg (by omega)
          have e2 : (if j = i then l j + 1 else l j) = l j := if_neg (Ne.symm hij)
          have e3 : (if i = j then l i - 1 else l i) = l i := if_neg hij
          by_cases h0 : i = 0
          · rw [e1, e2, e3]
            constructor
            · rintro ⟨⟨a1, a2⟩, a3, a4, a5⟩; exact ⟨⟨hij, a1, Or.inl h0⟩, a4, a5⟩
            · rintro ⟨⟨a1, a2, a3⟩, a4, a5⟩; exact ⟨⟨a2, Or.inl h0⟩, Ne.symm hij, a4, a5⟩
          · have e4 : (if i - 1 = j then l (i - 1) - 1 else l (i - 1)) = l (i - 1) := if_neg (by omega)
            rw [e1, e2, e3, e4]
            constructor
            · rintro ⟨⟨a1, a2⟩, a3, a4, a5⟩; exact ⟨⟨hij, a1, a2⟩, a4, a5⟩
            · rintro ⟨⟨a1, a2, a3⟩, a4, a5⟩; exact ⟨⟨a2, a3⟩, Ne.symm hij, a4, a5⟩
    · refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
      rw [mem_erase] at hi
      rw [comm_ud l i j hi.1]
  rw [hoff]; ring

/-- The branching recursion. -/
theorem branch (B : ℕ) (m : ℕ) : ∀ (c : ℕ) (l : Sh), Antitone l → l c = 0 → c + m + 1 ≤ B →
    cnt B (m + 1) l = cnt B m l + m * cnt B (m - 1) l + ∑ j ∈ RemS B l, cnt B m (dn l j) := by
  induction m with
  | zero =>
    intro c l hl hc hB
    have hz : l (B - 1) = 0 := by have := hl (show c ≤ B - 1 by omega); omega
    simp only [cnt, sum_const, smul_eq_mul, mul_one, zero_mul, add_zero]
    rw [card_add B (by omega) l hz]; ring
  | succ m ih =>
    intro c l hl hc hB
    have hz : l (B - 1) = 0 := by have := hl (show c ≤ B - 1 by omega); omega
    have hstep : ∀ i ∈ AddS B l, cnt B (m + 1) (up l i) = cnt B m (up l i) + m * cnt B (m - 1) (up l i) + ∑ j ∈ RemS B (up l i), cnt B m (dn (up l i) j) := by
      intro i hi
      rw [mem_Add] at hi
      refine ih (c + 1) (up l i) (up_anti l hl i hi.2) ?_ (by omega)
      have hc1 : l (c + 1) = 0 := by have := hl (Nat.le_succ c); simp only [Nat.succ_eq_add_one] at this; omega
      unfold up
      rw [if_neg, hc1]
      rintro rfl
      rcases hi.2 with h | h
      · omega
      · rw [Nat.add_sub_cancel, hc] at h; omega
    have e1 : cnt B (m + 1 + 1) l = ∑ i ∈ AddS B l, cnt B (m + 1) (up l i) := rfl
    rw [e1, sum_congr rfl hstep, sum_add_distrib, sum_add_distrib, ← mul_sum, swap B (by omega) l hl hz (cnt B m)]
    have e2 : ∑ i ∈ AddS B l, cnt B m (up l i) = cnt B (m + 1) l := rfl
    have e3 : m * ∑ i ∈ AddS B l, cnt B (m - 1) (up l i) = m * cnt B m l := by
      cases m with
      | zero => simp
      | succ m => rfl
    have e4 : ∑ j ∈ RemS B l, ∑ i ∈ AddS B (dn l j), cnt B m (up (dn l j) i) = ∑ j ∈ RemS B l, cnt B (m + 1) (dn l j) := rfl
    rw [e2, e3, e4, Nat.add_sub_cancel]; ring

def col (k : ℕ) : Sh := fun i => if i < k then 1 else 0
lemma col_anti (k : ℕ) : Antitone (col k) := by
  intro x y h; simp only [col]; split_ifs <;> omega
lemma col_rem (B k : ℕ) (h : k + 1 ≤ B) : RemS B (col (k + 1)) = {k} := by
  ext j
  rw [mem_Rem, mem_singleton]
  simp only [col]
  split_ifs <;> omega
lemma col_rem0 (B : ℕ) : RemS B (col 0) = ∅ := by
  unfold RemS col; simp
lemma col_dn (k : ℕ) : dn (col (k + 1)) k = col k := by
  funext t; simp only [dn, col]; split_ifs <;> omega

/-- involution numbers -/
def inv : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => inv (n + 1) + (n + 1) * inv n

lemma inv_rec (m : ℕ) : inv (m + 1) = inv m + m * inv (m - 1) := by
  cases m with
  | zero => simp [inv]
  | succ m => simp [inv]

def Bf (i m : ℕ) : ℕ := m.choose i * inv (m - i)

lemma Bf_zero (m : ℕ) : Bf 0 (m + 1) = Bf 0 m + m * Bf 0 (m - 1) := by
  unfold Bf; simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]; exact inv_rec m

lemma Bf_succ (i m : ℕ) : Bf (i + 1) (m + 1) = Bf (i + 1) m + m * Bf (i + 1) (m - 1) + Bf i m := by
  unfold Bf
  rw [Nat.choose_succ_succ', Nat.add_sub_add_right, add_mul]
  by_cases h : i + 1 ≤ m
  · obtain ⟨t, rfl⟩ : ∃ t, m = i + 1 + t := ⟨m - (i + 1), by omega⟩
    have e1 : inv (i + 1 + t - i) = inv t + t * inv (t - 1) := by
      rw [show i + 1 + t - i = t + 1 by omega]; exact inv_rec t
    have e2 : i + 1 + t - (i + 1) = t := by omega
    have e3 : i + 1 + t - 1 - (i + 1) = t - 1 := by omega
    have e4 : (i + 1 + t).choose (i + 1) * t = (i + 1 + t) * (i + 1 + t - 1).choose (i + 1) := by
      rw [show i + 1 + t - 1 = i + t by omega, show i + 1 + t = (i + t) + 1 by ring]
      have := Nat.choose_mul_succ_eq (i + t) (i + 1)
      rw [show i + t + 1 - (i + 1) = t by omega] at this
      rw [← this]; ring
    rw [e2, e3]
    have e5 : (i + 1 + t).choose (i + 1) * inv (i + 1 + t - i) = (i + 1 + t).choose (i + 1) * inv t + ((i + 1 + t).choose (i + 1) * t) * inv (t - 1) := by rw [e1]; ring
    rw [e5, e4]; ring
  · have h1 : m.choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (m - 1).choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2]; ring

theorem cnt_col (B : ℕ) (m : ℕ) : ∀ k, k + m ≤ B → cnt B m (col k) = ∑ i ∈ range (k + 1), Bf i m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hk
    rcases m with _ | m
    · have : ∀ i ∈ range (k + 1), Bf i 0 = if i = 0 then 1 else 0 := by
        intro i _
        unfold Bf
        rcases i with _ | i
        · simp [inv]
        · simp
      rw [sum_congr rfl this, sum_ite_eq', if_pos (by simp)]; rfl
    · rw [branch B m k (col k) (col_anti k) (by simp [col]) (by omega)]
      rw [ih m (by omega) k (by omega)]
      have h1 : m * cnt B (m - 1) (col k) = m * ∑ i ∈ range (k + 1), Bf i (m - 1) := by
        rcases m with _ | m
        · simp
        · rw [ih (m + 1 - 1) (by omega) k (by omega)]
      rw [h1]
      rcases k with _ | k
      · rw [col_rem0, sum_empty]
        simp only [zero_add, sum_range_one, add_zero]
        rw [Bf_zero]
      · rw [col_rem B k (by omega), sum_singleton, col_dn, ih m (by omega) k (by omega)]
        rw [sum_range_succ' (fun i => Bf i (m + 1)), sum_congr rfl fun i _ => Bf_succ i m, Bf_zero, sum_add_distrib, sum_add_distrib, ← mul_sum]
        rw [sum_range_succ' (fun i => Bf i m) (k + 1), sum_range_succ' (fun i => Bf i (m - 1)) (k + 1)]
        ring

/-! ### lists -/
def V : Sh → List ℕ → Prop
  | _, [] => True
  | l, i :: t => Adm l i ∧ V (up l i) t

def WL (B : ℕ) : ℕ → Sh → Finset (List ℕ)
  | 0, _ => {[]}
  | m + 1, l => (AddS B l).biUnion fun i => (WL B m (up l i)).image (List.cons i)

lemma mem_WL (B : ℕ) : ∀ (m : ℕ) (l : Sh) (t : List ℕ),
    t ∈ WL B m l ↔ t.length = m ∧ (∀ x ∈ t, x < B) ∧ V l t
  | 0, l, t => by
    cases t <;> simp [WL, V]
  | m + 1, l, t => by
    cases t with
    | nil => simp [WL]
    | cons i t =>
      simp only [WL, mem_biUnion, mem_image, mem_WL B m, mem_Add]
      constructor
      · rintro ⟨j, ⟨hj, hadm⟩, s, ⟨h1, h2, h3⟩, hs⟩
        have := List.cons.inj hs
        obtain ⟨rfl, rfl⟩ := this
        refine ⟨by simp [h1], ?_, hadm, h3⟩
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact hj
        · exact h2 x hx
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨i, ⟨h2 i (by simp), h3⟩, t, ⟨by simpa using h1, fun x hx => h2 x (by simp [hx]), h4⟩, rfl⟩

lemma card_WL (B m : ℕ) (l : Sh) : (WL B m l).card = cnt B m l := by
  induction m generalizing l with
  | zero => simp [WL, cnt]
  | succ m ih =>
    simp only [WL, cnt]
    rw [card_biUnion]
    · refine sum_congr rfl fun i _ => ?_
      rw [card_image_of_injective _ (List.cons_injective), ih]
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_image] at hx hx'
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, hb⟩ := hx'
      exact hij (List.cons.inj hb).1.symm

def shape (l : Sh) (t : List ℕ) : Sh := t.foldl up l

lemma shape_nil (l : Sh) : shape l [] = l := rfl
lemma shape_cons (l : Sh) (i : ℕ) (t : List ℕ) : shape l (i :: t) = shape (up l i) t := rfl
lemma shape_append (l : Sh) (t s : List ℕ) : shape l (t ++ s) = shape (shape l t) s := by
  simp [shape, List.foldl_append]

lemma shape_apply (l : Sh) (t : List ℕ) (r : ℕ) : shape l t r = l r + t.count r := by
  induction t generalizing l with
  | nil => simp [shape]
  | cons i t ih =>
    rw [shape_cons, ih]
    simp only [up, List.count_cons]
    by_cases h : r = i
    · subst h; simp; ring
    · simp [h, Ne.symm h]

lemma V_append (l : Sh) (t s : List ℕ) : V l (t ++ s) ↔ V l t ∧ V (shape l t) s := by
  induction t generalizing l with
  | nil => simp [V, shape]
  | cons i t ih =>
    simp only [List.cons_append, V, ih, shape_cons]
    tauto

lemma V_single (l : Sh) (y : ℕ) : V l [y] ↔ Adm l y := by simp [V]

lemma V_anti (l : Sh) (hl : Antitone l) (t : List ℕ) (h : V l t) : Antitone (shape l t) := by
  induction t generalizing l with
  | nil => exact hl
  | cons i t ih => exact ih _ (up_anti l hl i h.1) h.2

lemma anti_adm (l : Sh) (i : ℕ) (h : Antitone (up l i)) : Adm l i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · left; rfl
  · right
    have := h (show i - 1 ≤ i by omega)
    have e1 : up l i i = l i + 1 := by simp [up]
    have e2 : up l i (i - 1) = l (i - 1) := by simp only [up]; rw [if_neg (by omega)]
    omega

lemma col_adm (j : ℕ) : Adm (col j) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · left; rfl
  · right; simp only [col]; rw [if_neg (by omega), if_pos (by omega)]; omega

lemma up_col (j : ℕ) : up (col j) j = col (j + 1) := by
  funext t; simp only [up, col]; split_ifs <;> omega

lemma V_range (k : ℕ) : ∀ (j : ℕ) (t : List ℕ),
    V (col j) (((List.range k).map (j + ·)) ++ t) ↔ V (col (j + k)) t := by
  induction k with
  | zero => intro j t; simp
  | succ k ih =>
    intro j t
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append, V, add_zero, up_col]
    have : ((fun x => j + x) ∘ Nat.succ) = (fun x => (j + 1) + x) := by funext x; simp; omega
    rw [this, ih (j + 1) t, show j + 1 + k = j + (k + 1) by ring]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨col_adm j, h⟩

lemma final_range : ∀ (N : ℕ) (t : List ℕ), t.length = N → V (col 0) t →
    shape (col 0) t = col N → t = List.range N := by
  intro N
  induction N with
  | zero => intro t h _ _; simpa using h
  | succ N ih =>
    intro t hl hv hs
    rcases List.eq_nil_or_concat t with rfl | ⟨t0, y, rfl⟩
    · simp at hl
    rw [List.concat_eq_append] at hl hv hs ⊢
    have hl0 : t0.length = N := by simpa using hl
    rw [V_append] at hv
    have hanti : Antitone (shape (col 0) t0) := V_anti _ (col_anti 0) t0 hv.1
    have hadm : Adm (shape (col 0) t0) y := (V_single _ _).mp hv.2
    rw [shape_append, shape_cons, shape_nil] at hs
    set s := shape (col 0) t0 with hsdef
    have hpt : ∀ r, up s y r = col (N + 1) r := fun r => by rw [hs]
    have hy : y < N + 1 := by
      have := hpt y
      simp only [up, col] at this
      split_ifs at this <;> omega
    have hyN : y = N := by
      by_contra hne
      have h1 := hpt y
      have h2 := hpt (y + 1)
      simp only [up, col] at h1 h2
      have := hanti (show y ≤ y + 1 by omega)
      split_ifs at h1 h2 <;> omega
    subst hyN
    have hs2 : s = col y := by
      funext r
      have := hpt r
      simp only [up, col] at this ⊢
      split_ifs at this ⊢ <;> omega
    rw [ih t0 hl0 hv.1 hs2, List.range_succ]

lemma sum_count_le (F : Finset ℕ) : ∀ l : List ℕ, ∑ r ∈ F, l.count r ≤ l.length
  | [] => by simp
  | a :: l => by
    have ih := sum_count_le F l
    simp only [List.count_cons, sum_add_distrib, List.length_cons]
    have : ∑ r ∈ F, (if (a == r) = true then 1 else 0) ≤ 1 := by
      by_cases h : a ∈ F
      · rw [sum_eq_single a]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h'; exact absurd h h'
      · rw [sum_eq_zero]
        · omega
        · intro b hb; have : a ≠ b := fun e => h (e ▸ hb)
          simp [this]
    omega

lemma shape_col_of_adm (u : List ℕ) (hv : V (col 0) u) (hadm : Adm (shape (col 0) u) u.length) :
    shape (col 0) u = col u.length := by
  have hanti := V_anti _ (col_anti 0) u hv
  have hs : ∀ r, shape (col 0) u r = u.count r := fun r => by
    rw [shape_apply]; simp [col]
  rcases Nat.eq_zero_or_pos u.length with h0 | hpos
  · have : u = [] := List.length_eq_zero_iff.mp h0
    subst this; rfl
  · set i := u.length with hi
    have h1 : 1 ≤ u.count (i - 1) := by
      rcases hadm with h | h
      · omega
      · rw [hs, hs] at h; omega
    have h2 : ∀ r ∈ range i, 1 ≤ u.count r := by
      intro r hr
      rw [mem_range] at hr
      have := hanti (show r ≤ i - 1 by omega)
      rw [hs, hs] at this
      omega
    have h3 : ∑ r ∈ range i, u.count r ≤ i := sum_count_le _ u
    have h4 : ∑ r ∈ range i, (1 : ℕ) ≤ ∑ r ∈ range i, u.count r := sum_le_sum h2
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h4
    have h5 : ∀ r ∈ range i, u.count r = 1 := by
      have := (sum_eq_sum_iff_of_le (s := range i) (f := fun _ => 1) (g := fun r => u.count r) h2).mp
        (by simp only [sum_const, card_range, smul_eq_mul, mul_one]; omega)
      intro r hr; exact (this r hr).symm
    funext r
    rw [hs]
    simp only [col]
    by_cases hr : r < i
    · rw [if_pos hr]; exact h5 r (mem_range.mpr hr)
    · rw [if_neg hr]
      by_contra hne
      have hpos : 1 ≤ u.count r := by omega
      have := sum_count_le (insert r (range i)) u
      rw [sum_insert (by simpa using hr), sum_congr rfl h5] at this
      simp at this
      omega

lemma fixed_prefix (t : List ℕ) (hv : V (col 0) t) (i : ℕ) (hi : i < t.length) (h : t[i] = i) :
    t.take (i + 1) = List.range (i + 1) := by
  have htk : t.take (i + 1) = t.take i ++ [i] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, h]; rfl
  have hv' : V (col 0) (t.take (i + 1)) := by
    have := (V_append (col 0) (t.take (i + 1)) (t.drop (i + 1))).mp (by rw [List.take_append_drop]; exact hv)
    exact this.1
  rw [htk] at hv'
  rw [V_append] at hv'
  have hlen : (t.take i).length = i := by simp; omega
  have hadm : Adm (shape (col 0) (t.take i)) (t.take i).length := by
    rw [hlen]; exact (V_single _ _).mp hv'.2
  have hs := shape_col_of_adm _ hv'.1 hadm
  rw [hlen] at hs
  apply final_range (i + 1) _ (by rw [htk]; simp [hlen])
  · rw [htk]; exact (V_append _ _ _).mpr hv'
  · rw [htk, shape_append, hs, shape_cons, shape_nil, up_col]

def fixc (t : List ℕ) : ℕ := ((range t.length).filter fun i => t.getD i 0 = i).card

lemma ge_iff (t : List ℕ) (hv : V (col 0) t) (k : ℕ) (hk : k ≤ t.length) :
    k ≤ fixc t ↔ t.take k = List.range k := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · have : ∃ i ∈ (range t.length).filter (fun i => t.getD i 0 = i), k - 1 ≤ i := by
        by_contra hc
        push Not at hc
        have hsub : (range t.length).filter (fun i => t.getD i 0 = i) ⊆ range (k - 1) := by
          intro i hi; rw [mem_range]; exact hc i hi
        have := card_le_card hsub
        unfold fixc at h
        rw [card_range] at this
        omega
      obtain ⟨i, hi, hki⟩ := this
      rw [mem_filter, mem_range] at hi
      have hti : t[i] = i := by
        have := hi.2
        rw [List.getD_eq_getElem _ _ hi.1] at this; exact this
      have := fixed_prefix t hv i hi.1 hti
      have e : t.take k = (t.take (i + 1)).take k := by
        rw [List.take_take]; congr 1; omega
      rw [e, this, List.take_range]
      congr 1; omega
  · intro h
    unfold fixc
    have hsub : range k ⊆ (range t.length).filter (fun i => t.getD i 0 = i) := by
      intro i hi
      rw [mem_range] at hi
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      have h1 : (t.take k)[i]? = (List.range k)[i]? := by rw [h]
      rw [List.getElem?_take_of_lt hi, List.getElem?_range hi] at h1
      rw [List.getD_eq_getElem?_getD, h1]; rfl
    have := card_le_card hsub
    simpa using this

lemma card_ge (n k : ℕ) (hk : k ≤ n) :
    ((WL n n (col 0)).filter (fun t => k ≤ fixc t)).card = cnt n (n - k) (col k) := by
  rw [← card_WL]
  have : (WL n n (col 0)).filter (fun t => k ≤ fixc t) =
      (WL n (n - k) (col k)).image (fun t' => List.range k ++ t') := by
    ext t
    simp only [mem_filter, mem_image, mem_WL]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have hk' := (ge_iff t h3 k (by omega)).mp h4
      refine ⟨t.drop k, ⟨by simp; omega, fun x hx => h2 x (List.mem_of_mem_drop hx), ?_⟩, ?_⟩
      · have := (V_range k 0 (t.drop k))
        simp only [zero_add, List.map_id'] at this
        rw [← this, ← hk', List.take_append_drop]; exact h3
      · rw [← hk', List.take_append_drop]
    · rintro ⟨t', ⟨h1, h2, h3⟩, rfl⟩
      have hv : V (col 0) (List.range k ++ t') := by
        have := (V_range k 0 t')
        simp only [zero_add, List.map_id'] at this
        exact this.mpr h3
      refine ⟨⟨by simp only [List.length_append, List.length_range, h1]; omega, ?_, hv⟩, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_range] at hx
        rcases hx with hx | hx
        · omega
        · exact h2 x hx
      · rw [ge_iff _ hv k (by simp only [List.length_append, List.length_range, h1]; omega)]
        rw [List.take_left' (by simp)]
  rw [this, card_image_of_injective _ (List.append_right_injective _)]

lemma V_iff_prefix : ∀ (t : List ℕ) (l : Sh), Antitone l →
    (V l t ↔ ∀ m ≤ t.length, Antitone (shape l (t.take m)))
  | [], l, hl => by
    simp only [V, List.length_nil, true_iff]
    intro m hm
    have : m = 0 := by omega
    subst this; simpa [shape] using hl
  | i :: t, l, hl => by
    have key : (∀ m ≤ (i :: t).length, Antitone (shape l ((i :: t).take m))) ↔
        (Antitone (up l i) ∧ ∀ m ≤ t.length, Antitone (shape (up l i) (t.take m))) := by
      constructor
      · intro h
        refine ⟨?_, fun m hm => ?_⟩
        · simpa [shape] using h 1 (by simp)
        · simpa [shape] using h (m + 1) (by simp; omega)
      · rintro ⟨h1, h2⟩ m hm
        rcases m with _ | m
        · simpa [shape] using hl
        · simpa [shape] using h2 m (by simp at hm; omega)
    rw [key]
    constructor
    · rintro ⟨hadm, hv⟩
      have hup := up_anti l hl i hadm
      exact ⟨hup, (V_iff_prefix t _ hup).mp hv⟩
    · rintro ⟨hup, h⟩
      have hadm := anti_adm l i hup
      exact ⟨hadm, (V_iff_prefix t _ hup).mpr h⟩

lemma count_take (t : List ℕ) (r : ℕ) : ∀ m : ℕ,
    (t.take m).count r = ((range m).filter fun i => t[i]? = some r).card
  | 0 => by simp
  | m + 1 => by
    rw [List.take_add_one, List.count_append, count_take t r m, Finset.range_add_one, filter_insert]
    by_cases h : t[m]? = some r
    · rw [if_pos h, card_insert_of_notMem (by simp)]
      rcases hm : t[m]? with _ | a
      · rw [hm] at h; simp at h
      · rw [hm] at h; simp at h; simp [h]
    · rw [if_neg h]
      rcases hm : t[m]? with _ | a
      · simp
      · rw [hm] at h; simp at h; simp [h]

def IsB (n : ℕ) (w : Fin n → Fin n) : Prop :=
  ∀ m ∈ Finset.range (n + 1), ∀ j ∈ Finset.range n,
    (Finset.univ.filter fun i : Fin n => i.val < m ∧ (w i).val = j + 1).card ≤
      (Finset.univ.filter fun i : Fin n => i.val < m ∧ (w i).val = j).card

instance (n : ℕ) (w : Fin n → Fin n) : Decidable (IsB n w) := by unfold IsB; infer_instance

def tl {n : ℕ} (w : Fin n → Fin n) : List ℕ := List.ofFn (fun i : Fin n => (w i).val)

lemma tl_length {n : ℕ} (w : Fin n → Fin n) : (tl w).length = n := by simp [tl]

lemma tl_getElem? {n : ℕ} (w : Fin n → Fin n) (i : ℕ) :
    (tl w)[i]? = if h : i < n then some (w ⟨i, h⟩).val else none := by
  simp only [tl, List.getElem?_ofFn]

lemma cnt_tl {n : ℕ} (w : Fin n → Fin n) (m r : ℕ) :
    ((tl w).take m).count r = (univ.filter fun i : Fin n => i.val < m ∧ (w i).val = r).card := by
  rw [count_take]
  symm
  apply card_bij (fun (i : Fin n) _ => i.val)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_filter, mem_range, tl_getElem?]
    rw [dif_pos i.isLt]
    exact ⟨hi.1, by simp [hi.2]⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro j hj
    simp only [mem_filter, mem_range, tl_getElem?] at hj
    have hjn : j < n := by
      by_contra hc; rw [dif_neg hc] at hj; simp at hj
    rw [dif_pos hjn] at hj
    refine ⟨⟨j, hjn⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hj.1, by simpa using hj.2⟩

lemma tl_entries {n : ℕ} (w : Fin n → Fin n) : ∀ x ∈ tl w, x < n := by
  intro x hx
  simp only [tl, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact (w i).isLt

lemma isB_iff {n : ℕ} (w : Fin n → Fin n) : IsB n w ↔ V (col 0) (tl w) := by
  rw [V_iff_prefix _ _ (col_anti 0)]
  rw [tl_length]
  have hs : ∀ m r, shape (col 0) ((tl w).take m) r = ((tl w).take m).count r := fun m r => by
    rw [shape_apply]; simp [col]
  constructor
  · intro h m hm
    apply antitone_nat_of_succ_le
    intro r
    rw [hs, hs, cnt_tl, cnt_tl]
    by_cases hr : r < n
    · exact h m (mem_range.mpr (by omega)) r (mem_range.mpr hr)
    · have : (univ.filter fun i : Fin n => i.val < m ∧ (w i).val = r + 1) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro i _ hi
        have := (w i).isLt
        omega
      rw [this]; simp
  · intro h m hm j hj
    have := h m (by simpa [Nat.lt_succ_iff] using hm)
    have h2 := this (Nat.le_succ j)
    rw [hs, hs, cnt_tl, cnt_tl] at h2
    exact h2

lemma fixc_tl {n : ℕ} (w : Fin n → Fin n) :
    (univ.filter fun i : Fin n => (w i).val = i.val).card = fixc (tl w) := by
  unfold fixc
  rw [tl_length]
  apply card_bij (fun (i : Fin n) _ => i.val)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_filter, mem_range]
    refine ⟨i.isLt, ?_⟩
    rw [List.getD_eq_getElem?_getD, tl_getElem?, dif_pos i.isLt]
    simpa using hi
  · intro a _ b _ h; exact Fin.ext h
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    have := hj.2
    rw [List.getD_eq_getElem?_getD, tl_getElem?, dif_pos hj.1] at this
    simpa using this

lemma card_words (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    (univ.filter fun w : Fin n → Fin n => IsB n w ∧ P (tl w)).card =
      ((WL n n (col 0)).filter P).card := by
  apply card_bij (fun w _ => tl w)
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    simp only [mem_filter, mem_WL]
    exact ⟨⟨tl_length w, tl_entries w, (isB_iff w).mp hw.1⟩, hw.2⟩
  · intro a _ b _ h
    funext i
    have h' : (fun i : Fin n => (a i).val) = (fun i : Fin n => (b i).val) := List.ofFn_injective h
    exact Fin.ext (congrFun h' i)
  · intro t ht
    simp only [mem_filter, mem_WL] at ht
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ht
    have hlt : ∀ i : Fin n, t.getD i 0 < n := by
      intro i
      have hi : (i : ℕ) < t.length := by omega
      rw [List.getD_eq_getElem _ _ hi]
      exact h2 _ (List.getElem_mem hi)
    let w : Fin n → Fin n := fun i => ⟨t.getD i 0, hlt i⟩
    have hw : tl w = t := by
      apply List.ext_getElem
      · rw [tl_length]; omega
      · intro i hi1 hi2
        simp [tl, w, List.getElem?_eq_getElem hi2]
    refine ⟨w, ?_, hw⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [hw]
    exact ⟨(isB_iff w).mpr (by rw [hw]; exact h3), h4⟩

theorem link (k n : ℕ) (h : k + 1 ≤ n) :
    (Nat.card {w : Fin n → Fin n // IsB n w ∧ (univ.filter fun i : Fin n => (w i).val = i.val).card = k} : ℤ)
      = (cnt n (n - k) (col k) : ℤ) - cnt n (n - (k + 1)) (col (k + 1)) := by
  have e1 : Nat.card {w : Fin n → Fin n // IsB n w ∧ (univ.filter fun i : Fin n => (w i).val = i.val).card = k} =
      (univ.filter fun w : Fin n → Fin n => IsB n w ∧ fixc (tl w) = k).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext w
    simp [fixc_tl]
  have e2 : (univ.filter fun w : Fin n → Fin n => IsB n w ∧ k ≤ fixc (tl w)).card =
      (univ.filter fun w : Fin n → Fin n => IsB n w ∧ fixc (tl w) = k).card +
      (univ.filter fun w : Fin n → Fin n => IsB n w ∧ k + 1 ≤ fixc (tl w)).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_union]
      by_cases hB : IsB n w <;> simp [hB]
      omega
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      omega
  have g1 := card_words n (fun t => k ≤ fixc t)
  have g2 := card_words n (fun t => k + 1 ≤ fixc t)
  rw [card_ge n k (by omega)] at g1
  rw [card_ge n (k + 1) h] at g2
  rw [e1]
  omega

/-! ### Laplace's method for the involution numbers -/

lemma pow_exp_le (j : ℕ) (x : ℝ) (hx : 0 ≤ x) : x ^ j * Real.exp (-x) ≤ j.factorial := by
  have h := Real.pow_div_factorial_le_exp x hx j
  rw [div_le_iff₀ (by positivity)] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]; linarith

lemma int_dom {f : ℝ → ℝ} (hf : Continuous f) (K : ℝ) (h : ∀ x, |f x| ≤ K * (1 + x ^ 2)⁻¹) : MeasureTheory.Integrable f :=
  (integrable_inv_one_add_sq.const_mul K).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

lemma gauss_le (x : ℝ) : Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (1 / 2) * Real.exp (-|x|) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [this]; nlinarith [sq_nonneg (|x| - 1)]

lemma Jbd (n : ℕ) (x : ℝ) : |(1 + x) ^ n * Real.exp (-(x ^ 2 / 2))| ≤ (Real.exp (3 / 2) * (n + 2).factorial) * (1 + x ^ 2)⁻¹ := by
  have h1x : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, ← div_eq_mul_inv, le_div_iff₀ h1x]
  have h1 : |1 + x| ^ n ≤ (1 + |x|) ^ n := pow_le_pow_left₀ (abs_nonneg _) (by have := abs_add_le 1 x; rwa [abs_one] at this) n
  have h2 : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by have := abs_nonneg x; rw [← sq_abs x]; nlinarith
  have h3 := gauss_le x
  have h4 := pow_exp_le (n + 2) (1 + |x|) (by positivity)
  calc |1 + x| ^ n * Real.exp (-(x ^ 2 / 2)) * (1 + x ^ 2) ≤ (1 + |x|) ^ n * (Real.exp (1 / 2) * Real.exp (-|x|)) * (1 + |x|) ^ 2 := by gcongr
    _ = Real.exp (3 / 2) * ((1 + |x|) ^ (n + 2) * Real.exp (-(1 + |x|))) := by
        rw [neg_add, Real.exp_add, show (3:ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.exp_add, Real.exp_neg 1, pow_add]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

noncomputable def Jf (n : ℕ) (x : ℝ) : ℝ := (1 + x) ^ n * Real.exp (-(x ^ 2 / 2))
noncomputable def J (n : ℕ) : ℝ := ∫ x, Jf n x
lemma Jf_cont (n : ℕ) : Continuous (Jf n) := by unfold Jf; fun_prop
lemma Jf_int (n : ℕ) : MeasureTheory.Integrable (Jf n) := int_dom (Jf_cont n) _ (Jbd n)

lemma J_zero : J 0 = Real.sqrt (2 * Real.pi) := by
  unfold J Jf
  have h := integral_gaussian (1 / 2)
  have e : ∀ x : ℝ, (1 + x) ^ 0 * Real.exp (-(x ^ 2 / 2)) = Real.exp (-(1 / 2) * x ^ 2) := by intro x; rw [pow_zero, one_mul]; congr 1; ring
  simp_rw [e]
  rw [h]; congr 1; field_simp

lemma J_lim (n : ℕ) (l : Filter ℝ) (hl : Tendsto (fun x : ℝ => x ^ 2) l atTop) : Tendsto (Jf n) l (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.exp (3 / 2) * (n + 2).factorial) * (1 + x ^ 2)⁻¹) l (𝓝 ((Real.exp (3 / 2) * (n + 2).factorial) * 0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ hl)).const_mul _
  rw [mul_zero] at h1
  exact squeeze_zero_norm (fun x => by rw [Real.norm_eq_abs]; exact Jbd n x) h1

lemma J_rec (n : ℕ) : J (n + 1) = J n + n * J (n - 1) := by
  have hd : ∀ x, HasDerivAt (Jf n) (n * Jf (n - 1) x - Jf (n + 1) x + Jf n x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) ^ n) (n * (1 + x) ^ (n - 1) * 1) x := ((hasDerivAt_id x).const_add 1).pow n
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) (Real.exp (-(x ^ 2 / 2)) * (-x)) x := by
      have : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
        have := ((hasDerivAt_pow 2 x).div_const 2).fun_neg
        refine this.congr_deriv ?_
        norm_num
      exact this.exp
    have h3 := h1.fun_mul h2
    change HasDerivAt (fun x : ℝ => (1 + x) ^ n * Real.exp (-(x ^ 2 / 2))) _ x
    refine h3.congr_deriv ?_
    simp only [Jf]; rw [pow_succ]; ring
  have hi : MeasureTheory.Integrable (fun x => n * Jf (n - 1) x - Jf (n + 1) x + Jf n x) := (((Jf_int (n - 1)).const_mul _).sub (Jf_int (n + 1))).add (Jf_int n)
  have htop : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hbot : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
    have := htop.comp tendsto_neg_atBot_atTop
    refine this.congr fun x => by simp
  have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto hd hi (J_lim n _ hbot) (J_lim n _ htop)
  rw [sub_zero] at h
  have e : ∫ x, (n * Jf (n - 1) x - Jf (n + 1) x + Jf n x) = n * J (n - 1) - J (n + 1) + J n := by
    have e1 := MeasureTheory.integral_add (((Jf_int (n - 1)).const_mul (n:ℝ)).sub (Jf_int (n + 1))) (Jf_int n)
    have e2 := MeasureTheory.integral_sub ((Jf_int (n - 1)).const_mul (n:ℝ)) (Jf_int (n + 1))
    have e3 := MeasureTheory.integral_const_mul (n:ℝ) (Jf (n - 1)) (μ := MeasureTheory.volume)
    simp only [Pi.sub_apply] at e1
    rw [e1, e2, e3]; rfl
  rw [e] at h
  linarith

lemma J_inv (n : ℕ) : J n = Real.sqrt (2 * Real.pi) * inv n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [J_zero]; simp [inv]
    · rw [J_rec, inv_rec, ih n (by omega)]
      rcases n with _ | n
      · simp
      · rw [ih (n + 1 - 1) (by omega)]; push_cast; ring

/-- the Gaussian with the second-order weight -/
noncomputable def g0 (s : ℝ) : ℝ := Real.exp (-(s ^ 2 / 2)) * Real.exp (-((s - 1) ^ 2 / 2))

lemma g0_int_scale (P : ℝ → ℝ) : ∫ s, P s * g0 s = Real.exp (-(1 / 4)) * (1 / Real.sqrt 2) * ∫ y, P (1 / 2 + y / Real.sqrt 2) * Real.exp (-(y ^ 2 / 2)) := by
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set φ : ℝ → ℝ := fun s => P s * g0 s with hφ
  have e1 : ∫ s, φ s = ∫ s, φ (s + 1 / 2) := (MeasureTheory.integral_add_right_eq_self φ (1 / 2)).symm
  have e2 := MeasureTheory.Measure.integral_comp_div (fun s => φ (s + 1 / 2)) (Real.sqrt 2)
  rw [abs_of_pos hs, smul_eq_mul] at e2
  rw [e1]
  have e3 : ∫ s, φ (s + 1 / 2) = 1 / Real.sqrt 2 * ∫ y, φ (y / Real.sqrt 2 + 1 / 2) := by rw [e2, ← mul_assoc, one_div_mul_cancel hs.ne', one_mul]
  suffices e4 : ∫ y, φ (y / Real.sqrt 2 + 1 / 2) = Real.exp (-(1 / 4)) * ∫ y, P (1 / 2 + y / Real.sqrt 2) * Real.exp (-(y ^ 2 / 2)) by
    rw [e3, e4]; ring
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hφ, g0]
  rw [add_comm (y / Real.sqrt 2)]
  rw [← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  have : (y / Real.sqrt 2) ^ 2 = y ^ 2 / 2 := by rw [div_pow, h2]
  nlinarith [this]

lemma mom_int (n : ℕ) : MeasureTheory.Integrable (fun x : ℝ => x ^ n * Real.exp (-(x ^ 2 / 2))) := by
  refine int_dom (by fun_prop) (Real.exp (1 / 2) * (n.factorial + (n + 2).factorial)) fun x => ?_
  have h1x : (0:ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, ← div_eq_mul_inv, le_div_iff₀ h1x]
  have h3 := gauss_le x
  have h4 := pow_exp_le n |x| (abs_nonneg x)
  have h5 := pow_exp_le (n + 2) |x| (abs_nonneg x)
  calc |x| ^ n * Real.exp (-(x ^ 2 / 2)) * (1 + x ^ 2) ≤ |x| ^ n * (Real.exp (1 / 2) * Real.exp (-|x|)) * (1 + |x| ^ 2) := by rw [sq_abs]; gcongr
    _ = Real.exp (1 / 2) * (|x| ^ n * Real.exp (-|x|) + |x| ^ (n + 2) * Real.exp (-|x|)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h4 h5) (by positivity)

noncomputable def mo (n : ℕ) : ℝ := ∫ x : ℝ, x ^ n * Real.exp (-(x ^ 2 / 2))

lemma poly3 (a b c d : ℝ) : ∫ x : ℝ, (a + b * x + c * x ^ 2 + d * x ^ 3) * Real.exp (-(x ^ 2 / 2)) = a * mo 0 + b * mo 1 + c * mo 2 + d * mo 3 := by
  have hi := mom_int
  have e : ∀ x : ℝ, (a + b * x + c * x ^ 2 + d * x ^ 3) * Real.exp (-(x ^ 2 / 2)) = ((a * (x ^ 0 * Real.exp (-(x ^ 2 / 2))) + b * (x ^ 1 * Real.exp (-(x ^ 2 / 2)))) + c * (x ^ 2 * Real.exp (-(x ^ 2 / 2)))) + d * (x ^ 3 * Real.exp (-(x ^ 2 / 2))) := by intro x; ring
  simp_rw [e]
  have a1 := MeasureTheory.integral_add ((((hi 0).const_mul a).add ((hi 1).const_mul b)).add ((hi 2).const_mul c)) ((hi 3).const_mul d)
  have a2 := MeasureTheory.integral_add (((hi 0).const_mul a).add ((hi 1).const_mul b)) ((hi 2).const_mul c)
  have a3 := MeasureTheory.integral_add ((hi 0).const_mul a) ((hi 1).const_mul b)
  simp only [Pi.add_apply] at a1 a2 a3
  rw [a1, a2, a3]
  simp_rw [MeasureTheory.integral_const_mul]; rfl

lemma moments : mo 0 = Real.sqrt (2 * Real.pi) ∧ mo 1 = 0 ∧ mo 2 = Real.sqrt (2 * Real.pi) ∧ mo 3 = 0 := by
  have h0 := J_inv 0
  have h1 := J_inv 1
  have h2 := J_inv 2
  have h3 := J_inv 3
  simp only [inv] at h0 h1 h2 h3
  have e : ∀ n a b c d, (∀ x : ℝ, (1 + x) ^ n = a + b * x + c * x ^ 2 + d * x ^ 3) → J n = a * mo 0 + b * mo 1 + c * mo 2 + d * mo 3 := by
    intro n a b c d h
    rw [← poly3]
    unfold J Jf
    simp_rw [h]
  rw [e 0 1 0 0 0 (fun x => by ring)] at h0
  rw [e 1 1 1 0 0 (fun x => by ring)] at h1
  rw [e 2 1 2 1 0 (fun x => by ring)] at h2
  rw [e 3 1 3 3 1 (fun x => by ring)] at h3
  push_cast at h0 h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

noncomputable def GG : ℝ := Real.exp (-(1 / 4)) * Real.sqrt Real.pi
lemma GG_pos : 0 < GG := by unfold GG; have := Real.pi_pos; positivity

lemma g0_total : ∫ s, g0 s = GG := by
  have h := g0_int_scale (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  have e := poly3 1 0 0 0
  simp only [zero_mul, add_zero, one_mul] at e
  rw [e, moments.1, Real.sqrt_mul (by norm_num)]
  unfold GG
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

lemma g0_cube : ∫ s, s ^ 3 / 3 * g0 s = 7 / 24 * GG := by
  rw [g0_int_scale (fun s => s ^ 3 / 3)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  set q := (Real.sqrt 2)⁻¹ with hq
  have hq2 : q ^ 2 = 1 / 2 := by rw [hq, inv_pow, h2]; norm_num
  have e : ∀ y : ℝ, (1 / 2 + y / Real.sqrt 2) ^ 3 / 3 * Real.exp (-(y ^ 2 / 2)) = (1 / 24 + q / 4 * y + 1 / 4 * y ^ 2 + q ^ 3 / 3 * y ^ 3) * Real.exp (-(y ^ 2 / 2)) := by
    intro y
    rw [div_eq_mul_inv y, ← hq]
    congr 1
    linear_combination (y ^ 2 / 2) * hq2
  simp_rw [e]
  obtain ⟨m0, m1, m2, m3⟩ := moments
  rw [poly3, m0, m1, m2, m3, Real.sqrt_mul (by norm_num)]
  unfold GG
  field_simp; ring

noncomputable def ff (n : ℕ) (s : ℝ) : ℝ := (1 + s / Real.sqrt n) ^ n * Real.exp (-(Real.sqrt n * s)) * Real.exp (-((s - 1) ^ 2 / 2))

lemma J_ff (n : ℕ) (hn : 1 ≤ n) : J n = Real.sqrt n ^ n * Real.exp (Real.sqrt n - n / 2) * ∫ s, ff n s := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hq2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  unfold J
  rw [← MeasureTheory.integral_add_right_eq_self (Jf n) (Real.sqrt n - 1), ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [Jf, ff]
  have e1 : 1 + (s + (Real.sqrt n - 1)) = Real.sqrt n * (1 + s / Real.sqrt n) := by field_simp; ring
  rw [e1, mul_pow]
  have e2 : Real.exp (-((s + (Real.sqrt n - 1)) ^ 2 / 2)) = Real.exp (Real.sqrt n - n / 2) * (Real.exp (-(Real.sqrt n * s)) * Real.exp (-((s - 1) ^ 2 / 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    nlinarith [hq2]
  rw [e2]; ring

noncomputable def hh (n : ℕ) (s : ℝ) : ℝ := Real.sqrt n * (ff n s - g0 s)

lemma log_bd (v : ℝ) (hv : |v| ≤ 1 / 2) : |Real.log (1 + v) - v + v ^ 2 / 2| ≤ 2 * |v| ^ 3 ∧ |Real.log (1 + v) - v + v ^ 2 / 2 - v ^ 3 / 3| ≤ 2 * |v| ^ 4 := by
  have hlt : |(-v)| < 1 := by rw [abs_neg]; linarith
  have hb : ∀ x : ℝ, 0 ≤ x → x / (1 - |(-v)|) ≤ 2 * x := by
    intro x hx
    rw [abs_neg, div_le_iff₀ (by linarith)]; nlinarith
  have h1 := Real.abs_log_sub_add_sum_range_le hlt 2
  have h2 := Real.abs_log_sub_add_sum_range_le hlt 3
  simp only [sum_range_succ, sum_range_zero, sub_neg_eq_add] at h1 h2
  constructor
  · refine le_trans (le_of_eq ?_) (h1.trans ((hb _ (by positivity)).trans (le_of_eq (by rw [abs_neg]))))
    congr 1; push_cast; ring
  · refine le_trans (le_of_eq ?_) (h2.trans ((hb _ (by positivity)).trans (le_of_eq (by rw [abs_neg]))))
    congr 1; push_cast; ring

lemma exp_lip (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : |Real.exp a - Real.exp b| ≤ |a - b| := by
  have key : ∀ a b : ℝ, b ≤ a → a ≤ 0 → Real.exp a - Real.exp b ≤ a - b := by
    intro a b hab ha
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp a ≤ 1 := Real.exp_le_one_iff.2 ha
    have h4 := Real.exp_pos a
    rw [h2]; nlinarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]; exact key a b h ha
  · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]; exact key b a h hb

lemma gauss1 (s : ℝ) : Real.exp (-((s - 1) ^ 2 / 2)) ≤ Real.exp (3 / 2) * Real.exp (-|s|) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : (|s| - 1) ^ 2 ≤ (s - 1) ^ 2 := by
    have := le_abs_self s
    have h2 := sq_abs s
    nlinarith
  nlinarith [sq_nonneg (|s| - 2)]

/-- in the region `1 + v ≥ 0` the first factor is at most one -/
lemma fac_le (n : ℕ) (q s : ℝ) (hq : 0 < q) (hq2 : q * q = n) (h : 0 ≤ 1 + s / q) : (1 + s / q) ^ n * Real.exp (-(q * s)) ≤ 1 ∧ 0 ≤ (1 + s / q) ^ n * Real.exp (-(q * s)) := by
  refine ⟨?_, by positivity⟩
  have h1 : 1 + s / q ≤ Real.exp (s / q) := by have := Real.add_one_le_exp (s / q); linarith
  calc (1 + s / q) ^ n * Real.exp (-(q * s)) ≤ Real.exp (s / q) ^ n * Real.exp (-(q * s)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h h1 n) (Real.exp_pos _).le
    _ = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← hq2, Real.exp_eq_one_iff]; field_simp; ring

lemma hh_bd (n : ℕ) (hn : 1 ≤ n) (s : ℝ) : |hh n s| ≤ (2 * |s| ^ 3 + 2 * |s|) * (Real.exp (3 / 2) * Real.exp (-|s|)) + |s| * Real.exp (-|s|) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set q := Real.sqrt n with hqd
  have hq : 0 < q := Real.sqrt_pos.2 hn0
  have hq2 : q * q = n := Real.mul_self_sqrt hn0.le
  have hE : 0 < Real.exp (-((s - 1) ^ 2 / 2)) := Real.exp_pos _
  have hG := gauss1 s
  have hg1 : Real.exp (-(s ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by have := sq_nonneg s; linarith)
  have hg0 : 0 < Real.exp (-(s ^ 2 / 2)) := Real.exp_pos _
  have hs0 := abs_nonneg s
  have hexp : 0 < Real.exp (-|s|) := Real.exp_pos _
  have e0 : hh n s = q * (((1 + s / q) ^ n * Real.exp (-(q * s)) - Real.exp (-(s ^ 2 / 2))) * Real.exp (-((s - 1) ^ 2 / 2))) := by
    unfold hh ff g0; rw [← hqd]; ring
  have hfar : |s| > q / 2 → 0 ≤ 1 + s / q → |hh n s| ≤ (2 * |s| ^ 3 + 2 * |s|) * (Real.exp (3 / 2) * Real.exp (-|s|)) + |s| * Real.exp (-|s|) := by
    intro h1 h2
    obtain ⟨b1, b2⟩ := fac_le n q s hq hq2 h2
    rw [e0, abs_mul, abs_of_pos hq, abs_mul, abs_of_pos hE]
    have h3 : |(1 + s / q) ^ n * Real.exp (-(q * s)) - Real.exp (-(s ^ 2 / 2))| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc q * (|(1 + s / q) ^ n * Real.exp (-(q * s)) - Real.exp (-(s ^ 2 / 2))| * Real.exp (-((s - 1) ^ 2 / 2))) ≤ (2 * |s|) * (1 * (Real.exp (3 / 2) * Real.exp (-|s|))) := by
          refine mul_le_mul (by linarith) (mul_le_mul h3 hG hE.le (by norm_num)) (by positivity) (by positivity)
      _ ≤ _ := by
          have : 0 ≤ 2 * |s| ^ 3 * (Real.exp (3 / 2) * Real.exp (-|s|)) + |s| * Real.exp (-|s|) := by positivity
          nlinarith
  by_cases hnear : |s| ≤ q / 2
  · have hv : |s / q| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]; linarith
    have hpos : 0 < 1 + s / q := by have := (abs_le.1 hv).1; linarith
    obtain ⟨l1, _⟩ := log_bd _ hv
    have hA : (1 + s / q) ^ n * Real.exp (-(q * s)) = Real.exp (n * Real.log (1 + s / q) - q * s) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_comm (n:ℝ), Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]
    have hA0 : n * Real.log (1 + s / q) - q * s ≤ 0 := by
      have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 : n * Real.log (1 + s / q) ≤ n * (s / q) := mul_le_mul_of_nonneg_left (by linarith) hn0.le
      have h3 : (n:ℝ) * (s / q) = q * s := by rw [← hq2]; field_simp
      linarith
    have hl := exp_lip _ (-(s ^ 2 / 2)) hA0 (by have := sq_nonneg s; linarith)
    have hd : |n * Real.log (1 + s / q) - q * s - -(s ^ 2 / 2)| ≤ 2 * |s| ^ 3 / q := by
      have e1 : n * Real.log (1 + s / q) - q * s - -(s ^ 2 / 2) = n * (Real.log (1 + s / q) - s / q + (s / q) ^ 2 / 2) := by
        rw [← hq2]; field_simp; ring
      rw [e1, abs_mul, abs_of_pos hn0]
      calc (n:ℝ) * |Real.log (1 + s / q) - s / q + (s / q) ^ 2 / 2| ≤ n * (2 * |s / q| ^ 3) := mul_le_mul_of_nonneg_left l1 hn0.le
        _ = 2 * |s| ^ 3 / q := by rw [abs_div, abs_of_pos hq, ← hq2]; field_simp
    rw [e0, hA, abs_mul, abs_of_pos hq, abs_mul, abs_of_pos hE]
    calc q * (|Real.exp (n * Real.log (1 + s / q) - q * s) - Real.exp (-(s ^ 2 / 2))| * Real.exp (-((s - 1) ^ 2 / 2))) ≤ q * ((2 * |s| ^ 3 / q) * (Real.exp (3 / 2) * Real.exp (-|s|))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hl.trans hd) hG hE.le (by positivity)) hq.le
      _ = 2 * |s| ^ 3 * (Real.exp (3 / 2) * Real.exp (-|s|)) := by field_simp
      _ ≤ _ := by
          have : 0 ≤ 2 * |s| * (Real.exp (3 / 2) * Real.exp (-|s|)) + |s| * Real.exp (-|s|) := by positivity
          nlinarith
  · push Not at hnear
    by_cases h2 : 0 ≤ 1 + s / q
    · exact hfar hnear h2
    · push Not at h2
      have hsq : s < -q := by
        have : s / q < -1 := by linarith
        rw [div_lt_iff₀ hq] at this; linarith
      have hsabs : |s| = -s := abs_of_neg (by linarith)
      -- the negative region
      have hw : |1 + s / q| ≤ Real.exp (-2 - s / q) := by
        rw [abs_of_neg h2]
        have := Real.add_one_le_exp (-2 - s / q)
        linarith
      have hF : |(1 + s / q) ^ n * Real.exp (-(q * s)) * Real.exp (-((s - 1) ^ 2 / 2))| ≤ Real.exp (-|s|) := by
        rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_pos (Real.exp_pos _), abs_pow]
        calc |1 + s / q| ^ n * Real.exp (-(q * s)) * Real.exp (-((s - 1) ^ 2 / 2)) ≤ Real.exp (-2 - s / q) ^ n * Real.exp (-(q * s)) * Real.exp (-((s - 1) ^ 2 / 2)) := by
              gcongr
          _ ≤ Real.exp (-|s|) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hsabs, ← hq2]
              have e1 : q * q * (-2 - s / q) = -2 * (q * q) - q * s := by field_simp
              rw [e1]
              nlinarith [sq_nonneg (s + 2 * q)]
      have e1 : hh n s = q * ((1 + s / q) ^ n * Real.exp (-(q * s)) * Real.exp (-((s - 1) ^ 2 / 2))) - q * (Real.exp (-(s ^ 2 / 2)) * Real.exp (-((s - 1) ^ 2 / 2))) := by rw [e0]; ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hq, abs_of_pos (mul_pos hq (mul_pos hg0 hE))]
      have t1 : q * |(1 + s / q) ^ n * Real.exp (-(q * s)) * Real.exp (-((s - 1) ^ 2 / 2))| ≤ |s| * Real.exp (-|s|) := mul_le_mul (by linarith) hF (abs_nonneg _) hs0
      have t2 : q * (Real.exp (-(s ^ 2 / 2)) * Real.exp (-((s - 1) ^ 2 / 2))) ≤ (2 * |s|) * (1 * (Real.exp (3 / 2) * Real.exp (-|s|))) :=
        mul_le_mul (by linarith) (mul_le_mul hg1 hG hE.le (by norm_num)) (by positivity) (by positivity)
      have : 0 ≤ 2 * |s| ^ 3 * (Real.exp (3 / 2) * Real.exp (-|s|)) := by positivity
      nlinarith

lemma dom_bd (s : ℝ) : (2 * |s| ^ 3 + 2 * |s|) * (Real.exp (3 / 2) * Real.exp (-|s|)) + |s| * Real.exp (-|s|) ≤ (Real.exp (3 / 2) * 300 + 10) * (1 + s ^ 2)⁻¹ := by
  have h1x : (0:ℝ) < 1 + s ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1x, ← sq_abs s]
  have h1 := pow_exp_le 1 |s| (abs_nonneg s)
  have h3 := pow_exp_le 3 |s| (abs_nonneg s)
  have h5 := pow_exp_le 5 |s| (abs_nonneg s)
  norm_num [Nat.factorial] at h1 h3 h5
  have hE := Real.exp_pos (3 / 2)
  set x := |s|
  set e := Real.exp (-x)
  have e1 : ((2 * x ^ 3 + 2 * x) * (Real.exp (3 / 2) * e) + x * e) * (1 + x ^ 2) = Real.exp (3 / 2) * (2 * (x ^ 5 * e) + 4 * (x ^ 3 * e) + 2 * (x * e)) + (x ^ 3 * e + x * e) := by ring
  rw [e1]
  have : Real.exp (3 / 2) * (2 * (x ^ 5 * e) + 4 * (x ^ 3 * e) + 2 * (x * e)) ≤ Real.exp (3 / 2) * 300 := mul_le_mul_of_nonneg_left (by linarith) hE.le
  linarith

lemma ff_cont (n : ℕ) : Continuous (ff n) := by unfold ff; fun_prop
lemma g0_cont : Continuous g0 := by unfold g0; fun_prop
lemma g0_integrable : MeasureTheory.Integrable g0 := by
  refine int_dom g0_cont (Real.exp (1 / 2) * 3) fun s => ?_
  have h1x : (0:ℝ) < 1 + s ^ 2 := by positivity
  unfold g0
  rw [abs_of_pos (by positivity), ← div_eq_mul_inv, le_div_iff₀ h1x]
  have h1 := gauss_le s
  have h2 : Real.exp (-((s - 1) ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by have := sq_nonneg (s - 1); linarith)
  have h3 : Real.exp (-|s|) ≤ 1 := Real.exp_le_one_iff.2 (by have := abs_nonneg s; linarith)
  have h4 := pow_exp_le 2 |s| (abs_nonneg s)
  have h4 : |s| ^ 2 * Real.exp (-|s|) ≤ 2 := by simpa [Nat.factorial] using h4
  rw [← sq_abs s] at h1 ⊢
  calc Real.exp (-(|s| ^ 2 / 2)) * Real.exp (-((s - 1) ^ 2 / 2)) * (1 + |s| ^ 2) ≤ (Real.exp (1 / 2) * Real.exp (-|s|)) * 1 * (1 + |s| ^ 2) := by gcongr
    _ = Real.exp (1 / 2) * (Real.exp (-|s|) + |s| ^ 2 * Real.exp (-|s|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

lemma hh_cont (n : ℕ) : Continuous (hh n) := by unfold hh; exact continuous_const.mul ((ff_cont n).sub g0_cont)

lemma hh_lim (s : ℝ) : Tendsto (fun n : ℕ => hh n s) atTop (𝓝 (s ^ 3 / 3 * g0 s)) := by
  have hqt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  set B : ℕ → ℝ := fun n => (n : ℝ) * Real.log (1 + s / Real.sqrt n) - Real.sqrt n * s + s ^ 2 / 2 with hB
  have hqB : Tendsto (fun n : ℕ => Real.sqrt n * B n) atTop (𝓝 (s ^ 3 / 3)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun n : ℕ => 2 * |s| ^ 4 / Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hqt
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hz
    filter_upwards [hqt.eventually_ge_atTop (2 * |s| + 1), eventually_ge_atTop 1] with n h1 hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    set q := Real.sqrt n with hqd
    have hq : 0 < q := Real.sqrt_pos.2 hn0
    have hq2 : q * q = n := Real.mul_self_sqrt hn0.le
    have hv : |s / q| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]; linarith
    obtain ⟨_, l2⟩ := log_bd _ hv
    have e1 : q * B n - s ^ 3 / 3 = q * n * (Real.log (1 + s / q) - s / q + (s / q) ^ 2 / 2 - (s / q) ^ 3 / 3) := by
      simp only [hB]; rw [← hqd, ← hq2]; field_simp
      try ring
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc q * n * |Real.log (1 + s / q) - s / q + (s / q) ^ 2 / 2 - (s / q) ^ 3 / 3| ≤ q * n * (2 * |s / q| ^ 4) := mul_le_mul_of_nonneg_left l2 (by positivity)
      _ = 2 * |s| ^ 4 / q := by rw [abs_div, abs_of_pos hq, ← hq2]; field_simp
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h1 := hqB.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hqt)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hqt.eventually_gt_atTop 0] with n hn
    simp only [Function.comp]; field_simp
  have hds : Tendsto (fun n : ℕ => dslope Real.exp 0 (B n)) atTop (𝓝 1) := by
    have hcont : Continuous (dslope Real.exp 0) := by
      rw [← continuousOn_univ]
      exact (continuousOn_dslope (by simp)).2 ⟨Real.continuous_exp.continuousOn, Real.differentiable_exp.differentiableAt⟩
    have := (hcont.tendsto 0).comp hB0
    rw [dslope_same, Real.deriv_exp, Real.exp_zero] at this
    exact this
  have h := ((hds.mul hqB).mul_const (g0 s))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hqt.eventually_ge_atTop (2 * |s| + 1), eventually_ge_atTop 1] with n h1 hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hd : dslope Real.exp 0 (B n) * B n = Real.exp (B n) - 1 := by
    have := sub_smul_dslope Real.exp 0 (B n)
    rw [sub_zero, smul_eq_mul, Real.exp_zero] at this
    linarith
  have e1 : dslope Real.exp 0 (B n) * (Real.sqrt n * B n) * g0 s = Real.sqrt n * (Real.exp (B n) - 1) * g0 s := by rw [← hd]; ring
  rw [e1]
  set q := Real.sqrt n with hqd
  have hq : 0 < q := Real.sqrt_pos.2 hn0
  have hv : |s / q| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]; linarith
  have hpos : 0 < 1 + s / q := by have := (abs_le.1 hv).1; linarith
  have hA : (1 + s / q) ^ n * Real.exp (-(q * s)) = Real.exp (B n) * Real.exp (-(s ^ 2 / 2)) := by
    rw [← Real.exp_add]
    have : B n + -(s ^ 2 / 2) = Real.log (1 + s / q) * n + -(q * s) := by simp only [hB]; rw [← hqd]; ring
    rw [this, Real.exp_add, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]
  unfold hh ff g0
  rw [← hqd, hA]; ring


theorem laplace : Tendsto (fun n : ℕ => Real.sqrt n * ((∫ s, ff n s) - GG)) atTop (𝓝 (7 / 24 * GG)) := by
  rw [← g0_cube]
  have h : Tendsto (fun n : ℕ => ∫ s, hh n s) atTop (𝓝 (∫ s, s ^ 3 / 3 * g0 s)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s => (Real.exp (3 / 2) * 300 + 10) * (1 + s ^ 2)⁻¹) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => (hh_cont n).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact (hh_bd n hn s).trans (dom_bd s)
    · exact integrable_inv_one_add_sq.const_mul _
    · exact Eventually.of_forall fun s => hh_lim s
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  have hhi : MeasureTheory.Integrable (hh n) := int_dom (hh_cont n) _ fun s => (hh_bd n hn s).trans (dom_bd s)
  have hfi : MeasureTheory.Integrable (ff n) := by
    have := (hhi.const_mul (Real.sqrt n)⁻¹).add g0_integrable
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply, hh]; field_simp; ring
  unfold hh
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hfi g0_integrable, g0_total]

/-- main term for the involution numbers -/
noncomputable def M0 (n : ℕ) : ℝ := Real.sqrt 2 / 2 * Real.exp (Real.sqrt n - n / 2 - 1 / 4) * Real.sqrt n ^ n
lemma M0_pos (n : ℕ) (hn : 1 ≤ n) : 0 < M0 n := by
  unfold M0
  have : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  positivity

theorem inv_asymp : Tendsto (fun n : ℕ => Real.sqrt n * ((inv n : ℝ) / M0 n - 1)) atTop (𝓝 (7 / 24)) := by
  have h := laplace.div_const GG
  rw [mul_div_assoc, div_self GG_pos.ne', mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hG := GG_pos
  have hM := M0_pos n hn
  have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 := J_inv n
  rw [J_ff n hn] at h1
  have hpi := Real.pi_pos
  have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have h3 : 0 < Real.sqrt Real.pi := by positivity
  rw [Real.sqrt_mul (by norm_num)] at h1
  have h4 : (inv n : ℝ) / M0 n = (∫ s, ff n s) / GG := by
    rw [div_eq_div_iff hM.ne' hG.ne']
    unfold GG M0
    have e1 : Real.exp (Real.sqrt n - n / 2 - 1 / 4) = Real.exp (Real.sqrt n - n / 2) * Real.exp (-(1 / 4)) := by rw [← Real.exp_add]; congr 1
    rw [e1]
    have e2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have : (inv n : ℝ) * Real.sqrt Real.pi = Real.sqrt 2 / 2 * (Real.sqrt n ^ n * Real.exp (Real.sqrt n - n / 2) * ∫ s, ff n s) := by
      rw [h1]
      calc (inv n : ℝ) * Real.sqrt Real.pi = (Real.sqrt 2 * Real.sqrt 2) / 2 * ((inv n : ℝ) * Real.sqrt Real.pi) := by rw [e2]; ring
        _ = _ := by ring
    calc (inv n : ℝ) * (Real.exp (-(1 / 4)) * Real.sqrt Real.pi) = ((inv n : ℝ) * Real.sqrt Real.pi) * Real.exp (-(1 / 4)) := by ring
      _ = _ := by rw [this]; ring
  rw [h4]
  field_simp

/-! ### ratios of involution numbers -/

lemma inv_pos (n : ℕ) : 0 < inv n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [inv]
    · rw [inv_rec]; have := ih n (by omega); omega

lemma ratio_bd (n : ℕ) : Real.sqrt ((n:ℝ) + 1) * inv n ≤ inv (n + 1) ∧ (inv (n + 1) : ℝ) ≤ (1 + Real.sqrt n) * inv n := by
  induction n with
  | zero => simp [inv]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hi : (0:ℝ) < inv n := by exact_mod_cast inv_pos n
    have hi1 : (0:ℝ) < inv (n + 1) := by exact_mod_cast inv_pos (n + 1)
    have hr : (inv (n + 1 + 1) : ℝ) = inv (n + 1) + ((n:ℝ) + 1) * inv n := by rw [inv_rec, Nat.add_sub_cancel]; push_cast; ring
    have ht : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hn2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
    have hs1 : 0 < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hs2 : Real.sqrt ((n:ℝ) + 1) * Real.sqrt ((n:ℝ) + 1) = n + 1 := Real.mul_self_sqrt (by positivity)
    push_cast
    rw [hr]
    constructor
    · -- √(n+2) ≤ 1 + (n+1)/(1+√n)
      set t := Real.sqrt n with htd
      have hA : Real.sqrt ((n:ℝ) + 1 + 1) ≤ 1 + (n + 1) / (1 + t) := by
        rw [Real.sqrt_le_left (by positivity)]
        have e : 1 + ((n:ℝ) + 1) / (1 + t) = (t ^ 2 + t + 2) / (1 + t) := by rw [← hn2]; field_simp; ring
        rw [e, div_pow, le_div_iff₀ (by positivity), ← hn2]
        nlinarith [sq_nonneg t]
      have hB : ((n:ℝ) + 1) / (1 + t) * inv (n + 1) ≤ (n + 1) * inv n := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : ((n:ℝ) + 1) * inv (n + 1) ≤ (n + 1) * ((1 + t) * inv n) := mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      have hC := mul_le_mul_of_nonneg_right hA hi1.le
      nlinarith
    · have : ((n:ℝ) + 1) * inv n ≤ Real.sqrt ((n:ℝ) + 1) * inv (n + 1) := by
        have h3 := mul_le_mul_of_nonneg_left h1 hs1.le
        rw [← mul_assoc, hs2] at h3; exact h3
      linarith

noncomputable def xx (n : ℕ) : ℝ := (inv n : ℝ) / inv (n + 1)

lemma xx_lim : Tendsto (fun n : ℕ => Real.sqrt n * xx n) atTop (𝓝 1) := by
  have hqt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ => 1 - 1 / (1 + Real.sqrt n)) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 / (1 + Real.sqrt n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hqt)
    simpa using this.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards with n
    have h := (ratio_bd n).2
    have hi : (0:ℝ) < inv n := by exact_mod_cast inv_pos n
    have hi1 : (0:ℝ) < inv (n + 1) := by exact_mod_cast inv_pos (n + 1)
    have ht : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have e : 1 - 1 / (1 + Real.sqrt n) = Real.sqrt n / (1 + Real.sqrt n) := by field_simp; ring
    rw [e, xx, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hi1]
    have := mul_le_mul_of_nonneg_left h ht
    linarith
  · filter_upwards with n
    have h := (ratio_bd n).1
    have hi : (0:ℝ) < inv n := by exact_mod_cast inv_pos n
    have hi1 : (0:ℝ) < inv (n + 1) := by exact_mod_cast inv_pos (n + 1)
    have h2 : Real.sqrt n ≤ Real.sqrt ((n:ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    rw [xx, ← mul_div_assoc, div_le_one hi1]
    have := mul_le_mul_of_nonneg_right h2 hi.le
    linarith

lemma sqrt_shift (j : ℕ) : Tendsto (fun n : ℕ => Real.sqrt n / Real.sqrt ((n - j : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (((n - j : ℕ) : ℝ) / n)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 - (j:ℝ) / n) atTop (𝓝 (1 - 0)) := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_sub 1
    rw [sub_zero] at h
    have := (Real.continuous_sqrt.tendsto 1).comp h
    rw [Real.sqrt_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Function.comp]
    congr 1
    rw [Nat.cast_sub hn.le]; field_simp
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr fun n => ?_
  rw [Real.sqrt_div (by positivity), inv_div]

/-- `√n · inv (n-j-1)/inv (n-j) → 1` -/
lemma step1 (j : ℕ) : Tendsto (fun n : ℕ => Real.sqrt n * xx (n - (j + 1))) atTop (𝓝 1) := by
  have h := (xx_lim.comp (tendsto_sub_atTop_nat (j + 1))).mul (sqrt_shift (j + 1))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (j + 1)] with n hn
  have : Real.sqrt ((n - (j + 1) : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n - (j + 1)))).ne'
  simp only [Function.comp]
  field_simp

lemma L1 (j : ℕ) : Tendsto (fun n : ℕ => Real.sqrt n ^ j * (inv (n - j) : ℝ) / inv n) atTop (𝓝 1) := by
  induction j with
  | zero =>
    refine tendsto_const_nhds.congr fun n => ?_
    have : (0:ℝ) < inv n := by exact_mod_cast inv_pos n
    simp [this.ne']
  | succ j ih =>
    have h := ih.mul (step1 j)
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (j + 1)] with n hn
    have h1 : (0:ℝ) < inv (n - j) := by exact_mod_cast inv_pos _
    have h2 : (0:ℝ) < inv n := by exact_mod_cast inv_pos _
    have e : n - (j + 1) + 1 = n - j := by omega
    unfold xx
    rw [e, pow_succ]
    field_simp

/-- one double step, to second order -/
lemma step2 (j : ℕ) : Tendsto (fun n : ℕ => Real.sqrt n * ((n:ℝ) * inv (n - (j + 2)) / inv (n - j) - 1)) atTop (𝓝 (-1)) := by
  have hqt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n : ℕ => (n:ℝ) / ((n - (j + 1) : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := (sqrt_shift (j + 1)).pow 2
    rw [one_pow] at h
    refine h.congr fun n => ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hB : Tendsto (fun n : ℕ => Real.sqrt n * ((n:ℝ) / ((n - (j + 1) : ℕ) : ℝ) - 1)) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => ((j:ℝ) + 1) / Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hqt
    have h := hz.mul hA
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (j + 1)] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have hq2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have hd : (0:ℝ) < ((n - (j + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - (j + 1))
    have e : (n:ℝ) / ((n - (j + 1) : ℕ) : ℝ) - 1 = ((j:ℝ) + 1) / ((n - (j + 1) : ℕ) : ℝ) := by
      rw [div_sub_one hd.ne']; congr 1
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, div_mul_div_comm, ← mul_div_assoc, div_eq_div_iff (by positivity) hd.ne']
    linear_combination (-((j:ℝ) + 1) * ((n - (j + 1) : ℕ) : ℝ)) * hq2
  have h := hB.sub ((step1 j).mul hA)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (j + 2)] with n hn
  have h1 : (0:ℝ) < inv (n - j) := by exact_mod_cast inv_pos _
  have hd : (0:ℝ) < ((n - (j + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - (j + 1))
  have hr : (inv (n - j) : ℝ) = inv (n - (j + 1)) + ((n - (j + 1) : ℕ) : ℝ) * inv (n - (j + 2)) := by
    have h3 := inv_rec (n - (j + 1))
    rw [show n - (j + 1) + 1 = n - j by omega, show n - (j + 1) - 1 = n - (j + 2) by omega] at h3
    rw [h3]; push_cast; ring
  have e : n - (j + 1) + 1 = n - j := by omega
  have hx : xx (n - (j + 1)) = (inv (n - (j + 1)) : ℝ) / inv (n - j) := by unfold xx; rw [e]
  rw [hx]
  have e2 : (inv (n - (j + 1)) : ℝ) = inv (n - j) - ((n - (j + 1) : ℕ) : ℝ) * inv (n - (j + 2)) := by rw [hr]; ring
  rw [e2]
  field_simp
  ring

lemma L2 (k : ℕ) : Tendsto (fun n : ℕ => Real.sqrt n * ((n:ℝ) ^ k * inv (n - 2 * k) / inv n - 1)) atTop (𝓝 (-(k:ℝ))) ∧
    Tendsto (fun n : ℕ => (n:ℝ) ^ k * inv (n - 2 * k) / inv n) atTop (𝓝 1) := by
  have hqt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hgen : ∀ (f : ℕ → ℝ) (c : ℝ), Tendsto (fun n : ℕ => Real.sqrt n * (f n - 1)) atTop (𝓝 c) → Tendsto f atTop (𝓝 1) := by
    intro f c h
    have h1 := (h.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hqt)).add_const 1
    rw [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hqt.eventually_gt_atTop 0] with n hn
    simp only [Function.comp]; field_simp; ring
  suffices h : Tendsto (fun n : ℕ => Real.sqrt n * ((n:ℝ) ^ k * inv (n - 2 * k) / inv n - 1)) atTop (𝓝 (-(k:ℝ))) from ⟨h, hgen _ _ h⟩
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr fun n => ?_
    have : (0:ℝ) < inv n := by exact_mod_cast inv_pos n
    simp [this.ne']
  | succ k ih =>
    have h2 := step2 (2 * k)
    have h3 := hgen _ _ h2
    have h := (ih.mul h3).add h2
    have e : -(k:ℝ) * 1 + -1 = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e] at h
    refine h.congr fun n => ?_
    have h1 : (0:ℝ) < inv (n - 2 * k) := by exact_mod_cast inv_pos _
    have h4 : (0:ℝ) < inv n := by exact_mod_cast inv_pos _
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]
    field_simp
    ring

/-! ### the sums -/

lemma choose_lim (i k : ℕ) : Tendsto (fun n : ℕ => (((n - k : ℕ).choose i : ℕ) : ℝ) / (n:ℝ) ^ i) atTop (𝓝 (1 / i.factorial)) ∧
    Tendsto (fun n : ℕ => Real.sqrt n * ((((n - k : ℕ).choose i : ℕ) : ℝ) / (n:ℝ) ^ i - 1 / i.factorial)) atTop (𝓝 0) := by
  have hqt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hqt
  suffices h : Tendsto (fun n : ℕ => Real.sqrt n * ((((n - k : ℕ).choose i : ℕ) : ℝ) / (n:ℝ) ^ i - 1 / i.factorial)) atTop (𝓝 0) by
    refine ⟨?_, h⟩
    have h1 := (h.mul hz).add_const (1 / (i.factorial : ℝ))
    rw [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hqt.eventually_gt_atTop 0] with n hn
    field_simp; ring
  induction i with
  | zero => simp
  | succ i ih =>
    have hlim : Tendsto (fun n : ℕ => (((n - k : ℕ).choose i : ℕ) : ℝ) / (n:ℝ) ^ i) atTop (𝓝 (1 / i.factorial)) := by
      have h1 := (ih.mul hz).add_const (1 / (i.factorial : ℝ))
      rw [mul_zero, zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [hqt.eventually_gt_atTop 0] with n hn
      field_simp; ring
    have h2 : Tendsto (fun n : ℕ => -((k:ℝ) + i) / Real.sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hqt
    have h := (ih.add (hlim.mul h2)).const_mul (1 / ((i:ℝ) + 1))
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (k + i + 1)] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have hq2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have hc : (((n - k : ℕ).choose (i + 1) : ℕ) : ℝ) = (((n - k : ℕ).choose i : ℕ) : ℝ) * (n - k - i) / (i + 1) := by
      rw [eq_div_iff (by positivity)]
      have := Nat.choose_succ_right_eq (n - k) i
      have h3 : (((n - k : ℕ).choose (i + 1) : ℕ) : ℝ) * ((i:ℝ) + 1) = (((n - k : ℕ).choose i : ℕ) : ℝ) * ((n - k - i : ℕ) : ℝ) := by exact_mod_cast this
      rw [h3, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [hc, Nat.factorial_succ, pow_succ]
    push_cast
    generalize (((n - k : ℕ).choose i : ℕ) : ℝ) = c
    have hf : (0:ℝ) < i.factorial := by positivity
    have hpw : (0:ℝ) < (n:ℝ) ^ i := by positivity
    have e : -((k:ℝ) + i) / Real.sqrt n = Real.sqrt n * (-((k:ℝ) + i) / n) := by
      rw [div_eq_iff hq.ne']
      have : Real.sqrt n * (-((k:ℝ) + i) / n) * Real.sqrt n = (Real.sqrt n * Real.sqrt n) * (-((k:ℝ) + i) / n) := by ring
      rw [this, hq2]; field_simp
    rw [e]
    field_simp
    ring

lemma Bf_lim (k i : ℕ) (hi : i + 2 ≤ k) : Tendsto (fun n : ℕ => Real.sqrt n * ((Bf i (n - k) : ℝ) / inv n)) atTop (𝓝 0) := by
  have hqt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ ^ (k - i - 1)) atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hqt).pow (k - i - 1)
    rwa [zero_pow (by omega)] at this
  have h := ((choose_lim i k).1.mul (L1 (k + i))).mul hz
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (k + i)] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hq2 : (n:ℝ) ^ i = Real.sqrt n ^ (2 * i) := by rw [pow_mul, Real.sq_sqrt hn0.le]
  have hi0 : (0:ℝ) < inv n := by exact_mod_cast inv_pos n
  unfold Bf
  rw [show n - k - i = n - (k + i) by omega, hq2, inv_pow]
  push_cast
  have e : Real.sqrt n ^ (k + i) = Real.sqrt n ^ (2 * i) * Real.sqrt n ^ (k - i - 1) * Real.sqrt n := by rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [e]
  field_simp

lemma Bf_lim1 (k : ℕ) : Tendsto (fun n : ℕ => Real.sqrt n * ((Bf k (n - (k + 1)) : ℝ) / inv n)) atTop (𝓝 (1 / k.factorial)) := by
  have h := (choose_lim k (k + 1)).1.mul (L1 (2 * k + 1))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * k + 1)] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hq2 : (n:ℝ) ^ k = Real.sqrt n ^ (2 * k) := by rw [pow_mul, Real.sq_sqrt hn0.le]
  have hi0 : (0:ℝ) < inv n := by exact_mod_cast inv_pos n
  unfold Bf
  rw [show n - (k + 1) - k = n - (2 * k + 1) by omega, hq2, pow_succ]
  push_cast
  field_simp

lemma Bf_lim0 (k : ℕ) : Tendsto (fun n : ℕ => Real.sqrt n * ((Bf k (n - k) : ℝ) / inv n - 1 / k.factorial)) atTop (𝓝 (-(k:ℝ) / k.factorial)) := by
  have h := ((choose_lim k k).1.mul (L2 k).1).add (choose_lim k k).2
  have e : 1 / (k.factorial : ℝ) * -(k:ℝ) + 0 = -(k:ℝ) / k.factorial := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * k)] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hi0 : (0:ℝ) < inv n := by exact_mod_cast inv_pos n
  unfold Bf
  rw [show n - k - k = n - 2 * k by omega]
  push_cast
  field_simp
  ring

/-- number of paths from a column of height `k` -/
noncomputable def AA (k m : ℕ) : ℕ := ∑ i ∈ range (k + 1), Bf i m

theorem AA_lim (k : ℕ) : Tendsto (fun n : ℕ => Real.sqrt n * ((AA k (n - k) : ℝ) / inv n - 1 / k.factorial)) atTop (𝓝 0) := by
  have hmain := Bf_lim0 k
  rcases k with _ | k
  · have e : ((0:ℕ):ℝ) = 0 := by simp
    refine Tendsto.congr (fun n => ?_) (by simpa using hmain)
    unfold AA; simp [Bf]
  · have hsum : Tendsto (fun n : ℕ => ∑ i ∈ range k, Real.sqrt n * ((Bf i (n - (k + 1)) : ℝ) / inv n)) atTop (𝓝 (∑ i ∈ range k, (0:ℝ))) :=
      tendsto_finsetSum _ fun i hi => Bf_lim (k + 1) i (by rw [mem_range] at hi; omega)
    rw [sum_const_zero] at hsum
    have h := (hsum.add (Bf_lim1 k)).add hmain
    have e : (0:ℝ) + 1 / k.factorial + -((k + 1 : ℕ) : ℝ) / (k + 1).factorial = 0 := by
      rw [Nat.factorial_succ]; push_cast
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      have : (k:ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [e] at h
    refine h.congr fun n => ?_
    unfold AA
    rw [sum_range_succ, sum_range_succ]
    push_cast
    rw [← mul_sum, ← sum_div]
    ring

/-- The analytic conclusion. -/
theorem concl (k : ℕ) (hk : 1 ≤ k) (T : ℕ → ℕ) (hT : ∀ n, k + 1 ≤ n → (T n : ℤ) = AA k (n - k) - AA (k + 1) (n - (k + 1)))
    (M : ℕ → ℝ) (hM : ∀ n, 1 ≤ n → M n = M0 n * (1 / (((k:ℝ) + 1) * ((k - 1).factorial : ℝ)))) :
    Asymptotics.IsLittleO atTop (fun n : ℕ => (T n : ℝ) / M n - 1 - 7 / (24 * Real.sqrt n)) (fun n : ℕ => 1 / Real.sqrt n) := by
  have hqt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  set c : ℝ := 1 / (((k:ℝ) + 1) * ((k - 1).factorial : ℝ)) with hc
  have hc0 : 0 < c := by positivity
  have hcc : 1 / (k.factorial : ℝ) - 1 / ((k + 1).factorial : ℝ) = c := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hc, Nat.add_sub_cancel, Nat.factorial_succ (j + 1), Nat.factorial_succ j]; push_cast
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    have h1 : (j:ℝ) + 1 ≠ 0 := by positivity
    have h2 : (j:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp; ring
  have h1 : Tendsto (fun n : ℕ => Real.sqrt n * ((T n : ℝ) / inv n / c - 1)) atTop (𝓝 0) := by
    have h := ((AA_lim k).sub (AA_lim (k + 1))).const_mul (1 / c)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hT' : (T n : ℝ) = AA k (n - k) - AA (k + 1) (n - (k + 1)) := by exact_mod_cast hT n hn
    have hi : (inv n : ℝ) ≠ 0 := by exact_mod_cast (inv_pos n).ne'
    have e1 : ((AA k (n - k) : ℝ) - AA (k + 1) (n - (k + 1))) / inv n / c - 1 = c⁻¹ * (((AA k (n - k) : ℝ) / inv n - 1 / k.factorial) - ((AA (k + 1) (n - (k + 1)) : ℝ) / inv n - 1 / (k + 1).factorial)) := by
      have e2 : ((AA k (n - k) : ℝ) / inv n - 1 / k.factorial) - ((AA (k + 1) (n - (k + 1)) : ℝ) / inv n - 1 / (k + 1).factorial) = ((AA k (n - k) : ℝ) - AA (k + 1) (n - (k + 1))) / inv n - c := by rw [← hcc]; ring
      rw [e2, mul_sub, inv_mul_cancel₀ hc0.ne']; ring
    rw [hT', e1]
    simp only [one_div]
    ring
  have h2 := inv_asymp
  have h3 : Tendsto (fun n : ℕ => (inv n : ℝ) / M0 n) atTop (𝓝 1) := by
    have h4 := (h2.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hqt)).add_const 1
    rw [mul_zero, zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [hqt.eventually_gt_atTop 0] with n hn
    simp only [Function.comp]; field_simp; ring
  have h5 : Tendsto (fun n : ℕ => Real.sqrt n * ((T n : ℝ) / M n - 1)) atTop (𝓝 (7 / 24)) := by
    have h := (h1.mul h3).add h2
    rw [zero_mul, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hM0 := M0_pos n hn
    have hi : (0:ℝ) < inv n := by exact_mod_cast inv_pos n
    rw [hM n hn]
    field_simp
    ring
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have h6 := h5.sub_const (7 / 24)
    rw [sub_self] at h6
    refine h6.congr' ?_
    filter_upwards [hqt.eventually_gt_atTop 0] with n hn
    field_simp
  · filter_upwards [hqt.eventually_gt_atTop 0] with n hn h0
    exact absurd h0 (by positivity)

end YT

open YT Finset Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a238802.main := by
  intro k hk
  refine concl k hk (fun n => OMA.S_oeis_a238802.T n k) (fun n hn => ?_) (OMA.S_oeis_a238802.M k) (fun n hn => ?_)
  · have hl := link k n hn
    rw [cnt_col n (n - k) k (by omega), cnt_col n (n - (k + 1)) (k + 1) (by omega)] at hl
    unfold AA
    rw [← hl]
    have : OMA.S_oeis_a238802.T n k = Nat.card {w : Fin n → Fin n // IsB n w ∧ (univ.filter fun i : Fin n => (w i).val = i.val).card = k} := by
      classical
      unfold OMA.S_oeis_a238802.T
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine congrArg card (filter_congr fun w _ => ?_)
      exact Iff.rfl
    rw [this]
  · have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    unfold OMA.S_oeis_a238802.M M0
    have e : (n : ℝ) ^ ((n : ℝ) / 2) = Real.sqrt n ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; ring
    rw [e]
    have : (0:ℝ) < ((k - 1).factorial : ℝ) := by positivity
    field_simp
