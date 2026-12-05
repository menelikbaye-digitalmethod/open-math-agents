import OMAStatements.S_oeis_a026270
import Mathlib

namespace OMA.S_oeis_a026270_Proof

open Finset

private def T : ℕ → ℤ → ℤ
  | 0, z => if z = 0 then 1 else 0
  | L + 1, z => T L (z - 1) + T L z + T L (z + 1)

private lemma T_neg (L : ℕ) : ∀ z : ℤ, T L (-z) = T L z := by
  induction L with
  | zero =>
    intro z
    simp [T]
  | succ L ih =>
    intro z
    simp only [T]
    have h1 : -z - 1 = -(z + 1) := by ring
    have h2 : -z + 1 = -(z - 1) := by ring
    rw [h1, h2, ih (z + 1), ih z, ih (z - 1)]
    ring

private lemma T_deriv (L : ℕ) :
    ∀ z : ℤ, z * T (L + 1) z = ((L : ℤ) + 1) * (T L (z - 1) - T L (z + 1)) := by
  induction L with
  | zero =>
    intro z
    simp only [T, Nat.cast_zero, zero_add, one_mul]
    by_cases h1 : z - 1 = 0
    · have hz : z = 1 := by omega
      subst hz; norm_num
    · by_cases h2 : z = 0
      · subst h2; norm_num
      · by_cases h3 : z + 1 = 0
        · have hz : z = -1 := by omega
          subst hz; norm_num
        · simp [h1, h2, h3]
  | succ L ih =>
    intro z
    have hT2 : T (L + 2) z = T (L + 1) (z - 1) + T (L + 1) z + T (L + 1) (z + 1) := rfl
    have hTm : T (L + 1) (z - 1) = T L (z - 1 - 1) + T L (z - 1) + T L (z - 1 + 1) := rfl
    have hTp : T (L + 1) (z + 1) = T L (z + 1 - 1) + T L (z + 1) + T L (z + 1 + 1) := rfl
    have h1 := ih (z - 1)
    have h2 := ih z
    have h3 := ih (z + 1)
    have hmid1 : z - 1 + 1 = z := by ring
    have hmid2 : z + 1 - 1 = z := by ring
    rw [hmid1] at h1 hTm
    rw [hmid2] at h3 hTp
    push_cast
    linear_combination z * hT2 + h1 + h2 + h3 - ((L : ℤ) + 1) * hTm + ((L : ℤ) + 1) * hTp

private def M (L : ℕ) : ℤ := T L 0 - T L 2

private lemma motzkin_rec (L : ℕ) (hL : 2 ≤ L) :
    ((L : ℤ) + 2) * M L - (2 * (L : ℤ) + 1) * M (L - 1) - 3 * ((L : ℤ) - 1) * M (L - 2) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  have hsub2 : k + 2 - 2 = k := by omega
  rw [hsub1, hsub2]
  have hd1 := T_deriv (k + 1) 1
  have hd2 := T_deriv (k + 1) 2
  have hd1' := T_deriv k 1
  have hT0 : T (k + 2) 0 = T (k + 1) 0 + 2 * T (k + 1) 1 := by
    change T (k + 1) (0 - 1) + T (k + 1) 0 + T (k + 1) (0 + 1) = _
    rw [zero_sub, zero_add, T_neg (k + 1) 1]
    ring
  have hT1 : T (k + 2) 1 = T (k + 1) 0 + T (k + 1) 1 + T (k + 1) 2 := by
    change T (k + 1) (1 - 1) + T (k + 1) 1 + T (k + 1) (1 + 1) = _
    norm_num
  have hT2 : T (k + 2) 2 = T (k + 1) 1 + T (k + 1) 2 + T (k + 1) 3 := by
    change T (k + 1) (2 - 1) + T (k + 1) 2 + T (k + 1) (2 + 1) = _
    norm_num
  unfold M
  norm_num at hd1 hd2 hd1'
  push_cast at hd1 hd2 hd1' ⊢
  linear_combination ((k : ℤ) + 4) * hT0 - ((k : ℤ) + 2) * hT2 - hd2 + hd1 - hT1 + 3 * hd1'

private def W2 : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a = b then 1 else 0
  | L + 1, a, b => (if 0 < a then W2 L (a - 1) b else 0) + W2 L a b + W2 L (a + 1) b

private lemma W2_eq_T (L : ℕ) :
    ∀ h : ℕ, (W2 L h 0 : ℤ) = T L (h : ℤ) - T L ((h : ℤ) + 2) := by
  induction L with
  | zero =>
    intro h
    cases h with
    | zero => simp [W2, T]
    | succ h =>
      simp only [W2, T, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero]
      push_cast
      have h1 : (h : ℤ) + 1 ≠ 0 := by omega
      have h2 : (h : ℤ) + 1 + 2 ≠ 0 := by omega
      simp [h1, h2]
  | succ L ih =>
    intro h
    cases h with
    | zero =>
      simp only [W2, lt_self_iff_false, ↓reduceIte, zero_add, Nat.cast_add, ih 0, ih 1, T]
      have hneg := T_neg L 1
      norm_num at hneg ⊢
      linarith
    | succ h =>
      simp only [W2, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
        ih h, ih (h + 1), ih (h + 2), T]
      push_cast
      have e1 : (h : ℤ) + 1 - 1 = (h : ℤ) := by ring
      have e2 : (h : ℤ) + 1 + 1 = (h : ℤ) + 2 := by ring
      have e3 : (h : ℤ) + 1 + 2 - 1 = (h : ℤ) + 2 := by ring
      have e4 : (h : ℤ) + 1 + 2 = (h : ℤ) + 3 := by ring
      have e5 : (h : ℤ) + 3 + 1 = (h : ℤ) + 4 := by ring
      have e6 : (h : ℤ) + 2 + 2 = (h : ℤ) + 4 := by ring
      rw [e1, e2, e3, e4, e5, e6]
      ring

private def walks : ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, a, b => if a = b then {[a]} else ∅
  | L + 1, a, b =>
      (if 0 < a then (walks L (a - 1) b).image (fun l => a :: l) else ∅) ∪
      (walks L a b).image (fun l => a :: l) ∪
      (walks L (a + 1) b).image (fun l => a :: l)

private lemma mem_walks (L : ℕ) :
    ∀ (a b : ℕ) (l : List ℕ),
      l ∈ walks L a b ↔
        l.length = L + 1 ∧ l.head? = some a ∧ l.getLast? = some b ∧ OMA.S_oeis_a026270.stepsOk l := by
  induction L with
  | zero =>
    intro a b l
    simp only [walks]
    split_ifs with hab
    · subst hab
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; simp [OMA.S_oeis_a026270.stepsOk]
      · rintro ⟨hlen, hhead, _, _⟩
        cases l with
        | nil => simp at hlen
        | cons x xs =>
          cases xs with
          | nil => simp at hhead; subst hhead; rfl
          | cons _ _ => simp at hlen
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hlen, hhead, hlast, _⟩
      cases l with
      | nil => simp at hlen
      | cons x xs =>
        cases xs with
        | nil => simp at hhead hlast; exact hab (hhead.symm.trans hlast)
        | cons _ _ => simp at hlen
  | succ L ih =>
    intro a b l
    simp only [walks, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h1 | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      · split_ifs at h1 with ha
        · rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
          rw [ih (a - 1) b t] at ht
          rcases ht with ⟨hlen, hhead, hlast, hok⟩
          cases t with
          | nil => simp at hlen
          | cons y ys =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            refine ⟨by simp [hlen], by simp, by simpa using hlast, ?_⟩
            simp only [OMA.S_oeis_a026270.stepsOk, hok, and_true]
            rw [Nat.dist]; omega
        · simp at h1
      · rw [ih a b t] at ht
        rcases ht with ⟨hlen, hhead, hlast, hok⟩
        cases t with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          refine ⟨by simp [hlen], by simp, by simpa using hlast, ?_⟩
          simp only [OMA.S_oeis_a026270.stepsOk, hok, and_true]
          simp [Nat.dist]
      · rw [ih (a + 1) b t] at ht
        rcases ht with ⟨hlen, hhead, hlast, hok⟩
        cases t with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          refine ⟨by simp [hlen], by simp, by simpa using hlast, ?_⟩
          simp only [OMA.S_oeis_a026270.stepsOk, hok, and_true]
          rw [Nat.dist]; omega
    · rintro ⟨hlen, hhead, hlast, hok⟩
      cases l with
      | nil => simp at hlen
      | cons x t =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst x
        cases t with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [OMA.S_oeis_a026270.stepsOk] at hok
          have hlast' : (y :: ys).getLast? = some b := by simpa using hlast
          have hdist : Nat.dist a y ≤ 1 := hok.1
          rw [Nat.dist] at hdist
          by_cases hy1 : y = a
          · left; right
            refine ⟨y :: ys, ?_, rfl⟩
            rw [ih a b (y :: ys)]
            exact ⟨by simp [hlen], by simp [hy1], hlast', hok.2⟩
          · by_cases hy2 : y = a + 1
            · right
              refine ⟨y :: ys, ?_, rfl⟩
              rw [ih (a + 1) b (y :: ys)]
              exact ⟨by simp [hlen], by simp [hy2], hlast', hok.2⟩
            · left; left
              have ha : 0 < a := by omega
              have hy3 : y = a - 1 := by omega
              rw [if_pos ha]
              refine Finset.mem_image.mpr ⟨y :: ys, ?_, rfl⟩
              rw [ih (a - 1) b (y :: ys)]
              exact ⟨by simp [hlen], by simp [hy3], hlast', hok.2⟩

private lemma card_walks (L : ℕ) : ∀ a b : ℕ, (walks L a b).card = W2 L a b := by
  induction L with
  | zero =>
    intro a b
    simp only [walks, W2]
    split_ifs <;> simp
  | succ L ih =>
    intro a b
    simp only [walks, W2]
    have hhead : ∀ (c : ℕ) (l : List ℕ), l ∈ (walks L c b).image (fun t => a :: t) →
        l.tail.head? = some c := by
      intro c l hl
      rcases Finset.mem_image.mp hl with ⟨t, ht, rfl⟩
      exact ((mem_walks L c b t).mp ht).2.1
    have hd12 : Disjoint (if 0 < a then (walks L (a - 1) b).image (fun l => a :: l) else ∅)
        ((walks L a b).image (fun l => a :: l)) := by
      rw [Finset.disjoint_left]
      intro l hl1 hl2
      split_ifs at hl1 with ha
      · have e1 := hhead (a - 1) l hl1
        have e2 := hhead a l hl2
        rw [e1] at e2; simp at e2; omega
      · simp at hl1
    have hd12_3 : Disjoint ((if 0 < a then (walks L (a - 1) b).image (fun l => a :: l) else ∅) ∪
        (walks L a b).image (fun l => a :: l))
        ((walks L (a + 1) b).image (fun l => a :: l)) := by
      rw [Finset.disjoint_left]
      intro l hl12 hl3
      have e3 := hhead (a + 1) l hl3
      rcases Finset.mem_union.mp hl12 with hl1 | hl2
      · split_ifs at hl1 with ha
        · have e1 := hhead (a - 1) l hl1
          rw [e1] at e3; simp at e3
        · simp at hl1
      · have e2 := hhead a l hl2
        rw [e2] at e3; simp at e3
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
    have hinj : Function.Injective (fun l : List ℕ => a :: l) := fun _ _ h => List.cons.inj h |>.2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj, ih a b, ih (a + 1) b]
    split_ifs with ha
    · rw [Finset.card_image_of_injective _ hinj, ih (a - 1) b]
    · simp

private lemma stepsOk_append {l₁ l₂ : List ℕ} (h1 : OMA.S_oeis_a026270.stepsOk l₁)
    (h2 : OMA.S_oeis_a026270.stepsOk l₂)
    (hjoin : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → Nat.dist a b ≤ 1) :
    OMA.S_oeis_a026270.stepsOk (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h2
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => simp [OMA.S_oeis_a026270.stepsOk]
      | cons y ys =>
        simp only [List.singleton_append, OMA.S_oeis_a026270.stepsOk]
        exact ⟨hjoin x y rfl rfl, h2⟩
    | cons y ys =>
      simp only [List.cons_append, OMA.S_oeis_a026270.stepsOk] at h1 ⊢
      refine ⟨h1.1, ih h1.2 ?_⟩
      intro a b ha hb
      exact hjoin a b (by simpa using ha) hb

private lemma stepsOk_reverse : ∀ l : List ℕ,
    OMA.S_oeis_a026270.stepsOk l → OMA.S_oeis_a026270.stepsOk l.reverse
  | [] => fun _ => trivial
  | [a] => fun _ => trivial
  | a :: b :: rest => fun h => by
    have hrec := stepsOk_reverse (b :: rest) h.2
    rw [List.reverse_cons]
    refine stepsOk_append hrec trivial ?_
    intro x y hx hy
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy
    have hlast : (b :: rest).reverse.getLast? = some b := by simp
    rw [hlast, Option.some.injEq] at hx
    subst hx
    rw [Nat.dist_comm]
    exact h.1

private lemma W2_symm (L a b : ℕ) : W2 L a b = W2 L b a := by
  rw [← card_walks, ← card_walks]
  refine Finset.card_bij (fun l _ => l.reverse) ?_ ?_ ?_
  · intro l hl
    rw [mem_walks] at hl ⊢
    rcases hl with ⟨hlen, hhead, hlast, hok⟩
    exact ⟨by simp [hlen], by simpa using hlast, by simpa using hhead, stepsOk_reverse l hok⟩
  · intro l₁ _ l₂ _ h
    exact List.reverse_injective h
  · intro l hl
    refine ⟨l.reverse, ?_, List.reverse_reverse l⟩
    rw [mem_walks] at hl ⊢
    rcases hl with ⟨hlen, hhead, hlast, hok⟩
    exact ⟨by simp [hlen], by simpa using hlast, by simpa using hhead, stepsOk_reverse l hok⟩

private lemma W2_one_one (m : ℕ) :
    (W2 m 1 1 : ℤ) = M (m + 2) - 2 * M (m + 1) + M m := by
  have h1 : W2 (m + 1) 1 0 = W2 m 1 0 + W2 m 1 1 := by
    rw [W2_symm (m + 1) 1 0, W2_symm m 1 0, W2_symm m 1 1]
    simp [W2]
  have h2 : W2 (m + 1) 0 0 = W2 m 0 0 + W2 m 1 0 := by simp [W2]
  have h3 : W2 (m + 2) 0 0 = W2 (m + 1) 0 0 + W2 (m + 1) 1 0 := by simp [W2]
  have hM : ∀ k : ℕ, (W2 k 0 0 : ℤ) = M k := fun k => by
    simpa [M] using W2_eq_T k 0
  have hz1 : (W2 (m + 1) 1 0 : ℤ) = (W2 m 1 0 : ℤ) + (W2 m 1 1 : ℤ) := by exact_mod_cast h1
  have hz2 : (W2 (m + 1) 0 0 : ℤ) = (W2 m 0 0 : ℤ) + (W2 m 1 0 : ℤ) := by exact_mod_cast h2
  have hz3 : (W2 (m + 2) 0 0 : ℤ) = (W2 (m + 1) 0 0 : ℤ) + (W2 (m + 1) 1 0 : ℤ) := by exact_mod_cast h3
  simp only [hM] at hz2 hz3
  linarith

private lemma stepsOk_getD_le : ∀ (l : List ℕ), OMA.S_oeis_a026270.stepsOk l →
    l.head? = some 0 → ∀ i : ℕ, l.getD i 0 ≤ i := by
  intro l hok hhead i
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead; simp
  | succ i ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp only [OMA.S_oeis_a026270.stepsOk] at hok
        have hstep : ∀ (t : List ℕ), OMA.S_oeis_a026270.stepsOk t →
            ∀ j a, t.head? = some a → t.getD j 0 ≤ a + j := by
          intro t ht j
          induction j generalizing t with
          | zero =>
            intro a ha
            cases t with
            | nil => simp
            | cons u us => simp at ha; subst ha; simp
          | succ j ihj =>
            intro a ha
            cases t with
            | nil => simp
            | cons u us =>
              cases us with
              | nil => simp
              | cons v vs =>
                simp only [List.head?_cons, Option.some.injEq] at ha
                subst u
                simp only [OMA.S_oeis_a026270.stepsOk] at ht
                have hd : Nat.dist a v ≤ 1 := ht.1
                rw [Nat.dist] at hd
                have hrec := ihj (v :: vs) ht.2 v rfl
                simp only [List.getD_cons_succ]
                omega
        have := hstep (0 :: y :: ys) ⟨hok.1, hok.2⟩ (i + 1) 0 rfl
        omega

private lemma a026270_eq_W2 (N : ℕ) (hN : 3 ≤ N) :
    (OMA.S_oeis_a026270.a026270 N : ℤ) = (W2 (N - 1) 1 1 : ℤ) - (W2 (N - 3) 1 1 : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hsub1 : m + 3 - 1 = m + 2 := by omega
  have hsub3 : m + 3 - 3 = m := by omega
  rw [hsub1, hsub3]
  have hnat : OMA.S_oeis_a026270.a026270 (m + 3) + W2 m 1 1 = W2 (m + 2) 1 1 := by
    rw [← card_walks, ← card_walks]
    let good : Finset (List ℕ) := (walks (m + 2) 1 1).filter
      (fun t => ¬ (t.getD 1 0 = 1 ∧ t.getD 2 0 = 1))
    let bad : Finset (List ℕ) := (walks (m + 2) 1 1).filter
      (fun t => t.getD 1 0 = 1 ∧ t.getD 2 0 = 1)
    have hsplit : good.card + bad.card = (walks (m + 2) 1 1).card := by
      have hdisj : Disjoint good bad := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [good, bad, Finset.mem_filter] at ht1 ht2
        exact ht1.2 ht2.2
      have hunion : good ∪ bad = walks (m + 2) 1 1 := by
        ext t
        simp only [good, bad, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbad : bad.card = (walks m 1 1).card := by
      refine Finset.card_bij (fun t _ => t.drop 2) ?_ ?_ ?_
      · intro t ht
        simp only [bad, Finset.mem_filter, mem_walks] at ht
        rcases ht with ⟨⟨hlen, hhead, hlast, hok⟩, ht1, ht2⟩
        cases t with
        | nil => simp at hlen
        | cons a t1 =>
          cases t1 with
          | nil => simp at hlen
          | cons b t2 =>
            cases t2 with
            | nil => simp at hlen
            | cons c t3 =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              simp only [List.getD_cons_succ, List.getD_cons_zero] at ht1 ht2
              subst hhead; subst ht1; subst ht2
              rw [mem_walks]
              simp only [List.drop_succ_cons, List.drop_zero]
              refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, rfl, by simpa using hlast, hok.2.2⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [bad, Finset.mem_filter, mem_walks] at ht₁ ht₂
        rcases ht₁ with ⟨⟨hlen₁, hhead₁, _, _⟩, h11, h12⟩
        rcases ht₂ with ⟨⟨hlen₂, hhead₂, _, _⟩, h21, h22⟩
        cases t₁ with
        | nil => simp at hlen₁
        | cons a₁ u₁ =>
          cases u₁ with
          | nil => simp at hlen₁
          | cons b₁ v₁ =>
            cases t₂ with
            | nil => simp at hlen₂
            | cons a₂ u₂ =>
              cases u₂ with
              | nil => simp at hlen₂
              | cons b₂ v₂ =>
                simp only [List.head?_cons, Option.some.injEq] at hhead₁ hhead₂
                simp only [List.getD_cons_succ, List.getD_cons_zero] at h11 h21
                simp only [List.drop_succ_cons, List.drop_zero] at heq
                subst hhead₁; subst hhead₂; subst h11; subst h21; subst heq; rfl
      · intro u hu
        rw [mem_walks] at hu
        rcases hu with ⟨hlen, hhead, hlast, hok⟩
        cases u with
        | nil => simp at hlen
        | cons c us =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          refine ⟨1 :: 1 :: 1 :: us, ?_, by simp⟩
          simp only [bad, Finset.mem_filter, mem_walks]
          refine ⟨⟨by simp [hlen], rfl, by simpa using hlast, ?_⟩, by simp, by simp⟩
          simp only [OMA.S_oeis_a026270.stepsOk, hok, Nat.dist_self, Nat.zero_le, and_self]
    have hgood : OMA.S_oeis_a026270.a026270 (m + 3) = good.card := by
      classical
      change ((Finset.univ : Finset (Fin (m + 4) → Fin (m + 4))).filter
        (fun s : Fin (m + 4) → Fin (m + 4) => OMA.S_oeis_a026270.validString (m + 3)
          ((List.finRange (m + 4)).map (fun i => (s i).val)))).card = good.card
      refine Finset.card_bij
        (fun s _ => ((List.finRange (m + 4)).map (fun i => (s i).val)).tail)
        ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        set l := (List.finRange (m + 4)).map (fun i => (s i).val)
        rcases hs with ⟨hlen, h0, h1, hlast_n, hok, hcond⟩
        have hl_eq : l = 0 :: l.tail := by
          cases hlc : l with
          | nil => rw [hlc] at hlen; simp at hlen
          | cons a as =>
            rw [hlc] at h0
            simp only [OMA.S_oeis_a026270.nth, List.getD_cons_zero] at h0
            subst h0; rfl
        have ht_len : l.tail.length = m + 3 := by
          have : l.length = m + 4 := hlen
          rw [hl_eq, List.length_cons] at this; omega
        have ht_head : l.tail.head? = some 1 := by
          cases htc : l.tail with
          | nil => rw [htc] at ht_len; simp at ht_len
          | cons b bs =>
            have h1' : l.getD 1 0 = 1 := h1
            rw [hl_eq, htc, List.getD_cons_succ, List.getD_cons_zero] at h1'
            subst h1'; rfl
        have ht_last : l.tail.getLast? = some 1 := by
          rw [List.getLast?_eq_getElem?, ht_len]
          have hidx : l.tail.getD (m + 2) 0 = 1 := by
            have h' : l.getD (m + 3) 0 = 1 := hlast_n
            rw [hl_eq, List.getD_cons_succ] at h'
            exact h'
          have hlt : m + 2 < l.tail.length := by omega
          have hsub : m + 3 - 1 = m + 2 := by omega
          rw [hsub, List.getElem?_eq_getElem hlt]
          have hgd : l.tail.getD (m + 2) 0 = l.tail[m + 2] := List.getD_eq_getElem _ _ hlt
          rw [← hgd, hidx]
        have ht_ok : OMA.S_oeis_a026270.stepsOk l.tail := by
          rw [hl_eq] at hok
          cases htc : l.tail with
          | nil => simp [OMA.S_oeis_a026270.stepsOk]
          | cons b bs => rw [htc] at hok; exact hok.2
        have hnotbad : ¬ (l.tail.getD 1 0 = 1 ∧ l.tail.getD 2 0 = 1) := by
          rintro ⟨he1, he2⟩
          have hl2 : OMA.S_oeis_a026270.nth l 2 = 1 := by
            unfold OMA.S_oeis_a026270.nth; rw [hl_eq, List.getD_cons_succ]; exact he1
          have hl3 : OMA.S_oeis_a026270.nth l 3 = 1 := by
            unfold OMA.S_oeis_a026270.nth; rw [hl_eq, List.getD_cons_succ]; exact he2
          have := hcond hl2
          rw [hl2, hl3, Nat.dist_self] at this
          omega
        simp only [good, Finset.mem_filter, mem_walks]
        exact ⟨⟨ht_len, ht_head, ht_last, ht_ok⟩, hnotbad⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        have hlist_eq : (List.finRange (m + 4)).map (fun i => (s₁ i).val) =
            (List.finRange (m + 4)).map (fun i => (s₂ i).val) := by
          have h0₁ : ((List.finRange (m + 4)).map (fun i => (s₁ i).val)).head? = some 0 := by
            have := hs₁.2.1
            cases hc : (List.finRange (m + 4)).map (fun i => (s₁ i).val) with
            | nil => simp at hc
            | cons a as => rw [hc] at this; simp [OMA.S_oeis_a026270.nth] at this; subst this; rfl
          have h0₂ : ((List.finRange (m + 4)).map (fun i => (s₂ i).val)).head? = some 0 := by
            have := hs₂.2.1
            cases hc : (List.finRange (m + 4)).map (fun i => (s₂ i).val) with
            | nil => simp at hc
            | cons a as => rw [hc] at this; simp [OMA.S_oeis_a026270.nth] at this; subst this; rfl
          cases hc₁ : (List.finRange (m + 4)).map (fun i => (s₁ i).val) with
          | nil => rw [hc₁] at h0₁; simp at h0₁
          | cons a₁ as₁ =>
            cases hc₂ : (List.finRange (m + 4)).map (fun i => (s₂ i).val) with
            | nil => rw [hc₂] at h0₂; simp at h0₂
            | cons a₂ as₂ =>
              rw [hc₁] at h0₁ heq; rw [hc₂] at h0₂ heq
              simp at h0₁ h0₂ heq
              subst h0₁; subst h0₂; subst heq; rfl
        funext i
        apply Fin.ext
        have hget := congrArg (fun l => l.getD i.val 0) hlist_eq
        have hlt : i.val < ((List.finRange (m + 4)).map (fun j => (s₁ j).val)).length := by
          simp [i.isLt]
        have hlt2 : i.val < ((List.finRange (m + 4)).map (fun j => (s₂ j).val)).length := by
          simp [i.isLt]
        rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt2] at hget
        simpa using hget
      · intro t ht
        simp only [good, Finset.mem_filter, mem_walks] at ht
        rcases ht with ⟨⟨hlen, hhead, hlast, hok⟩, hnotbad⟩
        let l : List ℕ := 0 :: t
        have hl_ok : OMA.S_oeis_a026270.stepsOk l := by
          cases t with
          | nil => simp at hlen
          | cons b bs =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            exact ⟨by simp [Nat.dist], hok⟩
        have hbound : ∀ i : Fin (m + 4), l.getD i.val 0 < m + 4 := by
          intro i
          have hle := stepsOk_getD_le l hl_ok rfl i.val
          omega
        let s : Fin (m + 4) → Fin (m + 4) := fun i => ⟨l.getD i.val 0, hbound i⟩
        have hmap : (List.finRange (m + 4)).map (fun i => (s i).val) = l := by
          apply List.ext_getElem
          · simp [l, hlen]
          · intro idx h1 h2
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, s]
            rw [List.getD_eq_getElem _ _ h2]
        refine ⟨s, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmap]
          refine ⟨by simp [l, hlen], by simp [OMA.S_oeis_a026270.nth, l], ?_, ?_, hl_ok, ?_⟩
          · cases t with
            | nil => simp at hlen
            | cons b bs =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead; simp [OMA.S_oeis_a026270.nth, l]
          · unfold OMA.S_oeis_a026270.nth
            simp only [l, List.getD_cons_succ]
            rw [List.getLast?_eq_getElem?, hlen] at hlast
            have hlt : m + 2 < t.length := by omega
            have hsub : m + 2 + 1 - 1 = m + 2 := by omega
            rw [hsub, List.getElem?_eq_getElem hlt, Option.some.injEq] at hlast
            rw [List.getD_eq_getElem _ _ hlt]
            exact hlast
          · intro hl2
            unfold OMA.S_oeis_a026270.nth at hl2 ⊢
            simp only [l, List.getD_cons_succ] at hl2 ⊢
            have hne2 : t.getD 2 0 ≠ 1 := fun h => hnotbad ⟨hl2, h⟩
            cases t with
            | nil => simp at hlen
            | cons b t1 =>
              cases t1 with
              | nil => simp at hlen
              | cons c t2 =>
                cases t2 with
                | nil => simp at hlen
                | cons d t3 =>
                  simp only [List.getD_cons_succ, List.getD_cons_zero] at hl2 hne2 ⊢
                  subst hl2
                  have hd : Nat.dist 1 d ≤ 1 := hok.2.1
                  rw [Nat.dist] at hd ⊢
                  omega
        · rw [hmap]; rfl
    linarith
  linarith [show (OMA.S_oeis_a026270.a026270 (m + 3) : ℤ) + (W2 m 1 1 : ℤ) = (W2 (m + 2) 1 1 : ℤ) by exact_mod_cast hnat]

private lemma a_eq_M (N : ℕ) (hN : 3 ≤ N) :
    (OMA.S_oeis_a026270.a026270 N : ℤ) = M (N + 1) - 2 * M N + 2 * M (N - 2) - M (N - 3) := by
  rw [a026270_eq_W2 N hN, W2_one_one (N - 1), W2_one_one (N - 3)]
  have e1 : N - 1 + 2 = N + 1 := by omega
  have e2 : N - 1 + 1 = N := by omega
  have e3 : N - 3 + 2 = N - 1 := by omega
  have e4 : N - 3 + 1 = N - 2 := by omega
  rw [e1, e2, e3, e4]
  ring

private lemma main_proof (n : ℕ) (hn : 5 ≤ n) :
    ((n + 3 : ℕ) : ℤ) * (OMA.S_oeis_a026270.a026270 n : ℤ) +
      3 * (-(n + 1) : ℤ) * (OMA.S_oeis_a026270.a026270 (n - 1) : ℤ) +
      (-(n + 1) : ℤ) * (OMA.S_oeis_a026270.a026270 (n - 2) : ℤ) +
      3 * ((n - 5 : ℕ) : ℤ) * (OMA.S_oeis_a026270.a026270 (n - 3) : ℤ) = 0 := by
  by_cases hn5 : n = 5
  · subst hn5
    rw [a_eq_M 5 (by omega), a_eq_M 4 (by omega), a_eq_M 3 (by omega)]
    have hM0 : M 0 = 1 := by decide
    have hM1 : M 1 = 1 := by decide
    have hM2 : M 2 = 2 := by decide
    have hM3 : M 3 = 4 := by decide
    have hM4 : M 4 = 9 := by decide
    have hM5 : M 5 = 21 := by decide
    have hM6 : M 6 = 51 := by decide
    norm_num [hM0, hM1, hM2, hM3, hM4, hM5, hM6]
  · have hn6 : 6 ≤ n := by omega
    rw [a_eq_M n (by omega), a_eq_M (n - 1) (by omega),
      a_eq_M (n - 2) (by omega), a_eq_M (n - 3) (by omega)]
    have r1 := motzkin_rec (n + 1) (by omega)
    have r0 := motzkin_rec n (by omega)
    have rm1 := motzkin_rec (n - 1) (by omega)
    have rm2 := motzkin_rec (n - 2) (by omega)
    have rm3 := motzkin_rec (n - 3) (by omega)
    have rm4 := motzkin_rec (n - 4) (by omega)
    have s0 : n + 1 - 1 = n := by omega
    have s1 : n + 1 - 2 = n - 1 := by omega
    have s2 : n - 1 + 1 = n := by omega
    have s3 : n - 1 - 1 = n - 2 := by omega
    have s4 : n - 1 - 2 = n - 3 := by omega
    have s5 : n - 1 - 3 = n - 4 := by omega
    have s6 : n - 2 + 1 = n - 1 := by omega
    have s7 : n - 2 - 1 = n - 3 := by omega
    have s8 : n - 2 - 2 = n - 4 := by omega
    have s9 : n - 2 - 3 = n - 5 := by omega
    have s10 : n - 3 + 1 = n - 2 := by omega
    have s11 : n - 3 - 1 = n - 4 := by omega
    have s12 : n - 3 - 2 = n - 5 := by omega
    have s13 : n - 3 - 3 = n - 6 := by omega
    have s14 : n - 4 - 1 = n - 5 := by omega
    have s15 : n - 4 - 2 = n - 6 := by omega
    rw [s0, s1] at r1
    rw [s3, s4] at rm1
    rw [s7, s8] at rm2
    rw [s11, s12] at rm3
    rw [s14, s15] at rm4
    rw [s2, s4, s5, s6, s8, s9, s10, s12, s13]
    have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have c2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have c4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    have c5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
    push_cast at r1 r0 rm1 rm2 rm3 rm4 ⊢
    rw [c1] at rm1
    rw [c2] at rm2
    rw [c3] at rm3
    rw [c4] at rm4
    rw [c5]
    linear_combination r1 - 3 * r0 + 2 * rm1 + 2 * rm2 - 3 * rm3 + rm4

end OMA.S_oeis_a026270_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a026270.main :=
  OMA.S_oeis_a026270_Proof.main_proof
