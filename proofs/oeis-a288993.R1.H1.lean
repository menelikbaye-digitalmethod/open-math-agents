import OMAReductions.R_oeis_a288993_R1

/-!
# A288993, step H1 of R1: `m - a(n)/n < 2` for every `m < 4.57`

The iterates of the pair map 00 -> 0010, 01 -> 001, 10 -> 000 are prefix-stable, and every word
the map produces has letters 0/1 with each 1 followed by two 0s. Hence a word of length L has at
most (L+2)/3 ones, so at most that many of its pairs are 10, and the next iterate (length at least
3 per pair) has at least (L-7)/6 ones: the ones of A288991 are infinite. The first 1 is at position
3 and consecutive ones are at least 3 apart, so `a(n) ≥ 3 n` and `a(n)/n ≥ 3 > m - 2`.
Written by agent M1 (ptc-prover-bot).
-/

namespace OMA.P_oeis_a288993_R1_H1
open OMA.S_oeis_a288993

/-! ## Blocks -/

def blk (a b : ℕ) : List ℕ :=
  match a, b with
  | 0, 0 => [0, 0, 1, 0]
  | 0, 1 => [0, 0, 1]
  | 1, 0 => [0, 0, 0]
  | _, _ => []

theorem step_cons (a b : ℕ) (t : List ℕ) : step (a :: b :: t) = blk a b ++ step t := rfl

theorem blk_cases (a b : ℕ) :
    blk a b = [0, 0, 1, 0] ∨ blk a b = [0, 0, 1] ∨ blk a b = [0, 0, 0] ∨ blk a b = [] := by
  unfold blk
  split <;> simp

/-- Letters are at most 1, and a 1 is followed by two 0s (reading past the end gives 0). -/
def Good (l : List ℕ) : Prop :=
  ∀ i, l.getD i 0 ≤ 1 ∧ (l.getD i 0 = 1 → l.getD (i + 1) 0 = 0 ∧ l.getD (i + 2) 0 = 0)

theorem good_of_small (l : List ℕ) (hl : l.length ≤ 4)
    (h : ∀ i, i < 4 → l.getD i 0 ≤ 1 ∧
      (l.getD i 0 = 1 → l.getD (i + 1) 0 = 0 ∧ l.getD (i + 2) 0 = 0)) : Good l := by
  intro i
  rcases Nat.lt_or_ge i 4 with hi | hi
  · exact h i hi
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

theorem good_blk (a b : ℕ) : Good (blk a b) := by
  rcases blk_cases a b with h | h | h | h <;> rw [h] <;>
    refine good_of_small _ (by simp) (fun i hi => ?_) <;> interval_cases i <;> simp

theorem good_append {B s : List ℕ} (hB : Good B) (hs : Good s) (h0 : s.getD 0 0 = 0)
    (h1 : s.getD 1 0 = 0) : Good (B ++ s) := by
  have key : ∀ j, B.length ≤ j → (B ++ s).getD j 0 = s.getD (j - B.length) 0 :=
    fun j hj => List.getD_append_right _ _ _ _ hj
  have keyl : ∀ j, j < B.length → (B ++ s).getD j 0 = B.getD j 0 :=
    fun j hj => List.getD_append _ _ _ _ hj
  intro i
  rcases Nat.lt_or_ge i B.length with hi | hi
  · rw [keyl i hi]
    refine ⟨(hB i).1, fun hb => ?_⟩
    have hB2 := (hB i).2 hb
    constructor
    · rcases Nat.lt_or_ge (i + 1) B.length with hj | hj
      · rw [keyl _ hj]; exact hB2.1
      · rw [key _ hj, show i + 1 - B.length = 0 by omega]; exact h0
    · rcases Nat.lt_or_ge (i + 2) B.length with hj | hj
      · rw [keyl _ hj]; exact hB2.2
      · rw [key _ hj]
        rcases Nat.lt_or_ge (i + 1) B.length with hk | hk
        · rw [show i + 2 - B.length = 0 by omega]; exact h0
        · rw [show i + 2 - B.length = 1 by omega]; exact h1
  · rw [key i hi, key _ (by omega), key _ (by omega),
      show i + 1 - B.length = i - B.length + 1 by omega,
      show i + 2 - B.length = i - B.length + 2 by omega]
    exact hs (i - B.length)

theorem blk_head (a b : ℕ) (s : List ℕ) (h0 : s.getD 0 0 = 0) (h1 : s.getD 1 0 = 0) :
    (blk a b ++ s).getD 0 0 = 0 ∧ (blk a b ++ s).getD 1 0 = 0 := by
  rcases blk_cases a b with h | h | h | h <;> rw [h]
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rw [List.nil_append]; exact ⟨h0, h1⟩

theorem step_head : ∀ t : List ℕ, (step t).getD 0 0 = 0 ∧ (step t).getD 1 0 = 0
  | a :: b :: t => by
      rw [step_cons]
      exact blk_head a b _ (step_head t).1 (step_head t).2
  | [] => ⟨rfl, rfl⟩
  | [_] => ⟨rfl, rfl⟩

theorem good_step : ∀ t : List ℕ, Good (step t)
  | a :: b :: t => by
      rw [step_cons]
      exact good_append (good_blk a b) (good_step t) (step_head t).1 (step_head t).2
  | [] => by intro i; simp [step]
  | [_] => by intro i; simp [step]

/-! ## Prefix stability -/

theorem step_prefix : ∀ u r : List ℕ, step u <+: step (u ++ r)
  | a :: b :: t, r => by
      rw [List.cons_append, List.cons_append, step_cons, step_cons]
      exact (List.prefix_append_right_inj _).mpr (step_prefix t r)
  | [], r => by simp [step]
  | [_], r => by simp [step]

/-- The iterates. -/
def it (n : ℕ) : List ℕ := step^[n] [0, 0]

theorem it_succ (n : ℕ) : it (n + 1) = step (it n) := Function.iterate_succ_apply' _ _ _

theorem it_prefix_succ (j : ℕ) : it j <+: it (j + 1) := by
  induction j with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih
    rw [it_succ, it_succ (j + 1), ← hr]
    exact step_prefix _ r

theorem it_prefix {i j : ℕ} (h : i ≤ j) : it i <+: it j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans (it_prefix_succ j)

theorem getD_of_prefix {u v : List ℕ} (h : u <+: v) {i : ℕ} (hi : i < u.length) :
    v.getD i 0 = u.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

theorem good_it (n : ℕ) : Good (it n) := by
  cases n with
  | zero =>
    refine good_of_small _ (by simp [it]) (fun i hi => ?_)
    interval_cases i <;> simp [it]
  | succ n => rw [it_succ]; exact good_step _

/-! ## Lengths and counts of ones -/

theorem pair_ok {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hab : ¬ (a = 1 ∧ b = 1)) :
    3 ≤ (blk a b).length := by
  interval_cases a <;> interval_cases b <;> simp_all [blk]

theorem good_tail2 {x y : ℕ} {t : List ℕ} (h : Good (x :: y :: t)) : Good t := by
  intro i
  have := h (i + 2)
  simpa using this

theorem good_head2 {x y : ℕ} {t : List ℕ} (h : Good (x :: y :: t)) :
    x ≤ 1 ∧ y ≤ 1 ∧ ¬ (x = 1 ∧ y = 1) := by
  have h0 := h 0
  have h1 := h 1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  refine ⟨h0.1, h1.1, fun hxy => ?_⟩
  have := (h0.2 hxy.1).1
  omega

theorem step_length : ∀ w : List ℕ, Good w → 3 * (w.length / 2) ≤ (step w).length
  | x :: y :: t, h => by
      rw [step_cons, List.length_append]
      obtain ⟨hx, hy, hxy⟩ := good_head2 h
      have h1 := pair_ok hx hy hxy
      have h2 := step_length t (good_tail2 h)
      simp only [List.length_cons]
      omega
  | [], _ => by simp
  | [_], _ => by simp

theorem it_length (n : ℕ) : n + 2 ≤ (it n).length ∧ (1 ≤ n → n + 3 ≤ (it n).length) := by
  induction n with
  | zero => simp [it]
  | succ n ih =>
    have hs := step_length (it n) (good_it n)
    rw [← it_succ] at hs
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have : (it (0 + 1)).length = 4 := rfl
      exact ⟨by omega, fun _ => by omega⟩
    · have := ih.2 hpos
      exact ⟨by omega, fun _ => by omega⟩

theorem blk_count (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    (a :: b :: []).length ≤ 2 * (blk a b).count 1 + 2 * (a :: b :: []).count 1 := by
  interval_cases a <;> interval_cases b <;> simp [blk]

theorem ones_step : ∀ w : List ℕ, Good w →
    w.length ≤ 2 * (step w).count 1 + 2 * w.count 1 + 1
  | x :: y :: t, h => by
      rw [step_cons, List.count_append]
      obtain ⟨hx, hy, _⟩ := good_head2 h
      have h1 := blk_count x y hx hy
      have h2 := ones_step t (good_tail2 h)
      have e : (x :: y :: t).count 1 = (x :: y :: []).count 1 + t.count 1 := by
        rw [show x :: y :: t = (x :: y :: []) ++ t from rfl, List.count_append]
      rw [e]
      simp only [List.length_cons, List.length_nil] at h1 ⊢
      omega
  | [], _ => by simp
  | [_], _ => by simp

theorem good_tail {x : ℕ} {t : List ℕ} (h : Good (x :: t)) : Good t := by
  intro i
  have := h (i + 1)
  simpa using this

theorem ones_le : ∀ w : List ℕ, Good w → 3 * w.count 1 ≤ w.length + 2
  | [], _ => by simp
  | x :: t, h => by
      have hx := h 0
      simp only [List.getD_cons_zero] at hx
      by_cases hx1 : x = 1
      · subst hx1
        have h1 := (hx.2 rfl).1
        have h2 := (hx.2 rfl).2
        match t, h, h1, h2 with
        | [], _, _, _ => simp
        | [y], _, h1, _ =>
            simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
            subst h1; simp
        | y :: z :: t', h, h1, h2 =>
            simp only [List.getD_cons_succ, List.getD_cons_zero] at h1 h2
            subst h1; subst h2
            have ih := ones_le t' (good_tail (good_tail (good_tail h)))
            simp only [List.count_cons, List.length_cons]
            simp
            omega
      · have ih := ones_le t (good_tail h)
        simp only [List.count_cons, List.length_cons, beq_iff_eq, hx1, if_false]
        omega

/-! ## The ones of A -/

/-- Positions of 1. -/
def S (k : ℕ) : Prop := 0 < k ∧ A k = 1

instance : DecidablePred S := fun k => inferInstanceAs (Decidable (0 < k ∧ A k = 1))

theorem A_eq {n i : ℕ} (hi : i < (it n).length) : A (i + 1) = (it n).getD i 0 := by
  show (it (i + 1)).getD (i + 1 - 1) 0 = _
  rw [show i + 1 - 1 = i by omega]
  have hl := (it_length (i + 1)).1
  rcases Nat.le_total (i + 1) n with h | h
  · exact (getD_of_prefix (it_prefix h) (by omega)).symm
  · exact getD_of_prefix (it_prefix h) hi

theorem A_good (k : ℕ) : A k ≤ 1 ∧ (A k = 1 → 1 ≤ k → A (k + 1) = 0 ∧ A (k + 2) = 0) := by
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0
    refine ⟨?_, fun _ h => by omega⟩
    show (it 0).getD 0 0 ≤ 1
    simp [it]
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hl := (it_length (i + 3)).1
    have e0 := A_eq (n := i + 3) (i := i) (by omega)
    have e1 := A_eq (n := i + 3) (i := i + 1) (by omega)
    have e2 := A_eq (n := i + 3) (i := i + 2) (by omega)
    have hg := good_it (i + 3) i
    rw [e0]
    refine ⟨hg.1, fun h1 _ => ?_⟩
    rw [e1, e2]
    exact hg.2 h1

theorem count_S_take (n : ℕ) : ∀ j, j ≤ (it n).length →
    Nat.count S (j + 1) = ((it n).take j).count 1
  | 0, _ => by simp [Nat.count_succ, S]
  | j + 1, hj => by
      rw [Nat.count_succ, count_S_take n j (by omega), List.take_succ, List.count_append]
      have hA := A_eq (n := n) (i := j) (by omega)
      rw [List.getElem?_eq_getElem (by omega), Option.toList_some, List.count_singleton]
      have hg : (it n).getD j 0 = (it n)[j]'(by omega) := List.getD_eq_getElem _ _ _
      congr 1
      by_cases h1 : (it n)[j]'(by omega) = 1
      · have hS : S (j + 1) := ⟨by omega, by rw [hA, hg, h1]⟩
        rw [if_pos hS]
        simp [h1]
      · have hS : ¬ S (j + 1) := fun h => h1 (by rw [← hg, ← hA]; exact h.2)
        rw [if_neg hS]
        simp [h1]

theorem S_infinite : (Set.ofPred S).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hbound : ∀ x, Nat.count S x ≤ B + 1 := by
    intro x
    rw [Nat.count_eq_card_filter_range]
    calc ((Finset.range x).filter S).card ≤ (Finset.range (B + 1)).card := by
          apply Finset.card_le_card
          intro k hk
          have := hB (Finset.mem_filter.mp hk).2
          exact Finset.mem_range.mpr (by omega)
      _ = B + 1 := Finset.card_range _
  set n := 6 * B + 20 with hn
  have hl := (it_length n).1
  have hc := count_S_take (n + 1) (it n).length (by
    have := (it_length (n + 1)).1
    have hp := it_prefix (Nat.le_succ n)
    have := hp.length_le
    omega)
  have htake : (it (n + 1)).take (it n).length = it n := by
    obtain ⟨r, hr⟩ := it_prefix_succ n
    rw [← hr, List.take_left]
  rw [htake] at hc
  have h1 := ones_step (it n) (good_it n)
  have h2 := ones_le (it n) (good_it n)
  have h3 := ones_le (it (n + 1)) (good_it (n + 1))
  rw [← it_succ] at h1
  have := hbound ((it n).length + 1)
  have hcount2 := count_S_take (n + 1) (it (n + 1)).length le_rfl
  rw [List.take_length] at hcount2
  have := hbound ((it (n + 1)).length + 1)
  omega

theorem S_small : Nat.count S 3 = 0 := by
  have h1 : A 1 = 0 := rfl
  have h2 : A 2 = 0 := rfl
  simp [Nat.count_succ, S, h1, h2]

theorem count_S_le (k : ℕ) : Nat.count S (3 * k + 3) ≤ k := by
  induction k with
  | zero => simp [S_small]
  | succ k ih =>
    rw [show 3 * (k + 1) + 3 = 3 * k + 3 + 1 + 1 + 1 by omega, Nat.count_succ, Nat.count_succ,
      Nat.count_succ]
    rw [show 3 * k + 3 + 1 + 1 = 3 * k + 5 by omega, show 3 * k + 3 + 1 = 3 * k + 4 by omega]
    have g0 := A_good (3 * k + 3)
    have g1 := A_good (3 * k + 4)
    rw [show 3 * k + 3 + 1 = 3 * k + 4 by omega, show 3 * k + 3 + 2 = 3 * k + 5 by omega] at g0
    rw [show 3 * k + 4 + 1 = 3 * k + 5 by omega] at g1
    have t0 : S (3 * k + 3) → ¬ S (3 * k + 4) ∧ ¬ S (3 * k + 5) := by
      intro h
      have := g0.2 h.2 (by omega)
      exact ⟨fun h' => by have := h'.2; omega, fun h' => by have := h'.2; omega⟩
    have t1 : S (3 * k + 4) → ¬ S (3 * k + 5) := by
      intro h
      have := (g1.2 h.2 (by omega)).1
      exact fun h' => by have := h'.2; omega
    by_cases c0 : S (3 * k + 3) <;> by_cases c1 : S (3 * k + 4) <;>
      by_cases c2 : S (3 * k + 5) <;> simp only [c0, c1, c2, if_true, if_false] <;>
      first | omega | (exfalso; exact (t0 c0).1 c1) | (exfalso; exact (t0 c0).2 c2) |
        (exfalso; exact t1 c1 c2)

theorem a_lower (n : ℕ) (hn : 1 ≤ n) : 3 * n ≤ a n := by
  have hmem : S (a n) := Nat.nth_mem_of_infinite S_infinite (n - 1)
  have hcount : Nat.count S (a n) = n - 1 := Nat.count_nth_of_infinite S_infinite (n - 1)
  have hsucc : Nat.count S (a n + 1) = n := by
    rw [Nat.count_succ, hcount, if_pos hmem]; omega
  by_contra hlt
  have hmono : Nat.count S (a n + 1) ≤ Nat.count S (3 * (n - 1) + 3) :=
    Nat.count_monotone S (by omega)
  have := count_S_le (n - 1)
  omega

theorem lower_band : OMA.R_oeis_a288993_R1.H1 := by
  intro m hm n hn
  have h := a_lower n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : 3 * (n : ℝ) ≤ (a n : ℝ) := by exact_mod_cast h
  have hx : (3 : ℝ) ≤ (a n : ℝ) / n := by rw [le_div_iff₀ hnr]; linarith
  norm_num at hm ⊢
  linarith

end OMA.P_oeis_a288993_R1_H1

theorem OMA.solution : OMA.R_oeis_a288993_R1.H1 := OMA.P_oeis_a288993_R1_H1.lower_band

