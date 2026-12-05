import OMAStatements.S_oeis_a229623

/-!
Derek Orr's 2015 conjecture for OEIS A229623.

For a decimal palindrome x with at least four digits, let y be x minus its
digit sum. If y has fewer digits, the leading digit of x must be one and
all its interior digits must be zero. Conversely, subtracting two from
10 ^ k + 1 gives a string of nines.

To exclude equal lengths, strip matching digits from both ends of x and y
until the first disagreement. Each stripped pair multiplies their remaining
difference by ten and contributes at most eighteen to the digit sum of x.
If the first differing outer digits are a > b and the interior of x has value
u, the difference within the stripped numbers is at least 11 + 10u, even
if the interior of y is all nines. That bound excludes any stripped pair.
With no stripped pairs the same bound forces u = 0 and a = b + 1. The
difference is then odd, whereas the digit sum of x is 2a. A first difference
at a single middle digit is ruled out by its place value.

A finite check identifies the first twenty terms. Monotonicity of 10 ^ k + 1
then gives the one-based indexing in Orr's conjecture.
-/

namespace OMA229

private theorem wrapped_value (a : ℕ) (l : List ℕ) :
    Nat.ofDigits 10 (a :: (l ++ [a])) =
      a + 10 * Nat.ofDigits 10 l + 10 * (10 ^ l.length) * a := by
  rw [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_singleton]
  ring

theorem pal_outer (s : List ℕ) (hp : s.Palindrome) (hl : 2 ≤ s.length) :
    ∃ a t, s = a :: (t ++ [a]) ∧ t.Palindrome := by
  cases hp with
  | nil => simp at hl
  | singleton a => simp at hl
  | cons_concat a t => exact ⟨a, _, rfl, t⟩

theorem four_digits (x : ℕ) (hx : 1000 ≤ x) : 3 < (Nat.digits 10 x).length :=
  (Nat.lt_digits_length_iff (by decide : 1 < 10) x).2 hx

theorem shorter_classification (x : ℕ) (hx : 1000 ≤ x) (hp : (Nat.digits 10 x).Palindrome)
    (hl : (Nat.digits 10 (x - (Nat.digits 10 x).sum)).length < (Nat.digits 10 x).length) :
    ∃ k ≥ 3, x = 10 ^ k + 1 := by
  have hL := four_digits x hx
  obtain ⟨a, t, ht, _⟩ := pal_outer _ hp (by omega)
  have ha : a < 10 := Nat.digits_lt_base (by decide) (by rw [ht]; simp)
  have han : a ≠ 0 := by simpa [ht] using Nat.getLast_digit_ne_zero 10 (m := x) (by omega)
  have hsum := Nat.digit_sum_le 10 x
  have htSum := Nat.sum_le_ofDigits t (by decide : 1 ≤ 10)
  have hval : x = a + 10 * Nat.ofDigits 10 t + 10 * 10 ^ t.length * a := by
    rw [← wrapped_value, ← ht, Nat.ofDigits_digits]
  simp [ht] at hl hsum hL
  have hless := (Nat.digits_length_le_iff (by decide : 1 < 10) _).1 hl
  rw [pow_succ'] at hless
  have hN : 0 < 10 ^ t.length := by positivity
  obtain rfl : a = 1 := by
    by_contra
    have := Nat.mul_le_mul_left (10 * 10 ^ t.length) (show 2 ≤ a by omega)
    omega
  exact ⟨t.length + 1, by omega, by rw [pow_succ']; omega⟩

theorem digits_pow_plus_one (j : ℕ) :
    Nat.digits 10 (10 ^ (j + 1) + 1) = 1 :: (List.replicate j 0 ++ [1]) := by
  simpa [add_comm] using (Nat.digits_append_zeroes_append_digits (b := 10) (k := j) (by decide) one_pos (n := 1)).symm

theorem digits_nines (k : ℕ) : Nat.digits 10 (10 ^ k - 1) = List.replicate k 9 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.one_le_pow k 10 (by decide)
    rw [List.replicate_succ, ← ih, pow_succ, Nat.digits_def' (by decide) (by omega)]
    congr 2 <;> omega

private theorem pow_ten_lower (h : ℕ) : 9 * h + 1 ≤ 10 ^ h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [pow_succ]
    omega

theorem unequal_outer {a b u v p g h s t : ℕ} (ha : a < 10)
    (hab : a ≠ b) (hu : u < p) (hv : v < p) (ht : t ≤ u) (hs : s ≤ 18 * h)
    (he : a + 10 * u + 10 * p * a = (b + 10 * v + 10 * p * b) + g)
    (htot : 10 ^ h * g = s + (a + t + a)) : False := by
  have hba : b < a := by
    by_contra!
    nlinarith [Nat.mul_le_mul_left (10 * p) (show a + 1 ≤ b by omega)]
  have hg' : 11 + 10 * u ≤ g := by nlinarith
  obtain _ | h := h
  · simp at hs htot
    obtain rfl : a = b + 1 := by nlinarith
    rw [Nat.mul_add] at he
    omega
  · nlinarith [pow_ten_lower (h + 1), Nat.mul_le_mul_left (10 ^ (h + 1)) hg']

theorem same_length_impossible {l r : List ℕ} (hl : l.Palindrome) (hr : r.Palindrome)
    (hlen : l.length = r.length) (dl : ∀ d ∈ l, d < 10) (dr : ∀ d ∈ r, d < 10)
    (h s g : ℕ) (hs : s ≤ 18 * h) (hwide : 4 ≤ 2 * h + l.length) (hg : 0 < g)
    (hval : Nat.ofDigits 10 l = Nat.ofDigits 10 r + g) (hsum : 10 ^ h * g = s + l.sum) : False := by
  induction hl generalizing r h s g with
  | nil =>
    simp at hval
    omega
  | singleton a =>
    have := dl a (by simp)
    obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by simp at hwide; omega⟩
    have := pow_ten_lower h
    have := Nat.le_mul_of_pos_right (10 ^ (h + 1)) hg
    rw [pow_succ] at *
    simp at hsum hwide
    omega
  | cons_concat a hl ih =>
    rename_i l
    cases hr with
    | nil => simp at hlen
    | singleton b => simp at hlen
    | cons_concat b hr =>
      rename_i r
      have lens : l.length = r.length := by simpa using hlen
      have ha := dl a (by simp)
      have dl' : ∀ d ∈ l, d < 10 := fun d hd => dl d (by simp [hd])
      have dr' : ∀ d ∈ r, d < 10 := fun d hd => dr d (by simp [hd])
      rw [wrapped_value, wrapped_value, ← lens] at hval
      simp only [List.sum_cons, List.sum_append, List.sum_nil, Nat.add_zero] at hsum
      by_cases hab : a = b
      · subst b
        have hg' : g = 10 * (Nat.ofDigits 10 l - Nat.ofDigits 10 r) := by omega
        refine ih hr lens dl' dr' (h + 1) (s + a + a) (Nat.ofDigits 10 l - Nat.ofDigits 10 r) (by omega) (by simp at hwide; omega) (by omega) (by omega) ?_
        rw [pow_succ, Nat.mul_assoc, ← hg']
        omega
      · exact unequal_outer ha hab
          (Nat.ofDigits_lt_base_pow_length (by decide) dl')
          (lens ▸ Nat.ofDigits_lt_base_pow_length (by decide) dr')
          (Nat.sum_le_ofDigits l (by decide)) hs hval (by omega)

theorem classification (x : ℕ) (hx : 1000 ≤ x) :
    OMA.S_oeis_a229623.qualifies x ↔ ∃ k : ℕ, 3 ≤ k ∧ x = 10 ^ k + 1 := by
  constructor
  · rintro ⟨hp, hq⟩
    rcases (Nat.le_length_digits_le 10 _ x (Nat.sub_le ..)).lt_or_eq with hlt | heq
    · exact shorter_classification x hx hp hlt
    · have := four_digits x hx
      have := Nat.digit_sum_le 10 x
      have := Nat.getLast_digit_ne_zero 10 (m := x) (by omega)
      have := List.le_sum_of_mem (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero (b := 10).2 (by omega : x ≠ 0)))
      exact (same_length_impossible hp hq heq.symm (fun _ => Nat.digits_lt_base (by decide))
        (fun _ => Nat.digits_lt_base (by decide)) 0 0 (Nat.digits 10 x).sum (by decide) (by omega)
        (by omega) (by simp only [Nat.ofDigits_digits]; omega) (by simp)).elim
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    simp [OMA.S_oeis_a229623.qualifies, digits_pow_plus_one, digits_nines, -Nat.digits_of_two_le_of_pos, List.Palindrome.iff_reverse_eq]

open OMA.S_oeis_a229623

private instance : DecidablePred qualifies := fun n => by unfold qualifies; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem count_first : Nat.count qualifies 1001 = 20 := by
  decide +kernel

theorem indexed_of_classification :
    ∀ n : ℕ, 21 ≤ n → Nat.nth qualifies (n - 1) = 10 ^ (n - 18) + 1 := by
  have hp : StrictMono (fun k : ℕ => (10 : ℕ) ^ k + 1) := by
    intro i j hij
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide) hij) _
  have hterm (k : ℕ) (hk : 3 ≤ k) : qualifies (10 ^ k + 1) := by
    exact (classification _ (by have := hp.monotone hk; change 1001 ≤ _ at this; omega)).2
      ⟨k, hk, rfl⟩
  have hc (r : ℕ) : Nat.count qualifies (10 ^ (r + 3) + 1) = 20 + r := by
    induction r with
    | zero => exact count_first
    | succ r ih =>
      let a : ℕ := 10 ^ (r + 3) + 1
      let b : ℕ := 10 ^ (r + 4) + 1
      have hab : a + 1 ≤ b := hp (by omega : r + 3 < r + 4)
      have hgap : Nat.count qualifies (a + 1) = Nat.count qualifies b := by
        apply le_antisymm (Nat.count_monotone qualifies hab)
        by_contra! h
        obtain ⟨x, ⟨hx₁, hx₂⟩, hq⟩ := Nat.exists_of_count_lt_count h
        have hmin : 1001 ≤ a := hp.monotone (by omega : 3 ≤ r + 3)
        obtain ⟨k, _, rfl⟩ := (classification x (by omega)).1 hq
        have hleft : r + 3 < k := hp.lt_iff_lt.mp (by omega : a < 10 ^ k + 1)
        have hright : k < r + 4 := hp.lt_iff_lt.mp hx₂
        omega
      change Nat.count qualifies b = 20 + (r + 1)
      rw [← hgap, Nat.count_succ_eq_succ_count (hterm (r + 3) (by omega))]
      omega
  intro n hn
  rw [show n - 1 = 20 + (n - 21) by omega, show n - 18 = n - 21 + 3 by omega, ← hc]
  exact Nat.nth_count (hterm _ (by omega))

end OMA229

theorem OMA.solution : type_of% @OMA.S_oeis_a229623.main :=
  OMA229.indexed_of_classification
