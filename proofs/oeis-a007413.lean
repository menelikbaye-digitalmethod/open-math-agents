import OMAStatements.S_oeis_a007413
import Mathlib

/-! The gaps between consecutive 1's of the Thue-Morse word form the fixed point of
1 -> 123, 2 -> 13, 3 -> 2 (a classical fact, see J.-P. Allouche and J. Shallit, Automatic
Sequences, 2003). The proof below checks it directly from tm (2m) = tm m and
tm (2m + 1) = 1 - tm m. -/

namespace OMA.Helpers_a007413
open OMA.S_oeis_a007413

theorem tm_lt (n : ℕ) : tm n < 2 := Nat.mod_lt _ (by norm_num)

theorem tm_even (m : ℕ) : tm (2 * m) = tm m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega), show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]
    simp

theorem tm_odd (m : ℕ) : tm (2 * m + 1) = 1 - tm m := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega), show (2 * m + 1) % 2 = 1 by omega,
    show (2 * m + 1) / 2 = m by omega, List.count_cons_self]
  omega

/-- the gap sequence, f(n) for n >= 1 -/
def f (n : ℕ) : ℕ := 2 + tm (n - 1) - tm n

def FL (L : ℕ) : List ℕ := (List.range L).map fun i => f (i + 1)

theorem FL_succ (M : ℕ) : FL (M + 1) = FL M ++ [f (M + 1)] := by
  simp [FL, List.range_succ]

theorem sigma_append (u v : List ℕ) : sigma (u ++ v) = sigma u ++ sigma v := by
  simp [sigma, List.flatMap_append]

theorem sigma_FL (L : ℕ) : sigma (FL L) = FL (2 * L + tm L) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [FL_succ, sigma_append, ih]
    have e1 := tm_even L
    have e2 := tm_odd L
    have e3 : tm (2 * L + 2) = tm (L + 1) := by rw [show 2 * L + 2 = 2 * (L + 1) by ring, tm_even]
    have e4 : tm (2 * L + 3) = 1 - tm (L + 1) := by rw [show 2 * L + 3 = 2 * (L + 1) + 1 by ring, tm_odd]
    have h0 := tm_lt L
    have h1 := tm_lt (L + 1)
    have hs : sigma [f (L + 1)] = sigmaLetter (f (L + 1)) := by simp [sigma]
    rw [hs]
    rcases (by omega : tm L = 0 ∨ tm L = 1) with ha | ha <;>
      rcases (by omega : tm (L + 1) = 0 ∨ tm (L + 1) = 1) with hb | hb
    · have hf : f (L + 1) = 2 := by simp only [f, Nat.add_sub_cancel, ha, hb]
      rw [hf, show 2 * (L + 1) + tm (L + 1) = 2 * L + tm L + 1 + 1 by omega, FL_succ, FL_succ, ha]
      simp only [f, sigmaLetter, List.append_assoc, List.singleton_append]
      rw [show 2 * L + 0 + 1 - 1 = 2 * L by omega, show 2 * L + 0 + 1 = 2 * L + 1 by omega,
        show 2 * L + 1 + 1 - 1 = 2 * L + 1 by omega, show 2 * L + 1 + 1 = 2 * L + 2 by omega, e1, e2, e3, ha, hb]
    · have hf : f (L + 1) = 1 := by simp only [f, Nat.add_sub_cancel, ha, hb]
      rw [hf, show 2 * (L + 1) + tm (L + 1) = 2 * L + tm L + 1 + 1 + 1 by omega, FL_succ, FL_succ, FL_succ, ha]
      simp only [f, sigmaLetter, List.append_assoc, List.singleton_append]
      rw [show 2 * L + 0 + 1 - 1 = 2 * L by omega, show 2 * L + 0 + 1 = 2 * L + 1 by omega,
        show 2 * L + 1 + 1 - 1 = 2 * L + 1 by omega, show 2 * L + 1 + 1 = 2 * L + 2 by omega,
        show 2 * L + 2 + 1 - 1 = 2 * L + 2 by omega, show 2 * L + 2 + 1 = 2 * L + 3 by omega, e1, e2, e3, e4, ha, hb]
      rfl
    · have hf : f (L + 1) = 3 := by simp only [f, Nat.add_sub_cancel, ha, hb]
      rw [hf, show 2 * (L + 1) + tm (L + 1) = 2 * L + tm L + 1 by omega, FL_succ, ha]
      simp only [f, sigmaLetter]
      rw [show 2 * L + 1 + 1 - 1 = 2 * L + 1 by omega, show 2 * L + 1 + 1 = 2 * L + 2 by omega, e2, e3, ha, hb]
    · have hf : f (L + 1) = 2 := by simp only [f, Nat.add_sub_cancel, ha, hb]
      rw [hf, show 2 * (L + 1) + tm (L + 1) = 2 * L + tm L + 1 + 1 by omega, FL_succ, FL_succ, ha]
      simp only [f, sigmaLetter, List.append_assoc, List.singleton_append]
      rw [show 2 * L + 1 + 1 - 1 = 2 * L + 1 by omega, show 2 * L + 1 + 1 = 2 * L + 2 by omega,
        show 2 * L + 2 + 1 - 1 = 2 * L + 2 by omega, show 2 * L + 2 + 1 = 2 * L + 3 by omega, e2, e3, e4, ha, hb]

theorem iter_FL (k : ℕ) : ∃ L, sigma^[k] [1] = FL L ∧ k + 1 ≤ L := by
  induction k with
  | zero => exact ⟨1, rfl, le_refl _⟩
  | succ k ih =>
    obtain ⟨L, hL, hk⟩ := ih
    refine ⟨2 * L + tm L, ?_, by omega⟩
    rw [Function.iterate_succ_apply', hL, sigma_FL]

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = f n := by
  obtain ⟨L, hL, hk⟩ := iter_FL n
  unfold a
  rw [hL, FL, List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  congr 1; omega

theorem S_odd (m : ℕ) : ∑ k ∈ Finset.range (2 * m + 2), (tm k : ℤ) = m + 1 := by
  induction m with
  | zero => simp [Finset.sum_range_succ, tm]
  | succ m ih =>
    have e1 : tm (2 * m + 2) = tm (m + 1) := by rw [show 2 * m + 2 = 2 * (m + 1) by ring, tm_even]
    have e2 : tm (2 * m + 2 + 1) = 1 - tm (m + 1) := by rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, tm_odd]
    rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, e1, e2]
    have := tm_lt (m + 1)
    push_cast
    have h : ((1 - tm (m + 1) : ℕ) : ℤ) = 1 - (tm (m + 1) : ℤ) := by omega
    rw [h]; ring

theorem b_odd (m : ℕ) : b (2 * m + 1) = 1 := by
  unfold b
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, S_odd]
  push_cast; ring

theorem b_even (m : ℕ) : b (2 * m) = 2 * tm m := by
  unfold b
  have h := S_odd m
  rw [Finset.sum_range_succ, show 2 * m + 1 = 2 * m + 1 from rfl, tm_odd] at h
  have := tm_lt m
  have h2 : ((1 - tm m : ℕ) : ℤ) = 1 - (tm m : ℤ) := by omega
  rw [h2] at h
  push_cast
  linarith

theorem b_one (x : ℕ) : b x = 1 ↔ x % 2 = 1 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, x = 2 * m ∨ x = 2 * m + 1 := ⟨x / 2, by omega⟩
  · rw [b_even]
    have := tm_lt m
    constructor <;> intro h <;> omega
  · rw [b_odd]; simp

theorem count_T (i : ℕ) : Nat.count (fun e => tm e = 1) (2 * i) = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, ih, tm_even,
      show 2 * i + 1 = 2 * i + 1 from rfl, tm_odd]
    have := tm_lt i
    rcases (by omega : tm i = 0 ∨ tm i = 1) with h | h <;> simp [h]

def e (i : ℕ) : ℕ := 2 * i + 1 - tm i

theorem T_e (i : ℕ) : tm (e i) = 1 := by
  unfold e
  have := tm_lt i
  rcases (by omega : tm i = 0 ∨ tm i = 1) with h | h
  · rw [h, show 2 * i + 1 - 0 = 2 * i + 1 by omega, tm_odd, h]
  · rw [h, show 2 * i + 1 - 1 = 2 * i by omega, tm_even, h]

theorem count_T_e (i : ℕ) : Nat.count (fun e => tm e = 1) (e i) = i := by
  unfold e
  have := tm_lt i
  rcases (by omega : tm i = 0 ∨ tm i = 1) with h | h
  · rw [h, show 2 * i + 1 - 0 = 2 * i + 1 by omega, Nat.count_succ, count_T, tm_even, h]; simp
  · rw [h, show 2 * i + 1 - 1 = 2 * i by omega, count_T]

theorem count_q (x : ℕ) : Nat.count (fun m => b m = 2) (2 * x) = Nat.count (fun e => tm e = 1) x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [show 2 * (x + 1) = 2 * x + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, ih, Nat.count_succ, b_even,
      b_odd]
    have := tm_lt x
    rcases (by omega : tm x = 0 ∨ tm x = 1) with h | h <;> simp [h]

theorem nth_q (i : ℕ) : Nat.nth (fun m => b m = 2) i = 2 * e i := by
  have hq : b (2 * e i) = 2 := by rw [b_even, T_e]; norm_num
  have := Nat.nth_count (p := fun m => b m = 2) hq
  rw [count_q, count_T_e] at this
  exact this

theorem gap_count (p q : ℕ) :
    ((Finset.Ioo (2 * p) (2 * q)).filter (fun m => b m = 1)).card = q - p := by
  have : (Finset.Ioo (2 * p) (2 * q)).filter (fun m => b m = 1) = (Finset.Ico p q).image (fun j => 2 * j + 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_Ico, b_one]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨m / 2, by omega, by omega⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; omega
  rw [this, Finset.card_image_of_injective _ (fun x y h => by simp at h; omega), Nat.card_Ico]

theorem sol : ∀ n : ℕ, 1 ≤ n →
    a n = ((Finset.Ioo (Nat.nth (fun m => b m = 2) (n - 1)) (Nat.nth (fun m => b m = 2) n)).filter
      (fun m => b m = 1)).card := by
  intro n hn
  rw [nth_q, nth_q, gap_count _ _, a_eq n hn]
  unfold e f
  have := tm_lt (n - 1); have := tm_lt n
  omega

end OMA.Helpers_a007413

open OMA.Helpers_a007413 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007413.main := sol
