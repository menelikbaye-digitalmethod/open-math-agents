import OMAStatements.S_oeis_a284948
import Mathlib

namespace OMA.P284948

open OMA.S_oeis_a284948

/-- 0 goes to 1, every other letter goes to 0. -/
def neg01 (c : ℕ) : ℕ := if c = 0 then 1 else 0

/-- The parity of the 2-adic valuation. -/
def V (i : ℕ) : ℕ := padicValNat 2 i % 2

lemma morph_eq (c : ℕ) : morph c = [neg01 c, 0] := by cases c <;> rfl

lemma pdMorph_eq (c : ℕ) : pdMorph c = [0, neg01 c] := by cases c <;> rfl

lemma flat_len (m : ℕ → List ℕ) (hl : ∀ c, (m c).length = 2) (w : List ℕ) :
    (w.flatMap m).length = 2 * w.length := by
  induction w with
  | nil => simp
  | cons c w ih => rw [List.flatMap_cons, List.length_append, hl c, ih, List.length_cons]; ring

lemma flat_even (m : ℕ → List ℕ) (u : ℕ → ℕ)
    (hu : ∀ c, (m c)[0]? = some (u c)) (hl : ∀ c, (m c).length = 2)
    (w : List ℕ) (j : ℕ) : (w.flatMap m)[2 * j]? = w[j]?.map u := by
  induction w generalizing j with
  | nil => simp
  | cons c w ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero => rw [List.getElem?_append_left (by rw [hl c]; omega), hu c]; simp
    | succ j =>
      rw [List.getElem?_append_right (by rw [hl c]; omega), hl c]
      have h : 2 * (j + 1) - 2 = 2 * j := by omega
      rw [h, ih]
      simp

lemma flat_odd (m : ℕ → List ℕ) (v : ℕ → ℕ)
    (hv : ∀ c, (m c)[1]? = some (v c)) (hl : ∀ c, (m c).length = 2)
    (w : List ℕ) (j : ℕ) : (w.flatMap m)[2 * j + 1]? = w[j]?.map v := by
  induction w generalizing j with
  | nil => simp
  | cons c w ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero => rw [List.getElem?_append_left (by rw [hl c]; omega), hv c]; simp
    | succ j =>
      rw [List.getElem?_append_right (by rw [hl c]; omega), hl c]
      have h : 2 * (j + 1) + 1 - 2 = 2 * j + 1 := by omega
      rw [h, ih]
      simp

lemma iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap morph := rfl

lemma pdIter_succ (k : ℕ) : pdIter (k + 1) = (pdIter k).flatMap pdMorph := rfl

lemma iter_length (k : ℕ) : (iter k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, flat_len morph (fun c ↦ by simp [morph_eq c]), ih, pow_succ]; ring

lemma pdIter_length (k : ℕ) : (pdIter k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pdIter_succ, flat_len pdMorph (fun c ↦ by simp [pdMorph_eq c]), ih, pow_succ]; ring

lemma V_odd (j : ℕ) : V (2 * j + 1) = 0 := by
  unfold V
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]

lemma V_even (j : ℕ) (hj : 1 ≤ j) : V (2 * j) = neg01 (V j) := by
  unfold V neg01
  have h : padicValNat 2 (2 * j) = 1 + padicValNat 2 j := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
  rw [h]
  split_ifs with h' <;> omega

/-- For 1 ≤ i < 2^k, letter i of S(k) is v2(i) mod 2. -/
lemma iter_letter (k : ℕ) : ∀ i, 1 ≤ i → i < 2 ^ k → (iter k)[i]? = some (V i) := by
  induction k with
  | zero => intro i h1 h2; simp at h2; omega
  | succ k ih =>
    intro i h1 h2
    rw [iter_succ]
    rw [pow_succ] at h2
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [flat_even morph neg01 (fun c ↦ by simp [morph_eq c])
        (fun c ↦ by simp [morph_eq c]), ih j (by omega) (by omega)]
      simp [V_even j (by omega)]
    · rw [flat_odd morph (fun _ => 0) (fun c ↦ by simp [morph_eq c])
        (fun c ↦ by simp [morph_eq c])]
      have hj : j < (iter k).length := by rw [iter_length]; omega
      rw [List.getElem?_eq_getElem hj]
      simp [V_odd]

/-- For i < 2^k, letter i of T(k) is v2(i+1) mod 2. -/
lemma pdIter_letter (k : ℕ) : ∀ i, i < 2 ^ k → (pdIter k)[i]? = some (V (i + 1)) := by
  induction k with
  | zero =>
    intro i h2
    obtain rfl : i = 0 := by simp at h2; omega
    simp [pdIter, V]
  | succ k ih =>
    intro i h2
    rw [pdIter_succ]
    rw [pow_succ] at h2
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [flat_even pdMorph (fun _ => 0) (fun c ↦ by simp [pdMorph_eq c])
        (fun c ↦ by simp [pdMorph_eq c])]
      have hj : j < (pdIter k).length := by rw [pdIter_length]; omega
      rw [List.getElem?_eq_getElem hj]
      simp [V_odd]
    · rw [flat_odd pdMorph neg01 (fun c ↦ by simp [pdMorph_eq c])
        (fun c ↦ by simp [pdMorph_eq c]), ih j (by omega)]
      have h : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
      rw [h, V_even (j + 1) (by omega)]
      simp

theorem sol : type_of% @OMA.S_oeis_a284948.main := by
  intro n hn
  unfold a A096268
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    iter_letter (2 * n + 1) (n - 1) (by omega) ?_, pdIter_letter (n - 2 + 1) (n - 2) ?_]
  · simp
    congr 1
    omega
  · have := @Nat.lt_two_pow_self (n - 2 + 1)
    omega
  · have := @Nat.lt_two_pow_self (2 * n + 1)
    omega

end OMA.P284948

theorem OMA.solution : type_of% @OMA.S_oeis_a284948.main := OMA.P284948.sol
