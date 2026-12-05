import OMAStatements.S_oeis_a230001

namespace OMA.S_oeis_a230001

open Polynomial

-- Compute coefficient lists in ascending order, with implicit trailing zeros.
def addRows : List ℕ → List ℕ → List ℕ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addRows a b

def rows : ℕ → List ℕ × List ℕ
  | 0 => ([1], [1])
  | n + 1 =>
    let (a, b) := rows n
    (b, addRows b (List.replicate (2 * n + 3) 0 ++ a))

def checkRow (d : ℕ) : ℕ → List ℕ → Bool
  | i, [] => decide (d < i + 49)
  | i, x :: xs =>
    decide (x ≠ 21 ∧ (49 ≤ i → i + 49 ≤ d → 22 ≤ x) ∧ (d < i → x = 0)) &&
      checkRow d (i + 1) xs

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem baseCalc :
    (checkRow 1378 0 (rows 52).1 && checkRow 1430 0 (rows 52).2) = true := by
  decide +kernel

lemma addRows_get (a b : List ℕ) (i : ℕ) :
    (addRows a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [addRows]
  | cons x a ih =>
    cases b with
    | nil => simp [addRows]
    | cons y b =>
      cases i with
      | zero => rfl
      | succ i => exact ih b i

lemma shift_get (s i : ℕ) (a : List ℕ) :
    (List.replicate s 0 ++ a).getD i 0 = if s ≤ i then a.getD (i - s) 0 else 0 := by
  split_ifs with h
  · rw [List.getD_append_right]
    · simp
    · simpa using h
  · rw [List.getD_append]
    · simp [List.getD_eq_getElem?_getD]
    · simpa using Nat.lt_of_not_ge h

lemma row_coeff (n : ℕ) :
    (∀ i, (rows n).1.getD i 0 = (v n).coeff i) ∧
    (∀ i, (rows n).2.getD i 0 = (v (n + 1)).coeff i) := by
  induction n with
  | zero =>
    constructor <;> intro i <;> cases i <;> simp [rows, v, coeff_one]
  | succ n ih =>
    constructor
    · exact ih.2
    · intro i
      change (addRows (rows n).2 (List.replicate (2 * n + 3) 0 ++ (rows n).1)).getD i 0 =
        (v (n + 2)).coeff i
      rw [addRows_get, shift_get, ih.2, ih.1, v, coeff_add, coeff_X_pow_mul']

-- Beyond the endpoint all coefficients vanish. In the interior they exceed 21,
-- and the two boundary strips also avoid 21.
def bounds (d i x : ℕ) : Prop :=
  x ≠ 21 ∧ (49 ≤ i → i + 49 ≤ d → 22 ≤ x) ∧ (d < i → x = 0)

def good (n d : ℕ) : Prop := ∀ i, bounds d i ((v n).coeff i)

lemma check_sound (d i : ℕ) (xs : List ℕ) (h : checkRow d i xs = true) :
    ∀ j, bounds d (i + j) (xs.getD j 0) := by
  induction xs generalizing i with
  | nil =>
    simp [checkRow] at h
    intro j
    simp [bounds]
    omega
  | cons x xs ih =>
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j
    cases j with
    | zero => simpa [bounds] using h.1
    | succ j =>
      change bounds d (i + (j + 1)) (xs.getD j 0)
      rw [show i + (j + 1) = (i + 1) + j by omega]
      exact ih (i + 1) h.2 j

lemma baseGood : good 52 1378 ∧ good 53 1430 := by
  have hh := baseCalc
  simp only [Bool.and_eq_true] at hh
  obtain ⟨ha, hb⟩ := hh
  constructor
  · intro i
    simpa only [Nat.zero_add, (row_coeff 52).1] using check_sound _ _ _ ha i
  · intro i
    simpa only [Nat.zero_add, (row_coeff 52).2] using check_sound _ _ _ hb i

-- The two interior intervals overlap. At the low end the shifted summand
-- vanishes, and at the high end the unshifted summand vanishes.
lemma good_step (n d e : ℕ) (hn : 52 ≤ n) (hwide : 2 * n + 101 ≤ e)
    (hgap : e ≤ d + n + 2) (ha : good n d) (hb : good (n + 1) e) :
    good (n + 2) (d + (2 * n + 3)) := by
  intro i
  obtain ⟨hbn, hbm, hbz⟩ := hb i
  obtain ⟨han, ham, haz⟩ := ha (i - (2 * n + 3))
  unfold bounds
  rw [v, coeff_add, coeff_X_pow_mul']
  split_ifs with h
  · by_cases hi : i + 49 ≤ e
    · have hm := hbm (by omega) hi
      omega
    · by_cases hj : i + 49 ≤ d + (2 * n + 3)
      · have hm := ham (by omega) (by omega)
        omega
      · have hz := hbz (by omega)
        omega
  · simp only [add_zero]
    omega

-- If the current gap is between n and n + 2, the next gap is obtained by
-- subtracting it from 2 * n + 3, so it lies between n + 1 and n + 3.
lemma eventually_good (t : ℕ) :
    ∃ d e, good (52 + t) d ∧ good (52 + t + 1) e ∧
      2 * (52 + t) + 101 ≤ e ∧ d + (52 + t) ≤ e ∧ e ≤ d + (52 + t) + 2 := by
  induction t with
  | zero =>
    exact ⟨1378, 1430, baseGood.1, baseGood.2, by decide, by decide, by decide⟩
  | succ t ih =>
    obtain ⟨d, e, ha, hb, hw, hlo, hhi⟩ := ih
    exact ⟨e, d + (2 * (52 + t) + 3), hb, good_step (52 + t) d e (by omega) hw hhi ha hb,
      by omega, by omega, by omega⟩

end OMA.S_oeis_a230001

open OMA.S_oeis_a230001

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a230001.main) := by
  intro h
  let S := (Finset.range 52).biUnion fun n =>
    (Finset.range ((v n).natDegree + 1)).image fun i => (n, i)
  apply h 21
  apply S.finite_toSet.subset
  rintro ⟨n, i⟩ ⟨hi, heq⟩
  have hn : n < 52 := by
    by_contra! hn
    obtain ⟨d, _, ha, _⟩ := eventually_good (n - 52)
    have hrow : good n d := (show 52 + (n - 52) = n by omega) ▸ ha
    exact (hrow i).1 heq
  change i ≤ (v n).natDegree at hi
  exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn,
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩⟩
