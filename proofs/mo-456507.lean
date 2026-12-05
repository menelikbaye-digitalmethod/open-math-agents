import OMAStatements.S_mo_456507
import Mathlib

namespace MO456507
open OMA.S_mo_456507 PowerSeries Finset

/-- the coefficients `1, -2, 1` of `(1 - Y)^2` -/
def cc : ℕ → ℤ
  | 0 => 1
  | 1 => -2
  | 2 => 1
  | _ => 0

/-- the `i`-th coefficient of `(1 - q^k)^2 (1 - q^(11 k))^2` -/
def fc (k i : ℕ) : ℤ :=
  ∑ a ∈ range 3, ∑ b ∈ range 3, if i = (a + 11 * b) * k then cc a * cc b else 0

lemma F_eq (k : ℕ) : ((1 : PowerSeries ℤ) - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2 =
    ∑ a ∈ range 3, ∑ b ∈ range 3, C (cc a * cc b) * X ^ ((a + 11 * b) * k) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cc]
  simp only [map_mul, map_one, map_neg, map_ofNat, zero_add]
  ring

lemma coeff_F (k i : ℕ) :
    coeff i (((1 : PowerSeries ℤ) - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2) = fc k i := by
  rw [F_eq, fc]
  simp only [map_sum, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- truncated convolution of coefficient lists, up to degree `n` -/
def conv (n : ℕ) (r f : List ℤ) : List ℤ :=
  (List.range (n + 1)).map fun m => ∑ i ∈ range (m + 1), r.getD i 0 * f.getD (m - i) 0

/-- coefficients `0..n` of `∏_{k=1}^j (1 - q^k)^2 (1 - q^(11k))^2` -/
def rows (n : ℕ) : ℕ → List ℤ
  | 0 => (List.range (n + 1)).map fun m => if m = 0 then 1 else 0
  | j + 1 => conv n (rows n j) ((List.range (n + 1)).map (fc (j + 1)))

lemma getD_map_range (n m : ℕ) (g : ℕ → ℤ) (hm : m ≤ n) :
    ((List.range (n + 1)).map g).getD m 0 = g m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma rows_spec (n : ℕ) : ∀ j m, m ≤ n →
    coeff m (∏ k ∈ Icc 1 j, (((1 : PowerSeries ℤ) - X ^ k) ^ 2 * (1 - X ^ (11 * k)) ^ 2)) =
      (rows n j).getD m 0 := by
  intro j
  induction j with
  | zero =>
    intro m hm
    rw [rows, getD_map_range n m _ hm]
    simp [coeff_one]
  | succ j ih =>
    intro m hm
    rw [Finset.prod_Icc_succ_top (by omega), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, rows, conv, getD_map_range n m _ hm]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ m := by simp at hi; omega
    rw [ih i (by omega), coeff_F, getD_map_range n (m - i) _ (by omega)]

lemma N_eq (p : ℕ) (hp : 1 ≤ p) : N p = (rows p p).getD (p - 1) 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [N, coeff_succ_X_mul, Nat.add_sub_cancel]
  exact rows_spec (q + 1) (q + 1) q (by omega)

lemma M_eq (p : ℕ) [NeZero p] : M p = (Finset.univ.filter
    (fun z : ZMod p × ZMod p => z.2 ^ 2 = z.1 ^ 3 - 4 * z.1 ^ 2 + 16)).card := by
  rw [M, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem solution : type_of% @OMA.S_mo_456507.main := by
  intro p hp h2 h31
  interval_cases p
  all_goals first
    | exact absurd rfl h2
    | (revert hp; norm_num; done)
    | (rw [M_eq, N_eq _ (by norm_num)]; decide +kernel)

end MO456507

theorem OMA.solution : type_of% @OMA.S_mo_456507.main := MO456507.solution
