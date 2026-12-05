import OMAStatements.S_mo_389233
import Mathlib

open OMA.S_mo_389233

theorem OMA.solution : type_of% @OMA.S_mo_389233.main := by
  intro q hq hq1 n s hr
  let m := n+s
  let r := ratio q m
  have hf (i : ℕ) : 0 < 1-q^(i+1) := sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))
  have hp (k : ℕ) : 0 < poch q k := Finset.prod_pos fun i _ ↦ hf i
  have hprod : 0 ≤ ∏' i : ℕ, (1-q^(i+1)) := tprod_nonneg fun i ↦ (hf i).le
  have ht (k : ℕ) : 0 ≤ term q k := by unfold term; positivity
  have hrat (k : ℕ) : 0 ≤ ratio q k := by unfold ratio; positivity
  have recu (k : ℕ) : term q (k+1) = term q k * ratio q k := by
    have he : (k+1)^2 = k^2 + (2*k+1) := by ring
    simp only [term, ratio, he, pow_add q, poch, Finset.prod_range_succ, mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  have rat_le (k : ℕ) (hk : m ≤ k) : ratio q k ≤ r := by
    have ha : q^(2*k+1) ≤ q^(2*m+1) := pow_le_pow_of_le_one hq.le hq1.le (by omega)
    have hb : q^(k+1) ≤ q^(m+1) := pow_le_pow_of_le_one hq.le hq1.le (by omega)
    change _ / _ ≤ _ / _
    apply (div_le_div_of_nonneg_right ha (sq_nonneg _)).trans
    apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (hf m))
    exact pow_le_pow_left₀ (hf m).le (by linarith) 2
  have bound (j : ℕ) : term q (m+j) ≤ term q m * r^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, recu, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (rat_le _ (by omega)) (hrat _) (mul_nonneg (ht m) (pow_nonneg (hrat m) j))
  have hg := (summable_geometric_of_lt_one (hrat m) hr).mul_left (term q m)
  have hs : Summable (fun j : ℕ ↦ term q (m+j)) :=
    Summable.of_nonneg_of_le (fun j ↦ ht _) bound hg
  have hall : Summable (fun j : ℕ ↦ term q (n+j)) := by
    apply (summable_nat_add_iff s).mp
    simpa [m, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
  have heq := hall.sum_add_tsum_nat_add s
  change (∑ j ∈ Finset.range s, term q (n+j)) + (∑' j : ℕ, term q (n+(j+s))) = _ at heq
  rw [← heq]
  have swap (j : ℕ) : n+(j+s) = m+j := by dsimp [m]; omega
  simp_rw [swap]
  constructor
  · apply add_le_add_right
    simpa using hs.le_tsum 0 (fun j _ ↦ ht _)
  · apply add_le_add_right
    calc
      _ ≤ ∑' j : ℕ, term q m * r^j := hs.tsum_le_tsum bound hg
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (hrat m) hr]; simp [div_eq_mul_inv, m]
