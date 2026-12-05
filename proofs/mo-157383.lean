import OMAStatements.S_mo_157383
import Mathlib

open scoped BigOperators
open OMA.S_mo_157383

private noncomputable def sgn (x : ℂ) (f : ℕ → ℂ) (n k : ℕ) : ℂ :=
  (-1) ^ (n - k) * f k / ((x - k) * k.factorial * (n - k).factorial)

private noncomputable def inc (f : ℕ → ℂ) (n k : ℕ) : ℂ :=
  (-1) ^ (n - k) * f k / (k.factorial * (n - k).factorial)

private lemma fne (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero

private lemma newt_eq (x : ℂ) (hx : ∀ k : ℕ, x ≠ k) (f : ℕ → ℂ) (n : ℕ) :
    newton x f n = falling x (n + 1) * ∑ k ∈ Finset.range (n + 1), sgn x f n k := by
  induction n with
  | zero => simp [newton, falling, sgn]; field_simp [show x ≠ 0 by simpa using hx 0]
  | succ n ih =>
    have hn : newton x f (n + 1) = newton x f n +
        falling x (n + 1) * ∑ k ∈ Finset.range (n + 2), inc f (n + 1) k := by
      unfold newton; rw [Finset.sum_range_succ]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      calc _ = ((n + 1).factorial : ℂ) / (n + 1).factorial * (falling x (n + 1) * inc f (n + 1) k) := by
            unfold inc; ring
        _ = _ := by rw [div_self (fne _), one_mul]
    have hrec : (x - ((n + 1 : ℕ) : ℂ)) * ∑ k ∈ Finset.range (n + 2), sgn x f (n + 1) k =
        (∑ k ∈ Finset.range (n + 1), sgn x f n k) + ∑ k ∈ Finset.range (n + 2), inc f (n + 1) k := by
      rw [Finset.mul_sum, Finset.sum_range_succ (f := fun k => (x - ((n + 1 : ℕ) : ℂ)) * sgn x f (n + 1) k),
        Finset.sum_range_succ (f := inc f (n + 1)), ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hs : ((n : ℂ) - k + 1) ≠ 0 := by
          rw [← Nat.cast_sub hk', ← Nat.cast_succ]; exact_mod_cast Nat.succ_ne_zero (n - k)
        simp only [sgn, inc, show n + 1 - k = (n - k) + 1 by omega, pow_succ,
          Nat.factorial_succ, Nat.cast_succ, Nat.cast_mul, Nat.cast_sub hk']
        field_simp [sub_ne_zero.mpr (hx k), fne, hs]; ring
      · simp only [sgn, inc, Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
        rw [← mul_div_assoc, mul_div_mul_left _ _ (sub_ne_zero.mpr (hx (n + 1)))]
    rw [hn, ih, show falling x (n + 2) = falling x (n + 1) * (x - (n + 1 : ℕ)) from
      Finset.prod_range_succ _ _, mul_assoc, hrec, mul_add]

private lemma rat_eq (x : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    rationalSum x f n = falling x (n + 1) * ∑ k ∈ Finset.range (n + 1), sgn x f n k := by
  unfold rationalSum
  rw [show falling x (n + 1) = falling x n * (x - n) from Finset.prod_range_succ _ _,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  calc _ = (n.factorial : ℂ) / n.factorial * ((falling x n * (x - n)) * sgn x f n k) := by
        unfold sgn; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by rw [div_self (fne n), one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_157383.main := by
  intro f x hx n
  have h12 (g : ℕ → ℂ) : newton x g n = rationalSum x g n := (newt_eq x hx g n).trans (rat_eq x g n).symm
  have hone : newton x (fun _ => 1) n = 1 := by
    unfold newton; rw [Finset.sum_eq_single 0]
    · simp [falling]
    · intro m _ hm
      have hz : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (-1) ^ (m - k) * 1) = (1 + (-1) : ℂ) ^ m := by
        rw [add_pow]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hz]; simp [zero_pow hm]
    · simp
  let C : ℂ := falling x (n + 1) * (-1) ^ n
  have hfac (g : ℕ → ℂ) : rationalSum x g n = C * ∑ k ∈ Finset.range (n + 1), baryWeight x n k * g k := by
    rw [rat_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hsn : (-1 : ℂ) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
      calc (-1 : ℂ) ^ (n - k) = (-1) ^ (n - k) * ((-1) ^ k * (-1) ^ k) := by rw [← mul_pow]; norm_num
        _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk']
    rw [sgn, hsn]; unfold C baryWeight; ring
  have hden : C * ∑ k ∈ Finset.range (n + 1), baryWeight x n k = 1 := by
    simpa using (hfac fun _ => 1).symm.trans ((h12 fun _ => 1).symm.trans hone)
  refine ⟨h12 f, (eq_div_iff fun h0 => by simp [h0] at hden).mpr ?_⟩
  rw [hfac]; linear_combination (∑ k ∈ Finset.range (n + 1), baryWeight x n k * f k) * hden
