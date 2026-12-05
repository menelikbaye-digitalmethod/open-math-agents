import OMAStatements.S_oeis_a005310
import Mathlib

open OMA.S_oeis_a005310 PowerSeries

def lm (a b : List ℤ) : List ℤ :=
  (List.range 8).map fun n => ∑ i ∈ Finset.range (n + 1), a.getD i 0 * b.getD (n - i) 0

def Ag (F : ℤ⟦X⟧) (a : List ℤ) : Prop := ∀ n < 8, coeff n F = a.getD n 0

theorem am {F G a b} (hF : Ag F a) (hG : Ag G b) : Ag (F * G) (lm a b) := fun n hn => by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G), lm,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn]
  exact Finset.sum_congr rfl fun i hi => by simp at hi; rw [hF i (by omega), hG _ (by omega)]

def lo : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0]

theorem a1 : Ag 1 lo := fun n hn => by rw [coeff_one]; interval_cases n <;> rfl

def pw (a : List ℤ) : ℕ → List ℤ
  | 0 => lo
  | m + 1 => lm (pw a m) a

theorem ap' {F a} (hF : Ag F a) : ∀ m, Ag (F ^ m) (pw a m)
  | 0 => by rw [pow_zero]; exact a1
  | m + 1 => by rw [pow_succ]; exact am (ap' hF m) hF

def lq : ℕ → List ℤ
  | 0 => lo
  | m + 1 => lm (lq m) (pw ((List.range 8).map fun i => if i = 0 then (1 : ℤ) else if m + 1 ∣ i then 2 else 0) m)

theorem aq : ∀ m, Ag (∏ k ∈ Finset.Icc 1 m, fermionicFactor k ^ (k - 1)) (lq m)
  | 0 => by simpa [lq] using a1
  | m + 1 => by
    rw [Finset.prod_Icc_succ_top (by omega), Nat.add_sub_cancel]
    exact am (aq m) (ap' (fun n hn => by simp [fermionicFactor, List.getElem?_range hn]) m)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005310.main) := by
  intro h
  have e := congrArg (coeff 7) h
  have h0 : ((-1 + C (2 : ℤ) * X) * (X - 1) : PowerSeries ℤ) = 1 - 3 * X + 2 * X ^ 2 := by
    simp only [map_ofNat]; ring
  rw [h0] at e
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_succ_X_mul,
    pow_succ, pow_zero, coeff_mk, coeff_C_mul, coeff_one, coeff_X,
    show (3 : PowerSeries ℤ) = C 3 by simp, show (2 : PowerSeries ℤ) = C 2 by simp] at e
  simp only [A005310, A005309, Finset.sum_range_succ, Finset.sum_range_zero,
    aq 0 0 (by norm_num), aq 1 1 (by norm_num), aq 2 2 (by norm_num), aq 3 3 (by norm_num),
    aq 4 4 (by norm_num), aq 5 5 (by norm_num), aq 6 6 (by norm_num), aq 7 7 (by norm_num)] at e
  revert e
  decide
