import OMAStatements.S_mo_64821
import Mathlib

namespace Aux64821
open OMA.S_mo_64821

abbrev V (n : ℕ) := Fin n → ZMod 2

noncomputable def sg {n k : ℕ} (f : V n → ZMod 2) (x : V n) (y : Fin k → V n) : ℝ :=
  (-1 : ℝ) ^ (iterDeriv f y x).val

noncomputable def ind1 {n k : ℕ} (y : Fin k → V n) : ℝ :=
  ∑ S : Finset (Fin k), if S ≠ ∅ ∧ ∑ i ∈ S, y i = 0 then (1 : ℝ) else 0

noncomputable def ind2 {n k : ℕ} (x : V n) (y : Fin k → V n) (x' : V n) : ℝ :=
  ∑ S : Finset (Fin k), if x + ∑ i ∈ S, y i = x' then (1 : ℝ) else 0

lemma neg_one_pow_val_add_one (a : ZMod 2) :
    (-1 : ℝ) ^ (1 + a).val = - (-1 : ℝ) ^ a.val := by
  have h : a = 0 ∨ a = 1 := by revert a; decide
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases h with rfl | rfl
  · rw [add_zero, h1, h0]; norm_num
  · rw [h2, h1, h0]; norm_num

lemma sg_abs {n k : ℕ} (f : V n → ZMod 2) (x : V n) (y : Fin k → V n) : |sg f x y| = 1 := by
  unfold sg
  rw [abs_pow, abs_neg, abs_one, one_pow]

lemma cardV (n : ℕ) : (Fintype.card (V n) : ℝ) = 2 ^ n := by
  simp [V, ZMod.card]

lemma cardK (n k : ℕ) : (Fintype.card (Fin k → V n) : ℝ) = (2 ^ n) ^ k := by
  simp [V, ZMod.card]

lemma cardF (n : ℕ) : (Fintype.card (V n → ZMod 2) : ℝ) = 2 ^ (2 ^ n) := by
  simp [V, ZMod.card]

lemma cardS (k : ℕ) : (Fintype.card (Finset (Fin k)) : ℝ) = 2 ^ k := by
  simp

lemma iterDeriv_add {n k : ℕ} (e f : V n → ZMod 2) (y : Fin k → V n) (x : V n) :
    iterDeriv (e + f) y x = iterDeriv e y x + iterDeriv f y x := by
  unfold iterDeriv
  simp [Finset.sum_add_distrib]

def bump {n : ℕ} (v : V n) : V n → ZMod 2 := fun u => if u = v then 1 else 0

lemma T_zero {n k : ℕ} (x x' : V n) (y y' : Fin k → V n)
    (h1 : ∀ S : Finset (Fin k), S ≠ ∅ → ∑ i ∈ S, y' i ≠ 0)
    (h2 : ∀ S : Finset (Fin k), x + ∑ i ∈ S, y i ≠ x') :
    ∑ f : V n → ZMod 2, sg f x y * sg f x' y' = 0 := by
  have e1 : iterDeriv (bump x') y' x' = 1 := by
    unfold iterDeriv bump
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      rw [if_neg]
      intro h
      exact h1 S hS (by simpa using h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have e2 : iterDeriv (bump x') y x = 0 := by
    unfold iterDeriv bump
    exact Finset.sum_eq_zero fun S _ => if_neg (h2 S)
  have key : ∀ f : V n → ZMod 2,
      sg (bump x' + f) x y * sg (bump x' + f) x' y' = - (sg f x y * sg f x' y') := by
    intro f
    unfold sg
    rw [iterDeriv_add, iterDeriv_add, e1, e2, zero_add, neg_one_pow_val_add_one]
    ring
  have h := Fintype.sum_equiv (Equiv.addLeft (bump x'))
    (fun f => sg (bump x' + f) x y * sg (bump x' + f) x' y')
    (fun f => sg f x y * sg f x' y') (fun f => rfl)
  simp only [key] at h
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma ind1_nonneg {n k : ℕ} (y : Fin k → V n) : 0 ≤ ind1 y :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma ind2_nonneg {n k : ℕ} (x : V n) (y : Fin k → V n) (x' : V n) : 0 ≤ ind2 x y x' :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma T_le_card {n k : ℕ} (x x' : V n) (y y' : Fin k → V n) :
    ∑ f : V n → ZMod 2, sg f x y * sg f x' y' ≤ (2 : ℝ) ^ (2 ^ n) := by
  rw [← cardF n]
  calc ∑ f : V n → ZMod 2, sg f x y * sg f x' y' ≤ ∑ f : V n → ZMod 2, (1 : ℝ) := by
        refine Finset.sum_le_sum fun f _ => ?_
        have h1 := sg_abs f x y
        have h2 := sg_abs f x' y'
        calc sg f x y * sg f x' y' ≤ |sg f x y * sg f x' y'| := le_abs_self _
          _ = 1 := by rw [abs_mul, h1, h2, mul_one]
    _ = _ := by simp

lemma T_le {n k : ℕ} (x x' : V n) (y y' : Fin k → V n) :
    ∑ f : V n → ZMod 2, sg f x y * sg f x' y'
      ≤ (2 : ℝ) ^ (2 ^ n) * (ind1 y' + ind2 x y x') := by
  have hF : (0 : ℝ) < 2 ^ (2 ^ n) := by positivity
  by_cases h1 : ∀ S : Finset (Fin k), S ≠ ∅ → ∑ i ∈ S, y' i ≠ 0
  · by_cases h2 : ∀ S : Finset (Fin k), x + ∑ i ∈ S, y i ≠ x'
    · rw [T_zero x x' y y' h1 h2]
      exact mul_nonneg hF.le (add_nonneg (ind1_nonneg _) (ind2_nonneg _ _ _))
    · push Not at h2
      obtain ⟨S, hS⟩ := h2
      have h3 : (1 : ℝ) ≤ ind2 x y x' := by
        unfold ind2
        have h4 : (if x + ∑ i ∈ S, y i = x' then (1 : ℝ) else 0)
            ≤ ∑ S : Finset (Fin k), if x + ∑ i ∈ S, y i = x' then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun S : Finset (Fin k) => if x + ∑ i ∈ S, y i = x' then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ S)
        rwa [if_pos hS] at h4
      have h5 := T_le_card x x' y y'
      have h6 := ind1_nonneg y'
      nlinarith
  · push Not at h1
    obtain ⟨S, hS, hS0⟩ := h1
    have h3 : (1 : ℝ) ≤ ind1 y' := by
      unfold ind1
      have h4 : (if S ≠ ∅ ∧ ∑ i ∈ S, y' i = 0 then (1 : ℝ) else 0)
          ≤ ∑ S : Finset (Fin k), if S ≠ ∅ ∧ ∑ i ∈ S, y' i = 0 then (1 : ℝ) else 0 :=
        Finset.single_le_sum
          (f := fun S : Finset (Fin k) => if S ≠ ∅ ∧ ∑ i ∈ S, y' i = 0 then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ S)
      rwa [if_pos ⟨Finset.nonempty_iff_ne_empty.mp hS, hS0⟩] at h4
    have h5 := T_le_card x x' y y'
    have h6 := ind2_nonneg x y x'
    nlinarith

lemma q_add_single {n k : ℕ} (S : Finset (Fin k)) (i : Fin k) (hi : i ∈ S)
    (y : Fin k → V n) (c : V n) :
    ∑ j ∈ S, (y + (Pi.single i c : Fin k → V n)) j = ∑ j ∈ S, y j + c := by
  simp [Finset.sum_add_distrib, Finset.sum_pi_single', hi]

lemma count1 {n k : ℕ} (S : Finset (Fin k)) (hS : S ≠ ∅) :
    (∑ y : Fin k → V n, if ∑ i ∈ S, y i = 0 then (1 : ℝ) else 0) * 2 ^ n = (2 ^ n) ^ k := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  have hc : ∀ c : V n, (∑ y : Fin k → V n, if ∑ j ∈ S, y j = c then (1 : ℝ) else 0)
      = ∑ y : Fin k → V n, if ∑ j ∈ S, y j = 0 then (1 : ℝ) else 0 := by
    intro c
    rw [← Fintype.sum_equiv (Equiv.addRight (Pi.single i c : Fin k → V n))
      (fun y => if ∑ j ∈ S, (y + (Pi.single i c : Fin k → V n)) j = c then (1 : ℝ) else 0)
      (fun y => if ∑ j ∈ S, y j = c then (1 : ℝ) else 0) (fun y => rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [q_add_single S i hi y c]
    simp
  have htot : ∑ c : V n, ∑ y : Fin k → V n, (if ∑ j ∈ S, y j = c then (1 : ℝ) else 0)
      = (2 ^ n) ^ k := by
    rw [Finset.sum_comm, ← cardK n k]
    simp
  rw [← htot]
  simp only [hc]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardV, mul_comm]

lemma sum_ind1 {n k : ℕ} :
    (∑ y : Fin k → V n, ind1 y) * 2 ^ n ≤ 2 ^ k * (2 ^ n) ^ k := by
  unfold ind1
  rw [Finset.sum_comm, Finset.sum_mul, ← cardS k, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S = ∅
  · simp [hS]
  · simp only [hS, ne_eq, not_false_eq_true, true_and]
    exact (count1 S hS).le

lemma sum_ind2 {n k : ℕ} (x : V n) (y : Fin k → V n) :
    ∑ x' : V n, ind2 x y x' = 2 ^ k := by
  unfold ind2
  rw [Finset.sum_comm, ← cardS k]
  simp

lemma sum4 {n k : ℕ} :
    ∑ x : V n, ∑ y : Fin k → V n, ∑ y' : Fin k → V n, ∑ x' : V n, (ind1 y' + ind2 x y x')
      ≤ 2 * (2 ^ k * 2 ^ n * ((2 ^ n) ^ k) ^ 2) := by
  have h1 : ∀ (x : V n) (y : Fin k → V n),
      ∑ y' : Fin k → V n, ∑ x' : V n, (ind1 y' + ind2 x y x')
        = 2 ^ n * (∑ y' : Fin k → V n, ind1 y') + (2 ^ n) ^ k * 2 ^ k := by
    intro x y
    simp only [Finset.sum_add_distrib, sum_ind2, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, cardV, cardK, ← Finset.mul_sum]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardV, cardK]
  have h2 := sum_ind1 (n := n) (k := k)
  have hp : (0 : ℝ) < 2 ^ n * (2 ^ n) ^ k := by positivity
  have h3 : 2 ^ n * (2 ^ n) ^ k * (2 ^ n * ∑ y' : Fin k → V n, ind1 y')
      ≤ 2 ^ n * (2 ^ n) ^ k * (2 ^ k * (2 ^ n) ^ k) := by
    rw [mul_comm (2 ^ n) (∑ y' : Fin k → V n, ind1 y')]
    exact mul_le_mul_of_nonneg_left h2 hp.le
  nlinarith

lemma swap4 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (t : C → A → B → B → A → ℝ) :
    ∑ f, ∑ x, ∑ y, ∑ y', ∑ x', t f x y y' x' = ∑ x, ∑ y, ∑ y', ∑ x', ∑ f, t f x y y' x' := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]

lemma second_moment (n k : ℕ) :
    ∑ f : V n → ZMod 2, (gowersPow n k f) ^ 2 ≤ 2 ^ (2 ^ n) * (2 ^ (k + 1) / 2 ^ n) := by
  have hN : (2 : ℝ) ^ (n * (k + 1)) = 2 ^ n * (2 ^ n) ^ k := by
    rw [← pow_mul, ← pow_add]
    ring_nf
  have hexp : ∀ f : V n → ZMod 2, (gowersPow n k f) ^ 2
      = (∑ x : V n, ∑ y : Fin k → V n, ∑ y' : Fin k → V n, ∑ x' : V n,
          sg f x y * sg f x' y') / (2 ^ n * (2 ^ n) ^ k) ^ 2 := by
    intro f
    unfold gowersPow
    rw [hN, div_pow]
    congr 1
    have h1 : (∑ x : V n, ∑ y : Fin k → V n, (-1 : ℝ) ^ (iterDeriv f y x).val)
        = ∑ x : V n, ∑ y : Fin k → V n, sg f x y := rfl
    have h2 : (∑ x : V n, ∑ y : Fin k → V n, sg f x y)
        = ∑ y' : Fin k → V n, ∑ x' : V n, sg f x' y' := Finset.sum_comm
    rw [h1, sq]
    nth_rewrite 2 [h2]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.mul_sum]
  simp only [hexp]
  rw [← Finset.sum_div, swap4, div_le_iff₀ (by positivity)]
  calc ∑ x : V n, ∑ y : Fin k → V n, ∑ y' : Fin k → V n, ∑ x' : V n,
        ∑ f : V n → ZMod 2, sg f x y * sg f x' y'
      ≤ ∑ x : V n, ∑ y : Fin k → V n, ∑ y' : Fin k → V n, ∑ x' : V n,
        (2 : ℝ) ^ (2 ^ n) * (ind1 y' + ind2 x y x') :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum fun y' _ => Finset.sum_le_sum fun x' _ => T_le x x' y y'
    _ = 2 ^ (2 ^ n) * ∑ x : V n, ∑ y : Fin k → V n, ∑ y' : Fin k → V n, ∑ x' : V n,
        (ind1 y' + ind2 x y x') := by simp only [Finset.mul_sum]
    _ ≤ 2 ^ (2 ^ n) * (2 * (2 ^ k * 2 ^ n * ((2 ^ n) ^ k) ^ 2)) :=
        mul_le_mul_of_nonneg_left sum4 (by positivity)
    _ = _ := by
        field_simp
        ring

lemma jensen_bound (n k : ℕ) :
    |expectedGowers n k| ≤ ((2 : ℝ) ^ (k + 1) / 2 ^ n) ^ (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) := by
  have hFpos : (0 : ℝ) < 2 ^ (2 ^ n) := by positivity
  obtain ⟨z, hz⟩ : ∃ z : (V n → ZMod 2) → ℝ,
      z = fun f => |gowersPow n k f| ^ ((1 : ℝ) / 2 ^ k) := ⟨_, rfl⟩
  have hz0 : ∀ f, 0 ≤ z f := fun f => by
    rw [hz]; exact Real.rpow_nonneg (abs_nonneg _) _
  have hzp : ∀ f, z f ^ (2 ^ (k + 1)) = (gowersPow n k f) ^ 2 := by
    intro f
    rw [hz]
    simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    have h2 : (1 : ℝ) / 2 ^ k * ((2 ^ (k + 1) : ℕ) : ℝ) = 2 := by
      push_cast
      rw [pow_succ]
      field_simp
    rw [h2, Real.rpow_two, sq_abs]
  have h1 : |expectedGowers n k| ≤ ∑ f : V n → ZMod 2, (1 / (2 : ℝ) ^ (2 ^ n)) * z f := by
    unfold expectedGowers
    rw [abs_div, abs_of_pos hFpos, ← Finset.mul_sum, div_eq_mul_inv, mul_comm, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hFpos.le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [hz]
    exact Real.abs_rpow_le_abs_rpow _ _
  have hJ := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
    (fun _ : V n → ZMod 2 => 1 / (2 : ℝ) ^ (2 ^ n)) z (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardF]; field_simp)
    (fun f _ => hz0 f) (2 ^ (k + 1))
  have hB : ∑ f : V n → ZMod 2, (1 / (2 : ℝ) ^ (2 ^ n)) * z f ^ (2 ^ (k + 1))
      ≤ (2 : ℝ) ^ (k + 1) / 2 ^ n := by
    simp only [hzp]
    rw [← Finset.mul_sum]
    calc 1 / (2 : ℝ) ^ (2 ^ n) * ∑ f : V n → ZMod 2, (gowersPow n k f) ^ 2
        ≤ 1 / (2 : ℝ) ^ (2 ^ n) * (2 ^ (2 ^ n) * (2 ^ (k + 1) / 2 ^ n)) :=
          mul_le_mul_of_nonneg_left (second_moment n k) (by positivity)
      _ = _ := by field_simp
  have hm0 : 0 ≤ ∑ f : V n → ZMod 2, (1 / (2 : ℝ) ^ (2 ^ n)) * z f :=
    Finset.sum_nonneg fun f _ => mul_nonneg (by positivity) (hz0 f)
  have hfin : ∑ f : V n → ZMod 2, (1 / (2 : ℝ) ^ (2 ^ n)) * z f
      ≤ ((2 : ℝ) ^ (k + 1) / 2 ^ n) ^ (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) := by
    rw [← Real.pow_rpow_inv_natCast hm0 (n := 2 ^ (k + 1)) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (hJ.trans hB) (by positivity)
  exact h1.trans hfin

end Aux64821

theorem OMA.solution : type_of% @OMA.S_mo_64821.main := by
  intro k _ _
  have hlim : Filter.Tendsto
      (fun n : ℕ => ((2 : ℝ) ^ (k + 1) / 2 ^ n) ^ (((2 ^ (k + 1) : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (k + 1) / 2 ^ n) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have h2 := h1.rpow_const (p := ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹) (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity)] at h2
  exact squeeze_zero_norm (fun n => by
    rw [Real.norm_eq_abs]
    exact Aux64821.jensen_bound n k) hlim
