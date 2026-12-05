import OMAStatements.S_mo_444765
import Mathlib

namespace OMA.P_mo_444765

open Filter Finset OMA.S_mo_444765
open scoped BigOperators Topology

lemma J_cont : Continuous J := by
  unfold J; fun_prop

lemma J_even (t : ℝ) : J (-t) = J t := by
  unfold J
  rw [show (1 + -t) / 2 = 1 - (1 + t) / 2 by ring, Real.binEntropy_one_sub]

lemma J_nonneg (t : ℝ) : 0 ≤ J t := by
  unfold J; linarith [Real.binEntropy_le_log_two (p := (1 + t) / 2)]

lemma J_zero : J 0 = 0 := by
  unfold J
  rw [show (1 + (0 : ℝ)) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv, sub_self]

lemma J_abs (t : ℝ) : J |t| = J t := by
  rcases abs_choice t with h | h <;> rw [h]; exact J_even t

/-- J composed with exp, the convex function used for Jensen -/
noncomputable def psi (u : ℝ) : ℝ := J (Real.exp u)

noncomputable def dpsi (u : ℝ) : ℝ :=
  (Real.log ((1 + Real.exp u) / 2) - Real.log (1 - (1 + Real.exp u) / 2)) * (Real.exp u / 2)

lemma psi_hasDeriv (u : ℝ) (hu : u < 0) : HasDerivAt psi (dpsi u) u := by
  have he : Real.exp u < 1 := (by simpa using Real.exp_lt_exp.2 hu)
  have hp0 : (1 + Real.exp u) / 2 ≠ 0 := by positivity
  have hp1 : (1 + Real.exp u) / 2 ≠ 1 := by intro h; linarith
  have h1 := (Real.hasDerivAt_binEntropy hp0 hp1).comp u
    (((Real.hasDerivAt_exp u).const_add 1).div_const 2)
  have h2 := h1.const_sub (Real.log 2)
  show HasDerivAt (fun x => Real.log 2 - (Real.binEntropy ∘ fun x => (1 + Real.exp x) / 2) x)
    (dpsi u) u
  exact h2.congr_deriv (by unfold dpsi; ring)

lemma psi_convex : ConvexOn ℝ (Set.Iic 0) psi := by
  apply MonotoneOn.convexOn_of_deriv (convex_Iic 0)
  · exact (J_cont.comp Real.continuous_exp).continuousOn
  · rw [interior_Iic]
    intro u hu
    exact (psi_hasDeriv u hu).differentiableAt.differentiableWithinAt
  · rw [interior_Iic]
    intro u hu v hv huv
    rw [(psi_hasDeriv u hu).deriv, (psi_hasDeriv v hv).deriv]
    unfold dpsi
    have eu := Real.exp_pos u
    have ev := Real.exp_pos v
    have euv : Real.exp u ≤ Real.exp v := Real.exp_le_exp.2 huv
    have ev1 : Real.exp v < 1 := (by simpa using Real.exp_lt_exp.2 hv)
    apply mul_le_mul _ (by linarith) (by positivity)
    · have : Real.log (1 - (1 + Real.exp v) / 2) ≤ Real.log ((1 + Real.exp v) / 2) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    · have a1 : Real.log ((1 + Real.exp u) / 2) ≤ Real.log ((1 + Real.exp v) / 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have a2 : Real.log (1 - (1 + Real.exp v) / 2) ≤ Real.log (1 - (1 + Real.exp u) / 2) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith

lemma jensen (k : ℕ) (hk : 0 < k) (t : Fin k → ℝ) (ht : ∀ i, |t i| ≤ 1) :
    (k : ℝ) * J (|∏ i, t i| ^ (1 / (k : ℝ))) ≤ ∑ i, J (t i) := by
  by_cases h0 : ∃ i, t i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, abs_zero,
      Real.zero_rpow (by positivity), J_zero, mul_zero]
    exact Finset.sum_nonneg (fun i _ => J_nonneg _)
  push Not at h0
  have hpos : ∀ i, 0 < |t i| := fun i => abs_pos.2 (h0 i)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hJ := psi_convex.map_sum_le (t := Finset.univ) (w := fun _ => 1 / (k : ℝ))
    (p := fun i => Real.log |t i|) (fun _ _ => by positivity)
    (by simp; field_simp) (fun i _ => Real.log_nonpos (abs_nonneg _) (ht i))
  simp only [psi, smul_eq_mul] at hJ
  have e1 : Real.exp (∑ i, 1 / (k : ℝ) * Real.log |t i|) = |∏ i, t i| ^ (1 / (k : ℝ)) := by
    rw [← Finset.mul_sum, ← Real.log_prod (fun i _ => (hpos i).ne'), Finset.abs_prod,
      Real.rpow_def_of_pos (Finset.prod_pos (fun i _ => hpos i)), mul_comm]
  have e2 : ∀ i, J (Real.exp (Real.log |t i|)) = J (t i) := fun i => by
    rw [Real.exp_log (hpos i), J_abs]
  rw [e1] at hJ
  simp only [e2] at hJ
  rw [← Finset.mul_sum] at hJ
  have := mul_le_mul_of_nonneg_left hJ hkpos.le
  rwa [← mul_assoc, mul_one_div_cancel hkpos.ne', one_mul] at this

lemma exp_mul_log (x : ℝ) (j : ℕ) (hx : 0 ≤ x) (h : x = 0 → j = 0) :
    Real.exp (j * Real.log x) = x ^ j := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, h h0.symm]; simp
  · rw [Real.exp_nat_mul, Real.exp_log h0]

/-- binomial term -/
noncomputable def bt (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

lemma bt_sum (n : ℕ) (p : ℝ) : ∑ j ∈ range (n + 1), bt n p j = 1 := by
  have := (add_pow p (1 - p) n).symm
  rw [show p + (1 - p) = 1 by ring, one_pow] at this
  rw [← this]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold bt; ring

lemma bt_nonneg (n : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (j : ℕ) : 0 ≤ bt n p j := by
  unfold bt
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma bt_ratio (n j : ℕ) (p : ℝ) (hj : j < n) :
    bt n p (j + 1) * ((j + 1) * (1 - p)) = bt n p j * ((n - j : ℕ) * p) := by
  unfold bt
  have e := Nat.choose_succ_right_eq n j
  have e' : ((n.choose (j + 1) : ℕ) : ℝ) * (j + 1) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
    exact_mod_cast e
  have e2 : (1 - p) ^ (n - j) = (1 - p) ^ (n - (j + 1)) * (1 - p) := by
    rw [← pow_succ]; congr 1; omega
  rw [e2]
  linear_combination p ^ j * p * (1 - p) ^ (n - (j + 1)) * (1 - p) * e'

lemma bt_max (n m : ℕ) (hn : 0 < n) (hm : m ≤ n) (j : ℕ) (hj : j ≤ n) :
    bt n ((m : ℝ) / n) j ≤ bt n ((m : ℝ) / n) m := by
  set p := (m : ℝ) / n with hp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hnr]; exact_mod_cast hm
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    simp only [hp, Nat.cast_zero, zero_div]
    unfold bt
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0; rfl
    · simp [zero_pow hj0.ne']
  rcases (show m = n ∨ m < n by omega) with hmn | hmn
  · subst hmn
    have : p = 1 := by rw [hp, div_self hnr.ne']
    rw [this]
    unfold bt
    rcases (show j = m ∨ j < m by omega) with h | h
    · rw [h]
    · simp [zero_pow (show m - j ≠ 0 by omega)]
  -- 0 < m < n
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hnm : (m : ℝ) < n := by exact_mod_cast hmn
  have key : ∀ i, i < n → bt n p (i + 1) * ((i + 1) * (n - m)) = bt n p i * ((n - i : ℕ) * m) := by
    intro i hi
    have := bt_ratio n i p hi
    have e1 : (1 - p) * n = n - m := by rw [hp]; field_simp
    have e2 : p * n = m := by rw [hp]; field_simp
    calc bt n p (i + 1) * ((i + 1) * (n - m)) = bt n p (i + 1) * ((i + 1) * (1 - p)) * n := by
          rw [← e1]; ring
      _ = bt n p i * ((n - i : ℕ) * p) * n := by rw [this]
      _ = bt n p i * ((n - i : ℕ) * m) := by rw [← e2]; ring
  have up : ∀ i, i < m → bt n p i ≤ bt n p (i + 1) := by
    intro i hi
    have k := key i (by omega)
    have hb := bt_nonneg n p hp0 hp1 i
    have hc : ((n - i : ℕ) : ℝ) = n - i := by push_cast [show i ≤ n by omega]; ring
    rw [hc] at k
    have hir : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
    have hpos : (0 : ℝ) < (i + 1) * (n - m) := by positivity
    have : bt n p i * ((i + 1) * (n - m)) ≤ bt n p i * ((n - i) * m) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hb
    rw [← k] at this
    exact le_of_mul_le_mul_right this hpos
  have dn : ∀ i, m ≤ i → i < n → bt n p (i + 1) ≤ bt n p i := by
    intro i hi hin
    have k := key i hin
    have hb := bt_nonneg n p hp0 hp1 i
    have hc : ((n - i : ℕ) : ℝ) = n - i := by push_cast [show i ≤ n by omega]; ring
    rw [hc] at k
    have hir : (m : ℝ) ≤ i := by exact_mod_cast hi
    have hin' : (i : ℝ) < n := by exact_mod_cast hin
    have hpos : (0 : ℝ) < (i + 1) * (n - m) := by positivity
    have : bt n p i * ((n - i) * m) ≤ bt n p i * ((i + 1) * (n - m)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hb
    rw [← k, mul_comm (bt n p i)] at this
    rw [mul_comm (bt n p (i + 1))] at this
    exact le_of_mul_le_mul_left this hpos
  rcases (show j ≤ m ∨ m < j by omega) with h | h
  · have : ∀ d, j + d ≤ m → bt n p j ≤ bt n p (j + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih => intro hd; exact (ih (by omega)).trans (up _ (by omega))
    have := this (m - j) (by omega)
    rwa [show j + (m - j) = m by omega] at this
  · have : ∀ d, m + d ≤ n → bt n p (m + d) ≤ bt n p m := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := dn (m + d) (by omega) (by omega)
        rw [show m + (d + 1) = m + d + 1 by omega]
        exact h1.trans (ih (by omega))
    have := this (j - m) (by omega)
    rwa [show m + (j - m) = j by omega] at this

lemma bt_m (n m : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    bt n ((m : ℝ) / n) m = (n.choose m : ℝ) * Real.exp (-(n * Real.binEntropy ((m : ℝ) / n))) := by
  set p := (m : ℝ) / n with hp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hnr]; exact_mod_cast hm
  unfold bt
  rw [mul_assoc]
  congr 1
  have e : -(n * Real.binEntropy p) = m * Real.log p + ((n - m : ℕ) : ℝ) * Real.log (1 - p) := by
    unfold Real.binEntropy
    rw [Real.log_inv, Real.log_inv]
    push_cast [hm]
    have : (n : ℝ) * p = m := by rw [hp]; field_simp
    linear_combination (Real.log p - Real.log (1 - p)) * this
  rw [e, Real.exp_add, exp_mul_log p m hp0, exp_mul_log (1 - p) (n - m) (by linarith)]
  · intro h
    have : (m : ℝ) = n := by
      have : p = 1 := by linarith
      rw [hp, div_eq_one_iff_eq hnr.ne'] at this; exact this
    have : m = n := by exact_mod_cast this
    omega
  · intro h
    rw [hp] at h
    rcases div_eq_zero_iff.1 h with h | h
    · exact_mod_cast h
    · exact absurd h hnr.ne'

lemma J_mean (n : ℕ) (hn : 0 < n) (m : Fin (n + 1)) :
    Real.exp (-(n : ℝ) * J (mean n m)) =
      Real.exp (n * Real.binEntropy ((m.val : ℝ) / n)) / 2 ^ n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  unfold J mean
  rw [show (1 + (2 * (m.val : ℝ) / n - 1)) / 2 = (m.val : ℝ) / n by ring]
  rw [show -(n : ℝ) * (Real.log 2 - Real.binEntropy ((m.val : ℝ) / n)) =
    n * Real.binEntropy ((m.val : ℝ) / n) - n * Real.log 2 by ring, Real.exp_sub]
  congr 1
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

lemma mass_upper (n : ℕ) (hn : 0 < n) (m : Fin (n + 1)) :
    mass n m ≤ Real.exp (-(n : ℝ) * J (mean n m)) := by
  have hm : m.val ≤ n := Nat.lt_succ_iff.1 m.2
  rw [J_mean n hn m]
  unfold mass
  have hb := bt_m n m.val hn hm
  have hle : bt n ((m.val : ℝ) / n) m.val ≤ 1 := by
    rw [← bt_sum n ((m.val : ℝ) / n)]
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hp1 : (m.val : ℝ) / n ≤ 1 := by rw [div_le_one hnr]; exact_mod_cast hm
    exact Finset.single_le_sum (f := bt n ((m.val : ℝ) / n))
      (fun j _ => bt_nonneg n _ (by positivity) hp1 j) (Finset.mem_range.2 (by omega))
  rw [hb] at hle
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_div_iff_of_pos_right h2]
  have hE := Real.exp_pos (n * Real.binEntropy ((m.val : ℝ) / n))
  have : Real.exp (-(n * Real.binEntropy ((m.val : ℝ) / n))) *
      Real.exp (n * Real.binEntropy ((m.val : ℝ) / n)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

lemma mass_lower (n : ℕ) (hn : 0 < n) (m : Fin (n + 1)) :
    Real.exp (-(n : ℝ) * J (mean n m)) / (n + 1) ≤ mass n m := by
  have hm : m.val ≤ n := Nat.lt_succ_iff.1 m.2
  rw [J_mean n hn m]
  unfold mass
  have hb := bt_m n m.val hn hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hge : 1 ≤ (n + 1) * bt n ((m.val : ℝ) / n) m.val := by
    have := Finset.sum_le_sum (s := range (n + 1)) (fun j hj =>
      bt_max n m.val hn hm j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    rw [sum_const, card_range, nsmul_eq_mul, bt_sum] at this
    push_cast at this
    exact this
  rw [hb] at hge
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hE := Real.exp_pos (n * Real.binEntropy ((m.val : ℝ) / n))
  have : Real.exp (-(n * Real.binEntropy ((m.val : ℝ) / n))) *
      Real.exp (n * Real.binEntropy ((m.val : ℝ) / n)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [div_div, div_le_div_iff₀ (by positivity) h2]
  set A := Real.exp (-(n * Real.binEntropy ((m.val : ℝ) / n)))
  set E := Real.exp (n * Real.binEntropy ((m.val : ℝ) / n))
  calc E * 2 ^ n = 1 * (E * 2 ^ n) := by ring
    _ ≤ ((n + 1) * ((n.choose m.val : ℝ) * A)) * (E * 2 ^ n) :=
        mul_le_mul_of_nonneg_right hge (le_of_lt (mul_pos hE h2))
    _ = (n.choose m.val : ℝ) * (2 ^ n * (n + 1)) * (A * E) := by ring
    _ = (n.choose m.val : ℝ) * (2 ^ n * (n + 1)) := by rw [this, mul_one]

lemma mass_nonneg (n : ℕ) (m : Fin (n + 1)) : 0 ≤ mass n m := by
  unfold mass; positivity

lemma mean_abs (n : ℕ) (hn : 0 < n) (m : Fin (n + 1)) : |mean n m| ≤ 1 := by
  have hm : (m.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 m.2
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  unfold mean
  rw [abs_le]
  constructor
  · have : 0 ≤ 2 * (m.val : ℝ) / n := by positivity
    linarith
  · have : 2 * (m.val : ℝ) / n ≤ 2 := by rw [div_le_iff₀ hnr]; linarith
    linarith

lemma poly_geom (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ k * a ^ n ≤ b ^ n := by
  have hb : 0 < b := by linarith
  set q := a / b with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : |q| < 1 := by rw [abs_of_nonneg hq0, hq, div_lt_one hb]; exact hab
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one k hq1
  have hev := ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2 ^ k))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h1 : ((n : ℝ) + 1) ^ k ≤ 2 ^ k * (n : ℝ) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have h2 : 2 ^ k * ((n : ℝ) ^ k * q ^ n) ≤ 1 := by
    have := hn.le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hab' : a ^ n = q ^ n * b ^ n := by rw [hq, div_pow]; field_simp
  rw [hab']
  have hbn : 0 < b ^ n := by positivity
  calc ((n : ℝ) + 1) ^ k * (q ^ n * b ^ n) ≤ (2 ^ k * (n : ℝ) ^ k) * (q ^ n * b ^ n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 ^ k * ((n : ℝ) ^ k * q ^ n)) * b ^ n := by ring
    _ ≤ 1 * b ^ n := mul_le_mul_of_nonneg_right h2 hbn.le
    _ = b ^ n := one_mul _

lemma weight_eq (k : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    weight k x = Real.exp (-(k : ℝ) * J (|x| ^ (1 / (k : ℝ)))) := by
  unfold weight; rw [if_pos hx]

lemma term_upper (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (m : Fin k → Fin (n + 1)) :
    ∏ i, mass n (m i) ≤ weight k (∏ i, mean n (m i)) ^ n := by
  have hP : |∏ i, mean n (m i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => mean_abs n hn (m i))
  rw [weight_eq k _ hP]
  calc ∏ i, mass n (m i) ≤ ∏ i, Real.exp (-(n : ℝ) * J (mean n (m i))) :=
        Finset.prod_le_prod (fun i _ => mass_nonneg n (m i)) (fun i _ => mass_upper n hn (m i))
    _ = Real.exp (-(n : ℝ) * ∑ i, J (mean n (m i))) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (-(n : ℝ) * ((k : ℝ) * J (|∏ i, mean n (m i)| ^ (1 / (k : ℝ))))) := by
        apply Real.exp_le_exp.2
        have := jensen k hk (fun i => mean n (m i)) (fun i => mean_abs n hn (m i))
        have hnr : (0 : ℝ) ≤ n := by positivity
        nlinarith
    _ = Real.exp (-(k : ℝ) * J (|∏ i, mean n (m i)| ^ (1 / (k : ℝ)))) ^ n := by
        rw [← Real.exp_nat_mul]; ring_nf

lemma part_c (k : ℕ) (hk : 0 < k) (F : Set ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hF : ∀ x ∈ F, weight k x ≤ a) : ∀ᶠ n : ℕ in atTop, prob n k F ≤ b ^ n := by
  filter_upwards [poly_geom k a b ha hab, eventually_ge_atTop 1] with n hn hn1
  refine le_trans ?_ hn
  classical
  unfold prob
  have hcard : (Finset.univ : Finset (Fin k → Fin (n + 1))).card = (n + 1) ^ k := by
    simp
  have hb : ∀ m ∈ (Finset.univ : Finset (Fin k → Fin (n + 1))),
      (if (∏ i : Fin k, mean n (m i)) ∈ F then ∏ i : Fin k, mass n (m i) else 0) ≤ a ^ n := by
    intro m _
    split_ifs with h
    · refine (term_upper n k (by omega) hk m).trans ?_
      have hw0 : 0 ≤ weight k (∏ i, mean n (m i)) := by
        unfold weight; split_ifs <;> positivity
      exact pow_le_pow_left₀ hw0 (hF _ h) n
    · positivity
  convert Finset.sum_le_card_nsmul _ _ _ hb using 1
  rw [hcard, nsmul_eq_mul]
  push_cast
  ring

lemma part_a (k : ℕ) (hk : 0 < k) (c : ℝ) (hc : 0 < c) : IsCompact {x | c ≤ weight k x} := by
  have hf : Continuous (fun x : ℝ => Real.exp (-(k : ℝ) * J (|x| ^ (1 / (k : ℝ))))) := by
    apply Real.continuous_exp.comp
    apply continuous_const.mul
    apply J_cont.comp
    exact continuous_abs.rpow_const (fun _ => Or.inr (by positivity))
  have e : {x | c ≤ weight k x} =
      Set.Icc (-1) 1 ∩ {x | c ≤ Real.exp (-(k : ℝ) * J (|x| ^ (1 / (k : ℝ))))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, weight]
    rw [← abs_le]
    split_ifs with h
    · simp [h]
    · simp only [h, false_and, iff_false, not_le]; exact hc
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_le continuous_const hf)

/-- grid point below a target value -/
noncomputable def grid (n : ℕ) (T : ℝ) (hT : T ≤ 1) : Fin (n + 1) :=
  ⟨⌊(n : ℝ) * (T + 1) / 2⌋₊, Nat.lt_succ_iff.2 (Nat.floor_le_of_le (by nlinarith [
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))⟩

lemma grid_close (n : ℕ) (hn : 0 < n) (T : ℝ) (hT : T ≤ 1) (hT' : -1 ≤ T) :
    |mean n (grid n T hT) - T| ≤ 2 / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  unfold mean grid
  simp only
  set y := (n : ℝ) * (T + 1) / 2
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (by norm_num)
  have h1 := Nat.floor_le hy
  have h2 := Nat.lt_floor_add_one y
  have eT : T = 2 * y / n - 1 := by simp only [y]; field_simp; ring
  rw [eT, abs_le]
  constructor
  · rw [show -(2 / (n : ℝ)) = 2 * (y - 1) / n - 2 * y / n by field_simp; ring]
    have : 2 * (y - 1) / n ≤ 2 * (⌊y⌋₊ : ℝ) / n := by
      apply div_le_div_of_nonneg_right _ hnr.le; linarith
    linarith
  · have : 2 * (⌊y⌋₊ : ℝ) / n ≤ 2 * y / n := by
      apply div_le_div_of_nonneg_right _ hnr.le; linarith
    have : (0 : ℝ) ≤ 2 / n := by positivity
    linarith

lemma grid_tendsto (T : ℝ) (hT : T ≤ 1) (hT' : -1 ≤ T) :
    Tendsto (fun n : ℕ => mean n (grid n T hT)) atTop (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun n : ℕ => 2 / (n : ℝ))
    (Eventually.of_forall (fun n => norm_nonneg _)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    exact grid_close n (by omega) T hT hT'
  · exact tendsto_const_div_atTop_nhds_zero_nat 2

lemma part_b (k : ℕ) (hk : 0 < k) (G : Set ℝ) (hG : IsOpen G) (x : ℝ) (hx : x ∈ G) (r : ℝ)
    (hr : 0 < r) (hrw : r < weight k x) : ∀ᶠ n : ℕ in atTop, r ^ n ≤ prob n k G := by
  classical
  have hx1 : |x| ≤ 1 := by
    by_contra h
    unfold weight at hrw
    rw [if_neg h] at hrw
    linarith
  set τ := |x| ^ (1 / (k : ℝ)) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := Real.rpow_le_one (abs_nonneg _) hx1 (by positivity)
  set s : ℝ := if x < 0 then -1 else 1 with hs
  set T : Fin k → ℝ := fun i => if i.val = 0 then s * τ else τ with hTdef
  have hT1 : ∀ i, T i ≤ 1 := by
    intro i; simp only [hTdef, hs]; split_ifs <;> linarith
  have hT1' : ∀ i, -1 ≤ T i := by
    intro i; simp only [hTdef, hs]; split_ifs <;> linarith
  have hJT : ∀ i, J (T i) = J τ := by
    intro i; simp only [hTdef, hs]; split_ifs
    · rw [neg_one_mul, J_even]
    · rw [one_mul]
    · rfl
  have hprodT : ∏ i, T i = x := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Fin.prod_univ_succ]
    simp only [hTdef, Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_assoc, ← pow_succ']
    have : τ ^ (k' + 1) = |x| := by
      rw [hτ, one_div]
      exact Real.rpow_inv_natCast_pow (abs_nonneg x) (by omega)
    rw [this, hs]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  have hmean : ∀ i, Tendsto (fun n : ℕ => mean n (grid n (T i) (hT1 i))) atTop (𝓝 (T i)) :=
    fun i => grid_tendsto _ _ (hT1' i)
  have hprod : Tendsto (fun n : ℕ => ∏ i, mean n (grid n (T i) (hT1 i))) atTop (𝓝 x) := by
    rw [← hprodT]; exact tendsto_finsetProd _ (fun i _ => hmean i)
  have hev1 := hprod.eventually (hG.mem_nhds hx)
  have hJsum : Tendsto (fun n : ℕ => Real.exp (-(∑ i, J (mean n (grid n (T i) (hT1 i))))))
      atTop (𝓝 (weight k x)) := by
    have hs : Tendsto (fun n : ℕ => ∑ i, J (mean n (grid n (T i) (hT1 i)))) atTop
        (𝓝 (∑ i, J (T i))) :=
      tendsto_finsetSum _ (fun i _ => (J_cont.tendsto _).comp (hmean i))
    have e : weight k x = Real.exp (-(∑ i, J (T i))) := by
      rw [weight_eq k x hx1, ← hτ]
      simp only [hJT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1; ring
    rw [e]
    exact (Real.continuous_exp.tendsto _).comp hs.neg
  set ρ := (r + weight k x) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hev2 := hJsum.eventually (lt_mem_nhds (by rw [hρ]; linarith : ρ < weight k x))
  filter_upwards [hev1, hev2, poly_geom k r ρ hr.le (by rw [hρ]; linarith),
    eventually_ge_atTop 1] with n h1 h2 h3 hn
  have hn0 : 0 < n := by omega
  set m : Fin k → Fin (n + 1) := fun i => grid n (T i) (hT1 i) with hm
  have hterm : ∏ i, mass n (m i) ≤ prob n k G := by
    unfold prob
    have := Finset.single_le_sum (s := Finset.univ)
      (f := fun m : Fin k → Fin (n + 1) =>
        if (∏ i, mean n (m i)) ∈ G then ∏ i, mass n (m i) else 0)
      (fun m' _ => by
        split_ifs
        · exact Finset.prod_nonneg (fun i _ => mass_nonneg n (m' i))
        · exact le_refl _) (Finset.mem_univ m)
    refine le_trans (le_of_eq ?_) this
    have h1' : (∏ i, mean n (m i)) ∈ G := h1
    rw [if_pos h1']
  have hlow : ρ ^ n / ((n : ℝ) + 1) ^ k ≤ ∏ i, mass n (m i) := by
    calc ρ ^ n / ((n : ℝ) + 1) ^ k
        ≤ Real.exp (-(∑ i, J (mean n (m i)))) ^ n / ((n : ℝ) + 1) ^ k := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ hρ0.le h2.le n
      _ = ∏ i, (Real.exp (-(n : ℝ) * J (mean n (m i))) / ((n : ℝ) + 1)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.exp_sum, ← Real.exp_nat_mul]
          congr 2
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
      _ ≤ ∏ i, mass n (m i) :=
          Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => mass_lower n hn0 (m i))
  have h4 : r ^ n ≤ ρ ^ n / ((n : ℝ) + 1) ^ k := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

theorem sol : type_of% @OMA.S_mo_444765.main := by
  intro k hk
  exact ⟨fun c hc => part_a k hk c hc,
    fun G hG x hx r hr hrw => part_b k hk G hG x hx r hr hrw,
    fun F _ a b ha hab hF => part_c k hk F a b ha hab hF⟩

end OMA.P_mo_444765

theorem OMA.solution : type_of% @OMA.S_mo_444765.main := OMA.P_mo_444765.sol
