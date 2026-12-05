import OMAStatements.S_mo_61802
import Mathlib

namespace MO61802Proof

open scoped BigOperators

private def wt {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

private lemma wt_le {n : ℕ} (x : Fin n → Bool) : wt x ≤ n := by
  simpa [wt] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)

private noncomputable def Z (a : ℝ) (b : Bool) : ℝ :=
  if b then -a⁻¹ else a

private def W (a : ℝ) (b : Bool) : ℝ :=
  if b then a ^ 2 else 1

private def Wn (a : ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, W a (x i)

private noncomputable def Yn (a : ℝ) {n : ℕ} (c : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, c j * Z a (x j)

private lemma prod_vecA (a : ℝ) {n : ℕ} (x : Fin n → Bool) :
    (∏ i : Fin n, OMA.S_mo_61802.vecA a (x i)) = a ^ wt x := by
  change (∏ i ∈ (Finset.univ : Finset (Fin n)), if x i = true then a else 1) = a ^ wt x
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, wt]

private lemma Wn_eq_pow (a : ℝ) {n : ℕ} (x : Fin n → Bool) :
    Wn a x = a ^ (2 * wt x) := by
  have hW : ∀ b : Bool, W a b = (OMA.S_mo_61802.vecA a b) ^ 2 := by
    intro b; cases b <;> simp [W, OMA.S_mo_61802.vecA]
  simp_rw [Wn, hW, Finset.prod_pow, prod_vecA, ← pow_mul, mul_comm]

private lemma Wn_nonneg (a : ℝ) {n : ℕ} (x : Fin n → Bool) : 0 ≤ Wn a x := by
  rw [Wn_eq_pow, pow_mul]
  positivity

private lemma gen_eq (a : ℝ) (ha : a ≠ 0) {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    OMA.S_mo_61802.gen a n j x = a ^ wt x * Z a (x j) := by
  have hfactor : ∀ i : Fin n,
      (if i = j then OMA.S_mo_61802.vecB a (x i) else OMA.S_mo_61802.vecA a (x i)) =
        OMA.S_mo_61802.vecA a (x i) * (if i = j then Z a (x i) else 1) := by
    intro i
    by_cases hij : i = j <;> cases x i <;>
      simp [hij, OMA.S_mo_61802.vecA, OMA.S_mo_61802.vecB, Z, ha]
  unfold OMA.S_mo_61802.gen
  simp_rw [hfactor, Finset.prod_mul_distrib, prod_vecA]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [ ↓reduceIte ]
  have hrest : (∏ i ∈ Finset.univ.erase j, if i = j then Z a (x i) else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  rw [hrest, mul_one]

private lemma span_rep (a : ℝ) (ha : a ≠ 0) {n : ℕ} {l : (Fin n → Bool) → ℝ}
    (hl : l ∈ OMA.S_mo_61802.L a n) :
    ∃ c : Fin n → ℝ, ∀ x, l x = a ^ wt x * Yn a c x := by
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hl with ⟨c, rfl⟩
  refine ⟨c, fun x => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen_eq a ha, Yn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma sum_pi_succ {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    (∑ x : Fin (n + 1) → Bool, F x) =
      ∑ x' : Fin n → Bool, (F (Fin.cons true x') + F (Fin.cons false x')) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Fintype.sum_bool]
  rfl

private lemma Wn_cons (a : ℝ) {n : ℕ} (b : Bool) (x' : Fin n → Bool) :
    Wn a (Fin.cons b x') = W a b * Wn a x' := by
  simp [Wn, Fin.prod_univ_succ]

private lemma Yn_cons (a : ℝ) {n : ℕ} (c : Fin (n + 1) → ℝ) (b : Bool) (x' : Fin n → Bool) :
    Yn a c (Fin.cons b x') = c 0 * Z a b + Yn a (fun i => c i.succ) x' := by
  simp [Yn, Fin.sum_univ_succ]

private lemma W_sum (a : ℝ) : W a true + W a false = 1 + a ^ 2 := by
  simp [W]; ring

private lemma W_Z_sum (a : ℝ) (_ha : a ≠ 0) :
    W a true * Z a true + W a false * Z a false = 0 := by
  simp only [W, Z, ↓reduceIte, Bool.false_eq_true]
  field_simp [_ha]
  ring

private lemma W_Z_sq_sum (a : ℝ) (_ha : a ≠ 0) :
    W a true * (Z a true) ^ 2 + W a false * (Z a false) ^ 2 = 1 + a ^ 2 := by
  simp only [W, Z, ↓reduceIte, Bool.false_eq_true]
  field_simp [_ha]

private lemma W_Z_pow4_sum (a : ℝ) (_ha : a ≠ 0) :
    W a true * (Z a true) ^ 4 + W a false * (Z a false) ^ 4 = a ^ 4 + (a ^ 2)⁻¹ := by
  simp only [W, Z, ↓reduceIte, Bool.false_eq_true]
  field_simp [_ha]
  ring

private lemma sum_Wn (a : ℝ) (n : ℕ) :
    (∑ x : Fin n → Bool, Wn a x) = (1 + a ^ 2) ^ n := by
  induction n with
  | zero => simp [Wn]
  | succ n ih =>
    rw [sum_pi_succ]
    have hstep : ∀ x' : Fin n → Bool,
        Wn a (Fin.cons true x') + Wn a (Fin.cons false x') = (1 + a ^ 2) * Wn a x' := by
      intro x'
      rw [Wn_cons, Wn_cons, ← add_mul, W_sum]
    simp_rw [hstep, ← Finset.mul_sum, ih, pow_succ']

private lemma sum_Wn_Yn (a : ℝ) (ha : a ≠ 0) {n : ℕ} (c : Fin n → ℝ) :
    (∑ x : Fin n → Bool, Wn a x * Yn a c x) = 0 := by
  induction n with
  | zero => simp [Yn]
  | succ n ih =>
    rw [sum_pi_succ]
    let c' : Fin n → ℝ := fun i => c i.succ
    have hstep : ∀ x' : Fin n → Bool,
        Wn a (Fin.cons true x') * Yn a c (Fin.cons true x') +
          Wn a (Fin.cons false x') * Yn a c (Fin.cons false x') =
        (1 + a ^ 2) * (Wn a x' * Yn a c' x') := by
      intro x'
      rw [Wn_cons, Wn_cons, Yn_cons, Yn_cons]
      linear_combination (Wn a x' * Yn a c' x') * W_sum a + (c 0 * Wn a x') * W_Z_sum a ha
    simp_rw [hstep, ← Finset.mul_sum, ih c', mul_zero]

private lemma sum_Wn_Yn_sq (a : ℝ) (ha : a ≠ 0) {n : ℕ} (c : Fin n → ℝ) :
    (∑ x : Fin n → Bool, Wn a x * (Yn a c x) ^ 2) =
      (1 + a ^ 2) ^ n * ∑ j : Fin n, (c j) ^ 2 := by
  induction n with
  | zero => simp [Yn]
  | succ n ih =>
    rw [sum_pi_succ, Fin.sum_univ_succ]
    let c' : Fin n → ℝ := fun i => c i.succ
    have hstep : ∀ x' : Fin n → Bool,
        Wn a (Fin.cons true x') * (Yn a c (Fin.cons true x')) ^ 2 +
          Wn a (Fin.cons false x') * (Yn a c (Fin.cons false x')) ^ 2 =
        (1 + a ^ 2) * (Wn a x' * (Yn a c' x') ^ 2) +
          (1 + a ^ 2) * (c 0) ^ 2 * Wn a x' := by
      intro x'
      rw [Wn_cons, Wn_cons, Yn_cons, Yn_cons]
      linear_combination
        (Wn a x' * (Yn a c' x') ^ 2) * W_sum a +
        (2 * c 0 * Wn a x' * Yn a c' x') * W_Z_sum a ha +
        ((c 0) ^ 2 * Wn a x') * W_Z_sq_sum a ha
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ih c', sum_Wn]
    ring

private lemma sum_Wn_Yn_pow4 (a : ℝ) (ha1 : 1 < a) {n : ℕ} (c : Fin n → ℝ) :
    (∑ x : Fin n → Bool, Wn a x * (Yn a c x) ^ 4) ≤
      (a ^ 4 + 3) * (1 + a ^ 2) ^ n * (∑ j : Fin n, (c j) ^ 2) ^ 2 := by
  have ha : a ≠ 0 := by linarith
  induction n with
  | zero => simp [Yn]
  | succ n ih =>
    rw [sum_pi_succ, Fin.sum_univ_succ]
    let c' : Fin n → ℝ := fun i => c i.succ
    let m3 : ℝ := W a true * (Z a true) ^ 3 + W a false * (Z a false) ^ 3
    have hstep : ∀ x' : Fin n → Bool,
        Wn a (Fin.cons true x') * (Yn a c (Fin.cons true x')) ^ 4 +
          Wn a (Fin.cons false x') * (Yn a c (Fin.cons false x')) ^ 4 =
        (1 + a ^ 2) * (Wn a x' * (Yn a c' x') ^ 4) +
          6 * (1 + a ^ 2) * (c 0) ^ 2 * (Wn a x' * (Yn a c' x') ^ 2) +
          4 * (c 0) ^ 3 * m3 * (Wn a x' * Yn a c' x') +
          ((c 0) ^ 4 * (a ^ 4 + (a ^ 2)⁻¹)) * Wn a x' := by
      intro x'
      rw [Wn_cons, Wn_cons, Yn_cons, Yn_cons]
      linear_combination
        (Wn a x' * (Yn a c' x') ^ 4) * W_sum a +
        (4 * c 0 * Wn a x' * (Yn a c' x') ^ 3) * W_Z_sum a ha +
        (6 * (c 0) ^ 2 * Wn a x' * (Yn a c' x') ^ 2) * W_Z_sq_sum a ha +
        ((c 0) ^ 4 * Wn a x') * W_Z_pow4_sum a ha
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Wn_Yn a ha c', mul_zero, add_zero, sum_Wn_Yn_sq a ha c', sum_Wn]
    have hih := ih c'
    have hs'_nonneg : 0 ≤ ∑ i : Fin n, (c' i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have ha_inv_le : (a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hpow_nonneg : 0 ≤ (1 + a ^ 2) ^ n := by positivity
    have ha2_pos : 0 < 1 + a ^ 2 := by positivity
    calc
      (1 + a ^ 2) * (∑ x' : Fin n → Bool, Wn a x' * (Yn a c' x') ^ 4) +
          6 * (1 + a ^ 2) * (c 0) ^ 2 * ((1 + a ^ 2) ^ n * ∑ j : Fin n, (c' j) ^ 2) +
          (c 0) ^ 4 * (a ^ 4 + (a ^ 2)⁻¹) * (1 + a ^ 2) ^ n
        ≤ (1 + a ^ 2) * ((a ^ 4 + 3) * (1 + a ^ 2) ^ n * (∑ j : Fin n, (c' j) ^ 2) ^ 2) +
          6 * (1 + a ^ 2) * (c 0) ^ 2 * ((1 + a ^ 2) ^ n * ∑ j : Fin n, (c' j) ^ 2) +
          (c 0) ^ 4 * (a ^ 4 + 1) * (1 + a ^ 2) ^ n := by
            gcongr
      _ = (1 + a ^ 2) ^ n *
            ((1 + a ^ 2) * (a ^ 4 + 3) * (∑ j : Fin n, (c' j) ^ 2) ^ 2 +
              6 * (1 + a ^ 2) * (c 0) ^ 2 * (∑ j : Fin n, (c' j) ^ 2) +
              (a ^ 4 + 1) * (c 0) ^ 4) := by ring
      _ ≤ (1 + a ^ 2) ^ n *
            ((1 + a ^ 2) * (a ^ 4 + 3) * ((c 0) ^ 2 + ∑ j : Fin n, (c' j) ^ 2) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (sub_nonneg.mp ?_) hpow_nonneg
            calc
              (0 : ℝ) ≤ 2 * (1 + a ^ 2) * a ^ 4 * (c 0) ^ 2 * (∑ j : Fin n, (c' j) ^ 2) +
                  (a ^ 6 + 3 * a ^ 2 + 2) * (c 0) ^ 4 := by positivity
              _ = (1 + a ^ 2) * (a ^ 4 + 3) * ((c 0) ^ 2 + ∑ j : Fin n, (c' j) ^ 2) ^ 2 -
                    ((1 + a ^ 2) * (a ^ 4 + 3) * (∑ j : Fin n, (c' j) ^ 2) ^ 2 +
                      6 * (1 + a ^ 2) * (c 0) ^ 2 * (∑ j : Fin n, (c' j) ^ 2) +
                      (a ^ 4 + 1) * (c 0) ^ 4) := by ring
      _ = (a ^ 4 + 3) * (1 + a ^ 2) ^ (n + 1) *
            ((c 0) ^ 2 + ∑ j : Fin n, (c' j) ^ 2) ^ 2 := by
            rw [pow_succ']
            ring

/-! ### Central 6th moment of Hamming weight under `Wn` -/

private noncomputable def pOf (a : ℝ) : ℝ := a ^ 2 / (1 + a ^ 2)

private noncomputable def Xp (a : ℝ) (b : Bool) : ℝ :=
  if b then 1 - pOf a else -pOf a

private noncomputable def Sn (a : ℝ) {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, Xp a (x i)

private lemma pOf_bounds {a : ℝ} (ha1 : 1 < a) : 0 < pOf a ∧ pOf a < 1 := by
  unfold pOf
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

private lemma Sn_eq_wt_sub (a : ℝ) {n : ℕ} (x : Fin n → Bool) :
    Sn a x = (wt x : ℝ) - (n : ℝ) * pOf a := by
  have hwt : (wt x : ℝ) = ∑ i : Fin n, if x i = true then (1 : ℝ) else 0 := by
    rw [wt, Finset.card_filter]
    push_cast
    rfl
  rw [hwt, Sn]
  have hn : (n : ℝ) * pOf a = ∑ _i : Fin n, pOf a := by
    simp
  rw [hn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp [Xp]

private lemma Sn_cons (a : ℝ) {n : ℕ} (b : Bool) (x' : Fin n → Bool) :
    Sn a (Fin.cons b x') = Xp a b + Sn a x' := by
  simp [Sn, Fin.sum_univ_succ]

private lemma W_Xp_sum (a : ℝ) :
    W a true * Xp a true + W a false * Xp a false = 0 := by
  have hpos : (1 + a ^ 2) ≠ 0 := by positivity
  simp only [W, Xp, pOf, ↓reduceIte, Bool.false_eq_true]
  field_simp [hpos]
  ring

private lemma abs_Xp_le_one {a : ℝ} (ha1 : 1 < a) (b : Bool) : |Xp a b| ≤ 1 := by
  obtain ⟨hp0, hp1⟩ := pOf_bounds ha1
  cases b
  · simp only [Xp, Bool.false_eq_true, ↓reduceIte, abs_neg, abs_of_pos hp0]
    exact hp1.le
  · simp only [Xp, ↓reduceIte, abs_of_pos (sub_pos.mpr hp1)]
    linarith

private lemma abs_W_Xp_pow_le {a : ℝ} (ha1 : 1 < a) (k : ℕ) :
    |W a true * (Xp a true) ^ k + W a false * (Xp a false) ^ k| ≤ 1 + a ^ 2 := by
  have h1 : |Xp a true| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_Xp_le_one ha1 true)
  have h2 : |Xp a false| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_Xp_le_one ha1 false)
  have hW1 : 0 ≤ W a true := by simp [W]; positivity
  have hW2 : 0 ≤ W a false := by simp [W]
  calc
    |W a true * (Xp a true) ^ k + W a false * (Xp a false) ^ k|
      ≤ |W a true * (Xp a true) ^ k| + |W a false * (Xp a false) ^ k| := abs_add_le _ _
    _ = W a true * |Xp a true| ^ k + W a false * |Xp a false| ^ k := by
          rw [abs_mul, abs_mul, abs_of_nonneg hW1, abs_of_nonneg hW2, abs_pow, abs_pow]
    _ ≤ W a true * 1 + W a false * 1 := by gcongr
    _ = 1 + a ^ 2 := by simp [W]; ring

private lemma W_Xp_even_nonneg (a : ℝ) (m : ℕ) :
    0 ≤ W a true * (Xp a true) ^ (2 * m) + W a false * (Xp a false) ^ (2 * m) := by
  simp only [W, ↓reduceIte, Bool.false_eq_true, pow_mul]
  positivity

private lemma W_Xp_even_le {a : ℝ} (ha1 : 1 < a) (m : ℕ) :
    W a true * (Xp a true) ^ (2 * m) + W a false * (Xp a false) ^ (2 * m) ≤ 1 + a ^ 2 :=
  (le_abs_self _).trans (abs_W_Xp_pow_le ha1 (2 * m))

private lemma sum_Wn_Sn (a : ℝ) (n : ℕ) :
    (∑ x : Fin n → Bool, Wn a x * Sn a x) = 0 := by
  induction n with
  | zero => simp [Sn]
  | succ n ih =>
    rw [sum_pi_succ]
    have hstep : ∀ x' : Fin n → Bool,
        Wn a (Fin.cons true x') * Sn a (Fin.cons true x') +
          Wn a (Fin.cons false x') * Sn a (Fin.cons false x') =
        (1 + a ^ 2) * (Wn a x' * Sn a x') := by
      intro x'
      rw [Wn_cons, Wn_cons, Sn_cons, Sn_cons]
      linear_combination (Wn a x' * Sn a x') * W_sum a + Wn a x' * W_Xp_sum a
    simp_rw [hstep, ← Finset.mul_sum, ih, mul_zero]

private lemma sum_Wn_Sn_sq {a : ℝ} (ha1 : 1 < a) (n : ℕ) :
    (∑ x : Fin n → Bool, Wn a x * (Sn a x) ^ 2) ≤ (n : ℝ) * (1 + a ^ 2) ^ n := by
  induction n with
  | zero => simp [Sn]
  | succ n ih =>
    rw [sum_pi_succ]
    let e2 := W a true * (Xp a true) ^ 2 + W a false * (Xp a false) ^ 2
    have hstep : ∀ x' : Fin n → Bool,
        Wn a (Fin.cons true x') * (Sn a (Fin.cons true x')) ^ 2 +
          Wn a (Fin.cons false x') * (Sn a (Fin.cons false x')) ^ 2 =
        (1 + a ^ 2) * (Wn a x' * (Sn a x') ^ 2) + e2 * Wn a x' := by
      intro x'
      rw [Wn_cons, Wn_cons, Sn_cons, Sn_cons]
      linear_combination
        (Wn a x' * (Sn a x') ^ 2) * W_sum a + (2 * Wn a x' * Sn a x') * W_Xp_sum a
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, sum_Wn]
    have he2 : e2 ≤ 1 + a ^ 2 := W_Xp_even_le ha1 1
    have hpow : 0 ≤ (1 + a ^ 2) ^ n := by positivity
    calc
      (1 + a ^ 2) * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 2) + e2 * (1 + a ^ 2) ^ n
        ≤ (1 + a ^ 2) * ((n : ℝ) * (1 + a ^ 2) ^ n) + (1 + a ^ 2) * (1 + a ^ 2) ^ n := by
            gcongr
      _ = ((n + 1 : ℕ) : ℝ) * (1 + a ^ 2) ^ (n + 1) := by
            push_cast; rw [pow_succ']; ring

private lemma abs_sum_Wn_Sn_pow3 {a : ℝ} (ha1 : 1 < a) (n : ℕ) :
    |∑ x : Fin n → Bool, Wn a x * (Sn a x) ^ 3| ≤ (n : ℝ) * (1 + a ^ 2) ^ n := by
  induction n with
  | zero => simp [Sn]
  | succ n ih =>
    rw [sum_pi_succ]
    let e2 := W a true * (Xp a true) ^ 2 + W a false * (Xp a false) ^ 2
    let e3 := W a true * (Xp a true) ^ 3 + W a false * (Xp a false) ^ 3
    have hstep : ∀ x' : Fin n → Bool,
        Wn a (Fin.cons true x') * (Sn a (Fin.cons true x')) ^ 3 +
          Wn a (Fin.cons false x') * (Sn a (Fin.cons false x')) ^ 3 =
        (1 + a ^ 2) * (Wn a x' * (Sn a x') ^ 3) +
          3 * e2 * (Wn a x' * Sn a x') + e3 * Wn a x' := by
      intro x'
      rw [Wn_cons, Wn_cons, Sn_cons, Sn_cons]
      linear_combination
        (Wn a x' * (Sn a x') ^ 3) * W_sum a + (3 * Wn a x' * (Sn a x') ^ 2) * W_Xp_sum a
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, sum_Wn_Sn, mul_zero, add_zero, sum_Wn]
    have he3 : |e3| ≤ 1 + a ^ 2 := abs_W_Xp_pow_le ha1 3
    have ha2 : 0 ≤ 1 + a ^ 2 := by positivity
    have hpow : 0 ≤ (1 + a ^ 2) ^ n := by positivity
    calc
      |(1 + a ^ 2) * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 3) + e3 * (1 + a ^ 2) ^ n|
        ≤ |(1 + a ^ 2) * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 3)| +
            |e3 * (1 + a ^ 2) ^ n| := abs_add_le _ _
      _ = (1 + a ^ 2) * |∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 3| +
            |e3| * (1 + a ^ 2) ^ n := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha2, abs_of_nonneg hpow]
      _ ≤ (1 + a ^ 2) * ((n : ℝ) * (1 + a ^ 2) ^ n) + (1 + a ^ 2) * (1 + a ^ 2) ^ n := by
            gcongr
      _ = ((n + 1 : ℕ) : ℝ) * (1 + a ^ 2) ^ (n + 1) := by
            push_cast; rw [pow_succ']; ring

private lemma sum_Wn_Sn_pow4 {a : ℝ} (ha1 : 1 < a) (n : ℕ) :
    (∑ x : Fin n → Bool, Wn a x * (Sn a x) ^ 4) ≤ 3 * (n : ℝ) ^ 2 * (1 + a ^ 2) ^ n := by
  induction n with
  | zero => simp [Sn]
  | succ n ih =>
    rw [sum_pi_succ]
    let e2 := W a true * (Xp a true) ^ 2 + W a false * (Xp a false) ^ 2
    let e3 := W a true * (Xp a true) ^ 3 + W a false * (Xp a false) ^ 3
    let e4 := W a true * (Xp a true) ^ 4 + W a false * (Xp a false) ^ 4
    have hstep : ∀ x' : Fin n → Bool,
        Wn a (Fin.cons true x') * (Sn a (Fin.cons true x')) ^ 4 +
          Wn a (Fin.cons false x') * (Sn a (Fin.cons false x')) ^ 4 =
        (1 + a ^ 2) * (Wn a x' * (Sn a x') ^ 4) +
          6 * e2 * (Wn a x' * (Sn a x') ^ 2) +
          4 * e3 * (Wn a x' * Sn a x') + e4 * Wn a x' := by
      intro x'
      rw [Wn_cons, Wn_cons, Sn_cons, Sn_cons]
      linear_combination
        (Wn a x' * (Sn a x') ^ 4) * W_sum a + (4 * Wn a x' * (Sn a x') ^ 3) * W_Xp_sum a
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, sum_Wn_Sn, mul_zero, add_zero, sum_Wn]
    have he2_0 : 0 ≤ e2 := W_Xp_even_nonneg a 1
    have he2 : e2 ≤ 1 + a ^ 2 := W_Xp_even_le ha1 1
    have he4 : e4 ≤ 1 + a ^ 2 := W_Xp_even_le ha1 2
    have hsq_0 : 0 ≤ ∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 2 :=
      Finset.sum_nonneg fun x' _ => mul_nonneg (Wn_nonneg a x') (sq_nonneg _)
    have hsq := sum_Wn_Sn_sq ha1 n
    have hpow : 0 ≤ (1 + a ^ 2) ^ n := by positivity
    have hpow1 : 0 ≤ (1 + a ^ 2) ^ (n + 1) := by positivity
    calc
      (1 + a ^ 2) * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 4) +
          6 * e2 * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 2) + e4 * (1 + a ^ 2) ^ n
        ≤ (1 + a ^ 2) * (3 * (n : ℝ) ^ 2 * (1 + a ^ 2) ^ n) +
            6 * (1 + a ^ 2) * ((n : ℝ) * (1 + a ^ 2) ^ n) + (1 + a ^ 2) * (1 + a ^ 2) ^ n := by
            gcongr
      _ = (3 * (n : ℝ) ^ 2 + 6 * (n : ℝ) + 1) * (1 + a ^ 2) ^ (n + 1) := by
            rw [pow_succ']; ring
      _ ≤ 3 * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 + a ^ 2) ^ (n + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hpow1
            push_cast; linarith

private lemma sum_Wn_Sn_pow6 {a : ℝ} (ha1 : 1 < a) (n : ℕ) :
    (∑ x : Fin n → Bool, Wn a x * (Sn a x) ^ 6) ≤ 15 * (n : ℝ) ^ 3 * (1 + a ^ 2) ^ n := by
  induction n with
  | zero => simp [Sn]
  | succ n ih =>
    rw [sum_pi_succ]
    let e2 := W a true * (Xp a true) ^ 2 + W a false * (Xp a false) ^ 2
    let e3 := W a true * (Xp a true) ^ 3 + W a false * (Xp a false) ^ 3
    let e4 := W a true * (Xp a true) ^ 4 + W a false * (Xp a false) ^ 4
    let e5 := W a true * (Xp a true) ^ 5 + W a false * (Xp a false) ^ 5
    let e6 := W a true * (Xp a true) ^ 6 + W a false * (Xp a false) ^ 6
    have hstep : ∀ x' : Fin n → Bool,
        Wn a (Fin.cons true x') * (Sn a (Fin.cons true x')) ^ 6 +
          Wn a (Fin.cons false x') * (Sn a (Fin.cons false x')) ^ 6 =
        (1 + a ^ 2) * (Wn a x' * (Sn a x') ^ 6) +
          15 * e2 * (Wn a x' * (Sn a x') ^ 4) +
          20 * e3 * (Wn a x' * (Sn a x') ^ 3) +
          15 * e4 * (Wn a x' * (Sn a x') ^ 2) +
          6 * e5 * (Wn a x' * Sn a x') + e6 * Wn a x' := by
      intro x'
      rw [Wn_cons, Wn_cons, Sn_cons, Sn_cons]
      linear_combination
        (Wn a x' * (Sn a x') ^ 6) * W_sum a + (6 * Wn a x' * (Sn a x') ^ 5) * W_Xp_sum a
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, sum_Wn_Sn, mul_zero, add_zero, sum_Wn]
    have he2_0 : 0 ≤ e2 := W_Xp_even_nonneg a 1
    have he2 : e2 ≤ 1 + a ^ 2 := W_Xp_even_le ha1 1
    have he3 : |e3| ≤ 1 + a ^ 2 := abs_W_Xp_pow_le ha1 3
    have he4_0 : 0 ≤ e4 := W_Xp_even_nonneg a 2
    have he4 : e4 ≤ 1 + a ^ 2 := W_Xp_even_le ha1 2
    have he6 : e6 ≤ 1 + a ^ 2 := W_Xp_even_le ha1 3
    have hp4_0 : 0 ≤ ∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 4 :=
      Finset.sum_nonneg fun x' _ => mul_nonneg (Wn_nonneg a x') (by positivity)
    have hp2_0 : 0 ≤ ∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 2 :=
      Finset.sum_nonneg fun x' _ => mul_nonneg (Wn_nonneg a x') (sq_nonneg _)
    have hp4 := sum_Wn_Sn_pow4 ha1 n
    have hp3 := abs_sum_Wn_Sn_pow3 ha1 n
    have hp2 := sum_Wn_Sn_sq ha1 n
    have hmid : 20 * e3 * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 3) ≤
        20 * (1 + a ^ 2) * ((n : ℝ) * (1 + a ^ 2) ^ n) := by
      calc
        20 * e3 * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 3)
          ≤ |20 * e3 * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 3)| := le_abs_self _
        _ = 20 * |e3| * |∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 3| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)]
        _ ≤ 20 * (1 + a ^ 2) * ((n : ℝ) * (1 + a ^ 2) ^ n) := by gcongr
    have hpow : 0 ≤ (1 + a ^ 2) ^ n := by positivity
    have hpow1 : 0 ≤ (1 + a ^ 2) ^ (n + 1) := by positivity
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc
      (1 + a ^ 2) * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 6) +
          15 * e2 * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 4) +
          20 * e3 * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 3) +
          15 * e4 * (∑ x' : Fin n → Bool, Wn a x' * (Sn a x') ^ 2) + e6 * (1 + a ^ 2) ^ n
        ≤ (1 + a ^ 2) * (15 * (n : ℝ) ^ 3 * (1 + a ^ 2) ^ n) +
            15 * (1 + a ^ 2) * (3 * (n : ℝ) ^ 2 * (1 + a ^ 2) ^ n) +
            20 * (1 + a ^ 2) * ((n : ℝ) * (1 + a ^ 2) ^ n) +
            15 * (1 + a ^ 2) * ((n : ℝ) * (1 + a ^ 2) ^ n) +
            (1 + a ^ 2) * (1 + a ^ 2) ^ n := by
            gcongr
      _ = (15 * (n : ℝ) ^ 3 + 45 * (n : ℝ) ^ 2 + 35 * (n : ℝ) + 1) *
            (1 + a ^ 2) ^ (n + 1) := by
            rw [pow_succ']; ring
      _ ≤ 15 * ((n + 1 : ℕ) : ℝ) ^ 3 * (1 + a ^ 2) ^ (n + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hpow1
            push_cast; linarith

/-! ### Layer cardinality and binomial supremum `b(n, w) ≤ B₀ / √n` -/

private lemma card_wt_eq (n w : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool => wt x = w)).card = n.choose w := by
  have hbij : (Finset.univ.filter (fun x : Fin n → Bool => wt x = w)).card =
      (Finset.powersetCard w (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter (fun i => x i = true)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx.2⟩
    · intro x₁ _ x₂ _ hEq
      funext i
      have hiff : (i ∈ Finset.univ.filter (fun j => x₁ j = true)) ↔
          (i ∈ Finset.univ.filter (fun j => x₂ j = true)) := by rw [hEq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      exact Bool.eq_iff_iff.mpr hiff
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      refine ⟨fun i => decide (i ∈ T), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold wt
        convert hT.2 using 2
        ext i; simp
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def bProb (a : ℝ) (n w : ℕ) : ℝ :=
  (n.choose w : ℝ) * (pOf a) ^ w * (1 - pOf a) ^ (n - w)

private lemma bProb_nonneg {a : ℝ} (ha1 : 1 < a) (n w : ℕ) : 0 ≤ bProb a n w := by
  obtain ⟨hp0, hp1⟩ := pOf_bounds ha1
  have hq0 : 0 ≤ 1 - pOf a := sub_nonneg.mpr hp1.le
  unfold bProb
  positivity

private lemma choose_mul_pow_eq_bProb (a : ℝ) {n w : ℕ} (hw : w ≤ n) :
    (n.choose w : ℝ) * a ^ (2 * w) = (1 + a ^ 2) ^ n * bProb a n w := by
  have hpos : (1 + a ^ 2) ≠ 0 := by positivity
  have hsplit : (1 + a ^ 2) ^ n = (1 + a ^ 2) ^ w * (1 + a ^ 2) ^ (n - w) := by
    rw [← pow_add, Nat.add_sub_cancel' hw]
  have hp : (1 + a ^ 2) ^ w * (pOf a) ^ w = a ^ (2 * w) := by
    rw [← mul_pow, pOf, mul_div_cancel₀ _ hpos, ← pow_mul]
  have hq : (1 + a ^ 2) ^ (n - w) * (1 - pOf a) ^ (n - w) = 1 := by
    have h1 : (1 + a ^ 2) * (1 - pOf a) = 1 := by
      unfold pOf; field_simp [hpos]; ring
    rw [← mul_pow, h1, one_pow]
  unfold bProb
  rw [hsplit]
  calc
    (n.choose w : ℝ) * a ^ (2 * w)
      = (n.choose w : ℝ) * ((1 + a ^ 2) ^ w * (pOf a) ^ w) *
          ((1 + a ^ 2) ^ (n - w) * (1 - pOf a) ^ (n - w)) := by rw [hp, hq, mul_one]
    _ = (1 + a ^ 2) ^ w * (1 + a ^ 2) ^ (n - w) *
          ((n.choose w : ℝ) * (pOf a) ^ w * (1 - pOf a) ^ (n - w)) := by ring

private lemma sum_bProb (a : ℝ) (n : ℕ) :
    (∑ w ∈ Finset.range (n + 1), bProb a n w) = 1 := by
  have h1 : (pOf a + (1 - pOf a)) ^ n = 1 := by ring_nf
  rw [add_pow] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold bProb
  ring

private lemma bProb_rec (a : ℝ) {n w : ℕ} (hw : w < n) :
    bProb a n w * (((n - w : ℕ) : ℝ) * pOf a) =
      bProb a n (w + 1) * (((w + 1 : ℕ) : ℝ) * (1 - pOf a)) := by
  have hch : (n.choose (w + 1) : ℝ) * ((w + 1 : ℕ) : ℝ) =
      (n.choose w : ℝ) * ((n - w : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n w
  have hsub : n - w = (n - (w + 1)) + 1 := by omega
  have hpow_q : (1 - pOf a) ^ (n - w) = (1 - pOf a) ^ (n - (w + 1)) * (1 - pOf a) := by
    rw [hsub, pow_succ]
  unfold bProb
  calc
    (n.choose w : ℝ) * (pOf a) ^ w * (1 - pOf a) ^ (n - w) * (((n - w : ℕ) : ℝ) * pOf a)
      = ((n.choose w : ℝ) * ((n - w : ℕ) : ℝ)) * ((pOf a) ^ w * pOf a) *
          ((1 - pOf a) ^ (n - (w + 1)) * (1 - pOf a)) := by
            rw [hpow_q]; ring
    _ = ((n.choose (w + 1) : ℝ) * ((w + 1 : ℕ) : ℝ)) * (pOf a) ^ (w + 1) *
          ((1 - pOf a) ^ (n - (w + 1)) * (1 - pOf a)) := by
            rw [← hch, ← pow_succ]
    _ = (n.choose (w + 1) : ℝ) * (pOf a) ^ (w + 1) * (1 - pOf a) ^ (n - (w + 1)) *
          (((w + 1 : ℕ) : ℝ) * (1 - pOf a)) := by ring

private lemma exists_bProb_bound {a : ℝ} (ha1 : 1 < a) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ w : ℕ, w ≤ n →
      bProb a n w ≤ B0 / Real.sqrt n := by
  obtain ⟨hp0, hp1⟩ := pOf_bounds ha1
  set pa := pOf a
  set qa := 1 - pa
  have hq0 : 0 < qa := sub_pos.mpr hp1
  have hpq : pa + qa = 1 := add_sub_cancel pa 1
  set c : ℝ := pa * qa / 4
  have hc0 : 0 < c := by positivity
  set N0 : ℕ := max ⌈2 / qa⌉₊ ⌈1 / c⌉₊ + 1
  have hN0_pos : 0 < (N0 : ℝ) := by positivity
  refine ⟨max (2 / Real.sqrt c) (Real.sqrt N0), by positivity, ?_⟩
  intro n hn1 w hw
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  by_cases hnN : n < N0
  · have hbw_le_one : bProb a n w ≤ 1 := by
      have hmem : w ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      calc
        bProb a n w ≤ ∑ j ∈ Finset.range (n + 1), bProb a n j :=
          Finset.single_le_sum (fun j _ => bProb_nonneg ha1 n j) hmem
        _ = 1 := sum_bProb a n
    have hsqrt_le : Real.sqrt n ≤ Real.sqrt N0 :=
      Real.sqrt_le_sqrt (by exact_mod_cast hnN.le)
    calc
      bProb a n w ≤ 1 := hbw_le_one
      _ = Real.sqrt n / Real.sqrt n := (div_self hsqrt_pos.ne').symm
      _ ≤ Real.sqrt N0 / Real.sqrt n := by gcongr
      _ ≤ max (2 / Real.sqrt c) (Real.sqrt N0) / Real.sqrt n := by
            gcongr; exact le_max_right _ _
  · have hnN' : N0 ≤ n := not_lt.mp hnN
    set w0 : ℕ := ⌊((n + 1 : ℕ) : ℝ) * pa⌋₊
    have hw0_lt : w0 < n + 1 := by
      rw [Nat.floor_lt (by positivity)]
      have : ((n + 1 : ℕ) : ℝ) * pa < ((n + 1 : ℕ) : ℝ) * 1 := by gcongr
      simpa using this
    have hw0_le_n : w0 ≤ n := Nat.lt_succ_iff.mp hw0_lt
    have hw0_le_real : (w0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * pa :=
      Nat.floor_le (by positivity)
    have hreal_lt_w0 : ((n + 1 : ℕ) : ℝ) * pa < (w0 : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb_up : ∀ j : ℕ, j < w0 → bProb a n j ≤ bProb a n (j + 1) := by
      intro j hj
      have hjn : j < n := lt_of_lt_of_le hj hw0_le_n
      have hrec := bProb_rec a hjn
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (w0 : ℝ) := by exact_mod_cast hj
      have hsub_cast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn.le
      have hineq : ((j + 1 : ℕ) : ℝ) * qa ≤ ((n - j : ℕ) : ℝ) * pa := by
        rw [hsub_cast]
        push_cast at hj1 hw0_le_real ⊢
        nlinarith [hpq]
      have hpos_rhs : 0 < ((j + 1 : ℕ) : ℝ) * qa := by positivity
      have hb_nn : 0 ≤ bProb a n j := bProb_nonneg ha1 n j
      nlinarith
    have hb_down : ∀ j : ℕ, w0 ≤ j → j < n → bProb a n (j + 1) ≤ bProb a n j := by
      intro j hj hjn
      have hrec := bProb_rec a hjn
      have hj1 : (w0 : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by
        push_cast; gcongr
      have hsub_cast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn.le
      have hineq : ((n - j : ℕ) : ℝ) * pa ≤ ((j + 1 : ℕ) : ℝ) * qa := by
        rw [hsub_cast]
        push_cast at hj1 hreal_lt_w0 ⊢
        nlinarith [hpq]
      have hpos_lhs : 0 < ((n - j : ℕ) : ℝ) * pa := by
        have : 0 < n - j := by omega
        positivity
      have hb_nn : 0 ≤ bProb a n (j + 1) := bProb_nonneg ha1 n (j + 1)
      nlinarith
    have hb_up_sub : ∀ d : ℕ, bProb a n (w0 - d) ≤ bProb a n w0 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        by_cases hd : w0 ≤ d
        · have h1 : w0 - (d + 1) = 0 := by omega
          have h2 : w0 - d = 0 := by omega
          rw [h1, ← h2]
          exact ih
        · have hlt : w0 - (d + 1) < w0 := by omega
          have hsucc : w0 - (d + 1) + 1 = w0 - d := by omega
          exact (hb_up (w0 - (d + 1)) hlt).trans (by rw [hsucc]; exact ih)
    have hb_up_chain : ∀ k : ℕ, k ≤ w0 → bProb a n k ≤ bProb a n w0 := by
      intro k hk
      have hsub_id : w0 - (w0 - k) = k := by omega
      rw [← hsub_id]
      exact hb_up_sub (w0 - k)
    have hb_le_mode : bProb a n w ≤ bProb a n w0 := by
      rcases le_total w w0 with hle | hge
      · exact hb_up_chain w hle
      · have hdown_chain : ∀ k : ℕ, w0 ≤ k → k ≤ n → bProb a n k ≤ bProb a n w0 := by
          intro k hk hkn
          induction k, hk using Nat.le_induction with
          | base => exact le_refl _
          | succ k hk ih =>
            exact (hb_down k hk (Nat.lt_of_succ_le hkn)).trans (ih (Nat.le_of_succ_le hkn))
        exact hdown_chain w hge hw
    have hn_qa : 2 ≤ (n : ℝ) * qa := by
      have h1 : ⌈2 / qa⌉₊ ≤ n := le_trans (le_max_left _ _) (Nat.le_of_succ_le hnN')
      have h2 : 2 / qa ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
      rwa [div_le_iff₀ hq0] at h2
    have hn_c : 1 ≤ c * (n : ℝ) := by
      have h1 : ⌈1 / c⌉₊ ≤ n := le_trans (le_max_right _ _) (Nat.le_of_succ_le hnN')
      have h2 : 1 / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
      rw [div_le_iff₀ hc0] at h2
      linarith
    set m : ℕ := ⌊Real.sqrt (c * n)⌋₊
    have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (c * n) := Nat.floor_le (by positivity)
    have hsqrt_lt_m1 : Real.sqrt (c * n) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_le_w0 : m ≤ w0 := by
      refine Nat.floor_mono ?_
      have hsqrt_le_cn : Real.sqrt (c * n) ≤ c * n := by
        have hsq : (Real.sqrt (c * n)) ^ 2 = c * n := Real.sq_sqrt (by positivity)
        have hge1 : 1 ≤ Real.sqrt (c * n) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn_c
        nlinarith
      have hcn_le : c * (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * pa := by
        dsimp only [c, qa]
        push_cast
        nlinarith [mul_pos hp0 hn_pos, mul_pos (mul_pos hp0 hp0) hn_pos, hp0]
      exact hsqrt_le_cn.trans hcn_le
    set denom : ℝ := (pa * qa / 2) * (n : ℝ)
    have hdenom_pos : 0 < denom := by positivity
    have htelescope : ∀ r : ℕ, r ≤ m →
        bProb a n w0 - bProb a n (w0 - r) ≤ (r : ℝ) * (m : ℝ) * bProb a n w0 / denom := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hr_lt : r < m := Nat.lt_of_succ_le hr
        have ih' := ih hr_lt.le
        set j : ℕ := w0 - (r + 1)
        have hj_succ : j + 1 = w0 - r := by omega
        have hj_lt_w0 : j < w0 := by omega
        have hjn : j < n := lt_of_lt_of_le hj_lt_w0 hw0_le_n
        have hrec := bProb_rec a hjn
        have hsub_cast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn.le
        have hdiff_id : (bProb a n (j + 1) - bProb a n j) * (((n - j : ℕ) : ℝ) * pa) =
            bProb a n (j + 1) * (((n + 1 : ℕ) : ℝ) * pa - ((j + 1 : ℕ) : ℝ)) := by
          rw [hsub_cast]
          push_cast at hrec ⊢
          rw [hsub_cast] at hrec
          linear_combination -hrec + bProb a n (j + 1) * ((j : ℝ) + 1) * hpq
        have hnj_ge : denom ≤ ((n - j : ℕ) : ℝ) * pa := by
          rw [hsub_cast]
          have hj_le : (j : ℝ) ≤ (w0 : ℝ) := by exact_mod_cast hj_lt_w0.le
          unfold denom
          push_cast at hw0_le_real ⊢
          nlinarith [hpq, hn_qa, hp0, hp1]
        have hgap_le : ((n + 1 : ℕ) : ℝ) * pa - ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          have hj1_eq : ((j + 1 : ℕ) : ℝ) = (w0 : ℝ) - (r : ℝ) := by
            have : j + 1 + r = w0 := by omega
            have hcast : ((j + 1 : ℕ) : ℝ) + (r : ℝ) = (w0 : ℝ) := by exact_mod_cast this
            linarith
          have hr1_le : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr
          linarith [hreal_lt_w0]
        have hstep_nn : 0 ≤ bProb a n (j + 1) - bProb a n j :=
          sub_nonneg.mpr (hb_up j hj_lt_w0)
        have hb_j1_le : bProb a n (j + 1) ≤ bProb a n w0 := by
          rw [hj_succ]
          exact hb_up_chain (w0 - r) (Nat.sub_le _ _)
        have hstep_prod : (bProb a n (j + 1) - bProb a n j) * denom ≤
            bProb a n w0 * (m : ℝ) := by
          calc
            (bProb a n (j + 1) - bProb a n j) * denom
              ≤ (bProb a n (j + 1) - bProb a n j) * (((n - j : ℕ) : ℝ) * pa) :=
                  mul_le_mul_of_nonneg_left hnj_ge hstep_nn
            _ = bProb a n (j + 1) * (((n + 1 : ℕ) : ℝ) * pa - ((j + 1 : ℕ) : ℝ)) := hdiff_id
            _ ≤ bProb a n w0 * (m : ℝ) := by
                  have hb_j1_nn : 0 ≤ bProb a n (j + 1) := bProb_nonneg ha1 n (j + 1)
                  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
                  rcases le_or_gt 0 (((n + 1 : ℕ) : ℝ) * pa - ((j + 1 : ℕ) : ℝ)) with hgap0 | hgap_neg
                  · exact mul_le_mul hb_j1_le hgap_le hgap0 (bProb_nonneg ha1 n w0)
                  · have hneg : bProb a n (j + 1) * (((n + 1 : ℕ) : ℝ) * pa - ((j + 1 : ℕ) : ℝ)) ≤ 0 :=
                      mul_nonpos_of_nonneg_of_nonpos hb_j1_nn hgap_neg.le
                    exact hneg.trans (mul_nonneg (bProb_nonneg ha1 n w0) hm_nn)
        have hstep_div : bProb a n (w0 - r) - bProb a n j ≤ bProb a n w0 * (m : ℝ) / denom := by
          rw [← hj_succ, le_div_iff₀ hdenom_pos]
          exact hstep_prod
        calc
          bProb a n w0 - bProb a n j
            = (bProb a n w0 - bProb a n (w0 - r)) + (bProb a n (w0 - r) - bProb a n j) := by ring
          _ ≤ (r : ℝ) * (m : ℝ) * bProb a n w0 / denom + bProb a n w0 * (m : ℝ) / denom :=
                add_le_add ih' hstep_div
          _ = ((r + 1 : ℕ) : ℝ) * (m : ℝ) * bProb a n w0 / denom := by push_cast; ring
    have hhalf : ∀ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) * bProb a n w0 ≤ bProb a n (w0 - r) := by
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have htel := htelescope r hrm
      have hm_sq : (m : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * denom := by
        have h1 : (m : ℝ) ^ 2 ≤ (Real.sqrt (c * n)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_sqrt 2
        rw [Real.sq_sqrt (by positivity)] at h1
        have h2 : c * (n : ℝ) = (1 / 2 : ℝ) * denom := by unfold c denom; ring
        linarith
      have hrm_sq : (r : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hrm_cast : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      have hbound : (r : ℝ) * (m : ℝ) * bProb a n w0 / denom ≤ (1 / 2 : ℝ) * bProb a n w0 := by
        rw [div_le_iff₀ hdenom_pos]
        have hb0_nn : 0 ≤ bProb a n w0 := bProb_nonneg ha1 n w0
        nlinarith
      linarith
    have hsum_lower : ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * bProb a n w0) ≤ 1 := by
      calc
        ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * bProb a n w0)
          = ∑ _r ∈ Finset.range (m + 1), (1 / 2 : ℝ) * bProb a n w0 := by simp
        _ ≤ ∑ r ∈ Finset.range (m + 1), bProb a n (w0 - r) := Finset.sum_le_sum hhalf
        _ = ∑ j ∈ (Finset.range (m + 1)).image (fun r => w0 - r), bProb a n j := by
              rw [Finset.sum_image]
              intro r₁ hr₁ r₂ hr₂ heq
              dsimp only at heq
              have h1 : r₁ ≤ w0 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)).trans hm_le_w0
              have h2 : r₂ ≤ w0 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)).trans hm_le_w0
              omega
        _ ≤ ∑ j ∈ Finset.range (n + 1), bProb a n j := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => bProb_nonneg ha1 n j)
              intro j hj
              rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
              exact Finset.mem_range.mpr (by omega)
        _ = 1 := sum_bProb a n
    have hsqrt_prod : Real.sqrt c * Real.sqrt n * ((1 / 2 : ℝ) * bProb a n w0) ≤ 1 := by
      have h1 : Real.sqrt c * Real.sqrt n ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_mul hc0.le]
        push_cast
        exact hsqrt_lt_m1.le
      exact (mul_le_mul_of_nonneg_right h1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (bProb_nonneg ha1 n w0))).trans hsum_lower
    have hmode_bound : bProb a n w0 ≤ (2 / Real.sqrt c) / Real.sqrt n := by
      have hc_sqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
      rw [le_div_iff₀ hsqrt_pos, le_div_iff₀ hc_sqrt_pos]
      linarith
    exact hb_le_mode.trans (hmode_bound.trans (by gcongr; exact le_max_left _ _))

/-! ### Cube root `β`, geometric layer threshold `θ`, and Hölder assembly -/

private noncomputable def betaOf (a : ℝ) : ℝ := (a ^ 2) ^ ((1 : ℝ) / 3)

private noncomputable def thetaOf (a : ℝ) : ℝ :=
  (betaOf a) ^ 2 / (1 + (betaOf a) ^ 2)

private lemma one_lt_betaOf {a : ℝ} (ha1 : 1 < a) : 1 < betaOf a := by
  exact Real.one_lt_rpow (by nlinarith) (by norm_num)

private lemma betaOf_pow_three (a : ℝ) : (betaOf a) ^ 3 = a ^ 2 := by
  have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
  rw [betaOf, ← Real.rpow_natCast, ← Real.rpow_mul ha2_nn]
  norm_num

private lemma betaOf_pow_mul_three (a : ℝ) (w : ℕ) :
    (betaOf a ^ w) ^ 3 = a ^ (2 * w) := by
  rw [← pow_mul, mul_comm w 3, pow_mul, betaOf_pow_three a, ← pow_mul]

private lemma thetaOf_lt_pOf {a : ℝ} (ha1 : 1 < a) : thetaOf a < pOf a := by
  have hβ : 1 < betaOf a := one_lt_betaOf ha1
  have hβ3 : (betaOf a) ^ 3 = a ^ 2 := betaOf_pow_three a
  unfold thetaOf pOf
  rw [← hβ3, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hβ2_pos : 0 < (betaOf a) ^ 2 := by positivity
  nlinarith

private lemma choose_beta_step {a : ℝ} (ha1 : 1 < a) {n w : ℕ}
    (hw : thetaOf a * (n : ℝ) ≤ (w : ℝ)) :
    (n.choose (w + 1) : ℝ) * (betaOf a) ^ (w + 1) ≤
      ((n.choose w : ℝ) * (betaOf a) ^ w) * (betaOf a)⁻¹ := by
  set β := betaOf a
  have hβ1 : 1 < β := one_lt_betaOf ha1
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  by_cases hwn : n ≤ w
  · have hzero : n.choose (w + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, zero_mul]
    positivity
  · have hwn' : w < n := not_le.mp hwn
    have hθ : β ^ 2 * (n : ℝ) ≤ (w : ℝ) * (1 + β ^ 2) := by
      have hpos : 0 < 1 + β ^ 2 := by positivity
      have hw' : β ^ 2 / (1 + β ^ 2) * (n : ℝ) ≤ (w : ℝ) := hw
      rwa [div_mul_eq_mul_div, div_le_iff₀ hpos] at hw'
    have hnw : ((n - w : ℕ) : ℝ) * β ^ 2 ≤ ((w + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hwn'.le]
      push_cast
      linarith
    have hch : (n.choose (w + 1) : ℝ) * ((w + 1 : ℕ) : ℝ) =
        (n.choose w : ℝ) * ((n - w : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n w
    have hw1_pos : 0 < ((w + 1 : ℕ) : ℝ) * β := by positivity
    refine le_of_mul_le_mul_right ?_ hw1_pos
    calc
      (n.choose (w + 1) : ℝ) * β ^ (w + 1) * (((w + 1 : ℕ) : ℝ) * β)
        = (n.choose (w + 1) : ℝ) * ((w + 1 : ℕ) : ℝ) * (β ^ 2 * β ^ w) := by
            rw [pow_succ]; ring
      _ = (n.choose w : ℝ) * (((n - w : ℕ) : ℝ) * β ^ 2) * β ^ w := by
            rw [hch]; ring
      _ ≤ (n.choose w : ℝ) * ((w + 1 : ℕ) : ℝ) * β ^ w := by
            have h1 : 0 ≤ (n.choose w : ℝ) := Nat.cast_nonneg _
            have h2 : 0 ≤ β ^ w := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnw h1) h2
      _ = (n.choose w : ℝ) * β ^ w * β⁻¹ * (((w + 1 : ℕ) : ℝ) * β) := by
            field_simp [hβ_pos.ne']

private lemma choose_beta_decay {a : ℝ} (ha1 : 1 < a) {n w2 : ℕ}
    (hw2 : thetaOf a * (n : ℝ) ≤ (w2 : ℝ)) (d : ℕ) :
    (n.choose (w2 + d) : ℝ) * (betaOf a) ^ (w2 + d) ≤
      ((n.choose w2 : ℝ) * (betaOf a) ^ w2) * ((betaOf a)⁻¹) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hwd : thetaOf a * (n : ℝ) ≤ ((w2 + d : ℕ) : ℝ) :=
      hw2.trans (by exact_mod_cast Nat.le_add_right w2 d)
    have hstep := choose_beta_step ha1 hwd
    have hinv_nn : 0 ≤ (betaOf a)⁻¹ := by
      have := zero_lt_one.trans (one_lt_betaOf ha1); positivity
    calc
      (n.choose (w2 + (d + 1)) : ℝ) * (betaOf a) ^ (w2 + (d + 1))
        = (n.choose (w2 + d + 1) : ℝ) * (betaOf a) ^ (w2 + d + 1) := by ring_nf
      _ ≤ ((n.choose (w2 + d) : ℝ) * (betaOf a) ^ (w2 + d)) * (betaOf a)⁻¹ := hstep
      _ ≤ (((n.choose w2 : ℝ) * (betaOf a) ^ w2) * ((betaOf a)⁻¹) ^ d) * (betaOf a)⁻¹ :=
            mul_le_mul_of_nonneg_right ih hinv_nn
      _ = ((n.choose w2 : ℝ) * (betaOf a) ^ w2) * ((betaOf a)⁻¹) ^ (d + 1) := by
            rw [pow_succ, mul_assoc]

private lemma sum_geom_up {β : ℝ} (hβ : 1 < β) (m : ℕ) :
    (∑ w ∈ Finset.range (m + 1), β ^ w) ≤ (β / (β - 1)) * β ^ m := by
  have hsub : 0 < β - 1 := sub_pos.mpr hβ
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    rw [le_div_iff₀ hsub]
    linarith
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc
      (∑ w ∈ Finset.range (m + 1), β ^ w) + β ^ (m + 1)
        ≤ (β / (β - 1)) * β ^ m + β ^ (m + 1) := by linarith
      _ = (β / (β - 1)) * β ^ (m + 1) := by
            rw [pow_succ]; field_simp [hsub.ne']; ring

private lemma sum_geom_inv {β : ℝ} (hβ : 1 < β) (M : ℕ) :
    (∑ d ∈ Finset.range M, (β⁻¹) ^ d) ≤ β / (β - 1) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsub : 0 < β - 1 := sub_pos.mpr hβ
  have htel : (1 - β⁻¹) * (∑ d ∈ Finset.range M, (β⁻¹) ^ d) = 1 - (β⁻¹) ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hle1 : (1 - β⁻¹) * (∑ d ∈ Finset.range M, (β⁻¹) ^ d) ≤ 1 := by
    rw [htel]
    have : 0 ≤ (β⁻¹) ^ M := by positivity
    linarith
  have h1m : 1 - β⁻¹ = (β - 1) / β := by field_simp [hβ0.ne']
  rw [h1m, div_mul_eq_mul_div, div_le_iff₀ hβ0, one_mul] at hle1
  rw [le_div_iff₀ hsub, mul_comm]
  exact hle1

private lemma sum_cube_le_card_sq_mul {ι : Type*} (I : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ I, 0 ≤ g i) :
    (∑ i ∈ I, g i) ^ 3 ≤ (I.card : ℝ) ^ 2 * ∑ i ∈ I, (g i) ^ 3 := by
  by_cases hS : ∑ i ∈ I, g i ≤ 0
  · have hS0 : ∑ i ∈ I, g i = 0 :=
      le_antisymm hS (Finset.sum_nonneg hg)
    rw [hS0]
    have h3 : 0 ≤ ∑ i ∈ I, (g i) ^ 3 :=
      Finset.sum_nonneg fun i hi => pow_nonneg (hg i hi) 3
    nlinarith [sq_nonneg (I.card : ℝ)]
  · have hS' : 0 < ∑ i ∈ I, g i := not_le.mp hS
    have hcs1 : (∑ i ∈ I, g i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (g i) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) g
    have hcs2 : (∑ i ∈ I, (g i) ^ 2) ^ 2 ≤
        (∑ i ∈ I, g i) * ∑ i ∈ I, (g i) ^ 3 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq I
        (fun i => Real.sqrt (g i)) (fun i => g i * Real.sqrt (g i))
      have hlhs : (∑ i ∈ I, Real.sqrt (g i) * (g i * Real.sqrt (g i))) =
          ∑ i ∈ I, (g i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hsq : Real.sqrt (g i) * Real.sqrt (g i) = g i := Real.mul_self_sqrt (hg i hi)
        calc
          Real.sqrt (g i) * (g i * Real.sqrt (g i)) = g i * (Real.sqrt (g i) * Real.sqrt (g i)) := by ring
          _ = (g i) ^ 2 := by rw [hsq]; ring
      have hrhs1 : (∑ i ∈ I, (Real.sqrt (g i)) ^ 2) = ∑ i ∈ I, g i :=
        Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi)
      have hrhs2 : (∑ i ∈ I, (g i * Real.sqrt (g i)) ^ 2) = ∑ i ∈ I, (g i) ^ 3 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [mul_pow, Real.sq_sqrt (hg i hi)]
        ring
      rwa [hlhs, hrhs1, hrhs2] at h
    have hpow4 : (∑ i ∈ I, g i) ^ 4 ≤
        (I.card : ℝ) ^ 2 * ((∑ i ∈ I, g i) * ∑ i ∈ I, (g i) ^ 3) := by
      calc
        (∑ i ∈ I, g i) ^ 4 = ((∑ i ∈ I, g i) ^ 2) ^ 2 := by ring
        _ ≤ ((I.card : ℝ) * ∑ i ∈ I, (g i) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (I.card : ℝ) ^ 2 * (∑ i ∈ I, (g i) ^ 2) ^ 2 := by ring
        _ ≤ (I.card : ℝ) ^ 2 * ((∑ i ∈ I, g i) * ∑ i ∈ I, (g i) ^ 3) :=
              mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    refine le_of_mul_le_mul_left ?_ hS'
    calc
      (∑ i ∈ I, g i) * (∑ i ∈ I, g i) ^ 3 = (∑ i ∈ I, g i) ^ 4 := by ring
      _ ≤ (I.card : ℝ) ^ 2 * ((∑ i ∈ I, g i) * ∑ i ∈ I, (g i) ^ 3) := hpow4
      _ = (∑ i ∈ I, g i) * ((I.card : ℝ) ^ 2 * ∑ i ∈ I, (g i) ^ 3) := by ring

private lemma exists_layer_sum_cube_bound {a : ℝ} (ha1 : 1 < a) :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ → ℝ,
      (∀ w, 0 ≤ k w) → (∀ w, k w ≤ (n.choose w : ℝ)) →
      1 ≤ (∑ w ∈ Finset.range (n + 1), k w) →
      (∑ w ∈ Finset.range (n + 1), k w * (betaOf a) ^ w) ^ 3 ≤
        C2 * (∑ w ∈ Finset.range (n + 1), k w) ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n := by
  obtain ⟨B0, hB0_pos, hB0⟩ := exists_bProb_bound ha1
  set β := betaOf a
  set θ := thetaOf a
  have hβ1 : 1 < β := one_lt_betaOf ha1
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hsub : 0 < β - 1 := sub_pos.mpr hβ1
  have hgap : 0 < pOf a - θ := sub_pos.mpr (thetaOf_lt_pOf ha1)
  set C_L : ℝ := 60 / (pOf a - θ) ^ 6
  set C_U : ℝ := (β / (β - 1)) ^ 3 * B0
  refine ⟨9 * (C_L + C_U + C_U), by positivity, ?_⟩
  intro n hn1 k hk_nn hk_ch hK1
  set K : ℝ := ∑ w ∈ Finset.range (n + 1), k w
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set f : ℕ → ℝ := fun w => k w * β ^ w
  have hf_nn : ∀ w, 0 ≤ f w := fun w => mul_nonneg (hk_nn w) (by positivity)
  set L := (Finset.range (n + 1)).filter (fun w : ℕ => (w : ℝ) < θ * (n : ℝ))
  set U := (Finset.range (n + 1)).filter (fun w : ℕ => ¬ (w : ℝ) < θ * (n : ℝ))
  set U1 := U.filter (fun w : ℕ => K ≤ (n.choose w : ℝ))
  set U2 := U.filter (fun w : ℕ => ¬ K ≤ (n.choose w : ℝ))
  have hpart1 : ∑ w ∈ Finset.range (n + 1), f w = ∑ w ∈ L, f w + ∑ w ∈ U, f w :=
    (Finset.sum_filter_add_sum_filter_not _ _ f).symm
  have hpart2 : ∑ w ∈ U, f w = ∑ w ∈ U1, f w + ∑ w ∈ U2, f w :=
    (Finset.sum_filter_add_sum_filter_not _ _ f).symm
  have hkw_le_K : ∀ w ∈ Finset.range (n + 1), k w ≤ K :=
    fun w hw => Finset.single_le_sum (fun j _ => hk_nn j) hw
  -- Piece 1: L (w < θ * n)
  have hL_bound : (∑ w ∈ L, f w) ^ 3 ≤ C_L * K ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n := by
    have hcardL : (L.card : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : L.card ≤ n + 1 :=
        (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (L.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h1
      have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hcubeL : (∑ w ∈ L, f w) ^ 3 ≤ 4 * (n : ℝ) ^ 2 * ∑ w ∈ L, (f w) ^ 3 := by
      calc
        (∑ w ∈ L, f w) ^ 3 ≤ (L.card : ℝ) ^ 2 * ∑ w ∈ L, (f w) ^ 3 :=
          sum_cube_le_card_sq_mul L f (fun w _ => hf_nn w)
        _ ≤ (2 * (n : ℝ)) ^ 2 * ∑ w ∈ L, (f w) ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun w _ => pow_nonneg (hf_nn w) 3)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcardL 2
        _ = 4 * (n : ℝ) ^ 2 * ∑ w ∈ L, (f w) ^ 3 := by ring
    have htermL : ∀ w ∈ L, (f w) ^ 3 ≤ K ^ 2 * ((n.choose w : ℝ) * a ^ (2 * w)) := by
      intro w hw
      have hwr : w ∈ Finset.range (n + 1) := (Finset.mem_filter.mp hw).1
      have hkK : k w ≤ K := hkw_le_K w hwr
      have hkC : k w ≤ (n.choose w : ℝ) := hk_ch w
      have hk0 : 0 ≤ k w := hk_nn w
      have hk3 : (k w) ^ 3 ≤ K ^ 2 * (n.choose w : ℝ) := by
        have hsq : (k w) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hk0 hkK 2
        calc
          (k w) ^ 3 = (k w) ^ 2 * k w := by ring
          _ ≤ K ^ 2 * (n.choose w : ℝ) := mul_le_mul hsq hkC hk0 (sq_nonneg K)
      calc
        (f w) ^ 3 = (k w) ^ 3 * (β ^ w) ^ 3 := by unfold f; ring
        _ = (k w) ^ 3 * a ^ (2 * w) := by rw [betaOf_pow_mul_three a]
        _ ≤ (K ^ 2 * (n.choose w : ℝ)) * a ^ (2 * w) :=
              mul_le_mul_of_nonneg_right hk3 (by rw [pow_mul]; positivity)
        _ = K ^ 2 * ((n.choose w : ℝ) * a ^ (2 * w)) := by ring
    have htail_Wn : ∑ w ∈ L, (n.choose w : ℝ) * a ^ (2 * w) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (wt x : ℝ) < θ * (n : ℝ)), Wn a x := by
      have hfiber : Finset.univ.filter (fun x : Fin n → Bool => (wt x : ℝ) < θ * (n : ℝ)) =
          L.biUnion (fun w => Finset.univ.filter (fun x : Fin n → Bool => wt x = w)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, L,
          Finset.mem_range]
        constructor
        · intro hx
          exact ⟨wt x, ⟨Nat.lt_succ_of_le (wt_le x), hx⟩, rfl⟩
        · rintro ⟨w, ⟨_, hw⟩, rfl⟩
          exact hw
      rw [hfiber, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun w _ => ?_
        have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => wt x = w),
            Wn a x = a ^ (2 * w) := by
          intro x hx
          rw [Wn_eq_pow, (Finset.mem_filter.mp hx).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_wt_eq]
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
          hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    have hmarkov : ((pOf a - θ) * (n : ℝ)) ^ 6 *
        (∑ w ∈ L, (n.choose w : ℝ) * a ^ (2 * w)) ≤ 15 * (n : ℝ) ^ 3 * (1 + a ^ 2) ^ n := by
      rw [htail_Wn, Finset.mul_sum]
      calc
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (wt x : ℝ) < θ * (n : ℝ)),
            ((pOf a - θ) * (n : ℝ)) ^ 6 * Wn a x
          ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (wt x : ℝ) < θ * (n : ℝ)),
              Wn a x * (Sn a x) ^ 6 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hlt : (wt x : ℝ) < θ * (n : ℝ) := (Finset.mem_filter.mp hx).2
            have hdiff : (pOf a - θ) * (n : ℝ) ≤ -Sn a x := by
              rw [Sn_eq_wt_sub]; linarith
            have habs : (pOf a - θ) * (n : ℝ) ≤ |Sn a x| :=
              hdiff.trans (neg_le_abs _)
            have hp6 : ((pOf a - θ) * (n : ℝ)) ^ 6 ≤ (Sn a x) ^ 6 := by
              have h6 : |Sn a x| ^ 6 = (Sn a x) ^ 6 := by
                have h2 : |Sn a x| ^ 2 = (Sn a x) ^ 2 := sq_abs _
                calc
                  |Sn a x| ^ 6 = (|Sn a x| ^ 2) ^ 3 := by ring
                  _ = ((Sn a x) ^ 2) ^ 3 := by rw [h2]
                  _ = (Sn a x) ^ 6 := by ring
              rw [← h6]
              exact pow_le_pow_left₀ (by positivity) habs 6
            linarith [mul_le_mul_of_nonneg_left hp6 (Wn_nonneg a x)]
        _ ≤ ∑ x : Fin n → Bool, Wn a x * (Sn a x) ^ 6 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun x _ _ => mul_nonneg (Wn_nonneg a x) (by positivity))
        _ ≤ 15 * (n : ℝ) ^ 3 * (1 + a ^ 2) ^ n := sum_Wn_Sn_pow6 ha1 n
    have htail_div : ∑ w ∈ L, (n.choose w : ℝ) * a ^ (2 * w) ≤
        15 * (1 + a ^ 2) ^ n / ((pOf a - θ) ^ 6 * (n : ℝ) ^ 3) := by
      have hd_pos : 0 < (pOf a - θ) ^ 6 * (n : ℝ) ^ 3 := by positivity
      rw [le_div_iff₀ hd_pos]
      have hn3_pos : 0 < (n : ℝ) ^ 3 := by positivity
      refine le_of_mul_le_mul_left ?_ hn3_pos
      calc
        (n : ℝ) ^ 3 * ((∑ w ∈ L, (n.choose w : ℝ) * a ^ (2 * w)) *
            ((pOf a - θ) ^ 6 * (n : ℝ) ^ 3))
          = ((pOf a - θ) * (n : ℝ)) ^ 6 * ∑ w ∈ L, (n.choose w : ℝ) * a ^ (2 * w) := by ring
        _ ≤ 15 * (n : ℝ) ^ 3 * (1 + a ^ 2) ^ n := hmarkov
        _ = (n : ℝ) ^ 3 * (15 * (1 + a ^ 2) ^ n) := by ring
    have hsqrt_le_n : Real.sqrt n ≤ (n : ℝ) := by
      have hge1 : 1 ≤ Real.sqrt n := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
      have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      nlinarith
    calc
      (∑ w ∈ L, f w) ^ 3
        ≤ 4 * (n : ℝ) ^ 2 * ∑ w ∈ L, K ^ 2 * ((n.choose w : ℝ) * a ^ (2 * w)) :=
            hcubeL.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum htermL) (by positivity))
      _ = 4 * (n : ℝ) ^ 2 * K ^ 2 * ∑ w ∈ L, (n.choose w : ℝ) * a ^ (2 * w) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ 4 * (n : ℝ) ^ 2 * K ^ 2 *
            (15 * (1 + a ^ 2) ^ n / ((pOf a - θ) ^ 6 * (n : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left htail_div (by positivity)
      _ = (C_L * K ^ 2 * (1 + a ^ 2) ^ n) / (n : ℝ) := by
            unfold C_L; field_simp [hn_pos.ne', hgap.ne']; ring
      _ ≤ C_L * K ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n := by
            gcongr
  -- Piece 2: U1 (θ * n ≤ w and K ≤ C(n, w))
  have hU1_bound : (∑ w ∈ U1, f w) ^ 3 ≤ C_U * K ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n := by
    by_cases hU1 : U1.Nonempty
    · set w1 := U1.max' hU1
      have hw1_mem : w1 ∈ U1 := Finset.max'_mem U1 hU1
      have hw1_U : w1 ∈ U := (Finset.mem_filter.mp hw1_mem).1
      have hw1_K : K ≤ (n.choose w1 : ℝ) := (Finset.mem_filter.mp hw1_mem).2
      have hw1_le_n : w1 ≤ n :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hw1_U).1)
      have hsumU1 : ∑ w ∈ U1, f w ≤ K * ((β / (β - 1)) * β ^ w1) := by
        have hsub_range : U1 ⊆ Finset.range (w1 + 1) := by
          intro w hw
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' U1 w hw))
        calc
          ∑ w ∈ U1, f w
            ≤ ∑ w ∈ U1, K * β ^ w := by
                refine Finset.sum_le_sum fun w hw => ?_
                have hwr : w ∈ Finset.range (n + 1) :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
                exact mul_le_mul_of_nonneg_right (hkw_le_K w hwr) (by positivity)
          _ ≤ ∑ w ∈ Finset.range (w1 + 1), K * β ^ w :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => by positivity)
          _ = K * ∑ w ∈ Finset.range (w1 + 1), β ^ w := (Finset.mul_sum _ _ _).symm
          _ ≤ K * ((β / (β - 1)) * β ^ w1) :=
                mul_le_mul_of_nonneg_left (sum_geom_up hβ1 w1) hK_pos.le
      calc
        (∑ w ∈ U1, f w) ^ 3
          ≤ (K * ((β / (β - 1)) * β ^ w1)) ^ 3 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun w _ => hf_nn w) hsumU1 3
        _ = (β / (β - 1)) ^ 3 * K ^ 2 * K * (β ^ w1) ^ 3 := by ring
        _ = (β / (β - 1)) ^ 3 * K ^ 2 * K * a ^ (2 * w1) := by rw [betaOf_pow_mul_three a]
        _ ≤ (β / (β - 1)) ^ 3 * K ^ 2 * (n.choose w1 : ℝ) * a ^ (2 * w1) := by
              have ha2w : 0 ≤ a ^ (2 * w1) := by rw [pow_mul]; positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw1_K (by positivity)) ha2w
        _ = (β / (β - 1)) ^ 3 * K ^ 2 * ((1 + a ^ 2) ^ n * bProb a n w1) := by
              rw [mul_assoc _ ((n.choose w1 : ℝ)), choose_mul_pow_eq_bProb a hw1_le_n]
        _ ≤ (β / (β - 1)) ^ 3 * K ^ 2 * ((1 + a ^ 2) ^ n * (B0 / Real.sqrt n)) := by
              gcongr; exact hB0 n hn1 w1 hw1_le_n
        _ = C_U * K ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n := by unfold C_U; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU1, Finset.sum_empty]
      norm_num
      positivity
  -- Piece 3: U2 (θ * n ≤ w and C(n, w) < K)
  have hU2_bound : (∑ w ∈ U2, f w) ^ 3 ≤ C_U * K ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n := by
    by_cases hU2 : U2.Nonempty
    · set w2 := U2.min' hU2
      have hw2_mem : w2 ∈ U2 := Finset.min'_mem U2 hU2
      have hw2_U : w2 ∈ U := (Finset.mem_filter.mp hw2_mem).1
      have hw2_K : (n.choose w2 : ℝ) ≤ K := le_of_not_ge (Finset.mem_filter.mp hw2_mem).2
      have hw2_θ : θ * (n : ℝ) ≤ (w2 : ℝ) := le_of_not_gt (Finset.mem_filter.mp hw2_U).2
      have hw2_le_n : w2 ≤ n :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hw2_U).1)
      have hsumU2 : ∑ w ∈ U2, f w ≤
          ((n.choose w2 : ℝ) * β ^ w2) * (β / (β - 1)) := by
        calc
          ∑ w ∈ U2, f w
            ≤ ∑ w ∈ U2, ((n.choose w2 : ℝ) * β ^ w2) * (β⁻¹) ^ (w - w2) := by
                refine Finset.sum_le_sum fun w hw => ?_
                have hmin : w2 ≤ w := Finset.min'_le U2 w hw
                have heq : w = w2 + (w - w2) := (Nat.add_sub_cancel' hmin).symm
                calc
                  k w * β ^ w ≤ (n.choose w : ℝ) * β ^ w :=
                      mul_le_mul_of_nonneg_right (hk_ch w) (by positivity)
                  _ = (n.choose (w2 + (w - w2)) : ℝ) * β ^ (w2 + (w - w2)) := by rw [← heq]
                  _ ≤ ((n.choose w2 : ℝ) * β ^ w2) * (β⁻¹) ^ (w - w2) :=
                      choose_beta_decay ha1 hw2_θ (w - w2)
          _ = ∑ d ∈ U2.image (fun w => w - w2), ((n.choose w2 : ℝ) * β ^ w2) * (β⁻¹) ^ d := by
                rw [Finset.sum_image]
                intro x₁ hx₁ x₂ hx₂ heq
                dsimp only at heq
                have h1 := Finset.min'_le U2 x₁ hx₁
                have h2 := Finset.min'_le U2 x₂ hx₂
                omega
          _ ≤ ∑ d ∈ Finset.range (n + 1), ((n.choose w2 : ℝ) * β ^ w2) * (β⁻¹) ^ d := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro d hd
                rcases Finset.mem_image.mp hd with ⟨w, hw, rfl⟩
                have hwn : w < n + 1 :=
                  Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
                exact Finset.mem_range.mpr (by omega)
          _ = ((n.choose w2 : ℝ) * β ^ w2) * ∑ d ∈ Finset.range (n + 1), (β⁻¹) ^ d :=
                (Finset.mul_sum _ _ _).symm
          _ ≤ ((n.choose w2 : ℝ) * β ^ w2) * (β / (β - 1)) :=
                mul_le_mul_of_nonneg_left (sum_geom_inv hβ1 (n + 1)) (by positivity)
      calc
        (∑ w ∈ U2, f w) ^ 3
          ≤ (((n.choose w2 : ℝ) * β ^ w2) * (β / (β - 1))) ^ 3 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun w _ => hf_nn w) hsumU2 3
        _ = (β / (β - 1)) ^ 3 * (n.choose w2 : ℝ) ^ 2 * (n.choose w2 : ℝ) * (β ^ w2) ^ 3 := by ring
        _ = (β / (β - 1)) ^ 3 * (n.choose w2 : ℝ) ^ 2 * (n.choose w2 : ℝ) * a ^ (2 * w2) := by
              rw [betaOf_pow_mul_three a]
        _ ≤ (β / (β - 1)) ^ 3 * K ^ 2 * (n.choose w2 : ℝ) * a ^ (2 * w2) := by
              have hsq : (n.choose w2 : ℝ) ^ 2 ≤ K ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hw2_K 2
              have ha2w : 0 ≤ a ^ (2 * w2) := by rw [pow_mul]; positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsq (by positivity))
                  (Nat.cast_nonneg _)) ha2w
        _ = (β / (β - 1)) ^ 3 * K ^ 2 * ((1 + a ^ 2) ^ n * bProb a n w2) := by
              rw [mul_assoc _ ((n.choose w2 : ℝ)), choose_mul_pow_eq_bProb a hw2_le_n]
        _ ≤ (β / (β - 1)) ^ 3 * K ^ 2 * ((1 + a ^ 2) ^ n * (B0 / Real.sqrt n)) := by
              gcongr; exact hB0 n hn1 w2 hw2_le_n
        _ = C_U * K ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n := by unfold C_U; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU2, Finset.sum_empty]
      norm_num
      positivity
  -- Combine all three pieces
  have hx0 : 0 ≤ ∑ w ∈ L, f w := Finset.sum_nonneg fun w _ => hf_nn w
  have hy0 : 0 ≤ ∑ w ∈ U1, f w := Finset.sum_nonneg fun w _ => hf_nn w
  have hz0 : 0 ≤ ∑ w ∈ U2, f w := Finset.sum_nonneg fun w _ => hf_nn w
  have hcube3 : (∑ w ∈ L, f w + (∑ w ∈ U1, f w + ∑ w ∈ U2, f w)) ^ 3 ≤
      9 * ((∑ w ∈ L, f w) ^ 3 + (∑ w ∈ U1, f w) ^ 3 + (∑ w ∈ U2, f w) ^ 3) := by
    nlinarith [sq_nonneg (∑ w ∈ L, f w - ∑ w ∈ U1, f w),
      sq_nonneg (∑ w ∈ U1, f w - ∑ w ∈ U2, f w),
      sq_nonneg (∑ w ∈ U2, f w - ∑ w ∈ L, f w)]
  rw [hpart1, hpart2]
  calc
    (∑ w ∈ L, f w + (∑ w ∈ U1, f w + ∑ w ∈ U2, f w)) ^ 3
      ≤ 9 * ((∑ w ∈ L, f w) ^ 3 + (∑ w ∈ U1, f w) ^ 3 + (∑ w ∈ U2, f w) ^ 3) := hcube3
    _ ≤ 9 * (C_L * K ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n +
          C_U * K ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n +
          C_U * K ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n) := by gcongr
    _ = 9 * (C_L + C_U + C_U) * K ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt n := by ring

/-! ### `(1, 4/3, 4)` Hölder inequality and final assembly -/

private lemma pow_four_le_imp {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 4 ≤ y ^ 4) :
    x ≤ y := by
  have h1 : (x ^ 2) ^ 2 ≤ (y ^ 2) ^ 2 := by linear_combination h
  have h2 : x ^ 2 ≤ y ^ 2 := by
    have habs := sq_le_sq.mp h1
    rwa [abs_of_nonneg (sq_nonneg x), abs_of_nonneg (sq_nonneg y)] at habs
  have habs := sq_le_sq.mp h2
  rwa [abs_of_nonneg hx, abs_of_nonneg hy] at habs

private lemma sum_pow_four_le {ι : Type*} (I : Finset ι) (A B D : ι → ℝ)
    (hA : ∀ i ∈ I, 0 ≤ A i) (hB : ∀ i ∈ I, 0 ≤ B i) (hD : ∀ i ∈ I, 0 ≤ D i)
    (h4 : ∀ i ∈ I, (A i) ^ 4 ≤ (B i) ^ 3 * D i) :
    (∑ i ∈ I, A i) ^ 4 ≤ (∑ i ∈ I, B i) ^ 3 * ∑ i ∈ I, D i := by
  let g : ι → ℝ := fun i => Real.sqrt (Real.sqrt (B i * D i))
  have hpt : ∀ i ∈ I, A i ≤ Real.sqrt (B i) * g i := by
    intro i hi
    refine pow_four_le_imp (hA i hi) (by positivity) ?_
    have hBD0 : 0 ≤ B i * D i := mul_nonneg (hB i hi) (hD i hi)
    have hgsq : (g i) ^ 2 = Real.sqrt (B i * D i) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      (A i) ^ 4 ≤ (B i) ^ 3 * D i := h4 i hi
      _ = (B i) ^ 2 * (B i * D i) := by ring
      _ = ((Real.sqrt (B i)) ^ 2) ^ 2 * ((g i) ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (hB i hi), hgsq, Real.sq_sqrt hBD0]
      _ = (Real.sqrt (B i) * g i) ^ 4 := by ring
  have hsum_le : ∑ i ∈ I, A i ≤ ∑ i ∈ I, Real.sqrt (B i) * g i :=
    Finset.sum_le_sum hpt
  have hcs1 : (∑ i ∈ I, A i) ^ 2 ≤
      (∑ i ∈ I, B i) * ∑ i ∈ I, Real.sqrt (B i * D i) := by
    calc
      (∑ i ∈ I, A i) ^ 2 ≤ (∑ i ∈ I, Real.sqrt (B i) * g i) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg hA) hsum_le 2
      _ ≤ (∑ i ∈ I, (Real.sqrt (B i)) ^ 2) * ∑ i ∈ I, (g i) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (B i)) g
      _ = (∑ i ∈ I, B i) * ∑ i ∈ I, Real.sqrt (B i * D i) := by
          congr 1
          · exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hB i hi)
          · exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Real.sqrt_nonneg _)
  have hcs2 : (∑ i ∈ I, Real.sqrt (B i * D i)) ^ 2 ≤
      (∑ i ∈ I, B i) * ∑ i ∈ I, D i := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq I
      (fun i => Real.sqrt (B i)) (fun i => Real.sqrt (D i))
    have hlhs : (∑ i ∈ I, Real.sqrt (B i) * Real.sqrt (D i)) =
        ∑ i ∈ I, Real.sqrt (B i * D i) :=
      Finset.sum_congr rfl fun i hi => (Real.sqrt_mul (hB i hi) (D i)).symm
    have hrhs1 : (∑ i ∈ I, (Real.sqrt (B i)) ^ 2) = ∑ i ∈ I, B i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hB i hi)
    have hrhs2 : (∑ i ∈ I, (Real.sqrt (D i)) ^ 2) = ∑ i ∈ I, D i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hD i hi)
    rwa [hlhs, hrhs1, hrhs2] at h
  calc
    (∑ i ∈ I, A i) ^ 4 = ((∑ i ∈ I, A i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ I, B i) * ∑ i ∈ I, Real.sqrt (B i * D i)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∑ i ∈ I, B i) ^ 2 * (∑ i ∈ I, Real.sqrt (B i * D i)) ^ 2 := by ring
    _ ≤ (∑ i ∈ I, B i) ^ 2 * ((∑ i ∈ I, B i) * ∑ i ∈ I, D i) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = (∑ i ∈ I, B i) ^ 3 * ∑ i ∈ I, D i := by ring

private lemma slice_abs_pow_four (a : ℝ) {n : ℕ} (c : Fin n → ℝ)
    (Sw : Finset (Fin n → Bool)) (w : ℕ) (hw : ∀ x ∈ Sw, wt x = w)
    (l : (Fin n → Bool) → ℝ) (hl : ∀ x, l x = a ^ wt x * Yn a c x) :
    (∑ x ∈ Sw, |l x|) ^ 4 ≤
      ((Sw.card : ℝ) * (betaOf a) ^ w) ^ 3 * ∑ x ∈ Sw, Wn a x * (Yn a c x) ^ 4 := by
  have hcs1 : (∑ x ∈ Sw, |l x|) ^ 2 ≤ (Sw.card : ℝ) * ∑ x ∈ Sw, (l x) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Sw (fun _ => (1 : ℝ)) (fun x => |l x|)
    simpa [sq_abs] using h
  have hcs2 : (∑ x ∈ Sw, (l x) ^ 2) ^ 2 ≤ (Sw.card : ℝ) * ∑ x ∈ Sw, (l x) ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Sw (fun _ => (1 : ℝ)) (fun x => (l x) ^ 2)
    have hrhs : (∑ x ∈ Sw, ((l x) ^ 2) ^ 2) = ∑ x ∈ Sw, (l x) ^ 4 :=
      Finset.sum_congr rfl fun x _ => by ring
    simpa [hrhs] using h
  have hl4 : ∑ x ∈ Sw, (l x) ^ 4 =
      ((betaOf a) ^ w) ^ 3 * ∑ x ∈ Sw, Wn a x * (Yn a c x) ^ 4 := by
    rw [betaOf_pow_mul_three a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hl x, Wn_eq_pow, hw x hx]
    ring
  calc
    (∑ x ∈ Sw, |l x|) ^ 4 = ((∑ x ∈ Sw, |l x|) ^ 2) ^ 2 := by ring
    _ ≤ ((Sw.card : ℝ) * ∑ x ∈ Sw, (l x) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (Sw.card : ℝ) ^ 2 * (∑ x ∈ Sw, (l x) ^ 2) ^ 2 := by ring
    _ ≤ (Sw.card : ℝ) ^ 2 * ((Sw.card : ℝ) * ∑ x ∈ Sw, (l x) ^ 4) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = ((Sw.card : ℝ) * (betaOf a) ^ w) ^ 3 * ∑ x ∈ Sw, Wn a x * (Yn a c x) ^ 4 := by
          rw [hl4]; ring

private lemma log_log_pos_and_le {n : ℕ} (hn3 : 3 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) ∧
      Real.log (Real.log (n : ℝ)) ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hexp : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hn_real
  have hlog1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
  set t : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))
  have hn_pos : 0 < (n : ℝ) := by positivity
  have ht_pos : 0 < t :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
  have ht8 : t ^ 8 = (n : ℝ) := by
    calc
      t ^ 8 = (((t ^ 2) ^ 2) ^ 2) := by ring
      _ = ((Real.sqrt (Real.sqrt (n : ℝ))) ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlog_le : Real.log (n : ℝ) ≤ 8 * t := by
    calc
      Real.log (n : ℝ) = Real.log (t ^ 8) := by rw [← ht8]
      _ = 8 * Real.log t := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * (t - 1) := by linarith [Real.log_le_sub_one_of_pos ht_pos]
      _ ≤ 8 * t := by linarith
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog1)]
  exact ⟨hll_pos, hll_le.trans hlog_le⟩

end MO61802Proof

theorem OMA.solution : type_of% @OMA.S_mo_61802.main := by
  intro a ha1
  obtain ⟨C2, hC2_pos, hC2⟩ := MO61802Proof.exists_layer_sum_cube_bound ha1
  have ha43_pos : 0 < a ^ 4 + 3 := by positivity
  let M : ℝ := Real.sqrt (Real.sqrt ((a ^ 4 + 3) * C2))
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM4 : M ^ 4 = (a ^ 4 + 3) * C2 := by
    calc
      M ^ 4 = (M ^ 2) ^ 2 := by ring
      _ = (Real.sqrt ((a ^ 4 + 3) * C2)) ^ 2 := by
            rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (a ^ 4 + 3) * C2 := Real.sq_sqrt (mul_nonneg ha43_pos.le hC2_pos.le)
  refine ⟨8 * M, ?_⟩
  intro n hn3 l hl S hScard
  have ha_ne : a ≠ 0 := by linarith
  have hn1 : 1 ≤ n := by omega
  obtain ⟨c, hc⟩ := MO61802Proof.span_rep a ha_ne hl
  obtain ⟨hll_pos, hll_le⟩ := MO61802Proof.log_log_pos_and_le hn3
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hsq8_pos : 0 < Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
  let Sw : ℕ → Finset (Fin n → Bool) := fun w => S.filter (fun x => MO61802Proof.wt x = w)
  have hS_biUnion : S = (Finset.range (n + 1)).biUnion Sw := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Sw, Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨MO61802Proof.wt x, Nat.lt_succ_of_le (MO61802Proof.wt_le x), hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hSw_disj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ) Sw := by
    intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
      hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  let A : ℕ → ℝ := fun w => ∑ x ∈ Sw w, |l x|
  let k : ℕ → ℝ := fun w => ((Sw w).card : ℝ)
  let B : ℕ → ℝ := fun w => k w * (MO61802Proof.betaOf a) ^ w
  let D : ℕ → ℝ := fun w => ∑ x ∈ Sw w, MO61802Proof.Wn a x * (MO61802Proof.Yn a c x) ^ 4
  have hβ_pos : 0 < MO61802Proof.betaOf a :=
    zero_lt_one.trans (MO61802Proof.one_lt_betaOf ha1)
  have hB_nn : ∀ w, 0 ≤ B w := fun w =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ_pos.le w)
  have hsumA : ∑ x ∈ S, |l x| = ∑ w ∈ Finset.range (n + 1), A w := by
    conv_lhs => rw [hS_biUnion]
    exact Finset.sum_biUnion hSw_disj
  have hsumk : (S.card : ℝ) = ∑ w ∈ Finset.range (n + 1), k w := by
    have hc_eq : S.card = ∑ w ∈ Finset.range (n + 1), (Sw w).card := by
      conv_lhs => rw [hS_biUnion]
      exact Finset.card_biUnion hSw_disj
    dsimp only [k]
    exact_mod_cast hc_eq
  have hsumD : ∑ w ∈ Finset.range (n + 1), D w =
      ∑ x ∈ S, MO61802Proof.Wn a x * (MO61802Proof.Yn a c x) ^ 4 := by
    symm
    conv_lhs => rw [hS_biUnion]
    exact Finset.sum_biUnion hSw_disj
  have hk_nn : ∀ w, 0 ≤ k w := fun w => Nat.cast_nonneg _
  have hk_ch : ∀ w, k w ≤ (n.choose w : ℝ) := by
    intro w
    have hsub : Sw w ⊆ Finset.univ.filter (fun x : Fin n → Bool => MO61802Proof.wt x = w) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
    have hle := (Finset.card_le_card hsub).trans_eq (MO61802Proof.card_wt_eq n w)
    dsimp only [k]
    exact_mod_cast hle
  have hK1 : 1 ≤ ∑ w ∈ Finset.range (n + 1), k w := by
    rw [← hsumk]
    exact_mod_cast hScard
  have hl2_eq : (∑ x : Fin n → Bool, (l x) ^ 2) =
      (1 + a ^ 2) ^ n * ∑ j : Fin n, (c j) ^ 2 := by
    rw [← MO61802Proof.sum_Wn_Yn_sq a ha_ne c]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hc x, MO61802Proof.Wn_eq_pow]
    ring
  have hYn4_nn : ∀ x : Fin n → Bool, 0 ≤ (MO61802Proof.Yn a c x) ^ 4 := fun x => by
    have : (MO61802Proof.Yn a c x) ^ 4 = ((MO61802Proof.Yn a c x) ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hD_le : ∑ w ∈ Finset.range (n + 1), D w ≤
      (a ^ 4 + 3) * (1 + a ^ 2) ^ n * (∑ j : Fin n, (c j) ^ 2) ^ 2 := by
    rw [hsumD]
    calc
      ∑ x ∈ S, MO61802Proof.Wn a x * (MO61802Proof.Yn a c x) ^ 4
        ≤ ∑ x : Fin n → Bool, MO61802Proof.Wn a x * (MO61802Proof.Yn a c x) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun x _ _ => mul_nonneg (MO61802Proof.Wn_nonneg a x) (hYn4_nn x))
      _ ≤ (a ^ 4 + 3) * (1 + a ^ 2) ^ n * (∑ j : Fin n, (c j) ^ 2) ^ 2 :=
          MO61802Proof.sum_Wn_Yn_pow4 a ha1 c
  have hB_cube := hC2 n hn1 k hk_nn hk_ch hK1
  rw [← hsumk] at hB_cube
  have hholder : (∑ x ∈ S, |l x|) ^ 4 ≤
      (∑ w ∈ Finset.range (n + 1), B w) ^ 3 * ∑ w ∈ Finset.range (n + 1), D w := by
    rw [hsumA]
    refine MO61802Proof.sum_pow_four_le (Finset.range (n + 1)) A B D
      (fun w _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun w _ => hB_nn w)
      (fun w _ => Finset.sum_nonneg fun x _ =>
        mul_nonneg (MO61802Proof.Wn_nonneg a x) (hYn4_nn x))
      (fun w _ => MO61802Proof.slice_abs_pow_four a c (Sw w) w
        (fun x hx => (Finset.mem_filter.mp hx).2) l hc)
  have hpow4_main : (∑ x ∈ S, |l x|) ^ 4 ≤
      (M * Real.sqrt (∑ x, (l x) ^ 2) * Real.sqrt (S.card : ℝ) /
        Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 4 := by
    have hl2_nn : 0 ≤ ∑ x : Fin n → Bool, (l x) ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    have hrhs_pow4 : (M * Real.sqrt (∑ x, (l x) ^ 2) * Real.sqrt (S.card : ℝ) /
        Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 4 =
        (a ^ 4 + 3) * C2 * (∑ x, (l x) ^ 2) ^ 2 * (S.card : ℝ) ^ 2 / Real.sqrt (n : ℝ) := by
      have hsq_l2 : (Real.sqrt (∑ x, (l x) ^ 2)) ^ 4 = (∑ x, (l x) ^ 2) ^ 2 := by
        calc
          (Real.sqrt (∑ x, (l x) ^ 2)) ^ 4 = ((Real.sqrt (∑ x, (l x) ^ 2)) ^ 2) ^ 2 := by ring
          _ = (∑ x, (l x) ^ 2) ^ 2 := by rw [Real.sq_sqrt hl2_nn]
      have hsq_K : (Real.sqrt (S.card : ℝ)) ^ 4 = (S.card : ℝ) ^ 2 := by
        calc
          (Real.sqrt (S.card : ℝ)) ^ 4 = ((Real.sqrt (S.card : ℝ)) ^ 2) ^ 2 := by ring
          _ = (S.card : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      have hsq_n : (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 4 = Real.sqrt (n : ℝ) := by
        calc
          (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 4 =
              ((Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 := by
              rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [div_pow, mul_pow, mul_pow, hM4, hsq_l2, hsq_K, hsq_n]
    rw [hrhs_pow4]
    have hB_rhs_nn : 0 ≤ C2 * (S.card : ℝ) ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt (n : ℝ) :=
      div_nonneg
        (mul_nonneg (mul_nonneg hC2_pos.le (sq_nonneg _))
          (pow_nonneg (add_nonneg zero_le_one (sq_nonneg a)) n))
        (Real.sqrt_nonneg _)
    calc
      (∑ x ∈ S, |l x|) ^ 4
        ≤ (∑ w ∈ Finset.range (n + 1), B w) ^ 3 * ∑ w ∈ Finset.range (n + 1), D w := hholder
      _ ≤ (C2 * (S.card : ℝ) ^ 2 * (1 + a ^ 2) ^ n / Real.sqrt (n : ℝ)) *
            ((a ^ 4 + 3) * (1 + a ^ 2) ^ n * (∑ j : Fin n, (c j) ^ 2) ^ 2) :=
          mul_le_mul hB_cube hD_le
            (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun x _ =>
              mul_nonneg (MO61802Proof.Wn_nonneg a x) (hYn4_nn x))
            hB_rhs_nn
      _ = (a ^ 4 + 3) * C2 * ((1 + a ^ 2) ^ n * ∑ j : Fin n, (c j) ^ 2) ^ 2 *
            (S.card : ℝ) ^ 2 / Real.sqrt (n : ℝ) := by ring
      _ = (a ^ 4 + 3) * C2 * (∑ x, (l x) ^ 2) ^ 2 * (S.card : ℝ) ^ 2 / Real.sqrt (n : ℝ) := by
            rw [hl2_eq]
  have hnum_nn : 0 ≤ M * Real.sqrt (∑ x, (l x) ^ 2) * Real.sqrt (S.card : ℝ) :=
    mul_nonneg (mul_nonneg hM_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hmain_abs : |∑ x ∈ S, l x| ≤
      M * Real.sqrt (∑ x, (l x) ^ 2) * Real.sqrt (S.card : ℝ) /
        Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := by
    refine (Finset.abs_sum_le_sum_abs l S).trans ?_
    exact MO61802Proof.pow_four_le_imp
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (div_nonneg hnum_nn hsq8_pos.le)
      hpow4_main
  have hdiv_le : M * Real.sqrt (∑ x, (l x) ^ 2) * Real.sqrt (S.card : ℝ) /
      Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) ≤
      8 * M * Real.sqrt (∑ x, (l x) ^ 2) * Real.sqrt (S.card : ℝ) /
        Real.log (Real.log (n : ℝ)) := by
    rw [div_le_div_iff₀ hsq8_pos hll_pos]
    calc
      M * Real.sqrt (∑ x, (l x) ^ 2) * Real.sqrt (S.card : ℝ) * Real.log (Real.log (n : ℝ))
        ≤ M * Real.sqrt (∑ x, (l x) ^ 2) * Real.sqrt (S.card : ℝ) *
            (8 * Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hll_le hnum_nn
      _ = 8 * M * Real.sqrt (∑ x, (l x) ^ 2) * Real.sqrt (S.card : ℝ) *
            Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := by ring
  exact hmain_abs.trans hdiv_le
