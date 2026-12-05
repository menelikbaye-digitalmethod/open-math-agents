import OMAStatements.S_mo_437715

namespace MO437715

open Finset

private def indicator {n : ℕ} (k i : Fin n) : ℝ := if i < k then 1 else 0

private def step {n : ℕ} (k i : Fin n) : ℝ := (n : ℝ) * indicator k i - (k.val : ℝ)

private theorem sum_indicator {n : ℕ} (k : Fin n) : ∑ i : Fin n, indicator k i = (k.val : ℝ) := by
  unfold indicator
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter (fun i : Fin n => i < k)) = Finset.Iio k := by
    ext i
    simp
  rw [h]
  simp

private theorem sum_step {n : ℕ} (k : Fin n) : ∑ i : Fin n, step k i = 0 := by
  simp only [step, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]

private theorem indicator_mul {n : ℕ} (k l i : Fin n) (h : k ≤ l) :
    indicator k i * indicator l i = indicator k i := by
  by_cases hi : i < k
  · simp [indicator, hi, hi.trans_le h]
  · simp [indicator, hi]

private theorem dot_step_of_le {n : ℕ} (k l : Fin n) (h : k ≤ l) :
    ∑ i : Fin n, step k i * step l i = (n : ℝ) * k.val * ((n : ℝ) - l.val) := by
  have hp (i : Fin n) : step k i * step l i =
      (n : ℝ)^2 * indicator k i - ((n : ℝ) * l.val) * indicator k i -
        ((n : ℝ) * k.val) * indicator l i + (k.val : ℝ) * l.val := by
    unfold step
    calc
      _ = (n : ℝ)^2 * (indicator k i * indicator l i) -
          ((n : ℝ) * l.val) * indicator k i - ((n : ℝ) * k.val) * indicator l i +
          (k.val : ℝ) * l.val := by ring
      _ = _ := by rw [indicator_mul k l i h]
  simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_indicator, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem step_succ_difference {n : ℕ} (i j : Fin n) :
    step j.succ i.castSucc - step j.succ i.succ = if j = i then ((n + 1 : ℕ) : ℝ) else 0 := by
  by_cases h : j = i
  · subst j
    have h₁ : i.castSucc < i.succ := by
      change i.val < i.val + 1
      omega
    simp [step, indicator, h₁]
    ring
  · have hiff : i.castSucc < j.succ ↔ i.succ < j.succ := by
      change i.val < j.val + 1 ↔ i.val + 1 < j.val + 1
      have := fun e : i.val = j.val => h (Fin.ext e.symm)
      omega
    simp [step, indicator, h, hiff]

private theorem step_decomposition {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : ∑ i, x i = 0) :
    ∀ i, x i = ∑ k : Fin n, ((x k.castSucc - x k.succ) / (n + 1 : ℝ)) * step k.succ i := by
  let a : Fin n → ℝ := fun k => (x k.castSucc - x k.succ) / (n + 1 : ℝ)
  let y : Fin (n + 1) → ℝ := fun i => ∑ k : Fin n, a k * step k.succ i
  let w : Fin (n + 1) → ℝ := fun i => x i - y i
  have hy (i : Fin n) : y i.castSucc - y i.succ = x i.castSucc - x i.succ := by
    change (∑ k, a k * step k.succ i.castSucc) - (∑ k, a k * step k.succ i.succ) = _
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, step_succ_difference, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    simp only [Nat.cast_add, Nat.cast_one]
    dsimp only [a]
    exact div_mul_cancel₀ _ (by positivity)
  have hw : ∀ i, w i = w 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hh : w i.succ = w i.castSucc := by
        change x i.succ - y i.succ = x i.castSucc - y i.castSucc
        linarith [hy i]
      exact hh.trans ih
  have hsy : ∑ i, y i = 0 := by
    change (∑ i, ∑ k, a k * step k.succ i) = _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_step, mul_zero, Finset.sum_const_zero]
  have hsw : ∑ i, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib, hx, hsy, sub_zero]
  simp_rw [hw] at hsw
  have hb : w 0 = 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hsw
    exact (mul_eq_zero.mp hsw).resolve_left (by positivity)
  intro i
  have hc : x i - y i = 0 := (hw i).trans hb
  exact sub_eq_zero.mp hc

private noncomputable def l2 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖

private theorem l2_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l2 x :=
  norm_nonneg _

private theorem sq_l2 {n : ℕ} (x : Fin n → ℝ) : l2 x ^ 2 = ∑ i, x i ^ 2 := by
  rw [l2, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

private theorem l2_combination {n : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (u : ι → Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    l2 (fun j => ∑ i, a i * u i j) ≤ ∑ i, a i * l2 (u i) := by
  let v (i : ι) : EuclideanSpace ℝ (Fin n) := a i • WithLp.toLp 2 (u i)
  have hv : (WithLp.toLp 2 (fun j => ∑ i, a i * u i j) : EuclideanSpace ℝ (Fin n)) =
      ∑ i, v i := by
    apply PiLp.ext
    intro j
    change (∑ i, a i * u i j) = (∑ i, v i).ofLp j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  unfold l2
  rw [hv]
  apply (norm_sum_le _ _).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [v]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha i)]

private theorem step_correlation {n : ℕ} (k l : Fin n) (hk : 0 < k.val) (hl : 0 < l.val) :
    l2 (step k) * l2 (step l) ≤ ((n : ℝ) - 1) * ∑ i, step k i * step l i := by
  suffices ordered : ∀ (a b : Fin n), 0 < a.val → 0 < b.val → a ≤ b →
      l2 (step a) * l2 (step b) ≤ ((n : ℝ) - 1) * ∑ i, step a i * step b i by
    rcases le_total k l with h | h
    · exact ordered k l hk hl h
    · simpa only [mul_comm] using ordered l k hl hk h
  intro a b ha hb hab
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have haR : 1 ≤ (a.val : ℝ) := by exact_mod_cast ha
  have hbR : (b.val : ℝ) ≤ (n : ℝ) - 1 := by
    have : (b.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast b.isLt
    linarith
  have haN0 : 0 ≤ (n : ℝ) - a.val := sub_nonneg.mpr (by exact_mod_cast a.isLt.le)
  have haN : (n : ℝ) - (a.val : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hbn : 1 ≤ (n : ℝ) - (b.val : ℝ) := by linarith
  have ht : (b.val : ℝ) * ((n : ℝ) - a.val) ≤
      ((n : ℝ) - 1)^2 * (a.val : ℝ) * ((n : ℝ) - b.val) := by
    calc
      _ ≤ ((n : ℝ) - 1) * ((n : ℝ) - 1) := mul_le_mul hbR haN haN0 (by linarith)
      _ = ((n : ℝ) - 1)^2 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have ha2 : l2 (step a)^2 = (n : ℝ) * a.val * ((n : ℝ) - a.val) := by
    rw [sq_l2]
    simpa only [pow_two] using dot_step_of_le a a le_rfl
  have hb2 : l2 (step b)^2 = (n : ℝ) * b.val * ((n : ℝ) - b.val) := by
    rw [sq_l2]
    simpa only [pow_two] using dot_step_of_le b b le_rfl
  have hd : 0 ≤ (n : ℝ) * (a.val : ℝ) * ((n : ℝ) - b.val) := by positivity
  rw [dot_step_of_le a b hab]
  have hs : (l2 (step a) * l2 (step b))^2 ≤
      (((n : ℝ) - 1) * ((n : ℝ) * a.val * ((n : ℝ) - b.val)))^2 := by
    rw [mul_pow, ha2, hb2]
    calc
      _ = ((n : ℝ)^2 * a.val * ((n : ℝ) - b.val)) *
          ((b.val : ℝ) * ((n : ℝ) - a.val)) := by ring
      _ ≤ ((n : ℝ)^2 * a.val * ((n : ℝ) - b.val)) *
          (((n : ℝ) - 1)^2 * (a.val : ℝ) * ((n : ℝ) - b.val)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact le_of_pow_le_pow_left₀ (by decide) (mul_nonneg (sub_nonneg.mpr hn1) hd) hs

end MO437715

namespace MO437715

open Finset

private theorem dot_combination {n : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (u v : ι → Fin n → ℝ) :
    ∑ j, (∑ k, a k * u k j) * (∑ l, b l * v l j) =
      ∑ k, ∑ l, (a k * b l) * ∑ j, u k j * v l j := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem sorted_dot_succ {n : ℕ} (x y : Fin (n + 1) → ℝ)
    (hx : Antitone x) (hy : Antitone y) (hxsum : ∑ i, x i = 0) (hysum : ∑ i, y i = 0) :
    l2 x * l2 y ≤ (n : ℝ) * ∑ i, x i * y i := by
  let a : Fin n → ℝ := fun k => (x k.castSucc - x k.succ) / (n + 1 : ℝ)
  let b : Fin n → ℝ := fun k => (y k.castSucc - y k.succ) / (n + 1 : ℝ)
  let u : Fin n → Fin (n + 1) → ℝ := fun k => step k.succ
  have hk (k : Fin n) : k.castSucc ≤ k.succ := by
    change k.val ≤ k.val + 1
    omega
  have ha (k : Fin n) : 0 ≤ a k := div_nonneg (sub_nonneg.mpr (hx (hk k))) (by positivity)
  have hb (k : Fin n) : 0 ≤ b k := div_nonneg (sub_nonneg.mpr (hy (hk k))) (by positivity)
  have hxr : x = fun j => ∑ k, a k * u k j := funext (step_decomposition x hxsum)
  have hyr : y = fun j => ∑ k, b k * u k j := funext (step_decomposition y hysum)
  have hxn : l2 x ≤ ∑ k, a k * l2 (u k) := by
    conv_lhs => rw [hxr]
    exact l2_combination a u ha
  have hyn : l2 y ≤ ∑ k, b k * l2 (u k) := by
    conv_lhs => rw [hyr]
    exact l2_combination b u hb
  calc
    l2 x * l2 y ≤ (∑ k, a k * l2 (u k)) * (∑ l, b l * l2 (u l)) :=
      mul_le_mul hxn hyn (l2_nonneg _) ((l2_nonneg _).trans hxn)
    _ = ∑ k, ∑ l, (a k * b l) * (l2 (u k) * l2 (u l)) := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ ≤ ∑ k, ∑ l, (a k * b l) * ((n : ℝ) * ∑ j, u k j * u l j) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha k) (hb l))
      have h := step_correlation k.succ l.succ (by simp) (by simp)
      simpa [u] using h
    _ = (n : ℝ) * ∑ j, x j * y j := by
      calc
        _ = (n : ℝ) * ∑ k, ∑ l, (a k * b l) * ∑ j, u k j * u l j := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          rw [← dot_combination]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [← congrFun hxr j, ← congrFun hyr j]

private theorem sorted_dot {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ)
    (hx : Antitone x) (hy : Antitone y) (hxsum : ∑ i, x i = 0) (hysum : ∑ i, y i = 0) :
    l2 x * l2 y ≤ ((n : ℝ) - 1) * ∑ i, x i * y i := by
  cases n with
  | zero => omega
  | succ n => simpa using sorted_dot_succ x y hx hy hxsum hysum

private theorem square_box (t r a b : ℝ) (ht : 2 ≤ t) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hau : a ≤ r) (hbu : b ≤ r) :
    t * (a ^ 2 + b ^ 2) - 2 * a * b ≤ 2 * r ^ 2 * (t - 1) := by
  have ht0 : 0 ≤ t := by linarith
  have hd : a * (r - a) + b * (r - b) ≥ 0 :=
    add_nonneg (mul_nonneg ha (sub_nonneg.mpr hau)) (mul_nonneg hb (sub_nonneg.mpr hbu))
  have h₁ := mul_nonneg ht0 hd
  have h₂ := mul_nonneg (sub_nonneg.mpr ht)
    (mul_nonneg hr (add_nonneg (sub_nonneg.mpr hau) (sub_nonneg.mpr hbu)))
  have h₃ := mul_nonneg (sub_nonneg.mpr hau) (sub_nonneg.mpr hbu)
  nlinarith only [h₁, h₂, h₃]

private theorem variation {n : ℕ} (hn : 3 ≤ n) (x y : Fin n → ℝ)
    (hx : Antitone x) (hy : Antitone y) (hxs : ∑ i, x i = 0) (hys : ∑ i, y i = 0)
    (hxq : ∑ i, x i ^ 2 ≤ (n : ℝ) * (n - 1))
    (hyq : ∑ i, y i ^ 2 ≤ (n : ℝ) * (n - 1)) :
    ∑ i, (x i - y i) ^ 2 ≤ 2 * (n : ℝ) * (n - 2) := by
  let t : ℝ := (n : ℝ) - 1
  let r : ℝ := Real.sqrt ((n : ℝ) * t)
  have ht : 2 ≤ t := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [t]
    linarith
  have ht' : 0 < t := by linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrq : r ^ 2 = (n : ℝ) * t := Real.sq_sqrt (by positivity)
  have hnormX : l2 x ≤ r := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hr
    rw [sq_l2, hrq]
    exact hxq
  have hnormY : l2 y ≤ r := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hr
    rw [sq_l2, hrq]
    exact hyq
  have hd : l2 x * l2 y ≤ t * ∑ i, x i * y i := sorted_dot (by omega) x y hx hy hxs hys
  have hbox := square_box t r (l2 x) (l2 y) ht hr (l2_nonneg x) (l2_nonneg y) hnormX hnormY
  apply (mul_le_mul_iff_of_pos_left ht').mp
  have hsq : ∑ i, (x i - y i) ^ 2 = l2 x ^ 2 + l2 y ^ 2 - 2 * ∑ i, x i * y i := by
    rw [sq_l2, sq_l2]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsq]
  calc
    _ ≤ t * (l2 x ^ 2 + l2 y ^ 2) - 2 * l2 x * l2 y := by nlinarith only [hd]
    _ ≤ 2 * r ^ 2 * (t - 1) := hbox
    _ = t * (2 * (n : ℝ) * (n - 2)) := by rw [hrq]; dsimp [t]; ring

end MO437715

namespace MO437715

open Matrix

private theorem eigenvalues_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues₀ i = A.trace := by
  rw [hA.trace_eq_sum_eigenvalues]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  exact (e.symm.sum_comp hA.eigenvalues₀).symm

private theorem eigenvalues_sq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues₀ i) ^ 2 = (A * A).trace := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal hA.eigenvalues
  let U := hA.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
  have hdiag : A = C D := by simpa [D, C, U] using hA.spectral_theorem
  calc
    ∑ i, (hA.eigenvalues₀ i)^2 = ∑ j : Fin n, (hA.eigenvalues j)^2 :=
      (e.symm.sum_comp (fun i => (hA.eigenvalues₀ i)^2)).symm
    _ = (D * D).trace := by simp [D, Matrix.diagonal_mul_diagonal, pow_two]
    _ = (C (D * D)).trace := by
      dsimp only [C]
      rw [Unitary.conjStarAlgAut_apply]
      rw [Matrix.trace_mul_comm ((U : Matrix (Fin n) (Fin n) ℝ) * (D * D)), ← mul_assoc]
      rw [Unitary.star_mul_self_of_mem U.property, one_mul]
    _ = (A * A).trace := by rw [map_mul, ← hdiag]

private theorem trace_sq_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hz : ∀ i, A i i = 0) (hval : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) :
    (A * A).trace ≤ (n : ℝ) * (n - 1) := by
  have hsymm (i j : Fin n) : A j i = A i j := by simpa using hA.apply i j
  have hsum (i : Fin n) : (∑ j : Fin n, if j = i then (0 : ℝ) else 1) = (n : ℝ) - 1 := by
    have hh (j : Fin n) : (if j = i then (0 : ℝ) else 1) = 1 - (if j = i then 1 else 0) := by
      split <;> simp_all
    simp only [hh, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc
    _ = ∑ i, ∑ j, (A i j)^2 := by
      simp only [Matrix.trace]
      apply Finset.sum_congr rfl
      intro i _
      change (A * A) i i = _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [hsymm i j, pow_two]
    _ ≤ ∑ i, ∑ j : Fin n, if j = i then (0 : ℝ) else 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split
      · next h => subst h; simp [hz]
      · rcases hval i j with h | h | h <;> norm_num [h]
    _ = _ := by
      simp [hsum, nsmul_eq_mul]
      ring

private theorem spectral_bound (n : ℕ) (hn : 3 ≤ n)
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAz : ∀ i, A i i = 0) (hBz : ∀ i, B i i = 0)
    (hAv : ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1)
    (hBv : ∀ i j, B i j = 0 ∨ B i j = 1 ∨ B i j = -1) :
    ∑ i : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ i - hB.eigenvalues₀ i)^2 ≤
      2 * (n : ℝ) * (n - 2) := by
  have hN : 3 ≤ Fintype.card (Fin n) := by simpa using hn
  have hAs : ∑ i, hA.eigenvalues₀ i = 0 := by rw [eigenvalues_sum A hA]; simp [Matrix.trace, hAz]
  have hBs : ∑ i, hB.eigenvalues₀ i = 0 := by rw [eigenvalues_sum B hB]; simp [Matrix.trace, hBz]
  have hAq : ∑ i, (hA.eigenvalues₀ i)^2 ≤
      (Fintype.card (Fin n) : ℝ) * ((Fintype.card (Fin n) : ℝ) - 1) := by
    rw [eigenvalues_sq_sum A hA, Fintype.card_fin]
    exact trace_sq_bound A hA hAz hAv
  have hBq : ∑ i, (hB.eigenvalues₀ i)^2 ≤
      (Fintype.card (Fin n) : ℝ) * ((Fintype.card (Fin n) : ℝ) - 1) := by
    rw [eigenvalues_sq_sum B hB, Fintype.card_fin]
    exact trace_sq_bound B hB hBz hBv
  have h := variation hN hA.eigenvalues₀ hB.eigenvalues₀ hA.eigenvalues₀_antitone
    hB.eigenvalues₀_antitone hAs hBs hAq hBq
  exact h.trans_eq (by rw [Fintype.card_fin])

end MO437715

/--
Sorted zero-sum spectra are nonnegative sums of centered step vectors. Their
dot product is at least the product of their Euclidean norms divided by
(n-1). Combining this with the trace-square estimates proves the bound.
-/
theorem OMA.solution : type_of% @OMA.S_mo_437715.main := by
  exact MO437715.spectral_bound
