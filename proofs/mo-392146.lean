import OMAStatements.S_mo_392146
import Mathlib

namespace W257

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

noncomputable def cof {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (i : Fin (m+1)) :
    Fin (m+1) → K :=
  fun j => (-1) ^ (i + j : ℕ) * (M.submatrix i.succAbove j.succAbove).det

theorem det_eq_dot {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (i : Fin (m+1)) :
    M.det = M i ⬝ᵥ cof M i := by
  rw [Matrix.det_succ_row M i]
  unfold dotProduct cof
  refine Finset.sum_congr rfl (fun j _ => by ring)

theorem cof_update {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (i : Fin (m+1))
    (v : Fin (m+1) → K) : cof (M.updateRow i v) i = cof M i := by
  funext j
  unfold cof
  congr 2
  ext a b
  simp [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne i a)]

theorem det_update {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) K) (i : Fin (m+1))
    (v : Fin (m+1) → K) : (M.updateRow i v).det = v ⬝ᵥ cof M i := by
  rw [det_eq_dot _ i, cof_update]
  simp

/-- kernel count of a nonzero functional -/
theorem ker_card {m : ℕ} (c : Fin m → K) (hc : c ≠ 0) :
    (Finset.univ.filter (fun v : Fin m → K => v ⬝ᵥ c = 0)).card * Fintype.card K =
      Fintype.card K ^ m := by
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  have key : ∀ (v : Fin m → K) (a : K), (v + Pi.single j a) ⬝ᵥ c = v ⬝ᵥ c + a * c j := by
    intro v a; rw [add_dotProduct, single_dotProduct]
  let e : (Fin m → K) ≃ {v : Fin m → K // v ⬝ᵥ c = 0} × K :=
    { toFun := fun v => (⟨v + Pi.single j (-(v ⬝ᵥ c) / c j), by
          rw [key]; field_simp; ring⟩, v ⬝ᵥ c)
      invFun := fun p => p.1.1 + Pi.single j (p.2 / c j)
      left_inv := by
        intro v
        simp only
        rw [add_assoc, ← Pi.single_add]
        have : -(v ⬝ᵥ c) / c j + v ⬝ᵥ c / c j = 0 := by ring
        rw [this, Pi.single_zero, add_zero]
      right_inv := by
        rintro ⟨⟨u, hu⟩, t⟩
        have h1 : (u + Pi.single j (t / c j)) ⬝ᵥ c = t := by
          rw [key, hu]; field_simp; ring
        ext
        · simp only
          rw [h1, add_assoc, ← Pi.single_add]
          have : t / c j + -t / c j = 0 := by ring
          rw [this, Pi.single_zero, add_zero]
        · exact h1 }
  have := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at this
  rw [this]

theorem ker_card_zero {m : ℕ} :
    (Finset.univ.filter (fun v : Fin m → K => v ⬝ᵥ (0 : Fin m → K) = 0)).card =
      Fintype.card K ^ m := by
  simp

/-- resampling one row -/
theorem resample {m : ℕ} (i : Fin m) (f : Matrix (Fin m) (Fin m) K → ℝ) :
    (Fintype.card K : ℝ) ^ m * ∑ M, f M = ∑ M : Matrix (Fin m) (Fin m) K, ∑ v : Fin m → K, f (M.updateRow i v) := by
  rw [← Fintype.sum_prod_type']
  have e : Function.Involutive (fun x : Matrix (Fin m) (Fin m) K × (Fin m → K) =>
      (x.1.updateRow i x.2, x.1 i)) := by
    rintro ⟨M, v⟩
    simp [Matrix.updateRow_self]
  have h : ∑ x : Matrix (Fin m) (Fin m) K × (Fin m → K), f (x.1.updateRow i x.2) =
      ∑ x, (fun y : Matrix (Fin m) (Fin m) K × (Fin m → K) => f y.1) (e.toPerm _ x) := rfl
  rw [h, Equiv.sum_comp e.toPerm (fun y : Matrix (Fin m) (Fin m) K × (Fin m → K) => f y.1)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]
  push_cast; rfl

end W257
namespace W257

theorem prod_ineq (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) (m : ℕ) (hm : 2 ≤ m) :
    (1 - x) * (1 - x^2) - (1 - x^2) * (x^3 - x^(m+1)) ≤
      ∏ k ∈ Finset.range m, (1 - x^(k+1)) := by
  induction m, hm using Nat.le_induction with
  | base => simp [Finset.prod_range_succ]
  | succ m hm ih =>
    rw [Finset.prod_range_succ]
    have hy0 : 0 ≤ x^(m+1) := pow_nonneg h0 _
    have hy1 : x^(m+1) ≤ x^3 := pow_le_pow_of_le_one h0 (by linarith) (by omega)
    have hx3 : x^3 ≤ x^2 := pow_le_pow_of_le_one h0 (by linarith) (by omega)
    have hx2 : x^2 ≤ x := by nlinarith
    have hB : 0 ≤ (1 - x) * (1 - x^2) - (1 - x^2) * (x^3 - x^(m+1)) := by
      have : (1 - x^2) * (x^3 - x^(m+1)) ≤ (1 - x^2) * x^3 := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
      nlinarith
    have hy2 : 0 ≤ 1 - x^(m+1) := by
      have : x^(m+1) ≤ 1 := pow_le_one₀ h0 (by linarith)
      linarith
    have key := mul_le_mul_of_nonneg_right ih hy2
    have e : x^(m+1+1) = x * x^(m+1) := by ring
    rw [e]
    have h12 : 0 ≤ 1 - x^2 := by nlinarith
    have h3y : 0 ≤ x^3 - x^(m+1) := by linarith
    nlinarith [mul_nonneg hy0 (mul_nonneg h12 h3y)]

theorem prod_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) (m : ℕ) :
    1 - x - x^2 ≤ ∏ k ∈ Finset.range m, (1 - x^(k+1)) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp; nlinarith
    · simp; nlinarith
  · refine le_trans ?_ (prod_ineq x h0 h1 m hm)
    have : 0 ≤ x^(m+1) := pow_nonneg h0 _
    have : 0 ≤ 1 - x^2 := by nlinarith
    nlinarith [mul_nonneg this (pow_nonneg h0 (m+1)), pow_nonneg h0 5]

theorem G_eq (Q : ℝ) (hQ : Q ≠ 0) (m : ℕ) :
    ∏ i ∈ Finset.range m, (Q^m - Q^i) = Q^(m*m) * ∏ k ∈ Finset.range m, (1 - (1/Q)^(k+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ', Finset.prod_range_succ]
    have : ∀ i ∈ Finset.range m, Q^(m+1) - Q^(i+1) = Q * (Q^m - Q^i) := by
      intro i _; ring
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, ih, Finset.prod_const,
      Finset.card_range]
    have h2 : (1/Q)^(m+1) * Q^(m+1) = 1 := by rw [← mul_pow]; field_simp; simp
    have : Q^((m+1)*(m+1)) = Q^m * Q^(m*m) * Q^(m+1) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [this]
    have h3 : (Q^(m+1) - Q^0) = Q^(m+1) * (1 - (1/Q)^(m+1)) := by
      rw [mul_sub, mul_one, mul_comm, h2]; simp
    rw [h3]; ring

end W257
namespace W257

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem cardM (a : ℕ) : Fintype.card (Matrix (Fin a) (Fin a) K) = Fintype.card K ^ (a*a) := by
  show Fintype.card (Fin a → Fin a → K) = _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]

theorem kc_eq {m : ℕ} (c : Fin m → K) :
    (Fintype.card K : ℝ) * ∑ v : Fin m → K, (if v ⬝ᵥ c = 0 then (1:ℝ) else 0) =
      (Fintype.card K : ℝ)^m + ((Fintype.card K : ℝ) - 1) * (Fintype.card K : ℝ)^m *
        (if c = 0 then 1 else 0) := by
  rw [Finset.sum_boole]
  by_cases hc : c = 0
  · subst hc
    rw [ker_card_zero]; simp; ring
  · have := ker_card c hc
    rw [if_neg hc]
    have h2 : ((Finset.univ.filter (fun v : Fin m → K => v ⬝ᵥ c = 0)).card : ℝ) *
        (Fintype.card K : ℝ) = (Fintype.card K : ℝ)^m := by exact_mod_cast this
    linarith

theorem ident {m : ℕ} (i : Fin (m+1)) :
    (Fintype.card K : ℝ) * ∑ M : Matrix (Fin (m+1)) (Fin (m+1)) K,
        (if M.det = 0 then (1:ℝ) else 0) =
      (Fintype.card K : ℝ)^((m+1)*(m+1)) + ((Fintype.card K : ℝ) - 1) *
        ∑ M : Matrix (Fin (m+1)) (Fin (m+1)) K, (if cof M i = 0 then (1:ℝ) else 0) := by
  have hq : (0:ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr := resample i (fun M : Matrix (Fin (m+1)) (Fin (m+1)) K =>
    if M.det = 0 then (1:ℝ) else 0)
  simp only [det_update] at hr
  have h2 : ∀ M : Matrix (Fin (m+1)) (Fin (m+1)) K,
      (Fintype.card K : ℝ) * ∑ v : Fin (m+1) → K, (if v ⬝ᵥ cof M i = 0 then (1:ℝ) else 0) =
      (Fintype.card K : ℝ)^(m+1) + ((Fintype.card K : ℝ) - 1) * (Fintype.card K : ℝ)^(m+1) *
        (if cof M i = 0 then 1 else 0) := fun M => kc_eq _
  have h4 : (Fintype.card K : ℝ) * ∑ M : Matrix (Fin (m+1)) (Fin (m+1)) K,
      ∑ v : Fin (m+1) → K, (if v ⬝ᵥ cof M i = 0 then (1:ℝ) else 0) =
      (Fintype.card K : ℝ)^((m+1)*(m+1)) * (Fintype.card K : ℝ)^(m+1) +
       ((Fintype.card K : ℝ) - 1) * (Fintype.card K : ℝ)^(m+1) *
        ∑ M : Matrix (Fin (m+1)) (Fin (m+1)) K, (if cof M i = 0 then (1:ℝ) else 0) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun M _ => h2 M), Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, cardM, nsmul_eq_mul]
    push_cast; ring
  rw [← hr] at h4
  have hpos : (0:ℝ) < (Fintype.card K : ℝ)^(m+1) := pow_pos hq _
  apply mul_left_cancel₀ hpos.ne'
  linear_combination h4

theorem units_card {m : ℕ} :
    (Finset.univ.filter (fun M : Matrix (Fin m) (Fin m) K => M.det ≠ 0)).card =
      Nat.card (GL (Fin m) K) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_congr
  exact
    { toFun := fun u => ⟨u.1, by
        have := (Matrix.isUnit_iff_isUnit_det (u.1 : Matrix (Fin m) (Fin m) K)).mp u.isUnit
        exact this.ne_zero⟩
      invFun := fun M => ((Matrix.isUnit_iff_isUnit_det M.1).mpr (isUnit_iff_ne_zero.mpr M.2)).unit
      left_inv := by intro u; ext : 1; simp
      right_inv := by intro M; ext : 1; simp }

theorem Z0_le {m : ℕ} (hq2 : 2 ≤ Fintype.card K) :
    ∑ M : Matrix (Fin m) (Fin m) K, (if M.det = 0 then (1:ℝ) else 0) ≤
      (Fintype.card K : ℝ)^(m*m) * (1/(Fintype.card K : ℝ) + (1/(Fintype.card K : ℝ))^2) := by
  set q : ℝ := (Fintype.card K : ℝ) with hqdef
  have hq : (2:ℝ) ≤ q := by rw [hqdef]; exact_mod_cast hq2
  have hsplit : ∑ M : Matrix (Fin m) (Fin m) K, (if M.det = 0 then (1:ℝ) else 0) =
      q^(m*m) - ((Finset.univ.filter (fun M : Matrix (Fin m) (Fin m) K => M.det ≠ 0)).card : ℝ) := by
    rw [Finset.sum_boole]
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Matrix (Fin m) (Fin m) K))) (fun M => M.det = 0)
    rw [Finset.card_univ, cardM] at this
    have h' : ((Finset.univ.filter (fun M : Matrix (Fin m) (Fin m) K => M.det = 0)).card : ℝ) +
        ((Finset.univ.filter (fun M : Matrix (Fin m) (Fin m) K => ¬ M.det = 0)).card : ℝ) =
        q^(m*m) := by rw [hqdef]; exact_mod_cast this
    simp only [ne_eq]
    linarith
  rw [hsplit, units_card, Matrix.card_GL_field]
  rw [Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i => ((Fintype.card K ^ m - Fintype.card K ^ i : ℕ) : ℝ))]
  have hc : ∀ i ∈ Finset.range m, ((Fintype.card K ^ m - Fintype.card K ^ i : ℕ) : ℝ) = q^m - q^i := by
    intro i hi
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hi).le)]
    push_cast; rfl
  rw [Finset.prod_congr rfl hc, G_eq q (by linarith) m]
  have hx0 : (0:ℝ) ≤ 1/q := by positivity
  have hx1 : 1/q ≤ 1/2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have := prod_ge (1/q) hx0 hx1 m
  have hpos : (0:ℝ) ≤ q^(m*m) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hpos]

end W257
namespace W257

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def selG {m : ℕ} (D : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) (x : Fin m → Bool) :
    Matrix (Fin m) (Fin m) K :=
  fun i j => D.1 i j + if x i then D.2 i j else 0

theorem pushM {m : ℕ} (x : Fin m → Bool) (f : Matrix (Fin m) (Fin m) K → ℝ) :
    ∑ D : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K, f (selG D x) =
      (Fintype.card K : ℝ)^(m*m) * ∑ M, f M := by
  let e : (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) ≃
      (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) :=
    { toFun := fun D => (selG D x, D.2)
      invFun := fun D => (fun i j => D.1 i j - if x i then D.2 i j else 0, D.2)
      left_inv := by intro D; ext <;> simp [selG]
      right_inv := by intro D; ext <;> simp [selG] }
  have h : ∑ D : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K, f (selG D x) =
      ∑ D, (fun E : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K => f E.1) (e D) := rfl
  rw [h, Equiv.sum_comp e (fun E : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K => f E.1),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, cardM, nsmul_eq_mul]
  rw [Finset.mul_sum]; push_cast; rfl

theorem pairB {m : ℕ} (x y : Fin (m+1) → Bool) (i : Fin (m+1)) (hx : x i = false)
    (hy : y i = true) :
    ∑ D : Matrix (Fin (m+1)) (Fin (m+1)) K × Matrix (Fin (m+1)) (Fin (m+1)) K,
      ((if (selG D x).det = 0 then (1:ℝ) else 0) * (if (selG D y).det = 0 then (1:ℝ) else 0)) ≤
    (1 / (Fintype.card K : ℝ)) * ∑ D : Matrix (Fin (m+1)) (Fin (m+1)) K × Matrix (Fin (m+1)) (Fin (m+1)) K,
        (if (selG D x).det = 0 then (1:ℝ) else 0) +
      ∑ D : Matrix (Fin (m+1)) (Fin (m+1)) K × Matrix (Fin (m+1)) (Fin (m+1)) K,
        (if cof (selG D y) i = 0 then (1:ℝ) else 0) := by
  have hq : (0:ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq1 : (1:ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro A _
  have hpos : (0:ℝ) < (Fintype.card K : ℝ)^(m+1) := pow_pos hq _
  rw [← mul_le_mul_iff_of_pos_left hpos]
  rw [resample i (fun B => (if (selG (A, B) x).det = 0 then (1:ℝ) else 0) *
    (if (selG (A, B) y).det = 0 then (1:ℝ) else 0))]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro B _
  have hsx : ∀ v, selG (A, B.updateRow i v) x = selG (A, B) x := by
    intro v; ext a b
    by_cases ha : a = i
    · subst ha; simp [selG, hx]
    · simp [selG, Matrix.updateRow_ne ha]
  have hsy : ∀ v, selG (A, B.updateRow i v) y = (selG (A, B) y).updateRow i (A i + v) := by
    intro v; ext a b
    by_cases ha : a = i
    · subst ha; simp [selG, hy]
    · simp [selG, Matrix.updateRow_ne ha]
  simp only [hsx, hsy, det_update]
  rw [← Finset.mul_sum]
  have hshift : ∑ v : Fin (m+1) → K, (if (A i + v) ⬝ᵥ cof (selG (A, B) y) i = 0 then (1:ℝ) else 0) =
      ∑ v : Fin (m+1) → K, (if v ⬝ᵥ cof (selG (A, B) y) i = 0 then (1:ℝ) else 0) :=
    Equiv.sum_comp (Equiv.addLeft (A i)) (fun v => if v ⬝ᵥ cof (selG (A, B) y) i = 0 then (1:ℝ) else 0)
  rw [hshift]
  have hk := kc_eq (cof (selG (A, B) y) i)
  set k := ∑ v : Fin (m+1) → K, (if v ⬝ᵥ cof (selG (A, B) y) i = 0 then (1:ℝ) else 0)
  set ex := (if (selG (A, B) x).det = 0 then (1:ℝ) else 0)
  set cy := (if cof (selG (A, B) y) i = 0 then (1:ℝ) else 0)
  have hex : 0 ≤ ex ∧ ex ≤ 1 := by simp only [ex]; split_ifs <;> norm_num
  have hcy : 0 ≤ cy := by simp only [cy]; split_ifs <;> norm_num
  set q := (Fintype.card K : ℝ)
  set Q := q^(m+1)
  -- q * k = Q + (q-1) Q cy, so k ≤ Q/q + Q cy
  have hk2 : k ≤ Q * (1/q) + Q * cy := by
    have : q * k ≤ q * (Q * (1/q) + Q * cy) := by
      have e1 : q * (Q * (1/q) + Q * cy) = Q + q * Q * cy := by field_simp
      rw [hk, e1]
      nlinarith [mul_nonneg hpos.le hcy]
    exact le_of_mul_le_mul_left this hq
  have := mul_le_mul_of_nonneg_left hk2 hex.1
  calc ex * k ≤ ex * (Q * (1/q) + Q * cy) := this
    _ ≤ Q * (1/q * ex + cy) := by nlinarith [mul_nonneg hpos.le hcy]

end W257
namespace W257

theorem final (p n : ℕ) [Fact p.Prime] (S : Finset (Fin (n+1) → Bool)) (hS : S.card = p)
    (U : (Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p) × Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p)) → ℝ)
    (hU1 : ∀ D, U D ≤ 1) (hU0 : ∀ D, 0 ≤ U D)
    (hU : ∀ D, (∃ x ∈ S, (selG D x).det = 0) → U D = 1) :
    (1/3 : ℝ) * (Fintype.card (ZMod p) : ℝ)^((n+1)*(n+1)) * (Fintype.card (ZMod p) : ℝ)^((n+1)*(n+1))
      ≤ ∑ D, U D := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  set q : ℝ := (Fintype.card (ZMod p) : ℝ) with hqdef
  have hq : q = p := by rw [hqdef, hcard]
  have hq2 : (2:ℝ) ≤ q := by rw [hq]; exact_mod_cast hp2
  set N1 : ℝ := q^((n+1)*(n+1)) with hN1
  have hN1pos : 0 < N1 := by positivity
  let ind : (Fin (n+1) → Bool) → (Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p) ×
      Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p)) → ℝ :=
    fun x D => if (selG D x).det = 0 then 1 else 0
  set Z0 := ∑ M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p), (if M.det = 0 then (1:ℝ) else 0)
  have ha : ∀ x, ∑ D, ind x D = N1 * Z0 := fun x =>
    pushM x (fun M => if M.det = 0 then (1:ℝ) else 0)
  have hC : ∀ i : Fin (n+1), ∀ y, ∑ D : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p) ×
      Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p), (if cof (selG D y) i = 0 then (1:ℝ) else 0) ≤
      N1 * (N1 / (q * (q - 1))) := by
    intro i y
    rw [pushM y (fun M => if cof M i = 0 then (1:ℝ) else 0)]
    apply mul_le_mul_of_nonneg_left _ hN1pos.le
    have h1 := ident (K := ZMod p) (m := n) i
    have h2 := Z0_le (K := ZMod p) (m := n+1) (by rw [hcard]; exact hp2)
    rw [le_div_iff₀ (by nlinarith)]
    have h3 : q * Z0 ≤ N1 * (1 + 1/q) := by
      have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ q by linarith)
      calc q * Z0 ≤ q * (N1 * (1/q + (1/q)^2)) := this
        _ = N1 * (1 + 1/q) := by field_simp
    have h4 : (q - 1) * ∑ M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p),
        (if cof M i = 0 then (1:ℝ) else 0) ≤ N1 / q := by
      have : N1 * (1 + 1/q) = N1 + N1/q := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ q by linarith)
    calc (∑ M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p), (if cof M i = 0 then (1:ℝ) else 0)) *
          (q * (q - 1)) = q * ((q - 1) * ∑ M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p),
          (if cof M i = 0 then (1:ℝ) else 0)) := by ring
      _ ≤ q * (N1 / q) := this
      _ = N1 := by field_simp
  have hZ0 : N1 / q ≤ Z0 := by
    have h1 := ident (K := ZMod p) (m := n) 0
    have hnn : 0 ≤ ∑ M : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p), (if cof M 0 = 0 then (1:ℝ) else 0) :=
      Finset.sum_nonneg (fun M _ => by split_ifs <;> norm_num)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- pair bound
  have hpair : ∀ x y, x ≠ y → ∑ D, ind x D * ind y D ≤ (1/q) * (N1 * Z0) + N1 * (N1 / (q * (q-1))) := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    cases hxi : x i
    · have hyi : y i = true := by rw [hxi] at hi; cases h : y i <;> simp_all
      have := pairB (K := ZMod p) x y i hxi hyi
      rw [← ha x]
      exact this.trans (add_le_add le_rfl (hC i y))
    · have hyi : y i = false := by rw [hxi] at hi; cases h : y i <;> simp_all
      have := pairB (K := ZMod p) y x i hyi hxi
      have hs : ∑ D, ind x D * ind y D = ∑ D, ind y D * ind x D :=
        Finset.sum_congr rfl (fun D _ => mul_comm _ _)
      rw [hs, ← ha y]
      exact this.trans (add_le_add le_rfl (hC i x))
  set a := N1 * Z0 with ha_def
  set b := (1/q) * a + N1 * (N1 / (q * (q-1)))
  let Z := fun D => ∑ x ∈ S, ind x D
  have hind01 : ∀ x D, 0 ≤ ind x D ∧ ind x D ≤ 1 := by
    intro x D; simp only [ind]; split_ifs <;> norm_num
  have hZU : ∀ D, Z D = Z D * U D := by
    intro D
    by_cases h : ∃ x ∈ S, (selG D x).det = 0
    · rw [hU D h, mul_one]
    · push Not at h
      have : Z D = 0 := Finset.sum_eq_zero (fun x hx => by simp only [ind, if_neg (h x hx)])
      rw [this, zero_mul]
  have hsumZ : ∑ D, Z D = p * a := by
    simp only [Z]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun x _ => ha x), Finset.sum_const, hS,
      nsmul_eq_mul]
  have hsumZ2 : ∑ D, Z D ^ 2 ≤ p * a + p * (p - 1) * b := by
    have e : ∀ D, Z D ^ 2 = ∑ x ∈ S, ∑ y ∈ S, ind x D * ind y D := by
      intro D; simp only [Z]; rw [sq, Finset.sum_mul_sum]
    simp only [e]
    rw [Finset.sum_comm]
    have : ∀ x ∈ S, ∑ D, ∑ y ∈ S, ind x D * ind y D ≤ a + (p - 1) * b := by
      intro x hx
      rw [Finset.sum_comm, ← Finset.add_sum_erase S _ hx]
      have hdiag : ∑ D, ind x D * ind x D = a := by
        rw [← ha x]; refine Finset.sum_congr rfl (fun D _ => ?_)
        simp only [ind]; split_ifs <;> norm_num
      rw [hdiag]
      have hoff : ∑ y ∈ S.erase x, ∑ D, ind x D * ind y D ≤ ∑ y ∈ S.erase x, b :=
        Finset.sum_le_sum (fun y hy => hpair x y (Finset.ne_of_mem_erase hy).symm)
      rw [Finset.sum_const, Finset.card_erase_of_mem hx, hS, nsmul_eq_mul] at hoff
      have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this] at hoff
      linarith
    calc ∑ x ∈ S, ∑ D, ∑ y ∈ S, ind x D * ind y D ≤ ∑ x ∈ S, (a + (p - 1) * b) :=
          Finset.sum_le_sum this
      _ = p * a + p * (p - 1) * b := by rw [Finset.sum_const, hS, nsmul_eq_mul]; ring
  -- Cauchy-Schwarz
  have hCS : (∑ D, Z D) ^ 2 ≤ (∑ D, U D) * ∑ D, Z D ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Z U
    have e1 : ∑ D, Z D * U D = ∑ D, Z D := Finset.sum_congr rfl (fun D _ => (hZU D).symm)
    have e2 : ∑ D, U D ^ 2 ≤ ∑ D, U D := Finset.sum_le_sum (fun D _ => by nlinarith [hU1 D, hU0 D])
    rw [e1] at h
    have hz2 : 0 ≤ ∑ D, Z D ^ 2 := Finset.sum_nonneg (fun D _ => sq_nonneg _)
    nlinarith
  -- arithmetic
  have hpq : (p:ℝ) = q := hq.symm
  rw [hsumZ] at hCS
  have hUnn : 0 ≤ ∑ D, U D := Finset.sum_nonneg (fun D _ => hU0 D)
  have hb : p * (p - 1) * b = (p - 1) * a + N1 * N1 := by
    have : q - 1 ≠ 0 := by linarith
    have hq0 : q ≠ 0 := by linarith
    simp only [b]; rw [hpq]; field_simp
  rw [hb] at hsumZ2
  have hT : N1 * N1 ≤ q * a := by
    rw [ha_def]; have := mul_le_mul_of_nonneg_left hZ0 hN1pos.le
    calc N1 * N1 = q * (N1 * (N1 / q)) := by field_simp
      _ ≤ q * (N1 * Z0) := mul_le_mul_of_nonneg_left this (by linarith)
  rw [hpq] at hCS hsumZ2
  have hapos : 0 ≤ a := by nlinarith
  -- (q a)^2 ≤ U * ((2q-1) a + N1^2), and q a ≥ N1^2 =: T
  have key : (q * a) ^ 2 ≤ (∑ D, U D) * (q * a + ((q - 1) * a + N1 * N1)) :=
    hCS.trans (mul_le_mul_of_nonneg_left hsumZ2 hUnn)
  by_contra hlt
  push Not at hlt
  have hT0 : 0 < N1 * N1 := by positivity
  have h3 : 3 * (∑ D, U D) < N1 * N1 := by linarith
  have h4 : (∑ D, U D) * (q * a + ((q - 1) * a + N1 * N1)) ≤ (∑ D, U D) * (2 * (q * a) + N1 * N1) := by
    apply mul_le_mul_of_nonneg_left _ hUnn; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (le_of_lt h3) (show 0 ≤ 2 * (q*a) + N1*N1 by positivity)]

end W257

theorem OMA.solution : type_of% @OMA.S_mo_392146.main := by
  intro p n _ hp
  refine ⟨?_, ?_⟩
  · obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (n+1) → Bool)))
      (n := p) (by simpa using hp)
    exact ⟨t, ht⟩
  · intro S hS
    unfold OMA.S_mo_392146.success
    have hcI : (Fintype.card (OMA.S_mo_392146.Input p n) : ℝ) =
        (Fintype.card (ZMod p) : ℝ)^((n+1)*(n+1)) * (Fintype.card (ZMod p) : ℝ)^((n+1)*(n+1)) := by
      rw [Fintype.card_prod, W257.cardM]; push_cast; ring
    rw [hcI, le_div_iff₀ (by positivity)]
    have := W257.final p n S hS
      (fun D => if ∃ x ∈ S, (OMA.S_mo_392146.selected D x).det = 0 then (1:ℝ) else 0)
      (fun D => by split_ifs <;> norm_num) (fun D => by split_ifs <;> norm_num)
      (fun D h => if_pos h)
    linarith
