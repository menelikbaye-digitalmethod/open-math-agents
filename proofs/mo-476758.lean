import OMAStatements.S_mo_476758
import Mathlib

noncomputable section

namespace MO476758

abbrev H : Type := lp (fun _ : ℕ => ℝ) 2

lemma two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

lemma memB {f : ℕ → ℝ} (C : ℝ) (hf : ∀ i, |f i| ≤ C * (1/2 : ℝ) ^ i) : Memℓp f 2 := by
  apply memℓp_gen
  rw [two_toReal]
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left (C ^ 2))
  rw [Real.rpow_two, Real.norm_eq_abs]
  have h0 : 0 ≤ |f i| := abs_nonneg _
  have := pow_le_pow_left₀ h0 (hf i) 2
  calc |f i| ^ 2 ≤ (C * (1/2:ℝ)^i) ^ 2 := this
    _ = C ^ 2 * (1/4) ^ i := by rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num

lemma normB (f : H) (C : ℝ) (M : ℕ) (hf : ∀ i, |f i| ≤ C * (1/2 : ℝ) ^ i)
    (h0 : ∀ i < M, f i = 0) : ‖f‖ ≤ Real.sqrt (2 * C ^ 2 * (1/2 : ℝ) ^ M) := by
  apply lp.norm_le_of_forall_sum_le (by rw [two_toReal]; norm_num) (Real.sqrt_nonneg _)
  intro s
  rw [two_toReal, Real.rpow_two, Real.sq_sqrt (by positivity)]
  calc ∑ i ∈ s, ‖f i‖ ^ (2:ℝ) ≤ ∑ i ∈ s, C ^ 2 * (1/2:ℝ) ^ M * (1/2 : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.rpow_two, Real.norm_eq_abs]
        by_cases hi : i < M
        · rw [h0 i hi]; simp; positivity
        · have h1 := pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
          have h2 : (1/2:ℝ) ^ i ≤ (1/2) ^ M :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          calc |f i| ^ 2 ≤ (C * (1/2:ℝ)^i) ^ 2 := h1
            _ = C ^ 2 * (1/2:ℝ) ^ i * (1/2) ^ i := by ring
            _ ≤ C ^ 2 * (1/2:ℝ) ^ M * (1/2) ^ i := by gcongr
    _ = C ^ 2 * (1/2:ℝ) ^ M * ∑ i ∈ s, (1/2 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ C ^ 2 * (1/2:ℝ) ^ M * 2 := by
        gcongr
        exact (summable_geometric_two.sum_le_tsum s (fun i _ => by positivity)).trans_eq
          tsum_geometric_two
    _ = 2 * C ^ 2 * (1/2 : ℝ) ^ M := by ring

/-! The shift `(S a)_k = 2 a_{k+1}`. -/

lemma memShift (a : H) : Memℓp (fun k => 2 * a (k + 1)) 2 := by
  apply memℓp_gen
  have h := (lp.memℓp a).summable (by rw [two_toReal]; norm_num : 0 < (2:ENNReal).toReal)
  rw [two_toReal] at h ⊢
  have h2 := ((summable_nat_add_iff 1).mpr h).mul_left (4 : ℝ)
  refine h2.congr (fun k => ?_)
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
  norm_num

def Slin : H →ₗ[ℝ] H where
  toFun a := ⟨fun k => 2 * a (k + 1), memShift a⟩
  map_add' a b := by
    ext k
    show 2 * (a + b) (k + 1) = 2 * a (k + 1) + 2 * b (k + 1)
    rw [lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c a := by
    ext k
    show 2 * (c • a) (k + 1) = c • (2 * a (k + 1))
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

lemma Slin_bound (a : H) : ‖Slin a‖ ≤ 2 * ‖a‖ := by
  apply lp.norm_le_of_forall_sum_le (by rw [two_toReal]; norm_num) (by positivity)
  intro s
  rw [two_toReal]
  simp only [Real.rpow_two]
  have := lp.sum_rpow_le_norm_rpow (by rw [two_toReal]; norm_num : 0 < (2:ENNReal).toReal) a
    (s.map ⟨(· + 1), add_left_injective 1⟩)
  rw [two_toReal, Finset.sum_map] at this
  simp only [Real.rpow_two, Function.Embedding.coeFn_mk] at this
  have e : ∀ i, ‖(Slin a) i‖ ^ 2 = 4 * ‖a (i + 1)‖ ^ 2 := by
    intro i
    show ‖2 * a (i + 1)‖ ^ 2 = _
    rw [norm_mul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; norm_num
  simp only [e, ← Finset.mul_sum]
  nlinarith

def S : H →L[ℝ] H := Slin.mkContinuous 2 Slin_bound

lemma S_apply (a : H) (k : ℕ) : S a k = 2 * a (k + 1) := rfl

lemma iterS (m : ℕ) (a : H) (k : ℕ) : ((⇑S)^[m] a) k = 2 ^ m * a (k + m) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, S_apply, pow_succ]
    rw [show k + m + 1 = k + (m + 1) by ring]
    ring

lemma S_surj : Function.Surjective S := by
  intro b
  refine ⟨⟨fun k => if k = 0 then 0 else b (k - 1) / 2, ?_⟩, ?_⟩
  · apply memℓp_gen
    have h := (lp.memℓp b).summable (by rw [two_toReal]; norm_num : 0 < (2:ENNReal).toReal)
    rw [two_toReal] at h ⊢
    apply (summable_nat_add_iff 1).mp
    refine (h.mul_left (1/4 : ℝ)).congr (fun k => ?_)
    simp only [Real.rpow_two, Real.norm_eq_abs]
    simp
    rw [div_pow]; ring
  · ext k
    rw [S_apply]
    show 2 * (if k + 1 = 0 then 0 else b (k + 1 - 1) / 2) = b k
    simp; ring

/-- The unit vectors. -/
def e (i : ℕ) : H := lp.single (E := fun _ : ℕ => ℝ) 2 i 1

lemma e_apply (i k : ℕ) : e i k = if k = i then 1 else 0 := by
  simp [e, Pi.single_apply]

lemma norm_e (i : ℕ) : ‖e i‖ = 1 := by
  rw [e, lp.norm_single (by norm_num), norm_one]

lemma S_norm : 1 < ‖S‖ := by
  have h1 : ‖S (e 1)‖ ≤ ‖S‖ * ‖e 1‖ := S.le_opNorm _
  rw [norm_e, mul_one] at h1
  have h2 := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (S (e 1)) 0
  rw [S_apply, e_apply] at h2
  norm_num at h2
  linarith

/-! Periodic vectors. In the weighted picture, `Pv p j` is the indicator of `j + pℕ`. -/

def Pf (p j : ℕ) (i : ℕ) : ℝ := if i % p = j then (1/2 : ℝ) ^ i else 0

lemma Pf_nonneg (p j i : ℕ) : 0 ≤ Pf p j i := by
  unfold Pf; split_ifs <;> positivity

lemma Pf_le (p j i : ℕ) : Pf p j i ≤ (1/2 : ℝ) ^ i := by
  unfold Pf; split_ifs <;> first | exact le_rfl | positivity

lemma Pf_abs (p j i : ℕ) : |Pf p j i| ≤ 1 * (1/2 : ℝ) ^ i := by
  rw [abs_of_nonneg (Pf_nonneg p j i), one_mul]; exact Pf_le p j i

lemma Pf_per (p j i : ℕ) : 2 ^ p * Pf p j (i + p) = Pf p j i := by
  unfold Pf
  rw [Nat.add_mod_right]
  split_ifs
  · rw [pow_add, ← mul_assoc, mul_comm _ ((1/2:ℝ) ^ i), mul_assoc, ← mul_pow]; norm_num
  · simp

def Pv (p j : ℕ) : H := ⟨Pf p j, memB 1 (Pf_abs p j)⟩

lemma Pv_apply (p j i : ℕ) : Pv p j i = Pf p j i := rfl

def Yv (p j : ℕ) : H := if j = 2 then Pv p 2 + Pv p 0 else Pv p j

lemma Yv_apply (p j i : ℕ) : Yv p j i = Pf p j i + (if j = 2 then Pf p 0 i else 0) := by
  unfold Yv
  split_ifs with h
  · subst h; rfl
  · simp [Pv_apply]

def J (n : ℕ) : ℕ :=
  if (Nat.unpair n).1 + 1 < n + 1 ∧ n ≠ 3 then (Nat.unpair n).1 + 1 else 1 % (n + 1)

lemma J_lt (n : ℕ) : J n < n + 1 := by
  unfold J; split_ifs with h
  · exact h.1
  · exact Nat.mod_lt _ (by omega)

lemma J_pos (n : ℕ) (h : 1 ≤ n) : 1 ≤ J n := by
  unfold J; split_ifs with h'
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)]

lemma J_ne (n : ℕ) (h : J n = 2) : n ≠ 3 := by
  unfold J at h; split_ifs at h with h'
  · exact h'.2
  · have := Nat.mod_le 1 (n + 1); omega

lemma J_zero : J 0 = 0 := by decide

/-- The counterexample family. -/
def v (n : ℕ) : H := Yv (n + 1) (J n)

lemma v_fix (n : ℕ) : (⇑S)^[n + 1] (v n) = v n := by
  ext i
  rw [iterS, v, Yv_apply, Yv_apply, mul_add, Pf_per]
  split_ifs
  · rw [Pf_per]
  · simp

def phi : H →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0 - (4:ℝ) • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 2

lemma phi_apply (a : H) : phi a = a 0 - 4 * a 2 := rfl

lemma phi_v (n : ℕ) : phi (v n) = 0 := by
  rw [phi_apply, v, Yv_apply, Yv_apply]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · rw [J_zero]; simp [Pf]; norm_num
    · have : J 1 = 1 := by decide
      rw [this]; simp [Pf]
  · have h1 := J_lt n
    have h2 := J_pos n (by omega)
    have h0 : 0 % (n + 1) = 0 := Nat.zero_mod _
    have h3 : 2 % (n + 1) = 2 := Nat.mod_eq_of_lt (by omega)
    unfold Pf
    rw [h0, h3]
    by_cases hj : J n = 2
    · rw [hj]; norm_num
    · rw [if_neg (by omega), if_neg (Ne.symm hj), if_neg hj]; norm_num

/-! Independence through a discrete Fourier coefficient. -/

def zeta (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

lemma zeta_prim (p : ℕ) (hp : p ≠ 0) : IsPrimitiveRoot (zeta p) p :=
  Complex.isPrimitiveRoot_exp p hp

def Lam (p : ℕ) : H →ₗ[ℝ] ℂ where
  toFun a := ∑ i ∈ Finset.range p, (2:ℂ) ^ i * (a i : ℂ) * zeta p ^ i
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lp.coeFn_add, Pi.add_apply]; push_cast; ring
  map_smul' c a := by
    rw [RingHom.id_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma Lam_apply (p : ℕ) (a : H) :
    Lam p a = ∑ i ∈ Finset.range p, (2:ℂ) ^ i * (a i : ℂ) * zeta p ^ i := rfl

lemma Lam_S (p : ℕ) (hp : 0 < p) (a : H) (ha : (⇑S)^[p] a = a) :
    Lam p (S a) = (zeta p)⁻¹ * Lam p a := by
  have hz : zeta p ^ p = 1 := (zeta_prim p hp.ne').pow_eq_one
  have hz0 : zeta p ≠ 0 := (zeta_prim p hp.ne').ne_zero hp.ne'
  have h0 : (a 0 : ℂ) = 2 ^ p * a p := by
    have := congrArg (fun x : H => x 0) ha
    simp only [iterS, zero_add] at this
    rw [← this]; push_cast; ring
  set f : ℕ → ℂ := fun i => (2:ℂ) ^ i * (a i : ℂ) * zeta p ^ i with hf
  have e1 := Finset.sum_range_succ f p
  have e2 := Finset.sum_range_succ' f p
  have hfp : f p = f 0 := by simp only [hf, hz, h0]; ring
  have key : zeta p * Lam p (S a) = ∑ i ∈ Finset.range p, f (i + 1) := by
    rw [Lam_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S_apply]; simp only [hf]; push_cast; ring
  have : zeta p * Lam p (S a) = Lam p a := by
    rw [key, Lam_apply]
    show _ = ∑ i ∈ Finset.range p, f i
    linear_combination e1 - e2 + hfp
  rw [← this, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]

lemma Lam_aeval (p : ℕ) (hp : 0 < p) (R : Polynomial ℝ) :
    ∀ a : H, (⇑S)^[p] a = a →
      Lam p (Polynomial.aeval S R a) = Polynomial.aeval (zeta p)⁻¹ R * Lam p a := by
  induction R using Polynomial.induction_on with
  | C c =>
    intro a _
    rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self, map_smul,
      Complex.real_smul]
    simp
  | add P Q hP hQ =>
    intro a ha
    rw [map_add, map_add, add_apply, map_add, hP a ha, hQ a ha, add_mul]
  | monomial k c ih =>
    intro a ha
    have hSa : (⇑S)^[p] (S a) = S a := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', ha]
    rw [pow_succ, ← mul_assoc,
      map_mul (Polynomial.aeval S) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
      map_mul (Polynomial.aeval (zeta p)⁻¹) (Polynomial.C c * Polynomial.X ^ k) Polynomial.X,
      Polynomial.aeval_X, Polynomial.aeval_X, mul_apply_eq_comp, ih (S a) hSa, Lam_S p hp a ha]
    ring

def Q (n : ℕ) : Polynomial ℝ := ∏ d ∈ Finset.range n, (Polynomial.X ^ (d + 1) - 1)

lemma Q_kill (n j : ℕ) (hj : j < n) : Polynomial.aeval S (Q n) (v j) = 0 := by
  have hm : j ∈ Finset.range n := Finset.mem_range.mpr hj
  rw [Q, ← Finset.prod_erase_mul _ _ hm, map_mul, mul_apply_eq_comp]
  have : Polynomial.aeval S (Polynomial.X ^ (j + 1) - 1 : Polynomial ℝ) (v j) = 0 := by
    rw [map_sub, map_pow, map_one, Polynomial.aeval_X, sub_apply,
      one_apply_eq_self, FunLike.coe_pow_eq_iterate, v_fix, sub_self]
  rw [this, map_zero]

lemma Lam_P (p j : ℕ) (hj : j < p) : Lam p (Pv p j) = zeta p ^ j := by
  rw [Lam_apply, Finset.sum_eq_single j]
  · rw [Pv_apply, Pf, if_pos (Nat.mod_eq_of_lt hj)]
    push_cast
    rw [← mul_pow]; norm_num
  · intro b hb hbj
    rw [Pv_apply, Pf, if_neg (by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]; exact hbj)]
    simp
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

lemma Lam_v (n : ℕ) : Lam (n + 1) (v n) ≠ 0 := by
  have hp := zeta_prim (n + 1) (by omega)
  have hz0 : zeta (n + 1) ≠ 0 := hp.ne_zero (by omega)
  have hlt := J_lt n
  rw [v, Yv]
  split_ifs with hj
  · rw [map_add, Lam_P _ _ (by omega), Lam_P _ _ (by omega), pow_zero]
    intro h
    have h2 : zeta (n + 1) ^ 4 = 1 := by
      have : zeta (n + 1) ^ 2 = -1 := by linear_combination h
      rw [show 4 = 2 * 2 by rfl, pow_mul, this]; norm_num
    have hd := hp.dvd_of_pow_eq_one 4 h2
    have hn3 := J_ne n hj
    have : n + 1 ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    have hn2 : n = 2 := by omega
    subst hn2
    norm_num at hd
  · rw [Lam_P _ _ hlt]; exact pow_ne_zero _ hz0

def F (n : ℕ) : H →ₗ[ℝ] ℂ :=
  (Lam (n + 1)).comp ((Polynomial.aeval S (Q n) : H →L[ℝ] H) : H →ₗ[ℝ] H)

lemma F_low (n j : ℕ) (hj : j < n) : F n (v j) = 0 := by
  simp only [F, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Q_kill n j hj, map_zero]

lemma F_diag (n : ℕ) : F n (v n) ≠ 0 := by
  simp only [F, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [Lam_aeval (n + 1) (by omega) (Q n) (v n) (v_fix n)]
  refine mul_ne_zero ?_ (Lam_v n)
  have hp := (zeta_prim (n + 1) (by omega)).inv
  rw [Q, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun d hd => ?_
  rw [map_sub, map_pow, map_one, Polynomial.aeval_X, sub_ne_zero]
  exact hp.pow_ne_one_of_pos_of_lt (by omega) (by simp at hd; omega)

lemma v_li : LinearIndependent ℝ v := by
  rw [linearIndependent_iff']
  intro s
  refine Finset.induction_on_max s (by simp) ?_
  · intro a s hlt ih g hg i hi
    rw [Finset.sum_insert (fun h => lt_irrefl a (hlt a h))] at hg
    have hga : g a = 0 := by
      have := congrArg (F a) hg
      rw [map_add, map_sum, map_smul, map_zero,
        Finset.sum_eq_zero (fun x hx => by rw [map_smul, F_low a x (hlt x hx), smul_zero]),
        add_zero] at this
      rcases smul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (F_diag a)
    rw [hga, zero_smul, zero_add] at hg
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hga
    · exact ih g hg i hi

/-! Density of `S^m(V)` for `m ≥ 1`. -/

lemma approx (m i : ℕ) (hm : 1 ≤ m) :
    e i ∈ closure ((⇑S)^[m] '' (Submodule.span ℝ (Set.range v) : Set H)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set C : ℝ := 2 ^ (i + 1) with hC
  have hCpos : 0 < C := by positivity
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε ^ 2 / (2 * C ^ 2))
    (by norm_num : (1/2:ℝ) < 1)
  set j := i + m with hjdef
  set n := Nat.pair (j - 1) (b + m + j + 4) with hndef
  have hn : b + m + j + 4 ≤ n := Nat.right_le_pair _ _
  have hJ : J n = j := by
    unfold J; rw [Nat.unpair_pair, if_pos ⟨by omega, by omega⟩]; omega
  refine ⟨(⇑S)^[m] ((2:ℝ) ^ i • v n),
    ⟨_, Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩), rfl⟩, ?_⟩
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  set f : H := (⇑S)^[m] ((2:ℝ) ^ i • v n) - e i with hfdef
  have hf : ∀ k, f k = 2 ^ m * (2 ^ i * (Pf (n + 1) j (k + m) +
      (if j = 2 then Pf (n + 1) 0 (k + m) else 0))) - (if k = i then 1 else 0) := by
    intro k
    rw [hfdef, lp.coeFn_sub, Pi.sub_apply, iterS, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      v, hJ, Yv_apply, e_apply]
  have hgeom : ∀ k, (2:ℝ) ^ m * (1/2) ^ (k + m) = (1/2) ^ k := by
    intro k
    rw [pow_add, ← mul_assoc, mul_comm _ ((1/2:ℝ) ^ k), mul_assoc, ← mul_pow]; norm_num
  have hi0 : f i = 0 := by
    rw [hf, if_pos rfl, Pf, if_pos (Nat.mod_eq_of_lt (by omega))]
    have h0 : (if j = 2 then Pf (n + 1) 0 (i + m) else 0) = 0 := by
      split_ifs
      · rw [Pf, if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      · rfl
    rw [h0, add_zero, mul_left_comm, hgeom, ← mul_pow]; norm_num
  have hbound : ∀ k, |f k| ≤ C * (1/2 : ℝ) ^ k := by
    intro k
    by_cases hk : k = i
    · rw [hk, hi0, abs_zero]; positivity
    · rw [hf, if_neg hk, sub_zero]
      have hA := Pf_nonneg (n + 1) j (k + m)
      have hA' := Pf_le (n + 1) j (k + m)
      have hB := Pf_nonneg (n + 1) 0 (k + m)
      have hB' := Pf_le (n + 1) 0 (k + m)
      have hg := hgeom k
      have h2 : (0:ℝ) < 2 ^ m := by positivity
      have h2' : (0:ℝ) < 2 ^ i := by positivity
      have hA2 : 2 ^ m * Pf (n + 1) j (k + m) ≤ (1/2 : ℝ) ^ k := by
        rw [← hg]; exact mul_le_mul_of_nonneg_left hA' h2.le
      have hB2 : 2 ^ m * Pf (n + 1) 0 (k + m) ≤ (1/2 : ℝ) ^ k := by
        rw [← hg]; exact mul_le_mul_of_nonneg_left hB' h2.le
      have hk0 : (0:ℝ) ≤ (1/2) ^ k := by positivity
      rw [hC, pow_succ]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add hA2 hB2) h2'.le]
      · rw [add_zero, abs_of_nonneg (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hA2 h2'.le]
  have hzero : ∀ k < n + 1 - m, f k = 0 := by
    intro k hk
    by_cases hki : k = i
    · rw [hki, hi0]
    · rw [hf, if_neg hki, Pf, if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
      split_ifs
      · rw [Pf, if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]; simp
      · simp
  calc ‖f‖ ≤ Real.sqrt (2 * C ^ 2 * (1/2 : ℝ) ^ (n + 1 - m)) := normB f C _ hbound hzero
    _ < ε := by
      rw [Real.sqrt_lt' hε]
      have h1 : (1/2 : ℝ) ^ (n + 1 - m) ≤ (1/2) ^ b :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : 0 < 2 * C ^ 2 := by positivity
      calc 2 * C ^ 2 * (1/2 : ℝ) ^ (n + 1 - m) ≤ 2 * C ^ 2 * (1/2) ^ b := by gcongr
        _ < 2 * C ^ 2 * (ε ^ 2 / (2 * C ^ 2)) := by gcongr
        _ = ε ^ 2 := by field_simp

lemma dense_img (m : ℕ) (hm : 1 ≤ m) :
    Dense ((⇑S)^[m] '' (Submodule.span ℝ (Set.range v) : Set H)) := by
  set V := Submodule.span ℝ (Set.range v)
  set W := V.map ((S ^ m : H →L[ℝ] H) : H →ₗ[ℝ] H) with hW
  have himg : (⇑S)^[m] '' (V : Set H) = (W : Set H) := by
    rw [hW, Submodule.map_coe, ContinuousLinearMap.coe_coe, FunLike.coe_pow_eq_iterate]
  rw [himg, Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro f _
  have hs : ∀ k, e k ∈ W.topologicalClosure := by
    intro k
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, ← himg]
    exact approx m k hm
  have := lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) f
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto this
    (Filter.Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun k _ => ?_
  have : lp.single 2 k (f k) = f k • e k := by
    rw [e, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (hs k)

lemma not_dense : ¬ Dense (Submodule.span ℝ (Set.range v) : Set H) := by
  intro hd
  have hV : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker (phi : H →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact phi_v n
  have hcl : closure (Submodule.span ℝ (Set.range v) : Set H) ⊆ {a | phi a = 0} :=
    closure_minimal (fun x hx => LinearMap.mem_ker.mp (hV hx))
      (isClosed_eq phi.continuous continuous_const)
  rw [hd.closure_eq] at hcl
  have := hcl (Set.mem_univ (e 0))
  simp only [Set.mem_ofPred_eq, phi_apply, e_apply] at this
  norm_num at this

end MO476758

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476758.main) := by
  intro h
  refine MO476758.not_dense (h (fun k => (1/4 : ℝ) ^ k) (fun k => by positivity) MO476758.S ?_
    MO476758.S_surj MO476758.S_norm MO476758.v MO476758.v_li MO476758.v_fix MO476758.dense_img)
  intro a k
  rw [MO476758.S_apply]
  congr 1
  rw [show (1/4 : ℝ) ^ k / (1/4) ^ (k + 1) = 2 ^ 2 by rw [pow_succ]; field_simp; norm_num,
    Real.sqrt_sq (by norm_num)]
