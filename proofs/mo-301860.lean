import OMAStatements.S_mo_301860

/-!
The rescaled odd coefficients tend to `1 / (3*k + 2)!`.
Log-concavity bounds the intervening coefficients and gives a subsequential limit.
Inequalities for negative linear factors force exponential decay on the negative axis.
A cubic rotation of the Laplace transform then forces a pole at 1.
-/

open Polynomial Finset Filter Set Complex
open scoped Topology BigOperators

noncomputable section

namespace Mo301860

def bin (n k : ℕ) : ℝ :=
  (n.choose (3*k) : ℝ) + n.choose (3*k+1) + n.choose (3*k+2)

def scaled (s : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C s⁻¹ * (((X + 1) * P).comp (C (s^3)⁻¹ * X))

theorem coeff_scaled (s : ℝ) (P : ℝ[X]) (j : ℕ) :
    (scaled s P).coeff j = s⁻¹ * (((X + 1) * P).coeff j * ((s^3)⁻¹)^j) := by
  simp only [scaled, coeff_C_mul]
  congr 1
  generalize ((X + 1) * P : ℝ[X]) = Q
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h h' <;> try omega
    · subst n
      ring
    · simp

theorem coeff_scaled_odd (m : ℕ) (hm : 0 < m) (P : ℝ[X]) (k : ℕ) :
    (scaled (Real.sqrt m) P).coeff (2*k+1) =
      (P.coeff (2*k) + P.coeff (2*k+1)) / (m : ℝ)^(3*k+2) := by
  rw [coeff_scaled, add_mul, one_mul, coeff_add, coeff_X_mul]
  have h : (Real.sqrt (m : ℝ))⁻¹ * ((Real.sqrt (m : ℝ)) ^ 3)⁻¹ ^ (2*k+1) =
      ((m : ℝ)^(3*k+2))⁻¹ := by
    rw [inv_pow, ← mul_inv, ← pow_mul, ← pow_succ',
      show 3 * (2*k+1) + 1 = 2 * (3*k+2) by omega, pow_mul,
      Real.sq_sqrt (by positivity)]
  calc
    _ = (P.coeff (2*k) + P.coeff (2*k+1)) *
        ((Real.sqrt (m : ℝ))⁻¹ * ((Real.sqrt (m : ℝ)) ^ 3)⁻¹ ^ (2*k+1)) := by ring
    _ = _ := by rw [h, div_eq_mul_inv]

theorem scaled_splits (s : ℝ) (P : ℝ[X]) (hs : 0 < s) (hP : P.Splits) :
    (scaled s P).Splits := by
  refine (Splits.C _).mul ((Splits.X_add_C (1 : ℝ)).mul hP |>.comp_of_natDegree_le_one ?_)
  rw [natDegree_C_mul (by positivity), natDegree_X]

theorem negative_factorization (p : ℝ[X]) (hp : p.Splits) (h0 : 0 < p.coeff 0)
    (hc : ∀ j, 0 ≤ p.coeff j) :
    ∃ (c : ℝ) (L : List ℝ), 0 < c ∧ (∀ r ∈ L, 0 ≤ r) ∧
      p = C c * (L.map fun r => X + C r).prod := by
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at h0
  have hr : ∀ r ∈ p.roots, 0 ≤ -r := by
    intro r hr
    by_contra! h
    have hz : p.eval r = 0 := (mem_roots hp0).mp hr
    rw [eval_eq_sum_range] at hz
    have hle : p.coeff 0 * r^0 ≤ ∑ j ∈ range (p.natDegree + 1), p.coeff j * r^j :=
      single_le_sum (f := fun j => p.coeff j * r^j)
        (fun j _ => mul_nonneg (hc j) (pow_nonneg (by linarith) _)) (by simp)
    simp only [pow_zero, mul_one, hz] at hle
    linarith
  obtain ⟨L, hL⟩ := Quotient.exists_rep p.roots
  refine ⟨p.leadingCoeff, L.map Neg.neg, ?_, ?_, ?_⟩
  · rw [← coeff_natDegree]
    exact lt_of_le_of_ne (hc _) (Ne.symm (leadingCoeff_ne_zero.mpr hp0))
  · intro r hr'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr'
    exact hr x (hL ▸ Multiset.mem_coe.mpr hx)
  · have hh := hp.eq_prod_roots
    rw [← hL] at hh
    simpa [List.map_map, sub_eq_add_neg, Function.comp_def] using hh

def concaveCoeffs (p : ℝ[X]) : Prop :=
  ∀ j k : ℕ, j ≤ k → p.coeff j * p.coeff (k+1) ≤ p.coeff (j+1) * p.coeff k

theorem concaveCoeffs_mul (p : ℝ[X]) (hp : concaveCoeffs p)
    (hc : ∀ i, 0 ≤ p.coeff i) (r : ℝ) (hr : 0 ≤ r) :
    concaveCoeffs (p * (X + C r)) ∧ ∀ i, 0 ≤ (p * (X + C r)).coeff i := by
  have hzero : (p * (X + C r)).coeff 0 = r * p.coeff 0 := by simp [mul_add, mul_comm]
  have hsucc (i : ℕ) : (p * (X + C r)).coeff (i+1) = p.coeff i + r * p.coeff (i+1) := by
    simp [mul_add, mul_comm]
  refine ⟨?_, fun i => ?_⟩
  · intro j k h
    rcases eq_or_lt_of_le h with rfl | hjk
    · rw [mul_comm]
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero =>
        simp only [hzero, hsucc]
        nlinarith only [mul_le_mul_of_nonneg_left (hp 0 (k+1) (Nat.zero_le _)) (sq_nonneg r),
          mul_nonneg (hc 0) (hc k), mul_nonneg (hc 1) (mul_nonneg hr (hc k))]
      | succ j =>
        simp only [hsucc]
        have h1 := hp j k (by omega)
        have h2 := hp (j+1) (k+1) (by omega)
        have h3 := (hp j (k+1) (by omega)).trans (hp (j+1) k (by omega))
        nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (sq_nonneg r),
          mul_le_mul_of_nonneg_left h3 hr]
  · cases i with
    | zero => rw [hzero]; exact mul_nonneg hr (hc _)
    | succ i => rw [hsucc]; exact add_nonneg (hc _) (mul_nonneg hr (hc _))

theorem concaveCoeffs_factor (c : ℝ) (hc : 0 < c) (L : List ℝ)
    (hL : ∀ r ∈ L, 0 ≤ r) :
    concaveCoeffs (C c * (L.map fun r => X + C r).prod) ∧
      ∀ j, 0 ≤ (C c * (L.map fun r => X + C r).prod).coeff j := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    exact ⟨by intro j k h; simp [coeff_C], fun j => by simp [coeff_C]; split <;> positivity⟩
  | cons r L ih =>
    obtain ⟨h1, h2⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    simpa only [List.map_cons, List.prod_cons, ← mul_assoc, mul_comm (X + C r)] using
      concaveCoeffs_mul _ h1 h2 r (hL r (by simp))

theorem coeff_bounds (p : ℝ[X]) (hp : concaveCoeffs p)
    (hc : ∀ j, 0 ≤ p.coeff j) (h1 : (1/4 : ℝ) ≤ p.coeff 1)
    (h3 : (1/240 : ℝ) ≤ p.coeff 3) (h3' : p.coeff 3 ≤ 1) (h5 : (1/80640 : ℝ) ≤ p.coeff 5)
    (h1' : p.coeff 1 ≤ 1) :
    p.coeff 0 ≤ 32 ∧ (1/32 : ℝ) ≤ p.coeff 2 ∧
      ∀ j, 1 ≤ j → p.coeff (j+1) ≤ 1200 * p.coeff j := by
  have hlow : (1/32 : ℝ) ≤ p.coeff 2 := by
    have h := mul_le_mul h1 h3 (by norm_num) (hc 1)
    have h' := hp 1 2 (by decide)
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_right hh.le (hc 2)
    nlinarith only [h, h', hm, hh]
  have hu : p.coeff 2 ≤ 300 := by
    have h24 := hp 2 4 (by decide)
    have h23 := hp 2 3 (by decide)
    have hh := mul_le_mul_of_nonneg_left h24 (hc 2)
    have hh2 := mul_le_mul_of_nonneg_left h23 (hc 3)
    have hh' : p.coeff 2 * p.coeff 2 * (1/80640) ≤ 1 := by
      calc
        _ ≤ p.coeff 2 * p.coeff 2 * p.coeff 5 := by gcongr
        _ ≤ p.coeff 3 ^ 3 := by nlinarith only [hh, hh2]
        _ ≤ 1 := by simpa using pow_le_pow_left₀ (hc 3) h3' 3
    by_contra! h
    nlinarith only [hh', mul_nonneg (sub_nonneg.mpr h.le) (hc 2), h]
  refine ⟨?_, hlow, fun j hj => ?_⟩
  · have h := hp 0 1 (by decide)
    have hh := mul_le_mul h1' h1' (hc 1) (by norm_num)
    have := mul_le_mul_of_nonneg_left hlow (hc 0)
    nlinarith only [h, hh, this]
  · have h := hp 1 j hj
    have hh := mul_le_mul_of_nonneg_right hu (hc j)
    have := mul_le_mul_of_nonneg_right h1 (hc (j+1))
    nlinarith only [h, hh, this]


def value (p : ℝ[X]) (z : ℂ) : ℂ := p.eval₂ Complex.ofRealHom z

theorem value_factor (c : ℝ) (L : List ℝ) (z : ℂ) :
    value (C c * (L.map fun r => X + C r).prod) z =
      c * (L.map fun (r : ℝ) => z + (r : ℂ)).prod := by
  simp [value, eval₂_list_prod, List.map_map, Function.comp_def]

theorem norm_sq_linear (r : ℝ) (z : ℂ) :
    ‖z + (r : ℂ)‖^2 = ‖z‖^2 + 2*r*z.re + r^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero]
  ring

theorem modulus_polynomial_inequality (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (a+3*b)^8 ≤ (a+4*b)^3 * (a+2*b)^6 := by
  have h : 0 ≤ 8*a^6*b^3 + 138*a^5*b^4 + 984*a^4*b^5 + 3716*a^3*b^6 +
      7848*a^2*b^7 + 8799*a*b^8 + 4096*b^9 := by positivity
  linarith only [show (a+4*b)^3 * (a+2*b)^6 - a * (a+3*b)^8 =
      8*a^6*b^3 + 138*a^5*b^4 + 984*a^4*b^5 + 3716*a^3*b^6 +
      7848*a^2*b^7 + 8799*a*b^8 + 4096*b^9 by ring, h]

theorem linear_boundary (r x : ℝ) (hr : 0 ≤ r) (hx : 0 ≤ x)
    (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hur : 0 ≤ u.re) (hvr : v.re ≤ 1/2) :
    ‖-(x : ℂ) + r‖ * ‖v * (x : ℂ) + r‖^8 ≤
      ‖(x : ℂ) + r‖^3 * ‖u * (x : ℂ) + r‖^6 := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have H (y : ℝ) (k : ℕ) : (y^k)^2 = (y^2)^k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
  simp only [mul_pow, H, norm_sq_linear, norm_mul, hu, hv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hx, one_mul, norm_neg, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, neg_re]
  let a := (r-x)^2
  let b := r*x
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := mul_nonneg hr hx
  have h1 : x^2 + 2*r * -(x) + r^2 = a := by dsimp [a]; ring
  have h2 : x^2 + 2*r * x + r^2 = a+4*b := by dsimp [a,b]; ring
  have hv' : x^2 + 2 * r * (v.re * x) + r^2 ≤ a+3*b := by
    have := mul_le_mul_of_nonneg_right hvr hb
    dsimp [a,b] at *
    nlinarith only [this]
  have hu' : a+2*b ≤ x^2 + 2*r * (u.re * x) + r^2 := by
    have := mul_nonneg hur hb
    dsimp [a,b] at *
    nlinarith only [this]
  have hv0 : 0 ≤ x^2 + 2*r * (v.re*x) + r^2 := by
    rw [← show ‖v * (x : ℂ)‖^2 = x^2 by simp [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]]
    rw [show v.re * x = (v * (x : ℂ)).re by simp [mul_re]]
    rw [← norm_sq_linear]
    positivity
  rw [h1,h2]
  calc
    _ ≤ a * (a+3*b)^8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv' 8) ha
    _ ≤ (a+4*b)^3 * (a+2*b)^6 := modulus_polynomial_inequality a b ha hb
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' 6) (by positivity)

theorem factor_boundary (c : ℝ) (L : List ℝ) (hL : ∀ r ∈ L, 0 ≤ r)
    (x : ℝ) (hx : 0 ≤ x) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hur : 0 ≤ u.re) (hvr : v.re ≤ 1/2) :
    let F := value (C c * (L.map fun r => X + C r).prod)
    ‖F (-(x : ℂ))‖ * ‖F (v * x)‖^8 ≤ ‖F x‖^3 * ‖F (u * x)‖^6 := by
  simp only [value_factor, norm_mul, List.norm_prod, List.map_map, Function.comp_def]
  let Q : ℂ → ℝ := fun z => (L.map fun (r : ℝ) => ‖z + (r : ℂ)‖).prod
  change (‖(c : ℂ)‖ * Q (-x)) * (‖(c : ℂ)‖ * Q (v*x))^8 ≤
    (‖(c : ℂ)‖ * Q x)^3 * (‖(c : ℂ)‖ * Q (u*x))^6
  have h : Q (-x) * Q (v*x)^8 ≤ Q x^3 * Q (u*x)^6 := by
    induction L with
    | nil => simp [Q]
    | cons r rs ih =>
      simp only [Q, List.map_cons, List.prod_cons] at *
      rw [mul_pow, mul_pow, mul_pow]
      conv_lhs => rw [mul_mul_mul_comm]
      conv_rhs => rw [mul_mul_mul_comm]
      refine mul_le_mul (linear_boundary r x (hL r (by simp)) hx u v hu hv hur hvr)
        (ih fun t ht => hL t (List.mem_cons_of_mem _ ht)) ?_ ?_
      · exact mul_nonneg (List.prod_nonneg (by simp)) (by positivity)
      · positivity
  calc
    _ = ‖(c:ℂ)‖^9 * (Q (-x) * Q (v*x)^8) := by ring
    _ ≤ ‖(c:ℂ)‖^9 * (Q x^3 * Q (u*x)^6) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring


theorem prod_affine_bound {L : List ℝ} {a b : ℝ → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : ∀ r ∈ L, 0 ≤ a r ∧ a r ≤ 1)
    (hb : ∀ r ∈ L, 0 ≤ b r ∧ b r ≤ 1 - d + d*a r) :
    (L.map b).prod ≤ 1-d+d*(L.map a).prod := by
  induction L with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha' := ha r (by simp)
    have hb' := hb r (by simp)
    have haRs := fun r hr => ha r (List.mem_cons_of_mem _ hr)
    have h0 : 0 ≤ (rs.map b).prod :=
      List.prod_nonneg (by simpa only [List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] using fun t ht => (hb t (List.mem_cons_of_mem r ht)).1)
    have hA : (rs.map a).prod ≤ 1 := by
      calc
        _ ≤ (rs.map fun _ => (1 : ℝ)).prod :=
          List.prod_map_le_prod_map₀ _ _ (fun t ht => (haRs t ht).1) (fun t ht => (haRs t ht).2)
        _ = 1 := by simp
    have hB := ih haRs (fun t ht => hb t (List.mem_cons_of_mem _ ht))
    calc
      _ ≤ (1-d+d*a r)*(1-d+d*(rs.map a).prod) :=
        mul_le_mul hb'.2 hB h0 (hb'.1.trans hb'.2)
      _ ≤ _ := by
        have h := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hd'))
          (mul_nonneg (sub_nonneg.mpr ha'.2) (sub_nonneg.mpr hA))
        nlinarith only [h]

def ratio (z : ℂ) (r : ℝ) : ℝ := ‖-z + (r : ℂ)‖^2 / ‖z + (r : ℂ)‖^2

theorem norm_linear_pos {z : ℂ} (hz : 0 < z.re) {r : ℝ} (hr : 0 ≤ r) :
    0 < ‖z + (r : ℂ)‖ := by
  apply norm_pos_iff.mpr
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem ratio_nonneg (z : ℂ) (r : ℝ) : 0 ≤ ratio z r := by
  unfold ratio
  positivity

theorem ratio_sub (z : ℂ) (r : ℝ) (hz : 0 < z.re) (hr : 0 ≤ r) :
    1 - ratio z r = 4*r*z.re / ‖z + (r : ℂ)‖^2 := by
  have h := norm_linear_pos hz hr
  rw [ratio, sub_div' (by positivity)]
  congr 1
  simp only [norm_sq_linear, norm_neg, neg_re, one_mul]
  ring

theorem ratio_le (z : ℂ) (r : ℝ) (hz : 0 < z.re) (hr : 0 ≤ r) : ratio z r ≤ 1 := by
  have h := ratio_sub z r hz hr
  have : 0 ≤ 4*r*z.re / ‖z + (r : ℂ)‖^2 := by positivity
  linarith

theorem ratio_compare (z : ℂ) (r : ℝ) (hz : 0 < z.re) (hr : 0 ≤ r)
    (hn : 1 ≤ ‖z‖) :
    ratio z r ≤ 1 - z.re/‖z‖^2 + z.re/‖z‖^2 * ratio 1 r := by
  let d := z.re/‖z‖^2
  change ratio z r ≤ 1 - d + d * ratio 1 r
  suffices d * (1 - ratio 1 r) ≤ 1 - ratio z r by linarith
  rw [ratio_sub 1 r (by simp) hr, ratio_sub z r hz hr]
  have hnorm : ‖z + (r : ℂ)‖ ≤ ‖z‖ * ‖(1 : ℂ) + (r : ℂ)‖ := by
    have H : ‖(1 : ℂ) + (r : ℂ)‖ = 1+r := by
      rw [← ofReal_one, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [H]
    calc
      _ ≤ ‖z‖ + r := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using norm_add_le z (r:ℂ)
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hn) hr]
  have H := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at H
  simp only [one_re, mul_one]
  rw [show d * (4*r / ‖(1 : ℂ) + (r : ℂ)‖^2) =
      (4*r*z.re)/(‖z‖^2 * ‖(1 : ℂ) + (r : ℂ)‖^2) by
        unfold d
        ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity [norm_linear_pos hz hr]) H

theorem norm_value_factor (c : ℝ) (L : List ℝ) (z : ℂ) :
    ‖value (C c * (L.map fun r => X + C r).prod) z‖ =
      |c| * (L.map fun (r : ℝ) => ‖z + (r : ℂ)‖).prod := by
  rw [value_factor, norm_mul, Complex.norm_real, List.norm_prod, List.map_map]
  rfl

theorem norm_value_factor_pos (c : ℝ) (hc : 0 < c) (L : List ℝ)
    (hL : ∀ r ∈ L, 0 ≤ r) (z : ℂ) (hz : 0 < z.re) :
    0 < ‖value (C c * (L.map fun r => X + C r).prod) z‖ := by
  rw [norm_value_factor]
  exact mul_pos (abs_pos.mpr hc.ne') (List.prod_pos (by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun r hr => norm_linear_pos hz (hL r hr)))

theorem squared_ratio_factor (c : ℝ) (hc : 0 < c) (L : List ℝ)
    (hL : ∀ r ∈ L, 0 ≤ r) (z : ℂ) (_hz : 0 < z.re) :
    let F := value (C c * (L.map fun r => X + C r).prod)
    ‖F (-z)‖^2 / ‖F z‖^2 = (L.map (ratio z)).prod := by
  dsimp only
  simp only [norm_value_factor, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (abs_ne_zero.mpr hc.ne'))]
  induction L with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, mul_pow]
    rw [ratio, mul_div_mul_comm, ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))]

/-- A modulus gap at one controls the odd part in the open right half-plane. -/
theorem factor_gap (c : ℝ) (hc : 0 < c) (L : List ℝ) (hL : ∀ r ∈ L, 0 ≤ r)
    (z : ℂ) (hz : 0 < z.re) (hn : 1 ≤ ‖z‖) :
    let F := value (C c * (L.map fun r => X + C r).prod)
    (‖F 1‖^2 - ‖F (-1)‖^2) * (z.re/‖z‖^2) * ‖F z‖ ≤
      2 * ‖F 1‖^2 * ‖F z - F (-z)‖ := by
  let F := value (C c * (L.map fun r => X + C r).prod)
  change (‖F 1‖^2 - ‖F (-1)‖^2) * (z.re/‖z‖^2) * ‖F z‖ ≤ _
  have p1 : 0 < ‖F 1‖ := norm_value_factor_pos c hc L hL 1 (by simp)
  have pz : 0 < ‖F z‖ := norm_value_factor_pos c hc L hL z hz
  let d := z.re/‖z‖^2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd' : d ≤ 1 := by
    apply (div_le_one (by positivity : 0 < ‖z‖^2)).mpr
    exact (re_le_norm z).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (norm_nonneg z)])
  have h :=
    prod_affine_bound hd hd'
      (a := ratio 1) (b := ratio z)
      (fun r hr => ⟨ratio_nonneg _ _, ratio_le 1 r (by simp) (hL r hr)⟩)
      (fun r hr => ⟨ratio_nonneg _ _, ratio_compare z r hz (hL r hr) hn⟩)
  rw [← squared_ratio_factor c hc L hL z hz, ← squared_ratio_factor c hc L hL 1 (by simp)] at h
  change ‖F (-z)‖^2 / ‖F z‖^2 ≤ 1-d+d*(‖F (-1)‖^2 / ‖F 1‖^2) at h
  have hbound : ‖F (-z)‖ ≤ ‖F z‖ := by
    rw [norm_value_factor, norm_value_factor]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine List.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun r hr => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sq_linear, norm_neg, neg_re]
    nlinarith only [mul_nonneg (hL r hr) hz.le]
  have Hlow : (‖F 1‖^2 - ‖F (-1)‖^2) * d * ‖F z‖ ≤
      ‖F 1‖^2 * (‖F z‖ - ‖F (-z)‖) * (‖F z‖ + ‖F (-z)‖) / ‖F z‖ := by
    apply (le_div_iff₀ pz).mpr
    have h' := (div_le_iff₀ (pow_pos pz 2)).mp h
    have h'' := mul_le_mul_of_nonneg_left h' (sq_nonneg ‖F 1‖)
    rw [show ‖F 1‖^2 * ((1-d+d*(‖F (-1)‖^2/‖F 1‖^2))*‖F z‖^2) =
        ((1-d)*‖F 1‖^2+d*‖F (-1)‖^2)*‖F z‖^2 by
          field_simp] at h''
    nlinarith only [h'']
  calc
    _ ≤ _ := Hlow
    _ ≤ _ := by
      rw [div_le_iff₀ pz]
      have htri := norm_sub_norm_le (F z) (F (-z))
      have hmul := mul_le_mul htri (show ‖F z‖ + ‖F (-z)‖ ≤ 2*‖F z‖ by linarith)
        (by positivity) (norm_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_left hmul (sq_nonneg ‖F 1‖)]

open scoped Nat

/- The binomial limit and coefficient bounds give convergence of the rescaled polynomials. -/

theorem choose_scaled_limit (k : ℕ) :
    Tendsto (fun m : ℕ => (m.choose k : ℝ) / (m : ℝ)^k) atTop (𝓝 (1 / (k ! : ℝ))) := by
  have ht (i : ℕ) : Tendsto (fun m : ℕ => ((m-i : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    have H := (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
    have Q := (tendsto_const_nhds.sub H : Tendsto (fun m : ℕ => (1 : ℝ) - (i : ℝ)/(m : ℝ))
      atTop (𝓝 (1 - 0)))
    rw [sub_zero] at Q
    refine Q.congr' ?_
    filter_upwards [eventually_ge_atTop (i+1)] with m hm
    rw [Nat.cast_sub (by omega : i ≤ m), sub_div, div_self (by exact_mod_cast (show m ≠ 0 by omega) : (m : ℝ) ≠ 0)]
  have H := (tendsto_finsetProd (range k) (fun i _ => ht i)).div_const (k ! : ℝ)
  simp only [Finset.prod_const_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  field_simp [Nat.factorial_ne_zero]

theorem bin_scaled_limit (k : ℕ) :
    Tendsto (fun m : ℕ => bin m k / (m : ℝ)^(3*k+2)) atTop (𝓝 (1 / ((3*k+2)! : ℝ))) := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h0 := (choose_scaled_limit (3*k)).mul (hm.pow 2)
  have h1 := (choose_scaled_limit (3*k+1)).mul hm
  have hh := (h0.add h1).add (choose_scaled_limit (3*k+2))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, add_zero] at hh
  refine hh.congr fun m => ?_
  simp only [bin, pow_add, pow_one, div_eq_mul_inv, mul_inv, inv_pow]
  ring

theorem bin_scaled_bound (m k : ℕ) (hm : 0 < m) :
    bin m k / (m : ℝ)^(3*k+2) ≤ 3 / ((3*k)! : ℝ) := by
  have H (r : ℕ) (hr : r ≤ 2) :
      (m.choose (3*k+r) : ℝ) / (m : ℝ)^(3*k+2) ≤ 1 / ((3*k)! : ℝ) := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc
      _ ≤ ((m : ℝ)^(3*k+r) / ((3*k+r)! : ℝ)) / (m : ℝ)^(3*k+2) :=
        div_le_div_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
      _ ≤ ((m : ℝ)^(3*k+2) / ((3*k)! : ℝ)) / (m : ℝ)^(3*k+2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply div_le_div₀ (by positivity) (pow_le_pow_right₀ hm' (by omega)) (by positivity)
        exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)
      _ = _ := by field_simp
  simp only [bin, add_div]
  have h := H 0 (by decide)
  rw [add_zero] at h
  exact (add_le_add (add_le_add h (H 1 (by decide))) (H 2 (by decide))).trans_eq (by ring)

theorem evalSeries (p : ℝ[X]) (z : ℂ) :
    HasSum (fun j : ℕ => (p.coeff j : ℂ) * z^j) (value p z) := by
  rw [value, eval₂_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [Finset.mem_range, not_lt, Nat.add_one_le_iff] at hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

def coefficientBound (j : ℕ) : ℝ := 4000 / ((j-2)! : ℝ)

theorem summable_coefficientBound (R : ℝ) :
    Summable (fun j : ℕ => coefficientBound j * R^j) := by
  apply (summable_nat_add_iff 2).mp
  refine ((NormedSpace.expSeries_div_summable R).mul_left (4000 * R^2)).congr ?_
  intro j
  simp only [coefficientBound, Nat.add_sub_cancel, pow_add]
  ring

theorem uniform_coefficients (p : ℝ[X]) (hl : concaveCoeffs p) (h0 : ∀ j, 0 ≤ p.coeff j)
    (h1 : (1/4 : ℝ) ≤ p.coeff 1) (h1' : p.coeff 1 ≤ 1)
    (h3 : (1/240 : ℝ) ≤ p.coeff 3) (h3' : p.coeff 3 ≤ 1) (h5 : (1/80640 : ℝ) ≤ p.coeff 5)
    (hodd : ∀ k, p.coeff (2*k+1) ≤ 3 / ((3*k)! : ℝ)) :
    ∀ j, p.coeff j ∈ Icc 0 (coefficientBound j) := by
  obtain ⟨h0b, _, hab⟩ := coeff_bounds p hl h0 h1 h3 h3' h5 h1'
  intro j
  refine ⟨h0 _, ?_⟩
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases k with _ | k
    · norm_num [coefficientBound]
      linarith
    have h := (hab (2*k+1) (by omega)).trans (mul_le_mul_of_nonneg_left (hodd k) (by norm_num))
    rw [show (k+1)+(k+1) = (2*k+1)+1 by omega]
    apply h.trans
    unfold coefficientBound
    have hf : (((2*k+1+1-2)!) : ℝ) ≤ ((3*k)! : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    rw [show (1200 : ℝ) * (3 / ((3*k)! : ℝ)) = 3600 / ((3*k)! : ℝ) by ring]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hf).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · apply (hodd k).trans
    unfold coefficientBound
    have hf : (((2*k+1-2)!) : ℝ) ≤ ((3*k)! : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hf).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))

def series (c : ℕ → ℝ) (z : ℂ) : ℂ := ∑' j : ℕ, (c j : ℂ) * z^j

theorem summable_series (c : ℕ → ℝ) (hc : ∀ j, c j ∈ Icc 0 (coefficientBound j)) (z : ℂ) :
    Summable (fun j : ℕ => (c j : ℂ) * z^j) := by
  refine (summable_coefficientBound ‖z‖).of_norm_bounded ?_
  intro j
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc j).1]
  gcongr
  exact (hc j).2

theorem compact_polynomials (p : ℕ → ℝ[X])
    (hp : ∀ n j, (p n).coeff j ∈ Icc 0 (coefficientBound j)) :
    ∃ (c : ℕ → ℝ) (v : ℕ → ℕ), StrictMono v ∧ (∀ j, c j ∈ Icc 0 (coefficientBound j)) ∧
      (∀ j, Tendsto (fun n => (p (v n)).coeff j) atTop (𝓝 (c j))) ∧
      ∀ z, Tendsto (fun n => value (p (v n)) z) atTop (𝓝 (series c z)) := by
  let S : Set (ℕ → ℝ) := {c | ∀ j, c j ∈ Icc 0 (coefficientBound j)}
  have hs : IsCompact S := isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨c, hc, v, hv, ht⟩ := hs.tendsto_subseq (x := fun n => (p n).coeff)
    (fun n => hp n)
  have ht' := tendsto_pi_nhds.mp ht
  refine ⟨c, v, hv, hc, ht', fun z => ?_⟩
  have H := tendsto_tsum_of_dominated_convergence (summable_coefficientBound ‖z‖)
    (fun j => (Complex.continuous_ofReal.continuousAt.tendsto.comp (ht' j)).mul_const (z^j))
    (Eventually.of_forall (fun n j => show ‖((p (v n)).coeff j : ℂ) * z^j‖ ≤ _ from by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp (v n) j).1]
      exact mul_le_mul_of_nonneg_right (hp (v n) j).2 (by positivity)))
  exact H.congr fun n => (evalSeries (p (v n)) z).tsum_eq

open NormedSpace

/- The odd part is an exponential series filtered by the cube roots of unity. -/

def omega3 : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

theorem omega3_sq : omega3^2 = ⟨-1/2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext <;> simp only [omega3, pow_two, mul_re, mul_im] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem omega3_poly : 1 + omega3 + omega3^2 = 0 := by
  rw [omega3_sq]
  apply Complex.ext <;> norm_num [omega3, add_re, add_im]

theorem omega3_cube : omega3^3 = 1 := by
  have H : omega3^3 - 1 = (omega3-1)*(1+omega3+omega3^2) := by ring
  rw [omega3_poly, mul_zero] at H
  exact sub_eq_zero.mp H

theorem omega3_norm : ‖omega3‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [Complex.sq_norm, normSq_apply]
  dsimp [omega3]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem mod_two_series {f : ℕ → ℂ} {s : ℂ} (h : HasSum f s) :
    HasSum (fun k : ℕ => f (2*k) + f (2*k+1)) s := by
  have H := (Nat.divModEquiv 2).symm.hasSum_iff.mpr h
  refine H.prod_fiberwise fun k => ?_
  convert hasSum_fintype (fun i : Fin 2 => f (i.val + 2*k)) using 1
  · funext i
    simp [Nat.divModEquiv_symm_apply, add_comm, mul_comm]
  · simp [Fin.sum_univ_two, add_comm]

theorem exp_filter (z : ℂ) :
    HasSum (fun k : ℕ => z^(3*k+2) / ((3*k+2)! : ℂ))
      ((Complex.exp z + omega3 * Complex.exp (omega3*z) +
        omega3^2 * Complex.exp (omega3^2*z))/3) := by
  let f : ℕ → ℂ := fun j => (1 + omega3^(j+1) + (omega3^2)^(j+1)) * z^j / (j ! : ℂ) / 3
  have H := (((expSeries_div_hasSum_exp z).add
      ((expSeries_div_hasSum_exp (omega3*z)).mul_left omega3)).add
      ((expSeries_div_hasSum_exp (omega3^2*z)).mul_left (omega3^2))).div_const 3
  simp only [← Complex.exp_eq_exp_ℂ] at H
  have H' : HasSum f _ := H.congr_fun (fun j => by simp only [f, mul_pow, pow_succ]; ring)
  have Hd := (Nat.divModEquiv 3).symm.hasSum_iff.mpr H'
  refine Hd.prod_fiberwise fun k => ?_
  convert hasSum_fintype (fun i : Fin 3 => f (3*k + i.val)) using 1
  · funext i
    simp [Nat.divModEquiv_symm_apply, add_comm, mul_comm]
  · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, f]
    have h3 (j : ℕ) : omega3^(3*k+j) = omega3^j := by
      rw [pow_add, pow_mul, omega3_cube, one_pow, one_mul]
    have h32 (j : ℕ) : (omega3^2)^(3*k+j) = (omega3^2)^j := by
      have h : (omega3^2)^3 = 1 := by rw [← pow_mul, show 2*3=3*2 by decide, pow_mul, omega3_cube, one_pow]
      rw [pow_add, pow_mul, h, one_pow, one_mul]
    simp only [Nat.add_assoc, h3, h32, pow_one, show (1+1 : ℕ) = 2 by decide,
      show (2+1 : ℕ) = 3 by decide]
    have HH : (omega3^2)^3 = 1 := by rw [← pow_mul, show 2*3=3*2 by decide, pow_mul, omega3_cube, one_pow]
    rw [HH]
    have h4 : (omega3^2)^2 = omega3 := by
      rw [← pow_mul, show (2*2 : ℕ) = 3+1 by decide, pow_add, omega3_cube, one_mul, pow_one]
    rw [h4, omega3_cube, omega3_poly, show 1+omega3^2+omega3 = 0 by rw [add_right_comm, omega3_poly]]
    ring

theorem odd_series (c : ℕ → ℝ) (hc : ∀ j, c j ∈ Icc 0 (coefficientBound j))
    (hodd : ∀ k, c (2*k+1) = 1 / ((3*k+2)! : ℝ)) (z : ℂ) :
    z * (series c (z^3) - series c (-(z^3))) =
      2 * ((Complex.exp (z^2) + omega3 * Complex.exp (omega3*z^2) +
        omega3^2 * Complex.exp (omega3^2*z^2))/3) := by
  have H := mod_two_series
    ((((summable_series c hc (z^3)).hasSum).sub (summable_series c hc (-(z^3))).hasSum).mul_left z)
  have H' := (exp_filter (z^2)).mul_left 2
  apply HasSum.unique H
  refine H'.congr_fun fun k => ?_
  have hEven : (-(z^3))^(2*k) = (z^3)^(2*k) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hOdd : (-(z^3))^(2*k+1) = -(z^3)^(2*k+1) := by
    rw [pow_succ, hEven, mul_neg, ← pow_succ]
  rw [hEven, hOdd, hodd]
  simp only [ofReal_div, ofReal_one, ofReal_natCast, sub_self, mul_zero, zero_add, pow_add, pow_mul]
  rw [show (z^2)^2 = z*(z^3) by ring, show (z^2)^3 = (z^3)^2 by ring]
  ring

theorem series_norm_bound (c : ℕ → ℝ) (hc : ∀ j, c j ∈ Icc 0 (coefficientBound j)) (z : ℂ) :
    ‖series c z‖ ≤ 4000 * (1 + ‖z‖ + ‖z‖^2 * Real.exp ‖z‖) := by
  calc
    _ ≤ ∑' j, coefficientBound j * ‖z‖^j := by
      apply ((summable_series c hc z).hasSum).norm_le_of_bounded
        (summable_coefficientBound ‖z‖).hasSum
      intro j
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc j).1]
      exact mul_le_mul_of_nonneg_right (hc j).2 (by positivity)
    _ = _ := by
      rw [← (summable_coefficientBound ‖z‖).sum_add_tsum_nat_add 2, Finset.sum_range_succ,
        Finset.sum_range_one]
      have h (n : ℕ) : coefficientBound (n+2) * ‖z‖^(n+2) =
          (4000*‖z‖^2) * (‖z‖^n / (n ! : ℝ)) := by
        simp only [coefficientBound, Nat.add_sub_cancel, pow_add]
        ring
      simp_rw [h, tsum_mul_left]
      rw [(expSeries_div_hasSum_exp ‖z‖).tsum_eq, ← Real.exp_eq_exp_ℝ]
      norm_num [coefficientBound]
      ring

theorem measurable_series (c : ℕ → ℝ) (hc : ∀ j, c j ∈ Icc 0 (coefficientBound j)) :
    Measurable (series c) := by
  apply measurable_of_tendsto_metrizable' (u := atTop) (f := fun n z => ∑ j ∈ range n, (c j : ℂ) * z^j)
  · intro n
    fun_prop
  · exact tendsto_pi_nhds.2 fun z => (summable_series c hc z).hasSum.tendsto_sum_nat

theorem rpow_gaussian_absorb (j : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, t^j ≤ Real.exp (b*t^2) := by
  filter_upwards [(isLittleO_pow_exp_pos_mul_atTop j hb).bound (show 0 < (1:ℝ) by norm_num),
    eventually_ge_atTop (1:ℝ)] with t ht ht1
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ t) _),
    abs_of_pos (Real.exp_pos _)] at ht
  exact ht.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) hb.le))


theorem rootSum_dominant (a : ℂ) (ha : ‖a‖ = 1) (hc : 1/2 < (a^2).re) :
    (omega3 * a^2).re < (a^2).re ∧ (omega3^2 * a^2).re < (a^2).re := by
  let c := (a^2).re
  let d := (a^2).im
  have H : c^2 + d^2 = 1 := by
    have H := Complex.sq_norm (a^2)
    rw [norm_pow, ha, one_pow, one_pow, normSq_apply] at H
    dsimp [c,d]
    nlinarith only [H]
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hc' : 1/2 < c := hc
  have hP : (Real.sqrt 3 * d)^2 < (3*c)^2 := by
    rw [mul_pow, mul_pow, hs]
    nlinarith only [H, mul_pos (sub_pos.mpr hc') (show 0 < c+1/2 by linarith)]
  have hw : |Real.sqrt 3*d| < 3*c := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by linarith)).mp
    rwa [sq_abs]
  rw [abs_lt] at hw
  change (omega3 * a^2).re < c ∧ (omega3^2 * a^2).re < c
  rw [omega3_sq]
  simp only [omega3, mul_re]
  change -1/2*c-(Real.sqrt 3/2)*d < c ∧ -1/2*c-(-(Real.sqrt 3/2))*d < c
  constructor <;> linarith only [hw.1, hw.2]

theorem exp_square_small {b c : ℝ} (h : b < c) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, Real.exp (b*t^2) ≤ d * Real.exp (c*t^2) := by
  have hlim : Tendsto (fun t : ℝ => (b-c)*t^2) atTop atBot := by
    simpa [mul_comm] using ((tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)).atTop_mul_const_of_neg
      (sub_neg.mpr h))
  have H := Real.tendsto_exp_atBot.comp hlim
  filter_upwards [H.eventually_le_const hd] with t ht
  change Real.exp ((b-c)*t^2) ≤ d at ht
  simpa only [← div_le_iff₀ (Real.exp_pos (c*t^2)), ← Real.exp_sub,
    ← sub_mul] using ht

theorem odd_growth (f : ℂ → ℂ)
    (hf : ∀ z, z * (f (z^3) - f (-(z^3))) =
      2 * ((Complex.exp (z^2) + omega3 * Complex.exp (omega3*z^2) +
        omega3^2 * Complex.exp (omega3^2*z^2))/3))
    (a : ℂ) (ha : ‖a‖ = 1) (hc : 1/2 < (a^2).re) :
    ∀ᶠ t : ℝ in atTop,
      (1/3 : ℝ) * Real.exp ((a^2).re*t^2) ≤ t * ‖f (a^3 * (t:ℂ)^3) - f (-(a^3 * (t:ℂ)^3))‖ ∧
      t * ‖f (a^3 * (t:ℂ)^3) - f (-(a^3 * (t:ℂ)^3))‖ ≤ 2 * Real.exp ((a^2).re*t^2) := by
  have ⟨hb1,hb2⟩ := rootSum_dominant a ha hc
  filter_upwards [exp_square_small hb1 (1/4) (by norm_num),
    exp_square_small hb2 (1/4) (by norm_num), eventually_ge_atTop (1:ℝ)] with t h1 h2 ht
  let z : ℂ := a * (t:ℂ)
  have hnorm : ‖z‖ = t := by simp [z, ha, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hn1 : ‖Complex.exp (z^2)‖ = Real.exp ((a^2).re*t^2) := by
    rw [norm_exp, show z^2 = a^2 * (↑(t^2) : ℂ) by simp [z, mul_pow], re_mul_ofReal]
  have hn2 : ‖omega3 * Complex.exp (omega3*z^2)‖ = Real.exp ((omega3 * a^2).re*t^2) := by
    rw [norm_mul, omega3_norm, one_mul, norm_exp, show omega3*z^2 =
      (omega3*a^2) * (↑(t^2) : ℂ) by simp [z,mul_pow,mul_assoc], re_mul_ofReal]
  have hn3 : ‖omega3^2 * Complex.exp (omega3^2*z^2)‖ = Real.exp ((omega3^2 * a^2).re*t^2) := by
    rw [norm_mul, norm_pow, omega3_norm, one_pow, one_mul, norm_exp, show omega3^2*z^2 =
      (omega3^2*a^2) * (↑(t^2) : ℂ) by simp [z,mul_pow,mul_assoc], re_mul_ofReal]
  have H := congrArg norm (hf z)
  rw [norm_mul, hnorm, norm_mul, norm_div, show ‖(2:ℂ)‖ = 2 by norm_num,
    show ‖(3:ℂ)‖ = 3 by norm_num, show z^3 = a^3*(t:ℂ)^3 by simp [z,mul_pow]] at H
  rw [H]
  have hu := (norm_add_le (Complex.exp (z^2) + omega3 * Complex.exp (omega3*z^2))
    (omega3^2 * Complex.exp (omega3^2*z^2))).trans
    (add_le_add (norm_add_le (Complex.exp (z^2)) (omega3 * Complex.exp (omega3*z^2))) le_rfl)
  have hl := norm_add_le (Complex.exp (z^2) + omega3 * Complex.exp (omega3*z^2) +
    omega3^2 * Complex.exp (omega3^2*z^2))
    (-(omega3 * Complex.exp (omega3*z^2)) - omega3^2 * Complex.exp (omega3^2*z^2))
  rw [show (Complex.exp (z^2) + omega3 * Complex.exp (omega3*z^2) +
    omega3^2 * Complex.exp (omega3^2*z^2)) +
    (-(omega3 * Complex.exp (omega3*z^2)) - omega3^2 * Complex.exp (omega3^2*z^2)) =
    Complex.exp (z^2) by ring] at hl
  have hsmall : ‖-(omega3 * Complex.exp (omega3*z^2)) - omega3^2 * Complex.exp (omega3^2*z^2)‖ ≤
      ‖omega3 * Complex.exp (omega3*z^2)‖ + ‖omega3^2 * Complex.exp (omega3^2*z^2)‖ := by
    simpa only [norm_neg] using norm_sub_le (-(omega3 * Complex.exp (omega3*z^2))) _
  rw [hn1, hn2, hn3] at hu
  rw [hn1] at hl
  rw [hn2, hn3] at hsmall
  constructor <;> linarith only [hu, hl, hsmall, h1, h2, (Real.exp_pos ((a^2).re*t^2)).le]

def direction (c : ℝ) : ℂ := ⟨Real.sqrt ((1+c)/2), Real.sqrt ((1-c)/2)⟩

theorem direction_properties (c : ℝ) (h0 : -1 ≤ c) (h1 : c ≤ 1) :
    ‖direction c‖ = 1 ∧ ((direction c)^2).re = c ∧
      ((direction c)^3).re = (2*c-1)*Real.sqrt ((1+c)/2) := by
  have H1 := Real.sq_sqrt (show 0 ≤ (1+c)/2 by linarith)
  have H2 := Real.sq_sqrt (show 0 ≤ (1-c)/2 by linarith)
  refine ⟨?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    simp only [Complex.sq_norm, normSq_apply, direction]
    nlinarith only [H1,H2]
  · simp only [pow_two, mul_re, direction]
    nlinarith only [H1,H2]
  · rw [pow_succ, pow_two]
    simp only [mul_re, mul_im, direction]
    nlinarith only [congrArg (fun x : ℝ => Real.sqrt ((1+c)/2) * x) H1,
      congrArg (fun x : ℝ => Real.sqrt ((1+c)/2) * x) H2]

/-- The two unit directions give a negative exponent in the real-axis estimate. -/
theorem axis_bounds {f : ℂ → ℂ}
    (hodd : ∀ z, z * (f (z^3) - f (-(z^3))) =
      2 * ((Complex.exp (z^2) + omega3 * Complex.exp (omega3*z^2) +
        omega3^2 * Complex.exp (omega3^2*z^2))/3))
    (hgap : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ →
      (‖f 1‖^2 - ‖f (-1)‖^2) * (z.re/‖z‖^2) * ‖f z‖ ≤ 2 * ‖f 1‖^2 * ‖f z - f (-z)‖)
    (hgap0 : 0 < ‖f 1‖^2 - ‖f (-1)‖^2)
    (hmon : ∀ z : ℂ, 0 < z.re → ‖f (-z)‖ ≤ ‖f z‖)
    (hbd : ∀ (x : ℝ), 0 ≤ x → ∀ u v : ℂ, ‖u‖=1 → ‖v‖=1 → 0 ≤ u.re → v.re ≤ 1/2 →
      ‖f (-(x:ℂ))‖ * ‖f (v*x)‖^8 ≤ ‖f x‖^3 * ‖f (u*x)‖^6) :
    (∀ᶠ t : ℝ in atTop, t * ‖f ((t:ℂ)^3)‖ ≤ Real.exp (2*t^2)) ∧
      ∀ᶠ t : ℝ in atTop, t * ‖f (-((t:ℂ)^3))‖ ≤ Real.exp (-(1/100)*t^2) := by
  let g := ‖f 1‖^2 - ‖f (-1)‖^2
  have Hg : 0 < g := hgap0
  have Hpos : 0 < ‖f 1‖ := by by_contra! h; have := norm_nonneg (f 1); dsimp [g] at Hg; nlinarith
  have both (a : ℂ) (ha : ‖a‖ = 1) (hc : 1/2 < (a^2).re) (hr : 0 < (a^3).re) :
      ∃ K > 0, ∀ᶠ t : ℝ in atTop,
        ‖f (a^3 * (t:ℂ)^3)‖ ≤ K * t^2 * Real.exp ((a^2).re*t^2) ∧
        Real.exp ((a^2).re*t^2) ≤ 6*t*‖f (a^3 * (t:ℂ)^3)‖ := by
    let K := 4 * ‖f 1‖^2 / (g * (a^3).re)
    refine ⟨K, by positivity, ?_⟩
    filter_upwards [odd_growth f hodd a ha hc, eventually_ge_atTop (1:ℝ)] with t ht ht1
    have tp : 0 < t := by linarith
    let z := a^3 * (t:ℂ)^3
    have hre : z.re = (a^3).re*t^3 := by simp [z, ← ofReal_pow]
    have hn : ‖z‖ = t^3 := by simp [z, norm_pow, ha, Complex.norm_real, Real.norm_of_nonneg tp.le]
    have hrs : 0 < z.re := by rw [hre]; positivity
    have HG := hgap z hrs (by rw [hn]; exact one_le_pow₀ ht1)
    have hscale : z.re/‖z‖^2 = (a^3).re/t^3 := by rw [hre,hn]; field_simp
    rw [hscale] at HG
    change g * ((a^3).re/t^3) * ‖f z‖ ≤ _ at HG
    have H := (mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2 * ‖f 1‖^2 by positivity))
    have U := (mul_le_mul_of_nonneg_right HG (show 0 ≤ t by positivity)).trans (by nlinarith only [H] :
      2 * ‖f 1‖^2 * ‖f z - f (-z)‖ * t ≤ 2 * ‖f 1‖^2 * (2 * Real.exp ((a^2).re*t^2)))
    have T : g * ((a^3).re/t^3) * ‖f z‖ * t =
        g * (a^3).re * ‖f z‖ / t^2 := by field_simp
    rw [T, div_le_iff₀ (by positivity)] at U
    constructor
    ·
      -- Divide by the positive gap at one.
      dsimp [K]
      have hp : 0 < g*(a^3).re := by positivity
      have h := (le_div_iff₀ hp).mpr (show ‖f z‖ * (g*(a^3).re) ≤
          4*‖f 1‖^2 * t^2 * Real.exp ((a^2).re*t^2) by nlinarith only [U])
      rwa [show 4*‖f 1‖^2 * t^2 * Real.exp ((a^2).re*t^2) / (g*(a^3).re) =
        (4*‖f 1‖^2 / (g*(a^3).re))*t^2*Real.exp ((a^2).re*t^2) by ring] at h
    · have htri := (norm_sub_le (f z) (f (-z))).trans (add_le_add le_rfl (hmon z hrs))
      have := mul_le_mul_of_nonneg_left htri tp.le
      nlinarith only [ht.1, this]
  obtain ⟨K0, hK0, H0⟩ := both 1 (by simp) (by norm_num) (by norm_num)
  let a := direction (51/100)
  let b := direction (153/200)
  have ⟨an, ar, a3r⟩ := direction_properties (51/100) (by norm_num) (by norm_num)
  have ⟨bn, br, b3r⟩ := direction_properties (153/200) (by norm_num) (by norm_num)
  change ‖a‖=1 at an
  change ‖b‖=1 at bn
  change (a^2).re = _ at ar
  change (b^2).re = _ at br
  change (a^3).re = _ at a3r
  change (b^3).re = _ at b3r
  have a3p : 0 < (a^3).re := by rw [a3r]; positivity
  have b3p : 0 < (b^3).re := by rw [b3r]; positivity
  have b3b : (b^3).re ≤ 1/2 := by
    rw [b3r]
    have H : Real.sqrt ((1+(153/200:ℝ))/2) ≤ 50/53 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 50/53)).mp
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  obtain ⟨K1,hK1,H1⟩ := both a an (by rw [ar]; norm_num) a3p
  obtain ⟨_,_,H2⟩ := both b bn (by rw [br]; norm_num) b3p
  simp only [one_pow, one_re, one_mul] at H0
  rw [ar] at H1
  rw [br] at H2
  constructor
  · filter_upwards [H0, rpow_gaussian_absorb 3 (b := 1/2) (by norm_num),
      eventually_ge_atTop (max 1 (2*K0))] with t ht hs hT
    have ht1 : 1 ≤ t := (le_max_left _ _).trans hT
    have hk : K0 ≤ Real.exp ((1/2)*t^2) := by
      have hh := Real.add_one_le_exp ((1/2)*t^2)
      nlinarith only [hh, (le_max_right 1 _).trans hT, mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ t by linarith)]
    calc
      _ ≤ t * (K0*t^2 * Real.exp (t^2)) := mul_le_mul_of_nonneg_left ht.1 (by linarith)
      _ = K0 * t^3 * Real.exp (t^2) := by ring
      _ ≤ (Real.exp ((1/2)*t^2) * Real.exp ((1/2)*t^2)) * Real.exp (t^2) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  · let K := K0^3 * K1^6 * 6^8
    filter_upwards [H0, H1, H2, rpow_gaussian_absorb 27 (b := 1/50) (by norm_num),
      eventually_ge_atTop (max 1 (50*K))] with t ht0 htA htB htP htK
    have ht1 : 1 ≤ t := (le_max_left _ _).trans htK
    have htpos : 0 < t := by linarith
    have ht0p : 0 ≤ t := htpos.le
    let x := t^3
    let A := ‖f (a^3 * (t:ℂ)^3)‖
    let B := ‖f (b^3 * (t:ℂ)^3)‖
    let E := ‖f (-((t:ℂ)^3))‖
    have H := hbd x (by dsimp [x]; positivity) (a^3) (b^3)
      (by simp [norm_pow,an]) (by simp [norm_pow,bn]) a3p.le b3b
    dsimp [x] at H
    push_cast at H
    change E * B^8 ≤ _ at H
    have Hmin : Real.exp ((153/200)*t^2)^8 ≤ (6*t)^8 * B^8 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) htB.2 8
    have Hmax : ‖f ((t:ℂ)^3)‖^3 * A^6 ≤
        (K0*t^2*Real.exp (t^2))^3*(K1*t^2*Real.exp ((51/100)*t^2))^6 := by
      gcongr
      · exact ht0.1
      · exact htA.1
    have HF : E * Real.exp ((153/200)*t^2)^8 ≤
        (K0*t^2*Real.exp (t^2))^3*(K1*t^2*Real.exp ((51/100)*t^2))^6*(6*t)^8 := by
      calc
        _ ≤ E*((6*t)^8*B^8) := mul_le_mul_of_nonneg_left Hmin (norm_nonneg _)
        _ = (E*B^8)*(6*t)^8 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (H.trans Hmax) (by positivity)
    have HR : E ≤ K*t^26*Real.exp (-(3/50)*t^2) := by
      simp only [← Real.exp_nat_mul, Nat.cast_ofNat] at HF
      apply le_of_mul_le_mul_right (a := Real.exp (8*((153/200)*t^2))) _ (Real.exp_pos _)
      calc
        _ ≤ _ := HF
        _ = K*t^26*(Real.exp (3*t^2)*Real.exp (6*((51/100)*t^2))) := by
          dsimp [K]
          simp only [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
          ring
        _ = _ := by
          have HE : Real.exp (3*t^2)*Real.exp (6*((51/100)*t^2)) =
              Real.exp (-(3/50)*t^2) * Real.exp (8*((153/200)*t^2)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          rw [HE]; ring
    have hk : K ≤ Real.exp ((1/50)*t^2) := by
      have hh := Real.add_one_le_exp ((1/50)*t^2)
      nlinarith only [hh, (le_max_right 1 _).trans htK,
        mul_nonneg (sub_nonneg.mpr ht1) ht0p]
    change t * E ≤ _
    calc
      _ ≤ t *(K*t^26*Real.exp (-(3/50)*t^2)) := mul_le_mul_of_nonneg_left HR ht0p
      _ = K*t^27*Real.exp (-(3/50)*t^2) := by ring
      _ ≤ Real.exp ((1/50)*t^2)*Real.exp ((1/50)*t^2)*Real.exp (-(3/50)*t^2) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith only [sq_nonneg t]

open MeasureTheory

/- The Laplace transform is holomorphic throughout the half-plane of exponential convergence. -/

def lap (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, Complex.exp (-s * (t : ℂ)) * g t

theorem exp_weight_integrable {b : ℝ} (hb : 0 < b) {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => t^p * Real.exp (-b*t)) (Ioi 0) := by
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow hp (p := 1) (by norm_num) hb

theorem lap_integrable {g : ℝ → ℂ} {M B : ℝ} (_hM : 0 ≤ M) (hg : Measurable g)
    (h : ∀ t > 0, ‖g t‖ ≤ M * Real.exp (B*t)) {s : ℂ} (hs : B < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * g t) (Ioi 0) := by
  have H := (exp_weight_integrable (sub_pos.mpr hs) (p := 0) (by norm_num)).const_mul M
  refine H.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  simp only [Set.mem_Ioi] at ht
  rw [norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero, Real.rpow_zero, one_mul]
  calc
    _ ≤ Real.exp (-s.re*t) * (M * Real.exp (B*t)) := mul_le_mul_of_nonneg_left (h t ht) (by positivity)
    _ = _ := by rw [← mul_left_comm M, ← Real.exp_add]; ring_nf

theorem lap_analytic {g : ℝ → ℂ} {M B : ℝ} (hM : 0 ≤ M) (hg : Measurable g)
    (h : ∀ t > 0, ‖g t‖ ≤ M * Real.exp (B*t)) :
    AnalyticOnNhd ℂ (lap g) {s | B < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  change B < s.re at hs
  let b := (B+s.re)/2
  have hb : B < b := by dsimp [b]; linarith
  let U : Set ℂ := {z | b < z.re}
  have hU : U ∈ 𝓝 s := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show b < s.re by dsimp [b]; linarith)
  have HI := (exp_weight_integrable (sub_pos.mpr hb) (p := 1) (by norm_num)).const_mul M
  have heA := ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (t : ℝ) => Complex.exp (-z * (t : ℂ)) * g t)
    (F' := fun z (t : ℝ) => -(t : ℂ) * Complex.exp (-z * (t : ℂ)) * g t)
    hU (Eventually.of_forall (fun _ => by fun_prop)) (lap_integrable hM hg h hs)
    (by fun_prop) ?_ HI ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [heA] with t ht z hz
    change 0 < t at ht
    change b < z.re at hz
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero, Real.rpow_one]
    calc
      _ ≤ t * Real.exp (-z.re*t) * (M * Real.exp (B*t)) :=
        mul_le_mul_of_nonneg_left (h t ht) (by positivity)
      _ = M * (t * Real.exp (-(z.re-B)*t)) := by
        rw [show -(z.re-B)*t = -z.re*t+B*t by ring, Real.exp_add]
        ring
      _ ≤ _ := by
        gcongr
  · refine Eventually.of_forall fun t z _ => ?_
    have H := (((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp).mul_const (g t)
    simpa [mul_assoc, mul_comm, mul_left_comm] using H

theorem exponential_majorant {B : ℝ} {g : ℝ → ℂ}
    (h : ∀ᶠ t : ℝ in atTop, ‖g t‖ ≤ Real.exp (B*t))
    (hbounded : ∀ T > 0, ∃ M ≥ 0, ∀ t ∈ Set.Ioc 0 T, ‖g t‖ ≤ M) :
    ∃ M ≥ 0, ∀ t > 0, ‖g t‖ ≤ M * Real.exp (B*t) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  let T' := max T 1
  obtain ⟨M, hM, hMb⟩ := hbounded T' (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨max 1 (M * Real.exp (|B| * T')), (le_max_left _ _).trans' zero_le_one, ?_⟩
  intro t ht
  by_cases htT : T' ≤ t
  · have hh := hT t ((le_max_left _ _).trans htT)
    exact hh.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · have h1 := hMb t ⟨ht, le_of_not_ge htT⟩
    have HE : 1 ≤ Real.exp (|B| * T') * Real.exp (B*t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hB := le_abs_self (-B)
      rw [abs_neg] at hB
      have hh := mul_le_mul_of_nonneg_right hB ht.le
      have h2 := mul_le_mul_of_nonneg_left (le_of_not_ge htT) (abs_nonneg B)
      linarith
    refine h1.trans ((le_mul_of_one_le_right hM HE).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem power_majorant (p : ℝ) (hp : 0 ≤ p) {B : ℝ} (hB : 0 < B) :
    ∃ M ≥ 0, ∀ t > 0, ‖((t^p : ℝ) : ℂ)‖ ≤ M * Real.exp (B*t) := by
  apply exponential_majorant
  · filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop p hB).bound (show 0 < (1:ℝ) by norm_num),
      eventually_ge_atTop (0 : ℝ)] with x hx hx0
    simpa [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
      Real.norm_of_nonneg (Real.exp_pos _).le] using hx
  · intro T hT
    refine ⟨T^p, Real.rpow_nonneg hT.le _, fun t ht => ?_⟩
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact Real.rpow_le_rpow ht.1.le ht.2 hp

theorem analytic_eq_on_ray {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U)
    (a b : ℂ) (ha : a ∈ U) (hb : b ≠ 0)
    (he : ∀ t : ℝ, 0 < t → t ≤ 1 → f (a + (t : ℂ)*b) = g (a + (t : ℂ)*b)) :
    EqOn f g U := by
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hU ha ?_
  rw [frequently_iff_seq_forall]
  let u : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [show u = (fun r : ℝ => r⁻¹) ∘ (fun n : ℕ => (n:ℝ)+1) by funext n; simp [u, one_div]]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨fun n => a + (u n : ℂ)*b, ?_, fun n => he (u n) (by dsimp [u]; positivity) ?_⟩
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp hu).mul_const b)
    · apply Set.mem_compl_singleton_iff.mpr
      intro h
      exact (mul_ne_zero (ofReal_ne_zero.mpr (show 0 < u n by dsimp [u]; positivity).ne') hb) (by linear_combination h)
  · change 1/((n:ℝ)+1) ≤ 1
    exact div_le_one_of_le₀ (by linarith only [show (0:ℝ) ≤ n by positivity]) (by positivity)

theorem lap_power {p : ℝ} (hp : 0 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    lap (fun t : ℝ => ((t^p : ℝ) : ℂ)) s =
      s ^ (-(↑(p+1) : ℂ)) * (Real.Gamma (p+1) : ℂ) := by
  let U : Set ℂ := {z | 0 < z.re}
  have A : AnalyticOnNhd ℂ (lap (fun t : ℝ => ((t^p : ℝ) : ℂ))) U := by
    intro z hz
    change 0 < z.re at hz
    obtain ⟨M, hM, H⟩ := power_majorant p hp (half_pos hz)
    exact lap_analytic hM (by fun_prop) H z (by linarith : z.re/2 < z.re)
  have D : AnalyticOnNhd ℂ (fun z : ℂ => z ^ (-(↑(p+1) : ℂ)) * (Real.Gamma (p+1) : ℂ)) U := by
    intro z hz
    have hz' : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    have O : AnalyticOnNhd ℂ Complex.log Complex.slitPlane :=
      DifferentiableOn.analyticOnNhd (fun _ hw => (Complex.differentiableAt_log hw).differentiableWithinAt)
        Complex.isOpen_slitPlane
    have H := ((O z hz').mul (analyticAt_const (v := -(↑(p+1):ℂ)))).cexp.mul
      (analyticAt_const (v := (Real.Gamma (p+1) : ℂ)))
    refine H.congr ?_
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz'] with w hw
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw)]
    rfl
  apply analytic_eq_on_ray A D (convex_halfSpace_re_gt 0).isPreconnected 1 1
    (by simp [U]) one_ne_zero _ hs
  intro x hx _
  rw [mul_one, ← ofReal_one, ← ofReal_add]
  let r := 1+x
  have hr' : 0 < r := by dsimp [r]; linarith
  change lap (fun t : ℝ => ((t^p : ℝ) : ℂ)) (r : ℂ) =
    (r : ℂ)^(-(↑(p+1) : ℂ)) * (Real.Gamma (p+1) : ℂ)
  calc
    _ = ∫ t : ℝ in Set.Ioi 0, (t:ℂ) ^ ((↑(p+1):ℂ)-1) * Complex.exp (-((r:ℂ)*(t:ℂ))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have htn : 0 ≤ t := ht.le
      simp only [neg_mul]
      rw [show (↑(p+1):ℂ)-1 = (p:ℂ) by push_cast; ring, ← ofReal_cpow htn, mul_comm]
    _ = _ := by
      rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi (by simp; linarith) hr',
        one_div, Complex.inv_cpow_ofReal_nonneg hr'.le, ← Complex.cpow_neg, Complex.Gamma_ofReal]

/- Rotating the transform cancels the even-indexed terms and leaves a geometric series. -/

def onAxis (c : ℕ → ℝ) (ε : ℂ) (t : ℝ) : ℂ :=
  (Real.sqrt t : ℂ) * series c (ε * (Real.sqrt t : ℂ)^3)

theorem onAxis_measurable (c : ℕ → ℝ) (hc : ∀ j, c j ∈ Set.Icc 0 (coefficientBound j))
    (e : ℂ) : Measurable (onAxis c e) := by
  unfold onAxis
  have H := measurable_series c hc
  exact (by fun_prop : Measurable (fun t : ℝ => (Real.sqrt t:ℂ))).mul (H.comp (by fun_prop))

theorem axis_majorant (c : ℕ → ℝ) (hc : ∀ j, c j ∈ Set.Icc 0 (coefficientBound j))
    (ε : ℂ) (hε : ‖ε‖ = 1) (b : ℝ)
    (h : ∀ᶠ t : ℝ in atTop, t * ‖series c (ε * (t : ℂ)^3)‖ ≤ Real.exp (b*t^2)) :
    ∃ M ≥ 0, ∀ t > 0, ‖onAxis c ε t‖ ≤ M * Real.exp (b*t) := by
  apply exponential_majorant
  · filter_upwards [Real.tendsto_sqrt_atTop.eventually h, eventually_ge_atTop (0:ℝ)] with x hx h0
    simpa [onAxis, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x),
      Real.sq_sqrt h0] using hx
  · intro T hT
    let r := (Real.sqrt T)^3
    refine ⟨Real.sqrt T * (4000*(1+r+r^2*Real.exp r)), by dsimp [r]; positivity, ?_⟩
    intro x hx
    have H := Real.sqrt_le_sqrt hx.2
    have ht := norm_nonneg (series c (ε * (Real.sqrt x : ℂ)^3))
    simp only [onAxis, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
    have hr : ‖ε * (Real.sqrt x : ℂ)^3‖ ≤ r := by
      simpa [r,hε, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
        using pow_le_pow_left₀ (Real.sqrt_nonneg x) H 3
    apply mul_le_mul H _ ht (Real.sqrt_nonneg T)
    refine (series_norm_bound c hc _).trans ?_
    gcongr

def exponent (j : ℕ) : ℝ := ((3 : ℝ)*j+1)/2

def momentTerm (c : ℕ → ℝ) (j : ℕ) (s : ℂ) : ℂ :=
  (c j : ℂ) * (-1:ℂ)^j * (s ^ (-(↑(exponent j+1) : ℂ)) * (Real.Gamma (exponent j+1) : ℂ))

theorem axis_term (t : ℝ) (ht : 0 ≤ t) (ε : ℂ) (j : ℕ) :
    (Real.sqrt t : ℂ) * (ε * (Real.sqrt t : ℂ)^3)^j =
      ε^j * ((t ^ exponent j : ℝ) : ℂ) := by
  rw [mul_pow, ← pow_mul, mul_left_comm, ← pow_succ']
  have H : (Real.sqrt t)^(3*j+1) = t ^ exponent j := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
    congr 1
    unfold exponent
    push_cast
    ring
  exact congrArg (fun x : ℂ => ε^j * x) (by exact_mod_cast H)

theorem lap_hasSum (c : ℕ → ℝ) (hc : ∀ j, c j ∈ Set.Icc 0 (coefficientBound j))
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ t > 0, ‖onAxis c 1 t‖ ≤ M * Real.exp (2*t))
    {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun j => momentTerm c j s) (lap (onAxis c (-1)) s) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let A (t : ℝ) := Complex.exp (-s*(t:ℂ))
  let p (j : ℕ) (t : ℝ) : ℝ := c j * t^exponent j
  let g (j : ℕ) (t : ℝ) : ℂ := A t * ((c j : ℂ) * (-1:ℂ)^j) * (t^exponent j : ℝ)
  let B (j : ℕ) (t : ℝ) : ℝ := Real.exp (-s.re*t) * p j t
  have seriesA (ε : ℂ) (t : ℝ) (ht : 0 ≤ t) :
      HasSum (fun j : ℕ => ε^j * (p j t : ℂ)) (onAxis c ε t) := by
    have hh := ((summable_series c hc (ε * (Real.sqrt t : ℂ)^3)).hasSum).mul_left (Real.sqrt t : ℂ)
    refine hh.congr_fun (fun j => ?_)
    rw [show (Real.sqrt t:ℂ) * ((c j:ℂ) * (ε * (Real.sqrt t : ℂ)^3)^j) =
        (c j:ℂ) * ((Real.sqrt t:ℂ) * (ε * (Real.sqrt t : ℂ)^3)^j) by ring, axis_term t ht]
    simp [p]
    ring
  have Hsum (t : ℝ) (ht : 0 ≤ t) :
      HasSum (B · t) (Real.exp (-s.re*t) * ‖onAxis c 1 t‖) := by
    have hh : HasSum (fun j => (p j t : ℂ)) (onAxis c 1 t) := by simpa using seriesA 1 t ht
    have hh' : HasSum (fun j => p j t) (onAxis c 1 t).re := by
      simpa only [ofReal_re] using Complex.hasSum_re hh
    have hh0 : 0 ≤ (onAxis c 1 t).re := by
      rw [← hh'.tsum_eq]
      exact tsum_nonneg fun j => mul_nonneg (hc j).1 (Real.rpow_nonneg ht _)
    have hhi : (onAxis c 1 t).im = 0 := by
      exact (Complex.hasSum_im hh).unique (by simpa only [ofReal_im] using
        (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0))
    have hhr : ‖onAxis c 1 t‖ = (onAxis c 1 t).re := by
      have hE : (↑((onAxis c 1 t).re):ℂ) = onAxis c 1 t := by apply Complex.ext <;> simp [hhi]
      conv_lhs => rw [← hE, Complex.norm_real,Real.norm_of_nonneg hh0]
    rw [hhr]
    exact hh'.mul_left _
  have heA := ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))
  have hb : Integrable (fun t => ∑' j, B j t) μ := by
    have hh := lap_integrable hM (g := onAxis c 1) (onAxis_measurable c hc _) h hs
    refine hh.norm.congr ?_
    filter_upwards [heA] with t ht
    rw [(Hsum t ht.le).tsum_eq, norm_mul, Complex.norm_exp]
    congr 2
    simp [mul_re]
  have HD := hasSum_integral_of_dominated_convergence (μ := μ) (F := g)
    (f := fun t => A t * onAxis c (-1) t) B (fun _ => by dsimp [g,A]; fun_prop)
    (fun j => heA.mono fun t ht => ?_) (heA.mono fun t ht => (Hsum t ht.le).summable) hb
    (heA.mono fun t ht => (seriesA (-1) t ht.le).mul_left (A t) |>.congr_fun fun j => by
      simp only [p, g, ofReal_mul]
      ring)
  · refine HD.congr_fun fun j => ?_
    symm
    change (∫ t, g j t ∂μ) = _
    have hp : 0 ≤ exponent j := by unfold exponent; positivity
    have J := lap_power hp (s := s) (by linarith)
    simp only [g, A]
    rw [show (fun t : ℝ => Complex.exp (-s*↑t) * (↑(c j) * (-1:ℂ)^j) * (↑(t^exponent j : ℝ))) =
      fun (t : ℝ) => (↑(c j) * (-1:ℂ)^j) * (Complex.exp (-s*↑t) * (↑(t^exponent j : ℝ))) by
        funext t; ring, MeasureTheory.integral_const_mul, ← lap, J, momentTerm]
  · have htn : 0 ≤ t := ht.le
    simp [g,A,B,p, norm_pow, Complex.norm_exp, mul_re,
      Complex.norm_real, Real.norm_of_nonneg (hc j).1, Real.norm_of_nonneg (Real.rpow_nonneg htn _),
      mul_assoc]

def tau : ℂ := -omega3^2

theorem tau_real : tau.re = 1/2 := by norm_num [tau, omega3_sq, neg_re]

theorem tau_rot : omega3^2 * tau = -omega3 := by
  unfold tau
  rw [mul_neg, ← pow_add, show (2+2 : ℕ) = 3+1 by decide, pow_add, omega3_cube, one_mul, pow_one]

theorem tau_exp : tau = Complex.exp ((Real.pi:ℂ)/3 * I) := by
  rw [show ((Real.pi:ℂ)/3)*I = ((Real.pi/3:ℝ):ℂ)*I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_pi_div_three, Real.sin_pi_div_three]
  rw [tau,omega3_sq]
  apply Complex.ext <;> norm_num [mul_re, mul_im]

theorem tau_rot_exp : omega3^2 * tau = Complex.exp (-((Real.pi:ℂ)/3 * I)) := by
  rw [show -(((Real.pi:ℂ)/3)*I) = ((-(Real.pi/3):ℝ):ℂ)*I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three,
    tau_rot]
  apply Complex.ext <;> norm_num [omega3, mul_re, mul_im]

theorem rotated_power (j : ℕ) (x : ℝ) (hx : 0 < x) :
    (omega3^2 * ((x:ℂ)*tau)) ^ (-(↑(exponent j+1) : ℂ)) =
      (((x:ℂ)*tau) ^ (-(↑(exponent j+1) : ℂ))) * (-1:ℂ)^(j+1) := by
  let e : ℂ := ((Real.pi:ℂ)/3)*I
  have he : e.im = Real.pi/3 := by simp [e, div_ofNat_re]
  have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have he' : (Complex.exp e) ≠ 0 := Complex.exp_ne_zero _
  rw [show omega3^2 * ((x:ℂ)*tau) = (x:ℂ) * Complex.exp (-e) by rw [mul_left_comm,tau_rot_exp],
    show tau = Complex.exp e from tau_exp]
  rw [cpow_def_of_ne_zero (mul_ne_zero hn (Complex.exp_ne_zero _)),
    cpow_def_of_ne_zero (mul_ne_zero hn he'), log_ofReal_mul hx (Complex.exp_ne_zero _),
    log_ofReal_mul hx he', log_exp (by rw [neg_im, he]; linarith [Real.pi_pos])
      (by rw [neg_im, he]; linarith [Real.pi_pos]),
    log_exp (by rw [he]; linarith [Real.pi_pos]) (by rw [he]; linarith [Real.pi_pos])]
  calc
    _ = Complex.exp (((Real.log x : ℂ)+e) * (-(↑(exponent j+1) : ℂ)) +
          ((j+1 : ℕ):ℂ)*((Real.pi:ℂ)*I)) := by
      congr 1
      unfold e exponent
      push_cast
      ring
    _ = _ := by rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- Rotation through minus one third of a turn in the half-plane of convergence. -/
theorem lap_pair (c : ℕ → ℝ) (hc : ∀ j, c j ∈ Set.Icc 0 (coefficientBound j))
    (hodd : ∀ k, c (2*k+1) = 1 / ((3*k+2)! : ℝ))
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ t > 0, ‖onAxis c 1 t‖ ≤ M * Real.exp (2*t))
    (x : ℝ) (hx : 4 < x) :
    let s := (x : ℂ)*tau
    (s^3-1)*(lap (onAxis c (-1)) s + lap (onAxis c (-1)) (omega3^2*s)) = -2 := by
  let s := (x : ℂ)*tau
  have hs : 2 < s.re := by simp [s, tau_real, mul_re]; linarith
  have hs' : 2 < (omega3^2 * s).re := by
    change 2 < (omega3^2*((x:ℂ)*tau)).re
    rw [mul_left_comm, tau_rot]
    simp [omega3,mul_re]
    linarith
  have hsN : 1 < ‖s‖ := lt_of_lt_of_le (by linarith : 1 < s.re) (Complex.re_le_norm _)
  have hs0 : s ≠ 0 := by intro h; rw [h,zero_re] at hs; linarith
  have hs3 : s^3 - 1 ≠ 0 := by
    intro hh
    have hh' := congrArg norm (sub_eq_zero.mp hh)
    rw [norm_pow, norm_one] at hh'
    exact (ne_of_gt (one_lt_pow₀ hsN (by decide : (3:ℕ) ≠ 0))) hh'
  let r := (s^3)⁻¹
  have hr : ‖r‖ < 1 := by
    rw [norm_inv, norm_pow, inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ hsN (by decide))
  have J := mod_two_series ((lap_hasSum c hc hM h hs).add (lap_hasSum c hc hM h hs'))
  have J' := (hasSum_geometric_of_norm_lt_one hr).mul_left ((-2:ℂ)*r)
  have H := J.unique (J'.congr_fun (fun k => ?_))
  · dsimp only
    rw [H]
    dsimp [r]
    field_simp [hs0,hs3]
    ring
  · change (_ + _) + (_ + _) = (-2:ℂ)*r*r^k
    have hrot := rotated_power (2*k) x (by linarith)
    have hrot' := rotated_power (2*k+1) x (by linarith)
    change (omega3^2*s) ^ (-(↑(exponent (2*k)+1) : ℂ)) =
      s ^ (-(↑(exponent (2*k)+1) : ℂ))* (-1:ℂ)^(2*k+1) at hrot
    change (omega3^2*s) ^ (-(↑(exponent (2*k+1)+1) : ℂ)) =
      s ^ (-(↑(exponent (2*k+1)+1) : ℂ))* (-1:ℂ)^((2*k+1)+1) at hrot'
    have hne : (-1:ℂ)^(2*k) = 1 := by rw [pow_mul]; norm_num
    have hq : exponent (2*k+1)+1 = ((3*k+2:ℕ):ℝ)+1 := by
      unfold exponent
      push_cast
      ring
    unfold momentTerm
    rw [hrot, hrot']
    have hone : (-1:ℂ)^(2*k+1) = -1 := by rw [pow_succ, hne, one_mul]
    have htwo : (-1:ℂ)^((2*k+1)+1) = 1 := by rw [pow_succ, hone]; norm_num
    simp only [hne, hone, htwo, mul_one]
    rw [hodd, hq, Real.Gamma_nat_eq_factorial]
    simp only [ofReal_div, ofReal_one, ofReal_natCast, ofReal_add]
    rw [show ((3*k+2:ℕ):ℂ)+1 = ((3*k+3:ℕ):ℂ) by push_cast; ring]
    simp only [cpow_neg, cpow_natCast]
    have hnF : ((3*k+2)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hrp : r * r^k = (s^(3*k+3))⁻¹ := by
      rw [← pow_succ']
      change ((s^3)⁻¹)^(k+1) = _
      rw [inv_pow, ← pow_mul, show 3*(k+1)=3*k+3 by omega]
    rw [mul_assoc (-2:ℂ), hrp]
    field_simp [hnF]
    ring

theorem no_decay_series (c : ℕ → ℝ) (hc : ∀ j, c j ∈ Set.Icc 0 (coefficientBound j))
    (hodd : ∀ k, c (2*k+1) = 1 / ((3*k+2)! : ℝ))
    (hplus : ∀ᶠ t : ℝ in atTop, t * ‖series c ((t:ℂ)^3)‖ ≤ Real.exp (2*t^2))
    (hminus : ∀ᶠ t : ℝ in atTop, t * ‖series c (-((t:ℂ)^3))‖ ≤ Real.exp (-(1/100)*t^2)) : False := by
  obtain ⟨M,hM,H⟩ := axis_majorant c hc 1 (by simp) 2 (by simpa using hplus)
  obtain ⟨N,hN,H'⟩ := axis_majorant c hc (-1) (by simp) (-(1/100)) (by simpa using hminus)
  let I := lap (onAxis c (-1))
  let r := omega3^2
  let U : Set ℂ := {s | -(1/100 : ℝ) < s.re}
  let W : Set ℂ := U ∩ (fun s : ℂ => r*s) ⁻¹' U
  have A : AnalyticOnNhd ℂ I U := lap_analytic hN
    (onAxis_measurable c hc _) H'
  have C : Convex ℝ U := convex_halfSpace_re_gt _
  have Wc : Convex ℝ W := C.inter (C.linear_preimage (LinearMap.mulLeft ℝ r))
  have A' : AnalyticOnNhd ℂ (fun s => I (r*s)) W := by
    intro s hs
    exact (A (r*s) hs.2).comp (by fun_prop)
  have Q : AnalyticOnNhd ℂ (fun s : ℂ => (s^3-1)*(I s + I (r*s))) W := by
    refine ((analyticOnNhd_id.pow 3).sub analyticOnNhd_const).mul ?_
    exact (A.mono inter_subset_left).add A'
  have hcB (x : ℝ) (hx : 0 < x) : (x:ℂ)*tau ∈ W := by
    constructor
    · change -(1/100:ℝ) < ((x:ℂ)*tau).re
      simp [mul_re, tau_real]
      linarith
    · change -(1/100:ℝ) < (r*((x:ℂ)*tau)).re
      rw [show r*((x:ℂ)*tau) = (x:ℂ)*(-omega3) by rw [mul_left_comm]; exact congrArg ((x:ℂ)* ·) tau_rot]
      simp [omega3,mul_re]
      linarith
  have E := analytic_eq_on_ray Q (analyticOnNhd_const (v := (-2:ℂ))) Wc.isPreconnected
    ((5:ℂ)*tau) tau (by simpa using hcB 5 (by norm_num)) (by simp [tau_exp]) (fun x hx _ => by
      rw [← add_mul, ← ofReal_ofNat, ← ofReal_add]
      exact lap_pair c hc hodd hM H (5+x) (by linarith))
  have r3 : r^3=1 := by dsimp [r]; rw [← pow_mul, mul_comm 2 3,pow_mul,omega3_cube,one_pow]
  have rn : ‖r‖=1 := by simp [r,norm_pow,omega3_norm]
  have rcub (s : ℂ) : (r*s)^3 = s^3 := by rw [mul_pow,r3,one_mul]
  have rrr (s : ℂ) : r*(r*(r*s)) = s := by
    rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, r3, one_mul]
  have inside (s : ℂ) (hs : ‖s‖ < 1/100) : s ∈ W := by
    have L (z : ℂ) (hz : ‖z‖ < 1/100) : z ∈ U := by
      change -(1/100:ℝ) < z.re
      linarith [Complex.abs_re_le_norm z, neg_abs_le z.re]
    exact ⟨L _ hs, L _ (by simpa [norm_mul,rn] using hs)⟩
  have E' : (fun s : ℂ => (s^3-1)*I s) =ᶠ[𝓝 0] (fun _ : ℂ => (-1:ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show (0:ℝ) < 1/100 by norm_num)] with s hs
    have hn : ‖s‖ < 1/100 := by simpa [Metric.mem_ball,dist_zero_right] using hs
    have h1 := E (inside _ hn)
    have h2 := E (inside (r*s) (by simpa [norm_mul,rn] using hn))
    have h3 := E (inside (r*(r*s)) (by simpa [norm_mul,rn] using hn))
    dsimp only at h1 h2 h3 ⊢
    rw [rcub] at h2
    rw [rcub, rcub, rrr] at h3
    linear_combination (h1-h2+h3)/2
  have Q' : AnalyticOnNhd ℂ (fun s : ℂ => (s^3-1)*I s) U :=
    ((analyticOnNhd_id.pow 3).sub analyticOnNhd_const).mul A
  have contradictionAtOne := Q'.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    C.isPreconnected (show (0:ℂ) ∈ U by norm_num [U]) E' (show (1:ℂ) ∈ U by norm_num [U])
  norm_num at contradictionAtOne

/- The original coefficient constraints give a rescaled family to which the obstruction applies. -/

theorem factor_norm_monotone {p : ℝ[X]} (hp : p.Splits) (h0 : 0 < p.coeff 0)
    (hc : ∀ j, 0 ≤ p.coeff j) (z : ℂ) (hz : 0 < z.re) :
    ‖value p (-z)‖ ≤ ‖value p z‖ := by
  obtain ⟨c,L,hc',hL,rfl⟩ := negative_factorization p hp h0 hc
  rw [norm_value_factor, norm_value_factor]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine List.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun r hr => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_linear,norm_neg,neg_re]
  nlinarith only [mul_nonneg (hL r hr) hz.le]

theorem series_positive_gap (c : ℕ → ℝ)
    (hc : ∀ j, c j ∈ Set.Icc 0 (coefficientBound j)) (h1 : 0 < c 1) (h2 : 0 < c 2) :
    0 < ‖series c 1‖^2 - ‖series c (-1)‖^2 := by
  let f := series c
  have H (s : ℝ) : HasSum (fun j => (c j : ℂ)*(s:ℂ)^j) (f s) :=
    (summable_series c hc s).hasSum
  have hreal (s : ℝ) : (f s).im = 0 := by
    exact (Complex.hasSum_im (H s)).unique (by simp [← Complex.ofReal_pow, ← Complex.ofReal_mul])
  have hre (s : ℝ) : HasSum (fun j => c j*s^j) (f s).re := by
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul] using Complex.hasSum_re (H s)
  have negEven (k : ℕ) : (-1:ℝ)^(k+k) = 1 := by
    rw [show k+k = 2*k by omega, pow_mul]
    norm_num
  have Hplus : 0 < (f 1).re + (f (-1)).re := by
    have A := (hre 1).add (hre (-1))
    have Z (j : ℕ) : 0 ≤ c j * (1:ℝ)^j + c j * (-1:ℝ)^j := by
      rcases Nat.even_or_odd j with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · simpa only [one_pow, negEven, mul_one] using add_nonneg (hc (k+k)).1 (hc (k+k)).1
      · simp [pow_succ,pow_mul]
    have h := A.summable.le_tsum 2 (fun n _ => Z n)
    rw [A.tsum_eq] at h
    norm_num at h
    linarith
  have Hminus : 0 < (f 1).re - (f (-1)).re := by
    have A := (hre 1).sub (hre (-1))
    have Z (j : ℕ) : 0 ≤ c j * (1:ℝ)^j - c j * (-1:ℝ)^j := by
      rcases Nat.even_or_odd j with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · simp only [one_pow, negEven, mul_one, sub_self, le_refl]
      · simp only [one_pow, pow_succ, pow_mul]
        norm_num
        linarith [(hc (2*k+1)).1]
    have h := A.summable.le_tsum 1 (fun n _ => Z n)
    rw [A.tsum_eq] at h
    norm_num at h
    linarith
  have Hpos := mul_pos Hplus Hminus
  change 0 < ‖f 1‖^2 - ‖f (-1)‖^2
  have hI1 : (f 1).im = 0 := by simpa using hreal 1
  have hI2 : (f (-1)).im = 0 := by simpa using hreal (-1)
  simp only [Complex.sq_norm, normSq_apply, hI1, hI2, zero_mul, add_zero]
  nlinarith only [Hpos]

theorem normalized_obstruction (p : ℕ → ℝ[X]) (m : ℕ → ℕ)
    (hm : ∀ n, 0 < m n) (hm' : Tendsto m atTop atTop)
    (hdeg : ∀ n, (p n).Splits) (h0 : ∀ n, 0 < (p n).coeff 0)
    (hpos : ∀ n j, 0 ≤ (p n).coeff j)
    (hodd : ∀ n k, (p n).coeff (2*k+1) = bin (m n) k / (m n : ℝ)^(3*k+2)) :
    False := by
  have hLC (n : ℕ) : concaveCoeffs (p n) := by
    obtain ⟨c,L,hc,hL,he⟩ := negative_factorization (p n) (hdeg n) (h0 n) (hpos n)
    rw [he]
    exact (concaveCoeffs_factor c hc L hL).1
  have ho (k : ℕ) :
      Tendsto (fun n => (p n).coeff (2*k+1)) atTop (𝓝 (1/((3*k+2)! : ℝ))) := by
    exact ((bin_scaled_limit k).comp hm').congr (fun n => (hodd n k).symm)
  have ho1 : Tendsto (fun n => (p n).coeff 1) atTop (𝓝 (1/2 : ℝ)) := by simpa using ho 0
  have ho3 : Tendsto (fun n => (p n).coeff 3) atTop (𝓝 (1/120 : ℝ)) := by simpa [Nat.factorial] using ho 1
  have ho5 : Tendsto (fun n => (p n).coeff 5) atTop (𝓝 (1/40320 : ℝ)) := by simpa [Nat.factorial] using ho 2
  have HB : ∀ᶠ n in atTop, (1/4:ℝ) ≤ (p n).coeff 1 ∧ (p n).coeff 1 ≤ 1 ∧
      (1/240:ℝ) ≤ (p n).coeff 3 ∧ (p n).coeff 3 ≤ 1 ∧ (1/80640:ℝ) ≤ (p n).coeff 5 := by
    filter_upwards [ho1.eventually_const_le (by norm_num : (1/4:ℝ) < 1/2),
      ho1.eventually_le_const (by norm_num : (1/2:ℝ) < 1),
      ho3.eventually_const_le (by norm_num : (1/240:ℝ) < 1/120),
      ho3.eventually_le_const (by norm_num : (1/120:ℝ) < 1),
      ho5.eventually_const_le (by norm_num : (1/80640:ℝ) < 1/40320)]
      with n a b c d e
    exact ⟨a,b,c,d,e⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp HB
  let q (j : ℕ) := p (j+N)
  have hNC (j : ℕ) := hN (j+N) (by omega)
  have HQ (j : ℕ) : ∀ i, (q j).coeff i ∈ Set.Icc 0 (coefficientBound i) :=
    uniform_coefficients (q j) (hLC _) (hpos _) (hNC j).1 (hNC j).2.1 (hNC j).2.2.1
      (hNC j).2.2.2.1 (hNC j).2.2.2.2 (fun k => by dsimp [q]; rw [hodd]; exact bin_scaled_bound _ _ (hm _))
  obtain ⟨c,v,hv,hc,hcT,hT⟩ := compact_polynomials q HQ
  let f := series c
  have hlimn : Tendsto (fun j => v j + N) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right (v j) N) hv.tendsto_atTop
  have hco (k : ℕ) : c (2*k+1) = 1/((3*k+2)! : ℝ) :=
    tendsto_nhds_unique (hcT _) ((ho k).comp hlimn)
  have htwo : 0 < c 2 := by
    refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/32) (ge_of_tendsto' (hcT 2) fun j => ?_)
    exact (coeff_bounds (q (v j)) (hLC _) (hpos _) (hNC (v j)).1 (hNC (v j)).2.2.1
      (hNC (v j)).2.2.2.1 (hNC (v j)).2.2.2.2 (hNC (v j)).2.1).2.1
  have HG (z : ℂ) (hz : 0 < z.re) (hn : 1 ≤ ‖z‖) :
      (‖f 1‖^2 - ‖f (-1)‖^2) * (z.re/‖z‖^2) * ‖f z‖ ≤ 2 * ‖f 1‖^2 * ‖f z - f (-z)‖ := by
    apply le_of_tendsto_of_tendsto' ((((hT 1).norm.pow 2).sub ((hT (-1)).norm.pow 2)).mul_const
      (z.re/‖z‖^2) |>.mul (hT z).norm)
      ((((hT 1).norm.pow 2).const_mul 2).mul (((hT z).sub (hT (-z))).norm))
    intro j
    let P := q (v j)
    obtain ⟨a,L,ha,hL,hP⟩ := negative_factorization P (hdeg _) (h0 _) (hpos _)
    change (‖value P 1‖^2 - ‖value P (-1)‖^2) * _ * ‖value P z‖ ≤
      2 * ‖value P 1‖^2 * ‖value P z - value P (-z)‖
    rw [hP]
    exact factor_gap a ha L hL z hz hn
  have HM (z : ℂ) (hz : 0 < z.re) : ‖f (-z)‖ ≤ ‖f z‖ :=
    le_of_tendsto_of_tendsto' (hT (-z)).norm (hT z).norm (fun j =>
      factor_norm_monotone (hdeg (v j+N)) (h0 _) (hpos _) z hz)
  have HBd (x : ℝ) (hx : 0 ≤ x) (u w : ℂ) (hu : ‖u‖=1) (hw : ‖w‖=1)
      (hu' : 0 ≤ u.re) (hw' : w.re ≤ 1/2) :
      ‖f (-(x:ℂ))‖ * ‖f (w*x)‖^8 ≤ ‖f x‖^3 * ‖f (u*x)‖^6 := by
    apply le_of_tendsto_of_tendsto' ((hT (-(x:ℂ))).norm.mul ((hT (w*x)).norm.pow 8))
      (((hT x).norm.pow 3).mul ((hT (u*x)).norm.pow 6))
    intro j
    let P := q (v j)
    obtain ⟨a,L,ha,hL,hP⟩ := negative_factorization P (hdeg _) (h0 _) (hpos _)
    change ‖value P (-(x:ℂ))‖ * ‖value P (w*x)‖^8 ≤ ‖value P x‖^3 * ‖value P (u*x)‖^6
    rw [hP]
    exact factor_boundary a L hL x hx u w hu hw hu' hw'
  have gap := series_positive_gap c hc (by rw [show 1=2*0+1 by decide, hco]; positivity) htwo
  obtain ⟨hplus,hminus⟩ := axis_bounds (odd_series c hc hco) HG gap HM HBd
  exact no_decay_series c hc hco hplus hminus

end Mo301860

open Mo301860

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301860.main) := by
  intro h
  have hh (n : ℕ) : ∃ P : ℝ[X], P.natDegree = 2*(n+1)-1 ∧
      (∀ j, j < 2*(n+1) → 0 < P.coeff j) ∧
      (∀ k, k < n+1 → P.coeff (2*k)+P.coeff (2*k+1) = bin (3*(n+1)-1) k) ∧ P.Splits :=
    h (n+1) (by omega)
  choose P hPdeg hPpos hPodd hPsplit using hh
  let m (n : ℕ) := 3*(n+1)-1
  let p (n : ℕ) := scaled (Real.sqrt (m n)) (P n)
  have hm (n : ℕ) : 0 < m n := by dsimp [m]; omega
  have hmT : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    dsimp [m]
    omega
  have hnp (n : ℕ) (j : ℕ) : 0 ≤ (P n).coeff j := by
    by_cases hj : j < 2*(n+1)
    · exact (hPpos n j hj).le
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hPdeg]; omega)]
  have hs (n : ℕ) : 0 < Real.sqrt (m n) := Real.sqrt_pos_of_pos (by exact_mod_cast hm n)
  apply normalized_obstruction p m hm hmT (fun n => scaled_splits _ _ (hs n) (hPsplit n))
  · intro n
    dsimp [p]
    rw [coeff_scaled, add_mul, one_mul, coeff_add, coeff_X_mul_zero, zero_add]
    simpa using mul_pos (inv_pos.mpr (hs n)) (hPpos n 0 (by omega))
  · intro n j
    dsimp [p]
    rw [coeff_scaled, add_mul, one_mul, coeff_add]
    have H := hnp n j
    have hc : 0 ≤ ((X * P n).coeff j) := by
      cases j with
      | zero => simp
      | succ j => rw [coeff_X_mul]; exact hnp n j
    have := (hs n).le
    positivity
  · intro n k
    dsimp [p]
    rw [coeff_scaled_odd (m n) (hm n)]
    by_cases hk : k < n+1
    · rw [hPodd n k hk]
    · have h1 : (P n).coeff (2*k) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hPdeg]; omega)
      have h2 : (P n).coeff (2*k+1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hPdeg]; omega)
      rw [h1,h2]
      simp only [bin, Nat.choose_eq_zero_of_lt (by dsimp [m]; omega : m n < 3*k),
        Nat.choose_eq_zero_of_lt (by dsimp [m]; omega : m n < 3*k+1),
        Nat.choose_eq_zero_of_lt (by dsimp [m]; omega : m n < 3*k+2), Nat.cast_zero, add_zero]
