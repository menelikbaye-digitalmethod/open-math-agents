import OMAStatements.S_oeis_a165718
import Mathlib

namespace FalseTheta

open Finset

section
variable {R : Type*} [CommRing R] (q : R) (d : ℕ → R) (M : ℕ)

/-- `H_i = Σ (-q^(2i+2))^n / (-q^(2i+1); q²)_{n+1}` -/
def h (i n : ℕ) : R := (-q ^ (2*i+2)) ^ n * ∏ j ∈ range (n+1), d (2*i+1+2*j)
def H (i : ℕ) : R := ∑ n ∈ range M, h q d i n

/-- `W_i = Σ (-1)^m q^(m(m+1)/2 + 2im) / (-q^(2i+1); q)_m` -/
def w (i m : ℕ) : R := (-1) ^ m * q ^ (m*(m+1)/2 + 2*i*m) * ∏ j ∈ range m, d (2*i+1+j)
def W (i : ℕ) : R := ∑ m ∈ range M, w q d i m

/-- `V_n = Σ (-1)^m q^(m(m+1)/2 + 2nm) / (-q^(n+1); q)_m` -/
def s (n m : ℕ) : R := (-1) ^ m * q ^ (m*(m+1)/2 + 2*n*m) * ∏ j ∈ range m, d (n+1+j)
def V (n : ℕ) : R := ∑ m ∈ range M, s q d n m

variable (hq : q ^ M = 0) (hd : ∀ k, 0 < k → (1 + q ^ k) * d k = 1)

include hq in
lemma qz (k : ℕ) (hk : M ≤ k) : q ^ k = 0 := by
  rw [← Nat.add_sub_cancel' hk, pow_add, hq, zero_mul]

lemma tri (m : ℕ) : m ≤ m*(m+1)/2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases m with _ | m
  · simp
  · nlinarith

lemma tri_succ (m : ℕ) : (m+1)*(m+1+1)/2 = m*(m+1)/2 + (m+1) := by
  rw [show (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) by ring, Nat.add_mul_div_left _ _ (by norm_num)]

include hd in
lemma h_tel (i n : ℕ) : (1 + q^(2*i+1)) * (1 + q^(2*i+2)) * h q d i n
    - q ^ (4*i+5) * h q d (i+1) n = (1 + q^(2*i+1)) * (h q d i n - h q d i (n+1)) := by
  have e1 : ∏ j ∈ range (n+1+1), d (2*i+1+2*j) =
      d (2*i+1) * ∏ j ∈ range (n+1), d (2*(i+1)+1+2*j) := by
    rw [prod_range_succ', mul_comm]
    congr 1
    exact prod_congr rfl fun j _ => by congr 1; ring
  have e2 := prod_range_succ (fun j => d (2*i+1+2*j)) (n+1)
  have h1 := hd (2*i+1) (by omega)
  have h2 := hd (2*i+1+2*(n+1)) (by omega)
  unfold h
  rw [e1] at e2 ⊢
  set A := ∏ j ∈ range (n+1), d (2*i+1+2*j)
  set B := ∏ j ∈ range (n+1), d (2*(i+1)+1+2*j)
  set D := d (2*i+1)
  set D' := d (2*i+1+2*(n+1))
  -- D * B = A * D'
  have e3 : B = (1 + q^(2*i+1)) * (A * D') := by rw [← e2]; linear_combination (-B) * h1
  have e4 : A = (1 + q ^ (2*i+1+2*(n+1))) * (A * D') := by linear_combination (-A) * h2
  rw [e3]
  have p1 : (-q ^ (2*(i+1)+2)) ^ n = (-q ^ (2*i+2)) ^ n * q ^ (2*n) := by
    rw [show 2*(i+1)+2 = (2*i+2) + 2 by ring, pow_add, ← neg_mul, mul_pow, ← pow_mul]
  rw [p1, pow_succ (-q ^ (2*i+2)) n]
  generalize (-q ^ (2*i+2)) ^ n = T
  have p2 : q ^ (4*i+5) * q ^ (2*n) = q ^ (2*i+2) * q ^ (2*i+1+2*(n+1)) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have e5 : D * ((1 + q^(2*i+1)) * (A * D')) = A * D' := by linear_combination (A*D') * h1
  rw [e5]
  generalize A * D' = Z at *
  linear_combination ((1 + q^(2*i+1)) * q^(2*i+2) * T) * e4 - T * (1 + q^(2*i+1)) * Z * p2

include hq hd in
lemma H_rec (i : ℕ) : (1 + q^(2*i+1)) * (1 + q^(2*i+2)) * H q d M i =
    1 + q ^ (4*i+5) * H q d M (i+1) := by
  have key : ∀ N, (1 + q^(2*i+1)) * (1 + q^(2*i+2)) * (∑ n ∈ range N, h q d i n)
      - q ^ (4*i+5) * (∑ n ∈ range N, h q d (i+1) n) =
      1 - (1 + q^(2*i+1)) * h q d i N := by
    intro N
    induction N with
    | zero =>
      have := hd (2*i+1) (by omega)
      simp [h]
      linear_combination this
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      linear_combination ih + h_tel q d hd i N
  have hz : h q d i M = 0 := by
    unfold h
    rw [neg_pow, ← pow_mul, qz q M hq _ (Nat.le_mul_of_pos_left _ (by omega))]; ring
  have := key M
  rw [hz] at this
  unfold H
  linear_combination this

lemma w_two (i m : ℕ) : w q d i (m+2) =
    q ^ (4*i+3) * (d (2*i+1) * d (2*i+2)) * w q d (i+1) m := by
  unfold w
  have e1 : ∏ j ∈ range (m+2), d (2*i+1+j) =
      (d (2*i+1) * d (2*i+2)) * ∏ j ∈ range m, d (2*(i+1)+1+j) := by
    rw [prod_range_succ', prod_range_succ']
    have : ∏ j ∈ range m, d (2*i+1+(j+1+1)) = ∏ j ∈ range m, d (2*(i+1)+1+j) :=
      prod_congr rfl fun j _ => by congr 1; ring
    rw [this, zero_add, add_zero]; ring
  have e2 : (m+2)*(m+2+1)/2 + 2*i*(m+2) = (4*i+3) + (m*(m+1)/2 + 2*(i+1)*m) := by
    have a1 := tri_succ (m+1)
    have a2 := tri_succ m
    rw [show m+2 = m+1+1 by ring, a1, a2]; ring
  rw [e1, e2, pow_add q (4*i+3), pow_add (-1 : R) m 2]
  ring

include hq hd in
lemma W_rec (i : ℕ) : (1 + q^(2*i+1)) * (1 + q^(2*i+2)) * W q d M i =
    1 + q^(2*i+2) + q ^ (4*i+3) * W q d M (i+1) := by
  have hz : ∀ m, M ≤ m → w q d i m = 0 := by
    intro m hm
    unfold w
    rw [qz q M hq _ (by have := tri m; omega)]; ring
  have e : W q d M i = ∑ m ∈ range (M+2), w q d i m := by
    rw [sum_range_succ, sum_range_succ, hz M le_rfl, hz (M+1) (by omega)]; simp [W]
  have e0 : w q d i 0 = 1 := by simp [w]
  have e1 : w q d i 1 = -(q ^ (2*i+1) * d (2*i+1)) := by
    simp only [w, range_one, prod_singleton]
    rw [show 1*(1+1)/2 + 2*i*1 = 2*i+1 by omega]; ring_nf
  rw [e, sum_range_succ', sum_range_succ']
  simp only [w_two]
  rw [← mul_sum, e0, zero_add, e1]
  change _ * (q ^ (4*i+3) * (d (2*i+1) * d (2*i+2)) * W q d M (i+1) + _ + 1) = _
  have h1 := hd (2*i+1) (by omega)
  have h2 := hd (2*i+2) (by omega)
  generalize W q d M (i+1) = X
  linear_combination (q^(4*i+3) * X * (1 + q^(2*i+2)) * d (2*i+2) - q^(2*i+1) * (1 + q^(2*i+2))) * h1
    + q^(4*i+3) * X * h2

include hq hd in
lemma HW : q * H q d M 0 = 1 - W q d M 0 := by
  have key : ∀ i, ∃ u : R, q * H q d M 0 - 1 + W q d M 0 =
      q ^ i * u * (q ^ (2*i+1) * H q d M i - 1 + W q d M i) := by
    intro i
    induction i with
    | zero => exact ⟨1, by simp⟩
    | succ i ih =>
      obtain ⟨u, hu⟩ := ih
      have h1 := hd (2*i+1) (by omega)
      have h2 := hd (2*i+2) (by omega)
      have r1 := H_rec q d M hq hd i
      have r2 := W_rec q d M hq hd i
      refine ⟨u * q ^ (4*i+2) * (d (2*i+1) * d (2*i+2)), ?_⟩
      rw [hu]
      have step : q ^ (2*i+1) * H q d M i - 1 + W q d M i =
          q ^ (4*i+3) * (d (2*i+1) * d (2*i+2)) *
            (q ^ (2*(i+1)+1) * H q d M (i+1) - 1 + W q d M (i+1)) := by
        set X := q ^ (2*i+1) * H q d M i - 1 + W q d M i
        have hX : (1 + q^(2*i+1)) * (1 + q^(2*i+2)) * X = q ^ (4*i+3) *
            (q ^ (2*(i+1)+1) * H q d M (i+1) - 1 + W q d M (i+1)) := by
          have p1 : q ^ (4*i+3) = q ^ (2*i+1) * q ^ (2*i+2) := by rw [← pow_add]; congr 1; ring
          have p2 : q ^ (2*i+1) * q ^ (4*i+5) = q ^ (4*i+3) * q ^ (2*(i+1)+1) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
          linear_combination q ^ (2*i+1) * r1 + r2 + H q d M (i+1) * p2 + p1
        linear_combination (-X) * ((1 + q^(2*i+2)) * d (2*i+2)) * h1 - X * h2 +
          (d (2*i+1) * d (2*i+2)) * hX
      rw [step]
      rw [show q ^ (4*i+3) = q ^ (4*i+2) * q by rw [← pow_succ], pow_succ q i]
      ring
  obtain ⟨u, hu⟩ := key M
  rw [hq, zero_mul, zero_mul] at hu
  linear_combination hu

include hd in
lemma s_tel (n m : ℕ) : s q d n m - q ^ (3*n+2) * s q d (n+1) m =
    s q d n m * (1 - q ^ (2*n+1+m)) - s q d n (m+1) * (1 - q ^ (2*n+1+(m+1))) := by
  have e1 : ∏ j ∈ range (m+1), d (n+1+j) = d (n+1) * ∏ j ∈ range m, d (n+1+1+j) := by
    rw [prod_range_succ', add_zero, mul_comm]
    congr 1
    exact prod_congr rfl fun j _ => by congr 1; ring
  have e2 := prod_range_succ (fun j => d (n+1+j)) m
  have h1 := hd (n+1) (by omega)
  have h2 := hd (n+1+m) (by omega)
  unfold s
  rw [tri_succ, e2]
  rw [e1] at e2
  set A := ∏ j ∈ range m, d (n+1+j)
  set B := ∏ j ∈ range m, d (n+1+1+j)
  have e3 : B = (1 + q^(n+1)) * (A * d (n+1+m)) := by rw [← e2]; linear_combination (-B) * h1
  have e4 : A = (1 + q^(n+1+m)) * (A * d (n+1+m)) := by linear_combination (-A) * h2
  rw [e3]
  generalize A * d (n+1+m) = Z at *
  have p1 : q ^ (m*(m+1)/2 + 2*(n+1)*m) = q ^ (m*(m+1)/2 + 2*n*m) * (q ^ m) ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have p2 : q ^ (m*(m+1)/2 + (m+1) + 2*n*(m+1)) =
      q ^ (m*(m+1)/2 + 2*n*m) * (q ^ m * q * (q ^ n) ^ 2) := by
    rw [← pow_mul, ← pow_succ, ← pow_add, ← pow_add]; congr 1; ring
  rw [p1, p2, e4]
  generalize q ^ (m*(m+1)/2 + 2*n*m) = T
  rw [show q ^ (3*n+2) = (q^n)^3 * q^2 by rw [← pow_mul, ← pow_add]; congr 1; ring,
    show q ^ (2*n+1+m) = (q^n)^2 * q * q^m by rw [← pow_mul, ← pow_succ, ← pow_add]; congr 1; ring,
    show q ^ (2*n+1+(m+1)) = (q^n)^2 * q^2 * q^m by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring,
    show q ^ (n+1+m) = q^n * q * q^m by rw [← pow_succ, ← pow_add],
    pow_succ q n, pow_succ (-1 : R) m]
  ring

include hq hd in
lemma V_rec (n : ℕ) : V q d M n = 1 - q ^ (2*n+1) + q ^ (3*n+2) * V q d M (n+1) := by
  have key : ∀ N, (∑ m ∈ range N, s q d n m) - q ^ (3*n+2) * (∑ m ∈ range N, s q d (n+1) m) =
      1 - q ^ (2*n+1) - s q d n N * (1 - q ^ (2*n+1+N)) := by
    intro N
    induction N with
    | zero => simp [s]
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      linear_combination ih + s_tel q d hd n N
  have hz : s q d n M = 0 := by
    unfold s
    rw [qz q M hq _ (by have := tri M; omega)]; ring
  have := key M
  rw [hz] at this
  unfold V
  linear_combination this

def e (n : ℕ) : ℕ := n*(3*n+1)/2

lemma e_succ (n : ℕ) : e (n+1) = e n + (3*n+2) := by
  unfold e
  rw [show (n+1)*(3*(n+1)+1) = n*(3*n+1) + 2*(3*n+2) by ring, Nat.add_mul_div_left _ _ (by norm_num)]

include hq hd in
lemma V_val : V q d M 0 = ∑ n ∈ range M, q ^ (e n) * (1 - q ^ (2*n+1)) := by
  have key : ∀ L, V q d M 0 = ∑ n ∈ range L, q ^ (e n) * (1 - q ^ (2*n+1)) + q ^ (e L) * V q d M L := by
    intro L
    induction L with
    | zero => simp [e]
    | succ L ih =>
      rw [ih, sum_range_succ, V_rec q d M hq hd L, e_succ, pow_add]; ring
  have hM : M ≤ e M := by
    unfold e
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    rcases M with _ | m
    · simp
    · nlinarith
  rw [key M, qz q M hq _ hM, zero_mul, add_zero]

include hq hd in
lemma main_ring : q * H q d M 0 = 1 - ∑ n ∈ range M, q ^ (e n) * (1 - q ^ (2*n+1)) := by
  rw [HW q d M hq hd, ← V_val q d M hq hd]
  have : W q d M 0 = V q d M 0 := by
    unfold W V
    refine sum_congr rfl fun m _ => ?_
    unfold w s
    rw [Nat.mul_zero, zero_add]
  rw [this]

end

open PowerSeries OMA.S_oeis_a165718

lemma icc {E : Type*} [CommMonoid E] (f : ℕ → E) (m : ℕ) :
    ∏ k ∈ Icc 1 m, f k = ∏ k ∈ range m, f (k+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]

lemma iccs {E : Type*} [AddCommMonoid E] (f : ℕ → E) (m : ℕ) :
    ∑ k ∈ Icc 1 m, f k = ∑ k ∈ range m, f (k+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

noncomputable def D (k : ℕ) : ℚ⟦X⟧ := (1 + X ^ k)⁻¹

lemma cc (k : ℕ) (hk : 0 < k) : constantCoeff (1 + X ^ k : ℚ⟦X⟧) ≠ 0 := by
  simp [hk.ne']

lemma D_mul (k : ℕ) (hk : 0 < k) : (1 + X ^ k : ℚ⟦X⟧) * D k = 1 :=
  PowerSeries.mul_inv_cancel _ (cc k hk)

lemma prod_inv (n : ℕ) : (∏ k ∈ Icc 1 (n+1), (1 + X ^ (2 * k - 1) : ℚ⟦X⟧))⁻¹ =
    ∏ j ∈ range (n+1), D (2*0+1+2*j) := by
  rw [icc]
  have e : ∏ k ∈ range (n+1), (1 + X ^ (2 * (k+1) - 1) : ℚ⟦X⟧) = ∏ k ∈ range (n+1), (1 + X ^ (2*0+1+2*k)) :=
    prod_congr rfl fun k _ => by congr 2; omega
  rw [e, PowerSeries.inv_eq_iff_mul_eq_one, ← prod_mul_distrib]
  · exact prod_eq_one fun j _ => by rw [mul_comm]; exact D_mul _ (by omega)
  · rw [map_prod]; exact prod_ne_zero_iff.2 fun j _ => cc _ (by omega)

lemma S_eq (N : ℕ) : X ^ 2 * S N = X * (∑ n ∈ range (N+1), h (X : ℚ⟦X⟧) D 0 n) - X + X ^ 2 := by
  have hterm : ∀ n, X * ((-1 : ℚ⟦X⟧) ^ (n+1) * X ^ (2 * (n+1) - 1) *
      (∏ k ∈ Icc 1 (n + 1 + 1), (1 + X ^ (2 * k - 1)))⁻¹) = h X D 0 (n+1) := by
    intro n
    rw [prod_inv]
    unfold h
    rw [neg_pow (X ^ (2*0+2)), ← pow_mul, show 2 * (n+1) - 1 = 2*n+1 by omega,
      show (2*0+2)*(n+1) = (2*n+1)+1 by ring, pow_succ X (2*n+1)]
    ring
  have h0 : X * (X * (1 + X)⁻¹ : ℚ⟦X⟧) = h X D 0 0 - 1 + X := by
    have hD := D_mul 1 one_pos
    rw [pow_one] at hD
    have e0 : h (X : ℚ⟦X⟧) D 0 0 = D 1 := by simp [h]
    have e1 : (1 + X : ℚ⟦X⟧)⁻¹ = D 1 := by unfold D; rw [pow_one]
    rw [e0, e1]
    linear_combination (X - 1) * hD
  unfold S
  rw [iccs, sum_range_succ', pow_two, mul_assoc, mul_add, mul_sum]
  simp only [hterm]
  rw [h0]; ring

lemma hdv (n K : ℕ) (hk : K ≤ 2*n+1) : (X : ℚ⟦X⟧) ^ K ∣ X * h X D 0 n := by
  refine (pow_dvd_pow X hk).trans ⟨(-1) ^ n * ∏ j ∈ range (n+1), D (2*0+1+2*j), ?_⟩
  unfold h
  rw [neg_pow, ← pow_mul, show (2*0+2)*n = 2*n by ring, pow_succ]; ring

lemma coeff_S (m : ℕ) (hm : 0 < m) : coeff m (S m) =
    -coeff (m+2) (∑ n ∈ range (m+3), (X : ℚ⟦X⟧) ^ (e n) * (1 - X ^ (2*n+1))) := by
  let I := Ideal.span {(X : ℚ⟦X⟧) ^ (m+3)}
  let π := Ideal.Quotient.mk I
  have zr : ∀ y, (X : ℚ⟦X⟧) ^ (m+3) ∣ y → π y = 0 := fun y hy =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hy)
  have hq : (π X) ^ (m+3) = 0 := by rw [← map_pow]; exact zr _ dvd_rfl
  have hd : ∀ k, 0 < k → (1 + (π X) ^ k) * (π (D k)) = 1 := by
    intro k hk
    rw [← map_pow, ← map_one π, ← map_add, ← map_mul, D_mul k hk]
  have hm' := main_ring (π X) (fun k => π (D k)) (m+3) hq hd
  have hh : ∀ n, h (π X) (fun k => π (D k)) 0 n = π (h X D 0 n) := by
    intro n; unfold h; simp
  have hH : π X * H (π X) (fun k => π (D k)) (m+3) 0 =
      π (X * ∑ n ∈ range (m+1), h (X : ℚ⟦X⟧) D 0 n) := by
    unfold H
    simp only [hh]
    rw [← map_sum, ← map_mul, show m + 3 = m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      add_assoc, mul_add, map_add]
    have : π (X * (h (X : ℚ⟦X⟧) D 0 (m+1) + h X D 0 (m+1+1))) = 0 := by
      apply zr
      rw [mul_add]
      exact dvd_add (hdv _ _ (by omega)) (hdv _ _ (by omega))
    rw [this, add_zero]
  rw [hH] at hm'
  have h3 : π (X ^ 2 * S m) = π (1 - (∑ n ∈ range (m+3), (X : ℚ⟦X⟧) ^ (e n) * (1 - X ^ (2*n+1))) - X + X ^ 2) := by
    rw [S_eq]
    simp only [map_add, map_sub, hm', map_one, map_sum, map_mul, map_pow]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h3
  have h4 := h3 (m+2) (by omega)
  rw [map_sub, sub_eq_zero, show (X : ℚ⟦X⟧) ^ 2 * S m = S m * X ^ 2 by ring, coeff_mul_X_pow] at h4
  rw [h4]
  simp only [map_add, map_sub, coeff_one, coeff_X, coeff_X_pow]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  ring

lemma e2 (n : ℕ) : 2 * e n = n * (3*n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [e_succ]; linarith

lemma lt1 (n n' : ℕ) (hn : n' < n) : e n' + (2*n'+1) < e n := by
  have a := e2 n
  have b := e2 n'
  nlinarith

lemma n_le (n : ℕ) : n ≤ e n := by
  have a := e2 n
  nlinarith

lemma term (k n : ℕ) : coeff k ((X : ℚ⟦X⟧) ^ (e n) * (1 - X ^ (2*n+1))) =
    (if k = e n then 1 else 0) - (if k = e n + (2*n+1) then 1 else 0) := by
  rw [mul_sub, mul_one, ← pow_add, map_sub, coeff_X_pow, coeff_X_pow]

lemma final (m : ℕ) (hm : 0 < m) : coeff m (S m) ≠ 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ 6 * m = k * (k + 7) := by
  rw [coeff_S m hm, neg_ne_zero, map_sum]
  simp only [term]
  constructor
  · intro h
    obtain ⟨n, _, hn⟩ := exists_ne_zero_of_sum_ne_zero h
    have a := e2 n
    by_cases h1 : m + 2 = e n
    · rcases n with _ | _ | n
      · simp [e] at h1
      · simp [e] at h1; omega
      · refine ⟨3*n+3, by omega, ?_⟩
        nlinarith
    · by_cases h2 : m + 2 = e n + (2*n+1)
      · rcases n with _ | n
        · simp [e] at h2
        · refine ⟨3*n+2, by omega, ?_⟩
          nlinarith
      · rw [if_neg h1, if_neg h2, sub_zero] at hn
        exact absurd rfl hn
  · rintro ⟨k, hk, hkm⟩
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    obtain ⟨t, r, hr3, rfl⟩ : ∃ t r, r < 3 ∧ k = 3*t + r := ⟨k/3, k%3, by omega, by omega⟩
    have a := e2 (t+1)
    have uniq : ∀ n, n ≠ t+1 → (m + 2 = e (t+1) ∨ m + 2 = e (t+1) + (2*(t+1)+1)) →
        ((if m + 2 = e n then (1:ℚ) else 0) - (if m + 2 = e n + (2*n+1) then 1 else 0)) = 0 := by
      intro n hn hc
      rcases Nat.lt_or_gt_of_ne hn with h | h
      · have := lt1 _ _ h
        rw [if_neg (by omega), if_neg (by omega), sub_zero]
      · have := lt1 _ _ h
        rw [if_neg (by omega), if_neg (by omega), sub_zero]
    interval_cases r
    · have h1 : m + 2 = e (t+1) := by nlinarith
      rw [sum_eq_single (t+1) (fun n _ hn => uniq n hn (Or.inl h1))
        (fun hn => absurd (mem_range.2 (by have := n_le (t+1); omega)) hn), if_pos h1, if_neg (by omega)]
      norm_num
    · exfalso
      have : 6 * m = 3 * (3*t*t + 9*t + 2) + 2 := by rw [hkm]; ring
      omega
    · have h1 : m + 2 = e (t+1) + (2*(t+1)+1) := by nlinarith
      rw [sum_eq_single (t+1) (fun n _ hn => uniq n hn (Or.inr h1))
        (fun hn => absurd (mem_range.2 (by have := n_le (t+1); omega)) hn), if_neg (by omega), if_pos h1]
      norm_num

end FalseTheta

theorem OMA.solution : type_of% @OMA.S_oeis_a165718.main := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · constructor
    · intro h
      exact absurd (by simp [OMA.S_oeis_a165718.S]) h
    · rintro ⟨k, hk, h⟩
      nlinarith
  · exact FalseTheta.final m hm
