import OMAStatements.S_oeis_a124642

-- Problem: A124642: Antidiagonal sums of A096465.
-- Upstream: statements/oeis-a124642.lean (declaration OMA.S_oeis_a124642.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof sketch. Write c(i) = C(2i,i) and P(r) = c(0) + ... + c(r).
-- (1) Below the diagonal the triangle is a sum of ballot numbers:
--       T(k+e+1, k) = sum_{i=0..k} b(e,i),  b(e,0) = 1,  b(e,i+1) = C(e+2i+2,i+1) - C(e+2i+2,i),
--     by induction on k and e from the recurrence of T (Pascal rule and symmetry for b).
--     In particular 2*T(r+1,r) = 3*P(r) + 1 - c(r+1).
-- (2) Applying the recurrence of T along an antidiagonal gives
--       a(2r+1) + 1 = 2*a(2r),   a(2r+2) + T(r+1,r) = 2*a(2r+1) + 1,
--     hence a(2r+1) = P(r) and 2*a(2r) = P(r) + 1.
-- (3) Let W be the power series with [z^(2m)] W = c(m) and odd coefficients 0. Then
--     (1 - 4 z^2) W' = 4 z W, and S S' = -4 z, so (1 - 4 z^2) (W S)' = 0 and W S = 1.
-- (4) With A the o.g.f. of a(n), (2) says 2 (1 - z^2) A = (2 z + 1) W + 1. Multiplying by z S
--     gives z A * (2 S (1 - z^2)) = z (2 z + 1 + S), so G = z A.
-- AI-assisted (Claude).

namespace OMA.P124642
open OMA.S_oeis_a124642 PowerSeries

lemma T_zero_right (n : ℕ) : T n 0 = 1 := by
  cases n <;> simp [T]

lemma T_diag (n : ℕ) : T n n = 1 := by
  cases n <;> simp [T]

lemma T_above (n k : ℕ) (h : n < k) : T n k = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    cases n with
    | zero => simp [T]
    | succ n =>
      rw [T, if_neg (by omega), if_neg (by omega)]

lemma T_step (n k : ℕ) (h : k < n) : T (n + 1) (k + 1) = T n (k + 1) + T (n + 1) k := by
  rw [T, if_neg (by omega), if_pos h]

lemma T_step' (n k : ℕ) (h : k + 1 < n) : T n (k + 1) = T (n - 1) (k + 1) + T n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [T_step m k (by omega)]
  simp

/-- Ballot numbers: `b e i = (e+1)/(e+1+2i) * C(e+1+2i, i)`. -/
def b (e : ℕ) : ℕ → ℤ
  | 0 => 1
  | i + 1 => ((e + 2 * i + 2).choose (i + 1) : ℤ) - ((e + 2 * i + 2).choose i : ℤ)

lemma b_rec (e i : ℕ) : b (e + 1) (i + 1) = b e (i + 1) + b (e + 2) i := by
  cases i with
  | zero =>
    simp only [b]
    push_cast
    simp
    ring
  | succ j =>
    simp only [b]
    have e1 : e + 1 + 2 * (j + 1) + 2 = (e + 2 * j + 4) + 1 := by ring
    have e2 : e + 2 * (j + 1) + 2 = e + 2 * j + 4 := by ring
    have e3 : e + 2 + 2 * j + 2 = e + 2 * j + 4 := by ring
    rw [e1, e2, e3, Nat.choose_succ_succ' (e + 2 * j + 4) (j + 1),
      Nat.choose_succ_succ' (e + 2 * j + 4) j]
    push_cast
    ring

lemma b_zero_succ (i : ℕ) : b 0 (i + 1) = b 1 i := by
  cases i with
  | zero => simp [b]
  | succ j =>
    simp only [b]
    have e1 : 0 + 2 * (j + 1) + 2 = (2 * j + 3) + 1 := by ring
    have e3 : 1 + 2 * j + 2 = 2 * j + 3 := by ring
    have hs : (2 * j + 3).choose (j + 2) = (2 * j + 3).choose (j + 1) :=
      Nat.choose_symm_of_eq_add (by ring)
    rw [e1, e3, Nat.choose_succ_succ' (2 * j + 3) (j + 1),
      Nat.choose_succ_succ' (2 * j + 3) j, hs]
    push_cast
    ring

/-- Closed form of the triangle below the diagonal. -/
lemma T_closed (k : ℕ) : ∀ e : ℕ, (T (k + e + 1) k : ℤ) = ∑ i ∈ Finset.range (k + 1), b e i := by
  induction k with
  | zero => intro e; simp [T_zero_right, b]
  | succ k ih =>
    intro e
    induction e with
    | zero =>
      have h1 : T (k + 1 + 0 + 1) (k + 1) = T (k + 1) (k + 1) + T (k + 1 + 1) k :=
        T_step (k + 1) k (by omega)
      rw [h1, T_diag]
      have h2 := ih 1
      push_cast
      rw [h2, Finset.sum_range_succ' _ (k + 1)]
      simp only [b_zero_succ]
      simp [b]
      ring
    | succ e ihe =>
      have h1 := T_step (k + 1 + e + 1) k (by omega)
      have e2 : k + 1 + e + 1 + 1 = k + (e + 2) + 1 := by ring
      change (T (k + 1 + e + 1 + 1) (k + 1) : ℤ) = _
      rw [h1, e2]
      push_cast
      rw [ihe, ih (e + 2), Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1)]
      simp only [b_rec, Finset.sum_add_distrib]
      simp [b]
      ring

/-- Partial sums of the central binomial coefficients. -/
def P (r : ℕ) : ℤ := ∑ i ∈ Finset.range (r + 1), ((2 * i).choose i : ℤ)

lemma P_succ (r : ℕ) : P (r + 1) = P r + ((2 * r + 2).choose (r + 1) : ℤ) := by
  unfold P
  rw [Finset.sum_range_succ _ (r + 1)]
  rfl

lemma sum_b (s : ℕ) : 2 * ∑ i ∈ Finset.range (s + 1), b 0 i
    = 3 * P s + 1 - ((2 * s + 2).choose (s + 1) : ℤ) := by
  induction s with
  | zero => simp [b, P]
  | succ s ih =>
    rw [Finset.sum_range_succ _ (s + 1), mul_add, ih, P_succ]
    simp only [b]
    have e1 : 2 * (s + 1) + 2 = (2 * s + 3) + 1 := by ring
    have e2 : 2 * s + 3 = (2 * s + 2) + 1 := by ring
    have e0 : 0 + 2 * s + 2 = 2 * s + 2 := by ring
    have hs : (2 * s + 2).choose (s + 2) = (2 * s + 2).choose s :=
      Nat.choose_symm_of_eq_add (by ring)
    rw [e1, e0, Nat.choose_succ_succ' (2 * s + 3) (s + 1), e2,
      Nat.choose_succ_succ' (2 * s + 2) s, Nat.choose_succ_succ' (2 * s + 2) (s + 1), hs]
    push_cast
    ring

lemma T_sub (r : ℕ) : 2 * (T (r + 1) r : ℤ) = 3 * P r + 1 - ((2 * r + 2).choose (r + 1) : ℤ) := by
  have := T_closed r 0
  rw [add_zero] at this
  rw [this, sum_b]

lemma a_even (r : ℕ) : a (2 * r) = ∑ j ∈ Finset.range (r + 1), T (2 * r - j) j := by
  unfold a
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro m hm hm'
  simp only [Finset.mem_range] at hm hm'
  exact T_above _ _ (by omega)

lemma a_odd (r : ℕ) : a (2 * r + 1) = ∑ j ∈ Finset.range (r + 1), T (2 * r + 1 - j) j := by
  unfold a
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro m hm hm'
  simp only [Finset.mem_range] at hm hm'
  exact T_above _ _ (by omega)

lemma odd_step (r : ℕ) : a (2 * r + 1) + 1 = 2 * a (2 * r) := by
  have hE1 : a (2 * r) = ∑ j ∈ Finset.range r, T (2 * r - (j + 1)) (j + 1) + 1 := by
    rw [a_even, Finset.sum_range_succ']
    simp [T_zero_right]
  have hE2 : a (2 * r) = ∑ j ∈ Finset.range r, T (2 * r - j) j + 1 := by
    rw [a_even, Finset.sum_range_succ]
    have : 2 * r - r = r := by omega
    rw [this, T_diag]
  have hO : a (2 * r + 1) = ∑ j ∈ Finset.range r,
      (T (2 * r - (j + 1)) (j + 1) + T (2 * r - j) j) + 1 := by
    rw [a_odd, Finset.sum_range_succ']
    simp only [Nat.sub_zero, T_zero_right]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [T_step' (2 * r + 1 - (j + 1)) j (by omega)]
    have e1 : 2 * r + 1 - (j + 1) - 1 = 2 * r - (j + 1) := by omega
    have e2 : 2 * r + 1 - (j + 1) = 2 * r - j := by omega
    rw [e1, e2]
  rw [Finset.sum_add_distrib] at hO
  omega

lemma even_step (r : ℕ) : a (2 * r + 2) + T (r + 1) r = 2 * a (2 * r + 1) + 1 := by
  have hO1 : a (2 * r + 1) = ∑ j ∈ Finset.range r, T (2 * r + 1 - (j + 1)) (j + 1) + 1 := by
    rw [a_odd, Finset.sum_range_succ']
    simp [T_zero_right]
  have hO2 : a (2 * r + 1) = ∑ j ∈ Finset.range r, T (2 * r + 1 - j) j + T (r + 1) r := by
    rw [a_odd, Finset.sum_range_succ]
    have : 2 * r + 1 - r = r + 1 := by omega
    rw [this]
  have hE : a (2 * r + 2) = ∑ j ∈ Finset.range r,
      (T (2 * r + 1 - (j + 1)) (j + 1) + T (2 * r + 1 - j) j) + 1 + 1 := by
    have h0 := a_even (r + 1)
    have e0 : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [e0] at h0
    rw [h0, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_zero, T_zero_right]
    have e3 : 2 * r + 2 - (r + 1) = r + 1 := by omega
    rw [e3, T_diag]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [T_step' (2 * r + 2 - (j + 1)) j (by omega)]
    have e1 : 2 * r + 2 - (j + 1) - 1 = 2 * r + 1 - (j + 1) := by omega
    have e2 : 2 * r + 2 - (j + 1) = 2 * r + 1 - j := by omega
    rw [e1, e2]
  rw [Finset.sum_add_distrib] at hE
  omega

lemma a_closed (r : ℕ) : 2 * (a (2 * r) : ℤ) = P r + 1 ∧ (a (2 * r + 1) : ℤ) = P r := by
  induction r with
  | zero =>
    refine ⟨?_, ?_⟩ <;> simp [a, P, T, Finset.sum_range_succ]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs : (a (2 * r + 2) : ℤ) + T (r + 1) r = 2 * a (2 * r + 1) + 1 := by
      exact_mod_cast even_step r
    have ho : (a (2 * (r + 1) + 1) : ℤ) + 1 = 2 * a (2 * (r + 1)) := by
      exact_mod_cast odd_step (r + 1)
    have e0 : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [e0] at ho ⊢
    have ht := T_sub r
    have hp := P_succ r
    constructor <;> linarith

/-- Coefficients of `(1 - 4 z^2)^(-1/2)`. -/
noncomputable def w (n : ℕ) : ℚ := if n % 2 = 0 then (n.choose (n / 2) : ℚ) else 0

lemma w_even (m : ℕ) : w (2 * m) = ((2 * m).choose m : ℚ) := by
  have h2 : 2 * m / 2 = m := by omega
  simp [w, h2]

lemma w_odd (m : ℕ) : w (2 * m + 1) = 0 := by
  simp [w]

lemma w_rec (n : ℕ) : ((n : ℚ) + 2) * w (n + 2) = 4 * ((n : ℚ) + 1) * w n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have e : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [e, w_even, w_even]
    have h := Nat.succ_mul_centralBinom_succ m
    simp only [Nat.centralBinom_eq_two_mul_choose] at h
    have hq : ((m : ℚ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℚ)
        = 2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ) := by exact_mod_cast h
    push_cast
    linear_combination 2 * hq
  · have e : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    rw [e, w_odd, w_odd]
    simp

lemma a_w (n : ℕ) : 2 * (a (n + 2) : ℚ) - 2 * (a n : ℚ) = 2 * w (n + 1) + w (n + 2) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have e : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [w_odd, e, w_even]
    have h1 := (a_closed (m + 1)).1
    have h2 := (a_closed m).1
    have hp := P_succ m
    have hz : 2 * (a (2 * (m + 1)) : ℤ) - 2 * (a (2 * m) : ℤ) = ((2 * (m + 1)).choose (m + 1) : ℤ) := by
      rw [e] at hp; linarith
    have hq : 2 * (a (2 * (m + 1)) : ℚ) - 2 * (a (2 * m) : ℚ) = ((2 * (m + 1)).choose (m + 1) : ℚ) := by
      exact_mod_cast hz
    linarith
  · have e : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    have e' : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [e, w_odd, e', w_even]
    have h1 := (a_closed (m + 1)).2
    have h2 := (a_closed m).2
    have hp := P_succ m
    have e2 : 2 * m + 2 = 2 * (m + 1) := by ring
    have hz : (a (2 * (m + 1) + 1) : ℤ) - (a (2 * m + 1) : ℤ) = ((2 * (m + 1)).choose (m + 1) : ℤ) := by
      rw [e2] at hp; linarith
    have hq : (a (2 * (m + 1) + 1) : ℚ) - (a (2 * m + 1) : ℚ) = ((2 * (m + 1)).choose (m + 1) : ℚ) := by
      exact_mod_cast hz
    linarith

/-- `W = (1 - 4 z^2)^(-1/2)` satisfies `(1 - 4 z^2) W' = 4 z W`. -/
lemma W_deriv : d⁄dX ℚ (mk w) = X * (C 4 * mk w) + X ^ 2 * (C 4 * d⁄dX ℚ (mk w)) := by
  ext n
  rcases n with _ | _ | n
  · simp [coeff_derivative, w_odd 0]
  · have h := w_rec 0
    have h0 : w 0 = 1 := by simp [w]
    simp [coeff_derivative, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, h0] at h ⊢
    linarith
  · have h := w_rec (n + 1)
    have hle : 2 ≤ n + 1 + 1 := by omega
    rw [map_add, coeff_succ_X_mul, coeff_X_pow_mul', if_pos hle, coeff_C_mul, coeff_C_mul,
      coeff_derivative, coeff_derivative, coeff_mk, coeff_mk, coeff_mk]
    have e : n + 1 + 1 - 2 + 1 = n + 1 := by omega
    rw [e]
    push_cast at h ⊢
    linarith

lemma W_mul_S (S : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hS0 : coeff 0 S = 1) : mk w * S = 1 := by
  have h4 : (4 : ℚ⟦X⟧) = C 4 := (map_ofNat C 4).symm
  have h1 : S * S = 1 - C 4 * X ^ 2 := by rw [← h4, ← hS]; ring
  have h2 : S * d⁄dX ℚ S + S * d⁄dX ℚ S = -(C 4 * (X + X)) := by
    have := congrArg (d⁄dX ℚ) h1
    rw [Derivation.leibniz] at this
    simp only [smul_eq_mul] at this
    rw [this, pow_two, map_sub, Derivation.leibniz, Derivation.leibniz]
    simp
  have h3 := W_deriv
  have hU : (1 - C 4 * X ^ 2) * (d⁄dX ℚ (mk w * S) + d⁄dX ℚ (mk w * S)) = 0 := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination (-(2 * mk w * d⁄dX ℚ S)) * h1 + (mk w * S) * h2 + (2 * S) * h3
  have hne : (1 - C 4 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp at this
  have hU' := (mul_eq_zero.1 hU).resolve_left hne
  ext n
  cases n with
  | zero =>
    have h0 : w 0 = 1 := by simp [w]
    simp [coeff_zero_eq_constantCoeff_apply] at hS0 ⊢
    simp [hS0, h0]
  | succ n =>
    have := congrArg (coeff n) hU'
    rw [map_add, coeff_derivative] at this
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hz : coeff (n + 1) (mk w * S) = 0 := by
      have h' : 2 * (coeff (n + 1) (mk w * S) * ((n : ℚ) + 1)) = 0 := by
        simpa [two_mul] using this
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_left (by norm_num)) with h | h
      · exact h
      · exact absurd h hn
    rw [hz]
    simp [coeff_one]

lemma A_eq : mk (fun n => (a n : ℚ)) + mk (fun n => (a n : ℚ))
    - X ^ 2 * (mk (fun n => (a n : ℚ)) + mk (fun n => (a n : ℚ)))
    = X * (mk w + mk w) + mk w + 1 := by
  ext n
  rcases n with _ | _ | n
  · have h0 : w 0 = 1 := by simp [w]
    have ha : a 0 = 1 := by simp [a, T]
    simp [h0, ha]
  · have h0 : w 0 = 1 := by simp [w]
    have h1 : w 1 = 0 := w_odd 0
    have ha : a 1 = 1 := by simp [a, T, Finset.sum_range_succ]
    simp [coeff_X_pow_mul', coeff_succ_X_mul, h0, h1, ha, coeff_one]
  · have h := a_w n
    have hle : 2 ≤ n + 1 + 1 := by omega
    have hne : n + 1 + 1 ≠ 0 := by omega
    rw [map_sub, map_add, map_add, map_add, coeff_X_pow_mul', if_pos hle, coeff_succ_X_mul,
      map_add, map_add, coeff_mk, coeff_mk, coeff_mk, coeff_mk, coeff_one, if_neg hne]
    have e : n + 1 + 1 - 2 = n := by omega
    rw [e]
    linarith

end OMA.P124642

open OMA.S_oeis_a124642 OMA.P124642 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a124642.main := by
  intro S G hS hS0 hG
  have hWS := W_mul_S S hS hS0
  have hA := A_eq
  have key : (G - X * mk (fun n => (a n : ℚ))) * (2 * S * (1 - X ^ 2)) = 0 := by
    rw [sub_mul, hG]
    linear_combination (-(X * S)) * hA + (-(X * (2 * X + 1))) * hWS
  have hne : (2 * S * (1 - X ^ 2) : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h2 : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat C 2).symm
    rw [h2] at h
    have := congrArg (coeff 0) h
    simp [coeff_zero_eq_constantCoeff_apply] at this hS0
    simp [hS0] at this
  have hGA : G = X * mk (fun n => (a n : ℚ)) :=
    sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hne)
  rw [hGA]
  refine ⟨coeff_zero_X_mul _, fun n => ?_⟩
  rw [coeff_succ_X_mul, coeff_mk]
