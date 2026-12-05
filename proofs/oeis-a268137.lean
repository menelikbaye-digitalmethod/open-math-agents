import OMAStatements.S_oeis_a268137

/-!
Write `s n` for the sum of the Delannoy numbers with indices less than `n`.
The average is the integer determinant
`d n * s (n - 1) - d (n - 1) * s n`.
We prove this by telescoping, then evaluate the determinant modulo 2 and at primes.
-/

namespace Proof_S_oeis_a268137

open Finset
open OMA.S_oeis_a268137 (D R a)

private def ch (n k : ℕ) : ℤ := n.choose k
-- Pascal's identity makes H the summand of the partial sum of the rows B.
private def B (n j : ℕ) : ℤ := ch (2*j) j * ch (n+j) (2*j)
private def H (n j : ℕ) : ℤ := ch (2*j) j * ch (n+j) (2*j+1)
private def d (n : ℕ) : ℤ := ∑ j ∈ range (n+1), B n j
private def s (n : ℕ) : ℤ := ∑ k ∈ range n, d k

private lemma ch_diag (n k : ℕ) :
    ((k : ℤ)+1) * ch (n+1) (k+1) = ((n : ℤ)+1) * ch n k := by
  have h := Nat.add_one_mul_choose_eq n k
  simpa [ch, mul_comm] using (show
    (((n+1)*n.choose k : ℕ) : ℤ) = (((n+1).choose (k+1)*(k+1) : ℕ) : ℤ)
    from congrArg (fun x : ℕ => (x : ℤ)) h).symm

private lemma ch_right (n k : ℕ) :
    ((k : ℤ)+1) * ch n (k+1) = ((n : ℤ)-k) * ch n k := by
  by_cases h : k ≤ n
  · have he := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at he
    simpa [ch, mul_comm] using he
  · simp [ch, Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

private lemma B_eq (n j : ℕ) : B n j = ch n j * ch (n+j) j := by
  have h := Nat.choose_mul (n := n+j) (k := 2*j) (s := j) (by omega)
  rw [show n+j-j=n by omega, show 2*j-j=j by omega] at h
  unfold B ch
  exact_mod_cast (show (2*j).choose j * (n+j).choose (2*j) =
    n.choose j * (n+j).choose j by simpa [mul_comm] using h)

@[simp] private lemma B_zero (n : ℕ) : B n 0 = 1 := by simp [B, ch]

private lemma B_vanish {n j : ℕ} (h : n < j) : B n j = 0 := by
  simp [B_eq, ch, Nat.choose_eq_zero_of_lt h]

private lemma d_cast (n : ℕ) : (d n : ℚ) = D n := by
  simp [d, D, B_eq, ch]

private lemma d_pad {n m : ℕ} (h : n+1 ≤ m) :
    d n = ∑ j ∈ range m, B n j := by
  apply sum_subset (range_mono h)
  intro j hj hj'
  exact B_vanish (by simp only [mem_range] at hj'; omega)

private lemma H_vanish {n j : ℕ} (h : n ≤ j) : H n j = 0 := by
  simp [H, ch, Nat.choose_eq_zero_of_lt (show n+j < 2*j+1 by omega)]

private lemma H_succ (n j : ℕ) : H (n+1) j = H n j + B n j := by
  simp only [H, B, ch, show n+1+j=n+j+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
  ring

private lemma s_succ (n : ℕ) : s (n+1) = s n + d n := sum_range_succ _ _

private lemma s_eq (n : ℕ) : s n = ∑ j ∈ range n, H n j := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [s_succ, d, ih, ← add_zero (∑ j ∈ range n, H n j), ← H_vanish (le_refl n),
      ← sum_range_succ (H n), ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    exact (H_succ n j).symm

private lemma central_step (j : ℕ) :
    ((j : ℤ)+1)^2 * ch (2*(j+1)) (j+1) =
      (2*(j : ℤ)+2)*(2*(j : ℤ)+1)*ch (2*j) j := by
  have h := ch_diag (2*j) j
  have h' := ch_diag (2*j+1) j
  rw [show 2*(j+1)=2*j+1+1 by omega]
  have e : ch (2*j+1) j = ch (2*j+1) (j+1) := by
    simp [ch, Nat.choose_symm_half]
  rw [e] at h'
  push_cast at h h'
  linear_combination ((j : ℤ)+1)*h' + (2*(j : ℤ)+2)*h

private lemma ch_up_same (n k : ℕ) :
    ((n : ℤ)+1-k) * ch (n+1) k = ((n : ℤ)+1) * ch n k := by
  by_cases h : k ≤ n+1
  · have he := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub h] at he
    simpa [ch, mul_comm] using he.symm
  · simp [ch, Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n+1 < k by omega)]

private lemma B_back (n j : ℕ) :
    ((n : ℤ)+j+1) * B n j = ((n : ℤ)+1-j) * B (n+1) j := by
  have h := ch_up_same (n+j) (2*j)
  push_cast at h
  unfold B
  rw [show n+1+j=n+j+1 by omega]
  linear_combination -ch (2*j) j * h

private lemma B_step_up (n j : ℕ) :
    ((j : ℤ)+1)^2 * B (n+1) (j+1) =
      ((n : ℤ)+j+2)*((n : ℤ)+j+1)*B n j := by
  have h := ch_diag (n+j) (2*j)
  have h' := ch_diag (n+j+1) (2*j+1)
  push_cast at h h'
  unfold B
  rw [← mul_assoc, central_step, show n+1+(j+1)=n+j+1+1 by omega,
      show 2*(j+1)=2*j+1+1 by omega]
  linear_combination ch (2*j) j *
    ((2*(j : ℤ)+1)*h' + ((n : ℤ)+j+2)*h)

private lemma B_step (n j : ℕ) :
    ((j : ℤ)+1)^2 * B n (j+1) =
      ((n : ℤ)-j)*((n : ℤ)+j+1)*B n j := by
  have h := ch_diag (n+j) (2*j)
  have h' := ch_right (n+j+1) (2*j+1)
  push_cast at h h'
  unfold B
  rw [← mul_assoc, central_step, show n+(j+1)=n+j+1 by omega,
      show 2*(j+1)=2*j+1+1 by omega]
  linear_combination ch (2*j) j *
    ((2*(j : ℤ)+1)*h' + ((n : ℤ)-j)*h)

private lemma B_step_down (n j : ℕ) :
    ((j : ℤ)+1)^2 * B n (j+1) =
      ((n : ℤ)+1-j)*((n : ℤ)-j)*B (n+1) j := by
  have h := ch_right (n+j+1) (2*j)
  have h' := ch_right (n+j+1) (2*j+1)
  push_cast at h h'
  unfold B
  rw [← mul_assoc, central_step, show n+(j+1)=n+j+1 by omega,
      show n+1+j=n+j+1 by omega, show 2*(j+1)=2*j+1+1 by omega]
  linear_combination ch (2*j) j *
    ((2*(j : ℤ)+1)*h' + ((n : ℤ)-j)*h)

private lemma sum_shift {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ j ∈ range (n+1), f j = f 0 + ∑ j ∈ range n, f (j+1) := by
  simpa only [add_comm] using sum_range_succ' f n

private lemma d_rec (n : ℕ) :
    ((n : ℤ)+2) * d (n+2) + ((n : ℤ)+1) * d n =
      3*(2*(n : ℤ)+3)*d (n+1) := by
  have he (j : ℕ) :
      ((n : ℤ)+2) * B (n+2) (j+1) + ((n : ℤ)+1) * B n (j+1) =
        (2*(n : ℤ)+3) * (B (n+1) (j+1) + 2*B (n+1) j) := by
    apply mul_left_cancel₀ (show ((j : ℤ)+1)^2 ≠ 0 by positivity)
    have h₁ := B_step_up (n+1) j
    have h₂ := B_step (n+1) j
    have h₃ := B_step_down n j
    push_cast at h₁ h₂
    linear_combination ((n : ℤ)+2)*h₁ + ((n : ℤ)+1)*h₃ - (2*(n : ℤ)+3)*h₂
  have hs := sum_congr (s₁ := range (n+2)) rfl (fun j _ => he j)
  simp only [mul_add, sum_add_distrib, ← mul_sum] at hs
  have b₁ (k : ℕ) (hk : k ≤ n+2) :
      (∑ j ∈ range (n+2), B k (j+1)) = d k - 1 := by
    have h := d_pad (n := k) (m := n+2+1) (by omega)
    rw [sum_shift, B_zero] at h
    omega
  rw [b₁ _ (by omega), b₁ _ (by omega), b₁ _ (by omega), ← d] at hs
  linear_combination hs

private lemma H_bridge (n j : ℕ) :
    ((n : ℤ)+j+2) * (2*(j : ℤ)+1) * H (n+1) j =
      ((j : ℤ)+1)^2 * B (n+1) (j+1) := by
  have h := ch_diag (n+j+1) (2*j+1)
  push_cast at h
  unfold H B
  rw [← mul_assoc (((j : ℤ)+1)^2), central_step,
    show n+1+j=n+j+1 by omega, show n+1+(j+1)=n+j+1+1 by omega,
    show 2*(j+1)=2*j+1+1 by omega]
  linear_combination -(2*(j : ℤ)+1)*ch (2*j) j*h

private lemma R_coeff (n j : ℕ) :
    (B (n+1) (j+1) : ℚ) / (2*(j : ℚ)+1) =
      2*(2*(n : ℚ)+3)*(H (n+1) j : ℚ) +
      ((n : ℚ)+1)*(B n (j+1) : ℚ) -
      ((n : ℚ)+2)*(B (n+1) (j+1) : ℚ) := by
  have h := congrArg (fun x : ℤ => (x : ℚ)) (H_bridge n j)
  have h' := congrArg (fun x : ℤ => (x : ℚ)) (B_back n (j+1))
  push_cast at h h'
  apply (div_eq_iff (show (2*(j : ℚ)+1) ≠ 0 by positivity)).2
  apply mul_left_cancel₀ (show (n : ℚ)+j+2 ≠ 0 by positivity)
  linear_combination -2*(2*(n : ℚ)+3)*h -
    ((n : ℚ)+1)*(2*(j : ℚ)+1)*h'

private lemma R_eq (n : ℕ) :
    R (n+1) = 2*(2*(n : ℚ)+3)*(s (n+1) : ℚ) +
      ((n : ℚ)+1)*D n - ((n : ℚ)+2)*D (n+1) := by
  have h := sum_congr (s₁ := range (n+1)) rfl (fun j _ => R_coeff n j)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Int.cast_sum] at h
  have b₁ (k : ℕ) (hk : k ≤ n+1) :
      (∑ j ∈ range (n+1), B k (j+1)) = d k - 1 := by
    have he := d_pad (n := k) (m := n+1+1) (by omega)
    rw [sum_shift, B_zero] at he
    omega
  rw [← s_eq, b₁ _ (by omega), b₁ _ (by omega)] at h
  push_cast at h
  rw [d_cast, d_cast] at h
  have hR : R (n+1) = ∑ j ∈ range (n+1+1), (B (n+1) j : ℚ) / (2*(j : ℚ)-1) := by
    simp [R, B_eq, ch]
  rw [hR, sum_shift]
  simp only [B_zero, Int.cast_one, Nat.cast_zero, Nat.cast_succ]
  have hden (j : ℕ) : 2*((j : ℚ)+1)-1 = 2*(j : ℚ)+1 := by ring
  simp only [hden]
  linear_combination h

private def value (n : ℕ) : ℤ := d n * s (n-1) - d (n-1) * s n

private lemma a_value (n : ℕ) (hn : 0 < n) : a n = (value n : ℚ) := by
  suffices h : ∑ k ∈ range n, D k * R k = (n : ℚ) * (value n : ℚ) by
    unfold a
    rw [h]
    field_simp
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      norm_num [value, s, d, B, ch, D, R, Finset.sum_range_succ]
    | succ n =>
      rw [sum_range_succ, ih, R_eq]
      have hd := congrArg (fun x : ℤ => (x : ℚ)) (d_rec n)
      push_cast at hd
      simp only [d_cast] at hd
      have hs := congrArg (fun x : ℤ => (x : ℚ)) (s_succ n)
      have hs' := congrArg (fun x : ℤ => (x : ℚ)) (s_succ (n+1))
      push_cast at hs hs'
      simp only [d_cast] at hs hs'
      simp only [value, Nat.succ_sub_one, Int.cast_sub, Int.cast_mul,
        d_cast, Nat.cast_succ]
      rw [hs']
      linear_combination -(s (n+1) : ℚ)*hd -
        ((n : ℚ)+1)*D (n+1)*hs


private lemma value_succ (n : ℕ) :
    value (n+1) = (d (n+1) - d n) * s (n+1) - d (n+1) * d n := by
  simp only [value, Nat.add_sub_cancel]
  rw [s_succ]
  ring

private lemma ch_double (j : ℕ) :
    ch (2*(j+1)) (j+1) = 2 * ch (2*j+1) j := by
  unfold ch
  rw [show 2*(j+1)=2*j+1+1 by omega, Nat.choose_succ_succ' (2*j+1) j,
    Nat.choose_symm_half j, Nat.cast_add]
  ring

private lemma d_mod_two (n : ℕ) : (d n : ZMod 2) = 1 := by
  rw [d, sum_shift, B_zero, Int.cast_add, Int.cast_one, Int.cast_sum]
  suffices (∑ j ∈ range n, (B n (j+1) : ZMod 2)) = 0 by rw [this, add_zero]
  apply sum_eq_zero
  intro j _
  unfold B
  rw [ch_double]
  push_cast
  simp [show (2 : ZMod 2) = 0 by decide]

private lemma odd_value (n : ℕ) : Odd (value (n+1)) := by
  apply ZMod.intCast_eq_one_iff_odd.mp
  rw [value_succ]
  push_cast
  rw [d_mod_two, d_mod_two]
  simp only [sub_self, zero_mul, one_mul, zero_sub]
  decide

-- At p = n + 1, the factors in the recurrence for w give w(n,j) ≡ (-1)^j mod p².
private def w (n j : ℕ) : ℤ := ch n j * ch (n+1+j) j

private lemma w_step (n j : ℕ) :
    ((j : ℤ)+1)^2 * w n (j+1) =
      ((n : ℤ)-j)*((n : ℤ)+j+2)*w n j := by
  have h := ch_right n j
  have h' := ch_diag (n+1+j) j
  push_cast at h'
  unfold w
  rw [show n+1+(j+1)=n+1+j+1 by omega]
  linear_combination ((j : ℤ)+1)*ch (n+1+j+1) (j+1)*h +
    ((n : ℤ)-j)*ch n j*h'

private lemma H_link (n j : ℕ) :
    (2*(j : ℤ)+1) * H (n+1) j = ((n : ℤ)+1) * w n j := by
  have h := ch_diag (n+j) (2*j)
  have h' := ch_up_same (n+j) j
  push_cast at h h'
  calc
    _ = ((n : ℤ)+j+1)*B n j := by
      unfold H B
      rw [show n+1+j=n+j+1 by omega]
      linear_combination ch (2*j) j*h
    _ = _ := by
      rw [B_eq]
      unfold w
      rw [show n+1+j=n+j+1 by omega]
      linear_combination -ch n j*h'

private abbrev Sq (n : ℕ) := ZMod ((n+1)^2)

private lemma cast_prime_sq (n : ℕ) : ((n : Sq n)+1)^2 = 0 := by
  have h : (((n+1)^2 : ℕ) : Sq n) = 0 := ZMod.natCast_self _
  push_cast at h
  exact h

private lemma unit_sq {n k : ℕ} (hp : (n+1).Prime) (hk : ¬ n+1 ∣ k) :
    IsUnit (k : Sq n) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).2 hk

private lemma not_dvd_small {p k : ℕ} (h : 0 < k) (hk : k < p) : ¬ p ∣ k :=
  fun hd => (not_le_of_gt hk) (Nat.le_of_dvd h hd)

private lemma not_dvd_next {p k : ℕ} (hp : p < k) (hk : k < p+p) : ¬ p ∣ k := by
  rintro ⟨q, hq⟩
  cases q with
  | zero => simp at hq; omega
  | succ q =>
    cases q with
    | zero => simp at hq; omega
    | succ q =>
      have h : p*2 ≤ p*(q+1+1) := Nat.mul_le_mul_left p (by omega)
      rw [show p*2 = p+p by ring, ← hq] at h
      omega

private lemma w_mod (n : ℕ) (hp : (n+1).Prime) (j : ℕ) (hj : j ≤ n) :
    (w n j : Sq n) = (-1)^j := by
  induction j with
  | zero => simp [w, ch]
  | succ j ih =>
    have h := congrArg (fun x : ℤ => (x : Sq n)) (w_step n j)
    push_cast at h
    rw [ih (by omega)] at h
    have u := (unit_sq hp (not_dvd_small (k := j+1) (by omega) (by omega))).pow 2
    push_cast at u
    apply u.mul_left_cancel
    simp only [pow_succ (-1 : Sq n) j]
    have he : ((n : Sq n)-(j : Sq n))*((n : Sq n)+(j : Sq n)+2) =
        ((n : Sq n)+1)^2 - ((j : Sq n)+1)^2 := by ring
    rw [he, cast_prime_sq, zero_sub] at h
    linear_combination h

private lemma midpoint (m : ℕ) : H (2*m+1) m = w (2*m) m := by
  have h := H_link (2*m) m
  push_cast at h
  exact mul_left_cancel₀ (show 2*(m : ℤ)+1 ≠ 0 by positivity) h

private lemma sign_reflect {m j : ℕ} (hj : j ≤ m) :
    (-1 : Sq (2*m))^(2*m-j) = (-1)^j := by
  have he : 2*m-j = j+2*(m-j) := by omega
  rw [he, pow_add, pow_mul]
  simp

-- For p = 2m + 1, the noncentral H terms cancel under j ↦ 2m - j.
private lemma H_pair (m j : ℕ) (hp : (2*m+1).Prime) (hj : j < m) :
    (H (2*m+1) j : Sq (2*m)) + (H (2*m+1) (2*m-j) : Sq (2*m)) = 0 := by
  have ha := congrArg (fun x : ℤ => (x : Sq (2*m))) (H_link (2*m) j)
  have hb := congrArg (fun x : ℤ => (x : Sq (2*m))) (H_link (2*m) (2*m-j))
  push_cast at ha hb
  rw [w_mod (2*m) hp j (by omega)] at ha
  rw [w_mod (2*m) hp (2*m-j) (by omega), sign_reflect (by omega)] at hb
  have ua := unit_sq hp (not_dvd_small (k := 2*j+1) (by omega) (by omega))
  have ub := unit_sq hp (not_dvd_next (k := 2*(2*m-j)+1) (by omega) (by omega))
  push_cast at ua ub
  have h0 := cast_prime_sq (2*m)
  push_cast at h0
  have hz : (2*(m : Sq (2*m))+1) * (H (2*m+1) (2*m-j) : Sq (2*m)) = 0 := by
    apply ub.mul_left_cancel
    rw [mul_zero]
    linear_combination (2*(m : Sq (2*m))+1)*hb + (-1 : Sq (2*m))^j*h0
  have he : ((2*(2*m-j) : ℕ) : Sq (2*m)) + 1 + (2*(j : Sq (2*m))+1) =
      2*(2*(m : Sq (2*m))+1) := by
    push_cast [Nat.cast_sub (show j ≤ 2*m by omega)]
    ring
  push_cast at he
  apply ua.mul_left_cancel
  rw [mul_zero]
  linear_combination ha - hb + 2*hz + (H (2*m+1) (2*m-j) : Sq (2*m))*he

private lemma sum_pairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m : ℕ) :
    ∑ j ∈ range (2*m+1), f j =
      f m + ∑ j ∈ range m, (f j + f (2*m-j)) := by
  calc
    _ = (∑ j ∈ range (m+1), f j) + ∑ j ∈ range m, f (m+1+j) := by
      rw [← sum_range_add, show m+1+m=2*m+1 by omega]
    _ = _ := by
      rw [sum_range_succ, sum_add_distrib, ← sum_range_reflect (fun j => f (m+1+j))]
      rw [show (∑ j ∈ range m, f (m+1+(m-1-j))) = ∑ j ∈ range m, f (2*m-j) by
        apply sum_congr rfl
        intro j hj
        simp only [mem_range] at hj
        congr 1
        omega]
      ac_rfl

private lemma s_mod (m : ℕ) (hp : (2*m+1).Prime) :
    (s (2*m+1) : Sq (2*m)) = (-1)^m := by
  rw [s_eq, Int.cast_sum, sum_pairs]
  have hz : (∑ j ∈ range m, ((H (2*m+1) j : Sq (2*m)) +
      (H (2*m+1) (2*m-j) : Sq (2*m)))) = 0 := by
    apply sum_eq_zero
    intro j hj
    exact H_pair m j hp (mem_range.mp hj)
  rw [hz, add_zero, midpoint, w_mod _ hp _ (by omega)]

-- The interior binomial terms in d(p) and d(p - 1) cancel in their sum modulo p².
private lemma B_prime_dvd {n j : ℕ} (hp : (n+1).Prime) (hj : 0 < j) (hj' : j < n+1) :
    ((n : ℤ)+1) ∣ B (n+1) j := by
  rw [B_eq]
  apply dvd_mul_of_dvd_left
  unfold ch
  exact_mod_cast hp.dvd_choose_self (by omega : j ≠ 0) hj'

private lemma B_last_mod (n : ℕ) (hp : (n+1).Prime) (he : Even n) :
    (B (n+1) (n+1) : Sq n) = 2 := by
  have h : B (n+1) (n+1) = 2*w n n := by
    rw [B_eq]
    unfold w
    have h₁ : ch (n+1) (n+1) = 1 := by simp [ch]
    have h₂ : ch n n = 1 := by simp [ch]
    rw [h₁, h₂, one_mul, one_mul, show n+1+(n+1)=2*(n+1) by omega,
      show n+1+n=2*n+1 by omega, ch_double]
  rw [h, Int.cast_mul, w_mod _ hp _ le_rfl, he.neg_one_pow, mul_one]
  norm_num

private lemma B_pair_mod {n j : ℕ} (hp : (n+1).Prime) (hj : 0 < j) (hj' : j < n+1) :
    (B (n+1) j : Sq n) + (B n j : Sq n) = 0 := by
  obtain ⟨t, ht⟩ := B_prime_dvd hp hj hj'
  have h0 : ((n : Sq n)+1) * (B (n+1) j : Sq n) = 0 := by
    rw [ht]
    push_cast
    calc
      _ = ((n : Sq n)+1)^2 * (t : Sq n) := by ring
      _ = _ := by rw [cast_prime_sq, zero_mul]
  have hu := unit_sq hp (not_dvd_next (k := n+1+j) (by omega) (by omega))
  have hb := congrArg (fun x : ℤ => (x : Sq n)) (B_back n j)
  push_cast at hu hb
  apply hu.mul_left_cancel
  rw [mul_zero]
  linear_combination hb + 2*h0

private lemma d_last (n : ℕ) :
    d (n+1) = 1 + (∑ j ∈ range n, B (n+1) (j+1)) + B (n+1) (n+1) := by
  rw [d, sum_range_succ, sum_shift, B_zero]

private lemma d_pair_mod (n : ℕ) (hp : (n+1).Prime) (he : Even n) :
    (d (n+1) : Sq n) + (d n : Sq n) = 4 := by
  rw [d_last, show d n = 1 + ∑ j ∈ range n, B n (j+1) by rw [d, sum_shift, B_zero]]
  push_cast
  rw [B_last_mod n hp he]
  have h : (∑ j ∈ range n, ((B (n+1) (j+1) : Sq n) + (B n (j+1) : Sq n))) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp only [mem_range] at hj
    exact B_pair_mod hp (by omega) (by omega)
  rw [sum_add_distrib] at h
  linear_combination h

private lemma d_prime_mod (n : ℕ) (hp : (n+1).Prime) (he : Even n) :
    ∃ t : Sq n, (d (n+1) : Sq n) = 3 + ((n : Sq n)+1)*t := by
  have hd : ((n : ℤ)+1) ∣ ∑ j ∈ range n, B (n+1) (j+1) := by
    apply dvd_sum
    intro j hj
    simp only [mem_range] at hj
    exact B_prime_dvd hp (by omega) (by omega)
  obtain ⟨t, ht⟩ := hd
  refine ⟨(t : Sq n), ?_⟩
  rw [d_last, ht]
  push_cast
  rw [B_last_mod _ hp he]
  ring

private lemma prime_value (m : ℕ) (hp : (2*m+1).Prime) :
    (Odd m → (value (2*m+1) : Sq (2*m)) = -5) ∧
    (Even m → (value (2*m+1) : ZMod (2*m+1)) = -1) := by
  have hn : Even (2*m) := ⟨m, by omega⟩
  obtain ⟨t, ht⟩ := d_prime_mod (2*m) hp hn
  have hsum := d_pair_mod (2*m) hp hn
  have hprev : (d (2*m) : Sq (2*m)) = 1 - (((2*m : ℕ) : Sq (2*m))+1)*t := by
    linear_combination hsum - ht
  have hp0 := cast_prime_sq (2*m)
  have hs := s_mod m hp
  have hv : (value (2*m+1) : Sq (2*m)) =
      ((d (2*m+1) : Sq (2*m)) - (d (2*m) : Sq (2*m))) * (s (2*m+1) : Sq (2*m)) -
      (d (2*m+1) : Sq (2*m)) * (d (2*m) : Sq (2*m)) := by
    rw [value_succ]
    push_cast
    rfl
  rw [ht, hprev, hs] at hv
  constructor
  · intro hm
    rw [hm.neg_one_pow] at hv
    linear_combination hv + t^2*hp0
  · intro hm
    rw [hm.neg_one_pow] at hv
    have hh : (value (2*m+1) : Sq (2*m)) =
        -1 + 4*(((2*m : ℕ) : Sq (2*m))+1)*t := by
      linear_combination hv + t^2*hp0
    let f := ZMod.castHom (show 2*m+1 ∣ (2*m+1)^2 by
      rw [pow_two]
      exact dvd_mul_right _ _) (ZMod (2*m+1))
    have hpz : f ((((2*m : ℕ) : Sq (2*m))+1)) = 0 := by
      rw [← Nat.cast_succ, map_natCast]
      exact ZMod.natCast_self _
    have hh' := congrArg f hh
    rw [map_add, map_mul, map_mul, hpz, mul_zero, zero_mul, add_zero] at hh'
    simpa only [map_intCast, map_neg, map_one] using hh'

private lemma congr_witness (n q : ℕ) (c : ℤ) (hn : 0 < n)
    (h : (value n : ZMod q) = (c : ZMod q)) :
    ∃ m : ℤ, a n = (c : ℚ) + (q : ℚ)*m := by
  have hz := (ZMod.intCast_eq_intCast_iff c (value n) q).mp h.symm
  obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.mp hz
  exact ⟨m, by rw [a_value n hn, hm]; push_cast; rfl⟩

private lemma prime_congruences (p : ℕ) (hp : p.Prime) :
    (p % 4 = 3 → ∃ m : ℤ, a p = -5 + (p : ℚ)^2*m) ∧
    (p % 4 ≠ 3 → ∃ m : ℤ, a p = -1 + (p : ℚ)*m) := by
  rcases hp.eq_two_or_odd with h | h
  · subst p
    constructor
    · omega
    · intro _
      refine ⟨1, ?_⟩
      norm_num [a, D, R, sum_range_succ, Nat.choose]
  · let m := p/2
    have hm : p = 2*m+1 := by dsimp [m]; omega
    have hv := prime_value m (hm ▸ hp)
    constructor
    · intro h4
      have ho : Odd m := by rw [Nat.odd_iff]; omega
      have hh := congr_witness p (p^2) (-5) hp.pos (by
        rw [hm]
        simpa only [Int.cast_neg, Int.cast_ofNat] using hv.1 ho)
      simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_pow] using hh
    · intro h4
      have he : Even m := by rw [Nat.even_iff]; omega
      have hh := congr_witness p p (-1) hp.pos (by
        rw [hm]
        simpa only [Int.cast_neg, Int.cast_one] using hv.2 he)
      simpa only [Int.cast_neg, Int.cast_one] using hh

end Proof_S_oeis_a268137

theorem OMA.solution : type_of% @OMA.S_oeis_a268137.main := by
  open Proof_S_oeis_a268137 in
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨value (k+1), odd_value k, a_value (k+1) (Nat.succ_pos k)⟩
  · exact prime_congruences
