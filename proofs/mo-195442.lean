import OMAStatements.S_mo_195442

-- Credit: @i-kacba
-- The two shifted reciprocal moments are exact by Vandermonde. They
-- control large x, while the first moment alone controls bounded x.

namespace OMA.Mo195442

open OMA.S_mo_195442 Finset

noncomputable section

private theorem vandermonde (w b N : ℕ) :
    (∑ k ∈ range (N + 1), (w.choose k : ℝ) * (b.choose (N - k) : ℝ)) =
      ((w + b).choose N : ℝ) := by
  exact_mod_cast (by
    rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk] :
      (∑ k ∈ range (N + 1), w.choose k * b.choose (N - k)) = (w + b).choose N)

private theorem choose_shift (w k j : ℕ) :
    ((w+j).choose (k+j) : ℝ) * ((k+j).choose j : ℝ) =
      ((w+j).choose j : ℝ) * (w.choose k : ℝ) := by
  exact_mod_cast (by
    simpa using Nat.choose_mul (n := w+j) (k := k+j) (s := j) (Nat.le_add_left j k) :
      (w+j).choose (k+j) * (k+j).choose j = (w+j).choose j * w.choose k)

private theorem shifted_sum (w b N j : ℕ) (hb : b ≤ N) :
    (∑ k ∈ range (N+1), ((w+j).choose (k+j) : ℝ) * (b.choose (N-k) : ℝ)) =
      ((w+b+j).choose (N+j) : ℝ) := by
  rw [show w+b+j = w+j+b by omega, ← vandermonde,
    show N+j+1 = j+(N+1) by omega]
  conv_rhs => rw [sum_range_add]
  have hz : (∑ k ∈ range j, ((w+j).choose k : ℝ) * (b.choose (N+j-k) : ℝ)) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hl := mem_range.mp hk
    rw [Nat.choose_eq_zero_of_lt (show b < N+j-k by omega)]
    simp
  rw [hz, zero_add]
  apply sum_congr rfl
  intro k hk
  rw [show j+k = k+j by omega, show N+j-(k+j) = N-k by omega]

private theorem shifted_average (w b N j : ℕ) (hb : b ≤ N) (hN : N ≤ w+b) :
    average w b N (fun k => 1 / ((k+j).choose j : ℝ)) =
      ((w+b+j).choose j : ℝ) / (((N+j).choose j : ℝ) * ((w+j).choose j : ℝ)) := by
  have hd0 : ((w+b).choose N : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hN).ne'
  have hd1 : ((w+j).choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left j w)).ne'
  have hd2 : ((N+j).choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left j N)).ne'
  calc
    _ = (∑ k ∈ range (N+1), ((w+j).choose (k+j) : ℝ) * (b.choose (N-k) : ℝ)) /
          (((w+b).choose N : ℝ) * ((w+j).choose j : ℝ)) := by
      unfold average
      rw [sum_div]
      apply sum_congr rfl
      intro k hk
      have hdk : ((k+j).choose j : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_add_left j k)).ne'
      have h := choose_shift w k j
      unfold mass
      field_simp
      linear_combination -(b.choose (N-k) : ℝ) * h
    _ = _ := by
      rw [shifted_sum w b N j hb]
      have h := choose_shift (w+b) N j
      field_simp
      simpa only [mul_comm] using h

private theorem average_one (w b N : ℕ) (hb : b ≤ N) (hN : N ≤ w+b) :
    average w b N (fun _ => 1) = 1 := by
  simpa using shifted_average w b N 0 hb hN

private theorem average_add (w b N : ℕ) (f g : ℕ → ℝ) :
    average w b N (fun k => f k + g k) = average w b N f + average w b N g := by
  simp only [average, mul_add, sum_add_distrib]

private theorem average_mul (w b N : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    average w b N (fun k => f k * c) = average w b N f * c := by
  simp only [average, mul_assoc, sum_mul]

private theorem average_const (w b N : ℕ) (hb : b ≤ N) (hN : N ≤ w+b) (c : ℝ) :
    average w b N (fun _ => c) = c := by
  simpa [average_one w b N hb hN] using average_mul w b N (fun _ => 1) c

private theorem average_mono (w b N : ℕ) (f g : ℕ → ℝ)
    (h : ∀ k, k ≤ N → k ≤ w → N-k ≤ b → f k ≤ g k) :
    average w b N f ≤ average w b N g := by
  unfold average
  apply sum_le_sum
  intro k hk
  by_cases hw : k ≤ w
  · by_cases hb : N-k ≤ b
    · exact mul_le_mul_of_nonneg_left (h k (by have := mem_range.mp hk; omega) hw hb) (by
        unfold mass
        positivity)
    · simp [mass, Nat.choose_eq_zero_of_lt (by omega : b < N-k)]
  · simp [mass, Nat.choose_eq_zero_of_lt (by omega : w < k)]

private theorem choose_two (k : ℕ) :
    ((k+2).choose 2 : ℝ) * 2 = ((k : ℝ)+1)*((k : ℝ)+2) := by
  have h := choose_shift (k+1) 1 1
  rw [show k+1+1 = k+2 by omega] at h
  simpa [Nat.choose_one_right, Nat.cast_add, mul_comm] using h

private theorem first_average (w b N : ℕ) (hb : b ≤ N) (hN : N ≤ w+b) :
    average w b N (fun k => 1 / ((k : ℝ)+1)) =
      (((w+b : ℕ) : ℝ)+1) / (((N : ℝ)+1)*((w : ℝ)+1)) := by
  simpa [Nat.choose_one_right, Nat.cast_add] using shifted_average w b N 1 hb hN

private theorem second_average (w b N : ℕ) (hb : b ≤ N) (hN : N ≤ w+b) :
    average w b N (fun k => 1 / (((k : ℝ)+1)*((k : ℝ)+2))) =
      ((((w+b : ℕ) : ℝ)+1) / (((N : ℝ)+1)*((w : ℝ)+1))) *
      ((((w+b : ℕ) : ℝ)+2) / (((N : ℝ)+2)*((w : ℝ)+2))) := by
  have hterm (k : ℕ) : 1 / (((k : ℝ)+1)*((k : ℝ)+2)) =
      (1 / ((k+2).choose 2 : ℝ)) * (1/2) := by
    rw [← choose_two k]
    ring
  simp_rw [hterm]
  rw [average_mul, shifted_average w b N 2 hb hN]
  have hchoose (k : ℕ) : ((k+2).choose 2 : ℝ) = ((k : ℝ)+1)*((k : ℝ)+2)/2 := by
    linarith [choose_two k]
  rw [hchoose, hchoose, hchoose]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  have hw1 : (w : ℝ) + 1 ≠ 0 := by positivity
  have hw2 : (w : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  <;> ring

private def f (a N j x : ℝ) : ℝ :=
  (N + j + (a-1)*x) / ((N+j)*(a*x+j))

private theorem count_total (a N x : ℕ) (ha : 1 ≤ a) (hx : x ≤ N) :
    a*x + (N-x) = N + (a-1)*x := by
  have h : a*x = (a-1)*x+x := by
    conv_lhs => rw [show a = a-1+1 by omega, Nat.add_mul, Nat.one_mul]
  omega

private theorem f_one (a N x : ℕ) (ha : 1 ≤ a) (hx : x ≤ N) :
    average (a*x) (N-x) N (fun k => 1 / ((k : ℝ)+1)) = f a N 1 x := by
  have ht := count_total a N x ha hx
  rw [first_average _ _ _ (Nat.sub_le _ _) (by omega), ht]
  push_cast [Nat.cast_sub ha]
  unfold f
  ring

private theorem f_two (a N x : ℕ) (ha : 1 ≤ a) (hx : x ≤ N) :
    average (a*x) (N-x) N (fun k => 1 / (((k : ℝ)+1)*((k : ℝ)+2))) =
    f a N 1 x * f a N 2 x := by
  have ht := count_total a N x ha hx
  rw [second_average _ _ _ (Nat.sub_le _ _) (by omega), ht]
  push_cast [Nat.cast_sub ha]
  unfold f
  ring

private theorem remainder_bound (a N x : ℕ) (ha : 1 ≤ a) (hx : 0 < x) (hN : x ≤ N) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 2/(x : ℝ)^3 ∧
      reciprocalMean a N x = f a N 1 x + f a N 1 x * f a N 2 x + r := by
  let rfun (k : ℕ) : ℝ := 2 / ((k : ℝ)*((k : ℝ)+1)*((k : ℝ)+2))
  let w := a*x
  let b := N-x
  have hb : b ≤ N := Nat.sub_le _ _
  have ht : N ≤ w+b := by
    dsimp [w,b]
    rw [count_total a N x ha hN]
    omega
  refine ⟨average w b N rfun, ?_, ?_, ?_⟩
  · rw [← average_const w b N hb ht (0 : ℝ)]
    exact average_mono _ _ _ _ _ (fun k _ _ _ => by unfold rfun; positivity)
  · rw [← average_const w b N hb ht (2/(x : ℝ)^3)]
    apply average_mono
    intro k hk _ hkb
    have hxk : (x : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show x ≤ k by dsimp [b] at hkb; omega)
    have hxp : (0 : ℝ) < x := by exact_mod_cast hx
    have hkp : (0 : ℝ) < k := hxp.trans_le hxk
    unfold rfun
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_succ, pow_two]
    gcongr <;> linarith
  · have eqn : average w b N (fun k => 1/(k : ℝ)) =
        average w b N (fun k =>
          1/((k : ℝ)+1) + 1/(((k : ℝ)+1)*((k : ℝ)+2)) + rfun k) := by
      apply le_antisymm <;> apply average_mono
      all_goals
        intro k hk _ hkb
        have hkp : (0 : ℝ) < k := by
          exact_mod_cast (show 0 < k by dsimp [b] at hkb; omega)
        have heq : 1/(k : ℝ) =
            1/((k : ℝ)+1) + 1/(((k : ℝ)+1)*((k : ℝ)+2)) + rfun k := by
          unfold rfun
          have h₁ : (k : ℝ)+1 ≠ 0 := by positivity
          have h₂ : (k : ℝ)+2 ≠ 0 := by positivity
          field_simp [hkp.ne', h₁, h₂]
          <;> ring
        simp [heq]
    unfold reciprocalMean
    change average w b N _ = _
    rw [eqn, average_add, average_add, f_one a N x ha hN, f_two a N x ha hN]

private theorem point_bound (k w : ℝ) (hk : 1 ≤ k) (hkw : k ≤ w) :
    1/k ≤ 4*(1/(k+1)) + (1/w - 4/(w+1)) := by
  have hp : 0 < k := by linarith
  have hwp : 0 < w := hp.trans_le hkw
  have hk₁ : k+1 ≠ 0 := by positivity
  have hw₁ : w+1 ≠ 0 := by positivity
  have hl : 1/k-1/w = (w-k)/(k*w) := by
    field_simp [hp.ne', hwp.ne']
  have hr : 1/(k+1)-1/(w+1) = (w-k)/((k+1)*(w+1)) := by
    field_simp [hk₁, hw₁]
    <;> ring
  have hmul : (k+1)*(w+1) ≤ 4*(k*w) := calc
    _ ≤ (2*k)*(2*w) := by gcongr <;> linarith
    _ = _ := by ring
  have h : 1/k-1/w ≤ 4 * (1/(k+1)-1/(w+1)) := calc
    _ = (4*(w-k))/(4*(k*w)) := by rw [hl]; ring
    _ ≤ (4*(w-k))/((k+1)*(w+1)) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hmul
    _ = _ := by rw [hr]; ring
  convert (sub_le_iff_le_add.mp h) using 1 <;> ring

private theorem bounded_error (a N x : ℕ) (ha : 1 ≤ a) (hx : 0 < x) (hN : x ≤ N) :
    0 ≤ reciprocalMean a N x - 1/((a : ℝ)*x) ∧
      reciprocalMean a N x - 1/((a : ℝ)*x) ≤ 4/((N : ℝ)+1) := by
  let w := a*x
  let b := N-x
  have ht := count_total a N x ha hN
  have hnb : N ≤ w+b := by dsimp [w,b]; omega
  have hb : b ≤ N := Nat.sub_le _ _
  have hwp : 0 < w := Nat.mul_pos (by omega) hx
  have hd : (w : ℝ)+1 ≠ 0 := by positivity
  have hdn : (N : ℝ)+1 ≠ 0 := by positivity
  have hlo : 1/(w : ℝ) ≤ average w b N (fun k => 1/(k : ℝ)) := by
    rw [← average_const w b N hb hnb (1/(w : ℝ))]
    apply average_mono
    intro k hk hkw hkb
    have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by dsimp [b] at hkb; omega)
    exact div_le_div_of_nonneg_left (by norm_num) hkp (by exact_mod_cast hkw)
  have hhi : average w b N (fun k => 1/(k : ℝ)) ≤
      average w b N (fun k => (1/((k : ℝ)+1))*4 + (1/(w : ℝ)-4/((w : ℝ)+1))) := by
    apply average_mono
    intro k hk hkw hkb
    have hkp : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by dsimp [b] at hkb; omega)
    simpa [mul_comm] using point_bound k w hkp (by exact_mod_cast hkw)
  rw [average_add, average_mul, average_const w b N hb hnb, first_average _ _ _ hb hnb] at hhi
  have hs : ((w+b : ℕ) : ℝ) = (w : ℝ) + N - x := by
    dsimp [b]
    push_cast [Nat.cast_sub hN]
    ring
  rw [hs] at hhi
  have hid : (((w : ℝ)+N-x+1) / (((N : ℝ)+1)*((w : ℝ)+1)))*4 -
      4/((w : ℝ)+1) = 4*((w : ℝ)-x)/(((N : ℝ)+1)*((w : ℝ)+1)) := by
    field_simp
    <;> ring
  have hle : 4*((w : ℝ)-x)/(((N : ℝ)+1)*((w : ℝ)+1)) ≤ 4/((N : ℝ)+1) := by
    rw [show 4*((w : ℝ)-x)/(((N : ℝ)+1)*((w : ℝ)+1)) =
      (4*((w : ℝ)-x)/((w : ℝ)+1))/((N : ℝ)+1) by field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (w : ℝ)+1)).2
    have hx' : (0 : ℝ) ≤ x := by positivity
    linarith
  have hc : (w : ℝ) = (a : ℝ)*x := by simp [w]
  unfold reciprocalMean
  change 0 ≤ average w b N _ - _ ∧ _
  rw [← hc]
  constructor
  · exact sub_nonneg.mpr hlo
  · calc
      _ ≤ (((w : ℝ)+N-x+1) / (((N : ℝ)+1)*((w : ℝ)+1)))*4 -
            4/((w : ℝ)+1) := by linarith only [hhi]
      _ = _ := hid
      _ ≤ _ := hle

private theorem ratio_loss (t j x : ℝ) (hx : 0 < x) (ht : x ≤ t) (hj : 0 ≤ j) :
    1 - t/(t+j) ≤ j/x := by
  have htp : 0 < t+j := by linarith
  calc
    _ = j/(t+j) := by field_simp [htp.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left hj hx (by linarith)

private theorem f_bounds (a N j x : ℝ) (ha : 1 ≤ a) (hx : 0 < x)
    (hN : x ≤ N) (hj : 0 ≤ j) : 0 ≤ f a N j x ∧ f a N j x ≤ 1/x := by
  have hnp : 0 < N+j := by linarith
  have hap : 0 < a := by linarith
  have hax : 0 < a*x+j := by positivity
  unfold f
  constructor
  · exact div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hx.le]) (by positivity)
  · calc
      _ ≤ ((N+j)*a)/((N+j)*(a*x+j)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ N+j-x by linarith)]
      _ = a/(a*x+j) := by field_simp [hnp.ne', hax.ne']
      _ ≤ 1/x := by
        apply (div_le_div_iff₀ hax hx).2
        linarith

private theorem f_difference (a N j x : ℝ) (ha : 1 ≤ a) (hx : 0 < x)
    (hN : x ≤ N) (hj : 0 ≤ j) :
    0 ≤ x*(x+1)*(f a N j x - f a N j (x+1)) ∧
      x*(x+1)*(f a N j x - f a N j (x+1)) ≤ 1/a ∧
      1/a-x*(x+1)*(f a N j x - f a N j (x+1)) ≤ 3*j/x := by
  have hap : 0 < a := by linarith
  have hp : 0 < N+j := by linarith
  have hax : x ≤ a*x := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hx.le]
  have hay : x ≤ a*(x+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ x+1 by linarith)]
  have hxp : 0 < a*x+j := by linarith
  have hyp : 0 < a*(x+1)+j := by linarith
  let u := a*x/(a*x+j)
  let v := a*(x+1)/(a*(x+1)+j)
  let t := (a*N+j)/(a*(N+j))
  have he : x*(x+1)*(f a N j x - f a N j (x+1)) = (1/a)*(u*v*t) := by
    unfold f u v t
    field_simp [hap.ne', hp.ne', hxp.ne', hyp.ne']
    <;> ring
  have hu : 0 ≤ u ∧ u ≤ 1 := by
    exact ⟨div_nonneg (by positivity) hxp.le, (div_le_iff₀ hxp).2 (by linarith)⟩
  have hv : 0 ≤ v ∧ v ≤ 1 := by
    exact ⟨div_nonneg (by positivity) hyp.le, (div_le_iff₀ hyp).2 (by linarith)⟩
  have ht : 0 ≤ t ∧ t ≤ 1 := by
    have hnp : 0 ≤ N := hx.le.trans hN
    exact ⟨div_nonneg (by positivity) (by positivity),
      (div_le_iff₀ (mul_pos hap hp)).2
        (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hj])⟩
  have htl : N/(N+j) ≤ t := by
    apply (div_le_div_iff₀ hp (mul_pos hap hp)).2
    nlinarith [mul_nonneg hj hp.le]
  have hul : 1-u ≤ j/x := ratio_loss _ _ _ hx hax hj
  have hvl : 1-v ≤ j/x := ratio_loss _ _ _ hx hay hj
  have htl' : 1-t ≤ j/x := (sub_le_sub_left htl 1).trans (ratio_loss _ _ _ hx hN hj)
  have huv0 := mul_nonneg hu.1 hv.1
  have huv1 := (mul_le_of_le_one_right hu.1 hv.2).trans hu.2
  have hprod0 := mul_nonneg huv0 ht.1
  have hprod1 := (mul_le_of_le_one_right huv0 ht.2).trans huv1
  have hdiff : 1-u*v*t ≤ 3*j/x := by
    have h₁ := mul_le_of_le_one_left (sub_nonneg.mpr hv.2) hu.2
    have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr ht.2) huv1
    calc
      _ = (1-u)+u*(1-v)+(u*v)*(1-t) := by ring
      _ ≤ j/x + j/x + j/x := add_le_add (add_le_add hul (h₁.trans hvl)) (h₂.trans htl')
      _ = _ := by ring
  rw [he]
  have hac : 0 ≤ 1/a := by positivity
  have hac₁ : 1/a ≤ 1 := (div_le_iff₀ hap).2 (by linarith)
  refine ⟨mul_nonneg hac hprod0, mul_le_of_le_one_right hac hprod1, ?_⟩
  have hh := mul_le_of_le_one_left (sub_nonneg.mpr hprod1) hac₁
  nlinarith only [hh, hdiff]

private theorem large_error (a N x : ℕ) (ha : 1 ≤ a) (hx : 0 < x) (hN : x+1 ≤ N) :
    |(x : ℝ)*((x : ℝ)+1)*(reciprocalMean a N x-reciprocalMean a N (x+1))-1/(a : ℝ)|
      ≤ 9/(x : ℝ) := by
  obtain ⟨r, hr, hru, he⟩ := remainder_bound a N x ha hx (by omega)
  obtain ⟨s, hs, hsu, he'⟩ := remainder_bound a N (x+1) ha (by omega) hN
  let t : ℝ := x
  have ht : 1 ≤ t := by
    dsimp [t]
    exact_mod_cast (show 1 ≤ x by omega)
  have htp : 0 < t := by linarith
  have hl : t+1 ≤ (N : ℝ) := by
    dsimp [t]
    exact_mod_cast hN
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  let d (j : ℝ) := t*(t+1)*(f a N j t - f a N j (t+1))
  have hd₁ : 0 ≤ d 1 ∧ d 1 ≤ 1/(a : ℝ) ∧ 1/(a : ℝ)-d 1 ≤ 3/t := by
    simpa [d] using f_difference a N 1 t har htp (by linarith) (by norm_num)
  have hd₂ : 0 ≤ d 2 ∧ d 2 ≤ 1/(a : ℝ) := by
    have h := f_difference a N 2 t har htp (by linarith) (by norm_num)
    exact ⟨h.1, h.2.1⟩
  have ha₁ : 1/(a : ℝ) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (a : ℝ))).2 (by linarith)
  have hf₂ := f_bounds a N 2 t har htp (by linarith) (by norm_num)
  have hf₁ := f_bounds a N 1 (t+1) har (by positivity) hl (by norm_num)
  have hfrac : 1/(t+1) ≤ 1/t := div_le_div_of_nonneg_left (by norm_num) htp (by linarith)
  let p := d 1 * f a N 2 t + d 2 * f a N 1 (t+1)
  have hp₀ : 0 ≤ p := add_nonneg (mul_nonneg hd₁.1 hf₂.1) (mul_nonneg hd₂.1 hf₁.1)
  have hp₁ : p ≤ 2/t := calc
    _ ≤ 1*(1/t)+1*(1/t) := add_le_add
      (mul_le_mul (hd₁.2.1.trans ha₁) hf₂.2 hf₂.1 zero_le_one)
      (mul_le_mul (hd₂.2.trans ha₁) (hf₁.2.trans hfrac) hf₁.1 zero_le_one)
    _ = _ := by ring
  have hp' : t*(t+1)*(f a N 1 t*f a N 2 t - f a N 1 (t+1)*f a N 2 (t+1)) = p := by
    unfold p d
    ring
  have hsc : s ≤ 2/t^3 := hsu.trans (by
    change 2/((↑(x+1) : ℝ)^3) ≤ 2/(↑x : ℝ)^3
    push_cast
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
    linarith)
  have hscaled : t*(t+1)*(2/t^3) ≤ 4/t := by
    calc
      _ ≤ (t*(2*t))*(2/t^3) := by gcongr <;> linarith
      _ = _ := by field_simp [htp.ne'] <;> ring
  have hrlo : -(4/t) ≤ t*(t+1)*(r-s) := by
    have h := mul_le_mul_of_nonneg_left (show -(2/t^3) ≤ r-s by linarith)
      (show 0 ≤ t*(t+1) by positivity)
    rw [mul_neg] at h
    linarith
  have hrhi : t*(t+1)*(r-s) ≤ 4/t := by
    exact (mul_le_mul_of_nonneg_left (show r-s ≤ 2/t^3 by linarith) (by positivity)).trans hscaled
  change |t*(t+1)*(_-_)-_| ≤ _
  rw [he, he']
  push_cast
  change |t*(t+1)*(f a N 1 t+f a N 1 t*f a N 2 t+r-
    (f a N 1 (t+1)+f a N 1 (t+1)*f a N 2 (t+1)+s))-1/(a : ℝ)| ≤ 9/t
  rw [show t*(t+1)*(f a N 1 t+f a N 1 t*f a N 2 t+r-
    (f a N 1 (t+1)+f a N 1 (t+1)*f a N 2 (t+1)+s)) = d 1+p+t*(t+1)*(r-s) by
      rw [← hp']; unfold d; ring]
  apply abs_le.mpr
  have hdlo : -(3/t) ≤ d 1 - 1/(a : ℝ) := by linarith only [hd₁.2.2]
  have hdhi : d 1 - 1/(a : ℝ) ≤ 0 := sub_nonpos.mpr hd₁.2.1
  rw [show d 1+p+t*(t+1)*(r-s)-1/(a : ℝ) =
    (d 1-1/(a : ℝ))+p+t*(t+1)*(r-s) by ring]
  constructor
  · calc
      _ ≤ -(7/t) := neg_le_neg (div_le_div_of_nonneg_right (by norm_num) htp.le)
      _ = -(3/t)+0+ -(4/t) := by ring
      _ ≤ _ := add_le_add (add_le_add hdlo hp₀) hrlo
  · calc
      _ ≤ 0+2/t+4/t := add_le_add (add_le_add hdhi hp₁) hrhi
      _ = 6/t := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) htp.le

theorem uniform : type_of% @OMA.S_mo_195442.main := by
  intro a ha ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (9/ε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4*(M : ℝ)*((M : ℝ)+1)/ε)
  refine ⟨N₀, ?_⟩
  intro N hN x hx hxn
  have ha' : 1 ≤ a := by omega
  have hxp : 0 < (x : ℝ) := by exact_mod_cast hx
  by_cases hm : M ≤ x
  · apply (large_error a N x ha' hx (by omega)).trans_lt
    have hmx : (M : ℝ) ≤ x := by exact_mod_cast hm
    have h := (div_lt_iff₀ hε).mp (hM.trans_le hmx)
    apply (div_lt_iff₀ hxp).mpr
    linarith
  · obtain ⟨hr, hr'⟩ := bounded_error a N x ha' hx (by omega)
    obtain ⟨hs, hs'⟩ := bounded_error a N (x+1) ha' (by omega) (by omega)
    push_cast at hs hs'
    let r := OMA.S_mo_195442.reciprocalMean a N x - 1/((a : ℝ)*x)
    let s := OMA.S_mo_195442.reciprocalMean a N (x+1) - 1/((a : ℝ)*((x : ℝ)+1))
    have hbase : (x : ℝ)*((x : ℝ)+1)*
        (1/((a : ℝ)*x)-1/((a : ℝ)*((x : ℝ)+1))) = 1/(a : ℝ) := by
      have hap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have hx' : (x : ℝ)+1 ≠ 0 := by positivity
      field_simp [hap.ne', hxp.ne', hx'] <;> ring
    have he : (x : ℝ)*((x : ℝ)+1)*
        (OMA.S_mo_195442.reciprocalMean a N x - OMA.S_mo_195442.reciprocalMean a N (x+1)) - 1/(a : ℝ) =
      (x : ℝ)*((x : ℝ)+1)*(r-s) := by
      rw [← hbase]
      dsimp [r,s]
      ring
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x : ℝ)*((x : ℝ)+1))]
    have hrs : |r-s| ≤ 4/((N : ℝ)+1) := by
      apply abs_le.mpr
      dsimp [r,s]
      constructor <;> linarith
    have hxm : (x : ℝ) ≤ M := by exact_mod_cast (show x ≤ M by omega)
    calc
      _ ≤ ((M : ℝ)*((M : ℝ)+1))*(4/((N : ℝ)+1)) := by gcongr
      _ = 4*(M : ℝ)*((M : ℝ)+1)/((N : ℝ)+1) := by ring
      _ < ε := by
        have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
        have hNp : (0 : ℝ) < (N : ℝ)+1 := by positivity
        have hh := (div_lt_iff₀ hε).mp (hN₀.trans_le hN')
        apply (div_lt_iff₀ hNp).mpr
        nlinarith

end

end OMA.Mo195442

theorem OMA.solution : type_of% @OMA.S_mo_195442.main := OMA.Mo195442.uniform
