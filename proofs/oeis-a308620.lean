import OMAStatements.S_oeis_a308620
import Mathlib

open OMA.S_oeis_a308620 Finset PowerSeries

private abbrev S := PowerSeries ℚ

private def weight (d i : ℕ) (n : ℕ) : ℚ := Nat.choose (i+n/d) i

private def shift (h : ℕ) (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  if h ≤ n then f (n-h) else 0

private theorem mk_shift (h : ℕ) (f : ℕ → ℚ) :
    mk (shift h f) = (X : S)^h * mk f := by
  ext n
  simp [shift, coeff_X_pow_mul']

private theorem mk_add' (f g : ℕ → ℚ) :
    mk (fun n => f n + g n) = mk f + mk g := by
  ext n
  simp

private theorem mk_sub' (f g : ℕ → ℚ) :
    mk (fun n => f n - g n) = mk f - mk g := by
  ext n
  simp

private theorem mk_scale (c : ℚ) (f : ℕ → ℚ) :
    mk (fun n => c*f n) = C c * mk f := by
  ext n
  simp [coeff_C_mul]

private theorem weight_diff (d i n : ℕ) (hd : d = 1 ∨ d = 2) :
    weight d (i+1) n - shift d (weight d (i+1)) n = weight d i n := by
  rcases hd with rfl | rfl <;> unfold shift weight <;> split
  all_goals rename_i h
  · have h' : (i+1)+(n-1)/1 = i+n/1 := by omega
    rw [h', show i+1+n/1 = (i+n/1)+1 by omega, Nat.choose_succ_succ]
    push_cast
    ring
  · have h' : n = 0 := by omega
    simp [h']
  · have h' : (i+1)+(n-2)/2 = i+n/2 := by omega
    rw [h', show i+1+n/2 = (i+n/2)+1 by omega, Nat.choose_succ_succ]
    push_cast
    ring
  · have h' : n / 2 = 0 := by omega
    simp [h']

private theorem weight_series (d i : ℕ) (hd : d = 1 ∨ d = 2) :
    (1-(X : S)^d)^(i+1) * mk (weight d i) = mk (fun n => if n < d then (1 : ℚ) else 0) := by
  induction i with
  | zero =>
    rw [pow_one, sub_mul, one_mul, ← mk_shift, ← mk_sub']
    congr 1
    funext n
    by_cases h : d ≤ n
    · simp [weight, shift, h, Nat.not_lt.mpr h]
    · simp [weight, shift, h, Nat.lt_of_not_ge h]
  | succ i ih =>
    have ee := congrArg mk (funext fun n => weight_diff d i n hd)
    rw [mk_sub', mk_shift] at ee
    rw [pow_succ, mul_assoc, sub_mul, one_mul, ee, ih]

private def F (d s i : ℕ) : S := mk (block 0 d s i)

private theorem block_shift (h d s i : ℕ) :
    mk (block h d s i) = (X : S)^h * F d s i := by
  unfold F
  rw [← mk_shift]
  congr 1
  funext n
  unfold shift block
  split_ifs with hn
  · rw [← sum_subset (range_mono (show n-h+1 ≤ n+1 by omega))]
    · apply sum_congr rfl
      intro m hm
      by_cases hval : 5*m+h ≤ n
      · rw [if_pos hval, if_pos (show 5*m+0 ≤ n-h by omega)]
        rw [show n-(5*m+h) = n-h-(5*m+0) by omega]
      · rw [if_neg hval, if_neg (show ¬ 5*m+0 ≤ n-h by omega)]
    · intro m hm hmn
      simp only [mem_range, not_lt] at hmn
      rw [if_neg (by omega)]
  · apply sum_eq_zero
    intro m hm
    rw [if_neg (by omega)]

private theorem block_split (d s i : ℕ) :
    F d s i = mk (weight d i) + (X : S)^5 * F d s (i+s) := by
  unfold F
  rw [← mk_shift, ← mk_add']
  congr 1
  funext n
  unfold block shift weight
  rw [sum_range_succ']
  simp only [Nat.mul_zero, zero_add, Nat.zero_le, if_true, Nat.sub_zero]
  by_cases hn : 5 ≤ n
  · rw [if_pos hn]
    rw [← sum_subset (range_mono (show n-5+1 ≤ n by omega))]
    · rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro m hm
      simp only [Nat.mul_succ, add_zero]
      rw [show s*m+s+i = s*m+(i+s) by omega]
      by_cases hval : 5*m+5 ≤ n
      · rw [if_pos hval, if_pos (show 5*m ≤ n-5 by omega)]
        rw [show n-(5*m+5) = n-5-5*m by omega]
      · rw [if_neg hval, if_neg (show ¬ 5*m ≤ n-5 by omega)]
    · intro m hm hmn
      simp only [mem_range, not_lt] at hmn
      rw [if_neg (by rw [Nat.mul_succ]; omega)]
  · rw [if_neg hn, add_zero]
    rw [sum_eq_zero]
    · simp
    · intro m hm
      rw [if_neg (by rw [Nat.mul_succ]; omega)]

private theorem shifts (d t : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    shift d (shift t f) n = shift t (shift d f) n := by
  by_cases h : d+t ≤ n
  · simp only [shift, if_pos (show d ≤ n by omega), if_pos (show t ≤ n by omega),
      if_pos (show t ≤ n-d by omega), if_pos (show d ≤ n-t by omega)]
    congr 1 <;> omega
  · unfold shift
    by_cases hd : d ≤ n <;> by_cases ht : t ≤ n
    all_goals simp only [hd, ht, if_true, if_false] <;>
      first | rfl | simp [show ¬t ≤ n-d by omega, show ¬d ≤ n-t by omega] |
        simp [show ¬t ≤ n-d by omega] | simp [show ¬d ≤ n-t by omega]

private theorem block_diff (d s i : ℕ) (hd : d = 1 ∨ d = 2) :
    (1-(X : S)^d) * F d s (i+1) = F d s i := by
  unfold F
  rw [sub_mul, one_mul, ← mk_shift, ← mk_sub']
  congr 1
  funext n
  have er (j : ℕ) : block 0 d s j n =
      ∑ m ∈ range (n+1), shift (5*m) (weight d (s*m+j)) n := by
    simp [block, shift, weight]
  have er' : shift d (block 0 d s (i+1)) n =
      ∑ m ∈ range (n+1), shift d (shift (5*m) (weight d (s*m+(i+1)))) n := by
    unfold shift
    split_ifs with h
    · unfold block
      simp only [add_zero]
      rw [← sum_subset (range_mono (show n-d+1 ≤ n+1 by omega))]
      · apply sum_congr rfl
        intro m hm
        simp [weight]
      · intro m hmn hm
        simp only [mem_range, not_lt] at hm
        have hz : ¬ 5*m ≤ n-d := by omega
        simp [hz]
    · symm
      apply sum_eq_zero
      intro m _
      simp [shift,h]
  rw [er, er', er, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rw [shifts]
  by_cases h : 5*m ≤ n
  · simp only [shift, h, if_true]
    simpa only [shift, Nat.add_assoc] using weight_diff d (s*m+i) (n-5*m) hd
  · simp [shift,h]

private theorem block_den (d s i : ℕ) (hd : d = 1 ∨ d = 2) :
    ((1-(X : S)^d)^s-X^5) * F d s i = (1-(X : S)^d)^s * PowerSeries.mk (weight d i) := by
  have aux (j : ℕ) : (1-(X : S)^d)^j * F d s (i+j) = F d s i := by
    induction j with
    | zero => simp
    | succ j ih => rw [show i+(j+1)=i+j+1 by omega, pow_succ, mul_assoc, block_diff d s (i+j) hd, ih]
  have he := congrArg (fun f : S => (1-X^d)^s*f) (block_split d s i)
  simp only [mul_add] at he
  change (1-(X : S)^d)^s * F d s i = _ at he
  rw [mul_left_comm _ (X^5), aux s] at he
  rw [sub_mul, he]
  ring

private theorem block_clear (h d s i : ℕ) (hd : d = 1 ∨ d = 2) :
    (1-(X : S)^d)^(i+1) * (((1-(X : S)^d)^s-X^5) * PowerSeries.mk (block h d s i)) =
      X^h * (1-(X : S)^d)^s * PowerSeries.mk (fun n => if n < d then (1 : ℚ) else 0) := by
  rw [block_shift]
  calc
    _ = (X : S)^h * ((1-X^d)^s * ((1-X^d)^(i+1) * PowerSeries.mk (weight d i))) := by
      rw [mul_left_comm _ ((1-(X : S)^d)^(i+1)), ← block_den d s i hd]
      ring
    _ = _ := by rw [weight_series d i hd]; ring

private noncomputable abbrev x : S := X
private noncomputable abbrev D : S := 1-x
private noncomputable abbrev E : S := 1-x^2
private noncomputable abbrev P : S := D^2-x^5
private noncomputable abbrev Q : S := E-x^5

private theorem delta_one : mk (fun n => if n < 1 then (1 : ℚ) else 0) = (1 : S) := by
  ext n
  simp only [coeff_mk, coeff_one]
  by_cases h : n = 0 <;> simp [h, show n < 1 ↔ n = 0 by omega]

private theorem delta_two : mk (fun n => if n < 2 then (1 : ℚ) else 0) = (1 : S)+x := by
  ext n
  simp only [coeff_mk, map_add, coeff_one, coeff_X]
  split_ifs <;> norm_num <;> omega

private theorem D_ne : D ≠ 0 := by
  intro h
  apply_fun constantCoeff at h
  simpa [D,x] using h

private theorem E_ne : E ≠ 0 := by
  intro h
  apply_fun constantCoeff at h
  simpa [E,x] using h

private theorem one_add_ne : (1+x) ≠ 0 := by
  intro h
  apply_fun constantCoeff at h
  simpa [x] using h

private theorem first_block : P * PowerSeries.mk (block 1 1 2 0) = x*D := by
  have h := block_clear 1 1 2 0 (Or.inl rfl)
  rw [delta_one] at h
  apply mul_left_cancel₀ D_ne
  simp only [pow_one, mul_one] at h
  linear_combination h

private theorem second_block : Q * PowerSeries.mk (block 1 2 1 0) = x*(1+x) := by
  have h := block_clear 1 2 1 0 (Or.inr rfl)
  rw [delta_two] at h
  apply mul_left_cancel₀ E_ne
  simp only [pow_one] at h
  linear_combination h

private theorem third_block : D * (P * PowerSeries.mk (block 7 1 2 2)) = x^7 := by
  have h := block_clear 7 1 2 2 (Or.inl rfl)
  rw [delta_one] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 D_ne)
  simp only [pow_one, mul_one] at h
  linear_combination h

private theorem fourth_block : D * (Q * PowerSeries.mk (block 7 2 1 1)) = x^7 := by
  have h := block_clear 7 2 1 1 (Or.inr rfl)
  rw [delta_two] at h
  apply mul_left_cancel₀ one_add_ne
  have h' : E * (Q * PowerSeries.mk (block 7 2 1 1)) = x^7 * (1+x) := by
    apply mul_left_cancel₀ E_ne
    simp only [pow_one] at h
    linear_combination h
  have he : E = (1+x)*D := by ring
  rw [he] at h'
  linear_combination h'

private theorem fifth_block : P * PowerSeries.mk (block 4 1 2 1) = x^4 := by
  have h := block_clear 4 1 2 1 (Or.inl rfl)
  rw [delta_one] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 D_ne)
  simp only [pow_one, mul_one] at h
  linear_combination h

private noncomputable abbrev base : S :=
  PowerSeries.mk (fun n => if n=0 then (0 : ℚ) else 1)

private theorem base_eq : D * base = x := by
  rw [show D = 1 - x^1 by simp, sub_mul, one_mul]
  ext n
  simp only [map_sub, coeff_mk, coeff_X_pow_mul', coeff_X]
  by_cases h1 : 1 ≤ n
  · rw [if_pos h1]
    by_cases h2 : n = 1
    · subst n
      norm_num
    · simp [h2, show n ≠ 0 by omega, show n-1 ≠ 0 by omega]
  · have : n = 0 := by omega
    subst n
    norm_num

private noncomputable abbrev b₁ : S := PowerSeries.mk (block 1 1 2 0)
private noncomputable abbrev b₂ : S := PowerSeries.mk (block 1 2 1 0)
private noncomputable abbrev b₃ : S := PowerSeries.mk (block 7 1 2 2)
private noncomputable abbrev b₄ : S := PowerSeries.mk (block 7 2 1 1)
private noncomputable abbrev b₅ : S := PowerSeries.mk (block 4 1 2 1)

private theorem mk_a : PowerSeries.mk a =
    base + C (1/2 : ℚ) * (b₁+b₂+b₃+b₄) + b₅ := by
  unfold a
  simp_rw [div_eq_mul_inv, mul_comm _ ((2 : ℚ)⁻¹)]
  simp only [mk_add', mk_scale]
  norm_num [one_div]

private noncomputable abbrev rhs : S := -(x^2)*(-2+2*x+x^2-2*x^3+3*x^5+x^7+x^9)

set_option maxHeartbeats 2000000 in
private theorem series_eq : (P*Q) * (PowerSeries.mk a - 2*x) = rhs := by
  have two_ne : (2 : S) ≠ 0 := by
    intro h
    apply_fun constantCoeff at h
    norm_num [map_ofNat] at h
  have half : 2 * C (1/2 : ℚ) = (1 : S) := by
    rw [← map_ofNat (C : ℚ →+* S), ← map_mul]
    norm_num
  apply mul_left_cancel₀ D_ne
  apply mul_left_cancel₀ two_ne
  rw [mk_a]
  linear_combination 2*P*Q*base_eq + D*Q*first_block + D*P*second_block +
    Q*third_block + P*fourth_block + 2*D*Q*fifth_block +
    D*P*Q*(b₁+b₂+b₃+b₄)*half

private theorem recurrence (k : ℕ) (hk : 1 ≤ k) : OMA.S_oeis_a308620.residual k = if k = 1 then 1 else 0 := by
  have pp : P*Q =
      1-C (2:ℚ)*x^1+C (2:ℚ)*x^3-x^4-C (2:ℚ)*x^5+C (2:ℚ)*x^6+x^10 := by
    simp only [map_ofNat]
    ring
  have he : (P*Q)*PowerSeries.mk a = rhs + (P*Q)*(2*x) := by
    linear_combination series_eq
  rw [pp] at he
  have hh := congrArg (coeff (k+10)) he
  rw [show (2 : S)*x = C (2:ℚ)*x^1 by simp only [map_ofNat,pow_one]] at hh
  unfold rhs at hh
  rw [show -(x^2)*(-2+2*x+x^2-2*x^3+3*x^5+x^7+x^9) =
      C (2:ℚ)*x^2-C (2:ℚ)*x^3-x^4+C (2:ℚ)*x^5-C (3:ℚ)*x^7-x^9-x^11 by
    simp only [map_ofNat]
    ring] at hh
  have hp : (1-C (2:ℚ)*x^1+C (2:ℚ)*x^3-x^4-C (2:ℚ)*x^5+C (2:ℚ)*x^6+x^10) *
        (C (2:ℚ)*x^1) =
      C (2:ℚ)*x^1-C (4:ℚ)*x^2+C (4:ℚ)*x^4-C (2:ℚ)*x^5-
        C (4:ℚ)*x^6+C (4:ℚ)*x^7+C (2:ℚ)*x^11 := by
    simp only [map_ofNat]
    ring
  rw [hp] at hh
  simp only [add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_X_pow, coeff_X_pow_mul', coeff_mk] at hh
  have h1 : k+10-1 = k+9 := by omega
  have h3 : k+10-3 = k+7 := by omega
  have h4 : k+10-4 = k+6 := by omega
  have h5 : k+10-5 = k+5 := by omega
  have h6 : k+10-6 = k+4 := by omega
  have h10 : k+10-10 = k := by omega
  have h11 : (k+10 = 11) ↔ k=1 := by omega
  simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero] at hh
  simp only [h1,h3,h4,h5,h6,h10,h11] at hh
  unfold OMA.S_oeis_a308620.residual
  by_cases h : k = 1
  · simp only [if_pos h] at hh ⊢
    linarith
  · simp only [if_neg h] at hh ⊢
    linarith
theorem OMA.solution : type_of% @OMA.S_oeis_a308620.main := by
  refine ⟨?_, ?_, ?_⟩
  · change (x^5+x^2-1)*(x^5-x^2+2*x-1)*(PowerSeries.mk a-2*x) = rhs
    rw [show (x^5+x^2-1)*(x^5-x^2+2*x-1) = P*Q by ring]
    exact series_eq
  · intro k
    have h : k+2 ≠ 1 := by omega
    simpa only [if_neg h] using recurrence (k+2) (by omega)
  · simpa using recurrence 1 (by decide)