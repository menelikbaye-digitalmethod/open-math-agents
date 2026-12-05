import OMAStatements.S_oeis_a351321

private def K : ℚ := 3591145152/244140625
private def U (t : ℚ) : ℚ := |t-1|
private def V (t : ℚ) : ℚ := |t+1|
private def X (t : ℚ) : ℚ := (5/4)*t^2+(32/25)*t+23311/12500
private def Y (t : ℚ) : ℚ := (5/4)*t^2-(32/25)*t+23311/12500

private theorem X_nonneg (t : ℚ) : 0 ≤ X t := by
  change 0 ≤ (5/4)*t^2+(32/25)*t+23311/12500
  nlinarith [sq_nonneg (t+64/125)]

private theorem Y_nonneg (t : ℚ) : 0 ≤ Y t := by
  change 0 ≤ (5/4)*t^2-(32/25)*t+23311/12500
  nlinarith [sq_nonneg (t-64/125)]

-- The terms of degrees five and three cancel, leaving a linear expression.
private theorem model (t : ℚ) :
    U t^6 - V t^6 + X t^3 - Y t^3 = K*t := by
  unfold U V X Y K
  rw [(show Even 6 by decide).pow_abs, (show Even 6 by decide).pow_abs]
  ring

private theorem model_bound (t : ℚ) (hl : 1/3 ≤ t) (hh : t ≤ 2/5) :
    V t^6 + Y t^3 ≤ 3*(K*t) := by
  have ht : 0 ≤ t := by linarith
  have hv : V t ≤ 7/5 := by
    unfold V
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hsq : t^2 ≤ (2/5 : ℚ)^2 := by gcongr
  have hy : Y t ≤ 5/3 := by unfold Y; linarith
  have hv6 : V t^6 ≤ (7/5 : ℚ)^6 := by gcongr; exact abs_nonneg _
  have hy3 : Y t^3 ≤ (5/3 : ℚ)^3 := by gcongr; exact Y_nonneg _
  unfold K
  linarith

-- Consecutive sixth powers of this geometric sequence have ratio below 6 / 5.
private theorem near_sixth (z : ℚ) (hz : 1/64 ≤ z) :
    ∃ s : ℚ, 0 < s ∧ z < s^6 ∧ s^6 ≤ (6/5)*z := by
  let f (k : ℕ) : ℚ := (1/2)*(101/100)^k
  have ex : ∃ k, z < f k^6 := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (64*z) (by norm_num : 1 < (101/100 : ℚ)^6)
    refine ⟨k,?_⟩
    unfold f
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 6, pow_mul]
    linarith
  let k := Nat.find ex
  have hk : z < f k^6 := Nat.find_spec ex
  have hk0 : k ≠ 0 := by
    intro h
    rw [h] at hk
    norm_num [f] at hk
    linarith
  have hp : f (k-1)^6 ≤ z := le_of_not_gt (Nat.find_min ex (by omega : k-1 < k))
  refine ⟨f k, by unfold f; positivity, hk, ?_⟩
  have hstep : f k = f (k-1)*(101/100) := by
    have he : (101/100 : ℚ)^k = (101/100 : ℚ)^(k-1)*(101/100) := by
      conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
    simp only [f,he,mul_assoc]
  rw [hstep,mul_pow]
  exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    (by rw [mul_comm z]; exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith))

private theorem rational_model (n : ℕ) (hn : 3 ≤ n) :
    ∃ u v x y : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ x ∧ 0 ≤ y ∧
      (n : ℚ) + (v^6+y^3) = u^6+x^3 ∧ v^6+y^3 ≤ (n : ℚ)^2 := by
  let z : ℚ := n/(K*(2/5))
  have hK : 0 < K := by norm_num [K]
  have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
  have hden : 0 < K*(2/5) := by positivity
  have hz : 1/64 ≤ z := by
    apply (le_div_iff₀ hden).2
    norm_num [K]
    linarith
  obtain ⟨s,hs,hlo,hhi⟩ := near_sixth z hz
  have hsden : 0 < K*s^6 := by positivity
  let t : ℚ := n/(K*s^6)
  have hprod : z*(K*(2/5)) = (n : ℚ) := by
    dsimp [z]
    exact div_mul_cancel₀ _ hden.ne'
  have hlow : 1/3 ≤ t := by
    apply (le_div_iff₀ hsden).2
    have h := mul_le_mul_of_nonneg_right hhi hden.le
    rw [mul_assoc, hprod] at h
    linarith
  have hhigh : t ≤ 2/5 := by
    apply (div_le_iff₀ hsden).2
    have h := mul_lt_mul_of_pos_right hlo hden
    rw [hprod] at h
    linarith
  have he : (K*s^6)*t = (n : ℚ) := by
    dsimp [t]
    rw [mul_comm, div_mul_cancel₀ _ hsden.ne']
  refine ⟨s*U t,s*V t,s^2*X t,s^2*Y t,
    mul_nonneg hs.le (abs_nonneg _),mul_nonneg hs.le (abs_nonneg _),
    mul_nonneg (sq_nonneg s) (X_nonneg _),mul_nonneg (sq_nonneg s) (Y_nonneg _),?_,?_⟩
  · linear_combination -s^6 * model t - he
  · calc
      (s*V t)^6+(s^2*Y t)^3 = s^6*(V t^6+Y t^3) := by ring
      _ ≤ s^6*(3*(K*t)) := mul_le_mul_of_nonneg_left (model_bound t hlow hhigh) (by positivity)
      _ = 3*n := by linear_combination 3*he
      _ ≤ (n : ℚ)^2 := by nlinarith

private theorem numerator_nat (m : ℕ) (q : ℚ) (hq : 0 ≤ q) (hd : q.den ∣ m) :
    ∃ w : ℕ, (w : ℚ) = (m : ℚ)*q := by
  obtain ⟨d,rfl⟩ := hd
  have hnum : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  refine ⟨q.num.toNat*d,?_⟩
  rw [Nat.cast_mul,hnum,Nat.cast_mul]
  calc
    (q.num : ℚ)*d = (q.den : ℚ)*d*((q.num : ℚ)/q.den) := by
      have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      field_simp
    _ = (q.den : ℚ)*d*q := by rw [Rat.num_div_den]

theorem OMA.solution : type_of% @OMA.S_oeis_a351321.main := by
  constructor
  · intro q
    let t := q/K
    have hK : K ≠ 0 := by norm_num [K]
    refine ⟨U t,V t,X t,Y t,abs_nonneg _,abs_nonneg _,X_nonneg _,Y_nonneg _,?_⟩
    rw [model, mul_comm, div_mul_cancel₀ _ hK]
  · intro n
    by_cases hn : n < 3
    · interval_cases n
      · exact ⟨1,0,0,0,0,by decide,by decide,by decide⟩
      · exact ⟨1,1,0,0,0,by decide,by decide,by decide⟩
      · exact ⟨1,1,1,0,0,by decide,by decide,by decide⟩
    obtain ⟨u,v,x,y,hu,hv,hx,hy,he,hbound⟩ := rational_model n (by omega)
    let m := u.den*v.den*x.den*y.den
    have hmp : 0 < m := by
      unfold m
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos u.den_pos v.den_pos) x.den_pos) y.den_pos
    obtain ⟨U,HU⟩ := numerator_nat m u hu ⟨v.den*x.den*y.den, by unfold m; ring⟩
    obtain ⟨V,HV⟩ := numerator_nat m v hv ⟨u.den*x.den*y.den, by unfold m; ring⟩
    obtain ⟨X,HX⟩ := numerator_nat m x hx ⟨u.den*v.den*y.den, by unfold m; ring⟩
    obtain ⟨Y,HY⟩ := numerator_nat m y hy ⟨u.den*v.den*x.den, by unfold m; ring⟩
    refine ⟨m,U,m*X,V,m*Y,hmp, ?_, ?_⟩
    · apply (Nat.cast_inj (R := ℚ)).mp
      push_cast
      rw [HU,HV,HX,HY]
      linear_combination (m:ℚ)^6 * he
    · apply (Nat.cast_le (α := ℚ)).mp
      push_cast
      rw [HV,HY]
      calc
        ((m:ℚ)*v)^6+((m:ℚ)*((m:ℚ)*y))^3 = (m:ℚ)^6*(v^6+y^3) := by ring
        _ ≤ (m:ℚ)^6*(n:ℚ)^2 := mul_le_mul_of_nonneg_left hbound (by positivity)