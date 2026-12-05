import OMAStatements.S_oeis_a321122

/-!
Robert Leshner, with Codex (GPT-6).
The square-root weights are those of Ahlberg, Nilson and Walsh, as given
by Franck Maminirina Ramaharo in A321121 and A321122.
-/

namespace OMA.S_oeis_a321122

/-! Quadratic conjugates and the signed second-order sequences. -/

private noncomputable def t : ℝ := -2-Real.sqrt 3

private theorem roots : s*t=1 ∧ s+t=-4 ∧ s^2+4*s+1=0 ∧ t^2+4*t+1=0 ∧ s≠0 ∧ 1-s≠0 := by
  have h := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  have hh := Real.sqrt_nonneg (3:ℝ)
  unfold s t
  constructor; · nlinarith
  constructor; · ring
  constructor; · nlinarith
  constructor; · nlinarith
  constructor <;> intro hz <;> nlinarith

private def pair (x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (x,y)
  | n+1 => let a := pair x y n; (a.2,-4*a.2-a.1)

private def v (x y : ℤ) (n : ℕ) : ℤ := (pair x y n).1

private lemma v_step (x y : ℤ) (n : ℕ) :
    v x y (n+2) = -4*v x y (n+1)-v x y n := rfl

private abbrev b := v (-1) 1
private abbrev c := v 0 1
private abbrev evenProfile := v 1 (-2)
private abbrev oddProfile := v 1 (-5)

private theorem geom_rec (u v' : ℝ) (n : ℕ) :
    u*s^(n+2)+v'*t^(n+2) =
      -4*(u*s^(n+1)+v'*t^(n+1))-(u*s^n+v'*t^n) := by
  rw [pow_add s n 2, pow_add t n 2, pow_succ, pow_succ]
  linear_combination u*s^n*roots.2.2.1 + v'*t^n*roots.2.2.2.1

private theorem basis (x y : ℤ) (K u w : ℝ)
    (h0 : K*x=u+w) (h1 : K*y=u*s+w*t) (n : ℕ) :
    K*(v x y n:ℝ) = u*s^n+w*t^n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [v,pair] using h0
  | one => simpa [v,pair] using h1
  | more n h j =>
    rw [v_step, geom_rec]
    push_cast
    linear_combination -4*j-h

private lemma b_eq (m : ℕ) : (1-s)*(t*s^m-t^m)=6*(b m:ℝ) := by
  have hr := roots.1
  have he := roots.2.1
  have h := basis (-1) 1 6 ((1-s)*t) (-(1-s)) (by push_cast; nlinarith)
    (by push_cast; nlinarith [congrArg (fun q => (1-s)*q) hr]) m
  linarith only [h, show (1-s)*(t*s^m-t^m)=((1-s)*t)*s^m+(-(1-s))*t^m by ring]

private lemma c_eq (m : ℕ) : s^m-t^m = 2*Real.sqrt 3*(c m:ℝ) := by
  have h := basis 0 1 (2*Real.sqrt 3) 1 (-1) (by norm_num) (by simp [s,t];ring) m
  linarith

private lemma even_eq (h : ℕ) : s^h+t^h=2*(evenProfile h:ℝ) := by
  have hx := basis 1 (-2) 2 1 1 (by norm_num) (by push_cast; linarith [roots.2.1]) h
  linarith

private lemma odd_eq (h : ℕ) : t^h+s^(h+1) = (1+s)*(oddProfile h:ℝ) := by
  have hx := basis 1 (-5) (1+s) s 1 (by push_cast;ring)
    (by push_cast; nlinarith [roots.2.1,roots.2.2.1]) h
  rw [pow_succ]
  linarith only [hx, mul_comm s (s^h)]

private lemma cross (m : ℕ) : s^m*t^m=1 := by rw [← mul_pow, roots.1,one_pow]

private lemma inv_base : (1-s)^2 = -6*s := by nlinarith [roots.2.2.1]

private lemma odd_edge_eq (m : ℕ) :
    s*s^m-t^m = -(1-s)*(b (m+1):ℝ) := by
  have h := b_eq (m+1)
  rw [pow_succ,pow_succ] at h
  have hr := roots.1
  have h0 := inv_base
  have h1 : (1-s)^2*t = -6 := by rw [h0]; linear_combination -6*hr
  linear_combination -(1-s)/6*h + (s*s^m-t^m)/6*h1

private def mag (x : ℤ) (n : ℕ) : ℤ := (-1)^(n+1) * v x 1 n

private lemma mag_step (x : ℤ) (n : ℕ) :
    mag x (n+2)=4*mag x (n+1)-mag x n := by
  unfold mag
  rw [v_step]
  simp only [pow_succ]
  ring

private lemma mag_order {x : ℤ} (hx : -1 ≤ x ∧ x ≤ 0) (n : ℕ) :
    0 ≤ mag x n ∧ mag x n ≤ mag x (n+1) ∧ 1 ≤ mag x (n+1) := by
  induction n with
  | zero => norm_num [mag,v,pair]; omega
  | succ n ih => rw [mag_step]; omega

private lemma mag_abs {x : ℤ} (hx : -1 ≤ x ∧ x ≤ 0) (n : ℕ) :
    ((v x 1 n).natAbs:ℤ) = mag x n := by
  rw [Int.natCast_natAbs, ← abs_of_nonneg (mag_order hx n).1, mag, abs_mul, abs_pow]
  simp

private lemma v_ne {x : ℤ} (hx : -1 ≤ x ∧ x ≤ 0) {m : ℕ} (hm : 0 < m) :
    v x 1 m ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hh := (mag_order hx k).2.2
  intro h
  simp [mag,h] at hh

private lemma b_ne {m : ℕ} (hm : 0 < m) : (b m:ℝ) ≠ 0 := by
  exact_mod_cast v_ne (x := -1) (by decide) hm

private lemma c_ne {m : ℕ} (hm : 0 < m) : (c m:ℝ) ≠ 0 := by
  exact_mod_cast v_ne (x := 0) (by decide) hm

private lemma mag_jump (x : ℤ) (n : ℕ) : mag x (n+6)=52*mag x (n+3)-mag x n := by
  linear_combination mag_step x (n+4) + 4*mag_step x (n+3) + 15*mag_step x (n+2)
    + 4*mag_step x (n+1) + mag_step x n

/-! Evaluation of both endpoints and all folded interior profiles. -/

private noncomputable def den (n : ℕ) : ℝ := (1-s)*(s^n-s)

private lemma den_even (m : ℕ) : den (2*m) = 6*(b m:ℝ)*(s*s^m) := by
  rw [den, ← b_eq, two_mul,pow_add]
  linear_combination -(1-s)*(s^m)^2*roots.1 + (1-s)*s*cross m

private lemma den_odd (m : ℕ) : den (2*m+1) = (1-s)*(2*Real.sqrt 3)*(c m:ℝ)*(s*s^m) := by
  rw [den,pow_succ,two_mul,pow_add]
  have hc := c_eq m
  linear_combination (1-s)*s*s^m*hc + (1-s)*s*cross m

private lemma num_even (m : ℕ) : s^(2*m)-1 = s^m*(2*Real.sqrt 3*(c m:ℝ)) := by
  rw [two_mul,pow_add, ← c_eq]
  linear_combination cross m

private lemma num_odd (m : ℕ) : s^(2*m+1)-1 = -s^m*(1-s)*(b (m+1):ℝ) := by
  rw [pow_succ,two_mul,pow_add]
  linear_combination s^m*odd_edge_eq m + cross m

private lemma edge_even {m : ℕ} (hm : 0 < m) : edgeParameter (2*m) = c m/(2*(b m:ℝ)) := by
  rw [edgeParameter, mul_assoc 2 (1-s), ← den, den_even,num_even]
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs := roots.2.2.2.2.1
  have hZ := b_ne hm
  rw [show 2+s=Real.sqrt 3 by unfold s; ring]
  field_simp
  ring_nf
  rw [hsq]
  ring

private lemma edge_odd {m : ℕ} (hm : 0 < m) : edgeParameter (2*m+1) = -b (m+1)/(4*(c m:ℝ)) := by
  rw [edgeParameter, mul_assoc 2 (1-s), ← den, den_odd,num_odd]
  have hs := roots.2.2.2.2.1
  have hz := roots.2.2.2.2.2
  have hc := c_ne hm
  have hr : Real.sqrt 3 ≠ 0 := by positivity
  rw [show 2+s=Real.sqrt 3 by unfold s; ring]
  field_simp
  ring

private lemma fold_left {k m : ℕ} (hk : k ≤ m) (a : ℕ) :
    s^k+s^(2*m+a-k) = s^m*(t^(m-k)+s^(m-k+a)) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k+h-k=h by omega,show 2*(k+h)+a-k=k+h+(h+a) by omega, pow_add s (k+h),
    mul_add, pow_add s k]
  linear_combination -s^k * cross h

private lemma fold {k n m a : ℕ} (hn : n=2*m+a) (ha : a ≤ 1) (hk : k ≤ n) :
    ∃ h : ℕ, s^k+s^(n-k)=s^m*(t^h+s^(h+a)) := by
  subst n
  by_cases h : k ≤ m
  · exact ⟨m-k,fold_left h a⟩
  · have ht : 2*m+a-k ≤ m := by omega
    have h := fold_left ht a
    rw [show 2*m+a-(2*m+a-k)=k by omega] at h
    exact ⟨_,(add_comm ..).trans h⟩

private noncomputable def interior (n k : ℕ) : ℝ :=
  (3/2)*s*(s^k+s^(n-k))/den n

private lemma source_interior {n k : ℕ} (hk : k ≤ n) : interiorParameter n k/4 = interior n k := by
  rw [interiorParameter, zpow_sub₀ roots.2.2.2.2.1, zpow_one, zpow_natCast]
  have h : (s/s^k)*(s^(2*k)+s^n) = s*(s^k+s^(n-k)) := by
    rw [two_mul,pow_add,show s^n=s^k*s^(n-k) by rw [←pow_add];congr 1;omega]
    field_simp [roots.2.2.2.2.1]
  unfold interior den
  linear_combination (3/2)/((1-s)*(s^n-s))*h

private lemma interior_even {m k h : ℕ} (hm : 0 < m)
    (he : s^k+s^(2*m-k)=s^m*(t^h+s^(h+0))) :
    interior (2*m) k = evenProfile h/(2*(b m:ℝ)) := by
  rw [interior,he,Nat.add_zero,add_comm (t^h), even_eq, den_even]
  have hs := roots.2.2.2.2.1
  have hb := b_ne hm
  field_simp
  ring

private lemma interior_odd {m k h : ℕ} (hm : 0 < m)
    (he : s^k+s^(2*m+1-k)=s^m*(t^h+s^(h+1))) :
    interior (2*m+1) k = oddProfile h/(4*(c m:ℝ)) := by
  rw [interior,he,odd_eq,den_odd]
  have hs := roots.2.2.2.2.1
  have hz := roots.2.2.2.2.2
  have hc := c_ne hm
  have hr : Real.sqrt 3 ≠ 0 := by positivity
  have hi : 3*(1+s)=Real.sqrt 3*(1-s) := by unfold s; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  field_simp
  linear_combination 4*(oddProfile h:ℝ)*hi

/-! Reduction of a common denominator to the two outer weights and one central correction. -/

private def integerValue (x : ℝ) : Prop := ∃ z : ℤ, x=z

private lemma iv_int (x : ℤ) : integerValue (x:ℝ) := ⟨x,rfl⟩

private lemma iv_add {x y : ℝ} (hx : integerValue x) (hy : integerValue y) :
    integerValue (x+y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨x+y,by push_cast; rfl⟩

private lemma iv_sub {x y : ℝ} (hx : integerValue x) (hy : integerValue y) :
    integerValue (x-y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨x-y,by push_cast; rfl⟩

private lemma iv_mul (z : ℤ) {x : ℝ} (hx : integerValue x) : integerValue (z*x) := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨z*y,by push_cast; rfl⟩

private lemma iv_frac (d a q : ℤ) (hq : q ≠ 0) :
    integerValue ((d:ℝ)*(a/q)) ↔ q ∣ d*a := by
  have hz : (q:ℝ)≠0 := by exact_mod_cast hq
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    field_simp at h
    exact_mod_cast (by linarith only [h, mul_comm (k:ℝ) (q:ℝ)] : (d:ℝ)*a=q*k)
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    field_simp
    exact_mod_cast h

private lemma test_row {n m : ℕ} (h1 : 2 ≤ m) (h2 : m+2 ≤ n) (z : ℝ)
    (hcenter : interior n m=z) (hp : ∀ k ≤ n, ∃ j : ℤ, interior n k=j*z) (d : ℕ) :
    clears n d ↔ integerValue ((d:ℝ)*(1/4+edgeParameter n/6)) ∧
      integerValue ((d:ℝ)*(15/4)) ∧ integerValue ((d:ℝ)*z) := by
  have hD : integerValue (d:ℝ) := ⟨d,by norm_cast⟩
  have he : weight n 1=2-7*edgeParameter n/6 := by simp [weight,show 1≠n by omega]
  have hc : weight n m=1+z := by
    rw [weight,if_neg (by omega),if_neg (by omega)]
    rw [source_interior (by omega),hcenter]
  constructor
  · intro hh
    have h0 : integerValue ((d:ℝ)*(1/4+edgeParameter n/6)) := by simpa [weight,integerValue] using hh 0 (by omega)
    have he' : integerValue ((d:ℝ)*(2-7*edgeParameter n/6)) := he ▸ hh 1 (by omega)
    have hc' : integerValue ((d:ℝ)*(1+z)) := hc ▸ hh m (by omega)
    refine ⟨h0,?_,?_⟩
    · convert iv_add he' (iv_mul 7 h0) using 1; push_cast; ring
    · convert iv_sub hc' hD using 1; ring
  · rintro ⟨h0,ht,hz⟩ k hk
    change integerValue ((d:ℝ)*weight n k)
    unfold weight
    split
    · exact h0
    split
    · convert iv_sub ht (iv_mul 7 h0) using 1; push_cast; ring
    · obtain ⟨j,hj⟩ := hp k hk
      rw [source_interior hk,hj]
      convert iv_add hD (iv_mul j hz) using 1; ring

private lemma congr_v (x y : ℤ) (n : ℕ) :
    ∃ z : ℤ, v x y n = x+n*(y-x)+6*z := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0,by simp [v,pair]⟩
  | one => exact ⟨0,by simp [v,pair]⟩
  | more n h k =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := k
    refine ⟨-4*j-i-(x+(n+1)*(y-x)),?_⟩
    rw [v_step,hi,hj]
    push_cast
    ring

private def ef (m : ℕ) : ℤ := if m%3=0 then 1 else 3
private def ofac (m : ℕ) : ℤ := if m%3=1 then 2 else 6

private lemma even_equiv {D u w : ℤ} (hu : u≠0) (m : ℕ)
    (odd : u%2=1) (hmod : w%3=m%3) :
    (12*u ∣ D*(3*u+w) ∧ 4 ∣ D*15 ∧ 2*u ∣ D) ↔ 4*u*ef m ∣ D := by
  constructor
  · rintro ⟨⟨j,hj⟩,h4,⟨k,hk⟩⟩
    have hk2 : 2 ∣ k := by
      have h : 4 ∣ D := by omega
      obtain ⟨l,hl⟩ := h
      have h0 : u*k=2*l := by linarith only [hk,hl]
      have he := congrArg (·%2) h0
      rw [Int.mul_emod u k,odd] at he
      omega
    obtain ⟨l,rfl⟩ := hk2
    have hd : D=4*u*l := by rw [hk];ring
    have h3 : l*(3*u+w)=3*j := by
      apply mul_left_cancel₀ (show 4*u≠0 by exact mul_ne_zero (by decide) hu)
      rw [hd] at hj
      linear_combination hj
    have hw : 3 ∣ l*w := ⟨j-l*u,by linear_combination h3⟩
    by_cases hm : m%3=0
    · exact ⟨l,by simp [ef,hm,hd]⟩
    · have hnd : ¬ (3:ℤ)∣w := by omega
      have hl := ((show Prime (3:ℤ) by norm_num).dvd_mul.mp hw).resolve_right hnd
      obtain ⟨z,rfl⟩ := hl
      exact ⟨z,by simp [ef,hm,hd];ring⟩
  · rintro ⟨k,hk⟩
    have hf : (3:ℤ)∣ef m*w := by
      by_cases h : m%3=0
      · simp [ef,h];omega
      · simp [ef,h]
    obtain ⟨j,hj⟩ := hf
    refine ⟨⟨k*(ef m*u+j),?_⟩,⟨u*ef m*k*15,?_⟩,⟨2*ef m*k,?_⟩⟩
    · rw [hk]
      linear_combination 4*u*k*hj
    · rw [hk];ring
    · rw [hk];ring

private lemma odd_equiv {D u w : ℤ} (hu : u≠0) (m : ℕ)
    (odd : w%2=1) (hmod : (3:ℤ)∣w ↔ m%3=1) :
    (24*u ∣ D*(6*u-w) ∧ 4 ∣ D*15 ∧ 4*u ∣ D) ↔ 4*u*ofac m ∣ D := by
  constructor
  · rintro ⟨⟨j,hj⟩,_,⟨k,hk⟩⟩
    have h6 : k*(6*u-w)=6*j := by
      apply mul_left_cancel₀ (show 4*u≠0 by exact mul_ne_zero (by decide) hu)
      rw [hk] at hj
      linear_combination hj
    have hr : k*w=6*(k*u-j) := by linear_combination -h6
    have h2w : (2:ℤ)∣k*w := ⟨3*(k*u-j),by rw [hr];ring⟩
    have h3w : (3:ℤ)∣k*w := ⟨2*(k*u-j),by rw [hr];ring⟩
    have h2 := ((show Prime (2:ℤ) by norm_num).dvd_mul.mp h2w).resolve_right (by omega)
    have hf : ofac m ∣ k := by
      by_cases hm : m%3=1
      · simpa [ofac,hm] using h2
      · have h3 := ((show Prime (3:ℤ) by norm_num).dvd_mul.mp h3w).resolve_right (fun v => hm (hmod.mp v))
        simp only [ofac,hm,↓reduceIte]
        omega
    obtain ⟨l,rfl⟩ := hf
    exact ⟨l,by rw [hk];ring⟩
  · rintro ⟨k,hk⟩
    have hf : (6:ℤ)∣ofac m*w := by
      by_cases hm : m%3=1
      · obtain ⟨j,hj⟩ := hmod.mpr hm
        exact ⟨j,by simp [ofac,hm,hj];ring⟩
      · simp [ofac,hm]
    obtain ⟨j,hj⟩ := hf
    refine ⟨⟨k*(ofac m*u-j),?_⟩,⟨u*ofac m*k*15,?_⟩,⟨ofac m*k,?_⟩⟩
    · rw [hk]
      linear_combination -4*u*k*hj
    · rw [hk];ring
    · rw [hk];ring

/-! Divisibility characterizations, the four-point row, and identification of the least denominator. -/

private lemma zabs_dvd (a : ℤ) (d : ℕ) : a ∣ (d:ℤ) ↔ a.natAbs ∣ d := by
  rw [← Int.natCast_dvd_natCast,Int.natCast_natAbs]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_dvd]

private lemma even_clear {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    clears (2*m) d ↔ (4*b m*ef m).natAbs ∣ d := by
  have he : interior (2*m) m = 1/(2*(b m:ℝ)) := by
    have h := fold_left (k:=m) (m:=m) (le_refl _) 0
    simpa [evenProfile,v,pair] using interior_even (k:=m) (h:=0) (by omega : 0 < m) (by simpa using h)
  have all k (hk : k ≤ 2*m) : ∃ j : ℤ, interior (2*m) k = j*(1/(2*(b m:ℝ))) := by
    obtain ⟨l,hl⟩ := fold (m:=m) (a:=0) (by omega : 2*m=2*m+0) (by decide) hk
    exact ⟨_,(interior_even (by omega) hl).trans (by ring)⟩
  rw [test_row hm (by omega) _ he all d, edge_even (by omega)]
  have hb := b_ne (by omega : 0 < m)
  have heq : 1/4 + (c m:ℝ)/(2*(b m:ℝ))/6 =
      ((3*b m+c m:ℤ):ℝ)/((12*b m:ℤ):ℝ) := by push_cast; field_simp; ring
  rw [heq]
  have jint : b m ≠ 0 := by exact_mod_cast hb
  have e0 := iv_frac d (3*b m+c m) (12*b m) (mul_ne_zero (by decide) jint)
  have e1 := iv_frac d 15 4 (by decide)
  have e2 := iv_frac d 1 (2*b m) (mul_ne_zero (by decide) jint)
  push_cast at e0 e1 e2 ⊢
  rw [e0,e1,e2,mul_one,← zabs_dvd]
  obtain ⟨i,hi⟩ := congr_v (-1) 1 m
  obtain ⟨j,hj⟩ := congr_v 0 1 m
  change b m = _ at hi
  change c m = _ at hj
  ring_nf at hi hj
  apply even_equiv jint m <;> omega

private lemma odd_clear {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    clears (2*m+1) d ↔ (4*c m*ofac m).natAbs ∣ d := by
  have he : interior (2*m+1) m = 1/(4*(c m:ℝ)) := by
    have h := fold_left (k:=m) (m:=m) (le_refl _) 1
    simpa [oddProfile,v,pair] using interior_odd (k:=m) (h:=0) (by omega : 0 < m) (by simpa using h)
  have all k (hk : k ≤ 2*m+1) : ∃ j : ℤ, interior (2*m+1) k = j*(1/(4*(c m:ℝ))) := by
    obtain ⟨l,hl⟩ := fold (m:=m) (a:=1) rfl (by decide) hk
    exact ⟨_,(interior_odd (by omega) hl).trans (by ring)⟩
  rw [test_row hm (by omega) _ he all d, edge_odd (by omega)]
  have hc := c_ne (by omega : 0 < m)
  have heq : 1/4 + (-(b (m+1):ℝ))/(4*(c m:ℝ))/6 =
      ((6*c m-b (m+1):ℤ):ℝ)/((24*c m:ℤ):ℝ) := by push_cast; field_simp; ring
  rw [heq]
  have jint : c m ≠ 0 := by exact_mod_cast hc
  have e0 := iv_frac d (6*c m-b (m+1)) (24*c m) (mul_ne_zero (by decide) jint)
  have e1 := iv_frac d 15 4 (by decide)
  have e2 := iv_frac d 1 (4*c m) (mul_ne_zero (by decide) jint)
  push_cast at e0 e1 e2 ⊢
  rw [e0,e1,e2,mul_one,← zabs_dvd]
  obtain ⟨i,hi⟩ := congr_v (-1) 1 (m+1)
  change b (m+1) = _ at hi
  push_cast at hi
  apply odd_equiv jint m <;> omega

private lemma three_clear (d : ℕ) : clears 3 d ↔ 8 ∣ d := by
  have he : edgeParameter 3=3/4 := by
    have h := edge_odd (m:=1) (by decide)
    norm_num [b,c,v,pair] at h ⊢
    exact h
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h 0 (by decide)
    norm_num [weight,he] at hz
    have hh : (d:ℤ)*3=8*z := by exact_mod_cast (show (d:ℝ)*3=8*z by linarith)
    omega
  · rintro ⟨a,rfl⟩ k hk
    interval_cases k
    · exact ⟨3*(a:ℤ),by norm_num [weight,he];ring⟩
    · exact ⟨9*(a:ℤ),by norm_num [weight,he];ring⟩
    · exact ⟨9*(a:ℤ),by norm_num [weight,he];ring⟩
    · exact ⟨3*(a:ℤ),by norm_num [weight,he];ring⟩

private lemma odd_clear_all {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    clears (2*m+1) d ↔ (4*c m*ofac m).natAbs ∣ d := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    simpa [c,v,pair,ofac] using three_clear d
  · exact odd_clear h d

private lemma least_from {n a : ℕ} (hn : 3 ≤ n) (ha : 0 < a)
    (hs : ∀ d, clears n d ↔ a ∣ d) :
    denominator n=a ∧ IsLeast {d : ℕ | 0 < d ∧ clears n d} (denominator n) := by
  have h : IsLeast {d : ℕ | 0 < d ∧ clears n d} a :=
    ⟨⟨ha,(hs a).mpr (dvd_refl _)⟩,fun d hd => Nat.le_of_dvd hd.1 ((hs d).mp hd.2)⟩
  have hn0 : n≠0 := by omega
  have hn1 : n≠1 := by omega
  have hn2 : n≠2 := by omega
  have hd : denominator n=a := by simpa [denominator,hn0,hn1,hn2] using h.csInf_eq
  exact ⟨hd,hd ▸ h⟩

private lemma even_row {m : ℕ} (hm : 2 ≤ m) :
    denominator (2*m)=(4*b m*ef m).natAbs ∧
    IsLeast {d : ℕ | 0 < d ∧ clears (2*m) d} (denominator (2*m)) := by
  apply least_from (by omega) _ (even_clear hm)
  have h := v_ne (x := -1) (by decide) (by omega : 0 < m)
  have he : ef m≠0 := by unfold ef;split <;> decide
  exact Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero (by decide) h) he)

private lemma odd_row {m : ℕ} (hm : 1 ≤ m) :
    denominator (2*m+1)=(4*c m*ofac m).natAbs ∧
    IsLeast {d : ℕ | 0 < d ∧ clears (2*m+1) d} (denominator (2*m+1)) := by
  apply least_from (by omega) _ (odd_clear_all hm)
  have h := v_ne (x := 0) (by decide) (by omega : 0 < m)
  have he : ofac m≠0 := by unfold ofac;split <;> decide
  exact Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero (by decide) h) he)

private def model (n : ℕ) : ℕ :=
  if n=0 then 4 else if n=1 then 2 else if n=2 then 3
  else if n%2=0 then (4*b (n/2)*ef (n/2)).natAbs
  else (4*c (n/2)*ofac (n/2)).natAbs

private lemma den_model (n : ℕ) : denominator n=model n := by
  by_cases hsmall : n < 3
  · interval_cases n <;> rfl
  have hn0 : n≠0 := by omega
  have hn1 : n≠1 := by omega
  have hn2 : n≠2 := by omega
  unfold model
  simp only [hn0,hn1,hn2,↓reduceIte]
  split_ifs with h
  · have he : 2*(n/2)=n := by omega
    have hrow := (even_row (m:=n/2) (by omega)).1
    rwa [he] at hrow
  · have he : 2*(n/2)+1=n := by omega
    have hrow := (odd_row (m:=n/2) (by omega)).1
    rwa [he] at hrow

private lemma all_least (n : ℕ) (hn : 3 ≤ n) :
    IsLeast {d : ℕ | 0 < d ∧ clears n d} (denominator n) := by
  by_cases h : n%2=0
  · have he : n=2*(n/2) := by omega
    exact he ▸ (even_row (m:=n/2) (by omega)).2
  · have he : n=2*(n/2)+1 := by omega
    exact he ▸ (odd_row (m:=n/2) (by omega)).2

/-! Recurrence on residue classes and formal coefficient comparison. -/

private lemma size_cast (x : ℤ) (hx : -1 ≤ x ∧ x ≤ 0) (m : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    ((4*v x 1 m*a).natAbs:ℤ) = 4*mag x m*a := by
  rw [Int.natAbs_mul,Int.natAbs_mul]
  push_cast
  have hh := mag_abs hx m
  rw [Int.natCast_natAbs] at hh
  rw [hh,abs_of_nonneg ha]

private lemma cast_even {m : ℕ} (hm : 2 ≤ m) :
    (denominator (2*m):ℤ) = 4*mag (-1) m*ef m := by
  rw [(even_row hm).1]
  exact size_cast (-1) (by decide) m _ (by unfold ef;split <;> decide)

private lemma cast_odd {m : ℕ} (hm : 1 ≤ m) :
    (denominator (2*m+1):ℤ) = 4*mag 0 m*ofac m := by
  rw [(odd_row hm).1]
  exact size_cast 0 (by decide) m _ (by unfold ofac;split <;> decide)

private lemma advance_six (n : ℕ) (hn : 3 ≤ n) :
    (denominator (n+12):ℤ) = 52*(denominator (n+6):ℤ)-denominator n := by
  by_cases hp : n%2=0
  · obtain ⟨m,rfl⟩ : ∃ m, n=2*m := ⟨n/2,by omega⟩
    rw [show 2*m+12=2*(m+6) by omega,show 2*m+6=2*(m+3) by omega,
      cast_even (by omega),cast_even (by omega),cast_even (by omega),mag_jump]
    have h3 : ef (m+3)=ef m := by simp [ef]
    have h6 : ef (m+6)=ef m := by simp [ef,Nat.add_mod]
    rw [h6,h3];ring
  · obtain ⟨m,rfl⟩ : ∃ m, n=2*m+1 := ⟨n/2,by omega⟩
    rw [show 2*m+1+12=2*(m+6)+1 by omega,show 2*m+1+6=2*(m+3)+1 by omega,
      cast_odd (by omega),cast_odd (by omega),cast_odd (by omega),mag_jump]
    have h3 : ofac (m+3)=ofac m := by simp [ofac]
    have h6 : ofac (m+6)=ofac m := by simp [ofac,Nat.add_mod]
    rw [h6,h3];ring

private lemma recurrence (n : ℕ) (hn : 15 ≤ n) :
    (denominator n:ℤ) = 52*(denominator (n-6):ℤ)-denominator (n-12) := by
  have h := advance_six (n-12) (by omega)
  rwa [show n-12+12=n by omega,show n-12+6=n-6 by omega] at h

private def numList : List ℤ := [4,2,3,8,36,96,-164,256,336,32,-36,24,0,2,-9]

open PowerSeries

private lemma num_coeff (n : ℕ) : numerator.coeff n=numList[n]?.getD 0 := by
  change coeff n (C 4 + C 2*X + C 3*X^2 + C 8*X^3 + C 36*X^4 + C 96*X^5 -
    C 164*X^6 + C 256*X^7 + C 336*X^8 + C 32*X^9 - C 36*X^10 + C 24*X^11 +
    C 2*X^13 - C 9*X^14 : PowerSeries ℤ) = _
  simp only [map_sub,map_add,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow]
  by_cases h : n < 15
  · interval_cases n <;> decide
  · have hz : numList[n]? = none := List.getElem?_eq_none (by simpa [numList] using h)
    rw [hz]
    simp only [Option.getD_none]
    have no (i : ℕ) (hi : i < 15) : n ≠ i := by omega
    simp [no 0 (by decide), no 1 (by decide), no 2 (by decide), no 3 (by decide), no 4 (by decide), no 5 (by decide), no 6 (by decide), no 7 (by decide), no 8 (by decide), no 9 (by decide), no 10 (by decide), no 11 (by decide), no 13 (by decide), no 14 (by decide)]

private lemma series_identity : series*(1-52*X^6+X^12) = numerator := by
  ext n
  rw [show series*(1-52*X^6+X^12) = series-C 52*(series*X^6)+series*X^12 by
    change series*(1-C 52*X^6+X^12) = _;ring]
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',series,coeff_mk,num_coeff]
  by_cases hn : n < 15
  · simp only [den_model]
    interval_cases n <;> decide
  · have hz : numList[n]? = none := List.getElem?_eq_none (by simpa [numList] using hn)
    rw [hz,if_pos (by omega),if_pos (by omega)]
    have h := recurrence n (by omega)
    simpa only [Option.getD_none] using (by linarith : (denominator n:ℤ) -
      52*(denominator (n-6):ℤ)+denominator (n-12)=0)

end OMA.S_oeis_a321122

open OMA.S_oeis_a321122 in
theorem OMA.solution : type_of% @OMA.S_oeis_a321122.main :=
  ⟨all_least, recurrence, series_identity⟩
