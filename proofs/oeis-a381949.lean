import OMAStatements.S_oeis_a381949

/-!
Credit: @NOELOO6
Marco Ripà formulated the conjecture and the congruence speed formula.
Max Alekseyev computed the first fifty cases and identified the relevant valuation constraints.
The global size comparison and finite square certificate prove the divisibility for every exponent.
-/

namespace TetrationSpeed

def tower (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => m ^ tower m b

def gap (m b : ℕ) := tower m (b+1) - tower m b

theorem tower_growth {m : ℕ} (hm : 1 < m) (b : ℕ) : tower m b < tower m (b+1) := by
  induction b with
  | zero => simpa [tower] using hm
  | succ b ih => exact Nat.pow_lt_pow_right hm ih

theorem gap_pos {m : ℕ} (hm : 1 < m) (b : ℕ) : 0 < gap m b :=
  Nat.sub_pos_of_lt (tower_growth hm b)

theorem gap_next {m : ℕ} (hm : 1 < m) (b : ℕ) :
    gap m (b+1) = m ^ tower m b * (m ^ gap m b - 1) := by
  have ha : tower m b + gap m b = tower m (b+1) := by
    have h := tower_growth hm b
    unfold gap
    omega
  change m ^ tower m (b+1) - m ^ tower m b = _
  rw [← ha, pow_add, Nat.mul_sub_left_distrib, Nat.mul_one]

theorem quartic_mod {k : ℕ} (hk : ¬ 5 ∣ k) : 5 ∣ k ^ 4 - 1 := by
  have hk' : k % 5 ≠ 0 := fun e => hk (Nat.dvd_of_mod_eq_zero e)
  have hmod : k ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    have hlt := Nat.mod_lt k (by decide : 0 < 5)
    generalize hr : k % 5 = r at *
    interval_cases r <;> norm_num at *
  omega

theorem slope_five {m : ℕ} (hm : 1 < m) (h5 : ¬ 5 ∣ m) (b : ℕ) :
    padicValNat 5 (gap m (b+1)) ≤ padicValNat 5 (gap m b) + padicValNat 5 (m^4-1) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hg : 0 < gap m b := gap_pos hm b
  have hp : 1 < m ^ gap m b := Nat.one_lt_pow hg.ne' hm
  have h4 : 1 < m^4 := Nat.one_lt_pow (by decide) hm
  have h4pow : 1 < (m^4) ^ gap m b := Nat.one_lt_pow hg.ne' h4
  have hunit : ¬ 5 ∣ m ^ tower m b := fun h => h5 ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  have hunit4 : ¬ 5 ∣ m ^ 4 := fun h => h5 ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  have hlte := padicValNat.pow_sub_pow (p := 5) (by decide : Odd 5) h4 (quartic_mod h5) hunit4 hg.ne'
  simp only [one_pow] at hlte
  have hdiv : m ^ gap m b - 1 ∣ (m^4) ^ gap m b - 1 := by
    have swap : (m ^ 4) ^ gap m b = (m ^ gap m b) ^ 4 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 4 (gap m b)]
    rw [swap]
    generalize he : m ^ gap m b = x at hp ⊢
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    refine ⟨(a+1)^3+(a+1)^2+(a+1)+1, ?_⟩
    have e : (a+1)^4 = a*((a+1)^3+(a+1)^2+(a+1)+1)+1 := by ring
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, e]
  have hle : padicValNat 5 (m^gap m b - 1) ≤ padicValNat 5 ((m^4)^gap m b - 1) :=
    (padicValNat_dvd_iff_le (by omega)).mp (pow_padicValNat_dvd.trans hdiv)
  rw [gap_next hm b, padicValNat.mul (pow_ne_zero _ (by omega)) (by omega),
    padicValNat.eq_zero_of_not_dvd hunit, zero_add]
  omega

theorem slope_le {f g : ℕ → ℕ} {n C B : ℕ} (hfg : ∀ i, f i ≤ g i)
    (hf : ∀ i ≥ B, f (i+1) = f i+n) (hg : ∀ i, g (i+1) ≤ g i+C) : n ≤ C := by
  have F (t : ℕ) : f (B+t) = f B+t*n := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, hf (B+t) (by omega), ih, Nat.succ_mul]
      omega
  have G (t : ℕ) : g (B+t) ≤ g B+t*C := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, Nat.succ_mul]
      have h := hg (B+t)
      omega
  by_contra! h
  let t := g B+1
  have hgap := Nat.mul_le_mul_left t (show C+1 ≤ n by omega)
  rw [Nat.mul_add, Nat.mul_one] at hgap
  have hval := hfg (B+t)
  rw [F] at hval
  have hub := G t
  dsimp [t] at *
  omega

theorem prime_power_bound {k : ℕ} (hk : 1 < k) :
    5 ^ padicValNat 5 (k^4-1) ≤ k^2+1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hs : 1 < k^2 := Nat.one_lt_pow (by decide) hk
  have hf : k^4-1 = (k^2-1)*(k^2+1) := by
    have : k^2-1+1 = k^2 := by omega
    have e : (k^2-1)*(k^2+1)+1 = (k^2)^2 := by
      nlinarith [congrArg (fun v : ℕ => v * (k^2+1)) this]
    have h4 : k^4 = (k^2)^2 := by ring
    omega
  rw [hf, padicValNat.mul (by omega) (by omega)]
  by_cases h : 5 ∣ k^2-1
  · have h' : ¬ 5 ∣ k^2+1 := by omega
    rw [padicValNat.eq_zero_of_not_dvd h', add_zero]
    have := Nat.le_of_dvd (show 0 < k^2-1 by omega) (pow_padicValNat_dvd (p:=5) (n:=k^2-1))
    omega
  · rw [padicValNat.eq_zero_of_not_dvd h, zero_add]
    exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd

theorem unit_valuation {k n : ℕ} (hk : 1 < k) (hn : 0 < n) (hfive : ¬ 5 ∣ k)
    (hsp : ∃ B, ∀ b ≥ B,
      min (padicValNat 2 (gap (k^n) (b+1))) (padicValNat 5 (gap (k^n) (b+1))) =
      min (padicValNat 2 (gap (k^n) b)) (padicValNat 5 (gap (k^n) b)) + n) :
    n - padicValNat 5 n ≤ padicValNat 5 (k^4-1) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨B,hB⟩ := hsp
  have hkn : 1 < k^n := Nat.one_lt_pow hn.ne' hk
  have hk5 : ¬ 5 ∣ k^n := fun h => hfive ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  have hb := slope_le (B := B) (fun i => min_le_right
    (padicValNat 2 (gap (k^n) i)) (padicValNat 5 (gap (k^n) i))) hB (slope_five hkn hk5)
  have h4 : 1 < k^4 := Nat.one_lt_pow (by decide) hk
  have hunit4 : ¬ 5 ∣ k^4 := fun h => hfive ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  have h := padicValNat.pow_sub_pow (p := 5) (by decide : Odd 5) h4 (quartic_mod hfive) hunit4 hn.ne'
  have comm : (k^n)^4 = (k^4)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n 4]
  simp only [one_pow] at h
  rw [comm, h] at hb
  omega

theorem tower_odd {m : ℕ} (hm : Odd m) (b : ℕ) : Odd (tower m b) := by
  cases b with
  | zero => simp [tower]
  | succ b => exact hm.pow

theorem two_gap_exact {m n : ℕ} (hm : 1 < m) (ho : Odd m)
    (hval : padicValNat 2 (m+1)+padicValNat 2 (m-1)=n+1) (b : ℕ) :
    padicValNat 2 (gap m (b+1)) = padicValNat 2 (gap m b)+n := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hg := gap_pos hm b
  have hodd1 := Nat.odd_iff.mp (tower_odd ho (b+1))
  have hodd0 := Nat.odd_iff.mp (tower_odd ho b)
  have he : Even (gap m b) := by
    rw [Nat.even_iff]; unfold gap; omega
  have hmo := Nat.odd_iff.mp ho
  have hunit : ¬ 2 ∣ m ^ tower m b := fun h =>
    (show ¬ 2 ∣ m by omega) (Nat.prime_two.dvd_of_dvd_pow h)
  have hlte := padicValNat.pow_two_sub_pow (y:=1) hm (by omega) (by omega) hg.ne' he
  simp only [one_pow] at hlte
  have hbig := Nat.one_lt_pow hg.ne' hm
  rw [gap_next hm b, padicValNat.mul (pow_ne_zero _ (by omega)) (by omega),
    padicValNat.eq_zero_of_not_dvd hunit, zero_add]
  omega

theorem tower_linear_lower {m : ℕ} (hm : 1 < m) (b : ℕ) : b*m ≤ tower m b := by
  have grow (x : ℕ) (hx : 2 ≤ x) : x+m ≤ m^x := by
    induction x, hx using Nat.le_induction with
    | base => rw [pow_two]; nlinarith [Nat.sub_add_cancel (show 2 ≤ m by omega)]
    | succ x hx ih =>
      rw [pow_succ]
      have he : 2*(x+m) ≤ m*m^x := Nat.mul_le_mul (by omega) ih
      nlinarith
  induction b with
  | zero => simp [tower]
  | succ b ih =>
    cases b with
    | zero => simp [tower]
    | succ b =>
      have h1 : m ≤ (b+1)*m := by rw [Nat.succ_mul]; omega
      have hg := grow (tower m (b+1)) (by omega)
      change (b+1+1)*m ≤ m ^ tower m (b+1)
      rw [Nat.succ_mul]
      omega

theorem speed_of_odd_multiple {m n : ℕ} (hm : 1 < m) (ho : Odd m) (h5 : 5 ∣ m)
    (hsize : 3*n ≤ m) (hval : padicValNat 2 (m+1)+padicValNat 2 (m-1)=n+1) :
    ∃ B, ∀ b ≥ B,
      min (padicValNat 2 (gap m (b+1))) (padicValNat 5 (gap m (b+1))) =
      min (padicValNat 2 (gap m b)) (padicValNat 5 (gap m b)) + n := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hgrow := two_gap_exact hm ho hval
  have hsum (b : ℕ) : padicValNat 2 (gap m b) = padicValNat 2 (m-1)+b*n := by
    induction b with
    | zero => simp [gap,tower]
    | succ b ih => rw [hgrow, ih, Nat.succ_mul]; omega
  have hbase : padicValNat 2 (m-1) ≤ m := by
    have ht := Nat.lt_two_pow_self (n:=padicValNat 2 (m-1))
    have hd := Nat.le_of_dvd (show 0 < m-1 by omega) (pow_padicValNat_dvd (p:=2) (n:=m-1))
    omega
  have h5bound (b : ℕ) : tower m b ≤ padicValNat 5 (gap m (b+1)) := by
    apply (padicValNat_dvd_iff_le (gap_pos hm (b+1)).ne').mp
    rw [gap_next hm b]
    exact (pow_dvd_pow_of_dvd h5 _).trans (dvd_mul_right _ _)
  have hmin (b : ℕ) (hb : 3 ≤ b) : padicValNat 2 (gap m b) ≤ padicValNat 5 (gap m b) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hb
    have A := h5bound (2+t)
    have L := tower_linear_lower hm (2+t)
    have hnle : n ≤ m := by omega
    have hmul := Nat.mul_le_mul_left t hnle
    have index : 2+t+1=3+t := by omega
    rw [index] at A
    rw [hsum]
    nlinarith
  refine ⟨3, fun b hb => ?_⟩
  rw [min_eq_left (hmin _ (by omega)), min_eq_left (hmin _ hb), hgrow]

def finiteSeed (n : ℕ) : ℕ × ℕ :=
  (#[(0,0), (0,0), (0,0), (55,0), (5,0), (95,1), (95,0), (385,0), (95,0), (1535,0), (1535,1), (6145,0), (9215,0), (57345,0), (57345,0), (98305,1), (4095,0), (393215,0), (393215,0), (1572865,0), (262145,1), (6291455,0), (6291455,0), (58720255,0), (6291455,0), (100663295,2), (100663295,0), (402653185,0), (67108865,0), (1610612735,0), (1610612735,1), (6442450945,0), (402653185,0), (60129542145,0), (60129542145,0), (103079215105,1), (17179869185,0), (412316860415,0), (412316860415,0), (1649267441665,0), (412316860415,1), (6597069766655,0), (6597069766655,0), (61572651155455,0), (4398046511105,0), (105553116266495,1), (105553116266495,0), (422212465065985,0), (17592186044415,0), (1688849860263935,0), (1688849860263935,2), (6755399441055745,0), (10133099161583615,0), (63050394783186945,0), (63050394783186945,0), (108086391056891905,1), (63050394783186945,0), (432345564227567615,0), (432345564227567615,0), (1729382256910270465,0), (288230376151711745,1), (6917529027641081855,0), (6917529027641081855,0), (64563604257983430655,0)] : Array (ℕ × ℕ))[n]?.getD (0,0)

def excludesSquares (K q : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 ((K^2+1)/q),
    (((j*q-1).sqrt)^2 ≠ j*q-1 ∨ K < (j*q-1).sqrt) ∧
    (((j*q+1).sqrt)^2 ≠ j*q+1 ∨ K < (j*q+1).sqrt)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_certificate : ∀ index : Fin 64, 3 ≤ index.val →
    let n := index.val
    let K := (finiteSeed n).1
    let z := (finiteSeed n).2
    3 ≤ K ∧ K % 2 = 1 ∧ K % 5 = 0 ∧ K % 25 ≠ 0 ∧
    5^z ∣ n ∧ ¬ 5^(z+1) ∣ n ∧
    2^(n+1) ∣ (K^n)^2-1 ∧ ¬ 2^(n+2) ∣ (K^n)^2-1 ∧
    excludesSquares K (5^(n-z)) := by
  unfold excludesSquares finiteSeed
  decide +kernel

theorem val_eq_exact {p a z : ℕ} [Fact p.Prime] (ha : a ≠ 0) (lo : p^z ∣ a)
    (hi : ¬ p^(z+1) ∣ a) : padicValNat p a = z := by
  have h1 := (padicValNat_dvd_iff_le ha).mp lo
  have h2 : ¬ z+1 ≤ padicValNat p a := fun h => hi ((padicValNat_dvd_iff_le ha).mpr h)
  omega

theorem val_square_sub {k : ℕ} (hk : 1 < k) :
    padicValNat 2 (k^2-1) = padicValNat 2 (k+1)+padicValNat 2 (k-1) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have e1 : k-1+1 = k := by omega
  have e2 : k^2-1 = (k+1)*(k-1) := by
    have e3 : (k+1)*(k-1)+1=k^2 := by
      nlinarith [congrArg (fun i : ℕ => (k+1)*i) e1]
    omega
  rw [e2, padicValNat.mul (by omega) (by omega)]

theorem divide_square_side {k n : ℕ} (hk : 1 < k)
    (h : n ≤ padicValNat 5 (k^4-1)) : 5^n ∣ k^2-1 ∨ 5^n ∣ k^2+1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hs : 1 < k^2 := Nat.one_lt_pow (by decide) hk
  have e1 : k^2-1+1 = k^2 := by omega
  have e2 : (k^2-1)*(k^2+1)+1 = k^4 := by
    nlinarith [congrArg (fun v : ℕ => v*(k^2+1)) e1]
  have hprod : k^4-1 = (k^2-1)*(k^2+1) := by omega
  rw [hprod, padicValNat.mul (by omega) (by omega)] at h
  by_cases hh : 5 ∣ k^2-1
  · have hn : ¬ 5 ∣ k^2+1 := by omega
    rw [padicValNat.eq_zero_of_not_dvd hn, add_zero] at h
    exact Or.inl ((padicValNat_dvd_iff_le (by omega)).mpr h)
  · rw [padicValNat.eq_zero_of_not_dvd hh, zero_add] at h
    exact Or.inr ((padicValNat_dvd_iff_le (by omega)).mpr h)

theorem no_square_from_cert {k K q : ℕ} (hk : 1 < k) (hK : k ≤ K) (hq : 0 < q)
    (hd : q ∣ k^2-1 ∨ q ∣ k^2+1) (hcert : excludesSquares K q) : False := by
  have hk2 : 1 < k^2 := Nat.one_lt_pow (by decide) hk
  have hmon : k^2 ≤ K^2 := Nat.pow_le_pow_left hK 2
  rcases hd with ⟨j,hj⟩ | ⟨j,hj⟩
  · have hj' : j*q=k^2-1 := by simpa [Nat.mul_comm] using hj.symm
    have hpos : 0 < j := by
      by_contra! hz
      have hj0 : j=0 := by omega
      rw [hj0,zero_mul] at hj'
      omega
    have hbound : j ≤ (K^2+1)/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have htest := (hcert j (Finset.mem_Icc.mpr ⟨hpos,hbound⟩)).2
    have eq : j*q+1=k^2 := by omega
    simp [eq, Nat.sqrt_eq'] at htest
    omega
  · have hj' : j*q=k^2+1 := by simpa [Nat.mul_comm] using hj.symm
    have hpos : 0 < j := by
      by_contra! hz
      have hj0 : j=0 := by omega
      rw [hj0,zero_mul] at hj'
      omega
    have hbound : j ≤ (K^2+1)/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have htest := (hcert j (Finset.mem_Icc.mpr ⟨hpos,hbound⟩)).1
    have eq : j*q-1=k^2 := by omega
    simp [eq, Nat.sqrt_eq'] at htest
    omega

theorem power_weight {K : ℕ} (hK : 3 ≤ K) (n : ℕ) : 3*n ≤ K^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using hK
    | succ n =>
      have hprod := Nat.mul_le_mul ih hK
      rw [pow_succ]
      nlinarith

theorem not_perfect {K : ℕ} (h5 : 5 ∣ K) (h25 : ¬ 25 ∣ K) :
    ¬ ∃ j e : ℕ, 2 ≤ e ∧ j^e=K := by
  rintro ⟨j,e,he,rfl⟩
  have h := (by decide : Nat.Prime 5).dvd_of_dvd_pow h5
  exact h25 ((pow_dvd_pow_of_dvd h 2).trans (pow_dvd_pow j he))

theorem square_lte {K n : ℕ} (hk : 1 < K) (ho : Odd K) (hn : 0 < n) :
    padicValNat 2 ((K^n)^2-1) = padicValNat 2 (K^2-1)+padicValNat 2 n := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hko := Nat.odd_iff.mp ho
  have h := padicValNat.pow_two_sub_pow (y:=1) hk (by omega) (by omega)
    (show 2*n ≠ 0 by omega) (show Even (2*n) from ⟨n, by omega⟩)
  simp only [one_pow, padicValNat.mul (p:=2) (by decide : (2:ℕ) ≠ 0) hn.ne',
    padicValNat_self] at h
  have hs : (K^n)^2 = K^(2*n) := by rw [← pow_mul, Nat.mul_comm n 2]
  rw [hs, val_square_sub hk]
  omega

set_option maxRecDepth 10000 in
theorem small_residues : ∀ r : Fin 25, r.val % 5 ≠ 0 →
    ∃ c : Fin 20, c.val % 2 = 1 ∧ (1+c.val*r.val)%5=0 ∧ (1+c.val*r.val)%25≠0 := by decide

theorem choose_large {s : ℕ} (hs : 2 ≤ s) :
    ∃ K : ℕ, 3 ≤ K ∧ Odd K ∧ 5 ∣ K ∧ ¬ 25 ∣ K ∧ K ≤ 20*2^s ∧
      padicValNat 2 (K^2-1) = s+1 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let d := 2^s
  let r : Fin 25 := ⟨d%25, Nat.mod_lt _ (by decide)⟩
  have hd5 : ¬ 5 ∣ d := fun h => (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  have hr5 : r.val%5 ≠ 0 := by dsimp [r]; omega
  obtain ⟨c,hc,h5,h25⟩ := small_residues r hr5
  let K := 1+c.val*d
  have hmod25 : K%25=(1+c.val*r.val)%25 := by simp [K,r,Nat.add_mod,Nat.mul_mod]
  have hmod5 : K%5=(1+c.val*r.val)%5 := by
    dsimp [r] at hmod25 ⊢
    omega
  have hcd : 1 ≤ c.val := by omega
  have hd4 : 4 ∣ d := pow_dvd_pow 2 hs
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hbig : d ≤ c.val*d := by simpa using Nat.mul_le_mul_right d hcd
  have hmul4 : 4 ∣ c.val*d := dvd_mul_of_dvd_right hd4 _
  have hodd : Odd K := by rw [Nat.odd_iff]; dsimp [K]; omega
  have hK : 3 ≤ K := by dsimp [K]; omega
  have hbound : K ≤ 20*d := by
    have h := Nat.mul_le_mul_right d (show c.val ≤ 19 by omega)
    dsimp [K]; omega
  refine ⟨K,hK,hodd,by omega,by omega,hbound,?_⟩
  have hm : K-1=c.val*d := by dsimp [K]; omega
  have hp : padicValNat 2 (K+1) = 1 := by
    apply val_eq_exact (by omega)
    · dsimp [K]; norm_num; omega
    · dsimp [K]; norm_num; omega
  have hcval : padicValNat 2 c.val = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [val_square_sub (by omega), hp, hm, padicValNat.mul (by omega) hdpos.ne', hcval,
    show padicValNat 2 d=s by exact padicValNat.prime_pow s]
  omega

theorem large_gap {n : ℕ} (hn : 64 ≤ n) : 401*n*4^n < 5^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    have hstep : 4*(n+1) ≤ 5*n := by omega
    have hh := Nat.mul_le_mul_right (401*4^n) hstep
    nlinarith

theorem exponent_room {n : ℕ} (hn : 64 ≤ n) : 2 ≤ n-padicValNat 2 n := by
  let v:=padicValNat 2 n
  have hpow : 2^v ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have aux (j : ℕ) (hj : 2 ≤ j) : j+2 ≤ 2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  change 2 ≤ n-v
  by_cases hv : 2 ≤ v
  · have h := aux v hv; omega
  · omega

def measured (m V : ℕ) : Prop :=
  ¬ 10 ∣ m ∧ ∃ B, ∀ b ≥ B,
    min (padicValNat 2 (gap m (b+1))) (padicValNat 5 (gap m (b+1))) =
    min (padicValNat 2 (gap m b)) (padicValNat 5 (gap m b)) + V

def admissible (n K : ℕ) : Prop :=
  1 < K ∧ (¬ ∃ j e : ℕ, 2 ≤ e ∧ j^e=K) ∧ measured (K^n) n

theorem valid_witness {K n : ℕ} (hK : 3 ≤ K) (ho : Odd K) (h5 : 5 ∣ K)
    (h25 : ¬ 25 ∣ K) (hn : 0 < n) (hv : padicValNat 2 ((K^n)^2-1) = n+1) : admissible n K := by
  have hkn : 1 < K^n := Nat.one_lt_pow hn.ne' (by omega)
  have hodd : Odd (K^n) := ho.pow
  have hunit := Nat.odd_iff.mp hodd
  rw [val_square_sub hkn] at hv
  exact ⟨by omega, not_perfect h5 h25, by omega,
    speed_of_odd_multiple hkn hodd (dvd_pow h5 hn.ne') (power_weight hK n) hv⟩

theorem solve (n k : ℕ) (hn : 2 < n) (hmin : IsLeast {K : ℕ | admissible n K} k) : 5 ∣ k := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  by_contra hk5
  obtain ⟨hk,_,hsp⟩ := hmin.1
  have needed := unit_valuation hk (show 0 < n by omega) hk5 hsp.2
  by_cases hsmall : n < 64
  · let index : Fin 64 := ⟨n,hsmall⟩
    let K := (finiteSeed n).1
    let z := (finiteSeed n).2
    have hc := finite_certificate index (show 3 ≤ n by omega)
    change 3 ≤ K ∧ K%2=1 ∧ K%5=0 ∧ K%25 ≠ 0 ∧ 5^z ∣ n ∧ ¬ 5^(z+1) ∣ n ∧
      2^(n+1) ∣ (K^n)^2-1 ∧ ¬ 2^(n+2) ∣ (K^n)^2-1 ∧ excludesSquares K (5^(n-z)) at hc
    obtain ⟨hK,ho,h5,h25,hz,hz',hv,hv',hsq⟩ := hc
    have hkn : 1 < K^n := Nat.one_lt_pow (by omega) (by omega)
    have hkn2 : 1 < (K^n)^2 := Nat.one_lt_pow (by decide) hkn
    have valK := val_eq_exact (p:=2) (a:=(K^n)^2-1) (z:=n+1) (by omega) hv hv'
    have hlow := hmin.2 (valid_witness hK (Nat.odd_iff.mpr ho) (by omega) (by omega) (by omega) valK)
    have he := val_eq_exact (p:=5) (a:=n) (by omega) hz hz'
    have hd := divide_square_side hk needed
    rw [he] at hd
    exact no_square_from_cert hk hlow (by positivity) hd hsq
  · let s := n-padicValNat 2 n
    have hs := exponent_room (show 64 ≤ n by omega)
    obtain ⟨K,hK,ho,h5,h25,hbound,hsval⟩ := choose_large hs
    have hpow2 : 2^padicValNat 2 n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hroom := Nat.lt_two_pow_self (n:=padicValNat 2 n)
    have hval := square_lte (show 1<K by omega) ho (show 0<n by omega)
    rw [hsval] at hval
    have hallowed := valid_witness hK ho h5 h25 (show 0<n by omega) (by omega)
    have hsmallk := hmin.2 hallowed
    have limit := prime_power_bound hk
    have low := (Nat.pow_le_pow_right (by decide : 0 < 5) needed).trans limit
    have h5pow : 5^padicValNat 5 n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have va5 : padicValNat 5 n ≤ n := by
      have hv := Nat.lt_two_pow_self (n:=padicValNat 5 n)
      have hp := Nat.pow_le_pow_left (by decide : 2 ≤ 5) (padicValNat 5 n)
      omega
    have hpower : 5^(n-padicValNat 5 n)*5^padicValNat 5 n=5^n := by
      rw [←pow_add, Nat.sub_add_cancel va5]
    have up1 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n (padicValNat 2 n))
    have up : k ≤ 20*2^n := by omega
    have upsq := Nat.pow_le_pow_left up 2
    have scale : (2^n)^2=4^n := by rw [←pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num
    have ku : k^2+1 ≤ 401*4^n := by
      rw [mul_pow,scale] at upsq
      have h4 : 0 < (4:ℕ)^n := by positivity
      nlinarith
    have vv := Nat.mul_le_mul (low.trans ku) h5pow
    have g := large_gap (show 64 ≤ n by omega)
    rw [hpower] at vv
    nlinarith

end TetrationSpeed

theorem TetrationSpeed.tower_eq_registered (m b : ℕ) :
    TetrationSpeed.tower m b = OMA.S_oeis_a381949.tet m b := by
  induction b with
  | zero => rfl
  | succ b ih => simpa only [TetrationSpeed.tower, OMA.S_oeis_a381949.tet, ih]

theorem OMA.solution : type_of% @OMA.S_oeis_a381949.main := by
  intro n hn k hk
  apply TetrationSpeed.solve n k hn
  simpa only [TetrationSpeed.admissible, TetrationSpeed.measured, TetrationSpeed.gap,
    TetrationSpeed.tower_eq_registered, OMA.S_oeis_a381949.IsPerfectPower, OMA.S_oeis_a381949.HasSpeed,
    OMA.S_oeis_a381949.nu10] using hk
