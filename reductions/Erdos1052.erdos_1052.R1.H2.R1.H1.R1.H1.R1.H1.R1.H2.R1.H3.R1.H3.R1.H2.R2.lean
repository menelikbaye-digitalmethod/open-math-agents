import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

/-!
# A ternary budget for the stripped Fermat balance

Every factor r of an odd multiplier u with r not congruent to one modulo
three adds at least one terminal three to the successor expansion of
x^u+1, provided x is even and is two modulo three. Multiplicities count.
The prime Fermat case applies this bound to every factorization of 2^t-1.
The two remaining level bounds are stated without the unknown support Q.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2

/-- Expand an ordinary prime p into the factors of p+1 with multiplicity,
stopping at 2 and 3. An extra charge g p records each visit to p. -/
private theorem weight_exists : ∃ weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ, ∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
    w 2 = a ∧ w 3 = b ∧
    (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) ∧
    (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1) + g p) := by
  suffices all : ∀ (a b : ℕ) (g : ℕ → ℕ), ∃ w : ℕ → ℕ,
      w 2 = a ∧ w 3 = b ∧
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) ∧
      (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1) + g p) by
    exact ⟨fun a b g => (all a b g).choose,fun a b g => (all a b g).choose_spec⟩
  intro a b g
  let expand (p : ℕ) (smaller : ∀ j, j < p → ℕ) : ℕ :=
    if h : 3 < p then
      a + (((p+1)/2).primeFactorsList.attach.map (fun r => smaller r.val (by
        have := Nat.le_of_mem_primeFactorsList r.property
        omega))).sum + g p
    else if p = 2 then a else if p = 3 then b else 0
  let count (p : ℕ) : ℕ := Nat.strongRecOn p expand
  have rule (p : ℕ) : count p = expand p (fun j _ => count j) := Nat.strongRecOn_eq expand p
  let w (x : ℕ) := (x.primeFactorsList.map count).sum
  have pr {p : ℕ} (h : p.Prime) : w p = count p := by
    simp [w,Nat.primeFactorsList_prime h]
  have two : w 2 = a := by rw [pr Nat.prime_two,rule]; rfl
  have three : w 3 = b := by rw [pr Nat.prime_three,rule]; rfl
  have add (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : w (x*y) = w x + w y := by
    simpa [w] using ((Nat.perm_primeFactorsList_mul hx hy).map count).sum_eq
  refine ⟨w,two,three,add,fun p hp h => ?_⟩
  have := hp.eq_two_or_odd
  have he : p+1 = 2*((p+1)/2) := by omega
  conv_rhs => rw [he,add _ _ (by decide) (by omega),two]
  rw [pr hp,rule]
  simp [expand,h,w,List.map_subtype]


section
variable (weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ) (rules : ∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
    w 2 = a ∧ w 3 = b ∧
    (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) ∧
    (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1) + g p))

include rules

private theorem monotone_threes {a b : ℕ} (hb : 0 < b) (h : a ∣ b) :
    (weight 0 1 (fun _ => 0)) a ≤ (weight 0 1 (fun _ => 0)) b := by
  obtain ⟨c,rfl⟩ := h
  rw [(rules 0 1 (fun _ => 0)).2.2.1 _ _ (left_ne_zero_of_mul hb.ne') (right_ne_zero_of_mul hb.ne')]
  omega

private theorem charged {x : ℕ} (hx : Odd x) (hm : x%3 ≠ 1) : 1 ≤ (weight 0 1 (fun _ => 0)) x := by
  obtain ⟨_,three,_,step⟩ := rules 0 1 (fun _ => 0)
  change (weight 0 1 (fun _ => 0)) 3 = 1 at three
  have xpos : 0 < x := by obtain ⟨k,h⟩ := hx; omega
  by_cases z : x%3=0
  · have := monotone_threes weight rules xpos (Nat.dvd_of_mod_eq_zero z)
    omega
  obtain ⟨p,hp,hdiv,hres⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 x (by omega)
  have p2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr hdiv)
  have big : 3 < p := by have := hp.two_le; omega
  have s := step p hp big
  change (weight 0 1 (fun _ => 0)) p = (weight 0 1 (fun _ => 0)) (p+1)+0 at s
  have h := monotone_threes weight rules (show 0 < p+1 by omega) (show 3 ∣ p+1 by omega)
  have h' := monotone_threes weight rules xpos hdiv
  omega

omit rules in
/-- The quotient (x^(2k+1)+1)/(x+1) is 2k+1 modulo three when x is -1 modulo three. -/
private theorem odd_quotient (x : ℕ) (ge : 1 ≤ x) (res : x%3=2) (k : ℕ) :
    ∃ z : ℕ, x^(2*k+1)+1 = (x+1)*z ∧ z%3=(2*k+1)%3 := by
  induction k with
  | zero => exact ⟨1,by simp,by decide⟩
  | succ k ih =>
    obtain ⟨z,eqn,hz⟩ := ih
    let u := x^(2*k+1)
    have hu : u%3=2 := by
      have hh : x^2 ≡ 1 [MOD 3] := by
        exact (show x ≡ 2 [MOD 3] from res).pow 2
      have hh' : u ≡ 1*2 [MOD 3] := by
        simpa only [u,pow_add,pow_one,pow_mul,one_pow] using (hh.pow k).mul (show x ≡ 2 [MOD 3] from res)
      exact hh'
    refine ⟨z+u*(x-1),?_,?_⟩
    · rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,mul_add,←eqn]
      change u*x^2+1 = u+1+(x+1)*(u*(x-1))
      have hx : x-1+1=x := by omega
      nlinarith only [congrArg (fun v : ℕ => u*(x+1)*v) hx]
    · have hxm : (x-1)%3=1 := by omega
      rw [Nat.add_mod,Nat.mul_mod,hu,hxm,hz]
      omega

private theorem tower_charge (x : ℕ) (xe : Even x) (xr : x%3=2) (u : ℕ) (uo : Odd u) :
    (weight 0 1 (fun _ => 0)) (x+1) + (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ (weight 0 1 (fun _ => 0)) (x^u+1) := by
  induction u using induction_on_primes with
  | zero => simp at uo
  | one => simp
  | prime_mul p a hp ih =>
    obtain ⟨po,ao⟩ := Nat.odd_mul.mp uo
    have ha := ih ao
    have apos : a ≠ 0 := by rintro rfl; simp at ao
    have eqn : ((p*a).primeFactorsList.filter (fun r => r%3 ≠ 1)).length = (if p%3=1 then 0 else 1) + (a.primeFactorsList.filter (fun r => r%3 ≠ 1)).length := by
      have perm := (Nat.perm_primeFactorsList_mul hp.ne_zero apos).filter (fun r => decide (r%3 ≠ 1))
      simp only [perm.length_eq,List.filter_append,List.length_append,Nat.primeFactorsList_prime hp]
      split <;> simp_all
    obtain ⟨j,hj⟩ := ao
    have ar : (x^a)%3=2 := by
      rw [hj,pow_add,pow_one,pow_mul,Nat.mul_mod]
      have hmod : x^2 ≡ 1 [MOD 3] := (show x ≡ 2 [MOD 3] from xr).pow 2
      have hr : (x^(2*j))%3 = 1 := by
        rw [pow_mul]
        exact (show (x^2)^j ≡ 1 [MOD 3] by simpa only [one_pow] using hmod.pow j)
      simpa only [←pow_mul,hr,xr]
    obtain ⟨k,hk⟩ := po
    obtain ⟨z,ez,rz⟩ := odd_quotient (x^a) (Nat.one_le_pow _ _ (by omega)) ar k
    rw [←hk,←pow_mul,mul_comm a p] at ez
    rw [←hk] at rz
    have zpos : z ≠ 0 := by rintro rfl; simp at ez
    have zo : Odd z := by
      apply (Nat.odd_mul.mp (ez ▸ (show Odd (x^(p*a)+1) from
        (xe.pow_of_ne_zero (Nat.mul_ne_zero hp.ne_zero apos)).add_one))).2
    have add := (rules 0 1 (fun _ => 0)).2.2.1 _ _ (Nat.succ_ne_zero (x^a)) zpos
    change (weight 0 1 (fun _ => 0)) ((x^a+1)*z) = (weight 0 1 (fun _ => 0)) (x^a+1) + (weight 0 1 (fun _ => 0)) z at add
    rw [eqn,ez,add]
    split
    next => omega
    next h => have := charged weight rules zo (rz ▸ h); omega

private theorem signature {t : ℕ} {Q : Finset ℕ}
    (ordinary : ∀ p∈Q, p.Prime ∧ p≠2 ∧ p≠3)
    (bal : (2^(2^t)+1)*256*(∏ p∈Q,(p+1))=2^(2^t+1)*243*(∏ p∈Q,p))
    (a b : ℕ) (g : ℕ → ℕ) :
    weight a b g (2^(2^t)+1) + 8*a = (2^t+1)*a + 5*b + ∑ p ∈ Q, g p := by
  let w := weight a b g
  obtain ⟨two,three,add,step⟩ := rules a b g
  change ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y at add
  have one : w 1 = 0 := by have h := add 1 1 (by decide) (by decide); simp [w] at h ⊢; omega
  have power (x : ℕ) (hx : x ≠ 0) (k : ℕ) : w (x^k) = k*w x := by
    induction k with
    | zero => simp [one]
    | succ k ih => rw [pow_succ,add _ _ (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]
  have prod (P : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ P, f p ≠ 0) :
      w (∏ p ∈ P, f p) = ∑ p ∈ P, w (f p) := by
    induction P using Finset.induction_on with
    | empty => simp [one]
    | insert p P h ih =>
      have h' : ∀ q ∈ P, f q ≠ 0 := fun q hq => hf q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert h, Finset.sum_insert h,add _ _ (hf p (Finset.mem_insert_self ..))
        (Finset.prod_ne_zero_iff.mpr h'),ih h']
  have hp : ∀ p ∈ Q, p ≠ 0 := fun p h => (ordinary p h).1.ne_zero
  have hs : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have eqn := congrArg w bal
  change w (_ * _) = w (_ * _) at eqn
  change ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y at add
  rw [add _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr hs),add _ _ (by positivity) (by decide),
    add _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr hp),add _ _ (by positivity) (by decide),
    show (256:ℕ)=2^8 by decide,show (243:ℕ)=3^5 by decide,power 2 (by decide),power 2 (by decide),
    power 3 (by decide),prod Q _ hs,prod Q _ hp] at eqn
  have cancel : (∑ p ∈ Q, w p) = (∑ p ∈ Q, w (p+1)) + ∑ p ∈ Q, g p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p h
    obtain ⟨pr,h2,h3⟩ := ordinary p h
    have := pr.two_le
    exact step _ pr (by omega)
  rw [cancel] at eqn
  change w 2 = a at two
  change w 3 = b at three
  rw [two,three] at eqn
  change w _ + _ = _
  omega

private theorem admissible_of_balance {t : ℕ} {Q : Finset ℕ}
    (ordinary : ∀ p∈Q, p.Prime ∧ p≠2 ∧ p≠3) (h23 : 23∉Q) (h137 : 137∉Q) (h547 : 547∉Q)
    (bal : (2^(2^t)+1)*256*(∏ p∈Q,(p+1))=2^(2^t+1)*243*(∏ p∈Q,p)) : (weight 1 0 (fun _ => 0)) (2^2^t+1) + 7 = 2^t ∧ (weight 0 1 (fun _ => 0)) (2^2^t+1) = 5 ∧
    ∀ r : ℕ, (weight 0 0 (fun p => if r=p then 1 else 0)) (2^2^t+1) ≤ if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1 := by
  have two := signature weight rules ordinary bal 1 0 (fun _ => 0)
  have three := signature weight rules ordinary bal 0 1 (fun _ => 0)
  simp only [Nat.mul_one,Nat.mul_zero,Finset.sum_const_zero,Nat.add_zero,Nat.zero_add] at two three
  refine ⟨?_,three,fun r => ?_⟩
  · change weight 1 0 (fun _ => 0) _ + 7 = _
    omega
  have m := signature weight rules ordinary bal 0 0 (fun p => if r=p then 1 else 0)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at m
  change weight 0 0 _ _ ≤ _
  rw [m,Finset.sum_ite_eq]
  split_ifs <;> simp_all <;> grind

private theorem prime_charge {t : ℕ} (ht : 0 < t) (hf : Nat.Prime (2^2^t+1))
    (h : (weight 1 0 (fun _ => 0)) (2^2^t+1) + 7 = 2^t ∧ (weight 0 1 (fun _ => 0)) (2^2^t+1) = 5 ∧
    ∀ r : ℕ, (weight 0 0 (fun p => if r=p then 1 else 0)) (2^2^t+1) ≤ if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1) :
    ∀ d u : ℕ, 2^t-1=d*u → (weight 0 1 (fun _ => 0)) (2^d+1) + (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5 := by
  have pos : 1 < 2^t := Nat.one_lt_pow ht.ne' (by decide)
  have big : 3 < 2^2^t+1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2^t by omega)
    omega
  have split : 2^2^t+1+1 = 2*(2^(2^t-1)+1) := by
    calc
      2^2^t+1+1 = 2^((2^t-1)+1)+1+1 := congrArg (fun x : ℕ => 2^x+1+1) (by omega)
      _ = _ := by rw [pow_succ]; ring
  obtain ⟨two,_,add,step⟩ := rules 0 1 (fun _ => 0)
  have eqn := step _ hf big
  rw [split,add _ _ (by decide) (by positivity),two,zero_add,add_zero] at eqn
  change (weight 0 1 (fun _ => 0)) _ = (weight 0 1 (fun _ => 0)) _ at eqn
  have budget := h.2.1
  intro d u e
  have ed := dvd_pow_self 2 ht.ne'
  have odd : Odd (d*u) := Nat.odd_iff.mpr (by omega)
  obtain ⟨od,ou⟩ := Nat.odd_mul.mp odd
  have dn : d ≠ 0 := by rintro rfl; simp at od
  have res : (2^d)%3=2 := by
    obtain ⟨k,rfl⟩ := od
    have hh : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    change (2:ℕ)^(2*k+1) ≡ 2 [MOD 3]
    simpa only [pow_add,pow_one,pow_mul,one_pow,one_mul] using (hh.pow k).mul_right 2
  have ch := tower_charge weight rules (2^d) ((by decide : Even (2:ℕ)).pow_of_ne_zero dn) res u ou
  rw [←pow_mul,←e,←eqn,budget] at ch
  exact ch

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem finite_obstructions :
    ∀ k ∈ ([5,6,7,8,11,46,51,52,57,68,82,87,94,116,117,129,146,148,151,158] : List ℕ),
      ∃ d : ℕ, 1 ≡ 2^k [MOD d] ∧ 5 < (weight 0 1 (fun _ => 0)) (2^d+1) := by
  let w := (weight 0 1 (fun _ => 0))
  obtain ⟨two,three,add,step⟩ := rules 0 1 (fun _ => 0)
  change w 2 = 0 at two
  change w 3 = 1 at three
  change ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y at add
  change ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)+0 at step
  have join {a b i j : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
      (hi : i ≤ w a) (hj : j ≤ w b) : i+j ≤ w (a*b) := by
    rw [add _ _ ha hb]
    exact Nat.add_le_add hi hj
  have lift {p a i : ℕ} (pr : p.Prime) (h : 3 < p) (div : a ∣ p+1)
      (hi : i ≤ w a) : i ≤ w p := by
    rw [step p pr h,add_zero]
    exact hi.trans (monotone_threes weight rules (show 0 < p+1 by omega) div)
  have row {k d a : ℕ} (hk : 1 ≡ 2^k [MOD d]) (hd : a ∣ 2^d+1)
      (hi : 6 ≤ w a) : ∃ e : ℕ, 1 ≡ 2^k [MOD e] ∧ 5 < w (2^e+1) :=
    ⟨d,hk,hi.trans (monotone_threes weight rules (by positivity) hd)⟩
  have c3 : 1 ≤ w 3 := three.ge
  have c5_1 : 1 ≤ w 5 :=
    charged weight rules (by decide : Odd 5) (by decide)
  have c59_2 : 2 ≤ w 59 :=
    lift (a:=15) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c3 c5_1)
  have c23_1 : 1 ≤ w 23 :=
    charged weight rules (by decide : Odd 23) (by decide)
  have c43331_2 : 2 ≤ w 43331 :=
    lift (a:=69) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c3 c23_1)
  have c3033169_3 : 3 ≤ w 3033169 :=
    lift (a:=216655) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c5_1 c43331_2)
  have c715827883_5 : 5 ≤ w 715827883 :=
    lift (a:=178956971) OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.prime_715827883 (by decide) (by decide) (join (by decide) (by decide) c59_2 c3033169_3)
  have c11_1 : 1 ≤ w 11 :=
    charged weight rules (by decide : Odd 11) (by decide)
  have c43_1 : 1 ≤ w 43 :=
    lift (a:=11) (by norm_num) (by decide) (by decide) c11_1
  have c17_2 : 2 ≤ w 17 :=
    lift (a:=9) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c3 c3)
  have c271_2 : 2 ≤ w 271 :=
    lift (a:=17) (by norm_num) (by decide) (by decide) c17_2
  have c5419_3 : 3 ≤ w 5419 :=
    lift (a:=1355) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c5_1 c271_2)
  have c251_2 : 2 ≤ w 251 :=
    lift (a:=9) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c3 c3)
  have c1013_1 : 1 ≤ w 1013 :=
    charged weight rules (by decide : Odd 1013) (by decide)
  have c4051_1 : 1 ≤ w 4051 :=
    lift (a:=1013) (by norm_num) (by decide) (by decide) c1013_1
  have c229668251_1 : 1 ≤ w 229668251 :=
    charged weight rules (by decide : Odd 229668251) (by decide)
  have c56713727820156410577229101238628035243_5 : 5 ≤ w 56713727820156410577229101238628035243 :=
    lift (a:=2568795980135561) OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.prime_56713727820156410577229101238628035243 (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c11_1 c251_2) c4051_1) c229668251_1)
  have c307_1 : 1 ≤ w 307 :=
    lift (a:=11) (by norm_num) (by decide) (by decide) c11_1
  have c1429_2 : 2 ≤ w 1429 :=
    lift (a:=55) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c5_1 c11_1)
  have c2857_2 : 2 ≤ w 2857 :=
    lift (a:=1429) (by norm_num) (by decide) (by decide) c1429_2
  have c6529_1 : 1 ≤ w 6529 :=
    lift (a:=5) (by norm_num) (by decide) (by decide) c5_1
  have c2796203_5 : 5 ≤ w 2796203 :=
    lift (a:=699051) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c43_1) c5419_3)
  have c449_3 : 3 ≤ w 449 :=
    lift (a:=45) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c5_1)
  have c32327_5 : 5 ≤ w 32327 :=
    lift (a:=4041) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c449_3)
  have c1681003_5 : 5 ≤ w 1681003 :=
    lift (a:=32327) (by norm_num) (by decide) (by decide) c32327_5
  have c29_1 : 1 ≤ w 29 :=
    charged weight rules (by decide : Odd 29) (by decide)
  have c463_1 : 1 ≤ w 463 :=
    lift (a:=29) (by norm_num) (by decide) (by decide) c29_1
  have c150011_5 : 5 ≤ w 150011 :=
    lift (a:=37503) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c3) c3) c463_1)
  have c53_3 : 3 ≤ w 53 :=
    lift (a:=27) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c3)
  have c79_1 : 1 ≤ w 79 :=
    lift (a:=5) (by norm_num) (by decide) (by decide) c5_1
  have c25121_5 : 5 ≤ w 25121 :=
    lift (a:=12561) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c53_3) c79_1)
  have c29_2 : 2 ≤ w 29 :=
    lift (a:=15) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c3 c5_1)
  have c1295081_5 : 5 ≤ w 1295081 :=
    lift (a:=783) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c3) c29_2)
  have c1907_5 : 5 ≤ w 1907 :=
    lift (a:=477) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c53_3)
  have c229_2 : 2 ≤ w 229 :=
    lift (a:=115) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c5_1 c23_1)
  have c457_2 : 2 ≤ w 457 :=
    lift (a:=229) (by norm_num) (by decide) (by decide) c229_2
  have c77689_5 : 5 ≤ w 77689 :=
    lift (a:=38845) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c5_1 c17_2) c457_2)
  have c155377_5 : 5 ≤ w 155377 :=
    lift (a:=77689) (by norm_num) (by decide) (by decide) c77689_5
  have c41_1 : 1 ≤ w 41 :=
    charged weight rules (by decide : Odd 41) (by decide)
  have c107_3 : 3 ≤ w 107 :=
    lift (a:=27) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c3)
  have c87739_5 : 5 ≤ w 87739 :=
    lift (a:=21935) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c5_1 c41_1) c107_3)
  have c359_3 : 3 ≤ w 359 :=
    lift (a:=45) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c5_1)
  have c47387_5 : 5 ≤ w 47387 :=
    lift (a:=11847) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c11_1) c359_3)
  have c189547_5 : 5 ≤ w 189547 :=
    lift (a:=47387) (by norm_num) (by decide) (by decide) c47387_5
  have c89_3 : 3 ≤ w 89 :=
    lift (a:=45) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c5_1)
  have c14951_4 : 4 ≤ w 14951 :=
    lift (a:=267) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c3 c89_3)
  have c179411_5 : 5 ≤ w 179411 :=
    lift (a:=44853) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c3 c14951_4)
  have c17_1 : 1 ≤ w 17 :=
    charged weight rules (by decide : Odd 17) (by decide)
  have c577_1 : 1 ≤ w 577 :=
    lift (a:=17) (by norm_num) (by decide) (by decide) c17_1
  have c122323_4 : 4 ≤ w 122323 :=
    lift (a:=30581) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c53_3 c577_1)
  have c733937_5 : 5 ≤ w 733937 :=
    lift (a:=366969) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c3 c122323_4)
  have c136067_5 : 5 ≤ w 136067 :=
    lift (a:=34017) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c17_2) c23_1) c29_1)
  have c1069_4 : 4 ≤ w 1069 :=
    lift (a:=535) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c5_1 c107_3)
  have c2137_4 : 4 ≤ w 2137 :=
    lift (a:=1069) (by norm_num) (by decide) (by decide) c1069_4
  have c4273_4 : 4 ≤ w 4273 :=
    lift (a:=2137) (by norm_num) (by decide) (by decide) c2137_4
  have c102551_5 : 5 ≤ w 102551 :=
    lift (a:=12819) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c3 c4273_4)
  have c410203_5 : 5 ≤ w 410203 :=
    lift (a:=102551) (by norm_num) (by decide) (by decide) c102551_5
  have c7937_4 : 4 ≤ w 7937 :=
    lift (a:=81) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c3) c3)
  have c650833_5 : 5 ≤ w 650833 :=
    lift (a:=325417) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c41_1 c7937_4)
  have c47_1 : 1 ≤ w 47 :=
    charged weight rules (by decide : Odd 47) (by decide)
  have c53_1 : 1 ≤ w 53 :=
    charged weight rules (by decide : Odd 53) (by decide)
  have c317_2 : 2 ≤ w 317 :=
    lift (a:=159) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c3 c53_1)
  have c446969_5 : 5 ≤ w 446969 :=
    lift (a:=223485) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c5_1) c47_1) c317_2)
  have c6449_4 : 4 ≤ w 6449 :=
    lift (a:=3225) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c5_1) c5_1) c43_1)
  have c64489_5 : 5 ≤ w 64489 :=
    lift (a:=32245) (by norm_num) (by decide) (by decide) (join (by decide) (by decide) c5_1 c6449_4)
  intro k hk
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row (d:=31) (a:=2147483649) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c715827883_5)
  · exact row (d:=21) (a:=2097153) (by decide) (by decide +kernel) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c43_1) c5419_3)
  · exact row (d:=127) (a:=170141183460469231731687303715884105729) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c56713727820156410577229101238628035243_5)
  · exact row (d:=51) (a:=51539214339) (by decide) (by decide +kernel) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) (join (by decide) (by decide) c3 c3) c307_1) c2857_2) c6529_1)
  · exact row (d:=23) (a:=8388609) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c2796203_5)
  · exact row (d:=141) (a:=5043009) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c1681003_5)
  · exact row (d:=15001) (a:=450033) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c150011_5)
  · exact row (d:=785) (a:=75363) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c25121_5)
  · exact row (d:=32377) (a:=3885243) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c1295081_5)
  · exact row (d:=953) (a:=5721) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c1907_5)
  · exact row (d:=83) (a:=466131) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c155377_5)
  · exact row (d:=14623) (a:=263217) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c87739_5)
  · exact row (d:=13539) (a:=568641) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c189547_5)
  · exact row (d:=1165) (a:=538233) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c179411_5)
  · exact row (d:=45871) (a:=2201811) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c733937_5)
  · exact row (d:=68033) (a:=408201) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c136067_5)
  · exact row (d:=5259) (a:=1230609) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c410203_5)
  · exact row (d:=149) (a:=1952499) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c650833_5)
  · exact row (d:=55871) (a:=1340907) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c446969_5)
  · exact row (d:=8061) (a:=193467) (by decide) (by decide +kernel) (join (by decide) (by decide) c3 c64489_5)

private theorem composite_split {t : ℕ} (ht : 0 < t) (hc : ¬Nat.Prime (2^2^t+1))
    (budget : (weight 0 1 (fun _ => 0)) (2^2^t+1)=5) (distinct : ∀ r : ℕ, (weight 0 0 (fun p => if r=p then 1 else 0)) (2^2^t+1) ≤ 1) :
    ∃ q v : ℕ, 2^2^t+1=q*v ∧ q.Prime ∧ q%3=2 ∧ 1<v ∧ q.Coprime v ∧
      v%3=1 ∧ (weight 0 1 (fun _ => 0)) v≤4 := by
  obtain ⟨k,hk⟩ := dvd_pow_self 2 ht.ne'
  have res : (2^2^t+1)%3 = 2 := by
    have modEq : (2:ℕ)^(2^t) ≡ 1 [MOD 3] := by
      rw [hk,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
    exact modEq.add_right 1
  obtain ⟨q,hq,div,h3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ res
  obtain ⟨v,hv⟩ := div
  have evenF : 2 ∣ 2^(2^t) := dvd_pow_self 2 (by positivity)
  have oddF : Odd (2^2^t+1) := Nat.odd_iff.mpr (by omega)
  have qo := (Nat.odd_mul.mp (hv ▸ oddF)).1
  have q2 : q ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) qo
  have big : 3 < q := by have := hq.two_le; omega
  have vn : v ≠ 0 := by rintro rfl; simp at hv
  have vone : v ≠ 1 := by rintro rfl; rw [mul_one] at hv; exact hc (hv ▸ hq)
  have vc : v%3=1 := by rw [hv,Nat.mul_mod,h3] at res; omega
  have qc := charged weight rules qo (by omega)
  rw [hv,(rules 0 1 (fun _ => 0)).2.2.1 _ _ hq.ne_zero vn] at budget
  refine ⟨q,v,hv,hq,h3,by omega,?_,vc,by omega⟩
  apply hq.coprime_iff_not_dvd.mpr
  rintro ⟨z,hz⟩
  have zn : z ≠ 0 := by rintro rfl; simp [hz] at vn
  let mark := fun p : ℕ => if q=p then 1 else 0
  obtain ⟨_,_,add,step⟩ := rules 0 0 mark
  have visit := step _ hq big
  simp only [mark,if_pos rfl] at visit
  have bound := distinct q
  change weight 0 0 mark _ ≤ 1 at bound
  rw [hv,add _ _ hq.ne_zero vn,hz,add _ _ hq.ne_zero zn] at bound
  change weight 0 0 mark q = weight 0 0 mark (q+1) + 1 at visit
  omega

/-- Each Fermat prime factor with a shifted perfect power spends its own
multiplicity budget, in addition to the contribution of the complementary factor. -/
private theorem factor_charge {t q v x u : ℕ} (budget : (weight 0 1 (fun _ => 0)) (2^2^t+1)=5)
    (split : 2^2^t+1=q*v) (prime : q.Prime) (xe : Even x) (xr : x%3=2)
    (uo : Odd u) (form : q=2*x^u+1) :
    (weight 0 1 (fun _ => 0)) (x+1) + (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length + (weight 0 1 (fun _ => 0)) v ≤ 5 := by
  have un : u ≠ 0 := by rintro rfl; simp at uo
  have ge : 1 < x^u := Nat.one_lt_pow un (by omega)
  have big : 3 < q := by omega
  have vn : v ≠ 0 := by rintro rfl; simp at split
  have e : q+1=2*(x^u+1) := by omega
  obtain ⟨two,_,add,step⟩ := rules 0 1 (fun _ => 0)
  rw [split,add _ _ prime.ne_zero vn,step q prime big,e,add _ _ (by decide) (by positivity),two] at budget
  have h := tower_charge weight rules x xe xr u uo
  omega

end

/-- Bound the prime Fermat levels that survive the divisor and multiplicity tests. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (t : ℕ) (weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ), 33≤t →
    (∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
      w 2=a ∧ w 3=b ∧ (∀ x y : ℕ, x≠0 → y≠0 → w (x*y)=w x+w y) ∧
      (∀ p : ℕ, p.Prime → 3<p → w p=w (p+1)+g p)) →
    let f := 2^2^t+1
    (weight 1 0 (fun _ => 0)) f + 7 = 2^t → (weight 0 1 (fun _ => 0)) f = 5 →
    (∀ r : ℕ, (weight 0 0 (fun p => if r=p then 1 else 0)) f ≤ if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1) →
    f.Prime → (∀ k ∈ ([5,6,7,8,11,46,51,52,57,68,82,87,94,116,117,129,146,148,151,158] : List ℕ), ¬ k ∣ t) →
    (∀ d u : ℕ, 2^t-1=d*u →
      (weight 0 1 (fun _ => 0)) (2^d+1) + (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length ≤ 5) → t ≤ A

/-- Bound the composite levels with disjoint ordinary visits and at most
four terminal factors of three left for the complementary factor. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (t : ℕ) (weight : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ), 33≤t →
    (∀ (a b : ℕ) (g : ℕ → ℕ), let w := weight a b g
      w 2=a ∧ w 3=b ∧ (∀ x y : ℕ, x≠0 → y≠0 → w (x*y)=w x+w y) ∧
      (∀ p : ℕ, p.Prime → 3<p → w p=w (p+1)+g p)) →
    let f := 2^2^t+1
    (weight 1 0 (fun _ => 0)) f + 7 = 2^t → (weight 0 1 (fun _ => 0)) f = 5 →
    (∀ r : ℕ, (weight 0 0 (fun p => if r=p then 1 else 0)) f ≤ if r ∈ ({23,137,547} : Finset ℕ) then 0 else 1) →
    (∃ q v : ℕ, f=q*v ∧ q.Prime ∧ q%3=2 ∧ 1<v ∧ q.Coprime v ∧
      v%3=1 ∧ (weight 0 1 (fun _ => 0)) v≤4) →
    (∀ q v x u : ℕ, f=q*v → q.Prime → Even x → x%3=2 → Odd u → q=2*x^u+1 →
      (weight 0 1 (fun _ => 0)) (x+1) + (u.primeFactorsList.filter (fun r => r%3 ≠ 1)).length + (weight 0 1 (fun _ => 0)) v ≤ 5) → t ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro ⟨A,primeBound⟩ ⟨B,compositeBound⟩
  obtain ⟨weight,rules⟩ := weight_exists
  refine ⟨max A B,fun t Q ht ordinary h23 h137 h547 bal => ?_⟩
  have h := admissible_of_balance weight rules ordinary h23 h137 h547 bal
  by_cases prime : Nat.Prime (2^2^t+1)
  · have charge := prime_charge weight rules (by omega : 0<t) prime h
    apply le_trans _ (le_max_left A B)
    apply primeBound t weight ht rules h.1 h.2.1 h.2.2 prime _ charge
    intro k hk
    obtain ⟨d,hd,expensive⟩ := finite_obstructions weight rules k hk
    rintro ⟨j,rfl⟩
    have eqv : 1 ≡ 2^(k*j) [MOD d] := by
      simpa only [one_pow,←pow_mul] using hd.pow j
    obtain ⟨u,eqn⟩ := eqv.dvd'
    have := charge d u eqn
    omega
  · apply le_trans _ (le_max_right A B)
    apply compositeBound t weight ht rules h.1 h.2.1 h.2.2 _
      (fun _ _ _ _ => factor_charge weight rules h.2.1)
    apply composite_split weight rules (by omega) prime h.2.1
    intro r
    exact (h.2.2 r).trans (by split <;> decide)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R2
