import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1

/-! A rational tail bound for the prime support of the truncated unitary balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1

lemma right_depth (S : Finset ℕ) (hS : ∀ r∈S, r.Prime ∧ 3<r) (k b p : ℕ) :
    (2^k*3^b*∏ r∈S,r).factorization p =
      (if p=2 then k else 0)+(if p=3 then b else 0)+(if p∈S then 1 else 0) := by
  classical
  have nz : ∀ r∈S, r≠0 := fun r hr => (hS r hr).1.ne_zero
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr nz),
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply nz,Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three]
  have sum : (∑ r∈S,r.factorization p) = if p∈S then 1 else 0 := by
    calc _ = ∑ r∈S, (if r=p then 1 else 0) := Finset.sum_congr rfl (fun r hr => by
           rw [(hS r hr).1.factorization]; simp [Finsupp.single_apply])
         _ = _ := by simp
  simp [sum,Finsupp.single_apply,eq_comm]

lemma support_from_completion {D k b : ℕ} {S : Finset ℕ}
    (hS : ∀ q∈S, q.Prime ∧ 3<q)
    (hd : D*(∏ q∈S,(q+1)) ∣ 2^k*3^b*∏ q∈S,q) :
    (∀ p∈D.primeFactors, 3<p → p∈S) ∧ (∀ q∈S, ∀ p∈(q+1).primeFactors, 3<p → p∈S) := by
  have forced {p : ℕ} (hp : p.Prime) (p3 : 3<p) (h : p∣D*∏q∈S,(q+1)) : p∈S := by
    have cop := (((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right k).mul_right
      (((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_right b)
    obtain ⟨q,hq,e⟩ := (hp.prime.dvd_finsetProd_iff id).mp (cop.dvd_of_dvd_mul_left (h.trans hd))
    exact ((Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp e) ▸ hq
  exact ⟨fun p hp h => forced (Nat.prime_of_mem_primeFactors hp) h ((Nat.dvd_of_mem_primeFactors hp).mul_right _),
    fun q hq p hp h => forced (Nat.prime_of_mem_primeFactors hp) h
      (((Nat.dvd_of_mem_primeFactors hp).trans (Finset.dvd_prod_of_mem (fun q => q+1) hq)).mul_left _)⟩

lemma seed_above {p z : ℕ} (pp : p.Prime) (odd : Odd p) (zp : z.Prime)
    (z3 : 3<z) (zs : z∣2^p+1) : p<z := by
  let _ : Fact z.Prime := ⟨zp⟩
  have pow : (-(2:ZMod z))^p=1 := by
    have h := (ZMod.natCast_eq_zero_iff _ z).mpr zs
    push_cast at h
    rw [odd.neg_pow]; linear_combination -h
  have ne : -(2:ZMod z) ≠ 1 := by
    intro h
    have h3 : z∣3 := (ZMod.natCast_eq_zero_iff 3 z).mp (by push_cast; linear_combination -h)
    have := Nat.le_of_dvd (by decide : 0<3) h3
    omega
  have ord := ((Nat.dvd_prime pp).mp (orderOf_dvd_of_pow_eq_one pow)).resolve_left
    (fun e => ne (orderOf_eq_one_iff.mp e))
  have nz : -(2:ZMod z)≠0 := by intro h; rw [h,zero_pow pp.ne_zero] at pow; exact zero_ne_one pow
  have lt := Nat.le_of_dvd (Nat.sub_pos_of_lt zp.one_lt) (ord ▸ ZMod.orderOf_dvd_card_sub_one nz)
  omega

/-- An odd prime exponent forces one large binary root to spend a ternary unit. -/
lemma reserve {p : ℕ} {T : Finset ℕ} (pp : p.Prime) (big : 400<p) (pm : p%3=2)
    (pr : ∀ q∈T, q.Prime ∧ 3<q)
    (eq : (2^p+1)*(∏q∈T,(q+1))=2^(p-11)*3^7*(∏q∈T,q)) :
    (∀ q∈T, ∀ r : ℕ, r.Prime → 3<r → r∣q+1 → r∈T) ∧
    (∀ r∈T, ∀ i∈T, ∀ j∈T, r∣i+1 → r∣j+1 → i=j) ∧
    ∃ z∈T, p<z ∧ (∑q∈T.erase z,(q+1).factorization 3) ≤ 5 := by
  classical
  obtain ⟨root,edge⟩ := support_from_completion pr (dvd_of_eq eq)
  have E (t : ℕ) := congrArg (fun k : ℕ => k.factorization t) eq
  have ledger (t : ℕ) : (2^p+1).factorization t + ∑q∈T,(q+1).factorization t =
      (if t=2 then p-11 else 0)+(if t=3 then 7 else 0)+(if t∈T then 1 else 0) := by
    have e := E t
    change ((2^p+1)*(∏ q∈T,(q+1))).factorization t = _ at e
    rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)),
      Finsupp.add_apply,Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q)] at e
    exact e.trans (right_depth T pr _ _ _)
  refine ⟨fun q hq r hr r3 hd => edge q hq _ (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩) r3,?_,?_⟩
  · intro r hr i hi j hj di dj
    by_contra ne
    have l := ledger r
    have r3 := (pr r hr).2
    simp only [show r≠2 by omega,show r≠3 by omega,if_false,hr,if_true] at l
    have vi := (pr r hr).1.factorization_pos_of_dvd (Nat.succ_ne_zero i) di
    have vj := (pr r hr).1.factorization_pos_of_dvd (Nat.succ_ne_zero j) dj
    change 0<(i+1).factorization r at vi
    change 0<(j+1).factorization r at vj
    have hsub : ({i,j}:Finset ℕ)⊆T := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q+1).factorization r) hsub (by simp)
    rw [Finset.sum_pair ne] at h
    omega
  · have odd := pp.odd_of_ne_two (by omega)
    obtain ⟨d,s,dm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=2) odd
    change 1+2^p=3*d at s
    change d%3=p%3 at dm
    obtain ⟨z,zp,zd,zm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 d (dm.trans pm)
    have zs : z∣2^p+1 := zd.trans ⟨3,by omega⟩
    have z2 : z≠2 := by
      rintro rfl
      have even := dvd_pow_self 2 (by omega : p≠0)
      omega
    have zl := zp.two_le
    have z3 : 3<z := by omega
    have zT := root z (Nat.mem_primeFactors.mpr ⟨zp,zs,by positivity⟩) z3
    have lt := seed_above pp odd zp z3 zs
    have l := ledger 3
    have n3 : 3∉T := fun h => (Nat.lt_irrefl 3) (pr 3 h).2
    simp [n3] at l
    have first := Nat.prime_three.factorization_pos_of_dvd (by positivity : 2^p+1≠0)
      (show 3∣2^p+1 from ⟨d,by omega⟩)
    have second := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero z) (show 3∣z+1 by omega)
    change 0<(z+1).factorization 3 at second
    have rem := Finset.sum_erase_add (f:=fun q : ℕ => (q+1).factorization 3) T zT
    exact ⟨z,zT,by omega,by omega⟩

/-- Charge each chosen child's available weight to its unique parent. -/
lemma transport (T E : Finset ℕ) (sub : E⊆T) (cost pot cap : ℕ → ℚ)
    (free : ∀ r∈T, cost r ≤ if r∈E then cap r else pot r)
    (child : ∀ i∈T \ E, ∃ r∈T, r∣i+1)
    (unique : ∀ r∈T, ∀ i∈T, ∀ j∈T, r∣i+1 → r∣j+1 → i=j)
    (step : ∀ r∈T, ∀ i∈T, r∣i+1 → cost r+pot i ≤ if r∈E then cap r else pot r) :
    ∑ r∈T, cost r ≤ ∑ r∈E, cap r := by
  classical
  let I := T \ E
  let w := fun r => if r∈E then cap r else pot r
  choose! f hf using child
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj eq
    exact unique _ (hf i hi).1 _ (Finset.mem_sdiff.mp hi).1 _ (Finset.mem_sdiff.mp hj).1
      (hf i hi).2 (eq ▸ (hf j hj).2)
  have inc : I.image f ⊆ T := fun r hr => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact (hf i hi).1
  have pay : (∑ i∈I,pot i) ≤ ∑ r∈T, (w r - cost r) := calc
    _ ≤ ∑ i∈I,(w (f i)-cost (f i)) := Finset.sum_le_sum (fun i hi =>
      le_sub_iff_add_le'.mpr (step _ (hf i hi).1 _ (Finset.mem_sdiff.mp hi).1 (hf i hi).2))
    _ = ∑ r∈I.image f,(w r-cost r) := (Finset.sum_image (f:=fun r => w r-cost r) inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg inc (fun r hr _ => sub_nonneg.mpr (free r hr))
  have split : ∑ r∈T,w r = (∑ r∈I,pot r)+∑ r∈E,cap r := by
    rw [← Finset.sum_sdiff sub]
    congr 1
    · apply Finset.sum_congr rfl
      intro r hr
      exact if_neg (Finset.mem_sdiff.mp hr).2
    · apply Finset.sum_congr rfl
      intro r hr
      exact if_pos hr
  rw [Finset.sum_sub_distrib,split] at pay
  linarith

/-- The deficit in a finite product of reciprocals is at most the sum of its individual deficits. -/
lemma loss_sum (T : Finset ℕ) :
    1-(∏ r∈T, (r:ℚ)/(r+1)) ≤ ∑ r∈T, 1/((r:ℚ)+1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    let u := ∏ r∈T, (r:ℚ)/(r+1)
    have hu : u≤1 := Finset.prod_le_one (fun _ _ => by positivity)
      (fun r _ => (div_le_one (by positivity)).mpr (by linarith))
    have rel : (a:ℚ)/(a+1) = 1-1/(a+1) := by field_simp; ring
    change 1-(a:ℚ)/(a+1)*u ≤ _
    change 1-u ≤ _ at ih
    rw [rel]
    have pos : 0≤1/((a:ℚ)+1) := by positivity
    nlinarith [mul_nonneg pos (sub_nonneg.mpr hu)]

lemma ratio_profile {p : ℕ} (T : Finset ℕ) (big : 400<p)
    (eq : (2^p+1)*(∏ r∈T,(r+1))=2^(p-11)*2187*(∏r∈T,r)) :
    (63/1000 < ∑ r∈T, 1/((r:ℚ)+1)) ∧ (∀ r∈T, 13<r) := by
  have shift : 2^p=2^(p-11)*2048 := by
    rw [show p=p-11+11 from by omega] at ⊢; rw [pow_add]; simp
  have eq' : ((2:ℚ)^p+1)*(∏r∈T,((r:ℚ)+1))=2^(p-11)*2187*(∏r∈T,(r:ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) eq
    push_cast at h
    exact h
  have shift' : (2:ℚ)^p=2^(p-11)*2048 := by exact_mod_cast shift
  have lo : (2048:ℚ)≤2^p := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 11≤p))
  have pos : 0<(∏r∈T,((r:ℚ)+1)) := Finset.prod_pos (fun _ _ => by positivity)
  have ex : (∏r∈T, (r:ℚ)/(r+1))= (2048*((2:ℚ)^p+1))/(2187*2^p) := by
    rw [Finset.prod_div_distrib,div_eq_div_iff (ne_of_gt pos) (by positivity)]
    calc
      _ = 2048*((2^(p-11)*2187)*(∏r∈T,(r:ℚ))) := by rw [shift']; ring
      _ = _ := by rw [← eq']; ring
  constructor
  · apply lt_of_lt_of_le _ (loss_sum T)
    rw [ex]
    have bound : 2048*((2:ℚ)^p+1)/(2187*2^p)<937/1000 :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · intro r hr
    have rest : (∏q∈T.erase r, (q:ℚ)/(q+1))≤1 :=
      Finset.prod_le_one (fun _ _ => by positivity) (fun q _ => (div_le_one (by positivity)).mpr (by linarith))
    have one := Finset.mul_prod_erase T (fun q : ℕ => (q:ℚ)/(q+1)) hr
    rw [ex] at one
    have low : (2048:ℚ)/2187 < 2048*((2:ℚ)^p+1)/(2187*2^p) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have h := low.trans_le (one ▸ (show (r:ℚ)/(r+1)*(∏q∈T.erase r,(q:ℚ)/(q+1))≤(r:ℚ)/(r+1) from
      mul_le_of_le_one_right (by positivity) rest))
    have v := (lt_div_iff₀ (by positivity : (0:ℚ)<r+1)).mp h
    by_contra! bad
    have rq : (r:ℚ)≤13 := by exact_mod_cast bad
    linarith

/-- An upper bound on the reciprocal contribution of every charge ending at a leaf. -/
lemma leaf_cap (T E : Finset ℕ) (sub : E⊆T) (pr : ∀r∈T, r.Prime ∧ 13<r)
    (child : ∀ i∈T \ E, ∃ r∈T, r∣i+1)
    (unique : ∀ r∈T, ∀ i∈T, ∀ j∈T, r∣i+1 → r∣j+1 → i=j) :
    ∃ w : ℕ→ℚ, (∑ r∈T, 1/((r:ℚ)+1)) ≤ ∑ r∈E,w r ∧
      (∀ r∈E, w r ≤ 2/((r:ℚ)-1)) ∧
      (53∈E → w 53 ≤ 3/100) ∧ (71∈E → w 71 ≤ 21/1000) ∧
      (107∈E → w 107 ≤ 3/100) ∧ (191∈E → w 191 ≤ 1/100) ∧
      (127∈E → w 127 ≤ 21/2000) := by
  classical
  let c := fun r : ℕ => 1/((r:ℚ)+1)
  let v := fun r : ℕ => 2/((r:ℚ)-1)
  let k := fun r : ℕ => if r=127 then 6 else if r∈({53,71,107,191}:Finset ℕ) then 4 else 2
  let w := fun r : ℕ => c r+2/((k r:ℚ)*r-2)
  have kmin (r : ℕ) : 2≤k r := by simp only [k]; split_ifs <;> decide
  have base {r : ℕ} (hr : r∈T) : c r≤w r ∧ w r≤v r := by
    have rr : (13:ℚ)<r := by exact_mod_cast (pr r hr).2
    have kr : (2:ℚ)≤k r := by exact_mod_cast kmin r
    have den : 0<(k r:ℚ)*r-2 := by nlinarith
    have d1 := (div_le_div_iff₀ (by linarith : (0:ℚ)<r+1) (by linarith : (0:ℚ)<r-1)).mpr
      (show (1:ℚ)*(r-1)≤1*(r+1) by linarith)
    have d2 : 2/((k r:ℚ)*r-2) ≤ 1/((r:ℚ)-1) :=
      (div_le_div_iff₀ den (by linarith)).mpr (by nlinarith)
    dsimp [w,c,v]
    exact ⟨le_add_of_nonneg_right (by positivity),(add_le_add d1 d2).trans_eq (by ring)⟩
  have grow {r i : ℕ} (hr : r∈T) (hi : i∈T) (div : r∣i+1) : k r*r ≤ i+1 := by
    have rg := (pr r hr).2
    have ig := (pr i hi).2
    have ip := (pr i hi).1
    have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le (pr r hr).1 (by omega)
      ip (by omega) div
    obtain ⟨h,eq⟩ := div
    by_cases a : r=127
    · subst r
      simp only [k,if_pos rfl]
      by_contra! bad
      have options : h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
      rcases options with rfl|rfl|rfl|rfl <;> have ii : i=_ := Nat.eq_sub_of_add_eq eq <;> subst i <;> norm_num at ip
    by_cases b : r∈({53,71,107,191}:Finset ℕ)
    · simp only [k,if_neg a,if_pos b]
      simp only [Finset.mem_insert,Finset.mem_singleton] at b
      rcases b with rfl|rfl|rfl|rfl <;> by_contra! bad <;>
        have options : h=2 ∨ h=3 := by omega
      all_goals rcases options with rfl|rfl <;> have ii : i=_ := Nat.eq_sub_of_add_eq eq <;> subst i <;> norm_num at ip
    · simpa only [k,if_neg a,if_neg b] using two
  have step {r i : ℕ} (hr : r∈T) (hi : i∈T) (div : r∣i+1) : c r+v i≤w r := by
    have g : (k r:ℚ)*r ≤ i+1 := by exact_mod_cast grow hr hi div
    have rr : (13:ℚ)<r := by exact_mod_cast (pr r hr).2
    have ii : (13:ℚ) < i := by exact_mod_cast (pr i hi).2
    have kr : (2:ℚ)≤k r := by exact_mod_cast kmin r
    dsimp only [w,v]
    apply add_le_add_right
    apply (div_le_div_iff₀ (by linarith) (by nlinarith)).mpr
    linarith
  refine ⟨w,transport T E sub c v w (fun r hr => ?_) child unique (fun r hr i hi d => ?_),
    fun r hr => (base (sub hr)).2,?_,?_,?_,?_,?_⟩
  · split_ifs <;> first | exact (base hr).1 | exact (base hr).1.trans (base hr).2
  · split_ifs <;> first | exact step hr hi d | exact (step hr hi d).trans (base hr).2
  all_goals intro _; norm_num [w,c,k]

set_option maxRecDepth 8000 in
/-- Exact possibilities for a small leaf after removing the three proposed anchors. -/
lemma small_leaf {r : ℕ} (hr : r.Prime) (lo : 13<r) (hi : r<201)
    (ban : r∉({17,23,31,47,67,83}:Finset ℕ))
    (term : ∀ t : ℕ, t.Prime → 3<t → ¬t∣r+1) :
    r∈({53,71,107,127,191}:Finset ℕ) := by
  let witness := fun u : Fin 201 => ([5,5,5,5,5,5,7,5,5,5,11,5,13,7,5,5,17,5,19,5,7,11,23,5,5,13,5,7,29,5,31,5,11,17,5,5,37,19,13,5,41,7,43,11,5,23,47,5,7,5,17,13,53,5,5,7,19,29,59,5,61,31,7,5,5,11,67,17,23,5,71,5,73,37,5,19,7,13,79,5,5,41,83,7,5,43,29,11,89,5,7,23,31,47,5,5,97,7,11,5,101,17,103,13,5,53,107,5,109,5,37,7,113,19,5,29,13,59,7,5,11,61,41,31,5,7,127,5,43,5,131,11,7,67,5,17,137,23,139,5,47,71,11,5,5,73,7,37,149,5,151,19,17,7,5,13,157,79,53,5,7,5,163,41,5,83,167,7,13,5,19,43,173,29,5,11,59,89,179,5,181,7,61,23,5,31,11,47,7,5,191,5,193,97,5,7,197,11,199,5,67] : List ℕ)[u.val]!
  have table : ∀ u : Fin 201, u.val.Prime → 13<u.val →
      u.val∉({17,23,31,47,67,83}:Finset ℕ) →
      u.val∈({53,71,107,127,191}:Finset ℕ) ∨
      ((witness u).Prime ∧ 3<witness u ∧ witness u∣u.val+1) := by decide
  rcases table ⟨r,hi⟩ hr lo ban with ok|⟨pr,large,div⟩
  · exact ok
  · exact (term _ pr large div).elim

/-- Every large prime pure leaf following 127 has exponent at least thirteen. -/
lemma pure_exponent {r : ℕ} (hr : r.Prime) (large : 201≤r) (no3 : ¬3∣r+1)
    (term : ∀ t : ℕ, t.Prime → 3<t → ¬t∣r+1) : ∃ e : ℕ, 13≤e ∧ r+1=2^e := by
  have eq := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero r) (p:=2) (fun {d} pr div => by
    by_contra ne
    have h := pr.two_le
    by_cases h3 : d=3
    · exact no3 (h3 ▸ div)
    exact term _ pr (by omega) div)
  generalize (r+1).primeFactorsList.length=e at eq
  refine ⟨e,?_,eq⟩
  by_contra! sml
  have possibilities : ∀ i : Fin 13, ∀ x : ℕ, 201≤x → x+1=2^i.val → ¬x.Prime := by
    intro i x hx h
    fin_cases i <;> norm_num at h <;> first | omega | (have k := Nat.eq_sub_of_add_eq h; subst x; norm_num)
  exact possibilities ⟨e,sml⟩ r large eq hr

/-- Distinct power-of-two successors have a geometric reciprocal tail. -/
lemma pure_tail (M : Finset ℕ) (powers : ∀r∈M, ∃ e : ℕ, 13≤e ∧ r+1=2^e) :
    (∑r∈M,4/((r:ℚ)+1)) ≤ 1/1024 := by
  classical
  choose! e he using powers
  let j := fun r => e r-13
  let K := M.image j
  have form {r : ℕ} (hr : r∈M) : r+1=8192*2^(j r) := by
    have h := (he r hr).2
    have split : e r=13+j r := by dsimp [j]; have := (he r hr).1; omega
    rwa [split,pow_add] at h
  have inj : Set.InjOn j (M : Set ℕ) := by
    intro a ha b hb same
    have f := form ha
    rw [same,← form hb] at f
    omega
  obtain ⟨N,sub⟩ := K.exists_nat_subset_range
  have geom (n : ℕ) : ∑ x∈Finset.range n, (1/(2:ℚ)^x) = 2-2/2^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; field_simp; ring
  have g : (∑ x∈K, (1/(2:ℚ)^x))≤2 := by
    have u := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => 1/(2:ℚ)^x) sub (fun _ _ _ => by positivity)
    rw [geom] at u
    exact u.trans (sub_le_self _ (by positivity))
  have ident : (∑r∈M,4/((r:ℚ)+1)) = (4/8192)*(∑ x∈K,1/(2:ℚ)^x) := by
    rw [Finset.mul_sum]
    change _ = ∑ x∈M.image j, (4/8192)*(1/(2:ℚ)^x)
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro r hr
    have f : (r:ℚ)+1=8192*2^(j r) := by exact_mod_cast form hr
    rw [f]; ring
  rw [ident]; linarith

/-- Uniform reciprocal budget with the large binary root and the first exceptional
Mersenne leaf charged separately. -/
lemma upper_loss (T E : Finset ℕ) (sub : E⊆T) (z : ℕ) (hz : z∈T) (large : 20000<z)
    (budget : (∑q∈T.erase z,(q+1).factorization 3)≤5)
    (pr : ∀r∈E, r.Prime ∧ 13<r ∧ r∉({17,23,31,47,67,83}:Finset ℕ))
    (term : ∀r∈E, ∀q : ℕ, q.Prime → 3<q → ¬q∣r+1)
    (w : ℕ→ℚ) (pot : ∀r∈E, w r ≤ 2/((r:ℚ)-1))
    (w53 : 53∈E → w 53≤3/100) (w71 : 71∈E → w 71≤21/1000)
    (w107 : 107∈E → w 107≤3/100) (w191 : 191∈E → w 191≤1/100)
    (w127 : 127∈E → w 127≤21/2000) : (∑r∈E,w r)<63/1000 := by
  classical
  let H := E.filter (fun r => 201≤r ∧ ¬3∣r+1)
  let v := fun r : ℕ => if r=z then (0:ℚ) else ((r+1).factorization 3:ℚ)/100
  let d := fun r : ℕ => if r∈H then 4/((r:ℚ)+1) else 0
  have dv {r : ℕ} (h : 3∣r+1) : 1≤(r+1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by omega : r+1≠0) h
  have vb : (∑r∈E,v r)≤5/100 := by
    have st := Finset.sum_le_sum_of_subset_of_nonneg (f:=v) sub (fun r _ _ => by dsimp [v]; split <;> positivity)
    apply st.trans
    rw [← Finset.sum_erase_add (f:=v) T hz]
    have eq : ∑r∈T.erase z,v r = (∑r∈T.erase z, ((r+1).factorization 3:ℚ))/100 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun r hr => if_neg (Finset.ne_of_mem_erase hr))
    have b : (∑r∈T.erase z, ((r+1).factorization 3:ℚ))≤5 := by exact_mod_cast budget
    rw [eq]; simp only [v,if_pos rfl,add_zero]; linarith
  have db : (∑r∈E,d r)≤1/1024 := by
    have eq : E.filter (fun r => r∈H)=H := by
      ext r
      exact ⟨fun hr => (Finset.mem_filter.mp hr).2,fun hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,hr⟩⟩
    simp only [d,← Finset.sum_filter,eq]
    apply pure_tail
    intro r hr
    obtain ⟨mem,big,n3⟩ := Finset.mem_filter.mp hr
    exact pure_exponent (pr r mem).1 big n3 (term r mem)
  have indicator (s : ℕ) (c : ℚ) (hc : 0≤c) : (∑r∈E, if r=s then c else 0)≤c := by
    simp only [Finset.sum_ite_eq']
    split <;> simp_all
  have each : ∀ r∈E, w r ≤ v r+(if r=z then 1/10000 else 0)+
      (if r=71 then 1/1000 else 0)+(if r=127 then 21/2000 else 0)+d r := by
    intro r hr
    have rr := pr r hr
    have rq : (13:ℚ)<r := by exact_mod_cast rr.2.1
    have nn : 0≤d r := by dsimp [d]; split <;> positivity
    have vc : 0≤v r := by dsimp [v]; split <;> positivity
    have x71 : (0:ℚ)≤(if r=71 then 1/1000 else 0) := by split <;> norm_num
    have x127 : (0:ℚ)≤(if r=127 then 21/2000 else 0) := by split <;> norm_num
    by_cases rz : r=z
    · subst r
      have zq : (20000:ℚ)<z := by exact_mod_cast large
      have h : 2/((z:ℚ)-1) ≤ 1/10000 := by
        have zq' : (20001:ℚ)≤z := by exact_mod_cast (show 20001≤z by omega)
        apply (div_le_iff₀ (by linarith)).mpr; linarith
      simp only [ite_true,eq_self]
      linarith [pot z hr]
    simp only [if_neg rz,add_zero]
    by_cases high : 201≤r
    · by_cases paid : 3∣r+1
      · have ve : (1:ℚ)≤(r+1).factorization 3 := by exact_mod_cast dv paid
        have u : 1/100≤v r := by simp only [v,if_neg rz]; linarith
        have rh : (201:ℚ)≤r := by exact_mod_cast high
        have h : 2/((r:ℚ)-1)≤1/100 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        linarith [pot r hr]
      · have mem : r∈H := Finset.mem_filter.mpr ⟨hr,high,paid⟩
        have de : d r=4/((r:ℚ)+1) := if_pos mem
        have h : 2/((r:ℚ)-1)≤4/((r:ℚ)+1) :=
          (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
        linarith [pot r hr]
    have sm := small_leaf rr.1 rr.2.1 (by omega) rr.2.2 (term r hr)
    simp only [Finset.mem_insert,Finset.mem_singleton] at sm
    rcases sm with rfl|rfl|rfl|rfl|rfl
    · have h : 3≤(54:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 54≠0)).mp (by decide)
      have hq : (3:ℚ)≤(54:ℕ).factorization 3 := by exact_mod_cast h
      have v3 : (3:ℚ)/100≤v 53 := by simp only [v,if_neg rz]; change _ ≤ ((54:ℕ).factorization 3:ℚ)/100; linarith
      linarith [w53 hr]
    · have h : 2≤(72:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 72≠0)).mp (by decide)
      have hq : (2:ℚ)≤(72:ℕ).factorization 3 := by exact_mod_cast h
      have v3 : (2:ℚ)/100≤v 71 := by simp only [v,if_neg rz]; change _ ≤ ((72:ℕ).factorization 3:ℚ)/100; linarith
      norm_num; linarith [w71 hr]
    · have h : 3≤(108:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 108≠0)).mp (by decide)
      have hq : (3:ℚ)≤(108:ℕ).factorization 3 := by exact_mod_cast h
      have v3 : (3:ℚ)/100≤v 107 := by simp only [v,if_neg rz]; change _ ≤ ((108:ℕ).factorization 3:ℚ)/100; linarith
      linarith [w107 hr]
    · norm_num; linarith [w127 hr]
    · have h : 1≤(192:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 192≠0)).mp (by decide)
      have hq : (1:ℚ)≤(192:ℕ).factorization 3 := by exact_mod_cast h
      have v3 : (1:ℚ)/100≤v 191 := by simp only [v,if_neg rz]; change _ ≤ ((192:ℕ).factorization 3:ℚ)/100; linarith
      linarith [w191 hr]
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib] at total
  linarith [indicator z (1/10000) (by norm_num),indicator 71 (1/1000) (by norm_num),
    indicator 127 (21/2000) (by norm_num)]

/-- Beyond the cutoff, every completion contains 23, 31 or 47. -/
lemma forced_terminal {p : ℕ} {T : Finset ℕ} (pp : p.Prime) (big : 20000<p) (pm : p%3=2)
    (pr : ∀ r∈T, r.Prime ∧ 3<r ∧ r∉({7,17,67,83,331,661}:Finset ℕ))
    (eq : (2^p+1)*(∏r∈T,(r+1))=2^(p-11)*2187*(∏r∈T,r)) :
    23∈T ∨ 31∈T ∨ 47∈T := by
  classical
  by_contra! no
  have big' : 400<p := by omega
  obtain ⟨low,minr⟩ := ratio_profile T big' eq
  obtain ⟨src,unique,z,hz,zp,budget⟩ := reserve pp big' pm (fun r hr => ⟨(pr r hr).1,(pr r hr).2.1⟩) eq
  let E := T.filter (fun r => ¬∃ q∈T,q∣r+1)
  have sub : E⊆T := Finset.filter_subset _ _
  have child : ∀ i∈T \ E, ∃ r∈T, r∣i+1 := by
    intro i hi
    obtain ⟨mem,non⟩ := Finset.mem_sdiff.mp hi
    by_contra bad
    exact non (Finset.mem_filter.mpr ⟨mem,bad⟩)
  obtain ⟨w,charge,pot,w53,w71,w107,w191,w127⟩ :=
    leaf_cap T E sub (fun r hr => ⟨(pr r hr).1,minr r hr⟩) child unique
  have info : ∀r∈E, r.Prime ∧ 13<r ∧ r∉({17,23,31,47,67,83}:Finset ℕ) := by
    intro r hr
    refine ⟨(pr r (sub hr)).1,minr _ (sub hr),?_⟩
    have ban := (pr r (sub hr)).2.2
    have mem := sub hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at ban ⊢
    rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> tauto
  have terminal : ∀r∈E, ∀q : ℕ, q.Prime → 3<q → ¬q∣r+1 := by
    intro r hr q prime q3 div
    exact (Finset.mem_filter.mp hr).2 ⟨q,src r (sub hr) q prime q3 div,div⟩
  exact (not_lt_of_ge (low.le.trans charge)) (upper_loss T E sub z hz (by omega) budget info terminal w pot w53 w71 w107 w191 w127)

/-- Strip specified terminal vertices from a balance. -/
lemma peel {p : ℕ} {T K : Finset ℕ} (sub : K⊆T) {v c : ℕ} (vb : 11≤v) (vp : v≤p)
    (cert : c*(∏q∈K,(q+1))=2^(v-11)*2187*(∏q∈K,q))
    (eq : (2^p+1)*(∏r∈T,(r+1))=2^(p-11)*2187*(∏r∈T,r)) :
    (2^p+1)*(∏r∈T \ K,(r+1))=2^(p-v)*c*(∏r∈T \ K,r) := by
  classical
  let A := ∏r∈T \ K,(r+1)
  let B := ∏r∈T \ K,r
  let M := ∏q∈K,(q+1)
  let N := ∏q∈K,q
  have split : 2^(p-11)=2^(p-v)*2^(v-11) := by rw [← pow_add]; congr 1; omega
  rw [← Finset.prod_sdiff sub (f:=fun r => r+1),← Finset.prod_sdiff sub (f:=fun r : ℕ => r)] at eq
  change (2^p+1)*(A*M)=2^(p-11)*2187*(B*N) at eq
  change c*M=2^(v-11)*2187*N at cert
  apply Nat.eq_of_mul_eq_mul_right (show 0<M from Finset.prod_pos (fun _ _ => Nat.succ_pos _))
  change (2^p+1)*A*M=2^(p-v)*c*B*M
  calc
    _ = (2^p+1)*(A*M) := by ac_rfl
    _ = 2^(p-11)*2187*(B*N) := eq
    _ = 2^(p-v)*(2^(v-11)*2187*N)*B := by rw [split]; ring
    _ = _ := by rw [←cert]; ring

/-- Every finite subprofile pays strictly less than the limiting abundancy. -/
lemma price {p v c : ℕ} {R K : Finset ℕ} (sub : K⊆R) (vp : v≤p)
    (eq : (2^p+1)*(∏r∈R,(r+1))=2^(p-v)*c*(∏r∈R,r)) :
    2^v*(∏r∈K,(r+1)) < c*(∏r∈K,r) := by
  classical
  have split : 2^p=2^(p-v)*2^v := by rw [←pow_add,Nat.sub_add_cancel vp]
  have pos := Finset.prod_pos (s:=R) (f:=fun r : ℕ => r+1) (fun r _ => Nat.succ_pos r)
  have total : 2^v*(∏r∈R,(r+1)) < c*(∏r∈R,r) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(p-v))
    rw [← Nat.mul_assoc,←split,←Nat.mul_assoc,←eq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos
  rw [← Finset.prod_sdiff sub (f:=fun r => r+1),← Finset.prod_sdiff sub (f:=fun r : ℕ => r)] at total
  have cmp := Finset.prod_le_prod' (s:=R \ K) (f:=id) (g:=fun r : ℕ => r+1) (fun r _ => Nat.le_succ r)
  have lower := Nat.mul_le_mul_left (2^v) (Nat.mul_le_mul_right (∏r∈K,(r+1)) cmp)
  apply Nat.lt_of_mul_lt_mul_left (a:=∏r∈R \ K,r)
  simpa only [id_eq,mul_left_comm,mul_comm,mul_assoc] using lower.trans_lt total

/-- Removing the full small-prime profile gives a normalized balance. A minimum of
the residual set cannot require a still smaller residual divisor as its successor. -/
lemma residual_row {p : ℕ} {T K : Finset ℕ} (pp : p.Prime) (big : 20000<p) (pm : p%3=2)
    (pr : ∀r∈T, r.Prime ∧ 3<r ∧ r∉({7,17,67,83,331,661}:Finset ℕ))
    (eq : (2^p+1)*(∏r∈T,(r+1))=2^(p-11)*2187*(∏r∈T,r))
    (full : ({23,31,47}:Finset ℕ).filter (·∈T)=K)
    {v c lo L : ℕ} (vb : 11≤v) (vp : v≤p)
    (cert : c*(∏q∈K,(q+1))=2^(v-11)*2187*(∏q∈K,q))
    (divs : ∀q∈K, q.Prime ∧ 3<q ∧ q≤47 ∧ q∣c)
    (cut : ∀r : ℕ, 2^v*(r+1)<c*r → lo≤r) (pool : Finset ℕ)
    (tab : ∀u : Fin (L-lo), (lo+u.val).Prime →
      lo+u.val∉({7,17,23,31,47,67,83,331,661}:Finset ℕ) →
      ∃d∈pool, d.Prime ∧ 3<d ∧ d<lo+u.val ∧ d∉K ∧ d∣lo+u.val+1) :
    ∃ R : Finset ℕ, (∀r∈R, r.Prime ∧ L≤r ∧ r∉({7,17,23,31,47,67,83,331,661}:Finset ℕ)) ∧
      (∀q∈K, ∃! t : ℕ, t∈R ∧ q∣t+1) ∧
      (2^p+1)*(∏r∈R,(r+1))=2^(p-v)*c*(∏r∈R,r) := by
  classical
  have sub : K⊆T := by rw [←full]; exact fun _ h => (Finset.mem_filter.mp h).2
  let R := T \ K
  have eqR := peel sub vb vp cert eq
  have clean (r : ℕ) (hr : r∈R) : r∉({7,17,23,31,47,67,83,331,661}:Finset ℕ) := by
    obtain ⟨mem,ex⟩ := Finset.mem_sdiff.mp hr
    have ban := (pr r mem).2.2
    rw [←full] at ex
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at ban ex ⊢
    tauto
  obtain ⟨edge,unique,_⟩ := reserve pp (by omega) pm (fun r hr => ⟨(pr r hr).1,(pr r hr).2.1⟩) eq
  refine ⟨R,?_,?_,eqR⟩
  · intro r hr
    refine ⟨(pr r (Finset.mem_sdiff.mp hr).1).1,?_,clean r hr⟩
    let m := R.min' ⟨r,hr⟩
    have hm : m∈R := R.min'_mem _
    have mr : m≤r := R.min'_le _ hr
    have mT := (Finset.mem_sdiff.mp hm).1
    have lm : lo ≤ m := cut m (by
      simpa using price (Finset.singleton_subset_iff.mpr hm) vp eqR)
    by_contra! bad
    let u : Fin (L-lo) := ⟨m-lo,by omega⟩
    have um : lo+u.val=m := by dsimp [u]; omega
    have X := tab u
    rw [um] at X
    obtain ⟨d,_,dp,d3,dm,dk,dd⟩ := X (pr m mT).1 (clean m hm)
    have hd : d∈R := Finset.mem_sdiff.mpr ⟨edge m mT d dp d3 dd,dk⟩
    exact (not_lt_of_ge (R.min'_le _ hd)) dm
  · intro q hq
    obtain ⟨qp,q3,q47,qc⟩ := divs q hq
    have no : ¬q∣2^p+1 := fun h => by
      have := seed_above pp (pp.odd_of_ne_two (by omega)) qp q3 h
      omega
    have allD : q∣(2^p+1)*(∏r∈R,(r+1)) := by
      rw [eqR]; exact (qc.mul_left _).mul_right _
    obtain ⟨t,ht,dt⟩ := (qp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp
      ((qp.dvd_mul.mp allD).resolve_left no)
    exact ⟨t,⟨ht,dt⟩,fun j hj => unique q (sub hq) j (Finset.mem_sdiff.mp hj.1).1 t
      (Finset.mem_sdiff.mp ht).1 hj.2 dt⟩

/-- Residual balances after removing one forced small prime. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 20000<p → p%3=2 →
    ∀ (K : Finset ℕ) (v c L : ℕ), (K,v,c,L)∈
      ({(({23}:Finset ℕ),14,16767,53), (({31}:Finset ℕ),16,67797,53), (({47}:Finset ℕ),15,34263,53)}:Finset (Finset ℕ × ℕ × ℕ × ℕ)) →
    ∀ R : Finset ℕ, (∀r∈R, r.Prime ∧ L≤r ∧ r∉({7,17,23,31,47,67,83,331,661}:Finset ℕ)) →
      (∀q∈K, ∃! t : ℕ, t∈R ∧ q∣t+1) →
      (2^p+1)*(∏r∈R,(r+1))=2^(p-v)*c*(∏r∈R,r) → p≤B

/-- Residual balances after removing two forced small primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → 20000<p → p%3=2 →
    ∀ (K : Finset ℕ) (v c L : ℕ), (K,v,c,L)∈
      ({(({23,47}:Finset ℕ),18,262683,563), (({31,47}:Finset ℕ),20,1062153,107)}:Finset (Finset ℕ × ℕ × ℕ × ℕ)) →
    ∀ R : Finset ℕ, (∀r∈R, r.Prime ∧ L≤r ∧ r∉({7,17,23,31,47,67,83,331,661}:Finset ℕ)) →
      (∀q∈K, ∃! t : ℕ, t∈R ∧ q∣t+1) →
      (2^p+1)*(∏r∈R,(r+1))=2^(p-v)*c*(∏r∈R,r) → p≤B

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 20000 (max B C),?_⟩
  intro p pp _ pm T pr eq
  by_cases big : 20000<p
  case neg => omega
  have force := forced_terminal pp big pm pr eq
  have forbid (h23 : 23∈T) (h31 : 31∈T) : False := by
    have sub : ({23,31}:Finset ℕ)⊆T := Finset.insert_subset h23 (Finset.singleton_subset_iff.mpr h31)
    have cost := price sub (by omega : 11≤p) eq
    norm_num [Finset.prod_insert] at cost
  let K := ({23,31,47}:Finset ℕ).filter (·∈T)
  have cases : K={23} ∨ K={31} ∨ K={47} ∨ K={23,47} ∨ K={31,47} := by
    by_cases h23 : 23∈T <;> by_cases h31 : 31∈T <;> by_cases h47 : 47∈T
    all_goals first | exact (forbid h23 h31).elim | simp [K,Finset.filter_insert,Finset.filter_singleton,h23,h31,h47]
    tauto
  rcases cases with row|row|row|row|row
  · obtain ⟨R,prime,sup,bal⟩ := residual_row pp big pm pr eq row
      (v:=14) (c:=16767) (lo:=43) (L:=53) (by decide) (by omega) (by decide) (by decide)
      (by intro r hr; norm_num at hr; omega) {11} (by decide)
    have bound := hB p pp big pm {23} 14 16767 53 (by decide) R prime sup bal
    omega
  · obtain ⟨R,prime,sup,bal⟩ := residual_row pp big pm pr eq row
      (v:=16) (c:=67797) (lo:=29) (L:=53) (by decide) (by omega) (by decide) (by decide)
      (by intro r hr; norm_num at hr; omega) {5,19,7,11} (by decide)
    have bound := hB p pp big pm {31} 16 67797 53 (by decide) R prime sup bal
    omega
  · obtain ⟨R,prime,sup,bal⟩ := residual_row pp big pm pr eq row
      (v:=15) (c:=34263) (lo:=22) (L:=53) (by decide) (by omega) (by decide) (by decide)
      (by intro r hr; norm_num at hr; omega) {5,19,7,11} (by decide)
    have bound := hB p pp big pm {47} 15 34263 53 (by decide) R prime sup bal
    omega
  · obtain ⟨R,prime,sup,bal⟩ := residual_row pp big pm pr eq row
      (v:=18) (c:=262683) (lo:=487) (L:=563) (by decide) (by omega) (by decide) (by decide)
      (by intro r hr; norm_num at hr; omega) {61,41,5,7,29,131,271,137,31} (by decide)
    have bound := hC p pp big pm {23,47} 18 262683 563 (by decide) R prime sup bal
    omega
  · obtain ⟨R,prime,sup,bal⟩ := residual_row pp big pm pr eq row
      (v:=20) (c:=1062153) (lo:=78) (L:=107) (by decide) (by omega) (by decide) (by decide)
      (by intro r hr; norm_num at hr; omega) {5,7,17,13} (by decide)
    have bound := hC p pp big pm {31,47} 20 1062153 107 (by decide) R prime sup bal
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1
