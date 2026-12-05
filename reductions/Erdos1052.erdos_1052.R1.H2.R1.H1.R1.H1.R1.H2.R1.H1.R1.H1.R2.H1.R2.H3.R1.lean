import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2

/-! Divisor components of the seven-unit balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1

/-- Strip specified terminal vertices from a balance. -/
lemma peel {p : ℕ} {T K : Finset ℕ} (sub : K⊆T) {s h v c : ℕ} (vb : s≤v) (vp : v≤p)
    (cert : c*(∏q∈K,(q+1))=2^(v-s)*h*(∏q∈K,q))
    (eq : (2^p+1)*(∏r∈T,(r+1))=2^(p-s)*h*(∏r∈T,r)) :
    (2^p+1)*(∏r∈T \ K,(r+1))=2^(p-v)*c*(∏r∈T \ K,r) := by
  classical
  let A := ∏r∈T \ K,(r+1)
  let B := ∏r∈T \ K,r
  let M := ∏q∈K,(q+1)
  let N := ∏q∈K,q
  have split : 2^(p-s)=2^(p-v)*2^(v-s) := by rw [← pow_add]; congr 1; omega
  rw [← Finset.prod_sdiff sub (f:=fun r => r+1),← Finset.prod_sdiff sub (f:=fun r : ℕ => r)] at eq
  change (2^p+1)*(A*M)=2^(p-s)*h*(B*N) at eq
  change c*M=2^(v-s)*h*N at cert
  apply Nat.eq_of_mul_eq_mul_right (show 0<M from Finset.prod_pos (fun _ _ => Nat.succ_pos _))
  change (2^p+1)*A*M=2^(p-v)*c*B*M
  calc
    _ = (2^p+1)*(A*M) := by ac_rfl
    _ = 2^(p-s)*h*(B*N) := eq
    _ = 2^(p-v)*(2^(v-s)*h*N)*B := by rw [split]; ring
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

/-- Exact reciprocal product and its single-factor and additive consequences. -/
lemma ratios {p v c : ℕ} {T : Finset ℕ} (vp : v≤p) (cp : 0<c)
    (eq : (2^p+1)*(∏r∈T,(r+1))=2^(p-v)*c*(∏r∈T,r)) :
    (1-(2:ℚ)^v*((2:ℚ)^p+1)/(c*2^p) ≤ ∑r∈T,1/((r:ℚ)+1)) ∧
    (∀r∈T, 2^v*(r+1)<c*r) := by
  classical
  have shift : (2:ℚ)^p=2^(p-v)*2^v := by rw [←pow_add,Nat.sub_add_cancel vp]
  have eq' := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at eq'
  have pos : 0<(∏r∈T,((r:ℚ)+1)) := Finset.prod_pos (fun _ _ => by positivity)
  have ex : (∏r∈T, (r:ℚ)/(r+1))= (2:ℚ)^v*((2:ℚ)^p+1)/(c*2^p) := by
    rw [Finset.prod_div_distrib,div_eq_div_iff (ne_of_gt pos) (by positivity)]
    calc
      _ = (2:ℚ)^v*((2^(p-v)*c)*(∏r∈T,(r:ℚ))) := by rw [shift]; ring
      _ = _ := by rw [←eq']; ring
  exact ⟨ex ▸ loss_sum T, fun r hr => by simpa using price (Finset.singleton_subset_iff.mpr hr) vp eq⟩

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

/-- Read the closure, uniqueness and ternary budget from one prime ledger. -/
lemma ledger_data {D k b : ℕ} {T : Finset ℕ} (D0 : D≠0)
    (pr : ∀r∈T, r.Prime ∧ 3<r)
    (eq : D*(∏r∈T,(r+1))=2^k*3^b*(∏r∈T,r)) :
    (∀r : ℕ, r.Prime → 3<r → r∣D → r∈T) ∧
    (∀q∈T, ∀r : ℕ, r.Prime → 3<r → r∣q+1 → r∈T) ∧
    (∀r∈T, ∀i∈T, ∀j∈T, r∣i+1 → r∣j+1 → i=j) ∧
    D.factorization 3 + (∑r∈T,(r+1).factorization 3)=b := by
  classical
  obtain ⟨root,edge⟩ := support_from_completion pr (dvd_of_eq eq)
  have E (t : ℕ) := congrArg (fun k : ℕ => k.factorization t) eq
  have ledger (t : ℕ) : D.factorization t + ∑q∈T,(q+1).factorization t =
      (if t=2 then k else 0)+(if t=3 then b else 0)+(if t∈T then 1 else 0) := by
    have e := E t
    change (D*(∏ q∈T,(q+1))).factorization t = _ at e
    rw [Nat.factorization_mul D0 (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)),
      Finsupp.add_apply,Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q)] at e
    exact e.trans (right_depth T pr _ _ _)
  refine ⟨fun r hp large hd => root r (Nat.mem_primeFactors.mpr ⟨hp,hd,D0⟩) large,
    fun q hq r hr r3 hd => edge q hq _ (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩) r3,?_,?_⟩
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
  · have no : 3∉T := fun h => (Nat.lt_irrefl 3) (pr 3 h).2
    simpa [no] using ledger 3


/-- Distinct power-of-two successors have a geometric reciprocal tail. -/
lemma odd_tail (M : Finset ℕ) (k : ℕ) (powers : ∀r∈M, ∃ e : ℕ, r+1=2^(k+2*e)) :
    (∑r∈M,(9/4)/((r:ℚ)+1)) ≤ 3/(2:ℚ)^k := by
  classical
  choose! e he using powers
  let j := e
  let K := M.image j
  have form {r : ℕ} (hr : r∈M) : r+1=2^k*4^(j r) := by
    simpa only [pow_add,pow_mul,show 2^2=4 by decide,j] using he r hr
  have inj : Set.InjOn j (M : Set ℕ) := by
    intro a ha b hb same
    have f := form ha
    rw [same,← form hb] at f
    omega
  obtain ⟨N,sub⟩ := K.exists_nat_subset_range
  have geom (n : ℕ) : ∑ x∈Finset.range n, (1/(4:ℚ)^x) = 4/3-(4/3)/4^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; field_simp; ring
  have g : (∑ x∈K, (1/(4:ℚ)^x))≤4/3 := by
    have u := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => 1/(4:ℚ)^x) sub (fun _ _ _ => by positivity)
    rw [geom] at u
    exact u.trans (sub_le_self _ (by positivity))
  have ident : (∑r∈M,(9/4)/((r:ℚ)+1)) = ((9/4)/(2:ℚ)^k)*(∑ x∈K,1/(4:ℚ)^x) := by
    rw [Finset.mul_sum]
    change _ = ∑ x∈M.image j, ((9/4)/(2:ℚ)^k)*(1/(4:ℚ)^x)
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro r hr
    have f : (r:ℚ)+1=2^k*4^(j r) := by exact_mod_cast form hr
    rw [f]; ring
  rw [ident]; calc
    _ ≤ ((9/4)/(2:ℚ)^k)*(4/3) := mul_le_mul_of_nonneg_left g (by positivity)
    _ = _ := by ring

lemma odd_seed_dvd {d m : ℕ} (o : Odd d) (h : m∣d) : 2^m+1∣2^d+1 := by
  obtain ⟨j,rfl⟩ := h
  have odd := Nat.Odd.of_mul_right o
  have h := odd.nat_add_dvd_pow_add_pow (x:=2^m) (y:=1)
  simpa [pow_mul] using h


/-- A divisor of a seed inherits a whole subproduct, with no increase in either budget. -/
lemma split_seed (T : Finset ℕ) (pr : ∀r∈T,r.Prime ∧ 3 < r) (D K k b : ℕ)
    (eq : D*K*(∏r∈T,(r+1))=2^k*3^b*(∏r∈T,r)) :
    ∃ U⊆T, ∃ a ≤ k, ∃ j ≤ b, D*(∏r∈U,(r+1))=2^a*3^j*(∏r∈U,r) := by
  classical
  induction T using Finset.strongInductionOn generalizing D K with
  | _ T ih =>
    by_cases empty : T=∅
    · subst T
      simp only [Finset.prod_empty,mul_one] at eq
      have dv : D∣2^k*3^b := ⟨K,eq.symm⟩
      obtain ⟨x,y,dx,dy,form⟩ := exists_dvd_and_dvd_of_dvd_mul dv
      obtain ⟨i,ik,hx⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dx
      obtain ⟨j,jb,hy⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dy
      exact ⟨∅,by simp,i,ik,j,jb,by simpa [hx,hy] using form⟩
    have ne := Finset.nonempty_iff_ne_empty.mpr empty
    let p := T.max' ne
    have hp : p∈T := T.max'_mem ne
    have pp := (pr p hp).1
    have large := (pr p hp).2
    have d : p∣D*K*(∏r∈T,(r+1)) := by
      rw [eq]; exact (Finset.dvd_prod_of_mem id hp).mul_left _
    have notSupply : ¬p∣∏r∈T,(r+1) := by
      intro dvd
      obtain ⟨r,hr,dr⟩ := (pp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp dvd
      have mx : r ≤ p := T.le_max' r hr
      have gr := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pp (by omega) (pr r hr).1
        (by have := (pr r hr).2; omega) dr
      omega
    let S := T.erase p
    have smaller : S⊂T := Finset.erase_ssubset hp
    have ps (r : ℕ) (hr : r∈S) := pr r (Finset.mem_erase.mp hr).2
    have succs : (∏r∈T,(r+1))=(p+1)*(∏r∈S,(r+1)) := (Finset.mul_prod_erase _ _ hp).symm
    have vals : (∏r∈T,r)=p*(∏r∈S,r) := (Finset.mul_prod_erase T id hp).symm
    rw [succs,vals] at eq
    rcases pp.dvd_mul.mp ((pp.dvd_mul.mp d).resolve_right notSupply) with dp|kp
    · obtain ⟨z,hz⟩ := dp
      have e : (z*(p+1))*K*(∏r∈S,(r+1))=2^k*3^b*(∏r∈S,r) := by
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        rw [hz] at eq; linear_combination eq
      obtain ⟨U,sub,a,ha,j,hj,bal⟩ := ih S smaller ps _ _ e
      have minus : p∉U := fun h => Finset.notMem_erase _ _ (sub h)
      refine ⟨insert p U,Finset.insert_subset hp (sub.trans (Finset.erase_subset _ _)),a,ha,j,hj,?_⟩
      rw [Finset.prod_insert minus,Finset.prod_insert minus,hz]
      linear_combination p*bal
    · obtain ⟨z,hz⟩ := kp
      have e : D*(z*(p+1))*(∏r∈S,(r+1))=2^k*3^b*(∏r∈S,r) := by
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        rw [hz] at eq; linear_combination eq
      obtain ⟨U,sub,a,ha,j,hj,bal⟩ := ih S smaller ps _ _ e
      exact ⟨U,sub.trans (Finset.erase_subset _ _),a,ha,j,hj,bal⟩

/-- The only power of three (through the seventh) within the available
multiplicative interval above a power of two is 2187/2048. -/
lemma quantize {m a b : ℕ} (lo : 13 ≤ m) (cap : b ≤ 7)
    (lower : 2^m+1 ≤ 2^a*3^b) (upper : 2048*(2^a*3^b) < 2187*(2^m+1)) :
    b=7 ∧ a=m-11 := by
  have scale : 8192 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0<2) lo
  have am : a ≤ m := by
    by_contra! bad
    have shift := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ a by omega)
    rw [pow_succ] at shift
    have big := Nat.le_mul_of_pos_right (2^a) (show 0 < 3^b by positivity)
    omega
  let v := m-a
  have ma : m=a+v := by dsimp [v]; omega
  have shift : 2^m=2^a*2^v := by conv_lhs => rw [ma,pow_add]
  have A : 0 < 2^a := by positivity
  have l : 2^v < 3^b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^a)
    omega
  have vb : v < 12 := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    have j := Nat.pow_le_pow_right (by decide : 0 < 3) cap
    norm_num at h j
    omega
  have scaled : (2^m+1)*8192 ≤ 8193*2^m := by omega
  have u : 2048*3^b*8192 < 2187*8193*2^v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^a)
    calc
      _ = 8192*(2048*(2^a*3^b)) := by ring
      _ < 8192*(2187*(2^m+1)) := Nat.mul_lt_mul_of_pos_left upper (by decide)
      _ ≤ 2187*(8193*2^m) := by linarith
      _ = _ := by rw [shift]; ring
  have tab : ∀i : Fin 8, ∀j : Fin 12, 2^j.val < 3^i.val →
      2048*3^i.val*8192 < 2187*8193*2^j.val → i.val=7 ∧ j.val=11 := by decide
  obtain ⟨e,f⟩ := tab ⟨b,by omega⟩ ⟨v,vb⟩ l u
  change b=7 at e
  change v=11 at f
  exact ⟨e,by omega⟩

lemma divisor_balance {d m : ℕ} {T : Finset ℕ} (lo : 13 ≤ m) (odd : Odd d) (dv : m∣d)
    (pr : ∀r∈T, r.Prime ∧ 3 < r)
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-11)*3^7*(∏r∈T,r)) :
    ∃ U⊆T, (2^m+1)*(∏r∈U,(r+1))=2^(m-11)*3^7*(∏r∈U,r) := by
  have md := Nat.le_of_dvd (show 0 < d by obtain ⟨k,h⟩ := odd; omega) dv
  obtain ⟨K,ds⟩ := odd_seed_dvd odd dv
  obtain ⟨U,sub,a,_,b,cap,bal⟩ := split_seed T pr (2^m+1) K _ _
    (by rw [←ds]; exact eq)
  have positive : 0 < (∏r∈U,r) := Finset.prod_pos (fun r hr => (pr r (sub hr)).1.pos)
  have low : 2^m+1 ≤ 2^a*3^b := by
    apply Nat.le_of_mul_le_mul_right _ positive
    rw [←bal]; exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun r _ => Nat.le_succ r))
  have cost := price sub (show 11 ≤ d by omega) eq
  have hi : 2048*(2^a*3^b) < 2187*(2^m+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏r∈U,r)
    calc
      _ = 2048*((2^m+1)*(∏r∈U,(r+1))) := by rw [mul_assoc,←bal]
      _ < (2^m+1)*(2187*(∏r∈U,r)) := by
        have h := Nat.mul_lt_mul_of_pos_left cost (show 0 < 2^m+1 by positivity)
        simpa only [show 2^11=2048 by decide,show 3^7=2187 by decide,mul_left_comm,mul_assoc] using h
      _ = _ := by ring
  obtain ⟨rfl,rfl⟩ := quantize lo cap low hi
  exact ⟨U,sub,bal⟩

/-- With no ternary units left, every terminal has prime Mersenne exponent.
The odd exponents above the threshold are separated by at least two. -/
lemma pure_gap {m D k : ℕ} {R : Finset ℕ} (nz : D≠0) (lo : 13 ≤ m) (odd : Odd m)
    (pr : ∀r∈R,r.Prime ∧ 3 < r) (floor : ∀r∈R,2^m < r)
    (eq : D*(∏r∈R,(r+1))=2^k*3^0*(∏r∈R,r)) :
    (∑r∈R,1/((r:ℚ)+1)) ≤ 3/(2:ℚ)^(m+2) := by
  classical
  obtain ⟨_,edge,unique,ledger⟩ := ledger_data nz pr eq
  let E := R.filter (fun r => ¬∃q∈R,q∣r+1)
  have sub : E⊆R := Finset.filter_subset _ _
  have child : ∀i∈R \ E, ∃q∈R,q∣i+1 := by
    intro i hi
    obtain ⟨mem,abs⟩ := Finset.mem_sdiff.mp hi
    by_contra empty
    exact abs (Finset.mem_filter.mpr ⟨mem,empty⟩)
  let w := fun r : ℕ => (9/4)/((r:ℚ)+1)
  have tr := transport R E sub (fun r : ℕ => 1/((r:ℚ)+1)) w w
    (fun r _ => by simp only [ite_self,w]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
    child unique (fun r hr s hs dv => by
      have grow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le (pr r hr).1
        (by have := (pr r hr).2; omega) (pr s hs).1 (by have := (pr s hs).2; omega) dv
      have g : 2*(r:ℚ) ≤ s+1 := by exact_mod_cast grow
      have big : 8192≤2^m := Nat.pow_le_pow_right (by decide : 0<2) lo
      have l : (9:ℚ)≤r := by exact_mod_cast (show 9≤r by have := floor r hr; omega)
      have cmp : (9/4)/((s:ℚ)+1)≤(5/4)/((r:ℚ)+1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      simp only [w,ite_self]
      calc _ ≤ 1/((r:ℚ)+1)+(5/4)/((r:ℚ)+1) := add_le_add le_rfl cmp
           _ = _ := by ring)
  apply tr.trans (odd_tail E (m+2) _)
  intro r hr
  have mem := sub hr
  have pow := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero r) (p:=2) (fun {q} qp dv => by
    by_contra ne
    by_cases three : q=3
    · subst q
      have v := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) dv
      have one := Finset.single_le_sum (f:=fun t : ℕ => (t+1).factorization 3) (fun _ _ => Nat.zero_le _) mem
      change 0 < (r+1).factorization 3 at v
      omega
    exact (Finset.mem_filter.mp hr).2 ⟨q,edge r mem q qp (by have := qp.two_le; omega) dv,dv⟩)
  generalize (r+1).primeFactorsList.length=e at pow
  have gt : m < e := by
    by_contra! bad
    have mono := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    have f := floor r mem
    omega
  have er := (Nat.prime_of_pow_sub_one_prime (by omega : e≠1)
    (show (2^e-1).Prime by rw [←pow]; simpa using (pr r mem).1)).2
  obtain ⟨j,hj⟩ := odd
  obtain ⟨l,hl⟩ := er.odd_of_ne_two (by omega)
  refine ⟨l-j-1,?_⟩
  rwa [show m+2+2*(l-j-1)=e by omega]

/-- A proper divisor with the seven-unit normalization leaves too little Mersenne mass. -/
lemma no_extension {m d : ℕ} {U T : Finset ℕ} (lo : 13 ≤ m) (odd : Odd d)
    (om : Odd m) (dv : m∣d) (sub : U⊆T)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (sm : (2^m+1)*(∏r∈U,(r+1))=2^(m-11)*3^7*(∏r∈U,r))
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-11)*3^7*(∏r∈T,r)) : d=m := by
  classical
  have md := Nat.le_of_dvd (show 0 < d by obtain ⟨k,h⟩ := odd; omega) dv
  by_contra ne
  have gap : m+3≤d := by
    obtain ⟨j,hj⟩ := dv
    have jm : 2≤j := by by_contra! bad; interval_cases j <;> simp_all
    nlinarith
  let R := T \ U
  have en : (2^d+1)*(∏r∈R,(r+1))=2^(d-m)*(2^m+1)*(∏r∈R,r) :=
    peel sub (by omega : 11 ≤ m) md sm eq
  obtain ⟨low,bound⟩ := ratios md (by positivity) en
  have floor (r : ℕ) (mem : r∈R) : 2^m < r := by
    have z := bound r mem
    rw [Nat.mul_add,Nat.add_mul,mul_one,one_mul] at z
    omega
  obtain ⟨K,ident⟩ := odd_seed_dvd odd dv
  have nz : K≠0 := by rintro rfl; simp at ident
  have residual : K*(∏r∈R,(r+1))=2^(d-m)*3^0*(∏r∈R,r) := by
    rw [ident] at en
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^m+1 by positivity)
    simp only [pow_zero,mul_one]
    linear_combination en
  have upper := pure_gap nz lo om (fun r hr => pr r (Finset.mem_sdiff.mp hr).1) floor residual
  have scale : (8:ℚ) ≤ 2^m := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ m by omega))
  have scale2 : (2:ℚ)^m*8 ≤ 2^d := by
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) gap
    rw [pow_add] at v
    exact_mod_cast v
  have cmp : (2:ℚ)^m*(2^d+1)/((2^m+1)*2^d) < 1-3/2^(m+2) := by
    rw [pow_add]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr scale2) (sub_nonneg.mpr (show (1:ℚ) ≤ 2^m by linarith))]
  push_cast at low
  linarith

lemma small_obstructions {d : ℕ} {T : Finset ℕ} (lo : 13 ≤ d) (odd : Odd d)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-11)*3^7*(∏r∈T,r)) :
    ∀m∈({5,7,9,11}:Finset ℕ), ¬m∣d := by
  have floor (r : ℕ) (hr : r∈T) : 14 < r := by
    have b := price (Finset.singleton_subset_iff.mpr hr) (show 11 ≤ d by omega) eq
    norm_num at b
    omega
  obtain ⟨root,edge,_,_⟩ := ledger_data (by positivity) pr eq
  intro m hm dv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · have bin := odd_seed_dvd odd dv
    have mem := root 11 (by decide) (by decide) ((by decide : 11∣2^5+1).trans bin)
    have := floor 11 mem; omega
  · have bin := odd_seed_dvd odd dv
    have big := root 43 (by decide) (by decide) ((by decide : 43∣2^7+1).trans bin)
    have := floor 11 (edge 43 big 11 (by decide) (by decide) (by decide)); omega
  · have bin := odd_seed_dvd odd dv
    have h19 := root 19 (by decide) (by decide) ((by decide : 19∣2^9+1).trans bin)
    have := floor 5 (edge 19 h19 5 (by decide) (by decide) (by decide)); omega
  · have bin := odd_seed_dvd odd dv
    have big := root 683 (by norm_num) (by decide) ((by decide : 683∣2^11+1).trans bin)
    have h19 := edge 683 big 19 (by decide) (by decide) (by decide)
    have := floor 5 (edge 19 h19 5 (by decide) (by decide) (by decide)); omega

/-- A large odd multiple of three either contains a forbidden small divisor
or inherits the entire seven-unit budget at its cofactor. -/
lemma three_free {d : ℕ} {T : Finset ℕ} (lo : 13 ≤ d) (odd : Odd d)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-11)*3^7*(∏r∈T,r)) : ¬3∣d := by
  rintro ⟨s,ds⟩
  have dv : s∣d := ds ▸ dvd_mul_left _ _
  have os := odd.of_dvd_nat dv
  by_cases large : 13 ≤ s
  · obtain ⟨U,sub,small⟩ := divisor_balance large odd dv pr eq
    have := no_extension large odd os dv sub pr small eq
    omega
  have obs := small_obstructions lo odd pr eq
  obtain ⟨k,hk⟩ := os
  have cases : s=5 ∨ s=7 ∨ s=9 ∨ s=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact obs 5 (by decide) dv
  · exact obs 7 (by decide) dv
  · exact obs 9 (by decide) dv
  · exact obs 11 (by decide) dv

/-- At every odd index the seven-unit balance forces a prime index. -/
lemma prime_index {d : ℕ} {T : Finset ℕ} (lo : 13 ≤ d) (odd : Odd d)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-11)*3^7*(∏r∈T,r)) : d.Prime := by
  have n3 := three_free lo odd pr eq
  have obs := small_obstructions lo odd pr eq
  have m := Nat.minFac_prime (show d≠1 by omega)
  have dv := Nat.minFac_dvd d
  have om : Odd d.minFac := odd.of_dvd_nat dv
  have lower : 13 ≤ d.minFac := by
    by_contra! bad
    have tab : ∀j : Fin 13, j.val.Prime → Odd j.val → j.val=3 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11 := by decide
    rcases tab ⟨_,bad⟩ m om with v|v|v|v
    · exact n3 (v ▸ dv)
    · exact obs 5 (by decide) (v ▸ dv : 5∣d)
    · exact obs 7 (by decide) (v ▸ dv : 7∣d)
    · exact obs 11 (by decide) (v ▸ dv : 11∣d)
  obtain ⟨U,sub,small⟩ := divisor_balance lower odd dv pr eq
  have h := no_extension lower odd om dv sub pr small eq
  rwa [h]

/-- Every nonternary prime divisor of a prime-index seed is one modulo twice the index. -/
lemma root_congruence {p q : ℕ} (pp : p.Prime) (odd : Odd p) (qp : q.Prime) (large : 3 < q)
    (dv : q∣2^p+1) : 2*p∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have a := (ZMod.natCast_eq_zero_iff _ q).mpr dv
  push_cast at a
  have minus : (2:ZMod q)^p = -1 := by linear_combination a
  have ord : orderOf (4:ZMod q)∣p := orderOf_dvd_of_pow_eq_one (by
    rw [show (4:ZMod q)=2^2 by norm_num,←pow_mul,Nat.mul_comm,pow_mul,minus]; norm_num)
  have ne : (4:ZMod q)≠1 := by
    intro h
    have z : ((3:ℕ):ZMod q)=0 := by push_cast; linear_combination h
    have d := (ZMod.natCast_eq_zero_iff _ q).mp z
    have := Nat.le_of_dvd (by decide : 0 < 3) d
    omega
  have ordP : orderOf (4:ZMod q)=p := ((Nat.dvd_prime pp).mp ord).resolve_left (fun h => ne (orderOf_eq_one_iff.mp h))
  have nz : (4:ZMod q)≠0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 4 q).mp (by simpa using h)
    have v := Nat.le_of_dvd (by decide : 0 < 4) d
    have l : q=4 := by omega
    subst q; norm_num at qp
  have div := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ordP] at div
  have even : 2∣q-1 := by obtain ⟨u,hu⟩ := qp.odd_of_ne_two (by omega); omega
  exact (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd even div

/-- The complementary seed inherits exactly the unused exponents. -/
lemma complementary {D K a b k h : ℕ} {U T : Finset ℕ} (sub : U⊆T)
    (pr : ∀r∈T, 0 < r) (ak : a≤k) (bh : b≤h)
    (sm : D*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r))
    (eq : D*K*(∏r∈T,(r+1))=2^k*3^h*(∏r∈T,r)) :
    K*(∏r∈T \ U,(r+1))=2^(k-a)*3^(h-b)*(∏r∈T \ U,r) := by
  classical
  have two : 2^k=2^a*2^(k-a) := by rw [←pow_add]; congr 1; omega
  have tri : 3^h=3^b*3^(h-b) := by rw [←pow_add]; congr 1; omega
  rw [←Finset.prod_sdiff sub (f:=fun r => r+1),←Finset.prod_sdiff sub (f:=fun r : ℕ => r),two,tri] at eq
  have pos : 0 < 2^a*3^b*(∏r∈U,r) := Nat.mul_pos (by positivity) (Finset.prod_pos (fun r hr => pr r (sub hr)))
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = D*K*((∏r∈T \ U,(r+1))*(∏r∈U,(r+1))) := by rw [←sm]; ring
    _ = _ := eq.trans (by ring)

/-- A ternary-free piece of the seed when the index is one modulo six. -/
lemma seed_quotient {d : ℕ} (odd : Odd d) (md : d%3=1) :
    ∃ W : ℕ, 2^d+1=3*W ∧ ¬2∣W ∧ ¬3∣W := by
  have h3 : 3∣2^d+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  obtain ⟨W,h⟩ := h3
  have dpos : 0 < d := by obtain ⟨j,hj⟩ := odd; omega
  have n2 : ¬2∣W := by
    intro dv
    have e := dv.trans (h ▸ dvd_mul_left W 3 : W∣2^d+1)
    have p : 2∣2^d := dvd_pow_self _ (by omega)
    omega
  have n3 : ¬3∣W := by
    intro dv
    have z : 9∣2^d+1 := h ▸ Nat.mul_dvd_mul_left 3 dv
    have a := (ZMod.natCast_eq_zero_iff _ 9).mpr z
    push_cast at a
    obtain ⟨j,hj⟩ := odd
    have dec : d=6*(d/6)+1 := by omega
    rw [dec,pow_succ,pow_mul,show (2:ZMod 9)^6=1 by decide,one_pow,one_mul] at a
    exact (by decide : ¬(2:ZMod 9)+1=0) a
  exact ⟨W,h,n2,n3⟩

/-- A prime quotient of the binary seed cancels, lowering the index by two. -/
lemma prime_shift {p W : ℕ} {T : Finset ℕ} (lo : 13 ≤ p) (wp : W.Prime) (seed : 2^p+1=3*W)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (eq : (2^p+1)*(∏r∈T,(r+1))=2^(p-11)*3^7*(∏r∈T,r)) :
    (2^(p-2)+1)*(∏r∈T.erase W,(r+1))=2^(p-2-11)*3^7*(∏r∈T.erase W,r) := by
  have w3 : 3 < W := by
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    norm_num at big; omega
  have mem := (ledger_data (by positivity) pr eq).1 W wp w3 (seed ▸ dvd_mul_left _ _)
  have shape : 3*(W+1)=(2^(p-2)+1)*4 := by
    have z : (2:ℕ)^p=2^(p-2)*4 := by
      calc _ = 2^((p-2)+2) := by congr 1; omega
           _ = _ := by rw [pow_add]; norm_num
    omega
  have power : (2:ℕ)^(p-11)=2^(p-2-11)*4 := by rw [show p-11=p-2-11+2 by omega,pow_add]; norm_num
  rw [seed,← Finset.mul_prod_erase _ _ mem,← Finset.mul_prod_erase T (fun r : ℕ => r) mem,power] at eq
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*W by positivity)
  calc
    _ = 3*W*((W+1)*(∏r∈T.erase W,(r+1))) := by
      rw [show 4*W*((2^(p-2)+1)*(∏r∈T.erase W,(r+1)))=((2^(p-2)+1)*4)*(W*(∏r∈T.erase W,(r+1))) by ring,←shape]
      ring
    _ = _ := eq.trans (by ring)

/-- A second consecutive prime quotient would descend to an index divisible by three. -/
lemma next_composite {h : ℕ} {T : Finset ℕ} (lo : 17 ≤ h) (odd : Odd h) (mod3 : (h+2)%3=1)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (eq : (2^h+1)*(∏r∈T,(r+1))=2^(h-11)*3^7*(∏r∈T,r)) : ¬((2^h+1)/3).Prime := by
  intro qp
  have div : 3∣2^h+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have seed := (Nat.mul_div_cancel' div).symm
  have next := prime_shift (by omega : 13 ≤ h) qp seed pr eq
  have od : Odd (h-2) := by obtain ⟨k,hk⟩ := odd; exact ⟨k-1,by omega⟩
  have no := three_free (by omega : 13 ≤ h-2) od (fun r hr => pr r (Finset.mem_erase.mp hr).2) next
  exact no (by omega)

/-- A prime seed quotient descends by two to a second prime index. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ h W : ℕ, 17 ≤ h → h.Prime → (h+2).Prime → (h+2)%3=1 →
    W.Prime → 2^(h+2)+1=3*W → ¬((2^h+1)/3).Prime → ∀ V : Finset ℕ, W∉V →
    (∀r∈V, r.Prime ∧ 14 < r ∧ r∉({7,17,67,83,331,661}:Finset ℕ)) →
    (2^h+1)*(∏r∈V,(r+1))=2^(h-11)*3^7*(∏r∈V,r) → h ≤ L

/-- Split the composite seed quotient into two disjoint components with shared budgets. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ p q K a b : ℕ, 19 ≤ p → p.Prime → p%3=1 →
    q.Prime → q < K → 2*p∣q-1 → 2^p+1=3*q*K → ¬3∣K → ¬q∣K →
    (∀r : ℕ, r.Prime → r∣K → q ≤ r ∧ 2*p∣r-1) →
    a ≤ p-11 → b ≤ 6 →
    ∀ U V : Finset ℕ, Disjoint U V → q∈U →
    (∀r∈U∪V, r.Prime ∧ 14 < r ∧ r∉({7,17,67,83,331,661}:Finset ℕ)) →
    q*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r) →
    K*(∏r∈V,(r+1))=2^(p-11-a)*3^(6-b)*(∏r∈V,r) → p ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2.H3 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max (A+2) B,?_⟩
  intro d lo odd spec T pr eq
  have base := fun r hr => And.intro (pr r hr).1 (pr r hr).2.1
  have prime := prime_index lo odd base eq
  have m3 := spec d prime (dvd_refl _)
  have floor (r : ℕ) (hr : r∈T) : 14 < r := by
    have v := price (Finset.singleton_subset_iff.mpr hr) (show 11 ≤ d by omega) eq
    norm_num at v; omega
  obtain ⟨root,edge,_,_⟩ := ledger_data (by positivity) base eq
  have big : 19 ≤ d := by
    by_contra! bad
    have tab : ∀i : Fin 19, 13 ≤ i.val → i.val.Prime → i.val%3=1 → i.val=13 := by decide
    have dh := tab ⟨d,bad⟩ lo prime m3
    change d=13 at dh
    subst d
    have h1 := root 2731 (by norm_num) (by decide) (by decide)
    have h2 := edge 2731 h1 683 (by norm_num) (by decide) (by decide)
    have h3 := edge 683 h2 19 (by decide) (by decide) (by decide)
    have := floor 5 (edge 19 h3 5 (by decide) (by decide) (by decide)); omega
  obtain ⟨W,bin,no2,no3⟩ := seed_quotient odd m3
  have wp : 1 < W := by
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) big
    norm_num at power
    omega
  have wd : W∣2^d+1 := bin ▸ dvd_mul_left W 3
  by_cases wpr : W.Prime
  · let h := d-2
    let V := T.erase W
    have dh : d=h+2 := by dsimp [h]; omega
    have h13 : 13 ≤ h := by omega
    have v := prime_shift lo wpr bin base eq
    change (2^h+1)*(∏r∈V,(r+1))=2^(h-11)*3^7*(∏r∈V,r) at v
    have oh : Odd h := by obtain ⟨j,hj⟩ := odd; exact ⟨j-1,by omega⟩
    have hp := prime_index h13 oh (fun r hr => base r (Finset.mem_erase.mp hr).2) v
    have lim := hA h W (by omega) hp (dh ▸ prime) (dh ▸ m3) wpr (dh ▸ bin)
      (next_composite (by omega) oh (dh ▸ m3) (fun r hr => base r (Finset.mem_erase.mp hr).2) v) V (Finset.notMem_erase _ _)
      (fun r hr => ⟨(pr r (Finset.mem_erase.mp hr).2).1,floor r (Finset.mem_erase.mp hr).2,
        (pr r (Finset.mem_erase.mp hr).2).2.2⟩) v
    omega
  · let q := W.minFac
    let K := W/q
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have dw : q∣W := Nat.minFac_dvd W
    have wk : q*K=W := Nat.mul_div_cancel' dw
    have kbig : q ≤ K := Nat.minFac_le_div (by omega) wpr
    have q3 : 3 < q := by
      have v := qp.two_le
      by_contra! bad
      rcases (show q=2 ∨ q=3 by omega) with h|h
      · exact no2 (h ▸ dw)
      · exact no3 (h ▸ dw)
    have qd := dw.trans wd
    have z : 2^d+1=3*q*K := by rw [bin,←wk]; ring
    have eq' : q*(3*K)*(∏r∈T,(r+1))=2^(d-11)*3^7*(∏r∈T,r) := by rw [z] at eq; linear_combination eq
    obtain ⟨U,sub,a,ak,b,bh,sm⟩ := split_seed T base q (3*K) _ _ eq'
    let V := T \ U
    have comp := complementary sub (fun r hr => (pr r hr).1.pos) ak bh sm eq'
    have pu := fun r hr => base r (sub hr)
    have roots := (ledger_data qp.ne_zero pu sm).1
    have qmem := roots q qp q3 (dvd_refl _)
    have vb : b ≤ 6 := by
      by_contra! bad
      have eqb : b=7 := by omega
      rw [eqb] at comp
      have mult : 3∣(3*K)*(∏r∈V,(r+1)) := (dvd_mul_right 3 K).mul_right _
      rw [comp] at mult
      have dv : 3∣2^(d-11-a)*(∏r∈V,r) := by simpa only [Nat.sub_self,pow_zero,mul_one] using mult
      have cop := (by decide : Nat.Coprime 3 2).pow_right (d-11-a)
      obtain ⟨r,hr,dr⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp (cop.dvd_of_dvd_mul_left dv)
      have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr r (Finset.mem_sdiff.mp hr).1).1).mp dr
      have := (pr r (Finset.mem_sdiff.mp hr).1).2.1; omega
    have rhs : 3^(7-b)=3*3^(6-b) := by rw [show 7-b=6-b+1 by omega,pow_succ]; ring
    rw [rhs] at comp
    have reduced : K*(∏r∈V,(r+1))=2^(d-11-a)*3^(6-b)*(∏r∈V,r) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      linear_combination comp
    have kp : 0 < K := lt_of_lt_of_le qp.pos kbig
    have kr := (ledger_data (ne_of_gt kp) (fun r hr => base r (Finset.mem_sdiff.mp hr).1) reduced).1
    have fresh : ¬q∣K := fun h => (Finset.mem_sdiff.mp (kr q qp q3 h)).2 qmem
    have ltK : q < K := by by_contra! bad; exact fresh (le_antisymm kbig bad ▸ dvd_refl _)
    have residues (r : ℕ) (rp : r.Prime) (dr : r∣K) : q ≤ r ∧ 2*d∣r-1 := by
      have dw := dr.trans (wk ▸ dvd_mul_left K q : K∣W)
      have small : q ≤ r := Nat.minFac_le_of_dvd rp.two_le dw
      exact ⟨small,root_congruence prime odd rp (by omega) (dw.trans wd)⟩
    have lim := hB d q K a b big prime m3 qp ltK (root_congruence prime odd qp q3 qd) z
      (fun h => no3 (h.trans (wk ▸ dvd_mul_left K q))) fresh residues ak vb U V
      (Finset.disjoint_left.mpr (fun x hx hv => (Finset.mem_sdiff.mp hv).2 hx)) qmem (fun r hr => ?_) sm reduced
    exact lim.trans (le_max_right _ _)
    obtain h|h := Finset.mem_union.mp hr
    · exact ⟨(pr r (sub h)).1,floor r (sub h),(pr r (sub h)).2.2⟩
    · have ht := (Finset.mem_sdiff.mp h).1
      exact ⟨(pr r ht).1,floor r ht,(pr r ht).2.2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1
