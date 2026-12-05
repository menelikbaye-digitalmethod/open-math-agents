import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2

/-! The fixed Fermat component in the seven-modulo-twenty-four count. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1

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


/-- The three compulsory successors cancel the entire fixed odd chain and two ternary units. -/
lemma remove_core {m : ℕ} {P : Finset ℕ} (lo : 7 ≤ m)
    (mem : ({547,137,23}:Finset ℕ)⊆P)
    (eq : (2^m+1)*(1+3^7)*(∏r∈P,(r+1))=2^(m+1)*3^7*(∏r∈P,r)) :
    let T := P \ {547,137,23}
    (2^m+1)*(∏r∈T,(r+1))=2^(m-7)*3^5*(∏r∈T,r) := by
  classical
  let C : Finset ℕ := {547,137,23}
  let T := P \ C
  have h1 : (∏r∈P,(r+1))=(∏r∈T,(r+1))*(548*138*24) := by
    rw [←Finset.prod_sdiff mem (f:=fun r => r+1)]
    norm_num [T,C,Finset.prod_insert]
  have h2 : (∏r∈P,r)=(∏r∈T,r)*(547*137*23) := by
    rw [←Finset.prod_sdiff mem (f:=fun r : ℕ => r)]
    norm_num [T,C,Finset.prod_insert]
  have pw : (2:ℕ)^(m+1)=2^(m-7)*256 := by
    rw [show m+1=m-7+8 by omega,pow_add]; norm_num
  rw [pw,h1,h2] at eq
  change (2^m+1)*(∏r∈T,(r+1))=2^(m-7)*3^5*(∏r∈T,r)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (1+3^7)*(548*138*24) by decide)
  linear_combination eq

/-- Count only the target residue class, at a cost of at least three binary units per prime. -/
lemma binary_card {D k b : ℕ} {U : Finset ℕ} (nz : D≠0) (pr : ∀r∈U,r.Prime ∧ 3 < r)
    (eq : D*(∏r∈U,(r+1))=2^k*3^b*(∏r∈U,r)) :
    3*(U.filter (fun r => r%24=7)).card ≤ k := by
  classical
  have l := congrArg (fun N : ℕ => N.factorization 2) eq
  change (D*∏r∈U,(r+1)).factorization 2=_ at l
  have no : 2∉U := fun h => by have := (pr 2 h).2; omega
  rw [Nat.factorization_mul nz (Finset.prod_ne_zero_iff.mpr (fun r _ => Nat.succ_ne_zero r)),
    Finsupp.add_apply,Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r),
    right_depth U pr] at l
  simp [no] at l
  let S := U.filter (fun r => r%24=7)
  have low (r : ℕ) (hr : r∈S) : 3 ≤ (r+1).factorization 2 := by
    have mod := (Finset.mem_filter.mp hr).2
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp
    change 8∣r+1; omega
  have s := Finset.sum_le_sum low
  have t := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r : ℕ => (r+1).factorization 2)
    (Finset.filter_subset (fun r => r%24=7) U) (by simp)
  change 3*S.card ≤ k
  simpa [mul_comm] using s.trans (t.trans (show (∑r∈U,(r+1).factorization 2) ≤ k by omega))


lemma quantize {m a b : ℕ} (lo : 13 ≤ m) (cap : b ≤ 5)
    (lower : 2^m+1 ≤ 2^a*3^b) (upper : 128*(2^a*3^b) < 243*(2^m+1)) :
    0 < b ∧ a=m-(min 7 (Nat.log2 (3^b))) := by
  have scale : 8192 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have am : a ≤ m := by
    by_contra! bad
    have expand := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ a by omega)
    rw [pow_succ] at expand
    have big := Nat.le_mul_of_pos_right (2^a) (show 0 < 3^b by positivity)
    omega
  let v := m-a
  have ma : m=a+v := by dsimp [v]; omega
  have expand : 2^m=2^a*2^v := by conv_lhs => rw [ma,pow_add]
  have A : 0 < 2^a := by positivity
  have l : 2^v < 3^b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^a)
    omega
  have vb : v < 8 := by
    by_contra! bad
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    have j := Nat.pow_le_pow_right (by decide : 0 < 3) cap
    norm_num at h j
    omega
  have scaled : (2^m+1)*8192 ≤ 8193*2^m := by omega
  have u : 128*3^b*8192 < 243*8193*2^v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^a)
    calc
      _ = 8192*(128*(2^a*3^b)) := by ring
      _ < 8192*(243*(2^m+1)) := Nat.mul_lt_mul_of_pos_left upper (by decide)
      _ ≤ 243*(8193*2^m) := by linarith
      _ = _ := by rw [expand]; ring
  have tab : ∀i : Fin 6, ∀j : Fin 8, 2^j.val < 3^i.val →
      128*3^i.val*8192 < 243*8193*2^j.val → 0 < i.val ∧ j.val=(min 7 (Nat.log2 (3^i.val))) := by decide
  obtain ⟨e,f⟩ := tab ⟨b,by omega⟩ ⟨v,vb⟩ l u
  change 0 < b at e
  change v=(min 7 (Nat.log2 (3^b))) at f
  exact ⟨e,by omega⟩


/-- With no ternary units left, every terminal has prime Mersenne exponent.
The first odd exponent is excluded by the composite successor of the threshold. -/
lemma pure_gap {m D k : ℕ} {R : Finset ℕ} (nz : D≠0) (lo : 13 ≤ m) (even : Even m) (np : ¬(m+1).Prime)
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
      have big : 8192 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) lo
      have l : (9:ℚ) ≤ r := by exact_mod_cast (show 9 ≤ r by have := floor r hr; omega)
      have cmp : (9/4)/((s:ℚ)+1) ≤ (5/4)/((r:ℚ)+1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      simp only [w,ite_self]
      calc _ ≤ 1/((r:ℚ)+1)+(5/4)/((r:ℚ)+1) := add_le_add le_rfl cmp
           _ = _ := by ring)
  have tail : (3:ℚ)/2^(m+3) ≤ 3/2^(m+2) := by
    rw [show m+3=(m+2)+1 by omega,pow_succ]
    have z : (0:ℚ)≤2^(m+2) := by positivity
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  apply tr.trans ((odd_tail E (m+3) _).trans tail)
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
  obtain ⟨j,hj⟩ := even
  obtain ⟨l,hl⟩ := er.odd_of_ne_two (by omega)
  have skip : e≠m+1 := fun h => np (h ▸ er)
  refine ⟨l-j-1,?_⟩
  rwa [show m+3+2*(l-j-1)=e by omega]

/-- A proper divisor with the same normalization leaves too little Mersenne mass. -/
lemma no_plateau {m d v b : ℕ} {U T : Finset ℕ} (lo : 13 ≤ m) (vm : v ≤ m)
    (even : Even m) (np : ¬(m+1).Prime) (gap : m+3 ≤ d) (dv : 2^m+1∣2^d+1) (sub : U⊆T)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (sm : (2^m+1)*(∏r∈U,(r+1))=2^(m-v)*3^b*(∏r∈U,r))
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-v)*3^b*(∏r∈T,r)) : False := by
  classical
  have md : m ≤ d := by omega
  let R := T \ U
  have en : (2^d+1)*(∏r∈R,(r+1))=2^(d-m)*(2^m+1)*(∏r∈R,r) :=
    peel sub vm md sm eq
  obtain ⟨low,bound⟩ := ratios md (by positivity) en
  have floor (r : ℕ) (mem : r∈R) : 2^m < r := by
    have z := bound r mem
    rw [Nat.mul_add,Nat.add_mul,mul_one,one_mul] at z
    omega
  obtain ⟨K,ident⟩ := dv
  have nz : K≠0 := by rintro rfl; simp at ident
  have residual : K*(∏r∈R,(r+1))=2^(d-m)*3^0*(∏r∈R,r) := by
    rw [ident] at en
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^m+1 by positivity)
    simp only [pow_zero,mul_one]
    linear_combination en
  have upper := pure_gap nz lo even np (fun r hr => pr r (Finset.mem_sdiff.mp hr).1) floor residual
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

/-- Extract and price a divisor component of any larger subsystem. -/
lemma component {d m D K a j : ℕ} {T V : Finset ℕ} (dm : 7 ≤ d) (lo : 13 ≤ m) (j5 : j ≤ 5)
    (pr : ∀r∈T,r.Prime ∧ 3 < r) (sub : V⊆T)
    (whole : (2^d+1)*(∏r∈T,(r+1))=2^(d-7)*3^5*(∏r∈T,r))
    (seed : D=(2^m+1)*K) (eq : D*(∏r∈V,(r+1))=2^a*3^j*(∏r∈V,r)) :
    ∃ U⊆V, ∃ b ≤ j, 0 < b ∧ (2^m+1)*(∏r∈U,(r+1))=2^(m-(min 7 (Nat.log2 (3^b))))*3^b*(∏r∈U,r) := by
  obtain ⟨U,uv,e,_,b,bj,bal⟩ := split_seed V (fun r hr => pr r (sub hr)) (2^m+1) K
    a j (by rw [←seed]; exact eq)
  have ut := uv.trans sub
  have positive : 0 < (∏r∈U,r) := Finset.prod_pos (fun r hr => (pr r (ut hr)).1.pos)
  have low : 2^m+1 ≤ 2^e*3^b := by
    apply Nat.le_of_mul_le_mul_right _ positive
    rw [←bal]; exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun r _ => Nat.le_succ r))
  have cost := price ut dm whole
  have hi : 128*(2^e*3^b) < 243*(2^m+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏r∈U,r)
    calc
      _ = 128*((2^m+1)*(∏r∈U,(r+1))) := by rw [mul_assoc,←bal]
      _ < (2^m+1)*(243*(∏r∈U,r)) := by
        have h := Nat.mul_lt_mul_of_pos_left cost (show 0 < 2^m+1 by positivity)
        simpa only [show 2^7=128 by decide,show 3^5=243 by decide,mul_left_comm,mul_assoc] using h
      _ = _ := by ring
  obtain ⟨pos,rfl⟩ := quantize lo (bj.trans j5) low hi
  exact ⟨U,uv,b,bj,pos,bal⟩

lemma shift_le (b : ℕ) : (min 7 (Nat.log2 (3^b))) ≤ 7 := min_le_left _ _

lemma odd_quotient {m d j : ℕ} (h : d=m*j) (odd : Odd j) : 2^m+1∣2^d+1 := by
  rw [h,pow_mul]
  simpa using odd.nat_add_dvd_pow_add_pow (x:=2^m) (y:=1)

/-- Along nested divisor seeds the ternary cost must increase at every composite successor. -/
lemma chain_cost {d : ℕ} {T : Finset ℕ} (dm : 7 ≤ d) (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (whole : (2^d+1)*(∏r∈T,(r+1))=2^(d-7)*3^5*(∏r∈T,r)) (m : ℕ→ℕ) (n : ℕ)
    (lo : ∀i ≤ n,13 ≤ m i) (ev : ∀i < n,Even (m i)) (np : ∀i < n, ¬(m i+1).Prime)
    (gap : ∀i < n,m i+3 ≤ m (i+1)) (dv : ∀i < n,2^(m i)+1∣2^(m (i+1))+1)
    (V : Finset ℕ) (sub : V⊆T) (b : ℕ) (pos : 0 < b) (cap : b ≤ 5)
    (eq : (2^(m n)+1)*(∏r∈V,(r+1))=2^(m n-(min 7 (Nat.log2 (3^b))))*3^b*(∏r∈V,r)) : n+1 ≤ b := by
  induction n generalizing V b with
  | zero => omega
  | succ n ih =>
    obtain ⟨K,form⟩ := dv n (by omega)
    obtain ⟨U,uv,j,jb,jp,bal⟩ := component dm (lo n (by omega)) cap pr sub whole form eq
    have strict : j < b := by
      by_contra! bad
      have same := le_antisymm jb bad
      subst j
      exact no_plateau (lo n (by omega)) ((shift_le b).trans (by have := lo n (by omega); omega))
        (ev n (by omega)) (np n (by omega)) (gap n (by omega)) (dv n (by omega)) uv
        (fun r hr => pr r (sub hr)) bal eq
    have prev := ih (fun i h => lo i (by omega)) (fun i h => ev i (by omega))
      (fun i h => np i (by omega)) (fun i h => gap i (by omega)) (fun i h => dv i (by omega))
      U (uv.trans sub) j jp (jb.trans cap) bal
    omega

lemma no_five_steps {d : ℕ} {T : Finset ℕ} (dm : 7 ≤ d) (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (whole : (2^d+1)*(∏r∈T,(r+1))=2^(d-7)*3^5*(∏r∈T,r)) (m : ℕ→ℕ)
    (lo : ∀i ≤ 5,13 ≤ m i) (ev : ∀i < 5,Even (m i)) (np : ∀i < 5, ¬(m i+1).Prime)
    (gap : ∀i < 5,m i+3 ≤ m (i+1)) (dv : ∀i < 5,2^(m i)+1∣2^(m (i+1))+1)
    (last : 2^(m 5)+1∣2^d+1) : False := by
  obtain ⟨K,form⟩ := last
  obtain ⟨V,sub,b,b5,bp,bal⟩ := component dm (lo 5 (by decide)) (le_rfl : 5 ≤ 5) pr (Finset.Subset.refl T)
    whole form whole
  have big := chain_cost dm pr whole m 5 lo ev np gap dv V sub b bp b5 bal
  omega

/-- Sixteen factors coprime to 17 have a nonempty consecutive subproduct equal to one modulo 17. -/
lemma block17 (L : List ℕ) (len : 16 ≤ L.length)
    (items : ∀p∈L,1 < p ∧ Nat.Coprime 17 p) :
    ∃ u : ℕ, 1 < u ∧ u%17=1 ∧ u∣L.prod := by
  have cp (M : List ℕ) (good : ∀p∈M,Nat.Coprime 17 p) : Nat.Coprime 17 M.prod := by
    induction M with
    | nil => simp
    | cons p M ih =>
      exact (good p (by simp)).mul_right (ih (fun q h => good q (by simp [h])))
  let prod := fun i => (L.take i).prod
  have cop (i : ℕ) : Nat.Coprime 17 (prod i) :=
    cp _ (fun p hp => (items p (List.mem_of_mem_take hp)).2)
  have rem (i : ℕ) : 0 < prod i%17 := by
    have no := (show Nat.Prime 17 by decide).coprime_iff_not_dvd.mp (cop i)
    omega
  let f := fun i : Fin 17 => (⟨prod i.val%17-1,by have := Nat.mod_lt (prod i.val) (by decide : 0 < 17); omega⟩ : Fin 16)
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have eq := congrArg Fin.val same
  change prod i.val%17-1=prod j.val%17-1 at eq
  have e : prod i.val%17=prod j.val%17 := by have := rem i; have := rem j; omega
  have main (i j : ℕ) (ij : i < j) (jl : j ≤ 16) (same : prod i%17=prod j%17) :
      ∃ u : ℕ, 1 < u ∧ u%17=1 ∧ u∣L.prod := by
    let M := (L.drop i).take (j-i)
    have decomp : prod j=prod i*M.prod := by
      change (L.take j).prod=_
      conv_lhs => rw [show j=i+(j-i) by omega,List.take_add,List.prod_append]
    have ml : 0 < M.length := by simp [M]; omega
    have good (p : ℕ) (hp : p∈M) := (items p (List.mem_of_mem_drop (List.mem_of_mem_take hp))).1
    have a := M.getElem_mem ml
    have pos : 0 < M.prod := List.prod_pos (fun p hp => Nat.zero_lt_of_lt (good p hp))
    have lt := (good _ a).trans_le (Nat.le_of_dvd pos (List.dvd_prod a))
    have m : prod i*M.prod ≡ prod i*1 [MOD 17] := by simpa only [←decomp,Nat.mul_one,Nat.ModEq] using same.symm
    have residue := Nat.ModEq.cancel_left_of_coprime (cop i) m
    refine ⟨M.prod,lt,residue,?_⟩
    exact (dvd_mul_left M.prod (prod i)).trans (decomp ▸ (List.take_sublist j L).prod_dvd_prod)
  by_cases lt : i.val < j.val
  · exact main i j lt (by omega) e
  · exact main j i (by have h : i.val≠j.val := fun h => ne (Fin.ext h); omega) (by omega) e.symm

lemma make_blocks (n : ℕ) (L : List ℕ) (len : 16*n ≤ L.length)
    (items : ∀p∈L,1 < p ∧ Nat.Coprime 17 p) :
    ∃ B : List ℕ, B.length=n ∧ B.prod∣L.prod ∧ ∀u∈B,1 < u ∧ u%17=1 := by
  induction n generalizing L with
  | zero => exact ⟨[],by simp,by simp,by simp⟩
  | succ n ih =>
    have sz : 16 ≤ L.length := by omega
    obtain ⟨u,large,modulo,du⟩ := block17 (L.take 16) (by simp; omega)
      (fun p hp => items p (List.mem_of_mem_take hp))
    obtain ⟨B,size,dv,good⟩ := ih (L.drop 16) (by simp; omega)
      (fun p hp => items p (List.mem_of_mem_drop hp))
    refine ⟨u::B,by simp [size],?_,?_⟩
    · simpa only [List.prod_cons,List.prod_take_mul_prod_drop] using Nat.mul_dvd_mul du dv
    · intro q h
      rcases List.mem_cons.mp h with rfl|mem
      · exact ⟨large,modulo⟩
      · exact good q mem

/-- Among a multiple's prime factors other than 17, eighty would give five forbidden steps. -/
lemma reject_blocks {s : ℕ} {T : Finset ℕ} (odd : Odd s)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (whole : (2^(2^20*s)+1)*(∏r∈T,(r+1))=2^(2^20*s-7)*3^5*(∏r∈T,r))
    (B : List ℕ) (size : B.length=5) (dv : B.prod∣s) (good : ∀u∈B,1 < u ∧ u%17=1) : False := by
  let k : ℕ := 2^20
  let m := fun i => k*(B.take i).prod
  have start (i : ℕ) : k ≤ m i := Nat.le_mul_of_pos_right k (List.prod_pos (fun r hr =>
    Nat.zero_lt_of_lt (good r (List.mem_of_mem_take hr)).1))
  have prior (i : ℕ) : (B.take i).prod ≡ 1 [MOD 17] := by
    have all (L : List ℕ) (ok : ∀u∈L,u%17=1) : L.prod ≡ 1 [MOD 17] := by
      induction L with
      | nil => rfl
      | cons a L ih =>
        have h : a ≡ 1 [MOD 17] := ok a (by simp)
        simpa only [List.prod_cons,one_mul] using h.mul (ih (fun u hu => ok u (by simp [hu])))
    exact all _ (fun u hu => (good u (List.mem_of_mem_take hu)).2)
  have np (i : ℕ) : ¬(m i+1).Prime := by
    have h := (prior i).mul_left k
    have z : 17∣m i+1 := by
      have v : m i%17=16 := by simpa only [Nat.ModEq,mul_one,show k%17=16 by decide,m] using h
      omega
    intro prime
    have x := (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp z
    have big := start i
    have k17 : 17 < k := by decide
    omega
  have step (i : ℕ) (hi : i < 5) :
      ∃ u : ℕ, 1 < u ∧ Odd u ∧ m (i+1)=m i*u := by
    have h : i < B.length := by omega
    let u := B[i]
    have mem : u∈B := B.getElem_mem h
    refine ⟨u,(good u mem).1,odd.of_dvd_nat ((List.dvd_prod mem).trans dv),?_⟩
    dsimp only [m,u]
    rw [List.take_succ_eq_append_getElem h,List.prod_append,List.prod_singleton,←mul_assoc]
  have lo (i : ℕ) : 13 ≤ m i := (by decide : 13 ≤ k).trans (start i)
  have ev (i : ℕ) : Even (m i) := (by decide : Even k).mul_right _
  obtain ⟨c,hc⟩ := dv
  have oc := odd.of_dvd_nat (show c∣s from hc ▸ dvd_mul_left _ _)
  have s0 : 0 < s := by obtain ⟨v,h⟩ := odd; omega
  have dm : 7 ≤ k*s := (by decide : 7 ≤ k).trans (Nat.le_mul_of_pos_right k s0)
  apply no_five_steps dm pr whole m (fun i _ => lo i) (fun i _ => ev i) (fun i _ => np i)
    (fun i hi => ?_) (fun i hi => ?_) (odd_quotient (m:=m 5) (d:=k*s) (j:=c) (by dsimp only [m]; rw [←size,List.take_length,hc,mul_assoc]) oc)
  · obtain ⟨u,large,_,e⟩ := step i hi
    rw [e]; nlinarith [lo i]
  · obtain ⟨u,_,o,e⟩ := step i hi
    exact odd_quotient e o

lemma step289 (m : ℕ) (h : 13 ≤ m) : m+3 ≤ m*289 := by omega

/-- Eleven copies of 17 already provide five strictly increasing ternary costs. -/
lemma no_seventeen {k s : ℕ} (kl : 13 ≤ k) (ke : Even k) (kr : k*17%3=2) {T : Finset ℕ} (odd : Odd s)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (whole : (2^(k*s)+1)*(∏r∈T,(r+1))=2^(k*s-7)*3^5*(∏r∈T,r)) : ¬17^11∣s := by
  intro divides
  let m := fun i : ℕ => k*17*289^i
  have base (i : ℕ) : k*17 ≤ m i := Nat.le_mul_of_pos_right _ (by positivity)
  have lo (i : ℕ) : 13 ≤ m i := (kl.trans (Nat.le_mul_of_pos_right k (by decide : 0 < 17))).trans (base i)
  have np (i : ℕ) : ¬(m i+1).Prime := by
    have pow := (show 289 ≡ 1 [MOD 3] by decide).pow i
    have val := pow.mul_left (k*17)
    have z : m i%3=2 := by
      simpa only [m,Nat.ModEq,one_pow,mul_one,kr] using val
    intro pp
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (by omega : 3∣m i+1)
    have := lo i; omega
  have step (i : ℕ) : m (i+1)=m i*289 := by simp [m,pow_succ,mul_assoc]
  obtain ⟨w,hw⟩ := divides
  have ow := odd.of_dvd_nat (show w∣s from hw ▸ dvd_mul_left _ _)
  have s0 : 0 < s := odd.pos
  have dm : 7 ≤ k*s := ((by decide : 7 ≤ 13).trans kl).trans (Nat.le_mul_of_pos_right k s0)
  apply no_five_steps dm pr whole m (fun i _ => lo i) (fun i _ => (ke.mul_right _).mul_right _)
    (fun i _ => np i) (fun i _ => by rw [step]; exact step289 _ (lo i))
    (fun i _ => odd_quotient (step i) (by decide)) (odd_quotient (m:=m 5) (d:=k*s) (j:=w) (by rw [hw]; dsimp [m]; ring) ow)

/-- Bound the total number of prime factors of the odd multiplier, counting multiplicity. -/
lemma multiplier_length {s : ℕ} {T : Finset ℕ} (odd : Odd s)
    (pr : ∀r∈T,r.Prime ∧ 3 < r)
    (whole : (2^(2^20*s)+1)*(∏r∈T,(r+1))=2^(2^20*s-7)*3^5*(∏r∈T,r)) :
    s.primeFactorsList.length ≤ 89 := by
  classical
  let L := s.primeFactorsList
  let A := L.filter (fun r => r≠17)
  let B := L.filter (fun r => r=17)
  have nz : s≠0 := by obtain ⟨k,h⟩ := odd; omega
  have prod : L.prod=s := Nat.prod_primeFactorsList nz
  have ad : A.prod∣s := prod ▸ List.filter_sublist.prod_dvd_prod
  have bd : B.prod∣s := prod ▸ List.filter_sublist.prod_dvd_prod
  have a80 : A.length < 80 := by
    by_contra! bad
    have good (p : ℕ) (mem : p∈A) : 1 < p ∧ Nat.Coprime 17 p := by
      obtain ⟨hl,ne⟩ := List.mem_filter.mp mem
      have hp := Nat.prime_of_mem_primeFactorsList hl
      have diff : p≠17 := of_decide_eq_true ne
      exact ⟨hp.one_lt,(Nat.coprime_primes (by decide) hp).mpr (Ne.symm diff)⟩
    obtain ⟨C,size,dvd,items⟩ := make_blocks 5 A bad good
    exact reject_blocks odd pr whole C size (dvd.trans ad) items
  have all17 (M : List ℕ) (h : ∀r∈M,r=17) : M.prod=17^M.length := by
    induction M with
    | nil => simp
    | cons p M ih => simp [h p (by simp),ih (fun r hr => h r (by simp [hr])),pow_succ,mul_comm]
  have same := all17 B (fun r hr => by simpa using (List.mem_filter.mp hr).2)
  have b11 : B.length < 11 := by
    by_contra! bad
    exact no_seventeen (k:=2^20) (by decide) (by decide) (by decide) odd pr whole ((pow_dvd_pow 17 bad).trans (same ▸ bd))
  have lengths (M : List ℕ) : (M.filter (fun r => r≠17)).length+(M.filter (fun r => r=17)).length=M.length := by
    induction M with
    | nil => simp
    | cons r M ih => by_cases e : r=17 <;> simp [e] at * <;> omega
  have total : A.length+B.length=L.length := lengths L
  change L.length ≤ 89
  omega

/-- Every odd prime in the binary seed admits an element of order exactly twice the fixed dyadic level. -/
lemma root_level {e s q : ℕ} (qp : q.Prime) (q2 : q≠2) (dv : q∣2^(2^e*s)+1) : 2^(e+1)∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let z := (2:ZMod q)^s
  have nz : (2:ZMod q)≠0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
  have mod := (ZMod.natCast_eq_zero_iff _ q).mpr dv
  push_cast at mod
  have minus : z^(2^e) = -1 := by
    dsimp [z]
    rw [←pow_mul,Nat.mul_comm s]
    linear_combination mod
  have high : orderOf z∣2^(e+1) := orderOf_dvd_of_pow_eq_one (by rw [pow_succ,pow_mul,minus]; norm_num)
  obtain ⟨v,ve,ord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp high
  have full : v=e+1 := by
    by_contra ne
    have div : orderOf z∣2^e := ord ▸ pow_dvd_pow 2 (show v ≤ e by omega)
    have one := orderOf_dvd_iff_pow_eq_one.mp div
    exact nz (by linear_combination minus-one)
  have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero s nz))
  change orderOf z∣q-1 at h
  rwa [ord,full] at h

lemma quotient_mod {k s Q : ℕ} (pos : 0 < s) (kp : 0 < k) (ev : Even k)
    (eq : 2^(k*s)+1=(2^k+1)*Q) : Q ≡ 1 [MOD 2^k] ∧ Q%3=1 ∧ ¬2∣Q ∧ ¬3∣Q := by
  have zero (x : ℕ) (h : 2^k∣x) : x+1 ≡ 1 [MOD 2^k] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr h).add_right 1
  have h1 := zero (2^k) (dvd_refl _)
  have h2 := zero (2^(k*s)) (pow_dvd_pow 2 (Nat.le_mul_of_pos_right k pos))
  have r : Q ≡ 1 [MOD 2^k] := by
    rw [eq] at h2
    exact (by simpa only [one_mul] using ((h1.mul_right Q).symm.trans h2))
  have mod (i : ℕ) (h : Even i) : 2^i+1 ≡ 2 [MOD 3] := by
    obtain ⟨j,hj⟩ := h
    rw [show i=2*j by omega,pow_mul]
    simpa only [one_pow] using ((show 2^2 ≡ 1 [MOD 3] by decide).pow j).add_right 1
  have big := mod (k*s) (ev.mul_right _)
  rw [eq] at big
  have three : Q ≡ 1 [MOD 3] := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 3 2=1)
    (by simpa only [mul_one] using (((mod k ev).mul_right Q).symm.trans big))
  have small := r.of_dvd (dvd_pow_self 2 (by omega : k≠0))
  change Q%2=1%2 at small
  change Q%3=1%3 at three
  exact ⟨r,three,by omega,by omega⟩

/-- Distinct components cannot share a seed prime away from two and three. -/
lemma separate {k Q a b v j : ℕ} {U V : Finset ℕ} (dis : Disjoint U V) (nz : Q≠0)
    (q2 : ¬2∣Q) (q3 : ¬3∣Q)
    (pu : ∀r∈U,r.Prime ∧ 3 < r) (pv : ∀r∈V,r.Prime ∧ 3 < r)
    (left : (2^k+1)*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r))
    (right : Q*(∏r∈V,(r+1))=2^v*3^j*(∏r∈V,r)) : (2^k+1).Coprime Q := by
  apply Nat.coprime_of_dvd
  intro p hp dl dr
  have large : 3 < p := by
    have t := hp.two_le
    by_contra! bad
    rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
    · exact q2 dr
    · exact q3 dr
  exact Finset.disjoint_left.mp dis ((ledger_data (by positivity) pu left).1 p hp large dl)
    ((ledger_data nz pv right).1 p hp large dr)

lemma index_form (m : ℕ) (h : m%2097152=1048576) :
    m=1048576*(2*(m/2097152)+1) := by omega

lemma odd_prime_gt {r : ℕ} (p : r.Prime) (h : r≠2) (h' : r≠3) : 3 < r := by
  have := p.two_le
  omega

lemma count_erase_core (F : Finset ℕ) :
    F.filter (fun r => r%24=7) =
      (((F.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))) \ {547,137,23}).filter
        (fun r => r%24=7) := by
  classical
  ext r
  simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton,Finset.mem_insert]
  constructor
  · rintro ⟨hr,mod⟩
    refine ⟨⟨⟨⟨by omega,hr⟩,by omega⟩,?_⟩,mod⟩
    rintro (rfl|rfl|rfl) <;> omega
  · tauto

/-- Translate the unitary-perfect hypotheses and erase exactly the fixed chain.
None of its three primes contributes to the residue count. -/
lemma raw {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=7)
    (hm : padicValNat 2 n % 2^21=2^20) (d1 : 547∣n) (d2 : 137∣n) (d3 : 23∣n) :
    ∃ (s : ℕ) (T : Finset ℕ), Odd s ∧
      (∀r∈T,r.Prime ∧ 3 < r ∧ r∉({547,137,23}:Finset ℕ)) ∧
      (2^(2^20*s)+1)*(∏r∈T,(r+1))=2^(2^20*s-7)*3^5*(∏r∈T,r) ∧
      n.primeFactors.filter (fun r => r%24=7)=T.filter (fun r => r%24=7) := by
  classical
  have nz : n≠0 := hn.2.ne'
  have d : 3∣n := (dvd_pow_self 3 (by decide : 2≠0)).trans ((hs 3).mpr rfl).2.2
  have three := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,nz⟩
  have simple (r : ℕ) (hr : r∈n.primeFactors) (n2 : r≠2) (n3 : r≠3) : n.factorization r=1 := by
    have pp := Nat.prime_of_mem_primeFactors hr
    have pos := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have cap : ¬2 ≤ n.factorization r := fun h => n3 ((hs r).mp ⟨pp,n2,(pp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    exact Nat.le_antisymm (by exact Nat.le_of_lt_succ (Nat.lt_of_not_ge cap)) pos
  obtain ⟨_,eq⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn three (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  let C : Finset ℕ := {547,137,23}
  let T := P \ C
  let m := n.factorization 2
  rw [he] at eq
  change (2^m+1)*(1+3^7)*(∏r∈P,(r+1))=2^(m+1)*3^7*(∏r∈P,r) at eq
  have mod : m%2097152=1048576 := by
    change padicValNat 2 n % 2097152=1048576 at hm
    rwa [←Nat.factorization_def n Nat.prime_two] at hm
  let s := 2*(m/2097152)+1
  have ms : m=2^20*s := index_form m mod
  have member (r : ℕ) (hp : r.Prime) (div : r∣n) (n2 : r≠2) (n3 : r≠3) : r∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨hp,div,nz⟩⟩,by simpa only [Finset.mem_singleton] using n3⟩
  have sub : C⊆P := by
    intro r hr
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact member 547 (by norm_num) d1 (by decide) (by decide)
    · exact member 137 (by norm_num) d2 (by decide) (by decide)
    · exact member 23 (by norm_num) d3 (by decide) (by decide)
  have ml : 7 ≤ m := by
    exact (show 7 ≤ 1048576 by decide).trans (mod ▸ Nat.mod_le m _)
  have cut := remove_core ml sub eq
  refine ⟨s,T,⟨_,rfl⟩,?_,by simpa only [←ms] using cut,?_⟩
  · intro r hr
    obtain ⟨hP,off⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨er,n3⟩ := Finset.mem_filter.mp hP
    obtain ⟨n2,mem⟩ := Finset.mem_erase.mp er
    have pp := Nat.prime_of_mem_primeFactors mem
    have ne : r≠3 := by simpa using n3
    exact ⟨pp,odd_prime_gt pp n2 ne,off⟩
  · exact count_erase_core _

/-- The complementary component has 4 ternary units. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ k s Q : ℕ, k=2^20 → 1 < s → Odd s → s.primeFactorsList.length ≤ 89 →
    2^(k*s)+1=(2^k+1)*Q → (2^k+1).Coprime Q → Q ≡ 1 [MOD 2^k] → Q%3=1 →
    (∀q : ℕ, q.Prime → q∣Q → 2*k∣q-1) →
    ∀ V : Finset ℕ, (∀r∈V, r.Prime ∧ 3 < r ∧ r∉({547,137,23}:Finset ℕ)) →
    Q*(∏r∈V,(r+1))=2^(k*(s-1)-6)*3^4*(∏r∈V,r) →
    (V.filter (fun r => r%24=7)).card ≤ A

/-- The complementary component has 3 ternary units. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ k s Q : ℕ, k=2^20 → 1 < s → Odd s → s.primeFactorsList.length ≤ 89 →
    2^(k*s)+1=(2^k+1)*Q → (2^k+1).Coprime Q → Q ≡ 1 [MOD 2^k] → Q%3=1 →
    (∀q : ℕ, q.Prime → q∣Q → 2*k∣q-1) →
    ∀ V : Finset ℕ, (∀r∈V, r.Prime ∧ 3 < r ∧ r∉({547,137,23}:Finset ℕ)) →
    Q*(∏r∈V,(r+1))=2^(k*(s-1)-4)*3^3*(∏r∈V,r) →
    (V.filter (fun r => r%24=7)).card ≤ A

/-- The complementary component has 2 ternary units. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ k s Q : ℕ, k=2^20 → 1 < s → Odd s → s.primeFactorsList.length ≤ 89 →
    2^(k*s)+1=(2^k+1)*Q → (2^k+1).Coprime Q → Q ≡ 1 [MOD 2^k] → Q%3=1 →
    (∀q : ℕ, q.Prime → q∣Q → 2*k∣q-1) →
    ∀ V : Finset ℕ, (∀r∈V, r.Prime ∧ 3 < r ∧ r∉({547,137,23}:Finset ℕ)) →
    Q*(∏r∈V,(r+1))=2^(k*(s-1)-3)*3^2*(∏r∈V,r) →
    (V.filter (fun r => r%24=7)).card ≤ A

/-- The complementary component has 1 ternary unit. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ k s Q : ℕ, k=2^20 → 1 < s → Odd s → s.primeFactorsList.length ≤ 89 →
    2^(k*s)+1=(2^k+1)*Q → (2^k+1).Coprime Q → Q ≡ 1 [MOD 2^k] → Q%3=1 →
    (∀q : ℕ, q.Prime → q∣Q → 2*k∣q-1) →
    ∀ V : Finset ℕ, (∀r∈V, r.Prime ∧ 3 < r ∧ r∉({547,137,23}:Finset ℕ)) →
    Q*(∏r∈V,(r+1))=2^(k*(s-1)-1)*3^1*(∏r∈V,r) →
    (V.filter (fun r => r%24=7)).card ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  let L := max (max A B) (max C D)
  refine ⟨349525+L,?_⟩
  intro n hn hs he hm d1 d2 d3
  obtain ⟨s,T,odd,allowed,eq,cnt⟩ := raw hn hs he hm d1 d2 d3
  rw [cnt]
  generalize hk : (2^20 : ℕ)=k at eq
  have pr := fun r hr => And.intro (allowed r hr).1 (allowed r hr).2.1
  have pos := odd.pos
  have kp : 13 ≤ k := hk ▸ (by decide : 13 ≤ (2:ℕ)^20)
  have ev : Even k := hk ▸ (by decide : Even ((2:ℕ)^20))
  have ds : k ≤ k*s := Nat.le_mul_of_pos_right k pos
  have fixed : k=1048576 := hk.symm
  by_cases single : s=1
  · subst s
    simp only [mul_one] at eq
    have count := binary_card (by positivity) pr eq
    omega
  have big : 1 < s := by omega
  have wide := Nat.mul_le_mul_left k (show 2 ≤ s by omega)
  have gap : k+3 ≤ k*s := by omega
  have ord := odd_quotient (m:=k) rfl odd
  obtain ⟨Q,bin⟩ := ord
  have Qnz : Q≠0 := by rintro rfl; rw [mul_zero] at bin; exact Nat.succ_ne_zero _ bin
  obtain ⟨U,sub,b,b5,bp,small⟩ := component (by omega : 7 ≤ k*s) kp (le_rfl : 5 ≤ 5) pr
    (Finset.Subset.refl T) eq bin eq
  have np : ¬(k+1).Prime := by
    intro pp
    have h := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) pp).mp (hk ▸ (by decide : 17∣(2:ℕ)^20+1))
    omega
  have under : b ≤ 4 := by
    by_contra! bad
    have same : b=5 := by omega
    subst b
    exact no_plateau kp (by omega : 7 ≤ k) ev np gap ⟨Q,bin⟩ sub pr
      (by simpa only [show (min 7 (Nat.log2 (3^5)))=7 by decide] using small) eq
  let V := T \ U
  have pu := fun r hr => pr r (sub hr)
  have pv := fun r (hr : r∈V) => pr r (Finset.mem_sdiff.mp hr).1
  have dis : Disjoint U V := Finset.disjoint_left.mpr (fun _ h v => (Finset.mem_sdiff.mp v).2 h)
  have orig : (2^k+1)*Q*(∏r∈T,(r+1))=2^(k*s-7)*3^5*(∏r∈T,r) := by rw [←bin]; exact eq
  have ex := complementary sub (fun r hr => (pr r hr).1.pos) (show k-(min 7 (Nat.log2 (3^b))) ≤ k*s-7 by omega)
    b5 small orig
  have comp : Q*(∏r∈V,(r+1))=2^(k*s-7-(k-(min 7 (Nat.log2 (3^b)))))*3^(5-b)*(∏r∈V,r) := ex
  obtain ⟨qr,q3,n2,n3⟩ := quotient_mod pos (by omega : 0 < k) ev bin
  have sep := separate dis Qnz n2 n3 pu pv small comp
  have roots (q : ℕ) (hp : q.Prime) (dv : q∣Q) : 2*k∣q-1 := by
    have D : Q∣2^(k*s)+1 := by rw [bin]; exact dvd_mul_left Q (2^k+1)
    rw [←hk] at D ⊢
    exact root_level (e:=20) (s:=s) hp (fun e => n2 (e ▸ dv)) (dv.trans D)
  have lim := multiplier_length odd pr (by rw [hk]; exact eq)
  have pass (r : ℕ) (hr : r∈V) := allowed r (Finset.mem_sdiff.mp hr).1
  have minus : k*(s-1)+k=k*s := by rw [←Nat.mul_succ]; congr 1; omega
  have sh := shift_le b
  have budgets : (V.filter (fun r => r%24=7)).card ≤ L := by
    have opts : b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
    rcases opts with rfl|rfl|rfl|rfl
    · have xb : k*s-7-(k-(min 7 (Nat.log2 (3^1))))=k*(s-1)-6 := by rw [show (min 7 (Nat.log2 (3^1)))=1 by decide]; omega
      have ans := hA k s Q hk.symm big odd lim bin sep qr q3 roots V pass (by simpa only [xb,show 5-1=4 by decide] using comp)
      dsimp [L]; omega
    · have xb : k*s-7-(k-(min 7 (Nat.log2 (3^2))))=k*(s-1)-4 := by rw [show (min 7 (Nat.log2 (3^2)))=3 by decide]; omega
      have ans := hB k s Q hk.symm big odd lim bin sep qr q3 roots V pass (by simpa only [xb,show 5-2=3 by decide] using comp)
      dsimp [L]; omega
    · have xb : k*s-7-(k-(min 7 (Nat.log2 (3^3))))=k*(s-1)-3 := by rw [show (min 7 (Nat.log2 (3^3)))=4 by decide]; omega
      have ans := hC k s Q hk.symm big odd lim bin sep qr q3 roots V pass (by simpa only [xb,show 5-3=2 by decide] using comp)
      dsimp [L]; omega
    · have xb : k*s-7-(k-(min 7 (Nat.log2 (3^4))))=k*(s-1)-1 := by rw [show (min 7 (Nat.log2 (3^4)))=6 by decide]; omega
      have ans := hD k s Q hk.symm big odd lim bin sep qr q3 roots V pass (by simpa only [xb,show 5-4=1 by decide] using comp)
      dsimp [L]; omega
  have localCount := binary_card (by positivity) pu small
  have cover : T.filter (fun r => r%24=7) ⊆
      (U.filter (fun r => r%24=7))∪(V.filter (fun r => r%24=7)) := by
    intro r hr
    obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hr
    by_cases mem : r∈U
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht,mem⟩,hp⟩)
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1
