import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2

/-! The four-unit ternary tail of the truncated unitary balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1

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

/-- An upper bound on the reciprocal contribution of every charge ending at a leaf. -/
lemma leaf_cap (T E : Finset ℕ) (sub : E⊆T) (pr : ∀r∈T, r.Prime ∧ 13<r)
    (child : ∀ i∈T \ E, ∃ r∈T, r∣i+1)
    (unique : ∀ r∈T, ∀ i∈T, ∀ j∈T, r∣i+1 → r∣j+1 → i=j) :
    ∃ w : ℕ→ℚ, (∑ r∈T, 1/((r:ℚ)+1)) ≤ ∑ r∈E,w r ∧
      (∀ r∈E, w r ≤ 2/((r:ℚ)-1)) ∧
      (23∈E → w 23 ≤ 57/1000) ∧ (47∈E → w 47 ≤ 29/1000) := by
  classical
  let c := fun r : ℕ => 1/((r:ℚ)+1)
  let v := fun r : ℕ => 2/((r:ℚ)-1)
  let k := fun r : ℕ => if r∈({23,47}:Finset ℕ) then 6 else 2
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
    by_cases h : r∈({23,47}:Finset ℕ)
    · simp only [k,if_pos h]
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl <;> by_contra! bad <;>
        have options : h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
      all_goals rcases options with rfl|rfl|rfl|rfl <;> have ii : i=_ := Nat.eq_sub_of_add_eq eq <;> subst i <;> norm_num at ip
    · simpa only [k,if_neg h] using two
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
    fun r hr => (base (sub hr)).2,?_,?_⟩
  · split_ifs <;> first | exact (base hr).1 | exact (base hr).1.trans (base hr).2
  · split_ifs <;> first | exact step hr hi d | exact (step hr hi d).trans (base hr).2
  all_goals intro _; norm_num [w,c,k]

/-- Distinct power-of-two successors have a geometric reciprocal tail. -/
lemma pure_tail (M : Finset ℕ) (k : ℕ) (powers : ∀r∈M, ∃ e : ℕ, k≤e ∧ r+1=2^e) :
    (∑r∈M,4/((r:ℚ)+1)) ≤ 8/(2:ℚ)^k := by
  classical
  choose! e he using powers
  let j := fun r => e r-k
  let K := M.image j
  have form {r : ℕ} (hr : r∈M) : r+1=2^k*2^(j r) := by
    have h := (he r hr).2
    have split : e r=k+j r := by dsimp [j]; have := (he r hr).1; omega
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
  have ident : (∑r∈M,4/((r:ℚ)+1)) = (4/(2:ℚ)^k)*(∑ x∈K,1/(2:ℚ)^x) := by
    rw [Finset.mul_sum]
    change _ = ∑ x∈M.image j, (4/(2:ℚ)^k)*(1/(2:ℚ)^x)
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro r hr
    have f : (r:ℚ)+1=2^k*2^(j r) := by exact_mod_cast form hr
    rw [f]; ring
  rw [ident]; calc
    _ ≤ (4/(2:ℚ)^k)*2 := mul_le_mul_of_nonneg_left g (by positivity)
    _ = _ := by ring

lemma odd_seed_dvd {d m : ℕ} (o : Odd d) (h : m∣d) : 2^m+1∣2^d+1 := by
  obtain ⟨j,rfl⟩ := h
  have odd := Nat.Odd.of_mul_right o
  have h := odd.nat_add_dvd_pow_add_pow (x:=2^m) (y:=1)
  simpa [pow_mul] using h

lemma plain_leaf {r : ℕ} (no : ∀q : ℕ, q.Prime → q≠2 → ¬q∣r+1) :
    ∃e : ℕ, r+1=2^e := by
  exact ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero r) (p:=2)
    (fun {q} hp hd => by by_contra bad; exact no _ hp bad hd)⟩

lemma large_exponent {r k l : ℕ} (pr : r.Prime) (large : l≤r)
    (power : ∃e : ℕ,r+1=2^e)
    (small : ∀i : Fin k, ∀x : ℕ, l≤x → x+1=2^i.val → ¬x.Prime) :
    ∃e : ℕ, k≤e ∧ r+1=2^e := by
  obtain ⟨e,pow⟩ := power
  exact ⟨e,by by_contra! bad; exact small ⟨e,bad⟩ r large pow pr,pow⟩

lemma leaves {D k b : ℕ} {T : Finset ℕ} (D0 : D≠0)
    (pr : ∀r∈T, r.Prime ∧ 13<r)
    (eq : D*(∏r∈T,(r+1))=2^k*3^b*(∏r∈T,r)) :
    ∃ E : Finset ℕ, E⊆T ∧ (∀r∈E, ∀q : ℕ, q.Prime → 3<q → ¬q∣r+1) ∧
    (∃ w : ℕ→ℚ, (∑ r∈T, 1/((r:ℚ)+1)) ≤ ∑ r∈E,w r ∧
      (∀ r∈E, w r ≤ 2/((r:ℚ)-1)) ∧
      (23∈E → w 23 ≤ 57/1000) ∧ (47∈E → w 47 ≤ 29/1000)) := by
  classical
  have base : ∀r∈T, r.Prime ∧ 3<r := fun r hr => ⟨(pr r hr).1,by have := (pr r hr).2; omega⟩
  obtain ⟨_,edge,unique,_⟩ := ledger_data D0 base eq
  let E := T.filter (fun r => ¬∃q∈T,q∣r+1)
  have sub : E⊆T := Finset.filter_subset _ _
  have child : ∀i∈T \ E, ∃q∈T,q∣i+1 := by
    intro i hi
    obtain ⟨ht,he⟩ := Finset.mem_sdiff.mp hi
    by_contra bad
    exact he (Finset.mem_filter.mpr ⟨ht,bad⟩)
  exact ⟨E,sub,fun r hr q hp large dv =>
    (Finset.mem_filter.mp hr).2 ⟨q,edge r (sub hr) q hp large dv,dv⟩,leaf_cap T E sub pr child unique⟩

lemma pot_four {r : ℕ} (hr : 13<r) : 2/((r:ℚ)-1)≤4/((r:ℚ)+1) := by
  have rq : (13:ℚ)<r := by exact_mod_cast hr
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

/-- The exact positive balance first exhibited on the problem desk. -/
lemma example_thirteen :
    let T : Finset ℕ := {5,19,683,2731}
    (∀r∈T, r.Prime ∧ 3<r ∧ r∉({7,17,67,83,331,661}:Finset ℕ)) ∧
    (2^13+1)*(∏r∈T,(r+1))=2^(13-6)*3^4*(∏r∈T,r) := by
  dsimp only
  constructor
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> norm_num
  · norm_num [Finset.prod_insert]

lemma core_thirteen {d : ℕ} {T : Finset ℕ} (pr : ∀r∈T, r.Prime ∧ 3<r)
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-6)*3^4*(∏r∈T,r)) (seed : 8193∣2^d+1) :
    ({5,19,683,2731}:Finset ℕ)⊆T := by
  obtain ⟨root,edge,_,_⟩ := ledger_data (by positivity) pr eq
  have h1 := root 2731 (by norm_num) (by decide) ((by decide : 2731∣8193).trans seed)
  have h2 := edge 2731 h1 683 (by norm_num) (by decide) (by decide)
  have h3 := edge 683 h2 19 (by decide) (by decide) (by decide)
  have h4 := edge 19 h3 5 (by decide) (by decide) (by decide)
  let K : Finset ℕ := {5,19,683,2731}
  have sub : K⊆T := by simpa [K,Finset.insert_subset_iff] using And.intro h4 (And.intro h3 (And.intro h2 h1))
  exact sub

/-- A proper odd multiple of thirteen would need more reciprocal mass than
all remaining power-of-two leaves and their ancestors can supply. -/
lemma thirteen_rigid {d : ℕ} {T : Finset ℕ} (lo : 13≤d) (odd : Odd d) (div : 13∣d)
    (pr : ∀r∈T, r.Prime ∧ 3<r)
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-6)*3^4*(∏r∈T,r)) : d=13 := by
  classical
  by_contra bad
  have big : 15≤d := by obtain ⟨k,h⟩ := odd; omega
  have seed : 8193∣2^d+1 := odd_seed_dvd odd div
  let K : Finset ℕ := {5,19,683,2731}
  have sub : K⊆T := core_thirteen pr eq seed
  let R := T \ K
  have eqR : (2^d+1)*(∏r∈R,(r+1))=2^(d-13)*8193*(∏r∈R,r) :=
    peel sub (by decide : 6≤13) lo (by norm_num [K,Finset.prod_insert]) eq
  obtain ⟨lower,priceR⟩ := ratios lo (by decide) eqR
  have floorR (r : ℕ) (hr : r∈R) : 8193≤r := by
    have cost := priceR r hr
    norm_num at cost
    omega
  obtain ⟨D,eqD⟩ := seed
  have non : D≠0 := by rintro rfl; simp at eqD
  have reduced : D*(∏r∈R,(r+1))=2^(d-13)*3^0*(∏r∈R,r) := by
    rw [eqD] at eqR
    simp only [pow_zero,mul_one]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<8193)
    linear_combination eqR
  have base (r : ℕ) (hr : r∈R) : r.Prime ∧ 13<r :=
    ⟨(pr r (Finset.mem_sdiff.mp hr).1).1,by have := floorR r hr; omega⟩
  obtain ⟨_,_,_,budget⟩ := ledger_data non (fun r hr => ⟨(base r hr).1,by have := (base r hr).2; omega⟩) reduced
  obtain ⟨E,subE,term,w,charge,pot,_,_⟩ := leaves non base reduced
  have powers : ∀r∈E,∃e : ℕ, 17≤e ∧ r+1=2^e := by
    intro r hr
    have hR := subE hr
    apply large_exponent (base r hR).1 (floorR r hR)
    · apply plain_leaf
      intro q qp ne dv
      have q2 := qp.two_le
      by_cases q3 : q=3
      · subst q
        have z := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) dv
        have b := Finset.single_le_sum (f:=fun t : ℕ => (t+1).factorization 3) (fun t _ => Nat.zero_le _) hR
        change 0<(r+1).factorization 3 at z
        omega
      exact term r hr q qp (by omega) dv
    · intro i x hx h
      fin_cases i <;> norm_num at h <;> first | omega | (have k := Nat.eq_sub_of_add_eq h; subst x; norm_num)
  have cap := pure_tail E 17 powers
  have upper := charge.trans ((Finset.sum_le_sum (fun r hr =>
    (pot r hr).trans (pot_four (base r (subE hr)).2))).trans cap)
  have scale : (32768:ℚ)≤2^d := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) big)
  have e : (8192:ℚ)*(2^d+1)/(8193*2^d)<1-8/(2:ℚ)^17 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    norm_num
    linarith
  norm_num at lower upper e
  linarith

/-- The support is uniquely determined at index thirteen. -/
lemma support_thirteen {T : Finset ℕ} (pr : ∀r∈T, r.Prime ∧ 3<r)
    (eq : (2^13+1)*(∏r∈T,(r+1))=2^(13-6)*3^4*(∏r∈T,r)) :
    T={5,19,683,2731} := by
  classical
  let K : Finset ℕ := {5,19,683,2731}
  have sub : K⊆T := core_thirteen pr eq (by decide)
  have cut := peel sub (by decide : 6≤13) (by decide : 13≤13)
    (c:=8193) (by norm_num [K,Finset.prod_insert]) eq
  have same : (∏r∈T \ K,(r+1))=∏r∈T \ K,r := by
    norm_num at cut
    omega
  apply Finset.Subset.antisymm _ sub
  intro r hr
  by_contra absent
  have member : r∈T \ K := Finset.mem_sdiff.mpr ⟨hr,absent⟩
  have less := Finset.prod_lt_prod (s:=T \ K) (f:=fun r : ℕ => r) (g:=fun r : ℕ => r+1)
    (fun t ht => (pr t (Finset.mem_sdiff.mp ht).1).1.pos)
    (fun t _ => Nat.le_succ t) ⟨r,member,Nat.lt_succ_self r⟩
  exact (Nat.lt_irrefl _) (same ▸ less)

/-- The only small ternary leaves when neither 5 nor 11 occurs. -/
lemma tiny_leaf {r : ℕ} (lo : 13<r) (hi : r<71) (pr : r.Prime) (ban : r≠17)
    (paid : 3∣r+1) (term : ∀q : ℕ, q.Prime → 3<q → ¬q∣r+1) :
    r=23 ∨ r=47 ∨ r=53 := by
  have tab : ∀i : Fin 71, 13 < i.val → i.val.Prime → i.val≠17 → 3∣i.val+1 →
      i.val=23 ∨ i.val=47 ∨ i.val=53 ∨
      5∣i.val+1 ∨ 7∣i.val+1 ∨ 11∣i.val+1 := by decide
  rcases tab ⟨r,hi⟩ lo pr ban paid with a|a|a|h|h|h
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr a)
  · exact (term 5 (by decide) (by decide) h).elim
  · exact (term 7 (by decide) (by decide) h).elim
  · exact (term 11 (by decide) (by decide) h).elim

lemma forced_small {d : ℕ} {T : Finset ℕ} (lo : 13≤d) (odd : Odd d)
    (pr : ∀r∈T, r.Prime ∧ 3<r ∧ r∉({7,17,67,83,331,661}:Finset ℕ))
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-6)*3^4*(∏r∈T,r)) : 5∈T ∨ 11∈T := by
  classical
  by_contra! no
  have base := fun r hr => And.intro (pr r hr).1 (pr r hr).2.1
  obtain ⟨_,edge,_,ledger⟩ := ledger_data (by positivity) base eq
  have three : 3∣2^d+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have sp := Nat.prime_three.factorization_pos_of_dvd (by positivity : 2^d+1≠0) three
  have budget : (∑r∈T,(r+1).factorization 3)≤3 := by omega
  have nt7 : 7∉T := fun h => (pr 7 h).2.2 (by decide)
  have high (r : ℕ) (hr : r∈T) : 13<r := by
    have hp := (pr r hr).1
    have l := (pr r hr).2.1
    have n13 : r≠13 := by rintro rfl; exact nt7 (edge 13 hr 7 (by decide) (by decide) (by decide))
    by_contra! bad
    have tab : ∀i : Fin 14, i.val.Prime → 3 < i.val → i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 := by decide
    rcases tab ⟨r,by omega⟩ hp l with rfl|rfl|rfl|rfl <;> tauto
  obtain ⟨E,sub,term,w,charge,pot,w23,w47⟩ := leaves (by positivity)
    (fun r hr => ⟨(pr r hr).1,high r hr⟩) eq
  let H := E.filter (fun r => ¬3∣r+1 ∧ r≠31 ∧ r≠127)
  let tail := fun r => if r∈H then 4/((r:ℚ)+1) else 0
  have tb : (∑r∈E,tail r)≤1/1024 := by
    have inter : E.filter (fun r => r∈H)=H := by
      ext r
      exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
    simp only [tail,← Finset.sum_filter,inter]
    apply (pure_tail H 13 _).trans (by norm_num)
    intro r hr
    obtain ⟨he,n3,n31,n127⟩ := Finset.mem_filter.mp hr
    have pow := plain_leaf (r:=r) (fun q qp ne dv => by
      by_cases h : q=3
      · exact n3 (h ▸ dv)
      exact term r he q qp (by have := qp.two_le; omega) dv)
    obtain ⟨e,ep⟩ := pow
    refine ⟨e,?_,ep⟩
    by_contra! bad
    have small : ∀i : Fin 13, ∀x : ℕ, 13<x → x≠31 → x≠127 → x+1=2^i.val → ¬x.Prime := by
      intro i x hx a b h
      fin_cases i <;> norm_num at h <;> first | omega | (have k := Nat.eq_sub_of_add_eq h; subst x; norm_num)
    exact small ⟨e,bad⟩ r (high r (sub he)) n31 n127 ep (pr r (sub he)).1
  let v := fun r : ℕ => (29/1000:ℚ)*(r+1).factorization 3
  have vb : (∑r∈E,v r)≤87/1000 := by
    have e := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r : ℕ => (r+1).factorization 3) sub (by simp)
    have ei : (∑r∈E,((r+1).factorization 3:ℚ))≤3 := by exact_mod_cast e.trans budget
    simp only [v,←Finset.mul_sum]; linarith
  have indicator (s : ℕ) (c : ℚ) (hc : 0≤c) : (∑r∈E,if r=s then c else 0)≤c := by
    simp only [Finset.sum_ite_eq']; split <;> simp_all
  have each : ∀r∈E, w r ≤ v r+(if r=23 then 28/1000 else 0)+
      (if r=31 then 1/15 else 0)+(if r=127 then 1/63 else 0)+tail r := by
    intro r hr
    have mem := sub hr
    have h := high r mem
    have ht : 0≤tail r := by dsimp [tail]; split <;> positivity
    have hv : 0≤v r := by dsimp [v]; positivity
    have e23 : (0:ℚ)≤(if r=23 then 28/1000 else 0) := by split <;> norm_num
    have e31 : (0:ℚ)≤(if r=31 then 1/15 else 0) := by split <;> norm_num
    have e127 : (0:ℚ)≤(if r=127 then 1/63 else 0) := by split <;> norm_num
    by_cases paid : 3∣r+1
    · have u := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) paid
      have uq : (1:ℚ)≤(r+1).factorization 3 := by exact_mod_cast u
      have vv : 29/1000≤v r := by dsimp [v]; linarith
      by_cases big : 71≤r
      · have rq : (71:ℚ)≤r := by exact_mod_cast big
        have b : 2/((r:ℚ)-1)≤29/1000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        linarith [pot r hr]
      have ban : r≠17 := by rintro rfl; exact (pr 17 mem).2.2 (by decide)
      rcases tiny_leaf h (by omega) (pr r mem).1 ban paid (term r hr) with rfl|rfl|rfl
      · norm_num; linarith [w23 hr]
      · linarith [w47 hr]
      · have u : 3≤(54:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 54≠0)).mp (by decide)
        have q : (3:ℚ)≤(54:ℕ).factorization 3 := by exact_mod_cast u
        have v53 : 87/1000≤v 53 := by change _ ≤ (29/1000:ℚ)*((54:ℕ).factorization 3:ℚ); linarith
        have z := pot 53 hr
        norm_num at z ⊢
        linarith
    · by_cases a : r=31
      · subst r; have b := pot 31 hr; norm_num at b ⊢; linarith
      by_cases b : r=127
      · subst r; have c := pot 127 hr; norm_num at c ⊢; linarith
      have he : r∈H := Finset.mem_filter.mpr ⟨hr,paid,a,b⟩
      have t : tail r=4/((r:ℚ)+1) := if_pos he
      linarith [(pot r hr).trans (pot_four h)]
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib] at total
  have bound : (∑r∈T,1/((r:ℚ)+1))<1/5 := by
    linarith [indicator 23 (28/1000) (by norm_num),indicator 31 (1/15) (by norm_num),indicator 127 (1/63) (by norm_num)]
  have low := (ratios (by omega : 6≤d) (by decide) eq).1
  have big : (8192:ℚ)≤2^d := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) lo)
  have loss : (64:ℚ)*(2^d+1)/(81*2^d)<4/5 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  norm_num at low bound
  linarith

lemma bin_power {M : Type*} [Monoid M] (a : M) (e : ℕ) : a^e=npowBinRec e a := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [pow_succ,ih,npowBinRec_succ]

lemma prime_in_factors {q : ℕ} {F : List ℕ} (pr : ∀t∈F,t.Prime) (qp : q.Prime)
    (dv : q∣F.prod) : q∈F := by
  induction F with
  | nil => exact (qp.not_dvd_one dv).elim
  | cons t l ih =>
    rcases qp.dvd_mul.mp dv with h|h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (pr t (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => pr x (by simp [hx])) h))

lemma lucas_factors {p a : ℕ} (F : List ℕ) (prod : F.prod=p-1)
    (pr : ∀q∈F, q.Prime) (one : (a:ZMod p)^(p-1)=1)
    (tests : ∀q∈F, (a:ZMod p)^((p-1)/q)≠1) : p.Prime := by
  apply lucas_primality p (a:ZMod p) one
  intro q qp h
  rw [←prod] at h
  exact tests q (prime_in_factors pr qp h)

lemma lucas_list {p a : ℕ} (F : List ℕ) (prod : F.prod=p-1)
    (pr : ∀q∈F,q.Prime) (one : npowBinRec (p-1) (a:ZMod p)=1)
    (check : F.all (fun q => decide (npowBinRec ((p-1)/q) (a:ZMod p)≠1))=true) : p.Prime := by
  apply lucas_factors F prod pr ((bin_power _ _).trans one)
  intro q h
  rw [bin_power]
  exact of_decide_eq_true (List.all_eq_true.mp check q h)

private lemma prime_174763 : Nat.Prime 174763 := by
  apply lucas_list (a:=17) [2,3,3,7,19,73] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

private lemma prime_43691 : Nat.Prime 43691 := by
  apply lucas_list (a:=6) [2,5,17,257] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

private lemma prime_3033169 : Nat.Prime 3033169 := by
  apply lucas_list (a:=7) [2,2,2,2,3,29,2179] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

private lemma prime_7327657 : Nat.Prime 7327657 := by
  apply lucas_list (a:=19) [2,2,2,3,3,7,7,31,67] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

private lemma prime_78233 : Nat.Prime 78233 := by
  apply lucas_list (a:=3) [2,2,2,7,11,127] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

private lemma prime_251906329 : Nat.Prime 251906329 := by
  apply lucas_list (a:=7) [2,2,2,3,3,3,83,14051] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

private lemma prime_415141630193 : Nat.Prime 415141630193 := by
  apply lucas_list (a:=3) [2,2,2,2,103,251906329] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons,prime_251906329]

private lemma prime_73961 : Nat.Prime 73961 := by
  apply lucas_list (a:=3) [2,2,2,5,43,43] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

private lemma prime_1331299 : Nat.Prime 1331299 := by
  apply lucas_list (a:=2) [2,3,3,73961] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons,prime_73961]

private lemma prime_974510869 : Nat.Prime 974510869 := by
  apply lucas_list (a:=2) [2,2,3,61,1331299] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons,prime_1331299]

private lemma prime_47911 : Nat.Prime 47911 := by
  apply lucas_list (a:=3) [2,3,5,1597] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

private lemma prime_862399 : Nat.Prime 862399 := by
  apply lucas_list (a:=6) [2,3,3,47911] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons,prime_47911]

private lemma prime_4506937 : Nat.Prime 4506937 := by
  apply lucas_list (a:=11) [2,2,2,3,7,139,193] (by decide) _ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

/-- Small index factors force a forbidden successor or both incompatible anchors. -/
lemma index_sieve {d : ℕ} {T : Finset ℕ} (lo : 13≤d) (odd : Odd d)
    (pr : ∀r∈T, r.Prime ∧ 3<r ∧ r∉({7,17,67,83,331,661}:Finset ℕ))
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-6)*3^4*(∏r∈T,r)) :
    ∀s∈({19,31,37,43,49,61,67,73,79,97,103,109,127,139,151,157}:Finset ℕ), ¬s∣d := by
  classical
  obtain ⟨root,edge,_,_⟩ := ledger_data (by positivity) (fun r hr => ⟨(pr r hr).1,(pr r hr).2.1⟩) eq
  have start {s r : ℕ} (dv : s∣d) (hp : r.Prime) (b : 3<r) (dr : r∣2^s+1) :=
    root r hp b (dr.trans (odd_seed_dvd odd dv))
  intro s hs dv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h174763 := start (r:=174763) dv prime_174763 (by decide) (by decide)
    have h43691 := edge 174763 h174763 43691 prime_43691 (by decide) (by decide)
    have h331 := edge 43691 h43691 331 (by norm_num) (by decide) (by decide)
    exact (pr 331 h331).2.2 (by decide)
  · have h715827883 := start (r:=715827883) dv OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime_715827883 (by decide) (by decide)
    have h3033169 := edge 715827883 h715827883 3033169 prime_3033169 (by decide) (by decide)
    have h7 := edge 3033169 h3033169 7 (by norm_num) (by decide) (by decide)
    exact (pr 7 h7).2.2 (by decide)
  · have h1777 := start (r:=1777) dv (by norm_num) (by decide) (by decide)
    have h7 := edge 1777 h1777 7 (by norm_num) (by decide) (by decide)
    exact (pr 7 h7).2.2 (by decide)
  · have h2932031007403 := start (r:=2932031007403) dv OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime_2932031007403 (by decide) (by decide)
    have h83 := edge 2932031007403 h2932031007403 83 (by norm_num) (by decide) (by decide)
    exact (pr 83 h83).2.2 (by decide)
  · have h4363953127297 := start (r:=4363953127297) dv OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime_4363953127297 (by decide) (by decide)
    have h829 := edge 4363953127297 h4363953127297 829 (by norm_num) (by decide) (by decide)
    have h83 := edge 829 h829 83 (by norm_num) (by decide) (by decide)
    exact (pr 83 h83).2.2 (by decide)
  · have h768614336404564651 := start (r:=768614336404564651) dv OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime_768614336404564651 (by decide) (by decide)
    have h2833 := edge 768614336404564651 h768614336404564651 2833 (by norm_num) (by decide) (by decide)
    have h13 := edge 2833 h2833 13 (by norm_num) (by decide) (by decide)
    have h7 := edge 13 h13 7 (by norm_num) (by decide) (by decide)
    exact (pr 7 h7).2.2 (by decide)
  · have h7327657 := start (r:=7327657) dv prime_7327657 (by decide) (by decide)
    have h13 := edge 7327657 h7327657 13 (by norm_num) (by decide) (by decide)
    have h7 := edge 13 h13 7 (by norm_num) (by decide) (by decide)
    exact (pr 7 h7).2.2 (by decide)
  · have h1753 := start (r:=1753) dv (by norm_num) (by decide) (by decide)
    have h877 := edge 1753 h1753 877 (by norm_num) (by decide) (by decide)
    have h439 := edge 877 h877 439 (by norm_num) (by decide) (by decide)
    have a := edge 439 h439 5 (by decide) (by decide) (by decide)
    have b := edge 439 h439 11 (by decide) (by decide) (by decide)
    have sub : ({5,11}:Finset ℕ)⊆T := Finset.insert_subset a (Finset.singleton_subset_iff.mpr b)
    have cost := price sub (by omega : 6≤d) eq
    norm_num [Finset.prod_insert] at cost
  · have h201487636602438195784363 := start (r:=201487636602438195784363) dv OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime_201487636602438195784363 (by decide) (by decide)
    have h78233 := edge 201487636602438195784363 h201487636602438195784363 78233 prime_78233 (by decide) (by decide)
    have h17 := edge 78233 h78233 17 (by norm_num) (by decide) (by decide)
    exact (pr 17 h17).2.2 (by decide)
  · have h1553 := start (r:=1553) dv (by norm_num) (by decide) (by decide)
    have h7 := edge 1553 h1553 7 (by norm_num) (by decide) (by decide)
    exact (pr 7 h7).2.2 (by decide)
  · have h415141630193 := start (r:=415141630193) dv prime_415141630193 (by decide) (by decide)
    have h974510869 := edge 415141630193 h415141630193 974510869 prime_974510869 (by decide) (by decide)
    have h862399 := edge 974510869 h974510869 862399 prime_862399 (by decide) (by decide)
    have h7 := edge 862399 h862399 7 (by norm_num) (by decide) (by decide)
    exact (pr 7 h7).2.2 (by decide)
  · have h104124649 := start (r:=104124649) dv OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime_104124649 (by decide) (by decide)
    have h7 := edge 104124649 h104124649 7 (by norm_num) (by decide) (by decide)
    exact (pr 7 h7).2.2 (by decide)
  · have h56713727820156410577229101238628035243 := start (r:=56713727820156410577229101238628035243) dv OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime_56713727820156410577229101238628035243 (by decide) (by decide)
    have h251 := edge 56713727820156410577229101238628035243 h56713727820156410577229101238628035243 251 (by norm_num) (by decide) (by decide)
    have h7 := edge 251 h251 7 (by norm_num) (by decide) (by decide)
    exact (pr 7 h7).2.2 (by decide)
  · have h4506937 := start (r:=4506937) dv prime_4506937 (by decide) (by decide)
    have h17 := edge 4506937 h4506937 17 (by norm_num) (by decide) (by decide)
    exact (pr 17 h17).2.2 (by decide)
  · have h18717738334417 := start (r:=18717738334417) dv OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime_18717738334417 (by decide) (by decide)
    have h2351 := edge 18717738334417 h18717738334417 2351 (by norm_num) (by decide) (by decide)
    have h7 := edge 2351 h2351 7 (by norm_num) (by decide) (by decide)
    exact (pr 7 h7).2.2 (by decide)
  · have h15073 := start (r:=15073) dv (by norm_num) (by decide) (by decide)
    have h7537 := edge 15073 h15073 7537 (by norm_num) (by decide) (by decide)
    have h3769 := edge 7537 h7537 3769 (by norm_num) (by decide) (by decide)
    have h13 := edge 3769 h3769 13 (by norm_num) (by decide) (by decide)
    have h7 := edge 13 h13 7 (by norm_num) (by decide) (by decide)
    exact (pr 7 h7).2.2 (by decide)

lemma periods {d q k : ℕ} (period : (2:ZMod q)^k=1) :
    (2:ZMod q)^d=2^(d%k) := by
  calc
    (2:ZMod q)^d = 2^(d%k+k*(d/k)) := congrArg (fun t : ℕ => (2:ZMod q)^t) (Nat.mod_add_div d k).symm
    _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]

lemma no_seed {d : ℕ} (odd : Odd d) (factors : ∀q : ℕ, q.Prime → q∣d → q%3=1) :
    (¬5∣2^d+1) ∧ (¬11∣2^d+1) := by
  have no5 : ¬5∣d := fun h => by have := factors 5 (by decide) h; omega
  constructor
  · intro h
    have a := (ZMod.natCast_eq_zero_iff _ 5).mpr h
    push_cast at a
    rw [periods (k:=4) (by decide)] at a
    have tab : ∀i : Fin 4, (2:ZMod 5)^i.val+1=0 → i.val=2 := by decide
    have v := tab ⟨d%4,Nat.mod_lt _ (by decide)⟩ a
    obtain ⟨u,hu⟩ := odd
    change d%4=2 at v
    omega
  · intro h
    have a := (ZMod.natCast_eq_zero_iff _ 11).mpr h
    push_cast at a
    rw [periods (k:=10) (by decide)] at a
    have tab : ∀i : Fin 10, (2:ZMod 11)^i.val+1=0 → i.val=5 := by decide
    have v := tab ⟨d%10,Nat.mod_lt _ (by decide)⟩ a
    change d%10=5 at v
    omega

set_option maxRecDepth 8000 in
/-- Extract any possible factor seven once. Every remaining index prime is large. -/
lemma rough_index {d : ℕ} (spec : ∀q : ℕ, q.Prime → q∣d → q%3=1) (n13 : ¬13∣d)
    (sieve : ∀s∈({19,31,37,43,49,61,67,73,79,97,103,109,127,139,151,157}:Finset ℕ), ¬s∣d) :
    ∃m : ℕ, (d=m ∨ d=7*m) ∧ (∀q : ℕ, q.Prime → q∣m → 163≤q ∧ q%3=1) ∧ (7∣d → d=7*m) := by
  have rough (q : ℕ) (hp : q.Prime) (dv : q∣d) (ne : q≠7) : 163≤q ∧ q%3=1 := by
    have mod := spec q hp dv
    refine ⟨?_,mod⟩
    by_contra! bad
    have tab : ∀i : Fin 163, i.val.Prime → i.val%3=1 → i.val=7 ∨ i.val=13 ∨
        i.val∈({19,31,37,43,49,61,67,73,79,97,103,109,127,139,151,157}:Finset ℕ) := by decide
    rcases tab ⟨q,bad⟩ hp mod with h|h|h
    · exact ne h
    · exact n13 (h ▸ dv)
    · exact sieve q h dv
  by_cases sev : 7∣d
  · obtain ⟨m,hm⟩ := sev
    refine ⟨m,Or.inr hm,?_,fun _ => hm⟩
    intro q hp dv
    apply rough q hp (dv.trans (hm ▸ dvd_mul_left _ _))
    rintro rfl
    exact sieve 49 (by decide) (hm ▸ Nat.mul_dvd_mul_left 7 dv)
  · exact ⟨d,Or.inl rfl,fun q hp dv => rough q hp dv (fun h => sev (h ▸ dv)),fun h => (sev h).elim⟩

lemma residual {d a v c L : ℕ} {T : Finset ℕ} (odd : Odd d)
    (pr : ∀r∈T, r.Prime ∧ 3<r ∧ r∉({7,17,67,83,331,661}:Finset ℕ))
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-6)*3^4*(∏r∈T,r)) (ha : a∈T)
    (ap : a.Prime) (a3 : 3∣a+1) (ac : a∣c) (no : ¬a∣2^d+1)
    (vb : 6≤v) (vp : v≤d) (cert : c*(a+1)=2^(v-6)*3^4*a)
    (anchor : ∀r∈T, r=5 ∨ r=11 → r=a)
    (floor : ∀r∈T, r≠a → 2^v*(r+1)<c*r → L≤r) :
    ∃ R : Finset ℕ, (∀r∈R, r.Prime ∧ L≤r ∧ r∉({5,7,11,17,67,83,331,661}:Finset ℕ)) ∧
      (∃!t : ℕ, t∈R ∧ a∣t+1) ∧ (∑r∈R,(r+1).factorization 3)≤2 ∧
      (2^d+1)*(∏r∈R,(r+1))=2^(d-v)*c*(∏r∈R,r) := by
  classical
  let R := T.erase a
  have sub : ({a}:Finset ℕ)⊆T := Finset.singleton_subset_iff.mpr ha
  have eqR : (2^d+1)*(∏r∈R,(r+1))=2^(d-v)*c*(∏r∈R,r) := by
    simpa [R,Finset.sdiff_singleton_eq_erase] using peel sub vb vp (by simpa using cert) eq
  have orig := fun r hr => And.intro (pr r hr).1 (pr r hr).2.1
  obtain ⟨_,_,unique,ledger⟩ := ledger_data (by positivity) orig eq
  have three : 3∣2^d+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have rootcost := Nat.prime_three.factorization_pos_of_dvd (by positivity : 2^d+1≠0) three
  have ac3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero a) a3
  change 0<(a+1).factorization 3 at ac3
  have rem := Finset.sum_erase_add (f:=fun r : ℕ => (r+1).factorization 3) T ha
  refine ⟨R,?_,?_,by dsimp [R]; omega,eqR⟩
  · intro r hr
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
    have cut : 2^v*(r+1)<c*r := by simpa using price (Finset.singleton_subset_iff.mpr hr) vp eqR
    refine ⟨(pr r mem).1,floor r mem ne cut,?_⟩
    have ban := (pr r mem).2.2
    have an := anchor r mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at ban ⊢
    tauto
  · have h : a∣(2^d+1)*(∏r∈R,(r+1)) := by rw [eqR]; exact (ac.mul_left _).mul_right _
    obtain ⟨r,hr,dr⟩ := (ap.prime.dvd_finsetProd_iff (fun t : ℕ => t+1)).mp ((ap.dvd_mul.mp h).resolve_left no)
    exact ⟨r,⟨hr,dr⟩,fun t ht => unique a ha t (Finset.mem_erase.mp ht.1).2 r (Finset.mem_erase.mp hr).2 ht.2 dr⟩

/-- A complete support at thirteen, followed by a gap and a rough cofactor. -/
lemma spectrum {d : ℕ} {T : Finset ℕ} (lo : 13≤d) (odd : Odd d)
    (spec : ∀q : ℕ, q.Prime → q∣d → q%3=1)
    (pr : ∀r∈T, r.Prime ∧ 3<r ∧ r∉({7,17,67,83,331,661}:Finset ℕ))
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-6)*3^4*(∏r∈T,r)) :
    (d=13 ∧ T={5,19,683,2731}) ∨
    ∃m : ℕ, 163 ≤ m ∧ (d=m ∨ d=7*m) ∧ (∀q : ℕ, q.Prime → q∣m → 163≤q ∧ q%3=1) := by
  have base := fun r hr => And.intro (pr r hr).1 (pr r hr).2.1
  by_cases div : 13∣d
  · have h := thirteen_rigid lo odd div base eq
    subst d
    exact Or.inl ⟨rfl,support_thirteen base eq⟩
  obtain ⟨m,shape,rough,_⟩ := rough_index spec div (index_sieve lo odd pr eq)
  have mlarge : 163 ≤ m := by
    have gt : 1 < m := by rcases shape with h|h <;> omega
    exact (rough m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)).1.trans (Nat.minFac_le (by omega))
  exact Or.inr ⟨m,mlarge,shape,rough⟩

/-- The five-anchor balance, with every index prime at least 163. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ d : ℕ, 163≤d → Odd d → (∀q : ℕ, q.Prime → q∣d → 163≤q ∧ q%3=1) →
    ∀ R : Finset ℕ, (∀r∈R, r.Prime ∧ 19≤r ∧ r∉({5,7,11,17,67,83,331,661}:Finset ℕ)) →
    (∃!t : ℕ, t∈R ∧ 5∣t+1) → (∑r∈R,(r+1).factorization 3)≤2 →
    (2^d+1)*(∏r∈R,(r+1))=2^(d-7)*135*(∏r∈R,r) → d≤L

/-- The eleven-anchor balance, allowing one factor seven in the index. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ d m : ℕ, 163 ≤ m → (d=m ∨ d=7*m) → Odd d →
    (∀q : ℕ, q.Prime → q∣m → 163≤q ∧ q%3=1) →
    ∀ R : Finset ℕ, (∀r∈R, r.Prime ∧ 23≤r ∧ r∉({5,7,11,17,67,83,331,661}:Finset ℕ)) →
    (∃!t : ℕ, t∈R ∧ 11∣t+1) → (7∣d → 43∈R) → (∑r∈R,(r+1).factorization 3)≤2 →
    (2^d+1)*(∏r∈R,(r+1))=2^(d-8)*297*(∏r∈R,r) → d≤L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 13 (max A B),?_⟩
  intro d lo odd spec T pr eq
  have base := fun r hr => And.intro (pr r hr).1 (pr r hr).2.1
  rcases spectrum lo odd spec pr eq with ⟨small,_⟩|⟨m,mlarge,shape,rough⟩
  · omega
  obtain ⟨root,edge,_,_⟩ := ledger_data (by positivity) base eq
  have seven (h : 7∣d) : 43∈T ∧ 11∈T := by
    have r := root 43 (by decide) (by decide) ((by decide : 43∣2^7+1).trans (odd_seed_dvd odd h))
    exact ⟨r,edge 43 r 11 (by decide) (by decide) (by decide)⟩
  have notBoth (a : 5∈T) (b : 11∈T) : False := by
    have sub : ({5,11}:Finset ℕ)⊆T := Finset.insert_subset a (Finset.singleton_subset_iff.mpr b)
    have cost := price sub (by omega : 6≤d) eq
    norm_num [Finset.prod_insert] at cost
  obtain ⟨no5,no11⟩ := no_seed odd spec
  rcases forced_small lo odd pr eq with five|eleven
  · have n11 := notBoth five
    have dm : d=m := by rcases shape with h|h; exact h; exact (n11 (seven ⟨m,h⟩).2).elim
    obtain ⟨R,prime,supplier,budget,bal⟩ := residual odd pr eq five
      (v:=7) (c:=135) (L:=19) (by decide) (by decide) (by decide) no5 (by decide) (by omega) (by decide)
      (by intro r hr h; rcases h with rfl|rfl; rfl; exact (n11 hr).elim)
      (by intro r _ _ cost; norm_num at cost; omega)
    exact (hA d (dm ▸ mlarge) odd (dm ▸ rough) R prime supplier budget bal).trans (by omega)
  · have n5 : 5∉T := fun h => notBoth h eleven
    have floor (r : ℕ) (hr : r∈T) (ne : r≠11) (_ : 2^8*(r+1)<297*r) : 23≤r := by
      by_contra! bad
      have check : ∀i : Fin 23, i.val.Prime → 3 < i.val → i.val≠11 →
          i.val∈({5,7,13,17,19}:Finset ℕ) := by decide
      have h := check ⟨r,bad⟩ (pr r hr).1 (pr r hr).2.1 ne
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl
      · exact n5 hr
      · exact (pr 7 hr).2.2 (by decide)
      · exact (pr 7 (edge 13 hr 7 (by decide) (by decide) (by decide))).2.2 (by decide)
      · exact (pr 17 hr).2.2 (by decide)
      · exact n5 (edge 19 hr 5 (by decide) (by decide) (by decide))
    obtain ⟨R,prime,supplier,budget,bal⟩ := residual odd pr eq eleven
      (v:=8) (c:=297) (L:=23) (by decide) (by decide) (by decide) no11 (by decide) (by omega) (by decide)
      (by intro r hr h; rcases h with rfl|rfl; exact (n5 hr).elim; rfl) floor
    have h43 (h : 7∣d) : 43∈R := by
      have a : 43∣2^d+1 := (by decide : 43∣2^7+1).trans (odd_seed_dvd odd h)
      have dv : 43∣2^(d-8)*297*(∏r∈R,r) := bal ▸ a.mul_right _
      have cop : Nat.Coprime 43 (2^(d-8)*297) :=
        ((by decide : Nat.Coprime 43 2).pow_right _).mul_right (by decide)
      obtain ⟨r,hr,dr⟩ := (show Nat.Prime 43 by decide).prime.dvd_finsetProd_iff id |>.mp (cop.dvd_of_dvd_mul_left dv)
      exact ((Nat.prime_dvd_prime_iff_eq (by decide) (prime r hr).1).mp dr) ▸ hr
    exact (hB d m mlarge shape odd rough R prime supplier h43 budget bal).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1
