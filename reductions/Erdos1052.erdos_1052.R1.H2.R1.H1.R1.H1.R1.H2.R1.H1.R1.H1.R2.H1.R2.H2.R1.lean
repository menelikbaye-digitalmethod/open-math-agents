import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2

/-! The mandatory five and its supplier in the six-unit balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1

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

lemma plain_leaf {r : ℕ} (no : ∀q : ℕ, q.Prime → q≠2 → ¬q∣r+1) :
    ∃e : ℕ, r+1=2^e := by
  exact ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero r) (p:=2)
    (fun {q} hp hd => by by_contra bad; exact no _ hp bad hd)⟩

lemma pot_four {r : ℕ} (hr : 7<r) : 2/((r:ℚ)-1)≤4/((r:ℚ)+1) := by
  have rq : (7:ℚ)<r := by exact_mod_cast hr
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith


/-- Two generations of prime divisibility at 11 and 23 improve the available reciprocal mass. -/
lemma six_caps (T E : Finset ℕ) (sub : E⊆T) (pr : ∀r∈T, r.Prime ∧ 7<r)
    (child : ∀ i∈T \ E, ∃ r∈T, r∣i+1)
    (unique : ∀ r∈T, ∀ i∈T, ∀ j∈T, r∣i+1 → r∣j+1 → i=j) :
    ∃ w : ℕ→ℚ, (∑ r∈T, 1/((r:ℚ)+1)) ≤ ∑ r∈E,w r ∧
    (∀r∈E, w r≤2/((r:ℚ)-1)) ∧
    w 11≤115/1000 ∧ w 23≤53/1000 ∧ w 47≤28/1000 ∧
    w 53≤30/1000 ∧ w 71≤21/1000 ∧ w 127≤21/2000 := by
  let c := fun r : ℕ => 1/((r:ℚ)+1)
  let base := fun r : ℕ => 2/((r:ℚ)-1)
  let w := fun r : ℕ => if r=11 then (115:ℚ)/1000 else if r=23 then 53/1000
    else if r=43 then 31/1000 else if r=47 then 28/1000 else if r=53 then 30/1000
    else if r=71 then 21/1000 else if r=127 then 21/2000 else if r=137 then 11/1000 else base r
  let S : Finset ℕ := {11,23,43,47,53,71,127,137}
  have small : ∀r∈S, c r≤w r ∧ w r≤base r ∧
      c r + 2/(16*(r:ℚ)-2)≤w r ∧
      ∀k : Fin 16, (r*k.val-1).Prime → 7<r*k.val-1 → c r+w (r*k.val-1)≤w r := by
    intro r hr
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have off {r : ℕ} (h : r∉S) : w r=base r := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    rcases h with ⟨a,b,d,e,f,g,i,j⟩
    simp [w,a,b,d,e,f,g,i,j]
  have bounded {r : ℕ} : w r≤base r := by
    by_cases h : r∈S
    · exact (small r h).2.1
    · rw [off h]
  have step {r i : ℕ} (hr : r∈T) (hi : i∈T) (dv : r∣i+1) : c r+w i≤w r := by
    have rp := (pr r hr).2
    have ip := (pr i hi).2
    have ii : (7:ℚ) < i := by exact_mod_cast ip
    have rr : (7:ℚ)<r := by exact_mod_cast rp
    by_cases h : r∈S
    · obtain ⟨k,eq⟩ := dv
      by_cases short : k<16
      · have f : r*k-1=i := by omega
        have ans := (small r h).2.2.2 ⟨k,short⟩
        simp only [f] at ans
        exact ans (pr i hi).1 ip
      · have lower : 16*r ≤ i+1 := by rw [eq,Nat.mul_comm r k]; exact Nat.mul_le_mul_right r (by omega)
        have L : 16*(r:ℚ) ≤ i+1 := by exact_mod_cast lower
        have delta : base i≤2/(16*(r:ℚ)-2) :=
          (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
        exact (add_le_add le_rfl (bounded.trans delta)).trans (small r h).2.2.1
    · rw [off h]
      have g := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le (pr r hr).1 (by omega)
        (pr i hi).1 (by omega) dv
      have L : 2*(r:ℚ) ≤ i+1 := by exact_mod_cast g
      have a : c r≤1/((r:ℚ)-1) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
      have b : base i≤1/((r:ℚ)-1) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
      exact (add_le_add a (bounded.trans b)).trans_eq (by dsimp [base]; ring)
  refine ⟨w,transport T E sub c w w (fun r hr => ?_) child unique
    (fun r hr i hi dv => by simpa using step hr hi dv), fun _ _ => bounded,?_⟩
  · simp only [ite_self]
    by_cases h : r∈S
    · exact (small r h).1
    · rw [off h]
      have rr : (7:ℚ)<r := by exact_mod_cast (pr r hr).2
      exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  · decide +kernel

set_option maxRecDepth 8000 in
/-- Exact possibilities for a small leaf with a ternary charge. -/
lemma paid_options {r : ℕ} (hr : r.Prime) (lo : 7<r) (hi : r<191)
    (ban : r∉({7,17,67,83,331,661}:Finset ℕ))
    (paid : 3∣r+1) (term : ∀ t : ℕ, t.Prime → 3<t → ¬t∣r+1) :
    r∈({11,23,47,53,71,107}:Finset ℕ) := by
  have table : ∀ u : Fin 191, u.val.Prime → 7<u.val →
      u.val∉({7,17,67,83,331,661}:Finset ℕ) →
      3∣u.val+1 → u.val∈({11,23,47,53,71,107}:Finset ℕ) ∨
      (∃q∈({5,7,11,13,17,19,23,29,31}:Finset ℕ), q.Prime ∧ 3<q ∧ q∣u.val+1) := by decide
  rcases table ⟨r,hi⟩ hr lo ban paid with ok|⟨q,_,pr,large,div⟩
  · exact ok
  · exact (term _ pr large div).elim

lemma forced_five {d : ℕ} {T : Finset ℕ} (lo : 13≤d) (odd : Odd d)
    (pr : ∀r∈T, r.Prime ∧ 3<r ∧ r∉({7,17,67,83,331,661}:Finset ℕ))
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-9)*3^6*(∏r∈T,r)) : 5∈T := by
  classical
  by_contra no
  have base := fun r hr => And.intro (pr r hr).1 (pr r hr).2.1
  obtain ⟨_,edge,unique,ledger⟩ := ledger_data (by positivity) base eq
  have three : 3∣2^d+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have sp := Nat.prime_three.factorization_pos_of_dvd (by positivity : 2^d+1≠0) three
  have budget : (∑r∈T,(r+1).factorization 3)≤5 := by omega
  have nt7 : 7∉T := fun h => (pr 7 h).2.2 (by decide)
  have high (r : ℕ) (hr : r∈T) : 7<r := by
    by_contra! bad
    have tab : ∀i : Fin 8, i.val.Prime → 3 < i.val → i.val=5 ∨ i.val=7 := by decide
    rcases tab ⟨r,by omega⟩ (pr r hr).1 (pr r hr).2.1 with rfl|rfl <;> contradiction
  let E := T.filter (fun r => ¬∃q∈T,q∣r+1)
  have sub : E⊆T := Finset.filter_subset _ _
  have term (r : ℕ) (hr : r∈E) (q : ℕ) (qp : q.Prime) (large : 3<q) (dv : q∣r+1) : False :=
    (Finset.mem_filter.mp hr).2 ⟨q,edge r (sub hr) q qp large dv,dv⟩
  have child : ∀i∈T \ E, ∃q∈T,q∣i+1 := by
    intro i hi
    obtain ⟨ht,he⟩ := Finset.mem_sdiff.mp hi
    by_contra bad
    exact he (Finset.mem_filter.mpr ⟨ht,bad⟩)
  obtain ⟨w,charge,pot,w11,w23,w47,w53,w71,w127⟩ := six_caps T E sub
    (fun r hr => ⟨(pr r hr).1,high r hr⟩) child unique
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
    have small : ∀i : Fin 13, ∀x : ℕ, 7<x → x≠31 → x≠127 → x+1=2^i.val → ¬x.Prime := by
      intro i x hx a b h
      fin_cases i <;> norm_num at h <;> first | omega | (have k := Nat.eq_sub_of_add_eq h; subst x; norm_num)
    exact small ⟨e,bad⟩ r (high r (sub he)) n31 n127 ep (pr r (sub he)).1
  let v := fun r : ℕ => (11/1000:ℚ)*(r+1).factorization 3
  have vb : (∑r∈E,v r)≤55/1000 := by
    have e := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r : ℕ => (r+1).factorization 3) sub (by simp)
    have ei : (∑r∈E,((r+1).factorization 3:ℚ))≤5 := by exact_mod_cast e.trans budget
    simp only [v,←Finset.mul_sum]; linarith
  have indicator (s : ℕ) (c : ℚ) (hc : 0≤c) : (∑r∈E,if r=s then c else 0)≤c := by
    simp only [Finset.sum_ite_eq']; split <;> simp_all
  let extra := fun r : ℕ => (if r=11 then (104:ℚ)/1000 else 0)+(if r=23 then 42/1000 else 0)+
    (if r=47 then 17/1000 else 0)+(if r=31 then 1/15 else 0)+(if r=127 then 21/2000 else 0)
  have extra0 (r : ℕ) : 0≤extra r := by dsimp [extra]; positivity
  have each : ∀r∈E, w r ≤ v r+extra r+tail r := by
    intro r hr
    have mem := sub hr
    have h := high r mem
    have ht : 0≤tail r := by dsimp [tail]; split <;> positivity
    have hv : 0≤v r := by dsimp [v]; positivity
    have hx := extra0 r
    by_cases paid : 3∣r+1
    · have u := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) paid
      have uq : (1:ℚ)≤(r+1).factorization 3 := by exact_mod_cast u
      have vv : 11/1000≤v r := by dsimp [v]; linarith
      by_cases big : 191≤r
      · have rq : (191:ℚ)≤r := by exact_mod_cast big
        have b : 2/((r:ℚ)-1)≤11/1000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        linarith [pot r hr]
      have cases := paid_options (pr r mem).1 h (by omega) (pr r mem).2.2 paid (term r hr)
      simp only [Finset.mem_insert,Finset.mem_singleton] at cases
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
      · norm_num [extra]; linarith
      · norm_num [extra]; linarith
      · norm_num [extra]; linarith
      · have u : 3≤(54:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 54≠0)).mp (by decide)
        have q : (3:ℚ)≤(54:ℕ).factorization 3 := by exact_mod_cast u
        have vq : 33/1000≤v 53 := by change _ ≤ (11/1000:ℚ)*((54:ℕ).factorization 3:ℚ); linarith
        linarith
      · have u : 2≤(72:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 72≠0)).mp (by decide)
        have q : (2:ℚ)≤(72:ℕ).factorization 3 := by exact_mod_cast u
        have vq : 22/1000≤v 71 := by change _ ≤ (11/1000:ℚ)*((72:ℕ).factorization 3:ℚ); linarith
        linarith
      · have u : 3≤(108:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 108≠0)).mp (by decide)
        have q : (3:ℚ)≤(108:ℕ).factorization 3 := by exact_mod_cast u
        have vq : 33/1000≤v 107 := by change _ ≤ (11/1000:ℚ)*((108:ℕ).factorization 3:ℚ); linarith
        have z := pot 107 hr
        norm_num at z
        linarith
    · by_cases a : r=31
      · subst r; have b := pot 31 hr; norm_num [extra] at b ⊢; linarith
      by_cases b : r=127
      · subst r; norm_num [extra]; linarith
      have he : r∈H := Finset.mem_filter.mpr ⟨hr,paid,a,b⟩
      have t : tail r=4/((r:ℚ)+1) := if_pos he
      linarith [(pot r hr).trans (pot_four h)]
  have total := Finset.sum_le_sum each
  simp only [extra,Finset.sum_add_distrib] at total
  have bound : (∑r∈T,1/((r:ℚ)+1))<297/1000 := by
    linarith [indicator 11 (104/1000) (by norm_num),indicator 23 (42/1000) (by norm_num),
      indicator 47 (17/1000) (by norm_num),indicator 31 (1/15) (by norm_num),
      indicator 127 (21/2000) (by norm_num)]
  have low := (ratios (by omega : 9≤d) (by decide) eq).1
  have big : (8192:ℚ)≤2^d := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) lo)
  have loss : (512:ℚ)*(2^d+1)/(729*2^d)<703/1000 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  norm_num at low bound
  linarith

/-- Divisibility closure of the seed already contains every possible completion.
A largest missing prime would need a strictly larger missing supplier. -/
lemma least_support {D k b : ℕ} {T U : Finset ℕ} (pr : ∀r∈T, r.Prime ∧ 3<r)
    (eq : D*(∏r∈T,(r+1))=2^k*3^b*(∏r∈T,r))
    (root : ∀r : ℕ, r.Prime → 3<r → r∣D → r∈U)
    (edge : ∀q∈U, ∀r : ℕ, r.Prime → 3<r → r∣q+1 → r∈U) : T⊆U := by
  classical
  intro x hx
  by_contra miss
  let F := T \ U
  have ne : F.Nonempty := ⟨x,Finset.mem_sdiff.mpr ⟨hx,miss⟩⟩
  let r := F.max' ne
  have mem := Finset.mem_sdiff.mp (F.max'_mem ne)
  change r∈T ∧ r∉U at mem
  have rp := (pr r mem.1).1
  have large := (pr r mem.1).2
  have dv : r∣D*(∏q∈T,(q+1)) := by
    rw [eq]
    exact (Finset.dvd_prod_of_mem id mem.1).mul_left _
  rcases rp.dvd_mul.mp dv with dh|dh
  · exact mem.2 (root r rp large dh)
  obtain ⟨s,hs,ds⟩ := (rp.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp dh
  have notin : s∉U := fun h => mem.2 (edge s h r rp large ds)
  have le := F.le_max' s (Finset.mem_sdiff.mpr ⟨hs,notin⟩)
  change s≤r at le
  have grow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le rp (by omega)
    (pr s hs).1 (by have := (pr s hs).2; omega) ds
  omega

/-- At a fixed positive seed the support is independent of the two exponents. -/
lemma fixed_support {D k b j a : ℕ} {T U : Finset ℕ} (nz : D≠0)
    (pr : ∀r∈T, r.Prime ∧ 3<r) (pu : ∀r∈U, r.Prime ∧ 3<r)
    (eq : D*(∏r∈T,(r+1))=2^k*3^b*(∏r∈T,r))
    (eu : D*(∏r∈U,(r+1))=2^j*3^a*(∏r∈U,r)) : T=U := by
  obtain ⟨rt,et,_,_⟩ := ledger_data nz pr eq
  obtain ⟨ru,eu',_,_⟩ := ledger_data nz pu eu
  exact Finset.Subset.antisymm (least_support pr eq ru eu') (least_support pu eu rt et)

/-- Index thirteen completes only at the four-unit normalization. -/
lemma exclude_thirteen {T : Finset ℕ} (pr : ∀r∈T,r.Prime ∧ 3<r)
    (eq : (2^13+1)*(∏r∈T,(r+1))=2^(13-9)*3^6*(∏r∈T,r)) : False := by
  let U : Finset ℕ := {5,19,683,2731}
  have pu : ∀r∈U,r.Prime ∧ 3<r := by
    intro r hr
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> norm_num
  have eu : (2^13+1)*(∏r∈U,(r+1))=2^7*3^4*(∏r∈U,r) := by norm_num [U,Finset.prod_insert]
  have h := fixed_support (by decide) pr pu eq eu
  rw [h] at eq
  norm_num [U,Finset.prod_insert] at eq

/-- A source for prime a has an even quotient in its successor. -/
lemma even_supplier {a t : ℕ} (ap : a.Prime) (al : 3<a) (tp : t.Prime) (tl : 3<t)
    (dv : a∣t+1) : ∃u : ℕ, 0<u ∧ t+1=2*a*u := by
  obtain ⟨j,eq⟩ := dv
  have odd := tp.odd_of_ne_two (by omega)
  have even : Even (a*j) := eq ▸ (by obtain ⟨k,hk⟩ := odd; exact ⟨k+1,by omega⟩ : Even (t+1))
  obtain ⟨u,hu⟩ := (Nat.even_mul.mp even).resolve_left (by rintro ⟨v,hv⟩; obtain ⟨k,hk⟩ := ap.odd_of_ne_two (by omega); omega)
  refine ⟨u,?_,by rw [eq,hu]; ring⟩
  by_contra! z
  have : u=0 := by omega
  simp [this] at hu
  simp [hu] at eq

/-- Remove one additional supplier and transfer its odd prime and one factor of two. -/
lemma strip_supplier {D A C n a t u : ℕ} {R : Finset ℕ} (ht : t∈R)
    (shape : t+1=2*a*u) (nz : 0<a) (pos : 0<n)
    (eq : D*A*(∏r∈R,(r+1))=2^n*(a*C)*(∏r∈R,r)) :
    D*A*u*(∏r∈R.erase t,(r+1))=2^(n-1)*C*t*(∏r∈R.erase t,r) := by
  classical
  have power : 2^n=2^(n-1)*2 := by rw [←pow_succ]; congr 1; omega
  rw [← Finset.mul_prod_erase _ _ ht,← Finset.mul_prod_erase R (fun r : ℕ => r) ht,shape,power] at eq
  apply Nat.eq_of_mul_eq_mul_left (show 0<2*a by omega)
  linear_combination eq

lemma periods {d q k : ℕ} (period : (2:ZMod q)^k=1) :
    (2:ZMod q)^d=2^(d%k) := by
  calc
    (2:ZMod q)^d = 2^(d%k+k*(d/k)) := congrArg (fun t : ℕ => (2:ZMod q)^t) (Nat.mod_add_div d k).symm
    _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]

lemma five_free {d : ℕ} (odd : Odd d) : ¬5∣2^d+1 := by
  intro h
  have a := (ZMod.natCast_eq_zero_iff _ 5).mpr h
  push_cast at a
  rw [periods (k:=4) (by decide)] at a
  have tab : ∀i : Fin 4, (2:ZMod 5)^i.val+1=0 → i.val=2 := by decide
  have v := tab ⟨d%4,Nat.mod_lt _ (by decide)⟩ a
  obtain ⟨u,hu⟩ := odd
  change d%4=2 at v
  omega

/-- When three does not divide the odd index the seed uses exactly one ternary unit. -/
lemma seed_depth_one {d : ℕ} (odd : Odd d) (nd : ¬3∣d) : (2^d+1).factorization 3=1 := by
  have three : 3∣2^d+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have pos := Nat.prime_three.factorization_pos_of_dvd (by positivity : 2^d+1≠0) three
  by_contra bad
  have two : 2≤(2^d+1).factorization 3 := by omega
  have nine : 9∣2^d+1 := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : 2^d+1≠0)).mpr two
  have a := (ZMod.natCast_eq_zero_iff _ 9).mpr nine
  push_cast at a
  rw [periods (k:=6) (by decide)] at a
  have tab : ∀i : Fin 6, (2:ZMod 9)^i.val+1=0 → i.val=3 := by decide
  have v := tab ⟨d%6,Nat.mod_lt _ (by decide)⟩ a
  change d%6=3 at v
  exact nd (by omega)

/-- Strip five and identify its only supplier, leaving exactly four ternary units. -/
lemma first_strip {d : ℕ} {T : Finset ℕ} (lo : 13≤d) (odd : Odd d) (nd : ¬3∣d)
    (pr : ∀r∈T, r.Prime ∧ 3<r ∧ r∉({7,17,67,83,331,661}:Finset ℕ))
    (eq : (2^d+1)*(∏r∈T,(r+1))=2^(d-9)*3^6*(∏r∈T,r)) (five : 5∈T) :
    ∃ (R : Finset ℕ) (t : ℕ), R=T.erase 5 ∧ (∀r∈R, r.Prime ∧ 11≤r ∧ r∉({7,17,67,83,331,661}:Finset ℕ)) ∧
      t∈R ∧ 5∣t+1 ∧ (∀s∈R,s≠t → ¬5∣s+1) ∧ (∑r∈R,(r+1).factorization 3)=4 ∧
      (2^d+1)*(∏r∈R,(r+1))=2^(d-10)*1215*(∏r∈R,r) := by
  classical
  let R := T.erase 5
  have sub : ({5}:Finset ℕ)⊆T := Finset.singleton_subset_iff.mpr five
  have bal : (2^d+1)*(∏r∈R,(r+1))=2^(d-10)*1215*(∏r∈R,r) := by
    simpa [R,Finset.sdiff_singleton_eq_erase] using peel sub (by decide : 9≤10) (by omega : 10≤d)
      (c:=1215) (by norm_num) eq
  have base := fun r hr => And.intro (pr r hr).1 (pr r hr).2.1
  obtain ⟨_,_,unique,ledger⟩ := ledger_data (by positivity) base eq
  have h : 5∣(2^d+1)*(∏r∈R,(r+1)) := by rw [bal]; exact ((by decide : 5∣1215).mul_left _).mul_right _
  obtain ⟨t,ht,dt⟩ := (show Nat.Prime 5 by decide).prime.dvd_finsetProd_iff (fun r : ℕ => r+1) |>.mp
    ((show Nat.Prime 5 by decide).dvd_mul.mp h |>.resolve_left (five_free odd))
  have sp := seed_depth_one odd nd
  have ac : (5+1:ℕ).factorization 3=1 := by
    change (2*3:ℕ).factorization 3=1
    rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,Nat.prime_three.factorization,
      Nat.prime_two.factorization]
    norm_num [Finsupp.single_apply]
  have rem := Finset.sum_erase_add (f:=fun r : ℕ => (r+1).factorization 3) T five
  refine ⟨R,t,rfl,?_,ht,dt,fun s hs ne ds => ne (unique 5 five s (Finset.mem_erase.mp hs).2 t
    (Finset.mem_erase.mp ht).2 ds dt),by dsimp [R]; omega,bal⟩
  intro r hr
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
  have pp := pr r mem
  refine ⟨pp.1,?_,pp.2.2⟩
  by_contra! bad
  have tab : ∀i : Fin 11, i.val.Prime → 3 < i.val → i.val=5 ∨ i.val=7 := by decide
  rcases tab ⟨r,bad⟩ pp.1 pp.2.1 with rfl|rfl
  · contradiction
  · exact pp.2.2 (by decide)

/-- The supplier of five divides the binary seed. Both primes have been canceled. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ d t u M : ℕ, 19≤d → Odd d → (∀q : ℕ, q.Prime → q∣d → q%3=1) →
    t.Prime → 19≤t → 0<u → t+1=10*u → 2^d+1=t*M →
    ∀ U : Finset ℕ, (∀r∈U, r.Prime ∧ 11≤r ∧ r∉({7,17,67,83,331,661}:Finset ℕ) ∧ r≠t ∧ ¬5∣r+1) →
    (t+1).factorization 3+(∑r∈U,(r+1).factorization 3)=4 →
    M*u*(∏r∈U,(r+1))=2^(d-11)*243*(∏r∈U,r) → d≤L

/-- A second support prime supplies the first. All three vertices have been removed. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ d t u s z : ℕ, 19≤d → Odd d → (∀q : ℕ, q.Prime → q∣d → q%3=1) →
    t.Prime → 19≤t → 0<u → t+1=10*u → ¬t∣2^d+1 →
    s.Prime → s∉({7,17,67,83,331,661}:Finset ℕ) → 0<z → s+1=2*t*z → ¬5∣s+1 →
    ∀ V : Finset ℕ, (∀r∈V, r.Prime ∧ 11≤r ∧ r∉({7,17,67,83,331,661}:Finset ℕ) ∧
      r≠t ∧ r≠s ∧ ¬5∣r+1 ∧ ¬t∣r+1) →
    (s+1).factorization 3+(t+1).factorization 3+(∑r∈V,(r+1).factorization 3)=4 →
    (2^d+1)*u*z*(∏r∈V,(r+1))=2^(d-12)*243*s*(∏r∈V,r) → d≤L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro d lo odd spec T pr eq
  have orig := fun r hr => And.intro (pr r hr).1 (pr r hr).2.1
  have d13 : d≠13 := by rintro rfl; exact exclude_thirteen orig eq
  have d15 : d≠15 := by rintro rfl; have := spec 3 (by decide) (by decide); omega
  have d17 : d≠17 := by rintro rfl; have := spec 17 (by decide) (by decide); omega
  have big : 19≤d := by obtain ⟨k,h⟩ := odd; omega
  have nd : ¬3∣d := fun h => by have := spec 3 (by decide) h; omega
  obtain ⟨R,t,ident,rp,ht,dt,only5,budget,bal⟩ := first_strip lo odd nd pr eq (forced_five lo odd pr eq)
  have tp := (rp t ht).1
  have tl := (rp t ht).2.1
  obtain ⟨u,up,shape⟩ := even_supplier (a:=5) (by decide) (by decide) tp (by omega) dt
  change t+1=10*u at shape
  have t19 : 19≤t := by omega
  let U := R.erase t
  have bu : (2^d+1)*u*(∏r∈U,(r+1))=2^(d-11)*243*t*(∏r∈U,r) := by
    have x := strip_supplier (D:=2^d+1) (A:=1) (a:=5) (C:=243) ht shape (by decide)
      (show 0<d-10 by omega) (by simpa only [mul_one] using bal)
    simpa only [mul_one,show d-10-1=d-11 by omega] using x
  have Ur (r : ℕ) (hr : r∈U) := Finset.mem_erase.mp hr
  have pu : ∀r∈U, r.Prime ∧ 11≤r ∧ r∉({7,17,67,83,331,661}:Finset ℕ) ∧ r≠t ∧ ¬5∣r+1 := by
    intro r hr
    obtain ⟨ne,mem⟩ := Ur r hr
    exact ⟨(rp r mem).1,(rp r mem).2.1,(rp r mem).2.2,ne,only5 r mem ne⟩
  have sumU := Finset.sum_erase_add (f:=fun r : ℕ => (r+1).factorization 3) R ht
  have budU : (t+1).factorization 3+(∑r∈U,(r+1).factorization 3)=4 := by dsimp [U]; omega
  by_cases seed : t∣2^d+1
  · obtain ⟨M,em⟩ := seed
    have emul : M*u*(∏r∈U,(r+1))=2^(d-11)*243*(∏r∈U,r) := by
      rw [em] at bu
      apply Nat.eq_of_mul_eq_mul_left tp.pos
      linear_combination bu
    exact (hA d t u M big odd spec tp t19 up shape em U pu budU emul).trans (le_max_left _ _)
  · have dv : t∣(2^d+1)*u*(∏r∈U,(r+1)) := by rw [bu]; exact (dvd_mul_left _ _).mul_right _
    have small : ¬t∣u := fun h => by have := Nat.le_of_dvd up h; omega
    have prod := (tp.dvd_mul.mp dv).resolve_left (fun h => (tp.dvd_mul.mp h).elim seed small)
    obtain ⟨s,hs,ds⟩ := (tp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp prod
    have ps := pu s hs
    obtain ⟨z,zp,sz⟩ := even_supplier tp (by omega) ps.1 (by have := ps.2.1; omega) ds
    let V := U.erase s
    have bv : (2^d+1)*u*z*(∏r∈V,(r+1))=2^(d-12)*243*s*(∏r∈V,r) := by
      have x := strip_supplier (D:=2^d+1) (A:=u) (a:=t) (C:=243) hs sz tp.pos
        (show 0<d-11 by omega) (by simpa only [mul_left_comm,mul_assoc,mul_comm] using bu)
      simpa only [show d-11-1=d-12 by omega] using x
    have sumV := Finset.sum_erase_add (f:=fun r : ℕ => (r+1).factorization 3) U hs
    have budgetV : (s+1).factorization 3+(t+1).factorization 3+(∑r∈V,(r+1).factorization 3)=4 := by
      dsimp only [V]; omega
    obtain ⟨_,_,unique,_⟩ := ledger_data (by positivity) orig eq
    apply (hB d t u s z big odd spec tp t19 up shape seed ps.1 ps.2.2.1 zp sz ps.2.2.2.2 V
      (fun r hr => ?_) budgetV bv).trans (le_max_right _ _)
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
    have x := pu r mem
    refine ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,ne,x.2.2.2.2,?_⟩
    intro supply
    have sub : R⊆T := by rw [ident]; exact Finset.erase_subset _ _
    exact ne (unique t (sub ht) r (sub (Ur r mem).2) s (sub (Ur s hs).2) supply ds)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1
