import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1

/-! A finite least repeated prime and the tail of the odd cubic 223 supplier. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H1
-- Credit: @RubberDuckDebug316
-- uses note #265131
-- The three residue lemmas are due to @jaredwilder (checkpoint #265131).
-- The product comparison follows the Graham argument in the merged split223 proof
-- by @cole-dexter. Parent #47850 supplies the cubic divisibility.

namespace OMA.Supplier223

private theorem sum_le_expansion {ι : Type*} (S : Finset ι) (x : ι → ℚ)
    (hx : ∀ i∈S,0≤x i) : 1+(∑ i∈S,x i) ≤ ∏ i∈S,(1+x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have xa := hx a (Finset.mem_insert_self a s)
    have low (i : ι) (hi : i∈s) : 0≤x i := hx i (Finset.mem_insert_of_mem hi)
    have sh := Finset.sum_nonneg low
    have add := ih low
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    nlinarith [mul_nonneg xa sh,mul_le_mul_of_nonneg_left add (by linarith : 0≤1+x a)]

/-- The finite product comparison in the predecessor's digit-free Graham tail estimate. -/
private theorem concentration {ι : Type*} (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i∈s,0≤x i) : (1-∑ i∈s,x i)*∏ i∈s,(1+x i)≤1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    have xa := hx a (Finset.mem_insert_self a s)
    have lower (i : ι) (hi : i∈s) : 0≤x i := hx i (Finset.mem_insert_of_mem hi)
    have prev := ih lower
    have xp : 0≤∏ i∈s,(1+x i) := Finset.prod_nonneg fun i hi => by linarith [lower i hi]
    have xs := Finset.sum_nonneg lower
    nlinarith [mul_nonneg (mul_nonneg xa (add_nonneg xs xa)) xp]

theorem kernel_reciprocal_budget {S : Finset ℕ} (adm : ∀ z∈S,S.card+3≤z)
    (thin : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097) :
    ((S.card:ℚ)+3)*(∑ z∈S,1/(z:ℚ))≤4/2097 := by
  have ss : 0≤(S.card:ℚ) := by positivity
  let x := fun z : ℕ => ((S.card:ℚ)+3)*(1/(z:ℚ))
  have hx (z : ℕ) (_ : z∈S) : 0≤x z := by dsimp [x]; positivity
  have row (z : ℕ) (hz : z∈S) : 1+x z≤((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)) := by
    have a : (S.card:ℚ)+3≤z := by exact_mod_cast adm z hz
    have den : 0<(z:ℚ)-2-(S.card:ℚ) := by linarith
    have zp : (0:ℚ)<z := by linarith
    rw [le_div_iff₀ den]
    dsimp [x]
    field_simp [zp.ne']
    nlinarith [sq_nonneg (S.card:ℚ)]
  have prod := Finset.prod_le_prod (s:=S) (f:=fun z => 1+x z) (fun z hz => by linarith [hx z hz]) row
  have budget := (sum_le_expansion S x hx).trans (prod.trans thin)
  dsimp only [x] at budget
  rw [←Finset.mul_sum] at budget
  linarith

theorem excess_reciprocal {S : Finset ℕ} {T : ℕ} (tp : 0<T)
    (heavy : (1:ℚ)+1/T<∏ z∈S,(1+5/(z:ℚ))) :
    1<5*((T:ℚ)+1)*(∑ z∈S,1/(z:ℚ)) := by
  let Y := ∏ z∈S,(1+5/(z:ℚ))
  let W := ∑ z∈S,1/(z:ℚ)
  have fan := concentration S (fun z : ℕ => (5:ℚ)/z) (fun _ _ => by positivity)
  have e : (∑ z∈S,(5:ℚ)/z)=5*∑ z∈S,1/(z:ℚ) := by simp [Finset.mul_sum,div_eq_mul_inv]
  rw [e] at fan
  change (1-5*W)*Y≤1 at fan
  change 1<5*((T:ℚ)+1)*W
  have tpos : (0:ℚ)<T := by exact_mod_cast tp
  have rearr : ((T:ℚ)+1)/(T:ℚ)=1+1/(T:ℚ) := by field_simp
  have rel : (T:ℚ)+1<Y*T := (div_lt_iff₀ tpos).mp (rearr ▸ heavy)
  have y0 : 0≤Y := Finset.prod_nonneg fun _ _ => by positivity
  by_contra! h
  have fac : (T:ℚ)≤((T:ℚ)+1)*(1-5*W) := by nlinarith
  nlinarith only [rel,mul_le_mul_of_nonneg_right fac y0,
    mul_le_mul_of_nonneg_left fan (by linarith : 0≤(T:ℚ)+1)]

theorem high_concentration {S : Finset ℕ}
    (heavy : (5001:ℚ)/5000<∏ z∈S,(1+5/(z:ℚ))) : (1:ℚ)/25005<∑ z∈S,1/(z:ℚ) := by
  have h := excess_reciprocal (S:=S) (T:=5000) (by decide) (by norm_num; exact heavy)
  norm_num at h
  simp only [one_div]
  linarith

theorem adjustable_anchor {S : Finset ℕ} {T : ℕ} (tp : 0<T) (adm : ∀ z∈S,S.card+3≤z)
    (thin : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (heavy : (1:ℚ)+1/T<∏ z∈S,(1+5/(z:ℚ))) :
    2097*(S.card+3)<20*(T+1) ∧ ∃ z∈S,z<100*(T+1)^2 := by
  let W := ∑ z∈S,1/(z:ℚ)
  have lower : 1<5*((T:ℚ)+1)*W := excess_reciprocal tp heavy
  have upper : ((S.card:ℚ)+3)*W≤4/2097 := kernel_reciprocal_budget adm thin
  have s0 : 0<(S.card:ℚ)+3 := by positivity
  have t0 : 0≤5*((T:ℚ)+1) := by positivity
  have hsharp : (2097:ℚ)*(S.card+3)<20*(T+1) := by
    nlinarith only [mul_lt_mul_of_pos_right lower s0,mul_le_mul_of_nonneg_left upper t0]
  have sharp : 2097*(S.card+3)<20*(T+1) := by exact_mod_cast hsharp
  refine ⟨sharp,?_⟩
  by_contra! big
  let R : ℚ := 100*((T:ℚ)+1)^2
  have rp : 0<R := by dsimp [R]; positivity
  have each (z : ℕ) (hz : z∈S) : (1:ℚ)/z≤1/R := by
    apply one_div_le_one_div_of_le rp
    dsimp [R]
    exact_mod_cast big z hz
  have ub := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul] at ub
  change W≤(S.card:ℚ)*(1/R) at ub
  have ub' : W*R≤(S.card:ℚ) := (le_div_iff₀ rp).mp (by simpa [div_eq_mul_inv] using ub)
  have card : (S.card:ℚ)≤20*((T:ℚ)+1) := by
    have h0 : 0≤(S.card:ℚ) := by positivity
    linarith
  have z := ub'.trans card
  dsimp only [R] at z
  have tpos : 0<20*((T:ℚ)+1) := by positivity
  nlinarith only [mul_lt_mul_of_pos_right lower tpos,z]

theorem high_finite_anchor {S : Finset ℕ} (adm : ∀ z∈S,S.card+3≤z)
    (thin : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (heavy : (5001:ℚ)/5000<∏ z∈S,(1+5/(z:ℚ))) :
    S.card≤44 ∧ ∃ z∈S,z<1100220 := by
  have lower := high_concentration heavy
  have upper := kernel_reciprocal_budget adm thin
  have nonneg : 0≤∑ z∈S,1/(z:ℚ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have cards : S.card≤44 := by
    by_contra! h
    have h45 : (45:ℚ)≤S.card := by exact_mod_cast h
    have v := mul_le_mul_of_nonneg_right (by linarith : (48:ℚ)≤(S.card:ℚ)+3) nonneg
    linarith
  refine ⟨cards,?_⟩
  by_contra! large
  have each (z : ℕ) (hz : z∈S) : (1:ℚ)/z≤1/1100220 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large z hz)
  have bound := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  have capped : (S.card:ℚ)≤44 := by exact_mod_cast cards
  linarith

theorem adjustable_floor {S : Finset ℕ} {T : ℕ} (tp : 0<T) (adm : ∀ z∈S,S.card+3≤z)
    (light : (∏ z∈S,(1+5/(z:ℚ)))≤1+1/T) {z : ℕ} (hz : z∈S) : 5*T≤z := by
  have h1 : (1:ℚ)+5/z≤∏ r∈S,(1+5/(r:ℚ)) := by
    have sub : ({z}:Finset ℕ)⊆S := Finset.singleton_subset_iff.mpr hz
    simpa only [Finset.prod_singleton] using Finset.prod_le_prod_of_subset_of_one_le
      (f:=fun r : ℕ => (1:ℚ)+5/r) sub (fun _ _ => by positivity)
      (fun r _ _ => le_add_of_nonneg_right (by positivity))
  have pos : (0:ℚ)<z := by exact_mod_cast (by have := adm z hz; omega : 0<z)
  have tpos : (0:ℚ)<T := by exact_mod_cast tp
  have v : (5:ℚ)/z≤1/T := by linarith [h1.trans light]
  rw [div_le_div_iff₀ pos tpos,one_mul] at v
  exact_mod_cast v

theorem low_prime_floor {S : Finset ℕ} (adm : ∀ z∈S,S.card+3≤z)
    (light : (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000) {z : ℕ} (hz : z∈S) : 25000≤z :=
  adjustable_floor (T:=5000) (by decide) adm (by norm_num; exact light) hz

theorem least_anchor_bound {S : Finset ℕ} {T r : ℕ} (tp : 0<T)
    (adm : ∀ z∈S,S.card+3≤z)
    (thin : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))≤2101/2097)
    (heavy : (1:ℚ)+1/T<∏ z∈S,(1+5/(z:ℚ))) (hr : r∈S) (least : ∀ z∈S,r≤z) :
    r<5*(T+1)*S.card ∧ 2097*r<100*(T+1)^2 := by
  let W := ∑ z∈S,1/(z:ℚ)
  have rp : (0:ℚ)<r := by exact_mod_cast (by have := adm r hr; omega : 0<r)
  have rows (z : ℕ) (hz : z∈S) : (1:ℚ)/z≤1/r :=
    one_div_le_one_div_of_le rp (by exact_mod_cast least z hz)
  have bound := Finset.sum_le_sum rows
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  have wr : W*r≤(S.card:ℚ) := (le_div_iff₀ rp).mp (by simpa [W,div_eq_mul_inv] using bound)
  have lower : 1<5*((T:ℚ)+1)*W := excess_reciprocal tp heavy
  have tpos : 0<5*((T:ℚ)+1) := by positivity
  have hmid : (r:ℚ)<5*((T:ℚ)+1)*S.card := by
    nlinarith only [mul_lt_mul_of_pos_right lower rp,mul_le_mul_of_nonneg_left wr tpos.le]
  have hcard : (2097:ℚ)*(S.card+3)<20*(T+1) := by exact_mod_cast (adjustable_anchor tp adm thin heavy).1
  have end' : 2097*(r:ℚ)<100*((T:ℚ)+1)^2 := by
    nlinarith only [mul_lt_mul_of_pos_right hcard tpos,hmid,tpos]
  exact ⟨by exact_mod_cast hmid,by exact_mod_cast end'⟩

/- The next three lemmas are from the public proof at checkpoint 265131. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma root223 : ∀ x : ZMod 223,
    x^3 = -1 → x ≠ -1 → x=40 ∨ x=184 := by
  decide

lemma odd_quotient_three {e m : ℕ} (he : Odd e) (heq : e=3*m) : Odd m := by
  rcases he with ⟨k,hk⟩
  refine ⟨m/2, ?_⟩
  omega

lemma residue223 {p e : ℕ} (heodd : Odd e) (hthree : 3 ∣ e) (h37 : ¬ 37 ∣ e)
    (h223 : 223 ∣ p^e+1) (hnot : ¬223 ∣ p+1) :
    p%223 = 40 ∨ p%223 = 184 := by
  have : Fact (Nat.Prime 223) := ⟨by norm_num⟩
  let x : ZMod 223 := p
  have hz : (x:ZMod 223)^e = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff (p^e+1) 223).mpr h223
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hnonzero : e ≠ 0 := by
    intro he0
    subst e
    exact h37 (dvd_zero 37)
  have hnx : x ≠ 0 := by
    intro hh
    rw [hh,zero_pow hnonzero] at hz
    exact (by norm_num : (0:ZMod 223) ≠ -1) hz
  have h222 : x^222=1 := by simpa using ZMod.pow_card_sub_one_eq_one hnx
  have h2e : x^(2*e)=1 := by
    rw [mul_comm 2 e,pow_mul,hz]
    norm_num
  have hd222 := orderOf_dvd_of_pow_eq_one h222
  have hd2e := orderOf_dvd_of_pow_eq_one h2e
  have h37prime : Nat.Prime 37 := by norm_num
  have hd37 : ¬37∣orderOf x := by
    intro hd
    have h37m : 37∣2*e := hd.trans hd2e
    rcases h37prime.dvd_mul.mp h37m with h|h
    · norm_num at h
    · exact h37 h
  have hc : (orderOf x).Coprime 37 :=
    (h37prime.coprime_iff_not_dvd.mpr hd37).symm
  have hd6 : orderOf x ∣ 6 := by
    apply hc.dvd_of_dvd_mul_right
    convert hd222 using 1
  have hx6 : x^6 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd6
  obtain ⟨m,hm⟩ := hthree
  have hme : e=3*m := hm
  have hmo : Odd m := odd_quotient_three heodd hme
  have hy2 : (x^3)^2=1 := by simpa [←pow_mul] using hx6
  have hym : (x^3)^m = -1 := by
    rw [←pow_mul,←hme]
    exact hz
  obtain ⟨k,hk⟩ := hmo
  have hy : (x^3)^m=x^3 := by
    rw [hk,pow_add,pow_mul,hy2]
    simp
  have hx3 : x^3=-1 := by rw [←hy]; exact hym
  have hnotx : x≠-1 := by
    intro heq
    have hh : ((p+1:ℕ):ZMod 223)=0 := by
      simp only [Nat.cast_add, Nat.cast_one]
      change x+1=0
      rw [heq]
      simp
    exact hnot ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  rcases root223 x hx3 hnotx with h40|h184
  · left
    have heq : p ≡ 40 [MOD 223] :=
      (ZMod.natCast_eq_natCast_iff p 40 223).mp (by simpa [x] using h40)
    simpa [Nat.ModEq] using heq
  · right
    have heq : p ≡ 184 [MOD 223] :=
      (ZMod.natCast_eq_natCast_iff p 184 223).mp (by simpa [x] using h184)
    simpa [Nat.ModEq] using heq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem screened_residues {p : ℕ} (pp : p.Prime) (pl : 2100≤p) (pm : p%3=1)
    (res : p%223=40 ∨ p%223=184)
    (clear : ∀ q∈([3, 5, 7, 11, 13, 17, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 181, 557] : List ℕ), ¬q∣p^3+1) :
    p=19441 ∨ 139861≤p := by
  by_contra! neg
  obtain ⟨ne,lt⟩ := neg
  let witnesses : List ℕ := [
      0, 0, 0, 0, 11, 5, 5, 7, 13, 7, 7, 5, 2, 17, 7, 11, 5, 7, 43, 41, 13, 5, 2, 7, 7, 83, 5, 73,
      7, 0, 7, 5, 89, 13, 13, 7, 5, 7, 7, 47, 73, 5, 7, 13, 7, 7, 5, 13, 11, 7, 107, 5, 7, 7, 59, 5,
      5, 61, 7, 7, 13, 5, 2, 7, 17, 7, 5, 109, 2, 13, 7, 5, 7, 7, 61, 5, 5, 7, 97, 7, 7, 5, 13, 23,
      7, 13, 5, 7, 2, 37, 43, 5, 11, 7, 7, 13, 5, 11, 7, 13, 7, 5, 43, 11, 43, 7, 5, 7, 7, 7, 29, 5,
      7, 59, 7, 7, 5, 79, 61, 7, 79, 5, 7, 41, 13, 11, 5, 79, 7, 7, 2, 5, 17, 7, 13, 7, 5, 13, 13, 29,
      7, 5, 7, 7, 67, 43, 5, 7, 2, 7, 7, 5, 23, 97, 7, 5, 5, 7, 11, 37, 13, 5, 181, 7, 7, 5, 5, 73,
      7, 11, 7, 5, 59, 13, 2, 7, 5, 7, 7, 61, 11, 5, 7, 17, 7, 7, 5, 139, 43, 7, 13, 5, 7, 37, 181, 5,
      5, 29, 7, 7, 17, 5, 11, 7, 2, 7, 5, 7, 109, 0, 0, 0, 0, 137, 37, 5, 7, 61, 7, 7, 5, 23, 43, 7,
      2, 5, 7, 7, 2, 13, 5, 11, 7, 7, 61, 5, 2, 7, 73, 7, 5, 7, 11, 113, 7, 5, 7, 7, 29, 5, 5, 7,
      2, 7, 7, 5, 83, 181, 7, 13, 5, 7, 41, 43, 11, 5, 2, 7, 7, 5, 5, 13, 7, 557, 7, 5, 101, 29, 61, 7,
      5, 7, 7, 97, 13, 5, 7, 17, 7, 7, 5, 11, 2, 7, 13, 5, 7, 11, 13, 5, 5, 17, 7, 7, 59, 5, 29, 7,
      11, 7, 5, 13, 53, 23, 7, 5, 7, 7, 17, 11, 5, 7, 2, 7, 7, 5, 107, 67, 7, 5, 5, 7, 2, 13, 71, 5,
      13, 7, 7, 61, 5, 11, 7, 109, 7, 5, 13, 47, 2, 7, 5, 7, 7, 79, 2, 5, 7, 11, 7, 7, 5, 103, 13, 7,
      29, 5, 7, 7, 2, 17, 5, 73, 7, 7, 11, 5, 13, 7, 2, 7, 5, 103, 23, 149, 7, 5, 7, 7, 13, 13, 5, 7,
      37, 7, 7, 5, 11, 109, 7, 37, 5, 7, 13, 17, 2, 5, 2, 7, 7, 5, 5, 13, 7, 73, 7, 5, 2, 61, 11, 0]
  have tbl : ∀ i : Fin 420,
      let v := 669*(i.val%210)+(if i.val<210 then 40 else 184)
      let w := witnesses[i.val]?.getD 0
      v<2100 ∨ 139861≤v ∨ v=19441 ∨ (1<w ∧ w<v ∧ w∣v) ∨
        (w∈([3, 5, 7, 11, 13, 17, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 181, 557] : List ℕ) ∧ w∣v^3+1) := by decide
  have representation : p=669*(p/669)+40 ∨ p=669*(p/669)+184 := by
    rcases res with h|h <;> omega
  let i : Fin 420 := ⟨if p%223=40 then p/669 else p/669+210,by split <;> omega⟩
  have value : 669*(i.val%210)+(if i.val<210 then 40 else 184)=p := by
    dsimp [i]
    split_ifs <;> omega
  have row := tbl i
  dsimp only at row
  rw [value] at row
  rcases row with a|a|a|⟨w1,wp,wd⟩|⟨wq,wd⟩
  · omega
  · omega
  · exact ne a
  · rcases (Nat.dvd_prime pp).mp wd with h|h <;> omega
  · exact clear _ wq wd

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem shift_to_n {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hq : q.Prime) (odd : q≠2) (hdiv : q∣p^n.factorization p+1) :
    q∣n := by
  have eq := prod_eq_two_mul hn
  have next : p^n.factorization p+1∣2*n := by
    rw [←eq,Nat.add_comm (p^n.factorization p) 1]
    exact Finset.dvd_prod_of_mem _ hp
  exact ((Nat.coprime_primes hq Nat.prime_two).mpr odd).dvd_of_dvd_mul_left (hdiv.trans next)

private theorem simple_exp {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (mem : q∣n) (simple : ¬q^2∣n) : n.factorization q=1 := by
  rw [hq.pow_dvd_iff_le_factorization hn.2.ne'] at simple
  have pos := hq.factorization_pos_of_dvd hn.2.ne' mem
  omega

/- Source uniqueness follows from the unitary product, as in the 223-supplier parent. -/
private theorem source_collision {n p b q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors) (bm : b∈n.primeFactors) (ne : p≠b) (be : n.factorization b=1)
    (qp : q.Prime) (q2 : q≠2) (qs : ¬q^2∣n) (qb : q∣b+1) : ¬q∣p^n.factorization p+1 := by
  intro hd
  have sub : ({p,b}:Finset ℕ)⊆n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact pm
    · exact Finset.mem_singleton.mp ht ▸ bm
  have d := Finset.prod_dvd_prod_of_subset ({p,b}:Finset ℕ) n.primeFactors (fun q => 1+q^n.factorization q) sub
  rw [Finset.prod_pair ne,be,pow_one,prod_eq_two_mul hn] at d
  have sq : q^2∣2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using hd : q∣1+p^n.factorization p)
      (by simpa only [Nat.add_comm] using qb : q∣1+b)).trans d
  exact qs ((((Nat.coprime_primes qp Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left sq)

private theorem simple_shift {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pd : p∣n) (ps : ¬p^2∣n) (qp : q.Prime) (q2 : q≠2) (edge : q∣p+1) :
    q∣n := by
  apply shift_to_n hn (Nat.mem_primeFactors.mpr ⟨pp,pd,hn.2.ne'⟩) qp q2
  simpa only [simple_exp hn pp pd ps,pow_one] using edge

set_option maxRecDepth 8192 in
theorem donor_gap {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ q : ℕ, q.Prime → q≠2 → q<2100 → ¬q^2∣n)
    (low : ∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (d5 : 5∣n) (d19 : 19∣n) (d223 : 223∣n) (pm : p∈n.primeFactors) (pl : 2100≤p)
    (p3 : p%3=1) (odd : Odd (n.factorization p)) (e3 : 3∣n.factorization p)
    (donor : 223∣p^n.factorization p+1) (notlin : ¬223∣p+1) (cube : p^3+1∣p^n.factorization p+1) :
    37∣n.factorization p ∨ p=19441 ∨ 139861≤p := by
  by_cases h37 : 37∣n.factorization p
  · exact Or.inl h37
  right
  have pp := Nat.prime_of_mem_primeFactors pm
  apply screened_residues pp pl p3 (residue223 odd e3 h37 donor notlin)
  intro q hq hd
  have classify : ∀ q∈([3,5,7,11,13,17,23,29,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,181,557] : List ℕ),
      q=3 ∨ q=5 ∨ q=7 ∨ q=181 ∨ q=557 ∨
      (q.Prime ∧ q<152 ∧ q≠2 ∧ q≠3 ∧ q≠5 ∧ q≠7 ∧ q≠19 ∧ q≠31) := by decide
  have edge := hd.trans cube
  have clash {x b : ℕ} (xp : x.Prime) (x2 : x≠2) (xl : x<2100) (bp : b.Prime) (b2 : b≠2)
      (bl : b<2100) (bd : b∣n) (xb : x∣b+1) : ¬x∣p^n.factorization p+1 := by
    exact source_collision hn pm (Nat.mem_primeFactors.mpr ⟨bp,bd,hn.2.ne'⟩) (ne_of_gt (bl.trans_le pl))
      (simple_exp hn bp bd (simple b bp b2 bl)) xp x2 (simple x xp x2 xl) xb
  rcases classify q hq with rfl|rfl|rfl|rfl|rfl|h
  · exact clash (x:=3) (b:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d5 (by decide) edge
  · exact clash (x:=5) (b:=19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d19 (by decide) edge
  · exact clash (x:=7) (b:=223) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) d223 (by decide) edge
  · have pr181 : Nat.Prime 181 := by norm_num
    have d181 := shift_to_n hn pm pr181 (by decide) edge
    have d13 := simple_shift hn pr181 d181 (simple _ pr181 (by decide) (by decide))
      (by decide : Nat.Prime 13) (by decide) (by decide)
    exact (by decide : ¬((13:ℕ)=2 ∨ 13=3 ∨ 13=5 ∨ 13=7 ∨ 13=19 ∨ 13=31)) (low 13 (by decide) d13 (by decide))
  · have pr557 : Nat.Prime 557 := by norm_num
    have d557 := shift_to_n hn pm pr557 (by decide) edge
    have d3 := source_collision hn (Nat.mem_primeFactors.mpr ⟨pr557,d557,hn.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_five,d5,hn.2.ne'⟩) (by decide)
      (simple_exp hn Nat.prime_five d5 (simple 5 Nat.prime_five (by decide) (by decide))) Nat.prime_three
      (by decide) (simple 3 Nat.prime_three (by decide) (by decide)) (by decide)
    rw [simple_exp hn pr557 d557 (simple 557 pr557 (by decide) (by decide)),pow_one] at d3
    exact d3 (by decide)
  · obtain ⟨qp,ql,q2,q3,q5,q7,q19,q31⟩ := h
    have qn := shift_to_n hn pm qp q2 edge
    rcases low q qp qn ql with h|h|h|h|h|h
    · exact q2 h
    · exact q3 h
    · exact q5 h
    · exact q7 h
    · exact q19 h
    · exact q31 h

theorem isolated_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (low : ∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (pm : 19441∈n.primeFactors)
    (cube : 19441^3+1∣19441^n.factorization 19441+1) : 9721^2∣n ∨ 4861^2∣n := by
  by_contra! absent
  have pr9721 : Nat.Prime 9721 := by norm_num
  have pr4861 : Nat.Prime 4861 := by norm_num
  have q1 := shift_to_n hn pm pr9721 (by decide)
    ((by decide : 9721∣19441^3+1).trans cube)
  have q2 := simple_shift hn pr9721 q1 absent.1 pr4861 (by decide) (by decide)
  have q3 := simple_shift hn pr4861 q2 absent.2 (by decide : Nat.Prime 11) (by decide) (by decide)
  exact (by decide : ¬((11:ℕ)=2 ∨ 11=3 ∨ 11=5 ∨ 11=7 ∨ 11=19 ∨ 11=31)) (low 11 (by decide) q3 (by decide))

end OMA.Supplier223

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1_H1_R1

open OMA.Supplier223

def H1 : Prop :=
  ∀ r : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    r ∈ S → (∀ z ∈ S, r ≤ z) →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p ^ n.factorization p + 1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p + 1 ∧
      3 ∣ n.factorization p ∧ p ^ 3 + 1 ∣ p ^ n.factorization p + 1 ∧
      (37 ∣ n.factorization p ∨ (p = 19441 ∧ (9721 ∈ S ∨ 4861 ∈ S)) ∨ 139861 ≤ p)) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ T A : ℕ, 5000 ≤ T ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤ 1 + 1 / (T : ℚ) →
    (∀ z ∈ S, 5 * T ≤ z) →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p ^ n.factorization p + 1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p + 1 ∧
      3 ∣ n.factorization p ∧ p ^ 3 + 1 ∣ p ^ n.factorization p + 1 ∧
      (37 ∣ n.factorization p ∨ 139861 ≤ p)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1.H1 := by
  classical
  rintro local_bounds ⟨T,A,t5,tail⟩
  choose cap hcap using local_bounds
  let anchors := Finset.range (100*(T+1)^2)
  refine ⟨max A (anchors.sup cap),?_⟩
  intro n hn hns S hs adm thin h4 h3 h5 h7 h19 res h16 h64 h31 low h223 donor
  obtain ⟨p,base,pl,p3,notlin,e3,cube⟩ := donor
  have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hs z).mp hz).1,adm z hz⟩) thin
  have simple : ∀ q : ℕ, q.Prime → q≠2 → q<2100 → ¬q^2∣n :=
    fun q qp q2 ql qs => (Nat.not_le_of_gt ql) (big q ((hs q).mpr ⟨qp,q2,qs⟩))
  have screened := donor_gap hn simple low h5 h19 h223 base.1 pl p3 base.2.2.1 e3 base.2.1 notlin cube
  have gate : 37∣n.factorization p ∨ (p=19441 ∧ (9721∈S ∨ 4861∈S)) ∨ 139861≤p := by
    rcases screened with h|h|h
    · exact Or.inl h
    · subst p
      refine Or.inr (Or.inl ⟨rfl,?_⟩)
      rcases isolated_supplier hn low base.1 cube with q|q
      · exact Or.inl ((hs 9721).mpr ⟨by norm_num,by decide,q⟩)
      · exact Or.inr ((hs 4861).mpr ⟨by norm_num,by decide,q⟩)
    · exact Or.inr (Or.inr h)
  have tp : 0<T := by omega
  have shape : ∀ z∈S,S.card+3≤z := fun z hz => (adm z hz).2
  by_cases light : (∏ z∈S, (1+5/(z:ℚ)))≤1+1/(T:ℚ)
  · have floor' : ∀ z∈S,5*T≤z := fun _ hz => adjustable_floor tp shape light hz
    have g : 37∣n.factorization p ∨ 139861≤p := by
      rcases gate with h|⟨_,h|h⟩|h
      · exact Or.inl h
      · have := floor' 9721 h
        omega
      · have := floor' 4861 h
        omega
      · exact Or.inr h
    exact (tail n hn hns S hs adm thin h4 h3 h5 h7 h19 res h16 h64 h31 low h223 light floor'
      ⟨p,base,pl,p3,notlin,e3,cube,g⟩).trans (le_max_left _ _)
  · obtain ⟨_,z,hz,zlt⟩ := adjustable_anchor tp shape thin (lt_of_not_ge light)
    let r := S.min' ⟨z,hz⟩
    have rm : r∈S := S.min'_mem _
    have least : ∀ x∈S,r≤x := fun _ hx => S.min'_le _ hx
    have rm' : r∈anchors := Finset.mem_range.mpr ((least z hz).trans_lt zlt)
    have loc := hcap r n hn hns S hs adm thin h4 h3 h5 h7 h19 res h16 h64 h31 low h223 rm least
      ⟨p,base,pl,p3,notlin,e3,cube,gate⟩
    exact loc.trans ((Finset.le_sup (f:=cap) rm').trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R1_H1_R1
