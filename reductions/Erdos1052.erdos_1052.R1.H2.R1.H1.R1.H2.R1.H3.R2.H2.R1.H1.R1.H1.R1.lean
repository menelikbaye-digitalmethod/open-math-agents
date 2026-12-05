import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1

/-!
# Bounding the possible prime supplying 3

The shared supplier of 3 and 7 is excluded by a weighted root estimate.
The remaining suppliers below 5000 are screened by factor certificates.
-/

namespace BoundedSupplier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem shared_supplier_root_bound {β : ℕ → ℚ} (L : Finset ℕ)
    (prime : ∀ q∈L, q.Prime ∧ q≠2)
    (range : ∀ q∈L, 0≤β q ∧ β q≤((q:ℚ)+1)/((q:ℚ)-1))
    (at3 : β 3≤(56/41)*(82/81)) (at7 : β 7≤8/7)
    (shape : ∀ q∈L, ∃ k j : ℕ, 1≤k ∧ q+1=2^k*5^j) :
    ∏ q ∈ L, β q ≤ 1999/1000 := by
  classical
  let W (q : ℕ) : ℚ :=
    if q=3 then (56/41)*(82/81) else if q=7 then 8/7 else ((q:ℚ)+1)/((q:ℚ)-1)
  let F (i j : ℕ) : ℚ :=
    let q := 2^i*5^j-1
    if q≤800 then (if q.Prime then W q else 1) else if q%3≠0 then W q else 1
  let cap (j : ℕ) : ℚ :=
    let x : ℕ := 2^10*5^j
    (x:ℚ)/((x:ℚ)-2)
  have Wone (q : ℕ) (hq : 2≤q) : 1≤W q := by
    unfold W
    split_ifs
    · norm_num
    · norm_num
    · have hqQ : (2:ℚ)≤q := by exact_mod_cast hq
      exact (one_le_div (by linarith)).mpr (by linarith)
  have Fone (i j : ℕ) : 1≤F i j := by
    unfold F
    dsimp only
    split_ifs with small pp nz
    · exact Wone _ pp.two_le
    · rfl
    · exact Wone _ (by omega)
    · rfl
  have leW (q : ℕ) (hq : q∈L) : β q≤W q := by
    unfold W
    split_ifs with eq3 eq7
    · subst q
      exact at3
    · subst q
      exact at7
    · exact (range q hq).2
  have leF (q i j : ℕ) (hq : q∈L) (he : q+1=2^i*5^j) : β q≤F i j := by
    have repr : 2^i*5^j-1=q := by omega
    have nz : q%3≠0 ∨ q≤800 := by
      by_cases h : q≤800
      · exact Or.inr h
      · refine Or.inl fun rem => ?_
        have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime q hq).1).mp
          (Nat.dvd_of_mod_eq_zero rem)
        omega
    unfold F
    rw [repr]
    dsimp only
    split_ifs with small pp modq
    · exact leW q hq
    · exact (pp (prime q hq).1).elim
    · exact leW q hq
    · exact (modq (nz.resolve_right small)).elim
  choose! K J form using shape
  let C := L.filter fun q => J q<5
  let Z := L.filter fun q => ¬J q<5
  let D := C.filter fun q => K q≤10
  let T := C.filter fun q => ¬K q≤10
  have csub : C⊆L := Finset.filter_subset _ _
  have zsub : Z⊆L := Finset.filter_subset _ _
  have dsub : D⊆C := Finset.filter_subset _ _
  have tsub : T⊆C := Finset.filter_subset _ _
  let key (q : ℕ) := (K q,J q)
  let f (v : ℕ × ℕ) := F v.1 v.2
  have inj : ∀ q∈D, ∀ r∈D, key q=key r → q=r := by
    intro q hq r hr eq
    have ki : K q=K r := congrArg Prod.fst eq
    have ji : J q=J r := congrArg Prod.snd eq
    have h := (form q (csub (dsub hq))).2
    rw [ki,ji,←(form r (csub (dsub hr))).2] at h
    omega
  have sub : D.image key ⊆ (Finset.Icc 1 10) ×ˢ (Finset.range 5) := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨(form q (csub (dsub hq))).1,(Finset.mem_filter.mp hq).2⟩,
      Finset.mem_range.mpr (Finset.mem_filter.mp (dsub hq)).2⟩
  have rectangle : ∏ q ∈ D, β q ≤ ∏ i ∈ Finset.Icc 1 10, ∏ j ∈ Finset.range 5, F i j := by
    calc
      _ ≤ ∏ q ∈ D, f (key q) := Finset.prod_le_prod (fun q hq => (range q (csub (dsub hq))).1)
        (fun q hq => leF q (K q) (J q) (csub (dsub hq)) (form q (csub (dsub hq))).2)
      _ = ∏ v ∈ D.image key, f v := (Finset.prod_image inj).symm
      _ ≤ ∏ v ∈ (Finset.Icc 1 10) ×ˢ (Finset.range 5), f v :=
        Finset.prod_le_prod_of_subset_of_one_le sub
          (fun v _ => zero_le_one.trans (Fone v.1 v.2)) (fun v _ _ => Fone v.1 v.2)
      _ = _ := Finset.prod_product _ _ f
  have tailK : ∏ q ∈ T, β q ≤ ∏ j ∈ Finset.range 5, cap j := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.range 5) (g := J)
      (fun q hq => Finset.mem_range.mpr (Finset.mem_filter.mp (tsub hq)).2) β]
    refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq =>
      (range q (csub (tsub (Finset.mem_filter.mp hq).1))).1) ?_
    intro j _
    let U := T.filter fun q => J q=j
    have usub : U⊆T := Finset.filter_subset _ _
    calc
      _ ≤ ∏ q ∈ U, (((q:ℚ)+1)/((q:ℚ)-1)) :=
        Finset.prod_le_prod (fun q hq => (range q (csub (tsub (usub hq)))).1)
          (fun q hq => (range q (csub (tsub (usub hq)))).2)
      _ ≤ cap j := by
        have power : 1≤(5:ℕ)^j := Nat.one_le_pow _ _ (by decide)
        apply fiber_bound (u:=2^10*5^j) (by omega)
        intro q hq
        have jEq := (Finset.mem_filter.mp hq).2
        have kBig := (Finset.mem_filter.mp (usub hq)).2
        refine ⟨K q-10, by omega, ?_⟩
        calc
          q+1 = 2^(K q)*5^j := jEq ▸ (form q (csub (tsub (usub hq)))).2
          _ = 2^(K q-10)*(2^10*5^j) := by
            rw [←mul_assoc,←pow_add]
            congr 2
            omega
  have tailJ : ∏ q ∈ Z, β q ≤ (5:ℚ)^5/((5:ℚ)^5-3) := by
    refine (Finset.prod_le_prod (g := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1))
      (fun q hq => (range q (zsub hq)).1) (fun q hq => (range q (zsub hq)).2)).trans ?_
    apply zleaf_bound (z:=5) (by decide) 5 (by decide)
    intro q hq
    exact ⟨K q,J q,(form q (zsub hq)).1,by have := (Finset.mem_filter.mp hq).2; omega,
      (form q (zsub hq)).2⟩
  have nn (U : Finset ℕ) (sub : U⊆L) : 0≤∏ q ∈ U, β q :=
    Finset.prod_nonneg fun q hq => (range q (sub hq)).1
  have rectNN := (nn D (dsub.trans csub)).trans rectangle
  have tailNN := (nn T (tsub.trans csub)).trans tailK
  have numeric :
      ((∏ i ∈ Finset.Icc 1 10, ∏ j ∈ Finset.range 5, F i j)*(∏ j ∈ Finset.range 5, cap j))*
        ((5:ℚ)^5/((5:ℚ)^5-3)) ≤ (1999/1000:ℚ) := by
    decide +kernel
  calc
    _ = (∏ q ∈ C, β q)*(∏ q ∈ Z, β q) :=
      (Finset.prod_filter_mul_prod_filter_not L (fun q => J q<5) β).symm
    _ = ((∏ q ∈ D, β q)*(∏ q ∈ T, β q))*(∏ q ∈ Z, β q) := by
      rw [Finset.prod_filter_mul_prod_filter_not C (fun q => K q≤10) β]
    _ ≤ _ := mul_le_mul (mul_le_mul rectangle tailK (nn T (tsub.trans csub)) rectNN) tailJ
      (nn Z zsub) (mul_nonneg rectNN tailNN)
    _ ≤ _ := numeric


private theorem supplier_of_41_lower_bound {p : ℕ} (prime : p.Prime) (odd : p≠2)
    (div : 41∣p+1) : 163≤p := by
  have parity := Nat.odd_iff.mp (prime.odd_of_ne_two odd)
  obtain ⟨k,eq⟩ := div
  by_contra! small
  have smallK : k<4 := by omega
  have even : k%2=0 := by omega
  have positive : 0<k := by omega
  have exactK : k=2 := by omega
  have eqp : p=81 := by omega
  exact (by decide : ¬(81:ℕ).Prime) (eqp ▸ prime)

set_option maxRecDepth 12000 in
theorem five_shared_three_and_seven_a_bound {a e s : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (emin : 41≤e) (source3 : 3∣s+1)
    (sole3 : ∀ p∈P, 3∣p+1 → p=s)
    (sole7 : ∀ p∈P, 7∣p+1 → p=s)
    (size : s = 41 ∨ 83 ≤ s) : a≤19 := by
  by_contra! amin
  let β (p : ℕ) : ℚ :=
    if p=3 then (56/41)*(82/81) else if p=7 then 8/7 else if p=41 ∧ s=41 then (42/41)*(82/81) else ((p:ℚ)+1)/((p:ℚ)-1)
  have brange (p : ℕ) (hp : p∈P) :
      1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    unfold β
    split_ifs with h3 h7 h41
    · subst p
      norm_num
    · subst p
      norm_num
    · rcases h41 with ⟨rfl,_⟩
      norm_num
    · have hp0 := (prime p hp).1.two_le
      have pq : (2:ℚ)≤p := by exact_mod_cast hp0
      refine ⟨?_,le_rfl⟩
      have pos : (0:ℚ)<p := by linarith
      rw [show 1+1/(p:ℚ)=((p:ℚ)+1)/p by field_simp]
      apply (div_le_div_iff₀ pos (by linarith)).mpr
      nlinarith
  have edge (p : ℕ) (hp : p∈P) (c : ℕ) (hc : c∈P) (div : c∣p+1)
      (least : ∀ t : ℕ, t.Prime → t≠2 → t∉({5}:Finset ℕ) → t∣p+1 → c≤t)
      (special : β c≠((c:ℚ)+1)/((c:ℚ)-1)) : (1+1/(c:ℚ))*β p≤β c := by
    have kind : c=3 ∨ c=7 ∨ (c=41 ∧ s=41) := by
      by_cases h3 : c=3
      · exact Or.inl h3
      by_cases h7 : c=7
      · exact Or.inr (Or.inl h7)
      by_cases h41 : c=41 ∧ s=41
      · exact Or.inr (Or.inr h41)
      exact (special (by simp [β,h3,h7,h41])).elim
    rcases kind with rfl|rfl|⟨rfl,s41⟩
    · have same := sole3 p hp div
      subst p
      rcases size with rfl|big
      · norm_num [β]
      · have sQ : (83 : ℚ) ≤ (s : ℚ) := by exact_mod_cast big
        have not3 : s≠3 := by omega
        have not7 : s≠7 := by omega
        have not41 : s≠41 := by omega
        have ratio : ((s:ℚ)+1)/((s:ℚ)-1)≤42/41 := by
          apply (div_le_iff₀ (by linarith)).mpr
          linarith
        have charge : β s ≤ 42/41 := by simpa [β,not3,not7,not41] using ratio
        calc
          _ ≤ (1+1/(3:ℚ))*(42/41) := mul_le_mul_of_nonneg_left charge (by norm_num)
          _ ≤ β 3 := by norm_num [β]
    · have same := sole7 p hp div
      subst p
      have impossible := least 3 (by decide) (by decide) (by decide) source3
      omega
    · have floor := supplier_of_41_lower_bound (prime p hp).1 (prime p hp).2 div
      have bigQ : (163:ℚ)≤(p:ℚ) := by exact_mod_cast floor
      have term : ((p:ℚ)+1)/((p:ℚ)-1)≤82/81 := by
        apply (div_le_iff₀ (by linarith)).mpr
        linarith
      have bound : β p≤82/81 := by
        simpa [β,show p≠3 by omega,show p≠7 by omega,show p≠41 by omega] using term
      calc
        _ ≤ (1+1/(41:ℚ))*(82/81) := mul_le_mul_of_nonneg_left bound (by norm_num)
        _ = β 41 := by norm_num [β,s41]
  obtain ⟨L,sub,leaves,lower⟩ :=
    master_gen prime (hK5 e) (by positivity) balance β brange edge
  have shape (q : ℕ) (hq : q∈L) : ∃ (i j : ℕ), ((1 : ℕ) ≤ i) ∧ q + 1 = 2 ^ i * 5 ^ j := by
    obtain ⟨i,j,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1≠0)
      (fun c cp c2 hd => Finset.mem_singleton.mp (leaves q hq c cp c2 hd))
    refine ⟨i,j,?_,eq⟩
    by_contra! low
    have iz : i=0 := by omega
    have qo := Nat.odd_iff.mp ((prime q (sub hq)).1.odd_of_ne_two (prime q (sub hq)).2)
    have fo := Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).pow (n:=j))
    simp only [iz,pow_zero,one_mul] at eq
    omega
  have nonneg (q : ℕ) (hq : q∈L) : 0≤β q := by
    have positive : (0:ℚ)≤1/(q:ℚ) := by positivity
    have lo := (brange q (sub hq)).1
    linarith
  have upper := shared_supplier_root_bound L (fun q hq => prime q (sub hq))
    (fun q hq => ⟨nonneg q hq,(brange q (sub hq)).2⟩) (by norm_num [β]) (by norm_num [β]) shape
  have prodNN : 0≤∏ q ∈ L, β q := Finset.prod_nonneg nonneg
  have seed : (((1+5^e:ℕ):ℚ)/((5^e:ℕ):ℚ)) = 1+1/(5:ℚ)^e := by
    push_cast
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j≤1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have contra : (2:ℚ)<2 := calc
    2 ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*(∏ q ∈ L, β q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) (by omega))
        (coeff 5 (by norm_num) emin) (by positivity) (by positivity)) prodNN
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*(1999/1000) := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < 2 := by decide +kernel
  exact lt_irrefl _ contra

set_option maxRecDepth 12000 in
theorem five_even_seed_mod_three {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (positive : 0<e) (even : Even e) (only : ∀ p∈P, 3∣p+1 → p=q)
    {r : ℕ} (rp : r.Prime) (r2 : r≠2) (div : r∣1+5^e) : r%3=1 := by
  have eEven := Nat.even_iff.mp even
  have p3 := (show 5^2 ≡ 1 [MOD 3] by decide).pow (e/2)
  rw [←pow_mul,show 2*(e/2)=e by omega,one_pow] at p3
  change 5^e%3=1 at p3
  by_contra! bad
  have nonzero : r%3≠0 := by
    intro zero
    have factor := (Nat.dvd_of_mod_eq_zero zero).trans div
    omega
  have r3 : r%3=2 := by omega
  have fromFive := (facts prime (hK5 e) balance).2.2.2.2.2.2.1
  have noFive : ¬5∣1+5^e := fun h => (by decide : ¬5∣1)
    ((Nat.dvd_add_left (dvd_pow_self 5 positive.ne')).mp h)
  have r5 : r≠5 := fun h => noFive (h ▸ div)
  have mem := fromFive r rp r2 (fun h => r5 (Finset.mem_singleton.mp h)) div
  have eq := only r mem (by omega)
  let F := 1+5^e
  let B := F/2
  have p4 := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
  rw [one_pow] at p4
  change 5^e%4=1 at p4
  have f4 : F%4=2 := by dsimp [F]; omega
  have f3 : F%3=2 := by dsimp [F]; omega
  have decomp : F=2*B := by dsimp [B]; omega
  have modB : B%3=1 := by omega
  have oddB : ¬2∣B := by omega
  have no5F : ¬5∣F := noFive
  have no5B : ¬5∣B := fun h => no5F (decomp ▸ dvd_mul_of_dvd_right h 2)
  have bdiv : r∣B := by
    change r∣F at div
    rw [decomp] at div
    exact (rp.dvd_mul.mp div).resolve_left fun h =>
      r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  obtain ⟨t,ht⟩ := bdiv
  have t3 : t%3=2 := by
    have mod := (Nat.mul_mod r t 3).symm.trans (ht ▸ modB)
    rw [r3] at mod
    omega
  obtain ⟨s,sp,sd,s3⟩ := exists_prime_mod3 t t3
  have sB : s∣B := sd.trans ⟨r,ht.trans (Nat.mul_comm _ _)⟩
  have s2 : s≠2 := fun h => oddB (h ▸ sB)
  have s5 : s≠5 := fun h => no5B (h ▸ sB)
  have sF : s∣F := by rw [decomp]; exact dvd_mul_of_dvd_right sB 2
  have smem := fromFive s sp s2 (fun h => s5 (Finset.mem_singleton.mp h)) sF
  have same : s=r := (only s smem (by omega)).trans eq.symm
  have sq : r*r∣B := ht ▸ Nat.mul_dvd_mul_left r (same ▸ sd)
  have sqF : r*r∣F := by rw [decomp]; exact dvd_mul_of_dvd_right sq 2
  exact S_sq prime (hK5 e) balance rp r2 (fun h => r5 (Finset.mem_singleton.mp h))
    ((sqF.mul_left _).trans (dvd_mul_right _ _))

set_option maxRecDepth 12000 in
theorem five_power_order_divisor {q b a v : ℕ} (prime : q.Prime) (odd : q≠2)
    (factor : q ∣ b^a+1) (div : 2^v ∣ a) : 2^(v+1) ∣ q-1 := by
  have : Fact q.Prime := ⟨prime⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have neg_one_ne : (-1:ZMod q) ≠ 1 := by
    intro eq
    have zero : ((2:ℕ):ZMod q)=0 := by push_cast; linear_combination -eq
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp zero))
  have zero := (ZMod.natCast_eq_zero_iff (b^a+1) q).mpr factor
  push_cast at zero
  obtain ⟨m,hm⟩ := div
  have hx : ((b:ZMod q)^m)^(2^v) = -1 := by
    rw [← pow_mul,mul_comm,←hm]
    linear_combination zero
  have hx0 : (b:ZMod q)^m ≠ 0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ (by norm_num))] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have h1 : ¬ ((b:ZMod q)^m)^(2^v)=1 := by rw [hx]; exact neg_one_ne
  have h2 : ((b:ZMod q)^m)^(2^(v+1))=1 := by rw [pow_succ,pow_mul,hx]; norm_num
  rw [← orderOf_eq_prime_pow h1 h2]
  exact ZMod.orderOf_dvd_card_sub_one hx0

set_option maxRecDepth 12000 in
private theorem low_five_valuation {a : ℕ} (low : a%4=2) :
    (2^a+1).factorization 5 = 1+padicValNat 5 (a/2) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have half : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have single : padicValNat 5 5 = 1 := by rw [←Nat.factorization_def _ Nat.prime_five, Nat.prime_five.factorization_self]
  have val := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1) (by decide)
    (by decide) (by decide) half
  have power : 4^(a/2)=2^a := by rw [show 4=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
  rw [one_pow,power,show 4+1=5 by decide,single] at val
  exact (Nat.factorization_def _ Nat.prime_five).trans val

set_option maxRecDepth 12000 in
theorem five_low_supplier_parity {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    q ∣ 2^a+1 ↔ Odd (padicValNat 5 (a/2)) := by
  let F := 2^a+1
  let B := ordCompl[5] F
  let v := padicValNat 5 (a/2)
  have ff : F≠0 := by dsimp [F]; positivity
  have clean : ¬5 ∣ B := Nat.not_dvd_ordCompl Nat.prime_five ff
  have part : B ∣ F := Nat.ordCompl_dvd F 5
  have factor : 5^(1+v)*B=F := by
    rw [←show F.factorization 5=1+v from low_five_valuation low]
    exact Nat.ordProj_mul_ordCompl_eq_self F 5
  have expA : 2*(a/2)=a := by omega
  have two := (show 2^2 ≡ 1 [MOD 3] by decide).pow (a/2)
  rw [←pow_mul,expA,one_pow] at two
  have residueF : F%3=2 := by change 2^a%3=1 at two; dsimp [F]; omega
  obtain ⟨_,seed,_,_,square,_,_,_⟩ := facts prime (hK5 e) balance
  have q5 : q≠5 := fun eq => five_absent (eq ▸ hq)
  have noSquare := square q (prime q hq).1 (prime q hq).2
    (fun mem => q5 (Finset.mem_singleton.mp mem))
  have witness {t : ℕ} (dt : t ∣ B) (rm : t%3=2) : q ∣ t := by
    obtain ⟨p,pp,dp,pm⟩ := exists_prime_mod3 t rm
    have df : p ∣ F := (dp.trans dt).trans part
    have p2 : p≠2 := by
      rintro rfl
      have even : 2 ∣ 2^a := dvd_pow_self 2 (by omega : a≠0)
      exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right even).mp df)
    have p5 : p∉({5}:Finset ℕ) := by
      intro mem
      obtain rfl := Finset.mem_singleton.mp mem
      exact clean (dp.trans dt)
    exact (unique p (seed p pp p2 p5 df) (by omega)) ▸ dp
  have Fmod : (5^(1+v)%3*(B%3))%3=2 := (Nat.mul_mod _ _ 3).symm.trans (factor ▸ residueF)
  have period (k : ℕ) : 5^(2*k)%3=1 := by
    have cert := (show 5^2 ≡ 1 [MOD 3] by decide).pow k
    rw [←pow_mul,one_pow] at cert
    exact cert
  change q ∣ F ↔ Odd v
  rcases Nat.even_or_odd v with ev | od
  · obtain ⟨k,hk⟩ := ev
    have ev' : v=2*k := by omega
    have powM : 5^(1+v)%3=2 := by
      rw [show 1+v=2*k+1 by omega,pow_succ,Nat.mul_mod,period]
    rw [powM] at Fmod
    have bm : B%3=1 := by omega
    refine ⟨fun dq => ?_,fun odd => False.elim (by have := Nat.odd_iff.mp odd; omega)⟩
    have qb : q ∣ B := by
      rw [←factor] at dq
      rcases (prime q hq).1.dvd_mul.mp dq with d | d
      · exact (q5 ((Nat.prime_dvd_prime_iff_eq (prime q hq).1 Nat.prime_five).mp ((prime q hq).1.dvd_of_dvd_pow d))).elim
      · exact d
    obtain ⟨t,bt⟩ := qb
    have tm : t%3=2 := by
      have table : (q%3*(t%3))%3=1 := (Nat.mul_mod _ _ 3).symm.trans (bt ▸ bm)
      rw [qm] at table
      omega
    have tb : t ∣ B := ⟨q,bt.trans (Nat.mul_comm _ _)⟩
    have dqt := witness tb tm
    have bad : q*q ∣ B := bt ▸ Nat.mul_dvd_mul_left q dqt
    exact (noSquare (bad.trans part)).elim
  · refine ⟨fun _ => od,fun _ => ?_⟩
    obtain ⟨k,hk⟩ := od
    have powM : 5^(1+v)%3=1 := by rw [show 1+v=2*(k+1) by omega,period]
    rw [powM] at Fmod
    exact (witness (dvd_refl B) (by omega)).trans part

set_option maxRecDepth 12000 in
theorem five_low_supplier_origin {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q)
    (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1) :
    (Odd (padicValNat 5 (a/2)) → q ∣ 2^a+1 ∧ q%4=1 ∧ ∀ p ∈ P, ¬q ∣ p+1) ∧
    (Even (padicValNat 5 (a/2)) → ¬q ∣ 2^a+1 ∧ ∃ p ∈ P, q ∣ p+1) := by
  have iff := five_low_supplier_parity prime five_absent balance low hq qm unique
  obtain ⟨qp,q2⟩ := prime q hq
  constructor
  · intro odd
    have div := iff.mpr odd
    have even : Even a := Nat.even_iff.mpr (by omega)
    have q4 := mod_four_of_dvd_one_add_pow_even qp q2 even
      (by simpa only [Nat.add_comm 1 (2^a)] using div : q ∣ 1+2^a)
    have q5 : q∉({5}:Finset ℕ) := fun h => five_absent ((Finset.mem_singleton.mp h) ▸ hq)
    exact ⟨div,q4,(facts prime (hK5 e) balance).2.2.2.1 q qp q2 q5 div⟩
  · intro ev
    have nt : ¬q ∣ 2^a+1 := fun d => (Nat.not_odd_iff_even.mpr ev) (iff.mp d)
    refine ⟨nt,?_⟩
    have rhs : q ∣ 2^(a+1)*5^e*(∏ p ∈ P, p) :=
      (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
    rw [←balance] at rhs
    rcases qp.dvd_mul.mp rhs with d | d
    · rcases qp.dvd_mul.mp d with bin | five
      · exact (nt bin).elim
      · have mod24 := seed5 q qp q2 five
        omega
    · exact (Prime.dvd_finsetProd_iff qp.prime _).mp d

set_option maxRecDepth 12000 in
theorem five_binary30_incompatible {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p)) :
    a%60≠30 := by
  intro terminal
  have binaryDiv : 1+2^30 ∣ 2^a+1 := by
    simpa only [Nat.add_comm 1 (2^a)] using one_add_pow_dvd_of_odd_mul (z:=2) (e0:=30) terminal
  obtain ⟨_,seed,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have h13 := seed 13 (by decide) (by decide) (by decide) ((show 13 ∣ 1+2^30 by decide).trans binaryDiv)
  have h41 := seed 41 (by decide) (by decide) (by decide) ((show 41 ∣ 1+2^30 by decide).trans binaryDiv)
  exact (by decide : (13:ℕ)≠41) (unique 7 (by decide) (by decide) (by decide) 13 h13 41 h41 (by decide) (by decide))

set_option maxRecDepth 12000 in
theorem five_low_forty_one {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2) (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q)
    (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1) :
    (5 ∣ a → q=41 ∧ q ∣ 2^a+1 ∧ Odd (padicValNat 5 (a/2)) ∧ ¬3 ∣ a ∧
      13∉P ∧ (∀ p ∈ P, 7 ∣ p+1 → p=41) ∧ (∀ p ∈ P, ¬41 ∣ p+1)) ∧
    (¬5 ∣ a → ¬q ∣ 2^a+1 ∧ ∃ p ∈ P, q ∣ p+1) := by
  have parity := five_low_supplier_parity prime five_absent balance low hq qm unique
  have origin := five_low_supplier_origin prime five_absent balance low hq qm unique seed5
  constructor
  · intro five
    have residue : a%20=10 := by omega
    have div41 : 41 ∣ 2^a+1 := by
      rw [Nat.add_comm (2^a) 1]
      exact (show 41 ∣ 1+2^10 by decide).trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=10) residue)
    obtain ⟨_,seed,slot,_,_,_,_,_⟩ := facts prime (hK5 e) balance
    have h41 := seed 41 (by decide) (by decide) (by decide) div41
    have eq := unique 41 h41 (by decide)
    subst q
    have odd := parity.mp div41
    have no30 := five_binary30_incompatible prime balance
    have seven (p : ℕ) (hp : p∈P) (d : 7 ∣ p+1) : p=41 :=
      slot 7 (by decide) (by decide) (by decide) p hp 41 h41 d (by decide)
    exact ⟨rfl,div41,odd,by omega,fun h13 => (by decide : (13:ℕ)≠41) (seven 13 h13 (by decide)),
      seven,(origin.1 odd).2.2⟩
  · intro nf
    have nd : ¬5 ∣ a/2 := by omega
    have zero := padicValNat.eq_zero_of_not_dvd nd
    exact origin.2 (zero ▸ (show Even 0 by decide))

set_option maxRecDepth 12000 in
theorem five_low_binary_prime_classes {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2) (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q)
    (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1) :
    ∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r=5 ∨ r=41 ∨ r%12=1 := by
  have cases41 := five_low_forty_one prime five_absent balance low hq qm unique seed5
  intro r rp div
  by_cases r5 : r=5
  · exact Or.inl r5
  have r2 : r≠2 := by
    rintro rfl
    have even := dvd_pow_self 2 (by omega : a≠0)
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right even).mp div)
  have mem := (facts prime (hK5 e) balance).2.1 r rp r2
    (fun h => r5 (Finset.mem_singleton.mp h)) div
  have r4 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even rp r2
    (Nat.even_iff.mpr (by omega : a%2=0)) (by simpa only [Nat.add_comm 1 (2^a)] using div : r ∣ 1+2^a)
  by_cases three : r%3=2
  · have eq := unique r mem (by omega)
    by_cases five : 5 ∣ a
    · exact Or.inr (Or.inl (eq.trans (cases41.1 five).1))
    · exact ((cases41.2 five).1 (eq ▸ div)).elim
  have nz : r%3≠0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero z)
    omega
  have one : r%3=1 := by omega
  have table : ∀ i : Fin 12, i.val%3=1 → i.val%4=1 → i.val=1 := by decide
  exact Or.inr (Or.inr (table ⟨r%12,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 3∣12)).trans one)
    ((Nat.mod_mod_of_dvd r (by decide : 4∣12)).trans r4)))

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_seed_mod_twenty_four {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (positive : 0<e) (four : 4∣e) (only : ∀ p∈P, 3∣p+1 → p=q) :
    ∀ r, r.Prime → r≠2 → r∣1+5^e → r%24=1 := by
  intro r rp r2 div
  have r3 := five_even_seed_mod_three prime balance positive (Nat.even_iff.mpr (by omega)) only rp r2 div
  have power := five_power_order_divisor (b:=5) (v:=2) rp r2
    (by simpa only [Nat.add_comm 1 (5^e)] using div) four
  change 8∣r-1 at power
  have r8 : r%8=1 := by have := rp.two_le; omega
  omega

theorem five_seed_mod_three_eighty_four {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (positive : 0<e) (large : 64∣e) (only : ∀ p∈P, 3∣p+1 → p=q) :
    ∀ r, r.Prime → r≠2 → r∣1+5^e → r%384=1 := by
  intro r rp r2 div
  have r3 := five_even_seed_mod_three prime balance positive (Nat.even_iff.mpr (by omega)) only rp r2 div
  have power := five_power_order_divisor (b:=5) (v:=6) rp r2
    (by simpa only [Nat.add_comm 1 (5^e)] using div) large
  change 128∣r-1 at power
  have r128 : r%128=1 := by have := rp.two_le; omega
  omega

set_option maxRecDepth 12000 in
theorem five_nine_divides_binary_supplier_eleven {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (nine : 9∣a) (only : ∀ p∈P, 3∣p+1 → p=q) : q=11 := by
  have order : a%36=18 := by omega
  have seed109 : 109∣2^a+1 := by
    have div := (by decide : 109∣1+2^18).trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=18) order)
    simpa only [Nat.add_comm 1 (2^a)] using div
  obtain ⟨close,fromTwo,_,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have mem109 := fromTwo 109 (by decide) (by decide) (by decide) seed109
  have mem11 := close 11 (by decide) (by decide) (by decide) 109 mem109 (by decide)
  exact (only 11 mem11 (by decide)).symm


set_option maxRecDepth 12000 in
theorem five_low_suppliers_are_distinct {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (amin : 20≤a) (emin : 41≤e) (four : 4∣e)
    (mem : q∈P) (sourceThree : 3∣q+1) (only : ∀ p∈P, 3∣p+1 → p=q) :
    (¬7∣q+1) ∧ q≠41 ∧ (¬5∣a) ∧ (¬q∣2^a+1) ∧ (∃ p∈P, q∣p+1) ∧
    (∀ r, r.Prime → r∣2^a+1 → r=5 ∨ r%12=1) ∧
    (∀ r, r.Prime → r≠2 → r∣1+5^e → r%24=1) := by
  have distinct : ¬7∣q+1 := by
    intro sourceSeven
    have even : 2∣q+1 := by
      have odd := Nat.odd_iff.mp ((prime q mem).1.odd_of_ne_two (prime q mem).2)
      omega
    have six : 6∣q+1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) even sourceThree
    have multiple : 42∣q+1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 6 7) six sourceSeven
    obtain ⟨k,eq⟩ := multiple
    have size : q=41 ∨ 83≤q := by omega
    have onlySeven (p : ℕ) (hp : p∈P) (h : 7∣p+1) : p=q :=
      (facts prime (hK5 e) balance).2.2.1 7 (by decide) (by decide) (by decide) p hp q mem h sourceSeven
    have bound := five_shared_three_and_seven_a_bound prime balance emin sourceThree
      only onlySeven size
    omega
  have not41 : q≠41 := fun h => distinct (h.symm ▸ (by decide : 7∣41+1))
  have seed5 := five_seed_mod_twenty_four prime balance (by omega) four only
  have source := five_low_forty_one prime five_absent balance low mem (by omega) only seed5
  have noFive : ¬5∣a := fun h => not41 (source.1 h).1
  obtain ⟨noTwo,supplier⟩ := source.2 noFive
  have classes := five_low_binary_prime_classes prime five_absent balance low mem (by omega) only seed5
  have seed2 (r : ℕ) (hp : r.Prime) (d : r∣2^a+1) : r=5 ∨ r%12=1 := by
    rcases classes r hp d with five|fortyOne|mod
    · exact Or.inl five
    · subst r
      have mem41 := (facts prime (hK5 e) balance).2.1 41 (by decide) (by decide) (by decide) d
      exact (not41 (only 41 mem41 (by decide)).symm).elim
    · exact Or.inr mod
  exact ⟨distinct,not41,noFive,noTwo,supplier,seed2,seed5⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 28000000 in
theorem five_bounded_supplier_candidates {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*5^e*(∏ p ∈ P,p))
    (three : 3∈P) (seven : 7∈P) (hq : q∈P) (noFive : q≠5)
    (only : ∀ p∈P, 3∣p+1 → p=q) (sourceThree : 3∣q+1)
    (small : q<5000) (distinct : ¬7∣q+1) : q∈({11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943}:Finset ℕ) := by
  let supplierPathEdges (path : List ℕ) : Bool :=
    (path.zip path.tail).all fun (p,r) => decide (r.Prime ∧ r≠2 ∧ r≠5 ∧ r∣p+1)

  let supplierPathReaches (q p : ℕ) (path : List ℕ) : Bool :=
    decide (path.head!∈({3,7,q}:Finset ℕ)) && decide (p∈path) && supplierPathEdges path

  have supplier_path_reaches_sound {q p : ℕ} {P : Finset ℕ} {path : List ℕ}
      (close : ∀ r, r.Prime → r≠2 → r≠5 → ∀ s∈P, r∣s+1 → r∈P)
      (three : 3∈P) (seven : 7∈P) (hq : q∈P)
      (checked : supplierPathReaches q p path = true) : p∈P := by
    have all (r : ℕ) (rs : List ℕ) (hr : r∈P) (edges : supplierPathEdges (r::rs) = true) :
        ∀ p∈r::rs, p∈P := by
      induction rs generalizing r with
      | nil => simpa using hr
      | cons s rs ih =>
        have data : (decide (s.Prime ∧ s≠2 ∧ s≠5 ∧ s∣r+1) && supplierPathEdges (s::rs)) = true := edges
        simp only [Bool.and_eq_true,decide_eq_true_eq] at data
        obtain ⟨⟨pr,ne2,ne5,div⟩,rest⟩ := data
        have hs := close s pr ne2 ne5 r hr div
        intro p hp
        rcases List.mem_cons.mp hp with rfl|later
        · exact hr
        · exact ih s hs rest p later
    simp only [supplierPathReaches,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨start,has⟩,edges⟩ := checked
    cases path with
    | nil => simp at has
    | cons r rs =>
      have hr : r∈P := by
        simp only [List.head!_cons,Finset.mem_insert,Finset.mem_singleton] at start
        rcases start with rfl|rfl|rfl
        · exact three
        · exact seven
        · exact hq
      exact all r rs hr edges p has

  let SupplierCensusRow := ℕ × ℕ × List ℕ × List ℕ

  let supplierCensusCheck (possible : Finset ℕ) (q : ℕ) (row : SupplierCensusRow) : Bool :=
    let c := row.2.1
    let path := row.2.2.1
    let other := row.2.2.2
    let p := path.getLast!
    let r := other.getLast!
    match row.1 with
    | 0 => decide (q∈possible)
    | 1 => decide (1<c ∧ c<q ∧ c∣q)
    | 2 => supplierPathReaches q p path && decide (c.Prime ∧ c≠2 ∧ c≠5 ∧ c*c∣p+1)
    | 3 => supplierPathReaches q p path && decide (p%3=2 ∧ p≠q)
    | 4 => supplierPathReaches q p path && supplierPathReaches q r other &&
        decide (p≠r ∧ c.Prime ∧ c≠2 ∧ c≠5 ∧ c∣p+1 ∧ c∣r+1)
    | _ => false

  have supplier_census_check_sound {a e q : ℕ} {possible P : Finset ℕ} {row : SupplierCensusRow}
      (prime : ∀ p∈P, p.Prime ∧ p≠2)
      (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*5^e*(∏ p ∈ P,p))
      (three : 3∈P) (seven : 7∈P) (hq : q∈P)
      (only : ∀ p∈P, 3∣p+1 → p=q)
      (checked : supplierCensusCheck possible q row = true) : q∈possible := by
    obtain ⟨close,_,unique,_,_,square,_,_⟩ := facts prime (hK5 e) balance
    have notFive {r : ℕ} (h : r≠5) : r∉({5}:Finset ℕ) := by simpa only [Finset.mem_singleton] using h
    have reach {p : ℕ} {path : List ℕ} (ok : supplierPathReaches q p path = true) : p∈P :=
      supplier_path_reaches_sound (fun r pr r2 r5 => close r pr r2 (notFive r5)) three seven hq ok
    unfold supplierCensusCheck at checked
    dsimp only at checked
    split at checked
    · exact of_decide_eq_true checked
    · obtain ⟨lo,hi,div⟩ := of_decide_eq_true checked
      rcases (Nat.dvd_prime (prime q hq).1).mp div with one|eq <;> omega
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨path,pr,c2,c5,div⟩ := checked
      exact (square _ pr c2 (notFive c5) _ (reach path) div).elim
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨path,rem,different⟩ := checked
      exact (different (only _ (reach path) (by omega))).elim
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
      obtain ⟨⟨first,second⟩,different,pr,c2,c5,div,div'⟩ := checked
      exact (different (unique _ pr c2 (notFive c5) _ (reach first) _ (reach second) div div')).elim
    · contradiction

  let supplierCensusRows00 : List SupplierCensusRow := [
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨2,3,[17],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨2,3,[53],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[71],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[89],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,17,[101,17],[]⟩,
    ⟨2,3,[107],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,11,[131,11],[]⟩,
    ⟨3,23,[137,23],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,29,[173,29],[]⟩,
    ⟨2,3,[179],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨2,3,[197],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨2,3,[233],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,11,[257,43,11],[]⟩,
    ⟨3,11,[263,11],[]⟩,
    ⟨2,3,[269],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,47,[281,47],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,13,[],[]⟩]

  have supplier_census_block_00 : ∀ i : Fin 50,
      let q := 6*(0+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows00[i.val]! = true := by
    decide +kernel

  let supplierCensusRows01 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨3,53,[317,53],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨3,29,[347,29],[]⟩,
    ⟨3,59,[353,59],[]⟩,
    ⟨2,3,[359],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,17,[401,67,17],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[431],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨2,3,[449],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[467],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,41,[491,41],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,17,[509,17],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[521],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨2,3,[557],[]⟩,
    ⟨3,47,[563,47],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[593],[]⟩,
    ⟨0,0,[],[]⟩]

  have supplier_census_block_01 : ∀ i : Fin 50,
      let q := 6*(50+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows01[i.val]! = true := by
    decide +kernel

  let supplierCensusRows02 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,107,[641,107],[]⟩,
    ⟨2,3,[647],[]⟩,
    ⟨3,11,[653,109,11],[]⟩,
    ⟨3,11,[659,11],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,113,[677,113],[]⟩,
    ⟨2,3,[683],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[701],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[719],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨2,3,[773],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨2,3,[809],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,137,[821,137],[]⟩,
    ⟨2,3,[827],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨3,11,[857,11],[]⟩,
    ⟨2,3,[863],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,29,[],[]⟩]

  have supplier_census_block_02 : ∀ i : Fin 50,
      let q := 6*(100+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows02[i.val]! = true := by
    decide +kernel

  let supplierCensusRows03 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨2,3,[953],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[971],[]⟩,
    ⟨3,41,[977,163,41],[]⟩,
    ⟨3,41,[983,41],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,13,[1013],[]⟩,
    ⟨3,17,[1019,17],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,11,[1031,43,11],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[1061],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[1097],[]⟩,
    ⟨3,23,[1103,23],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[1151],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨2,7,[1163,97],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,197,[1181,197],[]⟩,
    ⟨2,3,[1187],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,11,[],[]⟩]

  have supplier_census_block_03 : ∀ i : Fin 50,
      let q := 6*(150+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows03[i.val]! = true := by
    decide +kernel

  let supplierCensusRows04 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[1223],[]⟩,
    ⟨3,41,[1229,41],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨2,3,[1277],[]⟩,
    ⟨3,107,[1283,107],[]⟩,
    ⟨3,11,[1289,43,11],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,11,[1307,109,11],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨3,11,[1319,11],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,227,[1361,227],[]⟩,
    ⟨2,3,[1367],[]⟩,
    ⟨3,23,[1373,229,23],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨3,47,[1409,47],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,239,[1433,239],[]⟩,
    ⟨2,3,[1439],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,11,[1451],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨2,3,[1493],[]⟩,
    ⟨0,0,[],[]⟩]

  have supplier_census_block_04 : ∀ i : Fin 50,
      let q := 6*(200+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows04[i.val]! = true := by
    decide +kernel

  let supplierCensusRows05 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,37,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,131,[1571,131],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨2,3,[1583],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[1601],[]⟩,
    ⟨3,17,[1607,67,17],[]⟩,
    ⟨3,269,[1613,269],[]⟩,
    ⟨2,3,[1619],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨3,71,[1697,283,71],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨2,3,[1709],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨2,17,[1733],[]⟩,
    ⟨1,37,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨3,149,[1787,149],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,7,[],[]⟩]

  have supplier_census_block_05 : ∀ i : Fin 50,
      let q := 6*(250+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows05[i.val]! = true := by
    decide +kernel

  let supplierCensusRows06 : List SupplierCensusRow := [
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[1871],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,317,[1901,317],[]⟩,
    ⟨2,3,[1907],[]⟩,
    ⟨3,11,[1913,11],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,37,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[1979],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨2,3,[1997],[]⟩,
    ⟨3,167,[2003,167],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,43,[],[]⟩,
    ⟨2,13,[2027],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨3,17,[2039,17],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,11,[2063,43,11],[]⟩,
    ⟨2,3,[2069],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,347,[2081,347],[]⟩,
    ⟨2,3,[2087],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩]

  have supplier_census_block_06 : ∀ i : Fin 50,
      let q := 6*(300+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows06[i.val]! = true := by
    decide +kernel

  let supplierCensusRows07 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨3,11,[2111,11],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨3,71,[2129,71],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨3,359,[2153,359],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨3,23,[2207,23],[]⟩,
    ⟨2,3,[2213],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨3,11,[2237,373,11],[]⟩,
    ⟨3,11,[2243,11],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,43,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨3,383,[2297,383],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨3,389,[2333,389],[]⟩,
    ⟨2,3,[2339],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[2357],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩]

  have supplier_census_block_07 : ∀ i : Fin 50,
      let q := 6*(350+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows07[i.val]! = true := by
    decide +kernel

  let supplierCensusRows08 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨2,3,[2411],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨3,101,[2423,101],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,11,[2441,11],[]⟩,
    ⟨2,3,[2447],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨3,41,[2459,41],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,41,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,53,[2531,211,53],[]⟩,
    ⟨1,43,[],[]⟩,
    ⟨3,53,[2543,53],[]⟩,
    ⟨3,17,[2549,17],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨3,11,[2579,43,11],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[2591],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[2609],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,23,[2621,23],[]⟩,
    ⟨1,37,[],[]⟩,
    ⟨3,11,[2633,439,11],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨3,443,[2657,443],[]⟩,
    ⟨2,3,[2663],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,449,[2693,449],[]⟩,
    ⟨2,3,[2699],[]⟩]

  have supplier_census_block_08 : ∀ i : Fin 50,
      let q := 6*(400+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows08[i.val]! = true := by
    decide +kernel

  let supplierCensusRows09 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨3,113,[2711,113],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,23,[2741,457,229,23],[]⟩,
    ⟨1,41,[],[]⟩,
    ⟨2,3,[2753],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,29,[2777,463,29],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨2,3,[2789],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,467,[2801,467],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,47,[2819,47],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨3,11,[2837,11],[]⟩,
    ⟨2,3,[2843],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[2861],[]⟩,
    ⟨1,47,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨2,3,[2879],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,11,[2903],[]⟩,
    ⟨2,7,[2909,97],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨3,17,[2957,17],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨2,3,[2969],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨1,41,[],[]⟩,
    ⟨0,0,[],[]⟩]

  have supplier_census_block_09 : ∀ i : Fin 50,
      let q := 6*(450+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows09[i.val]! = true := by
    decide +kernel

  let supplierCensusRows10 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨3,251,[3011,251],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[3041],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,43,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,37,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨3,257,[3083,257],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨3,131,[3137,523,131],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨2,3,[3167],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨2,3,[3203],[]⟩,
    ⟨3,107,[3209,107],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[3221],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,41,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,17,[3251,271,17],[]⟩,
    ⟨2,3,[3257],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,37,[],[]⟩,
    ⟨3,11,[3299,11],[]⟩]

  have supplier_census_block_10 : ∀ i : Fin 50,
      let q := 6*(500+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows10[i.val]! = true := by
    decide +kernel

  let supplierCensusRows11 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨2,3,[3329],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨2,3,[3347],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,281,[3371,281],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨3,113,[3389,113],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,71,[3407,71],[]⟩,
    ⟨3,569,[3413,569],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,47,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,23,[3449,23],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,17,[3461,577],[]⟩,
    ⟨2,17,[3467],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[3491],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨3,59,[3539,59],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,53,[],[]⟩,
    ⟨3,593,[3557,593],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[3581],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨3,599,[3593,599],[]⟩,
    ⟨1,59,[],[]⟩]

  have supplier_census_block_11 : ∀ i : Fin 50,
      let q := 6*(550+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows11[i.val]! = true := by
    decide +kernel

  let supplierCensusRows12 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[3617],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[3671],[]⟩,
    ⟨3,11,[3677,613,307,11],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,617,[3701,617],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,47,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[3761],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨2,3,[3797],[]⟩,
    ⟨3,317,[3803,317],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,43,[],[]⟩,
    ⟨2,3,[3833],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[3851],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,53,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,647,[3881,647],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,7,[],[]⟩]

  have supplier_census_block_12 : ∀ i : Fin 50,
      let q := 6*(600+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows12[i.val]! = true := by
    decide +kernel

  let supplierCensusRows13 : List SupplierCensusRow := [
    ⟨5,0,[],[]⟩,
    ⟨3,41,[3911,163,41],[]⟩,
    ⟨3,653,[3917,653],[]⟩,
    ⟨2,3,[3923],[]⟩,
    ⟨3,131,[3929,131],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,59,[],[]⟩,
    ⟨1,37,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,41,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,23,[4001,23],[]⟩,
    ⟨3,167,[4007,167],[]⟩,
    ⟨2,3,[4013],[]⟩,
    ⟨3,17,[4019,67,17],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨2,3,[4049],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,17,[4079,17],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,11,[4091,11],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨3,11,[4127,43,11],[]⟩,
    ⟨3,53,[4133,53],[]⟩,
    ⟨2,3,[4139],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,37,[],[]⟩,
    ⟨1,53,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩]

  have supplier_census_block_13 : ∀ i : Fin 50,
      let q := 6*(650+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows13[i.val]! = true := by
    decide +kernel

  let supplierCensusRows14 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨2,3,[4211],[]⟩,
    ⟨4,19,[4217,37],[4217]⟩,
    ⟨1,41,[],[]⟩,
    ⟨2,3,[4229],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,31,[],[]⟩,
    ⟨3,71,[4253,709,71],[]⟩,
    ⟨3,71,[4259,71],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,89,[4271,89],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,11,[4289,11],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,59,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,61,[],[]⟩,
    ⟨2,3,[4337],[]⟩,
    ⟨1,43,[],[]⟩,
    ⟨3,29,[4349,29],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[4373],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[4391],[]⟩,
    ⟨3,23,[4397,733,367,23],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,11,[4421,11],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,743,[4457,743],[]⟩,
    ⟨2,3,[4463],[]⟩,
    ⟨1,41,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[4481],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,11,[],[]⟩]

  have supplier_census_block_14 : ∀ i : Fin 50,
      let q := 6*(700+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows14[i.val]! = true := by
    decide +kernel

  let supplierCensusRows15 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨2,3,[4517],[]⟩,
    ⟨3,29,[4523,29],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨1,47,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,191,[4583,191],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,43,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨3,773,[4637,773],[]⟩,
    ⟨2,3,[4643],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨3,41,[4673,41],[]⟩,
    ⟨2,3,[4679],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,17,[4691,17],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨3,197,[4721,787,197],[]⟩,
    ⟨1,29,[],[]⟩,
    ⟨2,3,[4733],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[4751],[]⟩,
    ⟨1,67,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,17,[4793,17],[]⟩,
    ⟨0,0,[],[]⟩]

  have supplier_census_block_15 : ∀ i : Fin 50,
      let q := 6*(750+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows15[i.val]! = true := by
    decide +kernel

  let supplierCensusRows16 : List SupplierCensusRow := [
    ⟨1,5,[],[]⟩,
    ⟨1,17,[],[]⟩,
    ⟨3,11,[4817,11],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,47,[],[]⟩,
    ⟨1,37,[],[]⟩,
    ⟨1,23,[],[]⟩,
    ⟨1,43,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨2,3,[4877],[]⟩,
    ⟨1,19,[],[]⟩,
    ⟨3,41,[4889,163,41],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨3,41,[4919,41],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨2,3,[4931],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨0,0,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨1,11,[],[]⟩,
    ⟨2,3,[4967],[]⟩,
    ⟨3,83,[4973,829,83],[]⟩,
    ⟨1,13,[],[]⟩,
    ⟨1,5,[],[]⟩,
    ⟨1,7,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩,
    ⟨5,0,[],[]⟩]

  have supplier_census_block_16 : ∀ i : Fin 50,
      let q := 6*(800+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q supplierCensusRows16[i.val]! = true := by
    decide +kernel

  let supplierCensusBlock (b : Fin 17) : List SupplierCensusRow :=
    match b.val with
    | 0 => supplierCensusRows00
    | 1 => supplierCensusRows01
    | 2 => supplierCensusRows02
    | 3 => supplierCensusRows03
    | 4 => supplierCensusRows04
    | 5 => supplierCensusRows05
    | 6 => supplierCensusRows06
    | 7 => supplierCensusRows07
    | 8 => supplierCensusRows08
    | 9 => supplierCensusRows09
    | 10 => supplierCensusRows10
    | 11 => supplierCensusRows11
    | 12 => supplierCensusRows12
    | 13 => supplierCensusRows13
    | 14 => supplierCensusRows14
    | 15 => supplierCensusRows15
    | 16 => supplierCensusRows16
    | _ => []

  have supplierCensusCertified : ∀ b : Fin 17, ∀ i : Fin 50,
      let q := 6*(b.val*50+i.val)+5
      5<q → q<5000 → ¬7∣q+1 →
      supplierCensusCheck {11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943} q (supplierCensusBlock b)[i.val]! = true := by
    intro b
    fin_cases b
    · simpa only [supplierCensusBlock] using supplier_census_block_00
    · simpa only [supplierCensusBlock] using supplier_census_block_01
    · simpa only [supplierCensusBlock] using supplier_census_block_02
    · simpa only [supplierCensusBlock] using supplier_census_block_03
    · simpa only [supplierCensusBlock] using supplier_census_block_04
    · simpa only [supplierCensusBlock] using supplier_census_block_05
    · simpa only [supplierCensusBlock] using supplier_census_block_06
    · simpa only [supplierCensusBlock] using supplier_census_block_07
    · simpa only [supplierCensusBlock] using supplier_census_block_08
    · simpa only [supplierCensusBlock] using supplier_census_block_09
    · simpa only [supplierCensusBlock] using supplier_census_block_10
    · simpa only [supplierCensusBlock] using supplier_census_block_11
    · simpa only [supplierCensusBlock] using supplier_census_block_12
    · simpa only [supplierCensusBlock] using supplier_census_block_13
    · simpa only [supplierCensusBlock] using supplier_census_block_14
    · simpa only [supplierCensusBlock] using supplier_census_block_15
    · simpa only [supplierCensusBlock] using supplier_census_block_16
  have odd := Nat.odd_iff.mp ((prime q hq).1.odd_of_ne_two (prime q hq).2)
  have mod : q%6=5 := by omega
  have qmin : 5<q := by omega
  let b : Fin 17 := ⟨(q/6)/50,by omega⟩
  let i : Fin 50 := ⟨(q/6)%50,by omega⟩
  have value : 6*(b.val*50+i.val)+5=q := by dsimp [b,i]; omega
  have cert := supplierCensusCertified b i (value.symm ▸ qmin) (value.symm ▸ small) (value.symm ▸ distinct)
  rw [value] at cert
  exact supplier_census_check_sound prime balance three seven hq only cert

end BoundedSupplier

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1

-- The fifth power supplies 313 and all odd primes in its seed are 1 modulo 24.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ e →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (a) → Even (e) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    e % 136 ≠ 68 → e % 172 ≠ 86 →
    a % 4 = 2 →
    (¬5∣a) → (∀ r, r.Prime → r∣2^a+1 → r=5 ∨ r%12=1) →
    (∃ q∈P, q∈({11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943}:Finset ℕ) ∧ 3∣q+1 ∧ ¬7∣q+1 ∧
      (9∣a → q=11) ∧ ∃ p∈P, q∣p+1) →
    e%8=4 → (∀ r, r.Prime → r≠2 → r∣1+5^e → r%24=1) → 313∈P → a≤A

-- Divisibility by 64 restricts all odd seed primes to 1 modulo 384.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ e →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (a) → Even (e) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    e % 136 ≠ 68 → e % 172 ≠ 86 →
    a % 4 = 2 →
    (¬5∣a) → (∀ r, r.Prime → r∣2^a+1 → r=5 ∨ r%12=1) →
    (∃ q∈P, q∈({11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943}:Finset ℕ) ∧ 3∣q+1 ∧ ¬7∣q+1 ∧
      (9∣a → q=11) ∧ ∃ p∈P, q∣p+1) →
    64∣e → (∀ r, r.Prime → r≠2 → r∣1+5^e → r%384=1) → a≤A

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 19 (max A B),?_⟩
  intro n hn repeated emin eSieve aSieve evenA evenE has3 has7 alternatives unique35
    no68 no86 low smallSource four
  by_cases small : padicValNat 2 n≤19
  · exact small.trans (le_max_left 19 (max A B))
  let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
  let a := padicValNat 2 n
  let e := n.factorization 5
  obtain ⟨prime,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  have noFiveP : 5∉P := fun h => (Finset.mem_filter.mp h).2 (by decide)
  have simple (p : ℕ) (hp : p∈n.primeFactors) (hp2 : p≠2) (hp5 : p≠5) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,hp⟩,by simpa only [Finset.mem_singleton] using hp5⟩
  have three := simple 3 has3 (by decide) (by decide)
  have seven := simple 7 has7 (by decide) (by decide)
  obtain ⟨q,hq,q2,q5,sourceThree,smallQ⟩ := smallSource
  have hqP := simple q hq q2 q5
  have only (p : ℕ) (hp : p∈P) (d : 3∣p+1) : p=q :=
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) balance).2.2.1 3
      (by decide) (by decide) (by decide) p hp q hqP d sourceThree
  obtain ⟨distinct,_,no5,_,supplier,seedTwo,seedFive⟩ := BoundedSupplier.five_low_suppliers_are_distinct
    prime noFiveP balance low (by omega) emin four hqP sourceThree only
  have named := BoundedSupplier.five_bounded_supplier_candidates prime balance three seven hqP q5 only
    sourceThree smallQ distinct
  have nine (d : 9∣a) : q=11 := BoundedSupplier.five_nine_divides_binary_supplier_eleven prime balance low d only
  have witness : ∃ q∈P, q∈({11,23,29,47,59,113,149,191,227,239,311,383,389,443,479,569,599,617,743,761,887,911,929,941,947,1109,1193,1481,1487,1499,1523,1559,1667,1811,1823,1877,1949,2273,2381,2399,2417,2927,2963,2999,3089,3119,3323,3533,3623,3659,3719,3767,4547,4649,4799,4937,4943}:Finset ℕ) ∧ 3∣q+1 ∧ ¬7∣q+1 ∧
      (9∣a→q=11) ∧ ∃ p∈P, q∣p+1 := ⟨q,hqP,named,sourceThree,distinct,nine,supplier⟩
  by_cases level : e%8=4
  · have seed313 : 313∣1+5^e := (by decide : 313∣1+5^4).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) level)
    have mem313 := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) balance).2.2.2.2.2.2.1
      313 (by decide) (by decide) (by decide) seed313
    exact (hA n hn repeated emin eSieve aSieve evenA evenE has3 has7 alternatives unique35 no68 no86 low
      no5 seedTwo witness level seedFive mem313).trans ((le_max_left A B).trans (le_max_right 19 _))
  · change 4∣e at four
    have eight : 8∣e := by omega
    have no8 := eSieve 8 (by decide)
    have no16 := eSieve 16 (by decide)
    have no32 := eSieve 32 (by decide)
    change e%16≠8 at no8
    change e%32≠16 at no16
    change e%64≠32 at no32
    have large : 64∣e := by omega
    have refined := BoundedSupplier.five_seed_mod_three_eighty_four prime balance (by omega) large only
    exact (hB n hn repeated emin eSieve aSieve evenA evenE has3 has7 alternatives unique35 no68 no86 low
      no5 seedTwo witness large refined).trans ((le_max_right A B).trans (le_max_right 19 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1
