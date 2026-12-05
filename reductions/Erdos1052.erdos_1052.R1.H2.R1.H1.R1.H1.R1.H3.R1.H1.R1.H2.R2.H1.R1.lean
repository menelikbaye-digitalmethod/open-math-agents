import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2
import Mathlib

/-! Prime factors of the composite residual component of 3^764+1 support distinct ordinary-prime chains. A residue lookup restricts the exponent test for each possible product of small primes to five candidates. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1

open Finset
open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts S_sq prod_primeFactors_pow_self)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- The residual factor is composite. The Fermat witness uses modular exponentiation. -/
private theorem residual_composite : ¬Nat.Prime ((3^764+1)/82) := by
  let C : ℕ := 404412670118735518547219780930428633350034799343354556607794233357798435755298041975196124955590112121161146347816624863502868206251516045260570476342512906589084946663280279079688749254887878566068047287158500471424547440875566793518463528276772900942560588646175460071034931172242195958462029837647418942425862054941771004517087438708138676407442754042044327601
  change ¬C.Prime
  intro pr
  haveI : Fact C.Prime := ⟨pr⟩
  have nz : (2:ZMod C)≠0 := fun h => (by decide : ¬404412670118735518547219780930428633350034799343354556607794233357798435755298041975196124955590112121161146347816624863502868206251516045260570476342512906589084946663280279079688749254887878566068047287158500471424547440875566793518463528276772900942560588646175460071034931172242195958462029837647418942425862054941771004517087438708138676407442754042044327601 ∣ 2)
    ((ZMod.natCast_eq_zero_iff 2 C).mp (by simpa using h))
  have fm : (2:ZMod C)^(C-1)=1 := ZMod.pow_card_sub_one_eq_one nz
  have calcF : (2 : ZMod 404412670118735518547219780930428633350034799343354556607794233357798435755298041975196124955590112121161146347816624863502868206251516045260570476342512906589084946663280279079688749254887878566068047287158500471424547440875566793518463528276772900942560588646175460071034931172242195958462029837647418942425862054941771004517087438708138676407442754042044327601)^404412670118735518547219780930428633350034799343354556607794233357798435755298041975196124955590112121161146347816624863502868206251516045260570476342512906589084946663280279079688749254887878566068047287158500471424547440875566793518463528276772900942560588646175460071034931172242195958462029837647418942425862054941771004517087438708138676407442754042044327600 = (265105782410237678545849834625234826749713135600681592175999158062861760392653222094322916072687697250794760749134857246741033834686078964492426785238989605093260188806581913140567647724484482006949477535636490764117110872048637971589190495397630806706215331009911840009891506471013338852450672529650479911512919044681985021640268034214444532249832102263040055761 : ZMod 404412670118735518547219780930428633350034799343354556607794233357798435755298041975196124955590112121161146347816624863502868206251516045260570476342512906589084946663280279079688749254887878566068047287158500471424547440875566793518463528276772900942560588646175460071034931172242195958462029837647418942425862054941771004517087438708138676407442754042044327601) := by
    reduce_mod_char
  have nr : (265105782410237678545849834625234826749713135600681592175999158062861760392653222094322916072687697250794760749134857246741033834686078964492426785238989605093260188806581913140567647724484482006949477535636490764117110872048637971589190495397630806706215331009911840009891506471013338852450672529650479911512919044681985021640268034214444532249832102263040055761 : ZMod C) ≠ 1 := by
    intro eq
    have modEq := (ZMod.natCast_eq_natCast_iff' 265105782410237678545849834625234826749713135600681592175999158062861760392653222094322916072687697250794760749134857246741033834686078964492426785238989605093260188806581913140567647724484482006949477535636490764117110872048637971589190495397630806706215331009911840009891506471013338852450672529650479911512919044681985021640268034214444532249832102263040055761 1 C).mp
      (by simpa only [Nat.cast_ofNat, Nat.cast_one] using eq)
    exact (by decide +kernel : ¬ (265105782410237678545849834625234826749713135600681592175999158062861760392653222094322916072687697250794760749134857246741033834686078964492426785238989605093260188806581913140567647724484482006949477535636490764117110872048637971589190495397630806706215331009911840009891506471013338852450672529650479911512919044681985021640268034214444532249832102263040055761 % 404412670118735518547219780930428633350034799343354556607794233357798435755298041975196124955590112121161146347816624863502868206251516045260570476342512906589084946663280279079688749254887878566068047287158500471424547440875566793518463528276772900942560588646175460071034931172242195958462029837647418942425862054941771004517087438708138676407442754042044327601 = 1 % 404412670118735518547219780930428633350034799343354556607794233357798435755298041975196124955590112121161146347816624863502868206251516045260570476342512906589084946663280279079688749254887878566068047287158500471424547440875566793518463528276772900942560588646175460071034931172242195958462029837647418942425862054941771004517087438708138676407442754042044327601)) modEq
  exact nr (calcF.symm.trans fm)

set_option maxRecDepth 8192 in
private theorem primitive_seed {q : ℕ} (pr : q.Prime) (d : q∣(3^764+1)/82) :
    1000000 < q ∧ q%1528=1 := by
  let C : ℕ := (3^764+1)/82
  have dq : q∣C := d
  have q2 : q≠2 := by
    intro eq
    subst q
    exact (by decide +kernel : ¬2∣(3^764+1)/82) dq
  have q3 : q≠3 := by
    intro eq
    subst q
    exact (by decide +kernel : ¬3∣(3^764+1)/82) dq
  haveI : Fact q.Prime := ⟨pr⟩
  have hz : (3:ZMod q)≠0 := fun eq => q3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using eq)))
  have nz : (2:ZMod q)≠0 := fun eq => q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using eq)))
  have top : q∣3^764+1 := dq.trans (show ((3^764+1)/82:ℕ)∣3^764+1 from ⟨82,by decide⟩)
  have h := (ZMod.natCast_eq_zero_iff _ q).mpr top
  push_cast at h
  have minus : (3:ZMod q)^764 = -1 := eq_neg_of_add_eq_zero_left h
  let v := orderOf (3:ZMod q)
  have dv : v∣1528 := orderOf_dvd_of_pow_eq_one (by
    rw [show 1528=764*2 by decide,pow_mul,minus]; norm_num)
  have nd : ¬v∣764 := by
    intro e
    have one : (3:ZMod q)^764=1 := orderOf_dvd_iff_pow_eq_one.mp e
    exact nz (by linear_combination minus-one)
  have ne : v≠8 := by
    intro eq
    have h8 : (3:ZMod q)^8=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [←eq])
    have congr : 3^8 ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h8)
    have sq : q∣6560 := congr.symm.dvd'
    have common := Nat.dvd_gcd dq sq
    have g : Nat.gcd C 6560 = 1 := by decide +kernel
    rw [g] at common
    exact pr.not_dvd_one common
  have le := Nat.le_of_dvd (by decide : 0<1528) dv
  have tab : ∀ n ∈ range 1529, n∣1528 → ¬n∣764 → n≠8 → n=1528 := by decide +kernel
  have val := tab v (mem_range.mpr (by omega)) dv nd ne
  have od : v∣q-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  rw [val] at od
  obtain ⟨t,ht⟩ := od
  have ge := pr.two_le
  have eq : q=1+1528*t := by omega
  have far : 1000000 < q := by
    by_contra! small
    have tab' : ∀ t ∈ Icc 1 654, ¬(1+1528*t)∣((3^764+1)/82:ℕ) := by decide +kernel
    exact tab' t (mem_Icc.mpr ⟨by omega,by omega⟩) (eq ▸ dq)
  exact ⟨far,by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
/-- The residue of the product of small prime factors determines j modulo 190. -/
private theorem screen_shifts {q j : ℕ} (W : Finset ℕ)
    (sub : W ⊆ ({5,7,11,13,17,19,23,29,31,37,41,43}:Finset ℕ))
    (jl : j≤764) (ql : 1 < q) (res : q%1528=1) (shape : 1+q=2*3^j*(∏ z ∈ W,z)) :
    ¬q∣((3^764+1)/82:ℕ) := by
  classical
  let low : Finset ℕ := {5,7,11,13,17}
  let high : Finset ℕ := {19,23,29,31,37,41,43}
  let logs : Array ℕ := #[190,0,190,189,190,70,190,190,190,188,190,190,190,58,190,69,190,122,190,190,190,190,190,161,190,140,190,187,190,190,190,190,190,190,190,190,190,190,190,57,190,190,190,167,190,68,190,190,190,38,190,121,190,190,190,190,190,190,190,131,190,190,190,190,190,128,190,87,190,160,190,190,190,190,190,139,190,24,190,83,190,186,190,190,190,2,190,190,190,190,190,190,190,190,190,190,190,78,190,190,190,190,190,53,190,190,190,145,190,76,190,190,190,190,190,41,190,56,190,190,190,10,190,190,190,20,190,190,190,166,190,190,190,28,190,67,190,190,190,190,190,190,190,190,190,190,190,37,190,34,190,190,190,120,190,190,190,190,190,190,190,190,190,51,190,190,190,190,190,116,190,190,190,190,190,190,190,130,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,16,190,127,190,110,190,143,190,86,190,31,190,190,190,159,190,14,190,7,190,190,190,47,190,74,190,190,190,180,190,175,190,138,190,125,190,190,190,23,190,190,190,190,190,82,190,63,190,156,190,185,190,108,190,190,190,190,190,101,190,190,190,1,190,190,190,59,190,190,190,141,190,190,190,190,190,168,190,39,190,190,190,190,190,88,190,190,190,84,190,3,190,190,190,79,190,54,190,77,190,42,190,11,190,190,190,29,190,190,190,190,190,190,190,190,190,52,190,117,190,190,190,190,190,190,190,17,190,144,190,190,190,8,190,75,190,176,190,190,190,190,190,157,190,190,190,190,190,60,190,190,190,40,190,89,190,4,190,55,190,12,190,190,190,190,190,190,190,18,190,9,190,190,190,190,190,190,190,5,190,190,190,19,190,190,190,190,190,190,190,95,190,94,190,165,190,190,190,93,190,190,190,153,190,164,190,27,190,190,190,190,190,66,190,45,190,92,190,190,190,190,190,190,190,190,190,190,190,152,190,190,190,72,190,163,190,190,190,133,190,26,190,190,190,190,190,190,190,36,190,190,190,190,190,33,190,182,190,65,190,190,190,190,190,44,190,119,190,178,190,91,190,190,190,97,190,190,190,190,190,190,190,190,190,190,190,173,190,190,190,190,190,148,190,190,190,50,190,171,190,190,190,190,190,136,190,151,190,190,190,105,190,190,190,115,190,190,190,71,190,190,190,123,190,162,190,190,190,190,190,190,190,190,190,190,190,132,190,129,190,190,190,25,190,190,190,190,190,190,190,190,190,146,190,190,190,190,190,21,190,190,190,190,190,190,190,35,190,190,190,190,190,190,190,190,190,190,190,190,190,190,190,111,190,32,190,15,190,48,190,181,190,126,190,190,190,64,190,109,190,102,190,190,190,142,190,169,190,190,190,85,190,80,190,43,190,30,190,190,190,118,190,190,190,190,190,177,190,158,190,61,190,90,190,13,190,190,190,190,190,6,190,190,190,96,190,190,190,154,190,190,190,46,190,190,190,190,190,73,190,134,190,190,190,190,190,183,190,190,190,179,190,98,190,190,190,174,190,149,190,172,190,137,190,106,190,190,190,124,190,190,190,190,190,190,190,190,190,147,190,22,190,190,190,190,190,190,190,112,190,49,190,190,190,103,190,170,190,81,190,190,190,190,190,62,190,190,190,190,190,155,190,190,190,135,190,184,190,99,190,150,190,107,190,190,190,190,190,190,190,113,190,104,190,190,190,190,190,190,190,100,190,190,190,114,190,190,190,190,190,190]
  let left := W.filter (fun p => p∈low)
  let right := W.filter (fun p => p∉low)
  let M := ∏ z ∈ W,z
  have jlft : left⊆low := fun _ h => (mem_filter.mp h).2
  have jrgt : right⊆high := by
    intro z hz
    have all := sub (mem_filter.mp hz).1
    have no := (mem_filter.mp hz).2
    simp only [low,Finset.mem_insert,Finset.mem_singleton] at no
    simp only [Finset.mem_insert,Finset.mem_singleton] at all
    simp only [high,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have weights : (∏ z ∈ left,z)*(∏ z ∈ right,z)=M :=
    prod_filter_mul_prod_filter_not W (fun z => z∈low) (fun z => z)
  have pair : 2*(3^j*M) ≡ 2*1 [MOD 2*764] := by
    have old : q ≡ 1 [MOD 1528] := res
    calc
      2*(3^j*M) = 1+q := by simpa only [mul_assoc] using shape.symm
      _ ≡ 1+1 [MOD 1528] := old.add_left 1
  have congr : 3^j*M ≡ 1 [MOD 764] := Nat.ModEq.mul_left_cancel' (by decide : 2≠0) pair
  have inv : 255^j*3^j ≡ 1 [MOD 764] := by
    rw [←mul_pow]
    simpa using (show 255*3 ≡ 1 [MOD 764] by decide).pow j
  have rev : M ≡ 255^j [MOD 764] := calc
    M = 1*M := (one_mul M).symm
    _ ≡ (255^j*3^j)*M [MOD 764] := inv.symm.mul_right M
    _ = 255^j*(3^j*M) := mul_assoc .. 
    _ ≡ 255^j*1 [MOD 764] := congr.mul_left _
    _ = 255^j := mul_one _
  have periodic : 255^j ≡ 255^(j%190) [MOD 764] := calc
    _ = (255^190)^(j/190)*255^(j%190) := by
      rw [←pow_mul,←pow_add,show 190*(j/190)+j%190=j by omega]
    _ ≡ 1^(j/190)*255^(j%190) [MOD 764] :=
      ((show 255^190 ≡ 1 [MOD 764] by decide).pow _).mul_right _
    _ = _ := by simp
  have index : ∀ s : Fin 190, logs[(255^s.val)%764]! = s.val := by
    dsimp only [logs]
    decide +kernel
  have mod : M%764=(255^(j%190))%764 := rev.trans periodic
  have ij : logs[M%764]! = j%190 := by rw [mod]; exact index ⟨j%190,Nat.mod_lt _ (by decide)⟩
  let guard (b : ℕ) := ∀ U∈high.powerset, ∀ t : Fin 5,
    let m := b*(∏ z ∈ U,z)
    let e := 190*t.val+logs[m%764]!
    let v := 2*3^e*m-1
    1 < v → ¬v∣((3^764+1)/82:ℕ)
  have values : ∀ L∈low.powerset, (∏ z ∈ L,z)∈([1,5,7,11,13,17,35,55,65,85,77,91,119,143,187,221,385,455,595,715,935,1105,1001,1309,1547,2431,5005,6545,7735,12155,17017,85085]:List ℕ) := by
    dsimp only [low]
    decide +kernel
  have verify : ∀ b∈([1,5,7,11,13,17,35,55,65,85,77,91,119,143,187,221,385,455,595,715,935,1105,1001,1309,1547,2431,5005,6545,7735,12155,17017,85085]:List ℕ), guard b := by
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [guard,high,logs] <;> decide +kernel
  have block := verify _ (values left (mem_powerset.mpr jlft)) right (mem_powerset.mpr jrgt)
    ⟨j/190,by omega⟩
  dsimp only at block
  rw [weights,ij,show 190*(j/190)+j%190=j by omega] at block
  have id : 2*3^j*M-1=q := by change 1+q=2*3^j*M at shape; omega
  rw [id] at block
  exact block ql

set_option maxRecDepth 8192 in
private theorem large_child {q : ℕ} (pr : q.Prime) (d : q∣((3^764+1)/82:ℕ)) (res : q%1528=1)
    (simple : ∀ z : ℕ, z.Prime → z≠2 → z≠3 → ¬z*z∣1+q) :
    ∃ z : ℕ, z.Prime ∧ 43 < z ∧ z∣1+q := by
  classical
  let s := 1+q
  let W := (s.primeFactors.erase 2).erase 3
  let U := insert 2 (insert 3 W)
  let j := s.factorization 3
  have pos : 0 < s := by dsimp [s]; omega
  have v4 : s%4=2 := by dsimp [s]; omega
  have d2 : 2∣s := by omega
  have e2 : s.factorization 2=1 := by
    have lo := Nat.prime_two.factorization_pos_of_dvd pos.ne' d2
    have up : ¬ 2 ≤ s.factorization 2 := fun h =>
      (show ¬4∣s by omega) (show 2^2 ∣ s from (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr h)
    omega
  have get (z : ℕ) (hz : z∈W) : z∈s.primeFactors ∧ z≠2 ∧ z≠3 :=
    ⟨mem_of_mem_erase (mem_of_mem_erase hz),ne_of_mem_erase (mem_of_mem_erase hz),ne_of_mem_erase hz⟩
  have e1 (z : ℕ) (hz : z∈W) : s.factorization z=1 := by
    obtain ⟨hit,n2,n3⟩ := get z hz
    have zp := Nat.prime_of_mem_primeFactors hit
    have lo := zp.factorization_pos_of_dvd pos.ne' (Nat.dvd_of_mem_primeFactors hit)
    have up : ¬ 2 ≤ s.factorization z := fun hh => simple z zp n2 n3 (by
      rw [←pow_two]; exact (zp.pow_dvd_iff_le_factorization pos.ne').mpr hh)
    omega
  have sub : s.primeFactors⊆U := by
    intro z hz
    by_cases two : z=2
    · exact mem_insert.mpr (Or.inl two)
    by_cases three : z=3
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl three))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨three,mem_erase.mpr ⟨two,hz⟩⟩))
  have product : (∏ z ∈ U,z^s.factorization z)=s := calc
    _ = ∏ z ∈ s.primeFactors,z^s.factorization z := by
      symm
      apply prod_subset sub
      intro z _ out
      have e : s.factorization z=0 := by
        by_contra ne
        exact out (Finsupp.mem_support_iff.mpr ne)
      rw [e,pow_zero]
    _ = _ := prod_primeFactors_pow_self pos.ne'
  have no3 : 3∉W := notMem_erase _ _
  have no2 : 2∉insert 3 W := by
    intro h
    rcases mem_insert.mp h with bad | h
    · omega
    · exact (get 2 h).2.1 rfl
  have idW : (∏ z ∈ W,z^s.factorization z)=∏ z ∈ W,z := prod_congr rfl (fun z h => by rw [e1 z h,pow_one])
  change (∏ z ∈ insert 2 (insert 3 W),z^s.factorization z)=s at product
  rw [prod_insert no2,prod_insert no3,e2,pow_one,idW] at product
  have shape : 1+q=2*3^j*(∏ z ∈ W,z) := by dsimp only [j]; rw [mul_assoc]; exact product.symm
  have jl : j≤764 := by
    have qcap := Nat.le_of_dvd (by decide : 0 < (3^764+1)/82) d
    have part : 3^j∣s := (Nat.prime_three.pow_dvd_iff_le_factorization pos.ne').mpr le_rfl
    have val := Nat.le_of_dvd pos part
    by_contra! bad
    have lo := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 765≤j by omega)
    have numeric : (3^764+1)/82+1 < (3:ℕ)^765 := by decide
    dsimp [s] at val
    omega
  by_contra none
  have allowed : W⊆({5,7,11,13,17,19,23,29,31,37,41,43}:Finset ℕ) := by
    intro z hz
    obtain ⟨hit,two,three⟩ := get z hz
    have zp := Nat.prime_of_mem_primeFactors hit
    have lo : z≤43 := by
      by_contra! big
      exact none ⟨z,zp,big,Nat.dvd_of_mem_primeFactors hit⟩
    have tab : ∀ z ∈ range 44, z.Prime → z≠2 → z≠3 →
        z∈({5,7,11,13,17,19,23,29,31,37,41,43}:Finset ℕ) := by decide +kernel
    exact tab z (mem_range.mpr (by omega)) zp two three
  exact screen_shifts W allowed jl pr.one_lt res shape d

private theorem parity_seeds (m : ℕ) :
    (Even m → ¬11∣2^m+1) ∧ (Odd m → ¬5∣2^m+1) := by
  have reduce (l t : ℕ) (per : 2^t ≡ 1 [MOD l]) : 2^m ≡ 2^(m%t) [MOD l] := calc
    _ = (2^t)^(m/t)*2^(m%t) := by
      rw [←pow_mul,←pow_add,show t*(m/t)+m%t=m by exact (Nat.add_comm _ _).trans (Nat.mod_add_div m t)]
    _ ≡ 1^(m/t)*2^(m%t) [MOD l] := (per.pow _).mul_right _
    _ = _ := by simp
  constructor
  · intro even d
    have par := Nat.even_iff.mp even
    have con := (reduce 11 10 (by decide)).add_right 1
    have bad : 11∣2^(m%10)+1 := Nat.modEq_zero_iff_dvd.mp (con.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
    have tab : ∀ j : Fin 10, j.val%2=0 → ¬11∣2^j.val+1 := by decide
    exact tab ⟨m%10,Nat.mod_lt _ (by decide)⟩ (by change m%10%2=0; rwa [Nat.mod_mod_of_dvd m (by decide : 2∣10)]) bad
  · intro odd d
    have par := Nat.odd_iff.mp odd
    have con := (reduce 5 4 (by decide)).add_right 1
    have bad : 5∣2^(m%4)+1 := Nat.modEq_zero_iff_dvd.mp (con.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
    have tab : ∀ j : Fin 4, j.val%2=1 → ¬5∣2^j.val+1 := by decide
    exact tab ⟨m%4,Nat.mod_lt _ (by decide)⟩ (by change m%4%2=1; rwa [Nat.mod_mod_of_dvd m (by decide : 2∣4)]) bad

set_option maxRecDepth 8192 in
private theorem fixed_structure {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=764) (h5 : 5∣n) (h11 : 11∣n) :
    let C : ℕ := (3^764+1)/82
    let good := fun q z : ℕ => q.Prime ∧ 1000000 < q ∧ q%1528=1 ∧ q∣C ∧ q∣n ∧
      z.Prime ∧ 43 < z ∧ z∣q+1 ∧ z∣n ∧ ¬z∣C
    (∃ q t z w, q≠t ∧ z≠w ∧ good q z ∧ good t w) ∧
    (Even (n.factorization 2) → ∃ u : ℕ, u.Prime ∧ u≠2 ∧ u≠3 ∧ u∣n ∧ 11∣u+1) ∧
    (Odd (n.factorization 2) → ∃ u : ℕ, u.Prime ∧ u≠2 ∧ u≠3 ∧ u∣n ∧ 5∣u+1) := by
  classical
  let C : ℕ := (3^764+1)/82
  let m := n.factorization 2
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({3}:Finset ℕ))
  have n0 := hn.2.ne'
  have simple (z : ℕ) (hz : z∈n.primeFactors) (n2 : z≠2) (n3 : z≠3) : n.factorization z=1 := by
    have pr := Nat.prime_of_mem_primeFactors hz
    have lo := pr.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hz)
    have no : ¬2≤n.factorization z := fun h => n3 ((hu z).mp ⟨pr,n2,(pr.pow_dvd_iff_le_factorization n0).mpr h⟩)
    omega
  have three : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0),n0⟩
  obtain ⟨pr,E⟩ := kernel_balance_one hn three (by decide) simple
  rw [he] at E
  change (∀ p∈P, p.Prime ∧ p≠2) at pr
  change (2^m+1)*(1+3^764)*(∏ p ∈ P,(p+1))=2^(m+1)*3^764*∏ p ∈ P,p at E
  have core (p : ℕ) (pp : p.Prime) (dvd : p∣3^764) : p∈({3}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow dvd))
  obtain ⟨close,_,unique,_,_,sq,seed,away⟩ := facts pr core E
  have dvdN {q : ℕ} (hq : q∈P) : q∣n := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hq).1)
  have cd : C∣1+3^764 := ⟨82,by decide⟩
  have useed {q : ℕ} (qp : q.Prime) (qd : q∣C) : q∈P := by
    have big := (primitive_seed qp qd).1
    exact seed q qp (by omega) (by simpa using (show q≠3 by omega)) (qd.trans cd)
  have pair_member {q : ℕ} (qp : q.Prime) (qd : q∣C) :
      ∃ z∈P, 43 < z ∧ z∣1+q ∧ ¬z∣C := by
    have qm := useed qp qd
    obtain ⟨z,zp,big,zd⟩ := large_child qp qd (primitive_seed qp qd).2
      (fun z zp h2 h3 => by simpa only [Nat.add_comm 1 q] using sq z zp h2 (by simpa using h3) q qm)
    have z2 : z≠2 := by omega
    have z3 : z∉({3}:Finset ℕ) := by simpa using (show z≠3 by omega)
    refine ⟨z,close z zp z2 z3 q qm (by simpa [Nat.add_comm] using zd),big,zd,?_⟩
    exact fun zc => away z zp z2 z3 (zc.trans cd) q qm (by simpa [Nat.add_comm] using zd)
  let q := C.minFac
  have qp : q.Prime := Nat.minFac_prime (by decide : C≠1)
  obtain ⟨b,hb⟩ := Nat.minFac_dvd C
  have qd : q∣C := Nat.minFac_dvd C
  have nb : b≠1 := by
    intro one
    have eq : C=q := by simpa only [one,mul_one] using hb
    apply residual_composite
    change C.Prime
    rwa [eq]
  let t := b.minFac
  have tp : t.Prime := Nat.minFac_prime nb
  have tb : t∣b := Nat.minFac_dvd b
  have td : t∣C := by rw [hb]; exact tb.trans (dvd_mul_left _ _)
  have distinct : q≠t := by
    intro eq
    have dqq : q*q∣C := by rw [hb]; exact mul_dvd_mul_left _ (by simpa only [eq] using tb)
    have no := S_sq pr core E qp (by have := (primitive_seed qp qd).1; omega)
      (by have := (primitive_seed qp qd).1; simpa using (show q≠3 by omega))
    exact no (((dqq.trans cd).mul_left (2^m+1)).mul_right _)
  obtain ⟨z,hz,zb,zd,zc⟩ := pair_member qp qd
  obtain ⟨w,hw,wb,wd,wc⟩ := pair_member tp td
  have zw : z≠w := by
    rintro rfl
    exact distinct (unique z (pr z hz).1 (pr z hz).2 (mem_filter.mp hz).2 q (useed qp qd) t (useed tp td)
      (by simpa [Nat.add_comm] using zd) (by simpa [Nat.add_comm] using wd))
  have supply (d : ℕ) (dp : d.Prime) (n2 : d≠2) (n3 : d≠3) (dn : d∣n)
      (dc : ¬ d∣1+3^764) (db : ¬d∣2^m+1) :
      ∃ u : ℕ, u.Prime ∧ u≠2 ∧ u≠3 ∧ u∣n ∧ d∣u+1 := by
    have dm : d∈P := mem_filter.mpr ⟨mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨dp,dn,n0⟩⟩,by simpa using n3⟩
    have rhs : d∣2^(m+1)*3^764*∏ p ∈ P,p := (dvd_prod_of_mem (fun p => p) dm).mul_left _
    rw [←E] at rhs
    have last := (dp.dvd_mul.mp rhs).resolve_left (fun bad => (dp.dvd_mul.mp bad).elim db dc)
    obtain ⟨u,um,du⟩ := (dp.prime.dvd_finsetProd_iff _).mp last
    exact ⟨u,(pr u um).1,(pr u um).2,by simpa using (mem_filter.mp um).2,dvdN um,du⟩
  refine ⟨⟨q,t,z,w,distinct,zw,?_,?_⟩,?_,?_⟩
  · exact ⟨qp,(primitive_seed qp qd).1,(primitive_seed qp qd).2,qd,dvdN (useed qp qd),
      (pr z hz).1,zb,by simpa [Nat.add_comm] using zd,dvdN hz,zc⟩
  · exact ⟨tp,(primitive_seed tp td).1,(primitive_seed tp td).2,td,dvdN (useed tp td),
      (pr w hw).1,wb,by simpa [Nat.add_comm] using wd,dvdN hw,wc⟩
  · exact fun ev => supply 11 (by decide) (by decide) (by decide) h11 (by decide) ((parity_seeds m).1 ev)
  · exact fun od => supply 5 (by decide) (by decide) (by decide) h5 (by decide) ((parity_seeds m).2 od)

/-- Even binary exponent: a simple prime supplies eleven, in addition to the two large seed branches. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 11 ∣ n →     let C : ℕ := (3^764+1)/82
    let good := fun q z : ℕ => q.Prime ∧ 1000000 < q ∧ q%1528=1 ∧ q∣C ∧ q∣n ∧
      z.Prime ∧ 43 < z ∧ z∣q+1 ∧ z∣n ∧ ¬z∣C
    (∃ q t z w, q≠t ∧ z≠w ∧ good q z ∧ good t w) →
    Even (n.factorization 2) → (∃ u : ℕ, u.Prime ∧ u≠2 ∧ u≠3 ∧ u∣n ∧ 11∣u+1) → padicValNat 2 n ≤ A

/-- Odd binary exponent: a simple prime supplies five, in addition to the two large seed branches. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 11 ∣ n →     let C : ℕ := (3^764+1)/82
    let good := fun q z : ℕ => q.Prime ∧ 1000000 < q ∧ q%1528=1 ∧ q∣C ∧ q∣n ∧
      z.Prime ∧ 43 < z ∧ z∣q+1 ∧ z∣n ∧ ¬z∣C
    (∃ q t z w, q≠t ∧ z≠w ∧ good q z ∧ good t w) →
    Odd (n.factorization 2) → (∃ u : ℕ, u.Prime ∧ u≠2 ∧ u≠3 ∧ u∣n ∧ 5∣u+1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B,?_⟩
  intro n hn hu he residues h5 h11
  obtain ⟨witness,ev,od⟩ := fixed_structure hn hu he h5 h11
  rcases Nat.even_or_odd (n.factorization 2) with h | h
  · exact (ha n hn hu he residues h5 h11 witness h (ev h)).trans (le_max_left _ _)
  · exact (hb n hn hu he residues h5 h11 witness h (od h)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1
