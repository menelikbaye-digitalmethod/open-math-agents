import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3

/-! Exponent restrictions and the odd multiplicities supplied by simple primes on the single-257 branch. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2
-- Credit: @cbastean


/- Divisor obstructions for the dyadic seed of the single-257 case. -/

namespace Charge257

theorem residue_witness (n : ℕ) : n%3=2 → ∃ p : ℕ, p.Prime ∧ p∣n ∧ p%3=2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    by_cases h2 : p%3=2
    · exact ⟨p,hp,dvd_mul_right p a,h2⟩
    have cases : p%3=0 ∨ p%3=1 := by omega
    rw [Nat.mul_mod] at h
    rcases cases with hz|ho
    · simp [hz] at h
    · have ha : a%3=2 := by simpa [ho] using h
      obtain ⟨q,hq,hd,hm⟩ := ih ha
      exact ⟨q,hq,hd.trans (dvd_mul_left a p),hm⟩

theorem odd_lift (x d k : ℕ) : x^d+1 ∣ x^(d*(2*k+1))+1 := by
  rw [pow_mul]
  simpa only [one_pow] using
    (show Odd (2*k+1) from ⟨k,rfl⟩).nat_add_dvd_pow_add_pow (x:=x^d) (y:=1)

theorem excludes_index {a : ℕ} (ha : a%16=8)
    (classify : ∀ p : ℕ, p.Prime → p∣2^a+1 → p%3=2 → p=257) : ¬257∣a := by
  rintro ⟨j,rfl⟩
  have hm : j%16=8 := by simpa only [Nat.mul_mod,show 257%16=1 by decide,one_mul,Nat.mod_mod] using ha
  let D := ((2:ℕ)^(2056:ℕ)+1)/(257*257)
  have r : D%3=2 := by decide +kernel
  have nz : ¬257∣D := by decide +kernel
  have divides : D∣(2:ℕ)^(2056:ℕ)+1 := by decide +kernel
  obtain ⟨p,hp,hpd,hr⟩ := residue_witness D r
  have eq : 257*j=2056*(2*(j/16)+1) := by omega
  have hd : p∣2^(257*j)+1 := eq ▸ hpd.trans (divides.trans (odd_lift 2 2056 (j/16)))
  exact nz ((classify p hp hd hr) ▸ hpd)

theorem valuation_one {a : ℕ} (ha : a%16=8) (no : ¬257∣a) :
    (2^a+1).factorization 257=1 := by
  let _ : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  let k := 2*(a/16)+1
  have he : a=8*k := by dsimp [k]; omega
  have hodd : Odd k := ⟨_,rfl⟩
  have kn : ¬257∣k := fun d => no (he ▸ d.trans (dvd_mul_left k 8))
  have hv := padicValNat.pow_add_pow (show Odd 257 from by decide)
    (by decide : 257∣(2:ℕ)^(8:ℕ)+1) (by decide : ¬257∣(2:ℕ)^(8:ℕ)) hodd
  rw [he,pow_mul,Nat.factorization_def _ (by norm_num : Nat.Prime 257)]
  simp only [one_pow] at hv
  rw [hv,padicValNat.eq_zero_of_not_dvd kn,add_zero]
  change padicValNat 257 257=1
  exact padicValNat.self (by decide)

end Charge257

/- Orders of two modulo the exponent of the repeated component. -/
namespace Charge257

private theorem double_from_factor {d e q : ℕ} (multiple : d∣e)
    (hit : q∣257^d+1) (no : ¬q∣1+257^e) : 2*d∣e := by
  obtain ⟨u,rfl⟩ := multiple
  by_cases even : Even u
  · obtain ⟨k,hk⟩ := even
    exact ⟨k,by rw [hk]; ring⟩
  · have odd : Odd u := Nat.not_even_iff_odd.mp even
    have dvd := odd.nat_add_dvd_pow_add_pow (x:=(257:ℕ)^d) (y:=1)
    simp only [one_pow,←pow_mul] at dvd
    exact False.elim (no (by simpa only [Nat.add_comm 1] using hit.trans dvd))

theorem possible_orders {e : ℕ} (start : 32∣e)
    (bad : ∀ q : ℕ, q%3=2 → ¬2∣q → ¬5∣q → ¬257∣q → ¬q∣1+257^e)
    (no769 : ¬769∣1+257^e) (no319489 : ¬319489∣1+257^e)
    (no786433 : ¬786433∣1+257^e) : e%2048=1024 ∨ 524288∣e := by
  have d5 : 32∣e := start
  have d6 : 64∣e := double_from_factor d5 (q:=65537) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) (bad 65537 (by decide) (by decide) (by decide) (by decide))
  have d7 : 128∣e := double_from_factor d6 (q:=769) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) no769
  have d8 : 256∣e := double_from_factor d7 (q:=19978241) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) (bad 19978241 (by decide) (by decide) (by decide) (by decide))
  have d9 : 512∣e := double_from_factor d8 (q:=25601) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) (bad 25601 (by decide) (by decide) (by decide) (by decide))
  have d10 : 1024∣e := double_from_factor d9 (q:=40961) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) (bad 40961 (by decide) (by decide) (by decide) (by decide))

  by_cases cut : 2048∣e
  swap
  · left
    obtain ⟨k,hk⟩ := d10
    have : e%2048=0 ∨ e%2048=1024 := by omega
    exact this.resolve_left (fun h => cut (Nat.dvd_of_mod_eq_zero h))
  right
  have d11 : 2048∣e := cut
  have d12 : 4096∣e := double_from_factor d11 (q:=114689) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) (bad 114689 (by decide) (by decide) (by decide) (by decide))
  have d13 : 8192∣e := double_from_factor d12 (q:=319489) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) no319489
  have d14 : 16384∣e := double_from_factor d13 (q:=124665857) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) (bad 124665857 (by decide) (by decide) (by decide) (by decide))
  have d15 : 32768∣e := double_from_factor d14 (q:=163841) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) (bad 163841 (by decide) (by decide) (by decide) (by decide))
  have d16 : 65536∣e := double_from_factor d15 (q:=11272193) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) (bad 11272193 (by decide) (by decide) (by decide) (by decide))
  have d17 : 131072∣e := double_from_factor d16 (q:=786433) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) no786433
  have d18 : 262144∣e := double_from_factor d17 (q:=409993217) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) (bad 409993217 (by decide) (by decide) (by decide) (by decide))
  have d19 : 524288∣e := double_from_factor d18 (q:=26214401) (by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    reduce_mod_char) (bad 26214401 (by decide) (by decide) (by decide) (by decide))
  exact d19

end Charge257


/- A simple odd prime that supplies an odd number of factors of 257 has a supplier of its own. -/

namespace Charge257

set_option maxRecDepth 4096 in
theorem product_residue (n : ℕ) : n≠0 →
    (∀ p : ℕ, p.Prime → p∣n → p=2 ∨ p=257 ∨ p%3=1) →
    n ≡ 2^(n.factorization 2+n.factorization 257) [MOD 3] := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp [Nat.ModEq]
  | prime_mul p a hp ih =>
    intro nz classes
    have an : a≠0 := right_ne_zero_of_mul nz
    have ar := ih an (fun r hr hd => classes r hr (hd.trans (dvd_mul_left a p)))
    have pr : p ≡ 2^(p.factorization 2+p.factorization 257) [MOD 3] := by
      rcases classes p hp (dvd_mul_right p a) with hh|hh|hh
      · subst p; decide +kernel
      · subst p; decide +kernel
      · have n2 : ¬2∣p := by
          intro d
          have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d
          subst p; exact (by decide : ¬(2%3=1)) hh
        have n257 : ¬257∣p := by
          intro d
          have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) hp).mp d
          subst p; exact (by decide : ¬(257%3=1)) hh
        rw [Nat.factorization_eq_zero_of_not_dvd n2,Nat.factorization_eq_zero_of_not_dvd n257,zero_add,pow_zero]
        exact hh
    rw [Nat.factorization_mul hp.ne_zero an,Finsupp.add_apply,Finsupp.add_apply]
    rw [show p.factorization 2+a.factorization 2+(p.factorization 257+a.factorization 257)=
      (p.factorization 2+p.factorization 257)+(a.factorization 2+a.factorization 257) by omega,pow_add]
    exact pr.mul ar

theorem odd_charge_mod_four {q : ℕ} (qo : Odd q) (qm : q%3=1)
    (classes : ∀ p : ℕ, p.Prime → p∣q+1 → p=2 ∨ p=257 ∨ p%3=1)
    (charge : Odd ((q+1).factorization 257)) : q%4=3 := by
  by_contra bad
  have qr := Nat.odd_iff.mp qo
  have even : 2∣q+1 := by omega
  have not4 : ¬2^2∣q+1 := by omega
  have low : 0<(q+1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) even
  have hi : ¬2≤(q+1).factorization 2 := fun h => not4 ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr h)
  have val : (q+1).factorization 2=1 :=
    Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)) low
  have modl := product_residue (q+1) (Nat.succ_ne_zero q) classes
  obtain ⟨k,hk⟩ := charge
  have ev : (q+1).factorization 2+(q+1).factorization 257=2*(k+1) := by omega
  rw [ev,pow_mul] at modl
  have tmp := modl.trans ((show 2^2 ≡ 1 [MOD 3] by decide).pow (k+1))
  simp only [one_pow] at tmp
  change (q+1)%3=1 at tmp
  omega

theorem avoids_square_seed {q b e : ℕ} (hp : q.Prime) (qm : q%4=3) (even : Even e) :
    ¬q∣b^e+1 := by
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := even
  intro d
  have h := (ZMod.natCast_eq_zero_iff (b^e+1) q).mpr d
  rw [show e=k*2 by omega,pow_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at h
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left h) qm

end Charge257

namespace Charge257
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem weight_sum {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (hz : 257∉P) (ep : 0<e)
    (E : (2^a+1)*(1+257^e)*∏ p∈P,(p+1) = 2^(a+1)*257^e*∏ p∈P,p)
    (seed : (2^a+1).factorization 257=1) : 1+(∑ p∈P,(p+1).factorization 257)=e := by
  have pr : Nat.Prime 257 := by norm_num
  have v2 : (2^(a+1)).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (by decide : ¬257∣2) (pr.dvd_of_dvd_pow d))
  have vp : (1+257^e).factorization 257=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    exact (by decide : ¬257∣1) ((Nat.dvd_add_left (dvd_pow_self 257 ep.ne')).mp d)
  have vprod : (∏ p∈P,p).factorization 257=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    obtain ⟨p,hp,dp⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp d
    exact hz (((Nat.prime_dvd_prime_iff_eq pr (hP p hp).1).mp dp).symm ▸ hp)
  have vpow : (257^e).factorization 257=e := by simp [pr.factorization_pow]
  have v := congrArg (fun n : ℕ => n.factorization 257) E
  have pn : (∏ p∈P,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have sn : (∏ p∈P,(p+1))≠0 := Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  change ((2^a+1)*(1+257^e)*∏ p∈P,(p+1)).factorization 257 =
    (2^(a+1)*257^e*∏ p∈P,p).factorization 257 at v
  rw [Nat.factorization_mul (by positivity) sn, Nat.factorization_mul (by positivity) pn,
      Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),seed,vp,v2,vpow,vprod] at v
  simpa only [zero_add,add_zero] using v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem constraints {a e : ℕ} {P : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (hz : 257∉P) (h5 : 5∈P) (h19 : 19∈P) (a0 : 0<a) (ha : a%16=8) (ep : 0<e)
    (es : 32∣e) (E : (2^a+1)*(1+257^e)*∏ p∈P,(p+1) = 2^(a+1)*257^e*∏ p∈P,p) :
    ¬257∣a ∧ (2^a+1).factorization 257=1 ∧
    (e%2048=1024 ∨ 524288∣e) ∧ 1+(∑ p∈P,(p+1).factorization 257)=e ∧
    Odd (P.filter (fun p => Odd ((p+1).factorization 257))).card ∧
    ∀ q∈P, Odd ((q+1).factorization 257) → q%4=3 ∧ ∃ r∈P, q<r ∧ q∣r+1 := by
  classical
  have pr : Nat.Prime 257 := by norm_num
  have hK := prime_dvd_prime_pow (e:=e) pr
  have other {p : ℕ} (h : p≠257) : p∉({257}: Finset ℕ) := by simpa
  obtain ⟨s1,s2,s3,s4,_,_,s7,_⟩ := facts hP hK E
  have badres {p : ℕ} (hp : p∈P) (hr : p%3=2) : p=5 :=
    s3 3 (by decide) (by decide) (other (by decide)) p hp 5 h5 (by omega) (by decide)
  have noIndex : ¬257∣a := by
    apply excludes_index ha
    intro p pp pd hr
    by_contra ne
    have p2 : p≠2 := by
      rintro rfl
      exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 a0.ne')).mp pd)
    have pm := s2 p pp p2 (other ne) pd
    have eq := badres pm hr
    subst p
    exact s4 5 (by decide) (by decide) (other (by decide)) pd 19 h19 (by decide)
  have seed := valuation_one ha noIndex
  have ban {p : ℕ} (pp : p.Prime) (pn2 : p≠2) (pnz : p≠257)
      (five : 5∣p+1) (pn19 : p≠19) : ¬p∣1+257^e := by
    intro hit
    have pm := s7 p pp pn2 (other pnz) hit
    exact pn19 (s3 5 (by decide) (by decide) (other (by decide)) p pm 19 h19 five (by decide))
  have cases := possible_orders es (by
    intro D hr d2 d5 dz hit
    obtain ⟨p,pp,pd,rp⟩ := residue_witness D hr
    have p2 : p≠2 := fun h => d2 (h ▸ pd)
    have pz : p≠257 := fun h => dz (h ▸ pd)
    have pm := s7 p pp p2 (other pz) (pd.trans hit)
    exact d5 (badres pm rp ▸ pd))
    (ban (by norm_num : Nat.Prime 769) (by decide) (by decide) (by decide) (by decide))
    (ban (by norm_num : Nat.Prime 319489) (by decide) (by decide) (by decide) (by decide))
    (by
      intro d
      have pm := s7 786433 (by norm_num) (by decide) (other (by decide)) d
      have el := s1 11 (by decide) (by decide) (other (by decide)) 786433 pm (by decide)
      exact (by decide : 11≠5) (badres el (by decide)))
  have ws := weight_sum hP hz ep E seed
  have oddSum : Odd (∑ p∈P,(p+1).factorization 257) := by
    rw [Nat.odd_iff]
    omega
  refine ⟨noIndex,seed,cases,ws,(Finset.odd_sum_iff_odd_card_odd _).mp oddSum,?_⟩
  intro q hq wt
  have qp := (hP q hq).1
  have qc : 257∣q+1 := Nat.dvd_of_factorization_pos (by obtain ⟨k,hk⟩ := wt; omega)
  have big : 19<q := by have := Nat.le_of_dvd (Nat.succ_pos q) qc; omega
  have qr : q%3=1 := by
    have no0 : ¬3∣q := fun h => (ne_of_lt (lt_trans (by decide : 3<19) big)) ((Nat.prime_dvd_prime_iff_eq (by decide) qp).mp h)
    have no2 : q%3≠2 := fun h => (ne_of_gt (lt_trans (by decide : 5<19) big)) (badres hq h)
    omega
  have q4 := odd_charge_mod_four (qp.odd_of_ne_two (hP q hq).2) qr (by
    intro p pp pd
    by_cases eq2 : p=2
    · exact Or.inl eq2
    by_cases eqz : p=257
    · exact Or.inr (Or.inl eqz)
    right; right
    have pm := s1 p pp eq2 (other eqz) q hq pd
    have no0 : ¬3∣p := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp h
      subst p
      omega
    have no2 : p%3≠2 := by
      intro h
      have eq := badres pm h
      subst p
      have := s3 5 (by decide) (by decide) (other (by decide)) q hq 19 h19 pd (by decide)
      omega
    omega) wt
  refine ⟨q4,?_⟩
  have dv : q∣2^(a+1)*257^e*∏ p∈P,p := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p => p) hq) _
  rw [← E] at dv
  rcases qp.dvd_mul.mp dv with d|d
  · rcases qp.dvd_mul.mp d with d|d
    · exact False.elim (avoids_square_seed (b:=2) (e:=a) qp q4 (by clear * - ha; rw [Nat.even_iff]; omega) d)
    · exact False.elim (avoids_square_seed (b:=257) (e:=e) qp q4 (by clear * - es; rw [Nat.even_iff]; omega) (by simpa only [Nat.add_comm 1] using d))
  · obtain ⟨r,hr,hd⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp d
    have rr2 := (hP r hr).1.odd_of_ne_two (hP r hr).2
    have cop := (Nat.coprime_primes Nat.prime_two qp).mpr (hP q hq).2.symm
    have tw : 2∣r+1 := by clear * - rr2; have := Nat.odd_iff.mp rr2; omega
    have le := Nat.le_of_dvd (Nat.succ_pos r) (cop.mul_dvd_of_dvd_of_dvd tw hd)
    exact ⟨r,hr,by clear * - le qp; have := qp.two_le; omega,hd⟩

end Charge257


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The exponent of 257 is an odd multiple of 1024. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n →
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
    (¬257∣padicValNat 2 n) →
    (2^padicValNat 2 n+1).factorization 257=1 →
    1+(∑ q∈P,(q+1).factorization 257)=n.factorization 257 →
    Odd (P.filter (fun q => Odd ((q+1).factorization 257))).card →
    (∀ q∈P, Odd ((q+1).factorization 257) → q%4=3 ∧ ∃ r∈P, q<r ∧ q∣r+1) →
    n.factorization 257%2048=1024 → padicValNat 2 n ≤ A

/-- The exponent of 257 is a multiple of 524288. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n →
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
    (¬257∣padicValNat 2 n) →
    (2^padicValNat 2 n+1).factorization 257=1 →
    1+(∑ q∈P,(q+1).factorization 257)=n.factorization 257 →
    Odd (P.filter (fun q => Odd ((q+1).factorization 257))).card →
    (∀ q∈P, Odd ((q+1).factorization 257) → q%4=3 ∧ ∃ r∈P, q<r ∧ q∣r+1) →
    524288∣n.factorization 257 → padicValNat 2 n ≤ A

theorem recover (original : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3.H2) : H1 ∧ H2 := by
  obtain ⟨A,h⟩ := original
  constructor <;> refine ⟨A,?_⟩ <;> intro n hn hu es ha age n3 n5 n7 n13 n19 P _ _ _ _ _ _ <;> exact h n hn hu es ha age n3 n5 n7 n13 n19

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hu es ha age n3 n5 n7 n13 n19
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated hn.2.ne' hu
  have pr : Nat.Prime 257 := by norm_num
  have hpf : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp ((hu 257).mpr rfl).2.2
  have ne : 257∉P := fun h => (Finset.mem_filter.mp h).2 (by simp)
  have mem {p : ℕ} (hp : p.Prime) (h2 : p≠2) (hz : p≠257) (hd : p∣n) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,
      by simpa using hz⟩
  obtain ⟨index,seed,splitCases,total,count,parents⟩ := Charge257.constraints hP ne
    (mem (by decide : Nat.Prime 5) (by decide) (by decide) n5)
    (mem (by decide : Nat.Prime 19) (by decide) (by decide) n19)
    (lt_of_lt_of_le (by decide : 0<24) age) ha (lt_of_lt_of_le (by decide : 0<2) he2)
    (Nat.dvd_of_mod_eq_zero es) E
  rcases splitCases with h|h
  · exact (hA n hn hu es ha age n3 n5 n7 n13 n19 index seed total count parents h).trans (le_max_left _ _)
  · exact (hB n hn hu es ha age n3 n5 n7 n13 n19 index seed total count parents h).trans (le_max_right _ _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R3
