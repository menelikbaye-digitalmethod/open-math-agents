import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2

/-! The unique sources of 5 and 7 for the two Fermat-prime repeated cores.
The squarefree seed product contains no prime congruent to 2 modulo 3.
The source equations below remove the forced primes and both compulsory shifts. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H3_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow exists_prime_mod3 kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem seven_avoids_square {x k : ℕ} (he : Even k) : ¬7 ∣ x^k+1 := by
  obtain ⟨d,rfl⟩ := he
  rw [pow_add]
  have small : ∀ r : Fin 7, (r.val*r.val+1)%7 ≠ 0 := by decide
  have h := small ⟨x^d%7,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h

private theorem five_avoids_binary {a : ℕ} (ha : 4 ∣ a) : ¬5 ∣ 2^a+1 := by
  obtain ⟨k,rfl⟩ := ha
  have h := (show 2^4 ≡ 1 [MOD 5] from by decide).pow k
  rw [one_pow,← pow_mul] at h
  change (2^(4*k))%5 = 1 at h
  omega

private theorem odd_seed {z e : ℕ} (hz : z.Prime) (hzv : z=17 ∨ z=257) (he : Even e)
    (honly : ∀ q : ℕ, q.Prime → q≠2 → q≠z → q ∣ 1+z^e → q%3=2 → q=5)
    (h25 : ¬5*5 ∣ 1+z^e) :
    ¬5 ∣ 1+z^e := by
  obtain ⟨s,rfl⟩ := he
  have hz12 : z*z ≡ 1 [MOD 12] := by rcases hzv with rfl|rfl <;> decide
  have hpow := hz12.pow s
  rw [one_pow, mul_pow, ←pow_add] at hpow
  change z^(s+s)%12=1 at hpow
  rintro ⟨t, ht⟩
  have ht2 : t%12=10 := by omega
  have spec : 1+z^(s+s)=10*(t/2) := by omega
  obtain ⟨q,hq,hd,hr⟩ := exists_prime_mod3 (t/2) (by omega)
  have hd' : q ∣ 1+z^(s+s) := spec ▸ hd.mul_left _
  have hq2 : q≠2 := by rintro rfl; omega
  have hqz : q≠z := by
    intro eq
    subst q
    have hs : s+s≠0 := by rintro h; rw [h] at ht; norm_num at ht; omega
    have hzdiv := dvd_pow_self z hs
    exact hz.not_dvd_one ((Nat.dvd_add_iff_left hzdiv).mpr hd')
  have five := honly q hq hq2 hqz hd' hr
  subst q
  obtain ⟨k,hk⟩ := hd
  exact h25 ⟨2*k, by omega⟩

private theorem supplies {c a z e : ℕ} {P : Finset ℕ} (hc : c.Prime) (hcP : c∈P)
    (hb : ¬c∣2^a+1) (ho : ¬c∣1+z^e)
    (E : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1)) = 2^(a+1)*z^e*∏ p∈P,p) :
    ∃ u∈P, c∣u+1 := by
  have h : c ∣ (2^a+1)*(1+z^e)*(∏ p∈P,(p+1)) := E ▸ (Finset.dvd_prod_of_mem (fun p:ℕ => p) hcP).mul_left _
  rcases hc.dvd_mul.mp h with h | h
  · exact ((hc.dvd_mul.mp h).elim hb ho).elim
  · exact (Prime.dvd_finsetProd_iff hc.prime _).mp h

private theorem no_small_pair {a z e : ℕ} {U : Finset ℕ}
    (hU : ∀ p∈U, p.Prime)
    (E : 64 * (2^a+1)*(1+z^e)*(∏ q∈U,(q+1)) = 2^(a+1)*35*z^e*∏ q∈U,q)
    (hz : 0 < z) : ¬(19∈U ∧ 13∈U) := by
  rintro ⟨h19,h13⟩
  let T : Finset ℕ := {19,13}
  have sub : T⊆U := by
    intro q hq
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl <;> assumption
  let V := U \ T
  have split (f : ℕ → ℕ) : (∏q∈U,f q) = (∏q∈T,f q)*(∏q∈V,f q) := by
    rw [mul_comm, Finset.prod_sdiff sub]
  rw [split (fun q => q+1),split (fun q => q)] at E
  have t1 : (∏q∈T,(q+1))=280 := by decide
  have t2 : (∏q∈T,q)=247 := by decide
  rw [t1,t2,pow_succ] at E
  have vpos : 0 < ∏q∈V,q := Finset.prod_pos fun q hq => (hU q (Finset.mem_sdiff.mp hq).1).pos
  have v : (∏q∈V,q) ≤ ∏q∈V,(q+1) := Finset.prod_le_prod' fun q _ => Nat.le_succ q
  have lo := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right (2^a) 1) (Nat.le_add_left (z^e) 1)) v
  have pos : 0 < 2^a * z^e * ∏ q∈V,q := by positivity
  nlinarith only [E,lo,pos]

private theorem binary_valuation {j z d : ℕ} (pair : (j=4 ∧ z=17) ∨ (j=8 ∧ z=257))
    (hd : Odd d) (hz : z.Prime)
    (only : ∀ q : ℕ, q.Prime → q ∣ 2^(j*d)+1 → q%3=2 → q=z) :
    ¬z∣d ∧ (2^(j*d)+1).factorization z=1 := by
  have hj : 2^j+1=z := by rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  let X := 2^(j*z)+1
  let Y := X/(z*z)
  have cert : X=z*z*Y ∧ Y%3=2 ∧ ¬z∣Y := by
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have no : ¬z∣d := by
    rintro ⟨k,hk⟩
    have oddk : Odd k := (Nat.odd_mul.mp (hk ▸ hd)).2
    obtain ⟨q,hq,hy,hr⟩ := exists_prime_mod3 Y cert.2.1
    have hxy : Y∣X := cert.1 ▸ dvd_mul_left Y _
    have hx : X∣2^(j*d)+1 := by
      have h := oddk.nat_add_dvd_pow_add_pow (2^(j*z)) 1
      simpa [X, hk, ←pow_mul, Nat.mul_assoc] using h
    exact cert.2.2 (only q hq (hy.trans (hxy.trans hx)) hr ▸ hy)
  refine ⟨no,?_⟩
  have : Fact z.Prime := ⟨hz⟩
  have two : z≠2 := by rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have nz : ¬z∣2^j := by rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have lift := padicValNat.pow_add_pow (x:=2^j) (y:=1) (hz.odd_of_ne_two two)
    (hj ▸ dvd_refl _) nz hd
  simpa only [Nat.factorization_def _ hz, one_pow, ←pow_mul, hj, padicValNat.self hz.one_lt,
    padicValNat.eq_zero_of_not_dvd no, Nat.add_zero] using lift

set_option maxRecDepth 4096 in
private theorem excludes_three {j z d : ℕ} {P : Finset ℕ}
    (pair : (j=4 ∧ z=17) ∨ (j=8 ∧ z=257)) (odd : Odd d)
    (root : ∀ c : ℕ, c.Prime → c≠2 → c∉({z}:Finset ℕ) → c∣2^(j*d)+1 → c∈P)
    (simple : ∀ c : ℕ, c.Prime → c≠2 → c∉({z}:Finset ℕ) → ∀ p∈P, ¬c*c∣p+1) :
    ¬3∣d := by
  rintro ⟨k,hk⟩
  have oddk := (Nat.odd_mul.mp (hk ▸ odd)).2
  have div : 2^(j*3)+1 ∣ 2^(j*d)+1 := by
    simpa [hk, ←pow_mul, Nat.mul_assoc] using oddk.nat_add_dvd_pow_add_pow (2^(j*3)) 1
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hp := root 241 (by decide) (by decide) (by decide) ((show 241∣2^(4*3)+1 by decide).trans div)
    exact simple 11 (by decide) (by decide) (by decide) 241 hp (by decide)
  · have hp := root 97 (by decide) (by decide) (by decide) ((show 97∣2^(8*3)+1 by decide).trans div)
    exact simple 7 (by decide) (by decide) (by decide) 97 hp (by decide)

private theorem seed_properties {j d z e : ℕ} {P : Finset ℕ} (hz : z.Prime)
    (pair : (j=4 ∧ z=17) ∨ (j=8 ∧ z=257)) (odd : Odd d) (even : Even e) (he : 2≤e)
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (h5 : 5∈P)
    (E : (2^(j*d)+1)*(1+z^e)*(∏ p∈P,(p+1)) = 2^(j*d+1)*z^e*∏ p∈P,p) :
    let X := (2^(j*d)+1)/z
    let Y := (1+z^e)/2
    ¬3∣d ∧ ¬z∣d ∧ 4∣e ∧ z*X=2^(j*d)+1 ∧ 2*Y=1+z^e ∧
      Squarefree (X*Y) ∧ (∀ p∈(X*Y).primeFactors,p%3=1) ∧ ¬5∣1+z^e := by
  dsimp only
  have hzv : z=17 ∨ z=257 := pair.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have hnot3 : 3∉({z}:Finset ℕ) := by rcases hzv with rfl|rfl <;> decide
  have hnot5 : 5∉({z}:Finset ℕ) := by rcases hzv with rfl|rfl <;> decide
  have h4 : 4 ∣ j*d := by rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have h2a : 2∣j*d := dvd_trans (by decide : 2∣4) h4
  have hpos : 0<j*d := by have := odd.pos; rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have no2b : ¬2∣2^(j*d)+1 := by
    have h := dvd_pow_self 2 hpos.ne'
    omega
  have no5b := five_avoids_binary h4
  have sq {c : ℕ} (hc : c.Prime) := S_sq hP (prime_dvd_prime_pow hz) E hc
  obtain ⟨_,root,uniq,_,_,simple,other,_⟩ := facts hP (prime_dvd_prime_pow hz) E
  have only5 (p : ℕ) (pP : p∈P) (r : p%3=2) : p=5 :=
    uniq 3 (by decide) (by decide) hnot3 p pP 5 h5 (by omega) (by decide)
  have no5o := odd_seed hz hzv even
    (fun q hq q2 qz h => only5 q (other q hq q2 (by simpa using qz) h))
    (fun h => sq (by decide : Nat.Prime 5) (by decide) hnot5 ((h.mul_left _).mul_right _))
  have onlyz (q : ℕ) (hq : q.Prime) (hqdiv : q∣2^(j*d)+1) (hr : q%3=2) : q=z := by
    by_contra h
    have q2 : q≠2 := fun eq => no2b (eq ▸ hqdiv)
    exact no5b (only5 q (root q hq q2 (by simpa using h) hqdiv) hr ▸ hqdiv)
  obtain ⟨zd,hval⟩ := binary_valuation pair odd hz onlyz
  have zhit : z∣2^(j*d)+1 := Nat.dvd_of_factorization_pos (by omega)
  let X := (2^(j*d)+1)/z
  let Y := (1+z^e)/2
  have xeq : z*X=2^(j*d)+1 := Nat.mul_div_cancel' zhit
  have zmod : z≡1 [MOD 4] := by rcases hzv with rfl|rfl <;> decide
  have seed4 := zmod.pow e
  rw [one_pow] at seed4
  change z^e%4=1 at seed4
  have yeq : 2*Y=1+z^e := by dsimp [Y]; omega
  have yn2 : ¬2∣Y := by omega
  have xn2 : ¬2∣X := fun hd => no2b (xeq ▸ hd.mul_left _)
  have xnZ : ¬z∣X := by
    intro div
    have sqz : z^2∣2^(j*d)+1 := by rw [←xeq,pow_two]; exact Nat.mul_dvd_mul_left _ div
    have := (hz.pow_dvd_iff_le_factorization (by positivity : 2^(j*d)+1 ≠ 0)).mp sqz
    omega
  have ynZ : ¬z∣Y := by
    intro div
    have hd : z∣1+z^e := yeq ▸ div.mul_left _
    exact hz.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self z (by omega : e≠0))).mpr hd)
  have qspecial {q : ℕ} (prime : q.Prime) (hxy : q∣X*Y) : q≠2 ∧ q≠z := by
    constructor
    · rintro rfl; exact (prime.dvd_mul.mp hxy).elim xn2 yn2
    · rintro rfl; exact (prime.dvd_mul.mp hxy).elim xnZ ynZ
  have xd : X∣2^(j*d)+1 := xeq ▸ dvd_mul_left X _
  have yd : Y∣1+z^e := yeq ▸ dvd_mul_left Y _
  have efour : 4∣e := by
    by_contra miss
    obtain ⟨s,es⟩ := even
    have eform : e=4*(e/4)+2 := by omega
    have zm5 : z^4 ≡ 1 [MOD 5] ∧ z^2 ≡ 4 [MOD 5] := by rcases hzv with rfl|rfl <;> decide
    have congr := ((zm5.1.pow (e/4)).mul zm5.2).add_left 1
    rw [one_pow,one_mul,←pow_mul,←pow_add,←eform] at congr
    exact no5o (Nat.dvd_of_mod_eq_zero congr)
  refine ⟨excludes_three pair odd root simple,zd,efour,xeq,yeq,?_,?_,no5o⟩
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hd
    have hdiv := (dvd_mul_right q q).trans hd
    obtain ⟨q2,qz⟩ := qspecial hq hdiv
    exact sq hq q2 (by simpa using qz) ((hd.trans (mul_dvd_mul xd yd)).mul_right _)
  · intro q hm
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨q2,qz⟩ := qspecial hq hd
    have hPq : q∈P := (hq.dvd_mul.mp hd).elim (fun h => root q hq q2 (by simpa using qz) (h.trans xd))
      (fun h => other q hq q2 (by simpa using qz) (h.trans yd))
    have q3 : q≠3 := by
      rintro rfl
      rcases (Nat.prime_three.dvd_mul.mp hd) with h|h
      · have pow3 := (show (2:ℕ)^2 ≡ 1 [MOD 3] from by decide).pow ((j*d)/2)
        rw [one_pow,←pow_mul, Nat.mul_div_cancel' h2a] at pow3
        have hit := h.trans xd
        change 2^(j*d)%3=1 at pow3
        omega
      · obtain ⟨s,es⟩ := even
        have b : z^2 ≡ 1 [MOD 3] := by rcases hzv with rfl|rfl <;> decide
        have b' := b.pow s
        rw [one_pow,←pow_mul,show 2*s=e by omega] at b'
        have hit := h.trans yd
        change z^e%3=1 at b'
        omega
    have qnot0 : q%3≠0 := fun hh => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero hh)).symm
    by_contra wrong
    have five := only5 q hPq (by omega)
    subst q
    exact (Nat.prime_five.dvd_mul.mp hd).elim (fun h => no5b (h.trans xd)) (fun h => no5o (h.trans yd))


namespace Fermat257

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen prime_dvd_prime_pow one_add_le_B mersenne_bound two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2
  (far_step close_17 nx31_no35 nx61_no35 nx127_no35 zleaf_form zleaf_box_bound)

/-- If a single simple prime can supply both 5 and 7, the 257 branch has small binary exponent. -/
theorem common_bound {a e : ℕ} {P : Finset ℕ} (he : 2 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a + 1) * (1 + 257^e) * (∏ p ∈ P, (p + 1)) =
      2^(a + 1) * 257^e * (∏ p ∈ P, p))
    (three : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (same : ∀ p ∈ P, 5 ∣ p + 1 ↔ 7 ∣ p + 1) : a < 17 := by
  by_contra! ha
  let b5 : ℚ := (6 / 5) * (140 / 138)
  let b3 : ℚ := (4 / 3) * b5
  let b7 : ℚ := 8 / 7
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (1778 / 1776)
  let β (p : ℕ) : ℚ :=
    if p = 3 then b3 else if p = 5 then b5 else if p = 7 then b7
    else if p = 31 then b31 else if p = 61 then b61 else if p = 127 then b127
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have ordinary (p : ℕ) (h : p ∉ ({3,5,7,31,61,127} : Finset ℕ)) :
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [β, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  have weights (p : ℕ) (hp : p ∈ P) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases h : p ∈ ({3,5,7,31,61,127} : Finset ℕ)
    · simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [β, b3, b5, b7, b31, b61, b127]
    · rw [ordinary p h]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have transition (p : ℕ) (hp : p ∈ P) (c : ℕ) (_hc : c ∈ P) (hd : c ∣ p + 1)
      (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ p + 1 → c ≤ r)
      (special : β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) :
      (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    have hcases : c ∈ ({3,5,7,31,61,127} : Finset ℕ) := by
      by_contra h
      exact special (ordinary c h)
    have forbid (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) (hz : r ∉ ({257} : Finset ℕ))
        (hlt : r < c) : ¬ r ∣ p + 1 :=
      fun hh => Nat.not_le_of_lt hlt (hmin r hr h2 hz hh)
    have noc3 (hlt : 3 < c) : ¬ 3 ∣ p + 1 := forbid 3 (by decide) (by decide) (by decide) hlt
    have noc5 (hlt : 5 < c) : ¬ 5 ∣ p + 1 := forbid 5 (by decide) (by decide) (by decide) hlt
    have upper := (weights p hp).2
    have hprime := (hP p hp).1
    simp only [mem_insert, mem_singleton] at hcases
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl := three p hp hd
      norm_num [β, b3, b5]
    · have min139 : 139 ≤ p := by
        by_contra! hsmall
        have table : ∀ i : Fin 139, i.val.Prime → 5 ∣ i.val + 1 → ¬ 7 ∣ i.val + 1 := by
          decide +kernel
        exact table ⟨p, hsmall⟩ hprime hd ((same p hp).mp hd)
      exact far_step (N := 139) (by decide) min139 upper (by norm_num [β, b5])
    · exact False.elim (noc5 (by decide) ((same p hp).mpr hd))
    · rcases nx31_no35 hprime hd (noc3 (by decide)) (noc5 (by decide)) with rfl | hfar
      · norm_num [β, b31, b61]
      · exact far_step (N := 433) (by decide) hfar upper (by norm_num [β, b31, b61])
    · exact far_step (N := 487) (by decide)
        (nx61_no35 hprime hd (noc3 (by decide)) (noc5 (by decide))) upper (by norm_num [β, b61])
    · exact far_step (N := 1777) (by decide)
        (nx127_no35 hprime hd (noc3 (by decide)) (noc5 (by decide))) upper (by norm_num [β, b127])
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨L, sub, leaves, bound⟩ := master_gen hP (prime_dvd_prime_pow hz)
    (pow_pos hz.pos e) balance β weights transition
  have leaf (q : ℕ) (hq : q ∈ L) (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ q + 1) :
      r = 257 := mem_singleton.mp (leaves q hq r hr h2 hd)
  have positive (q : ℕ) (hq : q ∈ L) : 0 < β q :=
    lt_of_lt_of_le (by positivity) (weights q (sub hq)).1
  let S := L.filter (fun q => 257 ∣ q + 1)
  let T := L.filter (fun q => ¬ 257 ∣ q + 1)
  have sm_prod : ∏ q ∈ T, β q ≤ (b3 * b7 * b31 * b127) * (2048 / 2047) := by
    refine (mersenne_bound β T (fun q hq => (hP q (sub (mem_filter.mp hq).1)).1) ?_ ?_ ?_).trans ?_
    · intro q hq
      obtain ⟨hqL, hno⟩ := mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun r hr h2 hd => hno (leaf q hqL r hr h2 hd ▸ hd))
    · intro q hq
      have hqL := (mem_filter.mp hq).1
      exact ⟨positive q hqL, (weights q (sub hqL)).2⟩
    · norm_num [β, b3, b5, b7, b31, b61, b127]
    · norm_num [β, b3, b5, b7, b31, b61, b127]
  have z_prod : ∏ q ∈ S, β q ≤ 257 / 254 := by
    refine (zleaf_box_bound hz (by decide) (k0 := 1) (j0 := 1)
      (by decide) (by decide) S β ?_ (zleaf_form hz (by decide) hP sub leaf)).trans ?_
    · intro q hq
      have hqL := (mem_filter.mp hq).1
      exact ⟨(positive q hqL).le, (weights q (sub hqL)).2⟩
    · norm_num
  have leaf_prod : ∏ q ∈ L, β q ≤ ((b3 * b7 * b31 * b127) * (2048 / 2047)) * (257 / 254) := by
    calc
      ∏ q ∈ L, β q = (∏ q ∈ T, β q) * ∏ q ∈ S, β q := by
        rw [mul_comm]
        exact (prod_filter_mul_prod_filter_not L (fun q => 257 ∣ q + 1) β).symm
      _ ≤ _ := mul_le_mul sm_prod z_prod
        (prod_nonneg fun q hq => (positive q (mem_filter.mp hq).1).le)
        (by norm_num [b3, b5, b7, b31, b61, b127])
  have exponent : ((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ) ≤ 1 + 1 / (257 : ℚ) ^ 2 := by
    push_cast
    rw [add_div, div_self (by positivity), add_comm]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) he)) 1
  have product_nonneg : 0 ≤ ∏ q ∈ L, β q := prod_nonneg (fun q hq => (positive q hq).le)
  have main : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^a) * (1 + 1 / (257 : ℚ)^2) *
      (((b3 * b7 * b31 * b127) * (2048 / 2047)) * (257 / 254)) := by
    exact bound.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left exponent (by positivity)) leaf_prod product_nonneg (by positivity))
  exact close_17 ha main (by norm_num) (by norm_num [b3, b5, b7, b31, b61, b127])
    (by norm_num [b3, b5, b7, b31, b61, b127])

end Fermat257

/-- For the remaining repeated prime 17, a single simple prime supplies both 5 and 7. Its shift, after division by 35,
is the only remaining factor from that prime on the left. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ d e u r : ℕ, ∀ T : Finset ℕ,
    Odd d → ¬3∣d → ¬17∣d → 2≤e → 4∣e →
    let X := (2^(4*d)+1)/17
    let Y := (1+17^e)/2
    Squarefree (X*Y) → (∀ p∈(X*Y).primeFactors, p%3=1) →
    u.Prime → u%210=139 → u+1=35*r → u∉T →
    (∀ q∈T, q.Prime ∧ q≠7 ∧ q%3=1 ∧ ¬5∣q+1 ∧ ¬7∣q+1) →
    64*X*Y*r*(∏ q∈T, (q+1)) = 2^(4*d)*17^(e-1)*u*(∏ q∈T,q) →
    4*d≤A

/-- Two distinct simple primes supply 5 and 7. At least one lies beyond the
smallest prime in its permitted arithmetic progression. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ j d z e u v r s : ℕ, ∀ T : Finset ℕ,
    ((j=4 ∧ z=17) ∨ (j=8 ∧ z=257)) → Odd d → ¬3∣d → ¬z∣d → 2≤e → 4∣e →
    let X := (2^(j*d)+1)/z
    let Y := (1+z^e)/2
    Squarefree (X*Y) → (∀ p∈(X*Y).primeFactors, p%3=1) →
    u.Prime → v.Prime → u≠v → u%30=19 → v%42=13 → (79≤u ∨ 97≤v) →
    u+1=5*r → v+1=7*s → u∉T → v∉T →
    (∀ q∈T, q.Prime ∧ q≠7 ∧ q%3=1 ∧ ¬5∣q+1 ∧ ¬7∣q+1) →
    64*X*Y*r*s*(∏ q∈T, (q+1)) = 2^(j*d)*z^(e-1)*u*v*(∏ q∈T,q) →
    j*d≤A

section

private theorem away_from_small {p k : ℕ} (hk : k=5 ∨ k=7) (h : k∣p+1) :
    p≠7 ∧ p≠5 ∧ p≠3 := by rcases hk with rfl|rfl <;> omega

private theorem common_class {u r : ℕ} (r2 : u%2=1) (r3 : u%3=1) (h : u+1=35*r) :
    u%210=139 := by omega

private theorem five_class {u : ℕ} (r2 : u%2=1) (r3 : u%3=1) (h : 5∣u+1) :
    u%30=19 := by omega

private theorem seven_class {v : ℕ} (r2 : v%2=1) (r3 : v%3=1) (h : 7∣v+1) :
    v%42=13 := by omega

private theorem five_size {u : ℕ} (hp : u.Prime) (h : u%30=19) :
    u=19 ∨ 79≤u := by
  have h49 : u≠49 := by rintro rfl; exact (by decide : ¬Nat.Prime 49) hp
  omega

private theorem seven_size {v : ℕ} (hp : v.Prime) (h : v%42=13) :
    v=13 ∨ 97≤v := by
  have h55 : v≠55 := by rintro rfl; exact (by decide : ¬Nat.Prime 55) hp
  omega

set_option maxHeartbeats 1000000 in
private theorem donor_cases (h1 : H1) (h2 : H2) :
    ∃ A : ℕ, ∀ {j d z e : ℕ} {P : Finset ℕ}, z.Prime →
    ((j=4 ∧ z=17) ∨ (j=8 ∧ z=257)) → Odd d → Even e → 2≤e →
    (∀ p∈P, p.Prime ∧ p≠2) → 3∈P → 5∈P → 7∈P →
    (2^(j*d)+1)*(1+z^e)*(∏ p∈P,(p+1)) = 2^(j*d+1)*z^e*∏ p∈P,p →
    j*d ≤ A := by
  classical
  obtain ⟨A,one⟩ := h1
  obtain ⟨B,two⟩ := h2
  refine ⟨max 16 (max A B),?_⟩
  intro j d z e P hz pair odd even he hP hs3 hs5 hs7 E
  obtain ⟨nod3,nodz,efour,xeq,yeq,sfree,residues,no5⟩ := seed_properties hz pair odd even he hP hs5 E
  let X := (2^(j*d)+1)/z
  let Y := (1+z^e)/2
  change z*X=2^(j*d)+1 at xeq
  change 2*Y=1+z^e at yeq
  have h4 : 4∣j*d := by rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have ea : Even (j*d) := even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣4) h4)
  obtain ⟨u,up,du⟩ := supplies (by decide : Nat.Prime 5) hs5 (five_avoids_binary h4) no5 E
  obtain ⟨v,vp,dv⟩ := supplies (by decide : Nat.Prime 7) hs7 (seven_avoids_square ea)
    (by simpa [add_comm] using seven_avoids_square (x:=z) even) E
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow hz) E
  have notin (k : ℕ) (h : k≤7) : k∉({z}:Finset ℕ) := by
    simp only [Finset.mem_singleton]
    rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  have fiveOnly (q : ℕ) (hq : q∈P) (h : 5∣q+1) : q=u :=
    uniq 5 (by decide) (by decide) (notin _ (by decide)) q hq u up h du
  have sevenOnly (q : ℕ) (hq : q∈P) (h : 7∣q+1) : q=v :=
    uniq 7 (by decide) (by decide) (notin _ (by decide)) q hq v vp h dv
  let U := ((P.erase 3).erase 5).erase 7
  have mem (q : ℕ) : q∈U ↔ q≠7 ∧ q≠5 ∧ q≠3 ∧ q∈P := by simp only [U,Finset.mem_erase]
  obtain ⟨u7,u5,u3⟩ := away_from_small (Or.inl rfl) du
  have uU : u∈U := (mem u).mpr ⟨u7,u5,u3,up⟩
  obtain ⟨v7,v5,v3⟩ := away_from_small (Or.inr rfl) dv
  have vU : v∈U := (mem v).mpr ⟨v7,v5,v3,vp⟩
  have clean (q : ℕ) (hq : q∈U) : q.Prime ∧ q≠7 ∧ q%3=1 := by
    obtain ⟨q7,q5,q3,qP⟩ := (mem q).mp hq
    have prime := (hP q qP).1
    refine ⟨prime,q7,?_⟩
    have nozero : q%3≠0 := fun h => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero h)).symm
    by_contra bad
    exact q5 (uniq 3 (by decide) (by decide) (notin _ (by decide)) q qP 5 hs5 (by omega) (by decide))
  have split (f : ℕ → ℕ) : (∏q∈P, f q) = f 3*(f 5*(f 7*∏q∈U, f q)) := by
    rw [←Finset.mul_prod_erase P f hs3, ←Finset.mul_prod_erase (P.erase 3) f (show 5∈P.erase 3 by simp [hs5]),
      ←Finset.mul_prod_erase ((P.erase 3).erase 5) f (show 7∈(P.erase 3).erase 5 by simp [hs7])]
  have raw : 64*(2^(j*d)+1)*(1+z^e)*(∏ q∈U,(q+1)) = 2^(j*d+1)*35*z^e*∏ q∈U,q := by
    rw [split (fun q => q+1),split (fun q => q)] at E
    linarith only [E]
  have norm : 64*X*Y*(∏ q∈U,(q+1)) = 2^(j*d)*35*z^(e-1)*∏ q∈U,q := by
    have zp : z^e=z*z^(e-1) := by conv_lhs => rw [show e=(e-1)+1 by omega,pow_succ,mul_comm]
    rw [←xeq,←yeq,pow_succ 2,zp] at raw
    apply Nat.eq_of_mul_eq_mul_left (show 0<2*z by have := hz.pos; omega)
    linear_combination raw
  have upm := clean u uU
  have vpm := clean v vU
  have uodd := Nat.odd_iff.mp (upm.1.odd_of_ne_two (hP _ up).2)
  have vodd := Nat.odd_iff.mp (vpm.1.odd_of_ne_two (hP _ vp).2)
  have hrest {q : ℕ} (hq : q∈U) (a : q≠u) (b : q≠v) :
      q.Prime ∧ q≠7 ∧ q%3=1 ∧ ¬5∣q+1 ∧ ¬7∣q+1 :=
    ⟨(clean q hq).1,(clean q hq).2.1,(clean q hq).2.2,
      fun h => a (fiveOnly _ ((mem _).mp hq).2.2.2 h),
      fun h => b (sevenOnly _ ((mem _).mp hq).2.2.2 h)⟩
  by_cases same : u=v
  · subst v
    by_cases z257 : z=257
    · subst z
      have both (p : ℕ) (hp : p∈P) : 5∣p+1 ↔ 7∣p+1 :=
        ⟨fun h => (fiveOnly p hp h).symm ▸ dv, fun h => (sevenOnly p hp h).symm ▸ du⟩
      have small := Fermat257.common_bound he hP E
        (fun p hp h => uniq 3 (by decide) (by decide) (notin _ (by decide)) p hp 5 hs5 h (by decide)) both
      exact (show j*d≤16 by omega).trans (le_max_left _ _)
    obtain ⟨j4,z17⟩ : j=4 ∧ z=17 := pair.resolve_right (fun h => z257 h.2)
    subst j
    subst z
    have d35 : 35∣u+1 := (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd du dv
    obtain ⟨r,rs⟩ := d35
    have co := common_class uodd upm.2.2 rs
    let T := U.erase u
    have sp (f : ℕ→ℕ) : (∏ q∈U,f q)=f u*(∏ q∈T,f q) := (Finset.mul_prod_erase U f uU).symm
    rw [sp (fun q => q+1),sp (fun q => q)] at norm
    rw [rs] at norm
    have eqn : 64*X*Y*r*(∏ q∈T,(q+1))=2^(4*d)*17^(e-1)*u*(∏ q∈T,q) := by linarith only [norm]
    have bound := one d e u r T odd nod3 nodz he efour sfree residues upm.1 co rs
      (Finset.notMem_erase _ _) (fun q hq => hrest (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq) (Finset.ne_of_mem_erase hq)) eqn
    exact bound.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have vU' : v∈U.erase u := Finset.mem_erase.mpr ⟨Ne.symm same,vU⟩
    let T := (U.erase u).erase v
    have sp (f : ℕ→ℕ) : (∏ q∈U,f q)=f u*(f v*(∏ q∈T,f q)) := by
      rw [←Finset.mul_prod_erase U f uU,←Finset.mul_prod_erase (U.erase u) f vU']
    have co5 := five_class uodd upm.2.2 du
    have co7 := seven_class vodd vpm.2.2 dv
    have no := no_small_pair (fun q hq => (clean q hq).1) raw hz.pos
    have sizes : 79≤u ∨ 97≤v := by
      rcases five_size upm.1 co5 with u19|big
      · rcases seven_size vpm.1 co7 with v13|bigv
        · exact (no ⟨u19 ▸ uU,v13 ▸ vU⟩).elim
        · exact Or.inr bigv
      · exact Or.inl big
    obtain ⟨r,rs⟩ := du
    obtain ⟨s,ss⟩ := dv
    rw [sp (fun q => q+1),sp (fun q => q)] at norm
    rw [rs,ss] at norm
    have eqn : 64*X*Y*r*s*(∏ q∈T,(q+1))=2^(j*d)*z^(e-1)*u*v*(∏ q∈T,q) := by linarith only [norm]
    have bound := two j d z e u v r s T pair odd nod3 nodz he efour sfree residues upm.1 vpm.1 same
      co5 co7 sizes rs ss (fun h => Finset.notMem_erase u U (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)
      (fun q hq => hrest (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq)) eqn
    exact bound.trans ((le_max_right _ _).trans (le_max_right _ _))

end

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2.H3 := by
  rintro h1 h2
  obtain ⟨A,bound⟩ := donor_cases h1 h2
  refine ⟨A,?_⟩
  intro n hn z hz cases sole even _ h3 h5 h7
  obtain ⟨zn,simple⟩ := simple_of_unique_repeated hn.2.ne' sole
  have zp := Nat.mem_primeFactors.mpr ⟨hz,zn,hn.2.ne'⟩
  have z2 : z≠2 := by rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  obtain ⟨hP,E⟩ := kernel_balance_one hn zp z2 simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r∉({z}:Finset ℕ))
  have mem {q : ℕ} (qp : q.Prime) (odd : q≠2) (small : q≤7) (qd : q∣n) : q∈P := by
    have qz : q≠z := by rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr ⟨qp,qd,hn.2.ne'⟩⟩, by simpa using qz⟩
  have he := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((sole z).mpr rfl).2.2
  obtain ⟨j,d,pair,odd,eq⟩ : ∃ j d : ℕ, ((j=4 ∧ z=17) ∨ (j=8 ∧ z=257)) ∧ Odd d ∧ padicValNat 2 n=j*d := by
    rcases cases with ⟨ha,zv⟩|⟨ha,zv⟩
    · exact ⟨4,_,Or.inl ⟨rfl,zv⟩, Nat.odd_iff.mpr (by omega : (padicValNat 2 n / 4)%2=1), by omega⟩
    · exact ⟨8,_,Or.inr ⟨rfl,zv⟩, Nat.odd_iff.mpr (by omega : (padicValNat 2 n / 8)%2=1), by omega⟩
  rw [eq] at E ⊢
  exact bound hz pair odd even he hP (mem (by decide) (by decide) (by decide) h3)
    (mem (by decide) (by decide) (by decide) h5) (mem (by decide) (by decide) (by decide) h7) E

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H3_R1
