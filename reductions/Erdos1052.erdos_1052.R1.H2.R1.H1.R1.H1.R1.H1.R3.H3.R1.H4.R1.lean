import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H4
-- Credit: @survexman

/-! The sieve hypotheses of H4 do not bound the exponent a by themselves: a = 2p, 4p, 8p with p prime
pass all of them. For a = 2b with b odd the seed has the Aurifeuillian (non-cyclotomic) splitting
2^(2b)+1 = (2^b - 2^c + 1)(2^b + 2^c + 1), c = (b+1)/2, into two near-dyadic sources. Running the
component partition of the parent reduction on this splitting, charges 1..4 are excluded by the
component tables, charge 5 on the smaller source by size, and charge 0 on the smaller source by the
Mersenne tail bound unless c = (a+2)/4 is prime. What is left: a ≡ 2 (mod 4) with (a+2)/4 prime, and 4 ∣ a. -/

namespace SevenAurif
open Finset SevenFrontier SevenComponents
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem levels2 {h : ℕ} (hh : h≤5) : 128*3^h ≤ 243*2^((3^h:ℕ).log2) := by
  interval_cases h <;> decide +kernel

theorem aur_normalized {a b u h F G Z : ℕ} (hh : h≤5) (ha : a=2*b) (hZ : Z=2^b) (hb : 8≤b)
    (hu : u≤a-7) (hF : F≤2^u*3^h) (hG : G≤2^(a-7-u)*3^(5-h))
    (f : 255*Z≤256*F) (g : Z<G) : u+((3^h:ℕ).log2)=b := by
  obtain ⟨_,_,sum⟩ := levels hh
  have l1 := levels2 hh
  obtain ⟨_,hi',_⟩ := levels (h:=5-h) (by omega)
  have zp : 0<Z := by rw [hZ]; positivity
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have p : 2^(u+((3^h:ℕ).log2)+1)≤2^b := Nat.pow_le_pow_right (by decide) (by omega)
    have e : 2^(u+((3^h:ℕ).log2)+1)=2*(2^u*2^((3^h:ℕ).log2)) := by ring
    have m1 := Nat.mul_le_mul_left (2^u) l1
    rw [e,←hZ] at p
    nlinarith only [p,m1,hF,f,zp]
  · have p : 2^((a-7-u)+((3^(5-h):ℕ).log2)+1)≤2^b := Nat.pow_le_pow_right (by decide) (by omega)
    have e : 2^((a-7-u)+((3^(5-h):ℕ).log2)+1)=2*(2^(a-7-u)*2^((3^(5-h):ℕ).log2)) := by ring
    have m2 := Nat.mul_lt_mul_of_pos_left hi' (show 0<2^(a-7-u) by positivity)
    rw [pow_succ] at m2
    rw [e,←hZ] at p
    nlinarith only [p,m2,hG,g]

set_option maxHeartbeats 1000000 in
theorem no_zero_aur {c F Y z w : ℕ} {P : Finset ℕ}
    (large : 4≤c) (composite : ¬c.Prime)
    (hz : z=2^c) (hw : w=2^(c-1)) (hY : Y=2^(2*c-1))
    (factor : F+z=Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q)
    (balance : F*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  have zw : z=2*w := by rw [hz,hw,←pow_succ']; congr 1; omega
  have yw : Y=z*w := by rw [hY,hz,hw,←pow_add]; congr 1; omega
  have w8 : 8≤w := by
    rw [hw]; exact (by decide : 8≤2^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have yp : 0<Y := by rw [hY]; positivity
  have floorP (q) (hq:q∈P) : w≤q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (F*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (F*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have h1 : (F+z)*q=(Y+1)*q := by rw [factor]
    have h2 := Nat.mul_le_mul_left z (show q+1≤w by omega)
    nlinarith only [qb,h1,h2,yw,factor]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    rw [hY] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*F*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice W
    (fun q h=>⟨one_add_le_B (pr q h).1.two_le,le_rfl⟩) (fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have allM (q) (hq:q∈L) : ∃k:ℕ,c+1≤k ∧ k%2=1 ∧ q+1=2^k := by
    have fac (p : ℕ) (hp:p.Prime) (d:p∣q+1) : p=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q+1).primeFactorsList.length
    have eq : q+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd=>fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : c-1<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (sub hq)
      rw [hw] at lt; omega
    have ne : k≠c := fun e=>composite (e ▸ pk)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum (by omega : 2≤c+1) allM
  have wt (q) (hq:q∈L) : 1≤W q := by
    have := one_add_le_B (pr q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0≤1/(q:ℚ) by positivity]
  have rhs : 1≤((F:ℚ)/Y)*(∏q∈L,W q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod wt (show (0:ℚ)≤(F:ℚ)/Y by positivity) rhs
  have mass : (∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub hq)).2
    dsimp [W]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [mass] at gap
  have zq : (2:ℚ)^(c+1)=2*(z:ℚ) := by rw [hz]; push_cast; ring
  have yq : (Y:ℚ)=(z:ℚ)*w := by exact_mod_cast yw
  have zwq : (z:ℚ)=2*w := by exact_mod_cast zw
  have fq : (F:ℚ)+z=Y+1 := by exact_mod_cast factor
  have w8q : (8:ℚ)≤w := by exact_mod_cast w8
  rw [zq] at tail
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have identity : 1-(F:ℚ)/Y=((z:ℚ)-1)/Y := by
    field_simp [ne_of_gt yy]; linarith only [fq]
  have weak : (8:ℚ)/(3*(2*(z:ℚ)-2))<((z:ℚ)-1)/Y := by
    rw [div_lt_div_iff₀ (by linarith) yy,yq,zwq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr w8q) (show (0:ℚ)≤w by linarith),w8q]
  linarith only [gap,tail,identity,weak]

set_option maxHeartbeats 2000000 in
theorem aurifeuillian (unfeasible : ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False)
    {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven:n.factorization 3=7)
    (large : 10000≤padicValNat 2 n) (res : padicValNat 2 n%4=2)
    (np : ¬((padicValNat 2 n+2)/4).Prime) : False := by
  classical
  obtain ⟨P,pr,balance⟩:=stripped perfect rep seven
  change (2^(padicValNat 2 n)+1)*256*(∏p∈P,(p+1))=2^(padicValNat 2 n+1)*243*(∏p∈P,p) at balance
  generalize padicValNat 2 n = a at large res np balance
  obtain ⟨c,hc⟩ : ∃c:ℕ,c=(a+2)/4 := ⟨_,rfl⟩
  rw [←hc] at np
  obtain ⟨b,hb⟩ : ∃b:ℕ,b=2*c-1 := ⟨_,rfl⟩
  have ab : a=2*b := by omega
  have raw : (2^a+1)*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by
    have pow : (2:ℕ)^(a+1)=256*2^(a-7) := by
      calc 2^(a+1)=2^(8+(a-7)) := by congr 1; omega
           _=256*2^(a-7) := by rw [pow_add]; norm_num
    rw [pow] at balance
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<256)
    linear_combination balance
  obtain ⟨z,hz⟩ : ∃z:ℕ,z=2^c := ⟨_,rfl⟩
  obtain ⟨Z,hZ⟩ : ∃Z:ℕ,Z=2^b := ⟨_,rfl⟩
  have zz : z*z=2*Z := by rw [hz,hZ,←pow_add,←pow_succ']; congr 1; omega
  have big : 2^101*z≤Z := by
    rw [hz,hZ,←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have z1 : 1≤z := by rw [hz]; exact Nat.one_le_two_pow
  have zle : 256*z≤Z := by nlinarith only [big,z1]
  obtain ⟨F,ff⟩ : ∃F:ℕ,F+z=Z+1 := ⟨Z+1-z,by omega⟩
  have fac : F*(Z+1+z)=2^a+1 := by
    have za : 2^a=Z*Z := by rw [hZ,←pow_add]; congr 1; omega
    have t : (F+z)*(Z+1+z)=(Z+1)*(Z+1+z) := by rw [ff]
    rw [za]
    nlinarith only [t,zz]
  obtain ⟨G,hG⟩ : ∃G:ℕ,G=Z+1+z := ⟨_,rfl⟩
  rw [←hG] at fac
  have eqFG : F*G*(∏p∈P,(p+1))=2^(a-7)*3^5*(∏p∈P,p) := by rw [fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source P F G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at gr right
  have norm := aur_normalized hh ab hZ (by omega) hu fl gr (by omega) (by omega)
  have compnorm : a-7-u+((3^(5-h):ℕ).log2)=b := by have := (levels hh).2.2; omega
  have ZQ : (Z:ℚ)=(2:ℚ)^b := by rw [hZ]; push_cast; rfl
  have ffQ : (F:ℚ)+z=Z+1 := by exact_mod_cast ff
  have GQ : (G:ℚ)=Z+1+z := by exact_mod_cast hG
  have bigQ : (2:ℚ)^101*z≤Z := by exact_mod_cast big
  have z1Q : (1:ℚ)≤z := by exact_mod_cast z1
  have flo : (2:ℚ)^b≤(1+1/(2:ℚ)^100)*F := by
    rw [←ZQ]; norm_num at bigQ ⊢; linarith only [bigQ,ffQ,z1Q]
  have fhi : (F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^b := by
    rw [←ZQ]; norm_num at bigQ ⊢; linarith only [bigQ,ffQ,z1Q]
  have glo : (2:ℚ)^b≤(1+1/(2:ℚ)^100)*G := by
    rw [←ZQ]; norm_num at bigQ ⊢; linarith only [bigQ,GQ,z1Q]
  have ghi : (G:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^b := by
    rw [←ZQ]; norm_num at bigQ ⊢; linarith only [bigQ,GQ,z1Q]
  have ex (h u t F : ℕ) (S : Finset ℕ) (choice : h=1 ∨ h=2) (norm : u+((3^h:ℕ).log2)=t)
      (pos : 0<F) (lo : (2:ℚ)^t≤(1+1/(2:ℚ)^100)*F) (hi : (F:ℚ)≤(1+2/(2:ℚ)^100)*(2:ℚ)^t)
      (sp:∀p∈S,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ))
      (e:F*(∏q∈S,(q+1))=2^u*3^h*(∏q∈S,q)) : False := by
    apply unfeasible h t F S choice pos lo hi sp
    rw [←norm,pow_add]
    change F*2^(((3^h:ℕ).log2))*(∏q∈S,(q+1))=2^u*2^(((3^h:ℕ).log2))*3^h*(∏q∈S,q)
    linear_combination 2^(((3^h:ℕ).log2))*e
  have lf := fun ch => ex h u b F L ch norm (by omega) flo fhi (fun p hp=>pr p (lp hp)) left
  have rf := fun ch => ex (5-h) (a-7-u) b G R ch compnorm (by omega) glo ghi (fun p hp=>pr p (rp hp)) right
  have l0 : ((3^0:ℕ).log2)=0 := by decide
  interval_cases h
  · rw [l0,Nat.add_zero] at norm
    rw [norm,pow_zero,mul_one] at left
    exact no_zero_aur (c:=c) (w:=2^(c-1)) (by omega) np hz rfl (hb ▸ hZ) ff
      (fun p hp=>⟨(pr p (lp hp)).1,(pr p (lp hp)).2.1⟩) (hZ ▸ left)
  · exact lf (by decide)
  · exact lf (by decide)
  · exact rf (by decide)
  · exact rf (by decide)
  · rw [show 5-5=0 by rfl,l0,Nat.add_zero] at compnorm
    rw [compnorm,show 5-5=0 by rfl,pow_zero,mul_one] at gr
    omega

end SevenAurif

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1

/-- Components with one or two powers of three cannot realize near-dyadic balances
(the component tables of the parent reduction, used here for the Aurifeuillian sources). -/
def H1 : Prop :=
  ∀ (h m F : ℕ) (P : Finset ℕ), h=1 ∨ h=2 → 0<F →
    (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F → (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m →
    (∀p∈P,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    F*2^((3^h).log2)*(∏p∈P,(p+1))=2^m*3^h*(∏p∈P,p) → False

/-- Exponents a ≡ 2 (mod 4) whose Aurifeuillian index (a+2)/4 is prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
      (¬128∣padicValNat 2 n ∧
      ∀T : ℕ,100≤T → ¬(T+1).Prime → padicValNat 2 n%(2*T)=T → padicValNat 2 n≤T) →
      (padicValNat 2 n % 4 = 2 ∧ ((padicValNat 2 n + 2)/4).Prime) →
    padicValNat 2 n ≤ A

/-- Exponents divisible by four, where the seed has no Aurifeuillian splitting. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
      (¬128∣padicValNat 2 n ∧
      ∀T : ℕ,100≤T → ¬(T+1).Prime → padicValNat 2 n%(2*T)=T → padicValNat 2 n≤T) →
      4∣padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1.H4 := by
  rintro table ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 10000 (max B C),?_⟩
  rintro n perfect rep seven sieve ⟨even,high,factors⟩
  by_cases small : padicValNat 2 n≤10000
  · exact small.trans (le_max_left _ _)
  have large : 10000≤padicValNat 2 n := by omega
  by_cases four : 4∣padicValNat 2 n
  · exact (hC n perfect rep seven sieve ⟨high,factors⟩ four).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have res : padicValNat 2 n%4=2 := by
    obtain ⟨k,hk⟩:=even
    omega
  by_cases prime : ((padicValNat 2 n+2)/4).Prime
  · exact (hB n perfect rep seven sieve ⟨high,factors⟩ ⟨res,prime⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (SevenAurif.aurifeuillian table perfect rep seven large res prime).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1
