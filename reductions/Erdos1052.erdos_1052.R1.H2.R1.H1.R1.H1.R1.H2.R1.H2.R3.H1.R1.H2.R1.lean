import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1

/-!
For the exponent-thirteen branch, separate the prime factors of the binary
source after removing 257 when the binary exponent is 8 modulo 16. If the
cofactor is prime, erasing its vertex gives a shifted balance. For a full
prime source this reduces the exponent by one, where the odd composite
obstruction of @by14 (PR 62421) applies. At height three a divisor of the
shifted source can instead force a forbidden descendant. The normalized
balance and successor rules come from @npnelson (PR 41677) and PR 62421.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1_H2_R1
open Finset

private theorem phase_factor {t q r k e : ℕ} (pr : r.Prime) (nz : ¬ r ∣ 257)
    (fac : 256^t + 1 = 257*q) (phase : t % k = e)
    (period : (256 : ZMod r)^k = 1) (hit : (256 : ZMod r)^e + 258 = 0) :
    r ∣ q+1 := by
  have he : (256 : ZMod r)^t = 256^e := calc
    _ = (256 : ZMod r)^(k*(t/k) + t%k) := by rw [Nat.div_add_mod]
    _ = _ := by rw [pow_add, pow_mul, period, one_pow, one_mul, phase]
  have hf : (256 : ZMod r)^t + 1 = 257 * (q : ZMod r) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun z : ℕ => (z : ZMod r)) fac
  rw [he] at hf
  have hz : (257 : ZMod r) * ((q : ZMod r)+1) = 0 := by linear_combination hit - hf
  have hd : r ∣ 257*(q+1) := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  exact (pr.dvd_mul.mp hd).resolve_left nz

set_option maxRecDepth 6000 in
private theorem prime_phases {R : Finset ℕ} {q t : ℕ} (m : q ∈ R)
    (good : ∀ p∈R, p.Prime ∧ p≠2 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (step : ∀ p, p.Prime → p≠2 → p≠3 → ∀ s∈R, p∣s+1 → p∈R)
    (fac : 256^t+1 = 257*q) :
    t % 23 ≠ 15 ∧
    t % 33 ≠ 2 ∧
    t % 69 ≠ 11 ∧
    t % 83 ≠ 30 ∧
    t % 89 ≠ 57 ∧
    t % 89 ≠ 85 ∧
    t % 93 ≠ 65 ∧
    t % 97 ≠ 10 ∧
    t % 107 ≠ 6 ∧
    t % 113 ≠ 67 ∧
    t % 119 ≠ 19 ∧
    t % 127 ≠ 72 := by
  have no5 : 5 ∉ R := fun h => (good _ h).2.2 (by decide)
  have no7 : 7 ∉ R := fun h => (good _ h).2.2 (by decide)
  have no17 : 17 ∉ R := fun h => (good _ h).2.2 (by decide)
  have no19 : 19 ∉ R := fun h => (good _ h).2.2 (by decide)
  have no139 : 139 ∉ R := fun h => no5 (step 5 (by decide) (by decide) (by decide) 139 h (by decide))
  have no67 : 67 ∉ R := fun h => no17 (step 17 (by decide) (by decide) (by decide) 67 h (by decide))
  have no167 : 167 ∉ R := fun h => no7 (step 7 (by decide) (by decide) (by decide) 167 h (by decide))
  have no179 : 179 ∉ R := fun h => no5 (step 5 (by decide) (by decide) (by decide) 179 h (by decide))
  have no1069 : 1069 ∉ R := fun h => no5 (step 5 (by decide) (by decide) (by decide) 1069 h (by decide))
  have no373 : 373 ∉ R := fun h => no17 (step 17 (by decide) (by decide) (by decide) 373 h (by decide))
  have no1553 : 1553 ∉ R := fun h => no7 (step 7 (by decide) (by decide) (by decide) 1553 h (by decide))
  have no643 : 643 ∉ R := fun h => no7 (step 7 (by decide) (by decide) (by decide) 643 h (by decide))
  have no227 : 227 ∉ R := fun h => no19 (step 19 (by decide) (by decide) (by decide) 227 h (by decide))
  have no239 : 239 ∉ R := fun h => no5 (step 5 (by decide) (by decide) (by decide) 239 h (by decide))
  have no509 : 509 ∉ R := fun h => no5 (step 5 (by decide) (by decide) (by decide) 509 h (by decide))
  have no277 : 277 ∉ R := fun h => no139 (step 139 (by decide) (by decide) (by decide) 277 h (by decide))
  have exclude {r k e : ℕ} (pr : r.Prime) (r2 : r≠2) (r3 : r≠3) (absent : r∉R)
      (period : (256 : ZMod r)^k=1) (hit : (256 : ZMod r)^e+258=0)
      (nz : ¬r∣257 := by decide) : t%k≠e := by
    intro phase
    exact absent (step r pr r2 r3 q m (phase_factor pr nz fac phase period hit))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exclude (r := 277) (k := 23) (e := 15) (by decide) (by decide) (by decide) no277
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 67) (k := 33) (e := 2) (by decide) (by decide) (by decide) no67
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 139) (k := 69) (e := 11) (by decide) (by decide) (by decide) no139
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 167) (k := 83) (e := 30) (by decide) (by decide) (by decide) no167
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 179) (k := 89) (e := 57) (by decide) (by decide) (by decide) no179
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 1069) (k := 89) (e := 85) (by decide) (by decide) (by decide) no1069
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 373) (k := 93) (e := 65) (by decide) (by decide) (by decide) no373
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 1553) (k := 97) (e := 10) (by decide) (by decide) (by decide) no1553
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 643) (k := 107) (e := 6) (by decide) (by decide) (by decide) no643
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 227) (k := 113) (e := 67) (by decide) (by decide) (by decide) no227
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 239) (k := 119) (e := 19) (by decide) (by decide) (by decide) no239
      (by decide +kernel) (by decide +kernel)
  · exact exclude (r := 509) (k := 127) (e := 72) (by decide) (by decide) (by decide) no509
      (by decide +kernel) (by decide +kernel)

private theorem proper_product {s : ℕ} (large : 2 ≤ s) (comp : ¬s.Prime) :
    ∃ x y, 2 ≤ x ∧ 2 ≤ y ∧ s = x*y := by
  obtain ⟨x,y,hx,hy,h⟩ := (Nat.not_prime_iff_exists_mul_eq large).mp comp
  have left : 2≤x := by
    by_contra! hs
    interval_cases x <;> simp_all
  have right : 2≤y := by
    by_contra! hs
    interval_cases y <;> simp_all
  exact ⟨x,y,left,right,h.symm⟩

private theorem distinct_factors {s : ℕ} (large : 2 ≤ s) (comp : ¬s.Prime)
    (square : ∀ p, p.Prime → p∣s → ¬p*p∣s) :
    ∃ p r, p.Prime ∧ r.Prime ∧ p≠r ∧ p∣s ∧ r∣s := by
  obtain ⟨x,y,hx,hy,rfl⟩ := proper_product large comp
  obtain ⟨p,pp,dp⟩ := Nat.exists_prime_and_dvd (show x ≠ 1 by omega)
  obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have dx : p ∣ x*y := dvd_mul_of_dvd_left dp y
  refine ⟨p,r,pp,pr,?_,dx,dvd_mul_of_dvd_right dr x⟩
  rintro rfl
  exact square p pp dx (mul_dvd_mul dp dr)

/-- The two-stage theorem of PR 62421 applies directly to the balance after
the full prime source has been erased. -/
private theorem prime_predecessor {m : ℕ} {T : Finset ℕ}
    (odd : Odd m) (large : 2500 < m) (good : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠3)
    (has : 11∈T)
    (bal : (2^m+1)*32768*(∏p∈T,(p+1)) = 2^(m+1)*19683*(∏p∈T,p)) : m.Prime := by
  by_contra comp
  obtain ⟨x,y,hx,hy,eq⟩ := proper_product (by omega) comp
  have exclude (b u : ℕ) (hu : 2≤u) (hb : 51≤b) (eqn : m=b*u) : False := by
    obtain ⟨ob,ou⟩ := Nat.odd_mul.mp (eqn ▸ odd)
    obtain ⟨C,d,F,src,deg,h0,h1,low,tail,upper,lower⟩ :=
      OMA.ThirteenComposite.E11TwoTower.two_stages ob ou hb hu
    exact OMA.ThirteenComposite.E11PairFinal.impossible good has (eqn ▸ bal)
      C d F src deg h0 h1 low tail upper lower
  by_cases h : 51 ≤ x
  · exact exclude x y hy h eq
  · have h' : 51 ≤ y := by
      by_contra! hc
      have := Nat.mul_le_mul (show x≤50 by omega) (show y≤50 by omega)
      omega
    exact exclude y x hx h' (eq.trans (Nat.mul_comm _ _))

private theorem balance_erase {a d q : ℕ} {R : Finset ℕ} (m : q∈R) (qp : 0<q)
    (ap : 0<a) (fac : d*q=2^a+1) (base : d=1 ∨ d=257)
    (E : (2^a+1)*32768*(∏p∈R,(p+1)) = 2^(a+1)*19683*(∏p∈R,p)) :
    (2^(a-1)+(d+1)/2)*32768*(∏p∈R.erase q,(p+1)) = 2^a*19683*(∏p∈R.erase q,p) := by
  have power : (2:ℕ)^a = 2*2^(a-1) := by
    calc _ = 2^(a-1+1) := by rw [Nat.sub_add_cancel (by omega : 1≤a)]
         _ = _ := by rw [pow_succ, mul_comm]
  have shift : d*(q+1) = 2*(2^(a-1)+(d+1)/2) := by
    rw [Nat.mul_add, mul_one, fac, power]
    rcases base with rfl | rfl <;> omega
  rw [←mul_prod_erase R (fun p : ℕ => p+1) m, ←mul_prod_erase R (fun p : ℕ => p) m,
    ←fac] at E
  have cancel : d*(q+1)*32768*(∏p∈R.erase q,(p+1)) = 2^(a+1)*19683*(∏p∈R.erase q,p) := by
    apply Nat.eq_of_mul_eq_mul_left qp
    calc _ = d*q*32768*((q+1)*(∏p∈R.erase q,(p+1))) := by ring
         _ = _ := by simpa only using E.trans (by ring)
  rw [shift, pow_succ] at cancel
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  calc _ = _ := by rw [←Nat.mul_assoc, ←Nat.mul_assoc]
       _ = _ := cancel
       _ = _ := by ring

private theorem base_dvd (a : ℕ) : (if a % 16 = 8 then 257 else 1) ∣ 2^a+1 := by
  split_ifs with low
  · have odd : Odd (a/8) := Nat.odd_iff.mpr (by omega)
    have h := odd.nat_add_dvd_pow_add_pow (2^8 : ℕ) 1
    rw [one_pow, ←pow_mul, show 8*(a/8)=a by omega] at h
    exact h
  · exact one_dvd _

/-- Two distinct primes divide the cofactor and the unitary perfect number. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let d : ℕ := if a % 16 = 8 then 257 else 1
    let q := (2^a+1)/d
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d∈({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35,
        37, 38, 39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65,
        67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91, 94, 95, 97, 106,
        112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142, 143, 146,
        147, 149, 152, 155, 157} : Finset ℕ),
      a % (2*d) ≠ d) →
    (∀ d∈({2,4,16} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ d∈({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159,
        173, 181, 200, 213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296,
        301, 305, 309, 311, 327, 329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ),
      a % (2*d) ≠ d) →
    11 ∣ n → (23 ∣ n ∨ 31 ∣ n) →
    (∀ d∈(({3391,6011,288307,770047,781567} : Finset ℕ) ∪ {1327, 1567, 1987, 2203, 2347, 2551, 2851, 1021, 3307, 3547, 3583, 3631, 3691, 1621, 6163, 2221,
        6991, 7963, 8167}), a % (2*d) ≠ d) →
    8∣a →
    (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p≠r ∧ p∣q ∧ r∣q ∧
      ¬p∣d ∧ ¬r∣d ∧ p∣n ∧ r∣n) → a≤A

/-- Erasing a prime cofactor gives a shifted balance with the mandatory small primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let d : ℕ := if a % 16 = 8 then 257 else 1
    let q := (2^a+1)/d
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d∈({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35,
        37, 38, 39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65,
        67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91, 94, 95, 97, 106,
        112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142, 143, 146,
        147, 149, 152, 155, 157} : Finset ℕ),
      a % (2*d) ≠ d) →
    (∀ d∈({2,4,16} : Finset ℕ), a % (2*d) ≠ d) →
    (∀ d∈({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159,
        173, 181, 200, 213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296,
        301, 305, 309, 311, 327, 329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ),
      a % (2*d) ≠ d) →
    11 ∣ n → (23 ∣ n ∨ 31 ∣ n) →
    (∀ d∈(({3391,6011,288307,770047,781567} : Finset ℕ) ∪ {1327, 1567, 1987, 2203, 2347, 2551, 2851, 1021, 3307, 3547, 3583, 3631, 3691, 1621, 6163, 2221,
        6991, 7963, 8167}), a % (2*d) ≠ d) →
    8∣a →
    (q.Prime ∧ (d=1 → (a-1).Prime) ∧ (a%16=8 → let t := a/8;
      t%23≠15 ∧ t%33≠2 ∧ t%69≠11 ∧ t%83≠30 ∧ t%89≠57 ∧ t%89≠85 ∧
      t%93≠65 ∧ t%97≠10 ∧ t%107≠6 ∧ t%113≠67 ∧ t%119≠19 ∧ t%127≠72) ∧
      ∃ T : Finset ℕ, 11∈T ∧ (23∈T ∨ 31∈T) ∧ q∉T ∧ T⊆n.primeFactors ∧
        (∀ p∈T, p.Prime ∧ p≠2 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
        (2^(a-1)+(d+1)/2)*32768*(∏p∈T,(p+1))=2^a*19683*(∏p∈T,p)) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.H2 := by
  classical
  rintro ⟨B,two⟩ ⟨D,single⟩
  refine ⟨max 2501 (max B D), ?_⟩
  intro n hn unique he old1 old2 old3 h11 alt old4 h8
  let a := padicValNat 2 n
  change a ≤ _
  by_cases small : a≤2501
  · omega
  have apos : 0<a := by omega
  change 8∣a at h8
  let d : ℕ := if a%16=8 then 257 else 1
  let q := (2^a+1)/d
  have base : d=1 ∨ d=257 := by dsimp [d]; split <;> simp
  have fac : d*q=2^a+1 := Nat.mul_div_cancel' (base_dvd a)
  have power : (2:ℕ)^14 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  have big : 31<q := by
    norm_num at power
    rcases base with hd | hd <;> rw [hd] at fac <;> omega
  obtain ⟨R,complete,sub,good,E,_⟩ := OMA.E1052.Thirteen.saturated_complete hn unique he
  change (2^a+1)*32768*(∏p∈R,(p+1)) = 2^(a+1)*19683*(∏p∈R,p) at E
  have ordinary (p : ℕ) (hp : p∈R) : p.Prime ∧ p≠2 ∧ p≠3 :=
    ⟨(good p hp).1,(good p hp).2.1,fun e => (good p hp).2.2 (mem_insert.mpr (Or.inl e))⟩
  have lift (p : ℕ) (pr : p.Prime) (dn : p∣n) (h2 : p≠2)
      (skip : p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) : p∈R :=
    complete _ (Nat.mem_primeFactors.mpr ⟨pr,dn,hn.2.ne'⟩) h2 skip
  have has11 : 11∈R := lift 11 (by decide) h11 (by decide) (by decide)
  have choices : 23∈R ∨ 31∈R :=
    alt.imp (fun h => lift 23 (by decide) h (by decide) (by decide))
      (fun h => lift 31 (by decide) h (by decide) (by decide))
  have pair (p : ℕ) (hp : p∈R) := And.intro (good p hp).1 (good p hp).2.1
  obtain ⟨child,root,_,_,square,_,_,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts pair
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=9) Nat.prime_three) E
  have divseed (p : ℕ) (dv : p∣q) : p∣2^a+1 := fac ▸ dvd_mul_of_dvd_right dv d
  have no2 : ¬2∣(2^a+1 : ℕ) := by
    have h := dvd_pow_self (2:ℕ) (by omega : a≠0)
    omega
  have no3 : ¬3∣(2^a+1 : ℕ) := by
    intro hd
    have h : (2:ZMod 3)^a + 1 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hd
    obtain ⟨u,hu⟩ := h8
    rw [hu, pow_mul, show (2:ZMod 3)^8=1 by decide, one_pow] at h
    exact (by decide : (1:ZMod 3)+1≠0) h
  have mem (p : ℕ) (pr : p.Prime) (pd : p∣q) : p∈R := by
    have dd := divseed p pd
    apply root p pr (fun h => no2 (h ▸ dd)) _ dd
    simpa using (fun h : p=3 => no3 (h ▸ dd))
  have sq (p : ℕ) (pr : p.Prime) (pd : p∣q) : ¬p*p∣2^a+1 := by
    have op := ordinary p (mem p pr pd)
    exact square p pr op.2.1 (by simpa using op.2.2)
  by_cases prime : q.Prime
  · have mq := mem q prime (dvd_refl q)
    let T := R.erase q
    have smallmem (p : ℕ) (hp : p∈R) (h : p≤31) : p∈T :=
      mem_erase.mpr ⟨by omega,hp⟩
    have eleven := smallmem 11 has11 (by decide)
    have st : T⊆R := erase_subset _ _
    have bal := balance_erase mq prime.pos apos fac base E
    have pred (one : d=1) : (a-1).Prime := by
      have raw := bal
      rw [one] at raw
      change (2^(a-1)+1)*32768*(∏p∈T,(p+1)) = 2^a*19683*(∏p∈T,p) at raw
      apply prime_predecessor (T:=T) (Nat.odd_iff.mpr (by omega)) (by omega)
        (fun p hp => ordinary p (st hp)) eleven
      simpa only [Nat.sub_add_cancel (show 1≤a by omega)] using raw
    have filter (low : a%16=8) :
        let t := a/8
        t % 23 ≠ 15 ∧ t % 33 ≠ 2 ∧ t % 69 ≠ 11 ∧ t % 83 ≠ 30 ∧ t % 89 ≠ 57 ∧ t % 89 ≠ 85 ∧
        t % 93 ≠ 65 ∧ t % 97 ≠ 10 ∧ t % 107 ≠ 6 ∧ t % 113 ≠ 67 ∧ t % 119 ≠ 19 ∧ t % 127 ≠ 72 := by
      have hd : d=257 := by simp [d,low]
      have iden : (256:ℕ)^(a/8)+1=257*q := by
        change ((2:ℕ)^8)^(a/8)+1=257*q
        rw [←pow_mul,show 8*(a/8)=a by omega,←fac,hd]
      apply prime_phases mq good _ iden
      intro p pr p2 p3 s hs dp
      exact child p pr p2 (by simpa using p3) s hs dp
    have bound := single n hn unique he old1 old2 old3 h11 alt old4 h8
      ⟨prime,pred,filter,T,eleven,choices.imp (fun h => smallmem _ h (by decide))
          (fun h => smallmem _ h (by decide)),notMem_erase _ _,st.trans sub,
          fun p hp => good p (st hp),bal⟩
    change a≤D at bound
    omega
  · have qs (p : ℕ) (pr : p.Prime) (pd : p∣q) : ¬p*p∣q :=
      fun h => sq p pr pd (divseed _ h)
    obtain ⟨p,r,pp,pr,ne,pd,rd⟩ := distinct_factors (by omega : 2≤q) prime qs
    have off (s : ℕ) (ps : s.Prime) (sd : s∣q) : ¬s∣d := by
      intro sb
      exact sq s ps sd (fac ▸ mul_dvd_mul sb sd)
    have bound := two n hn unique he old1 old2 old3 h11 alt old4 h8
      ⟨p,r,pp,pr,ne,pd,rd,off p pp pd,off r pr rd,
        Nat.dvd_of_mem_primeFactors (sub (mem p pp pd)),
        Nat.dvd_of_mem_primeFactors (sub (mem r pr rd))⟩
    change a≤B at bound
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1_H2_R1
