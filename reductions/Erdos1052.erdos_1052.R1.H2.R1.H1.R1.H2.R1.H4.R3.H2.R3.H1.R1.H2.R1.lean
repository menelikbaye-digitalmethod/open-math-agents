import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1

/-! Sources of 13 in the nonbinary component and exclusion of the one-copy case. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H1.R1.H2
-- Credit: @RubberDuckDebug316
-- The two-component identities, partial products and the initial 103 case are due
-- to @sobrien032, parent #67559. Its calculation of the valuations in a prime
-- support is reused below. Graham's 1989 squarefree-odd-part theorem gives 1663
-- for a pure prime shift beyond 103. The present repeated prime can also supply
-- part of that shift, giving the combination 1117 + 1 = 2 * 13 * 43.

namespace OMA.Blue131

private theorem invNat {q k : ℕ} (kp : 0<k) (kq : k≤q) : (1:ℚ)/q≤1/k :=
  one_div_le_one_div_of_le (by exact_mod_cast kp) (by exact_mod_cast kq)

private theorem greater103 {q M : ℕ} (qp : 0<q) (mp : 0<M)
    (lo : ((103:ℚ)+1/M)*(1+1/q)≤104) : 103<q := by
  by_contra! small
  have r := invNat qp small
  have more : (103:ℚ)<103+1/M := lt_add_of_pos_right _ (by positivity)
  have up : (103:ℚ)*(1+1/q) < 104 :=
    (mul_lt_mul_of_pos_right more (by positivity)).trans_le lo
  linarith

private theorem prime_lower {q : ℕ} (qp : q.Prime) (big : 103<q) : 107≤q := by
  by_contra! small
  interval_cases q <;> norm_num at qp

private theorem impossible_one {q M : ℕ} (qp : q.Prime) (mass : 1000000≤M)
    (eqn : (103*M+1)*(q+1)=104*M*q) : False := by
  have mp : 0<M := by omega
  have rat : ((103:ℚ)+1/M)*(1+1/q)=104 := by
    have cast : (103*(M:ℚ)+1)*(q+1)=104*M*q := by exact_mod_cast eqn
    field_simp [show (M:ℚ)≠0 by exact_mod_cast mp.ne',show (q:ℚ)≠0 by exact_mod_cast qp.ne_zero]
    linarith
  have qlo := prime_lower qp (greater103 qp.pos mp rat.le)
  have cmp : ((103:ℚ)+1/M)*(1+1/q)≤(103+1/1000000)*(1+1/107) :=
    mul_le_mul (add_le_add_right (invNat (by decide) mass) _) (add_le_add_right (invNat (by decide) qlo) _)
      (by positivity) (by positivity)
  linarith

private theorem impossible_sorted {q r M : ℕ} (qp : q.Prime) (rp : r.Prime) (sorted : q≤r)
    (mass : 1000000≤M) (eqn : (103*M+1)*((q+1)*(r+1))=104*M*(q*r)) : False := by
  have mp : 0<M := by omega
  have rat : ((103:ℚ)+1/M)*(1+1/q)*(1+1/r)=104 := by
    have cast : (103*(M:ℚ)+1)*((q+1)*(r+1))=104*M*(q*r) := by exact_mod_cast eqn
    field_simp [show (M:ℚ)≠0 by exact_mod_cast mp.ne',show (q:ℚ)≠0 by exact_mod_cast qp.ne_zero,
      show (r:ℚ)≠0 by exact_mod_cast rp.ne_zero]
    linarith
  have qlo : 107≤q := prime_lower qp (greater103 qp.pos mp (by
    calc ((103:ℚ)+1/M)*(1+1/q) ≤ ((103:ℚ)+1/M)*(1+1/q)*(1+1/r) :=
           le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
         _ = 104 := rat))
  have upper {Q R : ℕ} (Qp : 0<Q) (Rp : 0<R) (Qq : Q≤q) (Rr : R≤r) :
      (104:ℚ) ≤ (103+1/1000000)*(1+1/(Q:ℚ))*(1+1/(R:ℚ)) := by
    rw [←rat]
    apply mul_le_mul _ (add_le_add_right (invNat Rp Rr) _) (by positivity) (by positivity)
    exact mul_le_mul (add_le_add_right (invNat (by decide) mass) _) (add_le_add_right (invNat Qp Qq) _)
      (by positivity) (by positivity)
  have qhigh : q<207 := by
    by_contra! h
    have impossible := upper (by decide : 0<207) (by decide : 0<207) h (h.trans sorted)
    norm_num at impossible
  have rhigh : r<3000 := by
    by_contra! h
    have impossible := upper (by decide : 0<107) (by decide : 0<3000) qlo h
    norm_num at impossible
  have dv : M∣(q+1)*(r+1) := by
    have d : M∣(103*M+1)*((q+1)*(r+1)) := eqn ▸ dvd_mul_of_dvd_left (dvd_mul_left M 104) _
    rwa [Nat.add_mul,one_mul,Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left M 103) _)] at d
  have bound : M≤(q+1)*(r+1) := Nat.le_of_dvd (by positivity) dv
  have upperprod := Nat.mul_le_mul (by omega : q+1≤207) (by omega : r+1≤3000)
  omega

theorem impossible_core {C : Finset ℕ} {M : ℕ} (pr : ∀ q∈C,q.Prime) (card : C.card≤2)
    (mass : 1000000≤M)
    (eqn : (103*M+1)*(∏ q∈C,(q+1))=104*M*(∏ q∈C,q)) : False := by
  by_cases zero : C.card=0
  · have := Finset.card_eq_zero.mp zero
    subst C
    simp only [Finset.prod_empty,mul_one] at eqn
    omega
  by_cases one : C.card=1
  · obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp one
    simp only [Finset.prod_singleton] at eqn
    exact impossible_one (pr q (Finset.mem_singleton_self _)) mass eqn
  have two : C.card=2 := by omega
  obtain ⟨q,r,ne,rfl⟩ := Finset.card_eq_two.mp two
  simp only [Finset.prod_pair ne] at eqn
  have qp := pr q (Finset.mem_insert_self _ _)
  have rp := pr r (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rcases le_total q r with h|h
  · exact impossible_sorted qp rp h mass eqn
  · apply impossible_sorted rp qp h mass
    simpa only [Nat.mul_comm] using eqn

theorem exclude_single103 {e : ℕ} {B : Finset ℕ}
    (bp : ∀ q∈B,q.Prime ∧ q≠2) (seven : 7∈B) (thirteen : 13∈B) (el : 4≤e)
    (blue : (1+103^e)*(∏ q∈B,(q+1))=2^7*103^(e-1)*(∏ q∈B,q)) : False := by
  let C := (B.erase 7).erase 13
  let M := 103^(e-1)
  have m0 : 1000000≤M := (by decide : 1000000≤103^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have oddM : Odd M := (by decide : Odd (103:ℕ)).pow
  have pC (q : ℕ) (h : q∈C) := bp q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have ht : 13∈B.erase 7 := Finset.mem_erase.mpr ⟨by decide,thirteen⟩
  have factor (f : ℕ→ℕ) : (∏ q∈B,f q)=f 7*(f 13*∏ q∈C,f q) := by
    rw [←Finset.mul_prod_erase B f seven,←Finset.mul_prod_erase (B.erase 7) f ht]
  have power : 103^e=103*M := by
    calc (103:ℕ)^e = 103^((e-1)+1) := congrArg (fun j : ℕ => 103^j) (by omega)
         _ = 103*M := by rw [pow_succ,Nat.mul_comm]
  have eqn : (103*M+1)*(∏ q∈C,(q+1))=104*M*(∏ q∈C,q) := by
    rw [factor (fun q => q+1),factor (fun q => q),power] at blue
    change (1+103*M)*(8*(14*∏ q∈C,(q+1)))=2^7*M*(7*(13*∏ q∈C,q)) at blue
    nlinarith only [blue]
  have bits : 2^C.card∣∏ q∈C,(q+1) := by
    have d (q : ℕ) (hq : q∈C) : 2∣q+1 := by
      have := Nat.odd_iff.mp ((pC q hq).1.odd_of_ne_two (pC q hq).2)
      omega
    simpa using Finset.prod_dvd_prod_of_dvd (fun q : ℕ => 2) (fun q : ℕ => q+1) d
  have odds : Odd (∏ q∈C,q) := by
    apply Nat.not_even_iff_odd.mp
    intro ev
    obtain ⟨q,hq,d⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp (even_iff_two_dvd.mp ev)
    exact ((pC q hq).1.odd_of_ne_two (pC q hq).2).not_two_dvd_nat d
  have card : C.card≤2 := by
    by_contra! large
    have eight : 8∣∏ q∈C,(q+1) := (pow_dvd_pow 2 large).trans bits
    have two : 2∣103*M+1 := by have := Nat.odd_iff.mp ((by decide : Odd (103:ℕ)).mul oddM); omega
    have prod := Nat.mul_dvd_mul two eight
    rw [eqn] at prod
    have sixteen : 8*2∣8*(13*M*∏ q∈C,q) := by convert prod using 1; ring
    exact (((by decide : Odd (13:ℕ)).mul oddM).mul odds).not_two_dvd_nat
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<8) sixteen)
  exact impossible_core (fun q h => (pC q h).1) card m0 eqn

private theorem cyclic {z e : ℕ} (period : z^12 ≡ 1 [MOD 13]) :
    z^e ≡ z^(e%12) [MOD 13] := by
  have val := (period.pow (e/12)).mul_right (z^(e%12))
  rw [←pow_mul,←pow_add,one_pow,one_mul,show 12*(e/12)+e%12=e by omega] at val
  exact val

theorem source_exponents {e z : ℕ} (oddList : Odd e → z∈([13,31,61,103,127,223,433,487]:List ℕ))
    (two : e%4=2 → z=181) (root : 13∣1+z^e) :
    Odd e ∧ (z=103 ∨ ((z=127 ∨ z=433) ∧ 3∣e)) := by
  have not4 : ¬4∣e := by
    rintro ⟨k,rfl⟩
    have hh := (ZMod.natCast_eq_zero_iff (1+z^(4*k)) 13).mpr root
    push_cast at hh
    rw [Nat.mul_comm 4 k,pow_mul] at hh
    exact (by decide : ∀ x : ZMod 13, 1+x^4≠0) _ hh
  have isOdd : Odd e := by
    by_contra even
    have rem := Nat.even_iff.mp (Nat.not_odd_iff_even.mp even)
    obtain rfl := two (by omega)
    have fact := ((by decide : 181^2 ≡ 1 [MOD 13]).pow (e/2)).add_left 1
    rw [←pow_mul,one_pow,show 2*(e/2)=e by omega] at fact
    exact (by decide : ¬13∣1+1) ((fact.dvd_iff (dvd_refl 13)).mp root)
  have listed := oddList isOdd
  have periods : ∀ z∈([13,31,61,103,127,223,433,487]:List ℕ), z≠13 → z^12 ≡ 1 [MOD 13] := by decide
  have z13 : z≠13 := by
    rintro rfl
    have nz : e≠0 := by have := Nat.odd_iff.mp isOdd; omega
    exact (by decide : ¬13∣1) ((Nat.dvd_add_left (dvd_pow_self 13 nz)).mp root)
  let j : Fin 12 := ⟨e%12,Nat.mod_lt _ (by decide)⟩
  have jr := (((cyclic (e:=e) (periods _ listed z13)).add_left 1).dvd_iff (dvd_refl 13)).mp root
  have jo : Odd j.val := by rw [Nat.odd_iff]; dsimp [j]; have := Nat.odd_iff.mp isOdd; omega
  have table : ∀ z∈([13,31,61,103,127,223,433,487]:List ℕ), ∀ i : Fin 12,
      Odd i.val → 13∣1+z^i.val → z=103 ∨ ((z=127 ∨ z=433) ∧ 3∣i.val) := by decide
  refine ⟨isOdd,?_⟩
  rcases table z listed j jo jr with h|⟨h,div⟩
  · exact Or.inl h
  · exact Or.inr ⟨h,by change 3∣e%12 at div; omega⟩

set_option maxRecDepth 8192 in
theorem small_supplier {q : ℕ} (qp : q.Prime) (q2 : q≠2) (d : 13∣q+1)
    (clean : ∀ r∈([3,5,7,11,17,169]:List ℕ), ¬r∣q+1) :
    q=103 ∨ q=1117 ∨ 1663≤q := by
  by_cases big : 1663≤q
  · exact Or.inr (Or.inr big)
  have odds := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
  let i : Fin 64 := ⟨q/26,by omega⟩
  have value : 26*i.val+25=q := by dsimp [i]; omega
  have table : ∀ j : Fin 64, let p:=26*j.val+25
      1663≤p ∨ p=103 ∨ p=1117 ∨ (∃ w : Fin 42, 1<w.val ∧ w.val<p ∧ w.val∣p) ∨
        3∣p+1 ∨ 5∣p+1 ∨ 7∣p+1 ∨ 11∣p+1 ∨ 17∣p+1 ∨ 169∣p+1 := by decide
  have row := table i
  dsimp only at row
  rw [value] at row
  rcases row with h|h|h|h|h|h|h|h|h|h
  · exact (big h).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨w,above,below,divisor⟩ := h
    rcases (Nat.dvd_prime qp).mp divisor with h|h <;> omega
  all_goals exact False.elim (clean _ (by decide) h)

theorem extra_window {B : Finset ℕ} {V D q : ℕ} (s : 7∈B) (h : 13∈B)
    (qb : q∈B) (n7 : q≠7) (n13 : q≠13)
    (window : ∀ J⊆B,(∏ p∈J,(p+1))*V<(∏ p∈J,p)*D) :
    (112*(q+1))*V < 91*q*D := by
  have sub : insert q ({7,13}:Finset ℕ) ⊆ B := Finset.insert_subset qb
    (Finset.insert_subset s (Finset.singleton_subset_iff.mpr h))
  have w := window _ sub
  have fresh : q∉({7,13}:Finset ℕ) := by simp [n7,n13]
  simp only [Finset.prod_insert fresh,Finset.prod_insert (by decide : (7:ℕ)∉({13}:Finset ℕ)),
    Finset.prod_singleton] at w
  nlinarith only [w]

theorem floor_of_window {B : Finset ℕ} {V D : ℕ} (s : 7∈B) (h : 13∈B) (lower : 4*D<5*V)
    (window : ∀ J⊆B,(∏ p∈J,(p+1))*V<(∏ p∈J,p)*D) :
    ∀ q∈B,q≠7 → q≠13 → 64<q := by
  intro q qb n7 n13
  have w := extra_window s h qb n7 n13 window
  by_contra! small
  have u := Nat.mul_le_mul_right (91*q) lower.le
  have v := Nat.mul_le_mul_right V (by omega : 7*q≤448)
  nlinarith only [w,u,v]

private theorem prime_total {B : Finset ℕ} (bp : ∀ q∈B,q.Prime) (r : ℕ) :
    (∏ q∈B,q).factorization r=if r∈B then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => (bp q hq).ne_zero)]
  calc ∑ q∈B,q.factorization r = ∑ q∈B,(if q=r then 1 else 0) := by
         apply Finset.sum_congr rfl
         intro q qb
         rw [(bp q qb).factorization,Finsupp.single_apply]
       _ = _ := by simp

theorem source_classes {z e β t : ℕ} {B : Finset ℕ} (zp : z.Prime) (zlo : 13≤z)
    (z3 : z%3=1) (zout : z∉B) (bp : ∀ q∈B,q.Prime ∧ q≠2) (seven : 7∈B) (thirteen : 13∈B)
    (floor' : ∀ q∈B,q≠7 → q≠13 → 64<q)
    (blue : (1+z^e)*(∏ q∈B,(q+1))=2^β*z^(e-t)*(∏ q∈B,q)) :
    (13∣1+z^e ∧ 103∉B) ∨
    (103∈B ∧ ¬13∣1+z^e) ∨
    (¬13∣1+z^e ∧ 103∉B ∧ ∃ q∈B,13∣q+1 ∧ ((q=1117 ∧ z=43) ∨ 1663≤q)) := by
  let Y := (1+z^e)*(∏ q∈B,(q+1))
  have Y0 : Y≠0 := Nat.mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q))
  have value {r : ℕ} (r2 : r≠2) (rz : r≠z) :
      Y.factorization r=if r∈B then 1 else 0 := by
    dsimp only [Y]
    rw [blue,Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun q h => (bp q h).1.ne_zero)),
      Finsupp.add_apply,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      prime_total (fun q h => (bp q h).1)]
    simp [Nat.factorization_pow,smul_eq_mul,Nat.prime_two.factorization,zp.factorization,
      Ne.symm r2,Ne.symm rz]
  have mem {r : ℕ} (rp : r.Prime) (r2 : r≠2) (rz : r≠z) (rd : r∣Y) : r∈B := by
    have pos := rp.factorization_pos_of_dvd Y0 rd
    by_contra no
    rw [value r2 rz,if_neg no] at pos
    omega
  have sq {r : ℕ} (rb : r∈B) : ¬r^2∣Y := by
    have rz : r≠z := fun e => zout (e ▸ rb)
    intro d
    have upper := ((bp r rb).1.pow_dvd_iff_le_factorization Y0).mp d
    rw [value (bp r rb).2 rz,if_pos rb] at upper
    omega
  have shift {q : ℕ} (qb : q∈B) : q+1∣∏ p∈B,(p+1) := Finset.dvd_prod_of_mem _ qb
  have outer {q : ℕ} (qb : q∈B) : q+1∣Y := dvd_mul_of_dvd_right (shift qb) _
  have exclusive (d : 13∣1+z^e) (in103 : 103∈B) : False :=
    sq thirteen (by simpa only [pow_two] using Nat.mul_dvd_mul d ((by decide : 13∣103+1).trans (shift in103)))
  by_cases root : 13∣1+z^e
  · exact Or.inl ⟨root,exclusive root⟩
  by_cases in103 : 103∈B
  · exact Or.inr (Or.inl ⟨in103,root⟩)
  refine Or.inr (Or.inr ⟨root,in103,?_⟩)
  have present : 13∣Y := by
    dsimp only [Y]
    rw [blue]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) thirteen) _
  have d := ((by decide : Nat.Prime 13).dvd_mul.mp present).resolve_left root
  obtain ⟨q,qb,qd⟩ := ((by decide : Nat.Prime 13).prime.dvd_finsetProd_iff (fun p : ℕ => p+1)).mp d
  have q13 : q≠13 := by rintro rfl; exact (by decide : ¬13∣13+1) qd
  have small {r : ℕ} (rp : r.Prime) (r2 : r≠2) (rz : r≠z) (r7 : r≠7) (r13 : r≠13)
      (cap : r≤64) (h : r∣q+1) : False :=
    (not_lt_of_ge cap) (floor' r (mem rp r2 rz (h.trans (outer qb))) r7 r13)
  have no7 : ¬7∣q+1 := by
    intro hit
    have sub : ({q,13}:Finset ℕ)⊆B := Finset.insert_subset qb (Finset.singleton_subset_iff.mpr thirteen)
    have prod := Finset.prod_dvd_prod_of_subset _ _ (fun w : ℕ => w+1) sub
    rw [Finset.prod_pair q13] at prod
    exact sq seven (dvd_mul_of_dvd_right
      (by simpa only [pow_two] using (Nat.mul_dvd_mul hit (by decide : 7∣13+1)).trans prod) _)
  have clean : ∀ r∈([3,5,7,11,17,169]:List ℕ), ¬r∣q+1 := by
    intro r listed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl|rfl|rfl|rfl
    · exact small (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)
    · exact small (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)
    · exact no7
    · exact small (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)
    · exact small (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)
    · exact fun h => sq thirteen (h.trans (outer qb))
  refine ⟨q,qb,qd,?_⟩
  rcases small_supplier (bp q qb).1 (bp q qb).2 qd clean with h|h|h
  · exact (in103 (h ▸ qb)).elim
  · subst q
    refine Or.inl ⟨rfl,?_⟩
    by_contra! diff
    exact small (by decide : Nat.Prime 43) (by decide) (Ne.symm diff) (by decide) (by decide) (by decide) (by decide)
  · exact Or.inr h

theorem sharp103 {B : Finset ℕ} {V D : ℕ} (seven : 7∈B) (thirteen : 13∈B) (in103 : 103∈B)
    (lower : 4*D<5*V) (window : ∀ J⊆B,(∏ p∈J,(p+1))*V<(∏ p∈J,p)*D) :
    128*V<103*D ∧ ∀ q∈B,q≠7 → q≠13 → q≠103 → 512<3*q := by
  let G : Finset ℕ := {103,7,13}
  have sub : G⊆B := Finset.insert_subset in103 (Finset.insert_subset seven (Finset.singleton_subset_iff.mpr thirteen))
  have shifted : (∏ p∈G,(p+1))=11648 := by decide
  have prod : (∏ p∈G,p)=9373 := by decide
  have w := window _ sub
  rw [shifted,prod] at w
  refine ⟨by omega,?_⟩
  intro q qb q7 q13 q103
  have fresh : q∉G := by simp [G,q103,q7,q13]
  have full := window (insert q G) (Finset.insert_subset qb sub)
  rw [Finset.prod_insert fresh,Finset.prod_insert fresh,shifted,prod] at full
  by_contra! small
  have u := Nat.mul_le_mul_right (9373*q) lower.le
  have v := Nat.mul_le_mul_right (91*V) small
  nlinarith only [full,u,v]

private theorem split_dyadic (k : ℕ) : (2:ℕ)^k=2^(k/2)*2^(k-k/2) := by
  rw [←pow_add,show k/2+(k-k/2)=k by omega]

private theorem between_powers {v b k : ℕ} (low : 4*2^b<5*v) (high : 16*v<13*2^b)
    (left : 13*2^k≤16*v) (right : 5*v≤4*2^(k+1)) : False := by
  rcases le_or_gt b k with h|h
  · have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  · have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k+1≤b)
    omega

theorem first_103 {t b : ℕ} (t2 : 2≤t) (low : 4*2^b<5*103^t) (high : 16*103^t<13*2^b) :
    52≤t := by
  by_contra! short
  let witness : List ℕ := [0, 6, 13, 20, 27, 33, 40, 47, 53, 60, 67, 73, 80, 87, 93, 100, 107, 113, 120, 127, 134, 140, 147, 154, 160, 167, 174, 180, 187, 194, 200, 207, 214, 220, 227, 234, 241, 247, 254, 261, 267, 274, 281, 287, 294, 301, 307, 314, 321, 327, 334, 341]
  have table : ∀ i : Fin 52, let k:=witness[i.val]?.getD 0
      let v := 2^(k/2)*2^(k-k/2)
      i.val<2 ∨ (13*v≤16*103^i.val ∧ 5*103^i.val≤4*(v*2)) := by decide
  rcases table ⟨t,short⟩ with no|⟨l,r⟩
  · exact (Nat.not_lt_of_ge t2) no
  · apply between_powers (k:=witness[t]?.getD 0) low high
    · rw [split_dyadic]
      exact l
    · rw [pow_succ,split_dyadic]
      exact r

theorem first_127 {t b : ℕ} (t2 : 2≤t) (low : 4*2^b<5*127^t) (high : 16*127^t<13*2^b) :
    27≤t := by
  by_contra! short
  let witness : List ℕ := [0, 7, 14, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 98, 105, 112, 119, 126, 133, 140, 147, 154, 161, 168, 175, 182]
  have table : ∀ i : Fin 27, let k:=witness[i.val]?.getD 0
      let v := 2^(k/2)*2^(k-k/2)
      i.val<2 ∨ (13*v≤16*127^i.val ∧ 5*127^i.val≤4*(v*2)) := by decide
  rcases table ⟨t,short⟩ with no|⟨l,r⟩
  · exact (Nat.not_lt_of_ge t2) no
  · apply between_powers (k:=witness[t]?.getD 0) low high
    · rw [split_dyadic]
      exact l
    · rw [pow_succ,split_dyadic]
      exact r

theorem first_433 {t b : ℕ} (t2 : 2≤t) (low : 4*2^b<5*433^t) (high : 16*433^t<13*2^b) :
    22≤t := by
  by_contra! short
  let witness : List ℕ := [0, 9, 17, 26, 35, 44, 52, 61, 70, 79, 87, 96, 105, 114, 122, 131, 140, 149, 157, 166, 175, 184]
  have table : ∀ i : Fin 22, let k:=witness[i.val]?.getD 0
      let v := 2^(k/2)*2^(k-k/2)
      i.val<2 ∨ (13*v≤16*433^i.val ∧ 5*433^i.val≤4*(v*2)) := by decide
  rcases table ⟨t,short⟩ with no|⟨l,r⟩
  · exact (Nat.not_lt_of_ge t2) no
  · apply between_powers (k:=witness[t]?.getD 0) low high
    · rw [split_dyadic]
      exact l
    · rw [pow_succ,split_dyadic]
      exact r

theorem first_43 {t b : ℕ} (t2 : 2≤t) (low : 4*2^b<5*43^t) (high : 16*43^t<13*2^b) :
    11≤t := by
  by_contra! short
  let witness : List ℕ := [0, 5, 11, 16, 22, 27, 32, 38, 43, 49, 54]
  have table : ∀ i : Fin 11, let k:=witness[i.val]?.getD 0
      let v := 2^(k/2)*2^(k-k/2)
      i.val<2 ∨ (13*v≤16*43^i.val ∧ 5*43^i.val≤4*(v*2)) := by decide
  rcases table ⟨t,short⟩ with no|⟨l,r⟩
  · exact (Nat.not_lt_of_ge t2) no
  · apply between_powers (k:=witness[t]?.getD 0) low high
    · rw [split_dyadic]
      exact l
    · rw [pow_succ,split_dyadic]
      exact r

end OMA.Blue131

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1_H2_R1

open OMA.Blue131
open scoped Classical

def H1 : Prop :=
  ∃ K : ℕ, ∀ n z : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({z} : Finset ℕ))
  let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  let R := P.filter (fun p => ∃ q∈P, q∣2^a+1 ∧ Relation.ReflTransGen edge q p)
  let B := P\R
  let X := (2^a+1)*(∏ q∈R,(q+1))
  let Y := (1+z^e)*(∏ q∈B,(q+1))
  let α := X.factorization 2
  let β := Y.factorization 2
  let t := X.factorization z
  Erdos1052.IsUnitaryPerfect n → z.Prime → 13≤z → z≤499 → z%3=1 →
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) → a%20≠10 → a%28≠14 →
  5∣n → ¬3∣1+z^e → ¬5∣1+z^e → a%4=2 →
  (α+β=a+1 ∧ t+Y.factorization z=e ∧
    X=2^α*z^t*(∏ q∈R,q) ∧ Y=2^β*z^(e-t)*(∏ q∈B,q)) →
  (Squarefree (2^a+1) ∧ (13∣2^a+1 ↔ 3∣a) ∧
    ∀ p : ℕ, p.Prime → p∣2^a+1 → p=5 ∨ p=13 ∨ 499<p) →
  ((Odd e → z∈([13,31,61,103,127,223,433,487] : List ℕ)) ∧
    (e%4=2 → z=181)) →
  (0<t ∧ 3*t<β ∧ β≤9*t ∧ B.card+1≤β ∧
    (∀ q∈insert (z^e) B, q≤(fun b : ℕ => (2^β+1)*b^2)^[β] (z^t)) ∧
    4*2^β<5*z^t ∧ z^t<2^β ∧ e≤t*(3*2^β-2)) →
  (13∈B ∧ 7∈B ∧ ¬3∣a ∧ 16*z^t<13*2^β ∧ 2≤t ∧
    (∀ q∈B, q≠7 → q≠13 → 64<q)) →
  (13∣1+z^e ∧ 103∉B ∧ Odd e ∧
    ((z=103 ∧ 52≤t) ∨ (((z=127 ∧ 27≤t) ∨ (z=433 ∧ 22≤t)) ∧ 3∣e))) → α+t≤K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n z : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({z} : Finset ℕ))
  let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  let R := P.filter (fun p => ∃ q∈P, q∣2^a+1 ∧ Relation.ReflTransGen edge q p)
  let B := P\R
  let X := (2^a+1)*(∏ q∈R,(q+1))
  let Y := (1+z^e)*(∏ q∈B,(q+1))
  let α := X.factorization 2
  let β := Y.factorization 2
  let t := X.factorization z
  Erdos1052.IsUnitaryPerfect n → z.Prime → 13≤z → z≤499 → z%3=1 →
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) → a%20≠10 → a%28≠14 →
  5∣n → ¬3∣1+z^e → ¬5∣1+z^e → a%4=2 →
  (α+β=a+1 ∧ t+Y.factorization z=e ∧
    X=2^α*z^t*(∏ q∈R,q) ∧ Y=2^β*z^(e-t)*(∏ q∈B,q)) →
  (Squarefree (2^a+1) ∧ (13∣2^a+1 ↔ 3∣a) ∧
    ∀ p : ℕ, p.Prime → p∣2^a+1 → p=5 ∨ p=13 ∨ 499<p) →
  ((Odd e → z∈([13,31,61,103,127,223,433,487] : List ℕ)) ∧
    (e%4=2 → z=181)) →
  (0<t ∧ 3*t<β ∧ β≤9*t ∧ B.card+1≤β ∧
    (∀ q∈insert (z^e) B, q≤(fun b : ℕ => (2^β+1)*b^2)^[β] (z^t)) ∧
    4*2^β<5*z^t ∧ z^t<2^β ∧ e≤t*(3*2^β-2)) →
  (13∈B ∧ 7∈B ∧ ¬3∣a ∧ 16*z^t<13*2^β ∧ 2≤t ∧
    (∀ q∈B, q≠7 → q≠13 → 64<q)) →
  (103∈B ∧ ¬13∣1+z^e ∧ 128*z^t<103*2^β ∧
    (∀ q∈B, q≠7 → q≠13 → q≠103 → 512<3*q)) → α+t≤K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n z : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({z} : Finset ℕ))
  let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  let R := P.filter (fun p => ∃ q∈P, q∣2^a+1 ∧ Relation.ReflTransGen edge q p)
  let B := P\R
  let X := (2^a+1)*(∏ q∈R,(q+1))
  let Y := (1+z^e)*(∏ q∈B,(q+1))
  let α := X.factorization 2
  let β := Y.factorization 2
  let t := X.factorization z
  Erdos1052.IsUnitaryPerfect n → z.Prime → 13≤z → z≤499 → z%3=1 →
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) → a%20≠10 → a%28≠14 →
  5∣n → ¬3∣1+z^e → ¬5∣1+z^e → a%4=2 →
  (α+β=a+1 ∧ t+Y.factorization z=e ∧
    X=2^α*z^t*(∏ q∈R,q) ∧ Y=2^β*z^(e-t)*(∏ q∈B,q)) →
  (Squarefree (2^a+1) ∧ (13∣2^a+1 ↔ 3∣a) ∧
    ∀ p : ℕ, p.Prime → p∣2^a+1 → p=5 ∨ p=13 ∨ 499<p) →
  ((Odd e → z∈([13,31,61,103,127,223,433,487] : List ℕ)) ∧
    (e%4=2 → z=181)) →
  (0<t ∧ 3*t<β ∧ β≤9*t ∧ B.card+1≤β ∧
    (∀ q∈insert (z^e) B, q≤(fun b : ℕ => (2^β+1)*b^2)^[β] (z^t)) ∧
    4*2^β<5*z^t ∧ z^t<2^β ∧ e≤t*(3*2^β-2)) →
  (13∈B ∧ 7∈B ∧ ¬3∣a ∧ 16*z^t<13*2^β ∧ 2≤t ∧
    (∀ q∈B, q≠7 → q≠13 → 64<q)) →
  (¬13∣1+z^e ∧ 103∉B ∧ ∃ q∈B, 13∣q+1 ∧ ((q=1117 ∧ z=43 ∧ 11≤t) ∨ 1663≤q)) → α+t≤K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1.H2 := by
  classical
  rintro ⟨k1,rootBound⟩ ⟨k2,simpleBound⟩ ⟨k3,otherBound⟩
  refine ⟨max k1 (max k2 k3),?_⟩
  intro n z a e P edge R B X Y α β t hn zp lo hi mod3 hs a20 a28 five no3 no5 a4 bal profile layers data last
  have pp (q : ℕ) (mem : q∈P) : q.Prime ∧ q≠2 := by
    have qn := (Finset.mem_filter.mp mem).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase qn),(Finset.mem_erase.mp qn).1⟩
  have rs : R⊆P := Finset.filter_subset ..
  have bs : B⊆P := Finset.sdiff_subset
  have bp (q : ℕ) (qb : q∈B) := pp q (bs qb)
  have zout : z∉B := fun zb => (Finset.mem_filter.mp (bs zb)).2 (Finset.mem_singleton_self z)
  have te : t≤e := by have := bal.2.1; omega
  have blue : (1+z^e)*(∏ q∈B,(q+1))=2^β*z^(e-t)*(∏ q∈B,q) := bal.2.2.2
  have window := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1.root_windows
    zp.pos (fun q qr => (pp q (rs qr)).1.pos) (fun q qb => (bp q qb).1.pos)
    bal.1 te bal.2.2.1 blue).2
  obtain ⟨thirteen,seven,na,interval,hOne⟩ := last
  have lower : 4*2^β<5*z^t := data.2.2.2.2.2.1
  have floor' := floor_of_window seven thirteen lower window
  have t2 : 2≤t := by
    by_contra! sm
    have one : t=1 := by have := data.1; omega
    obtain ⟨pair,b7,four,_⟩ := hOne one
    have mine : 2≤e := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp (((hs z).mpr rfl).2.2)
    have e4 : 4≤e := by omega
    apply exclude_single103 bp seven thirteen e4
    simpa only [pair,b7,one] using blue
  have improved := And.intro thirteen (And.intro seven (And.intro na (And.intro interval (And.intro t2 floor'))))
  rcases source_classes zp lo mod3 zout bp seven thirteen floor' blue with ⟨root,out⟩|⟨hit,no⟩|other
  · have ⟨odd,branches⟩ := source_exponents layers.1 layers.2 root
    apply (rootBound n z hn zp lo hi mod3 hs a20 a28 five no3 no5 a4 bal profile layers data improved ?_).trans (le_max_left ..)
    refine ⟨root,out,odd,?_⟩
    rcases branches with p|⟨p|p,d⟩
    · exact Or.inl ⟨p,first_103 t2 (p ▸ lower) (p ▸ interval)⟩
    · exact Or.inr ⟨Or.inl ⟨p,first_127 t2 (p ▸ lower) (p ▸ interval)⟩,d⟩
    · exact Or.inr ⟨Or.inr ⟨p,first_433 t2 (p ▸ lower) (p ▸ interval)⟩,d⟩
  · have sharp := sharp103 seven thirteen hit lower window
    exact (simpleBound n z hn zp lo hi mod3 hs a20 a28 five no3 no5 a4 bal profile layers data improved
      ⟨hit,no,sharp⟩).trans ((le_max_left k2 k3).trans (le_max_right ..))
  · apply (otherBound n z hn zp lo hi mod3 hs a20 a28 five no3 no5 a4 bal profile layers data improved ?_).trans
      ((le_max_right k2 k3).trans (le_max_right ..))
    obtain ⟨absent,out,q,qb,qd,h|h⟩ := other
    · exact ⟨absent,out,q,qb,qd,Or.inl ⟨h.1,h.2,first_43 t2 (h.2 ▸ lower) (h.2 ▸ interval)⟩⟩
    · exact ⟨absent,out,q,qb,qd,Or.inr h⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1_H2_R1
