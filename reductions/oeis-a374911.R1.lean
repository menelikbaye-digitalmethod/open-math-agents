import OMAStatements.S_oeis_a374911

-- Reduction oeis-a374911.R1 of Bryle Morga's conjecture (OEIS A374911).
-- Credit: @Medrov
/-!
Every positive odd value is attained. For the even values it suffices that
they are unbounded (H1) and that an attained even value at least 18 supplies
the preceding even value (H2). Values up to 14 are treated explicitly.

Source of the recurrence and the observation on powers of two:
https://oeis.org/A374911 (Bryle Morga). The prime-power order calculation
uses Mathlib.RingTheory.ZMod.UnitsCyclic, ZMod.orderOf_one_add_mul_prime.
The alternating powers of 5 and 17 and the calculation at a Wagstaff prime
are developed here for this recurrence.
-/
namespace OMA.R_oeis_a374911_R1
open OMA.S_oeis_a374911

private theorem zero : a 0 = 1 := by rw [a.eq_def]; simp
private theorem one : a 1 = 2 := by rw [a.eq_def]; norm_num [zero]

private theorem euler_mult {x m e : ℕ} (h : x.Coprime m) (hm : m.totient ∣ e) :
    x^e ≡ 1 [MOD m] := by
  obtain ⟨d,rfl⟩ := hm
  simpa [pow_mul] using Nat.ModEq.pow d (Nat.ModEq.pow_totient h)

private theorem tot_two (k : ℕ) : (2^k).totient ∣ 2^k := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp [pow_succ]

private theorem power_two {k : ℕ} (hk : 1 ≤ k) : a (2^k) = 3 := by
  have size : 1 < 2^k := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have m := euler_mult ((show Nat.Coprime 3 2 by decide).pow_right k) (tot_two k)
  have h₃ : 3^(2^k)%(2^k)=1 := Eq.trans m (Nat.mod_eq_of_lt size)
  have h₂ := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (Nat.lt_two_pow_self.le : k ≤ 2^k))
  rw [a.eq_def, dif_neg (by omega), h₂, h₃, zero, one]

private theorem lift_value {c d k : ℕ} (fc : ∃ p j : ℕ, (p=5 ∨ p=17) ∧ c=p^j) (h : 4 ≤ k)
    (small : d < c) (inverse : 2^k*d ≡ 1 [MOD c]) :
    a (2^k*c) = a (2^k*d)+2 := by
  obtain ⟨p,j,hp,rfl⟩ := fc
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have h₂ : Nat.Coprime 2 p := by rcases hp with rfl|rfl <;> decide
  have h₃ : Nat.Coprime 3 p := by rcases hp with rfl|rfl <;> decide
  have hd16 : p-1 ∣ 2^k := by
    apply dvd_trans (b:=2^4)
    · rcases hp with rfl|rfl <;> decide
    · exact Nat.pow_dvd_pow _ h
  have pa : 0 < p^j := pow_pos pp.pos _
  have bpos : 0 < 2^k := by positivity
  have size : 1 < 2^k*p^j := lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) (Nat.le_mul_of_pos_right _ pa)
  have tot : (p^j).totient ∣ 2^k*p^j := by
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.totient_prime_pow_succ pp, mul_comm (p^j)]
      exact Nat.mul_dvd_mul hd16 (Nat.pow_dvd_pow _ (by omega))
  have three := (Nat.modEq_and_modEq_iff_modEq_mul (h₂.pow k j)).mp
    ⟨euler_mult ((show Nat.Coprime 3 2 by decide).pow_right k) ((tot_two k).trans (Nat.dvd_mul_right ..)),
     euler_mult (h₃.pow_right j) tot⟩
  have low : 2^k ∣ 2^(2^k*p^j) := Nat.pow_dvd_pow _ ((Nat.lt_two_pow_self (n:=k)).le.trans (Nat.le_mul_of_pos_right _ pa))
  have two := (Nat.modEq_and_modEq_iff_modEq_mul (h₂.pow k j)).mp
    ⟨(Nat.modEq_zero_iff_dvd.mpr low).trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right (2^k) d)).symm,
     (euler_mult (h₂.pow_right j) tot).trans inverse.symm⟩
  rw [a.eq_def, dif_neg (by omega), Eq.trans two (Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left small bpos)),
    Eq.trans three (Nat.mod_eq_of_lt size), one]

private theorem order65536 (p : ℕ) (hp : p=5 ∨ p=17) (j : ℕ) :
    orderOf (65536 : ZMod (p^(j+1))) = p^j := by
  rcases hp with rfl|rfl
  · convert ZMod.orderOf_one_add_mul_prime (p:=5) (by decide) (by decide) 13107 (by decide) j using 1
    norm_num
  · convert ZMod.orderOf_one_add_mul_prime (p:=17) (by decide) (by decide) 3855 (by decide) j using 1
    norm_num

/-- In the 1 mod p residue class, multiplication by powers of 65536
visits every class mod the next prime power. -/
private theorem solve_exp (p j c : ℕ) (hp : p=5 ∨ p=17) (hc : c ≡ 1 [MOD p]) :
    ∃ u : ℕ, 65536^u*c ≡ 1 [MOD p^(j+1)] := by
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have ppos := pp.pos
  have pm : 1 < p := pp.one_lt
  have jp : 0 < p^j := pow_pos ppos _
  let M := p^(j+1)
  have mdvd : p ∣ M := dvd_pow_self _ (by omega)
  have mp : 0<M := pow_pos ppos _
  have mgt : 1<M := one_lt_pow₀ pm (by omega)
  have powmod : 65536 ≡ 1 [MOD p] := by rcases hp with rfl|rfl <;> decide
  let r (i : Fin (p^j)) := 65536^i.val*c % M
  have res (i : Fin (p^j)) : r i % p = 1 := by
    change (65536^i.val*c % M)%p = 1
    rw [Nat.mod_mod_of_dvd _ mdvd]
    exact Eq.trans (show 65536^i.val*c ≡ 1 [MOD p] by simpa using (powmod.pow i.val).mul hc)
      (Nat.mod_eq_of_lt pm)
  let f (i : Fin (p^j)) : Fin (p^j) := ⟨r i / p, (Nat.div_lt_iff_lt_mul ppos).mpr
    (by simpa [r,M,pow_succ] using (Nat.mod_lt (65536^i.val*c) mp))⟩
  have hcp : p.Coprime c := pp.coprime_iff_not_dvd.mpr (fun z => by
    have hz := Nat.mod_eq_zero_of_dvd z
    have he := Eq.trans hc (Nat.mod_eq_of_lt pm)
    omega)
  have ord := order65536 p hp j
  have finord : IsOfFinOrder (65536 : ZMod M) := orderOf_pos_iff.mp (ord.symm ▸ jp)
  have inj : Function.Injective f := by
    intro i l eq
    have quot : r i / p = r l / p := congrArg Fin.val eq
    have er : r i = r l := by
      have a₁ := Nat.div_add_mod (r i) p
      have a₂ := Nat.div_add_mod (r l) p
      rw [res i,quot] at a₁
      rw [res l] at a₂
      omega
    have hmul : c * 65536^i.val ≡ c * 65536^l.val [MOD M] := by simpa only [Nat.ModEq,r,mul_comm c] using er
    have hpow := Nat.ModEq.cancel_left_of_coprime (hcp.pow_left (j+1)) hmul
    have v := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow
    push_cast at v
    have v' := finord.pow_eq_pow_iff_modEq.mp v
    rw [ord] at v'
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt l.isLt] using v')
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj (⟨0,jp⟩ : Fin (p^j))
  have q0 : r i / p = 0 := congrArg Fin.val hi
  have hri := Nat.div_add_mod (r i) p
  rw [q0,res i] at hri
  exact ⟨i.val, Eq.trans (by simpa using hri.symm : r i = 1) (Nat.mod_eq_of_lt mgt).symm⟩

private theorem flip {p q : ℕ} (h : ((p=5 ∧ q=17) ∨ (p=17 ∧ q=5))) : ((q=5 ∧ p=17) ∨ (q=17 ∧ p=5)) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

private theorem left_prime {p q : ℕ} (h : ((p=5 ∧ q=17) ∨ (p=17 ∧ q=5))) : p=5 ∨ p=17 :=
  h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

private theorem cop {p q : ℕ} (h : ((p=5 ∧ q=17) ∨ (p=17 ∧ q=5))) : p.Coprime q := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

private theorem pow16 {p q : ℕ} (h : ((p=5 ∧ q=17) ∨ (p=17 ∧ q=5))) (i : ℕ) : p^(16*i) ≡ 1 [MOD q] := by
  have m : p^16 ≡ 1 [MOD q] := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  simpa [pow_mul] using m.pow i

private theorem chain (h : ℕ) : ∃ p q i j : ℕ, ((p=5 ∧ q=17) ∨ (p=17 ∧ q=5)) ∧ (∀ k : ℕ, 4 ≤ k →
      2^k * p^(16*i) ≡ 1 [MOD q^(16*j)] →
      2^k * q^(16*j) ≡ 1 [MOD p^(16*i)] → a (2^k * q^(16*j)) = 2*h+3) := by
  induction h with
  | zero =>
    refine ⟨5,17,0,0,Or.inl ⟨rfl,rfl⟩,?_⟩
    intro k hk _ _
    simpa using power_two (k:=k) (by omega)
  | succ h ih =>
    obtain ⟨p,q,i,j,pq,L⟩ := ih
    let y := q^(16*j)
    have gp : 1<p := by rcases left_prime pq with rfl|rfl <;> decide
    have gq : 1<q := by rcases left_prime (flip pq) with rfl|rfl <;> decide
    have py : 0<y := pow_pos (by omega : 0<q) _
    have ph : 0<y.totient := Nat.totient_pos.mpr py
    let z := i+y.totient*(y+1)
    have iz : i ≤ z := Nat.le_add_right _ _
    have yz : y < p^(16*z) := by
      have et : y+1 ≤ y.totient*(y+1) := Nat.le_mul_of_pos_left _ ph
      have ysz : y ≤ 16*z := by dsimp [z]; omega
      exact lt_of_le_of_lt ysz (Nat.lt_pow_self gp)
    have congr : p^(16*z) ≡ p^(16*i) [MOD y] := by
      have m := euler_mult ((cop pq).pow_right (16*j)) (m:=y) (e:=16*(y.totient*(y+1)))
        (by exact ⟨16*(y+1),by ring⟩)
      rw [show 16*z = 16*i+16*(y.totient*(y+1)) by dsimp [z];ring, pow_add]
      simpa using m.mul_left (p^(16*i))
    refine ⟨q,p,j,z,flip pq,?_⟩
    intro k hk hi hj
    have old1 : 2^k * p^(16*i) ≡ 1 [MOD y] := (congr.symm.mul_left (2^k)).trans hj
    have old2 := hi.of_dvd (Nat.pow_dvd_pow p (show 16*i ≤ 16*z by omega))
    have H := L k hk old1 old2
    have new := lift_value (c:=p^(16*z)) (d:=y) ⟨p,16*z,left_prime pq,rfl⟩ hk yz hi
    change a (2^k*p^(16*z)) = _
    rw [new]
    change a (2^k*q^(16*j))+2 = _
    omega

private theorem shift_exp {p u v : ℕ} (h : p=5 ∨ p=17) (j : ℕ) (e : u ≡ v [MOD p^j]) :
    65536^u ≡ 65536^v [MOD p^(j+1)] := by
  have pp : 0<p := by rcases h with rfl|rfl <;> decide
  have o := order65536 p h j
  have fin : IsOfFinOrder (65536 : ZMod (p^(j+1))) := orderOf_pos_iff.mp (by rw [o]; positivity)
  have z := fin.pow_eq_pow_iff_modEq.mpr (by rwa [o] : u ≡ v [MOD orderOf (65536 : ZMod (p^(j+1)))])
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using z)

private theorem match_pair {p q : ℕ} (pq : ((p=5 ∧ q=17) ∨ (p=17 ∧ q=5))) (i j : ℕ) :
    ∃ k : ℕ, 4≤k ∧ 2^k * p^(16*i) ≡ 1 [MOD q^(16*j)] ∧ 2^k * q^(16*j) ≡ 1 [MOD p^(16*i)] := by
  let I := 16*i
  let J := 16*j
  obtain ⟨u,hu⟩ := solve_exp p I _ (left_prime pq) (pow16 (flip pq) j)
  obtain ⟨v,hv⟩ := solve_exp q J _ (left_prime (flip pq)) (pow16 pq i)
  let pair := Nat.chineseRemainder ((cop pq).pow I J) u v
  let t := pair.val+(p^I*q^J)
  have hp : p=5 ∨ p=17 := left_prime pq
  have hq : q=5 ∨ q=17 := left_prime (flip pq)
  have pp : 0<p := by rcases hp with rfl|rfl <;> decide
  have qp : 0<q := by rcases hq with rfl|rfl <;> decide
  have tp : 0<t := by dsimp [t]; positivity
  have ep : t ≡ u [MOD p^I] :=
    (Nat.ModEq.refl pair.val |>.add (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right _ _))).trans
      (by simpa using pair.prop.1)
  have eq : t ≡ v [MOD q^J] :=
    (Nat.ModEq.refl pair.val |>.add (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left _ _))).trans
      (by simpa using pair.prop.2)
  have eqp := ((shift_exp hp I ep).mul_right (q^J)).trans hu
  have eqq := ((shift_exp hq J eq).mul_right (p^I)).trans hv
  refine ⟨16*t,by omega,?_,?_⟩ <;> rw [pow_mul (2:ℕ) 16 t,show (2:ℕ)^16=65536 by decide]
  · exact eqq.of_dvd (Nat.pow_dvd_pow q (Nat.le_succ J))
  · exact eqp.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ I))

/-- Every positive odd integer is a term of the published sequence. -/
theorem all_odd (m : ℕ) (odd : Odd m) : ∃ n : ℕ, a n = m := by
  obtain ⟨s,rfl⟩ := odd
  cases s with
  | zero => exact ⟨0,zero⟩
  | succ s =>
    obtain ⟨p,q,i,j,pq,L⟩ := chain s
    obtain ⟨k,hk,hp,hq⟩ := match_pair pq i j
    exact ⟨2^k*q^(16*j), by rw [L k hk hp hq]; omega⟩

private theorem two_mod_three {p : ℕ} (op : Odd p) : 2^p ≡ 2 [MOD 3] := by
  obtain ⟨i,rfl⟩ := op
  rw [show 2*i+1=(2*i)+1 by omega,pow_succ,pow_mul]
  have h := Nat.ModEq.pow i (by decide : 2^2 ≡ 1 [MOD 3])
  simpa using h.mul_right 2

private theorem tripled_two {p : ℕ} (hp : 1≤p) (op : Odd p) :
    a (2^p*3)=3+a (2^p+1) := by
  let B := 2^p
  have bpos : 0<B := by dsimp [B]; positivity
  have bl : 1<B := one_lt_pow₀ (by decide) (by omega)
  have cp : B.Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left _
  have ud : B∣2^(B*3) := Nat.pow_dvd_pow _ ((Nat.lt_two_pow_self (n:=p)).le.trans (by omega))
  have tw₀ : 2^(B*3) ≡ B*2 [MOD B] :=
    (Nat.modEq_zero_iff_dvd.mpr ud).trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right B 2)).symm
  have bd : 2∣B := Nat.pow_dvd_pow 2 hp
  have tw₁ : 2^(B*3) ≡ 1 [MOD 3] := euler_mult (by decide) (by
    change 2 ∣ B*3; exact bd.trans (Nat.dvd_mul_right B 3))
  have v := (two_mod_three op).mul_right 2
  have tw : 2^(B*3) ≡ B*2 [MOD B*3] :=
    (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨tw₀,tw₁.trans (v.trans (by decide)).symm⟩
  have th₀ : 3^(B*3) ≡ 1 [MOD B] := euler_mult
    ((by decide : Nat.Coprime 3 2).pow_right p) ((tot_two p).trans (Nat.dvd_mul_right B 3))
  have u : B+1 ≡ 1 [MOD B] := by simp [Nat.ModEq]
  have th₁ : 3^(B*3) ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by omega))
  have u' := (two_mod_three op).add_right 1
  have th : 3^(B*3) ≡ B+1 [MOD B*3] :=
    (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
      ⟨th₀.trans u.symm,th₁.trans (u'.trans (by decide)).symm⟩
  change a (B*3) = 3+a (B+1)
  rw [a.eq_def,dif_neg (by omega),Eq.trans tw (Nat.mod_eq_of_lt (by omega)),
    Eq.trans th (Nat.mod_eq_of_lt (by omega))]
  rw [show B*2=2^(p+1) by rfl,power_two (by omega)]

private theorem small8 : a 8=3 := power_two (k:=3) (by decide)

private theorem small27 : a 27=8 := by
  have step {n x y bx by' : ℕ} (hn : n ≠ 0) (h₂ : 2^n%n=x) (h₃ : 3^n%n=y)
      (hx : a x=bx) (hy : a y=by') : a n=bx+by' := by rw [a.eq_def,dif_neg hn,h₂,h₃,hx,hy]
  have h₂ : a 2=3 := power_two (k:=1) (by decide)
  have h₃ : a 3=4 := step (x:=2) (y:=0) (by decide) (by decide) (by decide) h₂ zero
  have h₄ : a 4=3 := power_two (k:=2) (by decide)
  have h₉ : a 9=4 := step (x:=8) (y:=0) (by decide) (by decide) (by decide) small8 zero
  have h₂₆ : a 26=7 := step (x:=4) (y:=9) (by decide) (by decide) (by decide) h₄ h₉
  exact step (x:=26) (y:=0) (by decide) (by decide) (by decide) h₂₆ zero

/-- The arithmetic conditions are sufficient even if neither integer is
assumed prime. They do not assert infinitude in any progression. -/
theorem seed_of_congruences {p : ℕ} (hp : 5≤p) (op : Odd p)
    (fermat : 2^(p-1) ≡ 1 [MOD p])
    (side : 3^(2^p+1) ≡ 27 [MOD 2^p+1]) : a (2^p*3)=14 := by
  let B := 2^p
  have bbig : 32≤B := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hp
  have fr : p∣2^(p-1)-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow' _ _)).1 fermat.symm
  obtain ⟨j,hj⟩ := fr
  have pos : 0<2^(p-1) := by positivity
  have be : B = 2^(p-1)*2 := by
    dsimp [B]; conv_lhs => rw [show p=p-1+1 by omega,pow_succ]
  have e : B+1=3+(2*p)*j := by
    rw [be,Nat.mul_assoc]
    omega
  have bpos : 0<B := by omega
  have sq : B^2 ≡ 1 [MOD B+1] := by
    have e' : B^2 = (B+1)*(B-1)+1 := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero bpos.ne'
      rw [hu,Nat.succ_sub_one,Nat.succ_eq_add_one]
      ring
    simp [e',Nat.ModEq]
  have cyc : 2^(2*p) ≡ 1 [MOD B+1] := by
    rw [Nat.mul_comm,pow_mul]
    exact sq
  have two : 2^(B+1) ≡ 8 [MOD B+1] := by
    calc
      2^(B+1) = 2^(3+(2*p)*j) := congrArg (fun x : ℕ => 2^x) e
      _ ≡ 8 [MOD B+1] := by
        rw [pow_add,pow_mul]
        simpa using (cyc.pow j).mul_left 8
  have v : a (B+1)=11 := by
    rw [a.eq_def,dif_neg (by omega),Eq.trans two (Nat.mod_eq_of_lt (by omega)),
      Eq.trans side (Nat.mod_eq_of_lt (by omega : 27<B+1)),small8,small27]
  rw [tripled_two (by omega) op,v]

/-- A Wagstaff prime supplies both modular conditions. -/
theorem seed_of_primes {p q : ℕ} (hp5 : 5 ≤ p) (hp : p.Prime) (hq : q.Prime)
    (defq : 2^p+1=3*q) : a (2^p*3)=14 := by
  have big : 32 ≤ 2^p := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hp5
  have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have cq : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  apply seed_of_congruences hp5 (hp.odd_of_ne_two (by omega)) (Nat.ModEq.pow_card_sub_one_eq_one hp cp)
  rw [defq]
  apply (Nat.modEq_and_modEq_iff_modEq_mul cq).mp
  constructor
  · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 3 (by omega))).trans (by decide : 0 ≡ 27 [MOD 3])
  · have f := Nat.ModEq.pow_card_sub_one_eq_one hq cq
    have u : 3^q ≡ 3 [MOD q] := by
      conv_lhs => rw [show q=q-1+1 by omega,pow_succ]
      simpa using f.mul_right 3
    rw [Nat.mul_comm,pow_mul]
    exact u.pow 3


/-- Explicit witnesses for the even values below this seed. -/
theorem small_evens (m : ℕ) (hm : 0 < m) (he : Even m) (h : m < 14) :
    ∃ n : ℕ, a n=m := by
  have step {n x y bx by' : ℕ} (hn : n ≠ 0) (h₂ : 2^n%n=x) (h₃ : 3^n%n=y)
      (hx : a x=bx) (hy : a y=by') : a n=bx+by' := by rw [a.eq_def,dif_neg hn,h₂,h₃,hx,hy]
  have h0 : a 0=1 := zero
  have h1 : a 1=2 := one
  have h2 : a 2=3 := power_two (k:=1) (by decide)
  have h3 : a 3=4 := step (x:=2) (y:=0) (by decide) (by decide) (by decide) h2 h0
  have h4 : a 4=3 := power_two (k:=2) (by decide)
  have h5 : a 5=7 := step (x:=2) (y:=3) (by decide) (by decide) (by decide) h2 h3
  have h8 : a 8=3 := power_two (k:=3) (by decide)
  have h9 : a 9=4 := step (x:=8) (y:=0) (by decide) (by decide) (by decide) h8 h0
  have h12 : a 12=7 := step (x:=4) (y:=9) (by decide) (by decide) (by decide) h4 h9
  have h15 : a 15=10 := step (x:=8) (y:=12) (by decide) (by decide) (by decide) h8 h12
  have h16 : a 16=3 := power_two (k:=4) (by decide)
  have h26 : a 26=7 := step (x:=4) (y:=9) (by decide) (by decide) (by decide) h4 h9
  have h27 : a 27=8 := small27
  have h76 : a 76=10 := step (x:=16) (y:=5) (by decide) (by decide) (by decide) h16 h5
  have h80 : a 80=5 := step (x:=16) (y:=1) (by decide) (by decide) (by decide) h16 h1
  have h81 : a 81=6 := step (x:=80) (y:=0) (by decide) (by decide) (by decide) h80 h0
  have h100 : a 100=12 := step (x:=76) (y:=1) (by decide) (by decide) (by decide) h76 h1
  obtain ⟨u,hu⟩ := he
  have cases : m=2 ∨ m=4 ∨ m=6 ∨ m=8 ∨ m=10 ∨ m=12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,h1⟩
  · exact ⟨3,h3⟩
  · exact ⟨81,h81⟩
  · exact ⟨27,h27⟩
  · exact ⟨15,h15⟩
  · exact ⟨100,h100⟩

/-- Even values of the sequence are unbounded. -/
def H1 : Prop := ∀ bound : ℕ, ∃ n : ℕ, bound ≤ a n ∧ Even (a n)

/-- An attained even value of at least 18 has an attained even predecessor. -/
def H2 : Prop := ∀ n : ℕ, 18 ≤ a n → Even (a n) → ∃ j : ℕ, a j + 2 = a n

theorem descend_even (step : H2) (m : ℕ) (large : 16 ≤ m) (ev : Even m) (d : ℕ) :
    (∃ n, a n = m + 2*d) → ∃ n, a n = m := by
  induction d with
  | zero => simpa
  | succ d ih =>
    rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := ev
    obtain ⟨j, hj⟩ := step n (by omega) ⟨k+d+1, by omega⟩
    exact ih ⟨j, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374911.main := by
  intro unbounded step m positive
  rcases Nat.even_or_odd m with ev | odd
  · by_cases low : m < 14
    · exact small_evens m positive ev low
    by_cases first : m = 14
    · subst m
      exact ⟨2^5*3, seed_of_primes (p:=5) (q:=11) (by decide) (by decide) (by decide) (by decide)⟩
    obtain ⟨k, hk⟩ := ev
    obtain ⟨n, hn, t, ht⟩ := unbounded m
    exact descend_even step m (by omega) ⟨k,hk⟩ (t-k) ⟨n, by omega⟩
  · exact all_odd m odd

end OMA.R_oeis_a374911_R1
