import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2


/-! Arithmetic reductions for the class-five prime factors of the nineteenth
generalized Fermat layer of 257. Safe roots force an ordinary Cunningham chain
or a first branching shift. Its half-cofactor has a square of 257, or two
distinct ordinary primes. Quadratic reciprocity restricts the multiplier. Each case allows
the certified root and the input root to differ.
-/


namespace Q71168Ferm
/-- Repeated modular squaring evaluates the defining fixed power without constructing it. -/
theorem square_sequence (b p t : ℕ) :
    Nat.rec (b%p) (fun _ z => z*z%p) t = b^(2^t)%p := by
  induction t with
  | zero => simp
  | succ t ih =>
    change _ * _ % p = _
    rw [ih, pow_succ (2:ℕ), pow_mul, pow_two]
    exact (Nat.mul_mod _ _ _).symm


end Q71168Ferm

namespace ResidueFive257
theorem above_nineteen {k:ℕ} (one:k%7=1) (pr:(1048576*k+1).Prime) : 19<k := by
  by_contra! low
  have possibilities:k=1 ∨ k=8 ∨ k=15:=by omega
  rcases possibilities with rfl|rfl|rfl
  · exact (by norm_num : ¬(1048576*1+1:ℕ).Prime) pr
  · exact (by norm_num : ¬(1048576*8+1:ℕ).Prime) pr
  · exact (by norm_num : ¬(1048576*15+1:ℕ).Prime) pr
end ResidueFive257

namespace Q71168Small
/-- A prime-to-three input whose ordinary prime factors are all 1 modulo 3
remembers the parity of its combined 2- and 257-adic valuation. -/
theorem charge_parity {n : ℕ} (nz : n≠0)
    (ordinary : ∀r, r.Prime → r∣n → r≠2 → r≠257 → r%3=1) :
    n%3=if (n.factorization 2+n.factorization 257)%2=0 then 1 else 2 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simp
  | prime p pp =>
    by_cases e : p=2 ∨ p=257
    · rcases e with rfl|rfl <;> decide +kernel
    · obtain ⟨a,b⟩:=not_or.mp e
      rw [ordinary p pp dvd_rfl a b,pp.factorization]
      simp [a,b]
  | mul a b ia ib =>
    obtain ⟨an,bn⟩:=mul_ne_zero_iff.mp nz
    have ar:=ia an (fun r pr d=>ordinary r pr (dvd_mul_of_dvd_left d _))
    have br:=ib bn (fun r pr d=>ordinary r pr (dvd_mul_of_dvd_right d _))
    rw [Nat.mul_mod,ar,br,Nat.factorization_mul an bn]
    simp only [Finsupp.add_apply]
    by_cases va:(a.factorization 2+a.factorization 257)%2=0 <;>
      by_cases vb:(b.factorization 2+b.factorization 257)%2=0 <;>
      by_cases vc:(a.factorization 2+b.factorization 2+(a.factorization 257+b.factorization 257))%2=0 <;>
      simp only [va,vb,vc,if_true,if_false] <;> omega


end Q71168Small

open Finset
namespace Q71168Small

/-- An odd shift cofactor has only a single prime when none is repeated and
there is no pair of distinct ordinary prime factors. -/
theorem unique_prime {y p : ℕ} (ybig : 1<y) (odd : ¬2 ∣ y) (d : y ∣ p+1)
    (terminal : ¬257 ∣ p+1)
    (square : ∀r, r.Prime → r≠2 → r≠257 → ¬r*r ∣ p+1)
    (single : ∀r s, r.Prime → s.Prime → r≠2 → s≠2 → r≠257 → s≠257 → r ∣ p+1 → s ∣ p+1 → r=s) :
    y.Prime := by
  obtain ⟨r,rp,ry⟩:=Nat.exists_prime_and_dvd (by omega : y≠1)
  have r2:r≠2 := fun h=>odd (h ▸ ry)
  have rz:r≠257 := fun h=>terminal (h ▸ ry.trans d)
  obtain ⟨m,ym⟩:=ry
  by_cases m1:m=1
  · simpa [ym,m1] using rp
  obtain ⟨s,sp,sm⟩:=Nat.exists_prime_and_dvd m1
  have dy : s ∣ y := by rw [ym];exact dvd_mul_of_dvd_right sm _
  have s2:s≠2 := fun h=>odd (h ▸ dy)
  have sz:s≠257 := fun h=>terminal (h ▸ dy.trans d)
  have rr : r ∣ y := ⟨_,ym⟩
  have eq:=single r s rp sp r2 s2 rz sz (rr.trans d) (dy.trans d)
  subst s
  have dd : r*r ∣ y := by rw [ym];exact Nat.mul_dvd_mul_left r sm
  exact (square r rp r2 rz (dd.trans d)).elim

/-- Every twenty-term prime chain forces all five primitive-root divisors
simultaneously, as well as a residue omission for every smaller test prime. -/
theorem chain_sieve {k:ℕ} (large : 19<k) (chain : ∀ i : ℕ, 1 ≤ i → i ≤ 20 → (2^i*k+1).Prime) :
    40755 ∣ k ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ 2*k → ∀ i : ℕ, 1 ≤ i → i ≤ 20 → (2^i*k+1)%ℓ≠0 := by
  have avoid (ℓ : ℕ) (lp:ℓ.Prime) (ge:ℓ ≤ 2*k) (i : ℕ) (pos:1 ≤ i) (hi:i ≤ 20) : (2^i*k+1)%ℓ≠0 := by
    intro bad
    have eq:= (Nat.prime_dvd_prime_iff_eq lp (chain i pos hi)).mp (Nat.dvd_of_mod_eq_zero bad)
    have tw : 2 ≤ 2^i := le_trans (le_refl (2^1:ℕ)) (Nat.pow_le_pow_right (by decide) pos)
    have := Nat.mul_le_mul_right k tw
    omega
  have table : ∀ℓ ∈ ({3,5,11,13,19}:Finset ℕ), ∀j:Fin 19, j.val<ℓ → j.val≠0 →
      ∃i∈Icc 1 20, (2^i*j.val+1)%ℓ=0 := by decide +kernel
  have dd (ℓ : ℕ) (hℓ : ℓ ∈ ({3,5,11,13,19}:Finset ℕ)) : ℓ ∣ k := by
    have lp : ℓ.Prime ∧ ℓ ≤ 19 := (by decide : ∀s∈({3,5,11,13,19}:Finset ℕ),s.Prime ∧ s ≤ 19) ℓ hℓ
    by_contra! no
    have m:=Nat.mod_lt k lp.1.pos
    let j : Fin 19 := ⟨k%ℓ,by omega⟩
    obtain ⟨i,hi,rv⟩:=table ℓ hℓ j m (fun h=>no (Nat.dvd_of_mod_eq_zero h))
    have eq : 2^i*(k%ℓ)+1 ≡ 2^i*k+1 [MOD ℓ] := ((Nat.mod_modEq k ℓ).mul_left (2^i)).add_right 1
    exact avoid ℓ lp.1 (by omega) i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 ((show (2^i*k+1)%ℓ=(2^i*(k%ℓ)+1)%ℓ from eq.symm).trans rv)
  have a := (by decide : (3:ℕ).Coprime 5).mul_dvd_of_dvd_of_dvd (dd 3 (by decide)) (dd 5 (by decide))
  have b := (by decide : (15:ℕ).Coprime 11).mul_dvd_of_dvd_of_dvd a (dd 11 (by decide))
  have c := (by decide : (165:ℕ).Coprime 13).mul_dvd_of_dvd_of_dvd b (dd 13 (by decide))
  have f := (by decide : (2145:ℕ).Coprime 19).mul_dvd_of_dvd_of_dvd c (dd 19 (by decide))
  exact ⟨f,avoid⟩
end Q71168Small

open Finset
namespace Q71168Small

set_option maxRecDepth 4096 in
/-- In an odd-index Cunningham chain descending from this progression, the
first branching cofactor is evaluated at its exact height. Every preceding
chain value is prime and reachable. An exceptional 257 occurs twice or more. -/
theorem first_fork_or_chain {q k : ℕ} (eq:q=2^20*k+1) (kp : 19<k) (qp:q.Prime) :
    let E:=fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠257 ∧ y∣x+1
    let bad := fun x : ℕ => (x<651 ∧ x∉({3,5,7,19,31,223,1783}:Finset ℕ)) ∨
      (3∣x+1 ∧ x≠5) ∨ (5∣x+1 ∧ x≠19) ∨ (7∣x+1 ∧ x≠223) ∨
      ∃r, r.Prime ∧ r≠2 ∧ r≠257 ∧ r*r∣x+1
    (∀x, Relation.ReflTransGen E q x → ¬bad x) →
      (∃ i : ℕ, 2  ≤  i ∧ i  ≤  20 ∧
        (∀ j : ℕ, i  ≤  j → j  ≤  20 → (2^j*k+1).Prime ∧ Relation.ReflTransGen E q (2^j*k+1)) ∧
        (257^2∣2^(i-1)*k+1 ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠2 ∧ s≠2 ∧ r≠257 ∧ s≠257 ∧
          r<s ∧ r∣2^(i-1)*k+1 ∧ s∣2^(i-1)*k+1)) ∨
      (40755∣k ∧ ∀ i : ℕ, 1  ≤  i → i  ≤  20 → (2^i*k+1).Prime ∧ Relation.ReflTransGen E q (2^i*k+1)) := by
  intro E bad good
  let level := fun i : ℕ=> 2^i*k+1
  let top := fun i : ℕ=>∀ j : ℕ, i ≤ j → j ≤ 20 → (level j).Prime ∧ Relation.ReflTransGen E q (level j)
  let stop := fun y : ℕ=>257^2∣y ∨ ∃ r s:ℕ, r.Prime ∧ s.Prime ∧ r≠2 ∧ s≠2 ∧ r≠257 ∧ s≠257 ∧ r<s ∧ r∣y ∧ s∣y
  let result := (∃i : ℕ, 2  ≤  i ∧ i  ≤  20 ∧ top i ∧ stop (level (i-1))) ∨ (40755∣k ∧ top 1)
  change result
  have descend (i : ℕ) (hi : 2  ≤  i) (le20 : i  ≤  20) (upper : top i) (no : ¬stop (level (i-1))) : top (i-1) := by
    let p:=level i
    let y:=level (i-1)
    obtain ⟨pp,way⟩:=upper i le_rfl le20
    change p.Prime at pp
    change Relation.ReflTransGen E q p at way
    change ¬stop y at no
    have fi : i=i-1+1 := by omega
    have ed : p+1=2*y := by
      dsimp only [p,y,level];nth_rw 1 [fi];rw [pow_succ];ring
    have tw : 2∣2^(i-1) := ((by decide : 2∣(2:ℕ)^1).trans (pow_dvd_pow _ (by omega)))
    have odd : ¬2∣y := by
      have := dvd_mul_of_dvd_left tw k
      dsimp only [y,level];omega
    have ybig : 19<y := by
      have h : 1 ≤ 2^(i-1) := Nat.one_le_two_pow
      have big:=Nat.mul_le_mul_right k h
      dsimp only [y,level];omega
    have yd : y∣p+1 := by rw [ed];exact dvd_mul_left _ _
    have no3 : ¬3∣p+1 := fun d=>good p way (Or.inr (Or.inl ⟨d,by omega⟩))
    have no5 : ¬5∣p+1 := fun d=>good p way (Or.inr (Or.inr (Or.inl ⟨d,by omega⟩)))
    have p3 : p%3=1 := by
      have z : p%3≠0 := fun h => (by omega : p≠3) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      omega
    have y3 : y%3=1 := by omega
    have charge:=charge_parity (by omega : y≠0) (by
      intro r rp dr r2 rz
      have rd:=dr.trans yd
      have r3:r≠3:=fun h=>no3 (h ▸ rd)
      have r5:r≠5:=fun h=>no5 (h ▸ rd)
      have z:r%3≠0:=fun h=>r3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) rp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      by_contra! bad3
      exact good r (way.tail ⟨rp,r2,rz,rd⟩) (Or.inr (Or.inl ⟨by omega,r5⟩)))
    rw [Nat.factorization_eq_zero_of_not_dvd odd,zero_add,y3] at charge
    have n257 : ¬257∣y := by
      intro d
      have pos := (by norm_num : Nat.Prime 257).factorization_pos_of_dvd (by omega : y≠0) d
      have two : 2 ≤ y.factorization 257 := by split at charge <;> omega
      exact no (Or.inl (((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization (by omega)).mpr two))
    have half {r:ℕ} (pr:r.Prime) (r2:r≠2) (rd:r∣p+1) : r∣y := by
      rw [ed] at rd
      exact (pr.dvd_mul.mp rd).resolve_left (fun h=>r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    have ny : ¬257∣p+1 := fun d=>n257 (half (by norm_num) (by decide) d)
    have sq (r : ℕ) (rp:r.Prime) (r2:r≠2) (rz:r≠257) : ¬r*r∣p+1 :=
      fun d=>good p way (Or.inr (Or.inr (Or.inr (Or.inr ⟨r,rp,r2,rz,d⟩))))
    have primality:=unique_prime (by omega : 1<y) odd yd ny sq (by
      intro r s rp sp r2 s2 rz sz dr ds
      rcases lt_trichotomy r s with rs|same|sr
      · exact (no (Or.inr ⟨r,s,rp,sp,r2,s2,rz,sz,rs,half rp r2 dr,half sp s2 ds⟩)).elim
      · exact same
      · exact (no (Or.inr ⟨s,r,sp,rp,s2,r2,sz,rz,sr,half sp s2 ds,half rp r2 dr⟩)).elim)
    have ry : Relation.ReflTransGen E q y :=
      way.tail ⟨primality,fun h=>odd (h ▸ dvd_rfl),fun h=>n257 (h ▸ dvd_rfl),yd⟩
    intro j hj jle
    by_cases above : i ≤ j
    · exact upper j above jle
    · have same : j=i-1 := by omega
      simpa only [same] using (show (level (i-1)).Prime ∧ Relation.ReflTransGen E q (level (i-1)) from ⟨primality,ry⟩)
  have go (i : ℕ) : 1 ≤ i → i ≤ 20 → top i → result := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro positive upper aboveAll
      by_cases one : i=1
      · subst i
        exact Or.inr ⟨(chain_sieve kp (fun j p h=>(aboveAll j p h).1)).1,aboveAll⟩
      by_cases hit : stop (level (i-1))
      · exact Or.inl ⟨i,by omega,upper,aboveAll,hit⟩
      exact ih (i-1) (by omega) (by omega) (by omega) (descend i (by omega) upper aboveAll hit)
  apply go 20 (by decide) le_rfl
  intro j hj jle
  have same : j=20 := by omega
  rw [same]
  exact (by change (2^20*k+1).Prime ∧ Relation.ReflTransGen E q (2^20*k+1);rw [←eq];exact ⟨qp,.refl⟩)
end Q71168Small

namespace Q71168Small

/-- At the fifth level the half-cofactor is congruent to the root itself
modulo 257. A positive progression index rules out the root being 257. -/
theorem exceptional_ne_five {q k i : ℕ} (eq : q=2^20*k+1) (positive : 0<k) (qp : q.Prime)
    (ramified : 257^2∣2^(i-1)*k+1) : i≠5 := by
  rintro rfl
  have hd : 257∣2^4*k+1 := (by decide : 257∣257^2).trans ramified
  have ident : (2^20:ℕ)*k+1=(2^4*k+1)+257*(4080*k) := by ring
  have dq : 257∣q := eq ▸ ident ▸ dvd_add hd (dvd_mul_right _ _)
  have same : 257=q := (Nat.prime_dvd_prime_iff_eq (by norm_num) qp).mp dq
  norm_num at eq
  omega
end Q71168Small

namespace ResidueFive257
theorem half_power {q:ℕ} (d:q∣257^(524288:ℕ)+1) :
    (257:ZMod q)^524288 = -1 := by
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at zero
  linear_combination zero

set_option maxRecDepth 4096 in
theorem progression {q:ℕ} (qp:q.Prime) (d:q∣257^(524288:ℕ)+1) (five:q%7=5) :
    orderOf (257:ZMod q)=1048576 ∧ ∃k:ℕ, 0<k ∧ q=1048576*k+1 ∧ k%7=1 ∧
      (1+16*k)^128%257 = if Even k then 1 else 256 := by
  letI : Fact q.Prime:=⟨qp⟩
  letI : Fact (Nat.Prime 257):=⟨by norm_num⟩
  letI : Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  have h2:q≠2:=by omega
  have neg : (-1:ZMod q)≠1 := by
    intro eq
    have z:(2:ZMod q)=0:=by linear_combination -eq
    have dv:= (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast z)
    exact h2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp dv)
  have half:=half_power d
  have fin:(257:ZMod q)^(2^(19+1))=1:=by
    change (257:ZMod q)^(524288*2)=1
    rw [pow_mul,half];norm_num
  have ord : orderOf (257:ZMod q)=1048576 :=
    orderOf_eq_prime_pow (x:=(257:ZMod q)) (p:=2) (n:=19) (by simpa only [show (2:ℕ)^19=524288 by decide,half] using neg) fin
  have nz:(257:ZMod q)≠0:=by
    intro bad
    rw [bad,zero_pow (by decide : (524288:ℕ)≠0)] at half
    have eq : (-1:ZMod q)=1:=by linear_combination -2*half
    exact neg eq
  have dv:1048576∣q-1:=ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  obtain ⟨k,eq⟩:=dv
  have pr:=qp.two_le
  have shape:q=1048576*k+1:=by omega
  have halfq:q/2=524288*k:=by omega
  have zleg:=legendreSym.eq_pow q 257
  norm_num1 at zleg
  change (legendreSym q 257:ZMod q)=(257:ZMod q)^(q/2) at zleg
  rw [halfq,pow_mul,half] at zleg
  have qr:=legendreSym.quadratic_reciprocity_one_mod_four (p:=257) (q:=q) (by decide) h2
  have val : legendreSym 257 q = if Even k then 1 else -1 := by
    rw [←qr]
    rcases legendreSym.eq_one_or_neg_one (p:=q) (a:=257) (by exact_mod_cast nz) with plus|minus
    · by_cases ev:Even k
      · simpa [ev] using plus
      · have odd:=Nat.not_even_iff_odd.mp ev
        rw [plus,Int.cast_one,odd.neg_one_pow] at zleg
        exact (neg zleg.symm).elim
    · by_cases ev:Even k
      · rw [minus,Int.cast_neg,Int.cast_one,ev.neg_one_pow] at zleg
        exact (neg zleg).elim
      · simpa [ev] using minus
  have euler:=legendreSym.eq_pow 257 (q:ℤ)
  push_cast at euler
  change (legendreSym 257 q:ZMod 257)=(q:ZMod 257)^128 at euler
  have castq : (q:ZMod 257)=1+16*(k:ZMod 257) := by
    rw [shape];push_cast
    rw [show (1048576:ZMod 257)=16 by decide];ring
  rw [val,castq] at euler
  refine ⟨ord,k,by omega,shape,by omega,?_⟩
  by_cases ev:Even k
  · rw [if_pos ev] at euler ⊢
    apply (ZMod.natCast_eq_natCast_iff' ((1+16*k)^128) 1 257).mp
    push_cast
    simpa using euler.symm
  · rw [if_neg ev] at euler ⊢
    apply (ZMod.natCast_eq_natCast_iff' ((1+16*k)^128) 256 257).mp
    push_cast
    change (1+16*(k:ZMod 257))^128=(256:ZMod 257)
    exact euler.symm.trans (by decide)


end ResidueFive257

namespace ResidueFive257

theorem class_five {k:ℕ} (k7:k%7=1) : (1048576*k+1)%7=5 := by
  rw [Nat.add_mod, Nat.mul_mod,k7]

theorem seed_iff (k:ℕ) :
    let seed := fun k : ℕ =>
    let q:=1048576*k+1
    (Nat.rec (257%q) (fun _ z=>z*z%q) 19+1)%q=0
    seed k ↔ 1048576*k+1∣257^(524288:ℕ)+1 := by
  intro seed
  change _ % _ = 0 ↔ _
  rw [Q71168Ferm.square_sequence]
  change (257^524288%(1048576*k+1)+1)%(1048576*k+1)=0 ↔ _
  rw [Nat.dvd_iff_mod_eq_zero]
  rw [Nat.mod_add_mod]

/-- A witness is an explicit list of ordinary prime divisors and an obstruction at its last element. -/
theorem certificate_iff :
  let edge := fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠257 ∧ y∣x+1
  let bad := fun x : ℕ => (x<651 ∧ x∉({3,5,7,19,31,223,1783}:Finset ℕ)) ∨ (3∣x+1 ∧ x≠5) ∨
    (5∣x+1 ∧ x≠19) ∨ (7∣x+1 ∧ x≠223) ∨
    ∃r:ℕ, r.Prime ∧ r≠2 ∧ r≠257 ∧ r*r∣x+1
  let seed := fun k : ℕ =>
    let q:=1048576*k+1
    (Nat.rec (257%q) (fun _ z=>z*z%q) 19+1)%q=0
  (∃(u:ℕ) (xs:List ℕ) (x:ℕ), let r:=1048576*u+1
    r.Prime ∧ u%7=1 ∧ seed u ∧ (r::xs).IsChain edge ∧ (r::xs).getLast (List.cons_ne_nil _ _)=x ∧ bad x) ↔ ∃q x:ℕ,q.Prime ∧ q∣257^(524288:ℕ)+1 ∧ q%7=5 ∧ Relation.ReflTransGen edge q x ∧ bad x := by
  intro edge bad seed
  constructor
  · rintro ⟨u,xs,x,pr,r7,test,chain,last,out⟩
    exact ⟨_,x,pr,(seed_iff u).mp test,class_five r7,
      List.relationReflTransGen_of_exists_isChain_cons xs chain last,out⟩
  · rintro ⟨q,x,qp,dv,five,path,out⟩
    obtain ⟨_,k,_,shape,k7,_⟩:=progression qp dv five
    subst q
    obtain ⟨xs,chain,last⟩:=List.exists_isChain_cons_of_relationReflTransGen path
    exact ⟨k,xs,x,qp,k7,(seed_iff k).mpr dv,chain,last,out⟩
end ResidueFive257

open ResidueFive257
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2_H2_R1

/-- A full twenty-prime Cunningham chain on a highly restricted progression. -/
def H1 : Prop :=
  let edge := fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠257 ∧ y∣x+1
  let bad := fun x : ℕ => (x<651 ∧ x∉({3,5,7,19,31,223,1783}:Finset ℕ)) ∨ (3∣x+1 ∧ x≠5) ∨
    (5∣x+1 ∧ x≠19) ∨ (7∣x+1 ∧ x≠223) ∨
    ∃r:ℕ, r.Prime ∧ r≠2 ∧ r≠257 ∧ r*r∣x+1
  let seed := fun k : ℕ =>
    let q:=1048576*k+1
    (Nat.rec (257%q) (fun _ z=>z*z%q) 19+1)%q=0
  let certificate : Prop := ∃(u:ℕ) (xs:List ℕ) (x:ℕ), let r:=1048576*u+1
    r.Prime ∧ u%7=1 ∧ seed u ∧ (r::xs).IsChain edge ∧ (r::xs).getLast (List.cons_ne_nil _ _)=x ∧ bad x
  let qr := fun k : ℕ => (1+16*k)^128%257=(if Even k then 1 else 256)
  ∀k:ℕ, 19<k → k%7=1 → qr k → seed k → 40755∣k →
    (∀i:ℕ, 1 ≤ i → i ≤ 20 → (2^i*k+1).Prime) → certificate

/-- The first composite half contains the square of the exceptional prime. -/
def H2 : Prop :=
  let edge := fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠257 ∧ y∣x+1
  let bad := fun x : ℕ => (x<651 ∧ x∉({3,5,7,19,31,223,1783}:Finset ℕ)) ∨ (3∣x+1 ∧ x≠5) ∨
    (5∣x+1 ∧ x≠19) ∨ (7∣x+1 ∧ x≠223) ∨
    ∃r:ℕ, r.Prime ∧ r≠2 ∧ r≠257 ∧ r*r∣x+1
  let seed := fun k : ℕ =>
    let q:=1048576*k+1
    (Nat.rec (257%q) (fun _ z=>z*z%q) 19+1)%q=0
  let certificate : Prop := ∃(u:ℕ) (xs:List ℕ) (x:ℕ), let r:=1048576*u+1
    r.Prime ∧ u%7=1 ∧ seed u ∧ (r::xs).IsChain edge ∧ (r::xs).getLast (List.cons_ne_nil _ _)=x ∧ bad x
  let qr := fun k : ℕ => (1+16*k)^128%257=(if Even k then 1 else 256)
  ∀k i:ℕ, 19<k → k%7=1 → qr k → seed k → 2 ≤ i → i ≤ 20 → i≠5 →
    (∀j:ℕ, i ≤ j → j ≤ 20 → (2^j*k+1).Prime) →
    257^2∣2^(i-1)*k+1 → certificate

/-- With the exceptional square absent, the first composite half has two distinct
ordinary prime factors. The preceding portion of the chain is entirely prime. -/
def H3 : Prop :=
  let edge := fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠257 ∧ y∣x+1
  let bad := fun x : ℕ => (x<651 ∧ x∉({3,5,7,19,31,223,1783}:Finset ℕ)) ∨ (3∣x+1 ∧ x≠5) ∨
    (5∣x+1 ∧ x≠19) ∨ (7∣x+1 ∧ x≠223) ∨
    ∃r:ℕ, r.Prime ∧ r≠2 ∧ r≠257 ∧ r*r∣x+1
  let seed := fun k : ℕ =>
    let q:=1048576*k+1
    (Nat.rec (257%q) (fun _ z=>z*z%q) 19+1)%q=0
  let certificate : Prop := ∃(u:ℕ) (xs:List ℕ) (x:ℕ), let r:=1048576*u+1
    r.Prime ∧ u%7=1 ∧ seed u ∧ (r::xs).IsChain edge ∧ (r::xs).getLast (List.cons_ne_nil _ _)=x ∧ bad x
  let qr := fun k : ℕ => (1+16*k)^128%257=(if Even k then 1 else 256)
  ∀k i r s:ℕ, 19<k → k%7=1 → qr k → seed k → 2 ≤ i → i ≤ 20 →
    (∀j:ℕ, i ≤ j → j ≤ 20 → (2^j*k+1).Prime) → (¬257^2∣2^(i-1)*k+1) →
    r.Prime → s.Prime → r≠2 → s≠2 → r≠257 → s≠257 → r<s →
    r∣2^(i-1)*k+1 → s∣2^(i-1)*k+1 → certificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2.H2 := by
  intro chain square two init
  obtain ⟨q,qp,dv,five⟩:=init
  obtain ⟨_,k,kp,shape,k7,qr⟩:=progression qp dv five
  subst q
  let q:=1048576*k+1
  let edge:=fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠257 ∧ y∣x+1
  let bad:=fun x : ℕ => (x<651 ∧ x∉({3,5,7,19,31,223,1783}:Finset ℕ)) ∨ (3∣x+1 ∧ x≠5) ∨
    (5∣x+1 ∧ x≠19) ∨ (7∣x+1 ∧ x≠223) ∨
    ∃r:ℕ, r.Prime ∧ r≠2 ∧ r≠257 ∧ r*r∣x+1
  by_cases easy:∃x, Relation.ReflTransGen edge q x ∧ bad x
  · obtain ⟨x,path,out⟩:=easy
    exact ⟨_,x,qp,dv,five,path,out⟩
  have clean (x:ℕ) (path:Relation.ReflTransGen edge q x) : ¬bad x:=fun out=>easy ⟨x,path,out⟩
  have big:=above_nineteen k7 qp
  have z:=(seed_iff k).mpr dv
  apply certificate_iff.mp
  rcases Q71168Small.first_fork_or_chain (q:=q) (k:=k) rfl big qp clean with ⟨i,lo,hi,top,fork⟩|⟨mult,all⟩
  · have upper (j:ℕ) (l:i ≤ j) (u:j ≤ 20): (2^j*k+1).Prime:=(top j l u).1
    by_cases exceptional:257^2∣2^(i-1)*k+1
    · exact square k i big k7 qr z lo hi (Q71168Small.exceptional_ne_five (q:=q) rfl kp qp exceptional) upper exceptional
    · obtain ⟨r,s,rp,sp,r2,s2,r257,s257,lt,rd,sd⟩:=fork.resolve_left exceptional
      exact two k i r s big k7 qr z lo hi upper exceptional rp sp r2 s2 r257 s257 lt rd sd
  · exact chain k big k7 qr z mult (fun j l u=>(all j l u).1)

theorem equivalent : (H1 ∧ H2 ∧ H3) ↔ OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2.H2 := by
  constructor
  · exact fun hs=>main hs.1 hs.2.1 hs.2.2
  intro parent
  refine ⟨?_,?_,?_⟩
  · intro k _ k7 _ seed _ all
    exact certificate_iff.mpr (parent ⟨_,all 20 (by decide) (by decide),(seed_iff k).mp seed,class_five k7⟩)
  · intro k i _ k7 _ seed _ hi _ top _
    exact certificate_iff.mpr (parent ⟨_,top 20 hi le_rfl,(seed_iff k).mp seed,class_five k7⟩)
  · intro k i r s _ k7 _ seed _ hi top _ _ _ _ _ _ _ _ _ _
    exact certificate_iff.mpr (parent ⟨_,top 20 hi le_rfl,(seed_iff k).mp seed,class_five k7⟩)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2_H2_R1
