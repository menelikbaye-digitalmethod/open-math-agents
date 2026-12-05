import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.Algebra.BigOperators.ModEq

/-! In the two-repeated-prime case, write y for the prime distinct from
65537. The parent proved that 4 divides its exponent. If the exponent is
4 modulo 8, then y exceeds 65537, and the odd part of y⁴+1 has one or two distinct prime factors,
each one modulo 24 and greater than the cube root of the odd part.
If 8 divides the exponent, the full unitary component at y has even
65537-adic valuation. After removing the power of two and the power of
65537, the remaining product is squarefree and each prime is one modulo 48. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

namespace Components
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052

/-- If a chain of odd divisors of successive prime shifts, starting at a
divisor q of y⁴+1, returns to y, then its starting prime satisfies
y⁴+1 < 2q³. The integers M and b encode the chain as M*y = q+b. -/
theorem noSmallReturn {y q M b : ℕ} (large : 10 ≤ y) (qbig : 2 ≤ q)
    (div : q ∣ y^4+1) (form : M*y=q+b) (gap : b<M) :
    y^4+1 < 2*q^3 := by
  have residue : M*y ≡ b [MOD q] := by
    rw [form]
    change (q+b)%q=b%q
    simp
  have divisible : q ∣ (M*y)^4+M^4 := by
    rw [show (M*y)^4+M^4=M^4*(y^4+1) by ring]
    exact dvd_mul_of_dvd_right div _
  have dsum : q ∣ b^4+M^4 :=
    Nat.modEq_zero_iff_dvd.mp (((residue.symm.pow 4).add_right (M^4)).trans divisible.modEq_zero_nat)
  have mp : 0<M := by omega
  have qle := Nat.le_of_dvd (show 0<b^4+M^4 by positivity) dsum
  have m2 : 2≤M := by
    by_contra! h
    interval_cases M <;> simp_all
  have bp : b^4+M^3 ≤ M^4 := by
    calc
      _ = b*b^3+M^3 := by ring
      _ ≤ b*M^3+M^3 := Nat.add_le_add_right (Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega : b≤M) 3)) _
      _ = (b+1)*M^3 := by ring
      _ ≤ M*M^3 := Nat.mul_le_mul_right _ gap
      _ = M^4 := by ring
  have ym : y+M^2 ≤ 2*M^3 := by
    by_contra! h
    have scaled := Nat.mul_le_mul_left M (show 2*M^3+1≤y+M^2 by omega)
    nlinarith only [scaled,form,gap,bp,qle]
  have m4 : 4≤M^2 := by simpa using (Nat.pow_le_pow_left m2 2)
  have lo : M*(y-1)≤q := by
    have yy : y-1+1=y := by omega
    have mul := congrArg (M*·) yy
    simp only [Nat.mul_add,Nat.mul_one] at mul
    omega
  have cube := Nat.pow_le_pow_left lo 3
  have prod := Nat.mul_le_mul_right ((y-1)^3) (show y+4≤2*M^3 by omega)
  have poly : y^4+1 < (y+4)*(y-1)^3 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le large
    rw [ha, show 10+a-1=a+9 by omega]
    nlinarith only [Nat.zero_le a,Nat.zero_le (a^2),Nat.zero_le (a^3)]
  nlinarith only [cube,prod,poly]

theorem advance {q p r M b : ℕ} (form : M*p=q+b) (gap : b<M)
    (hr : 0<r) (two : 2*r≤p+1) (shift : r∣p+1) :
    ∃ M' b' : ℕ, M'*r=q+b' ∧ b'<M' := by
  obtain ⟨a,ha⟩ := shift
  have a2 : 2≤a := Nat.le_of_mul_le_mul_left
    (show r*2≤r*a by simpa [ha,Nat.mul_comm 2 r] using two) hr
  refine ⟨M*a,b+M,?_,?_⟩
  · calc
      _ = M*(p+1) := by rw [ha]; ring
      _ = _ := by rw [Nat.mul_add,Nat.mul_one,form]; omega
  · have bound := Nat.mul_le_mul_left M a2
    omega

set_option maxHeartbeats 700000 in
/-- All primes reached by successive odd divisors of p+1 lie in the fixed table. The integer relation carried by each edge rules out the second repeated prime. -/
theorem boundedChainPrimes {n y B C : ℕ} (candidates : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (known : ∀ t ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ), t ∣ n)
    (gap : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → ¬q^2 ∣ n → q < 49468 →
      q ∈ ([3,5,7,19,31,223,607,3967,7933,19423] : List ℕ))
    (simple : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 65537 → r ≠ y → r≤C → ¬r^2 ∣ n)
    (ylo : 40422<y) (R : ℕ → Prop)
    (advanceR : ∀ p r : ℕ, p.Prime → p≠2 → r.Prime → r≠2 → r∣p+1 → R p → R r)
    (away : ∀ r : ℕ, r.Prime → R r → r≠y)
    (window : ∀ p : ℕ, p.Prime → 40422<p → p≤B → p%3=1 →
      (∀ q : ℕ, q.Prime → q≠2 → q∣p+1 → q ∈ [223,7933,19423] ++ 65537 :: candidates) →
      (∀ q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) → p∈candidates)
    (p : ℕ) (hp : p.Prime) (hdn : p∣n) (hodd : n.factorization p % 2 = 1)
    (lo : 40422 < p) (cap : p ≤ B) (scale : p≤C)
    (reach : R p) : p∈candidates := by
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let slots : List ℕ := [223,7933,19423]
  have coreData : ∀ t ∈ core, t.Prime ∧ t ≠ 2 ∧ t ≠ 65537 ∧ t ≤ 19423 := by
    intro t ht
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h|h|h <;> subst t <;> norm_num

  have spent : ∀ r ∈ core, r ∉ slots → ∃ t ∈ core, r ∣ t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h <;> subst r
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨223,by decide,by decide⟩
    · exact ⟨607,by decide,by decide⟩
    · exact ⟨3967,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact ⟨19423,by decide,by decide⟩
    · exact ⟨7933,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact (free (by decide)).elim


  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have cp {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm)).symm
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have p2 : p ≠ 2 := by omega
    have next {q : ℕ} (hq : q.Prime) (q2 : q≠2) (d : q∣p+1) : R q :=
      advanceR p q hp p2 hq q2 d reach
    have distinct {q : ℕ} (hq : q.Prime) (q2 : q≠2) (d : q∣p+1) : q≠y := away q hq (next hq q2 d)
    have shift (d : ℕ) (dc : d.Coprime 2) (hd : d ∣ p+1) : d ∣ n := by
      apply component_divisor hn hp hdn dc
      exact hd.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) hodd)
    have spentBy {r t : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (hz : r ≠ 65537) (ry : r ≠ y)
        (ht : t ∈ core) (dr : r ∣ p+1) (dt : r ∣ t+1) : False := by
      obtain ⟨pr,t2,tz,tlo⟩ := coreData t ht
      have htlt : t < p := by omega
      have rle := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hr h2 hp p2 dr
      have no := no_second_source hn hp hdn (by omega : p≠t) pr (known t ht) (simple t pr t2 tz (by omega) (by omega))
        ((cp hr h2).pow_left 2) (by rwa [add_comm]) (simple r hr h2 hz ry (by omega)) (d:=1)
        (by simpa only [pow_one] using dr)
      exact no hodd
    have res : p%3=1 := by
      have nonzero : ¬3 ∣ p := by
        intro h
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
        omega
      have nonneg : ¬3 ∣ p+1 := fun d => spentBy Nat.prime_three (by decide) (by decide) (by omega)
        (show 5 ∈ core by decide) d (by decide)
      omega
    apply window p hp lo cap res
    · intro q hq q2 div
      have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hq q2 hp p2 div
      have lt : q < p := by omega
      by_cases qz : q=65537
      · exact List.mem_append_right slots (List.mem_cons.mpr (Or.inl qz))
      have qy := distinct hq q2 div
      have sq := simple q hq q2 qz qy (by omega)
      have qn := shift q (cp hq q2) div
      by_cases qlow : q < 49468
      · have qc := gap q hq q2 qn sq qlow
        have slot : q ∈ slots := by
          by_contra no
          obtain ⟨t,ht,dt⟩ := spent q qc no
          exact spentBy hq q2 qz qy ht div dt
        exact List.mem_append_left (65537::candidates) slot
      · have simple : n.factorization q = 1 := by
          have ha := hq.factorization_pos_of_dvd hn0 qn
          have hb := mt (hq.pow_dvd_iff_le_factorization hn0).mpr sq
          omega
        have qq := ih q lt hq qn (by simp [simple]) (by omega) (by omega) (by omega) (next hq q2 div)
        exact List.mem_append_right slots (List.mem_cons_of_mem 65537 qq)
    · intro q hq q2 qz hd
      have qy := distinct hq q2 ((dvd_pow_self q (by decide : 2≠0)).trans hd)
      have qle := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hq q2 hp p2 ((dvd_pow_self q (by decide : 2≠0)).trans hd)
      exact simple q hq q2 qz qy (by omega) (shift (q^2) ((cp hq q2).pow_left 2) hd)

theorem quarticResidues {p y a b : ℕ} (pr : p.Prime) (ha : a<p) (hb : b<p) (ap : 0<a) (bp : 0<b)
    (h1 : (a:ZMod p)^2+(b:ZMod p)^2=0) (h2 : (a:ZMod p)^2*(b:ZMod p)^2=1)
    (root : p∣y^4+1) : y%p=a ∨ y%p=p-a ∨ y%p=b ∨ y%p=p-b := by
  let : Fact p.Prime := ⟨pr⟩
  let x : ZMod p := y
  let A : ZMod p := a
  let B : ZMod p := b
  have zero : x^4+1=0 := by
    simpa only [x,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_zero_iff (y^4+1) p).mpr root
  have factors : (x-A)*(x+A)*(x-B)*(x+B)=0 := by
    calc
      _ = x^4-x^2*(A^2+B^2)+A^2*B^2 := by ring
      _ = _ := by rw [show A^2+B^2=0 from h1,show A^2*B^2=1 from h2]; simpa using zero
  have eqMod {v : ℕ} (hv : v<p) (he : x=(v:ZMod p)) : y%p=v := by
    simpa only [x,ZMod.val_natCast,Nat.mod_eq_of_lt hv] using congrArg ZMod.val he
  have na : ((p-a:ℕ):ZMod p) = -A := by rw [Nat.cast_sub ha.le,ZMod.natCast_self,zero_sub]
  have nb : ((p-b:ℕ):ZMod p) = -B := by rw [Nat.cast_sub hb.le,ZMod.natCast_self,zero_sub]
  rcases mul_eq_zero.mp factors with abc|last
  · rcases mul_eq_zero.mp abc with ab|third
    · rcases mul_eq_zero.mp ab with first|second
      · exact Or.inl (eqMod ha (sub_eq_zero.mp first))
      · exact Or.inr (Or.inl (eqMod (by omega) ((eq_neg_of_add_eq_zero_left second).trans na.symm)))
    · exact Or.inr (Or.inr (Or.inl (eqMod hb (sub_eq_zero.mp third))))
  · exact Or.inr (Or.inr (Or.inr (eqMod (by omega) ((eq_neg_of_add_eq_zero_left last).trans nb.symm))))

theorem roots8662657 {y : ℕ} (h : 8662657∣y^4+1) : y%8662657=398850 ∨ y%8662657=8263807 ∨ y%8662657=4128646 ∨ y%8662657=4534011 :=
  quarticResidues (a:=398850) (b:=4128646) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) h

theorem roots17325313 {y : ℕ} (h : 17325313∣y^4+1) : y%17325313=2988712 ∨ y%17325313=14336601 ∨ y%17325313=5833002 ∨ y%17325313=11492311 :=
  quarticResidues (a:=2988712) (b:=5833002) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) h

theorem roots116917561 {y : ℕ} (h : 116917561∣y^4+1) : y%116917561=17643942 ∨ y%116917561=99273619 ∨ y%116917561=47079929 ∨ y%116917561=69837632 :=
  quarticResidues (a:=17643942) (b:=47079929) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) h

theorem roots65537 {y : ℕ} (h : 65537∣y^4+1) : y%65537=16 ∨ y%65537=65521 ∨ y%65537=4096 ∨ y%65537=61441 :=
  quarticResidues (a:=16) (b:=4096) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) h

theorem impossible8662657 {y : ℕ} (yp : y.Prime) (lo : 40422<y) (hi : y<17000000) : ¬8662657∣y^4+1 := by
  intro h
  rcases roots8662657 h with e|e|e|e
  · have vals : y=398850 ∨ y=9061507 := by omega
    rcases vals with rfl|rfl
    · exact Nat.not_prime_of_dvd_of_lt (m:=2) (by decide) (by decide) (by decide) yp
    · exact Nat.not_prime_of_dvd_of_lt (m:=7) (by decide) (by decide) (by decide) yp
  · have vals : y=8263807 ∨ y=16926464 := by omega
    rcases vals with rfl|rfl
    · exact Nat.not_prime_of_dvd_of_lt (m:=2789) (by decide) (by decide) (by decide) yp
    · exact Nat.not_prime_of_dvd_of_lt (m:=2) (by decide) (by decide) (by decide) yp
  · have vals : y=4128646 ∨ y=12791303 := by omega
    rcases vals with rfl|rfl
    · exact Nat.not_prime_of_dvd_of_lt (m:=2) (by decide) (by decide) (by decide) yp
    · exact Nat.not_prime_of_dvd_of_lt (m:=7) (by decide) (by decide) (by decide) yp
  · have vals : y=4534011 ∨ y=13196668 := by omega
    rcases vals with rfl|rfl
    · exact Nat.not_prime_of_dvd_of_lt (m:=3) (by decide) (by decide) (by decide) yp
    · exact Nat.not_prime_of_dvd_of_lt (m:=2) (by decide) (by decide) (by decide) yp

theorem impossible17325313 {y : ℕ} (yp : y.Prime) (lo : 40422<y) (hi : y<17000000) : ¬17325313∣y^4+1 := by
  intro h
  rcases roots17325313 h with e|e|e|e
  · have vals : y=2988712 := by omega
    subst y
    exact Nat.not_prime_of_dvd_of_lt (m:=2) (by decide) (by decide) (by decide) yp
  · have vals : y=14336601 := by omega
    subst y
    exact Nat.not_prime_of_dvd_of_lt (m:=3) (by decide) (by decide) (by decide) yp
  · have vals : y=5833002 := by omega
    subst y
    exact Nat.not_prime_of_dvd_of_lt (m:=2) (by decide) (by decide) (by decide) yp
  · have vals : y=11492311 := by omega
    subst y
    exact Nat.not_prime_of_dvd_of_lt (m:=37) (by decide) (by decide) (by decide) yp

theorem impossible116917561 {y : ℕ} (yp : y.Prime) (lo : 40422<y) (hi : y<17000000) : ¬116917561∣y^4+1 := by
  intro h
  rcases roots116917561 h with e|e|e|e
  · omega
  · omega
  · omega
  · omega

set_option maxRecDepth 2000 in
set_option maxHeartbeats 900000 in
private theorem lift16 : (List.range 260).all (fun i => ((65537*i+16)%2==0) || (((65537*i+16)^4+1) % 4295098369 != 0)) = true := by decide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 900000 in
private theorem lift65521 : (List.range 260).all (fun i => ((65537*i+65521)%2==0) || (((65537*i+65521)^4+1) % 4295098369 != 0)) = true := by decide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 900000 in
private theorem lift4096 : (List.range 260).all (fun i => ((65537*i+4096)%2==0) || (((65537*i+4096)^4+1) % 4295098369 != 0)) = true := by decide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 900000 in
private theorem lift61441 : (List.range 260).all (fun i => ((65537*i+61441)%2==0) || (((65537*i+61441)^4+1) % 4295098369 != 0)) = true := by decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem notSquare65537 {y : ℕ} (yp : y.Prime) (lo : 40422<y) (hi : y<17000000) :
    ¬65537^2∣y^4+1 := by
  intro d
  have small := roots65537 ((dvd_pow_self 65537 (by decide : 2≠0)).trans d)
  let k := y/65537
  have mem : k∈List.range 260 := List.mem_range.mpr (by dsimp [k]; omega)
  have eq : y=65537*k+y%65537 := by dsimp [k]; omega
  have odd := yp.eq_two_or_odd.resolve_left (show y≠2 by omega)
  rcases small with h|h|h|h
  · have sub : y=65537*k+16 := eq.trans (congrArg (65537*k+·) h)
    rw [sub] at d
    have wp := List.all_eq_true.mp lift16 k mem
    have zero := Nat.mod_eq_zero_of_dvd d
    change ((65537*k+16)^4+1)%4295098369=0 at zero
    change (((65537*k+16)%2==0) || (((65537*k+16)^4+1)%4295098369 != 0))=true at wp
    rw [zero] at wp
    have even : (65537*k+16)%2=0 := by simpa using wp
    rw [←sub] at even
    clear * - even odd
    omega
  · have sub : y=65537*k+65521 := eq.trans (congrArg (65537*k+·) h)
    rw [sub] at d
    have wp := List.all_eq_true.mp lift65521 k mem
    have zero := Nat.mod_eq_zero_of_dvd d
    change ((65537*k+65521)^4+1)%4295098369=0 at zero
    change (((65537*k+65521)%2==0) || (((65537*k+65521)^4+1)%4295098369 != 0))=true at wp
    rw [zero] at wp
    have even : (65537*k+65521)%2=0 := by simpa using wp
    rw [←sub] at even
    clear * - even odd
    omega
  · have sub : y=65537*k+4096 := eq.trans (congrArg (65537*k+·) h)
    rw [sub] at d
    have wp := List.all_eq_true.mp lift4096 k mem
    have zero := Nat.mod_eq_zero_of_dvd d
    change ((65537*k+4096)^4+1)%4295098369=0 at zero
    change (((65537*k+4096)%2==0) || (((65537*k+4096)^4+1)%4295098369 != 0))=true at wp
    rw [zero] at wp
    have even : (65537*k+4096)%2=0 := by simpa using wp
    rw [←sub] at even
    clear * - even odd
    omega
  · have sub : y=65537*k+61441 := eq.trans (congrArg (65537*k+·) h)
    rw [sub] at d
    have wp := List.all_eq_true.mp lift61441 k mem
    have zero := Nat.mod_eq_zero_of_dvd d
    change ((65537*k+61441)^4+1)%4295098369=0 at zero
    change (((65537*k+61441)%2==0) || (((65537*k+61441)^4+1)%4295098369 != 0))=true at wp
    rw [zero] at wp
    have even : (65537*k+61441)%2=0 := by simpa using wp
    rw [←sub] at even
    clear * - even odd
    omega

set_option maxHeartbeats 700000 in
theorem quarticPrimeConstraints {n y q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (known : ∀t∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),t∣n)
    (gap : ∀t:ℕ,t.Prime → t≠2 → t∣n → ¬t^2∣n → t<49468 → t∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (simple : ∀r:ℕ,r.Prime → r≠2 → r≠65537 → r≠y → ¬r^2∣n)
    (yp : y.Prime) (yd : y∣n) (lo : 40422<y) (hi : y<17000000) (phase : n.factorization y%8=4)
    (qp : q.Prime) (q2 : q≠2) (qz : q≠65537) (root : q∣y^4+1) :
    q%3=1 ∧ y^4+1<2*q^3 := by
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have qy : q≠y := by
    rintro rfl
    have z := Nat.mod_eq_zero_of_dvd root
    rw [Nat.add_mod,Nat.pow_mod, Nat.mod_self,zero_pow (by decide : 4≠0),Nat.zero_mod,zero_add,Nat.mod_mod] at z
    have h1 := Nat.mod_eq_of_lt (show 1<q from qp.one_lt)
    omega
  have cp {t : ℕ} (pr : t.Prime) (odd : t≠2) : t.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun div => odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp div).symm)).symm
  have qn : q∣n := component_divisor hn yp yd (cp qp q2) (root.trans (odd_multiple_factor (b:=y) (d:=4) phase))
  have qs := simple q qp q2 qz qy
  have ex1 : n.factorization q=1 := by
    have pos := qp.factorization_pos_of_dvd hn0 qn
    have lt := mt (qp.pow_dvd_iff_le_factorization hn0).mpr qs
    omega
  have q8 : q%8=1 := by
    obtain ⟨k,h⟩ := Nat.pow_pow_add_primeFactors_one_lt (n:=2) qp q2 root
    norm_num at h
    omega
  have core8 : ∀t∈core,t%8≠1 := by decide
  have qlo : 49468≤q := by
    by_contra! small
    exact core8 q (gap q qp q2 qn qs small) q8
  have q3 : q%3=1 := by
    have main3 : ¬3∣q := fun h => (show q≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h).symm
    have no := no_second_source hn qp qn (by omega : q≠5) (by norm_num : Nat.Prime 5) (known 5 (by decide))
      (simple 5 (by norm_num) (by decide) (by decide) (by omega)) ((cp Nat.prime_three (by decide)).pow_left 2)
      (by decide : 3∣1+5) (simple 3 Nat.prime_three (by decide) (by decide) (by omega)) (d:=1)
    have no3 : ¬3∣q+1 := fun h => no (by simpa only [pow_one] using h) (by simp [ex1])
    omega
  refine ⟨q3,?_⟩
  by_contra! small
  have lim : q≤4000000000 := by
    by_contra! above
    have lower := Nat.pow_lt_pow_left above (by decide : 3≠0)
    have upper := Nat.pow_lt_pow_left hi (by decide : 4≠0)
    norm_num at lower upper
    omega
  let R (p : ℕ) : Prop := ∃M b : ℕ,M*p=q+b ∧ b<M
  have step (p r : ℕ) (pp : p.Prime) (p2 : p≠2) (rp : r.Prime) (r2 : r≠2) (hd : r∣p+1) (hR : R p) : R r := by
    obtain ⟨M,b,marg,lb⟩ := hR
    exact advance marg lb rp.pos (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le rp r2 pp p2 hd) hd
  have away (r : ℕ) (_ : r.Prime) (hR : R r) : r≠y := by
    rintro rfl
    obtain ⟨M,b,marg,lb⟩ := hR
    exact (Nat.not_lt_of_ge small) (noSmallReturn (by omega) qp.two_le root marg lb)
  have row := boundedChainPrimes (B:=64000000000) (C:=q) opts hn known gap
    (fun r pr r2 rz ry _=>simple r pr r2 rz ry) lo R step away pairWindow64000000000 q qp qn
    (by simp [ex1]) (by omega) (by omega) (by omega) (show R q from ⟨1,0,by simp,by decide⟩)
  have filter : ∀p∈opts,p≤4000000000 → p%8=1 → p=8662657 ∨ p=17325313 ∨ p=116917561 := by decide
  rcases filter q row lim q8 with rfl|rfl|rfl
  · exact impossible8662657 yp lo hi root
  · exact impossible17325313 yp lo hi root
  · exact impossible116917561 yp lo hi root

theorem primeOrTwo {N : ℕ} (large : 1<N) (sq : Squarefree N)
    (cubes : ∀p:ℕ,p.Prime → p∣N → N<p^3) :
    N.Prime ∨ ∃p q : ℕ,p.Prime ∧ q.Prime ∧ p<q ∧ N=p*q := by
  let p := N.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p∣N := Nat.minFac_dvd _
  obtain ⟨t,form⟩ := pd
  by_cases nt : t=1
  · left
    have same : N=p := by simpa [nt] using form
    exact same ▸ pp
  have tpos : 0<t := by
    by_contra! le
    have h : t=0 := by omega
    simp [h] at form
    omega
  have td : t∣N := ⟨p,by rw [form];ring⟩
  have ple : p≤t := Nat.minFac_le_of_dvd (by omega) td
  have tp : t.Prime := by
    by_contra bad
    let q := t.minFac
    have qp : q.Prime := Nat.minFac_prime nt
    have qd : q∣t := Nat.minFac_dvd _
    have qN := qd.trans td
    obtain ⟨u,eq⟩ := qd
    have up : 2≤u := by
      by_contra! less
      interval_cases u
      · simp at eq
        omega
      · have same : t=q := by simpa using eq
        exact bad (same ▸ qp)
    have ud : u∣t := ⟨q,by rw [eq];ring⟩
    have pq : p≤q := Nat.minFac_le_of_dvd qp.two_le qN
    have pu : p≤u := Nat.minFac_le_of_dvd up (ud.trans td)
    have cube : p^3≤N := by
      rw [form,eq]
      calc
        _ = p*(p*p) := by ring
        _ ≤ p*(q*u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul pq pu)
    exact (Nat.not_lt_of_ge cube) (cubes p pp (Nat.minFac_dvd _))
  have p_ne : p≠t := by
    intro same
    have h := Nat.squarefree_iff_prime_squarefree.mp sq p pp
    exact h (by rw [form,←same])
  exact Or.inr ⟨p,t,pp,tp,lt_of_le_of_ne ple p_ne,form⟩

set_option maxHeartbeats 450000 in
theorem quarticComponent {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (known : ∀t∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),t∣n)
    (gap : ∀t:ℕ,t.Prime → t≠2 → t∣n → ¬t^2∣n → t<49468 → t∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (simple : ∀r:ℕ,r.Prime → r≠2 → r≠65537 → r≠y → ¬r^2∣n)
    (yp : y.Prime) (yd : y∣n) (lo : 40422<y) (hi : y<17000000) (phase : n.factorization y%8=4) :
    let N := (y^4+1)/2
    (N.Prime ∨ ∃p q : ℕ,p.Prime ∧ q.Prime ∧ p<q ∧ N=p*q) ∧
      ∀q∈N.primeFactors, q%24=1 ∧ N<q^3 := by
  let N := (y^4+1)/2
  change (N.Prime ∨ ∃p q : ℕ,p.Prime ∧ q.Prime ∧ p<q ∧ N=p*q) ∧ _
  have yo := yp.eq_two_or_odd.resolve_left (show y≠2 by omega)
  have mod4 : y^4%4=1 := by
    rw [Nat.pow_mod]
    rcases (show y%4=1 ∨ y%4=3 by omega) with h|h <;> rw [h]
  have form : 2*N=y^4+1 := by dsimp [N]; omega
  have odd : ¬2∣N := by omega
  have pos : 1<N := by
    have pow := Nat.pow_lt_pow_left lo (by decide : 4≠0)
    norm_num at pow
    omega
  have nDiv : N∣y^4+1 := form ▸ dvd_mul_left N 2
  have yroot : ¬y∣y^4+1 := by
    intro div
    have one : y∣1 := (Nat.dvd_add_right (dvd_pow_self y (by decide : 4≠0))).mp div
    exact yp.not_dvd_one one
  have cp {q : ℕ} (pr : q.Prime) (odd : q≠2) : q.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun div => odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp div).symm)).symm
  have force {a : ℕ} (hc : a.Coprime 2) (d : a∣N) : a∣n :=
    component_divisor hn yp yd hc (d.trans (nDiv.trans (odd_multiple_factor (b:=y) (d:=4) phase)))
  have nz2 := notSquare65537 yp lo hi
  have squarefree : Squarefree N := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q qp dv
    have qN := (dvd_mul_right q q).trans dv
    have q2 : q≠2 := fun eq=>odd (eq ▸ qN)
    have qy : q≠y := fun eq=>yroot ((eq ▸ qN).trans nDiv)
    by_cases qz : q=65537
    · subst q
      exact nz2 (by simpa only [pow_two] using dv.trans nDiv)
    · exact simple q qp q2 qz qy (force ((cp qp q2).pow_left 2) (by simpa only [pow_two] using dv))
  have res (q : ℕ) (qp : q.Prime) (qN : q∣N) (qz : q≠65537) : q%3=1 ∧ y^4+1<2*q^3 :=
    quarticPrimeConstraints hn known gap simple yp yd lo hi phase qp (fun eq=>odd (eq ▸ qN)) qz (qN.trans nDiv)
  have N3 : N%3=1 := by
    have y3 : ¬3∣y := fun d => (show y≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three yp).mp d).symm
    have y4 : y^4%3=1 := by
      rw [Nat.pow_mod]
      rcases (show y%3=1 ∨ y%3=2 by omega) with h|h <;> rw [h]
    omega
  have noZ : ¬65537∣N := by
    rintro ⟨t,ht⟩
    have dt : t∣N := ⟨65537,by rw [ht];ring⟩
    have tZ : ¬65537∣t := by
      intro dv
      exact nz2 (by rw [pow_two];exact (ht ▸ Nat.mul_dvd_mul_left 65537 dv).trans nDiv)
    have tr : ∀q∈t.primeFactors,q≡1 [MOD 3] := by
      intro q hq
      obtain ⟨qp,qt,_⟩ := Nat.mem_primeFactors.mp hq
      exact (res q qp (qt.trans dt) (fun eq=>tZ (eq ▸ qt))).1
    have val := Nat.ModEq.prod_one tr
    rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd dt squarefree)] at val
    change t%3=1 at val
    rw [ht,Nat.mul_mod,val] at N3
    contradiction
  have all (q : ℕ) (qp : q.Prime) (qd : q∣N) : q%24=1 ∧ N<q^3 := by
    have q2 : q≠2 := fun eq=>odd (eq ▸ qd)
    obtain ⟨u,v⟩ := res q qp qd (fun eq=>noZ (eq ▸ qd))
    obtain ⟨k,h⟩ := Nat.pow_pow_add_primeFactors_one_lt (n:=2) qp q2 (qd.trans nDiv)
    norm_num at h
    constructor <;> omega
  refine ⟨primeOrTwo pos squarefree (fun q qp qd=>(all q qp qd).2),?_⟩
  intro q hq
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
  exact all q qp qd

set_option maxHeartbeats 550000 in
theorem eighthPowerComponent {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (five : 5∣n)
    (simple : ∀r:ℕ,r.Prime → r≠2 → r≠65537 → r≠y → ¬r^2∣n)
    (yp : y.Prime) (yd : y∣n) (lo : 40422<y) (phase : 8∣n.factorization y) :
    ∃ j t : ℕ, y^(n.factorization y)+1=2*(65537^(2*j)*t) ∧ ¬65537∣t ∧ Squarefree t ∧
      ∀q∈t.primeFactors, q%48=1 := by
  let e := n.factorization y
  let N := (y^e+1)/2
  let j := N.factorization 65537
  let t := N/65537^j
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have ep : 0<e := yp.factorization_pos_of_dvd hn0 yd
  obtain ⟨k,ex⟩ := phase
  change e=8*k at ex
  have powForm : y^e=(y^k)^8 := by rw [ex,mul_comm 8 k,pow_mul]
  have yo := yp.eq_two_or_odd.resolve_left (show y≠2 by omega)
  have oddK : (y^k)%2=1 := by rw [Nat.pow_mod,yo,one_pow]; decide
  have mod4 : (y^k)^8%4=1 := by
    rw [Nat.pow_mod]
    rcases (show (y^k)%4=1 ∨ (y^k)%4=3 by omega) with h|h <;> rw [h]
  have form : 2*N=y^e+1 := by dsimp [N]; rw [powForm]; omega
  have odd : ¬2∣N := by rw [←powForm] at mod4; omega
  have pos : 0<N := by
    have h : 0<y^e := pow_pos yp.pos _
    clear * - h form
    omega
  have yroot : ¬y∣y^e+1 := by
    intro div
    exact yp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self y ep.ne')).mp div)
  have dc : N∣y^e+1 := form ▸ dvd_mul_left N 2
  have cp {q : ℕ} (pr : q.Prime) (odd : q≠2) : q.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun div => odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp div).symm)).symm
  have force {a : ℕ} (hc : a.Coprime 2) (di : a∣N) : a∣n := component_divisor hn yp yd hc (di.trans dc)
  have dt : t∣N := Nat.ordCompl_dvd N 65537
  have tz : ¬65537∣t := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 65537) pos.ne'
  have zform : 65537^j*t=N := Nat.ordProj_mul_ordCompl_eq_self N 65537
  have sq : Squarefree t := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q pr dv
    have qt := (dvd_mul_right q q).trans dv
    have qN := qt.trans dt
    have q2 : q≠2 := fun eq=>odd (eq ▸ qN)
    exact simple q pr q2 (fun eq=>tz (eq ▸ qt)) (fun eq=>yroot ((eq ▸ qN).trans dc))
      (force ((cp pr q2).pow_left 2) (by simpa only [pow_two] using dv.trans dt))
  have res (q : ℕ) (mem : q∈t.primeFactors) : q%48=1 := by
    obtain ⟨qp,qt,_⟩ := Nat.mem_primeFactors.mp mem
    have qN := qt.trans dt
    have q2 : q≠2 := fun eq=>odd (eq ▸ qN)
    have qz : q≠65537 := fun eq=>tz (eq ▸ qt)
    have qy : q≠y := fun eq=>yroot ((eq ▸ qN).trans dc)
    have root := qN.trans dc
    rw [powForm] at root
    obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt (n:=3) qp q2 root
    norm_num at hu
    have q5 : q≠5 := by omega
    have qn := force (cp qp q2) qN
    have q1 : n.factorization q=1 := by
      have pos := qp.factorization_pos_of_dvd hn0 qn
      have lt := mt (qp.pow_dvd_iff_le_factorization hn0).mpr (simple q qp q2 qz qy)
      omega
    have no := no_second_source hn qp qn q5 (by norm_num : Nat.Prime 5) five
      (simple 5 (by norm_num) (by decide) (by decide) (by omega)) ((cp Nat.prime_three (by decide)).pow_left 2)
      (by decide : 3∣1+5) (simple 3 Nat.prime_three (by decide) (by decide) (by omega)) (d:=1)
    have no3 : ¬3∣q+1 := fun h=>no (by simpa only [pow_one] using h) (by simp [q1])
    have nq3 : ¬3∣q := fun d=>(show q≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d).symm
    have r3 : q%3=1 := by clear * - no3 nq3; omega
    have um : u%3=0 := by
      rw [hu,Nat.add_mod,Nat.mul_mod] at r3
      norm_num at r3
      omega
    obtain ⟨v,hv⟩ := (Nat.dvd_iff_mod_eq_zero.mpr um : 3∣u)
    rw [hu,hv]
    omega
  have tmod : t%3=1 := by
    have all (q : ℕ) (hq : q∈t.primeFactors) : q ≡ 1 [MOD 3] := by
      have h:=res q hq
      change q%3=1
      omega
    have h:=Nat.ModEq.prod_one all
    rwa [Nat.prod_primeFactors_of_squarefree sq] at h
  have y3 : ¬3∣y := fun d=>(show y≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three yp).mp d).symm
  have k3 : ¬3∣y^k := fun d=>y3 (Nat.prime_three.dvd_of_dvd_pow d)
  have eighth : (y^k)^8%3=1 := by
    rw [Nat.pow_mod]
    rcases (show (y^k)%3=1 ∨ (y^k)%3=2 by omega) with h|h <;> rw [h]
  rw [←powForm] at eighth
  have Nmod : N%3=1 := by omega
  have ej : Even j := by
    rcases Nat.even_or_odd j with h|⟨m,hm⟩
    · exact h
    exfalso
    have nz : (65537^j)%3=2 := by
      rw [hm,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
      norm_num
    rw [←zform,Nat.mul_mod,nz,tmod] at Nmod
    exact (by decide : ¬(2*1)%3=1) Nmod
  obtain ⟨m,hm⟩ := ej
  refine ⟨m,t,?_,tz,sq,res⟩
  have eq : j=2*m := by omega
  rw [←eq,zform]
  exact form.symm

end Components

/- The following checks treat all odd y from 40423 up to 65537. For each y,
a proper factor either disproves primality of y or violates the quartic
factor conditions. For the remaining primes the listed divisors of y⁴+1
and of successive prime shifts contradict the small-prime gap, the
exponent of a simple prime, or the fact that two distinct unitary factors
cannot use up the same simple prime. The numeric primality certificates use
the Lucas criterion and modular exponentiation by repeated squaring. -/
namespace Certificates
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

set_option maxRecDepth 2500 in
set_option maxHeartbeats 800000 in
theorem certifiedPrimeRows (initial : List ℕ) (rows : List (ℕ×ℕ×List ℕ))
    (initialPrime : ∀p∈initial,p.Prime) :
  let modularPower (p a : ℕ) (k e : ℕ) : ℕ :=
    Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1%p)
      (fun _ prev v => let x:=prev (v/2); (if v%2=0 then x*x else x*x*a)%p) k e
  let rowCheck (known : List ℕ) (r : ℕ×ℕ×List ℕ) : Bool :=
    let p:=r.1
    let k:=p.log2+1
    decide (1<p ∧ p-1<2^k ∧ r.2.2.prod=p-1) && r.2.2.all (fun q=>known.contains q) &&
      (modularPower p r.2.1 k (p-1)==1) && r.2.2.all (fun q=>modularPower p r.2.1 k ((p-1)/q)!=1)
  let tableCheck (known : List ℕ) (rs : List (ℕ×ℕ×List ℕ)) : Bool :=
    rs.foldr (fun r rest prev=>rowCheck prev r && rest (r.1::prev)) (fun _=>true) known
  tableCheck initial rows=true → ∀p∈rows.map Prod.fst,p.Prime := by
  let modularPower (p a : ℕ) (k e : ℕ) : ℕ :=
    Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1%p)
      (fun _ prev v => let x:=prev (v/2); (if v%2=0 then x*x else x*x*a)%p) k e
  have modularPower_lt {p a k e : ℕ} (hp : 0<p) : modularPower p a k e<p := by
    cases k <;> exact Nat.mod_lt _ hp

  have modularPower_cast {p a k e : ℕ} (bound : e<2^k) :
      (modularPower p a k e : ZMod p) = (a : ZMod p)^e := by
    induction k generalizing e with
    | zero =>
      have z : e=0 := by simp at bound; omega
      subst e
      simp [modularPower]
    | succ k ih =>
      have half : e/2<2^k := by rw [pow_succ] at bound; omega
      have h := ih half
      by_cases even : e%2=0
      · simp only [modularPower,even,if_true,ZMod.natCast_mod,Nat.cast_mul,h]
        conv_rhs => rw [show e=e/2+e/2 by omega,pow_add]
      · simp only [modularPower,even,if_false,ZMod.natCast_mod,Nat.cast_mul,h]
        conv_rhs => rw [show e=e/2+e/2+1 by omega,pow_succ,pow_add]

  have primeFactorMember {q : ℕ} (qp : q.Prime) (L : List ℕ)
      (primes : ∀v∈L,v.Prime) (d : q∣L.prod) : q∈L := by
    induction L with
    | nil => exact (qp.not_dvd_one d).elim
    | cons v vs ih =>
      rw [List.prod_cons] at d
      rcases qp.dvd_mul.mp d with h|h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (primes v (by simp))).mp h))
      · exact List.mem_cons_of_mem _ (ih (fun t ht=>primes t (List.mem_cons_of_mem _ ht)) h)

  have primeCertificate {p a k : ℕ} (L : List ℕ) (size : 1<p)
      (bound : p-1<2^k) (factors : L.prod=p-1) (primes : ∀q∈L,q.Prime)
      (full : modularPower p a k (p-1)=1)
      (tests : ∀q∈L,modularPower p a k ((p-1)/q)≠1) : p.Prime := by
    apply lucas_primality p (a:ZMod p)
    · rw [←modularPower_cast bound,full,Nat.cast_one]
    · intro q qp dq eq
      have hq := primeFactorMember qp L primes (factors ▸ dq)
      have sub : (p-1)/q<2^k := lt_of_le_of_lt (Nat.div_le_self _ _) bound
      have powerWitness := modularPower_cast (p:=p) (a:=a) sub
      rw [eq] at powerWitness
      have value := congrArg ZMod.val powerWitness
      have hp : 0<p := by omega
      have one := ZMod.val_natCast p (modularPower p a k ((p-1)/q))
      rw [one,Nat.mod_eq_of_lt (modularPower_lt hp)] at value
      have ov : (1:ZMod p).val=1 := (ZMod.val_one_eq_one_mod p).trans (Nat.mod_eq_of_lt size)
      exact tests q hq (value.trans ov)
  let rowCheck (known : List ℕ) (r : ℕ×ℕ×List ℕ) : Bool :=
    let p:=r.1
    let k:=p.log2+1
    decide (1<p ∧ p-1<2^k ∧ r.2.2.prod=p-1) && r.2.2.all (fun q=>known.contains q) &&
      (modularPower p r.2.1 k (p-1)==1) && r.2.2.all (fun q=>modularPower p r.2.1 k ((p-1)/q)!=1)
  have rowSound {known : List ℕ} (r : ℕ×ℕ×List ℕ) (previous : ∀q∈known,q.Prime)
      (ok : rowCheck known r=true) : r.1.Prime := by
    simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    rcases ok with ⟨⟨⟨⟨lo,hi,prod⟩,found⟩,full⟩,tests⟩
    refine primeCertificate r.2.2 lo hi prod ?_ full ?_
    · intro q hq
      exact previous q (List.contains_iff_mem.mp (List.all_eq_true.mp found q hq))
    · intro q hq
      have t := List.all_eq_true.mp tests q hq
      simpa using t
  let tableCheck (known : List ℕ) (rs : List (ℕ×ℕ×List ℕ)) : Bool :=
    rs.foldr (fun r rest prev=>rowCheck prev r && rest (r.1::prev)) (fun _=>true) known
  have tableSound {known : List ℕ} (rs : List (ℕ×ℕ×List ℕ)) (previous : ∀q∈known,q.Prime)
      (ok : tableCheck known rs=true) (q : ℕ) (mem : q∈rs.map Prod.fst) : q.Prime := by
    induction rs generalizing known with
    | nil => simp at mem
    | cons r rs ih =>
      obtain ⟨one,rest⟩ : rowCheck known r=true ∧ tableCheck (r.1::known) rs=true := by simpa only [tableCheck,List.foldr_cons,Bool.and_eq_true] using ok
      have rp := rowSound r previous one
      change q∈r.1::(rs.map Prod.fst) at mem
      rcases List.mem_cons.mp mem with eq|later
      · exact eq ▸ rp
      · apply ih (known:=r.1::known) _ rest later
        intro t ht
        rcases List.mem_cons.mp ht with eq|h
        · exact eq ▸ rp
        · exact previous t h
  change tableCheck initial rows=true → ∀p∈rows.map Prod.fst,p.Prime
  intro passed p member
  exact tableSound rows initialPrime passed p member

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes0 (q:ℕ) (hq:q∈([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨3,2,[2]⟩,
    ⟨5,2,[2,2]⟩,
    ⟨7,3,[2,3]⟩,
    ⟨11,2,[2,5]⟩,
    ⟨13,2,[2,2,3]⟩,
    ⟨17,3,[2,2,2,2]⟩,
    ⟨19,2,[2,3,3]⟩,
    ⟨23,5,[2,11]⟩,
    ⟨29,2,[2,2,7]⟩,
    ⟨31,3,[2,3,5]⟩,
    ⟨37,2,[2,2,3,3]⟩,
    ⟨41,6,[2,2,2,5]⟩,
    ⟨43,3,[2,3,7]⟩,
    ⟨47,5,[2,23]⟩,
    ⟨53,2,[2,2,13]⟩,
    ⟨59,2,[2,29]⟩,
    ⟨61,2,[2,2,3,5]⟩,
    ⟨67,2,[2,3,11]⟩,
    ⟨71,7,[2,5,7]⟩,
    ⟨73,5,[2,2,2,3,3]⟩,
    ⟨79,3,[2,3,13]⟩,
    ⟨83,2,[2,41]⟩,
    ⟨89,3,[2,2,2,11]⟩,
    ⟨97,5,[2,2,2,2,2,3]⟩,
    ⟨101,2,[2,2,5,5]⟩,
    ⟨103,5,[2,3,17]⟩,
    ⟨107,2,[2,53]⟩,
    ⟨109,6,[2,2,3,3,3]⟩,
    ⟨113,3,[2,2,2,2,7]⟩,
    ⟨127,3,[2,3,3,7]⟩,
    ⟨131,2,[2,5,13]⟩,
    ⟨137,3,[2,2,2,17]⟩,
    ⟨139,2,[2,3,23]⟩,
    ⟨149,2,[2,2,37]⟩,
    ⟨151,6,[2,3,5,5]⟩,
    ⟨157,5,[2,2,3,13]⟩,
    ⟨163,2,[2,3,3,3,3]⟩,
    ⟨167,5,[2,83]⟩,
    ⟨173,2,[2,2,43]⟩,
    ⟨179,2,[2,89]⟩,
    ⟨181,2,[2,2,3,3,5]⟩,
    ⟨191,19,[2,5,19]⟩,
    ⟨193,5,[2,2,2,2,2,2,3]⟩,
    ⟨197,2,[2,2,7,7]⟩,
    ⟨199,3,[2,3,3,11]⟩,
    ⟨211,2,[2,3,5,7]⟩,
    ⟨223,3,[2,3,37]⟩,
    ⟨227,2,[2,113]⟩,
    ⟨229,6,[2,2,3,19]⟩,
    ⟨233,3,[2,2,2,29]⟩,
    ⟨239,7,[2,7,17]⟩,
    ⟨241,7,[2,2,2,2,3,5]⟩,
    ⟨251,6,[2,5,5,5]⟩,
    ⟨257,3,[2,2,2,2,2,2,2,2]⟩,
    ⟨263,5,[2,131]⟩,
    ⟨269,2,[2,2,67]⟩,
    ⟨271,6,[2,3,3,3,5]⟩,
    ⟨277,5,[2,2,3,23]⟩,
    ⟨281,3,[2,2,2,5,7]⟩,
    ⟨283,3,[2,3,47]⟩,
    ⟨293,2,[2,2,73]⟩,
    ⟨307,5,[2,3,3,17]⟩,
    ⟨311,17,[2,5,31]⟩,
    ⟨313,10,[2,2,2,3,13]⟩,
    ⟨317,2,[2,2,79]⟩,
    ⟨331,3,[2,3,5,11]⟩,
    ⟨337,10,[2,2,2,2,3,7]⟩,
    ⟨347,2,[2,173]⟩,
    ⟨349,2,[2,2,3,29]⟩,
    ⟨353,3,[2,2,2,2,2,11]⟩,
    ⟨359,7,[2,179]⟩,
    ⟨367,6,[2,3,61]⟩,
    ⟨373,2,[2,2,3,31]⟩,
    ⟨379,2,[2,3,3,3,7]⟩,
    ⟨383,5,[2,191]⟩,
    ⟨389,2,[2,2,97]⟩,
    ⟨397,5,[2,2,3,3,11]⟩,
    ⟨401,3,[2,2,2,2,5,5]⟩,
    ⟨409,21,[2,2,2,3,17]⟩,
    ⟨419,2,[2,11,19]⟩,
    ⟨421,2,[2,2,3,5,7]⟩,
    ⟨431,7,[2,5,43]⟩,
    ⟨433,5,[2,2,2,2,3,3,3]⟩,
    ⟨439,15,[2,3,73]⟩,
    ⟨443,2,[2,13,17]⟩,
    ⟨449,3,[2,2,2,2,2,2,7]⟩,
    ⟨457,13,[2,2,2,3,19]⟩,
    ⟨461,2,[2,2,5,23]⟩,
    ⟨463,3,[2,3,7,11]⟩,
    ⟨467,2,[2,233]⟩,
    ⟨479,13,[2,239]⟩,
    ⟨487,3,[2,3,3,3,3,3]⟩,
    ⟨491,2,[2,5,7,7]⟩,
    ⟨499,7,[2,3,83]⟩,
    ⟨503,5,[2,251]⟩,
    ⟨509,2,[2,2,127]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    exact Nat.prime_two
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes1 (q:ℕ) (hq:q∈([521,523,541,547,557,569,571,577,587,593,599,601,607,613,617,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,829,839,853,857,863,877,883,887,919,929,937,941,947,967,977,983,997,1009,1013,1019,1021,1039,1049,1061,1063,1069,1087,1091,1103,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1223,1229,1277,1279,1283,1289,1291,1303,1307,1319,1327,1373]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,71,73,83,89,101,107,109,131,137,139,149,163,173,181,193,199,293,307,359,419,431,443,491,509]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨521,3,[2,2,2,5,13]⟩,
    ⟨523,2,[2,3,3,29]⟩,
    ⟨541,2,[2,2,3,3,3,5]⟩,
    ⟨547,2,[2,3,7,13]⟩,
    ⟨557,2,[2,2,139]⟩,
    ⟨569,3,[2,2,2,71]⟩,
    ⟨571,3,[2,3,5,19]⟩,
    ⟨577,5,[2,2,2,2,2,2,3,3]⟩,
    ⟨587,2,[2,293]⟩,
    ⟨593,3,[2,2,2,2,37]⟩,
    ⟨599,7,[2,13,23]⟩,
    ⟨601,7,[2,2,2,3,5,5]⟩,
    ⟨607,3,[2,3,101]⟩,
    ⟨613,2,[2,2,3,3,17]⟩,
    ⟨617,3,[2,2,2,7,11]⟩,
    ⟨631,3,[2,3,3,5,7]⟩,
    ⟨641,3,[2,2,2,2,2,2,2,5]⟩,
    ⟨643,11,[2,3,107]⟩,
    ⟨647,5,[2,17,19]⟩,
    ⟨653,2,[2,2,163]⟩,
    ⟨659,2,[2,7,47]⟩,
    ⟨661,2,[2,2,3,5,11]⟩,
    ⟨673,5,[2,2,2,2,2,3,7]⟩,
    ⟨677,2,[2,2,13,13]⟩,
    ⟨683,5,[2,11,31]⟩,
    ⟨691,3,[2,3,5,23]⟩,
    ⟨701,2,[2,2,5,5,7]⟩,
    ⟨709,2,[2,2,3,59]⟩,
    ⟨719,11,[2,359]⟩,
    ⟨727,5,[2,3,11,11]⟩,
    ⟨733,6,[2,2,3,61]⟩,
    ⟨739,3,[2,3,3,41]⟩,
    ⟨743,5,[2,7,53]⟩,
    ⟨751,3,[2,3,5,5,5]⟩,
    ⟨757,2,[2,2,3,3,3,7]⟩,
    ⟨761,6,[2,2,2,5,19]⟩,
    ⟨769,11,[2,2,2,2,2,2,2,2,3]⟩,
    ⟨773,2,[2,2,193]⟩,
    ⟨787,2,[2,3,131]⟩,
    ⟨797,2,[2,2,199]⟩,
    ⟨809,3,[2,2,2,101]⟩,
    ⟨811,3,[2,3,3,3,3,5]⟩,
    ⟨821,2,[2,2,5,41]⟩,
    ⟨823,3,[2,3,137]⟩,
    ⟨829,2,[2,2,3,3,23]⟩,
    ⟨839,11,[2,419]⟩,
    ⟨853,2,[2,2,3,71]⟩,
    ⟨857,3,[2,2,2,107]⟩,
    ⟨863,5,[2,431]⟩,
    ⟨877,2,[2,2,3,73]⟩,
    ⟨883,2,[2,3,3,7,7]⟩,
    ⟨887,5,[2,443]⟩,
    ⟨919,7,[2,3,3,3,17]⟩,
    ⟨929,3,[2,2,2,2,2,29]⟩,
    ⟨937,5,[2,2,2,3,3,13]⟩,
    ⟨941,2,[2,2,5,47]⟩,
    ⟨947,2,[2,11,43]⟩,
    ⟨967,5,[2,3,7,23]⟩,
    ⟨977,3,[2,2,2,2,61]⟩,
    ⟨983,5,[2,491]⟩,
    ⟨997,7,[2,2,3,83]⟩,
    ⟨1009,11,[2,2,2,2,3,3,7]⟩,
    ⟨1013,3,[2,2,11,23]⟩,
    ⟨1019,2,[2,509]⟩,
    ⟨1021,10,[2,2,3,5,17]⟩,
    ⟨1039,3,[2,3,173]⟩,
    ⟨1049,3,[2,2,2,131]⟩,
    ⟨1061,2,[2,2,5,53]⟩,
    ⟨1063,3,[2,3,3,59]⟩,
    ⟨1069,6,[2,2,3,89]⟩,
    ⟨1087,3,[2,3,181]⟩,
    ⟨1091,2,[2,5,109]⟩,
    ⟨1103,5,[2,19,29]⟩,
    ⟨1123,2,[2,3,11,17]⟩,
    ⟨1129,11,[2,2,2,3,47]⟩,
    ⟨1151,17,[2,5,5,23]⟩,
    ⟨1153,5,[2,2,2,2,2,2,2,3,3]⟩,
    ⟨1163,5,[2,7,83]⟩,
    ⟨1171,2,[2,3,3,5,13]⟩,
    ⟨1181,7,[2,2,5,59]⟩,
    ⟨1187,2,[2,593]⟩,
    ⟨1193,3,[2,2,2,149]⟩,
    ⟨1201,11,[2,2,2,2,3,5,5]⟩,
    ⟨1213,2,[2,2,3,101]⟩,
    ⟨1223,5,[2,13,47]⟩,
    ⟨1229,2,[2,2,307]⟩,
    ⟨1277,2,[2,2,11,29]⟩,
    ⟨1279,3,[2,3,3,71]⟩,
    ⟨1283,2,[2,641]⟩,
    ⟨1289,6,[2,2,2,7,23]⟩,
    ⟨1291,2,[2,3,5,43]⟩,
    ⟨1303,6,[2,3,7,31]⟩,
    ⟨1307,2,[2,653]⟩,
    ⟨1319,13,[2,659]⟩,
    ⟨1327,3,[2,3,13,17]⟩,
    ⟨1373,2,[2,2,7,7,7]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes2 (q:ℕ) (hq:q∈([1409,1423,1439,1447,1451,1453,1459,1481,1489,1499,1549,1559,1567,1571,1579,1583,1597,1601,1607,1609,1621,1627,1657,1663,1667,1669,1693,1697,1699,1721,1723,1733,1747,1753,1759,1783,1787,1789,1801,1811,1867,1871,1889,1901,1913,1931,1973,1987,1993,1997,2029,2039,2069,2099,2129,2137,2141,2153,2161,2179,2203,2213,2221,2237,2239,2269,2309,2311,2339,2341,2351,2377,2383,2389,2417,2423,2543,2549,2551,2557,2591,2593,2609,2617,2621,2647,2663,2671,2677,2683,2693,2707,2713,2719,2729,2731]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,67,71,73,79,83,89,97,107,109,113,131,139,149,151,157,163,167,173,181,193,199,223,239,241,263,269,271,277,283,293,311,331,367,373,397,433,499,577,673,719,1019,1049]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨1409,3,[2,2,2,2,2,2,2,11]⟩,
    ⟨1423,3,[2,3,3,79]⟩,
    ⟨1439,7,[2,719]⟩,
    ⟨1447,3,[2,3,241]⟩,
    ⟨1451,2,[2,5,5,29]⟩,
    ⟨1453,2,[2,2,3,11,11]⟩,
    ⟨1459,3,[2,3,3,3,3,3,3]⟩,
    ⟨1481,3,[2,2,2,5,37]⟩,
    ⟨1489,14,[2,2,2,2,3,31]⟩,
    ⟨1499,2,[2,7,107]⟩,
    ⟨1549,2,[2,2,3,3,43]⟩,
    ⟨1559,19,[2,19,41]⟩,
    ⟨1567,3,[2,3,3,3,29]⟩,
    ⟨1571,2,[2,5,157]⟩,
    ⟨1579,3,[2,3,263]⟩,
    ⟨1583,5,[2,7,113]⟩,
    ⟨1597,11,[2,2,3,7,19]⟩,
    ⟨1601,3,[2,2,2,2,2,2,5,5]⟩,
    ⟨1607,5,[2,11,73]⟩,
    ⟨1609,7,[2,2,2,3,67]⟩,
    ⟨1621,2,[2,2,3,3,3,3,5]⟩,
    ⟨1627,3,[2,3,271]⟩,
    ⟨1657,11,[2,2,2,3,3,23]⟩,
    ⟨1663,3,[2,3,277]⟩,
    ⟨1667,2,[2,7,7,17]⟩,
    ⟨1669,2,[2,2,3,139]⟩,
    ⟨1693,2,[2,2,3,3,47]⟩,
    ⟨1697,3,[2,2,2,2,2,53]⟩,
    ⟨1699,3,[2,3,283]⟩,
    ⟨1721,3,[2,2,2,5,43]⟩,
    ⟨1723,3,[2,3,7,41]⟩,
    ⟨1733,2,[2,2,433]⟩,
    ⟨1747,2,[2,3,3,97]⟩,
    ⟨1753,7,[2,2,2,3,73]⟩,
    ⟨1759,6,[2,3,293]⟩,
    ⟨1783,10,[2,3,3,3,3,11]⟩,
    ⟨1787,2,[2,19,47]⟩,
    ⟨1789,6,[2,2,3,149]⟩,
    ⟨1801,11,[2,2,2,3,3,5,5]⟩,
    ⟨1811,6,[2,5,181]⟩,
    ⟨1867,2,[2,3,311]⟩,
    ⟨1871,14,[2,5,11,17]⟩,
    ⟨1889,3,[2,2,2,2,2,59]⟩,
    ⟨1901,2,[2,2,5,5,19]⟩,
    ⟨1913,3,[2,2,2,239]⟩,
    ⟨1931,2,[2,5,193]⟩,
    ⟨1973,2,[2,2,17,29]⟩,
    ⟨1987,2,[2,3,331]⟩,
    ⟨1993,5,[2,2,2,3,83]⟩,
    ⟨1997,2,[2,2,499]⟩,
    ⟨2029,2,[2,2,3,13,13]⟩,
    ⟨2039,7,[2,1019]⟩,
    ⟨2069,2,[2,2,11,47]⟩,
    ⟨2099,2,[2,1049]⟩,
    ⟨2129,3,[2,2,2,2,7,19]⟩,
    ⟨2137,10,[2,2,2,3,89]⟩,
    ⟨2141,2,[2,2,5,107]⟩,
    ⟨2153,3,[2,2,2,269]⟩,
    ⟨2161,23,[2,2,2,2,3,3,3,5]⟩,
    ⟨2179,7,[2,3,3,11,11]⟩,
    ⟨2203,5,[2,3,367]⟩,
    ⟨2213,2,[2,2,7,79]⟩,
    ⟨2221,2,[2,2,3,5,37]⟩,
    ⟨2237,2,[2,2,13,43]⟩,
    ⟨2239,3,[2,3,373]⟩,
    ⟨2269,2,[2,2,3,3,3,3,7]⟩,
    ⟨2309,2,[2,2,577]⟩,
    ⟨2311,3,[2,3,5,7,11]⟩,
    ⟨2339,2,[2,7,167]⟩,
    ⟨2341,7,[2,2,3,3,5,13]⟩,
    ⟨2351,13,[2,5,5,47]⟩,
    ⟨2377,5,[2,2,2,3,3,3,11]⟩,
    ⟨2383,5,[2,3,397]⟩,
    ⟨2389,2,[2,2,3,199]⟩,
    ⟨2417,3,[2,2,2,2,151]⟩,
    ⟨2423,5,[2,7,173]⟩,
    ⟨2543,5,[2,31,41]⟩,
    ⟨2549,2,[2,2,7,7,13]⟩,
    ⟨2551,6,[2,3,5,5,17]⟩,
    ⟨2557,2,[2,2,3,3,71]⟩,
    ⟨2591,7,[2,5,7,37]⟩,
    ⟨2593,7,[2,2,2,2,2,3,3,3,3]⟩,
    ⟨2609,3,[2,2,2,2,163]⟩,
    ⟨2617,5,[2,2,2,3,109]⟩,
    ⟨2621,2,[2,2,5,131]⟩,
    ⟨2647,3,[2,3,3,3,7,7]⟩,
    ⟨2663,5,[2,11,11,11]⟩,
    ⟨2671,7,[2,3,5,89]⟩,
    ⟨2677,2,[2,2,3,223]⟩,
    ⟨2683,2,[2,3,3,149]⟩,
    ⟨2693,2,[2,2,673]⟩,
    ⟨2707,2,[2,3,11,41]⟩,
    ⟨2713,5,[2,2,2,3,113]⟩,
    ⟨2719,3,[2,3,3,151]⟩,
    ⟨2729,3,[2,2,2,11,31]⟩,
    ⟨2731,3,[2,3,5,7,13]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes3 (q:ℕ) (hq:q∈([2741,2749,2767,2819,2833,2837,2861,2879,2897,2903,2909,2957,2963,2969,2971,2999,3049,3061,3119,3181,3203,3209,3221,3229,3257,3301,3319,3329,3413,3449,3457,3467,3469,3491,3511,3533,3539,3541,3557,3559,3593,3607,3613,3623,3673,3691,3697,3709,3797,3803,3877,3943,3967,4013,4019,4021,4027,4079,4111,4139,4153,4157,4177,4201,4231,4241,4261,4271,4289,4327,4339,4349,4397,4423,4447,4451,4483,4493,4507,4513,4549,4637,4657,4673,4703,4759,4789,4817,4861,4889,4957,4969,4987,5023,5087,5099]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,103,127,137,157,173,181,229,241,269,277,349,379,401,431,449,461,593,601,661,709,727,739,751,853,883,1039,1087,1123,1409,1439,1451,1481,1499,1559,1601,1733,1811,1901,2039,2069,2351,2543,2549]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨2741,2,[2,2,5,137]⟩,
    ⟨2749,6,[2,2,3,229]⟩,
    ⟨2767,3,[2,3,461]⟩,
    ⟨2819,2,[2,1409]⟩,
    ⟨2833,5,[2,2,2,2,3,59]⟩,
    ⟨2837,2,[2,2,709]⟩,
    ⟨2861,2,[2,2,5,11,13]⟩,
    ⟨2879,7,[2,1439]⟩,
    ⟨2897,3,[2,2,2,2,181]⟩,
    ⟨2903,5,[2,1451]⟩,
    ⟨2909,2,[2,2,727]⟩,
    ⟨2957,2,[2,2,739]⟩,
    ⟨2963,2,[2,1481]⟩,
    ⟨2969,3,[2,2,2,7,53]⟩,
    ⟨2971,10,[2,3,3,3,5,11]⟩,
    ⟨2999,17,[2,1499]⟩,
    ⟨3049,11,[2,2,2,3,127]⟩,
    ⟨3061,6,[2,2,3,3,5,17]⟩,
    ⟨3119,7,[2,1559]⟩,
    ⟨3181,7,[2,2,3,5,53]⟩,
    ⟨3203,2,[2,1601]⟩,
    ⟨3209,3,[2,2,2,401]⟩,
    ⟨3221,10,[2,2,5,7,23]⟩,
    ⟨3229,6,[2,2,3,269]⟩,
    ⟨3257,3,[2,2,2,11,37]⟩,
    ⟨3301,6,[2,2,3,5,5,11]⟩,
    ⟨3319,6,[2,3,7,79]⟩,
    ⟨3329,3,[2,2,2,2,2,2,2,2,13]⟩,
    ⟨3413,2,[2,2,853]⟩,
    ⟨3449,3,[2,2,2,431]⟩,
    ⟨3457,7,[2,2,2,2,2,2,2,3,3,3]⟩,
    ⟨3467,2,[2,1733]⟩,
    ⟨3469,2,[2,2,3,17,17]⟩,
    ⟨3491,2,[2,5,349]⟩,
    ⟨3511,7,[2,3,3,3,5,13]⟩,
    ⟨3533,2,[2,2,883]⟩,
    ⟨3539,2,[2,29,61]⟩,
    ⟨3541,7,[2,2,3,5,59]⟩,
    ⟨3557,2,[2,2,7,127]⟩,
    ⟨3559,3,[2,3,593]⟩,
    ⟨3593,3,[2,2,2,449]⟩,
    ⟨3607,5,[2,3,601]⟩,
    ⟨3613,2,[2,2,3,7,43]⟩,
    ⟨3623,5,[2,1811]⟩,
    ⟨3673,5,[2,2,2,3,3,3,17]⟩,
    ⟨3691,2,[2,3,3,5,41]⟩,
    ⟨3697,5,[2,2,2,2,3,7,11]⟩,
    ⟨3709,2,[2,2,3,3,103]⟩,
    ⟨3797,2,[2,2,13,73]⟩,
    ⟨3803,2,[2,1901]⟩,
    ⟨3877,2,[2,2,3,17,19]⟩,
    ⟨3943,3,[2,3,3,3,73]⟩,
    ⟨3967,6,[2,3,661]⟩,
    ⟨4013,2,[2,2,17,59]⟩,
    ⟨4019,2,[2,7,7,41]⟩,
    ⟨4021,2,[2,2,3,5,67]⟩,
    ⟨4027,3,[2,3,11,61]⟩,
    ⟨4079,11,[2,2039]⟩,
    ⟨4111,12,[2,3,5,137]⟩,
    ⟨4139,2,[2,2069]⟩,
    ⟨4153,5,[2,2,2,3,173]⟩,
    ⟨4157,2,[2,2,1039]⟩,
    ⟨4177,5,[2,2,2,2,3,3,29]⟩,
    ⟨4201,11,[2,2,2,3,5,5,7]⟩,
    ⟨4231,3,[2,3,3,5,47]⟩,
    ⟨4241,3,[2,2,2,2,5,53]⟩,
    ⟨4261,2,[2,2,3,5,71]⟩,
    ⟨4271,7,[2,5,7,61]⟩,
    ⟨4289,3,[2,2,2,2,2,2,67]⟩,
    ⟨4327,3,[2,3,7,103]⟩,
    ⟨4339,10,[2,3,3,241]⟩,
    ⟨4349,2,[2,2,1087]⟩,
    ⟨4397,2,[2,2,7,157]⟩,
    ⟨4423,3,[2,3,11,67]⟩,
    ⟨4447,3,[2,3,3,13,19]⟩,
    ⟨4451,2,[2,5,5,89]⟩,
    ⟨4483,2,[2,3,3,3,83]⟩,
    ⟨4493,2,[2,2,1123]⟩,
    ⟨4507,2,[2,3,751]⟩,
    ⟨4513,7,[2,2,2,2,2,3,47]⟩,
    ⟨4549,6,[2,2,3,379]⟩,
    ⟨4637,2,[2,2,19,61]⟩,
    ⟨4657,15,[2,2,2,2,3,97]⟩,
    ⟨4673,3,[2,2,2,2,2,2,73]⟩,
    ⟨4703,5,[2,2351]⟩,
    ⟨4759,3,[2,3,13,61]⟩,
    ⟨4789,2,[2,2,3,3,7,19]⟩,
    ⟨4817,3,[2,2,2,2,7,43]⟩,
    ⟨4861,11,[2,2,3,3,3,3,3,5]⟩,
    ⟨4889,3,[2,2,2,13,47]⟩,
    ⟨4957,2,[2,2,3,7,59]⟩,
    ⟨4969,11,[2,2,2,3,3,3,23]⟩,
    ⟨4987,2,[2,3,3,277]⟩,
    ⟨5023,3,[2,3,3,3,3,31]⟩,
    ⟨5087,5,[2,2543]⟩,
    ⟨5099,2,[2,2549]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes4 (q:ℕ) (hq:q∈([5113,5303,5309,5323,5441,5483,5503,5573,5591,5623,5657,5659,5741,5861,5923,5927,5987,6037,6073,6151,6263,6269,6287,6323,6427,6449,6553,6607,6619,6733,6761,6763,6781,6841,6863,6869,6883,6947,6971,6983,6997,7103,7159,7177,7219,7433,7457,7529,7537,7541,7547,7573,7589,7607,7669,7789,7793,7907,7933,7937,7963,7993,8179,8209,8263,8273,8297,8363,8369,8537,8669,8737,8821,8863,8887,8893,8929,8933,9257,9277,9349,9397,9463,9547,9677,9769,9907,9929,10069,10133,10159,10177,10243,10289,10301,10303]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,83,89,97,101,103,109,113,127,131,149,151,157,197,199,211,233,241,271,293,367,401,449,487,503,523,569,631,643,661,773,839,887,929,937,941,1103,1193,1327,1481,1567,1693,2741,2963,3491,3803]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨5113,19,[2,2,2,3,3,71]⟩,
    ⟨5303,5,[2,11,241]⟩,
    ⟨5309,2,[2,2,1327]⟩,
    ⟨5323,5,[2,3,887]⟩,
    ⟨5441,3,[2,2,2,2,2,2,5,17]⟩,
    ⟨5483,2,[2,2741]⟩,
    ⟨5503,3,[2,3,7,131]⟩,
    ⟨5573,2,[2,2,7,199]⟩,
    ⟨5591,11,[2,5,13,43]⟩,
    ⟨5623,5,[2,3,937]⟩,
    ⟨5657,3,[2,2,2,7,101]⟩,
    ⟨5659,2,[2,3,23,41]⟩,
    ⟨5741,2,[2,2,5,7,41]⟩,
    ⟨5861,3,[2,2,5,293]⟩,
    ⟨5923,2,[2,3,3,7,47]⟩,
    ⟨5927,5,[2,2963]⟩,
    ⟨5987,2,[2,41,73]⟩,
    ⟨6037,5,[2,2,3,503]⟩,
    ⟨6073,10,[2,2,2,3,11,23]⟩,
    ⟨6151,3,[2,3,5,5,41]⟩,
    ⟨6263,5,[2,31,101]⟩,
    ⟨6269,2,[2,2,1567]⟩,
    ⟨6287,7,[2,7,449]⟩,
    ⟨6323,2,[2,29,109]⟩,
    ⟨6427,3,[2,3,3,3,7,17]⟩,
    ⟨6449,3,[2,2,2,2,13,31]⟩,
    ⟨6553,10,[2,2,2,3,3,7,13]⟩,
    ⟨6607,3,[2,3,3,367]⟩,
    ⟨6619,2,[2,3,1103]⟩,
    ⟨6733,2,[2,2,3,3,11,17]⟩,
    ⟨6761,3,[2,2,2,5,13,13]⟩,
    ⟨6763,2,[2,3,7,7,23]⟩,
    ⟨6781,2,[2,2,3,5,113]⟩,
    ⟨6841,22,[2,2,2,3,3,5,19]⟩,
    ⟨6863,5,[2,47,73]⟩,
    ⟨6869,2,[2,2,17,101]⟩,
    ⟨6883,2,[2,3,31,37]⟩,
    ⟨6947,2,[2,23,151]⟩,
    ⟨6971,2,[2,5,17,41]⟩,
    ⟨6983,5,[2,3491]⟩,
    ⟨6997,5,[2,2,3,11,53]⟩,
    ⟨7103,5,[2,53,67]⟩,
    ⟨7159,3,[2,3,1193]⟩,
    ⟨7177,10,[2,2,2,3,13,23]⟩,
    ⟨7219,2,[2,3,3,401]⟩,
    ⟨7433,3,[2,2,2,929]⟩,
    ⟨7457,3,[2,2,2,2,2,233]⟩,
    ⟨7529,3,[2,2,2,941]⟩,
    ⟨7537,7,[2,2,2,2,3,157]⟩,
    ⟨7541,2,[2,2,5,13,29]⟩,
    ⟨7547,2,[2,7,7,7,11]⟩,
    ⟨7573,2,[2,2,3,631]⟩,
    ⟨7589,2,[2,2,7,271]⟩,
    ⟨7607,5,[2,3803]⟩,
    ⟨7669,2,[2,2,3,3,3,71]⟩,
    ⟨7789,2,[2,2,3,11,59]⟩,
    ⟨7793,3,[2,2,2,2,487]⟩,
    ⟨7907,2,[2,59,67]⟩,
    ⟨7933,2,[2,2,3,661]⟩,
    ⟨7937,3,[2,2,2,2,2,2,2,2,31]⟩,
    ⟨7963,5,[2,3,1327]⟩,
    ⟨7993,5,[2,2,2,3,3,3,37]⟩,
    ⟨8179,2,[2,3,29,47]⟩,
    ⟨8209,7,[2,2,2,2,3,3,3,19]⟩,
    ⟨8263,3,[2,3,3,3,3,3,17]⟩,
    ⟨8273,3,[2,2,2,2,11,47]⟩,
    ⟨8297,3,[2,2,2,17,61]⟩,
    ⟨8363,2,[2,37,113]⟩,
    ⟨8369,3,[2,2,2,2,523]⟩,
    ⟨8537,3,[2,2,2,11,97]⟩,
    ⟨8669,2,[2,2,11,197]⟩,
    ⟨8737,5,[2,2,2,2,2,3,7,13]⟩,
    ⟨8821,2,[2,2,3,3,5,7,7]⟩,
    ⟨8863,3,[2,3,7,211]⟩,
    ⟨8887,3,[2,3,1481]⟩,
    ⟨8893,5,[2,2,3,3,13,19]⟩,
    ⟨8929,11,[2,2,2,2,2,3,3,31]⟩,
    ⟨8933,2,[2,2,7,11,29]⟩,
    ⟨9257,3,[2,2,2,13,89]⟩,
    ⟨9277,5,[2,2,3,773]⟩,
    ⟨9349,2,[2,2,3,19,41]⟩,
    ⟨9397,2,[2,2,3,3,3,3,29]⟩,
    ⟨9463,3,[2,3,19,83]⟩,
    ⟨9547,2,[2,3,37,43]⟩,
    ⟨9677,2,[2,2,41,59]⟩,
    ⟨9769,13,[2,2,2,3,11,37]⟩,
    ⟨9907,2,[2,3,13,127]⟩,
    ⟨9929,3,[2,2,2,17,73]⟩,
    ⟨10069,2,[2,2,3,839]⟩,
    ⟨10133,2,[2,2,17,149]⟩,
    ⟨10159,3,[2,3,1693]⟩,
    ⟨10177,7,[2,2,2,2,2,2,3,53]⟩,
    ⟨10243,7,[2,3,3,569]⟩,
    ⟨10289,3,[2,2,2,2,643]⟩,
    ⟨10301,2,[2,2,5,5,103]⟩,
    ⟨10303,3,[2,3,17,101]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes5 (q:ℕ) (hq:q∈([10429,10477,10513,10589,10601,10687,10853,10993,11071,11093,11519,11633,11681,11923,12007,12113,12119,12197,12281,12289,12301,12641,12853,12899,12911,12923,13183,13291,13399,13553,13729,13807,13933,14009,14033,14207,14293,14557,14653,14737,14767,15193,15217,15307,15319,15661,15727,15901,15937,16927,16937,17137,17167,17191,17383,17789,17827,17977,18049,18097,18617,18701,18713,18787,19037,19181,19267,19333,19949,19993,20353,20611,20641,21149,21179,21433,21617,21817,21893,22013,22067,22129,22133,22447,22637,23039,23071,23321,23459,23509,23549,23669,24001,24281,24509,24631]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,71,73,79,83,97,101,103,107,137,179,191,193,211,229,307,311,317,397,421,443,461,503,557,607,653,727,757,769,821,877,1213,1291,1987,2339,2551,2621,2647,2713,2861,2897,2971,3049,4447,4759,4987,5503,5659,6449,7103]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨10429,7,[2,2,3,11,79]⟩,
    ⟨10477,2,[2,2,3,3,3,97]⟩,
    ⟨10513,7,[2,2,2,2,3,3,73]⟩,
    ⟨10589,2,[2,2,2647]⟩,
    ⟨10601,3,[2,2,2,5,5,53]⟩,
    ⟨10687,5,[2,3,13,137]⟩,
    ⟨10853,2,[2,2,2713]⟩,
    ⟨10993,7,[2,2,2,2,3,229]⟩,
    ⟨11071,3,[2,3,3,3,5,41]⟩,
    ⟨11093,2,[2,2,47,59]⟩,
    ⟨11519,7,[2,13,443]⟩,
    ⟨11633,3,[2,2,2,2,727]⟩,
    ⟨11681,3,[2,2,2,2,2,5,73]⟩,
    ⟨11923,5,[2,3,1987]⟩,
    ⟨12007,13,[2,3,3,23,29]⟩,
    ⟨12113,3,[2,2,2,2,757]⟩,
    ⟨12119,7,[2,73,83]⟩,
    ⟨12197,2,[2,2,3049]⟩,
    ⟨12281,3,[2,2,2,5,307]⟩,
    ⟨12289,11,[2,2,2,2,2,2,2,2,2,2,2,2,3]⟩,
    ⟨12301,2,[2,2,3,5,5,41]⟩,
    ⟨12641,3,[2,2,2,2,2,5,79]⟩,
    ⟨12853,5,[2,2,3,3,3,7,17]⟩,
    ⟨12899,2,[2,6449]⟩,
    ⟨12911,23,[2,5,1291]⟩,
    ⟨12923,2,[2,7,13,71]⟩,
    ⟨13183,3,[2,3,13,13,13]⟩,
    ⟨13291,2,[2,3,5,443]⟩,
    ⟨13399,3,[2,3,7,11,29]⟩,
    ⟨13553,3,[2,2,2,2,7,11,11]⟩,
    ⟨13729,23,[2,2,2,2,2,3,11,13]⟩,
    ⟨13807,5,[2,3,3,13,59]⟩,
    ⟨13933,2,[2,2,3,3,3,3,43]⟩,
    ⟨14009,3,[2,2,2,17,103]⟩,
    ⟨14033,3,[2,2,2,2,877]⟩,
    ⟨14207,5,[2,7103]⟩,
    ⟨14293,6,[2,2,3,3,397]⟩,
    ⟨14557,2,[2,2,3,1213]⟩,
    ⟨14653,2,[2,2,3,3,11,37]⟩,
    ⟨14737,10,[2,2,2,2,3,307]⟩,
    ⟨14767,3,[2,3,23,107]⟩,
    ⟨15193,5,[2,2,2,3,3,211]⟩,
    ⟨15217,10,[2,2,2,2,3,317]⟩,
    ⟨15307,3,[2,3,2551]⟩,
    ⟨15319,3,[2,3,3,23,37]⟩,
    ⟨15661,2,[2,2,3,3,3,5,29]⟩,
    ⟨15727,3,[2,3,2621]⟩,
    ⟨15901,10,[2,2,3,5,5,53]⟩,
    ⟨15937,7,[2,2,2,2,2,2,3,83]⟩,
    ⟨16927,6,[2,3,7,13,31]⟩,
    ⟨16937,3,[2,2,2,29,73]⟩,
    ⟨17137,5,[2,2,2,2,3,3,7,17]⟩,
    ⟨17167,3,[2,3,2861]⟩,
    ⟨17191,3,[2,3,3,5,191]⟩,
    ⟨17383,5,[2,3,2897]⟩,
    ⟨17789,2,[2,2,4447]⟩,
    ⟨17827,2,[2,3,2971]⟩,
    ⟨17977,5,[2,2,2,3,7,107]⟩,
    ⟨18049,13,[2,2,2,2,2,2,2,3,47]⟩,
    ⟨18097,5,[2,2,2,2,3,13,29]⟩,
    ⟨18617,3,[2,2,2,13,179]⟩,
    ⟨18701,2,[2,2,5,5,11,17]⟩,
    ⟨18713,3,[2,2,2,2339]⟩,
    ⟨18787,2,[2,3,31,101]⟩,
    ⟨19037,2,[2,2,4759]⟩,
    ⟨19181,2,[2,2,5,7,137]⟩,
    ⟨19267,3,[2,3,13,13,19]⟩,
    ⟨19333,2,[2,2,3,3,3,179]⟩,
    ⟨19949,2,[2,2,4987]⟩,
    ⟨19993,10,[2,2,2,3,7,7,17]⟩,
    ⟨20353,5,[2,2,2,2,2,2,2,3,53]⟩,
    ⟨20611,2,[2,3,3,5,229]⟩,
    ⟨20641,7,[2,2,2,2,2,3,5,43]⟩,
    ⟨21149,3,[2,2,17,311]⟩,
    ⟨21179,2,[2,10589]⟩,
    ⟨21433,5,[2,2,2,3,19,47]⟩,
    ⟨21617,3,[2,2,2,2,7,193]⟩,
    ⟨21817,7,[2,2,2,3,3,3,101]⟩,
    ⟨21893,2,[2,2,13,421]⟩,
    ⟨22013,2,[2,2,5503]⟩,
    ⟨22067,2,[2,11,17,59]⟩,
    ⟨22129,19,[2,2,2,2,3,461]⟩,
    ⟨22133,2,[2,2,11,503]⟩,
    ⟨22447,3,[2,3,3,29,43]⟩,
    ⟨22637,2,[2,2,5659]⟩,
    ⟨23039,7,[2,11519]⟩,
    ⟨23071,3,[2,3,5,769]⟩,
    ⟨23321,3,[2,2,2,5,11,53]⟩,
    ⟨23459,2,[2,37,317]⟩,
    ⟨23509,2,[2,2,3,3,653]⟩,
    ⟨23549,2,[2,2,7,29,29]⟩,
    ⟨23669,2,[2,2,61,97]⟩,
    ⟨24001,14,[2,2,2,2,2,2,3,5,5,5]⟩,
    ⟨24281,3,[2,2,2,5,607]⟩,
    ⟨24509,2,[2,2,11,557]⟩,
    ⟨24631,3,[2,3,5,821]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes6 (q:ℕ) (hq:q∈([24889,25073,25087,25447,25609,25621,25703,25759,25799,25841,26407,26497,26539,26641,26959,27043,27061,27107,27809,27943,27953,28181,28201,28219,28387,28403,28901,28961,30139,30169,30187,30269,30271,30389,30649,30881,31123,31193,31721,31771,31957,32063,32561,32749,33053,33641,33769,34123,34301,35521,37087,37217,37589,37879,38039,38189,38561,38653,38833,39113,39239,42193,42689,42953,43019,43973,44641,44729,45817,46471,46829,47129,47287,48989,52517,53113,53231,53927,54949,56909,57853,58613,60107,62801,63103,63367,65089,65929,67349,68261,71387,71549,71909,73141,75149,77069]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,79,83,97,107,113,137,149,157,163,179,181,193,241,293,331,347,353,419,457,509,557,577,691,733,809,853,883,1009,1163,1277,1291,1409,1549,1567,1607,1747,2213,2663,2729,3221,3413,4241,4423,4493,4507,4657,4703,4889,5023,5099,5323,5591,8263,9397,9547,10993,12899,13553,14653,17977,18787,19267]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨24889,11,[2,2,2,3,17,61]⟩,
    ⟨25073,3,[2,2,2,2,1567]⟩,
    ⟨25087,3,[2,3,37,113]⟩,
    ⟨25447,3,[2,3,4241]⟩,
    ⟨25609,7,[2,2,2,3,11,97]⟩,
    ⟨25621,10,[2,2,3,5,7,61]⟩,
    ⟨25703,5,[2,71,181]⟩,
    ⟨25759,3,[2,3,3,3,3,3,53]⟩,
    ⟨25799,7,[2,12899]⟩,
    ⟨25841,3,[2,2,2,2,5,17,19]⟩,
    ⟨26407,5,[2,3,3,3,3,163]⟩,
    ⟨26497,5,[2,2,2,2,2,2,2,3,3,23]⟩,
    ⟨26539,2,[2,3,4423]⟩,
    ⟨26641,7,[2,2,2,2,3,3,5,37]⟩,
    ⟨26959,6,[2,3,4493]⟩,
    ⟨27043,2,[2,3,4507]⟩,
    ⟨27061,2,[2,2,3,5,11,41]⟩,
    ⟨27107,2,[2,13553]⟩,
    ⟨27809,3,[2,2,2,2,2,11,79]⟩,
    ⟨27943,5,[2,3,4657]⟩,
    ⟨27953,3,[2,2,2,2,1747]⟩,
    ⟨28181,2,[2,2,5,1409]⟩,
    ⟨28201,11,[2,2,2,3,5,5,47]⟩,
    ⟨28219,3,[2,3,4703]⟩,
    ⟨28387,2,[2,3,3,19,83]⟩,
    ⟨28403,5,[2,11,1291]⟩,
    ⟨28901,3,[2,2,5,5,17,17]⟩,
    ⟨28961,3,[2,2,2,2,2,5,181]⟩,
    ⟨30139,2,[2,3,5023]⟩,
    ⟨30169,7,[2,2,2,3,3,419]⟩,
    ⟨30187,5,[2,3,3,3,13,43]⟩,
    ⟨30269,3,[2,2,7,23,47]⟩,
    ⟨30271,3,[2,3,5,1009]⟩,
    ⟨30389,2,[2,2,71,107]⟩,
    ⟨30649,7,[2,2,2,3,1277]⟩,
    ⟨30881,3,[2,2,2,2,2,5,193]⟩,
    ⟨31123,3,[2,3,3,7,13,19]⟩,
    ⟨31193,5,[2,2,2,7,557]⟩,
    ⟨31721,11,[2,2,2,5,13,61]⟩,
    ⟨31771,10,[2,3,3,5,353]⟩,
    ⟨31957,2,[2,2,3,2663]⟩,
    ⟨32063,5,[2,17,23,41]⟩,
    ⟨32561,6,[2,2,2,2,5,11,37]⟩,
    ⟨32749,2,[2,2,3,2729]⟩,
    ⟨33053,2,[2,2,8263]⟩,
    ⟨33641,3,[2,2,2,5,29,29]⟩,
    ⟨33769,11,[2,2,2,3,3,7,67]⟩,
    ⟨34123,2,[2,3,11,11,47]⟩,
    ⟨34301,3,[2,2,5,5,7,7,7]⟩,
    ⟨35521,7,[2,2,2,2,2,2,3,5,37]⟩,
    ⟨37087,3,[2,3,7,883]⟩,
    ⟨37217,3,[2,2,2,2,2,1163]⟩,
    ⟨37589,2,[2,2,9397]⟩,
    ⟨37879,7,[2,3,59,107]⟩,
    ⟨38039,7,[2,7,11,13,19]⟩,
    ⟨38189,2,[2,2,9547]⟩,
    ⟨38561,3,[2,2,2,2,2,5,241]⟩,
    ⟨38653,2,[2,2,3,3221]⟩,
    ⟨38833,5,[2,2,2,2,3,809]⟩,
    ⟨39113,3,[2,2,2,4889]⟩,
    ⟨39239,7,[2,23,853]⟩,
    ⟨42193,15,[2,2,2,2,3,3,293]⟩,
    ⟨42689,3,[2,2,2,2,2,2,23,29]⟩,
    ⟨42953,3,[2,2,2,7,13,59]⟩,
    ⟨43019,2,[2,137,157]⟩,
    ⟨43973,2,[2,2,10993]⟩,
    ⟨44641,19,[2,2,2,2,2,3,3,5,31]⟩,
    ⟨44729,3,[2,2,2,5591]⟩,
    ⟨45817,5,[2,2,2,3,23,83]⟩,
    ⟨46471,3,[2,3,5,1549]⟩,
    ⟨46829,2,[2,2,23,509]⟩,
    ⟨47129,3,[2,2,2,43,137]⟩,
    ⟨47287,5,[2,3,3,37,71]⟩,
    ⟨48989,2,[2,2,37,331]⟩,
    ⟨52517,2,[2,2,19,691]⟩,
    ⟨53113,5,[2,2,2,3,2213]⟩,
    ⟨53231,23,[2,5,5323]⟩,
    ⟨53927,5,[2,59,457]⟩,
    ⟨54949,2,[2,2,3,19,241]⟩,
    ⟨56909,2,[2,2,41,347]⟩,
    ⟨57853,5,[2,2,3,3,1607]⟩,
    ⟨58613,2,[2,2,14653]⟩,
    ⟨60107,2,[2,41,733]⟩,
    ⟨62801,3,[2,2,2,2,5,5,157]⟩,
    ⟨63103,3,[2,3,13,809]⟩,
    ⟨63367,3,[2,3,59,179]⟩,
    ⟨65089,7,[2,2,2,2,2,2,3,3,113]⟩,
    ⟨65929,7,[2,2,2,3,41,67]⟩,
    ⟨67349,2,[2,2,113,149]⟩,
    ⟨68261,2,[2,2,5,3413]⟩,
    ⟨71387,2,[2,7,5099]⟩,
    ⟨71549,2,[2,2,31,577]⟩,
    ⟨71909,2,[2,2,17977]⟩,
    ⟨73141,7,[2,2,3,5,23,53]⟩,
    ⟨75149,2,[2,2,18787]⟩,
    ⟨77069,2,[2,2,19267]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes7 (q:ℕ) (hq:q∈([77477,79973,80737,81157,83257,85201,85733,90373,90617,91121,91159,91369,92569,94573,94961,96953,97241,98981,103573,106357,108529,114901,119069,121171,123653,124121,134683,136523,136751,139729,142189,144757,151561,152531,152777,153733,155609,157103,158189,161059,163337,169823,176537,191119,203653,216661,219707,235793,238361,240997,244003,253159,266677,278827,294949,297421,311371,318181,323789,331651,337217,338773,344153,351077,362903,365933,372149,380203,387781,405857,414413,430277,440911,460087,499157,565549,572053,600241,603689,610429,613181,631931,642373,678637,690509,727459,744701,785779,791489,827227,866933,890501,972029,976013,1018949,1057753]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,79,83,97,101,103,107,109,113,127,137,149,151,157,193,199,241,263,269,271,281,313,331,353,367,383,421,431,443,461,479,547,557,577,601,677,1153,1187,1201,1279,1327,1579,1627,1867,2179,2693,2731,2767,2969,3469,3697,4021,4861,4957,5303,5657,5927,6763,6971,8863,12119,13291,14737,15193,15319,17827,19993,21433,22067,22447,42193,43019,46471,47129,63367,68261]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨77477,2,[2,2,7,2767]⟩,
    ⟨79973,2,[2,2,19993]⟩,
    ⟨80737,7,[2,2,2,2,2,3,29,29]⟩,
    ⟨81157,6,[2,2,3,6763]⟩,
    ⟨83257,5,[2,2,2,3,3469]⟩,
    ⟨85201,22,[2,2,2,2,3,5,5,71]⟩,
    ⟨85733,2,[2,2,21433]⟩,
    ⟨90373,5,[2,2,3,17,443]⟩,
    ⟨90617,3,[2,2,2,47,241]⟩,
    ⟨91121,6,[2,2,2,2,5,17,67]⟩,
    ⟨91159,6,[2,3,15193]⟩,
    ⟨91369,7,[2,2,2,3,3,3,3,3,47]⟩,
    ⟨92569,31,[2,2,2,3,7,19,29]⟩,
    ⟨94573,2,[2,2,3,3,37,71]⟩,
    ⟨94961,3,[2,2,2,2,5,1187]⟩,
    ⟨96953,3,[2,2,2,12119]⟩,
    ⟨97241,3,[2,2,2,5,11,13,17]⟩,
    ⟨98981,3,[2,2,5,7,7,101]⟩,
    ⟨103573,5,[2,2,3,3,3,7,137]⟩,
    ⟨106357,2,[2,2,3,8863]⟩,
    ⟨108529,23,[2,2,2,2,3,7,17,19]⟩,
    ⟨114901,11,[2,2,3,5,5,383]⟩,
    ⟨119069,3,[2,2,17,17,103]⟩,
    ⟨121171,7,[2,3,5,7,577]⟩,
    ⟨123653,2,[2,2,19,1627]⟩,
    ⟨124121,3,[2,2,2,5,29,107]⟩,
    ⟨134683,5,[2,3,22447]⟩,
    ⟨136523,2,[2,68261]⟩,
    ⟨136751,31,[2,5,5,5,547]⟩,
    ⟨139729,13,[2,2,2,2,3,41,71]⟩,
    ⟨142189,2,[2,2,3,17,17,41]⟩,
    ⟨144757,2,[2,2,3,3,4021]⟩,
    ⟨151561,13,[2,2,2,3,3,5,421]⟩,
    ⟨152531,2,[2,5,7,2179]⟩,
    ⟨152777,3,[2,2,2,13,13,113]⟩,
    ⟨153733,2,[2,2,3,23,557]⟩,
    ⟨155609,6,[2,2,2,53,367]⟩,
    ⟨157103,5,[2,11,37,193]⟩,
    ⟨158189,2,[2,2,71,557]⟩,
    ⟨161059,10,[2,3,17,1579]⟩,
    ⟨163337,3,[2,2,2,17,1201]⟩,
    ⟨169823,5,[2,19,41,109]⟩,
    ⟨176537,3,[2,2,2,22067]⟩,
    ⟨191119,6,[2,3,53,601]⟩,
    ⟨203653,11,[2,2,3,3,5657]⟩,
    ⟨216661,2,[2,2,3,5,23,157]⟩,
    ⟨219707,2,[2,37,2969]⟩,
    ⟨235793,3,[2,2,2,2,14737]⟩,
    ⟨238361,3,[2,2,2,5,59,101]⟩,
    ⟨240997,5,[2,2,3,7,19,151]⟩,
    ⟨244003,3,[2,3,11,3697]⟩,
    ⟨253159,3,[2,3,42193]⟩,
    ⟨266677,5,[2,2,3,71,313]⟩,
    ⟨278827,2,[2,3,46471]⟩,
    ⟨294949,2,[2,2,3,3,3,2731]⟩,
    ⟨297421,2,[2,2,3,5,4957]⟩,
    ⟨311371,2,[2,3,5,97,107]⟩,
    ⟨318181,2,[2,2,3,5,5303]⟩,
    ⟨323789,2,[2,2,61,1327]⟩,
    ⟨331651,11,[2,3,3,5,5,11,67]⟩,
    ⟨337217,3,[2,2,2,2,2,2,11,479]⟩,
    ⟨338773,2,[2,2,3,7,37,109]⟩,
    ⟨344153,3,[2,2,2,43019]⟩,
    ⟨351077,2,[2,2,11,79,101]⟩,
    ⟨362903,5,[2,421,431]⟩,
    ⟨365933,2,[2,2,7,7,1867]⟩,
    ⟨372149,2,[2,2,7,13291]⟩,
    ⟨380203,2,[2,3,63367]⟩,
    ⟨387781,2,[2,2,3,5,23,281]⟩,
    ⟨405857,5,[2,2,2,2,2,11,1153]⟩,
    ⟨414413,2,[2,2,313,331]⟩,
    ⟨430277,5,[2,2,7,11,11,127]⟩,
    ⟨440911,6,[2,3,3,3,5,23,71]⟩,
    ⟨460087,3,[2,3,11,6971]⟩,
    ⟨499157,2,[2,2,7,17827]⟩,
    ⟨565549,6,[2,2,3,47129]⟩,
    ⟨572053,2,[2,2,3,13,19,193]⟩,
    ⟨600241,26,[2,2,2,2,3,5,41,61]⟩,
    ⟨603689,3,[2,2,2,59,1279]⟩,
    ⟨610429,2,[2,2,3,7,13,13,43]⟩,
    ⟨613181,2,[2,2,5,23,31,43]⟩,
    ⟨631931,2,[2,5,13,4861]⟩,
    ⟨642373,2,[2,2,3,199,269]⟩,
    ⟨678637,2,[2,2,3,3,7,2693]⟩,
    ⟨690509,3,[2,2,7,7,13,271]⟩,
    ⟨727459,2,[2,3,263,461]⟩,
    ⟨744701,2,[2,2,5,5,11,677]⟩,
    ⟨785779,2,[2,3,7,53,353]⟩,
    ⟨791489,3,[2,2,2,2,2,2,83,149]⟩,
    ⟨827227,3,[2,3,3,3,15319]⟩,
    ⟨866933,2,[2,2,11,17,19,61]⟩,
    ⟨890501,2,[2,2,5,5,5,13,137]⟩,
    ⟨972029,2,[2,2,41,5927]⟩,
    ⟨976013,2,[2,2,244003]⟩,
    ⟨1018949,2,[2,2,7,151,241]⟩,
    ⟨1057753,5,[2,2,2,3,3,3,59,83]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes8 (q:ℕ) (hq:q∈([1088851,1105963,1179797,1201691,1224053,1293011,1315231,1326673,1369393,1397989,1423417,1447153,1454053,1457059,1477501,1479773,1480397,1518133,1541381,1596121,1650109,1651033,1672963,1685521,1717591,1733231,1737049,1771489,1804273,1804961,1828117,1831381,1841713,1865161,1872553,1906889,1907473,1937197,1978117,2012237,2034761,2046631,2064919,2131141,2138527,2146993,2167717,2187817,2192857,2201761,2432293,2463077,2550181,2555089,2602273,2761597,2980297,3013357,3143117,3156481,3221437,3300217,3412301,3499589,3720121,3796537,3829229,3874393,3927761,4034699,4059637,4065661,4136179,4202641,4220137,4413337,4738609,5491117,6024833,6217261,6495889,6612401,6705859,7072007,7219843,7244269,7312469,7588297,7658459,7699333,8011007,8083129,8089789,8092177,8225761,8327233]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,97,103,113,127,131,137,139,151,157,173,193,197,199,211,227,233,271,283,349,353,373,389,397,433,449,461,467,491,499,523,587,607,691,727,811,857,997,1069,1163,1289,1559,1567,1663,1693,1871,1993,2237,2341,2423,2971,3229,4013,4201,5923,6151,6263,6761,6983,7529,8179,8887,9257,10289,11923,16927,17137,17167,17191,19333,23549,27107,33769,34123,37589,38039,38833,44729,53231,58613,77069,91159,91369,121171,152531,158189,238361,278827,294949,344153,603689,785779]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨1088851,7,[2,3,5,5,7,17,61]⟩,
    ⟨1105963,3,[2,3,11,13,1289]⟩,
    ⟨1179797,2,[2,2,294949]⟩,
    ⟨1201691,6,[2,5,7,17167]⟩,
    ⟨1224053,2,[2,2,103,2971]⟩,
    ⟨1293011,6,[2,5,31,43,97]⟩,
    ⟨1315231,6,[2,3,5,7,6263]⟩,
    ⟨1326673,7,[2,2,2,2,3,3,3,37,83]⟩,
    ⟨1369393,5,[2,2,2,2,3,47,607]⟩,
    ⟨1397989,2,[2,2,3,3,38833]⟩,
    ⟨1423417,11,[2,2,2,3,127,467]⟩,
    ⟨1447153,5,[2,2,2,2,3,7,59,73]⟩,
    ⟨1454053,2,[2,2,3,121171]⟩,
    ⟨1457059,7,[2,3,41,5923]⟩,
    ⟨1477501,6,[2,2,3,5,5,5,5,197]⟩,
    ⟨1479773,2,[2,2,7,41,1289]⟩,
    ⟨1480397,2,[2,2,53,6983]⟩,
    ⟨1518133,2,[2,2,3,7,11,31,53]⟩,
    ⟨1541381,2,[2,2,5,77069]⟩,
    ⟨1596121,11,[2,2,2,3,5,47,283]⟩,
    ⟨1650109,2,[2,2,3,199,691]⟩,
    ⟨1651033,7,[2,2,2,3,3,23,997]⟩,
    ⟨1672963,2,[2,3,278827]⟩,
    ⟨1685521,7,[2,2,2,2,3,3,5,2341]⟩,
    ⟨1717591,6,[2,3,5,7,8179]⟩,
    ⟨1733231,11,[2,5,353,491]⟩,
    ⟨1737049,7,[2,2,2,3,157,461]⟩,
    ⟨1771489,7,[2,2,2,2,2,3,3,6151]⟩,
    ⟨1804273,5,[2,2,2,2,3,37589]⟩,
    ⟨1804961,3,[2,2,2,2,2,5,29,389]⟩,
    ⟨1828117,5,[2,2,3,3,3,16927]⟩,
    ⟨1831381,2,[2,2,3,5,131,233]⟩,
    ⟨1841713,7,[2,2,2,2,3,17,37,61]⟩,
    ⟨1865161,29,[2,2,2,3,3,3,5,11,157]⟩,
    ⟨1872553,5,[2,2,2,3,11,41,173]⟩,
    ⟨1906889,3,[2,2,2,238361]⟩,
    ⟨1907473,5,[2,2,2,2,3,7,7,811]⟩,
    ⟨1937197,2,[2,2,3,3,3,3,3,1993]⟩,
    ⟨1978117,2,[2,2,3,7,23549]⟩,
    ⟨2012237,2,[2,2,587,857]⟩,
    ⟨2034761,6,[2,2,2,5,7,13,13,43]⟩,
    ⟨2046631,12,[2,3,5,17,4013]⟩,
    ⟨2064919,15,[2,3,344153]⟩,
    ⟨2131141,10,[2,2,3,5,11,3229]⟩,
    ⟨2138527,3,[2,3,3,13,13,19,37]⟩,
    ⟨2146993,5,[2,2,2,2,3,44729]⟩,
    ⟨2167717,6,[2,2,3,43,4201]⟩,
    ⟨2187817,10,[2,2,2,3,91159]⟩,
    ⟨2192857,15,[2,2,2,3,91369]⟩,
    ⟨2201761,17,[2,2,2,2,2,3,3,5,11,139]⟩,
    ⟨2432293,2,[2,2,3,17,11923]⟩,
    ⟨2463077,2,[2,2,7,11,11,727]⟩,
    ⟨2550181,10,[2,2,3,5,19,2237]⟩,
    ⟨2555089,14,[2,2,2,2,3,53231]⟩,
    ⟨2602273,5,[2,2,2,2,2,3,27107]⟩,
    ⟨2761597,5,[2,2,3,3,41,1871]⟩,
    ⟨2980297,5,[2,2,2,3,3,11,53,71]⟩,
    ⟨3013357,2,[2,2,3,151,1663]⟩,
    ⟨3143117,2,[2,2,785779]⟩,
    ⟨3156481,7,[2,2,2,2,2,2,2,2,2,3,3,5,137]⟩,
    ⟨3221437,6,[2,2,3,29,9257]⟩,
    ⟨3300217,5,[2,2,2,3,199,691]⟩,
    ⟨3412301,2,[2,2,5,5,34123]⟩,
    ⟨3499589,2,[2,2,23,38039]⟩,
    ⟨3720121,13,[2,2,2,3,5,29,1069]⟩,
    ⟨3796537,5,[2,2,2,3,158189]⟩,
    ⟨3829229,2,[2,2,13,211,349]⟩,
    ⟨3874393,5,[2,2,2,3,3,3,3,3,1993]⟩,
    ⟨3927761,3,[2,2,2,2,5,29,1693]⟩,
    ⟨4034699,2,[2,227,8887]⟩,
    ⟨4059637,5,[2,2,3,7,31,1559]⟩,
    ⟨4065661,2,[2,2,3,3,3,5,7529]⟩,
    ⟨4136179,10,[2,3,67,10289]⟩,
    ⟨4202641,19,[2,2,2,2,3,3,5,13,449]⟩,
    ⟨4220137,5,[2,2,2,3,3,58613]⟩,
    ⟨4413337,5,[2,2,2,3,17,29,373]⟩,
    ⟨4738609,11,[2,2,2,2,3,3,3,7,1567]⟩,
    ⟨5491117,2,[2,2,3,3,152531]⟩,
    ⟨6024833,3,[2,2,2,2,2,2,2,11,11,389]⟩,
    ⟨6217261,6,[2,2,3,5,7,113,131]⟩,
    ⟨6495889,23,[2,2,2,2,3,7,19333]⟩,
    ⟨6612401,3,[2,2,2,2,5,5,61,271]⟩,
    ⟨6705859,2,[2,3,31,31,1163]⟩,
    ⟨7072007,5,[2,523,6761]⟩,
    ⟨7219843,3,[2,3,7,397,433]⟩,
    ⟨7244269,11,[2,2,3,603689]⟩,
    ⟨7312469,2,[2,2,1828117]⟩,
    ⟨7588297,7,[2,2,2,3,3,3,19,43,43]⟩,
    ⟨7658459,2,[2,3829229]⟩,
    ⟨7699333,5,[2,2,3,19,33769]⟩,
    ⟨8011007,5,[2,233,17191]⟩,
    ⟨8083129,7,[2,2,2,3,139,2423]⟩,
    ⟨8089789,13,[2,2,3,7,193,499]⟩,
    ⟨8092177,10,[2,2,2,2,3,19,19,467]⟩,
    ⟨8225761,7,[2,2,2,2,2,3,5,17137]⟩,
    ⟨8327233,10,[2,2,2,2,2,2,3,3,3,61,79]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes9 (q:ℕ) (hq:q∈([8783629,8819737,8936413,8991757,9294793,9497869,9909001,10279729,10280089,10516777,10533703,11394241,11397037,11496841,11876789,11939437,12137617,13018081,13225717,13760569,13766593,13766881,13815661,13853069,15321127,15338737,15416953,15620443,15833161,16303009,17845969,18995929,19751803,20075557,20355617,20798209,21070657,21294517,21414313,21762649,22002217,22456117,22782037,23727337,24009581,24349561,24947089,26102173,26368609,27005021,28093321,28181977,28796717,30278803,31422089,35229421,35478853,36539281,37680317,40194361,40695049,40993709,42937441,47740129,48066043,49134419,49237301,50408153,51801949,52708529,53375017,53886733,56087693,61267673,62481773,62928493,63370357,67846613,68368049,72238073,73749097,74345017,76990657,79007213,82464953,83272331,83740673,84938521,85169521,85781737,94519681,94770397,96832777,98268839,99760117,104408693]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,53,59,61,67,71,73,79,83,101,103,113,127,131,149,151,157,173,193,197,199,223,233,257,307,311,313,317,347,359,367,383,389,421,439,467,509,521,523,541,557,593,643,653,733,811,967,977,983,1021,1069,1319,1409,1583,1693,1721,1901,2269,2377,2591,2671,2719,2879,3229,3593,4079,5483,5987,6151,6323,6997,10243,10301,12119,15217,17383,21617,23039,24001,27043,31123,37217,37879,38561,39239,53113,53927,60107,62801,71387,71909,83257,134683,155609,169823,191119,253159,297421,311371,331651,610429,642373,744701,791489,1293011,1672963,3927761,4034699,7658459,8011007,8327233]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨8783629,11,[2,2,3,7,17,6151]⟩,
    ⟨8819737,5,[2,2,2,3,17,21617]⟩,
    ⟨8936413,2,[2,2,3,744701]⟩,
    ⟨8991757,2,[2,2,3,3,3,83257]⟩,
    ⟨9294793,5,[2,2,2,3,13,31,31,31]⟩,
    ⟨9497869,2,[2,2,3,791489]⟩,
    ⟨9909001,13,[2,2,2,3,3,3,5,5,5,367]⟩,
    ⟨10279729,7,[2,2,2,2,3,3,71387]⟩,
    ⟨10280089,31,[2,2,2,3,3,3,7,13,523]⟩,
    ⟨10516777,10,[2,2,2,3,311,1409]⟩,
    ⟨10533703,3,[2,3,71,79,313]⟩,
    ⟨11394241,7,[2,2,2,2,2,2,3,5,11,13,83]⟩,
    ⟨11397037,2,[2,2,3,7,19,37,193]⟩,
    ⟨11496841,7,[2,2,2,3,5,149,643]⟩,
    ⟨11876789,2,[2,2,7,11,38561]⟩,
    ⟨11939437,6,[2,2,3,3,331651]⟩,
    ⟨12137617,10,[2,2,2,2,3,3,31,2719]⟩,
    ⟨13018081,13,[2,2,2,2,2,3,5,37,733]⟩,
    ⟨13225717,6,[2,2,3,3,7,31,1693]⟩,
    ⟨13760569,29,[2,2,2,3,3,191119]⟩,
    ⟨13766593,10,[2,2,2,2,2,2,3,7,10243]⟩,
    ⟨13766881,11,[2,2,2,2,2,3,5,23,29,43]⟩,
    ⟨13815661,6,[2,2,3,5,19,12119]⟩,
    ⟨13853069,2,[2,2,29,307,389]⟩,
    ⟨15321127,3,[2,3,41,61,1021]⟩,
    ⟨15338737,5,[2,2,2,2,3,3,7,15217]⟩,
    ⟨15416953,5,[2,2,2,3,642373]⟩,
    ⟨15620443,3,[2,3,113,23039]⟩,
    ⟨15833161,13,[2,2,2,3,3,5,7,61,103]⟩,
    ⟨16303009,11,[2,2,2,2,2,3,169823]⟩,
    ⟨17845969,13,[2,2,2,2,3,7,53113]⟩,
    ⟨18995929,11,[2,2,2,3,7,7,29,557]⟩,
    ⟨19751803,2,[2,3,7,7,23,23,127]⟩,
    ⟨20075557,5,[2,2,3,1672963]⟩,
    ⟨20355617,3,[2,2,2,2,2,197,3229]⟩,
    ⟨20798209,7,[2,2,2,2,2,2,2,2,3,3,3,3,17,59]⟩,
    ⟨21070657,5,[2,2,2,2,2,2,3,3,157,233]⟩,
    ⟨21294517,2,[2,2,3,19,59,1583]⟩,
    ⟨21414313,5,[2,2,2,3,3,297421]⟩,
    ⟨21762649,7,[2,2,2,3,3,3,53,1901]⟩,
    ⟨22002217,10,[2,2,2,3,17,53927]⟩,
    ⟨22456117,2,[2,2,3,3,3,3,3,3,3,17,151]⟩,
    ⟨22782037,2,[2,2,3,61,31123]⟩,
    ⟨23727337,5,[2,2,2,3,29,73,467]⟩,
    ⟨24009581,3,[2,2,5,7,317,541]⟩,
    ⟨24349561,7,[2,2,2,3,5,29,6997]⟩,
    ⟨24947089,17,[2,2,2,2,3,23,59,383]⟩,
    ⟨26102173,2,[2,2,3,73,83,359]⟩,
    ⟨26368609,26,[2,2,2,2,2,3,7,39239]⟩,
    ⟨27005021,2,[2,2,5,7,67,2879]⟩,
    ⟨28093321,17,[2,2,2,3,3,5,73,1069]⟩,
    ⟨28181977,7,[2,2,2,3,31,37879]⟩,
    ⟨28796717,2,[2,2,13,101,5483]⟩,
    ⟨30278803,2,[2,3,17,37,71,113]⟩,
    ⟨31422089,3,[2,2,2,3927761]⟩,
    ⟨35229421,11,[2,2,3,3,5,19,10301]⟩,
    ⟨35478853,5,[2,2,3,19,155609]⟩,
    ⟨36539281,31,[2,2,2,2,3,3,5,19,2671]⟩,
    ⟨37680317,2,[2,2,131,71909]⟩,
    ⟨40194361,19,[2,2,2,3,3,3,5,37217]⟩,
    ⟨40695049,11,[2,2,2,3,3,3,3,62801]⟩,
    ⟨40993709,2,[2,2,7,61,24001]⟩,
    ⟨42937441,17,[2,2,2,2,2,3,5,7,13,983]⟩,
    ⟨47740129,7,[2,2,2,2,2,3,509,977]⟩,
    ⟨48066043,2,[2,3,8011007]⟩,
    ⟨49134419,2,[2,19,1293011]⟩,
    ⟨49237301,2,[2,2,5,5,7,31,2269]⟩,
    ⟨50408153,3,[2,2,2,233,27043]⟩,
    ⟨51801949,10,[2,2,3,3,11,257,509]⟩,
    ⟨52708529,3,[2,2,2,2,521,6323]⟩,
    ⟨53375017,7,[2,2,2,3,37,60107]⟩,
    ⟨53886733,2,[2,2,3,101,173,257]⟩,
    ⟨56087693,2,[2,2,17,347,2377]⟩,
    ⟨61267673,3,[2,2,2,7658459]⟩,
    ⟨62481773,2,[2,2,15620443]⟩,
    ⟨62928493,5,[2,2,3,11,17,29,967]⟩,
    ⟨63370357,2,[2,2,3,7,17,199,223]⟩,
    ⟨67846613,2,[2,2,67,253159]⟩,
    ⟨68368049,3,[2,2,2,2,7,610429]⟩,
    ⟨72238073,3,[2,2,2,29,311371]⟩,
    ⟨73749097,5,[2,2,2,3,3,3,421,811]⟩,
    ⟨74345017,5,[2,2,2,3,23,134683]⟩,
    ⟨76990657,5,[2,2,2,2,2,2,3,233,1721]⟩,
    ⟨79007213,2,[2,2,19751803]⟩,
    ⟨82464953,3,[2,2,2,593,17383]⟩,
    ⟨83272331,2,[2,5,8327233]⟩,
    ⟨83740673,3,[2,2,2,2,2,2,2,2,2,2,2,31,1319]⟩,
    ⟨84938521,13,[2,2,2,3,5,197,3593]⟩,
    ⟨85169521,7,[2,2,2,2,3,3,5,29,4079]⟩,
    ⟨85781737,5,[2,2,2,3,3,199,5987]⟩,
    ⟨94519681,31,[2,2,2,2,2,2,2,3,5,19,2591]⟩,
    ⟨94770397,2,[2,2,3,3,7,23,83,197]⟩,
    ⟨96832777,7,[2,2,2,3,4034699]⟩,
    ⟨98268839,7,[2,49134419]⟩,
    ⟨99760117,2,[2,2,3,29,439,653]⟩,
    ⟨104408693,2,[2,2,26102173]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes10 (q:ℕ) (hq:q∈([113658397,118979737,121115213,125007121,128311621,136442797,142364023,145449481,148328473,150288553,150382129,153211271,166544663,179160169,193837673,195480553,195881929,202347029,208821581,212344897,221059829,234721609,241306913,246641357,251472161,251773133,264834161,265400129,265400713,285722321,302313029,317836613,327447173,341955953,343327729,360924593,360996689,361736521,364489913,364973057,383225569,384610829,389163869,398198861,410981449,411175913,418130357,423965281,436676329,454501153,465558817,487156441,492906181,503418697,513457201,573642721,576811681,645983593,654814561,666178651,699460477,699671107,718356127,762255553,821380981,832360801,852060481,906145021,909127441,912029341,920247901,942257461,957425041,970597741,972180757,987856801,1049782021,1051227097,1059336643,1064495941,1100696281,1110944113,1146123817,1213323061,1321620577,1335979741,1389224761,1398920953,1401554257,1415458753,1419432481,1424765581,1427970241,1455355201,1460296393,1482881233]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,79,83,101,103,107,109,127,131,139,149,157,167,173,179,181,191,193,227,229,251,257,271,277,281,283,307,367,379,397,409,439,443,457,463,547,571,599,613,617,631,709,733,739,751,769,821,829,863,887,1049,1069,1091,1103,1129,1289,1307,1447,1459,1567,1693,1723,1759,2137,2203,2311,2351,2749,2819,2861,2969,3119,3209,3559,4153,4271,4789,5503,5573,5741,6037,7537,7547,10133,10853,12113,12911,12923,13183,14009,18097,20641,23071,23459,24631,25087,26641,31193,32063,44641,56909,75149,90617,97241,136523,151561,157103,163337,240997,362903,631931,678637,727459,1105963,1201691,1480397,1717591,1906889,2138527,4059637,4413337,13766881,15321127,23727337,27005021,30278803,83272331]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨113658397,2,[2,2,3,17,41,107,127]⟩,
    ⟨118979737,10,[2,2,2,3,17,23,31,409]⟩,
    ⟨121115213,2,[2,2,30278803]⟩,
    ⟨125007121,23,[2,2,2,2,3,3,5,7,17,1459]⟩,
    ⟨128311621,2,[2,2,3,5,2138527]⟩,
    ⟨136442797,2,[2,2,3,7,29,79,709]⟩,
    ⟨142364023,3,[2,3,23727337]⟩,
    ⟨145449481,13,[2,2,2,3,5,11,251,439]⟩,
    ⟨148328473,5,[2,2,2,3,23,379,709]⟩,
    ⟨150288553,10,[2,2,2,3,3,149,14009]⟩,
    ⟨150382129,17,[2,2,2,2,3,13,240997]⟩,
    ⟨153211271,11,[2,5,15321127]⟩,
    ⟨166544663,5,[2,83272331]⟩,
    ⟨179160169,13,[2,2,2,3,11,678637]⟩,
    ⟨193837673,3,[2,2,2,7,17,37,5503]⟩,
    ⟨195480553,5,[2,2,2,3,17,283,1693]⟩,
    ⟨195881929,14,[2,2,2,3,11,41,18097]⟩,
    ⟨202347029,2,[2,2,13,83,173,271]⟩,
    ⟨208821581,3,[2,2,5,11,31,67,457]⟩,
    ⟨212344897,10,[2,2,2,2,2,2,3,1105963]⟩,
    ⟨221059829,2,[2,2,11,2137,2351]⟩,
    ⟨234721609,13,[2,2,2,3,11,11,131,617]⟩,
    ⟨241306913,5,[2,2,2,2,2,7,11,11,29,307]⟩,
    ⟨246641357,2,[2,2,13,19,191,1307]⟩,
    ⟨251472161,6,[2,2,2,2,2,5,17,59,1567]⟩,
    ⟨251773133,2,[2,2,13,193,25087]⟩,
    ⟨264834161,3,[2,2,2,2,5,17,19,37,277]⟩,
    ⟨265400129,3,[2,2,2,2,2,2,7,23,43,599]⟩,
    ⟨265400713,10,[2,2,2,3,3,3,3,3,136523]⟩,
    ⟨285722321,3,[2,2,2,2,5,13,257,1069]⟩,
    ⟨302313029,2,[2,2,19,1447,2749]⟩,
    ⟨317836613,2,[2,2,71,397,2819]⟩,
    ⟨327447173,2,[2,2,13,31,71,2861]⟩,
    ⟨341955953,3,[2,2,2,2,13,13,17,43,173]⟩,
    ⟨343327729,11,[2,2,2,2,3,31,179,1289]⟩,
    ⟨360924593,3,[2,2,2,2,7,7,613,751]⟩,
    ⟨360996689,6,[2,2,2,2,13,751,2311]⟩,
    ⟨361736521,14,[2,2,2,3,5,31,97241]⟩,
    ⟨364489913,3,[2,2,2,6037,7547]⟩,
    ⟨364973057,3,[2,2,2,2,2,2,2,2,2,2,7,59,863]⟩,
    ⟨383225569,14,[2,2,2,2,2,3,11,362903]⟩,
    ⟨384610829,2,[2,2,7,101,307,443]⟩,
    ⟨389163869,2,[2,2,3119,31193]⟩,
    ⟨398198861,2,[2,2,5,139,227,631]⟩,
    ⟨410981449,11,[2,2,2,3,109,157103]⟩,
    ⟨411175913,3,[2,2,2,7,229,32063]⟩,
    ⟨418130357,2,[2,2,7,31,53,61,149]⟩,
    ⟨423965281,7,[2,2,2,2,2,3,5,67,13183]⟩,
    ⟨436676329,7,[2,2,2,3,3,11,53,101,103]⟩,
    ⟨454501153,5,[2,2,2,2,2,3,3,3,7,75149]⟩,
    ⟨465558817,5,[2,2,2,2,2,3,139,139,251]⟩,
    ⟨487156441,11,[2,2,2,3,5,4059637]⟩,
    ⟨492906181,2,[2,2,3,5,13,631931]⟩,
    ⟨503418697,5,[2,2,2,3,11,1906889]⟩,
    ⟨513457201,21,[2,2,2,2,3,3,5,5,193,739]⟩,
    ⟨573642721,19,[2,2,2,2,2,3,3,5,7,56909]⟩,
    ⟨576811681,7,[2,2,2,2,2,3,5,1201691]⟩,
    ⟨645983593,5,[2,2,2,3,37,727459]⟩,
    ⟨654814561,13,[2,2,2,2,2,3,5,181,7537]⟩,
    ⟨666178651,3,[2,3,3,5,5,1480397]⟩,
    ⟨699460477,2,[2,2,3,11,13,71,5741]⟩,
    ⟨699671107,5,[2,3,3,3209,12113]⟩,
    ⟨718356127,3,[2,3,733,163337]⟩,
    ⟨762255553,7,[2,2,2,2,2,2,3,829,4789]⟩,
    ⟨821380981,14,[2,2,3,5,7,193,10133]⟩,
    ⟨832360801,14,[2,2,2,2,2,3,5,5,17,23,887]⟩,
    ⟨852060481,7,[2,2,2,2,2,2,3,5,43,20641]⟩,
    ⟨906145021,7,[2,2,3,3,5,11,29,43,367]⟩,
    ⟨909127441,7,[2,2,2,2,3,3,5,13,23,41,103]⟩,
    ⟨912029341,2,[2,2,3,5,3559,4271]⟩,
    ⟨920247901,2,[2,2,3,5,5,11,13,19,1129]⟩,
    ⟨942257461,7,[2,2,3,5,1447,10853]⟩,
    ⟨957425041,7,[2,2,2,2,3,3,5,11,13,17,547]⟩,
    ⟨970597741,19,[2,2,3,5,7,1049,2203]⟩,
    ⟨972180757,13,[2,2,3,3,27005021]⟩,
    ⟨987856801,17,[2,2,2,2,2,3,5,5,7,127,463]⟩,
    ⟨1049782021,2,[2,2,3,5,7,29,79,1091]⟩,
    ⟨1051227097,10,[2,2,2,3,17,17,151561]⟩,
    ⟨1059336643,2,[2,3,7,13,1103,1759]⟩,
    ⟨1064495941,2,[2,2,3,5,769,23071]⟩,
    ⟨1100696281,7,[2,2,2,3,5,17,23,23459]⟩,
    ⟨1110944113,5,[2,2,2,2,3,4153,5573]⟩,
    ⟨1146123817,5,[2,2,2,3,17,31,90617]⟩,
    ⟨1213323061,2,[2,2,3,5,821,24631]⟩,
    ⟨1321620577,5,[2,2,2,2,2,3,13766881]⟩,
    ⟨1335979741,6,[2,2,3,5,1723,12923]⟩,
    ⟨1389224761,13,[2,2,2,3,5,7,11,251,599]⟩,
    ⟨1398920953,7,[2,2,2,3,11,13,71,5741]⟩,
    ⟨1401554257,5,[2,2,2,2,3,17,1717591]⟩,
    ⟨1415458753,10,[2,2,2,2,2,2,3,571,12911]⟩,
    ⟨1419432481,14,[2,2,2,2,2,3,3,5,37,26641]⟩,
    ⟨1424765581,6,[2,2,3,5,7,17,31,41,157]⟩,
    ⟨1427970241,7,[2,2,2,2,2,2,3,3,5,167,2969]⟩,
    ⟨1455355201,21,[2,2,2,2,2,2,3,5,5,13,83,281]⟩,
    ⟨1460296393,5,[2,2,2,3,29,47,44641]⟩,
    ⟨1482881233,5,[2,2,2,2,3,7,4413337]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes11 (q:ℕ) (hq:q∈([1518500941,1541734921,1564096753,1590536401,1739261221,1744573381,1764120601,1768399921,1858121761,1871903641,1963075141,1975752661,2029418341,2090522461,2091686521,2169505561,2805025799,2930367361,3164955337,3409078753,3590276449,4716904273,4738038337,7127387833,7354141009,60110269561,153926706721,307770063721,403923715057,576708350017,1130765159737,1294516737337,26784720775093,542413660052872021,667768712090286061,695954216085838321,800313991741892701,849069218829679921,1084827320105744041,1330314075666848821,1335537424180572121,1349333430254282761,1357341123804288481,1363504451512480681,1385649004418001601,1391908432171676641,1413287192153171161,1428521158466077681,1437716271574110841,1442470435311127081,1443590773452323641,1447917953350596001,1452014124859781761,1454548303172987401,1462736558370649801,1467268988089280521,1468687530053797201,1497850951303366441,1509115653601894561,1566395203049229841,1579242399882798601,1581712962965845321,1585244692192401241,1598207546070831961,1600627983483785401,1609729117092592081,1621007236713970561,1621618548272631481,1642197596353890841,1653025406140162081,1661726134378524241,1663595035865729881,1668898818169237201,1693712396749315801,1698138437659359841,1701939086396661841,1720079364358693561,1733538387500728801,1752902385539736241,1759717957971504481,1772428157369806081,1775698243735818121,1782357072661736761,1797064235614289881,1812300876866619361,1818289336996998361,1833325416352853281,1838022269784637081,1838358104293131721,1862659389654931561,1868772170866853761,1876945934944385761,1878652171764369721,1884119947727410681,1904730471351144841,1918217684537419201]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,83,89,97,101,103,107,109,113,127,131,137,149,151,163,167,179,181,193,197,199,211,229,241,257,263,269,277,311,313,337,353,359,367,373,379,397,421,433,443,449,457,461,521,523,541,547,571,577,593,599,601,617,631,643,647,661,797,829,863,883,887,983,1049,1123,1129,1171,1213,1223,1291,1447,1571,1601,1621,1657,1693,1733,1747,1753,1811,1997,2153,2203,2417,2549,2617,2683,2707,2957,3449,3467,3559,3613,3691,3797,4027,4139,4271,4327,4339,4397,4889,5113,5309,6269,6427,6553,6781,6863,6869,6883,6947,7159,7219,7607,7669,7793,8369,8929,10133,10159,10303,10477,10513,10601,10853,12007,12301,14767,16937,18617,19037,19949,20611,20641,21149,21179,21817,21893,22013,22129,22637,28181,28201,30271,34301,35521,38189,39113,42689,77477,119069,123653,136751,142189,176537,219707,351077,405857,460087,613181,827227,866933,972029,1315231,1733231,1865161,1978117,2012237,2167717,3013357,3143117,3499589,4136179,7072007,8225761,8936413,10516777,10533703,11397037,13853069,36539281,40993709,50408153,56087693,61267673,63370357,67846613,73749097,98268839,153211271,193837673,821380981,832360801,852060481,906145021,909127441,912029341,920247901,942257461,957425041,970597741]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨1518500941,6,[2,2,3,5,11,23,167,599]⟩,
    ⟨1541734921,7,[2,2,2,3,3,5,11,617,631]⟩,
    ⟨1564096753,5,[2,2,2,2,3,3,883,12301]⟩,
    ⟨1590536401,7,[2,2,2,2,3,5,5,47,28201]⟩,
    ⟨1739261221,2,[2,2,3,5,37,797,983]⟩,
    ⟨1744573381,2,[2,2,3,5,11,179,14767]⟩,
    ⟨1764120601,35,[2,2,2,3,3,3,5,5,11,17,1747]⟩,
    ⟨1768399921,37,[2,2,2,2,3,3,5,7,19,59,313]⟩,
    ⟨1858121761,19,[2,2,2,2,2,3,5,11,17,127,163]⟩,
    ⟨1871903641,14,[2,2,2,3,5,71,219707]⟩,
    ⟨1963075141,2,[2,2,3,3,5,13,59,59,241]⟩,
    ⟨1975752661,18,[2,2,3,5,7,449,10477]⟩,
    ⟨2029418341,10,[2,2,3,5,23,277,5309]⟩,
    ⟨2090522461,6,[2,2,3,5,13,53,61,829]⟩,
    ⟨2091686521,26,[2,2,2,3,5,7,7,11,73,443]⟩,
    ⟨2169505561,7,[2,2,2,3,5,67,149,1811]⟩,
    ⟨2805025799,7,[2,647,2167717]⟩,
    ⟨2930367361,17,[2,2,2,2,2,2,2,3,5,379,4027]⟩,
    ⟨3164955337,10,[2,2,2,3,3,3,83,176537]⟩,
    ⟨3409078753,7,[2,2,2,2,2,3,3,3,3,1315231]⟩,
    ⟨3590276449,13,[2,2,2,2,2,3,11,23,23,6427]⟩,
    ⟨4716904273,10,[2,2,2,2,3,98268839]⟩,
    ⟨4738038337,5,[2,2,2,2,2,2,3,3,8225761]⟩,
    ⟨7127387833,5,[2,2,2,3,359,827227]⟩,
    ⟨7354141009,7,[2,2,2,2,3,153211271]⟩,
    ⟨60110269561,19,[2,2,2,3,3,3,5,11,37,136751]⟩,
    ⟨153926706721,13,[2,2,2,2,2,3,5,17,41,460087]⟩,
    ⟨307770063721,22,[2,2,2,3,5,7,41,8936413]⟩,
    ⟨403923715057,5,[2,2,2,2,3,3,2805025799]⟩,
    ⟨576708350017,5,[2,2,2,2,2,2,3,1733,1733231]⟩,
    ⟨1130765159737,7,[2,2,2,3,3,3797,4136179]⟩,
    ⟨1294516737337,5,[2,2,2,3,29,263,7072007]⟩,
    ⟨26784720775093,2,[2,2,3,7,30271,10533703]⟩,
    ⟨542413660052872021,6,[2,2,3,5,7,17,163,7607,61267673]⟩,
    ⟨667768712090286061,13,[2,2,3,3,5,17,29,41,97,661,1123,2549]⟩,
    ⟨695954216085838321,11,[2,2,2,2,3,5,13,17,23,37,257,1571,38189]⟩,
    ⟨800313991741892701,11,[2,2,3,3,5,5,29,47,1657,18617,21149]⟩,
    ⟨849069218829679921,11,[2,2,2,2,3,3,3,3,5,17,53,2683,5113,10601]⟩,
    ⟨1084827320105744041,13,[2,2,2,3,5,7,17,163,7607,61267673]⟩,
    ⟨1330314075666848821,6,[2,2,3,5,17,1601,12007,67846613]⟩,
    ⟨1335537424180572121,14,[2,2,2,3,3,5,17,29,41,97,661,1123,2549]⟩,
    ⟨1349333430254282761,22,[2,2,2,3,5,7,193,10133,821380981]⟩,
    ⟨1357341123804288481,14,[2,2,2,2,2,3,3,5,11,13,41,43,59,63370357]⟩,
    ⟨1363504451512480681,14,[2,2,2,3,5,13,61,353,521,7669,10159]⟩,
    ⟨1385649004418001601,13,[2,2,2,2,2,2,3,5,5,17,23,887,832360801]⟩,
    ⟨1391908432171676641,11,[2,2,2,2,2,3,5,13,17,23,37,257,1571,38189]⟩,
    ⟨1413287192153171161,39,[2,2,2,3,3,3,3,5,7,23,29,43,53,40993709]⟩,
    ⟨1428521158466077681,7,[2,2,2,2,3,3,5,37,61,229,337,571,19949]⟩,
    ⟨1437716271574110841,7,[2,2,2,3,5,13,29,71,6863,7793,8369]⟩,
    ⟨1442470435311127081,11,[2,2,2,3,5,277,6869,10303,613181]⟩,
    ⟨1443590773452323641,11,[2,2,2,3,3,5,17,29,193,229,8929,20611]⟩,
    ⟨1447917953350596001,11,[2,2,2,2,2,3,5,5,5,7,13,19,73,113,1291,6553]⟩,
    ⟨1452014124859781761,7,[2,2,2,2,2,2,2,3,5,43,20641,852060481]⟩,
    ⟨1454548303172987401,17,[2,2,2,3,5,5,7,59,101,373,6883,22637]⟩,
    ⟨1462736558370649801,13,[2,2,2,3,5,5,7,7,17,61,113,211,2012237]⟩,
    ⟨1467268988089280521,11,[2,2,2,3,5,433,3449,4139,1978117]⟩,
    ⟨1468687530053797201,13,[2,2,2,2,3,3,5,5,7,17,23,2957,50408153]⟩,
    ⟨1497850951303366441,14,[2,2,2,3,5,11,17,29,31,61,3467,351077]⟩,
    ⟨1509115653601894561,17,[2,2,2,2,2,3,5,53,521,2417,6781,6947]⟩,
    ⟨1566395203049229841,11,[2,2,2,2,3,5,7,17,421,601,1753,123653]⟩,
    ⟨1579242399882798601,17,[2,2,2,3,3,5,5,41,107,197,1171,866933]⟩,
    ⟨1581712962965845321,21,[2,2,2,3,5,13,29,61,643,6269,142189]⟩,
    ⟨1585244692192401241,17,[2,2,2,3,5,7,11,13,137,541,10513,16937]⟩,
    ⟨1598207546070831961,14,[2,2,2,3,3,3,3,3,3,5,11,17,29,31,31,10516777]⟩,
    ⟨1600627983483785401,7,[2,2,2,3,3,5,5,29,47,1657,18617,21149]⟩,
    ⟨1609729117092592081,7,[2,2,2,2,3,5,13,37,353,21179,1865161]⟩,
    ⟨1621007236713970561,23,[2,2,2,2,2,2,2,3,5,7,7,13,17,37,137,433,35521]⟩,
    ⟨1621618548272631481,14,[2,2,2,3,5,11,13,103,103,643,13853069]⟩,
    ⟨1642197596353890841,13,[2,2,2,3,3,5,11,29,43,367,906145021]⟩,
    ⟨1653025406140162081,7,[2,2,2,2,2,3,3,5,13,23,41,103,909127441]⟩,
    ⟨1661726134378524241,7,[2,2,2,2,3,3,5,13,37,181,577,593,77477]⟩,
    ⟨1663595035865729881,7,[2,2,2,3,5,3559,4271,912029341]⟩,
    ⟨1668898818169237201,23,[2,2,2,2,3,5,5,7,13,43,71,137,36539281]⟩,
    ⟨1693712396749315801,17,[2,2,2,3,5,5,11,13,19,1129,920247901]⟩,
    ⟨1698138437659359841,7,[2,2,2,2,2,3,3,3,3,5,17,53,2683,5113,10601]⟩,
    ⟨1701939086396661841,17,[2,2,2,2,3,5,7,13,53,59,89,7159,39113]⟩,
    ⟨1720079364358693561,23,[2,2,2,3,5,37,61,97,353,457,405857]⟩,
    ⟨1733538387500728801,7,[2,2,2,2,2,3,5,5,29,31,113,193,863,42689]⟩,
    ⟨1752902385539736241,13,[2,2,2,2,3,3,5,53,601,3613,4327,4889]⟩,
    ⟨1759717957971504481,26,[2,2,2,2,2,3,5,193,2707,7219,972029]⟩,
    ⟨1772428157369806081,7,[2,2,2,2,2,2,2,2,3,5,113,269,4339,3499589]⟩,
    ⟨1775698243735818121,17,[2,2,2,3,5,1447,10853,942257461]⟩,
    ⟨1782357072661736761,13,[2,2,2,3,5,7,257,397,2153,2617,3691]⟩,
    ⟨1797064235614289881,37,[2,2,2,3,3,5,7,17,29,41,59,101,311,19037]⟩,
    ⟨1812300876866619361,7,[2,2,2,2,2,3,3,3,5,13,29,41,101,109,113,21817]⟩,
    ⟨1818289336996998361,7,[2,2,2,3,3,5,11,17,397,1213,56087693]⟩,
    ⟨1833325416352853281,14,[2,2,2,2,2,3,3,5,11,13,17,547,957425041]⟩,
    ⟨1838022269784637081,7,[2,2,2,3,5,41,61,89,21893,3143117]⟩,
    ⟨1838358104293131721,7,[2,2,2,3,5,13,29,41,89,151,73749097]⟩,
    ⟨1862659389654931561,13,[2,2,2,3,5,7,11,523,1621,1997,119069]⟩,
    ⟨1868772170866853761,7,[2,2,2,2,2,2,2,3,5,229,4397,28181,34301]⟩,
    ⟨1876945934944385761,19,[2,2,2,2,2,3,5,7,13,17,131,1693,11397037]⟩,
    ⟨1878652171764369721,13,[2,2,2,3,3,5,1223,22013,193837673]⟩,
    ⟨1884119947727410681,11,[2,2,2,3,5,7,1049,2203,970597741]⟩,
    ⟨1904730471351144841,22,[2,2,2,3,5,13,13,13,17,17,29,37,47,47,53,199]⟩,
    ⟨1918217684537419201,7,[2,2,2,2,2,2,3,5,5,13,461,22129,3013357]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes12 (q:ℕ) (hq:q∈([1919951980059404761,1938058450103890441,1951722116588193601,1961929018127278201,1985604475896481441,2003515705666820281,2009971856850456721,2029956959377501981,2047216005232871761,2097924332983040281,2102086481784617401,2161679373405988801,2169654640211488081,2180322632478762241,2204084581130124841,2234642686616085241,2256495789150819481,2264731882371054361,2266303214681959081,2327824721748275401,2337461448486657001,2354765749539684601,2366551213711081801,2374272749919304561,2423064603813069361,2443372397664863761,2451697870536420001,2474997017958693301,2510997744143004121,2513544771510037201,2527588075622714161,2532709292513803681,2543403485699498281,2554561335473624401,2566618495245184801,2603439124572123001,2634577306306347121,2660628151333697641,2724118702299474481,2758107461778346081,2780942663503185481,2826574384306342321,2827965871505621761,2848899893783794801,2895835906701192001,2911451310666409321,2919520212300300601,2922372060318147361,2924274452710587121,2929987203038018401,2944305698282173321,2961557092366811161,2992897323663040081,2996287199342356921,3016200049799329681,3032788287666739321,3035722711403681521,3041597946673658881,3042577981044485161,3071102146777386961,3077028649288044001,3127238278824406321,3148314947973102601,3161912385385774441,3163425925931690641,3169485522514053121,3177072255392318401,3252660325859477041,3309708397429503721,3314408945147072281,3321322415146239661,3344821579486966801,3354302397658153801,3363803356428783841,3434095173924558001,3440539512843612961,3446454787290142321,3446992917476843281,3464786594701623001,3491877863619381601,3493508375843585881,3495683280313208041,3520220993403850321,3521861421006830761,3544338108595576801,3557545013326093441,3564714145323473521,3566370097979979841,3567474386895667561,3569683734052894681,3600722472242277241,3607956747397574041,3629724989072274601,3707542828691404561,3738331354643219881,3758389041215405521]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,107,109,113,127,137,149,157,163,167,173,179,181,193,197,199,211,223,229,233,241,257,263,269,277,283,293,313,337,347,349,359,367,379,383,389,397,419,431,439,443,463,479,503,509,523,557,593,601,607,617,643,653,659,683,709,769,809,821,829,853,857,919,929,947,997,1013,1061,1091,1129,1213,1229,1277,1291,1307,1319,1373,1409,1439,1451,1489,1583,1597,1601,1697,1723,1789,1931,1973,2141,2153,2161,2237,2309,2609,2617,2677,2693,2729,2731,2767,2819,2909,3061,3257,3533,3557,3623,3673,3691,3709,4111,4139,4177,4241,5441,5623,5927,6269,6553,6733,7457,7607,7907,7933,8209,8273,8297,8363,8537,8669,9349,9929,10177,11093,11633,11681,12007,12281,12289,12641,12853,12923,14293,20353,22133,23071,23321,23459,23509,23669,24281,24509,24631,25073,25447,25609,25621,25703,25759,25799,25841,26497,28403,30187,33053,33641,38653,42953,43973,46829,52517,65929,67349,79973,90373,108529,124121,142189,152777,153733,323789,338773,365933,430277,499157,976013,1224053,1397989,1477501,1479773,1596121,1771489,2192857,2201761,2463077,4065661,6217261,6612401,7312469,7699333,8089789,10279729,11876789,13225717,13766593,13815661,20355617,24009581,35478853,40993709,47740129,51801949,53886733,61267673,62481773,62928493,67846613,72238073,76990657,79007213,94770397,99760117,202347029,208821581,221059829,241306913,246641357,251472161,251773133,265400129,364489913,987856801,1049782021,1064495941,1100696281,1213323061,1335979741,1424765581,1768399921]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨1919951980059404761,13,[2,2,2,3,5,7,17,31,89,22133,2201761]⟩,
    ⟨1938058450103890441,7,[2,2,2,3,3,5,17,29,41,11093,24009581]⟩,
    ⟨1951722116588193601,39,[2,2,2,2,2,2,3,5,5,7,127,463,987856801]⟩,
    ⟨1961929018127278201,19,[2,2,2,3,5,5,7,11,13,17,17,113,149,181,3709]⟩,
    ⟨1985604475896481441,46,[2,2,2,2,2,3,5,7,11,13,17,19,29,79,127,43973]⟩,
    ⟨2003515705666820281,21,[2,2,2,3,5,13,2237,7457,76990657]⟩,
    ⟨2009971856850456721,19,[2,2,2,2,3,5,13,17,29,193,229,439,67349]⟩,
    ⟨2029956959377501981,13,[2,2,3,5,7,17,31,41,157,1424765581]⟩,
    ⟨2047216005232871761,22,[2,2,2,2,3,3,3,5,7,7,17,5623,202347029]⟩,
    ⟨2097924332983040281,7,[2,2,2,3,5,19,31,73,397,26497,38653]⟩,
    ⟨2102086481784617401,11,[2,2,2,3,5,5,53,127,359,11681,124121]⟩,
    ⟨2161679373405988801,17,[2,2,2,2,2,2,3,5,5,7,13,19,1213,3257,65929]⟩,
    ⟨2169654640211488081,19,[2,2,2,2,3,5,7,17,163,7607,61267673]⟩,
    ⟨2180322632478762241,11,[2,2,2,2,2,2,2,2,3,5,7,17,73,313,208821581]⟩,
    ⟨2204084581130124841,13,[2,2,2,3,5,7,29,79,1091,1049782021]⟩,
    ⟨2234642686616085241,13,[2,2,2,3,5,11,11,19,79,89,97,11876789]⟩,
    ⟨2256495789150819481,19,[2,2,2,3,5,11,17,23,167,419,62481773]⟩,
    ⟨2264731882371054361,7,[2,2,2,3,3,5,11,19,37,53,233,607,108529]⟩,
    ⟨2266303214681959081,11,[2,2,2,3,5,769,23071,1064495941]⟩,
    ⟨2327824721748275401,13,[2,2,2,3,5,5,7,7,53,79,929,20355617]⟩,
    ⟨2337461448486657001,13,[2,2,2,3,5,5,5,17,29,31,67,347,2192857]⟩,
    ⟨2354765749539684601,11,[2,2,2,3,5,5,7,17,61,277,1319,1479773]⟩,
    ⟨2366551213711081801,14,[2,2,2,3,5,5,13,13,23,1013,23321,42953]⟩,
    ⟨2374272749919304561,11,[2,2,2,2,3,5,17,149,389,1373,7312469]⟩,
    ⟨2423064603813069361,7,[2,2,2,2,3,5,17,23,23459,1100696281]⟩,
    ⟨2443372397664863761,13,[2,2,2,2,3,3,5,653,23509,221059829]⟩,
    ⟨2451697870536420001,14,[2,2,2,2,2,3,5,5,5,5,11,17,23,31,173,1771489]⟩,
    ⟨2474997017958693301,6,[2,2,3,5,5,37,379,9349,62928493]⟩,
    ⟨2510997744143004121,14,[2,2,2,3,3,5,109,263,23669,10279729]⟩,
    ⟨2513544771510037201,7,[2,2,2,2,3,5,5,13,947,1973,2609,33053]⟩,
    ⟨2527588075622714161,22,[2,2,2,2,3,5,7,17,1129,5927,13225717]⟩,
    ⟨2532709292513803681,7,[2,2,2,2,2,3,5,181,593,7907,6217261]⟩,
    ⟨2543403485699498281,7,[2,2,2,3,5,31,109,197,383,1583,52517]⟩,
    ⟨2554561335473624401,23,[2,2,2,2,3,5,5,7,11,29,157,283,2161,9929]⟩,
    ⟨2566618495245184801,26,[2,2,2,2,2,3,5,5,7,17,157,709,7933,10177]⟩,
    ⟨2603439124572123001,11,[2,2,2,3,3,3,5,5,5,263,1489,8669,28403]⟩,
    ⟨2634577306306347121,13,[2,2,2,2,3,5,53,113,1597,24509,46829]⟩,
    ⟨2660628151333697641,21,[2,2,2,3,5,17,1601,12007,67846613]⟩,
    ⟨2724118702299474481,46,[2,2,2,2,3,3,5,7,7,11,13,17,29,53,61,338773]⟩,
    ⟨2758107461778346081,14,[2,2,2,2,2,3,5,13,17,41,197,233,13815661]⟩,
    ⟨2780942663503185481,7,[2,2,2,3,3,5,13,19,29,71,509,1229,24281]⟩,
    ⟨2826574384306342321,31,[2,2,2,2,3,3,3,3,5,7,23,29,43,53,40993709]⟩,
    ⟨2827965871505621761,7,[2,2,2,2,2,2,2,2,3,5,37,127,149,659,1596121]⟩,
    ⟨2848899893783794801,61,[2,2,2,2,3,5,5,17,31,197,479,47740129]⟩,
    ⟨2895835906701192001,11,[2,2,2,2,2,2,3,5,5,5,7,13,19,73,113,1291,6553]⟩,
    ⟨2911451310666409321,11,[2,2,2,3,3,5,2729,12281,241306913]⟩,
    ⟨2919520212300300601,7,[2,2,2,3,3,5,5,97,601,829,2731,12289]⟩,
    ⟨2922372060318147361,13,[2,2,2,2,2,3,5,7,11,149,157,439,7699333]⟩,
    ⟨2924274452710587121,7,[2,2,2,2,3,3,5,17,61,67,101,367,683,2309]⟩,
    ⟨2929987203038018401,7,[2,2,2,2,2,3,5,5,29,41,73,97,337,430277]⟩,
    ⟨2944305698282173321,11,[2,2,2,3,5,821,24631,1213323061]⟩,
    ⟨2961557092366811161,7,[2,2,2,3,5,17,1451,2693,4111,90373]⟩,
    ⟨2992897323663040081,11,[2,2,2,2,3,3,3,5,7,37,229,3533,6612401]⟩,
    ⟨2996287199342356921,17,[2,2,2,3,5,7,11,13,19,31,173,3061,79973]⟩,
    ⟨3016200049799329681,13,[2,2,2,2,3,5,7,17,59,71,349,72238073]⟩,
    ⟨3032788287666739321,7,[2,2,2,3,3,3,5,17,19,653,919,1697,8537]⟩,
    ⟨3035722711403681521,11,[2,2,2,2,3,5,13,17,73,8273,94770397]⟩,
    ⟨3041597946673658881,14,[2,2,2,2,2,2,2,2,2,2,3,3,5,31,89,97,246641357]⟩,
    ⟨3042577981044485161,7,[2,2,2,3,5,19,73,809,1307,4139,4177]⟩,
    ⟨3071102146777386961,11,[2,2,2,2,3,5,7,7,41,97,101,127,617,8297]⟩,
    ⟨3077028649288044001,7,[2,2,2,2,2,3,3,5,5,5,11,283,853,2767,11633]⟩,
    ⟨3127238278824406321,29,[2,2,2,2,3,3,5,7,19,59,313,1768399921]⟩,
    ⟨3148314947973102601,13,[2,2,2,3,3,5,5,7,11,11,23,41,1789,1224053]⟩,
    ⟨3161912385385774441,13,[2,2,2,3,3,5,7,199,25073,251472161]⟩,
    ⟨3163425925931690641,7,[2,2,2,2,3,5,13,29,61,643,6269,142189]⟩,
    ⟨3169485522514053121,19,[2,2,2,2,2,2,2,2,2,2,2,3,5,7,7,8363,251773133]⟩,
    ⟨3177072255392318401,7,[2,2,2,2,2,2,3,5,5,13,101,523,1931,499157]⟩,
    ⟨3252660325859477041,35,[2,2,2,2,3,5,17,19,41,59,107,443,365933]⟩,
    ⟨3309708397429503721,13,[2,2,2,3,3,5,7,1409,3623,12641,20353]⟩,
    ⟨3314408945147072281,13,[2,2,2,3,3,5,17,43,59,61,349,2819,3557]⟩,
    ⟨3321322415146239661,10,[2,2,3,3,3,5,13,43,30187,364489913]⟩,
    ⟨3344821579486966801,11,[2,2,2,2,3,5,5,13,53,59,163,431,976013]⟩,
    ⟨3354302397658153801,7,[2,2,2,3,5,5,4241,25447,51801949]⟩,
    ⟨3363803356428783841,7,[2,2,2,2,2,3,5,11,13,463,1061,99760117]⟩,
    ⟨3434095173924558001,7,[2,2,2,2,3,3,3,3,5,5,5,11,13,79,179,1277,8209]⟩,
    ⟨3440539512843612961,13,[2,2,2,2,2,3,5,11,17,97,101,25609,152777]⟩,
    ⟨3446454787290142321,29,[2,2,2,2,3,5,7,11,17,37,61,137,35478853]⟩,
    ⟨3446992917476843281,11,[2,2,2,2,3,5,7,13,41,61,25621,2463077]⟩,
    ⟨3464786594701623001,7,[2,2,2,3,5,5,5,17,101,127,313,503,33641]⟩,
    ⟨3491877863619381601,11,[2,2,2,2,2,3,3,3,5,5,7,13,17,25703,4065661]⟩,
    ⟨3493508375843585881,13,[2,2,2,3,5,11,19,41,293,337,2677,12853]⟩,
    ⟨3495683280313208041,22,[2,2,2,3,5,7,17,857,3673,5441,14293]⟩,
    ⟨3520220993403850321,19,[2,2,2,2,3,5,13,17,47,73,101,137,1397989]⟩,
    ⟨3521861421006830761,17,[2,2,2,3,3,3,3,3,5,53,25759,265400129]⟩,
    ⟨3544338108595576801,7,[2,2,2,2,2,3,5,5,17,43,53,25799,1477501]⟩,
    ⟨3557545013326093441,23,[2,2,2,2,2,2,2,3,5,7,7,17,31,173,229,269,6733]⟩,
    ⟨3564714145323473521,39,[2,2,2,2,3,5,7,257,397,2153,2617,3691]⟩,
    ⟨3566370097979979841,14,[2,2,2,2,2,2,3,3,3,3,5,11,17,19,29,97,13766593]⟩,
    ⟨3567474386895667561,19,[2,2,2,3,5,13,37,59,73,557,997,25841]⟩,
    ⟨3569683734052894681,7,[2,2,2,3,5,1723,12923,1335979741]⟩,
    ⟨3600722472242277241,11,[2,2,2,3,3,5,17,59,73,101,439,1439,2141]⟩,
    ⟨3607956747397574041,13,[2,2,2,3,5,7,17,71,73,617,79007213]⟩,
    ⟨3629724989072274601,13,[2,2,2,3,5,5,19,41,211,683,53886733]⟩,
    ⟨3707542828691404561,14,[2,2,2,2,3,3,5,11,13,29,29,223,593,323789]⟩,
    ⟨3738331354643219881,11,[2,2,2,3,3,5,7,13,13,17,83,769,8089789]⟩,
    ⟨3758389041215405521,13,[2,2,2,2,3,3,5,7,11,17,37,241,2909,153733]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes11 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes13 (q:ℕ) (hq:q∈([3767009855111284081,3806856769079948641,3834511132835199181,3859890870372564721,3889854493218897481,3926515418265894481,3930670774759088401,3968217570093074521,3971208951792962881,4029577133396765761,4053225178929730081,4059913918755003961,4069048264746438121,4078198015507255681,4081862233024128841,4097156390783639041,4126025714431025641,4143296816733479641,4204172963569234801,4225449179242733161,4236117519244790401,4289762558903767441,4295472302341502521,4331127770563671001,4352883748275622561,4362719258066686681,4366362145554929521,4370284157854974061,4442642372258494561,4485145865346415921,4493018712789672001,4547756704802159161,4569658372134611761,4611690212598769081,4651989474438819241,4658731609204452001,4672913944299245881,4709531499079369201,4753893130178282641,4784788098913665961,4799257172050890121,4878377010869231521,4947876466932980881,4949994035917386601,4963421094621441961,5011699765279316761,5044557990800404081,5051005624987222321,5056742042346430801,5059612082630992801,5072542385373315481,5078297134811190841,5157194477198111041,5194423799023156921,5196620017919567641,5206878249144246001,5214214850151134521,5248800780840029041,5349100601309725681,5361082552010124721,5374586295390536281,5504147924705395201,5524050600174095641,5577903036135830401,5581764646317801241,5619714623185345801,5628260534527748521,5682089242668718921,5739457829916206401,5748139924989753241,5751299491323626281,5807598846321292441,5846693686187350921,5848293574994312161,5901274363531222681,6050059186270299241,6079656335899200601,6087072559898395561,6224242986216961201,6232630181020794361,6242706000284061001,6254476557648812641,6292423252828411921,6300879247003752361,6321208404495202441,6369687294430075201,6471795897976985161,6485617825463654281,6513328088001536521,6515930469838169161,6552445760484458161,6553317038424945361,6626815144379318881,6642644830292479321,6653213698113058441,6660266613146531881]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,193,197,211,229,241,251,257,263,277,281,311,313,317,331,337,347,353,359,373,379,389,397,401,409,419,421,443,449,499,509,521,541,547,599,601,617,631,647,653,701,709,719,743,757,769,787,797,811,823,829,967,983,997,1009,1013,1061,1103,1151,1181,1213,1283,1289,1303,1319,1373,1409,1423,1489,1609,1667,1669,1693,1733,1747,1867,1871,1889,1901,2029,2129,2383,2693,2707,2731,2837,2903,2969,2971,2999,3181,3203,3301,3319,3457,3607,3877,4019,4027,4157,4177,4289,4423,4451,4493,4513,4549,4637,4703,4817,4969,5861,6619,6841,7433,7589,7789,7933,7937,7993,8669,8893,8933,9277,9349,9463,9677,9769,9907,10069,11681,12197,13399,13729,13807,13933,14033,14207,14557,14653,14767,15661,18701,19181,24889,26407,26539,26641,26959,27061,27809,27953,28201,28219,28387,28403,28901,28961,30169,30187,30269,43973,57853,65089,71549,73141,85733,91121,94961,96953,103573,106357,124121,235793,266677,318181,372149,387781,414413,565549,600241,690509,1057753,1179797,1423417,1479773,1518133,1541381,1804273,1831381,1907473,2034761,2432293,2550181,2761597,3221437,3412301,5491117,7244269,7588297,8092177,18995929,20075557,21294517,22456117,28796717,52708529,62928493,82464953,83740673,104408693,113658397,118979737,136442797,285722321,302313029,317836613,327447173,341955953,360924593,360996689,364489913,364973057,1389224761,1419432481,1424765581,1427970241,1455355201,1518500941,1541734921,1590536401,1739261221,1744573381,1764120601,1768399921,2090522461]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨3767009855111284081,14,[2,2,2,2,3,5,13,13,29,31,37,59,1693,27953]⟩,
    ⟨3806856769079948641,11,[2,2,2,2,2,3,5,7,7,17,67,103,541,2550181]⟩,
    ⟨3834511132835199181,6,[2,2,3,5,7,13,17,29,83,149,1213,94961]⟩,
    ⟨3859890870372564721,17,[2,2,2,2,3,5,7,11,251,599,1389224761]⟩,
    ⟨3889854493218897481,7,[2,2,2,3,3,3,3,5,101,163,26407,2761597]⟩,
    ⟨3926515418265894481,7,[2,2,2,2,3,3,5,13,17,29,61,157,173,509,1009]⟩,
    ⟨3930670774759088401,7,[2,2,2,2,3,5,5,17,353,6619,82464953]⟩,
    ⟨3968217570093074521,14,[2,2,2,3,5,757,4423,26539,372149]⟩,
    ⟨3971208951792962881,31,[2,2,2,2,2,2,3,5,7,11,13,17,19,29,79,127,43973]⟩,
    ⟨4029577133396765761,7,[2,2,2,2,2,2,3,3,5,37,26641,1419432481]⟩,
    ⟨4053225178929730081,21,[2,2,2,2,2,3,5,17,23,29,8893,83740673]⟩,
    ⟨4059913918755003961,19,[2,2,2,3,5,7,17,31,41,157,1424765581]⟩,
    ⟨4069048264746438121,26,[2,2,2,3,5,7,7,109,701,4451,2034761]⟩,
    ⟨4078198015507255681,11,[2,2,2,2,2,2,2,3,3,5,167,2969,1427970241]⟩,
    ⟨4081862233024128841,11,[2,2,2,3,5,7,23,59,83,151,285722321]⟩,
    ⟨4097156390783639041,7,[2,2,2,2,2,2,2,2,2,3,5,11,13,13,17,17,19,37,241,5861]⟩,
    ⟨4126025714431025641,7,[2,2,2,3,5,17,2129,7937,8933,13399]⟩,
    ⟨4143296816733479641,13,[2,2,2,3,5,17,139,193,263,509,565549]⟩,
    ⟨4204172963569234801,13,[2,2,2,2,3,5,5,53,127,359,11681,124121]⟩,
    ⟨4225449179242733161,14,[2,2,2,3,5,421,4493,26959,690509]⟩,
    ⟨4236117519244790401,7,[2,2,2,2,2,2,2,3,5,5,13,83,281,1455355201]⟩,
    ⟨4289762558903767441,14,[2,2,2,2,3,5,11,41,193,27061,7588297]⟩,
    ⟨4295472302341502521,13,[2,2,2,3,5,7,73,1289,2707,20075557]⟩,
    ⟨4331127770563671001,26,[2,2,2,3,3,5,5,5,7,11,17,31,137,4513,19181]⟩,
    ⟨4352883748275622561,19,[2,2,2,2,2,3,5,7,11,13,13,17,97,181,823,2837]⟩,
    ⟨4362719258066686681,11,[2,2,2,3,5,17,37,373,1901,2693,30269]⟩,
    ⟨4366362145554929521,17,[2,2,2,2,3,3,5,7,11,13,151,353,113658397]⟩,
    ⟨4370284157854974061,18,[2,2,3,5,13,53,61,829,2090522461]⟩,
    ⟨4442642372258494561,23,[2,2,2,2,2,3,3,5,13,17,2029,3607,1907473]⟩,
    ⟨4485145865346415921,23,[2,2,2,2,3,5,7,17,149,317,373,1303,6841]⟩,
    ⟨4493018712789672001,28,[2,2,2,2,2,2,3,5,5,5,13,29,59,73,109,1057753]⟩,
    ⟨4547756704802159161,7,[2,2,2,3,3,3,3,3,5,13,113,401,13729,57853]⟩,
    ⟨4569658372134611761,7,[2,2,2,2,3,5,29,37,79,743,302313029]⟩,
    ⟨4611690212598769081,14,[2,2,2,3,5,11,23,167,599,1518500941]⟩,
    ⟨4651989474438819241,31,[2,2,2,3,5,7,13,17,263,1609,4289,13807]⟩,
    ⟨4658731609204452001,7,[2,2,2,2,2,3,5,5,5,13,17,53,1151,28796717]⟩,
    ⟨4672913944299245881,17,[2,2,2,3,5,19,23,29,97,601,52708529]⟩,
    ⟨4709531499079369201,13,[2,2,2,2,3,5,5,7,17,61,277,1319,1479773]⟩,
    ⟨4753893130178282641,7,[2,2,2,2,3,3,5,11,617,631,1541734921]⟩,
    ⟨4784788098913665961,11,[2,2,2,3,3,3,5,13,103,27809,118979737]⟩,
    ⟨4799257172050890121,14,[2,2,2,3,5,11,11,13,23,101,9277,1179797]⟩,
    ⟨4878377010869231521,13,[2,2,2,2,2,3,3,3,3,3,5,7,23,193,499,8092177]⟩,
    ⟨4947876466932980881,21,[2,2,2,2,3,3,5,13,17,19,29,41,967,1423417]⟩,
    ⟨4949994035917386601,7,[2,2,2,3,5,5,37,379,9349,62928493]⟩,
    ⟨4963421094621441961,7,[2,2,2,3,5,61,197,337,389,1871,14033]⟩,
    ⟨5011699765279316761,13,[2,2,2,3,3,3,5,7,101,257,521,4019,12197]⟩,
    ⟨5044557990800404081,28,[2,2,2,2,3,3,5,17,29,31,101,1409,3221437]⟩,
    ⟨5051005624987222321,17,[2,2,2,2,3,3,3,3,3,5,7,29,4027,317836613]⟩,
    ⟨5056742042346430801,43,[2,2,2,2,3,3,5,5,7,13,17,17,19,29,53,241,7589]⟩,
    ⟨5059612082630992801,11,[2,2,2,2,2,3,5,5,47,28201,1590536401]⟩,
    ⟨5072542385373315481,7,[2,2,2,3,5,193,397,4157,4703,28219]⟩,
    ⟨5078297134811190841,7,[2,2,2,3,5,11,17,97,97,181,1283,103573]⟩,
    ⟨5157194477198111041,17,[2,2,2,2,2,2,3,5,7,11,23,41,101,1889,387781]⟩,
    ⟨5194423799023156921,7,[2,2,2,3,3,5,19,83,1013,28387,318181]⟩,
    ⟨5196620017919567641,11,[2,2,2,3,5,13,17,167,1733,9463,71549]⟩,
    ⟨5206878249144246001,11,[2,2,2,2,3,3,3,5,5,5,263,1489,8669,28403]⟩,
    ⟨5214214850151134521,38,[2,2,2,3,3,5,7,11,17,41,14207,18995929]⟩,
    ⟨5248800780840029041,7,[2,2,2,2,3,5,53,179,1423,24889,65089]⟩,
    ⟨5349100601309725681,13,[2,2,2,2,3,5,7,19,43,1061,2383,1541381]⟩,
    ⟨5361082552010124721,39,[2,2,2,2,3,3,5,11,17,17,23,311,327447173]⟩,
    ⟨5374586295390536281,11,[2,2,2,3,3,5,7,73,409,3181,22456117]⟩,
    ⟨5504147924705395201,7,[2,2,2,2,2,2,2,2,2,3,3,5,5,83,229,347,7244269]⟩,
    ⟨5524050600174095641,13,[2,2,2,3,3,5,7,29,71,3203,3877,85733]⟩,
    ⟨5577903036135830401,29,[2,2,2,2,2,2,2,3,5,5,7,11,13,37,43,53,71,96953]⟩,
    ⟨5581764646317801241,7,[2,2,2,3,5,13,109,4817,28901,235793]⟩,
    ⟨5619714623185345801,7,[2,2,2,3,5,5,13,17,29,41,131,181,193,7789]⟩,
    ⟨5628260534527748521,7,[2,2,2,3,3,5,13,17,1609,28961,1518133]⟩,
    ⟨5682089242668718921,7,[2,2,2,3,5,61,2903,3457,7993,9677]⟩,
    ⟨5739457829916206401,7,[2,2,2,2,2,2,3,5,5,17,37,89,107,109,1831381]⟩,
    ⟨5748139924989753241,7,[2,2,2,3,3,5,17,41,647,14557,2432293]⟩,
    ⟨5751299491323626281,7,[2,2,2,3,5,23,37,211,787,4637,73141]⟩,
    ⟨5807598846321292441,13,[2,2,2,3,5,7,17,17,101,139,18701,91121]⟩,
    ⟨5846693686187350921,13,[2,2,2,3,5,7,11,443,4177,341955953]⟩,
    ⟨5848293574994312161,13,[2,2,2,2,2,3,3,3,3,5,17,19,19,29,43,7433,7933]⟩,
    ⟨5901274363531222681,7,[2,2,2,3,5,829,9769,14653,414413]⟩,
    ⟨6050059186270299241,7,[2,2,2,3,5,37,797,983,1739261221]⟩,
    ⟨6079656335899200601,11,[2,2,2,3,5,5,7,13,13,19,37,97,1181,106357]⟩,
    ⟨6087072559898395561,13,[2,2,2,3,5,11,179,14767,1744573381]⟩,
    ⟨6224242986216961201,7,[2,2,2,2,3,3,3,5,5,11,17,1747,1764120601]⟩,
    ⟨6232630181020794361,13,[2,2,2,3,3,5,17,173,2971,3301,600241]⟩,
    ⟨6242706000284061001,31,[2,2,2,3,5,5,5,7,11,53,193,9907,266677]⟩,
    ⟨6254476557648812641,13,[2,2,2,2,2,3,3,5,7,19,59,313,1768399921]⟩,
    ⟨6292423252828411921,7,[2,2,2,2,3,3,3,5,13,1103,1489,136442797]⟩,
    ⟨6300879247003752361,7,[2,2,2,3,3,5,17,31,31,31,331,104408693]⟩,
    ⟨6321208404495202441,17,[2,2,2,3,5,67,89,521,4969,3412301]⟩,
    ⟨6369687294430075201,7,[2,2,2,2,2,2,3,3,5,5,13,1867,3319,5491117]⟩,
    ⟨6471795897976985161,7,[2,2,2,3,5,13,769,997,2999,1804273]⟩,
    ⟨6485617825463654281,7,[2,2,2,3,3,5,13,29,37,61,811,1667,15661]⟩,
    ⟨6513328088001536521,7,[2,2,2,3,5,17,19,23,31,653,360924593]⟩,
    ⟨6515930469838169161,7,[2,2,2,3,3,5,11,1669,2731,360996689]⟩,
    ⟨6552445760484458161,7,[2,2,2,2,3,5,17,23,67,109,449,21294517]⟩,
    ⟨6553317038424945361,17,[2,2,2,2,3,5,11,13,23,109,277,547,709,709]⟩,
    ⟨6626815144379318881,7,[2,2,2,2,2,3,3,5,17,29,53,419,13933,30169]⟩,
    ⟨6642644830292479321,7,[2,2,2,3,3,3,5,13,43,30187,364489913]⟩,
    ⟨6653213698113058441,22,[2,2,2,3,5,7,13,17,23,53,89,101,719,4549]⟩,
    ⟨6660266613146531881,28,[2,2,2,3,5,11,1373,10069,364973057]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem primes14 (q:ℕ) (hq:q∈([6676156173383361601,6753356885046100321,6813265149163738201,6823138794424679641,6871765158395089681,6905232953687238721,6935185614228591721,6942461516088563401,7028382896086400161,7058735091122319841,7233530263187813521,7396274485357253761,7499856478739435761,7556900379721567201,7572425842860819361,7588947846519104161,7669022265670398361,7707328014498189481,7790319950658530521,7807197150945656521,7811172238914783961,7861987784714339641,7928116641102877441,7976471728846593601,8100369852326517001,8150536300391129881,8233975026729069841,8237077601515547881,8251567878558959281,8254675423545331201,8343087867612260881,8453281567457419321,8478621201862526041,8561368600889129521,8725438516133373361,8740568315709948121,8741649768066068881,8750305000082793841,8885284744516989121,8993062252102153321,9067309129953325201,9159923030388503521,9173371459937808241,9201436578833213041]:List ℕ)) : q.Prime := by
  let initial : List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,113,127,137,139,149,151,157,163,173,197,241,257,263,277,281,283,293,311,353,373,421,433,443,449,487,509,541,557,577,593,761,769,773,809,821,829,1013,1213,1277,1289,1327,1453,1597,1657,1783,1787,1889,1901,1913,2029,2099,2221,2557,2593,2663,2693,2719,2729,2819,3511,3539,3541,3607,4349,4673,4889,5087,5309,6287,7573,7963,8737,10477,10687,15901,18713,30269,30389,30649,30881,31721,31771,31957,32561,32749,48989,54949,80737,81157,92569,94961,98981,114901,144757,203653,337217,572053,890501,1907473,3720121,6024833,22782037,24947089,31422089,37680317,49237301,68368049,85169521,121115213,384610829,389163869,398198861,411175913,418130357,1858121761,1963075141,1975752661,2029418341,2090522461,2091686521]
  let rows : List (ℕ×ℕ×List ℕ):=[
    ⟨6676156173383361601,7,[2,2,2,2,2,2,3,5,5,13,31,1889,15901,114901]⟩,
    ⟨6753356885046100321,7,[2,2,2,2,2,3,3,5,17,61,421,1783,6024833]⟩,
    ⟨6813265149163738201,11,[2,2,2,3,5,5,13,17,61,83,1787,2221,2557]⟩,
    ⟨6823138794424679641,14,[2,2,2,3,5,17,113,509,1013,1889,30389]⟩,
    ⟨6871765158395089681,53,[2,2,2,2,3,5,7,13,43,59,197,4349,144757]⟩,
    ⟨6905232953687238721,19,[2,2,2,2,2,2,3,5,11,17,127,163,1858121761]⟩,
    ⟨6935185614228591721,17,[2,2,2,3,5,7,11,13,19,73,353,1453,81157]⟩,
    ⟨6942461516088563401,7,[2,2,2,3,5,5,13,17,23,1327,5087,337217]⟩,
    ⟨7028382896086400161,21,[2,2,2,2,2,3,5,13,29,43,89,113,157,572053]⟩,
    ⟨7058735091122319841,7,[2,2,2,2,2,3,5,101,1277,30649,3720121]⟩,
    ⟨7233530263187813521,7,[2,2,2,2,3,5,13,19,37,41,157,541,593,1597]⟩,
    ⟨7396274485357253761,7,[2,2,2,2,2,2,2,3,5,11,17,19,2819,384610829]⟩,
    ⟨7499856478739435761,21,[2,2,2,2,3,5,17,29,29,37,2593,22782037]⟩,
    ⟨7556900379721567201,21,[2,2,2,2,2,3,3,5,5,29,37,43,53,433,769,1289]⟩,
    ⟨7572425842860819361,13,[2,2,2,2,2,3,5,7,37,281,557,389163869]⟩,
    ⟨7588947846519104161,11,[2,2,2,2,2,3,5,47,83,101,103,1913,203653]⟩,
    ⟨7669022265670398361,69,[2,2,2,3,5,7,13,17,29,83,149,1213,94961]⟩,
    ⟨7707328014498189481,19,[2,2,2,3,3,5,13,59,59,241,1963075141]⟩,
    ⟨7790319950658530521,17,[2,2,2,3,5,37,113,139,283,4889,80737]⟩,
    ⟨7807197150945656521,19,[2,2,2,3,5,7,449,10477,1975752661]⟩,
    ⟨7811172238914783961,11,[2,2,2,3,5,13,13,31,37,577,6287,92569]⟩,
    ⟨7861987784714339641,22,[2,2,2,3,5,7,13,29,173,2099,68368049]⟩,
    ⟨7928116641102877441,7,[2,2,2,2,2,2,2,2,3,5,13,17,29,809,398198861]⟩,
    ⟨7976471728846593601,7,[2,2,2,2,2,2,3,3,5,5,53,79,3511,37680317]⟩,
    ⟨8100369852326517001,14,[2,2,2,3,5,5,5,17,293,311,31721,54949]⟩,
    ⟨8150536300391129881,13,[2,2,2,3,3,5,41,353,31771,49237301]⟩,
    ⟨8233975026729069841,31,[2,2,2,2,3,3,5,17,773,3539,7963,30881]⟩,
    ⟨8237077601515547881,7,[2,2,2,3,5,23,277,5309,2029418341]⟩,
    ⟨8251567878558959281,13,[2,2,2,2,3,3,5,17,31,257,1277,3541,18713]⟩,
    ⟨8254675423545331201,13,[2,2,2,2,2,2,2,2,2,3,5,5,7,29,83,157,821,98981]⟩,
    ⟨8343087867612260881,7,[2,2,2,2,3,5,13,2663,31957,31422089]⟩,
    ⟨8453281567457419321,11,[2,2,2,3,5,17,23,41,10687,411175913]⟩,
    ⟨8478621201862526041,7,[2,2,2,3,3,5,17,23,31,61,263,121115213]⟩,
    ⟨8561368600889129521,14,[2,2,2,2,3,5,11,17,43,71,101,151,541,7573]⟩,
    ⟨8725438516133373361,13,[2,2,2,2,3,5,17,37,373,1901,2693,30269]⟩,
    ⟨8740568315709948121,7,[2,2,2,3,5,13,53,61,829,2090522461]⟩,
    ⟨8741649768066068881,14,[2,2,2,2,3,5,13,59,137,829,418130357]⟩,
    ⟨8750305000082793841,13,[2,2,2,2,3,5,7,7,11,73,443,2091686521]⟩,
    ⟨8885284744516989121,7,[2,2,2,2,2,2,3,3,5,13,17,2029,3607,1907473]⟩,
    ⟨8993062252102153321,13,[2,2,2,3,3,3,3,3,5,17,67,32561,24947089]⟩,
    ⟨9067309129953325201,7,[2,2,2,2,3,5,5,67,487,2719,85169521]⟩,
    ⟨9159923030388503521,19,[2,2,2,2,2,3,5,7,29,47,4673,8737,48989]⟩,
    ⟨9173371459937808241,7,[2,2,2,2,3,3,3,3,5,13,37,43,101,761,890501]⟩,
    ⟨9201436578833213041,7,[2,2,2,2,3,5,17,97,157,1657,2729,32749]⟩]
  have initialPrime (p:ℕ) (mem:p∈initial) : p.Prime := by
    simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.prime_two
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes0 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes1 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes2 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes3 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes4 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes5 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes6 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes7 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes8 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes9 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes10 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
    · exact primes11 _ (by decide)
  exact certifiedPrimeRows initial rows initialPrime (by decide) q hq


set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem excludeCertifiedRange40423 {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yp : y.Prime) (yd : y∣n) (ylo : 40422<y) (phase : n.factorization y%8=4)
    (known : ∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n)
    (simple : ∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n)
    (gap : ∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (floor : 40423≤y) (cap : y<45423) : False := by
  let Branch (n y : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧ y.Prime ∧ y∣n ∧ 40422<y ∧ n.factorization y%8=4 ∧
    (∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
  let Source (n p d : ℕ) : Prop := p.Prime ∧ p∣n ∧ n.factorization p%(2*d)=d
  have start {n y : ℕ} (B : Branch n y) : Source n y 4 := ⟨B.2.1,B.2.2.1,B.2.2.2.2.1⟩

  have single {n y q : ℕ} (B : Branch n y) (qp : q.Prime)
      (q2 : q≠2) (qz : q≠65537) (qy : q≠y) (qd : q∣n) : Source n q 1 := by
    have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect B.1).1.ne'
    have pos:=qp.factorization_pos_of_dvd n0 qd
    have lt:=mt (qp.pow_dvd_iff_le_factorization n0).mpr (B.2.2.2.2.2.2.1 q qp q2 qz qy)
    exact ⟨qp,qd,by omega⟩

  have force {n y p d r : ℕ} (B : Branch n y) (s : Source n p d)
      (odd : r.Coprime 2) (div : r∣p^d+1) : r∣n :=
    component_divisor B.1 s.1 s.2.1 odd (div.trans (odd_multiple_factor s.2.2))

  have short {n y q : ℕ} (B : Branch n y) (qp : q.Prime) (q2 : q≠2) (qz : q≠65537)
      (qy : q≠y) (qd : q∣n) (lim : q<49468)
      (bad : q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    bad (B.2.2.2.2.2.2.2 q qp q2 qd (B.2.2.2.2.2.2.1 q qp q2 qz qy) lim)

  have duplicate {n y p t d r : ℕ} (B : Branch n y) (s : Source n p d) (u : Source n t 1)
      (rP : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) (odd : (r^2).Coprime 2)
      (t2 : t≠2) (tz : t≠65537) (ty : t≠y) (distinct : p≠t)
      (d1 : r∣p^d+1) (d2 : r∣1+t) : False :=
    no_second_source B.1 s.1 s.2.1 distinct u.1 u.2.1 (B.2.2.2.2.2.2.1 t u.1 t2 tz ty)
      odd d2 (B.2.2.2.2.2.2.1 r rP r2 rz ry) d1 s.2.2

  have badResidue {n y q : ℕ} (B : Branch n y) (s : Source n q 1) (q5 : q≠5)
      (bad : 3∣q+1) : False := by
    have lo := B.2.2.2.1
    have base := (single B) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by omega) (B.2.2.2.2.2.1 5 (by decide))
    exact (duplicate B) s base Nat.prime_three (by decide) (by decide) (by omega) (by decide)
       (by decide) (by decide) (by omega) q5 (by simpa only [pow_one] using bad) (by decide)
  let obstruction (y d : ℕ) : Prop :=
    let N:=(y^4+1)/2
    (1<d ∧ d<y ∧ d∣y) ∨ (1<d ∧ d∣N ∧ (d%24≠1 ∨ d^3≤N ∨ d*d∣N))
  let decidableObstruction (y d : ℕ) : Decidable (obstruction y d) := by dsimp [obstruction]; infer_instance
  let survivors (start : ℕ) (data : List ℕ) : List ℕ :=
    data.foldr (fun d rest s=>@ite _ (obstruction s d) (decidableObstruction s d)
      (rest (s+2)) (s::rest (s+2))) (fun _=>[]) start
  have neverObstructed {y N d : ℕ} (yp : y.Prime) (id : N=(y^4+1)/2) (sq : Squarefree N)
      (eligible : ∀q∈N.primeFactors, q%24=1 ∧ N<q^3) : ¬obstruction y d := by
    intro rejected
    rcases rejected with ⟨big,less,div⟩|⟨big,dv,bad⟩
    · exact Nat.not_prime_of_dvd_of_lt div big less yp
    rw [←id] at dv bad
    have npos : N≠0 := by intro e; rw [e] at sq; exact not_squarefree_zero sq
    have pd := Nat.minFac_dvd d
    have pp := Nat.minFac_prime (by omega : d≠1)
    have data := eligible d.minFac (Nat.mem_primeFactors.mpr ⟨pp,pd.trans dv,npos⟩)
    rcases bad with bad|bad|bad
    · have all (r : ℕ) (hr:r∈d.primeFactors) : r≡1 [MOD 24] := by
        obtain ⟨pr,rd,_⟩ := Nat.mem_primeFactors.mp hr
        exact (eligible r (Nat.mem_primeFactors.mpr ⟨pr,rd.trans dv,npos⟩)).1
      have res := Nat.ModEq.prod_one all
      rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd dv sq)] at res
      exact bad res
    · have le := Nat.pow_le_pow_left (Nat.minFac_le (by omega : 0<d)) 3
      omega
    · have unit := sq d bad
      have one := Nat.isUnit_iff.mp unit
      omega
  have survivors_cover {y : ℕ} (admissible : ∀d:ℕ,¬obstruction y d)
      (data : List ℕ) (start i : ℕ) (cap : i<data.length) (ig : y=start+2*i) :
      y∈survivors start data := by
    induction data generalizing start i with
    | nil => simp at cap
    | cons d ds ih =>
      cases i with
      | zero =>
        have eq : y=start := by omega
        subst start
        simp [survivors,admissible d]
      | succ i =>
        have tail := ih (start+2) i (by simpa using cap) (by omega)
        change y∈(@ite _ (obstruction start d) (decidableObstruction start d) (survivors (start+2) ds) (start::survivors (start+2) ds))
        split
        · exact tail
        · exact List.mem_cons_of_mem _ tail
  have noWitness {n y : ℕ} (B : Branch n y) (hi : y<17000000) :
      ∀ d : ℕ, ¬obstruction y d := by
    let N := (y^4+1)/2
    obtain ⟨shape,all⟩ := Components.quarticComponent B.1 B.2.2.2.2.2.1 B.2.2.2.2.2.2.2 B.2.2.2.2.2.2.1 B.2.1 B.2.2.1 B.2.2.2.1 hi B.2.2.2.2.1
    have sq : Squarefree N := by
      rcases shape with pr|⟨p,q,pp,qp,ne,eq⟩
      · exact pr.squarefree
      · change (y^4+1)/2=p*q at eq
        change Squarefree ((y^4+1)/2)
        rw [eq]
        exact (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne.ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
    intro d
    exact neverObstructed B.2.1 (N:=N) rfl sq all
  have sourceFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1) : Source n q 1 :=
    single B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2)
  have smallFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1 ∧ q<49468 ∧
        q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    short B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2.1) h.2.2.2.2.2.1 h.2.2.2.2.2.2
  have repeatedSource {n y p t d q : ℕ} (B : Branch n y) (sp : Source n p d) (st : Source n t 1)
      (pr : q.Prime) (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ (q^2).Coprime 2 ∧ t≠2 ∧ t≠65537 ∧ t≠y ∧
        p≠t ∧ q∣p^d+1 ∧ q∣1+t) : False := by
    obtain ⟨q2,qz,qy,co,t2,tz,ty,ne,dp,dt⟩:=h
    exact duplicate B sp st pr q2 qz qy co t2 tz ty ne dp dt
  have candidatesInSpan {n y : ℕ} (B : Branch n y) (start stop : ℕ) (data kept : List ℕ)
      (size : 2<start ∧ stop≤17000000 ∧ start%2=1 ∧ stop=start+2*data.length)
      (checked : survivors start data=kept) (low : start≤y) (high : y<stop) : y∈kept := by
    obtain ⟨large,cap,parity,len⟩ := size
    have admissible := noWitness B (high.trans_le cap)
    have odd := B.2.1.eq_two_or_odd.resolve_left (ne_of_gt (large.trans_le low))
    let i := (y-start)/2
    have bound : i<data.length := by dsimp [i]; clear * - low high len; omega
    have eq : y=start+2*i := by dsimp [i]; clear * - low odd parity; omega
    rw [←checked]
    exact survivors_cover admissible data start i bound eq
  have remove40427 {n : ℕ} (B : Branch n 40427) : False := by
    have s1335537424180572121 : Source n 1335537424180572121 1 := sourceFromShift B (primes11 1335537424180572121 (by decide)) (start B) (by decide)
    have s667768712090286061 : Source n 667768712090286061 1 := sourceFromShift B (primes11 667768712090286061 (by decide)) s1335537424180572121 (by decide)
    exact smallFromShift B (primes0 43 (by decide)) s667768712090286061 (by decide)

  have remove40531 {n : ℕ} (B : Branch n 40531) : False := by
    have s1349333430254282761 : Source n 1349333430254282761 1 := sourceFromShift B (primes11 1349333430254282761 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes4 7177 (by decide)) s1349333430254282761 (by decide)

  have remove40591 {n : ℕ} (B : Branch n 40591) : False := by
    have s1357341123804288481 : Source n 1357341123804288481 1 := sourceFromShift B (primes11 1357341123804288481 (by decide)) (start B) (by decide)
    have s3967 : Source n 3967 1 := (single B) (primes3 3967 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 3967 (by decide))
    exact repeatedSource B s1357341123804288481 s3967 (primes0 31 (by decide)) (by decide)

  have remove40597 {n : ℕ} (B : Branch n 40597) : False := by
    have s410981449 : Source n 410981449 1 := sourceFromShift B (primes10 410981449 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 5 (primes0 5 (by decide)) (by decide) (by decide) (by decide) ((force B) s410981449 (by decide) (by decide))

  have remove40627 {n : ℕ} (B : Branch n 40627) : False := by
    have s1651033 : Source n 1651033 1 := sourceFromShift B (primes8 1651033 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1651033 s223 (primes0 7 (by decide)) (by decide)

  have remove40637 {n : ℕ} (B : Branch n 40637) : False := by
    have s1363504451512480681 : Source n 1363504451512480681 1 := sourceFromShift B (primes11 1363504451512480681 (by decide)) (start B) (by decide)
    have s161059 : Source n 161059 1 := sourceFromShift B (primes7 161059 (by decide)) s1363504451512480681 (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s161059 s19 (primes0 5 (by decide)) (by decide)

  have remove40801 {n : ℕ} (B : Branch n 40801) : False := by
    have s1385649004418001601 : Source n 1385649004418001601 1 := sourceFromShift B (primes11 1385649004418001601 (by decide)) (start B) (by decide)
    have s492906181 : Source n 492906181 1 := sourceFromShift B (primes10 492906181 (by decide)) s1385649004418001601 (by decide)
    exact B.2.2.2.2.2.2.1 41 (primes0 41 (by decide)) (by decide) (by decide) (by decide) ((force B) s492906181 (by decide) (by decide))

  have remove40847 {n : ℕ} (B : Branch n 40847) : False := by
    have s1391908432171676641 : Source n 1391908432171676641 1 := sourceFromShift B (primes11 1391908432171676641 (by decide)) (start B) (by decide)
    have s695954216085838321 : Source n 695954216085838321 1 := sourceFromShift B (primes11 695954216085838321 (by decide)) s1391908432171676641 (by decide)
    have s142364023 : Source n 142364023 1 := sourceFromShift B (primes10 142364023 (by decide)) s695954216085838321 (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s142364023 (by decide)

  have remove40993 {n : ℕ} (B : Branch n 40993) : False := by
    have s11394241 : Source n 11394241 1 := sourceFromShift B (primes9 11394241 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 113 (by decide)) s11394241 (by decide)

  have remove41113 {n : ℕ} (B : Branch n 41113) : False := by
    have s1428521158466077681 : Source n 1428521158466077681 1 := sourceFromShift B (primes11 1428521158466077681 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 853 (by decide)) s1428521158466077681 (by decide)

  have remove41179 {n : ℕ} (B : Branch n 41179) : False := by
    have s1437716271574110841 : Source n 1437716271574110841 1 := sourceFromShift B (primes11 1437716271574110841 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 739 (by decide)) s1437716271574110841 (by decide)

  have remove41213 {n : ℕ} (B : Branch n 41213) : False := by
    have s1442470435311127081 : Source n 1442470435311127081 1 := sourceFromShift B (primes11 1442470435311127081 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1442470435311127081 s223 (primes0 7 (by decide)) (by decide)

  have remove41221 {n : ℕ} (B : Branch n 41221) : False := by
    have s1443590773452323641 : Source n 1443590773452323641 1 := sourceFromShift B (primes11 1443590773452323641 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes3 4231 (by decide)) s1443590773452323641 (by decide)

  have remove41281 {n : ℕ} (B : Branch n 41281) : False := by
    have s1452014124859781761 : Source n 1452014124859781761 1 := sourceFromShift B (primes11 1452014124859781761 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 79 (primes0 79 (by decide)) (by decide) (by decide) (by decide) ((force B) s1452014124859781761 (by decide) (by decide))

  have remove41299 {n : ℕ} (B : Branch n 41299) : False := by
    have s1454548303172987401 : Source n 1454548303172987401 1 := sourceFromShift B (primes11 1454548303172987401 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 67 (by decide)) s1454548303172987401 (by decide)

  have remove41357 {n : ℕ} (B : Branch n 41357) : False := by
    have s1462736558370649801 : Source n 1462736558370649801 1 := sourceFromShift B (primes11 1462736558370649801 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 313 (by decide)) s1462736558370649801 (by decide)

  have remove41389 {n : ℕ} (B : Branch n 41389) : False := by
    have s1467268988089280521 : Source n 1467268988089280521 1 := sourceFromShift B (primes11 1467268988089280521 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 43 (by decide)) s1467268988089280521 (by decide)

  have remove41399 {n : ℕ} (B : Branch n 41399) : False := by
    have s1468687530053797201 : Source n 1468687530053797201 1 := sourceFromShift B (primes11 1468687530053797201 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s1468687530053797201 s607 (primes0 19 (by decide)) (by decide)

  have remove41411 {n : ℕ} (B : Branch n 41411) : False := by
    have s7354141009 : Source n 7354141009 1 := sourceFromShift B (primes11 7354141009 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s7354141009 s19 (primes0 5 (by decide)) (by decide)

  have remove41543 {n : ℕ} (B : Branch n 41543) : False := by
    have s3300217 : Source n 3300217 1 := sourceFromShift B (primes8 3300217 (by decide)) (start B) (by decide)
    have s1650109 : Source n 1650109 1 := sourceFromShift B (primes8 1650109 (by decide)) s3300217 (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s1650109 s19 (primes0 5 (by decide)) (by decide)

  have remove41603 {n : ℕ} (B : Branch n 41603) : False := by
    have s1497850951303366441 : Source n 1497850951303366441 1 := sourceFromShift B (primes11 1497850951303366441 (by decide)) (start B) (by decide)
    have s63103 : Source n 63103 1 := sourceFromShift B (primes6 63103 (by decide)) s1497850951303366441 (by decide)
    exact smallFromShift B (primes0 17 (by decide)) s63103 (by decide)

  have remove41609 {n : ℕ} (B : Branch n 41609) : False := by
    have s4202641 : Source n 4202641 1 := sourceFromShift B (primes8 4202641 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 67 (by decide)) s4202641 (by decide)

  have remove41681 {n : ℕ} (B : Branch n 41681) : False := by
    have s1509115653601894561 : Source n 1509115653601894561 1 := sourceFromShift B (primes11 1509115653601894561 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1509115653601894561 s223 (primes0 7 (by decide)) (by decide)

  have remove41759 {n : ℕ} (B : Branch n 41759) : False := by
    have s1841713 : Source n 1841713 1 := sourceFromShift B (primes8 1841713 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s1841713 (by decide) (by decide))

  have remove42023 {n : ℕ} (B : Branch n 42023) : False := by
    have s4738609 : Source n 4738609 1 := sourceFromShift B (primes8 4738609 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s4738609 s19 (primes0 5 (by decide)) (by decide)

  have remove42071 {n : ℕ} (B : Branch n 42071) : False := by
    have s1566395203049229841 : Source n 1566395203049229841 1 := sourceFromShift B (primes11 1566395203049229841 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 79 (by decide)) s1566395203049229841 (by decide)

  have remove42157 {n : ℕ} (B : Branch n 42157) : False := by
    have s1579242399882798601 : Source n 1579242399882798601 1 := sourceFromShift B (primes11 1579242399882798601 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1579242399882798601 s223 (primes0 7 (by decide)) (by decide)

  have remove42197 {n : ℕ} (B : Branch n 42197) : False := by
    have s1585244692192401241 : Source n 1585244692192401241 1 := sourceFromShift B (primes11 1585244692192401241 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s1585244692192401241 s607 (primes0 19 (by decide)) (by decide)

  have remove42221 {n : ℕ} (B : Branch n 42221) : False := by
    have s13018081 : Source n 13018081 1 := sourceFromShift B (primes9 13018081 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s13018081 s223 (primes0 7 (by decide)) (by decide)

  have remove42283 {n : ℕ} (B : Branch n 42283) : False := by
    have s1598207546070831961 : Source n 1598207546070831961 1 := sourceFromShift B (primes11 1598207546070831961 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1598207546070831961 s223 (primes0 7 (by decide)) (by decide)

  have remove42299 {n : ℕ} (B : Branch n 42299) : False := by
    have s1600627983483785401 : Source n 1600627983483785401 1 := sourceFromShift B (primes11 1600627983483785401 (by decide)) (start B) (by decide)
    have s800313991741892701 : Source n 800313991741892701 1 := sourceFromShift B (primes11 800313991741892701 (by decide)) s1600627983483785401 (by decide)
    exact smallFromShift B (primes0 23 (by decide)) s800313991741892701 (by decide)

  have remove42359 {n : ℕ} (B : Branch n 42359) : False := by
    have s1609729117092592081 : Source n 1609729117092592081 1 := sourceFromShift B (primes11 1609729117092592081 (by decide)) (start B) (by decide)
    have s85201 : Source n 85201 1 := sourceFromShift B (primes7 85201 (by decide)) s1609729117092592081 (by decide)
    exact smallFromShift B (primes0 13 (by decide)) s85201 (by decide)

  have remove42433 {n : ℕ} (B : Branch n 42433) : False := by
    have s1621007236713970561 : Source n 1621007236713970561 1 := sourceFromShift B (primes11 1621007236713970561 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 139 (by decide)) s1621007236713970561 (by decide)

  have remove42437 {n : ℕ} (B : Branch n 42437) : False := by
    have s1621618548272631481 : Source n 1621618548272631481 1 := sourceFromShift B (primes11 1621618548272631481 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1621618548272631481 s223 (primes0 7 (by decide)) (by decide)

  have remove42571 {n : ℕ} (B : Branch n 42571) : False := by
    have s1642197596353890841 : Source n 1642197596353890841 1 := sourceFromShift B (primes11 1642197596353890841 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1642197596353890841 s223 (primes0 7 (by decide)) (by decide)

  have remove42641 {n : ℕ} (B : Branch n 42641) : False := by
    have s1653025406140162081 : Source n 1653025406140162081 1 := sourceFromShift B (primes11 1653025406140162081 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1653025406140162081 s223 (primes0 7 (by decide)) (by decide)

  have remove42697 {n : ℕ} (B : Branch n 42697) : False := by
    have s1661726134378524241 : Source n 1661726134378524241 1 := sourceFromShift B (primes11 1661726134378524241 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1661726134378524241 s223 (primes0 7 (by decide)) (by decide)

  have remove42709 {n : ℕ} (B : Branch n 42709) : False := by
    have s1663595035865729881 : Source n 1663595035865729881 1 := sourceFromShift B (primes11 1663595035865729881 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 157 (by decide)) s1663595035865729881 (by decide)

  have remove42743 {n : ℕ} (B : Branch n 42743) : False := by
    have s1668898818169237201 : Source n 1668898818169237201 1 := sourceFromShift B (primes11 1668898818169237201 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 127 (by decide)) s1668898818169237201 (by decide)

  have remove42901 {n : ℕ} (B : Branch n 42901) : False := by
    have s1693712396749315801 : Source n 1693712396749315801 1 := sourceFromShift B (primes11 1693712396749315801 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 163 (by decide)) s1693712396749315801 (by decide)

  have remove42929 {n : ℕ} (B : Branch n 42929) : False := by
    have s1698138437659359841 : Source n 1698138437659359841 1 := sourceFromShift B (primes11 1698138437659359841 (by decide)) (start B) (by decide)
    have s849069218829679921 : Source n 849069218829679921 1 := sourceFromShift B (primes11 849069218829679921 (by decide)) s1698138437659359841 (by decide)
    exact smallFromShift B (primes0 197 (by decide)) s849069218829679921 (by decide)

  have remove42943 {n : ℕ} (B : Branch n 42943) : False := by
    have s22002217 : Source n 22002217 1 := sourceFromShift B (primes9 22002217 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s22002217 s223 (primes0 7 (by decide)) (by decide)

  have remove42953 {n : ℕ} (B : Branch n 42953) : False := by
    have s1701939086396661841 : Source n 1701939086396661841 1 := sourceFromShift B (primes11 1701939086396661841 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s1701939086396661841 (by decide)

  have remove43003 {n : ℕ} (B : Branch n 43003) : False := by
    have s24349561 : Source n 24349561 1 := sourceFromShift B (primes9 24349561 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 107 (by decide)) s24349561 (by decide)

  have remove43067 {n : ℕ} (B : Branch n 43067) : False := by
    have s1720079364358693561 : Source n 1720079364358693561 1 := sourceFromShift B (primes11 1720079364358693561 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1720079364358693561 s223 (primes0 7 (by decide)) (by decide)

  have remove43151 {n : ℕ} (B : Branch n 43151) : False := by
    have s1733538387500728801 : Source n 1733538387500728801 1 := sourceFromShift B (primes11 1733538387500728801 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1733538387500728801 s223 (primes0 7 (by decide)) (by decide)

  have remove43207 {n : ℕ} (B : Branch n 43207) : False := by
    have s576708350017 : Source n 576708350017 1 := sourceFromShift B (primes11 576708350017 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 181 (by decide)) s576708350017 (by decide)

  have remove43271 {n : ℕ} (B : Branch n 43271) : False := by
    have s1752902385539736241 : Source n 1752902385539736241 1 := sourceFromShift B (primes11 1752902385539736241 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1752902385539736241 s223 (primes0 7 (by decide)) (by decide)

  have remove43313 {n : ℕ} (B : Branch n 43313) : False := by
    have s1759717957971504481 : Source n 1759717957971504481 1 := sourceFromShift B (primes11 1759717957971504481 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1759717957971504481 s223 (primes0 7 (by decide)) (by decide)

  have remove43391 {n : ℕ} (B : Branch n 43391) : False := by
    have s1772428157369806081 : Source n 1772428157369806081 1 := sourceFromShift B (primes11 1772428157369806081 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 61 (by decide)) s1772428157369806081 (by decide)

  have remove43411 {n : ℕ} (B : Branch n 43411) : False := by
    have s1775698243735818121 : Source n 1775698243735818121 1 := sourceFromShift B (primes11 1775698243735818121 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1775698243735818121 s223 (primes0 7 (by decide)) (by decide)

  have remove43441 {n : ℕ} (B : Branch n 43441) : False := by
    have s9294793 : Source n 9294793 1 := sourceFromShift B (primes9 9294793 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 43 (by decide)) s9294793 (by decide)

  have remove43541 {n : ℕ} (B : Branch n 43541) : False := by
    have s1797064235614289881 : Source n 1797064235614289881 1 := sourceFromShift B (primes11 1797064235614289881 (by decide)) (start B) (by decide)
    have s8991757 : Source n 8991757 1 := sourceFromShift B (primes9 8991757 (by decide)) s1797064235614289881 (by decide)
    exact smallFromShift B (primes0 23 (by decide)) s8991757 (by decide)

  have remove43633 {n : ℕ} (B : Branch n 43633) : False := by
    have s1812300876866619361 : Source n 1812300876866619361 1 := sourceFromShift B (primes11 1812300876866619361 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes6 37087 (by decide)) s1812300876866619361 (by decide)

  have remove43669 {n : ℕ} (B : Branch n 43669) : False := by
    have s1818289336996998361 : Source n 1818289336996998361 1 := sourceFromShift B (primes11 1818289336996998361 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1818289336996998361 s223 (primes0 7 (by decide)) (by decide)

  have remove43759 {n : ℕ} (B : Branch n 43759) : False := by
    have s1833325416352853281 : Source n 1833325416352853281 1 := sourceFromShift B (primes11 1833325416352853281 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s1833325416352853281 s607 (primes0 19 (by decide)) (by decide)

  have remove43787 {n : ℕ} (B : Branch n 43787) : False := by
    have s1838022269784637081 : Source n 1838022269784637081 1 := sourceFromShift B (primes11 1838022269784637081 (by decide)) (start B) (by decide)
    have s2064919 : Source n 2064919 1 := sourceFromShift B (primes8 2064919 (by decide)) s1838022269784637081 (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s2064919 s19 (primes0 5 (by decide)) (by decide)

  have remove43789 {n : ℕ} (B : Branch n 43789) : False := by
    have s1838358104293131721 : Source n 1838358104293131721 1 := sourceFromShift B (primes11 1838358104293131721 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1838358104293131721 s223 (primes0 7 (by decide)) (by decide)

  have remove43933 {n : ℕ} (B : Branch n 43933) : False := by
    have s1862659389654931561 : Source n 1862659389654931561 1 := sourceFromShift B (primes11 1862659389654931561 (by decide)) (start B) (by decide)
    have s1369393 : Source n 1369393 1 := sourceFromShift B (primes8 1369393 (by decide)) s1862659389654931561 (by decide)
    exact smallFromShift B (primes0 13 (by decide)) s1369393 (by decide)

  have remove43969 {n : ℕ} (B : Branch n 43969) : False := by
    have s1868772170866853761 : Source n 1868772170866853761 1 := sourceFromShift B (primes11 1868772170866853761 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s1868772170866853761 (by decide)

  have remove44017 {n : ℕ} (B : Branch n 44017) : False := by
    have s1876945934944385761 : Source n 1876945934944385761 1 := sourceFromShift B (primes11 1876945934944385761 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s1876945934944385761 (by decide)

  have remove44027 {n : ℕ} (B : Branch n 44027) : False := by
    have s1878652171764369721 : Source n 1878652171764369721 1 := sourceFromShift B (primes11 1878652171764369721 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s1878652171764369721 (by decide) (by decide))

  have remove44059 {n : ℕ} (B : Branch n 44059) : False := by
    have s1884119947727410681 : Source n 1884119947727410681 1 := sourceFromShift B (primes11 1884119947727410681 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s1884119947727410681 s607 (primes0 19 (by decide)) (by decide)

  have remove44101 {n : ℕ} (B : Branch n 44101) : False := by
    have s15833161 : Source n 15833161 1 := sourceFromShift B (primes9 15833161 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes2 2153 (by decide)) s15833161 (by decide)

  have remove44179 {n : ℕ} (B : Branch n 44179) : False := by
    have s1904730471351144841 : Source n 1904730471351144841 1 := sourceFromShift B (primes11 1904730471351144841 (by decide)) (start B) (by decide)
    have s699671107 : Source n 699671107 1 := sourceFromShift B (primes10 699671107 (by decide)) s1904730471351144841 (by decide)
    exact smallFromShift B (primes0 17 (by decide)) s699671107 (by decide)

  have remove44257 {n : ℕ} (B : Branch n 44257) : False := by
    have s1918217684537419201 : Source n 1918217684537419201 1 := sourceFromShift B (primes11 1918217684537419201 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1918217684537419201 s223 (primes0 7 (by decide)) (by decide)

  have remove44267 {n : ℕ} (B : Branch n 44267) : False := by
    have s1919951980059404761 : Source n 1919951980059404761 1 := sourceFromShift B (primes12 1919951980059404761 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 43 (by decide)) s1919951980059404761 (by decide)

  have remove44371 {n : ℕ} (B : Branch n 44371) : False := by
    have s1938058450103890441 : Source n 1938058450103890441 1 := sourceFromShift B (primes12 1938058450103890441 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 61 (by decide)) s1938058450103890441 (by decide)

  have remove44449 {n : ℕ} (B : Branch n 44449) : False := by
    have s1951722116588193601 : Source n 1951722116588193601 1 := sourceFromShift B (primes12 1951722116588193601 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 61 (by decide)) s1951722116588193601 (by decide)

  have remove44507 {n : ℕ} (B : Branch n 44507) : False := by
    have s1961929018127278201 : Source n 1961929018127278201 1 := sourceFromShift B (primes12 1961929018127278201 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s1961929018127278201 (by decide)

  have remove44741 {n : ℕ} (B : Branch n 44741) : False := by
    have s2003515705666820281 : Source n 2003515705666820281 1 := sourceFromShift B (primes12 2003515705666820281 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2003515705666820281 s223 (primes0 7 (by decide)) (by decide)

  have remove44773 {n : ℕ} (B : Branch n 44773) : False := by
    have s1398920953 : Source n 1398920953 1 := sourceFromShift B (primes10 1398920953 (by decide)) (start B) (by decide)
    have s699460477 : Source n 699460477 1 := sourceFromShift B (primes10 699460477 (by decide)) s1398920953 (by decide)
    exact smallFromShift B (primes0 17 (by decide)) s699460477 (by decide)

  have remove44777 {n : ℕ} (B : Branch n 44777) : False := by
    have s2009971856850456721 : Source n 2009971856850456721 1 := sourceFromShift B (primes12 2009971856850456721 (by decide)) (start B) (by decide)
    have s666178651 : Source n 666178651 1 := sourceFromShift B (primes10 666178651 (by decide)) s2009971856850456721 (by decide)
    have s166544663 : Source n 166544663 1 := sourceFromShift B (primes10 166544663 (by decide)) s666178651 (by decide)
    exact (badResidue B) s166544663 (by decide) (by decide)

  have remove44927 {n : ℕ} (B : Branch n 44927) : False := by
    have s21762649 : Source n 21762649 1 := sourceFromShift B (primes9 21762649 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 5 (primes0 5 (by decide)) (by decide) (by decide) (by decide) ((force B) s21762649 (by decide) (by decide))

  have remove44983 {n : ℕ} (B : Branch n 44983) : False := by
    have s2047216005232871761 : Source n 2047216005232871761 1 := sourceFromShift B (primes12 2047216005232871761 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes2 1423 (by decide)) s2047216005232871761 (by decide)

  have remove45259 {n : ℕ} (B : Branch n 45259) : False := by
    have s2097924332983040281 : Source n 2097924332983040281 1 := sourceFromShift B (primes12 2097924332983040281 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2097924332983040281 s223 (primes0 7 (by decide)) (by decide)

  have remove45361 {n : ℕ} (B : Branch n 45361) : False := by
    have s13760569 : Source n 13760569 1 := sourceFromShift B (primes9 13760569 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s13760569 s19 (primes0 5 (by decide)) (by decide)

  have span40423 {n y : ℕ} (B : Branch n y) (low : 40423≤y) (high : y<40623) : False := by
    let data : List ℕ := [41,3,0,41,3,1601,5,3,7,37,3,5,11,3,19,7,3,23,6089,3,43,5,3,11,128393,3,5,17,3,7,89,3,193,19,3,73,5,3,97,101,3,5,89,3,17,11,3,31,17,3,7,5,3,78721,0,3,5,7,3,71,17,3,13,23,3,107,5,3,82370993,47,3,5,113,3,29,13,3,17,7,3,617,5,3,37,0,3,5,0,3,11,19,3,7,137353,3,17,5,3,151,7]
    have hy := candidatesInSpan B 40423 _ data [40427,40531,40591,40597] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove40427 B
    · exact remove40531 B
    · exact remove40591 B
    · exact remove40597 B

  have span40623 {n y : ℕ} (B : Branch n y) (low : 40623≤y) (high : y<40823) : False := by
    let data : List ℕ := [3,5,0,3,41,179,3,0,17,3,97,5,3,7,13,3,5,109,3,73,7,3,11,67,3,89,5,3,19,17,3,5,23,3,7,97,3,3329,41,3,13,5,3,179684081,11,3,5,19,3,43,193,3,139,13,3,7,5,3,2393,131,3,5,7,3,17,83,3,53,241,3,233,5,3,59,70297,3,5,11,3,13,17,3,97,7,3,19,5,3,11,0,3,5,13,3,37,1481,3,7,17,3]
    have hy := candidatesInSpan B 40623 _ data [40627,40637,40801] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove40627 B
    · exact remove40637 B
    · exact remove40801 B

  have span40823 {n y : ℕ} (B : Branch n y) (low : 40823≤y) (high : y<41023) : False := by
    let data : List ℕ := [953,5,3,73,7,3,5,97,3,1201,11,3,0,17,3,17,5,3,7,29,3,5,137,3,23,7,3,41,1249,3,17,5,3,31,103,3,5,5857,3,7,89,3,19,11,3,163,5,3,17,151,3,5,17,3,11,1409,3,13,78736961,3,7,5,3,5113,31,3,5,7,3,17,13,3,71,53,3,41,5,3,43,107,3,5,17,3,179,0,3,11,7,3,131,5,3,23,1279193,3,5,89,3,17]
    have hy := candidatesInSpan B 40823 _ data [40847,40993] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove40847 B
    · exact remove40993 B

  have span41023 {n y : ℕ} (B : Branch n y) (low : 41023≤y) (high : y<41223) : False := by
    let data : List ℕ := [17,3,7,89,3,37,5,3,32969,7,3,5,17,3,2633,61,3,17,19,3,11,5,3,7,67,3,5,73,3,17,7,3,181,17,3,13,5,3,73,23,3,5,11,3,7,0,3,673,13,3,17,5,3,11,17,3,5,31,3,137,24113,3,23,17,3,7,5,3,79,41,3,5,7,3,13,11,3,1009,0,3,17,5,3,17,17,3,5,13,3,113,241,3,89,7,3,0,5,3,47,0]
    have hy := candidatesInSpan B 41023 _ data [41113,41179,41213,41221] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove41113 B
    · exact remove41179 B
    · exact remove41213 B
    · exact remove41221 B

  have span41223 {n y : ℕ} (B : Branch n y) (low : 41223≤y) (high : y<41423) : False := by
    let data : List ℕ := [3,5,17,3,353,17,3,7,11,3,41,5,3,13,7,3,5,17,3,11,113,3,29,31376897,3,149,5,3,7,0,3,5,19,3,157,7,3,61,0,3,103,5,3,101,109,3,5,79,3,7,31,3,11,37,3,89,5,3,67,8017,3,5,173,3,60601,13,3,0,59,3,7,5,3,41,11,3,5,7,3,73,29,3,17,0,3,11,5,3,0,19,3,5,47,3,0,41,3,83,7,3]
    have hy := candidatesInSpan B 41223 _ data [41281,41299,41357,41389,41399,41411] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact remove41281 B
    · exact remove41299 B
    · exact remove41357 B
    · exact remove41389 B
    · exact remove41399 B
    · exact remove41411 B

  have span41423 {n y : ℕ} (B : Branch n y) (low : 41423≤y) (high : y<41623) : False := by
    let data : List ℕ := [23,5,3,17,13,3,5,11,3,29,10657,3,7,181,3,113,5,3,11,7,3,5,2473,3,113,67,3,19,1609,3,13,5,3,7,23321,3,5,17,3,47,7,3,10937,13,3,199457,5,3,41,137,3,5,131,3,7,41,3,73,17,3,0,5,3,97,37,3,5,29,3,13,89,3,197,11,3,7,5,3,20770697,43,3,5,7,3,11,41113,3,17,17,3,0,5,3,0,93497,3,5,1217,3,7312841]
    have hy := candidatesInSpan B 41423 _ data [41543,41603,41609] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove41543 B
    · exact remove41603 B
    · exact remove41609 B

  have span41623 {n y : ℕ} (B : Branch n y) (low : 41623≤y) (high : y<41823) : False := by
    let data : List ℕ := [107,3,4801,7,3,17,5,3,13,17,3,5,433,3,3753569,23,3,7,17,3,61,5,3,17,7,3,5,71,3,0,73,3,409,47,3,173,5,3,7,11,3,5,179,3,53,7,3,13,233,3,11,5,3,89,29,3,5,17,3,7,13,3,109,83,3,43,5,3,0,17,3,5,11,3,17,37,3,17,41,3,7,5,3,11,23,3,5,7,3,17,17,3,97,281,3,5113,5,3,19,13]
    have hy := candidatesInSpan B 41623 _ data [41681,41759] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove41681 B
    · exact remove41759 B

  have span41823 {n y : ℕ} (B : Branch n y) (low : 41823≤y) (high : y<42023) : False := by
    let data : List ℕ := [3,5,151,3,59,11,3,17,7,3,233,5,3,449,73,3,5,19,3,41,17,3,7,149,3,13,5,3,17,7,3,5,257,3,163,15569,3,17,11,3,17,5,3,7,1387121,3,5,167,3,11,7,3,517309889,23,3,19,5,3,17,17,3,5,17,3,7,73,3,41,8617361,3,29,5,3,577,19,3,5,13,3,17,641,3,11,199,3,7,5,3,17,97,3,5,7,3,43,12289,3,3793,1225409,3]
    have hy := candidatesInSpan B 41823 _ data [] (by decide) (by decide) low high
    exact (List.not_mem_nil hy)

  have span42023 {n y : ℕ} (B : Branch n y) (low : 42023≤y) (high : y<42223) : False := by
    let data : List ℕ := [0,5,3,13,11,3,5,127,3,17,17,3,19,7,3,11,5,3,137,281,3,5,23,3,0,17,3,7,29,3,17,5,3,1489,7,3,5,11,3,17,71,3,13,17,3,23,5,3,7,73,3,5,103,3,73,7,3,29,9041,3,17,5,3,113,61,3,5,0,3,7,11,3,149,17,3,181,5,3,17,857,3,5,3769,3,31,113,3,0,19,3,7,5,3,17,13,3,5,7,3,0]
    have hy := candidatesInSpan B 42023 _ data [42023,42071,42157,42197,42221] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove42023 B
    · exact remove42071 B
    · exact remove42157 B
    · exact remove42197 B
    · exact remove42221 B

  have span42223 {n y : ℕ} (B : Branch n y) (low : 42223≤y) (high : y<42423) : False := by
    let data : List ℕ := [89,3,41,11,3,157,5,3,281,53,3,5,83,3,11,29,3,41,7,3,13,5,3,43,41,3,5,67,3,17,0,3,7,13,3,13841,5,3,0,7,3,5,577,3,29,17,3,11,101,3,137,5,3,7,113,3,5,171641,3,13,7,3,17,17,3,41,5,3,0,11,3,5,13,3,7,17,3,31,17,3,11,5,3,19,41,3,5,41,3,109,73,3,17,257,3,7,5,3,13,59]
    have hy := candidatesInSpan B 42223 _ data [42283,42299,42359] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove42283 B
    · exact remove42299 B
    · exact remove42359 B

  have span42423 {n y : ℕ} (B : Branch n y) (low : 42423≤y) (high : y<42623) : False := by
    let data : List ℕ := [3,5,7,3,151,0,3,0,31,3,313,5,3,11,17,3,5,17,3,401,673,3,1777,7,3,41,5,3,107,23,3,5,575441,3,17,11,3,7,857,3,19,5,3,17,7,3,5,17,3,101,13,3,23,71,3,97,5,3,7,19,3,5,157,3,17,7,3,113,11,3,31,5,3,73,0,3,5,17,3,7,97,3,37,97456649,3,191,5,3,41,13,3,5,137,3,17,43,3,19,17,3]
    have hy := candidatesInSpan B 42423 _ data [42433,42437,42571] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove42433 B
    · exact remove42437 B
    · exact remove42571 B

  have span42623 {n y : ℕ} (B : Branch n y) (low : 42623≤y) (high : y<42823) : False := by
    let data : List ℕ := [7,5,3,47,89,3,5,7,3,0,41,3,11,241,3,13,5,3,29,37,3,5,41,3,71,139,3,332393,7,3,73,5,3,17,11,3,5,0,3,311033,137,3,7,0,3,11,5,3,17,7,3,5,73,3,13,151,3,6257,79,3,0,5,3,7,457,3,5,11,3,61,7,3,32537,19,3,4100489,5,3,11,179,3,5,17,3,7,1721,3,17,127,3,23,5,3,13,31,3,5,47,3,17]
    have hy := candidatesInSpan B 42623 _ data [42641,42697,42709,42743] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove42641 B
    · exact remove42697 B
    · exact remove42709 B
    · exact remove42743 B

  have span42823 {n y : ℕ} (B : Branch n y) (low : 42823≤y) (high : y<43023) : False := by
    let data : List ℕ := [11,3,113,73,3,7,5,3,43889,73,3,5,7,3,73,707249,3,17,17,3,14057,5,3,163,43,3,5,53,3,137,19,3,13,7,3,59,5,3,17,0,3,5,107,3,11,13,3,7,167,3,17,5,3,0,7,3,5,24001,3,23,0,3,67,29,3,0,5,3,7,17,3,5,17,3,97,7,3,11,13841,3,53,5,3,35969,13,3,5,19,3,7,0,3,29,41,3,2633,5,3,17,11]
    have hy := candidatesInSpan B 42823 _ data [42901,42929,42943,42953,43003] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove42901 B
    · exact remove42929 B
    · exact remove42943 B
    · exact remove42953 B
    · exact remove43003 B

  have span43023 {n y : ℕ} (B : Branch n y) (low : 43023≤y) (high : y<43223) : False := by
    let data : List ℕ := [3,5,17,3,37,23,3,521,193,3,7,5,3,1331921,337,3,5,7,3,17,17,3,0,13,3,19,5,3,23,67,3,5,11,3,41,17,3,71,7,3,17,5,3,11,19,3,5,233,3,13,29,3,7,17,3,73,5,3,179,7,3,5,13,3,0,11,3,103,41,3,17,5,3,7,23,3,5,89,3,29,7,3,19,17,3,47,5,3,13,857,3,5,0,3,7,79,3,23,11,3]
    have hy := candidatesInSpan B 43023 _ data [43067,43151,43207] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove43067 B
    · exact remove43151 B
    · exact remove43207 B

  have span43223 {n y : ℕ} (B : Branch n y) (low : 43223≤y) (high : y<43423) : False := by
    let data : List ℕ := [17,5,3,139,17,3,5,769,3,11,83,3,59,61,3,7,5,3,181,113,3,5,7,3,0,109,3,13,113,3,415073,5,3,73,17,3,5,29,3,19,13,3,11,7,3,0,5,3,313,1657,3,5,37,3,17,17,3,7,19,3,89,5,3,67,7,3,5,191,3,131,103,3,17,31,3,11,5,3,7,13,3,5,43,3,0,7,3,4409,17,3,17,5,3,83,0,3,5,11,3,7]
    have hy := candidatesInSpan B 43223 _ data [43271,43313,43391,43411] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove43271 B
    · exact remove43313 B
    · exact remove43391 B
    · exact remove43411 B

  have span43423 {n y : ℕ} (B : Branch n y) (low : 43423≤y) (high : y<43623) : False := by
    let data : List ℕ := [173,3,17,137,3,13,5,3,11,0,3,5,23,3,7537,19,3,41,13,3,7,5,3,17,29,3,5,7,3,45289,11,3,41,157,3,23,5,3,162593,41,3,5,139,3,13,53,3,18713,7,3,71,5,3,19,101,3,5,13,3,0,1913969,3,7,11,3,97,5,3,43,7,3,5,19,3,11,17,3,10993,17,3,41,5,3,7,73,3,5,17,3,59,7,3,17,193,3,17,5,3,53,181]
    have hy := candidatesInSpan B 43423 _ data [43441,43541] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove43441 B
    · exact remove43541 B

  have span43623 {n y : ℕ} (B : Branch n y) (low : 43623≤y) (high : y<43823) : False := by
    let data : List ℕ := [3,5,41,3,7,0,3,11,17,3,19,5,3,36958433,41,3,5,149,3,193,47,3,13,0,3,7,5,3,31,11,3,5,7,3,1153,13,3,37,89,3,11,5,3,109,89,3,5,73,3,521,23,3,73,7,3,101,5,3,191,17,3,5,11,3,67,31121,3,7,0,3,107,5,3,11,7,3,5,17,3,16481,17,3,0,0,3,769,5,3,7,17,3,5,71,3,193,7,3,43,29,3]
    have hy := candidatesInSpan B 43623 _ data [43633,43669,43759,43787,43789] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove43633 B
    · exact remove43669 B
    · exact remove43759 B
    · exact remove43787 B
    · exact remove43789 B

  have span43823 {n y : ℕ} (B : Branch n y) (low : 43823≤y) (high : y<44023) : False := by
    let data : List ℕ := [13,5,3,41,53,3,5,59,3,7,17,3,163,13,3,186841,5,3,61,23,3,5,41,3,19,73,3,17,11,3,7,5,3,89,97,3,5,7,3,11,43,3,23,19,3,17,5,3,37,167,3,5,13,3,197,0,3,53,7,3,17,5,3,71,257,3,5,113,3,193,5231240177,3,7,0,3,641,5,3,13,7,3,5,17,3,97,29,3,73,23,3,79,5,3,7,11,3,5,0,3,17]
    have hy := candidatesInSpan B 43823 _ data [43933,43969,44017] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove43933 B
    · exact remove43969 B
    · exact remove44017 B

  have span44023 {n y : ℕ} (B : Branch n y) (low : 44023≤y) (high : y<44223) : False := by
    let data : List ℕ := [7,3,0,73,3,11,5,3,47,73,3,5,17,3,7,937,3,13,0,3,139,5,3,127,97,3,5,11,3,17,13,3,433,17,3,7,5,3,11,0,3,5,7,3,241,31,3,157,41,3,17,5,3,170777,21929,3,5,19,3,37,11,3,131,7,3,67,5,3,457,13,3,5,29,3,41,163,3,7,0,3,17,5,3,42179897,7,3,5,193,3,41,409,3,2495330969,11,3,13,5,3,7,89]
    have hy := candidatesInSpan B 44023 _ data [44027,44059,44101,44179] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove44027 B
    · exact remove44059 B
    · exact remove44101 B
    · exact remove44179 B

  have span44223 {n y : ℕ} (B : Branch n y) (low : 44223≤y) (high : y<44423) : False := by
    let data : List ℕ := [3,5,47,3,11,7,3,31,13,3,151,5,3,17,17,3,5,0,3,7,394393,3,0,881,3,761,5,3,97,1049,3,5,67,3,13,17,3,11,31,3,7,5,3,59,73,3,5,7,3,23,127,3,19,97,3,43,5,3,101,11,3,5,61,3,17,17,3,8161,7,3,11,5,3,13,0,3,5,199,3,193,150329,3,7,17,3,103,5,3,29,7,3,5,11,3,89,23,3,41,43,3]
    have hy := candidatesInSpan B 44223 _ data [44257,44267,44371] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove44257 B
    · exact remove44267 B
    · exact remove44371 B

  have span44423 {n y : ℕ} (B : Branch n y) (low : 44423≤y) (high : y<44623) : False := by
    let data : List ℕ := [31,5,3,7,157,3,5,37,3,19,7,3,13,0,3,17,5,3,23,173,3,5,53,3,7,11,3,79,19,3,62617,5,3,17,17,3,5,17,3,1801,191,3,0,47,3,7,5,3,1049,211,3,5,7,3,17,601,3,89,11,3,449,5,3,17,13,3,5,17,3,11,617,3,41,7,3,29,5,3,457,109,3,5,97,3,17,19,3,7,103,3,13,5,3,31,7,3,5,17,3,137]
    have hy := candidatesInSpan B 44423 _ data [44449,44507] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove44449 B
    · exact remove44507 B

  have span44623 {n y : ℕ} (B : Branch n y) (low : 44623≤y) (high : y<44823) : False := by
    let data : List ℕ := [17,3,11,13,3,17,5,3,7,89,3,5,409,3,17,7,3,17,17,3,59,5,3,19,11,3,5,43,3,7,152378777,3,41,23,3,11,5,3,897049,17,3,5,13,3,2417,61,3,97,197,3,7,5,3,17,41,3,5,7,3,0,101,3,29,73,3,17,5,3,11,17,3,5,89,3,73,0,3,0,7,3,19,5,3,137,47,3,5,17,3,71,11,3,7,137,3,41,5,3,89,7]
    have hy := candidatesInSpan B 44623 _ data [44741,44773,44777] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove44741 B
    · exact remove44773 B
    · exact remove44777 B

  have span44823 {n y : ℕ} (B : Branch n y) (low : 44823≤y) (high : y<45023) : False := by
    let data : List ℕ := [3,5,23,3,127,107,3,13,10774433,3,113,5,3,7,41,3,5,31,3,113,7,3,401,11,3,23,5,3,113,37,3,5,8089,3,7,89,3,17,59,3,83,5,3,41,97,3,5,73,3,29,167,3,0,179,3,7,5,3,17,13,3,5,7,3,79,433,3,11,409,3,17,5,3,193,257,3,5,41,3,31,0,3,7753,7,3,13,5,3,17,11,3,5,17,3,19,2483177561,3,7,13,3]
    have hy := candidatesInSpan B 44823 _ data [44927,44983] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove44927 B
    · exact remove44983 B

  have span45023 {n y : ℕ} (B : Branch n y) (low : 45023≤y) (high : y<45223) : False := by
    let data : List ℕ := [11,5,3,37,7,3,5,29,3,73,31,3,107,19,3,30817,5,3,7,511130297,3,5,11,3,13,7,3,313,61,3,137,5,3,11,67,3,5,13,3,7,23,3,43,79,3,197,5,3,193,521,3,5,17,3,113,11,3,17,33721,3,7,5,3,13,163,3,5,7,3,17,19,3,31,17,3,199,5,3,41,281,3,5,73,3,1129,43,3,73,7,3,17,5,3,53,29,3,5,103,3,11]
    have hy := candidatesInSpan B 45023 _ data [] (by decide) (by decide) low high
    exact (List.not_mem_nil hy)

  have span45223 {n y : ℕ} (B : Branch n y) (low : 45223≤y) (high : y<45423) : False := by
    let data : List ℕ := [41,3,7,31,3,857,5,3,19,7,3,5,6569,3,37,13,3,167,0,3,17,5,3,7,17,3,5,19,3,4457,7,3,11,89,3,1993,5,3,97,89,3,5,17,3,7,113,3,433,41,3,61,5,3,34849,11,3,5,17,3,17,41,3,137,101,3,7,5,3,67,0,3,5,7,3,59,17,3,665089,23,3,13,5,3,1297,19,3,5,11,3,83,12889,3,17,7,3,457,5,3,11,53]
    have hy := candidatesInSpan B 45223 _ data [45259,45361] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove45259 B
    · exact remove45361 B

  have excludeRange40423to45423 {n y : ℕ} (B : Branch n y) (low : 40423≤y) (high : y<45423) : False := by
    by_cases h0 : y<40623
    · exact span40423 B low h0
    by_cases h1 : y<40823
    · exact span40623 B (Nat.le_of_not_lt h0) h1
    by_cases h2 : y<41023
    · exact span40823 B (Nat.le_of_not_lt h1) h2
    by_cases h3 : y<41223
    · exact span41023 B (Nat.le_of_not_lt h2) h3
    by_cases h4 : y<41423
    · exact span41223 B (Nat.le_of_not_lt h3) h4
    by_cases h5 : y<41623
    · exact span41423 B (Nat.le_of_not_lt h4) h5
    by_cases h6 : y<41823
    · exact span41623 B (Nat.le_of_not_lt h5) h6
    by_cases h7 : y<42023
    · exact span41823 B (Nat.le_of_not_lt h6) h7
    by_cases h8 : y<42223
    · exact span42023 B (Nat.le_of_not_lt h7) h8
    by_cases h9 : y<42423
    · exact span42223 B (Nat.le_of_not_lt h8) h9
    by_cases h10 : y<42623
    · exact span42423 B (Nat.le_of_not_lt h9) h10
    by_cases h11 : y<42823
    · exact span42623 B (Nat.le_of_not_lt h10) h11
    by_cases h12 : y<43023
    · exact span42823 B (Nat.le_of_not_lt h11) h12
    by_cases h13 : y<43223
    · exact span43023 B (Nat.le_of_not_lt h12) h13
    by_cases h14 : y<43423
    · exact span43223 B (Nat.le_of_not_lt h13) h14
    by_cases h15 : y<43623
    · exact span43423 B (Nat.le_of_not_lt h14) h15
    by_cases h16 : y<43823
    · exact span43623 B (Nat.le_of_not_lt h15) h16
    by_cases h17 : y<44023
    · exact span43823 B (Nat.le_of_not_lt h16) h17
    by_cases h18 : y<44223
    · exact span44023 B (Nat.le_of_not_lt h17) h18
    by_cases h19 : y<44423
    · exact span44223 B (Nat.le_of_not_lt h18) h19
    by_cases h20 : y<44623
    · exact span44423 B (Nat.le_of_not_lt h19) h20
    by_cases h21 : y<44823
    · exact span44623 B (Nat.le_of_not_lt h20) h21
    by_cases h22 : y<45023
    · exact span44823 B (Nat.le_of_not_lt h21) h22
    by_cases h23 : y<45223
    · exact span45023 B (Nat.le_of_not_lt h22) h23
    exact span45223 B (Nat.le_of_not_lt h23) high
  exact excludeRange40423to45423 ⟨hn,yp,yd,ylo,phase,known,simple,gap⟩ floor cap

set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem excludeCertifiedRange45423 {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yp : y.Prime) (yd : y∣n) (ylo : 40422<y) (phase : n.factorization y%8=4)
    (known : ∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n)
    (simple : ∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n)
    (gap : ∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (floor : 45423≤y) (cap : y<50423) : False := by
  let Branch (n y : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧ y.Prime ∧ y∣n ∧ 40422<y ∧ n.factorization y%8=4 ∧
    (∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
  let Source (n p d : ℕ) : Prop := p.Prime ∧ p∣n ∧ n.factorization p%(2*d)=d
  have start {n y : ℕ} (B : Branch n y) : Source n y 4 := ⟨B.2.1,B.2.2.1,B.2.2.2.2.1⟩

  have single {n y q : ℕ} (B : Branch n y) (qp : q.Prime)
      (q2 : q≠2) (qz : q≠65537) (qy : q≠y) (qd : q∣n) : Source n q 1 := by
    have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect B.1).1.ne'
    have pos:=qp.factorization_pos_of_dvd n0 qd
    have lt:=mt (qp.pow_dvd_iff_le_factorization n0).mpr (B.2.2.2.2.2.2.1 q qp q2 qz qy)
    exact ⟨qp,qd,by omega⟩

  have force {n y p d r : ℕ} (B : Branch n y) (s : Source n p d)
      (odd : r.Coprime 2) (div : r∣p^d+1) : r∣n :=
    component_divisor B.1 s.1 s.2.1 odd (div.trans (odd_multiple_factor s.2.2))

  have short {n y q : ℕ} (B : Branch n y) (qp : q.Prime) (q2 : q≠2) (qz : q≠65537)
      (qy : q≠y) (qd : q∣n) (lim : q<49468)
      (bad : q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    bad (B.2.2.2.2.2.2.2 q qp q2 qd (B.2.2.2.2.2.2.1 q qp q2 qz qy) lim)

  have duplicate {n y p t d r : ℕ} (B : Branch n y) (s : Source n p d) (u : Source n t 1)
      (rP : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) (odd : (r^2).Coprime 2)
      (t2 : t≠2) (tz : t≠65537) (ty : t≠y) (distinct : p≠t)
      (d1 : r∣p^d+1) (d2 : r∣1+t) : False :=
    no_second_source B.1 s.1 s.2.1 distinct u.1 u.2.1 (B.2.2.2.2.2.2.1 t u.1 t2 tz ty)
      odd d2 (B.2.2.2.2.2.2.1 r rP r2 rz ry) d1 s.2.2

  have badResidue {n y q : ℕ} (B : Branch n y) (s : Source n q 1) (q5 : q≠5)
      (bad : 3∣q+1) : False := by
    have lo := B.2.2.2.1
    have base := (single B) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by omega) (B.2.2.2.2.2.1 5 (by decide))
    exact (duplicate B) s base Nat.prime_three (by decide) (by decide) (by omega) (by decide)
       (by decide) (by decide) (by omega) q5 (by simpa only [pow_one] using bad) (by decide)
  let obstruction (y d : ℕ) : Prop :=
    let N:=(y^4+1)/2
    (1<d ∧ d<y ∧ d∣y) ∨ (1<d ∧ d∣N ∧ (d%24≠1 ∨ d^3≤N ∨ d*d∣N))
  let decidableObstruction (y d : ℕ) : Decidable (obstruction y d) := by dsimp [obstruction]; infer_instance
  let survivors (start : ℕ) (data : List ℕ) : List ℕ :=
    data.foldr (fun d rest s=>@ite _ (obstruction s d) (decidableObstruction s d)
      (rest (s+2)) (s::rest (s+2))) (fun _=>[]) start
  have neverObstructed {y N d : ℕ} (yp : y.Prime) (id : N=(y^4+1)/2) (sq : Squarefree N)
      (eligible : ∀q∈N.primeFactors, q%24=1 ∧ N<q^3) : ¬obstruction y d := by
    intro rejected
    rcases rejected with ⟨big,less,div⟩|⟨big,dv,bad⟩
    · exact Nat.not_prime_of_dvd_of_lt div big less yp
    rw [←id] at dv bad
    have npos : N≠0 := by intro e; rw [e] at sq; exact not_squarefree_zero sq
    have pd := Nat.minFac_dvd d
    have pp := Nat.minFac_prime (by omega : d≠1)
    have data := eligible d.minFac (Nat.mem_primeFactors.mpr ⟨pp,pd.trans dv,npos⟩)
    rcases bad with bad|bad|bad
    · have all (r : ℕ) (hr:r∈d.primeFactors) : r≡1 [MOD 24] := by
        obtain ⟨pr,rd,_⟩ := Nat.mem_primeFactors.mp hr
        exact (eligible r (Nat.mem_primeFactors.mpr ⟨pr,rd.trans dv,npos⟩)).1
      have res := Nat.ModEq.prod_one all
      rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd dv sq)] at res
      exact bad res
    · have le := Nat.pow_le_pow_left (Nat.minFac_le (by omega : 0<d)) 3
      omega
    · have unit := sq d bad
      have one := Nat.isUnit_iff.mp unit
      omega
  have survivors_cover {y : ℕ} (admissible : ∀d:ℕ,¬obstruction y d)
      (data : List ℕ) (start i : ℕ) (cap : i<data.length) (ig : y=start+2*i) :
      y∈survivors start data := by
    induction data generalizing start i with
    | nil => simp at cap
    | cons d ds ih =>
      cases i with
      | zero =>
        have eq : y=start := by omega
        subst start
        simp [survivors,admissible d]
      | succ i =>
        have tail := ih (start+2) i (by simpa using cap) (by omega)
        change y∈(@ite _ (obstruction start d) (decidableObstruction start d) (survivors (start+2) ds) (start::survivors (start+2) ds))
        split
        · exact tail
        · exact List.mem_cons_of_mem _ tail
  have noWitness {n y : ℕ} (B : Branch n y) (hi : y<17000000) :
      ∀ d : ℕ, ¬obstruction y d := by
    let N := (y^4+1)/2
    obtain ⟨shape,all⟩ := Components.quarticComponent B.1 B.2.2.2.2.2.1 B.2.2.2.2.2.2.2 B.2.2.2.2.2.2.1 B.2.1 B.2.2.1 B.2.2.2.1 hi B.2.2.2.2.1
    have sq : Squarefree N := by
      rcases shape with pr|⟨p,q,pp,qp,ne,eq⟩
      · exact pr.squarefree
      · change (y^4+1)/2=p*q at eq
        change Squarefree ((y^4+1)/2)
        rw [eq]
        exact (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne.ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
    intro d
    exact neverObstructed B.2.1 (N:=N) rfl sq all
  have sourceFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1) : Source n q 1 :=
    single B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2)
  have smallFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1 ∧ q<49468 ∧
        q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    short B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2.1) h.2.2.2.2.2.1 h.2.2.2.2.2.2
  have repeatedSource {n y p t d q : ℕ} (B : Branch n y) (sp : Source n p d) (st : Source n t 1)
      (pr : q.Prime) (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ (q^2).Coprime 2 ∧ t≠2 ∧ t≠65537 ∧ t≠y ∧
        p≠t ∧ q∣p^d+1 ∧ q∣1+t) : False := by
    obtain ⟨q2,qz,qy,co,t2,tz,ty,ne,dp,dt⟩:=h
    exact duplicate B sp st pr q2 qz qy co t2 tz ty ne dp dt
  have candidatesInSpan {n y : ℕ} (B : Branch n y) (start stop : ℕ) (data kept : List ℕ)
      (size : 2<start ∧ stop≤17000000 ∧ start%2=1 ∧ stop=start+2*data.length)
      (checked : survivors start data=kept) (low : start≤y) (high : y<stop) : y∈kept := by
    obtain ⟨large,cap,parity,len⟩ := size
    have admissible := noWitness B (high.trans_le cap)
    have odd := B.2.1.eq_two_or_odd.resolve_left (ne_of_gt (large.trans_le low))
    let i := (y-start)/2
    have bound : i<data.length := by dsimp [i]; clear * - low high len; omega
    have eq : y=start+2*i := by dsimp [i]; clear * - low odd parity; omega
    rw [←checked]
    exact survivors_cover admissible data start i bound eq
  have remove45587 {n : ℕ} (B : Branch n 45587) : False := by
    have s1146123817 : Source n 1146123817 1 := sourceFromShift B (primes10 1146123817 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s1146123817 (by decide) (by decide))

  have remove45599 {n : ℕ} (B : Branch n 45599) : False := by
    have s2161679373405988801 : Source n 2161679373405988801 1 := sourceFromShift B (primes12 2161679373405988801 (by decide)) (start B) (by decide)
    have s216661 : Source n 216661 1 := sourceFromShift B (primes7 216661 (by decide)) s2161679373405988801 (by decide)
    exact smallFromShift B (primes0 127 (by decide)) s216661 (by decide)

  have remove45641 {n : ℕ} (B : Branch n 45641) : False := by
    have s2169654640211488081 : Source n 2169654640211488081 1 := sourceFromShift B (primes12 2169654640211488081 (by decide)) (start B) (by decide)
    have s1084827320105744041 : Source n 1084827320105744041 1 := sourceFromShift B (primes11 1084827320105744041 (by decide)) s2169654640211488081 (by decide)
    have s542413660052872021 : Source n 542413660052872021 1 := sourceFromShift B (primes11 542413660052872021 (by decide)) s1084827320105744041 (by decide)
    exact smallFromShift B (primes1 1021 (by decide)) s542413660052872021 (by decide)

  have remove45697 {n : ℕ} (B : Branch n 45697) : False := by
    have s2180322632478762241 : Source n 2180322632478762241 1 := sourceFromShift B (primes12 2180322632478762241 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s2180322632478762241 s607 (primes0 19 (by decide)) (by decide)

  have remove45821 {n : ℕ} (B : Branch n 45821) : False := by
    have s2204084581130124841 : Source n 2204084581130124841 1 := sourceFromShift B (primes12 2204084581130124841 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 103 (by decide)) s2204084581130124841 (by decide)

  have remove45979 {n : ℕ} (B : Branch n 45979) : False := by
    have s2234642686616085241 : Source n 2234642686616085241 1 := sourceFromShift B (primes12 2234642686616085241 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2234642686616085241 s223 (primes0 7 (by decide)) (by decide)

  have remove46091 {n : ℕ} (B : Branch n 46091) : False := by
    have s2256495789150819481 : Source n 2256495789150819481 1 := sourceFromShift B (primes12 2256495789150819481 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2256495789150819481 s223 (primes0 7 (by decide)) (by decide)

  have remove46103 {n : ℕ} (B : Branch n 46103) : False := by
    have s1737049 : Source n 1737049 1 := sourceFromShift B (primes8 1737049 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 5 (primes0 5 (by decide)) (by decide) (by decide) (by decide) ((force B) s1737049 (by decide) (by decide))

  have remove46133 {n : ℕ} (B : Branch n 46133) : False := by
    have s2264731882371054361 : Source n 2264731882371054361 1 := sourceFromShift B (primes12 2264731882371054361 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s2264731882371054361 (by decide) (by decide))

  have remove46141 {n : ℕ} (B : Branch n 46141) : False := by
    have s2266303214681959081 : Source n 2266303214681959081 1 := sourceFromShift B (primes12 2266303214681959081 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2266303214681959081 s223 (primes0 7 (by decide)) (by decide)

  have remove46171 {n : ℕ} (B : Branch n 46171) : False := by
    have s94519681 : Source n 94519681 1 := sourceFromShift B (primes9 94519681 (by decide)) (start B) (by decide)
    have s3967 : Source n 3967 1 := (single B) (primes3 3967 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 3967 (by decide))
    exact repeatedSource B s94519681 s3967 (primes0 31 (by decide)) (by decide)

  have remove46229 {n : ℕ} (B : Branch n 46229) : False := by
    have s1685521 : Source n 1685521 1 := sourceFromShift B (primes8 1685521 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 233 (by decide)) s1685521 (by decide)

  have remove46279 {n : ℕ} (B : Branch n 46279) : False := by
    have s179160169 : Source n 179160169 1 := sourceFromShift B (primes10 179160169 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s179160169 s19 (primes0 5 (by decide)) (by decide)

  have remove46451 {n : ℕ} (B : Branch n 46451) : False := by
    have s2327824721748275401 : Source n 2327824721748275401 1 := sourceFromShift B (primes12 2327824721748275401 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes2 1801 (by decide)) s2327824721748275401 (by decide)

  have remove46499 {n : ℕ} (B : Branch n 46499) : False := by
    have s2337461448486657001 : Source n 2337461448486657001 1 := sourceFromShift B (primes12 2337461448486657001 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes4 6607 (by decide)) s2337461448486657001 (by decide)

  have remove46567 {n : ℕ} (B : Branch n 46567) : False := by
    have s1415458753 : Source n 1415458753 1 := sourceFromShift B (primes10 1415458753 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s1415458753 (by decide)

  have remove46619 {n : ℕ} (B : Branch n 46619) : False := by
    have s3590276449 : Source n 3590276449 1 := sourceFromShift B (primes11 3590276449 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 5 (primes0 5 (by decide)) (by decide) (by decide) (by decide) ((force B) s3590276449 (by decide) (by decide))

  have remove46643 {n : ℕ} (B : Branch n 46643) : False := by
    have s2366551213711081801 : Source n 2366551213711081801 1 := sourceFromShift B (primes12 2366551213711081801 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s2366551213711081801 s607 (primes0 19 (by decide)) (by decide)

  have remove46649 {n : ℕ} (B : Branch n 46649) : False := by
    have s3164955337 : Source n 3164955337 1 := sourceFromShift B (primes11 3164955337 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes5 11071 (by decide)) s3164955337 (by decide)

  have remove46679 {n : ℕ} (B : Branch n 46679) : False := by
    have s148328473 : Source n 148328473 1 := sourceFromShift B (primes10 148328473 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s148328473 s223 (primes0 7 (by decide)) (by decide)

  have remove46681 {n : ℕ} (B : Branch n 46681) : False := by
    have s2374272749919304561 : Source n 2374272749919304561 1 := sourceFromShift B (primes12 2374272749919304561 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s2374272749919304561 s607 (primes0 19 (by decide)) (by decide)

  have remove46817 {n : ℕ} (B : Branch n 46817) : False := by
    have s195480553 : Source n 195480553 1 := sourceFromShift B (primes10 195480553 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 439 (by decide)) s195480553 (by decide)

  have remove46919 {n : ℕ} (B : Branch n 46919) : False := by
    have s2423064603813069361 : Source n 2423064603813069361 1 := sourceFromShift B (primes12 2423064603813069361 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 127 (by decide)) s2423064603813069361 (by decide)

  have remove47017 {n : ℕ} (B : Branch n 47017) : False := by
    have s2443372397664863761 : Source n 2443372397664863761 1 := sourceFromShift B (primes12 2443372397664863761 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes5 15727 (by decide)) s2443372397664863761 (by decide)

  have remove47057 {n : ℕ} (B : Branch n 47057) : False := by
    have s2451697870536420001 : Source n 2451697870536420001 1 := sourceFromShift B (primes12 2451697870536420001 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2451697870536420001 s223 (primes0 7 (by decide)) (by decide)

  have remove47339 {n : ℕ} (B : Branch n 47339) : False := by
    have s2510997744143004121 : Source n 2510997744143004121 1 := sourceFromShift B (primes12 2510997744143004121 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes5 15937 (by decide)) s2510997744143004121 (by decide)

  have remove47351 {n : ℕ} (B : Branch n 47351) : False := by
    have s2513544771510037201 : Source n 2513544771510037201 1 := sourceFromShift B (primes12 2513544771510037201 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2513544771510037201 s223 (primes0 7 (by decide)) (by decide)

  have remove47389 {n : ℕ} (B : Branch n 47389) : False := by
    have s2146993 : Source n 2146993 1 := sourceFromShift B (primes8 2146993 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 139 (by decide)) s2146993 (by decide)

  have remove47407 {n : ℕ} (B : Branch n 47407) : False := by
    have s1447153 : Source n 1447153 1 := sourceFromShift B (primes8 1447153 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s1447153 s607 (primes0 19 (by decide)) (by decide)

  have remove47417 {n : ℕ} (B : Branch n 47417) : False := by
    have s2527588075622714161 : Source n 2527588075622714161 1 := sourceFromShift B (primes12 2527588075622714161 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 61 (by decide)) s2527588075622714161 (by decide)

  have remove47431 {n : ℕ} (B : Branch n 47431) : False := by
    have s16303009 : Source n 16303009 1 := sourceFromShift B (primes9 16303009 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s16303009 s19 (primes0 5 (by decide)) (by decide)

  have remove47441 {n : ℕ} (B : Branch n 47441) : False := by
    have s2532709292513803681 : Source n 2532709292513803681 1 := sourceFromShift B (primes12 2532709292513803681 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s2532709292513803681 s607 (primes0 19 (by decide)) (by decide)

  have remove47491 {n : ℕ} (B : Branch n 47491) : False := by
    have s2543403485699498281 : Source n 2543403485699498281 1 := sourceFromShift B (primes12 2543403485699498281 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2543403485699498281 s223 (primes0 7 (by decide)) (by decide)

  have remove47543 {n : ℕ} (B : Branch n 47543) : False := by
    have s2554561335473624401 : Source n 2554561335473624401 1 := sourceFromShift B (primes12 2554561335473624401 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 61 (by decide)) s2554561335473624401 (by decide)

  have remove47599 {n : ℕ} (B : Branch n 47599) : False := by
    have s2566618495245184801 : Source n 2566618495245184801 1 := sourceFromShift B (primes12 2566618495245184801 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 853 (by decide)) s2566618495245184801 (by decide)

  have remove47911 {n : ℕ} (B : Branch n 47911) : False := by
    have s2634577306306347121 : Source n 2634577306306347121 1 := sourceFromShift B (primes12 2634577306306347121 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2634577306306347121 s223 (primes0 7 (by decide)) (by decide)

  have remove47933 {n : ℕ} (B : Branch n 47933) : False := by
    have s573642721 : Source n 573642721 1 := sourceFromShift B (primes10 573642721 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 59 (by decide)) s573642721 (by decide)

  have remove48029 {n : ℕ} (B : Branch n 48029) : False := by
    have s2660628151333697641 : Source n 2660628151333697641 1 := sourceFromShift B (primes12 2660628151333697641 (by decide)) (start B) (by decide)
    have s1330314075666848821 : Source n 1330314075666848821 1 := sourceFromShift B (primes11 1330314075666848821 (by decide)) s2660628151333697641 (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s1330314075666848821 (by decide)

  have remove48281 {n : ℕ} (B : Branch n 48281) : False := by
    have s423965281 : Source n 423965281 1 := sourceFromShift B (primes10 423965281 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 13 (by decide)) s423965281 (by decide)

  have remove48311 {n : ℕ} (B : Branch n 48311) : False := by
    have s150382129 : Source n 150382129 1 := sourceFromShift B (primes10 150382129 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s150382129 s19 (primes0 5 (by decide)) (by decide)

  have remove48313 {n : ℕ} (B : Branch n 48313) : False := by
    have s2724118702299474481 : Source n 2724118702299474481 1 := sourceFromShift B (primes12 2724118702299474481 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes6 27943 (by decide)) s2724118702299474481 (by decide)

  have remove48463 {n : ℕ} (B : Branch n 48463) : False := by
    have s2758107461778346081 : Source n 2758107461778346081 1 := sourceFromShift B (primes12 2758107461778346081 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 79 (by decide)) s2758107461778346081 (by decide)

  have remove48473 {n : ℕ} (B : Branch n 48473) : False := by
    have s1110944113 : Source n 1110944113 1 := sourceFromShift B (primes10 1110944113 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1110944113 s223 (primes0 7 (by decide)) (by decide)

  have remove48563 {n : ℕ} (B : Branch n 48563) : False := by
    have s2780942663503185481 : Source n 2780942663503185481 1 := sourceFromShift B (primes12 2780942663503185481 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2780942663503185481 s223 (primes0 7 (by decide)) (by decide)

  have remove48757 {n : ℕ} (B : Branch n 48757) : False := by
    have s4738038337 : Source n 4738038337 1 := sourceFromShift B (primes11 4738038337 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s4738038337 (by decide)

  have remove48761 {n : ℕ} (B : Branch n 48761) : False := by
    have s2826574384306342321 : Source n 2826574384306342321 1 := sourceFromShift B (primes12 2826574384306342321 (by decide)) (start B) (by decide)
    have s1413287192153171161 : Source n 1413287192153171161 1 := sourceFromShift B (primes11 1413287192153171161 (by decide)) s2826574384306342321 (by decide)
    exact smallFromShift B (primes1 809 (by decide)) s1413287192153171161 (by decide)

  have remove48767 {n : ℕ} (B : Branch n 48767) : False := by
    have s2827965871505621761 : Source n 2827965871505621761 1 := sourceFromShift B (primes12 2827965871505621761 (by decide)) (start B) (by decide)
    have s9497869 : Source n 9497869 1 := sourceFromShift B (primes9 9497869 (by decide)) s2827965871505621761 (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s9497869 s19 (primes0 5 (by decide)) (by decide)

  have remove48821 {n : ℕ} (B : Branch n 48821) : False := by
    have s20798209 : Source n 20798209 1 := sourceFromShift B (primes9 20798209 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s20798209 s19 (primes0 5 (by decide)) (by decide)

  have remove48857 {n : ℕ} (B : Branch n 48857) : False := by
    have s2848899893783794801 : Source n 2848899893783794801 1 := sourceFromShift B (primes12 2848899893783794801 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2848899893783794801 s223 (primes0 7 (by decide)) (by decide)

  have remove48989 {n : ℕ} (B : Branch n 48989) : False := by
    have s1482881233 : Source n 1482881233 1 := sourceFromShift B (primes10 1482881233 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 181 (by decide)) s1482881233 (by decide)

  have remove49057 {n : ℕ} (B : Branch n 49057) : False := by
    have s2895835906701192001 : Source n 2895835906701192001 1 := sourceFromShift B (primes12 2895835906701192001 (by decide)) (start B) (by decide)
    have s1447917953350596001 : Source n 1447917953350596001 1 := sourceFromShift B (primes11 1447917953350596001 (by decide)) s2895835906701192001 (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s1447917953350596001 (by decide)

  have remove49123 {n : ℕ} (B : Branch n 49123) : False := by
    have s2911451310666409321 : Source n 2911451310666409321 1 := sourceFromShift B (primes12 2911451310666409321 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s2911451310666409321 (by decide) (by decide))

  have remove49157 {n : ℕ} (B : Branch n 49157) : False := by
    have s2919520212300300601 : Source n 2919520212300300601 1 := sourceFromShift B (primes12 2919520212300300601 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2919520212300300601 s223 (primes0 7 (by decide)) (by decide)

  have remove49169 {n : ℕ} (B : Branch n 49169) : False := by
    have s2922372060318147361 : Source n 2922372060318147361 1 := sourceFromShift B (primes12 2922372060318147361 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s2922372060318147361 (by decide)

  have remove49177 {n : ℕ} (B : Branch n 49177) : False := by
    have s2924274452710587121 : Source n 2924274452710587121 1 := sourceFromShift B (primes12 2924274452710587121 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s2924274452710587121 (by decide)

  have remove49201 {n : ℕ} (B : Branch n 49201) : False := by
    have s2929987203038018401 : Source n 2929987203038018401 1 := sourceFromShift B (primes12 2929987203038018401 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes5 18049 (by decide)) s2929987203038018401 (by decide)

  have remove49261 {n : ℕ} (B : Branch n 49261) : False := by
    have s2944305698282173321 : Source n 2944305698282173321 1 := sourceFromShift B (primes12 2944305698282173321 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes2 1867 (by decide)) s2944305698282173321 (by decide)

  have remove49333 {n : ℕ} (B : Branch n 49333) : False := by
    have s2961557092366811161 : Source n 2961557092366811161 1 := sourceFromShift B (primes12 2961557092366811161 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2961557092366811161 s223 (primes0 7 (by decide)) (by decide)

  have remove49463 {n : ℕ} (B : Branch n 49463) : False := by
    have s2992897323663040081 : Source n 2992897323663040081 1 := sourceFromShift B (primes12 2992897323663040081 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 673 (by decide)) s2992897323663040081 (by decide)

  have remove49477 {n : ℕ} (B : Branch n 49477) : False := by
    have s2996287199342356921 : Source n 2996287199342356921 1 := sourceFromShift B (primes12 2996287199342356921 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 397 (by decide)) s2996287199342356921 (by decide)

  have remove49549 {n : ℕ} (B : Branch n 49549) : False := by
    have s1321620577 : Source n 1321620577 1 := sourceFromShift B (primes10 1321620577 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes4 7541 (by decide)) s1321620577 (by decide)

  have remove49559 {n : ℕ} (B : Branch n 49559) : False := by
    have s3016200049799329681 : Source n 3016200049799329681 1 := sourceFromShift B (primes12 3016200049799329681 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 43 (by decide)) s3016200049799329681 (by decide)

  have remove49627 {n : ℕ} (B : Branch n 49627) : False := by
    have s3032788287666739321 : Source n 3032788287666739321 1 := sourceFromShift B (primes12 3032788287666739321 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3032788287666739321 s223 (primes0 7 (by decide)) (by decide)

  have remove49639 {n : ℕ} (B : Branch n 49639) : False := by
    have s3035722711403681521 : Source n 3035722711403681521 1 := sourceFromShift B (primes12 3035722711403681521 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 1279 (by decide)) s3035722711403681521 (by decide)

  have remove49663 {n : ℕ} (B : Branch n 49663) : False := by
    have s3041597946673658881 : Source n 3041597946673658881 1 := sourceFromShift B (primes12 3041597946673658881 (by decide)) (start B) (by decide)
    have s1326673 : Source n 1326673 1 := sourceFromShift B (primes8 1326673 (by decide)) s3041597946673658881 (by decide)
    exact smallFromShift B (primes0 59 (by decide)) s1326673 (by decide)

  have remove49667 {n : ℕ} (B : Branch n 49667) : False := by
    have s3042577981044485161 : Source n 3042577981044485161 1 := sourceFromShift B (primes12 3042577981044485161 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 37 (primes0 37 (by decide)) (by decide) (by decide) (by decide) ((force B) s3042577981044485161 (by decide) (by decide))

  have remove49669 {n : ℕ} (B : Branch n 49669) : False := by
    have s11496841 : Source n 11496841 1 := sourceFromShift B (primes9 11496841 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s11496841 s223 (primes0 7 (by decide)) (by decide)

  have remove49783 {n : ℕ} (B : Branch n 49783) : False := by
    have s3071102146777386961 : Source n 3071102146777386961 1 := sourceFromShift B (primes12 3071102146777386961 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 271 (by decide)) s3071102146777386961 (by decide)

  have remove49807 {n : ℕ} (B : Branch n 49807) : False := by
    have s3077028649288044001 : Source n 3077028649288044001 1 := sourceFromShift B (primes12 3077028649288044001 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 193 (by decide)) s3077028649288044001 (by decide)

  have remove50087 {n : ℕ} (B : Branch n 50087) : False := by
    have s17845969 : Source n 17845969 1 := sourceFromShift B (primes9 17845969 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s17845969 s19 (primes0 5 (by decide)) (by decide)

  have remove50093 {n : ℕ} (B : Branch n 50093) : False := by
    have s3148314947973102601 : Source n 3148314947973102601 1 := sourceFromShift B (primes12 3148314947973102601 (by decide)) (start B) (by decide)
    have s94573 : Source n 94573 1 := sourceFromShift B (primes7 94573 (by decide)) s3148314947973102601 (by decide)
    exact smallFromShift B (primes6 47287 (by decide)) s94573 (by decide)

  have remove50147 {n : ℕ} (B : Branch n 50147) : False := by
    have s3161912385385774441 : Source n 3161912385385774441 1 := sourceFromShift B (primes12 3161912385385774441 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 103 (by decide)) s3161912385385774441 (by decide)

  have remove50153 {n : ℕ} (B : Branch n 50153) : False := by
    have s3163425925931690641 : Source n 3163425925931690641 1 := sourceFromShift B (primes12 3163425925931690641 (by decide)) (start B) (by decide)
    have s1581712962965845321 : Source n 1581712962965845321 1 := sourceFromShift B (primes11 1581712962965845321 (by decide)) s3163425925931690641 (by decide)
    exact smallFromShift B (primes0 151 (by decide)) s1581712962965845321 (by decide)

  have remove50177 {n : ℕ} (B : Branch n 50177) : False := by
    have s3169485522514053121 : Source n 3169485522514053121 1 := sourceFromShift B (primes12 3169485522514053121 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s3169485522514053121 s607 (primes0 19 (by decide)) (by decide)

  have remove50207 {n : ℕ} (B : Branch n 50207) : False := by
    have s3177072255392318401 : Source n 3177072255392318401 1 := sourceFromShift B (primes12 3177072255392318401 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3177072255392318401 s223 (primes0 7 (by decide)) (by decide)

  have remove50341 {n : ℕ} (B : Branch n 50341) : False := by
    have s403923715057 : Source n 403923715057 1 := sourceFromShift B (primes11 403923715057 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 59 (by decide)) s403923715057 (by decide)

  have remove50387 {n : ℕ} (B : Branch n 50387) : False := by
    have s4716904273 : Source n 4716904273 1 := sourceFromShift B (primes11 4716904273 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes4 5483 (by decide)) s4716904273 (by decide)

  have remove50417 {n : ℕ} (B : Branch n 50417) : False := by
    have s85781737 : Source n 85781737 1 := sourceFromShift B (primes9 85781737 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s85781737 s223 (primes0 7 (by decide)) (by decide)

  have span45423 {n y : ℕ} (B : Branch n y) (low : 45423≤y) (high : y<45623) : False := by
    let data : List ℕ := [3,5,89,3,181,17,3,7,17,3,29,5,3,47,7,3,5,131,3,13,11,3,19,41,3,37,5,3,7,18121,3,5,13,3,89,7,3,24809,173,3,929,5,3,17,71,3,5,23,3,7,28649,3,53,11,3,521,5,3,13,17,3,5,37,3,11,257,3,97,29,3,7,5,3,17,199,3,5,7,3,19,79,3,0,41,3,127,5,3,0,31,3,5,59,3,17,17,3,11,7,3]
    have hy := candidatesInSpan B 45423 _ data [45587,45599] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove45587 B
    · exact remove45599 B

  have span45623 {n y : ℕ} (B : Branch n y) (low : 45623≤y) (high : y<45823) : False := by
    let data : List ℕ := [43,5,3,103,137,3,5,47,3,0,13,3,7,191,3,71,5,3,16657,7,3,5,2801,3,109,165041,3,17,17,3,11,5,3,7,82854377,3,5,0,3,23,7,3,7489,43,3,17,5,3,131,13,3,5,11,3,7,19,3,97,53,3,149,5,3,11,97,3,5,176401,3,67,19993,3,641,37,3,7,5,3,17,17,3,5,7,3,29,11,3,41,13,3,163,5,3,19,61,3,5,17,3,0]
    have hy := candidatesInSpan B 45623 _ data [45641,45697,45821] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove45641 B
    · exact remove45697 B
    · exact remove45821 B

  have span45823 {n y : ℕ} (B : Branch n y) (low : 45823≤y) (high : y<46023) : False := by
    let data : List ℕ := [17,3,6737,7,3,254257,5,3,23,17,3,5,19,3,13,23639730833,3,7,11,3,281,5,3,4993,7,3,5,13,3,11,17,3,89,109,3,41,5,3,7,197,3,5,29,3,31,7,3,17,47,3,19,5,3,13,23,3,5,71,3,7,17,3,11,17,3,17,5,3,17,19,3,5,43,3,216289,31,3,23,0,3,7,5,3,881,11,3,5,7,3,157,179,3,13,139,3,11,5,3,17,17]
    have hy := candidatesInSpan B 45823 _ data [45979] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact remove45979 B

  have span46023 {n y : ℕ} (B : Branch n y) (low : 46023≤y) (high : y<46223) : False := by
    let data : List ℕ := [3,5,17,3,191,13,3,19,7,3,41,5,3,2593,17,3,5,11,3,17,73,3,7,23,3,73,5,3,11,7,3,5,17,3,0,617,3,31,5009,3,0,5,3,7,13,3,5,107,3,17,7,3,193,163,3,0,5,3,29,0,3,5,17,3,7,17,3,101,31,3,13,5,3,137,0,3,5,61,3,17,433,3,17,11,3,7,5,3,73,47,3,5,7,3,11,37,3,113,73,3]
    have hy := candidatesInSpan B 46023 _ data [46091,46103,46133,46141,46171] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove46091 B
    · exact remove46103 B
    · exact remove46133 B
    · exact remove46141 B
    · exact remove46171 B

  have span46223 {n y : ℕ} (B : Branch n y) (low : 46223≤y) (high : y<46423) : False := by
    let data : List ℕ := [17,5,3,0,83,3,5,119129,3,13,131,3,103,7,3,23,5,3,167,113,3,5,13,3,29633,1166329,3,7,0,3,31,5,3,41,7,3,5,67,3,7057,19,3,2153,2953,3,29,5,3,7,11,3,5,17,3,107,7,3,11353,149,3,11,5,3,13513,17,3,5,151,3,7,71,3,199,89,3,79,5,3,19,89,3,5,11,3,23,17,3,13,97,3,7,5,3,11,5281,3,5,7,3,61]
    have hy := candidatesInSpan B 46223 _ data [46229,46279] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove46229 B
    · exact remove46279 B

  have span46423 {n y : ℕ} (B : Branch n y) (low : 46423≤y) (high : y<46623) : False := by
    let data : List ℕ := [13,3,17,29,3,59,5,3,41,2542577,3,5,85577,3,0,11,3,617,7,3,97,5,3,31,401,3,5,2074361,3,53,23,3,7,7529,3,19,5,3,0,7,3,5,83857,3,73,193,3,181,11,3,73,5,3,7,19,3,5,173,3,11,7,3,89,41,3,13,5,3,89,101,3,5,0,3,7,41,3,47,13,3,37,5,3,17,337,3,5,17,3,1249,29,3,11,127,3,7,5,3,0,23]
    have hy := candidatesInSpan B 46423 _ data [46451,46499,46567,46619] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove46451 B
    · exact remove46499 B
    · exact remove46567 B
    · exact remove46619 B

  have span46623 {n y : ℕ} (B : Branch n y) (low : 46623≤y) (high : y<46823) : False := by
    let data : List ℕ := [3,5,7,3,13,17,3,149,17,3,0,5,3,0,11,3,5,13,3,29,17,3,23,7,3,11,5,3,0,0,3,5,113,3,17,53,3,7,17,3,1088209,5,3,13,7,3,5,11,3,19,24169,3,137,83,3,17,5,3,7,43,3,5,346649,3,70393,7,3,239753,19,3,101,5,3,17,73,3,5,29,3,7,11,3,13,71,3,73,5,3,53,17,3,5,1227929,3,53353,13,3,0,41,3]
    have hy := candidatesInSpan B 46623 _ data [46643,46649,46679,46681,46817] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove46643 B
    · exact remove46649 B
    · exact remove46679 B
    · exact remove46681 B
    · exact remove46817 B

  have span46823 {n y : ℕ} (B : Branch n y) (low : 46823≤y) (high : y<47023) : False := by
    let data : List ℕ := [7,5,3,2017,2377,3,5,7,3,31,139,3,79,11,3,953,5,3,47,17,3,5,17,3,11,19,3,17,7,3,173,5,3,577,13,3,5,23,3,17,17,3,7,61,3,43,5,3,0,7,3,5,167,3,71,521,3,11,73,3,13,5,3,7,29,3,5,32377,3,151,7,3,67,13,3,107,5,3,109,11,3,5,19,3,7,7537,3,17,43,3,11,5,3,29,53,3,5,0,3,13]
    have hy := candidatesInSpan B 46823 _ data [46919,47017] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove46919 B
    · exact remove47017 B

  have span47023 {n y : ℕ} (B : Branch n y) (low : 47023≤y) (high : y<47223) : False := by
    let data : List ℕ := [59,3,31,131,3,7,5,3,17,17,3,5,7,3,1193,211,3,0,734897,3,19,5,3,11,103,3,5,179,3,23,197,3,137,7,3,89,5,3,13,19,3,5,17,3,641,11,3,7,281,3,41,5,3,149953,7,3,5,4441,3,17,17,3,41,17,3,61,5,3,7,809,3,5,101,3,43,7,3,13,11,3,29,5,3,97,41,3,5,109,3,7,13,3,17,17,3,31,5,3,23,73]
    have hy := candidatesInSpan B 47023 _ data [47057] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact remove47057 B

  have span47223 {n y : ℕ} (B : Branch n y) (low : 47223≤y) (high : y<47423) : False := by
    let data : List ℕ := [3,5,83,3,73,149,3,449,97,3,7,5,3,37,17,3,5,7,3,167,151,3,11,17,3,41,5,3,17,13,3,5,41,3,19,406715369,3,281,7,3,17,5,3,17,11,3,5,41,3,79,37,3,7,19,3,11,5,3,0,7,3,5,113,3,0,17,3,23,13,3,401,5,3,7,127,3,5,11,3,17,7,3,17,0,3,83,5,3,11,107,3,5,0,3,7,17,3,0,5801,3]
    have hy := candidatesInSpan B 47223 _ data [47339,47351,47389,47407,47417] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove47339 B
    · exact remove47351 B
    · exact remove47389 B
    · exact remove47407 B
    · exact remove47417 B

  have span47423 {n y : ℕ} (B : Branch n y) (low : 47423≤y) (high : y<47623) : False := by
    let data : List ℕ := [47,5,3,43,0,3,5,13,3,0,11,3,17,23,3,7,5,3,4889,31,3,5,7,3,37,29,3,197,79,3,103,5,3,13,0,3,5,97,3,73,67,3,17,7,3,17,5,3,19,193,3,5,6272897,3,11,41,3,7,137,3,0,5,3,17,7,3,5,19,3,199,41,3,13,25889,3,113,5,3,7,17,3,5,23,3,17,7,3,11,0,3,181,5,3,17,47,3,5,17,3,7]
    have hy := candidatesInSpan B 47423 _ data [47431,47441,47491,47543,47599] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove47431 B
    · exact remove47441 B
    · exact remove47491 B
    · exact remove47543 B
    · exact remove47599 B

  have span47623 {n y : ℕ} (B : Branch n y) (low : 47623≤y) (high : y<47823) : False := by
    let data : List ℕ := [239857,3,97,233,3,19,5,3,41,11,3,5,29,3,17,17,3,1097,17,3,7,5,3,73,13,3,5,7,3,281,41,3,43,103,3,37,5,3,21516857,313,3,5,11,3,17,356977,3,17,7,3,13,5,3,11,59,3,5,49393,3,89,337,3,7,13,3,17,5,3,163,7,3,5,37,3,23,11,3,233,17,3,71,5,3,7,1321,3,5,5441,3,13,7,3,814337,41,3,137,5,3,17,17]
    have hy := candidatesInSpan B 47623 _ data [] (by decide) (by decide) low high
    exact (List.not_mem_nil hy)

  have span47823 {n y : ℕ} (B : Branch n y) (low : 47823≤y) (high : y<48023) : False := by
    let data : List ℕ := [3,5,13,3,7,31,3,73,11,3,113,5,3,59,109,3,5,17,3,11,23,3,151,99233,3,7,5,3,13,17,3,5,7,3,83,47,3,211,19,3,1481,5,3,23,0,3,5,601,3,173,17,3,11,7,3,0,5,3,73,191,3,5,5857,3,73,79,3,7,199,3,2089,5,3,10889,7,3,5,128857,3,113,13,3,47,37,3,11,5,3,7,23,3,5,61,3,41,7,3,17,31,3]
    have hy := candidatesInSpan B 47823 _ data [47911,47933] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove47911 B
    · exact remove47933 B

  have span48023 {n y : ℕ} (B : Branch n y) (low : 48023≤y) (high : y<48223) : False := by
    let data : List ℕ := [17,5,3,0,43,3,5,11,3,7,107,3,23,41,3,29,5,3,11,13,3,5,71,3,53,569,3,131,41,3,7,5,3,19,17,3,5,7,3,103,11,3,73,673,3,13,5,3,17,2129,3,5,17,3,41,127,3,37,7,3,31,5,3,89,179,3,5,1657,3,17,17,3,7,11,3,67,5,3,35897,7,3,5,17,3,11,17,3,17,157,3,19,5,3,7,37,3,5,13,3,17]
    have hy := candidatesInSpan B 48023 _ data [48029] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact remove48029 B

  have span48223 {n y : ℕ} (B : Branch n y) (low : 48223≤y) (high : y<48423) : False := by
    let data : List ℕ := [7,3,29,17,3,139,5,3,90583049,19,3,5,521,3,7,73,3,11,97,3,17,5,3,13,17,3,5,23,3,0,53,3,109,43,3,7,5,3,17,11,3,5,7,3,0,0,3,19,211,3,11,5,3,31,17,3,5,12697,3,5393,29,3,13,7,3,41,5,3,37,137,3,5,11,3,137,13,3,7,101,3,41,5,3,11,7,3,5,17,3,29,97,3,17,73,3,185737,5,3,7,41]
    have hy := candidatesInSpan B 48223 _ data [48281,48311,48313] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove48281 B
    · exact remove48311 B
    · exact remove48313 B

  have span48423 {n y : ℕ} (B : Branch n y) (low : 48423≤y) (high : y<48623) : False := by
    let data : List ℕ := [3,5,79,3,19,7,3,13241,59,3,193,5,3,241,13,3,5,47,3,7,0,3,17,19,3,0,5,3,1873,37889,3,5,769,3,6569,71,3,105337,11,3,7,5,3,179,139,3,5,7,3,11,73,3,17,13,3,17,5,3,137,41,3,5,43,3,47,23,3,59,7,3,0,5,3,17,17,3,5,31,3,13,19,3,7,39841,3,193,5,3,23,7,3,5,13,3,17,173,3,61,401,3]
    have hy := candidatesInSpan B 48423 _ data [48463,48473,48563] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove48463 B
    · exact remove48473 B
    · exact remove48563 B

  have span48623 {n y : ℕ} (B : Branch n y) (low : 48623≤y) (high : y<48823) : False := by
    let data : List ℕ := [41,5,3,7,11,3,5,17,3,127,7,3,97,457,3,11,5,3,13,97,3,5,41,3,7,17,3,36809,17,3,89,5,3,181,23,3,5,11,3,31,113,3,53,67,3,7,5,3,11,83,3,5,7,3,17,5393,3,13,17,3,79,5,3,29,11273,3,5,0,3,0,11,3,0,7,3,17,5,3,809,17,3,5,41,3,97,59,3,7,17,3,37,5,3,17,7,3,5,41,3,0]
    have hy := candidatesInSpan B 48623 _ data [48757,48761,48767,48821] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove48757 B
    · exact remove48761 B
    · exact remove48767 B
    · exact remove48821 B

  have span48823 {n y : ℕ} (B : Branch n y) (low : 48823≤y) (high : y<49023) : False := by
    let data : List ℕ := [313,3,157,11,3,47,5,3,7,13,3,5,73,3,11,7,3,0,73,3,131,5,3,41,6113,3,5,37,3,7,17,3,19,34033,3,13,5,3,107,79,3,5,17,3,59,41,3,11,13,3,7,5,3,113,167,3,5,7,3,109,17,3,113,31,3,241,5,3,173,11,3,5,23,3,13,73,3,17,7,3,11,5,3,0,829249,3,5,13,3,19,17,3,7,17,3,23,5,3,17,7]
    have hy := candidatesInSpan B 48823 _ data [48857,48989] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove48857 B
    · exact remove48989 B

  have span49023 {n y : ℕ} (B : Branch n y) (low : 49023≤y) (high : y<49223) : False := by
    let data : List ℕ := [3,5,11,3,193,41,3,17,19,3,17,5,3,7,181,3,5,0,3,71,7,3,139,457,3,31,5,3,17,17,3,5,191,3,7,11,3,29,37,3,772649,5,3,3185489,67,3,5,337,3,17,0,3,13,73,3,7,5,3,17,157,3,5,7,3,23,13,3,0,11,3,211,5,3,0,265417,3,5,0,3,11,137,3,101,7,3,137,5,3,113,0,3,5,17,3,569,29,3,7,83,3]
    have hy := candidatesInSpan B 49023 _ data [49057,49123,49157,49169,49177,49201] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact remove49057 B
    · exact remove49123 B
    · exact remove49157 B
    · exact remove49169 B
    · exact remove49177 B
    · exact remove49201 B

  have span49223 {n y : ℕ} (B : Branch n y) (low : 49223≤y) (high : y<49423) : False := by
    let data : List ℕ := [17,5,3,19,7,3,5,53,3,41,23,3,11,17,3,73,5,3,7,0,3,5,19,3,29,7,3,12569,41,3,13,5,3,23,11,3,5,73,3,7,47,3,4409,13,3,11,5,3,149,31,3,5,107,3,30639017,0,3,103,32713,3,7,5,3,61,17,3,5,7,3,13,113,3,41,640492817,3,97,5,3,11,19,3,5,13,3,41,17,3,47,7,3,127,5,3,8753,17,3,5,17,3,73]
    have hy := candidatesInSpan B 49223 _ data [49261,49333] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove49261 B
    · exact remove49333 B

  have span49423 {n y : ℕ} (B : Branch n y) (low : 49423≤y) (high : y<49623) : False := by
    let data : List ℕ := [11,3,7,455233,3,1913,5,3,13,7,3,5,197,3,17,17,3,19,313,3,0,5,3,7,61,3,5,0,3,352369,7,3,17,11,3,43,5,3,617,59,3,5,31,3,7,67,3,13,23,3,17,5,3,17,41,3,5,257,3,107,13,3,17,0,3,7,5,3,0,29,3,5,7,3,19,89,3,11,43,3,179,5,3,17,101,3,5,17,3,193,3793,3,113,7,3,41,5,3,29,11]
    have hy := candidatesInSpan B 49423 _ data [49463,49477,49549,49559] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove49463 B
    · exact remove49477 B
    · exact remove49549 B
    · exact remove49559 B

  have span49623 {n y : ℕ} (B : Branch n y) (low : 49623≤y) (high : y<49823) : False := by
    let data : List ℕ := [3,5,0,3,31,1009,3,7,0,3,11,5,3,131,7,3,5,17,3,53,0,3,0,0,3,13,5,3,7,3433,3,5,11,3,17,7,3,97,13,3,23,5,3,11,97,3,5,83,3,7,19,3,17,223,3,41,5,3,89,137,3,5,41,3,13,11,3,17,17,3,7,5,3,157,71,3,5,7,3,67,0,3,44833577,113,3,17,5,3,19,17,3,5,0,3,97,109,3,31,7,3]
    have hy := candidatesInSpan B 49623 _ data [49627,49639,49663,49667,49669,49783,49807] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact remove49627 B
    · exact remove49639 B
    · exact remove49663 B
    · exact remove49667 B
    · exact remove49669 B
    · exact remove49783 B
    · exact remove49807 B

  have span49823 {n y : ℕ} (B : Branch n y) (low : 49823≤y) (high : y<50023) : False := by
    let data : List ℕ := [86689,5,3,13,119297,3,5,19,3,11,353,3,7,79,3,17,5,3,73,7,3,5,47,3,593,53,3,89,31,3,83,5,3,7,97,3,5,41,3,139,7,3,11,29,3,19,5,3,809,17,3,5,17,3,7,13,3,17,39233,3,433,5,3,199,11,3,5,42953,3,47,17,3,29,107,3,7,5,3,23,151,3,5,7,3,527081,41,3,17,17,3,31,5,3,43,13,3,5,11,3,10847633]
    have hy := candidatesInSpan B 49823 _ data [] (by decide) (by decide) low high
    exact (List.not_mem_nil hy)

  have span50023 {n y : ℕ} (B : Branch n y) (low : 50023≤y) (high : y<50223) : False := by
    let data : List ℕ := [17,3,19,7,3,17,5,3,11,163,3,5,41,3,257,552194033,3,7,113,3,13,5,3,23022953,7,3,5,113,3,61,11,3,0,13,3,0,5,3,7,17,3,5,89,3,257,7,3,23,89,3,9011417,5,3,41,17,3,5,181,3,7,41,3,0,11,3,0,5,3,17,103,3,5,13,3,11,131,3,0,19,3,7,5,3,31,53,3,5,7,3,17,61,3,0,23,3,149,5,3,13,3121]
    have hy := candidatesInSpan B 50023 _ data [50087,50093,50147,50153,50177,50207] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact remove50087 B
    · exact remove50093 B
    · exact remove50147 B
    · exact remove50153 B
    · exact remove50177 B
    · exact remove50207 B

  have span50223 {n y : ℕ} (B : Branch n y) (low : 50223≤y) (high : y<50423) : False := by
    let data : List ℕ := [3,5,17,3,233,191,3,11,7,3,47,5,3,109,31,3,5,29,3,17,41,3,7,17,3,89,5,3,137,7,3,5,73,3,201121,19,3,13,179,3,11,5,3,7,17,3,5,67,3,41,7,3,59,17,3,274177,5,3,71,0,3,5,11,3,7,43,3,37,281,3,17,5,3,11,17,3,5,241,3,83,641,3,0,41,3,7,5,3,101,13,3,5,7,3,89,11,3,0,127,3]
    have hy := candidatesInSpan B 50223 _ data [50341,50387,50417] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove50341 B
    · exact remove50387 B
    · exact remove50417 B

  have excludeRange45423to50423 {n y : ℕ} (B : Branch n y) (low : 45423≤y) (high : y<50423) : False := by
    by_cases h0 : y<45623
    · exact span45423 B low h0
    by_cases h1 : y<45823
    · exact span45623 B (Nat.le_of_not_lt h0) h1
    by_cases h2 : y<46023
    · exact span45823 B (Nat.le_of_not_lt h1) h2
    by_cases h3 : y<46223
    · exact span46023 B (Nat.le_of_not_lt h2) h3
    by_cases h4 : y<46423
    · exact span46223 B (Nat.le_of_not_lt h3) h4
    by_cases h5 : y<46623
    · exact span46423 B (Nat.le_of_not_lt h4) h5
    by_cases h6 : y<46823
    · exact span46623 B (Nat.le_of_not_lt h5) h6
    by_cases h7 : y<47023
    · exact span46823 B (Nat.le_of_not_lt h6) h7
    by_cases h8 : y<47223
    · exact span47023 B (Nat.le_of_not_lt h7) h8
    by_cases h9 : y<47423
    · exact span47223 B (Nat.le_of_not_lt h8) h9
    by_cases h10 : y<47623
    · exact span47423 B (Nat.le_of_not_lt h9) h10
    by_cases h11 : y<47823
    · exact span47623 B (Nat.le_of_not_lt h10) h11
    by_cases h12 : y<48023
    · exact span47823 B (Nat.le_of_not_lt h11) h12
    by_cases h13 : y<48223
    · exact span48023 B (Nat.le_of_not_lt h12) h13
    by_cases h14 : y<48423
    · exact span48223 B (Nat.le_of_not_lt h13) h14
    by_cases h15 : y<48623
    · exact span48423 B (Nat.le_of_not_lt h14) h15
    by_cases h16 : y<48823
    · exact span48623 B (Nat.le_of_not_lt h15) h16
    by_cases h17 : y<49023
    · exact span48823 B (Nat.le_of_not_lt h16) h17
    by_cases h18 : y<49223
    · exact span49023 B (Nat.le_of_not_lt h17) h18
    by_cases h19 : y<49423
    · exact span49223 B (Nat.le_of_not_lt h18) h19
    by_cases h20 : y<49623
    · exact span49423 B (Nat.le_of_not_lt h19) h20
    by_cases h21 : y<49823
    · exact span49623 B (Nat.le_of_not_lt h20) h21
    by_cases h22 : y<50023
    · exact span49823 B (Nat.le_of_not_lt h21) h22
    by_cases h23 : y<50223
    · exact span50023 B (Nat.le_of_not_lt h22) h23
    exact span50223 B (Nat.le_of_not_lt h23) high
  exact excludeRange45423to50423 ⟨hn,yp,yd,ylo,phase,known,simple,gap⟩ floor cap

set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem excludeCertifiedRange50423 {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yp : y.Prime) (yd : y∣n) (ylo : 40422<y) (phase : n.factorization y%8=4)
    (known : ∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n)
    (simple : ∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n)
    (gap : ∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (floor : 50423≤y) (cap : y<55423) : False := by
  let Branch (n y : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧ y.Prime ∧ y∣n ∧ 40422<y ∧ n.factorization y%8=4 ∧
    (∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
  let Source (n p d : ℕ) : Prop := p.Prime ∧ p∣n ∧ n.factorization p%(2*d)=d
  have start {n y : ℕ} (B : Branch n y) : Source n y 4 := ⟨B.2.1,B.2.2.1,B.2.2.2.2.1⟩

  have single {n y q : ℕ} (B : Branch n y) (qp : q.Prime)
      (q2 : q≠2) (qz : q≠65537) (qy : q≠y) (qd : q∣n) : Source n q 1 := by
    have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect B.1).1.ne'
    have pos:=qp.factorization_pos_of_dvd n0 qd
    have lt:=mt (qp.pow_dvd_iff_le_factorization n0).mpr (B.2.2.2.2.2.2.1 q qp q2 qz qy)
    exact ⟨qp,qd,by omega⟩

  have force {n y p d r : ℕ} (B : Branch n y) (s : Source n p d)
      (odd : r.Coprime 2) (div : r∣p^d+1) : r∣n :=
    component_divisor B.1 s.1 s.2.1 odd (div.trans (odd_multiple_factor s.2.2))

  have short {n y q : ℕ} (B : Branch n y) (qp : q.Prime) (q2 : q≠2) (qz : q≠65537)
      (qy : q≠y) (qd : q∣n) (lim : q<49468)
      (bad : q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    bad (B.2.2.2.2.2.2.2 q qp q2 qd (B.2.2.2.2.2.2.1 q qp q2 qz qy) lim)

  have duplicate {n y p t d r : ℕ} (B : Branch n y) (s : Source n p d) (u : Source n t 1)
      (rP : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) (odd : (r^2).Coprime 2)
      (t2 : t≠2) (tz : t≠65537) (ty : t≠y) (distinct : p≠t)
      (d1 : r∣p^d+1) (d2 : r∣1+t) : False :=
    no_second_source B.1 s.1 s.2.1 distinct u.1 u.2.1 (B.2.2.2.2.2.2.1 t u.1 t2 tz ty)
      odd d2 (B.2.2.2.2.2.2.1 r rP r2 rz ry) d1 s.2.2

  have badResidue {n y q : ℕ} (B : Branch n y) (s : Source n q 1) (q5 : q≠5)
      (bad : 3∣q+1) : False := by
    have lo := B.2.2.2.1
    have base := (single B) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by omega) (B.2.2.2.2.2.1 5 (by decide))
    exact (duplicate B) s base Nat.prime_three (by decide) (by decide) (by omega) (by decide)
       (by decide) (by decide) (by omega) q5 (by simpa only [pow_one] using bad) (by decide)
  let obstruction (y d : ℕ) : Prop :=
    let N:=(y^4+1)/2
    (1<d ∧ d<y ∧ d∣y) ∨ (1<d ∧ d∣N ∧ (d%24≠1 ∨ d^3≤N ∨ d*d∣N))
  let decidableObstruction (y d : ℕ) : Decidable (obstruction y d) := by dsimp [obstruction]; infer_instance
  let survivors (start : ℕ) (data : List ℕ) : List ℕ :=
    data.foldr (fun d rest s=>@ite _ (obstruction s d) (decidableObstruction s d)
      (rest (s+2)) (s::rest (s+2))) (fun _=>[]) start
  have neverObstructed {y N d : ℕ} (yp : y.Prime) (id : N=(y^4+1)/2) (sq : Squarefree N)
      (eligible : ∀q∈N.primeFactors, q%24=1 ∧ N<q^3) : ¬obstruction y d := by
    intro rejected
    rcases rejected with ⟨big,less,div⟩|⟨big,dv,bad⟩
    · exact Nat.not_prime_of_dvd_of_lt div big less yp
    rw [←id] at dv bad
    have npos : N≠0 := by intro e; rw [e] at sq; exact not_squarefree_zero sq
    have pd := Nat.minFac_dvd d
    have pp := Nat.minFac_prime (by omega : d≠1)
    have data := eligible d.minFac (Nat.mem_primeFactors.mpr ⟨pp,pd.trans dv,npos⟩)
    rcases bad with bad|bad|bad
    · have all (r : ℕ) (hr:r∈d.primeFactors) : r≡1 [MOD 24] := by
        obtain ⟨pr,rd,_⟩ := Nat.mem_primeFactors.mp hr
        exact (eligible r (Nat.mem_primeFactors.mpr ⟨pr,rd.trans dv,npos⟩)).1
      have res := Nat.ModEq.prod_one all
      rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd dv sq)] at res
      exact bad res
    · have le := Nat.pow_le_pow_left (Nat.minFac_le (by omega : 0<d)) 3
      omega
    · have unit := sq d bad
      have one := Nat.isUnit_iff.mp unit
      omega
  have survivors_cover {y : ℕ} (admissible : ∀d:ℕ,¬obstruction y d)
      (data : List ℕ) (start i : ℕ) (cap : i<data.length) (ig : y=start+2*i) :
      y∈survivors start data := by
    induction data generalizing start i with
    | nil => simp at cap
    | cons d ds ih =>
      cases i with
      | zero =>
        have eq : y=start := by omega
        subst start
        simp [survivors,admissible d]
      | succ i =>
        have tail := ih (start+2) i (by simpa using cap) (by omega)
        change y∈(@ite _ (obstruction start d) (decidableObstruction start d) (survivors (start+2) ds) (start::survivors (start+2) ds))
        split
        · exact tail
        · exact List.mem_cons_of_mem _ tail
  have noWitness {n y : ℕ} (B : Branch n y) (hi : y<17000000) :
      ∀ d : ℕ, ¬obstruction y d := by
    let N := (y^4+1)/2
    obtain ⟨shape,all⟩ := Components.quarticComponent B.1 B.2.2.2.2.2.1 B.2.2.2.2.2.2.2 B.2.2.2.2.2.2.1 B.2.1 B.2.2.1 B.2.2.2.1 hi B.2.2.2.2.1
    have sq : Squarefree N := by
      rcases shape with pr|⟨p,q,pp,qp,ne,eq⟩
      · exact pr.squarefree
      · change (y^4+1)/2=p*q at eq
        change Squarefree ((y^4+1)/2)
        rw [eq]
        exact (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne.ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
    intro d
    exact neverObstructed B.2.1 (N:=N) rfl sq all
  have sourceFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1) : Source n q 1 :=
    single B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2)
  have smallFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1 ∧ q<49468 ∧
        q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    short B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2.1) h.2.2.2.2.2.1 h.2.2.2.2.2.2
  have repeatedSource {n y p t d q : ℕ} (B : Branch n y) (sp : Source n p d) (st : Source n t 1)
      (pr : q.Prime) (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ (q^2).Coprime 2 ∧ t≠2 ∧ t≠65537 ∧ t≠y ∧
        p≠t ∧ q∣p^d+1 ∧ q∣1+t) : False := by
    obtain ⟨q2,qz,qy,co,t2,tz,ty,ne,dp,dt⟩:=h
    exact duplicate B sp st pr q2 qz qy co t2 tz ty ne dp dt
  have candidatesInSpan {n y : ℕ} (B : Branch n y) (start stop : ℕ) (data kept : List ℕ)
      (size : 2<start ∧ stop≤17000000 ∧ start%2=1 ∧ stop=start+2*data.length)
      (checked : survivors start data=kept) (low : start≤y) (high : y<stop) : y∈kept := by
    obtain ⟨large,cap,parity,len⟩ := size
    have admissible := noWitness B (high.trans_le cap)
    have odd := B.2.1.eq_two_or_odd.resolve_left (ne_of_gt (large.trans_le low))
    let i := (y-start)/2
    have bound : i<data.length := by dsimp [i]; clear * - low high len; omega
    have eq : y=start+2*i := by dsimp [i]; clear * - low odd parity; omega
    rw [←checked]
    exact survivors_cover admissible data start i bound eq
  have remove50459 {n : ℕ} (B : Branch n 50459) : False := by
    have s212344897 : Source n 212344897 1 := sourceFromShift B (primes10 212344897 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 461 (by decide)) s212344897 (by decide)

  have remove50503 {n : ℕ} (B : Branch n 50503) : False := by
    have s3252660325859477041 : Source n 3252660325859477041 1 := sourceFromShift B (primes12 3252660325859477041 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 1063 (by decide)) s3252660325859477041 (by decide)

  have remove50723 {n : ℕ} (B : Branch n 50723) : False := by
    have s3309708397429503721 : Source n 3309708397429503721 1 := sourceFromShift B (primes12 3309708397429503721 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s3309708397429503721 (by decide)

  have remove50741 {n : ℕ} (B : Branch n 50741) : False := by
    have s3314408945147072281 : Source n 3314408945147072281 1 := sourceFromShift B (primes12 3314408945147072281 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes2 2239 (by decide)) s3314408945147072281 (by decide)

  have remove50773 {n : ℕ} (B : Branch n 50773) : False := by
    have s15416953 : Source n 15416953 1 := sourceFromShift B (primes9 15416953 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s15416953 s223 (primes0 7 (by decide)) (by decide)

  have remove50857 {n : ℕ} (B : Branch n 50857) : False := by
    have s3344821579486966801 : Source n 3344821579486966801 1 := sourceFromShift B (primes12 3344821579486966801 (by decide)) (start B) (by decide)
    have s21070657 : Source n 21070657 1 := sourceFromShift B (primes9 21070657 (by decide)) s3344821579486966801 (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s21070657 s223 (primes0 7 (by decide)) (by decide)

  have remove50893 {n : ℕ} (B : Branch n 50893) : False := by
    have s3354302397658153801 : Source n 3354302397658153801 1 := sourceFromShift B (primes12 3354302397658153801 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3354302397658153801 s223 (primes0 7 (by decide)) (by decide)

  have remove50929 {n : ℕ} (B : Branch n 50929) : False := by
    have s3363803356428783841 : Source n 3363803356428783841 1 := sourceFromShift B (primes12 3363803356428783841 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3363803356428783841 s223 (primes0 7 (by decide)) (by decide)

  have remove51193 {n : ℕ} (B : Branch n 51193) : False := by
    have s3434095173924558001 : Source n 3434095173924558001 1 := sourceFromShift B (primes12 3434095173924558001 (by decide)) (start B) (by decide)
    have s3967 : Source n 3967 1 := (single B) (primes3 3967 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 3967 (by decide))
    exact repeatedSource B s3434095173924558001 s3967 (primes0 31 (by decide)) (by decide)

  have remove51217 {n : ℕ} (B : Branch n 51217) : False := by
    have s3440539512843612961 : Source n 3440539512843612961 1 := sourceFromShift B (primes12 3440539512843612961 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 211 (by decide)) s3440539512843612961 (by decide)

  have remove51239 {n : ℕ} (B : Branch n 51239) : False := by
    have s3446454787290142321 : Source n 3446454787290142321 1 := sourceFromShift B (primes12 3446454787290142321 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes5 15307 (by decide)) s3446454787290142321 (by decide)

  have remove51241 {n : ℕ} (B : Branch n 51241) : False := by
    have s3446992917476843281 : Source n 3446992917476843281 1 := sourceFromShift B (primes12 3446992917476843281 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s3446992917476843281 s607 (primes0 19 (by decide)) (by decide)

  have remove51307 {n : ℕ} (B : Branch n 51307) : False := by
    have s3464786594701623001 : Source n 3464786594701623001 1 := sourceFromShift B (primes12 3464786594701623001 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3464786594701623001 s223 (primes0 7 (by decide)) (by decide)

  have remove51361 {n : ℕ} (B : Branch n 51361) : False := by
    have s40194361 : Source n 40194361 1 := sourceFromShift B (primes9 40194361 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 13 (by decide)) s40194361 (by decide)

  have remove51407 {n : ℕ} (B : Branch n 51407) : False := by
    have s3491877863619381601 : Source n 3491877863619381601 1 := sourceFromShift B (primes12 3491877863619381601 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 613 (by decide)) s3491877863619381601 (by decide)

  have remove51413 {n : ℕ} (B : Branch n 51413) : False := by
    have s3493508375843585881 : Source n 3493508375843585881 1 := sourceFromShift B (primes12 3493508375843585881 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes3 4447 (by decide)) s3493508375843585881 (by decide)

  have remove51421 {n : ℕ} (B : Branch n 51421) : False := by
    have s3495683280313208041 : Source n 3495683280313208041 1 := sourceFromShift B (primes12 3495683280313208041 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes3 4483 (by decide)) s3495683280313208041 (by decide)

  have remove51511 {n : ℕ} (B : Branch n 51511) : False := by
    have s3520220993403850321 : Source n 3520220993403850321 1 := sourceFromShift B (primes12 3520220993403850321 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s3520220993403850321 s607 (primes0 19 (by decide)) (by decide)

  have remove51517 {n : ℕ} (B : Branch n 51517) : False := by
    have s3521861421006830761 : Source n 3521861421006830761 1 := sourceFromShift B (primes12 3521861421006830761 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3521861421006830761 s223 (primes0 7 (by decide)) (by decide)

  have remove51599 {n : ℕ} (B : Branch n 51599) : False := by
    have s3544338108595576801 : Source n 3544338108595576801 1 := sourceFromShift B (primes12 3544338108595576801 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 877 (by decide)) s3544338108595576801 (by decide)

  have remove51647 {n : ℕ} (B : Branch n 51647) : False := by
    have s3557545013326093441 : Source n 3557545013326093441 1 := sourceFromShift B (primes12 3557545013326093441 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 61 (by decide)) s3557545013326093441 (by decide)

  have remove51673 {n : ℕ} (B : Branch n 51673) : False := by
    have s3564714145323473521 : Source n 3564714145323473521 1 := sourceFromShift B (primes12 3564714145323473521 (by decide)) (start B) (by decide)
    have s1782357072661736761 : Source n 1782357072661736761 1 := sourceFromShift B (primes11 1782357072661736761 (by decide)) s3564714145323473521 (by decide)
    have s1018949 : Source n 1018949 1 := sourceFromShift B (primes7 1018949 (by decide)) s1782357072661736761 (by decide)
    exact (badResidue B) s1018949 (by decide) (by decide)

  have remove51679 {n : ℕ} (B : Branch n 51679) : False := by
    have s3566370097979979841 : Source n 3566370097979979841 1 := sourceFromShift B (primes12 3566370097979979841 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 601 (by decide)) s3566370097979979841 (by decide)

  have remove51683 {n : ℕ} (B : Branch n 51683) : False := by
    have s3567474386895667561 : Source n 3567474386895667561 1 := sourceFromShift B (primes12 3567474386895667561 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes4 6073 (by decide)) s3567474386895667561 (by decide)

  have remove51691 {n : ℕ} (B : Branch n 51691) : False := by
    have s3569683734052894681 : Source n 3569683734052894681 1 := sourceFromShift B (primes12 3569683734052894681 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3569683734052894681 s223 (primes0 7 (by decide)) (by decide)

  have remove51719 {n : ℕ} (B : Branch n 51719) : False := by
    have s6495889 : Source n 6495889 1 := sourceFromShift B (primes8 6495889 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s6495889 s19 (primes0 5 (by decide)) (by decide)

  have remove51803 {n : ℕ} (B : Branch n 51803) : False := by
    have s3600722472242277241 : Source n 3600722472242277241 1 := sourceFromShift B (primes12 3600722472242277241 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3600722472242277241 s223 (primes0 7 (by decide)) (by decide)

  have remove51817 {n : ℕ} (B : Branch n 51817) : False := by
    have s40695049 : Source n 40695049 1 := sourceFromShift B (primes9 40695049 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 5 (primes0 5 (by decide)) (by decide) (by decide) (by decide) ((force B) s40695049 (by decide) (by decide))

  have remove51829 {n : ℕ} (B : Branch n 51829) : False := by
    have s3607956747397574041 : Source n 3607956747397574041 1 := sourceFromShift B (primes12 3607956747397574041 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 193 (by decide)) s3607956747397574041 (by decide)

  have remove51907 {n : ℕ} (B : Branch n 51907) : False := by
    have s3629724989072274601 : Source n 3629724989072274601 1 := sourceFromShift B (primes12 3629724989072274601 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s3629724989072274601 (by decide)

  have remove51949 {n : ℕ} (B : Branch n 51949) : False := by
    have s26368609 : Source n 26368609 1 := sourceFromShift B (primes9 26368609 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s26368609 s19 (primes0 5 (by decide)) (by decide)

  have remove52081 {n : ℕ} (B : Branch n 52081) : False := by
    have s361736521 : Source n 361736521 1 := sourceFromShift B (primes10 361736521 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s361736521 (by decide) (by decide))

  have remove52121 {n : ℕ} (B : Branch n 52121) : False := by
    have s307770063721 : Source n 307770063721 1 := sourceFromShift B (primes11 307770063721 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s307770063721 (by decide)

  have remove52183 {n : ℕ} (B : Branch n 52183) : False := by
    have s3707542828691404561 : Source n 3707542828691404561 1 := sourceFromShift B (primes12 3707542828691404561 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s3707542828691404561 (by decide)

  have remove52291 {n : ℕ} (B : Branch n 52291) : False := by
    have s3738331354643219881 : Source n 3738331354643219881 1 := sourceFromShift B (primes12 3738331354643219881 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 163 (by decide)) s3738331354643219881 (by decide)

  have remove52361 {n : ℕ} (B : Branch n 52361) : False := by
    have s3758389041215405521 : Source n 3758389041215405521 1 := sourceFromShift B (primes12 3758389041215405521 (by decide)) (start B) (by decide)
    have s2131141 : Source n 2131141 1 := sourceFromShift B (primes8 2131141 (by decide)) s3758389041215405521 (by decide)
    exact smallFromShift B (primes0 13 (by decide)) s2131141 (by decide)

  have remove52391 {n : ℕ} (B : Branch n 52391) : False := by
    have s3767009855111284081 : Source n 3767009855111284081 1 := sourceFromShift B (primes13 3767009855111284081 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3767009855111284081 s223 (primes0 7 (by decide)) (by decide)

  have remove52529 {n : ℕ} (B : Branch n 52529) : False := by
    have s3806856769079948641 : Source n 3806856769079948641 1 := sourceFromShift B (primes13 3806856769079948641 (by decide)) (start B) (by decide)
    have s436676329 : Source n 436676329 1 := sourceFromShift B (primes10 436676329 (by decide)) s3806856769079948641 (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s436676329 s19 (primes0 5 (by decide)) (by decide)

  have remove52543 {n : ℕ} (B : Branch n 52543) : False := by
    have s3874393 : Source n 3874393 1 := sourceFromShift B (primes8 3874393 (by decide)) (start B) (by decide)
    have s1937197 : Source n 1937197 1 := sourceFromShift B (primes8 1937197 (by decide)) s3874393 (by decide)
    exact B.2.2.2.2.2.2.1 23 (primes0 23 (by decide)) (by decide) (by decide) (by decide) ((force B) s1937197 (by decide) (by decide))

  have remove52639 {n : ℕ} (B : Branch n 52639) : False := by
    have s1872553 : Source n 1872553 1 := sourceFromShift B (primes8 1872553 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 71 (by decide)) s1872553 (by decide)

  have remove52711 {n : ℕ} (B : Branch n 52711) : False := by
    have s3859890870372564721 : Source n 3859890870372564721 1 := sourceFromShift B (primes13 3859890870372564721 (by decide)) (start B) (by decide)
    have s380203 : Source n 380203 1 := sourceFromShift B (primes7 380203 (by decide)) s3859890870372564721 (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s380203 (by decide)

  have remove52813 {n : ℕ} (B : Branch n 52813) : False := by
    have s3889854493218897481 : Source n 3889854493218897481 1 := sourceFromShift B (primes13 3889854493218897481 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes4 8821 (by decide)) s3889854493218897481 (by decide)

  have remove52883 {n : ℕ} (B : Branch n 52883) : False := by
    have s195881929 : Source n 195881929 1 := sourceFromShift B (primes10 195881929 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s195881929 s19 (primes0 5 (by decide)) (by decide)

  have remove52937 {n : ℕ} (B : Branch n 52937) : False := by
    have s3926515418265894481 : Source n 3926515418265894481 1 := sourceFromShift B (primes13 3926515418265894481 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3926515418265894481 s223 (primes0 7 (by decide)) (by decide)

  have remove52951 {n : ℕ} (B : Branch n 52951) : False := by
    have s3930670774759088401 : Source n 3930670774759088401 1 := sourceFromShift B (primes13 3930670774759088401 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3930670774759088401 s223 (primes0 7 (by decide)) (by decide)

  have remove53077 {n : ℕ} (B : Branch n 53077) : False := by
    have s3968217570093074521 : Source n 3968217570093074521 1 := sourceFromShift B (primes13 3968217570093074521 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s3968217570093074521 s223 (primes0 7 (by decide)) (by decide)

  have remove53087 {n : ℕ} (B : Branch n 53087) : False := by
    have s3971208951792962881 : Source n 3971208951792962881 1 := sourceFromShift B (primes13 3971208951792962881 (by decide)) (start B) (by decide)
    have s1985604475896481441 : Source n 1985604475896481441 1 := sourceFromShift B (primes12 1985604475896481441 (by decide)) s3971208951792962881 (by decide)
    have s21414313 : Source n 21414313 1 := sourceFromShift B (primes9 21414313 (by decide)) s1985604475896481441 (by decide)
    exact smallFromShift B (primes2 1453 (by decide)) s21414313 (by decide)

  have remove53279 {n : ℕ} (B : Branch n 53279) : False := by
    have s10280089 : Source n 10280089 1 := sourceFromShift B (primes9 10280089 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s10280089 s19 (primes0 5 (by decide)) (by decide)

  have remove53281 {n : ℕ} (B : Branch n 53281) : False := by
    have s4029577133396765761 : Source n 4029577133396765761 1 := sourceFromShift B (primes13 4029577133396765761 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s4029577133396765761 s223 (primes0 7 (by decide)) (by decide)

  have remove53359 {n : ℕ} (B : Branch n 53359) : False := by
    have s4053225178929730081 : Source n 4053225178929730081 1 := sourceFromShift B (primes13 4053225178929730081 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 67 (by decide)) s4053225178929730081 (by decide)

  have remove53381 {n : ℕ} (B : Branch n 53381) : False := by
    have s4059913918755003961 : Source n 4059913918755003961 1 := sourceFromShift B (primes13 4059913918755003961 (by decide)) (start B) (by decide)
    have s2029956959377501981 : Source n 2029956959377501981 1 := sourceFromShift B (primes12 2029956959377501981 (by decide)) s4059913918755003961 (by decide)
    exact smallFromShift B (primes0 23 (by decide)) s2029956959377501981 (by decide)

  have remove53411 {n : ℕ} (B : Branch n 53411) : False := by
    have s4069048264746438121 : Source n 4069048264746438121 1 := sourceFromShift B (primes13 4069048264746438121 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s4069048264746438121 s607 (primes0 19 (by decide)) (by decide)

  have remove53441 {n : ℕ} (B : Branch n 53441) : False := by
    have s4078198015507255681 : Source n 4078198015507255681 1 := sourceFromShift B (primes13 4078198015507255681 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s4078198015507255681 s223 (primes0 7 (by decide)) (by decide)

  have remove53453 {n : ℕ} (B : Branch n 53453) : False := by
    have s4081862233024128841 : Source n 4081862233024128841 1 := sourceFromShift B (primes13 4081862233024128841 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes2 2671 (by decide)) s4081862233024128841 (by decide)

  have remove53503 {n : ℕ} (B : Branch n 53503) : False := by
    have s4097156390783639041 : Source n 4097156390783639041 1 := sourceFromShift B (primes13 4097156390783639041 (by decide)) (start B) (by decide)
    have s1059336643 : Source n 1059336643 1 := sourceFromShift B (primes10 1059336643 (by decide)) s4097156390783639041 (by decide)
    have s264834161 : Source n 264834161 1 := sourceFromShift B (primes10 264834161 (by decide)) s1059336643 (by decide)
    exact (badResidue B) s264834161 (by decide) (by decide)

  have remove53597 {n : ℕ} (B : Branch n 53597) : False := by
    have s4126025714431025641 : Source n 4126025714431025641 1 := sourceFromShift B (primes13 4126025714431025641 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s4126025714431025641 s607 (primes0 19 (by decide)) (by decide)

  have remove53653 {n : ℕ} (B : Branch n 53653) : False := by
    have s4143296816733479641 : Source n 4143296816733479641 1 := sourceFromShift B (primes13 4143296816733479641 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 307 (by decide)) s4143296816733479641 (by decide)

  have remove53699 {n : ℕ} (B : Branch n 53699) : False := by
    have s343327729 : Source n 343327729 1 := sourceFromShift B (primes10 343327729 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s343327729 s19 (primes0 5 (by decide)) (by decide)

  have remove53849 {n : ℕ} (B : Branch n 53849) : False := by
    have s4204172963569234801 : Source n 4204172963569234801 1 := sourceFromShift B (primes13 4204172963569234801 (by decide)) (start B) (by decide)
    have s2102086481784617401 : Source n 2102086481784617401 1 := sourceFromShift B (primes12 2102086481784617401 (by decide)) s4204172963569234801 (by decide)
    exact smallFromShift B (primes5 17789 (by decide)) s2102086481784617401 (by decide)

  have remove53917 {n : ℕ} (B : Branch n 53917) : False := by
    have s4225449179242733161 : Source n 4225449179242733161 1 := sourceFromShift B (primes13 4225449179242733161 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s4225449179242733161 s223 (primes0 7 (by decide)) (by decide)

  have remove53951 {n : ℕ} (B : Branch n 53951) : False := by
    have s4236117519244790401 : Source n 4236117519244790401 1 := sourceFromShift B (primes13 4236117519244790401 (by decide)) (start B) (by decide)
    have s440911 : Source n 440911 1 := sourceFromShift B (primes7 440911 (by decide)) s4236117519244790401 (by decide)
    exact smallFromShift B (primes0 17 (by decide)) s440911 (by decide)

  have remove54121 {n : ℕ} (B : Branch n 54121) : False := by
    have s4289762558903767441 : Source n 4289762558903767441 1 := sourceFromShift B (primes13 4289762558903767441 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s4289762558903767441 (by decide) (by decide))

  have remove54139 {n : ℕ} (B : Branch n 54139) : False := by
    have s4295472302341502521 : Source n 4295472302341502521 1 := sourceFromShift B (primes13 4295472302341502521 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes3 3943 (by decide)) s4295472302341502521 (by decide)

  have remove54193 {n : ℕ} (B : Branch n 54193) : False := by
    have s465558817 : Source n 465558817 1 := sourceFromShift B (primes10 465558817 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes3 2767 (by decide)) s465558817 (by decide)

  have remove54251 {n : ℕ} (B : Branch n 54251) : False := by
    have s4331127770563671001 : Source n 4331127770563671001 1 := sourceFromShift B (primes13 4331127770563671001 (by decide)) (start B) (by decide)
    have s1454053 : Source n 1454053 1 := sourceFromShift B (primes8 1454053 (by decide)) s4331127770563671001 (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1454053 s223 (primes0 7 (by decide)) (by decide)

  have remove54319 {n : ℕ} (B : Branch n 54319) : False := by
    have s4352883748275622561 : Source n 4352883748275622561 1 := sourceFromShift B (primes13 4352883748275622561 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s4352883748275622561 s607 (primes0 19 (by decide)) (by decide)

  have remove54361 {n : ℕ} (B : Branch n 54361) : False := by
    have s4366362145554929521 : Source n 4366362145554929521 1 := sourceFromShift B (primes13 4366362145554929521 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s4366362145554929521 s607 (primes0 19 (by decide)) (by decide)

  have remove54727 {n : ℕ} (B : Branch n 54727) : False := by
    have s4485145865346415921 : Source n 4485145865346415921 1 := sourceFromShift B (primes13 4485145865346415921 (by decide)) (start B) (by decide)
    have s3967 : Source n 3967 1 := (single B) (primes3 3967 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 3967 (by decide))
    exact repeatedSource B s4485145865346415921 s3967 (primes0 31 (by decide)) (by decide)

  have remove54751 {n : ℕ} (B : Branch n 54751) : False := by
    have s4493018712789672001 : Source n 4493018712789672001 1 := sourceFromShift B (primes13 4493018712789672001 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s4493018712789672001 s223 (primes0 7 (by decide)) (by decide)

  have remove54877 {n : ℕ} (B : Branch n 54877) : False := by
    have s513457201 : Source n 513457201 1 := sourceFromShift B (primes10 513457201 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 227 (by decide)) s513457201 (by decide)

  have remove54917 {n : ℕ} (B : Branch n 54917) : False := by
    have s4547756704802159161 : Source n 4547756704802159161 1 := sourceFromShift B (primes13 4547756704802159161 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 193 (by decide)) s4547756704802159161 (by decide)

  have remove54941 {n : ℕ} (B : Branch n 54941) : False := by
    have s2187817 : Source n 2187817 1 := sourceFromShift B (primes8 2187817 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 29 (by decide)) s2187817 (by decide)

  have remove54983 {n : ℕ} (B : Branch n 54983) : False := by
    have s4569658372134611761 : Source n 4569658372134611761 1 := sourceFromShift B (primes13 4569658372134611761 (by decide)) (start B) (by decide)
    have s2046631 : Source n 2046631 1 := sourceFromShift B (primes8 2046631 (by decide)) s4569658372134611761 (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s2046631 (by decide) (by decide))

  have remove55109 {n : ℕ} (B : Branch n 55109) : False := by
    have s4611690212598769081 : Source n 4611690212598769081 1 := sourceFromShift B (primes13 4611690212598769081 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 937 (by decide)) s4611690212598769081 (by decide)

  have remove55171 {n : ℕ} (B : Branch n 55171) : False := by
    have s12137617 : Source n 12137617 1 := sourceFromShift B (primes9 12137617 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s12137617 s607 (primes0 19 (by decide)) (by decide)

  have remove55229 {n : ℕ} (B : Branch n 55229) : False := by
    have s4651989474438819241 : Source n 4651989474438819241 1 := sourceFromShift B (primes13 4651989474438819241 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 61 (by decide)) s4651989474438819241 (by decide)

  have remove55249 {n : ℕ} (B : Branch n 55249) : False := by
    have s4658731609204452001 : Source n 4658731609204452001 1 := sourceFromShift B (primes13 4658731609204452001 (by decide)) (start B) (by decide)
    have s48066043 : Source n 48066043 1 := sourceFromShift B (primes9 48066043 (by decide)) s4658731609204452001 (by decide)
    exact smallFromShift B (primes0 13 (by decide)) s48066043 (by decide)

  have remove55291 {n : ℕ} (B : Branch n 55291) : False := by
    have s4672913944299245881 : Source n 4672913944299245881 1 := sourceFromShift B (primes13 4672913944299245881 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s4672913944299245881 (by decide)

  have remove55339 {n : ℕ} (B : Branch n 55339) : False := by
    have s2555089 : Source n 2555089 1 := sourceFromShift B (primes8 2555089 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s2555089 s19 (primes0 5 (by decide)) (by decide)

  have remove55399 {n : ℕ} (B : Branch n 55399) : False := by
    have s4709531499079369201 : Source n 4709531499079369201 1 := sourceFromShift B (primes13 4709531499079369201 (by decide)) (start B) (by decide)
    have s2354765749539684601 : Source n 2354765749539684601 1 := sourceFromShift B (primes12 2354765749539684601 (by decide)) s4709531499079369201 (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s2354765749539684601 (by decide)

  have span50423 {n y : ℕ} (B : Branch n y) (low : 50423≤y) (high : y<50623) : False := by
    let data : List ℕ := [30937,5,3,211,29,3,5,31,3,17,73,3,61,7,3,13,5,3,0,128257,3,5,109,3,41,17,3,7,11,3,19,5,3,29,7,3,5,1433,3,11,0,3,17,53,3,433,5,3,7,19,3,5,3361,3,13,7,3,97,17,3,17,5,3,17,835362833,3,5,13,3,7,59,3,11,61,3,103,5,3,37,313,3,5,97,3,41,223697,3,19,73,3,7,5,3,13,11,3,5,7,3,223]
    have hy := candidatesInSpan B 50423 _ data [50459,50503] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove50459 B
    · exact remove50503 B

  have span50623 {n y : ℕ} (B : Branch n y) (low : 50623≤y) (high : y<50823) : False := by
    let data : List ℕ := [23,3,5849,197,3,11,5,3,79,89,3,5,601,3,17,37,3,179,7,3,29,5,3,23,6217,3,5,11,3,59,13001,3,7,173,3,163,5,3,11,7,3,5,2620014977,3,17,13,3,41,67,3,0,5,3,7,97,3,5,113,3,0,7,3,31,19,3,17,5,3,193,23,3,5,89,3,7,0,3,17,17,3,43,5,3,263537,13,3,5,79,3,37,101,3,23,11,3,7,5,3,89,17]
    have hy := candidatesInSpan B 50623 _ data [50723,50741,50773] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove50723 B
    · exact remove50741 B
    · exact remove50773 B

  have span50823 {n y : ℕ} (B : Branch n y) (low : 50823≤y) (high : y<51023) : False := by
    let data : List ℕ := [3,5,7,3,11,19553,3,29,17,3,13,5,3,17,211,3,5,0,3,181,19,3,41,7,3,17,5,3,83,17,3,5,151,3,73,0,3,7,23,3,109,5,3,193,7,3,5,59,3,13,17,3,127,0,3,31,5,3,7,11,3,5,13,3,17,7,3,17,131,3,11,5,3,2753,2211977,3,5,19,3,7,17,3,67,97,3,1206713,5,3,13,41,3,5,11,3,29,139,3,17,163,3]
    have hy := candidatesInSpan B 50823 _ data [50857,50893,50929] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove50857 B
    · exact remove50893 B
    · exact remove50929 B

  have span51023 {n y : ℕ} (B : Branch n y) (low : 51023≤y) (high : y<51223) : False := by
    let data : List ℕ := [7,5,3,11,41,3,5,7,3,43,17,3,80833,71,3,19,5,3,17,224201,3,5,223,3,7937,11,3,13,7,3,23,5,3,47,19,3,5,37,3,137,13,3,7,10243889,3,79,5,3,17,7,3,5,29,3,5569,1361,3,6529,11,3,199,5,3,7,17,3,5,2081,3,11,7,3,19,97,3,73,5,3,61,13,3,5,17,3,7,0,3,137,593,3,1889,5,3,41,83,3,5,0,3,17]
    have hy := candidatesInSpan B 51023 _ data [51193,51217] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove51193 B
    · exact remove51217 B

  have span51223 {n y : ℕ} (B : Branch n y) (low : 51223≤y) (high : y<51423) : False := by
    let data : List ℕ := [181,3,11,17,3,7,5,3,0,0,3,5,7,3,53,107,3,17,13,3,17,5,3,167,11,3,5,47,3,19,401,3,17,7,3,11,5,3,43,29,3,5,0,3,13,23,3,7,19,3,17,5,3,41,7,3,5,11,3,73,24017153,3,193,17,3,89,5,3,7,0,3,5,31,3,47,7,3,83,191,3,17,5,3,13,17,3,5,103,3,7,11,3,0,101,3,0,5,3,1033,0]
    have hy := candidatesInSpan B 51223 _ data [51239,51241,51307,51361,51407,51413,51421] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact remove51239 B
    · exact remove51241 B
    · exact remove51307 B
    · exact remove51361 B
    · exact remove51407 B
    · exact remove51413 B
    · exact remove51421 B

  have span51423 {n y : ℕ} (B : Branch n y) (low : 51423≤y) (high : y<51623) : False := by
    let data : List ℕ := [3,5,17,3,1414577,19,3,16217,32009,3,7,5,3,497137,23,3,5,7,3,17,53,3,13,11,3,75660209,5,3,89,233,3,5,73,3,11,13,3,23,7,3,409,5,3,19,0,3,5,0,3,937,67,3,7,227,3,29,5,3,577,7,3,5,19,3,41,31,3,11,47,3,17,5,3,7,13,3,5,26209,3,41,7,3,79,23,3,17,5,3,0,11,3,5,2713,3,7,761,3,71,41,3]
    have hy := candidatesInSpan B 51423 _ data [51511,51517,51599] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove51511 B
    · exact remove51517 B
    · exact remove51599 B

  have span51623 {n y : ℕ} (B : Branch n y) (low : 51623≤y) (high : y<51823) : False := by
    let data : List ℕ := [11,5,3,17,17,3,5,17,3,113,43,3,0,13,3,7,5,3,113,19,3,5,7,3,163,0,3,31,0,3,0,5,3,11,0,3,5,17,3,13,149,3,29,7,3,31793,5,3,0,89,3,5,13,3,17,11,3,7,31,3,59,5,3,4670297,7,3,5,73,3,191,37,3,17,41,3,23,5,3,7,53,3,5,337,3,67,7,3,17,11,3,0,5,3,103,197,3,5,0,3,7]
    have hy := candidatesInSpan B 51623 _ data [51647,51673,51679,51683,51691,51719,51803,51817] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact remove51647 B
    · exact remove51673 B
    · exact remove51679 B
    · exact remove51683 B
    · exact remove51691 B
    · exact remove51719 B
    · exact remove51803 B
    · exact remove51817 B

  have span51823 {n y : ℕ} (B : Branch n y) (low : 51823≤y) (high : y<52023) : False := by
    let data : List ℕ := [29,3,41,0,3,17,5,3,10321,47,3,5,139,3,19,282409,3,13,17,3,7,5,3,17,25657,3,5,7,3,29,13,3,11,19,3,17,5,3,17,17,3,5,0,3,23,73,3,193,7,3,137,5,3,209188817,11,3,5,167,3,2297,127,3,7,0,3,11,5,3,223,7,3,5,157,3,17,59957561,3,17,59,3,227,5,3,7,41,3,5,11,3,149,7,3,131,337,3,13,5,3,11,2753]
    have hy := candidatesInSpan B 51823 _ data [51829,51907,51949] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove51829 B
    · exact remove51907 B
    · exact remove51949 B

  have span52023 {n y : ℕ} (B : Branch n y) (low : 52023≤y) (high : y<52223) : False := by
    let data : List ℕ := [3,5,73,3,7,61,3,17,13,3,71,5,3,23,303889,3,5,521,3,79,11,3,41,17,3,7,5,3,19,0,3,5,7,3,13,113,3,59,53,3,17,5,3,107,31,3,5,13,3,0,47,3,21737,7,3,37,5,3,17,23,3,5,17,3,11,97,3,7,43,3,4889,5,3,13,7,3,5,281,3,17,0,3,23,14737,3,19,5,3,7,301841,3,5,17,3,109,7,3,11,79,3]
    have hy := candidatesInSpan B 52023 _ data [52081,52121,52183] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove52081 B
    · exact remove52121 B
    · exact remove52183 B

  have span52223 {n y : ℕ} (B : Branch n y) (low : 52223≤y) (high : y<52423) : False := by
    let data : List ℕ := [361027577,5,3,29,19,3,5,41,3,7,89,3,13,17,3,259390289,5,3,953,11,3,5,17,3,167,13,3,61,23,3,7,5,3,41,0,3,5,7,3,17,193,3,19,17,3,41,5,3,113,409,3,5,11,3,43,59,3,199,7,3,17,5,3,11,13,3,5,41,3,0,73,3,7,17,3,83,5,3,17,7,3,5,10513,3,0,11,3,151,61,3,13,5,3,7,17,3,5,23,3,19]
    have hy := candidatesInSpan B 52223 _ data [52291,52361,52391] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove52291 B
    · exact remove52361 B
    · exact remove52391 B

  have span52423 {n y : ℕ} (B : Branch n y) (low : 52423≤y) (high : y<52623) : False := by
    let data : List ℕ := [7,3,103,13,3,89,5,3,41,229,3,5,179,3,7,17,3,2897,11,3,23,5,3,71,137,3,5,97,3,11,31,3,73,267521,3,7,5,3,47,113,3,5,7,3,17,17,3,175937,29,3,53,5,3,0,131,3,5,107,3,97,0,3,11,7,3,45337,5,3,13,233,3,5,137,3,761,19,3,7,17,3,17,5,3,43,7,3,5,149,3,23,41,3,31,5953,3,11,5,3,7,101]
    have hy := candidatesInSpan B 52423 _ data [52529,52543] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove52529 B
    · exact remove52543 B

  have span52623 {n y : ℕ} (B : Branch n y) (low : 52623≤y) (high : y<52823) : False := by
    let data : List ℕ := [3,5,617,3,424169,7,3,13,0,3,61,5,3,17,37,3,5,11,3,7,13,3,353,31,3,1049,5,3,11,139,3,5,19,3,17,23,3,46337,151,3,7,5,3,17,0,3,5,7,3,97,11,3,113,67,3,93337,5,3,23,13,3,5,433,3,17,71,3,73,7,3,19,5,3,73,113,3,5,89,3,47,17,3,7,11,3,13,5,3,37,7,3,5,1889,3,11,0,3,17,13,3]
    have hy := candidatesInSpan B 52623 _ data [52639,52711,52813] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove52639 B
    · exact remove52711 B
    · exact remove52813 B

  have span52823 {n y : ℕ} (B : Branch n y) (low : 52823≤y) (high : y<53023) : False := by
    let data : List ℕ := [101,5,3,7,23,3,5,1201,3,53,7,3,43,41,3,17,5,3,8128217,17,3,5,29,3,7,37,3,11,17,3,0,5,3,17,227,3,5,13,3,628520657,73,3,191,157,3,7,5,3,17,11,3,5,7,3,41,43,3,0,167,3,11,5,3,13,0,3,5,17,3,211,17,3,89,7,3,24049,5,3,31,17,3,5,11,3,19,197,3,7,41,3,2377,5,3,11,7,3,5,455977,3,37]
    have hy := candidatesInSpan B 52823 _ data [52883,52937,52951] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove52883 B
    · exact remove52937 B
    · exact remove52951 B

  have span53023 {n y : ℕ} (B : Branch n y) (low : 53023≤y) (high : y<53223) : False := by
    let data : List ℕ := [17,3,13,19,3,181,5,3,7,29,3,5,107441,3,41,7,3,17,97,3,47,5,3,3929,73,3,5,0,3,7,109,3,0,17,3,17,5,3,29,769,3,5,23,3,173,1153,3,17,11,3,7,5,3,1777,13,3,5,7,3,11,19,3,13441,2281,3,23,5,3,17,17,3,5,79,3,1297,62617,3,41,7,3,13,5,3,97,43,3,5,137,3,17,83,3,7,13,3,127,5,3,19,7]
    have hy := candidatesInSpan B 53023 _ data [53077,53087] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove53077 B
    · exact remove53087 B

  have span53223 {n y : ℕ} (B : Branch n y) (low : 53223≤y) (high : y<53423) : False := by
    let data : List ℕ := [3,5,17,3,241,353,3,139,73,3,37,5,3,7,11,3,5,19,3,13,7,3,113,17,3,11,5,3,0,0,3,5,13,3,7,137,3,223,89,3,151,5,3,449,89,3,5,11,3,71,89,3,17,17,3,7,5,3,11,41,3,5,7,3,31,73,3,229,0,3,17,5,3,83,19,3,5,2833,3,0,11,3,197,7,3,107,5,3,67,36921473,3,5,433,3,0,31,3,7,353,3]
    have hy := candidatesInSpan B 53223 _ data [53279,53281,53359,53381,53411] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove53279 B
    · exact remove53281 B
    · exact remove53359 B
    · exact remove53381 B
    · exact remove53411 B

  have span53423 {n y : ℕ} (B : Branch n y) (low : 53423≤y) (high : y<53623) : False := by
    let data : List ℕ := [41,5,3,23,7,3,5,41,3,0,13,3,19,11,3,0,5,3,7,193,3,5,127,3,11,7,3,53,281,3,79,5,3,89,149,3,5,61,3,7,0,3,17,73,3,59,5,3,109,13,3,5,3754697,3,199,17,3,11,37,3,7,5,3,41,89449,3,5,7,3,19,29,3,17,17,3,13,5,3,131,11,3,5,41,3,97,17,3,0,7,3,11,5,3,17,193,3,5,23593,3,29]
    have hy := candidatesInSpan B 53423 _ data [53441,53453,53503,53597] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove53441 B
    · exact remove53453 B
    · exact remove53503 B
    · exact remove53597 B

  have span53623 {n y : ℕ} (B : Branch n y) (low : 53623≤y) (high : y<53823) : False := by
    let data : List ℕ := [8713,3,7,2729,3,17,5,3,457,7,3,5,11,3,13,0,3,113,23,3,103,5,3,7,191,3,5,13,3,3833,7,3,37,53,3,113,5,3,0,83,3,5,43,3,7,11,3,257,89,3,31,5,3,13,281,3,5,17,3,61,223,3,71,59,3,7,5,3,1721,37,3,5,7,3,17,17,3,257,11,3,704321,5,3,19,73,3,5,23,3,11,173,3,13,7,3,17,5,3,41,107]
    have hy := candidatesInSpan B 53623 _ data [53653,53699] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove53653 B
    · exact remove53699 B

  have span53823 {n y : ℕ} (B : Branch n y) (low : 53823≤y) (high : y<54023) : False := by
    let data : List ℕ := [3,5,19,3,17,13,3,7,17,3,23,5,3,0,7,3,5,89,3,617,61,3,11,103,3,17,5,3,7,17,3,5,383729,3,8009,7,3,89,17,3,19,5,3,31,11,3,5,0,3,7,113153,3,601,199,3,11,5,3,17,17,3,5,73,3,0,163,3,79,41,3,7,5,3,29,31,3,5,7,3,23,37,3,2441,13,3,7121,5,3,11,17,3,5,53,3,17,3329,3,19,7,3]
    have hy := candidatesInSpan B 53823 _ data [53849,53917,53951] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove53849 B
    · exact remove53917 B
    · exact remove53951 B

  have span54023 {n y : ℕ} (B : Branch n y) (low : 54023≤y) (high : y<54223) : False := by
    let data : List ℕ := [89,5,3,97,71,3,5,401,3,13,11,3,7,193,3,191,5,3,258449,7,3,5,13,3,139,23,3,17,41,3,73,5,3,7,2377,3,5,47,3,44203793,7,3,61,11,3,53,5,3,13,0,3,5,113,3,7,457,3,43,0,3,29,5,3,173,6606609761,3,5,31,3,41,257,3,641,19,3,7,5,3,17,17,3,5,7,3,47,0,3,11,83,3,67,5,3,151,23,3,5,73,3,59]
    have hy := candidatesInSpan B 54023 _ data [54121,54139,54193] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove54121 B
    · exact remove54139 B
    · exact remove54193 B

  have span54223 {n y : ℕ} (B : Branch n y) (low : 54223≤y) (high : y<54423) : False := by
    let data : List ℕ := [13,3,211,7,3,193,5,3,73,11,3,5,17,3,0,227,3,7,29,3,11,5,3,5273,7,3,5,233,3,17,19,3,41,233,3,137,5,3,7,13,3,5,11,3,41,7,3,29,0,3,17,5,3,11,409,3,5,67,3,7,31,3,17,17,3,13,5,3,19,0,3,5,89,3,113,11,3,10169,13,3,7,5,3,137,109,3,5,7,3,48809,881,3,41,17,3,937,5,3,17,41]
    have hy := candidatesInSpan B 54223 _ data [54251,54319,54361] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove54251 B
    · exact remove54319 B
    · exact remove54361 B

  have span54423 {n y : ℕ} (B : Branch n y) (low : 54423≤y) (high : y<54623) : False := by
    let data : List ℕ := [3,5,37,3,13,29,3,104537,7,3,17,5,3,17,17,3,5,13,3,11,107,3,7,193,3,19,5,3,157,7,3,5,23,3,29,17,3,593,521,3,41,5,3,7,19,3,5,17,3,17,7,3,11,31,3,23,5,3,2969,73,3,5,97,3,7,17,3,89,769,3,161753,5,3,197,11,3,5,673,3,401,117841,3,13,79,3,7,5,3,71,4673,3,5,7,3,97,13,3,11953,193,3]
    have hy := candidatesInSpan B 54423 _ data [] (by decide) (by decide) low high
    exact (List.not_mem_nil hy)

  have span54623 {n y : ℕ} (B : Branch n y) (low : 54623≤y) (high : y<54823) : False := by
    let data : List ℕ := [17,5,3,17,1181729,3,5,11,3,101,53,3,17,7,3,31,5,3,11,47,3,5,41,3,23,137,3,7,337,3,149,5,3,17,7,3,5,83,3,19,11,3,227,8329,3,18329,5,3,7,17,3,5,0,3,229,7,3,127,19,3,13,5,3,53,0,3,5,17,3,7,23,3,233,11,3,41,5,3,41,29,3,5,89,3,11,157,3,37,17,3,7,5,3,23,59,3,5,7,3,13]
    have hy := candidatesInSpan B 54623 _ data [54727,54751] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove54727 B
    · exact remove54751 B

  have span54823 {n y : ℕ} (B : Branch n y) (low : 54823≤y) (high : y<55023) : False := by
    let data : List ℕ := [73,3,109,929,3,17,5,3,29,173,3,5,13,3,17,19,3,11,7,3,83,5,3,97,37,3,5,0,3,4721,71,3,7,131,3,17,5,3,13,7,3,5,37201,3,43,89,3,0,17,3,11,5,3,7,163,3,5,137,3,0,7,3,23,97,3,179,5,3,17,17,3,5,11,3,7,479441,3,13,73,3,0,5,3,11,127,3,5,43,3,577,13,3,67,1049,3,7,5,3,37,17]
    have hy := candidatesInSpan B 54823 _ data [54877,54917,54941,54983] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove54877 B
    · exact remove54917 B
    · exact remove54941 B
    · exact remove54983 B

  have span55023 {n y : ℕ} (B : Branch n y) (low : 55023≤y) (high : y<55223) : False := by
    let data : List ℕ := [3,5,7,3,113,11,3,47,23,3,19,5,3,41,4481,3,5,12569,3,17,17,3,53,7,3,783689,5,3,89,13,3,5,31,3,89,37,3,7,11,3,89,5,3,0,7,3,5,569,3,11,199,3,457,29,3,13,5,3,7,67,3,5,1033,3,131,7,3,19,13,3,17,5,3,43,0,3,5,23,3,7,139,3,11,229,3,97,5,3,17,17,3,5,17,3,13,41,3,89,241,3]
    have hy := candidatesInSpan B 55023 _ data [55109,55171] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove55109 B
    · exact remove55171 B

  have span55223 {n y : ℕ} (B : Branch n y) (low : 55223≤y) (high : y<55423) : False := by
    let data : List ℕ := [7,5,3,0,11,3,5,7,3,37,97,3,101,0,3,11,5,3,17,73,3,5,17,3,19,31,3,167,7,3,59,5,3,13,0,3,5,11,3,17,29,3,7,19,3,298616921,5,3,11,7,3,5,61,3,1461329,17,3,17,0,3,17,5,3,7,353,3,5,197,3,23,7,3,13,17,3,6073,5,3,79,4493372729,3,5,97,3,7,13,3,31,0,3,17,5,3,67,17,3,5,151,3,157]
    have hy := candidatesInSpan B 55223 _ data [55229,55249,55291,55339,55399] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove55229 B
    · exact remove55249 B
    · exact remove55291 B
    · exact remove55339 B
    · exact remove55399 B

  have excludeRange50423to55423 {n y : ℕ} (B : Branch n y) (low : 50423≤y) (high : y<55423) : False := by
    by_cases h0 : y<50623
    · exact span50423 B low h0
    by_cases h1 : y<50823
    · exact span50623 B (Nat.le_of_not_lt h0) h1
    by_cases h2 : y<51023
    · exact span50823 B (Nat.le_of_not_lt h1) h2
    by_cases h3 : y<51223
    · exact span51023 B (Nat.le_of_not_lt h2) h3
    by_cases h4 : y<51423
    · exact span51223 B (Nat.le_of_not_lt h3) h4
    by_cases h5 : y<51623
    · exact span51423 B (Nat.le_of_not_lt h4) h5
    by_cases h6 : y<51823
    · exact span51623 B (Nat.le_of_not_lt h5) h6
    by_cases h7 : y<52023
    · exact span51823 B (Nat.le_of_not_lt h6) h7
    by_cases h8 : y<52223
    · exact span52023 B (Nat.le_of_not_lt h7) h8
    by_cases h9 : y<52423
    · exact span52223 B (Nat.le_of_not_lt h8) h9
    by_cases h10 : y<52623
    · exact span52423 B (Nat.le_of_not_lt h9) h10
    by_cases h11 : y<52823
    · exact span52623 B (Nat.le_of_not_lt h10) h11
    by_cases h12 : y<53023
    · exact span52823 B (Nat.le_of_not_lt h11) h12
    by_cases h13 : y<53223
    · exact span53023 B (Nat.le_of_not_lt h12) h13
    by_cases h14 : y<53423
    · exact span53223 B (Nat.le_of_not_lt h13) h14
    by_cases h15 : y<53623
    · exact span53423 B (Nat.le_of_not_lt h14) h15
    by_cases h16 : y<53823
    · exact span53623 B (Nat.le_of_not_lt h15) h16
    by_cases h17 : y<54023
    · exact span53823 B (Nat.le_of_not_lt h16) h17
    by_cases h18 : y<54223
    · exact span54023 B (Nat.le_of_not_lt h17) h18
    by_cases h19 : y<54423
    · exact span54223 B (Nat.le_of_not_lt h18) h19
    by_cases h20 : y<54623
    · exact span54423 B (Nat.le_of_not_lt h19) h20
    by_cases h21 : y<54823
    · exact span54623 B (Nat.le_of_not_lt h20) h21
    by_cases h22 : y<55023
    · exact span54823 B (Nat.le_of_not_lt h21) h22
    by_cases h23 : y<55223
    · exact span55023 B (Nat.le_of_not_lt h22) h23
    exact span55223 B (Nat.le_of_not_lt h23) high
  exact excludeRange50423to55423 ⟨hn,yp,yd,ylo,phase,known,simple,gap⟩ floor cap

set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem excludeCertifiedRange55423 {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yp : y.Prime) (yd : y∣n) (ylo : 40422<y) (phase : n.factorization y%8=4)
    (known : ∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n)
    (simple : ∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n)
    (gap : ∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (floor : 55423≤y) (cap : y<60423) : False := by
  let Branch (n y : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧ y.Prime ∧ y∣n ∧ 40422<y ∧ n.factorization y%8=4 ∧
    (∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
  let Source (n p d : ℕ) : Prop := p.Prime ∧ p∣n ∧ n.factorization p%(2*d)=d
  have start {n y : ℕ} (B : Branch n y) : Source n y 4 := ⟨B.2.1,B.2.2.1,B.2.2.2.2.1⟩

  have single {n y q : ℕ} (B : Branch n y) (qp : q.Prime)
      (q2 : q≠2) (qz : q≠65537) (qy : q≠y) (qd : q∣n) : Source n q 1 := by
    have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect B.1).1.ne'
    have pos:=qp.factorization_pos_of_dvd n0 qd
    have lt:=mt (qp.pow_dvd_iff_le_factorization n0).mpr (B.2.2.2.2.2.2.1 q qp q2 qz qy)
    exact ⟨qp,qd,by omega⟩

  have force {n y p d r : ℕ} (B : Branch n y) (s : Source n p d)
      (odd : r.Coprime 2) (div : r∣p^d+1) : r∣n :=
    component_divisor B.1 s.1 s.2.1 odd (div.trans (odd_multiple_factor s.2.2))

  have short {n y q : ℕ} (B : Branch n y) (qp : q.Prime) (q2 : q≠2) (qz : q≠65537)
      (qy : q≠y) (qd : q∣n) (lim : q<49468)
      (bad : q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    bad (B.2.2.2.2.2.2.2 q qp q2 qd (B.2.2.2.2.2.2.1 q qp q2 qz qy) lim)

  have duplicate {n y p t d r : ℕ} (B : Branch n y) (s : Source n p d) (u : Source n t 1)
      (rP : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) (odd : (r^2).Coprime 2)
      (t2 : t≠2) (tz : t≠65537) (ty : t≠y) (distinct : p≠t)
      (d1 : r∣p^d+1) (d2 : r∣1+t) : False :=
    no_second_source B.1 s.1 s.2.1 distinct u.1 u.2.1 (B.2.2.2.2.2.2.1 t u.1 t2 tz ty)
      odd d2 (B.2.2.2.2.2.2.1 r rP r2 rz ry) d1 s.2.2

  have badResidue {n y q : ℕ} (B : Branch n y) (s : Source n q 1) (q5 : q≠5)
      (bad : 3∣q+1) : False := by
    have lo := B.2.2.2.1
    have base := (single B) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by omega) (B.2.2.2.2.2.1 5 (by decide))
    exact (duplicate B) s base Nat.prime_three (by decide) (by decide) (by omega) (by decide)
       (by decide) (by decide) (by omega) q5 (by simpa only [pow_one] using bad) (by decide)
  let obstruction (y d : ℕ) : Prop :=
    let N:=(y^4+1)/2
    (1<d ∧ d<y ∧ d∣y) ∨ (1<d ∧ d∣N ∧ (d%24≠1 ∨ d^3≤N ∨ d*d∣N))
  let decidableObstruction (y d : ℕ) : Decidable (obstruction y d) := by dsimp [obstruction]; infer_instance
  let survivors (start : ℕ) (data : List ℕ) : List ℕ :=
    data.foldr (fun d rest s=>@ite _ (obstruction s d) (decidableObstruction s d)
      (rest (s+2)) (s::rest (s+2))) (fun _=>[]) start
  have neverObstructed {y N d : ℕ} (yp : y.Prime) (id : N=(y^4+1)/2) (sq : Squarefree N)
      (eligible : ∀q∈N.primeFactors, q%24=1 ∧ N<q^3) : ¬obstruction y d := by
    intro rejected
    rcases rejected with ⟨big,less,div⟩|⟨big,dv,bad⟩
    · exact Nat.not_prime_of_dvd_of_lt div big less yp
    rw [←id] at dv bad
    have npos : N≠0 := by intro e; rw [e] at sq; exact not_squarefree_zero sq
    have pd := Nat.minFac_dvd d
    have pp := Nat.minFac_prime (by omega : d≠1)
    have data := eligible d.minFac (Nat.mem_primeFactors.mpr ⟨pp,pd.trans dv,npos⟩)
    rcases bad with bad|bad|bad
    · have all (r : ℕ) (hr:r∈d.primeFactors) : r≡1 [MOD 24] := by
        obtain ⟨pr,rd,_⟩ := Nat.mem_primeFactors.mp hr
        exact (eligible r (Nat.mem_primeFactors.mpr ⟨pr,rd.trans dv,npos⟩)).1
      have res := Nat.ModEq.prod_one all
      rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd dv sq)] at res
      exact bad res
    · have le := Nat.pow_le_pow_left (Nat.minFac_le (by omega : 0<d)) 3
      omega
    · have unit := sq d bad
      have one := Nat.isUnit_iff.mp unit
      omega
  have survivors_cover {y : ℕ} (admissible : ∀d:ℕ,¬obstruction y d)
      (data : List ℕ) (start i : ℕ) (cap : i<data.length) (ig : y=start+2*i) :
      y∈survivors start data := by
    induction data generalizing start i with
    | nil => simp at cap
    | cons d ds ih =>
      cases i with
      | zero =>
        have eq : y=start := by omega
        subst start
        simp [survivors,admissible d]
      | succ i =>
        have tail := ih (start+2) i (by simpa using cap) (by omega)
        change y∈(@ite _ (obstruction start d) (decidableObstruction start d) (survivors (start+2) ds) (start::survivors (start+2) ds))
        split
        · exact tail
        · exact List.mem_cons_of_mem _ tail
  have noWitness {n y : ℕ} (B : Branch n y) (hi : y<17000000) :
      ∀ d : ℕ, ¬obstruction y d := by
    let N := (y^4+1)/2
    obtain ⟨shape,all⟩ := Components.quarticComponent B.1 B.2.2.2.2.2.1 B.2.2.2.2.2.2.2 B.2.2.2.2.2.2.1 B.2.1 B.2.2.1 B.2.2.2.1 hi B.2.2.2.2.1
    have sq : Squarefree N := by
      rcases shape with pr|⟨p,q,pp,qp,ne,eq⟩
      · exact pr.squarefree
      · change (y^4+1)/2=p*q at eq
        change Squarefree ((y^4+1)/2)
        rw [eq]
        exact (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne.ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
    intro d
    exact neverObstructed B.2.1 (N:=N) rfl sq all
  have sourceFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1) : Source n q 1 :=
    single B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2)
  have smallFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1 ∧ q<49468 ∧
        q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    short B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2.1) h.2.2.2.2.2.1 h.2.2.2.2.2.2
  have repeatedSource {n y p t d q : ℕ} (B : Branch n y) (sp : Source n p d) (st : Source n t 1)
      (pr : q.Prime) (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ (q^2).Coprime 2 ∧ t≠2 ∧ t≠65537 ∧ t≠y ∧
        p≠t ∧ q∣p^d+1 ∧ q∣1+t) : False := by
    obtain ⟨q2,qz,qy,co,t2,tz,ty,ne,dp,dt⟩:=h
    exact duplicate B sp st pr q2 qz qy co t2 tz ty ne dp dt
  have candidatesInSpan {n y : ℕ} (B : Branch n y) (start stop : ℕ) (data kept : List ℕ)
      (size : 2<start ∧ stop≤17000000 ∧ start%2=1 ∧ stop=start+2*data.length)
      (checked : survivors start data=kept) (low : start≤y) (high : y<stop) : y∈kept := by
    obtain ⟨large,cap,parity,len⟩ := size
    have admissible := noWitness B (high.trans_le cap)
    have odd := B.2.1.eq_two_or_odd.resolve_left (ne_of_gt (large.trans_le low))
    let i := (y-start)/2
    have bound : i<data.length := by dsimp [i]; clear * - low high len; omega
    have eq : y=start+2*i := by dsimp [i]; clear * - low odd parity; omega
    rw [←checked]
    exact survivors_cover admissible data start i bound eq
  have remove55529 {n : ℕ} (B : Branch n 55529) : False := by
    have s4753893130178282641 : Source n 4753893130178282641 1 := sourceFromShift B (primes13 4753893130178282641 (by decide)) (start B) (by decide)
    have s128311621 : Source n 128311621 1 := sourceFromShift B (primes10 128311621 (by decide)) s4753893130178282641 (by decide)
    exact smallFromShift B (primes0 53 (by decide)) s128311621 (by decide)

  have remove55619 {n : ℕ} (B : Branch n 55619) : False := by
    have s4784788098913665961 : Source n 4784788098913665961 1 := sourceFromShift B (primes13 4784788098913665961 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s4784788098913665961 s223 (primes0 7 (by decide)) (by decide)

  have remove55661 {n : ℕ} (B : Branch n 55661) : False := by
    have s4799257172050890121 : Source n 4799257172050890121 1 := sourceFromShift B (primes13 4799257172050890121 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s4799257172050890121 s223 (primes0 7 (by decide)) (by decide)

  have remove55793 {n : ℕ} (B : Branch n 55793) : False := by
    have s265400713 : Source n 265400713 1 := sourceFromShift B (primes10 265400713 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 853 (by decide)) s265400713 (by decide)

  have remove55799 {n : ℕ} (B : Branch n 55799) : False := by
    have s2980297 : Source n 2980297 1 := sourceFromShift B (primes8 2980297 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 73 (by decide)) s2980297 (by decide)

  have remove55889 {n : ℕ} (B : Branch n 55889) : False := by
    have s4878377010869231521 : Source n 4878377010869231521 1 := sourceFromShift B (primes13 4878377010869231521 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 79 (by decide)) s4878377010869231521 (by decide)

  have remove55903 {n : ℕ} (B : Branch n 55903) : False := by
    have s2169505561 : Source n 2169505561 1 := sourceFromShift B (primes11 2169505561 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s2169505561 s223 (primes0 7 (by decide)) (by decide)

  have remove56087 {n : ℕ} (B : Branch n 56087) : False := by
    have s4947876466932980881 : Source n 4947876466932980881 1 := sourceFromShift B (primes13 4947876466932980881 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s4947876466932980881 s223 (primes0 7 (by decide)) (by decide)

  have remove56093 {n : ℕ} (B : Branch n 56093) : False := by
    have s4949994035917386601 : Source n 4949994035917386601 1 := sourceFromShift B (primes13 4949994035917386601 (by decide)) (start B) (by decide)
    have s2474997017958693301 : Source n 2474997017958693301 1 := sourceFromShift B (primes12 2474997017958693301 (by decide)) s4949994035917386601 (by decide)
    exact smallFromShift B (primes0 443 (by decide)) s2474997017958693301 (by decide)

  have remove56131 {n : ℕ} (B : Branch n 56131) : False := by
    have s4963421094621441961 : Source n 4963421094621441961 1 := sourceFromShift B (primes13 4963421094621441961 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes5 10429 (by decide)) s4963421094621441961 (by decide)

  have remove56209 {n : ℕ} (B : Branch n 56209) : False := by
    have s153926706721 : Source n 153926706721 1 := sourceFromShift B (primes11 153926706721 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 43 (by decide)) s153926706721 (by decide)

  have remove56267 {n : ℕ} (B : Branch n 56267) : False := by
    have s5011699765279316761 : Source n 5011699765279316761 1 := sourceFromShift B (primes13 5011699765279316761 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 43 (primes0 43 (by decide)) (by decide) (by decide) (by decide) ((force B) s5011699765279316761 (by decide) (by decide))

  have remove56359 {n : ℕ} (B : Branch n 56359) : False := by
    have s5044557990800404081 : Source n 5044557990800404081 1 := sourceFromShift B (primes13 5044557990800404081 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 373 (by decide)) s5044557990800404081 (by decide)

  have remove56377 {n : ℕ} (B : Branch n 56377) : False := by
    have s5051005624987222321 : Source n 5051005624987222321 1 := sourceFromShift B (primes13 5051005624987222321 (by decide)) (start B) (by decide)
    have s3967 : Source n 3967 1 := (single B) (primes3 3967 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 3967 (by decide))
    exact repeatedSource B s5051005624987222321 s3967 (primes0 31 (by decide)) (by decide)

  have remove56393 {n : ℕ} (B : Branch n 56393) : False := by
    have s5056742042346430801 : Source n 5056742042346430801 1 := sourceFromShift B (primes13 5056742042346430801 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 43 (by decide)) s5056742042346430801 (by decide)

  have remove56401 {n : ℕ} (B : Branch n 56401) : False := by
    have s5059612082630992801 : Source n 5059612082630992801 1 := sourceFromShift B (primes13 5059612082630992801 (by decide)) (start B) (by decide)
    have s3967 : Source n 3967 1 := (single B) (primes3 3967 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 3967 (by decide))
    exact repeatedSource B s5059612082630992801 s3967 (primes0 31 (by decide)) (by decide)

  have remove56437 {n : ℕ} (B : Branch n 56437) : False := by
    have s5072542385373315481 : Source n 5072542385373315481 1 := sourceFromShift B (primes13 5072542385373315481 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s5072542385373315481 s223 (primes0 7 (by decide)) (by decide)

  have remove56453 {n : ℕ} (B : Branch n 56453) : False := by
    have s5078297134811190841 : Source n 5078297134811190841 1 := sourceFromShift B (primes13 5078297134811190841 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 349 (by decide)) s5078297134811190841 (by decide)

  have remove56479 {n : ℕ} (B : Branch n 56479) : False := by
    have s454501153 : Source n 454501153 1 := sourceFromShift B (primes10 454501153 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 17 (by decide)) s454501153 (by decide)

  have remove56671 {n : ℕ} (B : Branch n 56671) : False := by
    have s5157194477198111041 : Source n 5157194477198111041 1 := sourceFromShift B (primes13 5157194477198111041 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s5157194477198111041 (by decide)

  have remove56773 {n : ℕ} (B : Branch n 56773) : False := by
    have s5194423799023156921 : Source n 5194423799023156921 1 := sourceFromShift B (primes13 5194423799023156921 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s5194423799023156921 s223 (primes0 7 (by decide)) (by decide)

  have remove56779 {n : ℕ} (B : Branch n 56779) : False := by
    have s5196620017919567641 : Source n 5196620017919567641 1 := sourceFromShift B (primes13 5196620017919567641 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes6 45817 (by decide)) s5196620017919567641 (by decide)

  have remove56807 {n : ℕ} (B : Branch n 56807) : False := by
    have s5206878249144246001 : Source n 5206878249144246001 1 := sourceFromShift B (primes13 5206878249144246001 (by decide)) (start B) (by decide)
    have s2603439124572123001 : Source n 2603439124572123001 1 := sourceFromShift B (primes12 2603439124572123001 (by decide)) s5206878249144246001 (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s2603439124572123001 (by decide)

  have remove56827 {n : ℕ} (B : Branch n 56827) : False := by
    have s5214214850151134521 : Source n 5214214850151134521 1 := sourceFromShift B (primes13 5214214850151134521 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s5214214850151134521 s607 (primes0 19 (by decide)) (by decide)

  have remove56921 {n : ℕ} (B : Branch n 56921) : False := by
    have s5248800780840029041 : Source n 5248800780840029041 1 := sourceFromShift B (primes13 5248800780840029041 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s5248800780840029041 s223 (primes0 7 (by decide)) (by decide)

  have remove57059 {n : ℕ} (B : Branch n 57059) : False := by
    have s762255553 : Source n 762255553 1 := sourceFromShift B (primes10 762255553 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 17 (by decide)) s762255553 (by decide)

  have remove57191 {n : ℕ} (B : Branch n 57191) : False := by
    have s5349100601309725681 : Source n 5349100601309725681 1 := sourceFromShift B (primes13 5349100601309725681 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 67 (by decide)) s5349100601309725681 (by decide)

  have remove57223 {n : ℕ} (B : Branch n 57223) : False := by
    have s5361082552010124721 : Source n 5361082552010124721 1 := sourceFromShift B (primes13 5361082552010124721 (by decide)) (start B) (by decide)
    have s11939437 : Source n 11939437 1 := sourceFromShift B (primes9 11939437 (by decide)) s5361082552010124721 (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s11939437 (by decide) (by decide))

  have remove57259 {n : ℕ} (B : Branch n 57259) : False := by
    have s5374586295390536281 : Source n 5374586295390536281 1 := sourceFromShift B (primes13 5374586295390536281 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 61 (by decide)) s5374586295390536281 (by decide)

  have remove57529 {n : ℕ} (B : Branch n 57529) : False := by
    have s2602273 : Source n 2602273 1 := sourceFromShift B (primes8 2602273 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 43 (by decide)) s2602273 (by decide)

  have remove57601 {n : ℕ} (B : Branch n 57601) : False := by
    have s5504147924705395201 : Source n 5504147924705395201 1 := sourceFromShift B (primes13 5504147924705395201 (by decide)) (start B) (by decide)
    have s8783629 : Source n 8783629 1 := sourceFromShift B (primes9 8783629 (by decide)) s5504147924705395201 (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s8783629 s19 (primes0 5 (by decide)) (by decide)

  have remove57653 {n : ℕ} (B : Branch n 57653) : False := by
    have s5524050600174095641 : Source n 5524050600174095641 1 := sourceFromShift B (primes13 5524050600174095641 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 151 (by decide)) s5524050600174095641 (by decide)

  have remove57727 {n : ℕ} (B : Branch n 57727) : False := by
    have s645983593 : Source n 645983593 1 := sourceFromShift B (primes10 645983593 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 269 (by decide)) s645983593 (by decide)

  have remove57793 {n : ℕ} (B : Branch n 57793) : False := by
    have s5577903036135830401 : Source n 5577903036135830401 1 := sourceFromShift B (primes13 5577903036135830401 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 157 (by decide)) s5577903036135830401 (by decide)

  have remove57803 {n : ℕ} (B : Branch n 57803) : False := by
    have s5581764646317801241 : Source n 5581764646317801241 1 := sourceFromShift B (primes13 5581764646317801241 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s5581764646317801241 s223 (primes0 7 (by decide)) (by decide)

  have remove57847 {n : ℕ} (B : Branch n 57847) : False := by
    have s1871903641 : Source n 1871903641 1 := sourceFromShift B (primes11 1871903641 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s1871903641 s223 (primes0 7 (by decide)) (by decide)

  have remove57901 {n : ℕ} (B : Branch n 57901) : False := by
    have s5619714623185345801 : Source n 5619714623185345801 1 := sourceFromShift B (primes13 5619714623185345801 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s5619714623185345801 s223 (primes0 7 (by decide)) (by decide)

  have remove57923 {n : ℕ} (B : Branch n 57923) : False := by
    have s5628260534527748521 : Source n 5628260534527748521 1 := sourceFromShift B (primes13 5628260534527748521 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 1063 (by decide)) s5628260534527748521 (by decide)

  have remove58061 {n : ℕ} (B : Branch n 58061) : False := by
    have s5682089242668718921 : Source n 5682089242668718921 1 := sourceFromShift B (primes13 5682089242668718921 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s5682089242668718921 s223 (primes0 7 (by decide)) (by decide)

  have remove58207 {n : ℕ} (B : Branch n 58207) : False := by
    have s5739457829916206401 : Source n 5739457829916206401 1 := sourceFromShift B (primes13 5739457829916206401 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes2 1699 (by decide)) s5739457829916206401 (by decide)

  have remove58229 {n : ℕ} (B : Branch n 58229) : False := by
    have s5748139924989753241 : Source n 5748139924989753241 1 := sourceFromShift B (primes13 5748139924989753241 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s5748139924989753241 s223 (primes0 7 (by decide)) (by decide)

  have remove58237 {n : ℕ} (B : Branch n 58237) : False := by
    have s5751299491323626281 : Source n 5751299491323626281 1 := sourceFromShift B (primes13 5751299491323626281 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s5751299491323626281 (by decide) (by decide))

  have remove58379 {n : ℕ} (B : Branch n 58379) : False := by
    have s5807598846321292441 : Source n 5807598846321292441 1 := sourceFromShift B (primes13 5807598846321292441 (by decide)) (start B) (by decide)
    have s718356127 : Source n 718356127 1 := sourceFromShift B (primes10 718356127 (by decide)) s5807598846321292441 (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s718356127 s223 (primes0 7 (by decide)) (by decide)

  have remove58477 {n : ℕ} (B : Branch n 58477) : False := by
    have s5846693686187350921 : Source n 5846693686187350921 1 := sourceFromShift B (primes13 5846693686187350921 (by decide)) (start B) (by decide)
    have s1457059 : Source n 1457059 1 := sourceFromShift B (primes8 1457059 (by decide)) s5846693686187350921 (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s1457059 s19 (primes0 5 (by decide)) (by decide)

  have remove58481 {n : ℕ} (B : Branch n 58481) : False := by
    have s5848293574994312161 : Source n 5848293574994312161 1 := sourceFromShift B (primes13 5848293574994312161 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s5848293574994312161 (by decide) (by decide))

  have remove58543 {n : ℕ} (B : Branch n 58543) : False := by
    have s74345017 : Source n 74345017 1 := sourceFromShift B (primes9 74345017 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s74345017 (by decide)

  have remove58549 {n : ℕ} (B : Branch n 58549) : False := by
    have s3796537 : Source n 3796537 1 := sourceFromShift B (primes8 3796537 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 127 (by decide)) s3796537 (by decide)

  have remove58613 {n : ℕ} (B : Branch n 58613) : False := by
    have s5901274363531222681 : Source n 5901274363531222681 1 := sourceFromShift B (primes13 5901274363531222681 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s5901274363531222681 s607 (primes0 19 (by decide)) (by decide)

  have remove58979 {n : ℕ} (B : Branch n 58979) : False := by
    have s6050059186270299241 : Source n 6050059186270299241 1 := sourceFromShift B (primes13 6050059186270299241 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6050059186270299241 s223 (primes0 7 (by decide)) (by decide)

  have remove59011 {n : ℕ} (B : Branch n 59011) : False := by
    have s1130765159737 : Source n 1130765159737 1 := sourceFromShift B (primes11 1130765159737 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 59 (by decide)) s1130765159737 (by decide)

  have remove59051 {n : ℕ} (B : Branch n 59051) : False := by
    have s6079656335899200601 : Source n 6079656335899200601 1 := sourceFromShift B (primes13 6079656335899200601 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 577 (by decide)) s6079656335899200601 (by decide)

  have remove59069 {n : ℕ} (B : Branch n 59069) : False := by
    have s6087072559898395561 : Source n 6087072559898395561 1 := sourceFromShift B (primes13 6087072559898395561 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s6087072559898395561 (by decide) (by decide))

  have remove59263 {n : ℕ} (B : Branch n 59263) : False := by
    have s42937441 : Source n 42937441 1 := sourceFromShift B (primes9 42937441 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes3 3329 (by decide)) s42937441 (by decide)

  have remove59377 {n : ℕ} (B : Branch n 59377) : False := by
    have s28181977 : Source n 28181977 1 := sourceFromShift B (primes9 28181977 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s28181977 (by decide)

  have remove59387 {n : ℕ} (B : Branch n 59387) : False := by
    have s28093321 : Source n 28093321 1 := sourceFromShift B (primes9 28093321 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 59 (by decide)) s28093321 (by decide)

  have remove59399 {n : ℕ} (B : Branch n 59399) : False := by
    have s6224242986216961201 : Source n 6224242986216961201 1 := sourceFromShift B (primes13 6224242986216961201 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6224242986216961201 s223 (primes0 7 (by decide)) (by decide)

  have remove59419 {n : ℕ} (B : Branch n 59419) : False := by
    have s6232630181020794361 : Source n 6232630181020794361 1 := sourceFromShift B (primes13 6232630181020794361 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6232630181020794361 s223 (primes0 7 (by decide)) (by decide)

  have remove59443 {n : ℕ} (B : Branch n 59443) : False := by
    have s6242706000284061001 : Source n 6242706000284061001 1 := sourceFromShift B (primes13 6242706000284061001 (by decide)) (start B) (by decide)
    have s7219843 : Source n 7219843 1 := sourceFromShift B (primes8 7219843 (by decide)) s6242706000284061001 (by decide)
    have s1804961 : Source n 1804961 1 := sourceFromShift B (primes8 1804961 (by decide)) s7219843 (by decide)
    exact (badResidue B) s1804961 (by decide) (by decide)

  have remove59471 {n : ℕ} (B : Branch n 59471) : False := by
    have s6254476557648812641 : Source n 6254476557648812641 1 := sourceFromShift B (primes13 6254476557648812641 (by decide)) (start B) (by decide)
    have s3127238278824406321 : Source n 3127238278824406321 1 := sourceFromShift B (primes12 3127238278824406321 (by decide)) s6254476557648812641 (by decide)
    exact smallFromShift B (primes0 127 (by decide)) s3127238278824406321 (by decide)

  have remove59561 {n : ℕ} (B : Branch n 59561) : False := by
    have s6292423252828411921 : Source n 6292423252828411921 1 := sourceFromShift B (primes13 6292423252828411921 (by decide)) (start B) (by decide)
    have s145449481 : Source n 145449481 1 := sourceFromShift B (primes10 145449481 (by decide)) s6292423252828411921 (by decide)
    exact smallFromShift B (primes1 647 (by decide)) s145449481 (by decide)

  have remove59567 {n : ℕ} (B : Branch n 59567) : False := by
    have s3409078753 : Source n 3409078753 1 := sourceFromShift B (primes11 3409078753 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 83 (by decide)) s3409078753 (by decide)

  have remove59581 {n : ℕ} (B : Branch n 59581) : False := by
    have s6300879247003752361 : Source n 6300879247003752361 1 := sourceFromShift B (primes13 6300879247003752361 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6300879247003752361 s223 (primes0 7 (by decide)) (by decide)

  have remove59629 {n : ℕ} (B : Branch n 59629) : False := by
    have s6321208404495202441 : Source n 6321208404495202441 1 := sourceFromShift B (primes13 6321208404495202441 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6321208404495202441 s223 (primes0 7 (by decide)) (by decide)

  have remove59659 {n : ℕ} (B : Branch n 59659) : False := by
    have s1401554257 : Source n 1401554257 1 := sourceFromShift B (primes10 1401554257 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 13 (by decide)) s1401554257 (by decide)

  have remove59671 {n : ℕ} (B : Branch n 59671) : False := by
    have s9909001 : Source n 9909001 1 := sourceFromShift B (primes9 9909001 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 1171 (by decide)) s9909001 (by decide)

  have remove59743 {n : ℕ} (B : Branch n 59743) : False := by
    have s6369687294430075201 : Source n 6369687294430075201 1 := sourceFromShift B (primes13 6369687294430075201 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 61 (by decide)) s6369687294430075201 (by decide)

  have remove59921 {n : ℕ} (B : Branch n 59921) : False := by
    have s234721609 : Source n 234721609 1 := sourceFromShift B (primes10 234721609 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s234721609 s19 (primes0 5 (by decide)) (by decide)

  have remove59981 {n : ℕ} (B : Branch n 59981) : False := by
    have s6471795897976985161 : Source n 6471795897976985161 1 := sourceFromShift B (primes13 6471795897976985161 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 19 (primes0 19 (by decide)) (by decide) (by decide) (by decide) ((force B) s6471795897976985161 (by decide) (by decide))

  have remove60013 {n : ℕ} (B : Branch n 60013) : False := by
    have s6485617825463654281 : Source n 6485617825463654281 1 := sourceFromShift B (primes13 6485617825463654281 (by decide)) (start B) (by decide)
    have s1088851 : Source n 1088851 1 := sourceFromShift B (primes8 1088851 (by decide)) s6485617825463654281 (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s1088851 s607 (primes0 19 (by decide)) (by decide)

  have remove60077 {n : ℕ} (B : Branch n 60077) : False := by
    have s6513328088001536521 : Source n 6513328088001536521 1 := sourceFromShift B (primes13 6513328088001536521 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6513328088001536521 s223 (primes0 7 (by decide)) (by decide)

  have remove60083 {n : ℕ} (B : Branch n 60083) : False := by
    have s6515930469838169161 : Source n 6515930469838169161 1 := sourceFromShift B (primes13 6515930469838169161 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 79 (by decide)) s6515930469838169161 (by decide)

  have remove60139 {n : ℕ} (B : Branch n 60139) : False := by
    have s125007121 : Source n 125007121 1 := sourceFromShift B (primes10 125007121 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 47 (by decide)) s125007121 (by decide)

  have remove60167 {n : ℕ} (B : Branch n 60167) : False := by
    have s6552445760484458161 : Source n 6552445760484458161 1 := sourceFromShift B (primes13 6552445760484458161 (by decide)) (start B) (by decide)
    have s1460296393 : Source n 1460296393 1 := sourceFromShift B (primes10 1460296393 (by decide)) s6552445760484458161 (by decide)
    exact smallFromShift B (primes0 97 (by decide)) s1460296393 (by decide)

  have remove60169 {n : ℕ} (B : Branch n 60169) : False := by
    have s6553317038424945361 : Source n 6553317038424945361 1 := sourceFromShift B (primes13 6553317038424945361 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6553317038424945361 s223 (primes0 7 (by decide)) (by decide)

  have remove60337 {n : ℕ} (B : Branch n 60337) : False := by
    have s6626815144379318881 : Source n 6626815144379318881 1 := sourceFromShift B (primes13 6626815144379318881 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6626815144379318881 s223 (primes0 7 (by decide)) (by decide)

  have remove60373 {n : ℕ} (B : Branch n 60373) : False := by
    have s6642644830292479321 : Source n 6642644830292479321 1 := sourceFromShift B (primes13 6642644830292479321 (by decide)) (start B) (by decide)
    have s3321322415146239661 : Source n 3321322415146239661 1 := sourceFromShift B (primes12 3321322415146239661 (by decide)) s6642644830292479321 (by decide)
    exact smallFromShift B (primes0 23 (by decide)) s3321322415146239661 (by decide)

  have remove60397 {n : ℕ} (B : Branch n 60397) : False := by
    have s6653213698113058441 : Source n 6653213698113058441 1 := sourceFromShift B (primes13 6653213698113058441 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s6653213698113058441 (by decide)

  have remove60413 {n : ℕ} (B : Branch n 60413) : False := by
    have s6660266613146531881 : Source n 6660266613146531881 1 := sourceFromShift B (primes13 6660266613146531881 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6660266613146531881 s223 (primes0 7 (by decide)) (by decide)

  have span55423 {n y : ℕ} (B : Branch n y) (low : 55423≤y) (high : y<55623) : False := by
    let data : List ℕ := [19,3,43,11,3,7,5,3,17,81761,3,5,7,3,11,23,3,7129,31,3,37,5,3,17,13,3,5,29,3,109,113,3,41,7,3,211,5,3,19,113,3,5,47,3,41,43,3,7,59,3,13,5,3,0,7,3,5,19,3,17,67,3,17,13,3,73,5,3,7,11,3,5,181,3,61,7,3,149,7057,3,11,5,3,313,23,3,5,53,3,7,14753,3,17,17,3,19,5,3,0,2521]
    have hy := candidatesInSpan B 55423 _ data [55529,55619] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove55529 B
    · exact remove55619 B

  have span55623 {n y : ℕ} (B : Branch n y) (low : 55623≤y) (high : y<55823) : False := by
    let data : List ℕ := [3,5,11,3,97,17,3,23,17,3,7,5,3,11,19,3,5,7,3,0,137,3,17,179,3,17,5,3,13,41,3,5,233,3,113,11,3,20897,7,3,53,5,3,17,17,3,5,17,3,73,103,3,7,23,3,41,5,3,139,7,3,5,107,3,197,127,3,13,11,3,41,5,3,7,43,3,5,17,3,11,7,3,41,47,3,0,5,3,0,41,3,5,3769,3,7,17,3,577,17,3]
    have hy := candidatesInSpan B 55623 _ data [55661,55793,55799] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove55661 B
    · exact remove55793 B
    · exact remove55799 B

  have span55823 {n y : ℕ} (B : Branch n y) (low : 55823≤y) (high : y<56023) : False := by
    let data : List ℕ := [73,5,3,1289,31,3,5,17,3,19,17,3,11,96281,3,7,5,3,83,13,3,5,7,3,17,59,3,71,17,3,29,5,3,0,11,3,5,41,3,2473,0,3,37,7,3,11,5,3,199,17,3,5,41,3,4049,2713,3,7,13,3,43,5,3,17,7,3,5,11,3,107,191,3,409,97,3,223,5,3,7,17,3,5,1297,3,13,7,3,1216337,29,3,41,5,3,41,79,3,5,13,3,7]
    have hy := candidatesInSpan B 55823 _ data [55889,55903] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove55889 B
    · exact remove55903 B

  have span56023 {n y : ℕ} (B : Branch n y) (low : 56023≤y) (high : y<56223) : False := by
    let data : List ℕ := [11,3,179,43,3,137,5,3,569,17,3,5,41,3,23,337,3,29,61,3,7,5,3,13,47,3,5,7,3,17,17,3,0,11,3,0,5,3,97,2297,3,5,19,3,11,97,3,17,7,3,241,5,3,37,0,3,5,73,3,31,23,3,7,17,3,233,5,3,89,7,3,5,41,3,89,13,3,11,113,3,19,5,3,7,83,3,5,41,3,43,7,3,881,0,3,67,5,3,17,11]
    have hy := candidatesInSpan B 56023 _ data [56087,56093,56131,56209] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove56087 B
    · exact remove56093 B
    · exact remove56131 B
    · exact remove56209 B

  have span56223 {n y : ℕ} (B : Branch n y) (low : 56223≤y) (high : y<56423) : False := by
    let data : List ℕ := [3,5,59,3,7,53,3,21193,1687518233,3,11,5,3,41,13,3,5,101,3,127,14009,3,0,402697,3,7,5,3,167,23,3,5,7,3,181,41,3,19,12289,3,13,5,3,11,521,3,5,199,3,17,151,3,23,7,3,11689,5,3,53,103,3,5,29,3,37,11,3,7,0,3,157,5,3,113,7,3,5,0,3,13,953,3,113,17,3,0,5,3,7,0,3,5,13,3,19,7,3,1033,11,3]
    have hy := candidatesInSpan B 56223 _ data [56267,56359,56377,56393,56401] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove56267 B
    · exact remove56359 B
    · exact remove56377 B
    · exact remove56393 B
    · exact remove56401 B

  have span56423 {n y : ℕ} (B : Branch n y) (low : 56423≤y) (high : y<56623) : False := by
    let data : List ℕ := [17,5,3,73,17,3,5,0,3,7,41,3,47,19,3,0,5,3,13,131,3,5,11497,3,149,409,3,1579680161,0,3,7,5,3,17,17,3,5,7,3,41,89,3,11,4409,3,31,5,3,170689,29,3,5,17,3,337,17,3,13,7,3,1249,5,3,193,11,3,5,23,3,163,13,3,7,113,3,11,5,3,29,7,3,5,71,3,17,17,3,73,6089,3,23,5,3,7,71030753,3,5,11,3,41]
    have hy := candidatesInSpan B 56423 _ data [56437,56453,56479] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove56437 B
    · exact remove56453 B
    · exact remove56479 B

  have span56623 {n y : ℕ} (B : Branch n y) (low : 56623≤y) (high : y<56823) : False := by
    let data : List ℕ := [7,3,17,17,3,3329,5,3,11,13,3,5,37,3,7,181,3,53,17,3,17,5,3,61,0,3,5,19,3,89,11,3,17,83,3,7,5,3,31,337,3,5,7,3,73,11512937,3,43,13,3,131,5,3,17,17,3,5,17,3,23,179,3,41,7,3,19,5,3,211,31,3,5,179209,3,11,0,3,7,0,3,43793033,5,3,109,7,3,5,13,3,79,43,3,0,97,3,1433,5,3,7,113]
    have hy := candidatesInSpan B 56623 _ data [56671,56773,56779,56807] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove56671 B
    · exact remove56773 B
    · exact remove56779 B
    · exact remove56807 B

  have span56823 {n y : ℕ} (B : Branch n y) (low : 56823≤y) (high : y<57023) : False := by
    let data : List ℕ := [3,5,0,3,17,7,3,11,113,3,348100169,5,3,13,139,3,5,17,3,7,101,3,19,29,3,17,5,3,23,11,3,5,163,3,17,977,3,17,17,3,7,5,3,3169,41,3,5,7,3,0,89,3,13,114577,3,17,5,3,97,17,3,5,11,3,137,13,3,50993,7,3,41,5,3,11,23,3,5,227,3,19,281,3,7,97,3,17,5,3,17,7,3,5,109,3,47,11,3,23,19,3]
    have hy := candidatesInSpan B 56823 _ data [56827,56921] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove56827 B
    · exact remove56921 B

  have span57023 {n y : ℕ} (B : Branch n y) (low : 57023≤y) (high : y<57223) : False := by
    let data : List ℕ := [127,5,3,7,13,3,5,17,3,2633,7,3,113,89,3,59,5,3,0,43,3,5,149,3,7,233,3,17,11,3,13,5,3,494497,37,3,5,233,3,11,17,3,1049,13,3,7,5,3,137,239,3,5,7,3,1220729,19,3,17,17,3,937,5,3,73,67,3,5,61,3,13,17,3,11,7,3,17,5,3,17,211,3,5,13,3,0,7121,3,7,47,3,17,5,3,19,7,3,5,29,3,233]
    have hy := candidatesInSpan B 57023 _ data [57059,57191] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove57059 B
    · exact remove57191 B

  have span57223 {n y : ℕ} (B : Branch n y) (low : 57223≤y) (high : y<57423) : False := by
    let data : List ℕ := [0,3,89,151,3,11,5,3,7,17,3,5,19,3,1993,7,3,31,0,3,173,5,3,673,17,3,5,11,3,7,73,3,1030236929,59,3,23,5,3,11,2034041,3,5,17,3,223,37,3,13,31,3,7,5,3,6521,44614937,3,5,7,3,17,11,3,12241,17,3,83,5,3,41,19,3,5,17,3,103,17,3,181,7,3,17,5,3,196657,29,3,5,41,3,61,137,3,7,11,3,137,5,3,67,7]
    have hy := candidatesInSpan B 57223 _ data [57223,57259] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove57223 B
    · exact remove57259 B

  have span57423 {n y : ℕ} (B : Branch n y) (low : 57423≤y) (high : y<57623) : False := by
    let data : List ℕ := [3,5,41,3,11,79,3,19,71,3,17,5,3,7,73,3,5,89,3,37,7,3,313,101,3,13,5,3,229,47,3,5,4217,3,7,223129,3,11,13,3,17,5,3,131,17,3,5,113,3,97,23,3,1153,0,3,7,5,3,163,11,3,5,7,3,13,67,3,193,34816097,3,11,5,3,23,17,3,5,13,3,71,89,3,17,7,3,39521,5,3,239,0,3,5,11,3,53,17,3,7,157,3]
    have hy := candidatesInSpan B 57423 _ data [57529,57601] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove57529 B
    · exact remove57601 B

  have span57623 {n y : ℕ} (B : Branch n y) (low : 57623≤y) (high : y<57823) : False := by
    let data : List ℕ := [29,5,3,11,7,3,5,601,3,1201,59,3,17,17,3,0,5,3,7,23,3,5,137,3,101,7,3,137,17,3,37,5,3,17,31,3,5,1409,3,7,19,3,13,89,3,17,5,3,253330793,197,3,5,0,3,41,13,3,433,11,3,7,5,3,17,17,3,5,7,3,11,47,3,61,41,3,89,5,3,19,17,3,5,113,3,17,0,3,29,7,3,0,5,3,17,13,3,5,17,3,67]
    have hy := candidatesInSpan B 57623 _ data [57653,57727,57793,57803] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove57653 B
    · exact remove57727 B
    · exact remove57793 B
    · exact remove57803 B

  have span57823 {n y : ℕ} (B : Branch n y) (low : 57823≤y) (high : y<58023) : False := by
    let data : List ℕ := [53,3,7,257,3,151,5,3,12281,7,3,5,0,3,17,17,3,47,17,3,13,5,3,7,11,3,5,31,3,233,7,3,107,13,3,11,5,3,73,0,3,5,79,3,7,29,3,17,17,3,0,5,3,53,19,3,5,11,3,13,193,3,41,167,3,7,5,3,11,149,3,5,7,3,29,97,3,41,37,3,23,5,3,103,89,3,5,59,3,31,11,3,19,7,3,17,5,3,13,17]
    have hy := candidatesInSpan B 57823 _ data [57847,57901,57923] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove57847 B
    · exact remove57901 B
    · exact remove57923 B

  have span58023 {n y : ℕ} (B : Branch n y) (low : 58023≤y) (high : y<58223) : False := by
    let data : List ℕ := [3,5,937,3,5881,131,3,7,127,3,449,5,3,337,7,3,5,17,3,0,31,3,331337,11,3,241,5,3,7,241,3,5,29,3,11,7,3,13,1657,3,97,5,3,409,41,3,5,89,3,7,13,3,37,89,3,61,5,3,47,53,3,5,428473,3,113,97,3,11,19,3,7,5,3,89,73,3,5,7,3,73,83,3,31,17,3,17,5,3,17,11,3,5,0,3,132529,23,3,17,7,3]
    have hy := candidatesInSpan B 58023 _ data [58061,58207] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove58061 B
    · exact remove58207 B

  have span58223 {n y : ℕ} (B : Branch n y) (low : 58223≤y) (high : y<58423) : False := by
    let data : List ℕ := [11,5,3,0,148513,3,5,0,3,139,89,3,7,31,3,13,5,3,17,7,3,5,11,3,769,19,3,101,13,3,167,5,3,7,71,3,5,97,3,173,7,3,199,521,3,4649,5,3,29,137,3,5,17,3,7,11,3,73,227,3,41,5,3,19,23,3,5,13,3,17,17,3,169009,17,3,7,5,3,0,79,3,5,7,3,419537,17,3,23,11,3,17,5,3,13,41,3,5,8799281,3,11]
    have hy := candidatesInSpan B 58223 _ data [58229,58237,58379] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove58229 B
    · exact remove58237 B
    · exact remove58379 B

  have span58423 {n y : ℕ} (B : Branch n y) (low : 58423≤y) (high : y<58623) : False := by
    let data : List ℕ := [37,3,17,7,3,71,5,3,41,97,3,5,211,3,73,125929,3,7,53,3,17,5,3,59,7,3,5,0,3,0,233,3,11,23,3,29,5,3,7,19,3,5,41,3,26449,7,3,163,139,3,43,5,3,107,11,3,5,281,3,7,0,3,127,0,3,11,5,3,31,157,3,5,17,3,37,17,3,19,7321,3,7,5,3,41,13,3,5,7,3,17,41,3,103,29,3,0,5,3,11,31]
    have hy := candidatesInSpan B 58423 _ data [58477,58481,58543,58549,58613] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove58477 B
    · exact remove58481 B
    · exact remove58543 B
    · exact remove58549 B
    · exact remove58613 B

  have span58623 {n y : ℕ} (B : Branch n y) (low : 58623≤y) (high : y<58823) : False := by
    let data : List ℕ := [3,5,23,3,17,17,3,191,7,3,13,5,3,223,89,3,5,41,3,8353,11,3,7,13,3,23,5,3,5441,7,3,5,4561,3,19,17,3,79,17,3,47,5,3,7,2393,3,5,71,3,13,7,3,17,11,3,17,5,3,151,4153,3,5,13,3,7,41,3,1993,67,3,137,5,3,17,17,3,5,53,3,43,29,3,73,257,3,7,5,3,13,127,3,5,7,3,23,103,3,11,131,3]
    have hy := candidatesInSpan B 58623 _ data [] (by decide) (by decide) low high
    exact (List.not_mem_nil hy)

  have span58823 {n y : ℕ} (B : Branch n y) (low : 58823≤y) (high : y<59023) : False := by
    let data : List ℕ := [59,5,3,89,1914982721,3,5,17,3,29,19,3,83,7,3,229,5,3,71,11,3,5,37,3,17,113,3,7,97,3,11,5,3,73,7,3,5,17,3,73,13,3,17,1801,3,17,5,3,7,73,3,5,11,3,31,7,3,17,17,3,97,5,3,11,167,3,5,19,3,7,7025489,3,433,109,3,17,5,3,0,13,3,5,61,3,14633,11,3,7177,41,3,7,5,3,17,0,3,5,7,3,353]
    have hy := candidatesInSpan B 58823 _ data [58979,59011] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove58979 B
    · exact remove59011 B

  have span59023 {n y : ℕ} (B : Branch n y) (low : 59023≤y) (high : y<59223) : False := by
    let data : List ℕ := [97,3,67,59316329,3,13,5,3,43,17,3,5,137,3,0,241,3,73,7,3,248609,5,3,0,19,3,5,17,3,11,17,3,7,37,3,617,5,3,113,7,3,5,17,3,13,1753,3,31,41,3,97,5,3,7,29,3,5,13,3,17,7,3,11,41,3,149,5,3,1097,67,3,5,69481,3,7,47,3,17,23,3,134129,5,3,13,11,3,5,89,3,53,73,3,41,17,3,7,5,3,17,3124577]
    have hy := candidatesInSpan B 59023 _ data [59051,59069] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove59051 B
    · exact remove59069 B

  have span59223 {n y : ℕ} (B : Branch n y) (low : 59223≤y) (high : y<59423) : False := by
    let data : List ℕ := [3,5,7,3,61,1779857,3,37,409,3,17,5,3,179,193,3,5,11,3,19,0,3,13,7,3,186601,5,3,11,17,3,5,101,3,211,13,3,7,19,3,31,5,3,127,7,3,5,23,3,137,11,3,41,79,3,79777,5,3,7,41,3,5,17,3,89,7,3,641,73,3,23,5,3,113,13,3,5,0,3,7,43,3,0,11,3,401,5,3,0,191,3,5,17,3,11,19,3,17,0,3]
    have hy := candidatesInSpan B 59223 _ data [59263,59377,59387,59399,59419] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove59263 B
    · exact remove59377 B
    · exact remove59387 B
    · exact remove59399 B
    · exact remove59419 B

  have span59423 {n y : ℕ} (B : Branch n y) (low : 59423≤y) (high : y<59623) : False := by
    let data : List ℕ := [7,5,3,67,103,3,5,7,3,17,0,3,17,13,3,41,5,3,37,97,3,5,4969,3,0,73,3,11,7,3,17,5,3,19,41,3,5,241,3,13,157,3,7,17,3,12172481,5,3,53,7,3,5,13,3,59,37,3,29,1192369,3,11,5,3,7,17,3,5,241,3,0,7,3,0,71,3,41,5,3,13,0,3,5,11,3,7,23,3,61,107,3,19,5,3,11,17,3,5,17,3,17]
    have hy := candidatesInSpan B 59423 _ data [59443,59471,59561,59567,59581] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove59443 B
    · exact remove59471 B
    · exact remove59561 B
    · exact remove59567 B
    · exact remove59581 B

  have span59623 {n y : ℕ} (B : Branch n y) (low : 59623≤y) (high : y<59823) : False := by
    let data : List ℕ := [109,3,17,0,3,7,5,3,23,19,3,5,7,3,17,11,3,13,0,3,73,5,3,41,0,3,5,83,3,37,13,3,17,7,3,41,5,3,41,227,3,5,89,3,29,211,3,7,11,3,17,5,3,17,7,3,5,31,3,11,0,3,17,149,3,17,5,3,7,13,3,5,59,3,89,7,3,23,2956879361,3,191,5,3,17,17,3,5,17,3,7,79,3,11,73,3,13,5,3,41,163]
    have hy := candidatesInSpan B 59623 _ data [59629,59659,59671,59743] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove59629 B
    · exact remove59659 B
    · exact remove59671 B
    · exact remove59743 B

  have span59823 {n y : ℕ} (B : Branch n y) (low : 59823≤y) (high : y<60023) : False := by
    let data : List ℕ := [3,5,29,3,19,41,3,53,13,3,7,5,3,97,11,3,5,7,3,31,41,3,131,19,3,11,5,3,137,233,3,5,41,3,13,101,3,89,7,3,37,5,3,139,181,3,5,11,3,0,31,3,7,21089911097,3,73,5,3,11,7,3,5,151,3,17,167,3,17,17,3,61,5,3,7,313,3,5,37,3,0,7,3,223,239,3,17,5,3,2113,29,3,5,23,3,7,0,3,233,47,3]
    have hy := candidatesInSpan B 59823 _ data [59921,59981,60013] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove59921 B
    · exact remove59981 B
    · exact remove60013 B

  have span60023 {n y : ℕ} (B : Branch n y) (low : 60023≤y) (high : y<60223) : False := by
    let data : List ℕ := [193,5,3,17,173,3,5,457,3,601,97,3,13,11,3,7,5,3,19,17,3,5,7,3,11,13,3,0,73,3,0,5,3,73,313,3,5,19,3,73,17,3,97,7,3,47,5,3,79,59,3,5,17,3,157,41,3,7,0,3,137,5,3,331232897,7,3,5,43,3,17,17,3,0,0,3,19,5,3,7,11,3,5,139,3,23,7,3,17,37,3,11,5,3,1270820393,19,3,5,31601,3,7]
    have hy := candidatesInSpan B 60023 _ data [60077,60083,60139,60167,60169] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove60077 B
    · exact remove60083 B
    · exact remove60139 B
    · exact remove60167 B
    · exact remove60169 B

  have span60223 {n y : ℕ} (B : Branch n y) (low : 60223≤y) (high : y<60423) : False := by
    let data : List ℕ := [17,3,229,13,3,29,5,3,59,107,3,5,11,3,1005313,89,3,17,193,3,7,5,3,11,94169,3,5,7,3,13,23,3,19,23751257,3,353,5,3,17,47,3,5,13,3,41,11,3,4289,7,3,179,5,3,23,17,3,5,0,3,83,37246793,3,7,29,3,4657,5,3,13,7,3,5,17,3,73,0,3,173,11,3,8233,5,3,7,131,3,5,0,3,11,7,3,29,193,3,0,5,3,31,23]
    have hy := candidatesInSpan B 60223 _ data [60337,60373,60397,60413] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove60337 B
    · exact remove60373 B
    · exact remove60397 B
    · exact remove60413 B

  have excludeRange55423to60423 {n y : ℕ} (B : Branch n y) (low : 55423≤y) (high : y<60423) : False := by
    by_cases h0 : y<55623
    · exact span55423 B low h0
    by_cases h1 : y<55823
    · exact span55623 B (Nat.le_of_not_lt h0) h1
    by_cases h2 : y<56023
    · exact span55823 B (Nat.le_of_not_lt h1) h2
    by_cases h3 : y<56223
    · exact span56023 B (Nat.le_of_not_lt h2) h3
    by_cases h4 : y<56423
    · exact span56223 B (Nat.le_of_not_lt h3) h4
    by_cases h5 : y<56623
    · exact span56423 B (Nat.le_of_not_lt h4) h5
    by_cases h6 : y<56823
    · exact span56623 B (Nat.le_of_not_lt h5) h6
    by_cases h7 : y<57023
    · exact span56823 B (Nat.le_of_not_lt h6) h7
    by_cases h8 : y<57223
    · exact span57023 B (Nat.le_of_not_lt h7) h8
    by_cases h9 : y<57423
    · exact span57223 B (Nat.le_of_not_lt h8) h9
    by_cases h10 : y<57623
    · exact span57423 B (Nat.le_of_not_lt h9) h10
    by_cases h11 : y<57823
    · exact span57623 B (Nat.le_of_not_lt h10) h11
    by_cases h12 : y<58023
    · exact span57823 B (Nat.le_of_not_lt h11) h12
    by_cases h13 : y<58223
    · exact span58023 B (Nat.le_of_not_lt h12) h13
    by_cases h14 : y<58423
    · exact span58223 B (Nat.le_of_not_lt h13) h14
    by_cases h15 : y<58623
    · exact span58423 B (Nat.le_of_not_lt h14) h15
    by_cases h16 : y<58823
    · exact span58623 B (Nat.le_of_not_lt h15) h16
    by_cases h17 : y<59023
    · exact span58823 B (Nat.le_of_not_lt h16) h17
    by_cases h18 : y<59223
    · exact span59023 B (Nat.le_of_not_lt h17) h18
    by_cases h19 : y<59423
    · exact span59223 B (Nat.le_of_not_lt h18) h19
    by_cases h20 : y<59623
    · exact span59423 B (Nat.le_of_not_lt h19) h20
    by_cases h21 : y<59823
    · exact span59623 B (Nat.le_of_not_lt h20) h21
    by_cases h22 : y<60023
    · exact span59823 B (Nat.le_of_not_lt h21) h22
    by_cases h23 : y<60223
    · exact span60023 B (Nat.le_of_not_lt h22) h23
    exact span60223 B (Nat.le_of_not_lt h23) high
  exact excludeRange55423to60423 ⟨hn,yp,yd,ylo,phase,known,simple,gap⟩ floor cap

set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem excludeCertifiedRange60423 {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yp : y.Prime) (yd : y∣n) (ylo : 40422<y) (phase : n.factorization y%8=4)
    (known : ∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n)
    (simple : ∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n)
    (gap : ∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (floor : 60423≤y) (cap : y<65423) : False := by
  let Branch (n y : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧ y.Prime ∧ y∣n ∧ 40422<y ∧ n.factorization y%8=4 ∧
    (∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
  let Source (n p d : ℕ) : Prop := p.Prime ∧ p∣n ∧ n.factorization p%(2*d)=d
  have start {n y : ℕ} (B : Branch n y) : Source n y 4 := ⟨B.2.1,B.2.2.1,B.2.2.2.2.1⟩

  have single {n y q : ℕ} (B : Branch n y) (qp : q.Prime)
      (q2 : q≠2) (qz : q≠65537) (qy : q≠y) (qd : q∣n) : Source n q 1 := by
    have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect B.1).1.ne'
    have pos:=qp.factorization_pos_of_dvd n0 qd
    have lt:=mt (qp.pow_dvd_iff_le_factorization n0).mpr (B.2.2.2.2.2.2.1 q qp q2 qz qy)
    exact ⟨qp,qd,by omega⟩

  have force {n y p d r : ℕ} (B : Branch n y) (s : Source n p d)
      (odd : r.Coprime 2) (div : r∣p^d+1) : r∣n :=
    component_divisor B.1 s.1 s.2.1 odd (div.trans (odd_multiple_factor s.2.2))

  have short {n y q : ℕ} (B : Branch n y) (qp : q.Prime) (q2 : q≠2) (qz : q≠65537)
      (qy : q≠y) (qd : q∣n) (lim : q<49468)
      (bad : q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    bad (B.2.2.2.2.2.2.2 q qp q2 qd (B.2.2.2.2.2.2.1 q qp q2 qz qy) lim)

  have duplicate {n y p t d r : ℕ} (B : Branch n y) (s : Source n p d) (u : Source n t 1)
      (rP : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) (odd : (r^2).Coprime 2)
      (t2 : t≠2) (tz : t≠65537) (ty : t≠y) (distinct : p≠t)
      (d1 : r∣p^d+1) (d2 : r∣1+t) : False :=
    no_second_source B.1 s.1 s.2.1 distinct u.1 u.2.1 (B.2.2.2.2.2.2.1 t u.1 t2 tz ty)
      odd d2 (B.2.2.2.2.2.2.1 r rP r2 rz ry) d1 s.2.2

  have badResidue {n y q : ℕ} (B : Branch n y) (s : Source n q 1) (q5 : q≠5)
      (bad : 3∣q+1) : False := by
    have lo := B.2.2.2.1
    have base := (single B) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by omega) (B.2.2.2.2.2.1 5 (by decide))
    exact (duplicate B) s base Nat.prime_three (by decide) (by decide) (by omega) (by decide)
       (by decide) (by decide) (by omega) q5 (by simpa only [pow_one] using bad) (by decide)
  let obstruction (y d : ℕ) : Prop :=
    let N:=(y^4+1)/2
    (1<d ∧ d<y ∧ d∣y) ∨ (1<d ∧ d∣N ∧ (d%24≠1 ∨ d^3≤N ∨ d*d∣N))
  let decidableObstruction (y d : ℕ) : Decidable (obstruction y d) := by dsimp [obstruction]; infer_instance
  let survivors (start : ℕ) (data : List ℕ) : List ℕ :=
    data.foldr (fun d rest s=>@ite _ (obstruction s d) (decidableObstruction s d)
      (rest (s+2)) (s::rest (s+2))) (fun _=>[]) start
  have neverObstructed {y N d : ℕ} (yp : y.Prime) (id : N=(y^4+1)/2) (sq : Squarefree N)
      (eligible : ∀q∈N.primeFactors, q%24=1 ∧ N<q^3) : ¬obstruction y d := by
    intro rejected
    rcases rejected with ⟨big,less,div⟩|⟨big,dv,bad⟩
    · exact Nat.not_prime_of_dvd_of_lt div big less yp
    rw [←id] at dv bad
    have npos : N≠0 := by intro e; rw [e] at sq; exact not_squarefree_zero sq
    have pd := Nat.minFac_dvd d
    have pp := Nat.minFac_prime (by omega : d≠1)
    have data := eligible d.minFac (Nat.mem_primeFactors.mpr ⟨pp,pd.trans dv,npos⟩)
    rcases bad with bad|bad|bad
    · have all (r : ℕ) (hr:r∈d.primeFactors) : r≡1 [MOD 24] := by
        obtain ⟨pr,rd,_⟩ := Nat.mem_primeFactors.mp hr
        exact (eligible r (Nat.mem_primeFactors.mpr ⟨pr,rd.trans dv,npos⟩)).1
      have res := Nat.ModEq.prod_one all
      rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd dv sq)] at res
      exact bad res
    · have le := Nat.pow_le_pow_left (Nat.minFac_le (by omega : 0<d)) 3
      omega
    · have unit := sq d bad
      have one := Nat.isUnit_iff.mp unit
      omega
  have survivors_cover {y : ℕ} (admissible : ∀d:ℕ,¬obstruction y d)
      (data : List ℕ) (start i : ℕ) (cap : i<data.length) (ig : y=start+2*i) :
      y∈survivors start data := by
    induction data generalizing start i with
    | nil => simp at cap
    | cons d ds ih =>
      cases i with
      | zero =>
        have eq : y=start := by omega
        subst start
        simp [survivors,admissible d]
      | succ i =>
        have tail := ih (start+2) i (by simpa using cap) (by omega)
        change y∈(@ite _ (obstruction start d) (decidableObstruction start d) (survivors (start+2) ds) (start::survivors (start+2) ds))
        split
        · exact tail
        · exact List.mem_cons_of_mem _ tail
  have noWitness {n y : ℕ} (B : Branch n y) (hi : y<17000000) :
      ∀ d : ℕ, ¬obstruction y d := by
    let N := (y^4+1)/2
    obtain ⟨shape,all⟩ := Components.quarticComponent B.1 B.2.2.2.2.2.1 B.2.2.2.2.2.2.2 B.2.2.2.2.2.2.1 B.2.1 B.2.2.1 B.2.2.2.1 hi B.2.2.2.2.1
    have sq : Squarefree N := by
      rcases shape with pr|⟨p,q,pp,qp,ne,eq⟩
      · exact pr.squarefree
      · change (y^4+1)/2=p*q at eq
        change Squarefree ((y^4+1)/2)
        rw [eq]
        exact (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne.ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
    intro d
    exact neverObstructed B.2.1 (N:=N) rfl sq all
  have sourceFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1) : Source n q 1 :=
    single B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2)
  have smallFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1 ∧ q<49468 ∧
        q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    short B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2.1) h.2.2.2.2.2.1 h.2.2.2.2.2.2
  have repeatedSource {n y p t d q : ℕ} (B : Branch n y) (sp : Source n p d) (st : Source n t 1)
      (pr : q.Prime) (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ (q^2).Coprime 2 ∧ t≠2 ∧ t≠65537 ∧ t≠y ∧
        p≠t ∧ q∣p^d+1 ∧ q∣1+t) : False := by
    obtain ⟨q2,qz,qy,co,t2,tz,ty,ne,dp,dt⟩:=h
    exact duplicate B sp st pr q2 qz qy co t2 tz ty ne dp dt
  have candidatesInSpan {n y : ℕ} (B : Branch n y) (start stop : ℕ) (data kept : List ℕ)
      (size : 2<start ∧ stop≤17000000 ∧ start%2=1 ∧ stop=start+2*data.length)
      (checked : survivors start data=kept) (low : start≤y) (high : y<stop) : y∈kept := by
    obtain ⟨large,cap,parity,len⟩ := size
    have admissible := noWitness B (high.trans_le cap)
    have odd := B.2.1.eq_two_or_odd.resolve_left (ne_of_gt (large.trans_le low))
    let i := (y-start)/2
    have bound : i<data.length := by dsimp [i]; clear * - low high len; omega
    have eq : y=start+2*i := by dsimp [i]; clear * - low odd parity; omega
    rw [←checked]
    exact survivors_cover admissible data start i bound eq
  have remove60449 {n : ℕ} (B : Branch n 60449) : False := by
    have s6676156173383361601 : Source n 6676156173383361601 1 := sourceFromShift B (primes14 6676156173383361601 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6676156173383361601 s223 (primes0 7 (by decide)) (by decide)

  have remove60623 {n : ℕ} (B : Branch n 60623) : False := by
    have s6753356885046100321 : Source n 6753356885046100321 1 := sourceFromShift B (primes14 6753356885046100321 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6753356885046100321 s223 (primes0 7 (by decide)) (by decide)

  have remove60757 {n : ℕ} (B : Branch n 60757) : False := by
    have s6813265149163738201 : Source n 6813265149163738201 1 := sourceFromShift B (primes14 6813265149163738201 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6813265149163738201 s223 (primes0 7 (by decide)) (by decide)

  have remove60779 {n : ℕ} (B : Branch n 60779) : False := by
    have s6823138794424679641 : Source n 6823138794424679641 1 := sourceFromShift B (primes14 6823138794424679641 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s6823138794424679641 s607 (primes0 19 (by decide)) (by decide)

  have remove60793 {n : ℕ} (B : Branch n 60793) : False := by
    have s53375017 : Source n 53375017 1 := sourceFromShift B (primes9 53375017 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 761 (by decide)) s53375017 (by decide)

  have remove60859 {n : ℕ} (B : Branch n 60859) : False := by
    have s503418697 : Source n 503418697 1 := sourceFromShift B (primes10 503418697 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 53 (by decide)) s503418697 (by decide)

  have remove60887 {n : ℕ} (B : Branch n 60887) : False := by
    have s6871765158395089681 : Source n 6871765158395089681 1 := sourceFromShift B (primes14 6871765158395089681 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 103 (by decide)) s6871765158395089681 (by decide)

  have remove60961 {n : ℕ} (B : Branch n 60961) : False := by
    have s6905232953687238721 : Source n 6905232953687238721 1 := sourceFromShift B (primes14 6905232953687238721 (by decide)) (start B) (by decide)
    have s6705859 : Source n 6705859 1 := sourceFromShift B (primes8 6705859 (by decide)) s6905232953687238721 (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s6705859 s19 (primes0 5 (by decide)) (by decide)

  have remove61027 {n : ℕ} (B : Branch n 61027) : False := by
    have s6935185614228591721 : Source n 6935185614228591721 1 := sourceFromShift B (primes14 6935185614228591721 (by decide)) (start B) (by decide)
    have s3967 : Source n 3967 1 := (single B) (primes3 3967 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 3967 (by decide))
    exact repeatedSource B s6935185614228591721 s3967 (primes0 31 (by decide)) (by decide)

  have remove61043 {n : ℕ} (B : Branch n 61043) : False := by
    have s6942461516088563401 : Source n 6942461516088563401 1 := sourceFromShift B (primes14 6942461516088563401 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s6942461516088563401 s223 (primes0 7 (by decide)) (by decide)

  have remove61231 {n : ℕ} (B : Branch n 61231) : False := by
    have s7028382896086400161 : Source n 7028382896086400161 1 := sourceFromShift B (primes14 7028382896086400161 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s7028382896086400161 (by decide)

  have remove61297 {n : ℕ} (B : Branch n 61297) : False := by
    have s7058735091122319841 : Source n 7058735091122319841 1 := sourceFromShift B (primes14 7058735091122319841 (by decide)) (start B) (by decide)
    have s972180757 : Source n 972180757 1 := sourceFromShift B (primes10 972180757 (by decide)) s7058735091122319841 (by decide)
    exact smallFromShift B (primes0 193 (by decide)) s972180757 (by decide)

  have remove61519 {n : ℕ} (B : Branch n 61519) : False := by
    have s654814561 : Source n 654814561 1 := sourceFromShift B (primes10 654814561 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes1 1123 (by decide)) s654814561 (by decide)

  have remove61673 {n : ℕ} (B : Branch n 61673) : False := by
    have s7233530263187813521 : Source n 7233530263187813521 1 := sourceFromShift B (primes14 7233530263187813521 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s7233530263187813521 s223 (primes0 7 (by decide)) (by decide)

  have remove61781 {n : ℕ} (B : Branch n 61781) : False := by
    have s15338737 : Source n 15338737 1 := sourceFromShift B (primes9 15338737 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s15338737 s607 (primes0 19 (by decide)) (by decide)

  have remove61949 {n : ℕ} (B : Branch n 61949) : False := by
    have s383225569 : Source n 383225569 1 := sourceFromShift B (primes10 383225569 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s383225569 s19 (primes0 5 (by decide)) (by decide)

  have remove62017 {n : ℕ} (B : Branch n 62017) : False := by
    have s7396274485357253761 : Source n 7396274485357253761 1 := sourceFromShift B (primes14 7396274485357253761 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s7396274485357253761 s223 (primes0 7 (by decide)) (by decide)

  have remove62131 {n : ℕ} (B : Branch n 62131) : False := by
    have s96832777 : Source n 96832777 1 := sourceFromShift B (primes9 96832777 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s96832777 s223 (primes0 7 (by decide)) (by decide)

  have remove62213 {n : ℕ} (B : Branch n 62213) : False := by
    have s1294516737337 : Source n 1294516737337 1 := sourceFromShift B (primes11 1294516737337 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s1294516737337 (by decide)

  have remove62233 {n : ℕ} (B : Branch n 62233) : False := by
    have s7499856478739435761 : Source n 7499856478739435761 1 := sourceFromShift B (primes14 7499856478739435761 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s7499856478739435761 s223 (primes0 7 (by decide)) (by decide)

  have remove62327 {n : ℕ} (B : Branch n 62327) : False := by
    have s1564096753 : Source n 1564096753 1 := sourceFromShift B (primes11 1564096753 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s1564096753 (by decide)

  have remove62351 {n : ℕ} (B : Branch n 62351) : False := by
    have s7556900379721567201 : Source n 7556900379721567201 1 := sourceFromShift B (primes14 7556900379721567201 (by decide)) (start B) (by decide)
    have s35229421 : Source n 35229421 1 := sourceFromShift B (primes9 35229421 (by decide)) s7556900379721567201 (by decide)
    exact smallFromShift B (primes0 23 (by decide)) s35229421 (by decide)

  have remove62383 {n : ℕ} (B : Branch n 62383) : False := by
    have s7572425842860819361 : Source n 7572425842860819361 1 := sourceFromShift B (primes14 7572425842860819361 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 61 (by decide)) s7572425842860819361 (by decide)

  have remove62417 {n : ℕ} (B : Branch n 62417) : False := by
    have s7588947846519104161 : Source n 7588947846519104161 1 := sourceFromShift B (primes14 7588947846519104161 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s7588947846519104161 s607 (primes0 19 (by decide)) (by decide)

  have remove62581 {n : ℕ} (B : Branch n 62581) : False := by
    have s7669022265670398361 : Source n 7669022265670398361 1 := sourceFromShift B (primes14 7669022265670398361 (by decide)) (start B) (by decide)
    have s3834511132835199181 : Source n 3834511132835199181 1 := sourceFromShift B (primes13 3834511132835199181 (by decide)) s7669022265670398361 (by decide)
    exact smallFromShift B (primes0 23 (by decide)) s3834511132835199181 (by decide)

  have remove62617 {n : ℕ} (B : Branch n 62617) : False := by
    have s7127387833 : Source n 7127387833 1 := sourceFromShift B (primes11 7127387833 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s7127387833 s223 (primes0 7 (by decide)) (by decide)

  have remove62639 {n : ℕ} (B : Branch n 62639) : False := by
    have s8819737 : Source n 8819737 1 := sourceFromShift B (primes9 8819737 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 47 (by decide)) s8819737 (by decide)

  have remove62659 {n : ℕ} (B : Branch n 62659) : False := by
    have s7707328014498189481 : Source n 7707328014498189481 1 := sourceFromShift B (primes14 7707328014498189481 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes3 4261 (by decide)) s7707328014498189481 (by decide)

  have remove62801 {n : ℕ} (B : Branch n 62801) : False := by
    have s8083129 : Source n 8083129 1 := sourceFromShift B (primes8 8083129 (by decide)) (start B) (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s8083129 s19 (primes0 5 (by decide)) (by decide)

  have remove62819 {n : ℕ} (B : Branch n 62819) : False := by
    have s4220137 : Source n 4220137 1 := sourceFromShift B (primes8 4220137 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 13 (by decide)) s4220137 (by decide)

  have remove62827 {n : ℕ} (B : Branch n 62827) : False := by
    have s7790319950658530521 : Source n 7790319950658530521 1 := sourceFromShift B (primes14 7790319950658530521 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 313 (by decide)) s7790319950658530521 (by decide)

  have remove62861 {n : ℕ} (B : Branch n 62861) : False := by
    have s7807197150945656521 : Source n 7807197150945656521 1 := sourceFromShift B (primes14 7807197150945656521 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes3 3613 (by decide)) s7807197150945656521 (by decide)

  have remove62869 {n : ℕ} (B : Branch n 62869) : False := by
    have s7811172238914783961 : Source n 7811172238914783961 1 := sourceFromShift B (primes14 7811172238914783961 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 19 (primes0 19 (by decide)) (by decide) (by decide) (by decide) ((force B) s7811172238914783961 (by decide) (by decide))

  have remove62971 {n : ℕ} (B : Branch n 62971) : False := by
    have s7861987784714339641 : Source n 7861987784714339641 1 := sourceFromShift B (primes14 7861987784714339641 (by decide)) (start B) (by decide)
    have s139729 : Source n 139729 1 := sourceFromShift B (primes7 139729 (by decide)) s7861987784714339641 (by decide)
    have s19 : Source n 19 1 := (single B) (primes0 19 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 19 (by decide))
    exact repeatedSource B s139729 s19 (primes0 5 (by decide)) (by decide)

  have remove62981 {n : ℕ} (B : Branch n 62981) : False := by
    have s3156481 : Source n 3156481 1 := sourceFromShift B (primes8 3156481 (by decide)) (start B) (by decide)
    exact B.2.2.2.2.2.2.1 7 (primes0 7 (by decide)) (by decide) (by decide) (by decide) ((force B) s3156481 (by decide) (by decide))

  have remove63103 {n : ℕ} (B : Branch n 63103) : False := by
    have s7928116641102877441 : Source n 7928116641102877441 1 := sourceFromShift B (primes14 7928116641102877441 (by decide)) (start B) (by decide)
    have s26784720775093 : Source n 26784720775093 1 := sourceFromShift B (primes11 26784720775093 (by decide)) s7928116641102877441 (by decide)
    exact B.2.2.2.2.2.2.1 23 (primes0 23 (by decide)) (by decide) (by decide) (by decide) ((force B) s26784720775093 (by decide) (by decide))

  have remove63199 {n : ℕ} (B : Branch n 63199) : False := by
    have s7976471728846593601 : Source n 7976471728846593601 1 := sourceFromShift B (primes14 7976471728846593601 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s7976471728846593601 s223 (primes0 7 (by decide)) (by decide)

  have remove63443 {n : ℕ} (B : Branch n 63443) : False := by
    have s8100369852326517001 : Source n 8100369852326517001 1 := sourceFromShift B (primes14 8100369852326517001 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s8100369852326517001 s607 (primes0 19 (by decide)) (by decide)

  have remove63533 {n : ℕ} (B : Branch n 63533) : False := by
    have s84938521 : Source n 84938521 1 := sourceFromShift B (primes9 84938521 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 241 (by decide)) s84938521 (by decide)

  have remove63541 {n : ℕ} (B : Branch n 63541) : False := by
    have s8150536300391129881 : Source n 8150536300391129881 1 := sourceFromShift B (primes14 8150536300391129881 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes3 2833 (by decide)) s8150536300391129881 (by decide)

  have remove63703 {n : ℕ} (B : Branch n 63703) : False := by
    have s8233975026729069841 : Source n 8233975026729069841 1 := sourceFromShift B (primes14 8233975026729069841 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s8233975026729069841 s223 (primes0 7 (by decide)) (by decide)

  have remove63709 {n : ℕ} (B : Branch n 63709) : False := by
    have s8237077601515547881 : Source n 8237077601515547881 1 := sourceFromShift B (primes14 8237077601515547881 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s8237077601515547881 s607 (primes0 19 (by decide)) (by decide)

  have remove63737 {n : ℕ} (B : Branch n 63737) : False := by
    have s8251567878558959281 : Source n 8251567878558959281 1 := sourceFromShift B (primes14 8251567878558959281 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 157 (by decide)) s8251567878558959281 (by decide)

  have remove63743 {n : ℕ} (B : Branch n 63743) : False := by
    have s8254675423545331201 : Source n 8254675423545331201 1 := sourceFromShift B (primes14 8254675423545331201 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s8254675423545331201 s607 (primes0 19 (by decide)) (by decide)

  have remove63781 {n : ℕ} (B : Branch n 63781) : False := by
    have s2930367361 : Source n 2930367361 1 := sourceFromShift B (primes11 2930367361 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 13 (by decide)) s2930367361 (by decide)

  have remove63913 {n : ℕ} (B : Branch n 63913) : False := by
    have s8343087867612260881 : Source n 8343087867612260881 1 := sourceFromShift B (primes14 8343087867612260881 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s8343087867612260881 s223 (primes0 7 (by decide)) (by decide)

  have remove63949 {n : ℕ} (B : Branch n 63949) : False := by
    have s150288553 : Source n 150288553 1 := sourceFromShift B (primes10 150288553 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 13 (by decide)) s150288553 (by decide)

  have remove64123 {n : ℕ} (B : Branch n 64123) : False := by
    have s8453281567457419321 : Source n 8453281567457419321 1 := sourceFromShift B (primes14 8453281567457419321 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s8453281567457419321 s223 (primes0 7 (by decide)) (by decide)

  have remove64171 {n : ℕ} (B : Branch n 64171) : False := by
    have s8478621201862526041 : Source n 8478621201862526041 1 := sourceFromShift B (primes14 8478621201862526041 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 37 (by decide)) s8478621201862526041 (by decide)

  have remove64231 {n : ℕ} (B : Branch n 64231) : False := by
    have s1051227097 : Source n 1051227097 1 := sourceFromShift B (primes10 1051227097 (by decide)) (start B) (by decide)
    have s607 : Source n 607 1 := (single B) (primes1 607 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 607 (by decide))
    exact repeatedSource B s1051227097 s607 (primes0 19 (by decide)) (by decide)

  have remove64327 {n : ℕ} (B : Branch n 64327) : False := by
    have s8561368600889129521 : Source n 8561368600889129521 1 := sourceFromShift B (primes14 8561368600889129521 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s8561368600889129521 s223 (primes0 7 (by decide)) (by decide)

  have remove64633 {n : ℕ} (B : Branch n 64633) : False := by
    have s8725438516133373361 : Source n 8725438516133373361 1 := sourceFromShift B (primes14 8725438516133373361 (by decide)) (start B) (by decide)
    have s4362719258066686681 : Source n 4362719258066686681 1 := sourceFromShift B (primes13 4362719258066686681 (by decide)) s8725438516133373361 (by decide)
    exact smallFromShift B (primes0 11 (by decide)) s4362719258066686681 (by decide)

  have remove64661 {n : ℕ} (B : Branch n 64661) : False := by
    have s8740568315709948121 : Source n 8740568315709948121 1 := sourceFromShift B (primes14 8740568315709948121 (by decide)) (start B) (by decide)
    have s4370284157854974061 : Source n 4370284157854974061 1 := sourceFromShift B (primes13 4370284157854974061 (by decide)) s8740568315709948121 (by decide)
    exact B.2.2.2.2.2.2.1 11 (primes0 11 (by decide)) (by decide) (by decide) (by decide) ((force B) s4370284157854974061 (by decide) (by decide))

  have remove64663 {n : ℕ} (B : Branch n 64663) : False := by
    have s8741649768066068881 : Source n 8741649768066068881 1 := sourceFromShift B (primes14 8741649768066068881 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s8741649768066068881 s223 (primes0 7 (by decide)) (by decide)

  have remove64679 {n : ℕ} (B : Branch n 64679) : False := by
    have s8750305000082793841 : Source n 8750305000082793841 1 := sourceFromShift B (primes14 8750305000082793841 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 157 (by decide)) s8750305000082793841 (by decide)

  have remove64927 {n : ℕ} (B : Branch n 64927) : False := by
    have s8885284744516989121 : Source n 8885284744516989121 1 := sourceFromShift B (primes14 8885284744516989121 (by decide)) (start B) (by decide)
    have s4442642372258494561 : Source n 4442642372258494561 1 := sourceFromShift B (primes13 4442642372258494561 (by decide)) s8885284744516989121 (by decide)
    exact smallFromShift B (primes0 23 (by decide)) s4442642372258494561 (by decide)

  have remove65011 {n : ℕ} (B : Branch n 65011) : False := by
    have s576811681 : Source n 576811681 1 := sourceFromShift B (primes10 576811681 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 29 (by decide)) s576811681 (by decide)

  have remove65123 {n : ℕ} (B : Branch n 65123) : False := by
    have s8993062252102153321 : Source n 8993062252102153321 1 := sourceFromShift B (primes14 8993062252102153321 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes6 30139 (by decide)) s8993062252102153321 (by decide)

  have remove65147 {n : ℕ} (B : Branch n 65147) : False := by
    have s60110269561 : Source n 60110269561 1 := sourceFromShift B (primes11 60110269561 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s60110269561 s223 (primes0 7 (by decide)) (by decide)

  have remove65257 {n : ℕ} (B : Branch n 65257) : False := by
    have s9067309129953325201 : Source n 9067309129953325201 1 := sourceFromShift B (primes14 9067309129953325201 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s9067309129953325201 s223 (primes0 7 (by decide)) (by decide)

  have remove65309 {n : ℕ} (B : Branch n 65309) : False := by
    have s487156441 : Source n 487156441 1 := sourceFromShift B (primes10 487156441 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 29 (by decide)) s487156441 (by decide)

  have span60423 {n y : ℕ} (B : Branch n y) (low : 60423≤y) (high : y<60623) : False := by
    let data : List ℕ := [3,5,17,3,7,223,3,13,19,3,17,5,3,0,61,3,5,26737,3,103,13,3,11,17,3,7,5,3,197,31,3,5,7,3,241,449,3,2089,101,3,17,5,3,12641,11,3,5,73,3,241,29,3,73,7,3,11,5,3,17,13,3,5,191,3,151,19,3,7,23,3,71,5,3,37,7,3,5,11,3,29,47,3,43,4217,3,13,5,3,7,41,3,5,17,3,193,7,3,209809,13,3]
    have hy := candidatesInSpan B 60423 _ data [60449] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact remove60449 B

  have span60623 {n y : ℕ} (B : Branch n y) (low : 60623≤y) (high : y<60823) : False := by
    let data : List ℕ := [0,5,3,19,17,3,5,17,3,7,11,3,17,401,3,131,5,3,857,89,3,5,19,3,13,17,3,47,8161,3,7,5,3,97,137,3,5,7,3,101,4447913,3,17,11,3,109,5,3,809,41,3,5,313,3,11,17,3,449,7,3,19,5,3,13,79,3,5,0,3,1272881,683833,3,7,67,3,17,5,3,0,7,3,5,89,3,31,0,3,11,163,3,41,5,3,7,17,3,5,61,3,1097]
    have hy := candidatesInSpan B 60623 _ data [60623,60757,60779,60793] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove60623 B
    · exact remove60757 B
    · exact remove60779 B
    · exact remove60793 B

  have span60823 {n y : ℕ} (B : Branch n y) (low : 60823≤y) (high : y<61023) : False := by
    let data : List ℕ := [7,3,13,59,3,127,5,3,83,11,3,5,71,3,7,13,3,19,0,3,11,5,3,17,29,3,5,17,3,23,107,3,0,113,3,7,5,3,41,617,3,5,7,3,17,17,3,281,17,3,41,5,3,11,13,3,5,17,3,149,17,3,59,7,3,17,5,3,47,0,3,5,41,3,19,11,3,7,17,3,13,5,3,71,7,3,5,181,3,1321,53,3,409,13,3,17,5,3,7,139]
    have hy := candidatesInSpan B 60823 _ data [60859,60887,60961] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove60859 B
    · exact remove60887 B
    · exact remove60961 B

  have span61023 {n y : ℕ} (B : Branch n y) (low : 61023≤y) (high : y<61223) : False := by
    let data : List ℕ := [3,5,0,3,193,7,3,67,11,3,0,5,3,41,52081,3,5,868409,3,7,227,3,79,173,3,157,5,3,103,17,3,5,13,3,73,199,3,107,1341073,3,7,5,3,53,23,3,5,7,3,3691581233,19,3,11,2297,3,113,5,3,13,17,3,5,47,3,17,2089,3,23,7,3,31,5,3,41,11,3,5,131,3,193,17,3,7,43,3,11,5,3,19,7,3,5,97,3,12377,41,3,13,29,3]
    have hy := candidatesInSpan B 61023 _ data [61027,61043] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove61027 B
    · exact remove61043 B

  have span61223 {n y : ℕ} (B : Branch n y) (low : 61223≤y) (high : y<61423) : False := by
    let data : List ℕ := [313,5,3,7,0,3,5,11,3,47,7,3,73,23,3,17,5,3,11,11593,3,5,197,3,7,71,3,29,233,3,17,5,3,167,233,3,5,0,3,59,11,3,101,37,3,7,5,3,17,13,3,5,7,3,193,41,3,83,41,3,313,5,3,31,19,3,5,1009,3,43,41,3,109,7,3,13,5,3,17,409,3,5,17,3,11,29,3,7,13,3,73,5,3,249329,7,3,5,137,3,17]
    have hy := candidatesInSpan B 61223 _ data [61231,61297] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove61231 B
    · exact remove61297 B

  have span61423 {n y : ℕ} (B : Branch n y) (low : 61423≤y) (high : y<61623) : False := by
    let data : List ℕ := [239,3,19,47,3,23,5,3,7,65537,3,5,43,3,13,7,3,11,41,3,17,5,3,293979617,593,3,5,13,3,7,2081,3,17,17,3,881,5,3,89,11,3,5,3089,3,89,137,3,227,0,3,7,5,3,13,37,3,5,7,3,19,22409,3,1481,61,3,577,5,3,17,73,3,5,11,3,23,67,3,139,7,3,17,5,3,11,17,3,5,31,3,229,113,3,7,41,3,593,5,3,43,7]
    have hy := candidatesInSpan B 61423 _ data [61519] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact remove61519 B

  have span61623 {n y : ℕ} (B : Branch n y) (low : 61623≤y) (high : y<61823) : False := by
    let data : List ℕ := [3,5,17,3,303153497,11,3,41,53,3,38273,5,3,7,17,3,5,17,3,197,7,3,17,83,3,0,5,3,37,155473,3,5,4457,3,7,17,3,103,11,3,761,5,3,23,13,3,5,193,3,11,809,3,17,17,3,7,5,3,107,29,3,5,7,3,193,37,3,233,151,3,13,5,3,19,223,3,5,163,3,0,31,3,11,7,3,61,5,3,29,23,3,5,19,3,113,654169,3,7,1445706593,3]
    have hy := candidatesInSpan B 61623 _ data [61673,61781] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove61673 B
    · exact remove61781 B

  have span61823 {n y : ℕ} (B : Branch n y) (low : 61823≤y) (high : y<62023) : False := by
    let data : List ℕ := [211,5,3,17,7,3,5,17,3,13,89,3,23,127,3,11,5,3,7,17,3,5,13,3,17,7,3,43,4337,3,19,5,3,199,59,3,5,11,3,7,103,3,31,281,3,101,5,3,11,19,3,5,60161,3,17,17,3,241,23,3,7,5,3,0,41,3,5,7,3,1433,11,3,17,31,3,29,5,3,313,89,3,5,73,3,17,47,3,13,7,3,6961,5,3,59,9601,3,5,0,3,109]
    have hy := candidatesInSpan B 61823 _ data [61949,62017] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove61949 B
    · exact remove62017 B

  have span62023 {n y : ℕ} (B : Branch n y) (low : 62023≤y) (high : y<62223) : False := by
    let data : List ℕ := [13,3,7,11,3,17,5,3,92233,7,3,5,41,3,11,3089,3,401,229,3,53,5,3,7,41,3,5,23,3,113,7,3,47,29,3,31,5,3,17,13,3,5,173,3,7,179,3,11,337,3,23,5,3,41,0,3,5,17,3,1489,17,3,29,19,3,7,5,3,61,11,3,5,7,3,17,79,3,97,13,3,11,5,3,193,2153,3,5,37,3,17,17,3,1913,7,3,0,5,3,113,43]
    have hy := candidatesInSpan B 62023 _ data [62131,62213] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove62131 B
    · exact remove62213 B

  have span62223 {n y : ℕ} (B : Branch n y) (low : 62223≤y) (high : y<62423) : False := by
    let data : List ℕ := [3,5,11,3,13,0,3,7,109,3,67,5,3,11,7,3,5,13,3,23,19,3,71,73,3,17,5,3,7,61,3,5,199,3,167,7,3,17,64033,3,17,5,3,13,1009,3,5,101,3,7,41,3,0,157,3,83,5,3,17,31,3,5,17,3,0,23,3,127,11,3,7,5,3,47,97,3,5,7,3,11,0,3,13,89,3,43,5,3,23,89,3,5,17,3,139,13,3,0,7,3]
    have hy := candidatesInSpan B 62223 _ data [62233,62327,62351,62383,62417] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove62233 B
    · exact remove62327 B
    · exact remove62351 B
    · exact remove62383 B
    · exact remove62417 B

  have span62423 {n y : ℕ} (B : Branch n y) (low : 62423≤y) (high : y<62623) : False := by
    let data : List ℕ := [17497,5,3,163,149,3,5,29,3,17,41,3,7,197,3,19,5,3,1201,7,3,5,17,3,179,17,3,17,43,3,17,5,3,7,11,3,5,1697,3,17,7,3,17,17,3,11,5,3,101,103,3,5,31,3,7,113,3,23,41,3,13,5,3,1898257,71,3,5,11,3,73,41,3,19,13,3,7,5,3,11,0,3,5,7,3,537497,53,3,337,59,3,17,5,3,137,17,3,5,0,3,13]
    have hy := candidatesInSpan B 62423 _ data [62581,62617] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove62581 B
    · exact remove62617 B

  have span62623 {n y : ℕ} (B : Branch n y) (low : 62623≤y) (high : y<62823) : False := by
    let data : List ℕ := [11,3,47417,7,3,6761,5,3,0,37,3,5,13,3,31,17,3,7,0,3,223,5,3,29,7,3,5,233,3,19,2153,3,17,11,3,71,5,3,7,2729,3,5,73,3,11,7,3,59,19,3,281,5,3,149,13121,3,5,43,3,7,1993,3,17,131,3,372497,5,3,97,5153,3,5,23,3,41,17,3,11,67,3,7,5,3,37,77569,3,5,7,3,0,13,3,181,107,3,23,5,3,0,11]
    have hy := candidatesInSpan B 62623 _ data [62639,62659,62801,62819] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove62639 B
    · exact remove62659 B
    · exact remove62801 B
    · exact remove62819 B

  have span62823 {n y : ℕ} (B : Branch n y) (low : 62823≤y) (high : y<63023) : False := by
    let data : List ℕ := [3,5,0,3,83,19,3,31,7,3,11,5,3,17,17,3,5,239,3,0,37,3,7,0,3,137,5,3,227,7,3,5,11,3,61,109,3,41,31,3,97,5,3,7,53,3,5,17,3,41,7,3,193,2593,3,13,5,3,11953,113,3,5,19,3,7,11,3,157,13,3,79,5,3,257,0,3,5,71,3,0,17,3,17,73,3,7,5,3,73,251,3,5,7,3,13,61,3,29,11,3]
    have hy := candidatesInSpan B 62823 _ data [62827,62861,62869,62971,62981] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove62827 B
    · exact remove62861 B
    · exact remove62869 B
    · exact remove62971 B
    · exact remove62981 B

  have span63023 {n y : ℕ} (B : Branch n y) (low : 63023≤y) (high : y<63223) : False := by
    let data : List ℕ := [19,5,3,257,41,3,5,13,3,11,23,3,67,7,3,17,5,3,593,19,3,5,857,3,59,617,3,7,17,3,199,5,3,13,7,3,5,97,3,89,0,3,11,223,3,17,5,3,7,17,3,5,2161,3,233,7,3,19,103,3,233,5,3,113,11,3,5,137,3,7,83,3,13,181,3,11,5,3,2273,23,3,5,179,3,29,13,3,17,0,3,7,5,3,31,97,3,5,7,3,191]
    have hy := candidatesInSpan B 63023 _ data [63103,63199] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove63103 B
    · exact remove63199 B

  have span63223 {n y : ℕ} (B : Branch n y) (low : 63223≤y) (high : y<63423) : False := by
    let data : List ℕ := [17,3,23,53,3,37,5,3,11,10457,3,5,521,3,19,43,3,17,7,3,41,5,3,151,13,3,5,41,3,73,11,3,7,19,3,167,5,3,17,7,3,5,29,3,1249,73,3,17,23,3,13,5,3,7,41,3,5,1297,3,97,7,3,193,11,3,241,5,3,17,17,3,5,17,3,7,127,3,2081,61,3,241,5,3,41,17,3,5,3313,3,13,19,3,163,44953,3,7,5,3,17,137]
    have hy := candidatesInSpan B 63223 _ data [] (by decide) (by decide) low high
    exact (List.not_mem_nil hy)

  have span63423 {n y : ℕ} (B : Branch n y) (low : 63423≤y) (high : y<63623) : False := by
    let data : List ℕ := [3,5,7,3,137,229,3,11,2713,3,0,5,3,67,107,3,5,23,3,17,17,3,337,7,3,233,5,3,13,11,3,5,17,3,173,17,3,7,1801,3,11,5,3,41,7,3,5,19,3,17,139,3,17,17,3,0,5,3,7,0,3,5,11,3,103,7,3,13,1297,3,17,5,3,11,151,3,5,41,3,7,13,3,26953,17,3,19,5,3,17,113,3,5,24281,3,976489,11,3,7177,113,3]
    have hy := candidatesInSpan B 63423 _ data [63443,63533,63541] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove63443 B
    · exact remove63533 B
    · exact remove63541 B

  have span63623 {n y : ℕ} (B : Branch n y) (low : 63623≤y) (high : y<63823) : False := by
    let data : List ℕ := [7,5,3,17,17,3,5,7,3,23,31,3,89,937,3,53,5,3,41,13,3,5,17,3,1217,41,3,37,7,3,43,5,3,12073,17,3,5,17,3,11,0,3,7,0,3,13,5,3,73,7,3,5,281,3,101,17,3,0,13,3,0,5,3,7,37,3,5,103,3,89,7,3,11,43,3,409,5,3,23,0,3,5,227,3,7,17,3,131,17,3,17,5,3,17,11,3,5,13,3,19]
    have hy := candidatesInSpan B 63623 _ data [63703,63709,63737,63743,63781] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact remove63703 B
    · exact remove63709 B
    · exact remove63737 B
    · exact remove63743 B
    · exact remove63781 B

  have span63823 {n y : ℕ} (B : Branch n y) (low : 63823≤y) (high : y<64023) : False := by
    let data : List ℕ := [41,3,83,29,3,7,5,3,3137,12049,3,5,7,3,67,73,3,241,19,3,113,5,3,13,23,3,5,11,3,127,193,3,29,7,3,181,5,3,11,17,3,5,19993,3,79,0,3,7,41,3,97,5,3,17,7,3,5,17,3,43,11,3,13,0,3,31,5,3,7,167,3,5,47,3,17,7,3,313,137,3,109,5,3,61,89,3,5,17,3,7,29,3,17,11,3,17,5,3,4073,73]
    have hy := candidatesInSpan B 63823 _ data [63913,63949] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove63913 B
    · exact remove63949 B

  have span64023 {n y : ℕ} (B : Branch n y) (low : 64023≤y) (high : y<64223) : False := by
    let data : List ℕ := [3,5,43,3,11,193,3,17,17,3,7,5,3,19,13,3,5,7,3,29,233,3,97,79,3,17,5,3,139,17,3,5,19,3,44257,107,3,11,7,3,13,5,3,17,61,3,5,97,3,37,0,3,7,13,3,59,5,3,31,7,3,5,23,3,41,1777,3,73,83,3,11,5,3,7,0,3,5,29,3,13,7,3,457,73,3,23,5,3,43,19,3,5,11,3,7,157,3,17,149,3]
    have hy := candidatesInSpan B 64023 _ data [64123,64171] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove64123 B
    · exact remove64171 B

  have span64223 {n y : ℕ} (B : Branch n y) (low : 64223≤y) (high : y<64423) : False := by
    let data : List ℕ := [23201,5,3,11,0,3,5,1097,3,227,17,3,41,47,3,7,5,3,13,179,3,5,7,3,500908073,11,3,17,17,3,767161,5,3,53,239,3,5,113,3,11833,17,3,107,7,3,73,5,3,17,131,3,5,0,3,23,24889,3,7,11,3,37,5,3,229,7,3,5,139,3,11,13,3,191,59,3,41,5,3,7,17,3,5,31,3,19,7,3,71,89,3,91513,5,3,29,41,3,5,37,3,7]
    have hy := candidatesInSpan B 64223 _ data [64231,64327] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove64231 B
    · exact remove64327 B

  have span64423 {n y : ℕ} (B : Branch n y) (low : 64423≤y) (high : y<64623) : False := by
    let data : List ℕ := [23,3,11,19,3,1998817,5,3,17,13,3,5,17,3,10753,193,3,43,73,3,7,5,3,23,11,3,5,7,3,17,17,3,59,17,3,11,5,3,1140121,53,3,5,251,3,31,17,3,149,7,3,113,5,3,173,47,3,5,11,3,233,19,3,7,17,3,233,5,3,11,7,3,5,113,3,13,31,3,89,106681,3,17,5,3,7,17,3,5,13,3,514249,7,3,23,17,3,41,5,3,19,5086097201]
    have hy := candidatesInSpan B 64423 _ data [] (by decide) (by decide) low high
    exact (List.not_mem_nil hy)

  have span64623 {n y : ℕ} (B : Branch n y) (low : 64623≤y) (high : y<64823) : False := by
    let data : List ℕ := [3,5,73,3,7,0,3,109,37,3,127,5,3,13,17,3,5,19,3,0,0,3,937,11,3,7,5,3,0,71,3,5,7,3,11,17,3,31,23,3,89,5,3,977,163,3,5,17,3,61,59,3,13,7,3,19,5,3,41,101,3,5,761,3,73,13,3,7,31,3,97,5,3,239,7,3,5,211,3,857,41,3,17,67,3,113,5,3,7,11,3,5,229,3,137,7,3,2617,53,3]
    have hy := candidatesInSpan B 64623 _ data [64633,64661,64663,64679] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact remove64633 B
    · exact remove64661 B
    · exact remove64663 B
    · exact remove64679 B

  have span64823 {n y : ℕ} (B : Branch n y) (low : 64823≤y) (high : y<65023) : False := by
    let data : List ℕ := [11,5,3,241,13,3,5,23,3,7,61,3,19,601,3,17,5,3,79,37,3,5,11,3,233,29,3,262513,1030057433,3,7,5,3,11,17,3,5,7,3,4441,41,3,47,13,3,139,5,3,73,17,3,5,0,3,29,11,3,397555817,7,3,101,5,3,107,1409,3,5,17,3,13,167,3,7,1276193,3,43,5,3,181,7,3,5,13,3,17,103,3,641,11,3,2221895153,5,3,7,0,3,5,79,3,11]
    have hy := candidatesInSpan B 64823 _ data [64927,65011] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove64927 B
    · exact remove65011 B

  have span65023 {n y : ℕ} (B : Branch n y) (low : 65023≤y) (high : y<65223) : False := by
    let data : List ℕ := [7,3,17,41,3,17,5,3,13,193,3,5,29,3,7,41,3,67,17,3,12241,5,3,31,89,3,5,59,3,151,37,3,11,122609,3,7,5,3,313,17,3,5,7,3,41,19,3,13,17,3,0,5,3,17,11,3,5,53,3,114553,13,3,0,7,3,11,5,3,23,17,3,5,73,3,137,4889,3,7,73,3,113,5,3,19,7,3,5,11,3,113,17,3,197,61,3,1625969,5,3,7,13]
    have hy := candidatesInSpan B 65023 _ data [65123,65147] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove65123 B
    · exact remove65147 B

  have span65223 {n y : ℕ} (B : Branch n y) (low : 65223≤y) (high : y<65423) : False := by
    let data : List ℕ := [3,5,19,3,37,7,3,89,16633,3,53,5,3,71,23,3,5,0,3,7,11,3,337,41,3,13,5,3,29,97,3,5,4129,3,109,337,3,17,13,3,7,5,3,0,241,3,5,7,3,83,17,3,41,11,3,79,5,3,223,19,3,5,101,3,11,577,3,17,7,3,163,5,3,131,881,3,5,13,3,41,151,3,7,23,3,1009,5,3,17,7,3,5,17,3,149,281,3,11,86657009,3]
    have hy := candidatesInSpan B 65223 _ data [65257,65309] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact remove65257 B
    · exact remove65309 B

  have excludeRange60423to65423 {n y : ℕ} (B : Branch n y) (low : 60423≤y) (high : y<65423) : False := by
    by_cases h0 : y<60623
    · exact span60423 B low h0
    by_cases h1 : y<60823
    · exact span60623 B (Nat.le_of_not_lt h0) h1
    by_cases h2 : y<61023
    · exact span60823 B (Nat.le_of_not_lt h1) h2
    by_cases h3 : y<61223
    · exact span61023 B (Nat.le_of_not_lt h2) h3
    by_cases h4 : y<61423
    · exact span61223 B (Nat.le_of_not_lt h3) h4
    by_cases h5 : y<61623
    · exact span61423 B (Nat.le_of_not_lt h4) h5
    by_cases h6 : y<61823
    · exact span61623 B (Nat.le_of_not_lt h5) h6
    by_cases h7 : y<62023
    · exact span61823 B (Nat.le_of_not_lt h6) h7
    by_cases h8 : y<62223
    · exact span62023 B (Nat.le_of_not_lt h7) h8
    by_cases h9 : y<62423
    · exact span62223 B (Nat.le_of_not_lt h8) h9
    by_cases h10 : y<62623
    · exact span62423 B (Nat.le_of_not_lt h9) h10
    by_cases h11 : y<62823
    · exact span62623 B (Nat.le_of_not_lt h10) h11
    by_cases h12 : y<63023
    · exact span62823 B (Nat.le_of_not_lt h11) h12
    by_cases h13 : y<63223
    · exact span63023 B (Nat.le_of_not_lt h12) h13
    by_cases h14 : y<63423
    · exact span63223 B (Nat.le_of_not_lt h13) h14
    by_cases h15 : y<63623
    · exact span63423 B (Nat.le_of_not_lt h14) h15
    by_cases h16 : y<63823
    · exact span63623 B (Nat.le_of_not_lt h15) h16
    by_cases h17 : y<64023
    · exact span63823 B (Nat.le_of_not_lt h16) h17
    by_cases h18 : y<64223
    · exact span64023 B (Nat.le_of_not_lt h17) h18
    by_cases h19 : y<64423
    · exact span64223 B (Nat.le_of_not_lt h18) h19
    by_cases h20 : y<64623
    · exact span64423 B (Nat.le_of_not_lt h19) h20
    by_cases h21 : y<64823
    · exact span64623 B (Nat.le_of_not_lt h20) h21
    by_cases h22 : y<65023
    · exact span64823 B (Nat.le_of_not_lt h21) h22
    by_cases h23 : y<65223
    · exact span65023 B (Nat.le_of_not_lt h22) h23
    exact span65223 B (Nat.le_of_not_lt h23) high
  exact excludeRange60423to65423 ⟨hn,yp,yd,ylo,phase,known,simple,gap⟩ floor cap

set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem excludeCertifiedRange65423 {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yp : y.Prime) (yd : y∣n) (ylo : 40422<y) (phase : n.factorization y%8=4)
    (known : ∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n)
    (simple : ∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n)
    (gap : ∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (floor : 65423≤y) (cap : y<65537) : False := by
  let Branch (n y : ℕ) : Prop :=
    Erdos1052.IsUnitaryPerfect n ∧ y.Prime ∧ y∣n ∧ 40422<y ∧ n.factorization y%8=4 ∧
    (∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n) ∧
    (∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
  let Source (n p d : ℕ) : Prop := p.Prime ∧ p∣n ∧ n.factorization p%(2*d)=d
  have start {n y : ℕ} (B : Branch n y) : Source n y 4 := ⟨B.2.1,B.2.2.1,B.2.2.2.2.1⟩

  have single {n y q : ℕ} (B : Branch n y) (qp : q.Prime)
      (q2 : q≠2) (qz : q≠65537) (qy : q≠y) (qd : q∣n) : Source n q 1 := by
    have n0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect B.1).1.ne'
    have pos:=qp.factorization_pos_of_dvd n0 qd
    have lt:=mt (qp.pow_dvd_iff_le_factorization n0).mpr (B.2.2.2.2.2.2.1 q qp q2 qz qy)
    exact ⟨qp,qd,by omega⟩

  have force {n y p d r : ℕ} (B : Branch n y) (s : Source n p d)
      (odd : r.Coprime 2) (div : r∣p^d+1) : r∣n :=
    component_divisor B.1 s.1 s.2.1 odd (div.trans (odd_multiple_factor s.2.2))

  have short {n y q : ℕ} (B : Branch n y) (qp : q.Prime) (q2 : q≠2) (qz : q≠65537)
      (qy : q≠y) (qd : q∣n) (lim : q<49468)
      (bad : q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    bad (B.2.2.2.2.2.2.2 q qp q2 qd (B.2.2.2.2.2.2.1 q qp q2 qz qy) lim)

  have duplicate {n y p t d r : ℕ} (B : Branch n y) (s : Source n p d) (u : Source n t 1)
      (rP : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) (odd : (r^2).Coprime 2)
      (t2 : t≠2) (tz : t≠65537) (ty : t≠y) (distinct : p≠t)
      (d1 : r∣p^d+1) (d2 : r∣1+t) : False :=
    no_second_source B.1 s.1 s.2.1 distinct u.1 u.2.1 (B.2.2.2.2.2.2.1 t u.1 t2 tz ty)
      odd d2 (B.2.2.2.2.2.2.1 r rP r2 rz ry) d1 s.2.2

  have badResidue {n y q : ℕ} (B : Branch n y) (s : Source n q 1) (q5 : q≠5)
      (bad : 3∣q+1) : False := by
    have lo := B.2.2.2.1
    have base := (single B) (by norm_num : Nat.Prime 5) (by decide) (by decide) (by omega) (B.2.2.2.2.2.1 5 (by decide))
    exact (duplicate B) s base Nat.prime_three (by decide) (by decide) (by omega) (by decide)
       (by decide) (by decide) (by omega) q5 (by simpa only [pow_one] using bad) (by decide)
  let obstruction (y d : ℕ) : Prop :=
    let N:=(y^4+1)/2
    (1<d ∧ d<y ∧ d∣y) ∨ (1<d ∧ d∣N ∧ (d%24≠1 ∨ d^3≤N ∨ d*d∣N))
  let decidableObstruction (y d : ℕ) : Decidable (obstruction y d) := by dsimp [obstruction]; infer_instance
  let survivors (start : ℕ) (data : List ℕ) : List ℕ :=
    data.foldr (fun d rest s=>@ite _ (obstruction s d) (decidableObstruction s d)
      (rest (s+2)) (s::rest (s+2))) (fun _=>[]) start
  have neverObstructed {y N d : ℕ} (yp : y.Prime) (id : N=(y^4+1)/2) (sq : Squarefree N)
      (eligible : ∀q∈N.primeFactors, q%24=1 ∧ N<q^3) : ¬obstruction y d := by
    intro rejected
    rcases rejected with ⟨big,less,div⟩|⟨big,dv,bad⟩
    · exact Nat.not_prime_of_dvd_of_lt div big less yp
    rw [←id] at dv bad
    have npos : N≠0 := by intro e; rw [e] at sq; exact not_squarefree_zero sq
    have pd := Nat.minFac_dvd d
    have pp := Nat.minFac_prime (by omega : d≠1)
    have data := eligible d.minFac (Nat.mem_primeFactors.mpr ⟨pp,pd.trans dv,npos⟩)
    rcases bad with bad|bad|bad
    · have all (r : ℕ) (hr:r∈d.primeFactors) : r≡1 [MOD 24] := by
        obtain ⟨pr,rd,_⟩ := Nat.mem_primeFactors.mp hr
        exact (eligible r (Nat.mem_primeFactors.mpr ⟨pr,rd.trans dv,npos⟩)).1
      have res := Nat.ModEq.prod_one all
      rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd dv sq)] at res
      exact bad res
    · have le := Nat.pow_le_pow_left (Nat.minFac_le (by omega : 0<d)) 3
      omega
    · have unit := sq d bad
      have one := Nat.isUnit_iff.mp unit
      omega
  have survivors_cover {y : ℕ} (admissible : ∀d:ℕ,¬obstruction y d)
      (data : List ℕ) (start i : ℕ) (cap : i<data.length) (ig : y=start+2*i) :
      y∈survivors start data := by
    induction data generalizing start i with
    | nil => simp at cap
    | cons d ds ih =>
      cases i with
      | zero =>
        have eq : y=start := by omega
        subst start
        simp [survivors,admissible d]
      | succ i =>
        have tail := ih (start+2) i (by simpa using cap) (by omega)
        change y∈(@ite _ (obstruction start d) (decidableObstruction start d) (survivors (start+2) ds) (start::survivors (start+2) ds))
        split
        · exact tail
        · exact List.mem_cons_of_mem _ tail
  have noWitness {n y : ℕ} (B : Branch n y) (hi : y<17000000) :
      ∀ d : ℕ, ¬obstruction y d := by
    let N := (y^4+1)/2
    obtain ⟨shape,all⟩ := Components.quarticComponent B.1 B.2.2.2.2.2.1 B.2.2.2.2.2.2.2 B.2.2.2.2.2.2.1 B.2.1 B.2.2.1 B.2.2.2.1 hi B.2.2.2.2.1
    have sq : Squarefree N := by
      rcases shape with pr|⟨p,q,pp,qp,ne,eq⟩
      · exact pr.squarefree
      · change (y^4+1)/2=p*q at eq
        change Squarefree ((y^4+1)/2)
        rw [eq]
        exact (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne.ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
    intro d
    exact neverObstructed B.2.1 (N:=N) rfl sq all
  have sourceFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1) : Source n q 1 :=
    single B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2)
  have smallFromShift {n y p d q : ℕ} (B : Branch n y) (pr : q.Prime) (src : Source n p d)
      (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ q.Coprime 2 ∧ q∣p^d+1 ∧ q<49468 ∧
        q∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ)) : False :=
    short B pr h.1 h.2.1 h.2.2.1 (force B src h.2.2.2.1 h.2.2.2.2.1) h.2.2.2.2.2.1 h.2.2.2.2.2.2
  have repeatedSource {n y p t d q : ℕ} (B : Branch n y) (sp : Source n p d) (st : Source n t 1)
      (pr : q.Prime) (h : q≠2 ∧ q≠65537 ∧ q≠y ∧ (q^2).Coprime 2 ∧ t≠2 ∧ t≠65537 ∧ t≠y ∧
        p≠t ∧ q∣p^d+1 ∧ q∣1+t) : False := by
    obtain ⟨q2,qz,qy,co,t2,tz,ty,ne,dp,dt⟩:=h
    exact duplicate B sp st pr q2 qz qy co t2 tz ty ne dp dt
  have candidatesInSpan {n y : ℕ} (B : Branch n y) (start stop : ℕ) (data kept : List ℕ)
      (size : 2<start ∧ stop≤17000000 ∧ start%2=1 ∧ stop=start+2*data.length)
      (checked : survivors start data=kept) (low : start≤y) (high : y<stop) : y∈kept := by
    obtain ⟨large,cap,parity,len⟩ := size
    have admissible := noWitness B (high.trans_le cap)
    have odd := B.2.1.eq_two_or_odd.resolve_left (ne_of_gt (large.trans_le low))
    let i := (y-start)/2
    have bound : i<data.length := by dsimp [i]; clear * - low high len; omega
    have eq : y=start+2*i := by dsimp [i]; clear * - low odd parity; omega
    rw [←checked]
    exact survivors_cover admissible data start i bound eq
  have remove65423 {n : ℕ} (B : Branch n 65423) : False := by
    have s9159923030388503521 : Source n 9159923030388503521 1 := sourceFromShift B (primes14 9159923030388503521 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes0 43 (by decide)) s9159923030388503521 (by decide)

  have remove65447 {n : ℕ} (B : Branch n 65447) : False := by
    have s9173371459937808241 : Source n 9173371459937808241 1 := sourceFromShift B (primes14 9173371459937808241 (by decide)) (start B) (by decide)
    have s223 : Source n 223 1 := (single B) (primes0 223 (by decide)) (by decide) (by decide) (by decide) (B.2.2.2.2.2.1 223 (by decide))
    exact repeatedSource B s9173371459937808241 s223 (primes0 7 (by decide)) (by decide)

  have remove65497 {n : ℕ} (B : Branch n 65497) : False := by
    have s9201436578833213041 : Source n 9201436578833213041 1 := sourceFromShift B (primes14 9201436578833213041 (by decide)) (start B) (by decide)
    exact smallFromShift B (primes2 2389 (by decide)) s9201436578833213041 (by decide)

  have span65423 {n y : ℕ} (B : Branch n y) (low : 65423≤y) (high : y<65537) : False := by
    let data : List ℕ := [0,5,3,7,59,3,5,4177,3,31,7,3,0,4049,3,29,5,3,67,11,3,5,17,3,7,233,3,41,1217,3,11,5,3,43,79,3,5,0,3,17,31,3,13,109,3,7,5,3,4441,41,3,5,7,3,19,13,3]
    have hy := candidatesInSpan B 65423 _ data [65423,65447,65497] (by decide) (by decide) low high
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact remove65423 B
    · exact remove65447 B
    · exact remove65497 B

  have excludeRange65423to65537 {n y : ℕ} (B : Branch n y) (low : 65423≤y) (high : y<65537) : False := by
    exact span65423 B low high
  exact excludeRange65423to65537 ⟨hn,yp,yd,ylo,phase,known,simple,gap⟩ floor cap

theorem excludeCertifiedRange {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (yp : y.Prime) (yd : y∣n) (ylo : 40422<y) (phase : n.factorization y%8=4)
    (known : ∀r∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),r∣n)
    (simple : ∀q:ℕ,q.Prime → q≠2 → q≠65537 → q≠y → ¬q^2∣n)
    (gap : ∀q:ℕ,q.Prime → q≠2 → q∣n → ¬q^2∣n → q<49468 → q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (floor : 40423≤y) (cap : y<65537) : False := by
  by_cases h0 : y<45423
  · exact excludeCertifiedRange40423 hn yp yd ylo phase known simple gap floor h0
  by_cases h1 : y<50423
  · exact excludeCertifiedRange45423 hn yp yd ylo phase known simple gap (Nat.le_of_not_lt h0) h1
  by_cases h2 : y<55423
  · exact excludeCertifiedRange50423 hn yp yd ylo phase known simple gap (Nat.le_of_not_lt h1) h2
  by_cases h3 : y<60423
  · exact excludeCertifiedRange55423 hn yp yd ylo phase known simple gap (Nat.le_of_not_lt h2) h3
  by_cases h4 : y<65423
  · exact excludeCertifiedRange60423 hn yp yd ylo phase known simple gap (Nat.le_of_not_lt h3) h4
  exact excludeCertifiedRange65423 hn yp yd ylo phase known simple gap (Nat.le_of_not_lt h4) cap


end Certificates

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬ d ∣ padicValNat 2 n / 16) →
    (∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ))) ≤ 5001/5000 / (1 + 5/(65537:ℚ)) →
    ∀ y ∈ S, y ≠ 65537 → S = {65537,y} →
    40423 ≤ y → y < 17000000 → (y % 3 = 2 → y < 8500000) →
    n.factorization y % 8 = 4 → 65537 < y → y ∉ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) →
    (350000 ≤ y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ), p+1=m*y) →
    (let N := (y^4+1)/2
     (N.Prime ∨ ∃p q : ℕ,p.Prime ∧ q.Prime ∧ p<q ∧ N=p*q) ∧
       ∀q∈N.primeFactors,q%24=1 ∧ N<q^3) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬ d ∣ padicValNat 2 n / 16) →
    (∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ))) ≤ 5001/5000 / (1 + 5/(65537:ℚ)) →
    ∀ y ∈ S, y ≠ 65537 → S = {65537,y} →
    40423 ≤ y → y < 17000000 → (y % 3 = 2 → y < 8500000) →
    8 ∣ n.factorization y → y ∉ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) →
    (350000 ≤ y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ), p+1=m*y) →
    (∃j t : ℕ, y^(n.factorization y)+1=2*(65537^(2*j)*t) ∧ ¬65537∣t ∧ Squarefree t ∧
      ∀q∈t.primeFactors,q%48=1) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
    h3967 h48 hthin hge h8191 h7933 h19423 hgap hm4 hpow he oddcof budget y hy yz pair
    ylo yhi yres four except dyadic
  have yp := (hS y).mp hy
  have yd := (dvd_pow_self y (by decide : 2≠0)).trans yp.2.2
  have simple (r : ℕ) (pr : r.Prime) (r2 : r≠2) (rz : r≠65537) (ry : r≠y) : ¬r^2∣n := by
    intro sq
    have mem := (hS r).mpr ⟨pr,r2,sq⟩
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at mem
    exact mem.elim rz ry
  by_cases phase : n.factorization y%8=4
  · have known : ∀t∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),t∣n := by
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have gap (q : ℕ) (pr : q.Prime) (q2 : q≠2) (dn : q∣n) (sq : ¬q^2∣n) (lo : q<49468) :
        q∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using (hgap q pr dn sq lo).resolve_left q2
    have gt : 65537<y := by
      by_contra! le
      exact Certificates.excludeCertifiedRange hn yp.1 yd ylo phase known simple gap ylo (lt_of_le_of_ne le yz)
    have reduced := Components.quarticComponent hn known gap simple yp.1 yd ylo yhi phase
    exact (hA n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
      h3967 h48 hthin hge h8191 h7933 h19423 hgap hm4 hpow he oddcof budget y hy yz pair
      ylo yhi yres phase gt except dyadic reduced).trans (le_max_left _ _)
  · have eight : 8∣n.factorization y := by clear * - four phase; omega
    have reduced := Components.eighthPowerComponent hn h5 simple yp.1 yd ylo eight
    exact (hB n hn hns S hS hadm hweight h4 h3 h5 h7 h19 hres h16 hnot32 h31 h223 h607
      h3967 h48 hthin hge h8191 h7933 h19423 hgap hm4 hpow he oddcof budget y hy yz pair
      ylo yhi yres eight except dyadic reduced).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
