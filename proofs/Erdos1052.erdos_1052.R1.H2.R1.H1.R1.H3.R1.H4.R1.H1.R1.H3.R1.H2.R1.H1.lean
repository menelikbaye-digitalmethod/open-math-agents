import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# Three-component bounds for the repeated supplier of five

The unitary product identity and the odd quotient congruence are due to
@adammcarter. The starting five-adic tower is the one in @CataP97's
reduction #46397. @Pixelstorm44 previously used the Aurifeuillean split
to detect primes modulo three. Here the two halves are tested modulo five
and counted together with the odd-multiplicity primes from the other two
components. The proof of the five-component witness uses quadratic reciprocity.
-/

namespace FivePhase

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

private theorem source {n p r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (pr : r.Prime) (odd : r ≠ 2) (dv : r ∣ p^n.factorization p+1) :
    r ∈ n.primeFactors := by
  have hn : r ∣ 2*n := by
    rw [← prod_eq_two_mul perfect]
    exact (show r ∣ 1+p^n.factorization p by simpa [Nat.add_comm] using dv).trans
      (dvd_prod_of_mem (fun z => 1+z^n.factorization z) hp)
  exact Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp hn).resolve_left
    (fun hd => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hd)),perfect.2.ne'⟩

private def squareMod (r : ℕ) : ℕ → ℕ
  | 0 => 5 % r
  | s+1 => let a := squareMod r s; (a*a)%r

private theorem squareMod_spec (r s : ℕ) : (squareMod r s : ZMod r) = 5^(2^s) := by
  induction s with
  | zero => simp [squareMod]
  | succ s ih => simp only [squareMod, ZMod.natCast_mod, Nat.cast_mul,ih,pow_succ 2 s,pow_mul,pow_two]

private theorem test {r s : ℕ} (check : (squareMod r s + 1) % r = 0) : (5 : ZMod r)^(2^s) = -1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero check)
  rw [Nat.cast_add_one, squareMod_spec] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem eval_dvd {r s e : ℕ} (ep : e ≠ 0) (phase : e.factorization 2 = s)
    (cert : (5 : ZMod r)^(2^s) = -1) : r ∣ 5^e+1 := by
  let u := e / (2^s)
  have repr : 2^s*u=e := by
    dsimp [u]; rw [← phase]; exact Nat.ordProj_mul_ordCompl_eq_self e 2
  have odd : Odd u := by
    dsimp [u]; rw [← phase]
    exact Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_ordCompl Nat.prime_two ep h.two_dvd)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast; rw [← repr, pow_mul,cert,odd.neg_one_pow]; simp

private theorem force {n r s : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∈ n.primeFactors) (phase : (n.factorization 5).factorization 2 = s)
    (pr : r.Prime) (odd : r ≠ 2) (cert : (5 : ZMod r)^(2^s) = -1) : r ∈ n.primeFactors := by
  have ep := (Nat.prime_of_mem_primeFactors h5).factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors h5)
  exact source perfect h5 pr odd (eval_dvd ep.ne' phase cert)

private theorem in_square {n r : ℕ} (hn : r ∈ n.primeFactors)
    (parity : n.factorization r % 2 = 0) : r^2 ∣ n := by
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hn
  exact (pr.pow_dvd_iff_le_factorization nz).mpr (by have := pr.factorization_pos_of_dvd nz dv; omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem forced_repeat_six {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∈ n.primeFactors)
    (parity : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (phase : (n.factorization 5).factorization 2 ∈ ({3,7,9,11,15,19} : Finset ℕ)) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r % 3 = 2 ∧ (r % 5 = 2 ∨ r % 5 = 3) ∧ r^2 ∣ n := by
  have row (s r : ℕ) (hs : (n.factorization 5).factorization 2 = s) (pr : r.Prime)
      (r2 : r ≠ 2) (r3 : r%3=2) (r5 : r%5=2 ∨ r%5=3) (cert : (5 : ZMod r)^(2^s) = -1) :
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r % 3 = 2 ∧ (r % 5 = 2 ∨ r % 5 = 3) ∧ r^2 ∣ n := by
    have hr := force perfect h5 hs pr r2 cert
    exact ⟨r,hr,r2,r3,r5,in_square hr (parity _ hr r3)⟩
  simp only [mem_insert,mem_singleton] at phase
  rcases phase with h|h|h|h|h|h
  · exact row 3 17 h (by norm_num) (by decide) (by decide) (by decide) (test (by decide +kernel))
  · exact row 7 257 h (by norm_num) (by decide) (by decide) (by decide) (test (by decide +kernel))
  · exact row 9 19457 h (by norm_num) (by decide) (by decide) (by decide) (test (by decide +kernel))
  · exact row 11 1503233 h (by norm_num) (by decide) (by decide) (by decide) (test (by decide +kernel))
  · exact row 15 65537 h (by norm_num) (by decide) (by decide) (by decide) (test (by decide +kernel))
  · exact row 19 7340033 h (by norm_num) (by decide) (by decide) (by decide) (test (by decide +kernel))

end FivePhase

namespace RepeatedModThree

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod prod_eq_two_mul)

private def Nonresidue (x : ℕ) : Prop := x % 5 = 2 ∨ x % 5 = 3

private theorem nr_mul {a b : ℕ} (h : Nonresidue (a*b)) :
    Nonresidue a ∨ Nonresidue b := by
  unfold Nonresidue at *
  rw [Nat.mul_mod] at h
  have table : ∀ x y : Fin 5, (x.val*y.val)%5=2 ∨ (x.val*y.val)%5=3 →
      (x.val=2 ∨ x.val=3) ∨ (y.val=2 ∨ y.val=3) := by decide
  exact table ⟨a%5, Nat.mod_lt _ (by decide)⟩ ⟨b%5, Nat.mod_lt _ (by decide)⟩ h

private theorem nr_pow {p k : ℕ} (h : Nonresidue (p^k)) : Nonresidue p ∧ Odd k := by
  constructor
  · induction k with
    | zero => norm_num [Nonresidue] at h
    | succ k ih =>
      rw [pow_succ] at h
      exact (nr_mul h).elim ih id
  · by_contra ho
    obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp ho
    rw [ht, pow_add] at h
    unfold Nonresidue at h
    rw [Nat.mul_mod] at h
    have table : ∀ x : Fin 5, ¬ ((x.val*x.val)%5 = 2 ∨ (x.val*x.val)%5=3) := by decide
    exact table ⟨p^t%5,Nat.mod_lt _ (by decide)⟩ h

private theorem nr_prod {ι : Type*} {S : Finset ι} {f : ι → ℕ}
    (h : Nonresidue (∏ x ∈ S, f x)) : ∃ x ∈ S, Nonresidue (f x) := by
  classical
  induction S using Finset.induction with
  | empty => simp [Nonresidue] at h
  | insert a S ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases nr_mul h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨x, hx, h⟩ := ih h
      exact ⟨x, by simp [hx], h⟩

private theorem nr_prime {m : ℕ} (h : Nonresidue m) :
    ∃ r ∈ m.primeFactors, Nonresidue r ∧ Odd (m.factorization r) := by
  have hm : m ≠ 0 := by rintro rfl; norm_num [Nonresidue] at h
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hm] at h
  obtain ⟨r,hr,H⟩ := nr_prod h
  exact ⟨r, hr, nr_pow H⟩

private theorem factor_two_odd {k m : ℕ} (h : Odd m) : (2^k*m).factorization 2 = k := by
  have hm : m ≠ 0 := by rintro rfl; simp at h
  have hnd : ¬ 2 ∣ m := by have := h.not_two_dvd_nat; exact this
  rw [Nat.factorization_mul (by positivity) hm, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, Nat.add_zero]
  simp [Nat.factorization_pow, Nat.prime_two.factorization_self]

private theorem no_larger {r a b k l u v : ℕ} {x : ZMod r} (hne : (-1 : ZMod r) ≠ 1)
    (ha : x^a = -1) (hb : x^b = -1) (aa : a=2^k*u) (bb : b=2^l*v) (hu : Odd u) : ¬ k<l := by
  intro lt
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ l by omega)
  have eq : b*u = a*(2*(2^d*v)) := by rw [aa,bb,hd,pow_add,pow_succ]; ring
  have e : (-1 : ZMod r) = 1 := calc
    _ = (x^b)^u := by rw [hb,hu.neg_one_pow]
    _ = (x^a)^(2*(2^d*v)) := by rw [← pow_mul, ← pow_mul, eq]
    _ = 1 := by rw [ha, pow_mul]; simp
  exact hne e

private theorem same_phase {r a b : ℕ} {x : ZMod r} (hne : (-1 : ZMod r) ≠ 1)
    (ha : x^a = -1) (hb : x^b = -1) (az : a ≠ 0) (bz : b ≠ 0) :
    a.factorization 2 = b.factorization 2 := by
  obtain ⟨k,u,hu,aa⟩ := Nat.exists_eq_two_pow_mul_odd az
  obtain ⟨l,v,hv,bb⟩ := Nat.exists_eq_two_pow_mul_odd bz
  have h₁ := no_larger hne ha hb aa bb hu
  have h₂ := no_larger hne hb ha bb aa hv
  rw [aa, bb, factor_two_odd hu, factor_two_odd hv]
  omega

/-- A prime occurring oddly in the whole component with the exact dyadic signature. -/
private theorem five_witness {e : ℕ} (ep : 0<e) : ∃ r ∈ (5^e+1).primeFactors,
    r ≠ 2 ∧ (r%5=2 ∨ r%5=3) ∧ Odd ((5^e+1).factorization r) ∧
    (r-1).factorization 2 = e.factorization 2 + 1 := by
  let w := (5^e+1)/2
  have mod4 : 5^e % 4 = 1 := by
    have H : 5 ≡ 1 [MOD 4] := by decide
    simpa [Nat.ModEq] using H.pow e
  have mod5 : 5^e % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 ep.ne')
  have decomp : 5^e+1=2*w := by dsimp [w]; omega
  have wo : w%2=1 := by dsimp [w]; omega
  have wr : w%5=3 := by omega
  obtain ⟨r,hr,res,odd⟩ := nr_prime (show Nonresidue w from Or.inr wr)
  obtain ⟨prime,div,wn⟩ := Nat.mem_primeFactors.mp hr
  have r2 : r≠2 := by rintro rfl; omega
  have rn : ¬ r ∣ 2 := fun h => r2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have dvd : r∣5^e+1 := decomp ▸ div.trans (dvd_mul_left _ _)
  let : Fact r.Prime := ⟨prime⟩
  let : Fact (2<r) := ⟨by have := prime.two_le; omega⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have powm : (5 : ZMod r)^e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
    push_cast at h; exact eq_neg_of_add_eq_zero_left h
  have qr := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (by decide) r2
  have sym : legendreSym 5 (r : ℤ) = -1 := by
    rw [legendreSym.mod 5]
    change legendreSym 5 ((r:ℤ)%5) = -1
    rcases res with h | h
    · have hh : (r:ℤ)%5=2 := by exact_mod_cast h
      rw [hh,legendreSym.eq_neg_one_iff]; change ¬∃ y : ZMod 5, _ = y*y; decide +kernel
    · have hh : (r:ℤ)%5=3 := by exact_mod_cast h
      rw [hh,legendreSym.eq_neg_one_iff]; change ¬∃ y : ZMod 5, _ = y*y; decide +kernel
  change legendreSym r 5 = legendreSym 5 (r : ℤ) at qr
  have eu := legendreSym.eq_pow r 5
  rw [qr,sym] at eu
  have powh : (5 : ZMod r)^(r/2) = -1 := by simpa using eu.symm
  have same := same_phase ZMod.neg_one_ne_one powm powh ep.ne' (by have := prime.two_le; omega)
  have ro := prime.odd_of_ne_two r2
  have split : r-1 = 2*(r/2) := by obtain ⟨j,hj⟩ := ro; omega
  refine ⟨r,Nat.mem_primeFactors.mpr ⟨prime,dvd,by positivity⟩,r2,res,?_,?_⟩
  · simpa [decomp,Nat.factorization_mul (by decide : (2:ℕ)≠0) wn, Nat.factorization_eq_zero_of_not_dvd rn] using odd
  · rw [split,Nat.factorization_mul (by decide) (by have := prime.two_le; omega), Finsupp.add_apply, ← same]
    simp [Nat.prime_two.factorization_self, Nat.add_comm]

private theorem signed_pow {x r k : ℕ} (h : Odd k) :
    (-(x : ZMod r)) ^ k = 1 ↔ r ∣ x^k+1 := by
  rw [h.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

/-- A prime-power layer measured by the quadratic character modulo five.
The prime has odd multiplicity in the layer and an exact order at its index. -/
private theorem layer {x p : ℕ} (hx5 : 5 ∣ x+1) (hp : p.Prime) (hodd : Odd p)
    (hres : Nonresidue p) (hcop : ¬ p ∣ x+1) (i : ℕ) :
    let L := x^(p^i)+1
    let H := x^(p^(i+1))+1
    ∃ r ∈ (H/L).primeFactors, Nonresidue r ∧ Odd ((H/L).factorization r) ∧
      orderOf (-(x : ZMod r)) = p^(i+1) ∧ r ∣ H ∧ ¬ r ∣ L := by
  let u := x ^ (p^i)
  obtain ⟨C, hC, hmod⟩ := exists_quot_mod (z := u) hodd
  have factor : x^(p^(i+1))+1 = (u+1)*C := by
    simpa only [pow_succ p i, pow_mul, u, Nat.add_comm 1] using hC
  have quotient : (x^(p^(i+1))+1)/(u+1) = C := by
    rw [factor, Nat.mul_div_cancel_left _ (Nat.succ_pos u)]
  have small : 5 ∣ u+1 := hx5.trans (by
    simpa [u] using (hodd.pow (n:=i)).nat_add_dvd_pow_add_pow x 1)
  have C5 : C ≡ p [MOD 5] := Nat.ModEq.of_dvd small hmod
  have signC : Nonresidue C := by simpa [Nonresidue, show C%5 = p%5 from C5] using hres
  obtain ⟨r,hr,hs,hm⟩ := nr_prime signC
  have prime := Nat.prime_of_mem_primeFactors hr
  have rd := Nat.dvd_of_mem_primeFactors hr
  have fresh : ¬ r ∣ u+1 := by
    intro old
    have eqr : C ≡ p [MOD r] := Nat.ModEq.of_dvd old hmod
    have rp : r ∣ p := Nat.dvd_of_mod_eq_zero ((show p%r=C%r from eqr.symm).trans (Nat.mod_eq_zero_of_dvd rd))
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime hp).mp rp
    let : Fact r.Prime := ⟨prime⟩
    have Z := (ZMod.natCast_eq_zero_iff (x^(r^i)+1) r).2 old
    push_cast at Z
    rw [ZMod.pow_card_pow] at Z
    exact hcop ((ZMod.natCast_eq_zero_iff (x+1) r).1 (by push_cast; exact Z))
  have divides : r ∣ x^(p^(i+1))+1 := factor ▸ rd.mul_left _
  let : Fact p.Prime := ⟨hp⟩
  have order := orderOf_eq_prime_pow (mt (signed_pow hodd.pow).mp fresh)
      ((signed_pow hodd.pow).mpr divides)
  dsimp only
  change ∃ r ∈ ((x^(p^(i+1))+1)/(u+1)).primeFactors, _
  rw [quotient]
  exact ⟨r,hr,hs,hm,order,divides,fresh⟩




private theorem keep_valuation {u m r : ℕ} (hm : Odd m) (hr : r ∣ u+1) (hn : ¬ r ∣ m) :
    (u^m+1).factorization r = (u+1).factorization r := by
  obtain ⟨D, eq, rem⟩ := exists_quot_mod (z:=u) hm
  have D0 : D ≠ 0 := by rintro rfl; simp at eq
  have rd : ¬ r ∣ D := by
    intro hd
    have cong : D ≡ m [MOD r] := Nat.ModEq.of_dvd hr rem
    exact hn (Nat.dvd_of_mod_eq_zero ((show m%r=D%r from cong.symm).trans (Nat.mod_eq_zero_of_dvd hd)))
  rw [Nat.add_comm _ 1, eq, Nat.factorization_mul (by omega) D0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd rd, Nat.add_zero]

/-- For every prime-power level in the exponent, the character modulo five detects
a primitive prime with odd valuation in the *whole* unitary component. -/
theorem supplier_layer {n q p k h : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (five : 5 ∣ q+1) (hk : Odd k)
    (exponent : n.factorization q = k * p^h) (hp : p.Prime) (oddp : Odd p)
    (residue : p%5=2 ∨ p%5=3) (good : ¬ p ∣ q^k+1) {i : ℕ} (hi : i<h) :
    ∃ r ∈ n.primeFactors, (r%5=2 ∨ r%5=3) ∧
      Odd ((q^n.factorization q+1).factorization r) ∧
      orderOf (-(q^k : ℕ) : ZMod r) = p^(i+1) ∧ p^(i+1) ∣ r-1 := by
  let x := q^k
  let L := x^(p^i)+1
  let H := x^(p^(i+1))+1
  have x5 : 5 ∣ x+1 := five.trans (by simpa [x] using hk.nat_add_dvd_pow_add_pow q 1)
  obtain ⟨r,mem,sign,oddV,ord,high,low⟩ := layer x5 hp oddp residue good i
  have prime := Nat.prime_of_mem_primeFactors mem
  have rn : -(x : ZMod r) ≠ 0 := by
    intro hz
    have hpow := (signed_pow (x:=x) (r:=r) (oddp.pow (n:=i+1))).2 high
    rw [hz, zero_pow (pow_ne_zero _ hp.ne_zero)] at hpow
    let : Fact r.Prime := ⟨prime⟩
    exact zero_ne_one hpow
  let : Fact r.Prime := ⟨prime⟩
  have bound := ZMod.orderOf_dvd_card_sub_one rn
  rw [ord] at bound
  have p_le : p ≤ p^(i+1) := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hp.pos (show 1 ≤ i+1 by omega))
  have lower := Nat.le_of_dvd (show 0 < r-1 by have := prime.two_le; omega) bound
  have rp : r ≠ p := by omega
  have r2 : r ≠ 2 := by have := hp.two_le; omega
  have split : L ∣ H := by
    dsimp [H,L]; rw [pow_succ p i, pow_mul]
    simpa using oddp.nat_add_dvd_pow_add_pow (x^(p^i)) 1
  have Hv : Odd (H.factorization r) := by
    have eq := Nat.div_mul_cancel split
    have nz : H/L ≠ 0 := (Nat.mem_primeFactors.mp mem).2.2
    have lnz : L ≠ 0 := Nat.succ_ne_zero _
    have fe := congrArg (fun z : ℕ => z.factorization r) eq
    have lowL : ¬ r ∣ L := low
    simp only [Nat.factorization_mul nz lnz, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd lowL, Nat.add_zero] at fe
    rwa [← fe]
  let t := h-(i+1)
  have ht : i+1+t=h := by dsimp [t]; omega
  have finalPower : (x^(p^(i+1)))^(p^t) = q^n.factorization q := by
    rw [← pow_mul, ← pow_add, ht, exponent, pow_mul]
  have nd : ¬ r ∣ p^t := fun hr => rp ((Nat.prime_dvd_prime_iff_eq prime hp).mp (prime.dvd_of_dvd_pow hr))
  have V := keep_valuation (oddp.pow (n:=t)) high nd
  rw [finalPower] at V
  have rf : r ∣ q^n.factorization q+1 := by
    rw [← finalPower]
    exact high.trans (by simpa using (oddp.pow (n:=t)).nat_add_dvd_pow_add_pow (x^(p^(i+1))) 1)
  have twoN : r ∣ 2*n := by
    rw [← prod_eq_two_mul perfect]
    exact (show r ∣ 1+q^n.factorization q by simpa [Nat.add_comm] using rf).trans
      (Finset.dvd_prod_of_mem (fun s => 1+s^n.factorization s) hq)
  have inN := Nat.mem_primeFactors.mpr ⟨prime, (prime.dvd_mul.mp twoN).resolve_left
    (fun hr => r2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp hr)), perfect.2.ne'⟩
  exact ⟨r,inN,sign,V ▸ Hv,ord,bound⟩



/-- An even exponent at a prime detected with odd multiplicity in one component
requires a second source in the unitary product. -/
private theorem second_source {n q r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
    (oddV : Odd ((q^n.factorization q+1).factorization r)) (evenN : Even (n.factorization r)) :
    ∃ s ∈ n.primeFactors, s ≠ q ∧ r ∣ s^n.factorization s+1 := by
  classical
  let f (s : ℕ) := 1+s^n.factorization s
  let T := n.primeFactors.erase q
  have eq : f q * (∏ s ∈ T, f s) = 2*n :=
    (Finset.mul_prod_erase _ f hq).trans (prod_eq_two_mul perfect)
  have hprod : ∏ s ∈ T, f s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun s _ => by dsimp [f]; omega)
  have rd : r ∣ ∏ s ∈ T, f s := by
    by_contra bad
    have val := congrArg (fun z : ℕ => z.factorization r) eq
    have f0 : f q ≠ 0 := by dsimp [f]; omega
    have nd : ¬ r ∣ 2 := fun d => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)
    simp only [Nat.factorization_mul f0 hprod, Nat.factorization_mul (by decide : 2 ≠ 0) perfect.2.ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd bad, Nat.factorization_eq_zero_of_not_dvd nd,
      Nat.zero_add, Nat.add_zero] at val
    have both : Odd (n.factorization r) := val ▸ (show Odd ((f q).factorization r) by
      simpa [f, Nat.add_comm] using oddV)
    exact (Nat.not_even_iff_odd.mpr both) evenN
  obtain ⟨s,hs,d⟩ := (hr.prime.dvd_finsetProd_iff f).mp rd
  exact ⟨s,(Finset.mem_erase.mp hs).2,(Finset.mem_erase.mp hs).1,by simpa [f,Nat.add_comm] using d⟩

/-- Each factor of three in the supplier exponent consumes a different prime
in the classes 7 and 13 modulo 30. Its valuation in the supplier component
is odd. If its valuation in n is even, a different component must supply it.
The count also applies when the supplier exponent is coprime to five. -/
theorem ternary_supplier_count {n q j : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (res : q%30 = 19) (oddE : Odd (n.factorization q))
    (dj : 3^j ∣ n.factorization q) :
    j ≤ (n.primeFactors.filter fun r => (r%30=7 ∨ r%30=13) ∧
      Odd ((q^n.factorization q+1).factorization r) ∧
      (Even (n.factorization r) → ∃ s ∈ n.primeFactors, s ≠ q ∧ r ∣ s^n.factorization s+1)).card := by
  classical
  obtain ⟨k, eq⟩ := dj
  have hk := (Nat.odd_mul.mp (eq ▸ oddE)).2
  have good : ¬ 3 ∣ q^k+1 := by
    have qr : q ≡ 1 [MOD 3] := by change q%3=1; omega
    have v : q^k%3=1 := by change q^k ≡ 1 [MOD 3]; simpa only [one_pow] using qr.pow k
    omega
  let T := n.primeFactors.filter fun r => (r%30=7 ∨ r%30=13) ∧
      Odd ((q^n.factorization q+1).factorization r) ∧
      (Even (n.factorization r) → ∃ s ∈ n.primeFactors, s ≠ q ∧ r ∣ s^n.factorization s+1)
  let level (r : ℕ) := (orderOf (-(q^k : ℕ) : ZMod r)).factorization 3 - 1
  have cover : Finset.range j ⊆ T.image level := by
    intro i hi
    obtain ⟨r,hn,sign,oddV,ord,step⟩ := supplier_layer perfect hq (by omega) hk
      (eq.trans (Nat.mul_comm _ _)) Nat.prime_three (by decide) (by decide) good (Finset.mem_range.mp hi)
    have prime := Nat.prime_of_mem_primeFactors hn
    have three : 3 ∣ r-1 := (dvd_pow_self 3 (Nat.succ_ne_zero i)).trans step
    have rp := prime.two_le
    have rn : r ≠ 2 := by omega
    have oddr := prime.eq_two_or_odd.resolve_left rn
    have cls : r%30=7 ∨ r%30=13 := by omega
    refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hn, cls, oddV,
      second_source perfect hq prime rn oddV⟩, ?_⟩
    dsimp only [level]
    rw [ord, Nat.factorization_pow_self Nat.prime_three]
    omega
  simpa [T] using (Finset.card_le_card cover).trans (Finset.card_image_le (s:=T) (f:=level))


/-- Number of nonresidue primes forced by the two binary factors. -/
private def binaryCharge (a : ℕ) : ℕ :=
  if a%40=22 ∨ a%40=38 then 2 else if a%20=6 ∨ a%20=14 then 1 else 0

private def mark (m : ℕ) : ℕ :=
  if m%5=2 ∨ m%5=3 ∨ m%25=10 ∨ m%25=15 then 1 else 0

private theorem mark_congr {u v : ℕ} (h : u ≡ v [MOD 25]) : mark u = mark v := by
  have h5 : u ≡ v [MOD 5] := h.of_dvd (by decide)
  simp [mark, show u%25=v%25 from h, show u%5=v%5 from h5]

private theorem mark_le_card (m : ℕ) :
    mark m ≤ (m.primeFactors.filter fun r => r%5=2 ∨ r%5=3).card := by
  unfold mark
  split_ifs with h
  · have m0 : m ≠ 0 := by omega
    have witness (d : ℕ) (hd : d ∣ m) (hn : Nonresidue d) :
        1 ≤ (m.primeFactors.filter fun r => r%5=2 ∨ r%5=3).card := by
      obtain ⟨r,mem,sign,_⟩ := nr_prime hn
      have mem' := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,
        (Nat.dvd_of_mem_primeFactors mem).trans hd, m0⟩
      exact Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨mem',sign⟩⟩
    rcases h with h|h|h|h
    · exact witness m (dvd_refl _) (.inl h)
    · exact witness m (dvd_refl _) (.inr h)
    · exact witness (m/5) (Nat.div_dvd_of_dvd (by omega)) (.inl (by omega))
    · exact witness (m/5) (Nat.div_dvd_of_dvd (by omega)) (.inr (by omega))
  · omega

private theorem binary_count {a : ℕ} (a4 : a%4=2) :
    binaryCharge a ≤ ((2^a+1).primeFactors.filter fun r => r%5=2 ∨ r%5=3).card := by
  let k := a/4
  let x := 2^k
  let A := 2*x^2+1-2*x
  let B := 2*x^2+1+2*x
  have ae : a=4*k+2 := by dsimp [k]; omega
  have xpos : 1 ≤ x := Nat.one_le_pow _ _ (by decide)
  have Aeq : A+2*x=2*x^2+1 := by
    dsimp [A]
    exact Nat.sub_add_cancel (by nlinarith [Nat.mul_le_mul_left x xpos])
  have gap : B=A+4*x := by dsimp [B]; omega
  have split : A*B = 2^a+1 := by
    have dyad : 2^a=4*x^4 := by rw [ae, mul_comm 4 k, pow_add, pow_mul]; dsimp [x]; ring
    rw [dyad]; dsimp [B]
    nlinarith only [congrArg (fun t : ℕ => t*(2*x^2+1+2*x)) Aeq]
  let z := 2^(k%20)
  have cycle : x ≡ z [MOD 25] := by
    change 2^k ≡ 2^(k%20) [MOD 25]
    calc
      2^k = (2^20)^(k/20) * 2^(k%20) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≡ 1^(k/20)*2^(k%20) [MOD 25] := ((by decide : (2:ℕ)^20 ≡ 1 [MOD 25]).pow _).mul_right _
      _ = _ := by simp
  have lag : A ≡ 2*x^2+23*x+1 [MOD 25] := by
    have eq : A+25*x=2*x^2+23*x+1 := by omega
    rw [← eq]; simp [Nat.ModEq]
  have markA : mark A=mark (2*z^2+23*z+1) := mark_congr (lag.trans
    ((((Nat.ModEq.refl 2).mul (cycle.pow 2)).add ((Nat.ModEq.refl 23).mul cycle)).add_right 1))
  have markB : mark B=mark (2*z^2+1+2*z) := mark_congr
    ((((Nat.ModEq.refl 2).mul (cycle.pow 2)).add_right 1).add ((Nat.ModEq.refl 2).mul cycle))
  have period : binaryCharge a=binaryCharge (4*(k%20)+2) := by
    simp only [binaryCharge]
    have eq40 : a%40=(4*(k%20)+2)%40 := by omega
    have eq20 : a%20=(4*(k%20)+2)%20 := by omega
    rw [eq40,eq20]
  have table : ∀ t : Fin 20, binaryCharge (4*t.val+2) ≤
      mark (2*(2^t.val)^2+23*2^t.val+1) + mark (2*(2^t.val)^2+1+2*2^t.val) := by decide
  have marks : binaryCharge a ≤ mark A+mark B := by
    rw [markA,markB,period]; exact table ⟨k%20,Nat.mod_lt _ (by decide)⟩
  let U := A.primeFactors.filter fun r => r%5=2 ∨ r%5=3
  let V := B.primeFactors.filter fun r => r%5=2 ∨ r%5=3
  have dis : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro r hU hV
    have hA := (Finset.mem_filter.mp hU).1
    have hB := (Finset.mem_filter.mp hV).1
    have rp := Nat.prime_of_mem_primeFactors hA
    have rdA := Nat.dvd_of_mem_primeFactors hA
    have rdB := Nat.dvd_of_mem_primeFactors hB
    have diff : r ∣ 4*x := (Nat.dvd_add_right rdA).mp (gap ▸ rdB)
    have xpow : 4*x=2^(k+2) := by dsimp [x]; rw [pow_add]; ring
    rw [xpow] at diff
    obtain rfl := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow diff)
    have evenProd := rdA.trans (dvd_mul_right A B)
    rw [split] at evenProd
    have evenPow := dvd_pow_self 2 (by omega : a≠0)
    omega
  have sub : U ∪ V ⊆ ((2^a+1).primeFactors.filter fun r => r%5=2 ∨ r%5=3) := by
    intro r hr
    have lift {d : ℕ} (hm : r∈d.primeFactors.filter fun r => r%5=2 ∨ r%5=3) (hd : d ∣ 2^a+1) :
        r∈(2^a+1).primeFactors.filter fun r => r%5=2 ∨ r%5=3 := by
      obtain ⟨pf,sign⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pf,
        (Nat.dvd_of_mem_primeFactors pf).trans hd,Nat.succ_ne_zero _⟩,sign⟩
    rcases Finset.mem_union.mp hr with ha | hb
    · exact lift ha (split ▸ dvd_mul_right A B)
    · exact lift hb (split ▸ dvd_mul_left B A)
  calc
    binaryCharge a ≤ mark A+mark B := marks
    _ ≤ U.card+V.card := Nat.add_le_add (mark_le_card _) (mark_le_card _)
    _ = (U∪V).card := (Finset.card_union_of_disjoint dis).symm
    _ ≤ _ := Finset.card_le_card sub


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos dvd_of_dvd_two_mul cop2 dvd_two_mul_of_src)

private def targets (n : ℕ) := n.primeFactors.filter fun r => r≠2 ∧ (r%5=2 ∨ r%5=3)

private def row (n s : ℕ) := (targets n).filter fun r => r ∣ 1+s^n.factorization s

private theorem in_row {n s r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (hs : s∈n.primeFactors)
    (prime : r.Prime) (r2 : r≠2) (res : r%5=2 ∨ r%5=3) (rd : r ∣ s^n.factorization s+1) : r∈row n s := by
  have d : r ∣ 1+s^n.factorization s := by simpa [Nat.add_comm] using rd
  have rn := dvd_of_dvd_two_mul (cop2 prime r2) (dvd_two_mul_of_src perfect hs d)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,rn,perfect.2.ne'⟩,
    r2,res⟩,d⟩

private theorem incidence_budget {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (F : Finset ℕ) (sub : F ⊆ n.primeFactors) (size : F.card ≤ 3) :
    ∑ s ∈ F, (row n s).card ≤ ∑ r ∈ targets n, min 3 (n.factorization r) := by
  classical
  let C (s : ℕ) := 1+s^n.factorization s
  let E (s r : ℕ) : ℕ := if r ∣ C s then 1 else 0
  have count (s : ℕ) : (row n s).card = ∑ r ∈ targets n, E s r := Finset.card_filter _ _
  simp_rw [count]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r hr => le_min ?_ ?_
  · calc
      _ ≤ ∑ _s ∈ F, 1 := Finset.sum_le_sum fun s _ => by dsimp [E]; split <;> omega
      _ ≤ 3 := by simpa using size
  · have H := (Finset.mem_filter.mp hr)
    have rp := Nat.prime_of_mem_primeFactors H.1
    have val := congrArg (fun x : ℕ => x.factorization r) (prod_eq_two_mul perfect)
    have rn2 : ¬ r ∣ 2 := fun d => H.2.1 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)
    change (∏ s ∈ n.primeFactors, C s).factorization r = _ at val
    rw [Nat.factorization_prod_apply (fun s _ => by dsimp [C]; omega), Nat.factorization_mul (by decide) perfect.2.ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd rn2, Nat.zero_add] at val
    calc
      _ ≤ ∑ s ∈ F, (C s).factorization r := by
        refine Finset.sum_le_sum fun s _ => ?_
        dsimp only [E]
        split_ifs with d
        · exact rp.factorization_pos_of_dvd (by dsimp [C]; omega) d
        · omega
      _ ≤ ∑ s ∈ n.primeFactors, (C s).factorization r := Finset.sum_le_sum_of_subset sub
      _ = _ := val

/-- The three distinct components contribute to the same pool of nonsquare
primes modulo five. A base pays at most its valuation in n, and at most one
unit to each component, even when its valuation is arbitrarily large. -/
theorem combined_count {n q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (five : 5∈n.primeFactors) (hq : q∈n.primeFactors) (res : q%30=19)
    (oddE : Odd (n.factorization q)) (a4 : n.factorization 2%4=2) :
    (n.factorization q).factorization 3 + 1 + binaryCharge (n.factorization 2) ≤
      ∑ r ∈ targets n, min 3 (n.factorization r) := by
  let j := (n.factorization q).factorization 3
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect perfect,perfect.2.ne'⟩
  have bin : binaryCharge (n.factorization 2) ≤ (row n 2).card := by
    apply (binary_count a4).trans (Finset.card_le_card ?_)
    intro r hr
    obtain ⟨mem,sign⟩ := Finset.mem_filter.mp hr
    have rd := Nat.dvd_of_mem_primeFactors mem
    have r2 : r ≠ 2 := by
      rintro rfl
      have d := dvd_pow_self 2 (by omega : n.factorization 2≠0)
      omega
    exact in_row perfect two (Nat.prime_of_mem_primeFactors mem) r2 sign rd
  obtain ⟨r,rm,r2,rs,_,_⟩ := five_witness (fact_pos five)
  have fiveRow : 1 ≤ (row n 5).card := Finset.card_pos.mpr ⟨r,in_row perfect five
    (Nat.prime_of_mem_primeFactors rm) r2 rs (Nat.dvd_of_mem_primeFactors rm)⟩
  have qrow : j ≤ (row n q).card := by
    have d := Nat.ordProj_dvd (n.factorization q) 3
    apply (ternary_supplier_count perfect hq res oddE d).trans (Finset.card_le_card ?_)
    intro r hr
    obtain ⟨mem,sign,oddV,_⟩ := Finset.mem_filter.mp hr
    have nonzero := Odd.pos oddV
    have rd : r ∣ q^n.factorization q+1 := Nat.dvd_of_factorization_pos nonzero.ne'
    exact in_row perfect hq (Nat.prime_of_mem_primeFactors mem) (by omega) (by omega) rd
  let F : Finset ℕ := {2,5,q}
  have q2 : q≠2 := by omega
  have q5 : q≠5 := by omega
  have sub : F ⊆ n.primeFactors := by
    intro s hs
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl <;> assumption
  have bound := incidence_budget perfect F sub (by simp [F,Ne.symm q2,Ne.symm q5])
  simp [F,Finset.sum_insert,Ne.symm q2,Ne.symm q5] at bound
  omega

/-- The five and binary claims are unconditional in the assigned branch.
The ternary claim also applies when five does not divide the supplier exponent. -/
theorem proved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n q perfect five hq res oddE a4 parity
  refine ⟨combined_count perfect five hq res oddE a4,
    fun j dj => ternary_supplier_count perfect hq res oddE dj, ?_,
    FivePhase.forced_repeat_six perfect five parity⟩
  obtain ⟨r,mem,r2,sign,oddV,phase⟩ := five_witness (fact_pos five)
  have prime := Nat.prime_of_mem_primeFactors mem
  have rd := Nat.dvd_of_mem_primeFactors mem
  have rowMem := in_row perfect five prime r2 sign rd
  have inN := (Finset.mem_filter.mp (Finset.mem_filter.mp rowMem).1).1
  exact ⟨r,inN,r2,sign,oddV,phase,second_source perfect five prime r2 oddV⟩

end RepeatedModThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  exact RepeatedModThree.proved
