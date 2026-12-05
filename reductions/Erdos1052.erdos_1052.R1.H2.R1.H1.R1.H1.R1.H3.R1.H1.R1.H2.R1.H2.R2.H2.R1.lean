import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
This reduction uses the squarefree cyclotomic order partition developed in the
repository by @VestigeClub, including the odd-index product of @jacklarmer
and exponent-divisibility arguments extending @IBaklanov. The parent
reduction of @RubberDuckDebug316 supplies the unitary component identity
and the uniqueness argument for a simple prime's supplier.

Here the two forced primes 17 and 41 reserve three factors of 3. This
bounds the number of non-base orders with a pair of inert seed primes by
380. In the other orders a prime of residue one has a successor outside
both seeds. Pointwise bounds on these prime-power heights suffice after
a separate bound on their prime indices.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H2
-- Credit: @davidiach

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H2_R1

namespace FermatSeed

theorem modThreeFactor (M : ℕ) (hM : M % 3 = 2) : ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p % 3 = 2 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hp : M.Prime
    · exact ⟨M,hp,dvd_rfl,hM⟩
    obtain ⟨a, ha, ha2, haM⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    obtain ⟨b, rfl⟩ := ha
    have hb : 1 < b := by nlinarith
    have hbM : b < a*b := by nlinarith
    have tab : ∀ x y : Fin 3, (x.val*y.val)%3=2 → x.val=2 ∨ y.val=2 := by decide
    have hres : (a%3 * (b%3))%3=2 := by rwa [← Nat.mul_mod]
    rcases tab ⟨a%3,by omega⟩ ⟨b%3,by omega⟩ hres with e | e
    · obtain ⟨p,pr,hd,pm⟩ := ih a haM e
      exact ⟨p,pr,hd.trans (dvd_mul_right _ _),pm⟩
    · obtain ⟨p,pr,hd,pm⟩ := ih b hbM e
      exact ⟨p,pr,hd.trans (dvd_mul_left _ _),pm⟩

/-- An inert prime occurring once in a cofactor that is one modulo three
has a different inert prime companion. -/
theorem companion {M p : ℕ} (hm : M%3=1) (pm : p%3=2) (hp : p∣M) (once : ¬p^2∣M) :
    ∃ q : ℕ, q.Prime ∧ q∣M ∧ q%3=2 ∧ q≠p := by
  obtain ⟨v,rfl⟩ := hp
  have mod := Nat.mul_mod p v 3
  rw [pm] at mod
  have v2 : v%3 = 2 := by omega
  obtain ⟨q,pr,hd,qm⟩ := modThreeFactor v v2
  refine ⟨q,pr,hd.trans (dvd_mul_left _ _),qm,?_⟩
  rintro rfl
  exact once (by simpa [pow_two] using Nat.mul_dvd_mul_left q hd)

end FermatSeed

namespace MiddleFinite

open Finset

/-- A set of indices with two distinct representatives of each exact order
uses at least twice as many primes as indices. -/
theorem twinCount {D U : Finset ℕ} {tag : ℕ → ℕ}
    (pair : ∀ d ∈ D, ∃ p ∈ U, ∃ q ∈ U, p≠q ∧ tag p=d ∧ tag q=d) :
    2*D.card ≤ U.card := by
  classical
  have per (d : ℕ) (hd : d∈D) : 2≤(U.filter (fun p => tag p=d)).card := by
    obtain ⟨p,pu,q,qu,ne,pe,qe⟩ := pair d hd
    have sub : ({p,q} : Finset ℕ) ⊆ U.filter (fun z => tag z=d) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_filter.mpr ⟨pu,pe⟩
      · have eq := Finset.mem_singleton.mp hz
        exact eq ▸ Finset.mem_filter.mpr ⟨qu,qe⟩
    exact (show ({p,q} : Finset ℕ).card=2 from Finset.card_pair ne) ▸ Finset.card_le_card sub
  calc 2*D.card = ∑ _d∈D, 2 := by simp [Nat.mul_comm]
       _ ≤ ∑ d∈D, (U.filter (fun p => tag p=d)).card := Finset.sum_le_sum per
       _ ≤ U.card := by
         calc _ = (D.biUnion (fun d => U.filter (fun p => tag p=d))).card := by
                   symm
                   apply Finset.card_biUnion
                   intro i _ j _ ne
                   apply Finset.disjoint_left.mpr
                   intro p hp hq
                   exact ne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
              _ ≤ U.card := Finset.card_le_card (by
                intro q h
                obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp h
                exact (Finset.mem_filter.mp hd).1)

theorem heightBound {w r K : ℕ} (rp : r.Prime) (wp : w≠0)
    (G B : ℕ → Prop)
    (classes : ∀ d : ℕ, d∣w → 1<d → G d ∨ B d)
    (good : ∀ e : ℕ, r^e∣w → G (r^e) → e≤K)
    (budget : ∀ D : Finset ℕ, (∀ d∈D,B d) → D.card≤380) :
    w.factorization r ≤ K+380 := by
  classical
  by_contra! high
  let f : ℕ → ℕ := fun i => r^(K+1+i)
  let D := (Finset.range 381).image f
  have inj : Function.Injective f := by
    intro i j eq
    have e := (Nat.pow_right_inj rp.one_lt).mp eq
    omega
  have size : D.card=381 := by
    dsimp only [D]
    rw [Finset.card_image_of_injective _ inj,Finset.card_range]
  have all (d : ℕ) (h : d∈D) : B d := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have hlt := Finset.mem_range.mp hi
    have div : r^(K+1+i)∣w := (rp.pow_dvd_iff_le_factorization wp).mpr (by omega)
    have gt : 1<r^(K+1+i) := one_lt_pow₀ rp.one_lt (by omega)
    exact (classes (f i) div gt).resolve_left (fun hg => by have := good _ div hg; omega)
  have cap := budget D all
  omega

theorem boundedProduct {w R K : ℕ} (wpos : w≠0)
    (size : ∀ p : ℕ, p.Prime → p∣w → p≤R)
    (height : ∀ p : ℕ, p.Prime → p∣w → w.factorization p≤K) :
    w ≤ (R+1)^(K*(R+1)) := by
  classical
  have sub : w.primeFactors ⊆ Finset.range (R+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (size p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  have N := Finset.card_le_card sub
  rw [Finset.card_range] at N
  calc w = ∏ p∈w.primeFactors, p^w.factorization p := (Nat.prod_factorization_pow_eq_self wpos).symm
       _ ≤ ∏ _p∈w.primeFactors, (R+1)^K := by
         apply Finset.prod_le_prod'
         intro p hp
         have pp := Nat.prime_of_mem_primeFactors hp
         have pw := Nat.dvd_of_mem_primeFactors hp
         exact (Nat.pow_le_pow_left (Nat.le_succ_of_le (size p pp pw)) _).trans
           (Nat.pow_le_pow_right (by omega) (height p pp pw))
       _ = (R+1)^(K*w.primeFactors.card) := by rw [Finset.prod_const,←pow_mul]
       _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left K N)

end MiddleFinite

namespace MiddleLayers

open Polynomial Finset

-- The cyclotomic product and order lemmas adapt E11CompositeOffset and
-- PrimitiveExponentIndices in the earlier open-math-agents reduction.
private theorem root_of_dvd {q M r : ℕ} (rd : r∣((cyclotomic M ℤ).eval (q:ℤ)).natAbs) :
    (cyclotomic M (ZMod r)).IsRoot (q:ZMod r) := by
  have zero : (((cyclotomic M ℤ).eval (q:ℤ) : ℤ) : ZMod r)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr rd)
  have e := cyclotomic.eval_apply (q:ℤ) M (Int.castRingHom (ZMod r))
  exact (show (cyclotomic M (ZMod r)).eval (q:ZMod r)=_ by simpa using e).trans zero

private theorem lift_binary_order {G : Type*} [Monoid G] (t : ℕ) (x : G)
    (even : 2∣orderOf (x^(2^t))) : orderOf x=2^t*orderOf (x^(2^t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let z := x^(2^t)
    have sq : x^(2^(t+1))=z^2 := by dsimp [z]; rw [pow_succ,pow_mul]
    have ev2 : 2∣orderOf (z^2) := sq ▸ even
    have evz := ev2.trans (orderOf_pow_dvd 2)
    have old := ih evz
    have f : orderOf (z^2)=orderOf z/2 := orderOf_pow_of_dvd (by decide) evz
    calc orderOf x = 2^t*orderOf z := old
         _ = 2^t*(orderOf (z^2)*2) := by rw [f,Nat.div_mul_cancel evz]
         _ = 2^(t+1)*orderOf (x^(2^(t+1))) := by rw [sq,pow_succ]; ring



private theorem double_divisors {m : ℕ} (hm : Odd m) :
    (2*m).divisors \ m.divisors = m.divisors.image (2 * ·) := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  ext k
  constructor
  · intro hk
    rcases Finset.mem_sdiff.mp hk with ⟨hk, hn⟩
    have hkd := (Nat.mem_divisors.mp hk).1
    have he : Even k := by
      by_contra h
      have hc : k.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp h)
      exact hn (Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hkd, hm0⟩)
    obtain ⟨r, hr⟩ := he
    have hr' : k = 2*r := by omega
    rw [hr'] at hkd
    exact Finset.mem_image.mpr ⟨r, Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hkd, hm0⟩, hr'.symm⟩
  · intro hk
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1, by omega⟩, ?_⟩
    intro h
    exact hm.not_two_dvd_nat ((dvd_mul_right 2 d).trans (Nat.mem_divisors.mp h).1)

theorem cyclotomic_plus_one_product {m : ℕ} (hm : Odd m) (q : ℕ) (hq : 1 < q) :
    (∏ d ∈ m.divisors, ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs) = q^m+1 := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (d := m) (n := 2*m) (dvd_mul_left _ _) (by omega)
  rw [double_divisors hm, Finset.prod_image (by intro i _ j _ e; change 2*i = 2*j at e; omega)] at h
  apply_fun Polynomial.eval (q : ℤ) at h
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at h
  rw [mul_comm 2 m, pow_mul, pow_two] at h
  have hq' : (1:ℤ) < q := by exact_mod_cast hq
  have hpos : 0 < (q:ℤ)^m-1 := by
    have := one_lt_pow₀ hq' hm0
    omega
  have eq : (∏ d ∈ m.divisors, (cyclotomic (2*d) ℤ).eval (q : ℤ)) = (q:ℤ)^m+1 := by
    apply mul_left_cancel₀ (ne_of_gt hpos)
    linear_combination h
  have habs := congrArg Int.natAbs eq
  rw [← Int.natAbsHom_apply, map_prod] at habs
  simpa only [Int.natAbsHom_apply, ← Nat.cast_one (R := ℤ), ← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast] using habs

theorem square_divides_of_exponent {p b e : ℕ} (hp : p.Prime) (odd : Odd p)
    (exp : p ∣ e) (hit : p ∣ b^e+1) : p^2 ∣ b^e+1 := by
  let fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,rfl⟩ := exp
  let y := b^k
  have eq : b^(p*k) = y^p := by rw [Nat.mul_comm p k,pow_mul]
  rw [eq] at hit ⊢
  have divides : p ∣ y+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ p).mpr hit
    push_cast at zero
    rw [ZMod.pow_card] at zero
    exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact zero)
  have avoids : ¬ p ∣ y := fun py => hp.not_dvd_one ((Nat.dvd_add_right py).mp divides)
  have lte := padicValNat.pow_add_pow (x:=y) (y:=1) odd divides avoids odd
  rw [one_pow, padicValNat_self] at lte
  apply (padicValNat_dvd_iff_le (by positivity : y^p+1 ≠ 0)).mpr
  rw [lte]
  exact Nat.add_le_add_right (one_le_padicValNat_of_dvd (by positivity) divides) 1

private theorem composite_index_eval {d : ℕ} (doo : Odd d) (dl : 1<d) :
    (cyclotomic (2*d) (ZMod 3)).eval 1 = 1 := by
  apply eval_one_cyclotomic_not_prime_pow
  intro p pp k eq
  obtain ⟨z,zp,zd⟩:=Nat.exists_prime_and_dvd (by omega : d≠1)
  have z2 : z≠2 := by rintro rfl; exact doo.not_two_dvd_nat zd
  have dp : 2∣p^k := eq ▸ dvd_mul_right _ _
  have zp' : z∣p^k := eq ▸ zd.trans (dvd_mul_left _ _)
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (Nat.prime_two.dvd_of_dvd_pow dp)
  have also := (Nat.prime_dvd_prime_iff_eq zp pp).mp (zp.dvd_of_dvd_pow zp')
  exact z2 (also.trans same.symm)

private theorem layer_mod_three {x d : ℕ} (big : 1<x) (xm : x%3=1) (doo : Odd d) (dl : 1<d) :
    ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs % 3=1 := by
  let R := ((cyclotomic (2*d) ℤ).eval (x:ℤ)).natAbs
  have hp := (cyclotomic_pos' (2*d) (show (1:ℤ)<x by exact_mod_cast big)).le
  have er : (R:ℤ)=(cyclotomic (2*d) ℤ).eval (x:ℤ) := by
    dsimp only [R]; rw [Int.natCast_natAbs,abs_of_nonneg hp]
  have castX : (x:ZMod 3)=1 := by
    apply (ZMod.natCast_eq_natCast_iff x 1 3).mpr
    exact xm
  have castR : (R:ZMod 3)=1 := by
    have h : (cyclotomic (2*d) (ZMod 3)).eval (x:ZMod 3) =
        (((cyclotomic (2*d) ℤ).eval (x:ℤ):ℤ):ZMod 3) := by
      simpa using cyclotomic.eval_apply (x:ℤ) (2*d) (Int.castRingHom (ZMod 3))
    change (R:ZMod 3)=_
    rw [show (R:ZMod 3) = ((R:ℤ):ZMod 3) by norm_cast,er]
    rw [←h,castX]
    exact composite_index_eval doo dl
  exact (ZMod.natCast_eq_natCast_iff R 1 3).mp (by simpa using castR)

theorem blockFacts {w d : ℕ} (ow : Odd w) (dw : d∣w)
    (sq : Squarefree (16^w+1 : ℕ)) :
    let L := ((cyclotomic (2*d) ℤ).eval 16).natAbs
    1<L ∧ L∣16^w+1 ∧ (1<d → L%3=1) ∧
      ∀ p : ℕ, p.Prime → p∣L → orderOf (2:ZMod p)=8*d := by
  let L := ((cyclotomic (2*d) ℤ).eval 16).natAbs
  have dp := Nat.pos_of_dvd_of_pos dw ow.pos
  have low := sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=16) (by omega) (by decide)
  have eq := cyclotomic_plus_one_product ow 16 (by decide)
  have sub : L∣16^w+1 := eq ▸ dvd_prod_of_mem (fun j => ((cyclotomic (2*j) ℤ).eval 16).natAbs)
    (Nat.mem_divisors.mpr ⟨dw,ow.pos.ne'⟩)
  refine ⟨lt_trans (by decide : 1<16-1) low,sub,fun dl => layer_mod_three (by decide : 1<16) (by decide) (ow.of_dvd_nat dw) dl,?_⟩
  intro p pp pd
  have : Fact p.Prime := ⟨pp⟩
  have seed := pd.trans sub
  have p2 : p≠2 := by
    rintro rfl
    have hd := (by decide : 2∣16).trans (dvd_pow_self 16 ow.pos.ne')
    exact (by omega : ¬2∣16^w+1) seed
  have pw : ¬p∣w := by
    intro h
    have twice := square_divides_of_exponent pp (pp.odd_of_ne_two p2) h seed
    exact (Nat.squarefree_iff_prime_squarefree.mp sq p pp) (by simpa only [pow_two] using twice)
  have away : ¬p∣2*d := fun h => (pp.dvd_mul.mp h).elim
    (fun h2 => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h2)) (fun hd => pw (hd.trans dw))
  let _ : NeZero ((2*d:ℕ):ZMod p) := ⟨fun z => away ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  have root := isRoot_cyclotomic_iff.mp (root_of_dvd (q:=16) pd)
  have ord : orderOf ((2:ZMod p)^(2^2))=2*d := by
    have cast : ((16:ℕ):ZMod p)=(2:ZMod p)^(2^2) := by norm_num
    exact cast ▸ root.eq_orderOf.symm
  have ev : 2∣orderOf ((2:ZMod p)^(2^2)) := ord ▸ dvd_mul_right 2 d
  rw [lift_binary_order 2 (2:ZMod p) ev,ord]; ring

theorem geometricSeed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    {w : ℕ} (ow : Odd w) (a : padicValNat 2 n=4*w) :
    Squarefree (16^w+1 : ℕ) ∧ 16^w+1∣n := by
  have bn := dvd_of_one_le_padicValNat (show 1≤padicValNat 2 n by have := ow.pos; omega)
  have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.component_dvd hn Nat.prime_two bn
  rw [Nat.factorization_def n Nat.prime_two,a,pow_mul,show (2:ℕ)^4=16 by decide,Nat.add_comm 1] at h
  have ed := (by decide : 2∣16).trans (dvd_pow_self 16 ow.pos.ne')
  have od : Odd (16^w+1) := Nat.odd_iff.mpr (by omega)
  have sd := (Nat.coprime_two_right.mpr od).dvd_of_dvd_mul_left h
  have no3 : ¬3∣16^w+1 := by
    have m := ((show 16 ≡ 1 [MOD 3] by decide).pow w).add_right 1
    exact fun t => (by decide : ¬3∣1+1) (by simpa only [one_pow] using (m.dvd_iff dvd_rfl).mp t)
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_,sd⟩
  intro p pp twice
  have pd := (dvd_mul_right p p).trans twice
  have p2 : p≠2 := fun z => od.not_two_dvd_nat (z ▸ pd)
  have e := (hs p).mp ⟨pp,p2,by simpa only [pow_two] using twice.trans sd⟩
  exact no3 (e ▸ pd)

end MiddleLayers

namespace MiddleLayers

open Finset Polynomial

private theorem unique_source {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 3)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hdp : r ∣ 1+p^n.factorization p) (hdq : r ∣ 1+q^n.factorization q) : p = q := by
  by_contra hne
  have hboth : r*r ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      ← Finset.mul_prod_erase _ _ hp,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩), ← mul_assoc]
    exact (mul_dvd_mul hdp hdq).mul_right _
  have hcop := (hr.eq_two_or_odd'.resolve_left hr2).coprime_two_right
  have hsq : r^2 ∣ n := (hcop.pow_left 2).dvd_of_dvd_mul_left (by simpa [pow_two] using hboth)
  exact hr3 ((hs r).mp ⟨hr, hr2, hsq⟩)

theorem oneExponent {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z : ℕ, z.Prime ∧ z≠2 ∧ z^2∣n ↔ z=3)
    (pr : p.Prime) (p2 : p≠2) (p3 : p≠3) (pd : p∣n) : n.factorization p=1 := by
  have lo := (pr.dvd_iff_one_le_factorization hn.2.ne').mp pd
  have hi : ¬2≤n.factorization p := fun e => p3 ((hs p).mp ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr e⟩)
  omega

theorem twoBase {n w : ℕ} (ow : Odd w) (a : padicValNat 2 n=4*w) : 2∣n :=
  dvd_of_one_le_padicValNat (show 1≤padicValNat 2 n by have := ow.pos; omega)

theorem fixedDivisor : 41∣1+3^764 := by decide +kernel

theorem coreSources {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z : ℕ, z.Prime ∧ z≠2 ∧ z^2∣n ↔ z=3) (e3 : n.factorization 3=764)
    (ow : Odd w) (a : padicValNat 2 n=4*w) :
    17∣16^w+1 ∧ 41∣n ∧ ¬41∣16^w+1 := by
  have first := Odd.nat_add_dvd_pow_add_pow (x:=(16:ℕ)) (y:=1) ow
  simp only [one_pow] at first
  have threeN := (dvd_pow_self 3 (by decide : 2≠0)).trans ((hs 3).mpr rfl).2.2
  have d := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.component_dvd hn Nat.prime_three threeN
  rw [e3] at d
  have c : 41∣n := (by decide : Nat.Coprime 41 2).dvd_of_dvd_mul_left (fixedDivisor.trans d)
  have no : ¬41∣16^w+1 := by
    intro hit
    have twoN := twoBase ow a
    have e := (Nat.factorization_def n Nat.prime_two).trans a
    have eq := unique_source hn hs (by decide : Nat.Prime 41) (by decide) (by decide)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoN,hn.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeN,hn.2.ne'⟩)
      (by simpa only [e,pow_mul,show (2:ℕ)^4=16 by decide,Nat.add_comm 1] using hit)
      (by rw [e3]; exact fixedDivisor)
    exact (by decide : (2:ℕ)≠3) eq
  exact ⟨first,c,no⟩

theorem threeReserve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z : ℕ, z.Prime ∧ z≠2 ∧ z^2∣n ↔ z=3) (e3 : n.factorization 3=764)
    (d17 : 17∣n) (d41 : 41∣n) {U : Finset ℕ}
    (all : ∀ q∈U,q.Prime ∧ q∣n ∧ q≠2 ∧ q%3=2) (off : 17∉U) (of2 : 41∉U) :
    U.card≤761 := by
  let f := fun q : ℕ => 1+q^n.factorization q
  have sub : insert 17 (insert 41 U) ⊆ n.primeFactors := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Nat.mem_primeFactors.mpr ⟨by decide,d17,hn.2.ne'⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Nat.mem_primeFactors.mpr ⟨by decide,d41,hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨(all z hz).1,(all z hz).2.1,hn.2.ne'⟩
  have dU : 3^U.card∣∏ q∈U, f q := by
    rw [←Finset.prod_const (b:=3)]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨pr,div,p2,m⟩ := all q hq
    have ex := oneExponent hn hs pr p2 (by omega : q≠3) div
    dsimp only [f]
    rw [ex,pow_one]
    omega
  have e17 := oneExponent hn hs (by decide : Nat.Prime 17) (by decide) (by decide) d17
  have e41 := oneExponent hn hs (by decide : Nat.Prime 41) (by decide) (by decide) d41
  have total := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [Finset.prod_insert (by simpa only [Finset.mem_insert] using (not_or.mpr ⟨by decide,off⟩ : ¬(17=41 ∨ 17∈U))),
      Finset.prod_insert of2] at total
  have ds : 3^(U.card+3) ∣ 2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    apply Dvd.dvd.trans _ total
    rw [pow_add,mul_comm (3^U.card),show (3:ℕ)^3=9*3 by decide,Nat.mul_assoc]
    exact Nat.mul_dvd_mul (by dsimp only [f]; rw [e17]; decide)
      (Nat.mul_dvd_mul (by dsimp only [f]; rw [e41]; decide) dU)
  have dc := ((by decide : Nat.Coprime 3 2).pow_left (U.card+3)).dvd_of_dvd_mul_left ds
  have c := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp dc
  omega

theorem halfPrime {p : ℕ} (pl : 2≤p) (pmod : p%8=1) (pm : p%3=1) :
    ∃ s : ℕ, s.Prime ∧ 3<s ∧ s∣p+1 := by
  obtain ⟨s,sp,sd⟩ := Nat.exists_prime_and_dvd (n:=(p+1)/2) (by omega)
  have host : s∣p+1 := sd.trans ⟨2, by omega⟩
  have s2 : s≠2 := fun eq => (by omega : ¬2∣(p+1)/2) (eq ▸ sd)
  have s3 : s≠3 := fun eq => (by omega : ¬3∣p+1) (eq ▸ host)
  have sz := sp.two_le
  exact ⟨s,sp,by omega,host⟩

theorem residueFromEight {p : ℕ} (pp : 2≤p) (d : 8∣p-1) : p%8=1 := by omega

theorem oneModThreeSuccessor {n w p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z : ℕ, z.Prime ∧ z≠2 ∧ z^2∣n ↔ z=3) (e3 : n.factorization 3=764)
    (ow : Odd w) (a : padicValNat 2 n=4*w) (wp : p.Prime)
    (pd : p∣16^w+1) (pm : p%3=1) (order : orderOf (2:ZMod p)=8*d) :
    ∃ s : ℕ, s.Prime ∧ 3<s ∧ s∣p+1 ∧ n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1 := by
  have : Fact p.Prime := ⟨wp⟩
  have p2 : p≠2 := fun e => (by decide : 2%3≠1) (e ▸ pm)
  have p3 : p≠3 := fun e => (by decide : 3%3≠1) (e ▸ pm)
  have nz : (2:ZMod p)≠0 := by
    intro z
    exact p2 ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast z)))
  have per := ZMod.orderOf_dvd_card_sub_one nz
  rw [order] at per
  have d8 := (dvd_mul_right 8 d).trans per
  have pl := wp.two_le
  obtain ⟨s,sp,big,host⟩ := halfPrime pl (residueFromEight pl d8) pm
  have s2 : s≠2 := ne_of_gt (lt_trans (by decide : 2<3) big)
  have s3 : s≠3 := ne_of_gt big
  have sn := (geometricSeed hn hs ow a).2
  have pn := pd.trans sn
  have ep := oneExponent hn hs wp p2 p3 pn
  have component : s∣1+p^n.factorization p := by simpa only [ep,pow_one,Nat.add_comm 1] using host
  have all := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.component_dvd hn wp pn
  have dn := (sp.odd_of_ne_two s2).coprime_two_right.dvd_of_dvd_mul_left (component.trans all)
  have prop {y : ℕ} (ym : y∈n.primeFactors) (yd : s∣1+y^n.factorization y) : p=y :=
    unique_source hn hs sp s2 s3 (Nat.mem_primeFactors.mpr ⟨wp,pn,hn.2.ne'⟩) ym component yd
  have twoN := twoBase ow a
  have threeN := (dvd_pow_self 3 (by decide : 2≠0)).trans ((hs 3).mpr rfl).2.2
  have e := (Nat.factorization_def n Nat.prime_two).trans a
  refine ⟨s,sp,big,host,oneExponent hn hs sp s2 s3 dn,?_,?_⟩
  · intro hit
    exact p2 (prop (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoN,hn.2.ne'⟩)
      (by simpa only [e,pow_mul,show (2:ℕ)^4=16 by decide,Nat.add_comm 1] using hit))
  · intro hit
    exact p3 (prop (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeN,hn.2.ne'⟩)
      (by simpa only [e3,Nat.add_comm 1] using hit))

end MiddleLayers

namespace MiddleLayers

open Finset Polynomial

theorem classes {n w d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z : ℕ, z.Prime ∧ z≠2 ∧ z^2∣n ↔ z=3) (e3 : n.factorization 3=764)
    (ow : Odd w) (a : padicValNat 2 n=4*w) (dw : d∣w) (big : 1<d) :
    (∃ p s : ℕ, p.Prime ∧ p∣16^w+1 ∧ p%3=1 ∧ orderOf (2:ZMod p)=8*d ∧
      s.Prime ∧ 3<s ∧ s∣p+1 ∧ n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣16^w+1 ∧ q∣16^w+1 ∧ p%3=2 ∧ q%3=2 ∧
      orderOf (2:ZMod p)=8*d ∧ orderOf (2:ZMod q)=8*d) := by
  let L := ((cyclotomic (2*d) ℤ).eval 16).natAbs
  obtain ⟨sq,_⟩ := geometricSeed hn hs ow a
  obtain ⟨low,sub,mod3,orders⟩ := blockFacts ow dw sq
  have m : L%3=1 := mod3 big
  by_cases ex : ∃ p : ℕ, p.Prime ∧ p∣L ∧ p%3=2
  · obtain ⟨p,pr,pd,pm⟩ := ex
    have once : ¬p^2∣L := fun h => Nat.squarefree_iff_prime_squarefree.mp sq p pr
      (by simpa only [pow_two] using h.trans sub)
    obtain ⟨q,qr,qd,qm,ne⟩ := FermatSeed.companion m pm pd once
    exact Or.inr ⟨p,q,pr,qr,ne.symm,pd.trans sub,qd.trans sub,pm,qm,orders p pr pd,orders q qr qd⟩
  · obtain ⟨p,pr,pd⟩ := Nat.exists_prime_and_dvd (n:=L) (ne_of_gt low)
    have m0 : p%3≠0 := fun he => (by omega : ¬3∣L) ((Nat.dvd_of_mod_eq_zero he).trans pd)
    have m2 : p%3≠2 := fun he => ex ⟨p,pr,pd,he⟩
    have pm : p%3=1 := by omega
    have ord := orders p pr pd
    obtain ⟨s,sp,sg,sd,se,off,away⟩ := oneModThreeSuccessor hn hs e3 ow a pr (pd.trans sub) pm ord
    exact Or.inl ⟨p,s,pr,pd.trans sub,pm,ord,sp,sg,sd,se,off,away⟩

theorem oddSeed {w : ℕ} (ow : Odd w) : ¬2∣16^w+1 := by
  have even := (by decide : 2∣16).trans (dvd_pow_self 16 ow.pos.ne')
  omega

theorem nonbase {p d : ℕ} (big : 1<d) (order : orderOf (2:ZMod p)=8*d) : p≠17 := by
  rintro rfl
  have period : orderOf (2:ZMod 17)∣8 := orderOf_dvd_of_pow_eq_one (by decide : (2:ZMod 17)^8=1)
  rw [order] at period
  have cap := Nat.le_of_dvd (by decide : 0<8) period
  omega

theorem atMost {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z : ℕ, z.Prime ∧ z≠2 ∧ z^2∣n ↔ z=3) (e3 : n.factorization 3=764)
    (ow : Odd w) (a : padicValNat 2 n=4*w) {D : Finset ℕ}
    (all : ∀ d∈D, 1<d ∧ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣16^w+1 ∧ q∣16^w+1 ∧ p%3=2 ∧ q%3=2 ∧
      orderOf (2:ZMod p)=8*d ∧ orderOf (2:ZMod q)=8*d)) : D.card≤380 := by
  classical
  let U := (16^w+1).primeFactors.filter (fun p => p%3=2 ∧ p≠17)
  obtain ⟨s17,n41,no41⟩ := coreSources hn hs e3 ow a
  have sn := (geometricSeed hn hs ow a).2
  have Ucap : U.card≤761 := by
    apply threeReserve hn hs e3 (s17.trans sn) n41
    · intro p hp
      obtain ⟨mem,pm,ne⟩ := Finset.mem_filter.mp hp
      have div := Nat.dvd_of_mem_primeFactors mem
      exact ⟨Nat.prime_of_mem_primeFactors mem,div.trans sn,fun eq => oddSeed ow (eq ▸ div),pm⟩
    · intro h
      exact (Finset.mem_filter.mp h).2.2 rfl
    · intro h
      exact no41 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  have pair (d : ℕ) (hd : d∈D) : ∃ p∈U,∃ q∈U,p≠q ∧ orderOf (2:ZMod p)/8=d ∧ orderOf (2:ZMod q)/8=d := by
    obtain ⟨dg,p,q,pr,qr,ne,pd,qd,pm,qm,po,qo⟩ := all d hd
    have member (r : ℕ) (rr : r.Prime) (rd : r∣16^w+1) (rm : r%3=2) (ro : orderOf (2:ZMod r)=8*d) : r∈U :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rr,rd,Nat.succ_ne_zero _⟩,rm,nonbase dg ro⟩
    exact ⟨p,member p pr pd pm po,q,member q qr qd qm qo,ne,by rw [po];omega,by rw [qo];omega⟩
  have count := MiddleFinite.twinCount (tag:=fun p => orderOf (2:ZMod p)/8) pair
  omega

end MiddleLayers

namespace MiddleLayers
open Finset

theorem successorCount {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z : ℕ, z.Prime ∧ z≠2 ∧ z^2∣n ↔ z=3) (e3 : n.factorization 3=764)
    (ow : Odd w) (a : padicValNat 2 n=4*w) :
    w.divisors.card ≤ (n.primeFactors.filter (fun s => n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1)).card+381 := by
  classical
  let G := fun d : ℕ => ∃ p s : ℕ, p.Prime ∧ p∣16^w+1 ∧ p%3=1 ∧ orderOf (2:ZMod p)=8*d ∧
      s.Prime ∧ 3<s ∧ s∣p+1 ∧ n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1
  let D := w.divisors.erase 1
  let C := D.filter G
  let U := n.primeFactors.filter (fun s => n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1)
  have existsPair (d : C) : G d.val := (Finset.mem_filter.mp d.property).2
  choose p s info using existsPair
  have mem (d : C) : s d∈U := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨(info d).2.2.2.2.1,
      Nat.dvd_of_factorization_pos (by rw [(info d).2.2.2.2.2.2.2.1];decide),hn.2.ne'⟩,
     (info d).2.2.2.2.2.2.2⟩
  let map (d : C) : U := ⟨s d,mem d⟩
  have seedN := (geometricSeed hn hs ow a).2
  have comp (d : C) : p d∈n.primeFactors ∧ s d∣1+(p d)^n.factorization (p d) := by
    obtain ⟨pr,pd,pm,_,_,_,sd,_,_,_⟩ := info d
    have pn := pd.trans seedN
    have ep := oneExponent hn hs pr (fun e => (by decide : 2%3≠1) (e ▸ pm))
      (fun e => (by decide : 3%3≠1) (e ▸ pm)) pn
    exact ⟨Nat.mem_primeFactors.mpr ⟨pr,pn,hn.2.ne'⟩,by simpa only [ep,pow_one,Nat.add_comm 1] using sd⟩
  have inj : Function.Injective map := by
    intro i j eq
    have same : s i=s j := congrArg Subtype.val eq
    have si := info i
    have sj := info j
    have big := si.2.2.2.2.2.1
    have pi := unique_source hn hs si.2.2.2.2.1 (ne_of_gt (lt_trans (by decide : 2<3) big))
      (ne_of_gt big) (comp i).1 (comp j).1 (comp i).2 (same ▸ (comp j).2)
    have leftO := si.2.2.2.1
    have rightO := sj.2.2.2.1
    rw [pi] at leftO
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0<8) (leftO.symm.trans rightO))
  have gc : C.card≤U.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective map inj
  have bc : (D \ C).card ≤ 380 := by
    apply atMost hn hs e3 ow a
    intro d hd
    obtain ⟨din,out⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨ne,all⟩ := Finset.mem_erase.mp din
    have dg : 1<d := lt_of_le_of_ne (Nat.pos_of_mem_divisors all) (Ne.symm ne)
    exact ⟨dg,(classes hn hs e3 ow a (Nat.mem_divisors.mp all).1 dg).resolve_left
      (fun x => out (Finset.mem_filter.mpr ⟨din,x⟩))⟩
  have part := Finset.card_sdiff_add_card_eq_card (show C⊆D from Finset.filter_subset _ _)
  have one : 1∈w.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,ow.pos.ne'⟩
  have e := Finset.card_erase_add_one one
  change D.card+1=w.divisors.card at e
  change w.divisors.card ≤ U.card+381
  omega

end MiddleLayers

open MiddleLayers MiddleFinite Finset

/-- Bound prime indices with a seed prime of residue one and a successor
prime outside both forced seeds. -/
def H1 : Prop :=
  ∃ R : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 8 = 4 →
    (∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∣ 2^padicValNat 2 n+1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r=2 ∨ r=3) → Q.card ≤ 8) →
    let w := padicValNat 2 n / 4
    w.divisors.card ≤ (n.primeFactors.filter (fun s => n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1)).card + 381 →
    ∀ r : ℕ, r.Prime → r∣w → (∃ p s : ℕ, p.Prime ∧ p∣16^w+1 ∧ p%3=1 ∧ orderOf (2:ZMod p)=8*r ∧
      s.Prime ∧ 3<s ∧ s∣p+1 ∧ n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1) → r≤R

/-- Bound prime indices carrying two distinct inert seed primes with the same order. -/
def H2 : Prop :=
  ∃ R : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 8 = 4 →
    (∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∣ 2^padicValNat 2 n+1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r=2 ∨ r=3) → Q.card ≤ 8) →
    let w := padicValNat 2 n / 4
    w.divisors.card ≤ (n.primeFactors.filter (fun s => n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1)).card + 381 →
    ∀ r : ℕ, r.Prime → r∣w → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣16^w+1 ∧ q∣16^w+1 ∧ p%3=2 ∧ q%3=2 ∧
      orderOf (2:ZMod p)=8*r ∧ orderOf (2:ZMod q)=8*r) → r≤R

/-- At each fixed prime r, bound the heights of prime-power levels with a prime of residue one.
The other levels consume two distinct factors of three apiece. -/
def H3 : Prop :=
  ∀ r : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 8 = 4 →
    (∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∣ 2^padicValNat 2 n+1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r=2 ∨ r=3) → Q.card ≤ 8) →
    let w := padicValNat 2 n / 4
    w.divisors.card ≤ (n.primeFactors.filter (fun s => n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1)).card + 381 →
    ∀ e : ℕ, r.Prime → r^e∣w → (∃ p s : ℕ, p.Prime ∧ p∣16^w+1 ∧ p%3=1 ∧ orderOf (2:ZMod p)=8*(r^e) ∧
      s.Prime ∧ 3<s ∧ s∣p+1 ∧ n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1) → e≤K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.H2 := by
  classical
  intro first second heights
  obtain ⟨R1,h1⟩ := first
  obtain ⟨R2,h2⟩ := second
  choose f hf using heights
  let R := max R1 R2
  let K := (Finset.range (R+1)).sup f
  refine ⟨4*(R+1)^((K+380)*(R+1)),?_⟩
  intro n hn hs e3 sieve rem smooth
  let a := padicValNat 2 n
  let w := a/4
  have ar : a%8=4 := rem
  have aw : a=4*w := by dsimp only [w]; omega
  have ow : Odd w := Nat.odd_iff.mpr (by dsimp only [w]; omega)
  have census := successorCount hn hs e3 ow aw
  let G := fun d : ℕ => ∃ p s : ℕ, p.Prime ∧ p∣16^w+1 ∧ p%3=1 ∧ orderOf (2:ZMod p)=8*d ∧
      s.Prime ∧ 3<s ∧ s∣p+1 ∧ n.factorization s=1 ∧ ¬s∣16^w+1 ∧ ¬s∣3^764+1
  let B := fun d : ℕ => 1<d ∧ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣16^w+1 ∧ q∣16^w+1 ∧ p%3=2 ∧ q%3=2 ∧
      orderOf (2:ZMod p)=8*d ∧ orderOf (2:ZMod q)=8*d)
  have parts (d : ℕ) (dw : d∣w) (dg : 1<d) : G d ∨ B d :=
    (classes hn hs e3 ow aw dw dg).imp_right (fun h => ⟨dg,h⟩)
  have primeBounds (p : ℕ) (pp : p.Prime) (pw : p∣w) : p≤R := by
    rcases parts p pw pp.one_lt with g | b
    · exact (h1 n hn hs e3 sieve rem smooth census p pp pw g).trans (le_max_left _ _)
    · exact (h2 n hn hs e3 sieve rem smooth census p pp pw b.2).trans (le_max_right _ _)
  have expBounds (p : ℕ) (pp : p.Prime) (pw : p∣w) : w.factorization p≤K+380 := by
    have lim (e : ℕ) (ew : p^e∣w) (hg : G (p^e)) : e≤f p := hf p n hn hs e3 sieve rem smooth census e pp ew hg
    have cap (D : Finset ℕ) (hd : ∀ d∈D,B d) : D.card≤380 := atMost hn hs e3 ow aw hd
    have bound := heightBound pp ow.pos.ne' G B parts lim cap
    have pcap : f p≤K := Finset.le_sup (f:=f) (Finset.mem_range.mpr (Nat.lt_succ_of_le (primeBounds p pp pw)))
    exact bound.trans (Nat.add_le_add_right pcap 380)
  change a≤_
  rw [aw]
  exact Nat.mul_le_mul_left 4 (boundedProduct ow.pos.ne' primeBounds expBounds)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H2_R1
