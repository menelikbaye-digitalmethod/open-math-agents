import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3
import Mathlib

/-!
# Three obstructions to bounding the binary exponent for a fixed kernel

For a = 2^t m, m odd, split the obstruction into the number of primes of m,
the valuation at each fixed odd prime, and the denominator of the Euler product
outside the kernel and the primes of 1 + 2^a. The proof controls prime divisors
by the multiplicative order of 2, then passes to a subsequence of divisor
profiles. The bound on each fixed odd valuation can depend on the prime.

Credit: @strantalis. The parent family comes from @adammcarter’s reduction
(#6451) and the finite-kernel reduction (#43914). The unitary Euler product and
the fixed-rank finiteness theorem are available in the merged first reduction.
-/
-- uses note #239424
-- uses note #242483

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1

section
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem kernel_exponent {n c : ℕ} (T : Finset ℕ) (primes : ∀ q∈T, q.Prime)
    (block : ∏ q∈T, q^n.factorization q = c) {p : ℕ} (mp : p∈T) :
    c.factorization p=n.factorization p := by
  rw [←block,Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (primes q hq).ne_zero)]
  calc
    _ = ∑ q∈T, if q=p then n.factorization q else 0 := by
      apply sum_congr rfl
      intro q hq
      simp [(primes q hq).factorization_pow,Finsupp.single_apply]
    _ = _ := by simp [mp]

end

section
open Finset Filter
open scoped Topology

private theorem diagonal (n : ℕ→ℕ) : ∃ f : ℕ→ℕ, StrictMono f ∧ ∃ D : Set ℕ,
    ∀d,∀ᶠ i in atTop,d∣n (f i) ↔ d∈D := by
  let flag (i d : ℕ) := decide (d∣n i)
  obtain ⟨v,f,hf,hv⟩ := CompactSpace.tendsto_subseq flag
  refine ⟨f,hf,{d | v d=true},?_⟩
  intro d
  have t := (tendsto_pi_nhds.mp hv) d
  rw [nhds_discrete,tendsto_pure] at t
  filter_upwards [t] with i hi
  change decide (d∣n (f i))=v d at hi
  change _ ↔ v d=true
  rw [←hi,decide_eq_true_eq]

end

section
open Finset

private theorem layer_card :
    let layer (d : ℕ) : Finset ℕ := (2^d-1).primeFactors.filter (fun p => d∣p-1)
    ∀ {d : ℕ} (hd : 0<d),
    (layer d).card≤d := by
  intro layer d hd
  have gt : 1<2^d := Nat.one_lt_two_pow (by omega)
  have sub : layer d⊆(2^d-1).primeFactors := filter_subset _ _
  have small : 2^(layer d).card≤∏p∈layer d,p := by
    simpa using prod_le_prod' (s:=layer d) (f:=fun _ => (2:ℕ)) (g:=id)
      (fun p m => (Nat.prime_of_mem_primeFactors (sub m)).two_le)
  have div := (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd (2^d-1))
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  exact small.trans ((Nat.le_of_dvd (by omega) div).trans (Nat.sub_le _ _))

private theorem layer_mass :
    let layer (d : ℕ) : Finset ℕ := (2^d-1).primeFactors.filter (fun p => d∣p-1)
    ∀ {d : ℕ} (hd : 0<d),
    ∑p∈layer d,1/(p:ℝ) ≤ 2/Real.sqrt d := by
  intro layer d hd
  classical
  let D : ℝ := d
  let X := Real.sqrt D
  have dp : (0:ℝ)<D := by dsimp [D]; exact_mod_cast hd
  have xp : 0<X := Real.sqrt_pos.mpr dp
  let L : Finset ℕ := (layer d).filter (fun p : ℕ => (p:ℝ)≤D*X)
  let k (p : ℕ) := (p-1)/d
  have rep (p : ℕ) (m : p∈layer d) : 0<k p ∧ p=d*k p+1 := by
    have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp m).1
    have eq := Nat.mul_div_cancel' (mem_filter.mp m).2
    change d*k p=p-1 at eq
    have pos:=pr.two_le
    refine ⟨?_,by omega⟩
    by_contra! bad
    have : k p=0 := by omega
    rw [this,mul_zero] at eq
    omega
  have cards : (L.card:ℝ)≤X := by
    have bound : L.card ≤ (Icc 1 ⌊X⌋₊).card := by
      apply card_le_card_of_injOn k
      · intro p mp
        obtain ⟨ml,sz⟩:=mem_filter.mp mp
        obtain ⟨pos,eq⟩:=rep p ml
        have realEq : (p:ℝ)=D*(k p:ℝ)+1 := by dsimp [D]; exact_mod_cast eq
        refine mem_Icc.mpr ⟨pos,Nat.le_floor ?_⟩
        exact (le_of_mul_le_mul_left (show D*(k p:ℝ)≤D*X by linarith) dp)
      · intro p mp q mq same
        obtain ⟨_,ep⟩:=rep p (mem_filter.mp mp).1
        obtain ⟨_,eq⟩:=rep q (mem_filter.mp mq).1
        rw [ep,same,←eq]
    have n : L.card≤⌊X⌋₊ := by simpa using bound
    exact (Nat.cast_le.mpr n).trans (Nat.floor_le xp.le)
  have left : ∑p∈L,1/(p:ℝ) ≤ X/D := by
    calc
      _ ≤ ∑_p∈L,1/D := by
        apply sum_le_sum
        intro p mp
        obtain ⟨pos,eq⟩:=rep p (mem_filter.mp mp).1
        have ge := Nat.le_mul_of_pos_right d pos
        exact one_div_le_one_div_of_le dp (by dsimp [D]; exact_mod_cast (show d≤p by omega))
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; simpa only [mul_one_div] using div_le_div_of_nonneg_right cards dp.le
  let R:=layer d \ L
  have right : ∑p∈R,1/(p:ℝ) ≤ D/(D*X) := by
    calc
      _ ≤ ∑_p∈R,1/(D*X) := by
        apply sum_le_sum
        intro p mp
        obtain ⟨ml,no⟩:=mem_sdiff.mp mp
        have lt : D*X<(p:ℝ) := lt_of_not_ge (fun hi => no (mem_filter.mpr ⟨ml,hi⟩))
        exact one_div_le_one_div_of_le (mul_pos dp xp) lt.le
      _ ≤ _ := by
        have n : R.card≤d := (card_le_card sdiff_subset).trans (layer_card hd)
        simp only [sum_const,nsmul_eq_mul,mul_one_div]
        exact div_le_div_of_nonneg_right (by dsimp [D]; exact_mod_cast n) (mul_pos dp xp).le
  have comb := add_le_add right left
  rw [show (∑p∈R,1/(p:ℝ))+(∑p∈L,1/(p:ℝ))=∑p∈layer d,1/(p:ℝ) from sum_sdiff (filter_subset _ _)] at comb
  apply comb.trans_eq
  change D/(D*X)+X/D=2/X
  have sq : X^2=D := Real.sq_sqrt dp.le
  field_simp
  nlinarith [sq]

private theorem belongs :
    let layer (d : ℕ) : Finset ℕ := (2^d-1).primeFactors.filter (fun p => d∣p-1)
    ∀ {a t m p : ℕ} (eq : a=2^t*m) (odd : Odd m) (prime : p.Prime) (hit : p∣1+2^a)
    (pos : 0<a),
    ∃v∈m.divisors,p∈layer (2^(t+1)*v) := by
  intro layer a t m p eq odd prime hit pos
  have : Fact p.Prime := ⟨prime⟩
  have p2 : p≠2 := by
    rintro rfl
    have h := (Nat.dvd_add_iff_left (dvd_pow_self 2 pos.ne')).mpr hit
    norm_num at h
  have nz : (2:ZMod p)≠0 := by
    have nd : ¬p∣2 := fun d => p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  have e := (ZMod.natCast_eq_zero_iff _ p).mpr hit
  push_cast at e
  have minus : (2:ZMod p)^a= -1 := by linear_combination e
  let d := orderOf (2:ZMod p)
  have top : d ∣ 2^(t+1)*m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 2^(t+1)*m=a*2 by rw [eq,pow_succ]; ring,pow_mul,minus]
    ring
  have no : ¬d∣a := by
    intro div
    have yes := orderOf_dvd_iff_pow_eq_one.mp div
    exact nz (by linear_combination minus-yes)
  obtain ⟨u,v,du,dv,ed⟩ := dvd_mul.mp top
  obtain ⟨j,hj,ej⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  have jj : j=t+1 := by
    by_contra ne
    apply no
    rw [ed,ej,eq]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) dv
  have order : d=2^(t+1)*v := by rw [ed,ej,jj]
  refine ⟨v,Nat.mem_divisors.mpr ⟨dv,odd.pos.ne'⟩,?_⟩
  rw [←order]
  have dp : 0<d := Nat.pos_of_dvd_of_pos top (Nat.mul_pos (by positivity) odd.pos)
  have gt : 1<2^d := Nat.one_lt_two_pow dp.ne'
  have cast : ((2^d-1:ℕ):ZMod p)=0 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,pow_orderOf_eq_one,sub_self]
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,(ZMod.natCast_eq_zero_iff _ p).mp cast,by omega⟩,
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)⟩

end

section
open Finset

private theorem cover {ι : Type*} (I : Finset ι) (P : Finset ℕ) (G : ι→Finset ℕ) (f : ℕ→ℝ)
    (pos : ∀p,0≤f p) (sub : ∀p∈P,∃i∈I,p∈G i) :
    ∑p∈P,f p ≤ ∑i∈I,∑p∈G i,f p := by
  classical
  calc
    _ ≤ ∑p∈P,∑i∈I,if p∈G i then f p else 0 := by
      apply sum_le_sum
      intro p mp
      obtain ⟨i,mi,mem⟩:=sub p mp
      simpa only [if_pos mem] using single_le_sum (f:=fun j => if p∈G j then f p else 0)
        (fun j _ => by split_ifs <;> first | exact pos _ | rfl) mi
    _ = ∑i∈I,∑p∈P,if p∈G i then f p else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [←sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun p h => (mem_filter.mp h).2) (fun p _ _ => pos p)

private theorem by_divisors :
    let divisorMass (m : ℕ) := ∑v∈m.divisors,1/Real.sqrt v
    ∀ {a t m : ℕ} (eq : a=2^t*m) (odd : Odd m) (pos : 0<a),
    ∑p∈(1+(2:ℕ)^a).primeFactors,1/(p:ℝ) ≤ 2/Real.sqrt ((2:ℝ)^(t+1))*divisorMass m := by
  intro divisorMass a t m eq odd pos
  let layer (d : ℕ) : Finset ℕ := (2^d-1).primeFactors.filter (fun p => d∣p-1)
  calc
    _ ≤ ∑v∈m.divisors,∑p∈layer (2^(t+1)*v),1/(p:ℝ) :=
      cover _ _ _ _ (fun _ => by positivity) (fun p mp =>
        belongs eq odd (Nat.prime_of_mem_primeFactors mp) (Nat.dvd_of_mem_primeFactors mp) pos)
    _ ≤ ∑v∈m.divisors,2/Real.sqrt ((2^(t+1)*v:ℕ):ℝ) := by
      apply sum_le_sum
      intro v mv
      exact layer_mass (Nat.mul_pos (by positivity) (Nat.pos_of_mem_divisors mv))
    _ = _ := by
      simp only [divisorMass]
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      push_cast
      rw [Real.sqrt_mul (by positivity)]
      ring

private theorem mass_mul :
    let divisorMass (m : ℕ) := ∑v∈m.divisors,1/Real.sqrt v
    ∀ {a b : ℕ} (na : 0<a) (nb : 0<b),
    divisorMass (a*b)≤divisorMass a*divisorMass b := by
  intro divisorMass a b na nb
  let I := a.divisors ×ˢ b.divisors
  let G : ℕ×ℕ→Finset ℕ := fun z => {z.1*z.2}
  have bound := cover I (a*b).divisors G (fun p => 1/Real.sqrt p) (fun _ => by positivity)
    (by
      intro x mx
      obtain ⟨u,v,da,db,e⟩ := dvd_mul.mp (Nat.dvd_of_mem_divisors mx)
      exact ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨da,na.ne'⟩,Nat.mem_divisors.mpr ⟨db,nb.ne'⟩⟩,
        mem_singleton.mpr e⟩)
  apply bound.trans_eq
  simp only [I,G,sum_singleton,sum_product,divisorMass,sum_mul,mul_sum,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

private theorem prime_mass :
    let divisorMass (m : ℕ) := ∑v∈m.divisors,1/Real.sqrt v
    ∀ {p : ℕ} (pr : p.Prime) (big : 3≤p) (k : ℕ),
    divisorMass (p^k)≤3 := by
  intro divisorMass p pr big k
  let r : ℝ := 1/Real.sqrt p
  have db : (3:ℝ)≤p := by exact_mod_cast big
  have root : (3:ℝ)/2 ≤ Real.sqrt p := by
    have := Real.sq_sqrt (by positivity : 0≤(p:ℝ))
    have := Real.sqrt_nonneg (p:ℝ)
    nlinarith
  have hr : r≤2/3 := by dsimp [r]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hr0 : 0≤r := by dsimp [r]; positivity
  have geo : ∀j : ℕ, (∑i∈range (j+1),r^i) ≤ 3 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [geom_sum_succ]
      have := mul_le_mul_of_nonneg_left ih hr0
      nlinarith
  simp only [divisorMass]
  rw [Nat.sum_divisors_prime_pow pr]
  convert geo k using 1
  apply sum_congr rfl
  intro i _
  have ss (j : ℕ) : Real.sqrt ((p:ℝ)^j)=(Real.sqrt p)^j := by
    induction j with
    | zero => simp
    | succ j ih => simp only [pow_succ,Real.sqrt_mul (by positivity : 0≤(p:ℝ)^j),ih]
  simp [r,ss,one_div]

private theorem rank_bound :
    let divisorMass (m : ℕ) := ∑v∈m.divisors,1/Real.sqrt v
    ∀ {m : ℕ} (odd : Odd m),
    divisorMass m ≤ (3:ℝ)^m.primeFactors.card := by
  intro divisorMass m odd
  induction m using Nat.recOnPrimePow with
  | zero => exact (Nat.not_odd_zero odd).elim
  | one => simp [divisorMass]
  | prime_pow_mul a p k pr no hk ih =>
    have oa := (Nat.odd_mul.mp odd).2
    have op := (Nat.odd_mul.mp odd).1
    have big : 3≤p := by
      by_contra! bad
      have eq : p=2 := by have := pr.two_le; omega
      subst p
      exact (op.not_two_dvd_nat (dvd_pow_self 2 hk.ne'))
    have nc : p∉a.primeFactors := fun m => no (Nat.dvd_of_mem_primeFactors m)
    have c : (p^k*a).primeFactors.card=a.primeFactors.card+1 := by
      rw [Nat.primeFactors_mul (pow_ne_zero _ pr.ne_zero) oa.pos.ne',Nat.primeFactors_prime_pow hk.ne' pr,
        singleton_union,card_insert_of_notMem nc]
    rw [c,pow_succ]
    have b := mass_mul (pow_pos pr.pos k) oa.pos
    have g := mul_le_mul (prime_mass pr big k) (ih oa) (by unfold divisorMass; positivity) (by norm_num)
    exact b.trans (by simpa [divisorMass,mul_comm] using g)

private theorem uniform_mass {a t m : ℕ} (eq : a=2^t*m) (odd : Odd m) (pos : 0<a) :
    ∑p∈(1+(2:ℕ)^a).primeFactors,1/(p:ℝ) ≤
      2*(3:ℝ)^m.primeFactors.card / Real.sqrt ((2:ℝ)^(t+1)) := by
  apply (by_divisors eq odd pos).trans
  calc
    _ ≤ (2/Real.sqrt ((2:ℝ)^(t+1)))*(3:ℝ)^m.primeFactors.card :=
      mul_le_mul_of_nonneg_left (rank_bound odd) (by positivity)
    _ = _ := by ring

end

section
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

private theorem prod_ratio :
    let contribution (n p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
    ∀ {n : ℕ} (U : Finset ℕ) (pr : ∀p∈U,p.Prime),
    (∏p∈U,contribution n p) =
      ((∏p∈U,(1+p^n.factorization p):ℕ):ℝ)/((∏p∈U,p^n.factorization p:ℕ):ℝ) := by
  intro contribution n U pr
  push_cast
  rw [←prod_div_distrib]
  apply prod_congr rfl
  intro p mp
  have nz : (p:ℝ)≠0 := by exact_mod_cast (pr p mp).ne_zero
  unfold contribution
  field_simp
  ring

private theorem full_product :
    let contribution (n p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
    ∀ {n : ℕ} (unit : Erdos1052.IsUnitaryPerfect n),
    ∏p∈n.primeFactors,contribution n p=2 := by
  intro contribution n unit
  rw [prod_ratio _ (fun _ => Nat.prime_of_mem_primeFactors),prod_eq_two_mul unit,
    prod_primeFactors_pow_self unit.2.ne']
  have nz : (n:ℝ)≠0 := by exact_mod_cast unit.2.ne'
  push_cast
  field_simp

private theorem kernel_ratio :
    let contribution (n p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
    ∀ {n c : ℕ} (T : Finset ℕ) (pr : ∀p∈T,p.Prime)
    (block : ∏p∈T,p^n.factorization p=c),
    ∏p∈T,contribution n p=((∏p∈T,(1+p^c.factorization p):ℕ):ℝ)/c := by
  intro contribution n c T pr block
  rw [prod_ratio _ pr,block]
  congr 2
  apply prod_congr rfl
  intro p m
  rw [kernel_exponent T pr block m]

private theorem seed_product_bound :
    let contribution (n p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
    ∀ {n a t m : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (eq : a=2^t*m) (odd : Odd m) (pos : 0<a)
    (U : Finset ℕ) (inside : U⊆n.primeFactors) (seed : U⊆(1+2^a).primeFactors),
    (∏p∈U,contribution n p) ≤ Real.exp (2*(3:ℝ)^m.primeFactors.card / Real.sqrt ((2:ℝ)^(t+1))) := by
  intro contribution n a t m unit eq odd pos U inside seed
  let f (p : ℕ) : ℝ := 1/p
  calc
    _ ≤ ∏p∈U,Real.exp (f p) := by
      apply prod_le_prod (fun p _ => by unfold contribution; positivity)
      intro p mp
      have pr := Nat.prime_of_mem_primeFactors (inside mp)
      have ee := pr.factorization_pos_of_dvd unit.2.ne' (Nat.dvd_of_mem_primeFactors (inside mp))
      have ge : p≤p^n.factorization p := Nat.le_self_pow ee.ne' p
      have pp : 0<(p:ℝ) := by exact_mod_cast pr.pos
      have denom : (p:ℝ)≤(p:ℝ)^n.factorization p := by exact_mod_cast ge
      have inv := one_div_le_one_div_of_le pp denom
      unfold contribution
      calc
        _ ≤ 1+f p := by dsimp [f]; linarith
        _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (f p)
    _ = Real.exp (∑p∈U,f p) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      exact (sum_le_sum_of_subset_of_nonneg seed (fun p _ _ => by dsimp [f]; positivity)).trans
        (uniform_mass eq odd pos)

private theorem residual_bound :
    let contribution (n p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
    let remainder (n : ℕ) (T : Finset ℕ) :=
      (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣1+2^n.factorization 2)
    ∀ {n c t m : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (sub : T⊆n.primeFactors.erase 2) (block : ∏p∈T,p^n.factorization p=c)
    (eq : n.factorization 2=2^t*m) (odd : Odd m),
    let E := 2*(3:ℝ)^m.primeFactors.card / Real.sqrt ((2:ℝ)^(t+1))
    let H := contribution n 2 * (((∏p∈T,(1+p^c.factorization p):ℕ):ℝ)/c) *
      ∏p∈remainder n T,contribution n p
    2/Real.exp E≤H ∧ H≤2 := by
  intro contribution remainder n c t m unit T sub block eq odd
  intro E H
  let D := n.primeFactors.erase 2 \ T
  let U := D.filter (fun p => p∣1+2^n.factorization 2)
  have pos : 0<n.factorization 2 := by rw [eq]; exact Nat.mul_pos (by positivity) odd.pos
  have two : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have subU : U⊆n.primeFactors := fun p mp => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp mp).1).1).2
  have seed : U⊆(1+2^n.factorization 2).primeFactors := fun p mp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (subU mp),(mem_filter.mp mp).2,by positivity⟩
  have ub := seed_product_bound unit eq odd pos U subU seed
  have rem : D \ U=remainder n T := by ext p; simp [U,D,remainder]; tauto
  have fact := prod_sdiff (f:=contribution n) (filter_subset (fun p => p∣1+2^n.factorization 2) D)
  change (∏p∈D\U,contribution n p)*(∏p∈U,contribution n p)=∏p∈D,contribution n p at fact
  rw [rem] at fact
  have kern := kernel_ratio T (fun p m => Nat.prime_of_mem_primeFactors (mem_erase.mp (sub m)).2) block
  have split := prod_sdiff (f:=contribution n) sub
  have all := mul_prod_erase n.primeFactors (contribution n) two
  rw [full_product unit] at all
  have exact_prod : H*(∏p∈U,contribution n p)=2 := by
    dsimp only [H]
    rw [←kern]
    calc
      _ = contribution n 2 * ((∏p∈D,contribution n p)*(∏p∈T,contribution n p)) := by rw [←fact]; ring
      _ = _ := by rw [show (∏p∈D,contribution n p)*(∏p∈T,contribution n p)=_ from split]; exact all
  have nonneg : 0≤H := by dsimp [H,contribution]; positivity
  have low : 1≤∏p∈U,contribution n p := Finset.one_le_prod (fun p _ => by unfold contribution; apply le_add_of_nonneg_right; positivity)
  constructor
  · apply (div_le_iff₀ (Real.exp_pos _)).mpr
    rw [←exact_prod]
    exact mul_le_mul_of_nonneg_left ub nonneg
  · rw [←exact_prod]
    simpa using mul_le_mul_of_nonneg_left low nonneg

end

section
open Finset Filter
open scoped Topology

private theorem deficit {b E G : ℝ} (bpos : 0<b) (_epos : 0≤E)
    (lower : 2/Real.exp E≤(1+b)*G) (upper : (1+b)*G≤2) :
    0<2-G ∧ 2-G≤2*(b+E) := by
  have gp : 0<G := by
    have h : 0<(1+b)*G := lt_of_lt_of_le (by positivity) lower
    exact pos_of_mul_pos_right h (by linarith)
  have strict : G<2 := by nlinarith [mul_pos bpos gp]
  have exp : 1-E≤1/Real.exp E := by
    rw [one_div,←Real.exp_neg]
    linarith [Real.add_one_le_exp (-E)]
  have bnd : 2*(1-E)≤(1+b)*G := by linarith [show 2*(1/Real.exp E)=2/Real.exp E by ring]
  refine ⟨by linarith,?_⟩
  nlinarith [mul_nonneg bpos.le (sub_nonneg.mpr strict.le)]

private theorem denominator_bound :
    let contribution (n p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
    let remainder (n : ℕ) (T : Finset ℕ) :=
      (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣1+2^n.factorization 2)
    ∀ {n c t m A B : ℕ} (unit : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (sub : T⊆n.primeFactors.erase 2) (block : ∏p∈T,p^n.factorization p=c)
    (eq : n.factorization 2=2^t*m) (odd : Odd m) (bp : 0<B)
    (ratio : (((∏p∈T,(1+p^c.factorization p):ℕ):ℝ)/c) *
      (∏p∈remainder n T,contribution n p) = (A:ℝ)/B),
    1 ≤ 2*(B:ℝ)*(1/(2:ℝ)^n.factorization 2 +
      2*(3:ℝ)^m.primeFactors.card / Real.sqrt ((2:ℝ)^(t+1))) := by
  intro contribution remainder n c t m A B unit T sub block eq odd bp ratio
  let E := 2*(3:ℝ)^m.primeFactors.card / Real.sqrt ((2:ℝ)^(t+1))
  let b := 1/(2:ℝ)^n.factorization 2
  have h := residual_bound unit T sub block eq odd
  change 2/Real.exp E≤contribution n 2 * _ * _ ∧ contribution n 2 * _ * _≤2 at h
  rw [mul_assoc,ratio] at h
  change 2/Real.exp E≤(1+b)*((A:ℝ)/B) ∧ (1+b)*((A:ℝ)/B)≤2 at h
  obtain ⟨positive,le⟩ := deficit (b:=b) (by dsimp [b]; positivity) (by dsimp [E]; positivity) h.1 h.2
  have bR : 0<(B:ℝ) := by exact_mod_cast bp
  have gap : A<2*B := by
    exact_mod_cast (div_lt_iff₀ bR).mp (show (A:ℝ)/B<2 by linarith)
  have step : (A:ℝ)+1≤2*(B:ℝ) := by exact_mod_cast (show A+1≤2*B by omega)
  have mult := mul_le_mul_of_nonneg_right le bR.le
  have cancel : ((A:ℝ)/B)*B=A := div_mul_cancel₀ _ bR.ne'
  change 1≤2*(B:ℝ)*(b+E)
  nlinarith

end

section
open Finset

private theorem old_of_retained :
    let layer (d : ℕ) : Finset ℕ := (2^d-1).primeFactors.filter (fun p => d∣p-1)
    let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
    ∀ {p t m M v : ℕ} (odd : Odd m) (div : M∣m) (old : v∣M)
    (hit : p∈seed t m) (layered : p∈layer (2^(t+1)*v)),
    p∈seed t M := by
  intro layer seed p t m M v odd div old hit layered
  have pp := Nat.prime_of_mem_primeFactors hit
  have : Fact p.Prime := ⟨pp⟩
  let A := (2:ZMod p)^(2^t*M)
  have neg : (2:ZMod p)^(2^t*m)= -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mem_primeFactors hit)
    push_cast at h
    linear_combination h
  have div2 : 2^(t+1)*v∣(2^t*M)*2 := by
    rw [show 2^t*M*2=(2:ℕ)^(t+1)*M by rw [pow_succ]; ring]
    exact Nat.mul_dvd_mul_left _ old
  let d := 2^(t+1)*v
  have vpos : 0<v := by
    by_contra! z
    obtain rfl : v=0 := by omega
    simp [layer] at layered
  have pos : 0<d := Nat.mul_pos (by positivity) vpos
  have lb : 1≤2^d := Nat.one_le_two_pow
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mem_primeFactors (mem_filter.mp layered).1)
  change ((2^d-1:ℕ):ZMod p)=0 at z
  rw [Nat.cast_sub lb,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at z
  have two : A^2=1 := by
    obtain ⟨j,hj⟩:=div2
    change ((2:ZMod p)^(2^t*M))^2=1
    rw [←pow_mul,hj,pow_mul,show (2:ZMod p)^(2^(t+1)*v)=1 from z,one_pow]
  rcases sq_eq_one_iff.mp two with one|minus
  · obtain ⟨k,hk⟩:=div
    rw [hk,←mul_assoc,pow_mul,show (2:ZMod p)^(2^t*M)=1 from one,one_pow] at neg
    have zero : (2:ZMod p)=0 := by linear_combination neg
    have dv : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dv
    subst p
    have dv := Nat.dvd_of_mem_primeFactors hit
    have evenpow := dvd_pow_self 2 (Nat.mul_ne_zero (by positivity : 2^t≠0) odd.pos.ne')
    exact ((by norm_num : ¬(2:ℕ)∣1) ((Nat.dvd_add_iff_left evenpow).mpr dv)).elim
  · refine Nat.mem_primeFactors.mpr ⟨pp,(ZMod.natCast_eq_zero_iff _ p).mp ?_,by positivity⟩
    push_cast
    change 1+A=0
    rw [minus]; ring

private theorem new_orders :
    let layer (d : ℕ) : Finset ℕ := (2^d-1).primeFactors.filter (fun p => d∣p-1)
    let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
    let excess (m M : ℕ) := m.divisors.filter (fun v => ¬v∣M)
    ∀ {t m M p : ℕ} (odd : Odd m) (div : M∣m) (memb : p∈seed t m \ seed t M),
    ∃v∈excess m M,p∈layer (2^(t+1)*v) := by
  intro layer seed excess t m M p odd div memb
  obtain ⟨hit,no⟩ := mem_sdiff.mp memb
  obtain ⟨v,mv,ml⟩ := belongs (t:=t) rfl odd (Nat.prime_of_mem_primeFactors hit)
    (Nat.dvd_of_mem_primeFactors hit) (Nat.mul_pos (by positivity) odd.pos)
  exact ⟨v,mem_filter.mpr ⟨mv,fun d => no (old_of_retained odd div d hit ml)⟩,ml⟩

private theorem excess_orders :
    let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
    let excess (m M : ℕ) := m.divisors.filter (fun v => ¬v∣M)
    ∀ {t m M : ℕ} (odd : Odd m) (div : M∣m),
    ∑p∈seed t m \ seed t M,1/(p:ℝ) ≤
      2/Real.sqrt ((2:ℝ)^(t+1))*∑v∈excess m M,1/Real.sqrt v := by
  intro seed excess t m M odd div
  apply (cover (excess m M) _ _ _ (fun _ => by positivity) (fun p mp => new_orders odd div mp)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro v mv
  have pos := Nat.pos_of_mem_divisors (mem_filter.mp mv).1
  apply (layer_mass (Nat.mul_pos (by positivity) pos)).trans_eq
  push_cast
  rw [Real.sqrt_mul (by positivity)]
  ring

private theorem missing_witness :
    let excess (m M : ℕ) := m.divisors.filter (fun v => ¬v∣M)
    let extraPrimes (m M : ℕ) := m.primeFactors.filter (fun r => M.factorization r < m.factorization r)
    let nextPower (M r : ℕ) := r^(M.factorization r+1)
    ∀ {m M v : ℕ} (mn : m≠0) (MM : M≠0) (vv : v∈excess m M),
    ∃r∈extraPrimes m M,nextPower M r∣v := by
  intro excess extraPrimes nextPower m M v mn MM vv
  obtain ⟨mv,no⟩:=mem_filter.mp vv
  have vn := (Nat.pos_of_mem_divisors mv).ne'
  have nle := mt (Nat.factorization_le_iff_dvd vn MM).mp no
  change ¬∀r,v.factorization r≤M.factorization r at nle
  push Not at nle
  obtain ⟨r,vr⟩ := nle
  have rm : r∈v.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have dv:=Nat.dvd_of_mem_divisors mv
  have pr:=Nat.prime_of_mem_primeFactors rm
  have monot := (Nat.factorization_le_iff_dvd vn mn).mpr dv r
  exact ⟨r,mem_filter.mpr ⟨Nat.primeFactors_mono dv mn rm,by omega⟩,
    (pr.pow_dvd_iff_le_factorization vn).mpr vr⟩

private theorem multiples :
    let divisorMass (m : ℕ) := ∑v∈m.divisors,1/Real.sqrt v
    ∀ {m d : ℕ} (positive : 0<d),
    ∑v∈m.divisors.filter (fun v => d∣v),1/Real.sqrt v ≤ (1/Real.sqrt d)*divisorMass m := by
  intro divisorMass m d positive
  let G (u : ℕ) : Finset ℕ := {d*u}
  apply (cover m.divisors _ G _ (fun _ => by positivity) ?_).trans_eq
  · simp only [divisorMass]
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    simp [G,Real.sqrt_mul (by positivity : (0:ℝ)≤d),one_div]
    ring
  · intro v mv
    obtain ⟨vv,⟨u,hu⟩⟩:=mem_filter.mp mv
    refine ⟨u,Nat.mem_divisors.mpr ⟨?_,(Nat.mem_divisors.mp vv).2⟩,mem_singleton.mpr hu⟩
    exact (show u∣v by rw [hu]; exact dvd_mul_left _ _).trans (Nat.dvd_of_mem_divisors vv)

private theorem compression :
    let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
    let extraPrimes (m M : ℕ) := m.primeFactors.filter (fun r => M.factorization r < m.factorization r)
    let nextPower (M r : ℕ) := r^(M.factorization r+1)
    ∀ {t m M : ℕ} (odd : Odd m) (div : M∣m),
    ∑p∈seed t m \ seed t M,1/(p:ℝ) ≤
      (2/Real.sqrt ((2:ℝ)^(t+1)))*(3:ℝ)^m.primeFactors.card *
      ∑r∈extraPrimes m M,1/Real.sqrt (nextPower M r) := by
  intro seed extraPrimes nextPower t m M odd div
  let excess (m M : ℕ) := m.divisors.filter (fun v => ¬v∣M)
  have mm : M≠0 := fun h => by subst M; simpa [odd.pos.ne'] using div
  have mass : ∑v∈excess m M,1/Real.sqrt v ≤
      (∑r∈extraPrimes m M,1/Real.sqrt (nextPower M r))*(3:ℝ)^m.primeFactors.card := by
    apply (cover (extraPrimes m M) _ (fun r => m.divisors.filter (fun v => nextPower M r∣v))
      _ (fun _ => by positivity) ?_).trans
    · rw [sum_mul]
      apply sum_le_sum
      intro r mr
      have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp mr).1
      apply (multiples (m:=m) (d:=nextPower M r) (pow_pos pp.pos _)).trans
      exact mul_le_mul_of_nonneg_left (rank_bound odd) (by positivity)
    · intro v vv
      obtain ⟨r,mr,hit⟩:=missing_witness odd.pos.ne' mm vv
      exact ⟨r,mr,mem_filter.mpr ⟨(mem_filter.mp vv).1,hit⟩⟩
  apply (excess_orders odd div).trans
  have b := mul_le_mul_of_nonneg_left mass (show 0≤2/Real.sqrt ((2:ℝ)^(t+1)) by positivity)
  exact b.trans_eq (by ring)

end

section
open Finset Filter
open scoped Topology

private theorem downward :
    let Stable (m : ℕ→ℕ) (D : Set ℕ) := ∀d,∀ᶠ i in atTop,d∣m i ↔ d∈D
    ∀ {m : ℕ→ℕ} {D : Set ℕ} (st : Stable m D) {x y : ℕ} (my : y∈D) (dv : x∣y),
    x∈D := by
  intro Stable m D st x y my dv
  obtain ⟨i,ix,iy⟩:=((st x).and (st y)).exists
  exact ix.mp (dv.trans (iy.mpr my))

private theorem finite_primes :
    let Stable (m : ℕ→ℕ) (D : Set ℕ) := ∀d,∀ᶠ i in atTop,d∣m i ↔ d∈D
    ∀ {m : ℕ→ℕ} {D : Set ℕ} (st : Stable m D) (pos : ∀i,0 < m i)
    {W : ℕ} (bound : ∀i,(m i).primeFactors.card≤W),
    {p : ℕ | p.Prime ∧ p∈D}.Finite := by
  intro Stable m D st pos W bound
  by_contra! inf
  obtain ⟨P,sub,card⟩:=inf.exists_subset_card_eq (W+1)
  have live : ∀ᶠ i in atTop,P⊆(m i).primeFactors :=
    (eventually_all_finset _).mpr (fun p mp => (st p).mono fun i e =>
      Nat.mem_primeFactors.mpr ⟨(sub mp).1,e.mpr (sub mp).2,(pos i).ne'⟩)
  obtain ⟨i,hi⟩:=live.exists
  have := (card_le_card hi).trans (bound i)
  omega

private theorem finite_or_power :
    let Stable (m : ℕ→ℕ) (D : Set ℕ) := ∀d,∀ᶠ i in atTop,d∣m i ↔ d∈D
    ∀ {m : ℕ→ℕ} {D : Set ℕ} (st : Stable m D) (pos : ∀i,0 < m i)
    {W : ℕ} (bound : ∀i,(m i).primeFactors.card≤W),
    D.Finite ∨ ∃p,p.Prime ∧ p∈D ∧ ∀k,p^k∈D := by
  intro Stable m D st pos W bound
  classical
  by_cases ex : ∃p,p.Prime ∧ p∈D ∧ ∀k,p^k∈D
  · exact Or.inr ex
  left
  have finP := finite_primes st pos bound
  let P:=finP.toFinset
  have finiteCap (p : ℕ) (mp : p∈P) : ∃k,p^k∉D := by
    have h : p.Prime ∧ p∈D := finP.mem_toFinset.mp mp
    by_contra! inf
    exact ex ⟨p,h.1,h.2,inf⟩
  choose e he using finiteCap
  let cap (p : ℕ) := if h : p∈P then e p h else 0
  let C:=∏p∈P,p^cap p
  apply (Set.finite_le_nat C).subset
  intro d md
  have dd := (st d).mono fun i hh => hh.mpr md
  obtain ⟨i,di⟩:=dd.exists
  have dp := Nat.pos_of_dvd_of_pos di (pos i)
  have inP : d.primeFactors⊆P := by
    intro p mp
    exact finP.mem_toFinset.mpr ⟨Nat.prime_of_mem_primeFactors mp,downward st md (Nat.dvd_of_mem_primeFactors mp)⟩
  have lift (p : ℕ) (mp : p∈d.primeFactors) : d.factorization p ≤ cap p := by
    have hp:=inP mp
    simp only [cap,dif_pos hp]
    by_contra! large
    have powd := ((Nat.prime_of_mem_primeFactors mp).pow_dvd_iff_le_factorization dp.ne').mpr large.le
    exact he p hp (downward st md powd)
  have le1 : d≤∏p∈d.primeFactors,p^cap p := by
    calc
      d = ∏p∈d.primeFactors,p^d.factorization p := (Nat.prod_primeFactors_pow_factorization dp.ne')
      _ ≤ _ := prod_le_prod' fun p mp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors mp).pos (lift p mp)
  have dvd := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p^cap p) inP
  exact le1.trans (Nat.le_of_dvd (Finset.prod_pos (fun p mp => pow_pos (finP.mem_toFinset.mp mp).1.pos _)) dvd)

private theorem principal :
    let Stable (m : ℕ→ℕ) (D : Set ℕ) := ∀d,∀ᶠ i in atTop,d∣m i ↔ d∈D
    ∀ {m : ℕ→ℕ} {D : Set ℕ} (st : Stable m D) (pos : ∀i,0 < m i)
    (fin : D.Finite),
    ∃M,0<M ∧ ∀d,d∈D ↔ d∣M := by
  intro Stable m D st pos fin
  classical
  let F:=fin.toFinset
  let M:=F.lcm id
  have all : ∀ᶠ i in atTop,∀d∈F,d∣m i :=
    (eventually_all_finset _).mpr fun d md => (st d).mono fun i rr => rr.mpr (fin.mem_toFinset.mp md)
  have co : ∀ᶠ i in atTop,M∣m i := all.mono fun _ hi => Finset.lcm_dvd (f:=id) hi
  obtain ⟨i,mi,stable⟩:=(co.and (st M)).exists
  refine ⟨M,Nat.pos_of_dvd_of_pos mi (pos i),fun d => ⟨fun md => Finset.dvd_lcm (f:=id) (fin.mem_toFinset.mpr md),
    fun dvd => downward st (stable.mp mi) dvd⟩⟩

private theorem escape {m : ℕ→ℕ} {M : ℕ} (pos : 0<M)
    (st : ∀d,∀ᶠ i in atTop,d∣m i ↔ d∣M) (X : ℕ) :
    ∀ᶠ i in atTop,∃u,m i=M*u ∧ ∀q∈u.primeFactors,X<q := by
  have incl : ∀ᶠ i in atTop,M∣m i := (st M).mono fun _ h => h.mpr dvd_rfl
  have test : ∀ᶠ i in atTop,∀q∈range (X+1),M*q∣m i ↔ M*q∣M :=
    (eventually_all_finset _).mpr fun q _ => st (M*q)
  filter_upwards [incl,test] with i div tst
  obtain ⟨u,e⟩:=div
  refine ⟨u,e,?_⟩
  intro q mq
  by_contra! low
  have d:=Nat.mul_dvd_mul_left M (Nat.dvd_of_mem_primeFactors mq)
  rw [←e] at d
  have bad:=(tst q (mem_range.mpr (by omega))).mp d
  have ge := Nat.le_of_dvd pos bad
  have pr:=(Nat.prime_of_mem_primeFactors mq).two_le
  nlinarith

private theorem alternatives {m : ℕ→ℕ} (odd : ∀i,Odd (m i)) {W : ℕ} (bound : ∀i,(m i).primeFactors.card≤W) :
    ∃f : ℕ→ℕ,StrictMono f ∧
    ((∃M,Odd M ∧ (∀d,∀ᶠ i in atTop,d∣m (f i) ↔ d∣M) ∧
      ∀X,∀ᶠ i in atTop,∃u,m (f i)=M*u ∧ ∀q∈u.primeFactors,X<q) ∨
    ∃p,p.Prime ∧ Odd p ∧ ∀k,∀ᶠ i in atTop,p^k∣m (f i)) := by
  obtain ⟨f,mono,D,st⟩:=diagonal m
  refine ⟨f,mono,?_⟩
  rcases finite_or_power (m:=m ∘ f) st (fun i => (odd _).pos) (fun i => bound _) with fin|⟨p,pr,mem,pow⟩
  · obtain ⟨M,pos,princ⟩:=principal (m:=m ∘ f) st (fun i => (odd _).pos) fin
    have e : ∀d,∀ᶠ i in atTop,d∣m (f i) ↔ d∣M := fun d => (st d).mono fun _ h => h.trans (princ d)
    obtain ⟨i,mul⟩:=(e M).exists
    exact Or.inl ⟨M,Odd.of_dvd_nat (odd _) (mul.mpr dvd_rfl),e,escape pos e⟩
  · obtain ⟨i,mul⟩:=(st p).exists
    exact Or.inr ⟨p,pr,Odd.of_dvd_nat (odd _) (mul.mpr mem),fun k => (st _).mono fun _ h => h.mpr (pow k)⟩

end

section
open Finset Filter
open scoped Topology

private theorem new_mass_zero :
    let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
    let escapes (m : ℕ→ℕ) (M : ℕ) :=
      ∀X,∀ᶠ i in atTop,∃u,m i=M*u ∧ ∀q∈u.primeFactors,X<q
    ∀ {m : ℕ→ℕ} {M W : ℕ} (odd : ∀i,Odd (m i)) (Mo : Odd M)
    (esc : escapes m M) (rank : ∀i,(m i).primeFactors.card≤W) (t : ℕ),
    Tendsto (fun i => ∑p∈seed t (m i) \ seed t M,1/(p:ℝ)) atTop (𝓝 0) := by
  intro seed escapes m M W odd Mo esc rank t
  let extraPrimes (m M : ℕ) := m.primeFactors.filter (fun r => M.factorization r < m.factorization r)
  let nextPower (M r : ℕ) := r^(M.factorization r+1)
  let C : ℝ := (2/Real.sqrt ((2:ℝ)^(t+1)))*(3:ℝ)^W*W
  have decay : Tendsto (fun L : ℕ => C/Real.sqrt L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun i => ha.trans_le (sum_nonneg fun _ _ => by positivity)
  · intro a ha
    obtain ⟨L,sm,lp⟩ := ((decay.eventually_lt_const ha).and (eventually_gt_atTop 0)).exists
    filter_upwards [esc L] with i e
    obtain ⟨u,eq,large⟩:=e
    have uo := (Nat.odd_mul.mp (eq ▸ odd i)).2
    have b:=compression (t:=t) (odd i) (show M∣m i from ⟨u,eq⟩)
    apply lt_of_le_of_lt (b.trans ?_) sm
    have cost (r : ℕ) (mr : r∈extraPrimes (m i) M) : 1/Real.sqrt (nextPower M r)≤1/Real.sqrt L := by
      have lt:=(mem_filter.mp mr).2
      have pr:=Nat.prime_of_mem_primeFactors (mem_filter.mp mr).1
      rw [eq,Nat.factorization_mul Mo.pos.ne' uo.pos.ne',Finsupp.add_apply] at lt
      have dv := pr.dvd_iff_one_le_factorization uo.pos.ne' |>.mpr (by omega : 1≤u.factorization r)
      have low:=large r (Nat.mem_primeFactors.mpr ⟨pr,dv,uo.pos.ne'⟩)
      have ge : r≤nextPower M r := Nat.le_self_pow (Nat.succ_ne_zero _) _
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast lp))
        (Real.sqrt_le_sqrt (by exact_mod_cast low.le.trans ge))
    have sum : ∑r∈extraPrimes (m i) M,1/Real.sqrt (nextPower M r) ≤ (W:ℝ)/Real.sqrt L := by
      have upper:=sum_le_sum cost
      simp only [sum_const,nsmul_eq_mul,mul_one_div] at upper
      apply upper.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card (filter_subset _ _) : (extraPrimes (m i) M).card ≤ (m i).primeFactors.card).trans (rank i)
    dsimp [C]
    rw [mul_div_assoc]
    gcongr <;> first | exact rank i | exact sum | norm_num

end

section
open Finset Filter
open scoped Topology

private theorem head_one :
    let headGain (F : Finset ℕ) (e : F→ℕ) : ℝ :=
      ∏p : F,(1+1/((p.val:ℝ)^e p))
    ∀ (F : Finset ℕ) (e : F→ℕ),
    1≤headGain F e := by
  intro headGain F e
  apply one_le_prod
  intro p _
  apply le_add_of_nonneg_right
  positivity

private theorem head_antitone :
    let headGain (F : Finset ℕ) (e : F→ℕ) : ℝ :=
      ∏p : F,(1+1/((p.val:ℝ)^e p))
    ∀ (F : Finset ℕ) (good : ∀p∈F,1≤p) {e e' : F→ℕ} (le : e≤e'),
    headGain F e'≤headGain F e := by
  intro headGain F good e e' le
  apply prod_le_prod (fun _ _ => by positivity)
  intro p _
  have one : (1:ℝ)≤p.val := by exact_mod_cast good _ p.property
  have den : (p.val:ℝ)^e p≤(p.val:ℝ)^e' p := pow_le_pow_right₀ one (le p)
  have pp : (0:ℝ)<p.val := lt_of_lt_of_le zero_lt_one one
  linarith [one_div_le_one_div_of_le (pow_pos pp _) den]

private theorem denominator_escape :
    let headGain (F : Finset ℕ) (e : F→ℕ) : ℝ :=
      ∏p : F,(1+1/((p.val:ℝ)^e p))
    ∀ (F : Finset ℕ) (good : ∀p∈F,1≤p)
    (A B : ℕ→ℕ) (e : ℕ→F→ℕ) (pos : ∀i,0<B i)
    (lt : ∀ᶠ i in atTop,(A i:ℝ)/B i*headGain F (e i)<2)
    (lim : Tendsto (fun i => (A i:ℝ)/B i*headGain F (e i)) atTop (𝓝 2)),
    Tendsto B atTop atTop := by
  intro headGain F good A B e pos lt lim
  classical
  apply tendsto_atTop.mpr
  intro J
  by_contra! fail
  have freq : ∃ᶠ i in atTop,B i<J ∧ ((A i:ℝ)/B i*headGain F (e i)<2) :=
    (show ∃ᶠ i in atTop,B i<J by simpa only [←Filter.not_eventually,not_lt] using fail).and_eventually lt
  obtain ⟨f,mf,ok⟩:=extraction_of_frequently_atTop freq
  have cap (i : ℕ) : A (f i)≤2*J := by
    obtain ⟨j,b⟩:=ok i
    have hr : 0≤(A (f i):ℝ)/B (f i) := by positivity
    have le := mul_le_mul_of_nonneg_left (head_one F (e (f i))) hr
    rw [mul_one] at le
    have small := (div_lt_iff₀ (by exact_mod_cast pos (f i) : (0:ℝ)<B (f i))).mp (le.trans_lt b)
    have aa : A (f i)<2*B (f i) := by exact_mod_cast small
    omega
  let state (i : ℕ) : ℕ×ℕ×(F→ℕ) := (2*J-A (f i),B (f i),e (f i))
  obtain ⟨g,inc⟩:=wellQuasiOrdered_le.exists_monotone_subseq state
  let I := fun j : ℕ => f (g j)
  have upper (j : ℕ) : (A (I j):ℝ)/B (I j)*headGain F (e (I j)) ≤
      (A (I 0):ℝ)/B (I 0)*headGain F (e (I 0)) := by
    have ⟨lhs,rhs,ex⟩ := inc 0 j (Nat.zero_le j)
    change 2*J-A (I 0)≤2*J-A (I j) at lhs
    change B (I 0)≤B (I j) at rhs
    change e (I 0)≤e (I j) at ex
    have num : A (I j)≤A (I 0) := by
      have c0 : A (I 0)≤2*J := cap (g 0)
      have cj : A (I j)≤2*J := cap (g j)
      omega
    apply mul_le_mul _ (head_antitone F good ex) (zero_le_one.trans (head_one F _)) (by positivity)
    exact div_le_div₀ (by positivity) (by exact_mod_cast num) (by exact_mod_cast pos (I 0)) (by exact_mod_cast rhs)
  have cv := lim.comp (mf.tendsto_atTop.comp g.strictMono.tendsto_atTop)
  have bound := le_of_tendsto cv (Eventually.of_forall upper)
  exact (not_le_of_gt (ok (g 0)).2) bound

end

section
open Finset Filter
open scoped Topology
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem seed_inside :
    let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
    ∀ {n t m : ℕ} (unit : Erdos1052.IsUnitaryPerfect n) (odd : Odd m)
    (eq : n.factorization 2=2^t*m),
    seed t m⊆n.primeFactors.erase 2 := by
  intro seed n t m unit odd eq
  have pos : 0<n.factorization 2 := eq ▸ Nat.mul_pos (by positivity) odd.pos
  have two : 2∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have dvd := dvd_prod_of_mem (fun p => 1+p^n.factorization p) two
  rw [prod_eq_two_mul unit] at dvd
  intro p mp
  have hit := Nat.dvd_of_mem_primeFactors mp
  change p∣1+2^(2^t*m) at hit
  rw [←eq] at hit
  have pp := Nat.prime_of_mem_primeFactors mp
  have ne : p≠2 := by
    rintro rfl
    exact (by decide : ¬(2:ℕ)∣1) ((Nat.dvd_add_iff_left (dvd_pow_self 2 pos.ne')).mpr hit)
  have np : ¬p∣2 := fun dd => ne ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp dd)
  exact mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pp,(pp.dvd_mul.mp (hit.trans dvd)).resolve_left np,unit.2.ne'⟩⟩

private theorem seed_mono :
    let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
    ∀ {t M m : ℕ} (odd : Odd m) (div : M∣m),
    seed t M⊆seed t m := by
  intro seed t M m odd div
  obtain ⟨u,rfl⟩:=div
  have uo := (Nat.odd_mul.mp odd).2
  apply Nat.primeFactors_mono _ (by positivity)
  rw [←mul_assoc]
  simpa only [one_pow,←pow_mul] using uo.nat_add_dvd_pow_add_pow 1 (2^(2^t*M))

private theorem fresh_euler :
    let contribution (n p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
    let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
    let escapes (m : ℕ→ℕ) (M : ℕ) :=
      ∀X,∀ᶠ i in atTop,∃u,m i=M*u ∧ ∀q∈u.primeFactors,X<q
    ∀ {n m : ℕ→ℕ} {M W t : ℕ} (unit : ∀i,Erdos1052.IsUnitaryPerfect (n i))
    (odd : ∀i,Odd (m i)) (Mo : Odd M) (esc : escapes m M)
    (rank : ∀i,(m i).primeFactors.card≤W) (eq : ∀i,(n i).factorization 2=2^t*m i)
    (U : ℕ→Finset ℕ) (sub : ∀i,U i⊆seed t (m i) \ seed t M),
    Tendsto (fun i => ∏p∈U i,contribution (n i) p) atTop (𝓝 1) := by
  intro contribution seed escapes n m M W t unit odd Mo esc rank eq U sub
  let f (p : ℕ) : ℝ := 1/p
  have decay:=new_mass_zero odd Mo esc rank t
  have cv : Tendsto (fun i => Real.exp (∑p∈seed t (m i) \ seed t M,f p)) atTop (𝓝 1) := by
    simpa [f, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp decay
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cv
  · intro i; exact one_le_prod (fun p _ => by unfold contribution; apply le_add_of_nonneg_right; positivity)
  · intro i
    calc
      _ ≤ ∏p∈U i,Real.exp (f p) := by
        apply prod_le_prod (fun p _ => by unfold contribution; positivity)
        intro p mp
        have pn := (mem_erase.mp (seed_inside (unit i) (odd i) (eq i) (mem_sdiff.mp (sub i mp)).1)).2
        have pr := Nat.prime_of_mem_primeFactors pn
        have ep := pr.factorization_pos_of_dvd (unit i).2.ne' (Nat.dvd_of_mem_primeFactors pn)
        have dp : (p:ℝ)≤(p:ℝ)^(n i).factorization p := by exact_mod_cast Nat.le_self_pow ep.ne' p
        have pp : (0:ℝ)<p := by exact_mod_cast pr.pos
        have inv:=one_div_le_one_div_of_le pp dp
        have ex:=Real.add_one_le_exp (f p)
        unfold contribution
        dsimp [f] at ex ⊢
        linarith
      _ = _ := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (sub i) (fun p _ _ => by dsimp [f]; positivity))

private theorem nonbinary_denominator :
    let contribution (n p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
    let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
    let escapes (m : ℕ→ℕ) (M : ℕ) :=
      ∀X,∀ᶠ i in atTop,∃u,m i=M*u ∧ ∀q∈u.primeFactors,X<q
    ∀ {n m : ℕ→ℕ} {M W t : ℕ} (unit : ∀i,Erdos1052.IsUnitaryPerfect (n i))
    (odd : ∀i,Odd (m i)) (Mo : Odd M) (esc : escapes m M)
    (rank : ∀i,(m i).primeFactors.card≤W) (eq : ∀i,(n i).factorization 2=2^t*m i)
    (grow : Tendsto (fun i => (n i).factorization 2) atTop atTop)
    (T : Finset ℕ) (fixed : ∀i,T⊆(n i).primeFactors.erase 2)
    (A B : ℕ→ℕ) (pos : ∀i,0<B i)
    (ratio : ∀i, (A i:ℝ)/B i=∏p∈(n i).primeFactors.erase 2 \ (T∪seed t (m i)),contribution (n i) p),
    Tendsto B atTop atTop := by
  intro contribution seed escapes n m M W t unit odd Mo esc rank eq grow T fixed A B pos ratio
  let headGain (F : Finset ℕ) (e : F→ℕ) : ℝ :=
    ∏p : F,(1+1/((p.val:ℝ)^e p))
  let F:=T∪seed t M
  let U (i : ℕ) := seed t (m i) \ F
  let e (i : ℕ) (p : F) := (n i).factorization p
  have cvU := fresh_euler unit odd Mo esc rank eq U (by
    intro i p mp
    exact Finset.mem_sdiff.mpr ⟨(mem_sdiff.mp mp).1,fun md => (mem_sdiff.mp mp).2 (mem_union_right _ md)⟩)
  have b0 : Tendsto (fun i => 1/(2:ℝ)^(n i).factorization 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp grow)
  have c2 : Tendsto (fun i => contribution (n i) 2) atTop (𝓝 1) := by
    simpa [contribution] using (tendsto_const_nhds (x:=(1:ℝ))).add b0
  have main : ∀ᶠ i in atTop,(A i:ℝ)/B i*headGain F (e i)=
      2/(contribution (n i) 2*(∏p∈U i,contribution (n i) p)) := by
    filter_upwards [esc 0] with i z
    obtain ⟨u,eu,_⟩ := z
    have inc:=seed_mono (t:=t) (odd i) (show M∣m i from ⟨u,eu⟩)
    have subS:=seed_inside (unit i) (odd i) (eq i)
    let V:=T∪seed t (m i)
    have subF : F⊆V := Finset.union_subset_union (fun _ h => h) inc
    have subV : V⊆(n i).primeFactors.erase 2 := union_subset (fixed i) subS
    have same : V \ F=U i := by ext p; simp [V,F,U]; tauto
    have h1 := prod_sdiff (f:=contribution (n i)) subF
    rw [same] at h1
    have h2 := prod_sdiff (f:=contribution (n i)) subV
    have pn : 2∈(n i).primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff,eq i]; exact (Nat.mul_pos (by positivity) (odd i).pos).ne'
    have h3:=mul_prod_erase (n i).primeFactors (contribution (n i)) pn
    rw [full_product (unit i)] at h3
    have head : headGain F (e i)=∏p∈F,contribution (n i) p := by
      exact Finset.prod_attach F (contribution (n i))
    have pp (p : ℕ) : 0<contribution (n i) p := by unfold contribution; positivity
    apply (eq_div_iff (mul_pos (pp 2) (prod_pos (fun p _ => pp p))).ne').mpr
    rw [ratio,head]
    change (∏p∈(n i).primeFactors.erase 2 \ V,_)*(∏p∈F,_)*(_*(∏p∈U i,_))=2
    rw [←h3,←h2,←h1]; ring
  apply denominator_escape F (fun p mp => by
    obtain mt|ms:=mem_union.mp mp
    · exact (Nat.prime_of_mem_primeFactors (mem_erase.mp (fixed 0 mt)).2).one_lt.le
    · exact (Nat.prime_of_mem_primeFactors ms).one_lt.le) A B e pos
  · filter_upwards [main] with i h
    rw [h]
    have big : 1<contribution (n i) 2 := by unfold contribution; simp
    have one : 1≤∏p∈U i,contribution (n i) p := one_le_prod (fun p _ => by unfold contribution; apply le_add_of_nonneg_right; positivity)
    have pp := big.trans_le (by simpa using mul_le_mul_of_nonneg_left one (zero_lt_one.trans big).le)
    exact (div_lt_iff₀ (zero_lt_one.trans pp)).mpr (by linarith)
  · apply Tendsto.congr' (main.mono (fun _ h => Eq.symm h))
    have cv := (tendsto_const_nhds (x:=(2:ℝ))).div (c2.mul cvU) (by norm_num : (1:ℝ)*1≠0)
    simpa [contribution,Pi.div_def] using cv

end

section
open Finset Filter
open scoped Topology

private theorem fixed_order_obstruction :
    let contribution (n p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
    let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
    ∀ {n m : ℕ → ℕ} {W t J : ℕ}
    (unit : ∀ i, Erdos1052.IsUnitaryPerfect (n i))
    (odd : ∀ i, Odd (m i)) (rank : ∀ i, (m i).primeFactors.card ≤ W)
    (eq : ∀ i, (n i).factorization 2 = 2^t * m i)
    (grow : Tendsto (fun i => (n i).factorization 2) atTop atTop)
    (bounded : ∀ p, p.Prime → Odd p → ∃ E, ∀ i, (m i).factorization p ≤ E)
    (T : Finset ℕ) (fixed : ∀ i, T ⊆ (n i).primeFactors.erase 2)
    (A B : ℕ → ℕ) (pos : ∀ i, 0 < B i) (cap : ∀ i, B i ≤ J)
    (ratio : ∀ i, (A i : ℝ) / B i =
      ∏ p ∈ (n i).primeFactors.erase 2 \ (T ∪ seed t (m i)), contribution (n i) p),
    False := by
  intro contribution seed n m W t J unit odd rank eq grow bounded T fixed A B pos cap ratio
  obtain ⟨f, hf, prof | tower⟩ := alternatives odd rank
  · obtain ⟨M, hM, _, esc⟩ := prof
    have unbounded := nonbinary_denominator (n := n ∘ f) (m := m ∘ f)
      (fun i => unit (f i)) (fun i => odd (f i)) hM esc (fun i => rank (f i))
      (fun i => eq (f i)) (grow.comp hf.tendsto_atTop) T (fun i => fixed (f i))
      (A ∘ f) (B ∘ f) (fun i => pos (f i)) (fun i => ratio (f i))
    obtain ⟨i, hi⟩ := (unbounded.eventually_gt_atTop J).exists
    exact (not_lt_of_ge (cap (f i))) hi
  · obtain ⟨p, hp, ho, powers⟩ := tower
    obtain ⟨E, hE⟩ := bounded p hp ho
    obtain ⟨i, hi⟩ := (powers (E+1)).exists
    have lo := (hp.pow_dvd_iff_le_factorization (odd (f i)).pos.ne').mp hi
    have capE := hE (f i)
    omega

end

section
open Finset Filter
open scoped Topology

private theorem variable_order_obstruction :
    let contribution (n p : ℕ) : ℝ := 1+1/(p:ℝ)^n.factorization p
    let remainder (n : ℕ) (T : Finset ℕ) :=
      (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣1+2^n.factorization 2)
    ∀ {n t m A B : ℕ → ℕ} {c W J : ℕ}
    (unit : ∀ i, Erdos1052.IsUnitaryPerfect (n i))
    (odd : ∀ i, Odd (m i)) (rank : ∀ i, (m i).primeFactors.card ≤ W)
    (eq : ∀ i, (n i).factorization 2 = 2^(t i) * m i)
    (grow : Tendsto (fun i => (n i).factorization 2) atTop atTop)
    (bounded : ∀ p, p.Prime → Odd p → ∃ E, ∀ i, (m i).factorization p ≤ E)
    (T : Finset ℕ) (fixed : ∀ i, T ⊆ (n i).primeFactors.erase 2)
    (block : ∀ i, ∏ p∈T,p^(n i).factorization p = c)
    (pos : ∀ i, 0 < B i) (cap : ∀ i, B i ≤ J)
    (ratio : ∀ i, (A i : ℝ) / B i = ∏ p∈remainder (n i) T, contribution (n i) p),
    False := by
  intro contribution remainder n t m A B c W J unit odd rank eq grow bounded T fixed block pos cap ratio
  let seed (t m : ℕ) := (1+(2:ℕ)^(2^t*m)).primeFactors
  classical
  by_cases constant : ∃ k, ∃ᶠ i in atTop, t i = k
  · obtain ⟨k,hk⟩ := constant
    obtain ⟨f,mono,constant⟩ := extraction_of_frequently_atTop hk
    have eq' (i : ℕ) : (n (f i)).factorization 2 = 2^k*m (f i) := by rw [eq,constant i]
    refine fixed_order_obstruction (n := n ∘ f) (m := m ∘ f) (fun i => unit _) (fun i => odd _)
      (fun i => rank _) eq' (grow.comp mono.tendsto_atTop) ?_ T (fun i => fixed _)
      (A ∘ f) (B ∘ f) (fun i => pos _) (fun i => cap _) ?_
    · intro p hp ho
      obtain ⟨E,hE⟩ := bounded p hp ho
      exact ⟨E,fun i => hE _⟩
    · intro i
      have rem : remainder (n (f i)) T = (n (f i)).primeFactors.erase 2 \ (T ∪ seed k (m (f i))) := by
        ext p
        simp only [remainder,mem_filter,Finset.mem_sdiff,Finset.mem_union,seed,eq' i,Nat.mem_primeFactors]
        have nz : 1 + (2:ℕ)^(2^k*m (f i)) ≠ 0 := by positivity
        constructor
        · rintro ⟨⟨ha,hb⟩,hc⟩
          exact ⟨ha,fun h => h.elim hb (fun z => hc z.2.1)⟩
        · rintro ⟨ha,hb⟩
          exact ⟨⟨ha,fun h => hb (Or.inl h)⟩,fun d => hb (Or.inr
            ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp ha).2,d,nz⟩)⟩
      have rr := ratio (f i)
      rw [rem] at rr
      exact rr
  · have tg : Tendsto t atTop atTop := by
      apply tendsto_atTop.mpr
      intro K
      have ev : ∀ k ∈ range K, ∀ᶠ i in atTop, t i ≠ k := fun k _ => by
        simpa only [←Filter.not_frequently] using (show ¬∃ᶠ i in atTop,t i=k from fun h => constant ⟨k,h⟩)
      filter_upwards [(eventually_all_finset _).mpr ev] with i h
      by_contra! bad
      exact h (t i) (mem_range.mpr bad) rfl
    let K := ∏p∈T,(1+p^c.factorization p)
    have cp : 0<c := by
      rw [←block 0]
      exact prod_pos fun p mp => pow_pos (Nat.prime_of_mem_primeFactors (mem_erase.mp (fixed 0 mp)).2).pos _
    let E (i : ℕ) := 2*(3:ℝ)^W/Real.sqrt ((2:ℝ)^(t i+1))
    let b (i : ℕ) := 1/(2:ℝ)^(n i).factorization 2
    have power := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
    have E0 : Tendsto E atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (power.comp ((tendsto_add_atTop_nat 1).comp tg)))
    have b0 : Tendsto b atTop (𝓝 0) := tendsto_const_nhds.div_atTop (power.comp grow)
    have cv : Tendsto (fun i => (2*(c:ℝ)*J)*(b i+E i)) atTop (𝓝 0) := by
      simpa using (b0.add E0).const_mul (2*(c:ℝ)*J)
    have lower (i : ℕ) : 1 ≤ (2*(c:ℝ)*J)*(b i+E i) := by
      have val : ((K:ℝ)/c)*(∏p∈remainder (n i) T,contribution (n i) p) =
          ((K*A i:ℕ):ℝ)/(c*B i:ℕ) := by rw [←ratio]; push_cast; ring
      have bound := denominator_bound (unit i) T (fixed i) (block i) (eq i) (odd i) (Nat.mul_pos cp (pos i)) val
      push_cast at bound
      rw [←mul_assoc] at bound
      apply bound.trans
      dsimp [E,b]
      gcongr <;> first | exact cap i | exact rank i | exact_mod_cast cap i | norm_num
    exact (by norm_num : ¬(1:ℝ)≤0) (ge_of_tendsto cv (Eventually.of_forall lower))

end

open Finset Filter
open scoped Topology

/-- Bound the number of distinct primes of the odd part of the binary exponent. -/
def H1 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c → ∀ t m : ℕ, Odd m → padicValNat 2 n = 2^t*m → m.primeFactors.card ≤ W

/-- For each fixed odd prime, bound its valuation in the odd part of the binary exponent. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∀ p : ℕ, p.Prime → Odd p → ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c → ∀ t m : ℕ, Odd m → padicValNat 2 n = 2^t*m → m.factorization p ≤ E

/-- Bound the reduced denominator of the residual Euler product. An arbitrary positive denominator at most J is equivalent. -/
def H3 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c → ∃ A B : ℕ, 0 < B ∧ B ≤ J ∧ (A:ℝ)/B =
      ∏ p ∈ ((n.primeFactors.erase 2 \ T).filter (fun q => ¬q ∣ 1+2^n.factorization 2)),
        (1+1/((p:ℝ)^n.factorization p))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3.H2 := by
  classical
  intro rank valuations denom T minimal c
  let F (n : ℕ) (S : Finset ℕ) : Prop :=
    (Erdos1052.IsUnitaryPerfect n) ∧
    (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
    ((∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)) ∧
    ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)) ∧
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    (4 ∣ padicValNat 2 n) ∧
    (3 ∣ n) ∧
    (5 ∣ n) ∧
    (7 ∣ n) ∧
    (19 ∣ n) ∧
    ((∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))) ∧
    (16 ∣ padicValNat 2 n) ∧
    (padicValNat 2 n % 64 ≠ 32) ∧
    (31 ∣ n) ∧
    ((∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)) ∧
    (223 ∣ n) ∧
    (607 ∣ n) ∧
    (48 ≤ padicValNat 2 n) ∧
    (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
  let G (n : ℕ) : Prop := ∃ S, F n S ∧ T ⊆ S ∧ (∏ p ∈ T,p^n.factorization p) = c
  obtain ⟨W,rW⟩ := rank T minimal c
  obtain ⟨J,rJ⟩ := denom T minimal c
  have sufficient : ∃ L : ℕ, ∀ n, G n → padicValNat 2 n ≤ L := by
    by_contra! fail
    choose n fam high using fail
    have unit (i : ℕ) : Erdos1052.IsUnitaryPerfect (n i) := by
      obtain ⟨S,h,_,_⟩ := fam i
      exact h.1
    have va (i : ℕ) : (n i).factorization 2 = padicValNat 2 (n i) := Nat.factorization_def _ Nat.prime_two
    have pos (i : ℕ) : padicValNat 2 (n i) ≠ 0 := by have := high i; omega
    choose t m odd exp using fun i => Nat.exists_eq_two_pow_mul_odd (pos i)
    have exp' (i : ℕ) : (n i).factorization 2 = 2^(t i)*m i := (va i).trans (exp i)
    have grow : Tendsto (fun i => (n i).factorization 2) atTop atTop :=
      tendsto_atTop_mono (fun i => (high i).le.trans (va i).ge) tendsto_id
    have inside (i : ℕ) : T ⊆ (n i).primeFactors.erase 2 := by
      obtain ⟨S,⟨u, nsq, spec, ad, thin, d4, d3, d5, d7, d19, res, d16, r64, d31, white, d223, d607, lo, thick⟩,sub,bl⟩ := fam i
      intro q mq
      obtain ⟨pr,ne,dv⟩ := (spec q).mp (sub mq)
      exact mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self q two_ne_zero).trans dv,u.2.ne'⟩⟩
    have block (i : ℕ) : ∏ p ∈ T,p^(n i).factorization p = c := by
      obtain ⟨S,_,_,bl⟩ := fam i
      exact bl
    have bound (i : ℕ) : (m i).primeFactors.card ≤ W := by
      obtain ⟨S,⟨u, nsq, spec, ad, thin, d4, d3, d5, d7, d19, res, d16, r64, d31, white, d223, d607, lo, thick⟩,sub,bl⟩ := fam i
      exact rW (n i) u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl (t i) (m i) (odd i) (exp i)
    have pv (p : ℕ) (hp : p.Prime) (ho : Odd p) : ∃ E, ∀ i, (m i).factorization p ≤ E := by
      obtain ⟨E,hE⟩ := valuations T minimal c p hp ho
      refine ⟨E,?_⟩
      intro i
      obtain ⟨S,⟨u, nsq, spec, ad, thin, d4, d3, d5, d7, d19, res, d16, r64, d31, white, d223, d607, lo, thick⟩,sub,bl⟩ := fam i
      exact hE (n i) u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl (t i) (m i) (odd i) (exp i)
    have rat (i : ℕ) : ∃ A B : ℕ, 0 < B ∧ B ≤ J ∧ (A:ℝ)/B =
        ∏ p ∈ (((n i).primeFactors.erase 2 \ T).filter (fun q => ¬q ∣ 1+2^(n i).factorization 2)),
          (1+1/((p:ℝ)^(n i).factorization p)) := by
      obtain ⟨S,⟨u, nsq, spec, ad, thin, d4, d3, d5, d7, d19, res, d16, r64, d31, white, d223, d607, lo, thick⟩,sub,bl⟩ := fam i
      exact rJ (n i) u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl
    choose A B bp limit ratio using rat
    exact variable_order_obstruction unit odd bound exp' grow pv T inside block bp limit ratio
  obtain ⟨L,hL⟩ := sufficient
  refine ⟨L,?_⟩
  intro n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl
  exact hL n ⟨S,⟨u, nsq, spec, ad, thin, d4, d3, d5, d7, d19, res, d16, r64, d31, white, d223, d607, lo, thick⟩,sub,bl⟩
set_option maxHeartbeats 2000000 in
/-- The three subsidiary arithmetic bounds also follow from the parent bound.
A bounded binary exponent bounds the number of prime factors, so fixed-rank
finiteness bounds all candidates. This supplies a denominator for H3. -/
theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3.H2) : H1 ∧ H2 ∧ H3 := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro T minimal c
    obtain ⟨L,hL⟩ := parent T minimal c
    refine ⟨(range (L+1)).sup (fun m : ℕ => m.primeFactors.card),?_⟩
    intro n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl t m odd exp
    have b := hL n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl
    have le : m ≤ 2^t*m := Nat.le_mul_of_pos_left m (by positivity)
    exact le_sup (f:=fun m : ℕ => m.primeFactors.card) (mem_range.mpr (Nat.lt_succ_of_le (le.trans (exp ▸ b))))
  · intro T minimal c p _ _
    obtain ⟨L,hL⟩ := parent T minimal c
    refine ⟨L,?_⟩
    intro n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl t m odd exp
    have b := hL n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl
    have le : m ≤ 2^t*m := Nat.le_mul_of_pos_left m (by positivity)
    exact (Nat.factorization_lt p odd.pos.ne').le.trans (le.trans (exp ▸ b))
  · intro T minimal c
    obtain ⟨L,hL⟩ := parent T minimal c
    let V := ⋃ k ∈ Set.Iic (L+2), {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=k}
    have fin : V.Finite := (Set.finite_Iic _).biUnion (fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)
    refine ⟨fin.toFinset.sup id,?_⟩
    intro n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl
    have b := hL n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl
    have mem : n ∈ V := by
      apply Set.mem_iUnion.mpr
      refine ⟨n.primeFactors.card, Set.mem_iUnion.mpr ⟨?_,u,rfl⟩⟩
      exact (OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le u).trans (Nat.add_le_add_right b 2)
    have maxn : n ≤ fin.toFinset.sup id := le_sup (f:=id) (fin.mem_toFinset.mpr mem)
    let D := (n.primeFactors.erase 2 \ T).filter (fun q => ¬q ∣ 1+2^n.factorization 2)
    have inc : D ⊆ n.primeFactors := fun q mq => (mem_erase.mp (Finset.mem_sdiff.mp (mem_filter.mp mq).1).1).2
    have pr (q : ℕ) (mq : q∈D) := Nat.prime_of_mem_primeFactors (inc mq)
    refine ⟨∏q∈D,(1+q^n.factorization q),∏q∈D,q^n.factorization q,
      prod_pos (fun q mq => pow_pos (pr q mq).pos _),?_,(prod_ratio D pr).symm⟩
    apply le_trans _ maxn
    apply Nat.le_of_dvd u.2
    have div := prod_dvd_prod_of_subset _ _ (fun q => q^n.factorization q) inc
    rwa [OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self u.2.ne'] at div

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1
