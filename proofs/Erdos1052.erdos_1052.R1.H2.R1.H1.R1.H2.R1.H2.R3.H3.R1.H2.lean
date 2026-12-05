import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R1
import Mathlib

/-! A uniform bound of ten for every prime q >= 53 in the binary exponent
when its dyadic level is one and the only repeated odd component is 5^4.
The Mersenne-leaf estimate adapts the argument of VestigeClub, PR 52757. -/

namespace UnitarySourcePartition

open Finset
open scoped ArithmeticFunction.Omega

/-- Each source absorbs a disjoint group of simple primes. Its remaining
factor is integral, and the product of all remaining factors is exactly D. -/
theorem partition {I : Type*} [Fintype I] (P : Finset ℕ) (C : I → ℕ) {D : ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (∏ i, C i) * (∏ p ∈ P, (p+1)) = D * ∏ p ∈ P, p) :
    ∃ (T : I → Finset ℕ) (Z : I → ℕ),
      (∀ i, T i ⊆ P) ∧ (∀ p ∈ P, ∃! i, p ∈ T i) ∧
      (∀ i, C i * (∏ p ∈ T i, (p+1)) = Z i * ∏ p ∈ T i, p) ∧
      (∏ i, Z i) = D := by
  classical
  induction P using Finset.induction_on_max generalizing C with
  | empty =>
    exact ⟨fun _ => ∅, C, by simp, by simp, by simp, by simpa using balance⟩
  | insert p P above ih =>
    have fresh : p ∉ P := fun h => (Nat.lt_irrefl p) (above p h)
    obtain ⟨prime,odd⟩ := primes p (mem_insert_self ..)
    have entries (r : ℕ) (hr : r ∈ P) := primes r (mem_insert_of_mem hr)
    rw [prod_insert fresh, prod_insert fresh] at balance
    have missing (r : ℕ) (hr : r ∈ P) : ¬ p ∣ r+1 := by
      intro dvd
      have lt := above r hr
      have le := Nat.le_of_dvd (Nat.succ_pos r) dvd
      have hp := prime.eq_two_or_odd
      have ht := (entries r hr).1.eq_two_or_odd
      have rp := (entries r hr).2
      omega
    have divides : p ∣ (∏ i, C i) * ((p+1)*(∏ r ∈ P,(r+1))) :=
      balance ▸ dvd_mul_of_dvd_right (dvd_mul_right p _) _
    have root : p ∣ ∏ i, C i := by
      rcases prime.dvd_mul.mp divides with hd | hd
      · exact hd
      rcases prime.dvd_mul.mp hd with hd | hd
      · have := Nat.dvd_sub hd (dvd_refl p)
        exact False.elim (prime.not_dvd_one (by simpa using this))
      · obtain ⟨r,hr,hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp hd
        exact False.elim (missing r hr hd)
    obtain ⟨i,_,k,hk⟩ := (prime.prime.dvd_finsetProd_iff _).mp root
    let C' := Function.update C i (k*(p+1))
    have moved : (∏ j,C' j)*p = (∏ j,C j)*(p+1) := by
      rw [show (∏ j,C' j) = k*(p+1)*∏ j ∈ univ.erase i,C j by
        simpa [C',Finset.sdiff_singleton_eq_erase] using
          (prod_update_of_mem (mem_univ i) C (k*(p+1)))]
      rw [←mul_prod_erase univ C (mem_univ i),hk]
      ring
    have smaller : (∏ j,C' j)*(∏ r ∈ P,(r+1)) = D*∏ r ∈ P,r := by
      apply Nat.eq_of_mul_eq_mul_left prime.pos
      calc p*((∏ j,C' j)*(∏ r ∈ P,(r+1))) =
            ((∏ j,C' j)*p)*(∏ r ∈ P,(r+1)) := by ring
        _ = (∏ j,C j)*((p+1)*(∏ r ∈ P,(r+1))) := by rw [moved]; ring
        _ = D*(p*(∏ r ∈ P,r)) := balance
        _ = p*(D*∏ r ∈ P,r) := by ring
    obtain ⟨U,Z,sub,part,eq,total⟩ := ih C' entries smaller
    let T := Function.update U i (insert p (U i))
    have memT (j : I) (q : ℕ) : q ∈ T j ↔ q ∈ U j ∨ (j=i ∧ q=p) := by
      by_cases hj : j=i
      · subst j; simp [T,or_comm]
      · simp [T,hj]
    refine ⟨T,Z,?_,?_,?_,total⟩
    · intro j q hq
      rcases (memT j q).mp hq with h | ⟨_,rfl⟩
      · exact mem_insert_of_mem (sub j h)
      · exact mem_insert_self ..
    · intro q hq
      rcases mem_insert.mp hq with same | hq
      · subst q
        exact ⟨i,(memT i p).mpr (Or.inr ⟨rfl,rfl⟩),fun j hj =>
          ((memT j p).mp hj).elim (fun h => False.elim (fresh (sub j h))) And.left⟩
      · obtain ⟨j,hj,only⟩ := part q hq
        exact ⟨j,(memT j q).mpr (Or.inl hj),fun t ht =>
          only t (((memT t q).mp ht).elim id (fun h => False.elim (fresh (h.2 ▸ hq))))⟩
    · intro j
      by_cases hj : j=i
      · subst j
        have prev := eq i
        simp [C'] at prev
        have newp : p ∉ U i := fun h => fresh (sub i h)
        simp only [T,Function.update_self,prod_insert newp,hk]
        calc p*k*((p+1)*(∏ r ∈ U i,(r+1))) = p*(k*(p+1)*(∏ r ∈ U i,(r+1))) := by ring
          _ = Z i*(p*∏ r ∈ U i,r) := by rw [prev]; ring
      · simpa [C',T,Function.update_of_ne hj] using eq j

private theorem prod_odd_part {I : Type*} (S : Finset I) (Z : I → ℕ) :
    ordCompl[2] (∏ i ∈ S,Z i) = ∏ i ∈ S,ordCompl[2] (Z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp only [prod_insert hi,Nat.ordCompl_mul,ih]

/-- After removing powers of two, the remaining budgets multiply to c.
Their numbers of prime factors, counted with multiplicity, add to Ω(c). -/
theorem odd_budget {I : Type*} [Fintype I] {Z : I → ℕ} {a c : ℕ}
    (odd : Odd c) (total : (∏ i,Z i)=2^a*c) :
    (∏ i,ordCompl[2] (Z i))=c ∧ (∑ i,Ω (ordCompl[2] (Z i)))=Ω c := by
  have prod : (∏ i,ordCompl[2] (Z i))=c := by
    rw [←prod_odd_part,total,Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two odd.not_two_dvd_nat]
  refine ⟨prod,?_⟩
  let f (i : I) := ordCompl[2] (Z i)
  have nc : c ≠ 0 := by obtain ⟨k,hk⟩ := odd; omega
  have nz : (∏ i,f i) ≠ 0 := prod ▸ nc
  have add (S : Finset I) (good : (∏ i ∈ S,f i) ≠ 0) :
      (∑ i ∈ S,Ω (f i))=Ω (∏ i ∈ S,f i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [prod_insert hi] at good
      have g := mul_ne_zero_iff.mp good
      rw [sum_insert hi,prod_insert hi,ArithmeticFunction.cardFactors_mul g.1 g.2,ih g.2]
  exact (add univ nz).trans (congrArg ArithmeticFunction.cardFactors prod)

/-- If a component has a power of two as its remaining factor, every odd
prime supplied by a successor belongs to the component, with a unique supplier. -/
theorem dyadic_closed {C t : ℕ} {T : Finset ℕ}
    (entries : ∀ p ∈ T,p.Prime ∧ p ≠ 2)
    (balance : C*(∏ r ∈ T,(r+1))=2^t*∏ r ∈ T,r) :
    (∀ r ∈ T,∀ q,q.Prime → q ≠ 2 → q ∣ r+1 → q ∈ T) ∧
    (∀ q ∈ T,∀ r ∈ T,∀ s ∈ T,q ∣ r+1 → q ∣ s+1 → r=s) := by
  classical
  have cop {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : q.Coprime (2^t) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr h2).pow_right t
  constructor
  · intro r hr q prime h2 hd
    have d := (hd.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left C
    rw [balance] at d
    obtain ⟨p,hp,hqp⟩ := (prime.prime.dvd_finsetProd_iff _).mp ((cop prime h2).dvd_of_dvd_mul_left d)
    exact (Nat.prime_dvd_prime_iff_eq prime (entries p hp).1).mp hqp ▸ hp
  · intro q hq r hr s hs h1 h2
    by_contra different
    have subset : ({r,s} : Finset ℕ) ⊆ T := by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · exact h ▸ hr
      · exact (mem_singleton.mp h) ▸ hs
    have d := prod_dvd_prod_of_subset {r,s} T (fun p : ℕ => p+1) subset
    rw [prod_pair different] at d
    have whole := ((mul_dvd_mul h1 h2).trans d).mul_left C
    rw [balance] at whole
    obtain ⟨pr,odd⟩ := entries q hq
    have bad := ((cop pr odd).mul_left (cop pr odd)).dvd_of_dvd_mul_left whole
    have sf : Squarefree (∏ p ∈ T,p) := Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp r hr ne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (entries p hp).1 (entries r hr).1).mpr ne)) (fun p hp => (entries p hp).1.squarefree)
    exact Nat.squarefree_iff_prime_squarefree.mp sf q pr bad

end UnitarySourcePartition

namespace UnitaryLayerBudget
namespace ForestMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

/- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

/- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_zero_component {b u : ℕ} (hc : ¬(b+1).Prime) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  rcases Nat.even_or_odd b with hb | odd
  swap
  · have ht := leaf_bound odd hb3 L (fun q hq =>
      ⟨(leaves q hq).1,hlarge q hq,(leaves q hq).2⟩)
    exact (not_le_of_gt (required_exceeds B hB u hu)) (value ▸ graham.trans ht)
  have next (q : ℕ) (hq : q∈L) : 2^(b+1) < q := by
    obtain ⟨e,he⟩ := (leaves q hq).2
    have big := hlarge q hq
    have epos : b < e := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have ep : e.Prime := Nat.Prime.of_mersenne (show (mersenne e).Prime by
      have eq : mersenne e=q := by unfold mersenne; omega
      rw [eq]; exact (leaves q hq).1)
    have ele : b+1 < e := by
      by_contra! le
      apply hc
      rwa [show b+1=e by omega]
    have powle := Nat.pow_le_pow_right (by decide : 0<2) (show b+2≤e by omega)
    rw [show b+2=(b+1)+1 by omega,pow_succ] at powle
    have twole : 2≤2^(b+1) := by rw [pow_succ]; have := Nat.one_le_pow b 2 (by decide); omega
    omega
  have ho : Odd (b+1) := by simpa using hb.add_odd (by decide : Odd 1)
  have ht := leaf_bound ho (by omega) L (fun q hq =>
    ⟨(leaves q hq).1,next q hq,(leaves q hq).2⟩)
  have weaker : (4*(2:ℚ)^(b+1))/(4*(2:ℚ)^(b+1)-3) ≤ 4*B/(4*B-3) := by
    rw [pow_succ]
    change 4*(B*2)/(4*(B*2)-3) ≤ 4*B/(4*B-3)
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hA := graham.trans (ht.trans weaker)
  linarith [required_exceeds B hB u hu]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

/- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_zero_forest {b u : ℕ} (hc : ¬(b+1).Prime) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component hc hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end ForestMersenneTail
open scoped BigOperators

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A factor strictly between one half and two can be an integer power of two
only when it is one. -/
theorem eq_reciprocal_of_dyadic {t d : ℕ} {A F : ℚ} (hA : 1 ≤ A) (hAs : A < 2)
    (hF : 1/2 < F) (hFs : F ≤ 1)
    (value : A*F*(2:ℚ)^d=2^t) : A = 1/F := by
  have hFp : 0 < F := by linarith
  have hupper : A*F < 2 := by
    have h := mul_le_mul_of_nonneg_left hFs (show 0 ≤ A by linarith)
    linarith
  have hlower : 1/2 < A*F := hF.trans_le (le_mul_of_one_le_left hFp.le hA)
  have he : d=t := by
    rcases lt_trichotomy d t with h | e | h
    · have hpow : (2:ℚ)^(d+1) ≤ 2^t :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ, ←value] at hpow
      have hlt := mul_lt_mul_of_pos_right hupper (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow]
    · exact e
    · have hpow : (2:ℚ)^(t+1) ≤ 2^d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hpow
      have hlt := mul_lt_mul_of_pos_right hlower (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow,value]
  rw [he] at value
  apply (eq_div_iff hFp.ne').mpr
  apply mul_right_cancel₀ (show (2:ℚ)^t ≠ 0 by positivity)
  simpa using value

namespace GeometricQuotient

def bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_pos (n : ℕ) : 0 < bump n := by
  unfold bump
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_one (n : ℕ) : 1 ≤ bump n := by
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_spec (n : ℕ) : bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  unfold bump
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_anti {a b : ℕ} (h : a ≤ b) : bump b ≤ bump a := by
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

def corr (b u : ℕ) : ℚ := bump (b * u) / bump b

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem corr_bounds {b u : ℕ} (hb : 3 ≤ b) (hu : 2 ≤ u) :
    8 / 9 ≤ corr b u ∧ corr b u ≤ 1 := by
  have hbound : bump b ≤ 9/8 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal (b u : ℕ) :
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  simp [corr, bump, pow_mul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem step_scalar {b u c : ℕ} (hu : 2 ≤ u)
    (hc : 2^(b*u)+1 = (2^b+1)*c) :
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    simpa only [bump_spec] using hcast
  rw [←degrees] at v
  have vv : (c:ℚ)*bump b = bump (b*u)*(2:ℚ)^(b*u-b) := by
    apply mul_right_cancel₀ (show (2:ℚ)^b ≠ 0 by positivity)
    calc _ = (bump b*(2:ℚ)^b)*(c:ℚ) := by ring
      _ = bump (b*u)*((2:ℚ)^b*(2:ℚ)^(b*u-b)) := v.symm
      _ = _ := by ring
  calc (c:ℚ) = (bump (b*u)*(2:ℚ)^(b*u-b))/bump b :=
          (eq_div_iff (bump_pos b).ne').2 vv
    _ = _ := by unfold corr; ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  have hd : (2^b+1 : ℕ) ∣ 2^(b*u)+1 := by
    simpa only [one_pow, ←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc⟩

end GeometricQuotient

end UnitaryLayerBudget

namespace UnitaryFermatSieve

/-- Each distinct composite exponent from a prime-power layer costs a unit. -/
def Budget (B q e h : ℕ) : Prop :=
  ∀ I : Finset ℕ, (∀ j ∈ I, j < e ∧ ¬(B*q^j+1).Prime) → I.card ≤ h

theorem periodic_bound {B q e h L start period : ℕ}
    (budget : Budget B q e h) (pos : 0 < period) (modulus : 1 < L)
    (seed : L ∣ B*q^start+1) (proper : L < B*q^start+1)
    (cycle : q^period ≡ 1 [MOD L]) (base : 0 < q) :
    e ≤ start+period*h := by
  classical
  by_contra! large
  let f (t : ℕ) := start+period*t
  have inject : Function.Injective f := by
    intro t u eq
    apply Nat.eq_of_mul_eq_mul_left pos
    exact Nat.add_left_cancel eq
  let I := (Finset.range (h+1)).image f
  have cardI : I.card=h+1 := by
    dsimp [I]
    rw [Finset.card_image_of_injective _ inject,Finset.card_range]
  have caps := budget I (by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
    have t_le : t≤h := by have := Finset.mem_range.mp ht; omega
    have bounded := Nat.mul_le_mul_left period t_le
    refine ⟨by dsimp [f]; omega,?_⟩
    have modpow : q^(period*t) ≡ 1 [MOD L] := by
      simpa only [pow_mul,one_pow] using cycle.pow t
    have md : B*q^(f t)+1 ≡ B*q^start+1 [MOD L] := by
      dsimp [f]; rw [pow_add,←mul_assoc]
      simpa only [mul_one] using (modpow.mul_left (B*q^start)).add_right 1
    have divides : L ∣ B*q^(f t)+1 := (Nat.modEq_zero_iff_dvd.mp
      (md.trans (Nat.modEq_zero_iff_dvd.mpr seed)))
    have monotone := Nat.mul_le_mul_left B (Nat.pow_le_pow_right base (show start ≤ f t by
      dsimp [f]; omega))
    intro prime
    rcases (Nat.dvd_prime prime).mp divides with equal | equal <;> omega)
  omega

end UnitaryFermatSieve

namespace UnitaryLayerBudget

open Finset UnitarySourcePartition
open scoped ArithmeticFunction.Omega

private theorem abundance {T : Finset ℕ} (hT : ∀ p ∈ T,p.Prime) :
    (∏ p ∈ T,(1+1/(p:ℚ))) =
    ((∏ p ∈ T,(p+1) : ℕ):ℚ)/((∏ p ∈ T,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have pos : (0:ℚ)<p := by exact_mod_cast (hT p hp).pos
  field_simp

/-- Each geometric quotient at a composite Mersenne exponent consumes an
odd prime factor of its integral remainder. -/
theorem charged {T : Finset ℕ} {C Z m u : ℕ}
    (primes : ∀ p ∈ T,p.Prime ∧ p ≠ 2)
    (balance : C*(∏ p ∈ T,(p+1))=Z*∏ p ∈ T,p)
    (ab : (∏ p ∈ T,(1+1/(p:ℚ)))<2)
    (eq : 2^(m*u)+1=(2^m+1)*C)
    (large : 3 ≤ m) (composite : ¬(m+1).Prime)
    (hu : 2 ≤ u) (nz : Z ≠ 0) : 1 ≤ Ω (ordCompl[2] Z) := by
  by_contra! low
  have pos := Nat.ordCompl_pos 2 nz
  have ho : ordCompl[2] Z=1 := by
    by_contra hn
    have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1<ordCompl[2] Z by omega)
    omega
  let t := Z.factorization 2
  have dz : Z=2^t := by
    have fact := Nat.ordProj_mul_ordCompl_eq_self Z 2
    rw [ho,mul_one] at fact
    exact fact.symm
  rw [dz] at balance
  obtain ⟨closed,unique⟩ := dyadic_closed primes balance
  let A : ℚ := ∏ p ∈ T,(1+1/(p:ℚ))
  have obs : A ≠ 1 / GeometricQuotient.corr m u := by
    rw [GeometricQuotient.reciprocal]
    exact ForestMersenneTail.no_zero_forest composite large hu T primes closed unique
  have big : 1 ≤ A := Finset.one_le_prod (fun p _ =>
    le_add_of_nonneg_right (show (0:ℚ)≤1/p by positivity))
  have prodpos : 0<∏ p ∈ T,p := Finset.prod_pos (fun p hp => (primes p hp).1.pos)
  have raw : A * (C:ℚ) = 2^t := by
    dsimp only [A]
    rw [abundance (fun p hp => (primes p hp).1)]
    have eqQ : (C:ℚ)*((∏ p ∈ T,(p+1) : ℕ):ℚ) =
        (2:ℚ)^t*((∏ p ∈ T,p : ℕ):ℚ) := by exact_mod_cast balance
    have posQ : ((∏ p ∈ T,p : ℕ):ℚ) ≠ 0 := by exact_mod_cast prodpos.ne'
    field_simp
    linarith only [eqQ]
  have vv : A*GeometricQuotient.corr m u*(2:ℚ)^(m*u-m) = 2^t := by
    rw [mul_assoc,←GeometricQuotient.step_scalar hu eq]
    exact raw
  have bounds := GeometricQuotient.corr_bounds large hu
  exact obs (eq_reciprocal_of_dyadic big ab (by linarith [bounds.1]) bounds.2 vv)

private def block (m q : ℕ) := (2^(m*q)+1)/(2^m+1)

private theorem block_eq (m : ℕ) {q : ℕ} (odd : Odd q) :
    2^(m*q)+1=(2^m+1)*block m q := by
  obtain ⟨v,hv⟩ := GeometricQuotient.extract_step m odd
  simp [block,hv]

private theorem telescope (B : ℕ) {q : ℕ} (odd : Odd q) (e : ℕ) :
    (2^B+1)*(∏ j ∈ range e,block (B*q^j) q) = 2^(B*q^e)+1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [prod_range_succ,←mul_assoc,ih,pow_succ,←mul_assoc,←block_eq _ odd]

/-- The repeated odd core limits the number of composite exponents among
all quasi-geometric stages between B and B q^e. -/
theorem budget_from_balance {a B q e v H c : ℕ} {P : Finset ℕ}
    (pe : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (oddCore : Odd c) (coreLe : c ≤ H)
    (E : ((2^a+1)*H)*(∏ p ∈ P,(p+1))=2^(a+1)*c*(∏ p ∈ P,p))
    (av : a=(B*q^e)*v) (vo : Odd v) (qo : Odd q) (qp : 2≤q)
    (bp : 1≤B) : UnitaryFermatSieve.Budget B q e (Ω c) := by
  classical
  obtain ⟨R,hR⟩ := GeometricQuotient.extract_step (B*q^e) vo
  rw [←av] at hR
  let C : Fin (e+1) → ℕ := Fin.cons (H*R*(2^B+1)) (fun j : Fin e => block (B*q^j.val) q)
  have source : (∏i,C i)=(2^a+1)*H := by
    rw [Fin.prod_univ_succ]
    simp only [C,Fin.cons_zero,Fin.cons_succ]
    rw [Fin.prod_univ_eq_prod_range (fun j => block (B*q^j) q),mul_assoc,
      telescope B qo e,hR]
    ring
  obtain ⟨T,Z,sub,_,eq,total⟩ := partition P C pe (source ▸ E)
  have cap := (odd_budget oddCore total).2
  have cp : 0<c := by obtain ⟨k,hk⟩ := oddCore; omega
  have nz (i : Fin (e+1)) : Z i ≠ 0 := by
    intro zero
    have := Finset.prod_eq_zero (mem_univ i) zero
    rw [total] at this
    exact (Nat.mul_pos (by positivity) cp).ne' this
  have allab : (∏ p ∈ P,(1+1/(p:ℚ)))<2 := by
    have pp : 0<∏ p ∈ P,p := prod_pos fun p hp => (pe p hp).1.pos
    rw [abundance (fun p hp => (pe p hp).1)]
    apply (div_lt_iff₀ (by exact_mod_cast pp)).mpr
    suffices hn : (∏ p ∈ P,(p+1))<2*(∏ p ∈ P,p) by exact_mod_cast hn
    by_contra! h
    have s : 2^(a+1)*c<(2^a+1)*H*2 := by
      rw [pow_succ]
      nlinarith only [Nat.mul_le_mul_left (2^a) coreLe,coreLe,cp]
    have hl := Nat.mul_lt_mul_of_pos_right s pp
    have hr := Nat.mul_le_mul_left ((2^a+1)*H) h
    rw [E] at hr
    nlinarith only [hl,hr]
  let cost (i : Fin (e+1)) := Ω (ordCompl[2] (Z i))
  intro J hJ
  let f : (↑J : Type) ↪ Fin (e+1) :=
    ⟨fun j => (⟨j.val,(hJ j.val j.property).1⟩ : Fin e).succ,
      fun j k eq => Subtype.ext (Nat.succ.inj (congrArg Fin.val eq))⟩
  have positive (i : Fin (e+1)) (hi : i ∈ univ.map f) : 1 ≤ cost i := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    let m := B*q^j.val
    have bound := hJ j.val j.property
    have ample : 1 ≤ m := by
      have := Nat.mul_le_mul_left B (Nat.one_le_pow j.val q (by omega))
      dsimp [m]; omega
    have big : 3 ≤ m := by
      by_contra! lt
      have comp : ¬(m+1).Prime := bound.2
      have cases : m=1 ∨ m=2 := by omega
      rcases cases with h | h <;> rw [h] at comp <;> norm_num at comp
    apply charged (C:=C (f j)) (m:=m) (u:=q) (fun p hp => pe p (sub _ hp)) (eq _)
    · exact (prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) (sub _)
        (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))).trans_lt allab
    · have cc (k : Fin e) : C k.succ = block (B*q^k.val) q := Fin.cons_succ ..
      rw [show C (f j)=block m q from cc ⟨j.val,bound.1⟩]
      exact block_eq m qo
    · exact big
    · exact bound.2
    · exact qp
    · exact nz _
  have count : (univ.map f).card≤∑ i,cost i := calc
    (univ.map f).card = ∑ _ ∈ univ.map f,(1:ℕ) := by simp
    _ ≤ ∑ i ∈ univ.map f,cost i := sum_le_sum positive
    _ ≤ ∑ i,cost i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simpa [cost,cap] using count

end UnitaryLayerBudget

open UnitaryLayerBudget UnitaryFermatSieve
open scoped ArithmeticFunction.Omega

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R1.H2 := by
  intro q prime big
  refine ⟨10,?_⟩
  intro n hn hs five modulo _ _ _ _
  let a := padicValNat 2 n
  let e := a.factorization q
  change e ≤ 10
  change a % 4 = 2 at modulo
  obtain ⟨entries,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hs
  rw [five] at balance
  have qo := prime.odd_of_ne_two (by omega)
  have eq : a = 2*(a/2) := by omega
  have cop := ((Nat.coprime_primes prime Nat.prime_two).mpr (show q≠2 by omega)).pow_left e
  have power : q^e ∣ a := Nat.ordProj_dvd a q
  rw [eq] at power
  obtain ⟨v,hv⟩ := cop.dvd_of_dvd_mul_left power
  have odd : Odd (a/2) := ⟨a/4,by omega⟩
  rw [hv] at odd
  have vo : Odd v := (Nat.odd_mul.mp odd).2
  have shape : a=2*q^e*v := by
    calc a = 2*(a/2) := eq
      _ = 2*(q^e*v) := by rw [hv]
      _ = _ := by ring
  have budget := budget_from_balance entries (by decide : Odd (5^4 : ℕ))
    (by decide : (5:ℕ)^4 ≤ 1+5^4) balance shape vo qo (by omega) (by decide : 1≤2)
  have cycle : q^2 ≡ 1 [MOD 3] := Nat.ModEq.pow_card_sub_one_eq_one Nat.prime_three
    ((Nat.coprime_primes prime Nat.prime_three).mpr (by omega))
  have seed : 3 ∣ 2*q^2+1 := Nat.modEq_zero_iff_dvd.mp
    (((cycle.mul_left 2).add_right 1).trans (by decide))
  have gt : 3 < 2*q^2+1 := by nlinarith only [big,sq_nonneg (q:ℤ)]
  have bound := periodic_bound budget (by decide : 0<2) (by decide : 1<3) seed gt cycle prime.pos
  have four : Ω ((5:ℕ)^4) = 4 := ArithmeticFunction.cardFactors_apply_prime_pow (by decide)
  change e ≤ 2+2*Ω ((5:ℕ)^4) at bound
  rw [four] at bound
  exact bound
