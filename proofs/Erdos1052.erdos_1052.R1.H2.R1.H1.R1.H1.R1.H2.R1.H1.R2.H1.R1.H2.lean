import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1

/-!
An odd dyadic exponent above 2500 is prime under the exponent-eleven
unitary balance. It therefore has exactly one distinct prime factor.
-/

namespace E1052E11Composite

namespace BinarySourceComponent

open Finset

/- Group the simple primes descending from one divisor C of the binary source. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

/- After grouping, only two and three can occur outside the simple component. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

/- Factor a component product into its powers of two and three and its simple primes. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end BinarySourceComponent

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
theorem no_zero_component {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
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
  have ht := leaf_bound hb hb3 L (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hA : A ≤ 4*B/(4*B-3) := graham.trans ht
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

/- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_zero_forest {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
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
  apply no_zero_component hb hb3 hu L _ value hleaves _ path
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

namespace FourGeometricBlocks

/- A block of zero charge would have the reciprocal of its correction as its
abundance. The Mersenne-tail bound excludes precisely that value. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem positive_charge {v t d : ℕ} {A F : ℚ} (hA : 1 ≤ A) (hAs : A < 2)
    (hF : 1/2 < F) (hFs : F ≤ 1)
    (value : A*F*(2:ℚ)^d=3^v*2^t) (obstruction : A ≠ 1/F) : 1 ≤ v := by
  by_contra! hzero
  have hv : v=0 := by omega
  rw [hv,pow_zero,one_mul] at value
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
  apply obstruction
  apply (eq_div_iff hFp.ne').mpr
  apply mul_right_cancel₀ (show (2:ℚ)^t ≠ 0 by positivity)
  simpa using value

end FourGeometricBlocks

namespace E1052ElevenForced
open Finset

private def cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
private def weight (q : ℕ) : ℚ :=
  if q=3 then 1 else
  if q=7 then 1 else
  if q=5 then 128/97 else
  if q=19 then 320/291 else
  if q=37 then 304/291 else
  if q=73 then 296/291 else
  if q=23 then 18/17 else
  if q=47 then 36/35 else
  if q=31 then 256/243 else
  if q=61 then 248/243 else
  if q=127 then 96/95 else
  if q=53 then 36/35 else
  if q=71 then 48/47 else
  cap q
private def small : Finset ℕ := {3,7,5,19,37,73,23,47,31,61,127,53,71}
private def active : Finset ℕ := {5,19,37,73,23,47,31,61,127,53,71}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma cap_mono {q r : ℕ} (hq : 2 ≤ q) (hqr : q ≤ r) : cap r ≤ cap q := by
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have b : (q:ℚ) ≤ r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith : (0:ℚ)<r-1) (by linarith : (0:ℚ)<q-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma raw_le_cap {q : ℕ} (hq : 2 ≤ q) : 1+1/(q:ℚ) ≤ cap q := by
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have e : (1+1/(q:ℚ)) = ((q:ℚ)+1)/q := by field_simp
  unfold cap
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma weight_eq_of_not_small {p : ℕ} (hp : p ∉ small) : weight p=cap p := by
  simp only [small, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp_all [weight]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem weight_bounds {p : ℕ} (hprime : p.Prime) (h3 : p≠3) (h7 : p≠7) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p := by
  by_cases hs : p ∈ small
  · simp only [small, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight,cap] at *
  · rw [weight_eq_of_not_small hs]
    exact ⟨raw_le_cap hprime.two_le,le_rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem active_closed {c : ℕ} (h : c∈active) :
    (∀ k : Fin 8, (c*k.val-1).Prime → (1+1/(c:ℚ))*weight (c*k.val-1) ≤ weight c) ∧
    2 ≤ 8*c-1 ∧ (1+1/(c:ℚ))*cap (8*c-1) ≤ weight c := by
  simp only [active,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem weight_step {p c : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hc3 : c≠3) (hc7 : c≠7)
    (hd : c ∣ p+1) (hw : weight c ≠ cap c) :
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  have hs : c ∈ small := by
    by_contra h
    exact hw (weight_eq_of_not_small h)
  have ha : c ∈ active := by
    simp only [small,active,Finset.mem_insert,Finset.mem_singleton] at hs ⊢
    tauto
  have h := active_closed ha
  obtain ⟨k,hk⟩ := hd
  have eq : p=c*k-1 := by omega
  by_cases hb : k<8
  · have result := h.1 ⟨k,hb⟩
    change (c*k-1).Prime → (1+1/(c:ℚ))*weight (c*k-1) ≤ weight c at result
    rw [←eq] at result
    exact result hp
  · have mul := Nat.mul_le_mul_left c (by omega : 8≤k)
    rw [Nat.mul_comm c 8] at mul
    have d := (weight_bounds hp hp3 hp7).2.trans (cap_mono h.2.1 (by omega : 8*c-1≤p))
    exact (mul_le_mul_of_nonneg_left d (by positivity)).trans h.2.2

private def regularRate : ℚ := 95/94

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem regular_bound {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h5 : q≠5)
    (h7 : q≠7) (h11:q≠11) (h17:q≠17) (h23:q≠23) (h47:q≠47)
    (h3 : 3 ∣ q+1) (hs : ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3) :
    weight q ≤ regularRate^((q+1).factorization 3) := by
  by_cases hl : 191≤q
  · have wd := (weight_bounds hq (by omega) h7).2
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
    have hu : (1:ℚ) ≤ regularRate := by norm_num [regularRate]
    calc
      weight q ≤ cap 191 := wd.trans (cap_mono (by decide) hl)
      _ ≤ regularRate := by norm_num [cap, regularRate]
      _ = regularRate^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu hv
  · have check : ∀ p : Fin 191, p.val.Prime → p.val≠2 → p.val≠5 →
          p.val≠7 → p.val≠11 → p.val≠17 → p.val≠23 → p.val≠47 →
          3 ∣ p.val+1 → (∀ r ∈ (p.val+1).primeFactors, r=2 ∨ r=3) →
          weight p.val ≤ regularRate^((p.val+1).factorization 3) := by decide +kernel
    exact check ⟨q,by omega⟩ hq h2 h5 h7 h11 h17 h23 h47 h3 hs

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem mixed_bound (S : Finset ℕ)
    (roots : ∀ q ∈ S, q.Prime ∧ q≠2 ∧ q≠7 ∧ q≠11 ∧ q≠17 ∧ 3 ∣ q+1 ∧
        ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3)
    (budget : ∑ q ∈ S,(q+1).factorization 3 ≤ 7) :
    ∏ q ∈ S, weight q ≤ (128/97:ℚ)*(18/17)*(36/35)*regularRate^4 := by
  let v (q : ℕ) := (q+1).factorization 3
  let correction (p : ℕ) : ℚ := weight p / regularRate
  have hunit : (1:ℚ) ≤ regularRate := by norm_num [regularRate]
  have hfix : ∀ p ∈ ({5,23,47}:Finset ℕ), 1 ≤ correction p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num [correction,regularRate,weight]
  have hq (q : ℕ) (hq : q∈S) : weight q ≤ regularRate^(v q)*
      (if q=5 then correction 5 else 1)*(if q=23 then correction 23 else 1)*
      (if q=47 then correction 47 else 1) := by
    obtain ⟨pr,h2,h7,h11,h17,h3,hs⟩ := roots q hq
    by_cases a : q=5
    · subst q; decide +kernel
    by_cases b : q=23
    · subst q; decide +kernel
    by_cases c : q=47
    · subst q; decide +kernel
    simpa [a,b,c,v] using regular_bound pr h2 a h7 h11 h17 b c h3 hs
  have factor (p : ℕ) (hp : p ∈ ({5,23,47}:Finset ℕ)) :
      (∏ q ∈ S, if q=p then correction p else 1) ≤ correction p := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hfix p hp
  have ha := factor 5 (by decide)
  have hb := factor 23 (by decide)
  have hc := factor 47 (by decide)
  have hsum : (∏ q ∈ S,regularRate^(v q)) ≤ regularRate^7 := by
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ hunit budget
  have pos (p : ℕ) (hp : p∈({5,23,47}:Finset ℕ)) :
      0 ≤ ∏ q ∈ S, if q=p then correction p else 1 := by
    apply prod_nonneg; intro x hx; split <;> first | exact zero_le_one.trans (hfix p hp) | norm_num
  have posWeight (q : ℕ) (h : q ∈ S) : 0 ≤ weight q := by
    obtain ⟨pr,_,h7,_,_,hd,_⟩ := roots q h
    exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (weight_bounds pr (by omega) h7).1
  have bound := Finset.prod_le_prod posWeight hq
  simp only [prod_mul_distrib] at bound
  have p5 := pos 5 (by decide)
  have p23 := pos 23 (by decide)
  have p47 := pos 47 (by decide)
  have pT : 0 ≤ ∏ q ∈ S, regularRate^(v q) :=
    prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hunit) _
  calc
    _ ≤ _ := bound
    _ ≤ regularRate^7*correction 5*correction 23*correction 47 := by
      gcongr <;> norm_num [regularRate,correction,weight]
    _ = _ := by norm_num [regularRate,correction,weight]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem three_budget {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠3) (odd : a%2=1)
    (E : (2^a+1)*8192*∏ p∈Q,(p+1)=2^(a+1)*6561*∏ p∈Q,p) :
    ∑ q∈Q,(q+1).factorization 3 ≤ 7 := by
  have h3seed : 3 ∣ 2^a+1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr odd)
    simpa only [one_pow] using h
  have hn : 3 * (∏ q∈Q,(q+1)) ∣ 2^(a+1)*6561*∏ q∈Q,q := by
    rw [←E]
    exact mul_dvd_mul (h3seed.trans (dvd_mul_right _ _)) (dvd_refl _)
  have nz (q : ℕ) (hq : q∈Q) : q ≠ 0 := (hQ q hq).1.ne_zero
  have pos (q : ℕ) (_ : q∈Q) : q+1≠0 := by omega
  have hp : (∏ q∈Q,q) ≠ 0 := prod_ne_zero_iff.mpr nz
  have hs : (∏ q∈Q,(q+1)) ≠ 0 := prod_ne_zero_iff.mpr pos
  have hr : 2^(a+1)*6561*(∏ q∈Q,q) ≠ 0 := Nat.mul_ne_zero (by positivity) hp
  have v := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by decide : 3≠0) hs) hr).mpr hn 3
  have hq0 (q : ℕ) (hq : q∈Q) : q.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq (show Nat.Prime 3 by decide) (hQ q hq).1).mp d).symm)
  have ht : (2^(a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow d))
  have hk : Nat.factorization 6561 3=8 := by decide +kernel
  have hthree : Nat.factorization 3 3=1 := by decide +kernel
  have hz : ∑ q∈Q,q.factorization 3=0 := sum_eq_zero hq0
  rw [Nat.factorization_mul (by decide) hs, Finsupp.add_apply, hthree,
    Nat.factorization_prod_apply pos, Nat.factorization_mul (by positivity) hp, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
    Nat.factorization_prod_apply nz, ht, hk, hz] at v
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/- An odd exponent in the residual exponent-eleven balance forces eleven. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem eleven_after_strip {a : ℕ} {Q : Finset ℕ} (ha : 10≤a) (odd : a%2=1)
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠7 ∧ q≠17)
    (E : (2^a+1)*8192*∏ p∈Q,(p+1) = 2^(a+1)*6561*∏ p∈Q,p) :
    11∈Q := by
  classical
  by_contra h11
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c∣6561 → c∈({3}:Finset ℕ) at bk
  have hb (p : ℕ) (hp : p∈Q) : 1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p :=
    weight_bounds (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩)
    bk (by decide) E weight hb (fun p hp c hc hd _ hne =>
      weight_step (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
        (hQ c hc).2.2.1 (hQ c hc).2.2.2.1 hd hne)
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q∈M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hpr hc2 hd
    exact hnd ((mem_singleton.mp (leaf q hql c hpr hc2 hd)) ▸ hd)
  have mB := mersenne_bound weight M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have hp : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1,(hb q hq).2⟩)
    (by norm_num [weight])
  have sub : T⊆Q := (filter_subset _ _).trans hL
  have tb := three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) odd E
  have sm : ∑ q∈T,(q+1).factorization 3 ≤ 7 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have tB := mixed_bound T (fun q h => by
    obtain ⟨pr,h2,h3,h7,h17⟩ := hQ q (sub h)
    exact ⟨pr,h2,h7,fun he => h11 (he ▸ sub h),h17,(mem_filter.mp h).2,
      fun c hc => or_iff_not_imp_left.mpr (fun hc2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 c (Nat.prime_of_mem_primeFactors hc)
          hc2 (Nat.dvd_of_mem_primeFactors hc)))⟩) sm
  have eq : (∏ q∈T,weight q)*(∏ q∈M,weight q)=∏ q∈L,weight q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [←eq] at main
  have mp : 0 ≤ ∏ q∈M,weight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (hL (mem_filter.mp h).1)).1
  have tp : 0 ≤ ∏ q∈T,weight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (sub h)).1
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q∈T,weight q)*(∏ q∈M,weight q)) ≤
      (1025/1024)*(8192/6561)*(((128/97)*(18/17)*(36/35)*regularRate^4)*
      ((weight 3*weight 7*weight 31*weight 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [weight,regularRate]
  exact (not_lt_of_ge main) upper

/- The simple odd prime factors in the original exponent-eleven balance contain eleven
whenever the two-adic exponent is odd. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem eleven_in_simple_primes {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (h3 : 3∉P) (odd : a%2=1)
    (E : (2^a+1)*(1+3^11)*∏ p∈P,(p+1) = 2^(a+1)*3^11*∏ p∈P,p) : 11∈P := by
  obtain ⟨s1,_,_,_,_,_,s7,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have hF := E1052Strip.forced_fixed s1 s7
  have E' := E1052Strip.strip_eleven hF E
  have low := ElevenLeaves.twelve_after_strip (fun q hq => hP q (sdiff_subset hq)) E'
  apply (sdiff_subset : P \ {7,17,67,83,331,661} ⊆ P)
  apply eleven_after_strip (by omega) odd _ E'
  intro q hq
  obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
  exact ⟨(hP q hq).1,(hP q hq).2,fun e => h3 (e ▸ hq),
    fun e => hn (by simp [e]),fun e => hn (by simp [e])⟩

/- Eleven divides every unitary-perfect integer whose sole repeated odd prime is three
with exponent eleven, provided the two-adic exponent is odd. -/
end E1052ElevenForced


namespace E11ThreeTowerData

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
theorem corr_bounds {b u : ℕ} (hb : 5 ≤ b) (hu : 2 ≤ u) :
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  have hbound : bump b ≤ 33/32 := (bump_anti hb).trans (by norm_num [bump])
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
theorem stage_data {b u : ℕ} (hb : 5 ≤ b) (hu : 2 ≤ u) (ob : Odd b) :
    corr b u ≤ 1 ∧ ∃ b' u' : ℕ, Odd b' ∧ 3 ≤ b' ∧ 2 ≤ u' ∧
      1 / corr b u = (1+1/(2:ℚ)^b')/(1+1/((2:ℚ)^b')^u') :=
  ⟨(corr_bounds hb hu).2, b, u, ob, by omega, hu, reciprocal b u⟩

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

end E11ThreeTowerData

namespace E5RemainderLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime)

def abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
def cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/- Once the known nodes include every ternary donor, each remaining terminal
is Mersenne or has all of its odd successor factors in the known set. Two
different terminals use disjoint sets of these known nodes. -/
end E5RemainderLeaves

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

def smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}
def roots (K : Finset ℕ) : Finset ℕ := K.filter (fun q => ∀ p∈K,¬q∣p+1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_mersenne {p e : ℕ} (h : p.Prime) (eq : p+1=2^e)
    (small : p<2^29-1) : p∈smallMersenne := by
  have bound : e≤28 := by
    by_contra! large
    have w : (2:ℕ)^29≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pform : p=2^e-1 := by omega
  rw [pform] at h ⊢
  interval_cases e <;> first | decide +kernel | norm_num at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cap_anti {p q : ℕ} (hp : 2≤p) (h : p≤q) : cap q≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast hp
  have b : (p:ℚ)≤q := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem one_cap {p : ℕ} (h : 2≤p) : 1≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast h
  apply (one_le_div (by linarith : 0<(p:ℚ)-1)).2
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem base_product {Q K : Finset ℕ} (sub : K⊆Q) (valid : ∀p∈Q,0<p)
    {p : ℕ} (mem : p∈Q) (outside : p∉K) :
    abundance K*(((p:ℚ)+1)/p) ≤ abundance Q := by
  have inclusion : insert p K⊆Q := insert_subset_iff.mpr ⟨mem,sub⟩
  have good (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    apply (one_le_div (show (0:ℚ)<q by exact_mod_cast valid q hq)).2
    linarith
  have h := prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) inclusion
    (fun _ hm => zero_le_one.trans (good _ (inclusion hm))) (fun _ hm _ => good _ hm)
  rw [prod_insert outside, mul_comm] at h
  exact h

/- Finite checks over subsets of the available parent labels and binary
exponents at most 31 certify a numerical bound for a fixed known set. -/
end E5RemainderLeaves

namespace E11TwoScalar
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem two_blocks (v t d : Fin 2→ℕ) (A F : Fin 2→ℚ)
    (pos : ∀i,1≤v i) (sumv : ∑i,v i=8) (degrees : (∑i,t i)+12=∑i,d i)
    (one : ∀i,1≤A i) (lower : ∀i,32/33≤F i)
    (value : ∀i,A i*F i*2^(d i)=(3:ℚ)^(v i)*2^(t i)) :
    ∀i, (v i=1 ∧ A i*F i=3/2) ∨ (v i=7 ∧ A i*F i=2187/2048) ∨
      (v i=2 ∧ A i*F i=9/8) ∨ (v i=6 ∧ A i*F i=729/512) ∨
      (v i=4 ∧ A i*F i=81/64) := by
  let k (x : ℕ) := if x=7 then 11 else 3*x/2
  have vs : v 0+v 1=8 := by simpa [Fin.sum_univ_two] using sumv
  have ds : (t 0+t 1)+12=d 0+d 1 := by simpa [Fin.sum_univ_two] using degrees
  have p0 := pos 0
  have p1 := pos 1
  have vs7 (i : Fin 2) : v i≤7 := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  have cap (i : Fin 2) : d i≤t i+k (v i) := by
    by_contra! huge
    have table : ∀x : Fin 8,1≤x.val →
        (3:ℚ)^x.val < (32/33)*(2:ℚ)^(k x.val+1) := by decide +kernel
    have small := table ⟨v i,by have := vs7 i; omega⟩ (pos i)
    have exp : (2:ℚ)^(t i+(k (v i)+1))≤2^(d i) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at exp
    have f := (lower i).trans (le_mul_of_one_le_left (by linarith [lower i] : 0≤F i) (one i))
    have comp := mul_le_mul_of_nonneg_right f (by positivity : (0:ℚ)≤2^(d i))
    rw [value i] at comp
    have a := mul_le_mul_of_nonneg_left exp (by norm_num : (0:ℚ)≤32/33)
    have b := mul_lt_mul_of_pos_right small (by positivity : (0:ℚ)<2^(t i))
    nlinarith only [a,b,comp]
  have c0 := cap 0
  have c1 := cap 1
  have ktbl : ∀x y : Fin 8,1≤x.val → 1≤y.val → x.val+y.val=8 →
      k x.val+k y.val≤12 ∧ (12≤k x.val+k y.val →
        (x.val=1 ∨ x.val=2 ∨ x.val=4 ∨ x.val=6 ∨ x.val=7) ∧
        (y.val=1 ∨ y.val=2 ∨ y.val=4 ∨ y.val=6 ∨ y.val=7)) := by decide +kernel
  have tp := ktbl ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ p0 p1 vs
  change k (v 0)+k (v 1)≤12 ∧ _ at tp
  have enough : 12≤k (v 0)+k (v 1) := by omega
  have ks := tp.2 (show 12≤k (v 0)+k (v 1) from enough)
  change (v 0=1 ∨ v 0=2 ∨ v 0=4 ∨ v 0=6 ∨ v 0=7) ∧
      (v 1=1 ∨ v 1=2 ∨ v 1=4 ∨ v 1=6 ∨ v 1=7) at ks
  have eqs (i : Fin 2) : d i=t i+k (v i) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  intro i
  have e := value i
  rw [eqs,pow_add] at e
  have cancel : A i*F i*(2:ℚ)^(k (v i))=(3:ℚ)^(v i) := by
    apply mul_right_cancel₀ (show (2:ℚ)^(t i)≠0 by positivity)
    nlinarith only [e]
  have options : v i=1 ∨ v i=2 ∨ v i=4 ∨ v i=6 ∨ v i=7 := by
    fin_cases i
    · exact ks.1
    · exact ks.2
  rcases options with h|h|h|h|h
  · exact Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)))
  · exact Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem window {A F R : ℚ} (a : 0≤A) (b : A≤2) (_r : R≤2) (v : A*F=R)
    (f1 : F≤1+1/(2:ℚ)^51) (f2 : 1≤(1+1/(2:ℚ)^51)*F) :
    R-1/(2:ℚ)^50≤A ∧ A≤R+1/(2:ℚ)^50 := by
  have h1 := mul_le_mul_of_nonneg_left f1 a
  have h2 := mul_le_mul_of_nonneg_left f2 a
  norm_num at h1 h2 ⊢
  constructor <;> nlinarith only [v,h1,h2,b,_r]

end E11TwoScalar

namespace E11TwoTower
open Finset E11ThreeTowerData
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem two_stages {b r : ℕ} (ob : Odd b) (orr : Odd r)
    (hb : 51≤b) (hr : 2≤r) :
    ∃ (C d : Fin 2 → ℕ) (F : Fin 2 → ℚ),
      3*(∏i,C i)=2^(b*r)+1 ∧ (∑i,d i)=b*r ∧
      (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0) ∧
      (∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) ∧
      (∀i,32/33≤F i) ∧
      (∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Odd b ∧ 3≤b ∧ 2≤u ∧
        1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) ∧
      (∀i,F i≤1+1/(2:ℚ)^51) ∧ (∀i,1≤(1+1/(2:ℚ)^51)*F i) := by
  obtain ⟨c0,h0⟩ : (3:ℕ)∣2^b+1 := by
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1 ob
  obtain ⟨c1,h1⟩ := extract_step b orr
  have l1 := le_mul b hr
  let C : Fin 2 → ℕ := ![c0,c1]
  let d : Fin 2 → ℕ := ![b,b*r-b]
  let F : Fin 2 → ℚ := ![bump b,corr b r]
  have tel : 3*(c0*c1)=2^(b*r)+1 := by rw [←mul_assoc,←h0,←h1]
  have zeroScalar : (c0:ℚ)*3=bump b*(2:ℚ)^b := by
    rw [bump_spec,mul_comm]
    exact_mod_cast h0.symm
  have haveFirst : (32/33:ℚ)≤bump b := (by norm_num : (32/33:ℚ)≤1).trans (bump_one b)
  have nextUpper {d u : ℕ} (hd : 51≤d) (hu : 2≤u) : corr d u≤bump 51 :=
    (corr_bounds (by omega : 5≤d) hu).2.trans (bump_one 51)
  have nextLower {d u : ℕ} (hd : 51≤d) : 1≤bump 51*corr d u := by
    have pos : 0≤corr d u := by unfold corr; exact div_nonneg (bump_pos _).le (bump_pos _).le
    calc 1 ≤ bump (d*u) := bump_one _
         _ = bump d*corr d u := by unfold corr; field_simp [(bump_pos d).ne']
         _ ≤ bump 51*corr d u := mul_le_mul_of_nonneg_right (bump_anti hd) pos
  refine ⟨C,d,F,?_,?_,zeroScalar,?_,?_,?_,?_,?_⟩
  · simpa [C,Fin.prod_univ_two,Nat.mul_assoc] using tel
  · simp [d,Fin.sum_univ_two]
    omega
  · intro i hi
    fin_cases i <;> first | exact False.elim (hi rfl) | exact step_scalar hr h1
  · intro i
    fin_cases i <;> first | exact haveFirst | exact (corr_bounds (by omega : 5≤b) hr).1
  · intro i hi
    fin_cases i <;> first | exact False.elim (hi rfl) | exact stage_data (by omega : 5≤b) hr ob
  · intro i
    change F i≤bump 51
    fin_cases i <;> first | exact bump_anti hb | exact nextUpper hb hr
  · intro i
    change 1≤bump 51*F i
    fin_cases i
    · exact one_le_mul_of_one_le_of_one_le (bump_one 51) (bump_one b)
    · exact nextLower hb


end E11TwoTower

namespace E11TwoForest

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self two_mul_le)
open BinarySourceComponent (component_set component_primes component_factorization)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem unique_root {I : Type*} [Fintype I] [DecidableEq I] {S q : ℕ}
    (C : I → ℕ) (hprod : 3*∏ i,C i =S) (hq : q.Prime) (hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣ ∏ i,C i := (hq.dvd_mul.mp hS).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact ((mul_dvd_mul hj hi).trans hd).mul_left 3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem membership_partition {I : Type*} {Q : Finset ℕ} {S : ℕ} (T : I → Finset ℕ)
    (up : ∀ q∈Q, q∣S ∨ ∃ r∈Q, q∣r+1 ∧ q<r)
    (root : ∀ q∈Q, q∣S → ∃! i, q∈T i)
    (edge : ∀ i, ∀ q∈Q, ∀ r∈Q, q∣r+1 → (q∈T i ↔ r∈T i)) :
    ∀ q∈Q, ∃! i, q∈T i := by
  classical
  intro q hq
  by_contra bad
  let Z := Q.filter (fun x => ¬∃! i, x∈T i)
  have hZ : Z.Nonempty := ⟨q,mem_filter.mpr ⟨hq,bad⟩⟩
  let m := Z.max' hZ
  obtain ⟨hmQ,hm⟩ := mem_filter.mp (Z.max'_mem hZ)
  change ¬∃! i,m∈T i at hm
  rcases up m hmQ with hs | ⟨r,hr,hd,hmr⟩
  · exact hm (root m hmQ hs)
  have hgood : ∃! i,r∈T i := by
    by_contra hn
    have hrZ : r∈Z := mem_filter.mpr ⟨hr,hn⟩
    exact (not_le_of_gt hmr) (Z.le_max' r hrZ)
  obtain ⟨i,hi,uniq⟩ := hgood
  exact hm ⟨i,(edge i m hmQ r hr hd).mpr hi,
    fun j hj => uniq j ((edge j m hmQ r hr hd).mp hj)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem grouped {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q))
    (C : Fin 2 → ℕ) (src : 3*∏ i,C i=2^a+1) :
    ∃ T : Fin 2 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) := by
  classical
  let S := 2^a+1
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣6561 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=8) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,_,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 2) : C i∣S := by
    change C i∣2^a+1
    rw [←src]
    exact (dvd_prod_of_mem C (mem_univ i)).mul_left 3
  have groups (i : Fin 2) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*6561*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^13 at hh
        exact False.elim ((hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
          ((hQ q hq).1.dvd_of_dvd_pow hh)))
    · obtain ⟨r,hr,hd⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp h
      have h2 := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ r hr).1 (hQ r hr).2.1 hd
      have := (hQ q hq).1.two_le
      exact Or.inr ⟨r,hr,hd,by omega⟩
  have ru (q : ℕ) (hq : q∈Q) (hs : q∣S) : ∃! i, q∈T i := by
    obtain ⟨i,hi,hu⟩ := unique_root C src (hQ q hq).1 (hQ q hq).2.2 hs
      (sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2))
    exact ⟨i,(rootT i q hq hs).mpr hi,fun j hj => hu j ((rootT j q hq hs).mp hj)⟩
  refine ⟨T,sub,membership_partition T parent ru (fun i q hq => edgeT i q hq),?_,?_,qU⟩
  · intro i
    let X := C i * ∏ q∈T i,(q+1)
    have hC : 0<C i := Nat.pos_of_dvd_of_pos (hcs i) (show 0<S by dsimp [S]; positivity)
    have hX : X≠0 := (Nat.mul_pos hC (Finset.prod_pos fun q _ => by omega)).ne'
    have supp := fun q pr h2 h3 => component_primes (hcs i) (sub i)
      (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
      (rootT i) (edgeT i) (inc i) (q:=q) pr h2 h3
    have hsub : X∣(2^a+1)*8192*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨8192,by change (2^a+1)*8192*(∏ q∈Q,(q+1))=((2^a+1)*(∏ q∈Q,(q+1)))*8192; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end E11TwoForest

namespace E11TwoForest

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem split_product {Q : Finset ℕ} {T : Fin 2 → Finset ℕ}
    (sub : ∀ i,T i ⊆ Q) (part : ∀ q∈Q, ∃! i,q∈T i) (f : ℕ → ℕ) :
    (∏ i, ∏ q∈T i,f q) = ∏ q∈Q,f q := by
  classical
  let color (q : ℕ) := if h : q∈Q then (part q h).choose else (0:Fin 2)
  have hc (q : ℕ) (hq : q∈Q) : q∈T (color q) := by simpa [color,hq] using (part q hq).choose_spec.1
  have fiber (i : Fin 2) : T i=Q.filter (fun q => color q=i) := by
    ext q
    constructor
    · intro hq
      have hQ := sub i hq
      exact mem_filter.mpr ⟨hQ,(part q hQ).unique (hc q hQ) hq⟩
    · intro h
      obtain ⟨hQ,e⟩ := mem_filter.mp h
      exact e ▸ hc q hQ
  simp_rw [fiber]
  exact Finset.prod_fiberwise_of_maps_to (g:=color) (t:=univ) (fun q _ => mem_univ _) f

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem val_mul {x y : ℕ} (h : 0<x) (k : 0<y) (p : ℕ) :
    (x*y).factorization p=x.factorization p+y.factorization p := by
  rw [Nat.factorization_mul h.ne' k.ne',Finsupp.add_apply]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem budgets {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (X : Fin 2 → ℕ) (hX : ∀i,0<X i)
    (E : 3*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+12=a ∧ (∑i,(X i).factorization 3)+1=8 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (3:ℕ).factorization p+(∑i,(X i).factorization p)+(8192:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(6561:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (3*(∏i,X i)*8192).factorization p=(2^(a+1)*6561*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (3:ℕ).factorization 2=0 by decide +kernel, show (8192:ℕ).factorization 2=13 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (6561:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (3:ℕ).factorization 3=1 by decide +kernel, show (8192:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (6561:ℕ).factorization 3=8 by decide +kernel] at hthree
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem abundance_lt_two {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime)
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q)) :
    (∏ q∈Q,(1+1/(q:ℚ)))<2 := by
  have hp : 0<∏ q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).pos
  rw [abundance hQ]
  apply (div_lt_iff₀ (by exact_mod_cast hp)).mpr
  suffices hn : (∏ q∈Q,(q+1)) < 2*(∏ q∈Q,q) by exact_mod_cast hn
  by_contra! h
  have small : 2^(a+1)*6561 < (2^a+1)*8192*2 := by rw [pow_succ]; omega
  have hlt := Nat.mul_lt_mul_of_pos_right small hp
  have hle := Nat.mul_le_mul_left ((2^a+1)*8192) h
  rw [E] at hle
  nlinarith only [hlt,hle]


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq prime_dvd_prime_pow)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem data {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3)

    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q))
    (C d : Fin 2 → ℕ) (F : Fin 2 → ℚ)
    (src : 3*(∏i,C i)=2^a+1) (degree : (∑i,d i)=a)
    (head : (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0))
    (subsequent : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) (upper : ∀i,32/33≤F i)
    (tail : ∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Odd b ∧ 3≤b ∧ 2≤u ∧
      1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
 :
    ∃ (T : Fin 2→Finset ℕ) (v : Fin 2→ℕ),
      (∀i,T i⊆Q) ∧ (∀q∈Q,∃!i,q∈T i) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      (∑i,v i)=8 ∧
      (∀i,(∑q∈T i,(q+1).factorization 3)+(if i=0 then 1 else 0)≤v i) ∧
      (∀i,1≤E5RemainderLeaves.abundance (T i) ∧ E5RemainderLeaves.abundance (T i)<2) ∧
      (∀i,let X:=E5RemainderLeaves.abundance (T i)*F i
        (v i=1 ∧ X=3/2) ∨ (v i=7 ∧ X=2187/2048) ∨ (v i=2 ∧ X=9/8) ∨
        (v i=6 ∧ X=729/512) ∨ (v i=4 ∧ X=81/64)) := by
  classical
  obtain ⟨T,sub,part,fac,closed,unique⟩ := grouped hQ E C src
  let X (i : Fin 2) := C i * ∏ q∈T i,(q+1)
  let t (i : Fin 2) := (X i).factorization 2
  let g (i : Fin 2) := (X i).factorization 3
  let v (i : Fin 2) := g i + if i=0 then 1 else 0
  let A (i : Fin 2) : ℚ := ∏ q∈T i,(1+1/(q:ℚ))
  have cpos (i : Fin 2) : 0<C i := by
    have h : C i∣2^a+1 := by rw [←src]; exact (dvd_prod_of_mem C (mem_univ i)).mul_left 3
    exact Nat.pos_of_dvd_of_pos h (by positivity)
  have xpos (i : Fin 2) : 0<X i :=
    Nat.mul_pos (cpos i) (Finset.prod_pos fun q _ => by omega)
  have ef : 3*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q) := by
    have hc : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,Finset.prod_mul_distrib,split_product sub part]
    calc _ = (3*∏i,C i)*8192*(∏q∈Q,(q+1)) := by rw [hc]; ring
         _ = _ := by rw [src,E]
  obtain ⟨sum2,sum3⟩ := budgets hQ X xpos ef
  have sumv : (∑i,v i)=8 := by
    simp only [v,Finset.sum_add_distrib]
    simpa [g] using sum3
  have sumd : (∑i,t i)+12=∑i,d i := by rw [degree]; exact sum2
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have hA (i : Fin 2) : 1≤A i := Finset.one_le_prod (fun q _ => one q)
  have hAl (i : Fin 2) : A i<2 :=
    (Finset.prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+1/(q:ℚ)) (sub i)
      (fun q _ => by positivity) (fun q _ _ => one q)).trans_lt
        (abundance_lt_two (fun q hq => (hQ q hq).1) E)
  have raw (i : Fin 2) : A i*(C i:ℚ)=3^(g i)*(2:ℚ)^(t i) := by
    have hp : 0<∏q∈T i,q := Finset.prod_pos (fun q hq => (hQ q (sub i hq)).1.pos)
    have he : (C i:ℚ)*((∏q∈T i,(q+1) : ℕ):ℚ) =
        (2:ℚ)^(t i)*3^(g i)*((∏q∈T i,q : ℕ):ℚ) := by exact_mod_cast fac i
    change (∏q∈T i,(1+1/(q:ℚ)))*(C i:ℚ)=_
    rw [abundance (fun q hq => (hQ q (sub i hq)).1)]
    field_simp
    nlinarith only [he]
  have value (i : Fin 2) : A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i) := by
    by_cases h : i=0
    · subst i
      rw [mul_assoc,←head,show v 0=g 0+1 by simp [v],pow_succ]
      nlinarith only [raw 0]
    · rw [mul_assoc,←subsequent i h,show v i=g i by simp [v,h],raw i]
  have positive (i : Fin 2) : 1≤v i := by
    by_cases hi : i=0
    · subst i; simp [v]
    obtain ⟨hF,b,u,hbo,hb,hu,he⟩ := tail i hi
    by_contra! hn
    have hz : (X i).factorization 3=0 := by simpa [v,g,hi] using (show v i=0 by omega)
    have hclosed : ∀p∈T i,∀q,q.Prime → q≠2 → q∣p+1 → q∈T i := by
      intro p hp q pr h2 hdiv
      by_cases h3 : q=3
      · subst q
        have hd : 3∣X i :=
          (hdiv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hp)).mul_left (C i)
        have hbad := Nat.prime_three.factorization_pos_of_dvd (xpos i).ne' hd
        omega
      · exact closed i p hp q pr h2 h3 hdiv
    have obs : A i ≠ 1/F i := by
      rw [he]
      exact ForestMersenneTail.no_zero_forest hbo hb hu (T i)
        (fun q hq => ⟨(hQ q (sub i hq)).1,(hQ q (sub i hq)).2.1⟩) hclosed
        (fun q hq p hp r hr => unique q (sub i hq) p (sub i hp) r (sub i hr))
    exact (not_le_of_gt hn) (FourGeometricBlocks.positive_charge (hA i) (hAl i)
      (by linarith [upper i]) hF (value i) obs)
  have squares (i : Fin 2) (p : ℕ) (hp : p∈T i) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (q3 : q≠3)
      (_ : q∣p+1) : ¬q^2∣p+1 := by
    intro bad
    have off : q∉({3}:Finset ℕ) := by simpa using q3
    have bk : ∀r, r.Prime → r∣6561 → r∈({3}:Finset ℕ) :=
      prime_dvd_prime_pow (e:=8) Nat.prime_three
    have pair (r : ℕ) (hr : r∈Q) := And.intro (hQ r hr).1 (hQ r hr).2.1
    have dv := (show q*q∣p+1 by simpa [pow_two] using bad).trans
      (dvd_prod_of_mem (fun q : ℕ => q+1) (sub i hp))
    exact S_sq pair bk E pr q2 off (dv.mul_left _)
  have actual (i : Fin 2) : A i=E5RemainderLeaves.abundance (T i) := by
    apply Finset.prod_congr rfl
    intro q hq
    have nz : (q:ℚ)≠0 := by exact_mod_cast (hQ q (sub i hq)).1.ne_zero
    field_simp
  have scalar := E11TwoScalar.two_blocks v t d A F positive sumv sumd hA upper value
  refine ⟨T,v,sub,part,closed,unique,squares,sumv,?_,?_,?_⟩
  · intro i
    have pp : (∏q∈T i,(q+1))≠0 := (Finset.prod_pos (fun q _ => by omega)).ne'
    change (∑q∈T i,(q+1).factorization 3)+(if i=0 then 1 else 0)≤(X i).factorization 3+_
    dsimp only [X]
    rw [Nat.factorization_mul (cpos i).ne' pp,Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q _ => by omega)]
    omega
  · intro i; rw [←actual]; exact ⟨hA i,hAl i⟩
  · intro i; rw [←actual]; exact scalar i

end E11TwoForest

namespace E11Multiplicity


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stripped_separated (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) :
    ∃ Q : Finset ℕ, (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) ∧ 5∈Q ∧ 11∈Q ∧ Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ) ∧
      (2^(padicValNat 2 n)+1)*8192*(∏q∈Q,(q+1))=
        2^(padicValNat 2 n+1)*6561*(∏q∈Q,q) := by
  classical
  have nz : n≠0 := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have hp := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬2≤n.factorization r := fun hh =>
      h3 ((repeated r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization nz).mpr hh⟩)
    omega
  have h3n : 3∣n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,nz⟩
  obtain ⟨hP,E⟩ := kernel_balance_one perfect h3pf (by decide) simple
  rw [eleven,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  have hP3 : 3∉P := by simp [P]
  have hp5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,nz⟩
  have h5P : 5∈P := by simp [P,hp5]
  have kernel : ∀q : ℕ,q.Prime → q∣3^11 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP kernel E
  have fixed := E1052Strip.forced_fixed child seed
  have stripped := E1052Strip.strip_eleven fixed E
  let Q := P \ {7,17,67,83,331,661}
  have h11 := E1052ElevenForced.eleven_in_simple_primes hP hP3 odd E
  refine ⟨Q,?_,?_,?_,?_,stripped⟩
  · intro q hq
    have pm : q∈P := (mem_sdiff.mp hq).1
    exact ⟨(hP q pm).1,(hP q pm).2,fun h => hP3 (h ▸ pm)⟩
  · exact mem_sdiff.mpr ⟨h5P,by decide⟩
  · exact mem_sdiff.mpr ⟨h11,by decide⟩

  · apply Finset.disjoint_left.mpr
    intro q hq hd
    rcases Finset.mem_insert.mp hd with eq|other
    · subst q; exact hP3 (Finset.mem_sdiff.mp hq).1
    · exact (Finset.mem_sdiff.mp hq).2 other

end E11Multiplicity

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime tail_bound)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multi_remainder {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈insert 3 K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,cap p)*(∏p∈M,cap p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈insert 3 K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,cap p := by
    apply path_bound g cap R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈insert 3 K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    exact (hg p).2.1 he q pr q2 hd
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq dp dr
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr)) dp dr
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : abundance R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,cap p)*(∏p∈M,cap p)=∏p∈L,cap p := prod_filter_mul_prod_filter_not _ _ _
    have mult : abundance R*abundance K=abundance Q := prod_sdiff sub
    rw [←mult,mul_comm (abundance R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem multi_powers {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) :
    let W := ((p+1).primeFactors.erase 2).erase 3
    p+1=2^(p+1).factorization 2*3^(p+1).factorization 3*(∏q∈W,q) := by
  classical
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with h|h; exact False.elim (ne h); omega
  let S := (p+1).primeFactors.erase 2
  let W := S.erase 3
  let f (q : ℕ) := q^(p+1).factorization q
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have two := mul_prod_erase (p+1).primeFactors f h2
  change f 2*(∏q∈S,f q)=∏q∈(p+1).primeFactors,q^(p+1).factorization q at two
  rw [all] at two
  have three : f 3*(∏q∈W,f q)=∏q∈S,f q := by
    by_cases h3 : 3∈S
    · exact mul_prod_erase S f h3
    · have z : (p+1).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (fun d =>
        h3 (mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,pos⟩⟩))
      simp [f,W,erase_eq_of_notMem h3,z]
  have ww : (∏q∈W,f q)=∏q∈W,q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨q3,hS⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp hS
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have lo := qp.factorization_pos_of_dvd pos d
    have hi : ¬2≤(p+1).factorization q := fun h => simplicity q qp q2 q3 d ((qp.pow_dvd_iff_le_factorization pos).2 h)
    have eq : (p+1).factorization q=1 := by omega
    simp [f,eq]
  rw [←three,ww] at two
  change p+1=f 2*f 3*(∏q∈W,q)
  simpa [mul_assoc] using two.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multi_upper {Q K D J : Finset ℕ} {hi : ℚ} {t g : ℕ} (f : ℕ→ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤t)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : abundance Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈roots K,2≤f k ∧ f k≤2^30) (gsize : 2≤g ∧ g≤2^30)
    (mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p))
    (cert : ∀W∈(roots K).powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨ ¬p.Prime) :
    abundance Q≤abundance K*(((∏q∈roots K,cap (f q))*cap g^t)*
      ((∏p∈J,cap p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := multi_remainder sub valid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ abundance K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  let W (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3
  let v (p : ℕ) := (p+1).factorization 3
  have ws (p : ℕ) (hp : p∈H) : W p⊆roots K := by
    intro q hq
    obtain ⟨q3,h2⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp h2
    have d := Nat.dvd_of_mem_primeFactors hf
    have hk := (mem_insert.mp ((support p hp).2 q (Nat.prime_of_mem_primeFactors hf) q2 d)).resolve_left q3
    exact mem_filter.mpr ⟨hk,unused p hp q hk d⟩
  have mixed (p : ℕ) (hp : p∈H) : (W p).Nonempty ∨ 0<v p := by
    obtain ⟨q,hq,div⟩ := (support p hp).1
    rcases mem_insert.mp hq with rfl|hk
    · exact Or.inr (Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) div)
    · have e := valid q (sub hk)
      exact Or.inl ⟨q,mem_erase.mpr ⟨e.2.2,mem_erase.mpr ⟨e.2.1,Nat.mem_primeFactors.mpr ⟨e.1,div,by omega⟩⟩⟩⟩
  have minimum (p : ℕ) (hp : p∈H) :
      (if wn : (W p).Nonempty then f ((W p).min' wn) else g)≤p := by
    let b := if wn : (W p).Nonempty then f ((W p).min' wn) else g
    have bs : b≤2^30 := by
      dsimp only [b]; split
      next wn => exact (sizes _ (ws p hp ((W p).min'_mem wn))).2
      next => exact gsize.2
    have rem := subH hp
    have pq := (mem_sdiff.mp rem).1
    have vp := valid p pq
    have cv : v p≤t := (single_le_sum (f:=v) (fun x _ => Nat.zero_le _) rem).trans budget
    have form := multi_powers vp.1 vp.2.1 (square p pq)
    change p+1=2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) at form
    have posW : 0<∏q∈W p,q := prod_pos (fun q hq =>
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hq))).pos)
    have hpower : 2^(p+1).factorization 2≤p+1 := by
      calc _ ≤ 2^(p+1).factorization 2*3^(v p) := Nat.le_mul_of_pos_right _ (by positivity : (0:ℕ)<3^(v p))
           _ ≤ 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) := Nat.le_mul_of_pos_right _ posW
           _ = _ := form.symm
    change b≤p
    by_contra! small
    have eBound : (p+1).factorization 2<32 := by
      by_contra! hh
      have h := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have h := cert (W p) (mem_powerset.mpr (ws p hp)) ⟨v p,by omega⟩ ⟨_,eBound⟩
    change b≤2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1 ∨ _ at h
    have eq : 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1=p := by omega
    simp only [eq] at h
    rcases h with z|z|z|z|z|z
    · omega
    · have non := mixed p hp
      obtain ⟨noW,zero⟩ := z
      change v p=0 at zero
      exact non.elim (fun w => w.ne_empty noW) (fun vv => by omega)
    · exact (ok p rem).1 z
    · exact (ok p rem).2.1 z
    · exact (not_lt_of_ge (ok p rem).2.2) z
    · exact z vp.1
  let O := H.filter (fun p => (W p).Nonempty)
  let Vt := H.filter (fun p => ¬(W p).Nonempty)
  have sO : O⊆H := filter_subset _ _
  have sT : Vt⊆H := filter_subset _ _
  have rg (p : ℕ) (hp : p∈O) :
      ∃q∈roots K,q∣p+1 ∧ f q≤p := by
    have wn := (mem_filter.mp hp).2
    have mem := (W p).min'_mem wn
    have lim := minimum p (sO hp)
    rw [dif_pos wn] at lim
    exact ⟨_,ws p (sO hp) mem,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase mem)),lim⟩
  choose! code lab dvd thresh using rg
  have inj : Set.InjOn code ↑O := by
    intro x hx y hy eq
    exact uniq x (sO hx) y (sO hy) (code x) (mem_filter.mp (lab x hx)).1 (dvd x hx) (eq ▸ dvd y hy)
  have image_mem : O.image code⊆roots K := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact lab q hq
  have aOrd : (∏p∈O,cap p)≤∏q∈roots K,cap (f q) := by
    calc _ ≤ ∏p∈O,cap (f (code p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p (sO hp)).two_le))
          (fun p hp => cap_anti (sizes _ (lab p hp)).1 (thresh p hp))
         _ = ∏q∈O.image code,cap (f q) := (prod_image (f:=fun q : ℕ => cap (f q)) inj).symm
         _ ≤ _ := prod_le_prod_of_subset_of_one_le image_mem
           (fun _ h => zero_le_one.trans (one_cap (sizes _ (image_mem h)).1))
           (fun _ h _ => one_cap (sizes _ h).1)
  have vt : Vt⊆Q\K := sT.trans subH
  have aT : (∏p∈Vt,cap p)≤cap g^t := by
    have card : Vt.card≤t := by
      calc _ = ∑_∈Vt,(1:ℕ) := by simp
           _ ≤ ∑p∈Vt,v p := sum_le_sum (fun p hp => (mixed p (sT hp)).resolve_left (mem_filter.mp hp).2)
           _ ≤ ∑p∈Q\K,v p := sum_le_sum_of_subset_of_nonneg vt (fun _ _ _ => Nat.zero_le _)
           _ ≤ _ := budget
    calc _ ≤ ∏_∈Vt,cap g := prod_le_prod
           (fun p hp => zero_le_one.trans (one_cap (lempr p (sT hp)).two_le))
           (fun p hp => cap_anti gsize.1 (by simpa only [dif_neg (mem_filter.mp hp).2] using minimum p (sT hp)))
         _ = cap g^Vt.card := by simp
         _ ≤ _ := pow_le_pow_right₀ (one_cap gsize.1) card
  have op : 0≤∏q∈roots K,cap (f q) := prod_nonneg (fun _ h => zero_le_one.trans (one_cap (sizes _ h).1))
  have tp : 0≤∏p∈Vt,cap p := prod_nonneg (fun p h => zero_le_one.trans (one_cap (lempr p (sT h)).two_le))
  have hpBound := mul_le_mul aOrd aT tp op
  have st : (∏p∈O,cap p)*(∏p∈Vt,cap p)=∏p∈H,cap p := prod_filter_mul_prod_filter_not _ _ _
  rw [st] at hpBound
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=cap) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,cap p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,cap p)*(∏p∈V,cap p)=∏p∈M,cap p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,cap p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤(∏q∈roots K,cap (f q))*cap g^t := mul_nonneg op (pow_nonneg (zero_le_one.trans (one_cap gsize.1)) _)
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves

namespace E11BalancedNumeric
open Finset E5RemainderLeaves

def lowerAt (target : ℚ) : ℚ := target-1/(2:ℚ)^50
def upperAt (target : ℚ) : ℚ := target+1/(2:ℚ)^50
abbrev low := lowerAt (81/64)
abbrev high := upperAt (81/64)

structure ComponentInputs (target : ℚ) (Q : Finset ℕ) (v : ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  cost : (∑p∈Q,(p+1).factorization 3)≤v
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : lowerAt target≤abundance Q
  upper : abundance Q≤upperAt target

abbrev Inputs (Q : Finset ℕ) (v : ℕ) := ComponentInputs (81/64) Q v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem low_node_full {target : ℚ} {Q K D : Finset ℕ} {v : ℕ} (h : ComponentInputs target Q v)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (J R factors : Finset ℕ) (t g z : ℕ) (f : ℕ→ℕ)
    (root : roots K=R)
    (cost : (∑p∈K,(p+1).factorization 3)+t=v)
    (jpos : ∀p∈J,2≤p) (sz : ∀q∈R,2≤f q ∧ f q≤2^30) (gs : 2≤g ∧ g≤2^30)
    (ms : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ (upperAt target)<abundance K*(((p:ℚ)+1)/p))
    (zp : 0<z) (cut : (upperAt target)<abundance K*(((z:ℚ)+1)/z))
    (cert : ∀W∈R.powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ ∃d∈factors,1<d ∧ d<p ∧ d∣p)
    (gap : abundance K*(((∏q∈R,cap (f q))*cap g^t)*((∏p∈J,cap p)*(536870912/536870908)))<(lowerAt target)) :
    False := by
  have budget : (∑p∈Q\K,(p+1).factorization 3)≤t := by
    have dif : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
      sum_sdiff sub
    have total := h.cost
    omega
  have s : ∀q∈roots K,2≤f q ∧ f q≤2^30 := root ▸ sz
  have ready := E5RemainderLeaves.multi_upper (K:=K) (D:=D) (J:=J) (hi:=(upperAt target)) (t:=t) (g:=g)
    f sub ban h.valid budget h.closed h.unique h.square h.upper jpos s gs ms (by
      rw [root]
      intro W hw c e
      let p := 2^e.val*3^c.val*(∏q∈W,q)-1
      rcases cert W hw c e with a|a|a|a|a|⟨d,_,above,below,dvd⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cut.trans_le ?_)))))
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
        have hz : (0:ℚ)<z := by exact_mod_cast zp
        have hp : (0:ℚ)<p := by exact_mod_cast a.1
        apply (div_le_div_iff₀ hz hp).2
        have q : (p:ℚ)≤z := by exact_mod_cast a.2
        change ((z:ℚ)+1)*p≤((p:ℚ)+1)*z
        nlinarith only [q]
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        intro hp
        rcases (Nat.dvd_prime hp).mp dvd with d1|de <;> omega)
  rw [root] at ready
  exact (not_lt_of_ge h.lower) (ready.trans_lt gap)


structure BoundRow where
  known : Finset ℕ
  absent : Finset ℕ
  terminals : Finset ℕ
  parents : Finset ℕ
  divisors : Finset ℕ
  budget : ℕ
  remaining : ℕ
  outsideBound : ℕ
  cutoff : ℕ
  exponentCount : ℕ
  parentBound : ℕ → ℕ

/- The known odd part already scales every candidate. Only exponents up to the
first power of two that passes the particular parent threshold need testing. -/
def BoundRow.validAt (row : BoundRow) (target : ℚ) : Prop :=
  let K := row.known
  let D := row.absent
  let J := row.terminals
  let R := row.parents
  let factors := row.divisors
  let t := row.remaining
  let g := row.outsideBound
  let z := row.cutoff
  let f := row.parentBound
  roots K=R ∧
  (∑p∈K,(p+1).factorization 3)+t=row.budget ∧
  (∀p∈J,2≤p) ∧ (∀q∈R,2≤f q ∧ f q≤2^30) ∧ (2≤g ∧ g≤2^30) ∧
  (∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ upperAt target<abundance K*(((p:ℚ)+1)/p)) ∧
  0<z ∧ upperAt target<abundance K*(((z:ℚ)+1)/z) ∧
  (∀W∈R.powerset,∀c : Fin (t+1),
    let scale := 3^c.val*(∏q∈W,q)
    let limit := if wn : W.Nonempty then f (W.min' wn) else g
    let endExp := min row.exponentCount ((limit/scale).log2+1)
    limit<2^endExp*scale ∧
      ∀e : Fin endExp, let p:=2^e.val*scale-1
        limit≤p ∨ (W=∅ ∧ c.val=0) ∨ p∈K ∨ p∈D ∨
        (0<p ∧ p≤z) ∨ ∃d∈factors,1<d ∧ d<p ∧ d∣p) ∧
  abundance K*(((∏q∈R,cap (f q))*cap g^t)*((∏p∈J,cap p)*(536870912/536870908)))<lowerAt target

instance (row : BoundRow) (target : ℚ) : Decidable (row.validAt target) := by
  unfold BoundRow.validAt
  dsimp only
  infer_instance

abbrev BoundRow.valid (row : BoundRow) : Prop := row.validAt (81/64)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclude_at (row : BoundRow) {Q : Finset ℕ} {target : ℚ}
    (h : ComponentInputs target Q row.budget) (inc : row.known⊆Q)
    (ban : Disjoint Q row.absent) (ok : row.validAt target) : False := by
  obtain ⟨r,c,j,s,g,m,z,b,verified,gap⟩ := ok
  apply low_node_full h inc ban row.terminals row.parents row.divisors
    row.remaining row.outsideBound row.cutoff row.parentBound r c j s g m z b ?_ gap
  intro W hw c e
  let scale := 3^c.val*(∏q∈W,q)
  let limit := if wn : W.Nonempty then row.parentBound (W.min' wn) else row.outsideBound
  let endExp := min row.exponentCount ((limit/scale).log2+1)
  have localCover := verified W hw c
  change limit<2^endExp*scale ∧ _ at localCover
  simp only [Nat.mul_assoc]
  by_cases inside : e.val<endExp
  · exact localCover.2 ⟨e.val,inside⟩
  · left
    have grow : (2:ℕ)^endExp*scale≤2^e.val*scale :=
      Nat.mul_le_mul_right scale (Nat.pow_le_pow_right (by decide) (by omega))
    have lt : limit<2^e.val*scale := lt_of_lt_of_le localCover.1 grow
    change limit≤2^e.val*scale-1
    omega

theorem exclude_row (row : BoundRow) {Q : Finset ℕ} (h : Inputs Q row.budget)
    (inc : row.known⊆Q) (ban : Disjoint Q row.absent) (ok : row.valid) : False :=
  exclude_at row h inc ban ok

end E11BalancedNumeric

namespace E11NineEighths
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({2,3} : Finset ℕ)
private def collection2 : Finset ℕ := ({2,5} : Finset ℕ)
private def collection3 : Finset ℕ := insert 43 ({11} : Finset ℕ)
private def collection4 : Finset ℕ := insert 47 ({11} : Finset ℕ)
private def collection5 : Finset ℕ := insert 127 ({11} : Finset ℕ)
private def collection6 : Finset ℕ := insert 31 ({23} : Finset ℕ)
private def collection7 : Finset ℕ := insert 47 ({31} : Finset ℕ)
private def collection8 : Finset ℕ := insert 71 ({31} : Finset ℕ)
private def collection9 : Finset ℕ := ({131071,524287} : Finset ℕ)
private def collection10 : Finset ℕ := ({2,3,5} : Finset ℕ)
private def collection11 : Finset ℕ := ({2,3,7} : Finset ℕ)
private def collection12 : Finset ℕ := ({2,3,11} : Finset ℕ)
private def collection13 : Finset ℕ := insert 191 collection3
private def collection14 : Finset ℕ := insert 257 collection3
private def collection15 : Finset ℕ := insert 127 collection4
private def collection16 : Finset ℕ := insert 131 collection5
private def collection17 : Finset ℕ := insert 47 collection6
private def collection18 : Finset ℕ := insert 61 collection6
private def collection19 : Finset ℕ := insert 127 collection6
private def collection20 : Finset ℕ := insert 61 collection7
private def collection21 : Finset ℕ := ({8191,131071,524287} : Finset ℕ)
private def collection22 : Finset ℕ := ({2,3,5,7} : Finset ℕ)
private def collection23 : Finset ℕ := ({2,3,5,11} : Finset ℕ)
private def collection24 : Finset ℕ := insert 751 collection15
private def collection25 : Finset ℕ := insert 1033 collection15
private def collection26 : Finset ℕ := insert 61 collection17
private def collection27 : Finset ℕ := insert 127 collection17
private def collection28 : Finset ℕ := insert 127 collection18
private def collection29 : Finset ℕ := insert 137 collection18
private def collection30 : Finset ℕ := ({127,8191,131071,524287} : Finset ℕ)
private def collection31 : Finset ℕ := ({2,3,5,7,11} : Finset ℕ)
private def collection32 : Finset ℕ := ({2,3,7,11,13} : Finset ℕ)
private def collection33 : Finset ℕ := insert 6007 collection24
private def collection34 : Finset ℕ := insert 367 collection26
private def collection35 : Finset ℕ := insert 487 collection26
private def collection36 : Finset ℕ := insert 137 collection28
private def collection37 : Finset ℕ := insert 191 collection28
private def collection38 : Finset ℕ := insert 487 collection34
private def collection39 : Finset ℕ := insert 733 collection34
private def collection40 : Finset ℕ := insert 751 collection34
private def collection41 : Finset ℕ := insert 751 collection35
private def collection42 : Finset ℕ := insert 733 collection38
private def collection43 : Finset ℕ := insert 751 collection38
private def collection44 : Finset ℕ := insert 751 collection39
private def collection45 : Finset ℕ := ({3,5,7,17,67,83,331,661} : Finset ℕ)
private def collection46 : Finset ℕ := insert 131071 collection42
private def collection47 : Finset ℕ := insert 1951 collection44
private def collection48 : Finset ℕ := insert 11 collection45
private def collection49 : Finset ℕ := insert 43 collection45
private def collection50 : Finset ℕ := insert 191 collection45
private def collection51 : Finset ℕ := insert 137803 collection46
private def collection52 : Finset ℕ := insert 6007 collection47
private def collection53 : Finset ℕ := insert 8191 collection47
private def collection54 : Finset ℕ := insert 23 collection48
private def collection55 : Finset ℕ := insert 31 collection48
private def collection56 : Finset ℕ := insert 47 collection48
private def collection57 : Finset ℕ := insert 61 collection48
private def collection58 : Finset ℕ := insert 367 collection48
private def collection59 : Finset ℕ := insert 487 collection48
private def collection60 : Finset ℕ := insert 733 collection48
private def collection61 : Finset ℕ := insert 131071 collection48
private def collection62 : Finset ℕ := insert 137803 collection48
private def collection63 : Finset ℕ := insert 47 collection49
private def collection64 : Finset ℕ := insert 127 collection49
private def collection65 : Finset ℕ := insert 751 collection49
private def collection66 : Finset ℕ := insert 6007 collection49
private def collection67 : Finset ℕ := insert 257 collection50
private def collection68 : Finset ℕ := insert 15607 collection52
private def collection69 : Finset ℕ := insert 15607 collection53
private def collection70 : Finset ℕ := insert 16381 collection53
private def collection71 : Finset ℕ := insert 31 collection54
private def collection72 : Finset ℕ := insert 47 collection54
private def collection73 : Finset ℕ := insert 61 collection54
private def collection74 : Finset ℕ := insert 61 collection56
private def collection75 : Finset ℕ := insert 127 collection56
private def collection76 : Finset ℕ := insert 137 collection56
private def collection77 : Finset ℕ := insert 127 collection57
private def collection78 : Finset ℕ := insert 487 collection58
private def collection79 : Finset ℕ := insert 751 collection58
private def collection80 : Finset ℕ := insert 733 collection59
private def collection81 : Finset ℕ := insert 751 collection59
private def collection82 : Finset ℕ := insert 1951 collection59
private def collection83 : Finset ℕ := insert 6007 collection59
private def collection84 : Finset ℕ := insert 15607 collection59
private def collection85 : Finset ℕ := insert 499423 collection59
private def collection86 : Finset ℕ := insert 751 collection60
private def collection87 : Finset ℕ := insert 127 collection63
private def collection88 : Finset ℕ := insert 131 collection63
private def collection89 : Finset ℕ := insert 1033 collection65
private def collection90 : Finset ℕ := insert 499423 collection68
private def collection91 : Finset ℕ := insert 524287 collection68
private def collection92 : Finset ℕ := insert 71 collection72
private def collection93 : Finset ℕ := insert 127 collection74
private def collection94 : Finset ℕ := insert 137 collection75
private def collection95 : Finset ℕ := insert 191 collection76
private def collection96 : Finset ℕ := insert 751 collection80
private def collection97 : Finset ℕ := insert 8191 collection83
private def collection98 : Finset ℕ := insert 15607 collection83
private def collection99 : Finset ℕ := insert 524287 collection85
private def collection100 : Finset ℕ := insert 16381 collection98

private def row90 : BoundRow :=
  ⟨(∅ : Finset ℕ), collection71, collection30, (∅ : Finset ℕ), collection2, 2, 2, 40, 7, 6, (fun _ : ℕ => 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row90_valid : row90.validAt (9/8) := by decide +kernel

private theorem n90 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection71) : False :=
  exclude_at row90 h inc ban row90_valid

private def row89 : BoundRow :=
  ⟨({31} : Finset ℕ), collection92, collection30, ({31} : Finset ℕ), collection2, 2, 2, 108, 11, 7, (fun q : ℕ => if q=31 then 61 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row89_valid : row89.validAt (9/8) := by decide +kernel

private theorem n89 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection92) : False :=
  exclude_at row89 h inc ban row89_valid

private def row88 : BoundRow :=
  ⟨collection8, collection72, collection30, collection8, ({2} : Finset ℕ), 2, 0, 2, 13, 7, (fun q : ℕ => if q=31 then 61 else if q=71 then 87 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row88_valid : row88.validAt (9/8) := by decide +kernel

private theorem n88 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection8⊆Q)
    (ban : Disjoint Q collection72) : False :=
  exclude_at row88 h inc ban row88_valid

private theorem n87 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection72) : False := by
  by_cases isMember : 71∈Q
  · apply n88 h ?_ ban
    rw [show collection8=insert 71 ({31} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n89 h inc
    rw [show collection92=insert 71 collection72 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row86 : BoundRow :=
  ⟨collection7, collection73, collection30, collection7, collection10, 2, 1, 123, 14, 7, (fun q : ℕ => if q=31 then 123 else if q=47 then 123 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row86_valid : row86.validAt (9/8) := by decide +kernel

private theorem n86 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection7⊆Q)
    (ban : Disjoint Q collection73) : False :=
  exclude_at row86 h inc ban row86_valid

private def row85 : BoundRow :=
  ⟨collection20, collection54, collection30, ({47,61} : Finset ℕ), collection23, 2, 1, 184, 20, 8, (fun q : ℕ => if q=47 then 184 else if q=61 then 184 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row85_valid : row85.validAt (9/8) := by decide +kernel

private theorem n85 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection20⊆Q)
    (ban : Disjoint Q collection54) : False :=
  exclude_at row85 h inc ban row85_valid

private theorem n84 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection7⊆Q)
    (ban : Disjoint Q collection54) : False := by
  by_cases isMember : 61∈Q
  · apply n85 h ?_ ban
    rw [show collection20=insert 61 collection7 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n86 h inc
    rw [show collection73=insert 61 collection54 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n83 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection54) : False := by
  by_cases isMember : 47∈Q
  · apply n84 h ?_ ban
    rw [show collection7=insert 47 ({31} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n87 h inc
    rw [show collection72=insert 47 collection54 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n82 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection54) : False := by
  by_cases isMember : 31∈Q
  · apply n83 h ?_ ban
    rw [show ({31} : Finset ℕ)=insert 31 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n90 h inc
    rw [show collection71=insert 31 collection54 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row81 : BoundRow :=
  ⟨({23} : Finset ℕ), collection55, collection30, ({23} : Finset ℕ), collection11, 2, 1, 47, 12, 7, (fun q : ℕ => if q=23 then 121 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row81_valid : row81.validAt (9/8) := by decide +kernel

private theorem n81 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection55) : False :=
  exclude_at row81 h inc ban row81_valid

private def row80 : BoundRow :=
  ⟨collection6, collection93, collection21, collection6, collection22, 2, 1, 140, 22, 8, (fun q : ℕ => if q=23 then 137 else if q=31 then 140 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row80_valid : row80.validAt (9/8) := by decide +kernel

private theorem n80 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection6⊆Q)
    (ban : Disjoint Q collection93) : False :=
  exclude_at row80 h inc ban row80_valid

private def row79 : BoundRow :=
  ⟨collection19, collection74, collection21, collection19, ({2,3,5,7,11,13} : Finset ℕ), 2, 1, 191, 27, 9, (fun q : ℕ => if q=23 then 137 else if q=31 then 389 else if q=127 then 389 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row79_valid : row79.validAt (9/8) := by decide +kernel

private theorem n79 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection19⊆Q)
    (ban : Disjoint Q collection74) : False :=
  exclude_at row79 h inc ban row79_valid

private theorem n78 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection6⊆Q)
    (ban : Disjoint Q collection74) : False := by
  by_cases isMember : 127∈Q
  · apply n79 h ?_ ban
    rw [show collection19=insert 127 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n80 h inc
    rw [show collection93=insert 127 collection74 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row77 : BoundRow :=
  ⟨collection18, collection94, collection21, ({23,61} : Finset ℕ), collection31, 2, 1, 191, 36, 8, (fun q : ℕ => if q=23 then 243 else if q=61 then 243 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row77_valid : row77.validAt (9/8) := by decide +kernel

private theorem n77 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection18⊆Q)
    (ban : Disjoint Q collection94) : False :=
  exclude_at row77 h inc ban row77_valid

private def row76 : BoundRow :=
  ⟨collection29, collection75, collection21, ({61,137} : Finset ℕ), ({2,11} : Finset ℕ), 2, 0, 2, 49, 8, (fun q : ℕ => if q=61 then 204 else if q=137 then 204 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row76_valid : row76.validAt (9/8) := by decide +kernel

private theorem n76 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection29⊆Q)
    (ban : Disjoint Q collection75) : False :=
  exclude_at row76 h inc ban row76_valid

private theorem n75 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection18⊆Q)
    (ban : Disjoint Q collection75) : False := by
  by_cases isMember : 137∈Q
  · apply n76 h ?_ ban
    rw [show collection29=insert 137 collection18 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n77 h inc
    rw [show collection94=insert 137 collection75 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row74 : BoundRow :=
  ⟨collection28, collection95, collection21, ({23,61,127} : Finset ℕ), collection31, 2, 1, 383, 51, 9, (fun q : ℕ => if q=23 then 367 else if q=61 then 475 else if q=127 then 475 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row74_valid : row74.validAt (9/8) := by decide +kernel

private theorem n74 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection28⊆Q)
    (ban : Disjoint Q collection95) : False :=
  exclude_at row74 h inc ban row74_valid

private def row73 : BoundRow :=
  ⟨collection37, collection76, collection21, ({23,61,127,191} : Finset ℕ), ({2,3,7,11} : Finset ℕ), 2, 0, 2, 70, 10, (fun q : ℕ => if q=23 then 367 else if q=61 then 487 else if q=127 then 924 else if q=191 then 924 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row73_valid : row73.validAt (9/8) := by decide +kernel

private theorem n73 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection37⊆Q)
    (ban : Disjoint Q collection76) : False :=
  exclude_at row73 h inc ban row73_valid

private theorem n72 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection28⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 191∈Q
  · apply n73 h ?_ ban
    rw [show collection37=insert 191 collection28 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n74 h inc
    rw [show collection95=insert 191 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row71 : BoundRow :=
  ⟨collection36, collection56, collection21, ({61,127,137} : Finset ℕ), collection12, 2, 0, 2, 82, 10, (fun q : ℕ => if q=61 then 487 else if q=127 then 518 else if q=137 then 518 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row71_valid : row71.validAt (9/8) := by decide +kernel

private theorem n71 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection36⊆Q)
    (ban : Disjoint Q collection56) : False :=
  exclude_at row71 h inc ban row71_valid

private theorem n70 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection28⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 137∈Q
  · apply n71 h ?_ ban
    rw [show collection36=insert 137 collection28 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n72 h inc
    rw [show collection76=insert 137 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n69 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection18⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 127∈Q
  · apply n70 h ?_ ban
    rw [show collection28=insert 127 collection18 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n75 h inc
    rw [show collection75=insert 127 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n68 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection6⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 61∈Q
  · apply n69 h ?_ ban
    rw [show collection18=insert 61 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n78 h inc
    rw [show collection74=insert 61 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row67 : BoundRow :=
  ⟨collection17, collection77, collection21, collection17, collection32, 2, 0, 2, 44, 9, (fun q : ℕ => if q=23 then 271 else if q=31 then 271 else if q=47 then 271 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row67_valid : row67.validAt (9/8) := by decide +kernel

private theorem n67 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection17⊆Q)
    (ban : Disjoint Q collection77) : False :=
  exclude_at row67 h inc ban row67_valid

private def row66 : BoundRow :=
  ⟨collection27, collection57, collection21, collection27, collection32, 2, 0, 2, 68, 10, (fun q : ℕ => if q=23 then 367 else if q=31 then 677 else if q=47 then 677 else if q=127 then 677 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row66_valid : row66.validAt (9/8) := by decide +kernel

private theorem n66 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection27⊆Q)
    (ban : Disjoint Q collection57) : False :=
  exclude_at row66 h inc ban row66_valid

private theorem n65 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection17⊆Q)
    (ban : Disjoint Q collection57) : False := by
  by_cases isMember : 127∈Q
  · apply n66 h ?_ ban
    rw [show collection27=insert 127 collection17 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n67 h inc
    rw [show collection77=insert 127 collection57 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row64 : BoundRow :=
  ⟨collection26, collection78, collection21, ({23,47,61} : Finset ℕ), collection12, 2, 0, 2, 161, 11, (fun q : ℕ => if q=23 then 1237 else if q=47 then 751 else if q=61 then 1237 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row64_valid : row64.validAt (9/8) := by decide +kernel

private theorem n64 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection26⊆Q)
    (ban : Disjoint Q collection78) : False :=
  exclude_at row64 h inc ban row64_valid

private def row63 : BoundRow :=
  ⟨collection35, collection79, collection21, ({23,47,487} : Finset ℕ), collection11, 2, 0, 2, 242, 11, (fun q : ℕ => if q=23 then 1471 else if q=47 then 1609 else if q=487 then 1609 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row63_valid : row63.validAt (9/8) := by decide +kernel

private theorem n63 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection35⊆Q)
    (ban : Disjoint Q collection79) : False :=
  exclude_at row63 h inc ban row63_valid

private def row62 : BoundRow :=
  ⟨collection41, collection58, collection21, ({23,487,751} : Finset ℕ), ({2,3,7,19} : Finset ℕ), 2, 0, 2, 359, 12, (fun q : ℕ => if q=23 then 1471 else if q=487 then 3461 else if q=751 then 3461 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row62_valid : row62.validAt (9/8) := by decide +kernel

private theorem n62 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection41⊆Q)
    (ban : Disjoint Q collection58) : False :=
  exclude_at row62 h inc ban row62_valid

private theorem n61 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection35⊆Q)
    (ban : Disjoint Q collection58) : False := by
  by_cases isMember : 751∈Q
  · apply n62 h ?_ ban
    rw [show collection41=insert 751 collection35 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n63 h inc
    rw [show collection79=insert 751 collection58 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n60 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection26⊆Q)
    (ban : Disjoint Q collection58) : False := by
  by_cases isMember : 487∈Q
  · apply n61 h ?_ ban
    rw [show collection35=insert 487 collection26 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n64 h inc
    rw [show collection78=insert 487 collection58 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row59 : BoundRow :=
  ⟨collection34, collection96, collection21, ({47,61,367} : Finset ℕ), collection1, 2, 0, 2, 290, 11, (fun q : ℕ => if q=47 then 1889 else if q=61 then 1889 else if q=367 then 1889 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row59_valid : row59.validAt (9/8) := by decide +kernel

private theorem n59 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection34⊆Q)
    (ban : Disjoint Q collection96) : False :=
  exclude_at row59 h inc ban row59_valid

private def row58 : BoundRow :=
  ⟨collection40, collection80, collection21, ({61,367,751} : Finset ℕ), ({2,3,5,19} : Finset ℕ), 2, 0, 2, 473, 13, (fun q : ℕ => if q=61 then 1951 else if q=367 then 4875 else if q=751 then 4875 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row58_valid : row58.validAt (9/8) := by decide +kernel

private theorem n58 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection40⊆Q)
    (ban : Disjoint Q collection80) : False :=
  exclude_at row58 h inc ban row58_valid

private theorem n57 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection34⊆Q)
    (ban : Disjoint Q collection80) : False := by
  by_cases isMember : 751∈Q
  · apply n58 h ?_ ban
    rw [show collection40=insert 751 collection34 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n59 h inc
    rw [show collection96=insert 751 collection80 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row56 : BoundRow :=
  ⟨collection39, collection81, collection21, ({47,61,733} : Finset ℕ), ({2,3,5,31} : Finset ℕ), 2, 0, 2, 481, 13, (fun q : ℕ => if q=47 then 5077 else if q=61 then 1951 else if q=733 then 5077 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row56_valid : row56.validAt (9/8) := by decide +kernel

private theorem n56 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection39⊆Q)
    (ban : Disjoint Q collection81) : False :=
  exclude_at row56 h inc ban row56_valid

private def row55 : BoundRow :=
  ⟨collection44, collection82, collection21, ({61,733,751} : Finset ℕ), ({3,5,11,19,37} : Finset ℕ), 2, 0, 2, 1340, 15, (fun q : ℕ => if q=61 then 26755 else if q=733 then 26755 else if q=751 then 6007 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row55_valid : row55.validAt (9/8) := by decide +kernel

private theorem n55 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection44⊆Q)
    (ban : Disjoint Q collection82) : False :=
  exclude_at row55 h inc ban row55_valid

private def row54 : BoundRow :=
  ⟨collection47, collection97, collection9, ({733,751,1951} : Finset ℕ), ({3,5,7,11} : Finset ℕ), 2, 0, 2, 4286, 16, (fun q : ℕ => if q=733 then 46486 else if q=751 then 46486 else if q=1951 then 15607 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row54_valid : row54.validAt (9/8) := by decide +kernel

private theorem n54 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection47⊆Q)
    (ban : Disjoint Q collection97) : False :=
  exclude_at row54 h inc ban row54_valid

private def row53 : BoundRow :=
  ⟨collection53, collection100, collection9, ({733,751,1951,8191} : Finset ℕ), ({3,5,7,149} : Finset ℕ), 2, 0, 2, 8992, 17, (fun q : ℕ => if q=733 then 86845 else if q=751 then 86845 else if q=1951 then 86845 else if q=8191 then 86845 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row53_valid : row53.validAt (9/8) := by decide +kernel

private theorem n53 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection53⊆Q)
    (ban : Disjoint Q collection100) : False :=
  exclude_at row53 h inc ban row53_valid

private def row52 : BoundRow :=
  ⟨collection70, collection98, collection9, ({733,751,1951,16381} : Finset ℕ), ({3,5,7,17,97,149,181} : Finset ℕ), 2, 0, 2, 19937, 18, (fun q : ℕ => if q=733 then 260130 else if q=751 then 260130 else if q=1951 then 249727 else if q=16381 then 260130 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row52_valid : row52.validAt (9/8) := by decide +kernel

private theorem n52 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection70⊆Q)
    (ban : Disjoint Q collection98) : False :=
  exclude_at row52 h inc ban row52_valid

private theorem n51 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection53⊆Q)
    (ban : Disjoint Q collection98) : False := by
  by_cases isMember : 16381∈Q
  · apply n52 h ?_ ban
    rw [show collection70=insert 16381 collection53 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n53 h inc
    rw [show collection100=insert 16381 collection98 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row50 : BoundRow :=
  ⟨collection69, collection83, collection9, ({733,751,8191,15607} : Finset ℕ), ({3,5,7,17,97} : Finset ℕ), 2, 0, 2, 21218, 19, (fun q : ℕ => if q=733 then 293880 else if q=751 then 293880 else if q=8191 then 262111 else if q=15607 then 293880 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row50_valid : row50.validAt (9/8) := by decide +kernel

private theorem n50 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection69⊆Q)
    (ban : Disjoint Q collection83) : False :=
  exclude_at row50 h inc ban row50_valid

private theorem n49 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection53⊆Q)
    (ban : Disjoint Q collection83) : False := by
  by_cases isMember : 15607∈Q
  · apply n50 h ?_ ban
    rw [show collection69=insert 15607 collection53 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n51 h inc
    rw [show collection98=insert 15607 collection83 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n48 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection47⊆Q)
    (ban : Disjoint Q collection83) : False := by
  by_cases isMember : 8191∈Q
  · apply n49 h ?_ ban
    rw [show collection53=insert 8191 collection47 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n54 h inc
    rw [show collection97=insert 8191 collection83 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row47 : BoundRow :=
  ⟨collection52, collection84, collection9, ({733,1951,6007} : Finset ℕ), ({3,5,17,149} : Finset ℕ), 2, 0, 2, 14965, 17, (fun q : ℕ => if q=733 then 125687 else if q=1951 then 125687 else if q=6007 then 125687 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row47_valid : row47.validAt (9/8) := by decide +kernel

private theorem n47 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection52⊆Q)
    (ban : Disjoint Q collection84) : False :=
  exclude_at row47 h inc ban row47_valid

private def row46 : BoundRow :=
  ⟨collection68, collection99, (∅ : Finset ℕ), ({733,6007,15607} : Finset ℕ), ({3,5,1103} : Finset ℕ), 2, 0, 2, 364016, 22, (fun q : ℕ => if q=733 then 2190045 else if q=6007 then 2190045 else if q=15607 then 2190045 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row46_valid : row46.validAt (9/8) := by decide +kernel

private theorem n46 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection68⊆Q)
    (ban : Disjoint Q collection99) : False :=
  exclude_at row46 h inc ban row46_valid

private def row45 : BoundRow :=
  ⟨collection91, collection85, (∅ : Finset ℕ), ({733,6007,15607,524287} : Finset ℕ), ({2,3,5,7,59,1103} : Finset ℕ), 2, 0, 2, 1190800, 24, (fun q : ℕ => if q=733 then 8806261 else if q=6007 then 9913928 else if q=15607 then 9913928 else if q=524287 then 9913928 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row45_valid : row45.validAt (9/8) := by decide +kernel

private theorem n45 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection91⊆Q)
    (ban : Disjoint Q collection85) : False :=
  exclude_at row45 h inc ban row45_valid

private theorem n44 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection68⊆Q)
    (ban : Disjoint Q collection85) : False := by
  by_cases isMember : 524287∈Q
  · apply n45 h ?_ ban
    rw [show collection91=insert 524287 collection68 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n46 h inc
    rw [show collection99=insert 524287 collection85 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row43 : BoundRow :=
  ⟨collection90, collection59, (∅ : Finset ℕ), ({733,6007,499423} : Finset ℕ), ({2,3,5,7,1103} : Finset ℕ), 2, 0, 2, 1342618, 23, (fun q : ℕ => if q=733 then 8137115 else if q=6007 then 8137115 else if q=499423 then 8137115 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row43_valid : row43.validAt (9/8) := by decide +kernel

private theorem n43 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection90⊆Q)
    (ban : Disjoint Q collection59) : False :=
  exclude_at row43 h inc ban row43_valid

private theorem n42 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection68⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 499423∈Q
  · apply n43 h ?_ ban
    rw [show collection90=insert 499423 collection68 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n44 h inc
    rw [show collection85=insert 499423 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n41 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection52⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 15607∈Q
  · apply n42 h ?_ ban
    rw [show collection68=insert 15607 collection52 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n47 h inc
    rw [show collection84=insert 15607 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n40 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection47⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 6007∈Q
  · apply n41 h ?_ ban
    rw [show collection52=insert 6007 collection47 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n48 h inc
    rw [show collection83=insert 6007 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n39 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection44⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 1951∈Q
  · apply n40 h ?_ ban
    rw [show collection47=insert 1951 collection44 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n55 h inc
    rw [show collection82=insert 1951 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n38 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection39⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 751∈Q
  · apply n39 h ?_ ban
    rw [show collection44=insert 751 collection39 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n56 h inc
    rw [show collection81=insert 751 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n37 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection34⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 733∈Q
  · apply n38 h ?_ ban
    rw [show collection39=insert 733 collection34 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n57 h inc
    rw [show collection80=insert 733 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row36 : BoundRow :=
  ⟨collection38, collection86, collection21, ({47,367,487} : Finset ℕ), ({3,5,7,31} : Finset ℕ), 2, 0, 2, 719, 13, (fun q : ℕ => if q=47 then 5333 else if q=367 then 5333 else if q=487 then 5333 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row36_valid : row36.validAt (9/8) := by decide +kernel

private theorem n36 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection38⊆Q)
    (ban : Disjoint Q collection86) : False :=
  exclude_at row36 h inc ban row36_valid

private def row35 : BoundRow :=
  ⟨collection43, collection60, collection9, ({367,487,751} : Finset ℕ), ({3,5,7,97} : Finset ℕ), 2, 0, 2, 17316, 18, (fun q : ℕ => if q=367 then 155173 else if q=487 then 155173 else if q=751 then 155173 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row35_valid : row35.validAt (9/8) := by decide +kernel

private theorem n35 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection43⊆Q)
    (ban : Disjoint Q collection60) : False :=
  exclude_at row35 h inc ban row35_valid

private theorem n34 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection38⊆Q)
    (ban : Disjoint Q collection60) : False := by
  by_cases isMember : 751∈Q
  · apply n35 h ?_ ban
    rw [show collection43=insert 751 collection38 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n36 h inc
    rw [show collection86=insert 751 collection60 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row33 : BoundRow :=
  ⟨collection42, collection61, ({524287} : Finset ℕ), ({47,487,733} : Finset ℕ), ({2,3,5,17,23} : Finset ℕ), 2, 0, 2, 39850, 20, (fun q : ℕ => if q=47 then 137803 else if q=487 then 591925 else if q=733 then 591925 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row33_valid : row33.validAt (9/8) := by decide +kernel

private theorem n33 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection42⊆Q)
    (ban : Disjoint Q collection61) : False :=
  exclude_at row33 h inc ban row33_valid

private def row32 : BoundRow :=
  ⟨collection46, collection62, ({524287} : Finset ℕ), ({47,487,733,131071} : Finset ℕ), ({2,3,5,11,17,23} : Finset ℕ), 2, 0, 2, 57260, 20, (fun q : ℕ => if q=47 then 586439 else if q=487 then 586439 else if q=733 then 586439 else if q=131071 then 586439 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row32_valid : row32.validAt (9/8) := by decide +kernel

private theorem n32 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection46⊆Q)
    (ban : Disjoint Q collection62) : False :=
  exclude_at row32 h inc ban row32_valid

private def row31 : BoundRow :=
  ⟨collection51, collection48, ({524287} : Finset ℕ), ({487,131071,137803} : Finset ℕ), ({2,3,5,11,23} : Finset ℕ), 2, 0, 2, 97970, 20, (fun q : ℕ => if q=487 then 939710 else if q=131071 then 939710 else if q=137803 then 939710 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row31_valid : row31.validAt (9/8) := by decide +kernel

private theorem n31 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection51⊆Q)
    (ban : Disjoint Q collection48) : False :=
  exclude_at row31 h inc ban row31_valid

private theorem n30 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection46⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 137803∈Q
  · apply n31 h ?_ ban
    rw [show collection51=insert 137803 collection46 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n32 h inc
    rw [show collection62=insert 137803 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n29 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection42⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 131071∈Q
  · apply n30 h ?_ ban
    rw [show collection46=insert 131071 collection42 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n33 h inc
    rw [show collection61=insert 131071 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n28 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection38⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 733∈Q
  · apply n29 h ?_ ban
    rw [show collection42=insert 733 collection38 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n34 h inc
    rw [show collection60=insert 733 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n27 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection34⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 487∈Q
  · apply n28 h ?_ ban
    rw [show collection38=insert 487 collection34 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n37 h inc
    rw [show collection59=insert 487 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n26 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection26⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 367∈Q
  · apply n27 h ?_ ban
    rw [show collection34=insert 367 collection26 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n60 h inc
    rw [show collection58=insert 367 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n25 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection17⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 61∈Q
  · apply n26 h ?_ ban
    rw [show collection26=insert 61 collection17 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n65 h inc
    rw [show collection57=insert 61 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n24 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection6⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 47∈Q
  · apply n25 h ?_ ban
    rw [show collection17=insert 47 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n68 h inc
    rw [show collection56=insert 47 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n23 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({23} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 31∈Q
  · apply n24 h ?_ ban
    rw [show collection6=insert 31 ({23} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n81 h inc
    rw [show collection55=insert 31 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n22 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 23∈Q
  · apply n23 h ?_ ban
    rw [show ({23} : Finset ℕ)=insert 23 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n82 h inc
    rw [show collection54=insert 23 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row21 : BoundRow :=
  ⟨({11} : Finset ℕ), collection87, collection21, ({11} : Finset ℕ), collection10, 2, 1, 132, 31, 8, (fun q : ℕ => if q=11 then 131 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row21_valid : row21.validAt (9/8) := by decide +kernel

private theorem n21 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection87) : False :=
  exclude_at row21 h inc ban row21_valid

private def row20 : BoundRow :=
  ⟨collection5, collection88, collection21, collection5, collection23, 2, 1, 191, 43, 9, (fun q : ℕ => if q=11 then 263 else if q=127 then 436 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row20_valid : row20.validAt (9/8) := by decide +kernel

private theorem n20 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection5⊆Q)
    (ban : Disjoint Q collection88) : False :=
  exclude_at row20 h inc ban row20_valid

private def row19 : BoundRow :=
  ⟨collection16, collection63, collection21, ({127,131} : Finset ℕ), collection12, 2, 0, 2, 64, 9, (fun q : ℕ => if q=127 then 266 else if q=131 then 266 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row19_valid : row19.validAt (9/8) := by decide +kernel

private theorem n19 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection16⊆Q)
    (ban : Disjoint Q collection63) : False :=
  exclude_at row19 h inc ban row19_valid

private theorem n18 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection5⊆Q)
    (ban : Disjoint Q collection63) : False := by
  by_cases isMember : 131∈Q
  · apply n19 h ?_ ban
    rw [show collection16=insert 131 collection5 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n20 h inc
    rw [show collection88=insert 131 collection63 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n17 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection63) : False := by
  by_cases isMember : 127∈Q
  · apply n18 h ?_ ban
    rw [show collection5=insert 127 ({11} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n21 h inc
    rw [show collection87=insert 127 collection63 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row16 : BoundRow :=
  ⟨collection4, collection64, collection21, collection4, ({3,5,11} : Finset ℕ), 2, 0, 2, 102, 9, (fun q : ℕ => if q=11 then 424 else if q=47 then 424 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row16_valid : row16.validAt (9/8) := by decide +kernel

private theorem n16 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection4⊆Q)
    (ban : Disjoint Q collection64) : False :=
  exclude_at row16 h inc ban row16_valid

private def row15 : BoundRow :=
  ⟨collection15, collection89, collection21, collection15, ({2,3,5,19,31} : Finset ℕ), 2, 0, 2, 532, 12, (fun q : ℕ => if q=11 then 3723 else if q=47 then 3723 else if q=127 then 3723 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row15_valid : row15.validAt (9/8) := by decide +kernel

private theorem n15 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection15⊆Q)
    (ban : Disjoint Q collection89) : False :=
  exclude_at row15 h inc ban row15_valid

private def row14 : BoundRow :=
  ⟨collection25, collection65, collection21, ({127,1033} : Finset ℕ), ({3,5,17} : Finset ℕ), 2, 0, 2, 1101, 13, (fun q : ℕ => if q=127 then 6209 else if q=1033 then 6209 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row14_valid : row14.validAt (9/8) := by decide +kernel

private theorem n14 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection25⊆Q)
    (ban : Disjoint Q collection65) : False :=
  exclude_at row14 h inc ban row14_valid

private theorem n13 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection15⊆Q)
    (ban : Disjoint Q collection65) : False := by
  by_cases isMember : 1033∈Q
  · apply n14 h ?_ ban
    rw [show collection25=insert 1033 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n15 h inc
    rw [show collection89=insert 1033 collection65 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row12 : BoundRow :=
  ⟨collection24, collection66, collection21, ({11,127,751} : Finset ℕ), ({2,3,5,7,17,37} : Finset ℕ), 2, 0, 2, 1836, 15, (fun q : ℕ => if q=11 then 21342 else if q=127 then 21342 else if q=751 then 21342 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row12_valid : row12.validAt (9/8) := by decide +kernel

private theorem n12 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection24⊆Q)
    (ban : Disjoint Q collection66) : False :=
  exclude_at row12 h inc ban row12_valid

private def row11 : BoundRow :=
  ⟨collection33, collection49, collection21, ({11,127,6007} : Finset ℕ), ({2,3,5,7,17,37,41} : Finset ℕ), 2, 0, 2, 2645, 16, (fun q : ℕ => if q=11 then 52316 else if q=127 then 52316 else if q=6007 then 52316 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row11_valid : row11.validAt (9/8) := by decide +kernel

private theorem n11 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection33⊆Q)
    (ban : Disjoint Q collection49) : False :=
  exclude_at row11 h inc ban row11_valid

private theorem n10 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection24⊆Q)
    (ban : Disjoint Q collection49) : False := by
  by_cases isMember : 6007∈Q
  · apply n11 h ?_ ban
    rw [show collection33=insert 6007 collection24 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n12 h inc
    rw [show collection66=insert 6007 collection49 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n9 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection15⊆Q)
    (ban : Disjoint Q collection49) : False := by
  by_cases isMember : 751∈Q
  · apply n10 h ?_ ban
    rw [show collection24=insert 751 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n13 h inc
    rw [show collection65=insert 751 collection49 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n8 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection4⊆Q)
    (ban : Disjoint Q collection49) : False := by
  by_cases isMember : 127∈Q
  · apply n9 h ?_ ban
    rw [show collection15=insert 127 collection4 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n16 h inc
    rw [show collection64=insert 127 collection49 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n7 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection49) : False := by
  by_cases isMember : 47∈Q
  · apply n8 h ?_ ban
    rw [show collection4=insert 47 ({11} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n17 h inc
    rw [show collection63=insert 47 collection49 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row6 : BoundRow :=
  ⟨collection3, collection67, collection21, ({43} : Finset ℕ), collection22, 2, 1, 383, 127, 10, (fun q : ℕ => if q=43 then 871 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row6_valid : row6.validAt (9/8) := by decide +kernel

private theorem n6 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection3⊆Q)
    (ban : Disjoint Q collection67) : False :=
  exclude_at row6 h inc ban row6_valid

private def row5 : BoundRow :=
  ⟨collection14, collection50, collection21, ({257} : Finset ℕ), collection1, 2, 0, 2, 255, 10, (fun q : ℕ => if q=257 then 551 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row5_valid : row5.validAt (9/8) := by decide +kernel

private theorem n5 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection14⊆Q)
    (ban : Disjoint Q collection50) : False :=
  exclude_at row5 h inc ban row5_valid

private theorem n4 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection3⊆Q)
    (ban : Disjoint Q collection50) : False := by
  by_cases isMember : 257∈Q
  · apply n5 h ?_ ban
    rw [show collection14=insert 257 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n6 h inc
    rw [show collection67=insert 257 collection50 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row3 : BoundRow :=
  ⟨collection13, collection45, collection21, ({43,191} : Finset ℕ), ({3,5,7} : Finset ℕ), 2, 0, 2, 390, 11, (fun q : ℕ => if q=43 then 1742 else if q=191 then 1742 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row3_valid : row3.validAt (9/8) := by decide +kernel

private theorem n3 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection13⊆Q)
    (ban : Disjoint Q collection45) : False :=
  exclude_at row3 h inc ban row3_valid

private theorem n2 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : collection3⊆Q)
    (ban : Disjoint Q collection45) : False := by
  by_cases isMember : 191∈Q
  · apply n3 h ?_ ban
    rw [show collection13=insert 191 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n4 h inc
    rw [show collection50=insert 191 collection45 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n1 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection45) : False := by
  by_cases isMember : 43∈Q
  · apply n2 h ?_ ban
    rw [show collection3=insert 43 ({11} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n7 h inc
    rw [show collection49=insert 43 collection45 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection45) : False := by
  by_cases isMember : 11∈Q
  · apply n1 h ?_ ban
    rw [show ({11} : Finset ℕ)=insert 11 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n22 h inc
    rw [show collection48=insert 11 collection45 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2)
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False :=
  n0 h inc (by rw [show collection45=({3,5,7,17,67,83,331,661} : Finset ℕ) by decide]; exact ban)

end E11NineEighths

namespace E11FirstPrime
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({2,3} : Finset ℕ)
private def collection2 : Finset ℕ := insert 23 ({11} : Finset ℕ)
private def collection3 : Finset ℕ := insert 31 ({11} : Finset ℕ)
private def collection4 : Finset ℕ := insert 53 ({11} : Finset ℕ)
private def collection5 : Finset ℕ := ({2,3,5} : Finset ℕ)
private def collection6 : Finset ℕ := insert 31 collection2
private def collection7 : Finset ℕ := insert 71 collection2
private def collection8 : Finset ℕ := insert 43 collection3
private def collection9 : Finset ℕ := insert 53 collection3
private def collection10 : Finset ℕ := insert 61 collection3
private def collection11 : Finset ℕ := insert 71 collection3
private def collection12 : Finset ℕ := ({8191,131071,524287} : Finset ℕ)
private def collection13 : Finset ℕ := ({2,3,5,7} : Finset ℕ)
private def collection14 : Finset ℕ := ({2,3,5,11} : Finset ℕ)
private def collection15 : Finset ℕ := insert 43 collection6
private def collection16 : Finset ℕ := insert 61 collection6
private def collection17 : Finset ℕ := insert 71 collection6
private def collection18 : Finset ℕ := insert 53 collection8
private def collection19 : Finset ℕ := insert 61 collection8
private def collection20 : Finset ℕ := insert 71 collection8
private def collection21 : Finset ℕ := ({127,8191,131071,524287} : Finset ℕ)
private def collection22 : Finset ℕ := ({2,3,5,7,11} : Finset ℕ)
private def collection23 : Finset ℕ := insert 61 collection15
private def collection24 : Finset ℕ := insert 71 collection15
private def collection25 : Finset ℕ := insert 127 collection15
private def collection26 : Finset ℕ := insert 71 collection16
private def collection27 : Finset ℕ := insert 127 collection16
private def collection28 : Finset ℕ := insert 107 collection19
private def collection29 : Finset ℕ := ({2,3,5,7,11,13} : Finset ℕ)
private def collection30 : Finset ℕ := insert 71 collection23
private def collection31 : Finset ℕ := insert 127 collection23
private def collection32 : Finset ℕ := insert 137 collection23
private def collection33 : Finset ℕ := insert 191 collection23
private def collection34 : Finset ℕ := insert 137 collection25
private def collection35 : Finset ℕ := insert 137 collection27
private def collection36 : Finset ℕ := insert 127 collection30
private def collection37 : Finset ℕ := insert 137 collection31
private def collection38 : Finset ℕ := insert 191 collection31
private def collection39 : Finset ℕ := insert 257 collection31
private def collection40 : Finset ℕ := insert 283 collection36
private def collection41 : Finset ℕ := insert 191 collection37
private def collection42 : Finset ℕ := insert 257 collection37
private def collection43 : Finset ℕ := insert 257 collection38
private def collection44 : Finset ℕ := ({3,5,7,17,47,67,83,331,661} : Finset ℕ)
private def collection45 : Finset ℕ := insert 487 collection40
private def collection46 : Finset ℕ := insert 23 collection44
private def collection47 : Finset ℕ := insert 31 collection44
private def collection48 : Finset ℕ := insert 43 collection44
private def collection49 : Finset ℕ := insert 61 collection44
private def collection50 : Finset ℕ := insert 71 collection44
private def collection51 : Finset ℕ := insert 127 collection44
private def collection52 : Finset ℕ := insert 283 collection44
private def collection53 : Finset ℕ := insert 487 collection44
private def collection54 : Finset ℕ := insert 31 collection46
private def collection55 : Finset ℕ := insert 43 collection46
private def collection56 : Finset ℕ := insert 53 collection46
private def collection57 : Finset ℕ := insert 71 collection47
private def collection58 : Finset ℕ := insert 61 collection48
private def collection59 : Finset ℕ := insert 71 collection48
private def collection60 : Finset ℕ := insert 71 collection49
private def collection61 : Finset ℕ := insert 127 collection50
private def collection62 : Finset ℕ := insert 137 collection50
private def collection63 : Finset ℕ := insert 191 collection50
private def collection64 : Finset ℕ := insert 53 collection54
private def collection65 : Finset ℕ := insert 53 collection55
private def collection66 : Finset ℕ := insert 71 collection56
private def collection67 : Finset ℕ := insert 71 collection58
private def collection68 : Finset ℕ := insert 127 collection59
private def collection69 : Finset ℕ := insert 137 collection59
private def collection70 : Finset ℕ := insert 127 collection60
private def collection71 : Finset ℕ := insert 137 collection60
private def collection72 : Finset ℕ := insert 137 collection61
private def collection73 : Finset ℕ := insert 191 collection62
private def collection74 : Finset ℕ := insert 257 collection62
private def collection75 : Finset ℕ := insert 257 collection63
private def collection76 : Finset ℕ := insert 71 collection65
private def collection77 : Finset ℕ := insert 61 collection66
private def collection78 : Finset ℕ := insert 107 collection66
private def collection79 : Finset ℕ := insert 191 collection72
private def collection80 : Finset ℕ := insert 257 collection73
private def collection81 : Finset ℕ := insert 61 collection76

private def row72 : BoundRow :=
  ⟨({11} : Finset ℕ), collection64, collection21, ({11} : Finset ℕ), collection5, 4, 3, 70, 6, 7, (fun q : ℕ => if q=11 then 43 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row72_valid : row72.valid := by decide +kernel

private theorem n72 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection64) : False :=
  exclude_row row72 h inc ban row72_valid

private def row71 : BoundRow :=
  ⟨collection4, collection54, collection21, collection4, collection1, 4, 0, 2, 7, 6, (fun q : ℕ => if q=11 then 36 else if q=53 then 36 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row71_valid : row71.valid := by decide +kernel

private theorem n71 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection4⊆Q)
    (ban : Disjoint Q collection54) : False :=
  exclude_row row71 h inc ban row71_valid

private theorem n70 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection54) : False := by
  by_cases isMember : 53∈Q
  · apply n71 h ?_ ban
    rw [show collection4=insert 53 ({11} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n72 h inc
    rw [show collection64=insert 53 collection54 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row69 : BoundRow :=
  ⟨collection3, collection81, collection21, collection3, collection5, 4, 3, 100, 8, 7, (fun q : ℕ => if q=11 then 100 else if q=31 then 100 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row69_valid : row69.valid := by decide +kernel

private theorem n69 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection3⊆Q)
    (ban : Disjoint Q collection81) : False :=
  exclude_row row69 h inc ban row69_valid

private def row68 : BoundRow :=
  ⟨collection10, collection76, collection21, ({11,61} : Finset ℕ), collection14, 4, 3, 107, 9, 8, (fun q : ℕ => if q=11 then 131 else if q=61 then 152 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row68_valid : row68.valid := by decide +kernel

private theorem n68 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection10⊆Q)
    (ban : Disjoint Q collection76) : False :=
  exclude_row row68 h inc ban row68_valid

private theorem n67 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection3⊆Q)
    (ban : Disjoint Q collection76) : False := by
  by_cases isMember : 61∈Q
  · apply n68 h ?_ ban
    rw [show collection10=insert 61 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n69 h inc
    rw [show collection81=insert 61 collection76 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row66 : BoundRow :=
  ⟨collection11, collection65, collection21, collection11, collection5, 4, 1, 112, 9, 7, (fun q : ℕ => if q=11 then 112 else if q=31 then 61 else if q=71 then 112 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row66_valid : row66.valid := by decide +kernel

private theorem n66 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection11⊆Q)
    (ban : Disjoint Q collection65) : False :=
  exclude_row row66 h inc ban row66_valid

private theorem n65 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection3⊆Q)
    (ban : Disjoint Q collection65) : False := by
  by_cases isMember : 71∈Q
  · apply n66 h ?_ ban
    rw [show collection11=insert 71 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n67 h inc
    rw [show collection76=insert 71 collection65 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row64 : BoundRow :=
  ⟨collection9, collection55, collection21, collection9, collection1, 4, 0, 2, 9, 7, (fun q : ℕ => if q=11 then 82 else if q=31 then 61 else if q=53 then 82 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row64_valid : row64.valid := by decide +kernel

private theorem n64 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection9⊆Q)
    (ban : Disjoint Q collection55) : False :=
  exclude_row row64 h inc ban row64_valid

private theorem n63 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection3⊆Q)
    (ban : Disjoint Q collection55) : False := by
  by_cases isMember : 53∈Q
  · apply n64 h ?_ ban
    rw [show collection9=insert 53 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n65 h inc
    rw [show collection65=insert 53 collection55 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row62 : BoundRow :=
  ⟨collection8, collection77, collection21, ({31,43} : Finset ℕ), collection5, 4, 3, 107, 10, 8, (fun q : ℕ => if q=31 then 185 else if q=43 then 185 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row62_valid : row62.valid := by decide +kernel

private theorem n62 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection8⊆Q)
    (ban : Disjoint Q collection77) : False :=
  exclude_row row62 h inc ban row62_valid

private def row61 : BoundRow :=
  ⟨collection19, collection78, collection21, ({43,61} : Finset ℕ), ({2,5,11} : Finset ℕ), 4, 3, 163, 12, 8, (fun q : ℕ => if q=43 then 163 else if q=61 then 163 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row61_valid : row61.valid := by decide +kernel

private theorem n61 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection19⊆Q)
    (ban : Disjoint Q collection78) : False :=
  exclude_row row61 h inc ban row61_valid

private def row60 : BoundRow :=
  ⟨collection28, collection66, collection21, ({43,61,107} : Finset ℕ), ({2,5} : Finset ℕ), 4, 0, 2, 14, 7, (fun q : ℕ => if q=43 then 115 else if q=61 then 115 else if q=107 then 115 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row60_valid : row60.valid := by decide +kernel

private theorem n60 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection28⊆Q)
    (ban : Disjoint Q collection66) : False :=
  exclude_row row60 h inc ban row60_valid

private theorem n59 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection19⊆Q)
    (ban : Disjoint Q collection66) : False := by
  by_cases isMember : 107∈Q
  · apply n60 h ?_ ban
    rw [show collection28=insert 107 collection19 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n61 h inc
    rw [show collection78=insert 107 collection66 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n58 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection8⊆Q)
    (ban : Disjoint Q collection66) : False := by
  by_cases isMember : 61∈Q
  · apply n59 h ?_ ban
    rw [show collection19=insert 61 collection8 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n62 h inc
    rw [show collection77=insert 61 collection66 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row57 : BoundRow :=
  ⟨collection20, collection56, collection21, ({31,43,71} : Finset ℕ), collection5, 4, 1, 191, 12, 8, (fun q : ℕ => if q=31 then 61 else if q=43 then 195 else if q=71 then 195 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row57_valid : row57.valid := by decide +kernel

private theorem n57 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection20⊆Q)
    (ban : Disjoint Q collection56) : False :=
  exclude_row row57 h inc ban row57_valid

private theorem n56 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection8⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 71∈Q
  · apply n57 h ?_ ban
    rw [show collection20=insert 71 collection8 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n58 h inc
    rw [show collection66=insert 71 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row55 : BoundRow :=
  ⟨collection18, collection46, collection21, ({31,43,53} : Finset ℕ), collection5, 4, 0, 2, 12, 8, (fun q : ℕ => if q=31 then 61 else if q=43 then 152 else if q=53 then 152 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row55_valid : row55.valid := by decide +kernel

private theorem n55 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection18⊆Q)
    (ban : Disjoint Q collection46) : False :=
  exclude_row row55 h inc ban row55_valid

private theorem n54 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection8⊆Q)
    (ban : Disjoint Q collection46) : False := by
  by_cases isMember : 53∈Q
  · apply n55 h ?_ ban
    rw [show collection18=insert 53 collection8 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n56 h inc
    rw [show collection56=insert 53 collection46 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n53 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection3⊆Q)
    (ban : Disjoint Q collection46) : False := by
  by_cases isMember : 43∈Q
  · apply n54 h ?_ ban
    rw [show collection8=insert 43 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n63 h inc
    rw [show collection55=insert 43 collection46 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n52 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection46) : False := by
  by_cases isMember : 31∈Q
  · apply n53 h ?_ ban
    rw [show collection3=insert 31 ({11} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n70 h inc
    rw [show collection54=insert 31 collection46 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row51 : BoundRow :=
  ⟨collection2, collection57, collection21, collection2, collection13, 4, 2, 139, 8, 8, (fun q : ℕ => if q=11 then 43 else if q=23 then 137 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row51_valid : row51.valid := by decide +kernel

private theorem n51 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection2⊆Q)
    (ban : Disjoint Q collection57) : False :=
  exclude_row row51 h inc ban row51_valid

private def row50 : BoundRow :=
  ⟨collection7, collection47, collection21, collection7, ({2,3,7} : Finset ℕ), 4, 0, 2, 10, 8, (fun q : ℕ => if q=11 then 43 else if q=23 then 136 else if q=71 then 136 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row50_valid : row50.valid := by decide +kernel

private theorem n50 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection7⊆Q)
    (ban : Disjoint Q collection47) : False :=
  exclude_row row50 h inc ban row50_valid

private theorem n49 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection2⊆Q)
    (ban : Disjoint Q collection47) : False := by
  by_cases isMember : 71∈Q
  · apply n50 h ?_ ban
    rw [show collection7=insert 71 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n51 h inc
    rw [show collection57=insert 71 collection47 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row48 : BoundRow :=
  ⟨collection6, collection67, collection21, collection6, collection29, 4, 2, 191, 12, 9, (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=31 then 270 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row48_valid : row48.valid := by decide +kernel

private theorem n48 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection6⊆Q)
    (ban : Disjoint Q collection67) : False :=
  exclude_row row48 h inc ban row48_valid

private def row47 : BoundRow :=
  ⟨collection17, collection58, collection21, collection17, collection13, 4, 0, 2, 16, 8, (fun q : ℕ => if q=11 then 181 else if q=23 then 181 else if q=31 then 181 else if q=71 then 181 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row47_valid : row47.valid := by decide +kernel

private theorem n47 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection17⊆Q)
    (ban : Disjoint Q collection58) : False :=
  exclude_row row47 h inc ban row47_valid

private theorem n46 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection6⊆Q)
    (ban : Disjoint Q collection58) : False := by
  by_cases isMember : 71∈Q
  · apply n47 h ?_ ban
    rw [show collection17=insert 71 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n48 h inc
    rw [show collection67=insert 71 collection58 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row45 : BoundRow :=
  ⟨collection16, collection68, collection12, ({11,23,61} : Finset ℕ), collection22, 4, 2, 191, 16, 9, (fun q : ℕ => if q=11 then 131 else if q=23 then 137 else if q=61 then 290 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row45_valid : row45.valid := by decide +kernel

private theorem n45 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection16⊆Q)
    (ban : Disjoint Q collection68) : False :=
  exclude_row row45 h inc ban row45_valid

private def row44 : BoundRow :=
  ⟨collection27, collection69, collection12, ({11,23,61,127} : Finset ℕ), collection22, 4, 2, 191, 19, 9, (fun q : ℕ => if q=11 then 131 else if q=23 then 367 else if q=61 then 487 else if q=127 then 487 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row44_valid : row44.valid := by decide +kernel

private theorem n44 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection27⊆Q)
    (ban : Disjoint Q collection69) : False :=
  exclude_row row44 h inc ban row44_valid

private def row43 : BoundRow :=
  ⟨collection35, collection59, collection12, ({11,61,127,137} : Finset ℕ), collection14, 4, 1, 191, 22, 9, (fun q : ℕ => if q=11 then 131 else if q=61 then 356 else if q=127 then 356 else if q=137 then 356 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row43_valid : row43.valid := by decide +kernel

private theorem n43 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection35⊆Q)
    (ban : Disjoint Q collection59) : False :=
  exclude_row row43 h inc ban row43_valid

private theorem n42 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection27⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 137∈Q
  · apply n43 h ?_ ban
    rw [show collection35=insert 137 collection27 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n44 h inc
    rw [show collection69=insert 137 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n41 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection16⊆Q)
    (ban : Disjoint Q collection59) : False := by
  by_cases isMember : 127∈Q
  · apply n42 h ?_ ban
    rw [show collection27=insert 127 collection16 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n45 h inc
    rw [show collection68=insert 127 collection59 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row40 : BoundRow :=
  ⟨collection26, collection48, collection21, ({11,23,61,71} : Finset ℕ), collection22, 4, 0, 2, 22, 9, (fun q : ℕ => if q=11 then 287 else if q=23 then 287 else if q=61 then 287 else if q=71 then 283 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row40_valid : row40.valid := by decide +kernel

private theorem n40 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection26⊆Q)
    (ban : Disjoint Q collection48) : False :=
  exclude_row row40 h inc ban row40_valid

private theorem n39 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection16⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 71∈Q
  · apply n40 h ?_ ban
    rw [show collection26=insert 71 collection16 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n41 h inc
    rw [show collection59=insert 71 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n38 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection6⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 61∈Q
  · apply n39 h ?_ ban
    rw [show collection16=insert 61 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n46 h inc
    rw [show collection58=insert 61 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row37 : BoundRow :=
  ⟨collection15, collection70, collection12, ({23,31,43} : Finset ℕ), collection29, 4, 2, 191, 19, 9, (fun q : ℕ => if q=23 then 137 else if q=31 then 261 else if q=43 then 257 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row37_valid : row37.valid := by decide +kernel

private theorem n37 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection15⊆Q)
    (ban : Disjoint Q collection70) : False :=
  exclude_row row37 h inc ban row37_valid

private def row36 : BoundRow :=
  ⟨collection25, collection71, collection12, ({23,31,43,127} : Finset ℕ), collection29, 4, 2, 191, 22, 9, (fun q : ℕ => if q=23 then 367 else if q=31 then 446 else if q=43 then 257 else if q=127 then 446 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row36_valid : row36.valid := by decide +kernel

private theorem n36 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection25⊆Q)
    (ban : Disjoint Q collection71) : False :=
  exclude_row row36 h inc ban row36_valid

private def row35 : BoundRow :=
  ⟨collection34, collection60, collection12, ({31,43,127,137} : Finset ℕ), ({2,3,5,11,13} : Finset ℕ), 4, 1, 191, 27, 9, (fun q : ℕ => if q=31 then 341 else if q=43 then 257 else if q=127 then 341 else if q=137 then 341 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row35_valid : row35.valid := by decide +kernel

private theorem n35 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection34⊆Q)
    (ban : Disjoint Q collection60) : False :=
  exclude_row row35 h inc ban row35_valid

private theorem n34 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection25⊆Q)
    (ban : Disjoint Q collection60) : False := by
  by_cases isMember : 137∈Q
  · apply n35 h ?_ ban
    rw [show collection34=insert 137 collection25 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n36 h inc
    rw [show collection71=insert 137 collection60 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n33 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection15⊆Q)
    (ban : Disjoint Q collection60) : False := by
  by_cases isMember : 127∈Q
  · apply n34 h ?_ ban
    rw [show collection25=insert 127 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n37 h inc
    rw [show collection70=insert 127 collection60 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row32 : BoundRow :=
  ⟨collection24, collection49, collection21, ({23,31,43,71} : Finset ℕ), ({2,3,5,7,13} : Finset ℕ), 4, 0, 2, 26, 9, (fun q : ℕ => if q=23 then 367 else if q=31 then 458 else if q=43 then 458 else if q=71 then 283 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row32_valid : row32.valid := by decide +kernel

private theorem n32 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection24⊆Q)
    (ban : Disjoint Q collection49) : False :=
  exclude_row row32 h inc ban row32_valid

private theorem n31 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection15⊆Q)
    (ban : Disjoint Q collection49) : False := by
  by_cases isMember : 71∈Q
  · apply n32 h ?_ ban
    rw [show collection24=insert 71 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n33 h inc
    rw [show collection60=insert 71 collection49 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row30 : BoundRow :=
  ⟨collection23, collection79, collection12, ({23,43,61} : Finset ℕ), collection22, 4, 2, 297, 28, 9, (fun q : ℕ => if q=23 then 297 else if q=43 then 257 else if q=61 then 297 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row30_valid : row30.valid := by decide +kernel

private theorem n30 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection23⊆Q)
    (ban : Disjoint Q collection79) : False :=
  exclude_row row30 h inc ban row30_valid

private def row29 : BoundRow :=
  ⟨collection33, collection72, collection12, ({23,43,61,191} : Finset ℕ), collection22, 4, 1, 369, 33, 9, (fun q : ℕ => if q=23 then 367 else if q=43 then 257 else if q=61 then 369 else if q=191 then 369 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row29_valid : row29.valid := by decide +kernel

private theorem n29 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection33⊆Q)
    (ban : Disjoint Q collection72) : False :=
  exclude_row row29 h inc ban row29_valid

private theorem n28 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection23⊆Q)
    (ban : Disjoint Q collection72) : False := by
  by_cases isMember : 191∈Q
  · apply n29 h ?_ ban
    rw [show collection33=insert 191 collection23 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n30 h inc
    rw [show collection79=insert 191 collection72 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row27 : BoundRow :=
  ⟨collection32, collection61, collection12, ({43,61,137} : Finset ℕ), collection14, 4, 1, 191, 35, 9, (fun q : ℕ => if q=43 then 257 else if q=61 then 435 else if q=137 then 435 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row27_valid : row27.valid := by decide +kernel

private theorem n27 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection32⊆Q)
    (ban : Disjoint Q collection61) : False :=
  exclude_row row27 h inc ban row27_valid

private theorem n26 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection23⊆Q)
    (ban : Disjoint Q collection61) : False := by
  by_cases isMember : 137∈Q
  · apply n27 h ?_ ban
    rw [show collection32=insert 137 collection23 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n28 h inc
    rw [show collection72=insert 137 collection61 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row25 : BoundRow :=
  ⟨collection31, collection80, collection12, ({23,43,61,127} : Finset ℕ), collection22, 4, 2, 383, 36, 10, (fun q : ℕ => if q=23 then 367 else if q=43 then 581 else if q=61 then 487 else if q=127 then 581 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row25_valid : row25.valid := by decide +kernel

private theorem n25 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection31⊆Q)
    (ban : Disjoint Q collection80) : False :=
  exclude_row row25 h inc ban row25_valid

private def row24 : BoundRow :=
  ⟨collection39, collection73, collection12, ({23,61,127,257} : Finset ℕ), collection22, 4, 1, 383, 42, 9, (fun q : ℕ => if q=23 then 367 else if q=61 then 487 else if q=127 then 487 else if q=257 then 487 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row24_valid : row24.valid := by decide +kernel

private theorem n24 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection39⊆Q)
    (ban : Disjoint Q collection73) : False :=
  exclude_row row24 h inc ban row24_valid

private theorem n23 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection31⊆Q)
    (ban : Disjoint Q collection73) : False := by
  by_cases isMember : 257∈Q
  · apply n24 h ?_ ban
    rw [show collection39=insert 257 collection31 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n25 h inc
    rw [show collection80=insert 257 collection73 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row22 : BoundRow :=
  ⟨collection38, collection74, collection12, ({23,43,61,127,191} : Finset ℕ), collection22, 4, 1, 383, 45, 10, (fun q : ℕ => if q=23 then 367 else if q=43 then 939 else if q=61 then 487 else if q=127 then 761 else if q=191 then 939 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row22_valid : row22.valid := by decide +kernel

private theorem n22 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection38⊆Q)
    (ban : Disjoint Q collection74) : False :=
  exclude_row row22 h inc ban row22_valid

private def row21 : BoundRow :=
  ⟨collection43, collection62, collection12, ({23,61,127,191,257} : Finset ℕ), ({2,3,7,11} : Finset ℕ), 4, 0, 2, 54, 10, (fun q : ℕ => if q=23 then 367 else if q=61 then 487 else if q=127 then 730 else if q=191 then 730 else if q=257 then 730 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row21_valid : row21.valid := by decide +kernel

private theorem n21 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection43⊆Q)
    (ban : Disjoint Q collection62) : False :=
  exclude_row row21 h inc ban row21_valid

private theorem n20 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection38⊆Q)
    (ban : Disjoint Q collection62) : False := by
  by_cases isMember : 257∈Q
  · apply n21 h ?_ ban
    rw [show collection43=insert 257 collection38 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n22 h inc
    rw [show collection74=insert 257 collection62 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n19 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection31⊆Q)
    (ban : Disjoint Q collection62) : False := by
  by_cases isMember : 191∈Q
  · apply n20 h ?_ ban
    rw [show collection38=insert 191 collection31 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n23 h inc
    rw [show collection73=insert 191 collection62 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row18 : BoundRow :=
  ⟨collection37, collection75, collection12, ({43,61,127,137} : Finset ℕ), collection22, 4, 1, 383, 49, 10, (fun q : ℕ => if q=43 then 604 else if q=61 then 487 else if q=127 then 604 else if q=137 then 547 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row18_valid : row18.valid := by decide +kernel

private theorem n18 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection37⊆Q)
    (ban : Disjoint Q collection75) : False :=
  exclude_row row18 h inc ban row18_valid

private def row17 : BoundRow :=
  ⟨collection42, collection63, collection12, ({61,127,137,257} : Finset ℕ), ({2,3,11} : Finset ℕ), 4, 0, 2, 62, 10, (fun q : ℕ => if q=61 then 487 else if q=127 then 517 else if q=137 then 517 else if q=257 then 517 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row17_valid : row17.valid := by decide +kernel

private theorem n17 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection42⊆Q)
    (ban : Disjoint Q collection63) : False :=
  exclude_row row17 h inc ban row17_valid

private theorem n16 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection37⊆Q)
    (ban : Disjoint Q collection63) : False := by
  by_cases isMember : 257∈Q
  · apply n17 h ?_ ban
    rw [show collection42=insert 257 collection37 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n18 h inc
    rw [show collection75=insert 257 collection63 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row15 : BoundRow :=
  ⟨collection41, collection50, collection12, ({43,61,127,137,191} : Finset ℕ), collection22, 4, 0, 2, 67, 10, (fun q : ℕ => if q=43 then 905 else if q=61 then 487 else if q=127 then 905 else if q=137 then 547 else if q=191 then 905 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row15_valid : row15.valid := by decide +kernel

private theorem n15 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection41⊆Q)
    (ban : Disjoint Q collection50) : False :=
  exclude_row row15 h inc ban row15_valid

private theorem n14 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection37⊆Q)
    (ban : Disjoint Q collection50) : False := by
  by_cases isMember : 191∈Q
  · apply n15 h ?_ ban
    rw [show collection41=insert 191 collection37 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n16 h inc
    rw [show collection63=insert 191 collection50 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n13 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection31⊆Q)
    (ban : Disjoint Q collection50) : False := by
  by_cases isMember : 137∈Q
  · apply n14 h ?_ ban
    rw [show collection37=insert 137 collection31 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n19 h inc
    rw [show collection62=insert 137 collection50 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n12 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection23⊆Q)
    (ban : Disjoint Q collection50) : False := by
  by_cases isMember : 127∈Q
  · apply n13 h ?_ ban
    rw [show collection31=insert 127 collection23 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n26 h inc
    rw [show collection61=insert 127 collection50 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row11 : BoundRow :=
  ⟨collection30, collection51, collection12, ({23,43,61,71} : Finset ℕ), collection22, 4, 0, 2, 47, 9, (fun q : ℕ => if q=23 then 367 else if q=43 then 487 else if q=61 then 487 else if q=71 then 283 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row11_valid : row11.valid := by decide +kernel

private theorem n11 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection30⊆Q)
    (ban : Disjoint Q collection51) : False :=
  exclude_row row11 h inc ban row11_valid

private def row10 : BoundRow :=
  ⟨collection36, collection52, collection12, ({23,43,61,71,127} : Finset ℕ), collection22, 4, 0, 2, 75, 11, (fun q : ℕ => if q=23 then 367 else if q=43 then 1793 else if q=61 then 487 else if q=71 then 1793 else if q=127 then 1793 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row10_valid : row10.valid := by decide +kernel

private theorem n10 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection36⊆Q)
    (ban : Disjoint Q collection52) : False :=
  exclude_row row10 h inc ban row10_valid

private def row9 : BoundRow :=
  ⟨collection40, collection53, collection12, ({23,43,61,127,283} : Finset ℕ), collection22, 4, 0, 2, 103, 12, (fun q : ℕ => if q=23 then 367 else if q=43 then 2068 else if q=61 then 1951 else if q=127 then 2068 else if q=283 then 2068 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row9_valid : row9.valid := by decide +kernel

private theorem n9 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection40⊆Q)
    (ban : Disjoint Q collection53) : False :=
  exclude_row row9 h inc ban row9_valid

private def row8 : BoundRow :=
  ⟨collection45, collection44, collection12, ({23,43,127,283,487} : Finset ℕ), ({2,3,5,7,11,17,31} : Finset ℕ), 4, 0, 2, 131, 13, (fun q : ℕ => if q=23 then 367 else if q=43 then 4266 else if q=127 then 4266 else if q=283 then 4266 else if q=487 then 4266 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row8_valid : row8.valid := by decide +kernel

private theorem n8 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection45⊆Q)
    (ban : Disjoint Q collection44) : False :=
  exclude_row row8 h inc ban row8_valid

private theorem n7 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection40⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 487∈Q
  · apply n8 h ?_ ban
    rw [show collection45=insert 487 collection40 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n9 h inc
    rw [show collection53=insert 487 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n6 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection36⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 283∈Q
  · apply n7 h ?_ ban
    rw [show collection40=insert 283 collection36 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n10 h inc
    rw [show collection52=insert 283 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n5 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection30⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 127∈Q
  · apply n6 h ?_ ban
    rw [show collection36=insert 127 collection30 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n11 h inc
    rw [show collection51=insert 127 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n4 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection23⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 71∈Q
  · apply n5 h ?_ ban
    rw [show collection30=insert 71 collection23 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n12 h inc
    rw [show collection50=insert 71 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n3 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection15⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 61∈Q
  · apply n4 h ?_ ban
    rw [show collection23=insert 61 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n31 h inc
    rw [show collection49=insert 61 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n2 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection6⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 43∈Q
  · apply n3 h ?_ ban
    rw [show collection15=insert 43 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n38 h inc
    rw [show collection48=insert 43 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n1 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection2⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 31∈Q
  · apply n2 h ?_ ban
    rw [show collection6=insert 31 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n49 h inc
    rw [show collection47=insert 31 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : Inputs Q 4) (inc : ({11} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection44) : False := by
  by_cases isMember : 23∈Q
  · apply n1 h ?_ ban
    rw [show collection2=insert 23 ({11} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n52 h inc
    rw [show collection46=insert 23 collection44 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4)
    (inc : ({11} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False :=
  n0 h inc (by rw [show collection44=({3,5,7,17,47,67,83,331,661} : Finset ℕ) by decide]; exact ban)

end E11FirstPrime

namespace E11SecondPrime
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({11,47} : Finset ℕ)
private def collection2 : Finset ℕ := insert 31 collection1
private def collection3 : Finset ℕ := ({2,3,5,11} : Finset ℕ)
private def collection4 : Finset ℕ := insert 43 collection2
private def collection5 : Finset ℕ := insert 71 collection2
private def collection6 : Finset ℕ := ({127,8191,131071,524287} : Finset ℕ)
private def collection7 : Finset ℕ := insert 61 collection4
private def collection8 : Finset ℕ := insert 71 collection4
private def collection9 : Finset ℕ := insert 71 collection7
private def collection10 : Finset ℕ := ({3,5,7,17,23,67,83,331,661} : Finset ℕ)
private def collection11 : Finset ℕ := insert 31 collection10
private def collection12 : Finset ℕ := insert 43 collection10
private def collection13 : Finset ℕ := insert 61 collection10
private def collection14 : Finset ℕ := insert 71 collection10
private def collection15 : Finset ℕ := insert 71 collection12
private def collection16 : Finset ℕ := insert 71 collection13

private def row12 : BoundRow :=
  ⟨collection1, collection11, collection6, collection1, collection3, 4, 2, 71, 7, 8, (fun q : ℕ => if q=11 then 43 else if q=47 then 232 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row12_valid : row12.valid := by decide +kernel

private theorem n12 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection11) : False :=
  exclude_row row12 h inc ban row12_valid

private def row11 : BoundRow :=
  ⟨collection2, collection15, collection6, collection2, collection3, 4, 2, 190, 9, 8, (fun q : ℕ => if q=11 then 131 else if q=31 then 61 else if q=47 then 190 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row11_valid : row11.valid := by decide +kernel

private theorem n11 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection2⊆Q)
    (ban : Disjoint Q collection15) : False :=
  exclude_row row11 h inc ban row11_valid

private def row10 : BoundRow :=
  ⟨collection5, collection12, collection6, collection5, ({2,3,5} : Finset ℕ), 4, 0, 2, 11, 8, (fun q : ℕ => if q=11 then 183 else if q=31 then 61 else if q=47 then 183 else if q=71 then 183 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row10_valid : row10.valid := by decide +kernel

private theorem n10 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection5⊆Q)
    (ban : Disjoint Q collection12) : False :=
  exclude_row row10 h inc ban row10_valid

private theorem n9 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection2⊆Q)
    (ban : Disjoint Q collection12) : False := by
  by_cases isMember : 71∈Q
  · apply n10 h ?_ ban
    rw [show collection5=insert 71 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n11 h inc
    rw [show collection15=insert 71 collection12 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row8 : BoundRow :=
  ⟨collection4, collection16, collection6, ({31,43,47} : Finset ℕ), collection3, 4, 2, 177, 13, 8, (fun q : ℕ => if q=31 then 177 else if q=43 then 177 else if q=47 then 177 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row8_valid : row8.valid := by decide +kernel

private theorem n8 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection4⊆Q)
    (ban : Disjoint Q collection16) : False :=
  exclude_row row8 h inc ban row8_valid

private def row7 : BoundRow :=
  ⟨collection8, collection13, collection6, ({31,43,47,71} : Finset ℕ), collection3, 4, 0, 2, 16, 8, (fun q : ℕ => if q=31 then 188 else if q=43 then 188 else if q=47 then 188 else if q=71 then 188 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row7_valid : row7.valid := by decide +kernel

private theorem n7 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection8⊆Q)
    (ban : Disjoint Q collection13) : False :=
  exclude_row row7 h inc ban row7_valid

private theorem n6 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection4⊆Q)
    (ban : Disjoint Q collection13) : False := by
  by_cases isMember : 71∈Q
  · apply n7 h ?_ ban
    rw [show collection8=insert 71 collection4 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n8 h inc
    rw [show collection16=insert 71 collection13 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row5 : BoundRow :=
  ⟨collection7, collection14, collection6, ({43,47,61} : Finset ℕ), collection3, 4, 2, 191, 17, 9, (fun q : ℕ => if q=43 then 257 else if q=47 then 281 else if q=61 then 431 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row5_valid : row5.valid := by decide +kernel

private theorem n5 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection7⊆Q)
    (ban : Disjoint Q collection14) : False :=
  exclude_row row5 h inc ban row5_valid

private def row4 : BoundRow :=
  ⟨collection9, collection10, collection6, ({43,47,61,71} : Finset ℕ), collection3, 4, 0, 2, 23, 9, (fun q : ℕ => if q=43 then 309 else if q=47 then 309 else if q=61 then 309 else if q=71 then 283 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row4_valid : row4.valid := by decide +kernel

private theorem n4 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection9⊆Q)
    (ban : Disjoint Q collection10) : False :=
  exclude_row row4 h inc ban row4_valid

private theorem n3 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection7⊆Q)
    (ban : Disjoint Q collection10) : False := by
  by_cases isMember : 71∈Q
  · apply n4 h ?_ ban
    rw [show collection9=insert 71 collection7 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n5 h inc
    rw [show collection14=insert 71 collection10 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n2 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection4⊆Q)
    (ban : Disjoint Q collection10) : False := by
  by_cases isMember : 61∈Q
  · apply n3 h ?_ ban
    rw [show collection7=insert 61 collection4 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n6 h inc
    rw [show collection13=insert 61 collection10 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n1 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection2⊆Q)
    (ban : Disjoint Q collection10) : False := by
  by_cases isMember : 43∈Q
  · apply n2 h ?_ ban
    rw [show collection4=insert 43 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n9 h inc
    rw [show collection12=insert 43 collection10 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection10) : False := by
  by_cases isMember : 31∈Q
  · apply n1 h ?_ ban
    rw [show collection2=insert 31 collection1 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n12 h inc
    rw [show collection11=insert 31 collection10 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4)
    (inc : ({11,47} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False :=
  n0 h (by rw [show collection1=({11,47} : Finset ℕ) by decide]; exact inc) (by rw [show collection10=({3,5,7,17,23,67,83,331,661} : Finset ℕ) by decide]; exact ban)

end E11SecondPrime

namespace E11ThirdPrime
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({11,23,47} : Finset ℕ)
private def collection2 : Finset ℕ := insert 43 collection1
private def collection3 : Finset ℕ := ({127,8191,131071,524287} : Finset ℕ)
private def collection4 : Finset ℕ := ({3,5,7,17,31,67,83,331,661} : Finset ℕ)
private def collection5 : Finset ℕ := insert 43 collection4

private def row2 : BoundRow :=
  ⟨collection1, collection5, collection3, collection1, ({2,3,5,7} : Finset ℕ), 4, 1, 117, 11, 7, (fun q : ℕ => if q=11 then 117 else if q=23 then 117 else if q=47 then 117 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row2_valid : row2.valid := by decide +kernel

private theorem n2 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection5) : False :=
  exclude_row row2 h inc ban row2_valid

private def row1 : BoundRow :=
  ⟨collection2, collection4, collection3, ({23,43,47} : Finset ℕ), ({2,3,5,7,11} : Finset ℕ), 4, 1, 191, 15, 8, (fun q : ℕ => if q=23 then 137 else if q=43 then 192 else if q=47 then 192 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row1_valid : row1.valid := by decide +kernel

private theorem n1 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection2⊆Q)
    (ban : Disjoint Q collection4) : False :=
  exclude_row row1 h inc ban row1_valid

private theorem n0 {Q : Finset ℕ} (h : Inputs Q 4) (inc : collection1⊆Q)
    (ban : Disjoint Q collection4) : False := by
  by_cases isMember : 43∈Q
  · apply n1 h ?_ ban
    rw [show collection2=insert 43 collection1 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n2 h inc
    rw [show collection5=insert 43 collection4 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4)
    (inc : ({11,23,47} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,31,67,83,331,661} : Finset ℕ)) : False :=
  n0 h (by rw [show collection1=({11,23,47} : Finset ℕ) by decide]; exact inc) (by rw [show collection4=({3,5,7,17,31,67,83,331,661} : Finset ℕ) by decide]; exact ban)

end E11ThirdPrime

namespace E11LimitedEleven
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({8191,131071,524287} : Finset ℕ)
private def collection2 : Finset ℕ := ({3,5,7,11} : Finset ℕ)
private def collection3 : Finset ℕ := ({11,23,31,47} : Finset ℕ)
private def collection4 : Finset ℕ := ({127,8191,131071,524287} : Finset ℕ)
private def collection5 : Finset ℕ := ({2,3,5,7,11} : Finset ℕ)
private def collection6 : Finset ℕ := insert 43 collection3
private def collection7 : Finset ℕ := insert 61 collection3
private def collection8 : Finset ℕ := insert 61 collection6
private def collection9 : Finset ℕ := ({2,3,5,7,173,967,1103} : Finset ℕ)
private def collection10 : Finset ℕ := insert 127 collection8
private def collection11 : Finset ℕ := ({3,5,7,17,67,83,331,661} : Finset ℕ)
private def collection12 : Finset ℕ := insert 367 collection10
private def collection13 : Finset ℕ := insert 487 collection10
private def collection14 : Finset ℕ := insert 43 collection11
private def collection15 : Finset ℕ := insert 61 collection11
private def collection16 : Finset ℕ := insert 127 collection11
private def collection17 : Finset ℕ := insert 367 collection11
private def collection18 : Finset ℕ := insert 487 collection11
private def collection19 : Finset ℕ := insert 487 collection12
private def collection20 : Finset ℕ := insert 733 collection12
private def collection21 : Finset ℕ := insert 751 collection12
private def collection22 : Finset ℕ := insert 751 collection13
private def collection23 : Finset ℕ := insert 61 collection14
private def collection24 : Finset ℕ := insert 487 collection17
private def collection25 : Finset ℕ := insert 751 collection17
private def collection26 : Finset ℕ := insert 733 collection18
private def collection27 : Finset ℕ := insert 751 collection18
private def collection28 : Finset ℕ := insert 1951 collection18
private def collection29 : Finset ℕ := insert 6007 collection18
private def collection30 : Finset ℕ := insert 249727 collection18
private def collection31 : Finset ℕ := insert 699007 collection18
private def collection32 : Finset ℕ := insert 8806261 collection18
private def collection33 : Finset ℕ := insert 751 collection20
private def collection34 : Finset ℕ := insert 1951 collection21
private def collection35 : Finset ℕ := insert 751 collection26
private def collection36 : Finset ℕ := insert 1951 collection26
private def collection37 : Finset ℕ := insert 5503 collection28
private def collection38 : Finset ℕ := insert 6007 collection28
private def collection39 : Finset ℕ := insert 15493 collection28
private def collection40 : Finset ℕ := insert 8191 collection29
private def collection41 : Finset ℕ := insert 131071 collection29
private def collection42 : Finset ℕ := insert 252151 collection30
private def collection43 : Finset ℕ := insert 744727 collection31
private def collection44 : Finset ℕ := insert 1951 collection33
private def collection45 : Finset ℕ := insert 5503 collection33
private def collection46 : Finset ℕ := insert 6007 collection33
private def collection47 : Finset ℕ := insert 6007 collection37
private def collection48 : Finset ℕ := insert 524287 collection42
private def collection49 : Finset ℕ := insert 699007 collection42
private def collection50 : Finset ℕ := insert 1048573 collection42
private def collection51 : Finset ℕ := insert 1008607 collection43
private def collection52 : Finset ℕ := insert 6007 collection44
private def collection53 : Finset ℕ := insert 8191 collection44
private def collection54 : Finset ℕ := insert 6007 collection45
private def collection55 : Finset ℕ := insert 699007 collection48
private def collection56 : Finset ℕ := insert 744727 collection49
private def collection57 : Finset ℕ := insert 1048573 collection49
private def collection58 : Finset ℕ := insert 249727 collection52
private def collection59 : Finset ℕ := insert 252151 collection52
private def collection60 : Finset ℕ := insert 524287 collection52
private def collection61 : Finset ℕ := insert 699007 collection52
private def collection62 : Finset ℕ := insert 131071 collection53
private def collection63 : Finset ℕ := insert 15493 collection54
private def collection64 : Finset ℕ := insert 1008607 collection56
private def collection65 : Finset ℕ := insert 699007 collection58
private def collection66 : Finset ℕ := insert 744727 collection58
private def collection67 : Finset ℕ := insert 1008607 collection58
private def collection68 : Finset ℕ := insert 699007 collection60
private def collection69 : Finset ℕ := insert 744727 collection60
private def collection70 : Finset ℕ := insert 1008607 collection60
private def collection71 : Finset ℕ := insert 8806261 collection65
private def collection72 : Finset ℕ := insert 1048573 collection68
private def collection73 : Finset ℕ := insert 1048573 collection69

private def row66 : BoundRow :=
  ⟨collection3, collection23, collection4, collection3, collection5, 3, 0, 2, 18, 8, (fun q : ℕ => if q=11 then 216 else if q=23 then 216 else if q=31 then 216 else if q=47 then 216 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row66_valid : row66.valid := by decide +kernel

private theorem n66 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection3⊆Q)
    (ban : Disjoint Q collection23) : False :=
  exclude_row row66 h inc ban row66_valid

private def row65 : BoundRow :=
  ⟨collection7, collection14, collection4, ({11,23,47,61} : Finset ℕ), collection5, 3, 0, 2, 26, 9, (fun q : ℕ => if q=11 then 388 else if q=23 then 367 else if q=47 then 388 else if q=61 then 388 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row65_valid : row65.valid := by decide +kernel

private theorem n65 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection7⊆Q)
    (ban : Disjoint Q collection14) : False :=
  exclude_row row65 h inc ban row65_valid

private theorem n64 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection3⊆Q)
    (ban : Disjoint Q collection14) : False := by
  by_cases isMember : 61∈Q
  · apply n65 h ?_ ban
    rw [show collection7=insert 61 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n66 h inc
    rw [show collection23=insert 61 collection14 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row63 : BoundRow :=
  ⟨collection6, collection15, collection4, ({23,31,43,47} : Finset ℕ), ({2,3,5,7,11,13} : Finset ℕ), 3, 0, 2, 32, 10, (fun q : ℕ => if q=23 then 367 else if q=31 then 687 else if q=43 then 687 else if q=47 then 687 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row63_valid : row63.valid := by decide +kernel

private theorem n63 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection6⊆Q)
    (ban : Disjoint Q collection15) : False :=
  exclude_row row63 h inc ban row63_valid

private def row62 : BoundRow :=
  ⟨collection8, collection16, collection1, ({23,43,47,61} : Finset ℕ), collection2, 3, 0, 2, 71, 11, (fun q : ℕ => if q=23 then 367 else if q=43 then 1370 else if q=47 then 751 else if q=61 then 487 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row62_valid : row62.valid := by decide +kernel

private theorem n62 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection8⊆Q)
    (ban : Disjoint Q collection16) : False :=
  exclude_row row62 h inc ban row62_valid

private def row61 : BoundRow :=
  ⟨collection10, collection24, collection1, ({23,43,47,61,127} : Finset ℕ), ({2,3,5,7,11,17} : Finset ℕ), 3, 0, 2, 163, 13, (fun q : ℕ => if q=23 then 1471 else if q=43 then 5072 else if q=47 then 751 else if q=61 then 1951 else if q=127 then 5072 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row61_valid : row61.valid := by decide +kernel

private theorem n61 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection10⊆Q)
    (ban : Disjoint Q collection24) : False :=
  exclude_row row61 h inc ban row61_valid

private def row60 : BoundRow :=
  ⟨collection13, collection25, collection1, ({23,43,47,127,487} : Finset ℕ), ({2,3,5,7,11,31} : Finset ℕ), 3, 0, 2, 246, 12, (fun q : ℕ => if q=23 then 1471 else if q=43 then 3299 else if q=47 then 3299 else if q=127 then 3299 else if q=487 then 3299 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row60_valid : row60.valid := by decide +kernel

private theorem n60 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection13⊆Q)
    (ban : Disjoint Q collection25) : False :=
  exclude_row row60 h inc ban row60_valid

private def row59 : BoundRow :=
  ⟨collection22, collection17, collection1, ({23,43,127,487,751} : Finset ℕ), ({2,3,5,7,17,19} : Finset ℕ), 3, 0, 2, 367, 14, (fun q : ℕ => if q=23 then 1471 else if q=43 then 5503 else if q=127 then 10037 else if q=487 then 10037 else if q=751 then 6007 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row59_valid : row59.valid := by decide +kernel

private theorem n59 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection22⊆Q)
    (ban : Disjoint Q collection17) : False :=
  exclude_row row59 h inc ban row59_valid

private theorem n58 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection13⊆Q)
    (ban : Disjoint Q collection17) : False := by
  by_cases isMember : 751∈Q
  · apply n59 h ?_ ban
    rw [show collection22=insert 751 collection13 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n60 h inc
    rw [show collection25=insert 751 collection17 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n57 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection10⊆Q)
    (ban : Disjoint Q collection17) : False := by
  by_cases isMember : 487∈Q
  · apply n58 h ?_ ban
    rw [show collection13=insert 487 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n61 h inc
    rw [show collection24=insert 487 collection17 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row56 : BoundRow :=
  ⟨collection12, collection35, collection1, ({43,47,61,127,367} : Finset ℕ), ({2,3,5,7,31} : Finset ℕ), 3, 0, 2, 295, 12, (fun q : ℕ => if q=43 then 3828 else if q=47 then 3828 else if q=61 then 1951 else if q=127 then 3828 else if q=367 then 3828 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row56_valid : row56.valid := by decide +kernel

private theorem n56 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection12⊆Q)
    (ban : Disjoint Q collection35) : False :=
  exclude_row row56 h inc ban row56_valid

private def row55 : BoundRow :=
  ⟨collection21, collection36, collection1, ({43,61,127,367,751} : Finset ℕ), ({2,3,5,17,19} : Finset ℕ), 3, 0, 2, 487, 13, (fun q : ℕ => if q=43 then 5503 else if q=61 then 5629 else if q=127 then 5629 else if q=367 then 5629 else if q=751 then 5629 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row55_valid : row55.valid := by decide +kernel

private theorem n55 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection21⊆Q)
    (ban : Disjoint Q collection36) : False :=
  exclude_row row55 h inc ban row55_valid

private def row54 : BoundRow :=
  ⟨collection34, collection26, collection1, ({43,127,367,751,1951} : Finset ℕ), ({2,3,5,17,19,47} : Finset ℕ), 3, 0, 2, 650, 14, (fun q : ℕ => if q=43 then 5503 else if q=127 then 10418 else if q=367 then 10418 else if q=751 then 6007 else if q=1951 then 10418 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row54_valid : row54.valid := by decide +kernel

private theorem n54 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection34⊆Q)
    (ban : Disjoint Q collection26) : False :=
  exclude_row row54 h inc ban row54_valid

private theorem n53 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection21⊆Q)
    (ban : Disjoint Q collection26) : False := by
  by_cases isMember : 1951∈Q
  · apply n54 h ?_ ban
    rw [show collection34=insert 1951 collection21 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n55 h inc
    rw [show collection36=insert 1951 collection26 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n52 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection12⊆Q)
    (ban : Disjoint Q collection26) : False := by
  by_cases isMember : 751∈Q
  · apply n53 h ?_ ban
    rw [show collection21=insert 751 collection12 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n56 h inc
    rw [show collection35=insert 751 collection26 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row51 : BoundRow :=
  ⟨collection20, collection27, collection1, ({43,47,61,127,733} : Finset ℕ), ({2,3,5,11,17,31} : Finset ℕ), 3, 0, 2, 495, 15, (fun q : ℕ => if q=43 then 5503 else if q=47 then 11467 else if q=61 then 1951 else if q=127 then 21151 else if q=733 then 21151 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row51_valid : row51.valid := by decide +kernel

private theorem n51 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection20⊆Q)
    (ban : Disjoint Q collection27) : False :=
  exclude_row row51 h inc ban row51_valid

private def row50 : BoundRow :=
  ⟨collection33, collection47, collection1, ({43,61,127,733,751} : Finset ℕ), ({2,3,5,7,11,17,19,37,67} : Finset ℕ), 3, 0, 2, 1460, 15, (fun q : ℕ => if q=43 then 20983 else if q=61 then 15493 else if q=127 then 30456 else if q=733 then 30456 else if q=751 then 30456 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row50_valid : row50.valid := by decide +kernel

private theorem n50 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection33⊆Q)
    (ban : Disjoint Q collection47) : False :=
  exclude_row row50 h inc ban row50_valid

private def row49 : BoundRow :=
  ⟨collection46, collection37, collection1, ({43,61,127,733,6007} : Finset ℕ), ({2,3,5,7,11,17,19,37,41,67} : Finset ℕ), 3, 0, 2, 1929, 18, (fun q : ℕ => if q=43 then 20983 else if q=61 then 15493 else if q=127 then 196394 else if q=733 then 196394 else if q=6007 then 196394 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row49_valid : row49.valid := by decide +kernel

private theorem n49 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection46⊆Q)
    (ban : Disjoint Q collection37) : False :=
  exclude_row row49 h inc ban row49_valid

private theorem n48 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection33⊆Q)
    (ban : Disjoint Q collection37) : False := by
  by_cases isMember : 6007∈Q
  · apply n49 h ?_ ban
    rw [show collection46=insert 6007 collection33 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n50 h inc
    rw [show collection47=insert 6007 collection37 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row47 : BoundRow :=
  ⟨collection45, collection38, collection1, ({61,127,733,751,5503} : Finset ℕ), ({2,3,5,7,11,17,37} : Finset ℕ), 3, 0, 2, 1987, 17, (fun q : ℕ => if q=61 then 15493 else if q=127 then 72319 else if q=733 then 72319 else if q=751 then 72319 else if q=5503 then 72319 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row47_valid : row47.valid := by decide +kernel

private theorem n47 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection45⊆Q)
    (ban : Disjoint Q collection38) : False :=
  exclude_row row47 h inc ban row47_valid

private def row46 : BoundRow :=
  ⟨collection54, collection39, collection1, ({61,127,733,5503,6007} : Finset ℕ), ({2,3,5,7,11,17,19,37,41,43} : Finset ℕ), 3, 0, 2, 2971, 20, (fun q : ℕ => if q=61 then 31231 else if q=127 then 744727 else if q=733 then 918881 else if q=5503 then 918881 else if q=6007 then 918881 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row46_valid : row46.valid := by decide +kernel

private theorem n46 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection54⊆Q)
    (ban : Disjoint Q collection39) : False :=
  exclude_row row46 h inc ban row46_valid

private def row45 : BoundRow :=
  ⟨collection63, collection28, collection1, ({733,5503,6007,15493} : Finset ℕ), ({2,3,5,7,11,17,19,41,43} : Finset ℕ), 3, 0, 2, 3676, 20, (fun q : ℕ => if q=733 then 918383 else if q=5503 then 918383 else if q=6007 then 918383 else if q=15493 then 918383 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row45_valid : row45.valid := by decide +kernel

private theorem n45 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection63⊆Q)
    (ban : Disjoint Q collection28) : False :=
  exclude_row row45 h inc ban row45_valid

private theorem n44 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection54⊆Q)
    (ban : Disjoint Q collection28) : False := by
  by_cases isMember : 15493∈Q
  · apply n45 h ?_ ban
    rw [show collection63=insert 15493 collection54 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n46 h inc
    rw [show collection39=insert 15493 collection28 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n43 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection45⊆Q)
    (ban : Disjoint Q collection28) : False := by
  by_cases isMember : 6007∈Q
  · apply n44 h ?_ ban
    rw [show collection54=insert 6007 collection45 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n47 h inc
    rw [show collection38=insert 6007 collection28 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n42 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection33⊆Q)
    (ban : Disjoint Q collection28) : False := by
  by_cases isMember : 5503∈Q
  · apply n43 h ?_ ban
    rw [show collection45=insert 5503 collection33 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n48 h inc
    rw [show collection37=insert 5503 collection28 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row41 : BoundRow :=
  ⟨collection44, collection40, ({131071,524287} : Finset ℕ), ({43,127,733,751,1951} : Finset ℕ), ({2,3,5,7,11,13,17,19,29,37,67,83,97} : Finset ℕ), 3, 0, 2, 5805, 20, (fun q : ℕ => if q=43 then 252151 else if q=127 then 190753 else if q=733 then 606497 else if q=751 then 606497 else if q=1951 then 15607 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row41_valid : row41.valid := by decide +kernel

private theorem n41 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection44⊆Q)
    (ban : Disjoint Q collection40) : False :=
  exclude_row row41 h inc ban row41_valid

private def row40 : BoundRow :=
  ⟨collection53, collection41, ({524287} : Finset ℕ), ({43,127,733,751,1951,8191} : Finset ℕ), ({2,3,5,7,13,17,19,37,83,97,149} : Finset ℕ), 3, 0, 2, 19934, 19, (fun q : ℕ => if q=43 then 252151 else if q=127 then 190753 else if q=733 then 325603 else if q=751 then 325603 else if q=1951 then 249727 else if q=8191 then 262111 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row40_valid : row40.valid := by decide +kernel

private theorem n40 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection53⊆Q)
    (ban : Disjoint Q collection41) : False :=
  exclude_row row40 h inc ban row40_valid

private def row39 : BoundRow :=
  ⟨collection62, collection29, ({524287} : Finset ℕ), ({43,127,733,751,1951,8191,131071} : Finset ℕ), ({2,3,5,7,11,13,17,19,29,37,83,97,149} : Finset ℕ), 3, 0, 2, 23510, 21, (fun q : ℕ => if q=43 then 252151 else if q=127 then 190753 else if q=733 then 1288800 else if q=751 then 1288800 else if q=1951 then 249727 else if q=8191 then 262111 else if q=131071 then 1288800 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row39_valid : row39.valid := by decide +kernel

private theorem n39 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection62⊆Q)
    (ban : Disjoint Q collection29) : False :=
  exclude_row row39 h inc ban row39_valid

private theorem n38 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection53⊆Q)
    (ban : Disjoint Q collection29) : False := by
  by_cases isMember : 131071∈Q
  · apply n39 h ?_ ban
    rw [show collection62=insert 131071 collection53 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n40 h inc
    rw [show collection41=insert 131071 collection29 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n37 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection44⊆Q)
    (ban : Disjoint Q collection29) : False := by
  by_cases isMember : 8191∈Q
  · apply n38 h ?_ ban
    rw [show collection53=insert 8191 collection44 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n41 h inc
    rw [show collection40=insert 8191 collection29 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row36 : BoundRow :=
  ⟨collection52, collection55, (∅ : Finset ℕ), ({43,127,733,1951,6007} : Finset ℕ), ({2,3,5,7,11,19,37,277,359,967,1103} : Finset ℕ), 3, 0, 2, 172954, 23, (fun q : ℕ => if q=43 then 1008607 else if q=127 then 744727 else if q=733 then 6607347 else if q=1951 then 3995647 else if q=6007 then 6607347 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row36_valid : row36.valid := by decide +kernel

private theorem n36 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection52⊆Q)
    (ban : Disjoint Q collection55) : False :=
  exclude_row row36 h inc ban row36_valid

private def row35 : BoundRow :=
  ⟨collection61, collection48, (∅ : Finset ℕ), ({733,1951,6007,699007} : Finset ℕ), ({2,3,5,173,967,1103} : Finset ℕ), 3, 0, 2, 229817, 21, (fun q : ℕ => if q=733 then 1841701 else if q=1951 then 1841701 else if q=6007 then 1841701 else if q=699007 then 1841701 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row35_valid : row35.valid := by decide +kernel

private theorem n35 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection61⊆Q)
    (ban : Disjoint Q collection48) : False :=
  exclude_row row35 h inc ban row35_valid

private theorem n34 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection52⊆Q)
    (ban : Disjoint Q collection48) : False := by
  by_cases isMember : 699007∈Q
  · apply n35 h ?_ ban
    rw [show collection61=insert 699007 collection52 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n36 h inc
    rw [show collection55=insert 699007 collection48 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row33 : BoundRow :=
  ⟨collection60, collection64, (∅ : Finset ℕ), ({43,127,733,1951,6007,524287} : Finset ℕ), ({2,3,5,7,11,13,17,277,359,367,967,1103} : Finset ℕ), 3, 0, 2, 258096, 23, (fun q : ℕ => if q=43 then 5482596 else if q=127 then 5482596 else if q=733 then 5482596 else if q=1951 then 3995647 else if q=6007 then 5482596 else if q=524287 then 1048573 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row33_valid : row33.valid := by decide +kernel

private theorem n33 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection60⊆Q)
    (ban : Disjoint Q collection64) : False :=
  exclude_row row33 h inc ban row33_valid

private def row32 : BoundRow :=
  ⟨collection70, collection56, (∅ : Finset ℕ), ({127,1951,6007,524287,1008607} : Finset ℕ), ({2,3,5,7,11,17,277,967} : Finset ℕ), 3, 0, 2, 346854, 25, (fun q : ℕ => if q=127 then 7928863 else if q=1951 then 3995647 else if q=6007 then 18565450 else if q=524287 then 1048573 else if q=1008607 then 18565450 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row32_valid : row32.valid := by decide +kernel

private theorem n32 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection70⊆Q)
    (ban : Disjoint Q collection56) : False :=
  exclude_row row32 h inc ban row32_valid

private theorem n31 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection60⊆Q)
    (ban : Disjoint Q collection56) : False := by
  by_cases isMember : 1008607∈Q
  · apply n32 h ?_ ban
    rw [show collection70=insert 1008607 collection60 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n33 h inc
    rw [show collection64=insert 1008607 collection56 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row30 : BoundRow :=
  ⟨collection69, collection57, (∅ : Finset ℕ), ({43,1951,6007,524287,744727} : Finset ℕ), ({2,3,5,7,11,359,967} : Finset ℕ), 3, 0, 2, 394984, 22, (fun q : ℕ => if q=43 then 3961513 else if q=1951 then 3961513 else if q=6007 then 3961513 else if q=524287 then 3961513 else if q=744727 then 3961513 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row30_valid : row30.valid := by decide +kernel

private theorem n30 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection69⊆Q)
    (ban : Disjoint Q collection57) : False :=
  exclude_row row30 h inc ban row30_valid

private def row29 : BoundRow :=
  ⟨collection73, collection49, (∅ : Finset ℕ), ({43,1951,6007,744727,1048573} : Finset ℕ), ({2,3,5,7,11,967} : Finset ℕ), 3, 0, 2, 633687, 23, (fun q : ℕ => if q=43 then 7476165 else if q=1951 then 3995647 else if q=6007 then 7476165 else if q=744727 then 7476165 else if q=1048573 then 7476165 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row29_valid : row29.valid := by decide +kernel

private theorem n29 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection73⊆Q)
    (ban : Disjoint Q collection49) : False :=
  exclude_row row29 h inc ban row29_valid

private theorem n28 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection69⊆Q)
    (ban : Disjoint Q collection49) : False := by
  by_cases isMember : 1048573∈Q
  · apply n29 h ?_ ban
    rw [show collection73=insert 1048573 collection69 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n30 h inc
    rw [show collection57=insert 1048573 collection49 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n27 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection60⊆Q)
    (ban : Disjoint Q collection49) : False := by
  by_cases isMember : 744727∈Q
  · apply n28 h ?_ ban
    rw [show collection69=insert 744727 collection60 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n31 h inc
    rw [show collection56=insert 744727 collection49 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row26 : BoundRow :=
  ⟨collection68, collection50, (∅ : Finset ℕ), ({733,1951,6007,524287,699007} : Finset ℕ), collection9, 3, 0, 2, 409179, 22, (fun q : ℕ => if q=733 then 4132409 else if q=1951 then 3995647 else if q=6007 then 4132409 else if q=524287 then 4132409 else if q=699007 then 4132409 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row26_valid : row26.valid := by decide +kernel

private theorem n26 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection68⊆Q)
    (ban : Disjoint Q collection50) : False :=
  exclude_row row26 h inc ban row26_valid

private def row25 : BoundRow :=
  ⟨collection72, collection42, (∅ : Finset ℕ), ({733,1951,6007,699007,1048573} : Finset ℕ), collection9, 3, 0, 2, 671034, 23, (fun q : ℕ => if q=733 then 8144644 else if q=1951 then 3995647 else if q=6007 then 8144644 else if q=699007 then 8144644 else if q=1048573 then 8144644 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row25_valid : row25.valid := by decide +kernel

private theorem n25 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection72⊆Q)
    (ban : Disjoint Q collection42) : False :=
  exclude_row row25 h inc ban row25_valid

private theorem n24 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection68⊆Q)
    (ban : Disjoint Q collection42) : False := by
  by_cases isMember : 1048573∈Q
  · apply n25 h ?_ ban
    rw [show collection72=insert 1048573 collection68 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n26 h inc
    rw [show collection50=insert 1048573 collection42 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n23 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection60⊆Q)
    (ban : Disjoint Q collection42) : False := by
  by_cases isMember : 699007∈Q
  · apply n24 h ?_ ban
    rw [show collection68=insert 699007 collection60 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n27 h inc
    rw [show collection49=insert 699007 collection42 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n22 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection52⊆Q)
    (ban : Disjoint Q collection42) : False := by
  by_cases isMember : 524287∈Q
  · apply n23 h ?_ ban
    rw [show collection60=insert 524287 collection52 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n34 h inc
    rw [show collection48=insert 524287 collection42 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row21 : BoundRow :=
  ⟨collection59, collection30, (∅ : Finset ℕ), ({127,1951,6007,252151} : Finset ℕ), ({2,3,5,7,11,17,797,967} : Finset ℕ), 3, 0, 2, 550662, 23, (fun q : ℕ => if q=127 then 4587164 else if q=1951 then 3995647 else if q=6007 then 4587164 else if q=252151 then 4587164 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row21_valid : row21.valid := by decide +kernel

private theorem n21 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection59⊆Q)
    (ban : Disjoint Q collection30) : False :=
  exclude_row row21 h inc ban row21_valid

private theorem n20 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection52⊆Q)
    (ban : Disjoint Q collection30) : False := by
  by_cases isMember : 252151∈Q
  · apply n21 h ?_ ban
    rw [show collection59=insert 252151 collection52 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n22 h inc
    rw [show collection42=insert 252151 collection30 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row19 : BoundRow :=
  ⟨collection58, collection51, (∅ : Finset ℕ), ({43,127,733,6007,249727} : Finset ℕ), ({2,3,5,7,11,13,17,367,1103} : Finset ℕ), 3, 0, 2, 562588, 23, (fun q : ℕ => if q=43 then 5649567 else if q=127 then 5649567 else if q=733 then 5649567 else if q=6007 then 5649567 else if q=249727 then 5649567 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row19_valid : row19.valid := by decide +kernel

private theorem n19 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection58⊆Q)
    (ban : Disjoint Q collection51) : False :=
  exclude_row row19 h inc ban row19_valid

private def row18 : BoundRow :=
  ⟨collection67, collection43, (∅ : Finset ℕ), ({127,6007,249727,1008607} : Finset ℕ), collection2, 3, 0, 2, 1272212, 24, (fun q : ℕ => if q=127 then 10275097 else if q=6007 then 10275097 else if q=249727 then 10275097 else if q=1008607 then 10275097 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row18_valid : row18.valid := by decide +kernel

private theorem n18 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection67⊆Q)
    (ban : Disjoint Q collection43) : False :=
  exclude_row row18 h inc ban row18_valid

private theorem n17 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection58⊆Q)
    (ban : Disjoint Q collection43) : False := by
  by_cases isMember : 1008607∈Q
  · apply n18 h ?_ ban
    rw [show collection67=insert 1008607 collection58 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n19 h inc
    rw [show collection51=insert 1008607 collection43 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row16 : BoundRow :=
  ⟨collection66, collection31, (∅ : Finset ℕ), ({43,6007,249727,744727} : Finset ℕ), collection5, 3, 0, 2, 2300304, 25, (fun q : ℕ => if q=43 then 18723332 else if q=6007 then 18723332 else if q=249727 then 18723332 else if q=744727 then 18723332 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row16_valid : row16.valid := by decide +kernel

private theorem n16 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection66⊆Q)
    (ban : Disjoint Q collection31) : False :=
  exclude_row row16 h inc ban row16_valid

private theorem n15 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection58⊆Q)
    (ban : Disjoint Q collection31) : False := by
  by_cases isMember : 744727∈Q
  · apply n16 h ?_ ban
    rw [show collection66=insert 744727 collection58 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n17 h inc
    rw [show collection43=insert 744727 collection31 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row14 : BoundRow :=
  ⟨collection65, collection32, (∅ : Finset ℕ), ({733,6007,249727,699007} : Finset ℕ), ({2,3,5,7} : Finset ℕ), 3, 0, 2, 2882689, 25, (fun q : ℕ => if q=733 then 23996636 else if q=6007 then 23996636 else if q=249727 then 23996636 else if q=699007 then 22368223 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row14_valid : row14.valid := by decide +kernel

private theorem n14 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection65⊆Q)
    (ban : Disjoint Q collection32) : False :=
  exclude_row row14 h inc ban row14_valid

private def row13 : BoundRow :=
  ⟨collection71, collection18, (∅ : Finset ℕ), ({249727,699007,8806261} : Finset ℕ), ({2,3,5,7,107} : Finset ℕ), 3, 0, 2, 4285543, 25, (fun q : ℕ => if q=249727 then 29308435 else if q=699007 then 22368223 else if q=8806261 then 29308435 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row13_valid : row13.valid := by decide +kernel

private theorem n13 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection71⊆Q)
    (ban : Disjoint Q collection18) : False :=
  exclude_row row13 h inc ban row13_valid

private theorem n12 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection65⊆Q)
    (ban : Disjoint Q collection18) : False := by
  by_cases isMember : 8806261∈Q
  · apply n13 h ?_ ban
    rw [show collection71=insert 8806261 collection65 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n14 h inc
    rw [show collection32=insert 8806261 collection18 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n11 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection58⊆Q)
    (ban : Disjoint Q collection18) : False := by
  by_cases isMember : 699007∈Q
  · apply n12 h ?_ ban
    rw [show collection65=insert 699007 collection58 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n15 h inc
    rw [show collection31=insert 699007 collection18 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n10 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection52⊆Q)
    (ban : Disjoint Q collection18) : False := by
  by_cases isMember : 249727∈Q
  · apply n11 h ?_ ban
    rw [show collection58=insert 249727 collection52 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n20 h inc
    rw [show collection30=insert 249727 collection18 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n9 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection44⊆Q)
    (ban : Disjoint Q collection18) : False := by
  by_cases isMember : 6007∈Q
  · apply n10 h ?_ ban
    rw [show collection52=insert 6007 collection44 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n37 h inc
    rw [show collection29=insert 6007 collection18 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n8 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection33⊆Q)
    (ban : Disjoint Q collection18) : False := by
  by_cases isMember : 1951∈Q
  · apply n9 h ?_ ban
    rw [show collection44=insert 1951 collection33 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n42 h inc
    rw [show collection28=insert 1951 collection18 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n7 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection20⊆Q)
    (ban : Disjoint Q collection18) : False := by
  by_cases isMember : 751∈Q
  · apply n8 h ?_ ban
    rw [show collection33=insert 751 collection20 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n51 h inc
    rw [show collection27=insert 751 collection18 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n6 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection12⊆Q)
    (ban : Disjoint Q collection18) : False := by
  by_cases isMember : 733∈Q
  · apply n7 h ?_ ban
    rw [show collection20=insert 733 collection12 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n52 h inc
    rw [show collection26=insert 733 collection18 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row5 : BoundRow :=
  ⟨collection19, collection11, collection1, ({43,47,127,367,487} : Finset ℕ), ({2,3,5,7,17,31} : Finset ℕ), 3, 0, 2, 752, 14, (fun q : ℕ => if q=43 then 5503 else if q=47 then 11418 else if q=127 then 11418 else if q=367 then 11418 else if q=487 then 11418 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row5_valid : row5.valid := by decide +kernel

private theorem n5 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection19⊆Q)
    (ban : Disjoint Q collection11) : False :=
  exclude_row row5 h inc ban row5_valid

private theorem n4 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection12⊆Q)
    (ban : Disjoint Q collection11) : False := by
  by_cases isMember : 487∈Q
  · apply n5 h ?_ ban
    rw [show collection19=insert 487 collection12 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n6 h inc
    rw [show collection18=insert 487 collection11 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n3 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection10⊆Q)
    (ban : Disjoint Q collection11) : False := by
  by_cases isMember : 367∈Q
  · apply n4 h ?_ ban
    rw [show collection12=insert 367 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n57 h inc
    rw [show collection17=insert 367 collection11 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n2 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection8⊆Q)
    (ban : Disjoint Q collection11) : False := by
  by_cases isMember : 127∈Q
  · apply n3 h ?_ ban
    rw [show collection10=insert 127 collection8 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n62 h inc
    rw [show collection16=insert 127 collection11 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n1 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection6⊆Q)
    (ban : Disjoint Q collection11) : False := by
  by_cases isMember : 61∈Q
  · apply n2 h ?_ ban
    rw [show collection8=insert 61 collection6 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n63 h inc
    rw [show collection15=insert 61 collection11 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection3⊆Q)
    (ban : Disjoint Q collection11) : False := by
  by_cases isMember : 43∈Q
  · apply n1 h ?_ ban
    rw [show collection6=insert 43 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n64 h inc
    rw [show collection14=insert 43 collection11 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 3)
    (inc : ({11,23,31,47} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False :=
  n0 h (by rw [show collection3=({11,23,31,47} : Finset ℕ) by decide]; exact inc) (by rw [show collection11=({3,5,7,17,67,83,331,661} : Finset ℕ) by decide]; exact ban)

end E11LimitedEleven

namespace E11LimitedFive
open Finset E5RemainderLeaves E11BalancedNumeric

private def collection1 : Finset ℕ := ({2,3} : Finset ℕ)
private def collection2 : Finset ℕ := insert 19 ({5} : Finset ℕ)
private def collection3 : Finset ℕ := insert 29 ({5} : Finset ℕ)
private def collection4 : Finset ℕ := insert 59 ({5} : Finset ℕ)
private def collection5 : Finset ℕ := insert 71 ({5} : Finset ℕ)
private def collection6 : Finset ℕ := insert 191 ({5} : Finset ℕ)
private def collection7 : Finset ℕ := ({131071,524287} : Finset ℕ)
private def collection8 : Finset ℕ := ({2,3,5} : Finset ℕ)
private def collection9 : Finset ℕ := ({2,3,11} : Finset ℕ)
private def collection10 : Finset ℕ := insert 607 collection2
private def collection11 : Finset ℕ := insert 683 collection2
private def collection12 : Finset ℕ := insert 911 collection2
private def collection13 : Finset ℕ := insert 1151 collection2
private def collection14 : Finset ℕ := insert 6143 collection2
private def collection15 : Finset ℕ := insert 127 collection3
private def collection16 : Finset ℕ := insert 173 collection3
private def collection17 : Finset ℕ := insert 79 collection5
private def collection18 : Finset ℕ := ({8191,131071,524287} : Finset ℕ)
private def collection19 : Finset ℕ := ({2,3,5,11} : Finset ℕ)
private def collection20 : Finset ℕ := insert 6143 collection10
private def collection21 : Finset ℕ := insert 7283 collection10
private def collection22 : Finset ℕ := insert 8191 collection10
private def collection23 : Finset ℕ := insert 2731 collection11
private def collection24 : Finset ℕ := insert 3643 collection12
private def collection25 : Finset ℕ := insert 173 collection15
private def collection26 : Finset ℕ := insert 191 collection15
private def collection27 : Finset ℕ := insert 383 collection15
private def collection28 : Finset ℕ := insert 127 collection17
private def collection29 : Finset ℕ := ({127,8191,131071,524287} : Finset ℕ)
private def collection30 : Finset ℕ := ({2,3,5,7,11} : Finset ℕ)
private def collection31 : Finset ℕ := insert 7283 collection20
private def collection32 : Finset ℕ := insert 8191 collection20
private def collection33 : Finset ℕ := insert 19423 collection20
private def collection34 : Finset ℕ := insert 8191 collection21
private def collection35 : Finset ℕ := insert 16381 collection22
private def collection36 : Finset ℕ := insert 19423 collection22
private def collection37 : Finset ℕ := insert 6143 collection24
private def collection38 : Finset ℕ := insert 283 collection28
private def collection39 : Finset ℕ := ({2,3,5,7,11,13} : Finset ℕ)
private def collection40 : Finset ℕ := insert 1572607 collection31
private def collection41 : Finset ℕ := insert 58271 collection32
private def collection42 : Finset ℕ := insert 131071 collection32
private def collection43 : Finset ℕ := insert 24571 collection33
private def collection44 : Finset ℕ := insert 36857 collection33
private def collection45 : Finset ℕ := insert 29131 collection34
private def collection46 : Finset ℕ := insert 19423 collection35
private def collection47 : Finset ℕ := insert 21851 collection35
private def collection48 : Finset ℕ := insert 524287 collection41
private def collection49 : Finset ℕ := insert 1572607 collection41
private def collection50 : Finset ℕ := insert 196583 collection42
private def collection51 : Finset ℕ := insert 262111 collection42
private def collection52 : Finset ℕ := insert 131071 collection45
private def collection53 : Finset ℕ := insert 196583 collection45
private def collection54 : Finset ℕ := insert 262111 collection45
private def collection55 : Finset ℕ := insert 73727 collection46
private def collection56 : Finset ℕ := insert 1048447 collection48
private def collection57 : Finset ℕ := insert 1048573 collection48
private def collection58 : Finset ℕ := insert 1572607 collection48
private def collection59 : Finset ℕ := insert 524221 collection51
private def collection60 : Finset ℕ := insert 786431 collection51
private def collection61 : Finset ℕ := insert 524287 collection52
private def collection62 : Finset ℕ := insert 786431 collection52
private def collection63 : Finset ℕ := insert 524221 collection54
private def collection64 : Finset ℕ := insert 524287 collection59
private def collection65 : Finset ℕ := insert 786431 collection61
private def collection66 : Finset ℕ := insert 1048447 collection61
private def collection67 : Finset ℕ := insert 1048573 collection61
private def collection68 : Finset ℕ := insert 786431 collection63
private def collection69 : Finset ℕ := insert 786431 collection64
private def collection70 : Finset ℕ := insert 2096893 collection66
private def collection71 : Finset ℕ := insert 3145721 collection66
private def collection72 : Finset ℕ := ({2,3,5,7,11,13,17,71,241,379,421} : Finset ℕ)
private def collection73 : Finset ℕ := ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)
private def collection74 : Finset ℕ := insert 1048573 collection69
private def collection75 : Finset ℕ := insert 3145721 collection70
private def collection76 : Finset ℕ := insert 4194271 collection70
private def collection77 : Finset ℕ := insert 19 collection73
private def collection78 : Finset ℕ := insert 607 collection73
private def collection79 : Finset ℕ := insert 6143 collection73
private def collection80 : Finset ℕ := insert 7283 collection73
private def collection81 : Finset ℕ := insert 1572607 collection73
private def collection82 : Finset ℕ := insert 12581357 collection76
private def collection83 : Finset ℕ := insert 29 collection77
private def collection84 : Finset ℕ := insert 127 collection77
private def collection85 : Finset ℕ := insert 173 collection77
private def collection86 : Finset ℕ := insert 683 collection78
private def collection87 : Finset ℕ := insert 2731 collection78
private def collection88 : Finset ℕ := insert 7283 collection79
private def collection89 : Finset ℕ := insert 8191 collection79
private def collection90 : Finset ℕ := insert 29131 collection79
private def collection91 : Finset ℕ := insert 131071 collection79
private def collection92 : Finset ℕ := insert 524287 collection79
private def collection93 : Finset ℕ := insert 786431 collection79
private def collection94 : Finset ℕ := insert 8191 collection80
private def collection95 : Finset ℕ := insert 58271 collection80
private def collection96 : Finset ℕ := insert 524287 collection80
private def collection97 : Finset ℕ := insert 1048447 collection80
private def collection98 : Finset ℕ := insert 16777183 collection82
private def collection99 : Finset ℕ := insert 59 collection83
private def collection100 : Finset ℕ := insert 173 collection84
private def collection101 : Finset ℕ := insert 191 collection85
private def collection102 : Finset ℕ := insert 911 collection86
private def collection103 : Finset ℕ := insert 3643 collection86
private def collection104 : Finset ℕ := insert 6143 collection86
private def collection105 : Finset ℕ := insert 8191 collection88
private def collection106 : Finset ℕ := insert 16381 collection88
private def collection107 : Finset ℕ := insert 19423 collection88
private def collection108 : Finset ℕ := insert 73727 collection88
private def collection109 : Finset ℕ := insert 196583 collection91
private def collection110 : Finset ℕ := insert 786431 collection92
private def collection111 : Finset ℕ := insert 1048447 collection93
private def collection112 : Finset ℕ := insert 2096893 collection93
private def collection113 : Finset ℕ := insert 3145721 collection93
private def collection114 : Finset ℕ := insert 19423 collection94
private def collection115 : Finset ℕ := insert 24571 collection94
private def collection116 : Finset ℕ := insert 131071 collection95
private def collection117 : Finset ℕ := insert 196583 collection95
private def collection118 : Finset ℕ := insert 1572607 collection96
private def collection119 : Finset ℕ := insert 1048573 collection97
private def collection120 : Finset ℕ := insert 71 collection99
private def collection121 : Finset ℕ := insert 79 collection99
private def collection122 : Finset ℕ := insert 127 collection99
private def collection123 : Finset ℕ := insert 283 collection99
private def collection124 : Finset ℕ := insert 383 collection101
private def collection125 : Finset ℕ := insert 1151 collection102
private def collection126 : Finset ℕ := insert 19423 collection106
private def collection127 : Finset ℕ := insert 21851 collection107
private def collection128 : Finset ℕ := insert 262111 collection109
private def collection129 : Finset ℕ := insert 524221 collection109
private def collection130 : Finset ℕ := insert 786431 collection109
private def collection131 : Finset ℕ := insert 1048573 collection111
private def collection132 : Finset ℕ := insert 3145721 collection112
private def collection133 : Finset ℕ := insert 4194271 collection113
private def collection134 : Finset ℕ := insert 12581357 collection113
private def collection135 : Finset ℕ := insert 16777183 collection113
private def collection136 : Finset ℕ := insert 36857 collection115
private def collection137 : Finset ℕ := insert 262111 collection117
private def collection138 : Finset ℕ := insert 524221 collection117
private def collection139 : Finset ℕ := insert 524287 collection117
private def collection140 : Finset ℕ := insert 786431 collection117
private def collection141 : Finset ℕ := insert 1048573 collection117
private def collection142 : Finset ℕ := insert 1572607 collection119
private def collection143 : Finset ℕ := insert 191 collection120
private def collection144 : Finset ℕ := insert 6143 collection125
private def collection145 : Finset ℕ := insert 786431 collection138

private def row134 : BoundRow :=
  ⟨({5} : Finset ℕ), collection143, collection29, ({5} : Finset ℕ), collection30, 3, 2, 336, 18, 9, (fun q : ℕ => if q=5 then 79 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row134_valid : row134.valid := by decide +kernel

private theorem n134 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection143) : False :=
  exclude_row row134 h inc ban row134_valid

private def row133 : BoundRow :=
  ⟨collection6, collection120, collection29, collection6, ({2,3,5,7} : Finset ℕ), 3, 1, 383, 20, 11, (fun q : ℕ => if q=5 then 79 else if q=191 then 1360 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row133_valid : row133.valid := by decide +kernel

private theorem n133 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection6⊆Q)
    (ban : Disjoint Q collection120) : False :=
  exclude_row row133 h inc ban row133_valid

private theorem n132 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection120) : False := by
  by_cases isMember : 191∈Q
  · apply n133 h ?_ ban
    rw [show collection6=insert 191 ({5} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n134 h inc
    rw [show collection143=insert 191 collection120 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row131 : BoundRow :=
  ⟨collection5, collection121, collection29, collection5, collection1, 3, 0, 2, 24, 8, (fun q : ℕ => if q=5 then 173 else if q=71 then 173 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row131_valid : row131.valid := by decide +kernel

private theorem n131 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection5⊆Q)
    (ban : Disjoint Q collection121) : False :=
  exclude_row row131 h inc ban row131_valid

private def row130 : BoundRow :=
  ⟨collection17, collection122, collection18, ({71,79} : Finset ℕ), collection1, 3, 0, 2, 36, 8, (fun q : ℕ => if q=71 then 152 else if q=79 then 152 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row130_valid : row130.valid := by decide +kernel

private theorem n130 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection17⊆Q)
    (ban : Disjoint Q collection122) : False :=
  exclude_row row130 h inc ban row130_valid

private def row129 : BoundRow :=
  ⟨collection28, collection123, collection18, ({71,79,127} : Finset ℕ), collection9, 3, 0, 2, 52, 10, (fun q : ℕ => if q=71 then 686 else if q=79 then 157 else if q=127 then 686 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row129_valid : row129.valid := by decide +kernel

private theorem n129 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection28⊆Q)
    (ban : Disjoint Q collection123) : False :=
  exclude_row row129 h inc ban row129_valid

private def row128 : BoundRow :=
  ⟨collection38, collection99, collection18, ({79,127,283} : Finset ℕ), collection19, 3, 0, 2, 64, 11, (fun q : ℕ => if q=79 then 157 else if q=127 then 1735 else if q=283 then 1735 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row128_valid : row128.valid := by decide +kernel

private theorem n128 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection38⊆Q)
    (ban : Disjoint Q collection99) : False :=
  exclude_row row128 h inc ban row128_valid

private theorem n127 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection28⊆Q)
    (ban : Disjoint Q collection99) : False := by
  by_cases isMember : 283∈Q
  · apply n128 h ?_ ban
    rw [show collection38=insert 283 collection28 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n129 h inc
    rw [show collection123=insert 283 collection99 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n126 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection17⊆Q)
    (ban : Disjoint Q collection99) : False := by
  by_cases isMember : 127∈Q
  · apply n127 h ?_ ban
    rw [show collection28=insert 127 collection17 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n130 h inc
    rw [show collection122=insert 127 collection99 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n125 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection5⊆Q)
    (ban : Disjoint Q collection99) : False := by
  by_cases isMember : 79∈Q
  · apply n126 h ?_ ban
    rw [show collection17=insert 79 collection5 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n131 h inc
    rw [show collection121=insert 79 collection99 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n124 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection99) : False := by
  by_cases isMember : 71∈Q
  · apply n125 h ?_ ban
    rw [show collection5=insert 71 ({5} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n132 h inc
    rw [show collection120=insert 71 collection99 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row123 : BoundRow :=
  ⟨collection4, collection83, collection29, ({59} : Finset ℕ), collection8, 3, 1, 191, 26, 8, (fun q : ℕ => if q=59 then 201 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row123_valid : row123.valid := by decide +kernel

private theorem n123 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection4⊆Q)
    (ban : Disjoint Q collection83) : False :=
  exclude_row row123 h inc ban row123_valid

private theorem n122 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection83) : False := by
  by_cases isMember : 59∈Q
  · apply n123 h ?_ ban
    rw [show collection4=insert 59 ({5} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n124 h inc
    rw [show collection99=insert 59 collection83 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row121 : BoundRow :=
  ⟨collection3, collection100, collection18, ({29} : Finset ℕ), collection8, 3, 1, 191, 51, 8, (fun q : ℕ => if q=29 then 233 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row121_valid : row121.valid := by decide +kernel

private theorem n121 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection3⊆Q)
    (ban : Disjoint Q collection100) : False :=
  exclude_row row121 h inc ban row121_valid

private def row120 : BoundRow :=
  ⟨collection16, collection84, collection18, ({173} : Finset ℕ), (∅ : Finset ℕ), 3, 0, 2, 73, 8, (fun q : ℕ => if q=173 then 151 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row120_valid : row120.valid := by decide +kernel

private theorem n120 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection16⊆Q)
    (ban : Disjoint Q collection84) : False :=
  exclude_row row120 h inc ban row120_valid

private theorem n119 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection3⊆Q)
    (ban : Disjoint Q collection84) : False := by
  by_cases isMember : 173∈Q
  · apply n120 h ?_ ban
    rw [show collection16=insert 173 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n121 h inc
    rw [show collection100=insert 173 collection84 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row118 : BoundRow :=
  ⟨collection15, collection124, collection18, ({29,127} : Finset ℕ), collection19, 3, 1, 731, 86, 10, (fun q : ℕ => if q=29 then 347 else if q=127 then 731 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row118_valid : row118.valid := by decide +kernel

private theorem n118 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection15⊆Q)
    (ban : Disjoint Q collection124) : False :=
  exclude_row row118 h inc ban row118_valid

private def row117 : BoundRow :=
  ⟨collection27, collection101, collection18, ({29,127,383} : Finset ℕ), collection19, 3, 0, 2, 111, 10, (fun q : ℕ => if q=29 then 463 else if q=127 then 929 else if q=383 then 929 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row117_valid : row117.valid := by decide +kernel

private theorem n117 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection27⊆Q)
    (ban : Disjoint Q collection101) : False :=
  exclude_row row117 h inc ban row117_valid

private theorem n116 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection15⊆Q)
    (ban : Disjoint Q collection101) : False := by
  by_cases isMember : 383∈Q
  · apply n117 h ?_ ban
    rw [show collection27=insert 383 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n118 h inc
    rw [show collection124=insert 383 collection101 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row115 : BoundRow :=
  ⟨collection26, collection85, collection18, ({29,127,191} : Finset ℕ), collection30, 3, 0, 2, 158, 12, (fun q : ℕ => if q=29 then 463 else if q=127 then 2360 else if q=191 then 2360 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row115_valid : row115.valid := by decide +kernel

private theorem n115 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection26⊆Q)
    (ban : Disjoint Q collection85) : False :=
  exclude_row row115 h inc ban row115_valid

private theorem n114 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection15⊆Q)
    (ban : Disjoint Q collection85) : False := by
  by_cases isMember : 191∈Q
  · apply n115 h ?_ ban
    rw [show collection26=insert 191 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n116 h inc
    rw [show collection101=insert 191 collection85 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row113 : BoundRow :=
  ⟨collection25, collection77, collection18, ({127,173} : Finset ℕ), ({3,11} : Finset ℕ), 3, 0, 2, 173, 10, (fun q : ℕ => if q=127 then 776 else if q=173 then 691 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row113_valid : row113.valid := by decide +kernel

private theorem n113 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection25⊆Q)
    (ban : Disjoint Q collection77) : False :=
  exclude_row row113 h inc ban row113_valid

private theorem n112 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection15⊆Q)
    (ban : Disjoint Q collection77) : False := by
  by_cases isMember : 173∈Q
  · apply n113 h ?_ ban
    rw [show collection25=insert 173 collection15 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n114 h inc
    rw [show collection85=insert 173 collection77 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n111 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection3⊆Q)
    (ban : Disjoint Q collection77) : False := by
  by_cases isMember : 127∈Q
  · apply n112 h ?_ ban
    rw [show collection15=insert 127 collection3 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n119 h inc
    rw [show collection84=insert 127 collection77 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n110 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection77) : False := by
  by_cases isMember : 29∈Q
  · apply n111 h ?_ ban
    rw [show collection3=insert 29 ({5} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n122 h inc
    rw [show collection83=insert 29 collection77 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row109 : BoundRow :=
  ⟨collection2, collection144, collection18, ({19} : Finset ℕ), ({3,5,7,11,13,17,37} : Finset ℕ), 3, 2, 17785, 511, 15, (fun q : ℕ => if q=19 then 1367 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row109_valid : row109.valid := by decide +kernel

private theorem n109 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection2⊆Q)
    (ban : Disjoint Q collection144) : False :=
  exclude_row row109 h inc ban row109_valid

private def row108 : BoundRow :=
  ⟨collection14, collection125, collection18, ({19,6143} : Finset ℕ), ({2,3,5,13,37} : Finset ℕ), 3, 1, 9344, 558, 14, (fun q : ℕ => if q=19 then 1823 else if q=6143 then 9344 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row108_valid : row108.valid := by decide +kernel

private theorem n108 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection14⊆Q)
    (ban : Disjoint Q collection125) : False :=
  exclude_row row108 h inc ban row108_valid

private theorem n107 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection2⊆Q)
    (ban : Disjoint Q collection125) : False := by
  by_cases isMember : 6143∈Q
  · apply n108 h ?_ ban
    rw [show collection14=insert 6143 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n109 h inc
    rw [show collection144=insert 6143 collection125 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row106 : BoundRow :=
  ⟨collection13, collection102, collection18, ({19,1151} : Finset ℕ), collection9, 3, 0, 2, 923, 13, (fun q : ℕ => if q=19 then 5195 else if q=1151 then 4603 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row106_valid : row106.valid := by decide +kernel

private theorem n106 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection13⊆Q)
    (ban : Disjoint Q collection102) : False :=
  exclude_row row106 h inc ban row106_valid

private theorem n105 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection2⊆Q)
    (ban : Disjoint Q collection102) : False := by
  by_cases isMember : 1151∈Q
  · apply n106 h ?_ ban
    rw [show collection13=insert 1151 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n107 h inc
    rw [show collection125=insert 1151 collection102 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row104 : BoundRow :=
  ⟨collection12, collection103, collection18, ({911} : Finset ℕ), ({2,3,5,37} : Finset ℕ), 3, 1, 6143, 1170, 13, (fun q : ℕ => if q=911 then 7539 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row104_valid : row104.valid := by decide +kernel

private theorem n104 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection12⊆Q)
    (ban : Disjoint Q collection103) : False :=
  exclude_row row104 h inc ban row104_valid

private def row103 : BoundRow :=
  ⟨collection24, collection104, collection18, ({3643} : Finset ℕ), ({2,5,11,37} : Finset ℕ), 3, 1, 12642, 1724, 14, (fun q : ℕ => if q=3643 then 12642 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row103_valid : row103.valid := by decide +kernel

private theorem n103 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection24⊆Q)
    (ban : Disjoint Q collection104) : False :=
  exclude_row row103 h inc ban row103_valid

private def row102 : BoundRow :=
  ⟨collection37, collection86, collection18, ({3643,6143} : Finset ℕ), collection8, 3, 0, 2, 2398, 15, (fun q : ℕ => if q=3643 then 27684 else if q=6143 then 24571 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row102_valid : row102.valid := by decide +kernel

private theorem n102 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection37⊆Q)
    (ban : Disjoint Q collection86) : False :=
  exclude_row row102 h inc ban row102_valid

private theorem n101 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection24⊆Q)
    (ban : Disjoint Q collection86) : False := by
  by_cases isMember : 6143∈Q
  · apply n102 h ?_ ban
    rw [show collection37=insert 6143 collection24 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n103 h inc
    rw [show collection104=insert 6143 collection86 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n100 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection12⊆Q)
    (ban : Disjoint Q collection86) : False := by
  by_cases isMember : 3643∈Q
  · apply n101 h ?_ ban
    rw [show collection24=insert 3643 collection12 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n104 h inc
    rw [show collection103=insert 3643 collection86 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n99 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection2⊆Q)
    (ban : Disjoint Q collection86) : False := by
  by_cases isMember : 911∈Q
  · apply n100 h ?_ ban
    rw [show collection12=insert 911 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n105 h inc
    rw [show collection102=insert 911 collection86 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row98 : BoundRow :=
  ⟨collection11, collection87, collection18, ({683} : Finset ℕ), ({3} : Finset ℕ), 3, 0, 2, 2047, 14, (fun q : ℕ => if q=683 then 8893 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row98_valid : row98.valid := by decide +kernel

private theorem n98 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection11⊆Q)
    (ban : Disjoint Q collection87) : False :=
  exclude_row row98 h inc ban row98_valid

private def row97 : BoundRow :=
  ⟨collection23, collection78, collection7, ({2731} : Finset ℕ), ({3} : Finset ℕ), 3, 0, 2, 8191, 15, (fun q : ℕ => if q=2731 then 19421 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row97_valid : row97.valid := by decide +kernel

private theorem n97 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection23⊆Q)
    (ban : Disjoint Q collection78) : False :=
  exclude_row row97 h inc ban row97_valid

private theorem n96 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection11⊆Q)
    (ban : Disjoint Q collection78) : False := by
  by_cases isMember : 2731∈Q
  · apply n97 h ?_ ban
    rw [show collection23=insert 2731 collection11 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n98 h inc
    rw [show collection87=insert 2731 collection78 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n95 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection2⊆Q)
    (ban : Disjoint Q collection78) : False := by
  by_cases isMember : 683∈Q
  · apply n96 h ?_ ban
    rw [show collection11=insert 683 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n99 h inc
    rw [show collection86=insert 683 collection78 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row94 : BoundRow :=
  ⟨collection10, collection105, collection7, ({607} : Finset ℕ), ({2,3,5,7,11,17} : Finset ℕ), 3, 2, 21849, 3276, 15, (fun q : ℕ => if q=607 then 19423 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row94_valid : row94.valid := by decide +kernel

private theorem n94 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection10⊆Q)
    (ban : Disjoint Q collection105) : False :=
  exclude_row row94 h inc ban row94_valid

private def row93 : BoundRow :=
  ⟨collection22, collection126, collection7, ({607,8191} : Finset ℕ), ({2,3,5,7,11,23,191,227} : Finset ℕ), 3, 2, 73727, 5462, 17, (fun q : ℕ => if q=607 then 21851 else if q=8191 then 109968 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row93_valid : row93.valid := by decide +kernel

private theorem n93 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection22⊆Q)
    (ban : Disjoint Q collection126) : False :=
  exclude_row row93 h inc ban row93_valid

private def row92 : BoundRow :=
  ⟨collection36, collection106, collection7, ({8191,19423} : Finset ℕ), ({2,3,5,7,11,23,191} : Finset ℕ), 3, 2, 71120, 7600, 17, (fun q : ℕ => if q=8191 then 71120 else if q=19423 then 71120 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row92_valid : row92.valid := by decide +kernel

private theorem n92 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection36⊆Q)
    (ban : Disjoint Q collection106) : False :=
  exclude_row row92 h inc ban row92_valid

private theorem n91 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection22⊆Q)
    (ban : Disjoint Q collection106) : False := by
  by_cases isMember : 19423∈Q
  · apply n92 h ?_ ban
    rw [show collection36=insert 19423 collection22 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n93 h inc
    rw [show collection126=insert 19423 collection106 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row90 : BoundRow :=
  ⟨collection35, collection127, collection7, ({607,16381} : Finset ℕ), ({2,3,5,7,11,23,181,191} : Finset ℕ), 3, 2, 73727, 8195, 18, (fun q : ℕ => if q=607 then 58271 else if q=16381 then 139380 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row90_valid : row90.valid := by decide +kernel

private theorem n90 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection35⊆Q)
    (ban : Disjoint Q collection127) : False :=
  exclude_row row90 h inc ban row90_valid

private def row89 : BoundRow :=
  ⟨collection47, collection107, collection7, ({16381,21851} : Finset ℕ), ({2,3,181} : Finset ℕ), 3, 0, 2, 13115, 17, (fun q : ℕ => if q=16381 then 69976 else if q=21851 then 69976 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row89_valid : row89.valid := by decide +kernel

private theorem n89 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection47⊆Q)
    (ban : Disjoint Q collection107) : False :=
  exclude_row row89 h inc ban row89_valid

private theorem n88 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection35⊆Q)
    (ban : Disjoint Q collection107) : False := by
  by_cases isMember : 21851∈Q
  · apply n89 h ?_ ban
    rw [show collection47=insert 21851 collection35 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n90 h inc
    rw [show collection127=insert 21851 collection107 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row87 : BoundRow :=
  ⟨collection46, collection108, collection7, ({16381,19423} : Finset ℕ), ({2,3,5,7,23,181,191,197} : Finset ℕ), 3, 2, 175030, 14179, 18, (fun q : ℕ => if q=16381 then 175030 else if q=19423 then 116537 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row87_valid : row87.valid := by decide +kernel

private theorem n87 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection46⊆Q)
    (ban : Disjoint Q collection108) : False :=
  exclude_row row87 h inc ban row87_valid

private def row86 : BoundRow :=
  ⟨collection55, collection88, collection7, ({16381,19423,73727} : Finset ℕ), ({2,3,5,7,181} : Finset ℕ), 3, 0, 2, 17555, 18, (fun q : ℕ => if q=16381 then 159956 else if q=19423 then 155383 else if q=73727 then 159956 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row86_valid : row86.valid := by decide +kernel

private theorem n86 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection55⊆Q)
    (ban : Disjoint Q collection88) : False :=
  exclude_row row86 h inc ban row86_valid

private theorem n85 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection46⊆Q)
    (ban : Disjoint Q collection88) : False := by
  by_cases isMember : 73727∈Q
  · apply n86 h ?_ ban
    rw [show collection55=insert 73727 collection46 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n87 h inc
    rw [show collection108=insert 73727 collection88 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n84 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection35⊆Q)
    (ban : Disjoint Q collection88) : False := by
  by_cases isMember : 19423∈Q
  · apply n85 h ?_ ban
    rw [show collection46=insert 19423 collection35 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n88 h inc
    rw [show collection107=insert 19423 collection88 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n83 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection22⊆Q)
    (ban : Disjoint Q collection88) : False := by
  by_cases isMember : 16381∈Q
  · apply n84 h ?_ ban
    rw [show collection35=insert 16381 collection22 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n91 h inc
    rw [show collection106=insert 16381 collection88 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n82 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection10⊆Q)
    (ban : Disjoint Q collection88) : False := by
  by_cases isMember : 8191∈Q
  · apply n83 h ?_ ban
    rw [show collection22=insert 8191 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n94 h inc
    rw [show collection105=insert 8191 collection88 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row81 : BoundRow :=
  ⟨collection21, collection89, collection7, ({7283} : Finset ℕ), collection19, 3, 1, 26891, 5957, 15, (fun q : ℕ => if q=7283 then 26891 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row81_valid : row81.valid := by decide +kernel

private theorem n81 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection21⊆Q)
    (ban : Disjoint Q collection89) : False :=
  exclude_row row81 h inc ban row81_valid

private def row80 : BoundRow :=
  ⟨collection34, collection90, collection7, ({7283,8191} : Finset ℕ), ({2,3,5,7,19,23,37,103,197,227,421} : Finset ℕ), 3, 1, 242425, 21855, 18, (fun q : ℕ => if q=7283 then 242425 else if q=8191 then 196583 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row80_valid : row80.valid := by decide +kernel

private theorem n80 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection34⊆Q)
    (ban : Disjoint Q collection90) : False :=
  exclude_row row80 h inc ban row80_valid

private def row79 : BoundRow :=
  ⟨collection45, collection128, ({524287} : Finset ℕ), ({8191,29131} : Finset ℕ), ({3,5,17,19,197,227,241,421} : Finset ℕ), 3, 1, 786431, 87505, 20, (fun q : ℕ => if q=8191 then 790134 else if q=29131 then 790134 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row79_valid : row79.valid := by decide +kernel

private theorem n79 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection45⊆Q)
    (ban : Disjoint Q collection128) : False :=
  exclude_row row79 h inc ban row79_valid

private def row78 : BoundRow :=
  ⟨collection54, collection129, ({524287} : Finset ℕ), ({29131,262111} : Finset ℕ), ({2,3,5,7,11,13,17,19,241,421} : Finset ℕ), 3, 1, 786431, 131361, 22, (fun q : ℕ => if q=29131 then 3207009 else if q=262111 then 3207009 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row78_valid : row78.valid := by decide +kernel

private theorem n78 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection54⊆Q)
    (ban : Disjoint Q collection129) : False :=
  exclude_row row78 h inc ban row78_valid

private def row77 : BoundRow :=
  ⟨collection63, collection130, ({524287} : Finset ℕ), ({29131,524221} : Finset ℕ), ({2,3,5,11,13,17,19,71,241,421} : Finset ℕ), 3, 1, 3186723, 175285, 22, (fun q : ℕ => if q=29131 then 3186723 else if q=524221 then 3186723 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row77_valid : row77.valid := by decide +kernel

private theorem n77 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection63⊆Q)
    (ban : Disjoint Q collection130) : False :=
  exclude_row row77 h inc ban row77_valid

private def row76 : BoundRow :=
  ⟨collection68, collection109, ({524287} : Finset ℕ), ({29131,524221,786431} : Finset ℕ), ({2,3,7,13,17,41,241} : Finset ℕ), 3, 0, 2, 225559, 24, (fun q : ℕ => if q=29131 then 9816019 else if q=524221 then 9816019 else if q=786431 then 9816019 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row76_valid : row76.valid := by decide +kernel

private theorem n76 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection68⊆Q)
    (ban : Disjoint Q collection109) : False :=
  exclude_row row76 h inc ban row76_valid

private theorem n75 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection63⊆Q)
    (ban : Disjoint Q collection109) : False := by
  by_cases isMember : 786431∈Q
  · apply n76 h ?_ ban
    rw [show collection68=insert 786431 collection63 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n77 h inc
    rw [show collection130=insert 786431 collection109 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n74 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection54⊆Q)
    (ban : Disjoint Q collection109) : False := by
  by_cases isMember : 524221∈Q
  · apply n75 h ?_ ban
    rw [show collection63=insert 524221 collection54 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n78 h inc
    rw [show collection129=insert 524221 collection109 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n73 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection45⊆Q)
    (ban : Disjoint Q collection109) : False := by
  by_cases isMember : 262111∈Q
  · apply n74 h ?_ ban
    rw [show collection54=insert 262111 collection45 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n79 h inc
    rw [show collection128=insert 262111 collection109 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row72 : BoundRow :=
  ⟨collection53, collection91, ({524287} : Finset ℕ), ({29131,196583} : Finset ℕ), ({2,3,7,13,241} : Finset ℕ), 3, 0, 2, 157707, 21, (fun q : ℕ => if q=29131 then 1588136 else if q=196583 then 1588136 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row72_valid : row72.valid := by decide +kernel

private theorem n72 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection53⊆Q)
    (ban : Disjoint Q collection91) : False :=
  exclude_row row72 h inc ban row72_valid

private theorem n71 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection45⊆Q)
    (ban : Disjoint Q collection91) : False := by
  by_cases isMember : 196583∈Q
  · apply n72 h ?_ ban
    rw [show collection53=insert 196583 collection45 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n73 h inc
    rw [show collection109=insert 196583 collection91 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row70 : BoundRow :=
  ⟨collection52, collection110, (∅ : Finset ℕ), ({8191,29131,131071} : Finset ℕ), ({2,3,5,7,11,13,17,19,71} : Finset ℕ), 3, 1, 3185947, 263274, 22, (fun q : ℕ => if q=8191 then 1048447 else if q=29131 then 3185947 else if q=131071 then 3185947 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row70_valid : row70.valid := by decide +kernel

private theorem n70 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection52⊆Q)
    (ban : Disjoint Q collection110) : False :=
  exclude_row row70 h inc ban row70_valid

private def row69 : BoundRow :=
  ⟨collection62, collection92, (∅ : Finset ℕ), ({8191,29131,131071,786431} : Finset ℕ), ({2,3,5,7,13,67} : Finset ℕ), 3, 0, 2, 395766, 25, (fun q : ℕ => if q=8191 then 1048447 else if q=29131 then 29659651 else if q=131071 then 4194271 else if q=786431 then 29659651 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row69_valid : row69.valid := by decide +kernel

private theorem n69 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection62⊆Q)
    (ban : Disjoint Q collection92) : False :=
  exclude_row row69 h inc ban row69_valid

private theorem n68 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection52⊆Q)
    (ban : Disjoint Q collection92) : False := by
  by_cases isMember : 786431∈Q
  · apply n69 h ?_ ban
    rw [show collection62=insert 786431 collection52 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n70 h inc
    rw [show collection110=insert 786431 collection92 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row67 : BoundRow :=
  ⟨collection61, collection131, (∅ : Finset ℕ), ({8191,29131,131071,524287} : Finset ℕ), ({2,3,5,7,11,13,19,23,61,71} : Finset ℕ), 3, 1, 7783328, 528833, 23, (fun q : ℕ => if q=8191 then 7783328 else if q=29131 then 7783328 else if q=131071 then 4194271 else if q=524287 then 3145721 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row67_valid : row67.valid := by decide +kernel

private theorem n67 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection61⊆Q)
    (ban : Disjoint Q collection131) : False :=
  exclude_row row67 h inc ban row67_valid

private def row66 : BoundRow :=
  ⟨collection67, collection111, (∅ : Finset ℕ), ({8191,29131,131071,1048573} : Finset ℕ), ({2,3,5,7,11,13,19,23,31,61,67,71,787,1531} : Finset ℕ), 3, 1, 44413590, 1066919, 26, (fun q : ℕ => if q=8191 then 44413590 else if q=29131 then 44413590 else if q=131071 then 4194271 else if q=1048573 then 6291437 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row66_valid : row66.valid := by decide +kernel

private theorem n66 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection67⊆Q)
    (ban : Disjoint Q collection111) : False :=
  exclude_row row66 h inc ban row66_valid

private theorem n65 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection61⊆Q)
    (ban : Disjoint Q collection111) : False := by
  by_cases isMember : 1048573∈Q
  · apply n66 h ?_ ban
    rw [show collection67=insert 1048573 collection61 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n67 h inc
    rw [show collection131=insert 1048573 collection111 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row64 : BoundRow :=
  ⟨collection66, collection132, (∅ : Finset ℕ), ({29131,131071,524287,1048447} : Finset ℕ), ({2,3,5,7,11,13,17,19,23,31,47,61,67,71,1223,1889,6563} : Finset ℕ), 3, 1, 438878437, 1067049, 29, (fun q : ℕ => if q=29131 then 178980863 else if q=131071 then 4194271 else if q=524287 then 16777183 else if q=1048447 then 6290681 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row64_valid : row64.valid := by decide +kernel

private theorem n64 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection66⊆Q)
    (ban : Disjoint Q collection132) : False :=
  exclude_row row64 h inc ban row64_valid

private def row63 : BoundRow :=
  ⟨collection71, collection112, (∅ : Finset ℕ), ({29131,131071,1048447,3145721} : Finset ℕ), ({2,3,5,7,19,29,67} : Finset ℕ), 3, 0, 2, 1614801, 26, (fun q : ℕ => if q=29131 then 44451201 else if q=131071 then 4194271 else if q=1048447 then 44451201 else if q=3145721 then 44451201 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row63_valid : row63.valid := by decide +kernel

private theorem n63 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection71⊆Q)
    (ban : Disjoint Q collection112) : False :=
  exclude_row row63 h inc ban row63_valid

private theorem n62 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection66⊆Q)
    (ban : Disjoint Q collection112) : False := by
  by_cases isMember : 3145721∈Q
  · apply n63 h ?_ ban
    rw [show collection71=insert 3145721 collection66 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n64 h inc
    rw [show collection132=insert 3145721 collection112 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row61 : BoundRow :=
  ⟨collection70, collection133, (∅ : Finset ℕ), ({29131,131071,524287,2096893} : Finset ℕ), ({2,3,5,7,11,13,19,23,31,47,61,67,71,233,1873} : Finset ℕ), 3, 1, 34356065, 2172650, 26, (fun q : ℕ => if q=29131 then 34356065 else if q=131071 then 34356065 else if q=524287 then 16777183 else if q=2096893 then 12581357 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row61_valid : row61.valid := by decide +kernel

private theorem n61 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection70⊆Q)
    (ban : Disjoint Q collection133) : False :=
  exclude_row row61 h inc ban row61_valid

private def row60 : BoundRow :=
  ⟨collection76, collection134, (∅ : Finset ℕ), ({29131,524287,2096893,4194271} : Finset ℕ), ({2,3,5,7,11,13,17,19,23,31,47,61,67,1889,6563} : Finset ℕ), 3, 1, 168627058, 4507616, 28, (fun q : ℕ => if q=29131 then 168627058 else if q=524287 then 16777183 else if q=2096893 then 168627058 else if q=4194271 then 33554167 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row60_valid : row60.valid := by decide +kernel

private theorem n60 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection76⊆Q)
    (ban : Disjoint Q collection134) : False :=
  exclude_row row60 h inc ban row60_valid

private def row59 : BoundRow :=
  ⟨collection82, collection135, (∅ : Finset ℕ), ({29131,524287,4194271,12581357} : Finset ℕ), ({2,3,5,7,61,67,1889} : Finset ℕ), 3, 0, 2, 7024246, 27, (fun q : ℕ => if q=29131 then 79672469 else if q=524287 then 79672469 else if q=4194271 then 33554167 else if q=12581357 then 79672469 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row59_valid : row59.valid := by decide +kernel

private theorem n59 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection82⊆Q)
    (ban : Disjoint Q collection135) : False :=
  exclude_row row59 h inc ban row59_valid

private def row58 : BoundRow :=
  ⟨collection98, collection113, (∅ : Finset ℕ), ({29131,4194271,12581357,16777183} : Finset ℕ), ({2,3,5,7,13,19,61,67,1889} : Finset ℕ), 3, 0, 2, 12083239, 29, (fun q : ℕ => if q=29131 then 382078894 else if q=4194271 then 33554167 else if q=12581357 then 382078894 else if q=16777183 then 382078894 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row58_valid : row58.valid := by decide +kernel

private theorem n58 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection98⊆Q)
    (ban : Disjoint Q collection113) : False :=
  exclude_row row58 h inc ban row58_valid

private theorem n57 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection82⊆Q)
    (ban : Disjoint Q collection113) : False := by
  by_cases isMember : 16777183∈Q
  · apply n58 h ?_ ban
    rw [show collection98=insert 16777183 collection82 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n59 h inc
    rw [show collection135=insert 16777183 collection113 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n56 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection76⊆Q)
    (ban : Disjoint Q collection113) : False := by
  by_cases isMember : 12581357∈Q
  · apply n57 h ?_ ban
    rw [show collection82=insert 12581357 collection76 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n60 h inc
    rw [show collection134=insert 12581357 collection113 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n55 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection70⊆Q)
    (ban : Disjoint Q collection113) : False := by
  by_cases isMember : 4194271∈Q
  · apply n56 h ?_ ban
    rw [show collection76=insert 4194271 collection70 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n61 h inc
    rw [show collection133=insert 4194271 collection113 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row54 : BoundRow :=
  ⟨collection75, collection93, (∅ : Finset ℕ), ({29131,131071,2096893,3145721} : Finset ℕ), ({3,5,7,19,67,71} : Finset ℕ), 3, 0, 2, 7023702, 26, (fun q : ℕ => if q=29131 then 59292442 else if q=131071 then 59292442 else if q=2096893 then 59292442 else if q=3145721 then 59292442 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row54_valid : row54.valid := by decide +kernel

private theorem n54 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection75⊆Q)
    (ban : Disjoint Q collection93) : False :=
  exclude_row row54 h inc ban row54_valid

private theorem n53 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection70⊆Q)
    (ban : Disjoint Q collection93) : False := by
  by_cases isMember : 3145721∈Q
  · apply n54 h ?_ ban
    rw [show collection75=insert 3145721 collection70 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n55 h inc
    rw [show collection113=insert 3145721 collection93 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n52 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection66⊆Q)
    (ban : Disjoint Q collection93) : False := by
  by_cases isMember : 2096893∈Q
  · apply n53 h ?_ ban
    rw [show collection70=insert 2096893 collection66 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n62 h inc
    rw [show collection112=insert 2096893 collection93 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n51 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection61⊆Q)
    (ban : Disjoint Q collection93) : False := by
  by_cases isMember : 1048447∈Q
  · apply n52 h ?_ ban
    rw [show collection66=insert 1048447 collection61 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n65 h inc
    rw [show collection111=insert 1048447 collection93 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row50 : BoundRow :=
  ⟨collection65, collection79, (∅ : Finset ℕ), ({8191,29131,131071,524287,786431} : Finset ℕ), ({2,3,5,7,11,67,1289,1531,1889} : Finset ℕ), 3, 0, 2, 1614497, 29, (fun q : ℕ => if q=8191 then 377674665 else if q=29131 then 377674665 else if q=131071 then 4194271 else if q=524287 then 16777183 else if q=786431 then 377674665 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row50_valid : row50.valid := by decide +kernel

private theorem n50 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection65⊆Q)
    (ban : Disjoint Q collection79) : False :=
  exclude_row row50 h inc ban row50_valid

private theorem n49 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection61⊆Q)
    (ban : Disjoint Q collection79) : False := by
  by_cases isMember : 786431∈Q
  · apply n50 h ?_ ban
    rw [show collection65=insert 786431 collection61 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n51 h inc
    rw [show collection93=insert 786431 collection79 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n48 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection52⊆Q)
    (ban : Disjoint Q collection79) : False := by
  by_cases isMember : 524287∈Q
  · apply n49 h ?_ ban
    rw [show collection61=insert 524287 collection52 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n68 h inc
    rw [show collection92=insert 524287 collection79 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n47 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection45⊆Q)
    (ban : Disjoint Q collection79) : False := by
  by_cases isMember : 131071∈Q
  · apply n48 h ?_ ban
    rw [show collection52=insert 131071 collection45 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n71 h inc
    rw [show collection91=insert 131071 collection79 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n46 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection34⊆Q)
    (ban : Disjoint Q collection79) : False := by
  by_cases isMember : 29131∈Q
  · apply n47 h ?_ ban
    rw [show collection45=insert 29131 collection34 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n80 h inc
    rw [show collection90=insert 29131 collection79 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n45 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection21⊆Q)
    (ban : Disjoint Q collection79) : False := by
  by_cases isMember : 8191∈Q
  · apply n46 h ?_ ban
    rw [show collection34=insert 8191 collection21 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n81 h inc
    rw [show collection89=insert 8191 collection79 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n44 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection10⊆Q)
    (ban : Disjoint Q collection79) : False := by
  by_cases isMember : 7283∈Q
  · apply n45 h ?_ ban
    rw [show collection21=insert 7283 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n82 h inc
    rw [show collection88=insert 7283 collection79 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row43 : BoundRow :=
  ⟨collection20, collection114, collection7, ({607,6143} : Finset ℕ), ({2,3,5,7,11,23,197,421} : Finset ℕ), 3, 1, 264714, 7024, 19, (fun q : ℕ => if q=607 then 58271 else if q=6143 then 24571 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row43_valid : row43.valid := by decide +kernel

private theorem n43 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection20⊆Q)
    (ban : Disjoint Q collection114) : False :=
  exclude_row row43 h inc ban row43_valid

private def row42 : BoundRow :=
  ⟨collection33, collection136, collection7, ({6143,19423} : Finset ℕ), ({2,3,5,11,23} : Finset ℕ), 3, 1, 83577, 11004, 17, (fun q : ℕ => if q=6143 then 83577 else if q=19423 then 83577 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row42_valid : row42.valid := by decide +kernel

private theorem n42 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection33⊆Q)
    (ban : Disjoint Q collection136) : False :=
  exclude_row row42 h inc ban row42_valid

private def row41 : BoundRow :=
  ⟨collection44, collection115, collection7, ({19423,36857} : Finset ℕ), collection8, 3, 0, 2, 15688, 17, (fun q : ℕ => if q=19423 then 89568 else if q=36857 then 89568 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row41_valid : row41.valid := by decide +kernel

private theorem n41 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection44⊆Q)
    (ban : Disjoint Q collection115) : False :=
  exclude_row row41 h inc ban row41_valid

private theorem n40 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection33⊆Q)
    (ban : Disjoint Q collection115) : False := by
  by_cases isMember : 36857∈Q
  · apply n41 h ?_ ban
    rw [show collection44=insert 36857 collection33 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n42 h inc
    rw [show collection136=insert 36857 collection115 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row39 : BoundRow :=
  ⟨collection43, collection94, collection7, ({19423,24571} : Finset ℕ), ({2,3,5,7,23,157,197,421} : Finset ℕ), 3, 1, 287130, 19930, 19, (fun q : ℕ => if q=19423 then 116537 else if q=24571 then 287130 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row39_valid : row39.valid := by decide +kernel

private theorem n39 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection43⊆Q)
    (ban : Disjoint Q collection94) : False :=
  exclude_row row39 h inc ban row39_valid

private theorem n38 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection33⊆Q)
    (ban : Disjoint Q collection94) : False := by
  by_cases isMember : 24571∈Q
  · apply n39 h ?_ ban
    rw [show collection43=insert 24571 collection33 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n40 h inc
    rw [show collection115=insert 24571 collection94 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n37 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection20⊆Q)
    (ban : Disjoint Q collection94) : False := by
  by_cases isMember : 19423∈Q
  · apply n38 h ?_ ban
    rw [show collection33=insert 19423 collection20 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n43 h inc
    rw [show collection114=insert 19423 collection94 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row36 : BoundRow :=
  ⟨collection32, collection116, ({524287} : Finset ℕ), ({607,6143,8191} : Finset ℕ), ({3,5,7,11,17,71,197,227,241,379,421} : Finset ℕ), 3, 1, 786431, 49314, 21, (fun q : ℕ => if q=607 then 1069895 else if q=6143 then 1069895 else if q=8191 then 196583 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row36_valid : row36.valid := by decide +kernel

private theorem n36 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection32⊆Q)
    (ban : Disjoint Q collection116) : False :=
  exclude_row row36 h inc ban row36_valid

private def row35 : BoundRow :=
  ⟨collection42, collection137, ({524287} : Finset ℕ), ({607,6143,8191,131071} : Finset ℕ), ({2,3,5,7,11,13,17,19,71,197,227,241,379,421} : Finset ℕ), 3, 1, 786431, 79061, 21, (fun q : ℕ => if q=607 then 1371272 else if q=6143 then 1371272 else if q=8191 then 1048447 else if q=131071 then 1371272 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row35_valid : row35.valid := by decide +kernel

private theorem n35 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection42⊆Q)
    (ban : Disjoint Q collection137) : False :=
  exclude_row row35 h inc ban row35_valid

private def row34 : BoundRow :=
  ⟨collection51, collection145, ({524287} : Finset ℕ), ({607,6143,131071,262111} : Finset ℕ), collection72, 3, 1, 2249957, 113208, 22, (fun q : ℕ => if q=607 then 1864703 else if q=6143 then 1572607 else if q=131071 then 2249957 else if q=262111 then 2249957 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row34_valid : row34.valid := by decide +kernel

private theorem n34 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection51⊆Q)
    (ban : Disjoint Q collection145) : False :=
  exclude_row row34 h inc ban row34_valid

private def row33 : BoundRow :=
  ⟨collection60, collection138, ({524287} : Finset ℕ), ({607,6143,131071,262111,786431} : Finset ℕ), collection39, 3, 0, 2, 132245, 22, (fun q : ℕ => if q=607 then 3241875 else if q=6143 then 1572607 else if q=131071 then 3241875 else if q=262111 then 3241875 else if q=786431 then 3241875 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row33_valid : row33.valid := by decide +kernel

private theorem n33 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection60⊆Q)
    (ban : Disjoint Q collection138) : False :=
  exclude_row row33 h inc ban row33_valid

private theorem n32 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection51⊆Q)
    (ban : Disjoint Q collection138) : False := by
  by_cases isMember : 786431∈Q
  · apply n33 h ?_ ban
    rw [show collection60=insert 786431 collection51 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n34 h inc
    rw [show collection145=insert 786431 collection138 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row31 : BoundRow :=
  ⟨collection59, collection139, (∅ : Finset ℕ), ({607,6143,131071,524221} : Finset ℕ), collection72, 3, 1, 786431, 144391, 21, (fun q : ℕ => if q=607 then 1864703 else if q=6143 then 1572607 else if q=131071 then 1969767 else if q=524221 then 1969767 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row31_valid : row31.valid := by decide +kernel

private theorem n31 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection59⊆Q)
    (ban : Disjoint Q collection139) : False :=
  exclude_row row31 h inc ban row31_valid

private def row30 : BoundRow :=
  ⟨collection64, collection140, (∅ : Finset ℕ), ({607,6143,131071,524221,524287} : Finset ℕ), ({2,3,5,7,11,13,17,29,41,71,241} : Finset ℕ), 3, 1, 14170007, 199271, 24, (fun q : ℕ => if q=607 then 1864703 else if q=6143 then 1572607 else if q=131071 then 4194271 else if q=524221 then 14170007 else if q=524287 then 1048573 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row30_valid : row30.valid := by decide +kernel

private theorem n30 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection64⊆Q)
    (ban : Disjoint Q collection140) : False :=
  exclude_row row30 h inc ban row30_valid

private def row29 : BoundRow :=
  ⟨collection69, collection141, (∅ : Finset ℕ), ({607,6143,131071,524221,524287,786431} : Finset ℕ), ({2,3,5,7,11,13,17} : Finset ℕ), 3, 0, 2, 266901, 22, (fun q : ℕ => if q=607 then 4052732 else if q=6143 then 1572607 else if q=131071 then 4052732 else if q=524221 then 4052732 else if q=524287 then 4052732 else if q=786431 then 4052732 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row29_valid : row29.valid := by decide +kernel

private theorem n29 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection69⊆Q)
    (ban : Disjoint Q collection141) : False :=
  exclude_row row29 h inc ban row29_valid

private def row28 : BoundRow :=
  ⟨collection74, collection117, (∅ : Finset ℕ), ({607,6143,131071,524221,786431,1048573} : Finset ℕ), ({2,3,5,7,11,13,17,29,41} : Finset ℕ), 3, 0, 2, 358034, 23, (fun q : ℕ => if q=607 then 7714903 else if q=6143 then 1572607 else if q=131071 then 4194271 else if q=524221 then 7714903 else if q=786431 then 7714903 else if q=1048573 then 7714903 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row28_valid : row28.valid := by decide +kernel

private theorem n28 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection74⊆Q)
    (ban : Disjoint Q collection117) : False :=
  exclude_row row28 h inc ban row28_valid

private theorem n27 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection69⊆Q)
    (ban : Disjoint Q collection117) : False := by
  by_cases isMember : 1048573∈Q
  · apply n28 h ?_ ban
    rw [show collection74=insert 1048573 collection69 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n29 h inc
    rw [show collection141=insert 1048573 collection117 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n26 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection64⊆Q)
    (ban : Disjoint Q collection117) : False := by
  by_cases isMember : 786431∈Q
  · apply n27 h ?_ ban
    rw [show collection69=insert 786431 collection64 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n30 h inc
    rw [show collection140=insert 786431 collection117 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n25 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection59⊆Q)
    (ban : Disjoint Q collection117) : False := by
  by_cases isMember : 524287∈Q
  · apply n26 h ?_ ban
    rw [show collection64=insert 524287 collection59 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n31 h inc
    rw [show collection139=insert 524287 collection117 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n24 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection51⊆Q)
    (ban : Disjoint Q collection117) : False := by
  by_cases isMember : 524221∈Q
  · apply n25 h ?_ ban
    rw [show collection59=insert 524221 collection51 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n32 h inc
    rw [show collection138=insert 524221 collection117 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n23 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection42⊆Q)
    (ban : Disjoint Q collection117) : False := by
  by_cases isMember : 262111∈Q
  · apply n24 h ?_ ban
    rw [show collection51=insert 262111 collection42 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n35 h inc
    rw [show collection137=insert 262111 collection117 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row22 : BoundRow :=
  ⟨collection50, collection95, ({524287} : Finset ℕ), ({607,6143,131071,196583} : Finset ℕ), collection39, 3, 0, 2, 132248, 22, (fun q : ℕ => if q=607 then 2431564 else if q=6143 then 1572607 else if q=131071 then 2431564 else if q=196583 then 2431564 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row22_valid : row22.valid := by decide +kernel

private theorem n22 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection50⊆Q)
    (ban : Disjoint Q collection95) : False :=
  exclude_row row22 h inc ban row22_valid

private theorem n21 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection42⊆Q)
    (ban : Disjoint Q collection95) : False := by
  by_cases isMember : 196583∈Q
  · apply n22 h ?_ ban
    rw [show collection50=insert 196583 collection42 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n23 h inc
    rw [show collection117=insert 196583 collection95 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n20 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection32⊆Q)
    (ban : Disjoint Q collection95) : False := by
  by_cases isMember : 131071∈Q
  · apply n21 h ?_ ban
    rw [show collection42=insert 131071 collection32 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n36 h inc
    rw [show collection116=insert 131071 collection95 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row19 : BoundRow :=
  ⟨collection41, collection118, (∅ : Finset ℕ), ({6143,8191,58271} : Finset ℕ), ({3,5,11} : Finset ℕ), 3, 0, 2, 320846, 22, (fun q : ℕ => if q=6143 then 3328575 else if q=8191 then 1048447 else if q=58271 then 3328575 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row19_valid : row19.valid := by decide +kernel

private theorem n19 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection41⊆Q)
    (ban : Disjoint Q collection118) : False :=
  exclude_row row19 h inc ban row19_valid

private def row18 : BoundRow :=
  ⟨collection49, collection96, (∅ : Finset ℕ), ({8191,58271,1572607} : Finset ℕ), ({2,3,5,389,761} : Finset ℕ), 3, 0, 2, 403085, 23, (fun q : ℕ => if q=8191 then 1048447 else if q=58271 then 7069274 else if q=1572607 then 7069274 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row18_valid : row18.valid := by decide +kernel

private theorem n18 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection49⊆Q)
    (ban : Disjoint Q collection96) : False :=
  exclude_row row18 h inc ban row18_valid

private theorem n17 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection41⊆Q)
    (ban : Disjoint Q collection96) : False := by
  by_cases isMember : 1572607∈Q
  · apply n18 h ?_ ban
    rw [show collection49=insert 1572607 collection41 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n19 h inc
    rw [show collection118=insert 1572607 collection96 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row16 : BoundRow :=
  ⟨collection48, collection142, (∅ : Finset ℕ), ({6143,8191,58271,524287} : Finset ℕ), ({3,5,7,389} : Finset ℕ), 3, 0, 2, 826856, 23, (fun q : ℕ => if q=6143 then 6655860 else if q=8191 then 6655860 else if q=58271 then 6655860 else if q=524287 then 6655860 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row16_valid : row16.valid := by decide +kernel

private theorem n16 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection48⊆Q)
    (ban : Disjoint Q collection142) : False :=
  exclude_row row16 h inc ban row16_valid

private def row15 : BoundRow :=
  ⟨collection58, collection119, (∅ : Finset ℕ), ({8191,58271,524287,1572607} : Finset ℕ), ({3,5,7,389,761} : Finset ℕ), 3, 0, 2, 1743640, 24, (fun q : ℕ => if q=8191 then 14132731 else if q=58271 then 14132731 else if q=524287 then 14132731 else if q=1572607 then 14132731 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row15_valid : row15.valid := by decide +kernel

private theorem n15 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection58⊆Q)
    (ban : Disjoint Q collection119) : False :=
  exclude_row row15 h inc ban row15_valid

private theorem n14 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection48⊆Q)
    (ban : Disjoint Q collection119) : False := by
  by_cases isMember : 1572607∈Q
  · apply n15 h ?_ ban
    rw [show collection58=insert 1572607 collection48 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n16 h inc
    rw [show collection142=insert 1572607 collection119 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row13 : BoundRow :=
  ⟨collection57, collection97, (∅ : Finset ℕ), ({6143,8191,58271,1048573} : Finset ℕ), ({3,5,7,1531} : Finset ℕ), 3, 0, 2, 3910489, 26, (fun q : ℕ => if q=6143 then 25161727 else if q=8191 then 35547962 else if q=58271 then 35547962 else if q=1048573 then 35547962 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row13_valid : row13.valid := by decide +kernel

private theorem n13 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection57⊆Q)
    (ban : Disjoint Q collection97) : False :=
  exclude_row row13 h inc ban row13_valid

private theorem n12 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection48⊆Q)
    (ban : Disjoint Q collection97) : False := by
  by_cases isMember : 1048573∈Q
  · apply n13 h ?_ ban
    rw [show collection57=insert 1048573 collection48 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n14 h inc
    rw [show collection119=insert 1048573 collection97 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row11 : BoundRow :=
  ⟨collection56, collection80, (∅ : Finset ℕ), ({6143,58271,524287,1048447} : Finset ℕ), ({3,5,7,29,139} : Finset ℕ), 3, 0, 2, 3912242, 27, (fun q : ℕ => if q=6143 then 25161727 else if q=58271 then 80870305 else if q=524287 then 16777183 else if q=1048447 then 80870305 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row11_valid : row11.valid := by decide +kernel

private theorem n11 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection56⊆Q)
    (ban : Disjoint Q collection80) : False :=
  exclude_row row11 h inc ban row11_valid

private theorem n10 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection48⊆Q)
    (ban : Disjoint Q collection80) : False := by
  by_cases isMember : 1048447∈Q
  · apply n11 h ?_ ban
    rw [show collection56=insert 1048447 collection48 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n12 h inc
    rw [show collection97=insert 1048447 collection80 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n9 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection41⊆Q)
    (ban : Disjoint Q collection80) : False := by
  by_cases isMember : 524287∈Q
  · apply n10 h ?_ ban
    rw [show collection48=insert 524287 collection41 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n17 h inc
    rw [show collection96=insert 524287 collection80 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n8 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection32⊆Q)
    (ban : Disjoint Q collection80) : False := by
  by_cases isMember : 58271∈Q
  · apply n9 h ?_ ban
    rw [show collection41=insert 58271 collection32 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n20 h inc
    rw [show collection95=insert 58271 collection80 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n7 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection20⊆Q)
    (ban : Disjoint Q collection80) : False := by
  by_cases isMember : 8191∈Q
  · apply n8 h ?_ ban
    rw [show collection32=insert 8191 collection20 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n37 h inc
    rw [show collection94=insert 8191 collection80 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private def row6 : BoundRow :=
  ⟨collection31, collection81, ({524287} : Finset ℕ), ({6143,7283} : Finset ℕ), ({3,11,13,383} : Finset ℕ), 3, 0, 2, 197669, 22, (fun q : ℕ => if q=6143 then 3234215 else if q=7283 then 3234215 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row6_valid : row6.valid := by decide +kernel

private theorem n6 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection31⊆Q)
    (ban : Disjoint Q collection81) : False :=
  exclude_row row6 h inc ban row6_valid

private def row5 : BoundRow :=
  ⟨collection40, collection73, ({524287} : Finset ℕ), ({7283,1572607} : Finset ℕ), ({2,3,13,383,761} : Finset ℕ), 3, 0, 2, 226088, 23, (fun q : ℕ => if q=7283 then 6656796 else if q=1572607 then 6656796 else 2)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem row5_valid : row5.valid := by decide +kernel

private theorem n5 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection40⊆Q)
    (ban : Disjoint Q collection73) : False :=
  exclude_row row5 h inc ban row5_valid

private theorem n4 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection31⊆Q)
    (ban : Disjoint Q collection73) : False := by
  by_cases isMember : 1572607∈Q
  · apply n5 h ?_ ban
    rw [show collection40=insert 1572607 collection31 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n6 h inc
    rw [show collection81=insert 1572607 collection73 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n3 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection20⊆Q)
    (ban : Disjoint Q collection73) : False := by
  by_cases isMember : 7283∈Q
  · apply n4 h ?_ ban
    rw [show collection31=insert 7283 collection20 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n7 h inc
    rw [show collection80=insert 7283 collection73 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n2 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection10⊆Q)
    (ban : Disjoint Q collection73) : False := by
  by_cases isMember : 6143∈Q
  · apply n3 h ?_ ban
    rw [show collection20=insert 6143 collection10 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n44 h inc
    rw [show collection79=insert 6143 collection73 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n1 {Q : Finset ℕ} (h : Inputs Q 3) (inc : collection2⊆Q)
    (ban : Disjoint Q collection73) : False := by
  by_cases isMember : 607∈Q
  · apply n2 h ?_ ban
    rw [show collection10=insert 607 collection2 by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n95 h inc
    rw [show collection78=insert 607 collection73 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

private theorem n0 {Q : Finset ℕ} (h : Inputs Q 3) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q collection73) : False := by
  by_cases isMember : 19∈Q
  · apply n1 h ?_ ban
    rw [show collection2=insert 19 ({5} : Finset ℕ) by rfl]
    exact insert_subset_iff.mpr ⟨isMember,inc⟩
  · apply n110 h inc
    rw [show collection77=insert 19 collection73 by rfl]
    exact disjoint_insert_right.mpr ⟨isMember,ban⟩

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 3)
    (inc : ({5} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False :=
  n0 h inc (by rw [show collection73=({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ) by decide]; exact ban)

end E11LimitedFive


namespace E11PairFinal
open Finset E5RemainderLeaves

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem impossible {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (five : 5∈Q) (eleven : 11∈Q) (fixed : Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ))
    (E : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q))
    (C d : Fin 2→ℕ) (F : Fin 2→ℚ) (source : 3*(∏i,C i)=2^a+1) (degrees : (∑i,d i)=a)
    (head : (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0)) (next : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i))
    (lowerF : ∀i,32/33≤F i)
    (tail : ∀i,i≠0 → F i≤1 ∧ ∃b u : ℕ,Odd b ∧ 3≤b ∧ 2≤u ∧
         1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (upperF : ∀i,F i≤1+1/(2:ℚ)^51) (recipF : ∀i,1≤(1+1/(2:ℚ)^51)*F i) : False := by
  classical
  obtain ⟨T,v,sub,part,closed,unique,square,sumv,spend,arange,rates⟩ :=
    E11TwoForest.data hQ E C d F source degrees head next lowerF tail
  let A (i : Fin 2) := abundance (T i)
  let W (i : Fin 2) := ∑q∈T i,(q+1).factorization 3
  let rate (u : ℕ) : ℚ := if u=1 then 3/2 else if u=2 then 9/8 else if u=4 then 81/64
    else if u=6 then 729/512 else 2187/2048
  have choice (i : Fin 2) : v i=1 ∨ v i=2 ∨ v i=4 ∨ v i=6 ∨ v i=7 := by
    rcases rates i with h|h|h|h|h <;> omega
  have value (i : Fin 2) : A i*F i=rate (v i) := by
    rcases rates i with h|h|h|h|h <;> obtain ⟨eq,eq'⟩ := h <;> simpa [rate,A,eq] using eq'
  have bound (i : Fin 2) : rate (v i)-1/(2:ℚ)^50≤A i ∧ A i≤rate (v i)+1/(2:ℚ)^50 := by
    apply E11TwoScalar.window (zero_le_one.trans (arange i).1) (arange i).2.le _ (value i) (upperF i) (recipF i)
    rcases choice i with h|h|h|h|h <;> norm_num [rate,h]
  have sum : v 0+v 1=8 := by simpa [Fin.sum_univ_two] using sumv
  have indices (i : Fin 2) : i=0 ∨ i=1 := by omega
  have both {i j : Fin 2} (sep : i≠j) : v i+v j=8 := by
    rcases indices i with rfl|rfl <;> rcases indices j with rfl|rfl <;> omega
  have ordinary (i : Fin 2) (q : ℕ) (hq : q∈T i) := hQ q (sub i hq)
  have uniq (i : Fin 2) (q : ℕ) (hq : q∈T i) (p : ℕ) (hp : p∈T i) (r : ℕ) (hr : r∈T i) :=
    unique q (sub i hq) p (sub i hp) r (sub i hr)
  have incA (i : Fin 2) {S : Finset ℕ} (inc : S⊆T i) : abundance S≤A i := by
    have one (q : ℕ) (hq : q∈T i) : (1:ℚ)≤((q:ℚ)+1)/q :=
      (one_le_div (show (0:ℚ)<q by exact_mod_cast (ordinary i q hq).1.pos)).2 (by linarith)
    exact prod_le_prod_of_subset_of_one_le inc (fun q h => zero_le_one.trans (one q (inc h)))
      (fun q h _ => one q h)
  have separate {i j : Fin 2} (diff : i≠j) {q : ℕ} (hi : q∈T i) : q∉T j := by
    intro hj
    exact diff ((part q (sub i hi)).unique hi hj)
  have across {q : ℕ} (hq : q∈Q) (away : q∉T 0) : q∈T 1 := by
    obtain ⟨i,hi,_⟩ := part q hq
    rcases indices i with rfl|rfl
    · exact False.elim (away hi)
    · exact hi
  have cost (i : Fin 2) : W i≤v i := by
    have h:=spend i
    change W i+_≤v i at h
    omega
  have cost0 : W 0+1≤v 0 := by simpa [W] using spend 0
  have bans (i : Fin 2) : Disjoint (T i) ({3,7,17,67,83,331,661}:Finset ℕ) :=
    disjoint_left.mpr (fun _ h => disjoint_left.mp fixed (sub i h))
  have abFive : abundance {5}=6/5 := by decide +kernel
  have abEleven : abundance {11}=12/11 := by decide +kernel
  have abBoth : abundance {5,11}=72/55 := by decide +kernel
  have nineteen (i : Fin 2) (hc : v i=1) : False := by
    have atI (q : ℕ) (qh : q∈Q) (ql : 12/11≤abundance {q}) : q∈T i := by
      by_contra outside
      obtain ⟨j,qj,_⟩:=part q qh
      have diff : i≠j := by rintro rfl; exact outside qj
      have g7 : v j=7 := by have s := both diff; omega
      have hL := ql.trans (incA j (show ({q}:Finset ℕ)⊆T j by simpa using qj))
      have hU := (bound j).2
      rw [g7] at hU
      norm_num [rate] at hU
      linarith
    have f := atI 5 five (by rw [abFive]; norm_num)
    have e := atI 11 eleven (by rw [abEleven])
    have take : ({5,11}:Finset ℕ)⊆T i := by simp [insert_subset_iff,f,e]
    have two := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3) take
      (fun _ _ _ => Nat.zero_le _)
    rw [show (∑p∈({5,11}:Finset ℕ),(p+1).factorization 3)=2 by decide +kernel] at two
    change 2≤W i at two
    have c := cost i
    omega
  have lowTwo (i : Fin 2) (hc : v i=2) : False := by
    have win : (9/8-1/(2:ℚ)^50)≤A i ∧ A i≤9/8+1/(2:ℚ)^50 := by simpa [rate,hc] using bound i
    have awayFive : 5∉T i := by
      intro h5
      have h := incA i (show ({5}:Finset ℕ)⊆T i by simpa using h5)
      rw [abFive] at h
      linarith [win.2]
    have wc : W i≤2 := (cost i).trans hc.le
    have inpNine : E11BalancedNumeric.ComponentInputs (9/8) (T i) 2 :=
      ⟨ordinary i,wc,closed i,uniq i,square i,win.1,win.2⟩
    apply E11NineEighths.exclusion inpNine (Finset.empty_subset _)
    rw [show ({3,5,7,17,67,83,331,661}:Finset ℕ)=insert 5 {3,7,17,67,83,331,661} by decide]
    exact disjoint_insert_right.mpr ⟨awayFive,bans i⟩
  have v4 (i : Fin 2) : v i=4 := by
    have atLeast (x : ℕ) (c : x=1 ∨ x=2 ∨ x=4 ∨ x=6 ∨ x=7) (n1 : x≠1) (n2 : x≠2) : 4≤x := by
      rcases c with bad|bad|eq|eq|eq
      · exact False.elim (n1 bad)
      · exact False.elim (n2 bad)
      · omega
      · omega
      · omega
    have lo0 := atLeast (v 0) (choice 0) (nineteen 0) (lowTwo 0)
    have lo1 := atLeast (v 1) (choice 1) (nineteen 1) (lowTwo 1)
    have z0 : v 0=4 := by omega
    have z1 : v 1=4 := by omega
    rcases indices i with rfl|rfl
    · exact z0
    · exact z1
  have inp (i : Fin 2) (u : ℕ) (wc : W i≤u) : E11BalancedNumeric.Inputs (T i) u := by
    have win := bound i
    rw [v4] at win
    exact ⟨ordinary i,wc,closed i,uniq i,square i,by simpa [rate,E11BalancedNumeric.lowerAt,A] using win.1,
      by simpa [rate,E11BalancedNumeric.upperAt,A] using win.2⟩
  have cannotShare (i : Fin 2) (e : 11∈T i) : 5∉T i := by
    intro f
    have s : ({5,11}:Finset ℕ)⊆T i := by simp [insert_subset_iff,f,e]
    have bothA := incA i s
    rw [abBoth] at bothA
    have upper := (bound i).2
    rw [v4] at upper
    norm_num [rate] at upper
    linarith
  let D : Finset ℕ := insert 5 {3,7,17,67,83,331,661}
  have tested (i : Fin 2) (ee : 11∈T i) (w4 : W i≤4) :
      23∈T i ∧ 31∈T i ∧ 47∈T i := by
    have d : Disjoint (T i) D := disjoint_insert_right.mpr ⟨cannotShare i ee,bans i⟩
    have force (q : ℕ) (reject : Disjoint (T i) (insert q D) → False) : q∈T i := by
      by_contra outside
      exact reject (disjoint_insert_right.mpr ⟨outside,d⟩)
    have p47 : 47∈T i := force 47 (fun h => E11FirstPrime.exclusion (inp i 4 w4)
      (by simp [ee]) (by
        rwa [show ({3,5,7,17,47,67,83,331,661} : Finset ℕ)=insert 47 D by decide]))
    have p23 : 23∈T i := force 23 (fun h => E11SecondPrime.exclusion (inp i 4 w4)
      (by simp [Finset.insert_subset_iff,ee,p47]) (by
        rwa [show ({3,5,7,17,23,67,83,331,661} : Finset ℕ)=insert 23 D by decide]))
    have p31 : 31∈T i := force 31 (fun h => E11ThirdPrime.exclusion (inp i 4 w4)
      (by simp [Finset.insert_subset_iff,ee,p47,p23]) (by
        rwa [show ({3,5,7,17,31,67,83,331,661} : Finset ℕ)=insert 31 D by decide]))
    exact ⟨p23,p31,p47⟩
  have thr : W 0≤3 := by have h:=v4 0; omega
  have four : W 1≤4 := (cost 1).trans (v4 1).le
  have bz : 11∉T 0 := by
    intro ee
    obtain ⟨p23,p31,p47⟩ := tested 0 ee (by omega)
    apply E11LimitedEleven.exclusion (inp 0 3 thr) (by simp [Finset.insert_subset_iff,ee,p23,p31,p47])
    rw [show ({3,5,7,17,67,83,331,661}:Finset ℕ)=insert 5 {3,7,17,67,83,331,661} by decide]
    exact disjoint_insert_right.mpr ⟨cannotShare 0 ee,bans 0⟩
  have e1 := across eleven bz
  have no51 := cannotShare 1 e1
  have f0 : 5∈T 0 := by
    by_contra missing
    exact no51 (across five missing)
  obtain ⟨h23,h31,h47⟩ := tested 1 e1 four
  apply E11LimitedFive.exclusion (inp 0 3 thr) (by simpa using f0)
  rw [show ({3,7,11,17,23,31,47,67,83,331,661}:Finset ℕ)=
    insert 47 (insert 31 (insert 23 (insert 11 {3,7,17,67,83,331,661}))) by decide]
  exact disjoint_insert_right.mpr ⟨separate (by decide : (1:Fin 2)≠0) h47,disjoint_insert_right.mpr
    ⟨separate (by decide : (1:Fin 2)≠0) h31,disjoint_insert_right.mpr
    ⟨separate (by decide : (1:Fin 2)≠0) h23,disjoint_insert_right.mpr ⟨bz,bans 0⟩⟩⟩⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_two_factors (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) {b r : ℕ} (ob : Odd b) (orr : Odd r)
    (hb : 51≤b) (hr : 2≤r) (eq : padicValNat 2 n=b*r) : False := by
  obtain ⟨Q,hQ,h5,h11,missing,E⟩:=E11Multiplicity.stripped_separated n perfect repeated eleven five odd
  obtain ⟨C,d,F,source,deg,head,next,lower,tail,upper,recip⟩:=E11TwoTower.two_stages ob orr hb hr
  rw [eq] at E
  exact impossible hQ h5 h11 missing E C d F source deg head next lower tail upper recip

end E11PairFinal

namespace E11PairFinal

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem two_large_factors {a : ℕ} (oa : Odd a) (large : 50^2<a) (composite : ¬a.Prime) :
    ∃ b r : ℕ, Odd b ∧ Odd r ∧ 51≤b ∧ 2≤r ∧ a=b*r := by
  have nz : a≠0 := by omega
  have equation := Nat.prod_primeFactorsList nz
  have factors : ∀p∈a.primeFactorsList,p.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  generalize he : a.primeFactorsList=L at equation factors
  rcases L with _|⟨p,L⟩
  · simp at equation; omega
  rcases L with _|⟨q,L⟩
  · have pp := factors p (by simp)
    simp at equation
    exact False.elim (composite (equation ▸ pp))
  have p2 := (factors p (by simp)).two_le
  have q2 := (factors q (by simp)).two_le
  let u := q*L.prod
  have eq : a=p*u := by simpa [u] using equation.symm
  have nl : L.prod≠0 := by intro h; simp [u,h] at eq; omega
  have u2 : 2≤u := q2.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nl))
  obtain ⟨op,ou⟩ := Nat.odd_mul.mp (eq ▸ oa)
  by_cases h : 51≤p
  · exact ⟨p,u,op,ou,h,u2,eq⟩
  · have hu : 51≤u := by
      by_contra! w
      have hi := Nat.mul_le_mul (show p≤50 by omega) (show u≤50 by omega)
      norm_num at hi large
      omega
    exact ⟨u,p,ou,op,hu,p2,eq.trans (Nat.mul_comm _ _)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem prime_when_large (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) (large : 50^2<padicValNat 2 n) :
    (padicValNat 2 n).Prime := by
  by_contra composite
  obtain ⟨b,r,ob,orr,hb,hr,eq⟩:=two_large_factors (Nat.odd_iff.mpr odd) large composite
  exact no_two_factors n perfect repeated eleven five odd ob orr hb hr eq

end E11PairFinal

end E1052E11Composite

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1.H2 := by
  refine ⟨2500,?_⟩
  intro n perfect repeated eleven _ _ _ five _ _ odd _ _ two
  by_contra! large
  have pr := E1052E11Composite.E11PairFinal.prime_when_large n perfect repeated eleven five odd (by norm_num; exact large)
  simp [Nat.Prime.primeFactors pr] at two
