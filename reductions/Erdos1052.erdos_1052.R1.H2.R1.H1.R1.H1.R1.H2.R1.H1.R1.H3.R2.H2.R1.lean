import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2
import Mathlib

/-!
Write the dyadic exponent as 8m. For every proper factorization m = ce,
split the normalized source into its two successive geometric factors.
Their six powers of three and nine missing binary degrees would force the
positive-charge profile to be (2,4) or (4,2). An elementary finite prime
estimate (H1) rules out the charge-two tail. In the other orientation
both disjoint components must contain 8191 because the same component
contains five and nineteen. Thus the tail has zero charge and contains
the terminal Mersenne prime of exponent 8c+1.

The source prime above five must divide 2^(8c)+1 for every proper c.
Two distinct prime divisors would give order one for the square of 256
modulo that source prime, forcing the forbidden source prime 257. A
prime cube also fails the Mersenne condition at its square. Only a prime
cofactor and the stated class of prime squares remain.

The component and dyadic arguments adapt reductions #46557 and #54273
by @VestigeClub. The separate finite hypothesis uses the Graham
terminal-path estimate available in the original reduction chain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R1
open Finset

/-- Three abundance windows for simple odd primes with unique incoming edges. -/
def H1 : Prop :=
  ∀ T : Finset ℕ, (∀ p∈T,p.Prime ∧ p≠2 ∧ p≠3) →
    Disjoint T ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) →
    (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) →
    (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
    (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) →
    let w := ∑p∈T,(p+1).factorization 3
    let A : ℚ := ∏p∈T,((p:ℚ)+1)/p
    let window (r : ℚ) := r-1/(2:ℚ)^50≤A ∧ A≤r+1/(2:ℚ)^50
    (w≤2 → window (9/8) → 5∉T → False) ∧
    (w≤2 → window (2313/2048) → 5∉T → 8191∈T) ∧
    (w≤4 → window (81/64) → 5∈T → 19∈T → 8191∈T)

/-- A prime odd cofactor. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 19 ∈ R → 23 ∈ R → (a/8).Prime → a ≤ A

/-- A prime-square cofactor, with the required Mersenne terminal actually present. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 19 ∈ R → 23 ∈ R → (∃p,p.Prime ∧ p%3=2 ∧ a/8=p^2 ∧ 2^(8*p+1)-1∈R) → a ≤ A

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R1

namespace E11Even19

namespace BinarySourceComponent

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- After grouping, only two and three can occur outside the simple component. -/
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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Factor a component product into its powers of two and three and its simple primes. -/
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

namespace EvenMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Even b) (blocked : q≠2^(b+1)-1) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (8*2^b)*4^j := by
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
  have avoid : e≠b+1 := by
    intro same
    have qq : q=2^(b+1)-1 := by rw [same] at he; omega
    exact blocked qq
  have bb := Nat.even_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-3)/2
  have hade : e=b+3+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

/- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem leaf_bound {b : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (L : Finset ℕ) (blocked : (2^(b+1)-1)∉L)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (8*(2:ℚ)^b)/(8*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(8*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb (fun e => blocked (e ▸ hq)) hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (8*(2:ℚ)^b*4^j)/(8*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=8*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=8*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 8*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 8*2^b by omega)) (fun _ _ => Nat.zero_le _)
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
theorem no_zero_component {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (blocked : (2^(b+1)-1)∉L) (A : ℚ)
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
  have ht := leaf_bound hb hb3 L blocked (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hcmp : 8*B/(8*B-3)≤4*B/(4*B-3) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith only [hB]
  have hA : A ≤ 4*B/(4*B-3) := (graham.trans ht).trans hcmp
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

/- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_zero_forest {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (blocked : (2^(b+1)-1)∉Q) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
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
  apply no_zero_component hb hb3 hu L (fun h => blocked (Finset.mem_filter.mp h).1) _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end EvenMersenneTail

namespace FourGeometricBlocks

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A block of zero charge would have the reciprocal of its correction as its
abundance. The Mersenne-tail bound excludes precisely that value. -/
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

namespace E11ThreeTowerData

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_pos :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    0 < bump n := by
  intro bump n
  unfold bump
  positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_one :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    1 ≤ bump n := by
  intro bump n
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_spec :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  intro bump n
  unfold bump
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem bump_anti :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ {a b : ℕ} (_h : a ≤ b),
    bump b ≤ bump a := by
  intro bump a b h
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem corr_bounds :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u),
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  intro bump corr b u hb hu
  have hbound : bump b ≤ 33/32 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ (b u : ℕ),
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  intro bump corr b u
  simp [corr, bump, pow_mul]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stage_data :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u) (_ob : Odd b),
    corr b u ≤ 1 ∧ ∃ b' u' : ℕ, Odd b' ∧ 3 ≤ b' ∧ 2 ≤ u' ∧
      1 / corr b u = (1+1/(2:ℚ)^b')/(1+1/((2:ℚ)^b')^u') := by
  intro bump corr b u hb hu ob
  exact ⟨(corr_bounds hb hu).2, b, u, ob, by omega, hu, reciprocal b u⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem step_scalar :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u c : ℕ} (_hu : 2 ≤ u) (_hc : 2^(b*u)+1 = (2^b+1)*c),
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  intro bump corr b u c hu hc
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    have spec (m : ℕ) : bump m*(2:ℚ)^m=(2:ℚ)^m+1 := bump_spec m
    simpa only [spec] using hcast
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

namespace GeometricForest

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prime_dvd_prime_pow prod_primeFactors_pow_self two_mul_le)
open BinarySourceComponent (component_set component_primes component_factorization)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem S_mem {m S K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : S * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ S * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m S K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : S * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ S * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m S K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : S * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ S → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ S → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ S) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (S * ∏ p ∈ P, (p + 1)) = S * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      S
    rwa [← mul_assoc] at h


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
    (C : I → ℕ) (hprod : ∏ i,C i =S) (hq : q.Prime) (_hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣∏i,C i := hS
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact (mul_dvd_mul hj hi).trans hd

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
theorem grouped {a S : ℕ} (hS : 0<S) {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : S*262144*(∏ q∈Q,(q+1))=2^(a+1)*729*(∏ q∈Q,q))
    (C : Fin 2 → ℕ) (src : ∏ i,C i=S) :
    ∃ T : Fin 2 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀i,∀q∈Q,q∣S → (q∈T i ↔ q∣C i)) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) ∧
      (∀i,∀q∈Q,∀r∈Q,q∣r+1 → (q∈T i ↔ r∈T i)) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      (∀q∈Q,q∣S ∨ ∃r∈Q,q∣r+1 ∧ q<r) := by
  classical
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣729 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=6) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,sqSucc,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 2) : C i∣S := by
    rw [←src]
    exact dvd_prod_of_mem C (mem_univ i)
  have groups (i : Fin 2) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*729*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^18 at hh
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
  refine ⟨T,sub,membership_partition T parent ru (fun i q hq => edgeT i q hq),rootT,?_,?_,qU,edgeT,(fun p hp q pr h2 h3 _ => by simpa only [pow_two] using sqSucc q pr h2 (off h3) p hp),parent⟩
  · intro i
    let X := C i * ∏ q∈T i,(q+1)
    have hC : 0<C i := Nat.pos_of_dvd_of_pos (hcs i) (show 0<S by exact hS)
    have hX : X≠0 := (Nat.mul_pos hC (Finset.prod_pos fun q _ => by omega)).ne'
    have supp := fun q pr h2 h3 => component_primes (hcs i) (sub i)
      (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
      (rootT i) (edgeT i) (inc i) (q:=q) pr h2 h3
    have hsub : X∣S*262144*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨262144,by change S*262144*(∏ q∈Q,(q+1))=(S*(∏ q∈Q,(q+1)))*262144; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end GeometricForest

namespace GeometricForest

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem split_product {Q : Finset ℕ} {T : Fin 2 → Finset ℕ}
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
theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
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
theorem budgets {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (X : Fin 2 → ℕ) (hX : ∀i,0<X i)
    (E : 1*(∏i,X i)*262144=2^(a+1)*729*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+17=a ∧ (∑i,(X i).factorization 3)=6 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (1:ℕ).factorization p+(∑i,(X i).factorization p)+(262144:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(729:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (1*(∏i,X i)*262144).factorization p=(2^(a+1)*729*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (1:ℕ).factorization 2=0 by decide +kernel, show (262144:ℕ).factorization 2=18 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (729:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (1:ℕ).factorization 3=0 by decide +kernel, show (262144:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (729:ℕ).factorization 3=6 by decide +kernel] at hthree
  omega


end GeometricForest

end E11Even19

namespace E11Even19
open Finset

set_option maxHeartbeats 4000000 in
theorem degree_cap {v t d : ℕ} (hv : 1 ≤ v) (hv6 : v ≤ 6)
    {A F : ℚ} (hA : 1 ≤ A) (hF : 32/33 ≤ F)
    (value : A * F * 2^d = (3:ℚ)^v * 2^t) : d ≤ t + 3*v/2 := by
  by_contra! h
  have small : (3:ℚ)^v < (32/33)*(2:ℚ)^(3*v/2+1) := by
    interval_cases v <;> norm_num
  have large : (2:ℚ)^(t+(3*v/2+1)) ≤ 2^d :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at large
  have hFpos : 0 ≤ F := by linarith
  have mult := hF.trans (le_mul_of_one_le_left hFpos hA)
  have hcomp := mul_le_mul_of_nonneg_right mult (show (0:ℚ) ≤ 2^d by positivity)
  rw [value] at hcomp
  have hfrac := mul_le_mul_of_nonneg_left large (show (0:ℚ) ≤ 32/33 by norm_num)
  have tiny := mul_lt_mul_of_pos_right small (show (0:ℚ) < 2^t by positivity)
  nlinarith only [tiny,hcomp,hfrac]



end E11Even19

namespace E11Even19
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1100000 in
theorem two_layers {c e : ℕ} (oc : Odd c) (oe : Odd e) (hc : 2≤c) (he : 2≤e) :
    ∃ (C d : Fin 2→ℕ) (F : Fin 2→ℚ),
      257*(∏i,C i)=2^(8*c*e)+1 ∧ (∑i,d i)+8=8*c*e ∧
      (∀i,(C i:ℚ)=F i*(2:ℚ)^(d i)) ∧ (∀i,32/33≤F i ∧ F i≤1) ∧
      F 0=(1+1/(2:ℚ)^(8*c))/(257/256) ∧
      F 1=(1+1/(2:ℚ)^(8*c*e))/(1+1/(2:ℚ)^(8*c)) ∧
      257*C 0=2^(8*c)+1 := by
  let bump (n : ℕ) : ℚ := 1+1/(2:ℚ)^n
  let corr (b u : ℕ) := bump (b*u)/bump b
  obtain ⟨C0,h0⟩ := E11ThreeTowerData.extract_step 8 oc
  obtain ⟨C1,h1⟩ := E11ThreeTowerData.extract_step (8*c) oe
  have base : 257*C0=2^(8*c)+1 := by norm_num at h0; omega
  let C : Fin 2→ℕ := ![C0,C1]
  let d : Fin 2→ℕ := ![8*c-8,8*c*e-8*c]
  let F : Fin 2→ℚ := ![corr 8 c,corr (8*c) e]
  have le0 := E11ThreeTowerData.le_mul 8 hc
  have le1 := E11ThreeTowerData.le_mul (8*c) he
  refine ⟨C,d,F,?_,?_,?_,?_,?_,?_,base⟩
  · simp [C,Fin.prod_univ_two]
    norm_num at h0
    rw [h1,h0]
    ring
  · simp [d,Fin.sum_univ_two]
    omega
  · intro i
    fin_cases i
    · exact E11ThreeTowerData.step_scalar hc h0
    · exact E11ThreeTowerData.step_scalar he h1
  · intro i
    fin_cases i
    · exact E11ThreeTowerData.corr_bounds (b:=8) (by decide) hc
    · exact E11ThreeTowerData.corr_bounds (b:=8*c) (by omega) he
  · norm_num [F,corr,bump]
  · rfl

theorem two_charges {v t d : Fin 2→ℕ} {A F : Fin 2→ℚ}
    (charged : ∀i,1≤v i) (total : ∑i,v i=6) (degrees : (∑i,t i)+9=∑i,d i)
    (one : ∀i,1≤A i) (wide : ∀i,32/33≤F i)
    (eq : ∀i,A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i)) :
    (v 0=2 ∧ A 0*F 0=9/8 ∧ v 1=4 ∧ A 1*F 1=81/64) ∨
    (v 0=4 ∧ A 0*F 0=81/64 ∧ v 1=2 ∧ A 1*F 1=9/8) := by
  have ht : v 0+v 1=6 := by simpa [Fin.sum_univ_two] using total
  have hd : t 0+t 1+9=d 0+d 1 := by simpa [Fin.sum_univ_two] using degrees
  have v0 := charged 0
  have v1 := charged 1
  have c0 := degree_cap v0 (by omega) (one 0) (wide 0) (eq 0)
  have c1 := degree_cap v1 (by omega) (one 1) (wide 1) (eq 1)
  have table : ∀x y:Fin 7, 1≤x.val → 1≤y.val → x.val+y.val=6 →
      9≤3*x.val/2+3*y.val/2 → (x.val=2 ∧ y.val=4) ∨ (x.val=4 ∧ y.val=2) := by decide +kernel
  have which := table ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ v0 v1 ht (by change 9≤3*v 0/2+3*v 1/2; omega)
  change (v 0=2 ∧ v 1=4) ∨ (v 0=4 ∧ v 1=2) at which
  have rate (i : Fin 2) (den : ℕ) (di : d i=t i+den) :
      A i*F i=(3:ℚ)^(v i)/2^den := by
    have h := eq i
    rw [di,pow_add] at h
    apply (eq_div_iff (by positivity)).2
    apply mul_right_cancel₀ (show (2:ℚ)^(t i)≠0 by positivity)
    nlinarith only [h]
  rcases which with ⟨s0,s1⟩|⟨s0,s1⟩
  · left
    rw [s0] at c0; rw [s1] at c1
    norm_num at c0 c1
    exact ⟨s0,((rate 0 3 (by omega)).trans (by norm_num [s0])),s1,((rate 1 6 (by omega)).trans (by norm_num [s1]))⟩
  · right
    rw [s0] at c0; rw [s1] at c1
    norm_num at c0 c1
    exact ⟨s0,((rate 0 6 (by omega)).trans (by norm_num [s0])),s1,((rate 1 3 (by omega)).trans (by norm_num [s1]))⟩

theorem head_window {A F X : ℚ} (pos : 0≤A) (two : A≤2) (large : 2^52≤X)
    (corr : F=(1+1/X)/(257/256)) (rate : A*F=9/8) :
    2313/2048-1/(2:ℚ)^50≤A ∧ A≤2313/2048+1/(2:ℚ)^50 := by
  rw [corr] at rate
  have eq : A*(1+1/X)=2313/2048 := by linear_combination (257/256)*rate
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^52) large
  have iz : 0≤1/X := by positivity
  have small := mul_le_mul two inv iz (by norm_num : (0:ℚ)≤2)
  have lower : 0≤A*(1/X) := mul_nonneg pos iz
  constructor <;> nlinarith only [eq,small,lower]

theorem tail_window {A F X Y r : ℚ} (pos : 0≤A) (rpos : 0≤r) (rtwo : r≤2)
    (large : 2^52≤X) (xy : X≤Y) (corr : F=(1+1/Y)/(1+1/X)) (rate : A*F=r) :
    r-1/(2:ℚ)^50≤A ∧ A≤r+1/(2:ℚ)^50 := by
  have xp : 0<X := by linarith
  have yp : 0<Y := xp.trans_le xy
  have bp : 0<1+1/X := by positivity
  have cp : 0<1+1/Y := by positivity
  rw [corr,←mul_div_assoc] at rate
  have eq := (div_eq_iff bp.ne').mp rate
  have ix := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^52) large
  have iy := one_div_le_one_div_of_le xp xy
  have lo : r≤A := by
    apply (le_of_mul_le_mul_right _ cp : _)
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by linarith) rpos
  have hi : A≤r*(1+1/X) := by
    rw [←eq]
    exact le_mul_of_one_le_right pos (by linarith [show 0≤1/Y by positivity])
  have small := mul_le_mul rtwo ix (show 0≤1/X by positivity) (by norm_num : (0:ℚ)≤2)
  constructor <;> nlinarith only [lo,hi,small]
end E11Even19

namespace E11Even19
open Finset GeometricForest

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
theorem proper_head (tests : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1) {a c e r : ℕ} {Q : Finset ℕ}
    (power : a=8*c*e) (oc : Odd c) (oe : Odd e) (hc : 7≤c) (he : 2≤e)
    (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (outside : Disjoint Q ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ))
    (five : 5∈Q) (nineteen : 19∈Q)
    (E : (2^a+1)*2^18*(∏q∈Q,(q+1))=2^(a+1)*(3^6*257)*(∏q∈Q,q))
    (rin : r∈Q) (root : r∣2^a+1)
    (anchor : ∀T : Finset ℕ,5∈T → (∀q∈Q,∀p∈Q,q∣p+1 → (q∈T ↔ p∈T)) → r∈T) :
    2^(8*c+1)-1∈Q ∧ r∣2^(8*c)+1 := by
  classical
  obtain ⟨C,d,F,source,degree,approx,wide,firstF,secondF,head⟩ := two_layers oc oe (by omega) he
  rw [←power] at source degree
  let S := ∏i,C i
  have source' : 257*S=2^a+1 := source
  have hS : 0<S := by
    apply Nat.pos_of_ne_zero
    intro eq
    have hp : 0<2^a+1 := by positivity
    rw [←source',eq,mul_zero] at hp
    exact Nat.lt_irrefl 0 hp
  have stripped : S*262144*(∏q∈Q,(q+1))=2^(a+1)*729*(∏q∈Q,q) := by
    rw [←source'] at E
    norm_num at E
    nlinarith only [E]
  obtain ⟨T,sub,part,roots,fac,closed,unique,edge,square,_⟩:=GeometricForest.grouped hS hQ stripped C rfl
  let X (i : Fin 2) := C i * ∏q∈T i,(q+1)
  let t (i : Fin 2) := (X i).factorization 2
  let v (i : Fin 2) := (X i).factorization 3
  let A (i : Fin 2) : ℚ := ∏q∈T i,(1+1/(q:ℚ))
  have cpos (i : Fin 2) : 0<C i := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem C (mem_univ i)) hS
  have xpos (i : Fin 2) : 0<X i := Nat.mul_pos (cpos i) (prod_pos fun q _ => by omega)
  have ef : 1*(∏i,X i)*262144=2^(a+1)*729*(∏q∈Q,q) := by
    have hcprod : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,Finset.prod_mul_distrib,GeometricForest.split_product sub part]
    rw [one_mul,hcprod,←stripped]
    dsimp only [S]
    ring
  obtain ⟨sum2,sumv⟩:=GeometricForest.budgets hQ X xpos ef
  have sumd : (∑i,t i)+9=∑i,d i := by dsimp only [t]; omega
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have hA (i : Fin 2) : 1≤A i := Finset.one_le_prod (fun q _ => one q)
  have whole : (∏q∈Q,(1+1/(q:ℚ)))<2 := by
    rw [GeometricForest.abundance (fun q hq=>(hQ q hq).1)]
    have denominator : 0<∏q∈Q,q := prod_pos (fun q hq=>(hQ q hq).1.pos)
    apply (div_lt_iff₀ (by exact_mod_cast denominator)).2
    suffices h : (∏q∈Q,(q+1))<2*(∏q∈Q,q) by exact_mod_cast h
    by_contra! h
    have small : 2^(a+1)*(3^6*257)<(2^a+1)*2^18*2 := by rw [pow_succ 2 a]; omega
    have hi := Nat.mul_lt_mul_of_pos_right small denominator
    have lo := Nat.mul_le_mul_left ((2^a+1)*2^18) h
    rw [E] at lo
    nlinarith only [hi,lo]
  have upper (i : Fin 2) : A i<2 :=
    (prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ=>1+1/(q:ℚ)) (sub i)
      (fun q _=>by positivity) (fun q _ _=>one q)).trans_lt whole
  have raw (i : Fin 2) : A i*(C i:ℚ)=3^(v i)*(2:ℚ)^(t i) := by
    have hp : 0<∏q∈T i,q := prod_pos (fun q hq=>(hQ q (sub i hq)).1.pos)
    have hcast : (C i:ℚ)*((∏q∈T i,(q+1):ℕ):ℚ)=
        (2:ℚ)^(t i)*3^(v i)*((∏q∈T i,q:ℕ):ℚ) := by exact_mod_cast fac i
    change (∏q∈T i,(1+1/(q:ℚ)))*(C i:ℚ)=_
    rw [GeometricForest.abundance (fun q hq=>(hQ q (sub i hq)).1)]
    field_simp
    nlinarith only [hcast]
  have value (i : Fin 2) : A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i) := by
    rw [mul_assoc,←approx i,raw i]
  have cost (i : Fin 2) : (∑p∈T i,(p+1).factorization 3)≤v i := by
    change _≤(C i*(∏p∈T i,(p+1))).factorization 3
    rw [Nat.factorization_mul (cpos i).ne' (Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)),
      Finsupp.add_apply,Nat.factorization_prod_apply (fun p _=>by omega)]
    omega
  have same (i : Fin 2) : (∏p∈T i,((p:ℚ)+1)/p)=A i := by
    apply Finset.prod_congr rfl
    intro p hp
    have ppos : 0<(p:ℚ) := by exact_mod_cast (hQ p (sub i hp)).1.pos
    field_simp
  let window (z y : ℚ) := z-1/(2:ℚ)^50≤y ∧ y≤z+1/(2:ℚ)^50
  have certified (i : Fin 2) :
      (v i≤2 → window (9/8) (A i) → 5∉T i → False) ∧
      (v i≤2 → window (2313/2048) (A i) → 5∉T i → 8191∈T i) ∧
      (v i≤4 → window (81/64) (A i) → 5∈T i → 19∈T i → 8191∈T i) := by
    have h:=tests (T i) (fun p hp => hQ p (sub i hp)) (outside.mono_left (sub i)) (closed i)
      (fun q hq p hp u hu => unique q (sub i hq) p (sub i hp) u (sub i hu))
      (fun p hp => square p (sub i hp))
    dsimp only at h
    rw [same i] at h
    exact ⟨fun w => h.1 ((cost i).trans w),fun w=>h.2.1 ((cost i).trans w),fun w=>h.2.2 ((cost i).trans w)⟩
  have ea : Even 8 := by decide
  have blocked_charge (i : Fin 2) {b u : ℕ} (eb : Even b) (hb : 3≤b) (hu : 2≤u)
      (miss : 2^(b+1)-1∉T i) (ratio : 1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) : 1≤v i := by
    by_contra! zero
    have clear : ∀p∈T i,∀q,q.Prime → q≠2 → q∣p+1 → q∈T i := by
      intro p hp q qp q2 hd
      by_cases q3 : q=3
      · subst q
        have dx : 3∣X i := (hd.trans (dvd_prod_of_mem (fun p:ℕ=>p+1) hp)).mul_left (C i)
        have pos : 1≤v i := Nat.prime_three.factorization_pos_of_dvd (xpos i).ne' dx
        omega
      · exact closed i p hp q qp q2 q3 hd
    have obs : A i≠1/F i := by
      rw [ratio]
      exact EvenMersenneTail.no_zero_forest eb hb hu (T i) miss
        (fun q h=>⟨(hQ q (sub i h)).1,(hQ q (sub i h)).2.1⟩) clear
        (fun q h p hp z hz => unique q (sub i h) p (sub i hp) z (sub i hz))
    exact (not_le_of_gt zero) (FourGeometricBlocks.positive_charge (hA i) (upper i)
      (by linarith [(wide i).1]) (wide i).2 (value i) obs)
  have first : 1≤v 0 := by
    apply blocked_charge 0 ea (by decide : 3≤8) (show 2≤c by omega)
    · intro h
      exact (by decide : ¬Nat.Prime (2^(8+1)-1)) (hQ _ (sub 0 h)).1
    · rw [firstF,pow_mul (2:ℚ) 8 c]
      norm_num
  have lastRatio : 1/F 1=(1+1/(2:ℚ)^(8*c))/(1+1/((2:ℚ)^(8*c))^e) := by
    rw [secondF,pow_mul]
    simp
  have size : (2:ℚ)^52≤2^(8*c) := pow_le_pow_right₀ (by norm_num) (by omega)
  have grow : (2:ℚ)^(8*c)≤2^(8*c*e) :=
    pow_le_pow_right₀ (by norm_num) (E11ThreeTowerData.le_mul (8*c) he)
  have away_five (i : Fin 2) (small : A i<6/5) : 5∉T i := by
    intro mem
    have sin : ({5}:Finset ℕ)⊆T i := by simpa using mem
    have big:=Finset.prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ=>1+1/(q:ℚ)) sin
      (fun q _=>by positivity) (fun q _ _=>one q)
    norm_num at big
    exact (not_lt_of_ge big) (by simpa only [A,one_div] using small)
  have emptyTail : v 1=0 := by
    by_contra! positive
    have both (i : Fin 2) : 1≤v i := by
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact first
      · omega
    rcases two_charges both sumv sumd hA (fun i => (wide i).1) value with ⟨v0,b,v1,z⟩|⟨_,_,v1,z⟩
    · have wb := head_window (by linarith [hA 0]) (upper 0).le size firstF b
      have wt := tail_window (by linarith [hA 1]) (by norm_num : (0:ℚ)≤81/64)
        (by norm_num : (81/64:ℚ)≤2) size grow secondF z
      have no5 := away_five 0 (by linarith [wb.2])
      obtain ⟨j,member,_⟩ := part 5 five
      have noZero : j≠0 := fun e => no5 (e ▸ member)
      have oneIndex : j=1 := by omega
      have f1 : 5∈T 1 := oneIndex ▸ member
      have n1 := (edge 1 5 five 19 nineteen (by decide)).mp f1
      have left := (certified 0).2.1 v0.le wb no5
      have right := (certified 1).2.2 v1.le wt f1 n1
      have impossible : (0:Fin 2)=1 := (part 8191 (sub 0 left)).unique left right
      omega
    · have wt := tail_window (by linarith [hA 1]) (by norm_num : (0:ℚ)≤9/8)
        (by norm_num : (9/8:ℚ)≤2) size grow secondF z
      exact (certified 1).1 v1.le wt (away_five 1 (by linarith [wt.2]))
  have required : 2^(8*c+1)-1∈T 1 := by
    by_contra absent
    have positive := blocked_charge 1 (ea.mul_right c) (by omega) he absent lastRatio
    omega
  have h5n : 5∉T 1 := by
    intro got
    have dx : 3∣X 1 :=
      ((by decide : 3∣5+1).trans (dvd_prod_of_mem (fun p:ℕ=>p+1) got)).mul_left (C 1)
    have add : 1≤v 1 := Nat.prime_three.factorization_pos_of_dvd (xpos 1).ne' dx
    omega
  obtain ⟨k,member,_⟩ := part 5 five
  have noOne : k≠1 := fun e => h5n (e ▸ member)
  have k0 : k=0 := by omega
  have r0 := anchor (T 0) (k0 ▸ member) (edge 0)
  have r257 : r≠257 := by
    intro h
    rw [h] at rin
    exact disjoint_left.mp outside rin (by decide)
  have rs : r∣S := by
    rw [←source'] at root
    rcases (hQ r rin).1.dvd_mul.mp root with h|h
    · exact False.elim (r257 ((Nat.prime_dvd_prime_iff_eq (hQ r rin).1 (by norm_num : Nat.Prime 257)).mp h))
    · exact h
  have rc := (roots 0 r rin rs).mp r0
  refine ⟨sub 1 required,?_⟩
  rw [←head]
  exact rc.mul_left _
end E11Even19

namespace E11Even19
open Finset

/-- The same binary-source prime lies above five in every successor-closed coloring. -/
theorem anchored_root {Q : Finset ℕ} {S : ℕ} (five : 5∈Q)
    (up : ∀q∈Q,q∣S ∨ ∃r∈Q,q∣r+1 ∧ q<r) :
    ∃r∈Q,r∣S ∧ ∀T : Finset ℕ, 5∈T →
      (∀q∈Q,∀p∈Q,q∣p+1 → (q∈T ↔ p∈T)) → r∈T := by
  classical
  let edge (r q : ℕ) := r∈Q ∧ q∈Q ∧ q∣r+1
  let Z := Q.filter (fun r => Relation.ReflTransGen edge r 5)
  have zz : 5∈Z := mem_filter.mpr ⟨five,Relation.ReflTransGen.refl⟩
  have ne : Z.Nonempty := ⟨5,zz⟩
  let r := Z.max' ne
  obtain ⟨rin,path⟩ := mem_filter.mp (Z.max'_mem ne)
  change Relation.ReflTransGen edge r 5 at path
  have source : r∣S := by
    rcases up r rin with h|⟨s,hs,div,greater⟩
    · exact h
    · have sz : s∈Z := mem_filter.mpr ⟨hs,path.head ⟨hs,rin,div⟩⟩
      exact False.elim ((not_lt_of_ge (Z.le_max' s sz)) greater)
  refine ⟨r,rin,source,?_⟩
  intro T has sides
  have lift {p q : ℕ} (h : Relation.ReflTransGen edge p q) : q∈T → p∈T := by
    induction h with
    | refl => exact id
    | tail earlier step ih => exact fun x=>ih ((sides _ step.2.1 _ step.1 step.2.2).mp x)
  exact lift path has

/-- An ordinary prime shared by two distinct prime-indexed heads would have to be 257. -/
theorem no_common_head {r p q : ℕ} (pr : r.Prime) (r257 : r≠257)
    (pp : p.Prime) (pq : q.Prime) (op : Odd p) (different : p≠q)
    (hp : r∣2^(8*p)+1) (hq : r∣2^(8*q)+1) : False := by
  let x : ZMod r := (2:ZMod r)^8
  have oneRoot (k : ℕ) (div : r∣2^(8*k)+1) : x^k=-1 := by
    have zero := (ZMod.natCast_eq_zero_iff (2^(8*k)+1) r).mpr div
    push_cast at zero
    rw [pow_mul] at zero
    change x^k+1=0 at zero
    linear_combination zero
  have pRoot := oneRoot p hp
  have qRoot := oneRoot q hq
  have squareRoot (k : ℕ) (h : x^k=-1) : (x^2)^k=1 := by
    rw [←pow_mul,Nat.mul_comm 2 k,pow_mul,h]
    norm_num
  have opd := orderOf_dvd_of_pow_eq_one (squareRoot p pRoot)
  have oqd := orderOf_dvd_of_pow_eq_one (squareRoot q qRoot)
  have cop : p.Coprime q := pp.coprime_iff_not_dvd.mpr (fun h => different ((Nat.prime_dvd_prime_iff_eq pp pq).mp h))
  have gr := Nat.dvd_gcd opd oqd
  rw [cop.gcd_eq_one] at gr
  have squ : x^2=1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one gr)
  obtain ⟨j,jp⟩ := op
  have xp : x^p=x := by rw [jp,pow_add,pow_mul,squ,one_pow,pow_one,one_mul]
  rw [xp] at pRoot
  have zero : (257:ZMod r)=0 := by
    have constant : (257:ZMod r)=(2:ZMod r)^8+1 := by norm_num
    rw [constant]
    change x+1=0
    rw [pRoot]
    simp
  exact r257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp
    ((ZMod.natCast_eq_zero_iff 257 r).mp zero))
end E11Even19

namespace E11Even19
open Finset

private theorem mersenne_residue {c : ℕ} (large : 2≤c) (noThree : ¬3∣c)
    (candidate : (2^(8*c+1)-1).Prime) : c%3=2 := by
  have expPrime := (Nat.prime_of_pow_sub_one_prime (a:=2) (by omega : 8*c+1≠1) candidate).2
  have noFirst : c%3≠1 := by
    intro r
    have divides : 3∣8*c+1 := by omega
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three expPrime).mp divides
    omega
  omega

/-- Every proper prime divisor has the same first binary source. The residue
condition also excludes its third power, since its square is one modulo three. -/
theorem prime_or_square {m r : ℕ} (om : Odd m) (size : 2 ≤ m) (noThree : ¬ 3 ∣ m)
    (pr : r.Prime) (r257 : r≠257)
    (each : ∀c e : ℕ, 2≤c → 2≤e → m=c*e →
      (2^(8*c+1)-1).Prime ∧ r∣2^(8*c)+1) :
    m.Prime ∨ ∃p,p.Prime ∧ p%3=2 ∧ m=p^2 ∧ (2^(8*p+1)-1).Prime := by
  let p := m.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k,mk⟩ := Nat.minFac_dvd m
  change m=p*k at mk
  have kp : 1≤k := by
    by_contra! small
    have z : k=0 := by omega
    rw [z,mul_zero] at mk
    omega
  by_cases one : k=1
  · left
    simpa only [mk,one,mul_one] using pp
  have k2 : 2≤k := by omega
  have ep := each p k pp.two_le k2 mk
  have op : Odd p := (Nat.odd_mul.mp (mk ▸ om)).1
  have p3 : ¬3∣p := fun h=>noThree (h.trans ⟨k,mk⟩)
  have residue := mersenne_residue pp.two_le p3 ep.1
  let q := k.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨l,kl⟩ := Nat.minFac_dvd k
  change k=q*l at kl
  have lp : 1≤l := by
    by_contra! small
    have z : l=0 := by omega
    rw [z,mul_zero] at kl
    omega
  have pGrow : p≤p*l := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p lp
  have eqm : m=q*(p*l) := by rw [mk,kl]; ring
  have eq := each q (p*l) qp.two_le (pp.two_le.trans pGrow) eqm
  have same : p=q := by
    by_contra h
    exact no_common_head pr r257 pp qp op h ep.2 eq.2
  rw [←same] at kl
  have mpl : m=p^2*l := by rw [mk,kl]; ring
  have unit : l=1 := by
    by_contra ne
    have ptwo : 2≤p^2 := by nlinarith only [pp.two_le]
    have sr := (each (p^2) l ptwo (by omega) mpl).1
    have ps3 : ¬3∣p^2 := fun h=>p3 (Nat.prime_three.dvd_of_dvd_pow h)
    have bad := mersenne_residue ptwo ps3 sr
    rw [pow_two,Nat.mul_mod,residue] at bad
    contradiction
  exact Or.inr ⟨p,pp,residue,by simpa only [unit,mul_one] using mpl,ep.1⟩

end E11Even19

namespace E11Even19
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem even_shape (tests : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1) {a : ℕ} {Q : Finset ℕ}
    (modEight : a%16=8) (large : 262≤a) (block3 : a%48≠24) (block5 : a%80≠40)
    (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (outside : Disjoint Q ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ))
    (five : 5∈Q) (nineteen : 19∈Q)
    (E : (2^a+1)*2^18*(∏q∈Q,(q+1))=2^(a+1)*(3^6*257)*(∏q∈Q,q)) :
    (a/8).Prime ∨ ∃p,p.Prime ∧ p%3=2 ∧ a/8=p^2 ∧ 2^(8*p+1)-1∈Q := by
  let m:=a/8
  have ma : a=8*m := by dsimp [m]; omega
  have om : Odd m := ⟨a/16,by dsimp [m]; omega⟩
  have three : ¬ 3 ∣ m := by dsimp [m]; omega
  have nofive : ¬5∣m := by dsimp [m]; omega
  have up (q : ℕ) (hq : q∈Q) : q∣2^a+1 ∨ ∃p∈Q,q∣p+1 ∧ q<p := by
    have hd : q∣2^(a+1)*(3^6*257)*(∏p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h|h
    · rcases (hQ q hq).1.dvd_mul.mp h with h|h
      · exact Or.inl h
      · exact False.elim ((hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
          ((hQ q hq).1.dvd_of_dvd_pow h)))
    · obtain ⟨p,hp,div⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp h
      have grow:=two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ p hp).1 (hQ p hp).2.1 div
      have := (hQ q hq).1.two_le
      exact Or.inr ⟨p,hp,div,by omega⟩
  obtain ⟨r,rin,root,anchor⟩:=anchored_root five up
  have r257 : r≠257 := by
    intro h
    rw [h] at rin
    exact disjoint_left.mp outside rin (by decide)
  have each (c e : ℕ) (hc : 2≤c) (he : 2≤e) (eq : m=c*e) :
      2^(8*c+1)-1∈Q ∧ r∣2^(8*c)+1 := by
    obtain ⟨oc,oe⟩ := Nat.odd_mul.mp (eq ▸ om)
    have cne3 : c≠3 := by
      intro h
      exact three ⟨e,by simpa only [h] using eq⟩
    have cne5 : c≠5 := by
      intro h
      exact nofive ⟨e,by simpa only [h] using eq⟩
    have dim := Nat.odd_iff.mp oc
    have c7 : 7≤c := by omega
    have form : a=8*c*e := by rw [ma,eq]; ring
    exact proper_head tests form oc oe c7 he hQ outside five nineteen E rin root anchor
  have cases:=prime_or_square om (show 2 ≤ m by dsimp [m];omega) three (hQ r rin).1 r257
    (fun c e hc he eq => ⟨(hQ _ (each c e hc he eq).1).1,(each c e hc he eq).2⟩)
  rcases cases with prime|⟨p,pp,rp,form,_⟩
  · exact Or.inl prime
  · have div : m=p*p := by simpa only [pow_two] using form
    exact Or.inr ⟨p,pp,rp,form,(each p p pp.two_le pp.two_le div).1⟩

end E11Even19

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2.H2 := by
  rintro tests ⟨B,atPrime⟩ ⟨C,atSquare⟩
  refine ⟨max B C,?_⟩
  intro a Q modEight large sieve shape reserved E budget five nineteen twentyThree
  have hQ (p : ℕ) (hp : p∈Q) : p.Prime ∧ p≠2 ∧ p≠3 := by
    obtain ⟨pr,nt,m⟩ := shape p hp
    exact ⟨pr,nt,fun eq => m (eq ▸ by simp)⟩
  have out : Disjoint Q ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro p hp bad
    apply (shape p hp).2.2
    rwa [show insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ)=
      ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) by decide]
  have res:=E11Even19.even_shape tests modEight large
    (sieve 24 (by decide) (by decide) (by decide))
    (sieve 40 (by decide) (by decide) (by decide)) hQ out five nineteen E
  rcases res with prime|square
  · exact (atPrime a Q modEight large sieve shape reserved E budget five nineteen twentyThree prime).trans (le_max_left B C)
  · exact (atSquare a Q modEight large sieve shape reserved E budget five nineteen twentyThree square).trans (le_max_right B C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R1
