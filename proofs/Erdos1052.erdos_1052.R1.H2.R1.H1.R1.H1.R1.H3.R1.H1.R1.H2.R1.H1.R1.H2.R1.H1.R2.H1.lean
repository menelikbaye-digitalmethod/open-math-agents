import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-! Geometric tower charges for arbitrary fixed ternary cores. The source grouping,
Mersenne tail and scalar obstruction are adapted from VestigeClub PR 46557. -/
namespace X2ForestSource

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

end X2ForestSource

namespace X2ForestTail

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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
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

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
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

end X2ForestTail

open scoped BigOperators

namespace X2ForestScalar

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

end X2ForestScalar

namespace X2ForestTower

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

end X2ForestTower

namespace X2Forest
open Finset X2ForestSource X2ForestTower
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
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


private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


private theorem geometric_charge {b u c t v : ℕ} {T : Finset ℕ}
    (hb : Odd b) (big : 5≤b) (hu : 2≤u) (shape : 2^(b*u)+1=(2^b+1)*c)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (closed : ∀ p∈T, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀ q∈T, ∀ p∈T, ∀ r∈T, q∣p+1 → q∣r+1 → p=r)
    (value : c*(∏p∈T,(p+1))=2^t*3^v*(∏p∈T,p))
    (small : (∏p∈T,(1+1/(p:ℚ)))<2) : 0<v := by
  classical
  let A : ℚ := ∏p∈T,(1+1/(p:ℚ))
  let F : ℚ := (1+1/(2:ℚ)^(b*u))/(1+1/(2:ℚ)^b)
  have raw : A*(c:ℚ) = 3^v*(2:ℚ)^t := by
    have h : (c:ℚ)*((∏p∈T,(p+1) : ℕ):ℚ)=(2:ℚ)^t * 3^v * ((∏p∈T,p : ℕ):ℚ) := by exact_mod_cast value
    have hp : (0:ℚ)<((∏p∈T,p : ℕ):ℚ) := by exact_mod_cast (prod_pos (fun q hq => (entries q hq).1.pos))
    change (∏p∈T,(1+1/(p:ℚ)))*(c:ℚ)=_
    rw [abundance (fun q hq => (entries q hq).1)]
    field_simp
    nlinarith only [h]
  by_contra! zero
  have hz : v=0 := by omega
  have cls : ∀ p∈T, ∀ q, q.Prime → q≠2 → q∣p+1 → q∈T := by
    intro p h q pq nq d
    by_cases q3 : q=3
    · subst q
      have dv := (d.trans (dvd_prod_of_mem (fun z : ℕ => z+1) h)).mul_left c
      rw [value,hz,pow_zero,mul_one] at dv
      rcases Nat.prime_three.dvd_mul.mp dv with dv|dv
      · exact False.elim ((by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow dv))
      · obtain ⟨z,hz',dz⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp dv
        exact False.elim ((entries z hz').2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (entries z hz').1).mp dz).symm)
    · exact closed p h q pq nq q3 d
  have obs : A≠1/F := by
    rw [show 1/F=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) from reciprocal b u]
    exact X2ForestTail.no_zero_forest hb (by omega) hu T
      (fun q h => ⟨(entries q h).1,(entries q h).2.1⟩) cls unique
  have lower : 1≤A := one_le_prod (fun q _ => le_add_of_nonneg_right (by positivity))
  have cf : (32/33:ℚ)≤F ∧ F≤1 := corr_bounds big hu
  have eq : A*F*(2:ℚ)^(b*u-b)=3^v*2^t := by
    rw [mul_assoc,←show (c:ℚ)=F*2^(b*u-b) from step_scalar hu shape,raw]
  exact (not_lt_of_ge zero) (X2ForestScalar.positive_charge lower small (by linarith [cf.1]) cf.2 eq obs)

private theorem full_small {a e : ℕ} {Q : Finset ℕ} (entries : ∀ p∈Q, p.Prime)
    (E : (2^a+1)*(1+3^e)*(∏q∈Q,(q+1))=2^(a+1)*3^e*(∏q∈Q,q)) :
    (∏p∈Q,(1+1/(p:ℚ)))<2 := by
  rw [abundance entries]
  have hp : (0:ℚ)<((∏p∈Q,p : ℕ):ℚ) := by exact_mod_cast (prod_pos (fun q h => (entries q h).pos))
  apply (div_lt_iff₀ hp).mpr
  have h : ((2:ℚ)^a+1)*(1+3^e)*((∏q∈Q,(q+1) : ℕ):ℚ)=2^(a+1)*3^e*((∏q∈Q,q : ℕ):ℚ) := by exact_mod_cast E
  rw [pow_succ] at h
  have pos : (0:ℚ)<((∏q∈Q,(q+1) : ℕ):ℚ) := by exact_mod_cast (prod_pos (fun (q:ℕ) _ => Nat.succ_pos q))
  have denom : 0<(2:ℚ)^a*3^e := by positivity
  apply lt_of_mul_lt_mul_left (a:=(2:ℚ)^a*3^e)
  · nlinarith only [h, pos, mul_pos (show 0<(2:ℚ)^a by positivity) pos, mul_pos (show 0<(3:ℚ)^e by positivity) pos]
  · positivity

set_option maxHeartbeats 1200000 in
theorem tower_budget {a e : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*(1+3^e)*(∏ q∈Q,(q+1))=2^(a+1)*3^e*(∏ q∈Q,q))
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι→ℕ)
    (src : (∏ i∈I,C i) ∣ 2^a+1)
    (geom : ∀ i∈I, ∃ b u : ℕ, Odd b ∧ 5≤b ∧ 2≤u ∧ 2^(b*u)+1=(2^b+1)*C i) :
    I.card ≤ e := by
  classical
  have pair (q : ℕ) (hq : q∈Q) := And.intro (hQ q hq).1 (hQ q hq).2.1
  have kernel : ∀ q : ℕ, q.Prime → q∣3^e → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,uni,sep,sq,_,_,_⟩ := facts pair kernel E
  have unique (q : ℕ) (hq : q∈Q) := uni q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have separ (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have divis (i : ι) (hi : i∈I) := (dvd_prod_of_mem C hi).trans src
  have groups (i : ι) (hi : i∈I) := component_set (P:=Q) (D:=1) (divis i hi) unique separ
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose! T sub roots edge _ inc using groups
  let X (i : ι) := C i * ∏ p∈T i,(p+1)
  have dis : ∀ i∈I,∀ j∈I,i≠j → Disjoint (T i) (T j) := by
    intro i hi j hj ne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra bad
    let U := T i ∩ T j
    have non : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr bad
    let q := U.max' non
    obtain ⟨qi,qj⟩ := mem_inter.mp (U.max'_mem non)
    have hq := sub i hi qi
    rcases inc i hi q qi with d|⟨p,pi,dp⟩
    · have s := d.trans (divis i hi)
      have dj := (roots j hj q hq s).mp qj
      have both : ({i,j}:Finset ι) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
      have dv := prod_dvd_prod_of_subset {i,j} I C both
      rw [prod_pair ne] at dv
      exact sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2) ((mul_dvd_mul d dj).trans (dv.trans src))
    · have hp := sub i hi pi
      have pj := (edge j hj q hq p hp dp).mp qj
      have ple := U.le_max' p (mem_inter.mpr ⟨pi,pj⟩)
      have ge := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ p hp).1 (hQ p hp).2.1 dp
      have := (hQ q hq).1.two_le
      change p≤q at ple
      omega
  have unite : I.biUnion T ⊆ Q := by intro p hp; obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hp; exact sub i hi ht
  let G := (2^a+1)*(1+3^e)*(∏ p∈Q,(p+1))
  have all : (∏ i∈I,X i) ∣ G := by
    simp only [X,prod_mul_distrib]
    rw [←prod_biUnion (fun i hi j hj ne => dis i hi j hj ne)]
    exact mul_dvd_mul (src.trans (dvd_mul_right ..)) (prod_dvd_prod_of_subset _ _ _ unite)
  have Gpos : 0<G := by dsimp [G]; positivity
  have prodpos := Nat.pos_of_dvd_of_pos all Gpos
  have xpos (i : ι) (hi : i∈I) := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem X hi) prodpos
  have one (i : ι) (hi : i∈I) : 1≤(X i).factorization 3 := by
    have subX := (dvd_prod_of_mem X hi).trans all
    have EQ := component_factor_all (xpos i hi).ne' (fun q hq => hQ q (sub i hi hq))
      (fun q pr h2 h3 => component_primes (divis i hi) (sub i hi)
        (fun s ps t2 t3 => root s ps t2 (off t3))
        (fun s ps t2 t3 => child s ps t2 (off t3))
        (roots i hi) (edge i hi) (inc i hi) pr h2 h3)
      (fun q hq hd => S_sq pair kernel E (hQ q (sub i hi hq)).1 (hQ q (sub i hi hq)).2.1
        (off (hQ q (sub i hi hq)).2.2) ((show q*q∣X i by simpa [pow_two] using hd).trans subX))
    obtain ⟨b,u,ob,big,hu,eq⟩ := geom i hi
    refine geometric_charge ob big hu eq (fun q hq => hQ q (sub i hi hq)) ?_ ?_ EQ ?_
    · intro p hp q pr h2 h3 d
      have hq := child q pr h2 (off h3) p (sub i hi hp) d
      exact (edge i hi q hq p (sub i hi hp) d).mpr hp
    · exact fun q hq p hp r hr => unique q (sub i hi hq) p (sub i hi hp) r (sub i hi hr)
    · apply lt_of_le_of_lt _ (full_small (fun q hq => (hQ q hq).1) E)
      exact prod_le_prod_of_subset_of_one_le (sub i hi) (fun _ _ => by positivity)
        (fun q _ _ => le_add_of_nonneg_right (by positivity))
  have hval := (Nat.factorization_le_iff_dvd prodpos.ne' Gpos.ne').mpr all 3
  have total : G.factorization 3=e := by
    have pq : ¬3∣∏q∈Q,q := by
      intro h
      obtain ⟨q,hq,hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
      exact (hQ q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp hd).symm
    change ((2^a+1)*(1+3^e)*(∏q∈Q,(q+1))).factorization 3=e
    rw [E,Nat.factorization_mul (by positivity) (prod_pos (fun q h => (hQ q h).1.pos)).ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd pq,add_zero,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun d => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d)),
      zero_add,Nat.Prime.factorization_pow Nat.prime_three,Finsupp.single_eq_same]
  rw [Nat.factorization_prod_apply (fun i hi => (xpos i hi).ne'),total] at hval
  exact (by simpa using (sum_le_sum one) : I.card ≤ ∑i∈I,(X i).factorization 3).trans hval
end X2Forest

namespace X2Forest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem power_tower {a p k e : ℕ} (odd : Odd a) (po : Odd p) (five : 5≤p)
    (div : p^k∣a) {Q : Finset ℕ} (hq : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*(1+3^e)*(∏q∈Q,(q+1))=2^(a+1)*3^e*(∏q∈Q,q)) : k≤e+1 := by
  cases k with
  | zero => omega
  | succ k =>
    let b (i : ℕ) := p^(i+1)
    have step (i : ℕ) := X2ForestTower.extract_step (b i) po
    choose C hc using step
    have tel (j : ℕ) : (2^p+1)*(∏ i∈range j,C i)=2^(b j)+1 := by
      induction j with
      | zero => simp [b]
      | succ j ih =>
        rw [prod_range_succ,←mul_assoc,ih,←hc j,show b (j+1)=b j*p from pow_succ ..]
    have prod : (∏ i∈range k,C i) ∣ 2^a+1 := by
      obtain ⟨w,hw⟩ := div
      have ow := (Nat.odd_mul.mp (hw ▸ odd)).2
      have dvd : 2^(b k)+1 ∣ 2^a+1 := by
        have h := Odd.nat_add_dvd_pow_add_pow (2^(b k)) 1 ow
        simpa only [one_pow,←pow_mul,show b k*w=a from hw.symm] using h
      apply dvd_trans _ dvd
      rw [←tel k]
      exact dvd_mul_left .. 
    have bound := tower_budget hq E (range k) C prod (fun i _ =>
      ⟨b i,p,po.pow,five.trans (Nat.le_self_pow (by omega) p),by omega,hc i⟩)
    simpa using Nat.add_le_add_right bound 1

theorem unitary_cap {n p : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3)
    (odd : Odd (padicValNat 2 n)) (pp : p.Prime) (five : 5≤p) :
    (padicValNat 2 n).factorization p ≤ n.factorization 3+1 := by
  have hz := (only3 3).mpr rfl
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,((dvd_pow_self 3 (by decide : 2≠0)).trans hz.2.2),up.2.ne'⟩
  have simple (q : ℕ) (hq : q∈n.primeFactors) (ne : q≠2) (off : q≠3) :
      n.factorization q=1 := by
    have pr := Nat.prime_of_mem_primeFactors hq
    have pos := pr.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    by_contra bad
    exact off ((only3 q).mp ⟨pr,ne,(pr.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩)
  obtain ⟨pr,E⟩ := kernel_balance_one up h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact power_tower odd (pp.odd_of_ne_two (by omega)) five (Nat.ordProj_dvd ..)
    (fun q h => ⟨(pr q h).1,(pr q h).2,fun he => (mem_filter.mp h).2 (mem_singleton.mpr he)⟩) E
end X2Forest

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro n up only3 odd p pp five
  exact X2Forest.unitary_cap up only3 odd pp five
