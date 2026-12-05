import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1
-- Credit: @Stackcalw
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →     n.factorization 3 = 5 → padicValNat 2 n % 2^21 = 2^20 →     7 ∣ n → 13 ∣ n → (∃ q, q.Prime ∧ q ∣ n ∧ 13 ∣ q+1 ∧ 103 ≤ q) →     padicValNat 2 n ≤ A
--
-- This step follows from Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1,
-- already proved by @VestigeClub (proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.lean, PR 44043).
-- Everything before the final theorem is that proof (credit @VestigeClub and the sources it names),
-- copied with its last theorem renamed OMAParent.parentSolution; only the final theorem is new.

-- Parent proof credit: @VestigeClub

/-!
# The binary exponent at level 20

Write the exponent as 2^20 times an odd multiplier. If the multiplier
exceeds one, partition the ordinary primes according to the base factor and
the geometric quotient of the binary source. A ternary donor in the quotient
would divide the five available factors of three between two components.
The abundance estimates and the finite terminal-prime exclusions below
rule out each positive allocation. The quotient therefore has no ternary
donor. The terminal-prime estimate forces the Mersenne number with exponent
2^20+1 to be prime. Its exponent has the proper divisor 17.

The unitary-divisor identity, uniqueness of ordinary parents, and forest
bounds are imported from the preceding reduction.
-/

namespace BinarySourceComponent

open Finset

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

namespace EvenLayer

open Finset BinarySourceComponent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self)

theorem factor_zero {X : ℕ} {T : Finset ℕ} (nz : X≠0) (no3 : ¬3∣X)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) : X=2^(X.factorization 2)*∏ q∈T,q := by
  classical
  have sub : X.primeFactors ⊆ insert 2 T := by
    intro p hp
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases eq : p=2
    · simp [eq]
    · exact mem_insert_of_mem ((support p pr eq (fun e => no3 (e ▸ div))).mp div)
  have ext := Finset.prod_subset (f:=fun p : ℕ => p^X.factorization p) sub (by
    intro p hp absent
    have pr : p.Prime := by
      rcases mem_insert.mp hp with h | h
      · simpa [h] using Nat.prime_two
      · exact (entries _ h).1
    have nd : ¬p∣X := fun hd => absent (Nat.mem_primeFactors.mpr ⟨pr,hd,nz⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nd,pow_zero])
  have small (p : ℕ) (hp : p∈T) : X.factorization p=1 := by
    obtain ⟨pr,n2,n3⟩ := entries _ hp
    have hpos := pr.factorization_pos_of_dvd nz ((support p pr n2 n3).mpr hp)
    have lim : ¬2≤X.factorization p := fun hl => simple p hp ((pr.pow_dvd_iff_le_factorization nz).mpr hl)
    omega
  have no2 : 2∉T := fun h => (entries 2 h).2.1 rfl
  have core : (∏ q∈T,q^X.factorization q)=∏ q∈T,q :=
    prod_congr rfl fun q hq => by rw [small q hq,pow_one]
  rw [prod_primeFactors_pow_self nz,prod_insert no2,core] at ext
  exact ext

/-- The ordinary primes descending from a 3-free source divisor. If none of
their successors supplies a factor of three, the component has pure dyadic balance. -/
theorem component {a C : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏ p∈P,(p+1))=2^(a+1)*243*(∏ p∈P,p))
    (cs : C∣2^a+1) (c3 : ¬3∣C) :
    ∃ T : Finset ℕ, T⊆P ∧
      (∀ q∈P, q∣2^a+1 → (q∈T ↔ q∣C)) ∧
      (∀ q∈P, ∀ r∈P, q∣r+1 → (q∈T ↔ r∈T)) ∧
      (∀ p∈T, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) ∧
      (∀ q∈T, ∀ p∈T, ∀ r∈T, q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈T, p∣C ∨ ∃ r∈T, p∣r+1) ∧
      ((∀ p∈T, ¬3∣p+1) → ∃ t, C*(∏ p∈T,(p+1))=2^t*(∏ p∈T,p)) := by
  classical
  have p2 : ∀ p∈P, p.Prime ∧ p≠2 := fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩
  have K : ∀ q : ℕ, q.Prime → q∣243 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  have off {q : ℕ} (hn : q≠3) : q∉({3}:Finset ℕ) := by simpa using hn
  obtain ⟨child,root,unique,sep,_,_,_,reserv⟩ := facts p2 K E
  have noD (q : ℕ) (hq : q∈P) : ¬q∣256 := by
    intro hd
    have d := (hP q hq).1.dvd_of_dvd_pow (show q∣2^8 from hd)
    exact (hP q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hP q hq).1 Nat.prime_two).mp d)
  obtain ⟨T,sub,roots,edges,_,incoming⟩ := component_set (D:=256) cs
    (fun q hq => unique q (hP q hq).1 (hP q hq).2.1 (off (hP q hq).2.2))
    (fun q hq => sep q (hP q hq).1 (hP q hq).2.1 (off (hP q hq).2.2))
    (fun q hq hd => False.elim (noD q hq hd))
    (fun q hq hd => False.elim (noD q hq hd))
  refine ⟨T,sub,roots,edges,?_,?_,incoming,?_⟩
  · intro p hp q pr n2 n3 div
    exact (edges q (child q pr n2 (off n3) p (sub hp) div) p (sub hp) div).mpr hp
  · intro q hq p hp r hr
    exact unique q (hP q (sub hq)).1 (hP q (sub hq)).2.1 (off (hP q (sub hq)).2.2)
      p (sub hp) r (sub hr)
  · intro free
    let X := C*(∏ p∈T,(p+1))
    have cpos := Nat.pos_of_dvd_of_pos cs (by positivity)
    have prodpos : 0<∏ p∈T,(p+1) := Finset.prod_pos (fun _ _ => by omega)
    have nz : X≠0 := (Nat.mul_pos cpos prodpos).ne'
    have no3 : ¬3∣X := by
      intro div
      rcases Nat.prime_three.dvd_mul.mp div with d | d
      · exact c3 d
      · obtain ⟨p,hp,dp⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
        exact free p hp dp
    have all : X∣(2^a+1)*256*(∏ p∈P,(p+1)) :=
      (mul_dvd_mul cs (Finset.prod_dvd_prod_of_subset T P (fun p : ℕ => p+1) sub)).trans
        ⟨256,by ring⟩
    have support := fun q pr n2 n3 => component_primes cs sub
      (fun i hi h2 h3 => root i hi h2 (off h3)) (fun i hi h2 h3 => child i hi h2 (off h3))
      roots edges incoming (q:=q) pr n2 n3
    refine ⟨X.factorization 2,factor_zero nz no3 (fun q hq => hP q (sub hq)) support ?_⟩
    intro q hq sq
    exact S_sq p2 K E (hP q (sub hq)).1 (hP q (sub hq)).2.1 (off (hP q (sub hq)).2.2)
      ((show q*q∣X by simpa only [pow_two] using sq).trans all)

end EvenLayer

namespace ForestMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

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

end ForestMersenneTail

namespace ForestMersenneTail

open scoped BigOperators

/-- On the even binary layer a component with zero ternary valuation has
a specific terminal Mersenne prime, not just a lower bound on its leaves. -/
theorem forced_even_leaf {b u : ℕ} (hb : Even b) (hb3 : 3≤b) (hu : 2≤u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q∈L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q∈L, 1+1/(q:ℚ)≤A)
    (graham : A≤∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ))) :
    2^(b+1)-1 ∈ L := by
  by_contra absent
  let B : ℚ := (2:ℚ)^b
  have hB : 8≤B := by
    calc (8:ℚ)=(2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num) hb3
  have hpos : 0<B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A<1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0<1/B^u := by positivity
    linarith
  have first {q} (hq : q∈L) : 2^b<q := by
    by_contra! small
    have qpos : 0<(q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have qle : (q:ℚ)≤B := by dsimp [B]; exact_mod_cast small
    have inv := one_div_le_one_div_of_le qpos qle
    linarith [factor_le q hq]
  have large {q} (hq : q∈L) : 2^(b+1)<q := by
    obtain ⟨e,he⟩ := (leaves q hq).2
    have qb := first hq
    have low : b<e := by
      by_contra! bh
      have pw := Nat.pow_le_pow_right (by decide : 0<2) bh
      omega
    by_contra! limit
    have high : e≤b+1 := by
      by_contra! eh
      have pw := Nat.pow_le_pow_right (by decide : 0<2) (show b+1+1≤e by omega)
      have bp : 0<2^(b+1) := by positivity
      rw [pow_succ] at pw
      omega
    have eq : e=b+1 := by omega
    rw [eq] at he
    exact absent ((show q=2^(b+1)-1 by omega) ▸ hq)
  have bo : Odd (b+1) := by obtain ⟨k,hk⟩:=hb; exact ⟨k,by omega⟩
  have atNext := leaf_bound bo (by omega) L
    (fun q hq => ⟨(leaves q hq).1,large hq,(leaves q hq).2⟩)
  rw [pow_succ] at atNext
  change (∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)))≤(4*(B*2))/(4*(B*2)-3) at atNext
  have monotone : (4*(B*2))/(4*(B*2)-3)≤4*B/(4*B-3) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have upper := (graham.trans atNext).trans monotone
  have lower := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

theorem forced_even_forest {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r)
    (value : (∏ p ∈ Q, (1+1/(p:ℚ))) = (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) :
    2^(b+1)-1 ∈ Q := by
  classical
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
  apply (show L ⊆ Q from Finset.filter_subset _ _)
  apply forced_even_leaf hb hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h


/-- When three divides the candidate Mersenne exponent, the exceptional
terminal is composite. -/
theorem exceptional_composite {b : ℕ} (hb : 3≤b) (hd : 3∣b+1) :
    ¬Nat.Prime (2^(b+1)-1) := by
  intro pr
  obtain ⟨k,hk⟩ := hd
  have hpow : (2:ZMod 7)^(b+1)=1 := by
    rw [hk,pow_mul,show (2:ZMod 7)^3=1 by decide,one_pow]
  have pos : 1≤(2:ℕ)^(b+1) := Nat.one_le_pow _ _ (by decide)
  have hz : ((2^(b+1)-1 : ℕ) : ZMod 7)=0 := by
    rw [Nat.cast_sub pos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,hpow,sub_self]
  have div := (ZMod.natCast_eq_zero_iff _ 7).mp hz
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) pr).mp div
  have big : (2:ℕ)^4 ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at big
  omega

end ForestMersenneTail

namespace EvenLayer

open Finset

/-- The quotient lies strictly between two consecutive dyadic thresholds.
This pins down the binary valuation in a component with no ternary charge. -/
theorem dyadic_exponent {b u C t : ℕ} (hb : 1≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (low : C≤2^t) (high : 2^t≤2*C) :
    t=b*(u-1) := by
  let d := b*(u-1)
  let B := (2:ℕ)^b
  let Y := (2:ℕ)^d
  have split : b*u=b+d := by
    dsimp [d]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hk,Nat.succ_sub_one,Nat.mul_succ,Nat.add_comm]
  have geom : C*(B+1)=B*Y+1 := by
    simpa only [split,pow_add,B,Y] using shape
  have ypos : 1<Y := by
    have dp : 1≤d := Nat.mul_pos (by omega) (by omega)
    exact Nat.pow_le_pow_right (by decide : 0<2) dp
  have bpos : 1≤B := Nat.one_le_pow b 2 (by decide)
  have below : C<Y := by
    by_contra! hy
    have mult := Nat.mul_le_mul_right (B+1) hy
    nlinarith only [geom,mult,ypos]
  have above : Y<2*C := by
    by_contra! hc
    have mult := Nat.mul_le_mul_right (B+1) hc
    have m := Nat.mul_le_mul_right Y bpos
    nlinarith only [geom,mult,m]
  change t=d
  rcases lt_trichotomy t d with h | e | h
  · have shift := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤d by omega)
    rw [pow_succ] at shift
    change 2^t*2≤Y at shift
    omega
  · exact e
  · have shift := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤t by omega)
    rw [pow_succ] at shift
    change Y*2≤2^t at shift
    omega

theorem dyadic_value {b u C t : ℕ} (hb : 1≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (low : C≤2^t) (high : 2^t≤2*C) :
    (2:ℚ)^t/(C:ℚ)=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  rw [dyadic_exponent hb hu shape low high]
  let B := (2:ℚ)^b
  let Y := (2:ℚ)^(b*(u-1))
  have bp : 0<B := by dsimp [B]; positivity
  have cp : 0<(C:ℚ) := by
    have hn : C≠0 := by rintro rfl; simp at shape
    exact_mod_cast Nat.pos_of_ne_zero hn
  have split : b*(u-1)+b=b*u := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hk,Nat.succ_sub_one,Nat.mul_succ]
  have YB : Y*B=B^u := by
    rw [show Y*B=(2:ℚ)^(b*(u-1)+b) by rw [pow_add],split,pow_mul]
  have cs : (C:ℚ)*(B+1)=B^u+1 := by
    dsimp [B]
    rw [←pow_mul]
    exact_mod_cast shape
  change Y/(C:ℚ)=(1+1/B)/(1+1/B^u)
  have bu : 0<B^u := pow_pos bp _
  have bu1 : 0<B^u+1 := by positivity
  rw [show 1+1/B=(B+1)/B by field_simp,show 1+1/B^u=(B^u+1)/B^u by field_simp]
  have eq : Y*B*(B^u+1)=(C:ℚ)*(B+1)*B^u := by rw [YB,cs]; ring
  field_simp
  linear_combination eq

end EvenLayer

namespace EvenLayer

open Finset

theorem abundance_le {a : ℕ} {P : Finset ℕ} (hP : ∀ p∈P, p.Prime)
    (E : (2^a+1)*256*(∏ p∈P,(p+1))=2^(a+1)*243*(∏ p∈P,p)) :
    (∏ p∈P,(((p:ℚ)+1)/(p:ℚ)))≤2 := by
  have coef : (2:ℕ)^a*243≤(2^a+1)*256 := Nat.mul_le_mul (by omega) (by decide)
  have h := Nat.mul_le_mul_right (∏ p∈P,(p+1)) coef
  rw [E] at h
  have ar : (2:ℕ)^a*243*(∏ p∈P,(p+1))≤2^a*243*(2*(∏ p∈P,p)) := by
    calc _≤_ := h
         _=_ := by rw [pow_succ]; ring
  have small := Nat.le_of_mul_le_mul_left ar (by positivity : 0<(2:ℕ)^a*243)
  have pos : (0:ℚ)<∏ p∈P,(p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (hP p hp).pos)
  rw [Finset.prod_div_distrib]
  apply (div_le_iff₀ pos).mpr
  have casts : ((∏ p∈P,(p+1) : ℕ) : ℚ) ≤ ((2*(∏ p∈P,p) : ℕ) : ℚ) := Nat.cast_le.mpr small
  simpa only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using casts

theorem forest_ratio {C t : ℕ} {T : Finset ℕ} (hp : 0<C) (hT : ∀ p∈T,p.Prime)
    (h : C*(∏ p∈T,(p+1))=2^t*(∏ p∈T,p)) :
    (∏ p∈T,(((p:ℚ)+1)/(p:ℚ)))=(2:ℚ)^t/(C:ℚ) := by
  have pos : (0:ℚ)<∏ p∈T,(p:ℚ) := Finset.prod_pos (fun p hq => by exact_mod_cast (hT p hq).pos)
  have cp : (0:ℚ)<C := by exact_mod_cast hp
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff pos.ne' cp.ne').mpr
  have h' : (∏ p∈T,(p+1))*C=2^t*(∏ p∈T,p) := by rw [mul_comm]; exact h
  have casts := congrArg (fun v : ℕ => (v:ℚ)) h'
  simpa only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using casts

/-- An even binary quotient either consumes a ternary factor in its own
descendant component, or forces an explicit Mersenne prime there. -/
theorem charged_or_mersenne {a b u C : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏ p∈P,(p+1))=2^(a+1)*243*(∏ p∈P,p))
    (cs : C∣2^a+1) (c3 : ¬3∣C) (hb : Even b) (hb3 : 3≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) :
    ∃ T : Finset ℕ, T⊆P ∧
      (∀ q∈P, q∣2^a+1 → (q∈T ↔ q∣C)) ∧
      (∀ q∈P, ∀ r∈P, q∣r+1 → (q∈T ↔ r∈T)) ∧
      (∀ p∈T, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) ∧
      (∀ p∈T, p∣C ∨ ∃ r∈T, p∣r+1) ∧
      ((∃ p∈T, 3∣p+1) ∨ 2^(b+1)-1∈T) := by
  classical
  obtain ⟨T,sub,roots,edges,close,unique,incoming,balance⟩ := component hP E cs c3
  refine ⟨T,sub,roots,edges,close,incoming,?_⟩
  by_cases marked : ∃ p∈T,3∣p+1
  · exact Or.inl marked
  right
  have free (p : ℕ) (hp : p∈T) : ¬3∣p+1 := fun div => marked ⟨p,hp,div⟩
  obtain ⟨t,bal⟩ := balance free
  have cp := Nat.pos_of_dvd_of_pos cs (by positivity)
  have cr : (0:ℚ)<C := by exact_mod_cast cp
  have ratio := forest_ratio cp (fun p h => (hP p (sub h)).1) bal
  let f (p : ℕ) := ((p:ℚ)+1)/(p:ℚ)
  have ge (p : ℕ) (hp : p∈P) : 1≤f p := by
    have pr : (0:ℚ)<p := by exact_mod_cast (hP p hp).1.pos
    dsimp [f]
    apply (le_div_iff₀ pr).mpr
    linarith
  have lt := Finset.prod_le_prod_of_subset_of_one_le (f:=f) sub
    (fun p hp => le_trans zero_le_one (ge p (sub hp))) (fun p hp _ => ge p hp)
  have hi : (2:ℚ)^t/C≤2 := by
    rw [←ratio]
    exact lt.trans (abundance_le (fun p h => (hP p h).1) E)
  have lo : (1:ℚ)≤2^t/C := by
    rw [←ratio]
    have fromEmpty := Finset.prod_le_prod_of_subset_of_one_le (f:=f) (Finset.empty_subset T)
      (fun p hp => False.elim (Finset.notMem_empty p hp))
      (fun p hp _ => ge p (sub hp))
    simpa [f] using fromEmpty
  have hi' : 2^t≤2*C := by exact_mod_cast (div_le_iff₀ cr).mp hi
  have lq := (le_div_iff₀ cr).mp lo
  rw [one_mul] at lq
  have lo' : C≤2^t := by exact_mod_cast lq
  have values := ratio.trans (dyadic_value (by omega) hu shape lo' hi')
  refine ForestMersenneTail.forced_even_forest hb hb3 hu T
    (fun p h => ⟨(hP p (sub h)).1,(hP p (sub h)).2.1⟩) ?_ unique ?_
  · intro p hp q pr n2 div
    exact close p hp q pr n2 (fun eq => free p hp (eq ▸ div)) div
  · rw [←values]
    apply Finset.prod_congr rfl
    intro p hp
    have pr : (p:ℚ)≠0 := by exact_mod_cast (hP p (sub hp)).1.ne_zero
    rw [add_div,div_self pr]

end EvenLayer

namespace EvenLayer

open Finset

def cubeFactor (k : ℕ) : ℕ := 2^k*(2^k-1)+1

theorem cube_shape (k : ℕ) : cubeFactor k*(2^k+1)=2^(k*3)+1 := by
  have id (B : ℕ) (hB : 0<B) : (B*(B-1)+1)*(B+1)=B^3+1 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  rw [pow_mul]
  exact id (2^k) (by positivity)

theorem cube_square (k : ℕ) : 4*cubeFactor k=(2^(k+1)-1)^2+3 := by
  have id (B : ℕ) (hB : 0<B) : 4*(B*(B-1)+1)=(B*2-1)^2+3 := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
    rw [show r.succ*2-1=2*r+1 by omega,Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  rw [pow_succ]
  exact id (2^k) (by positivity)

def layerIndex (b i : ℕ) : ℕ := b*3^i

theorem layer_index_succ (b i : ℕ) : layerIndex b (i+1)=layerIndex b i*3 := by
  simp only [layerIndex,pow_succ,mul_assoc]

theorem telescope (b m : ℕ) :
    (2^b+1)*(∏ i∈range m,cubeFactor (layerIndex b i))=2^(layerIndex b m)+1 := by
  induction m with
  | zero => simp [layerIndex]
  | succ i ih =>
    rw [Finset.prod_range_succ,←mul_assoc,ih,mul_comm,layer_index_succ,cube_shape]

theorem source_coprime {S C D : ℕ} {P : Finset ℕ} (hCD : C*D∣S)
    (simple : ∀ q∈P, ¬q*q∣S) {q : ℕ} (hq : q∈P) (hc : q∣C) : ¬q∣D :=
  fun hd => simple q hq ((mul_dvd_mul hc hd).trans hCD)

theorem component_disjoint {S C D : ℕ} {P T U : Finset ℕ}
    (hp : ∀ q∈P, q.Prime ∧ q≠2) (hT : T⊆P) (hU : U⊆P)
    (cs : C∣S) (ds : D∣S) (cd : C*D∣S)
    (simple : ∀ q∈P, ¬q*q∣S)
    (unique : ∀ q∈P, ∀ p∈P, ∀ r∈P, q∣p+1 → q∣r+1 → p=r)
    (tr : ∀ q∈P, q∣S → (q∈T ↔ q∣C)) (ur : ∀ q∈P, q∣S → (q∈U ↔ q∣D))
    (ti : ∀ q∈T, q∣C ∨ ∃ r∈T,q∣r+1) (ui : ∀ q∈U, q∣D ∨ ∃ r∈U,q∣r+1) :
    Disjoint T U := by
  classical
  apply Finset.disjoint_left.mpr
  intro p pt pu
  let V := T∩U
  have vne : V.Nonempty := ⟨p,Finset.mem_inter.mpr ⟨pt,pu⟩⟩
  let q := V.max' vne
  have qV : q∈V := V.max'_mem vne
  obtain ⟨qt,qu⟩ := Finset.mem_inter.mp qV
  have qp := hT qt
  by_cases root : q∣S
  · exact source_coprime cd simple qp ((tr q qp root).mp qt) ((ur q qp root).mp qu)
  · obtain ⟨r,rt,rd⟩ := (ti q qt).resolve_left (fun v => root (v.trans cs))
    obtain ⟨w,wu,wd⟩ := (ui q qu).resolve_left (fun v => root (v.trans ds))
    have eq := unique q qp r (hT rt) w (hU wu) rd wd
    have rV : r∈V := Finset.mem_inter.mpr ⟨rt,eq ▸ wu⟩
    have max : r≤q := V.le_max' r rV
    have grow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
      (hp q qp).1 (hp q qp).2 (hp r (hT rt)).1 (hp r (hT rt)).2 rd
    have qq := (hp q qp).1.two_le
    omega

end EvenLayer

namespace ExponentFiveStrip

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Remove the fixed 61 → 31 chain from the ordinary-prime balance. -/
theorem strip {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+3^5)*(∏ p∈P,(p+1))=2^(a+1)*3^5*(∏ p∈P,p)) :
    (2^a+1)*256*(∏ p∈P \ {31,61},(p+1))=
      2^(a+1)*243*(∏ p∈P \ {31,61},p) := by
  classical
  obtain ⟨child,_,_,_,_,_,seed,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=5) (by decide : Nat.Prime 3)) E
  have h61 := seed 61 (by norm_num) (by decide) (by decide) (by decide)
  have h31 := child 31 (by norm_num) (by decide) (by decide) 61 h61 (by decide)
  have fix : ({31,61} : Finset ℕ)⊆P := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  rw [←Finset.prod_sdiff (f:=fun q : ℕ => q+1) fix,
    ←Finset.prod_sdiff (f:=fun q : ℕ => q) fix] at E
  have num : (∏ q∈({31,61}:Finset ℕ),(q+1))=1984 := by decide
  have den : (∏ q∈({31,61}:Finset ℕ),q)=1891 := by decide
  rw [num,den] at E
  nlinarith only [E]

theorem stripped_unitary (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3=5) (hd : 1048576∣padicValNat 2 n) :
    ∃ Q : Finset ℕ, (∀ q∈Q, q∣n ∧ q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠31 ∧ q≠61) ∧
      1048576≤padicValNat 2 n ∧ Even (padicValNat 2 n) ∧
      (2^(padicValNat 2 n)+1)*256*(∏ p∈Q,(p+1))=
        2^(padicValNat 2 n+1)*243*(∏ p∈Q,p) := by
  classical
  have hn := h.2.ne'
  have h2pos := Nat.prime_two.factorization_pos_of_dvd hn (two_dvd_of_isUnitaryPerfect h)
  rw [Nat.factorization_def n Nat.prime_two] at h2pos
  have bound := Nat.le_of_dvd h2pos hd
  have even : Even (padicValNat 2 n) := by
    apply even_iff_two_dvd.mpr
    exact (by decide : 2∣1048576).trans hd
  have hs : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hrP hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hrP
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hrP)
    have small : ¬2≤n.factorization r := fun hi =>
      hr3 ((hr r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn).mpr hi⟩)
    omega
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h h3 (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have stripped := strip hP E
  refine ⟨_,?_,bound,even,stripped⟩
  intro q hq
  obtain ⟨qP,qfixed⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨qr,q3⟩ := Finset.mem_filter.mp qP
  exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase qr),(hP q qP).1,
    (hP q qP).2,(fun x => q3 (by simp [x])),
    (fun x => qfixed (by simp [x])),(fun x => qfixed (by simp [x]))⟩

/-- The five available factors of three are all supplied by ordinary successors. -/
theorem valuation_sum {a : ℕ} {Q : Finset ℕ} (ha : Even a)
    (hQ : ∀ p∈Q, p.Prime ∧ p≠3)
    (E : (2^a+1)*256*(∏ p∈Q,(p+1))=2^(a+1)*243*(∏ p∈Q,p)) :
    ∑ p∈Q,(p+1).factorization 3=5 := by
  classical
  have root : ¬3∣2^a+1 := by
    intro hd
    obtain ⟨k,hk⟩ := ha
    have hp : (2:ZMod 3)^a=1 := by
      rw [hk,←two_mul,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
    have hz : (2:ZMod 3)^a+1=0 := by
      simpa using (ZMod.natCast_eq_zero_iff (2^a+1) 3).mpr hd
    rw [hp] at hz
    exact (by decide : (1:ZMod 3)+1≠0) hz
  have nz (p : ℕ) (hp : p∈Q) : p≠0 := (hQ p hp).1.ne_zero
  have succnz (p : ℕ) (_ : p∈Q) : p+1≠0 := by omega
  have hp : (∏ q∈Q,q) ≠ 0 := prod_ne_zero_iff.mpr nz
  have hs : (∏ q∈Q,(q+1)) ≠ 0 := prod_ne_zero_iff.mpr succnz
  have hq0 (q : ℕ) (hq : q∈Q) : q.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun v => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp v).symm)
  have two : (2^(a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun div => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow div))
  have base : Nat.factorization 256 3=0 := by decide +kernel
  have five : Nat.factorization 243 3=5 := by decide +kernel
  have zero : ∑ q∈Q,q.factorization 3=0 := sum_eq_zero hq0
  have val := congrArg (fun v : ℕ => v.factorization 3) E
  change ((2^a+1)*256*(∏ p∈Q,(p+1))).factorization 3=
    (2^(a+1)*243*(∏ p∈Q,p)).factorization 3 at val
  rw [Nat.factorization_mul (by positivity) hs,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd root,base,Nat.factorization_prod_apply succnz,
    Nat.factorization_mul (by positivity) hp,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,
    two,five,Nat.factorization_prod_apply nz,zero] at val
  omega

end ExponentFiveStrip

namespace EvenLayer

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem even_binary_mod {k : ℕ} (hk : Even k) : (2^k+1)%3=2 := by
  obtain ⟨j,hj⟩ := hk
  rw [hj,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]
  norm_num

end EvenLayer

namespace EvenLayer

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- The membership information for the descendants of a particular source factor. -/
structure Part (Q : Finset ℕ) (S C : ℕ) (T : Finset ℕ) : Prop where
  sub : T⊆Q
  root : ∀ q∈Q, q∣S → (q∈T ↔ q∣C)
  edge : ∀ q∈Q, ∀ r∈Q, q∣r+1 → (q∈T ↔ r∈T)
  parent : ∀ p∈T, p∣C ∨ ∃ r∈T,p∣r+1

theorem all_parents {a : ℕ} {Q : Finset ℕ} (qp : ∀ p∈Q, p.Prime ∧ p≠2)
    (E : (2^a+1)*256*(∏ p∈Q,(p+1))=2^(a+1)*243*(∏ p∈Q,p)) :
    ∀ p∈Q, p∣2^a+1 ∨ ∃ r∈Q, p∣r+1 := by
  intro p hp
  have d := (dvd_prod_of_mem (fun i : ℕ => i) hp).mul_left (2^(a+1)*243)
  rw [← E] at d
  rcases (qp p hp).1.dvd_mul.mp d with lhs | right
  · rcases (qp p hp).1.dvd_mul.mp lhs with seed | even
    · exact Or.inl seed
    · have d2 := (qp p hp).1.dvd_of_dvd_pow (show p∣2^8 from even)
      exact False.elim ((qp p hp).2 ((Nat.prime_dvd_prime_iff_eq (qp p hp).1 Nat.prime_two).mp d2))
  · exact Or.inr (((qp p hp).1.prime.dvd_finsetProd_iff _).mp right)

theorem cover_parts {Q : Finset ℕ} {S : ℕ} {F : Fin 3 → ℕ} {T : Fin 3 → Finset ℕ}
    (qp : ∀ p∈Q,p.Prime ∧ p≠2) (src : (∏ i,F i)=S)
    (parts : ∀ i,Part Q S (F i) (T i)) (up : ∀ p∈Q,p∣S ∨ ∃ r∈Q,p∣r+1) :
    ∀ p∈Q, ∃ i,p∈T i := by
  classical
  intro p hp
  by_contra! missing
  let V := Q.filter (fun q => ∀ i, q∉T i)
  have ne : V.Nonempty := ⟨p,mem_filter.mpr ⟨hp,missing⟩⟩
  let q := V.max' ne
  have qm := mem_filter.mp (show q∈V from V.max'_mem ne)
  rcases up q qm.1 with seed | ⟨r,rq,rd⟩
  · have div : q∣∏ i,F i := src ▸ seed
    obtain ⟨i,_,fi⟩ := ((qp q qm.1).1.prime.dvd_finsetProd_iff _).mp div
    exact qm.2 i (((parts i).root q qm.1 seed).mpr fi)
  · have rv : r∈V := mem_filter.mpr ⟨rq,fun i rin =>
      qm.2 i (((parts i).edge q qm.1 r rq rd).mpr rin)⟩
    have maxi : r≤q := V.le_max' r rv
    have inc := two_mul_le (qp q qm.1).1 (qp q qm.1).2 (qp r rq).1 (qp r rq).2 rd
    have p2 := (qp q qm.1).1.two_le
    omega

theorem apart_parts {Q : Finset ℕ} {S : ℕ} {F : Fin 3 → ℕ} {T : Fin 3 → Finset ℕ}
    (qp : ∀ q∈Q,q.Prime ∧ q≠2) (src : (∏ i,F i)=S)
    (parts : ∀ i,Part Q S (F i) (T i))
    (simple : ∀ q∈Q,¬q*q∣S)
    (unique : ∀ q∈Q,∀ p∈Q,∀ r∈Q,q∣p+1 → q∣r+1 → p=r) :
    ∀ i j,i≠j → Disjoint (T i) (T j) := by
  classical
  have each (i : Fin 3) : F i∣S := src ▸ dvd_prod_of_mem F (mem_univ i)
  intro i j ne
  have pair : F i*F j∣S := by
    have d := Finset.prod_dvd_prod_of_subset {i,j} univ F (Finset.subset_univ _)
    have nj : i∉({j}:Finset (Fin 3)) := by simpa using ne
    rw [Finset.prod_insert nj,Finset.prod_singleton] at d
    exact src ▸ d
  exact component_disjoint qp (parts i).sub (parts j).sub (each i) (each j) pair simple unique
    (parts i).root (parts j).root (parts i).parent (parts j).parent

theorem partition_sum {Q : Finset ℕ} {T : Fin 3 → Finset ℕ} (v : ℕ→ℕ)
    (sub : ∀ i,T i⊆Q) (cover : ∀ q∈Q,∃ i,q∈T i)
    (apart : ∀ i j,i≠j → Disjoint (T i) (T j)) :
    (∑ q∈T 0,v q)+(∑ q∈T 1,v q)+(∑ q∈T 2,v q)=∑ q∈Q,v q := by
  classical
  have eq : Q=(T 0∪T 1)∪T 2 := by
    ext q
    constructor
    · intro qQ
      obtain ⟨i,hi⟩ := cover q qQ
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
      · exact Finset.mem_union_right _ hi
    · intro h
      rcases mem_union.mp h with ab | c
      · rcases mem_union.mp ab with a | b
        · exact sub 0 a
        · exact sub 1 b
      · exact sub 2 c
  have dis : Disjoint (T 0∪T 1) (T 2) := Finset.disjoint_union_left.mpr
    ⟨apart 0 2 (by decide),apart 1 2 (by decide)⟩
  rw [eq,Finset.sum_union dis,Finset.sum_union (apart 0 1 (by decide))]

theorem one_two_two (v : Fin 3 → ℕ) (total : v 0+v 1+v 2=5)
    (positive : ∀i,1≤v i) (unique : ∀i j,i≠j → v i=1 → v j=1 → False) :
    ∃ d,v d=1 ∧ ∀i,i≠d → v i=2 := by
  have a := positive 0
  have b := positive 1
  have c := positive 2
  have ab := unique 0 1 (by decide)
  have ac := unique 0 2 (by decide)
  have bc := unique 1 2 (by decide)
  by_cases h0 : v 0=1
  · have n1 : v 1≠1 := ab h0
    have n2 : v 2≠1 := ac h0
    have e1 : v 1=2 := by omega
    have e2 : v 2=2 := by omega
    refine ⟨0,h0,?_⟩
    intro i ne
    fin_cases i
    · exact False.elim (ne rfl)
    · exact e1
    · exact e2
  by_cases h1 : v 1=1
  · have n2 : v 2≠1 := bc h1
    have e0 : v 0=2 := by omega
    have e2 : v 2=2 := by omega
    refine ⟨1,h1,?_⟩
    intro i ne
    fin_cases i
    · exact e0
    · exact False.elim (ne rfl)
    · exact e2
  · have e0 : v 0=2 := by omega
    have e1 : v 1=2 := by omega
    refine ⟨2,by omega,?_⟩
    intro i ne
    fin_cases i
    · exact e0
    · exact e1
    · exact False.elim (ne rfl)

end EvenLayer

namespace E5ComponentCharge

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self)
open BinarySourceComponent (component_primes component_factorization)

private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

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

/-- The residual component has one copy of each of its ordinary primes; all
remaining odd factors arise from the powers of three in its successors. -/
theorem factorization {a C J e : ℕ} {Q T : Finset ℕ}
    (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*J*(∏q∈Q,(q+1))=2^(a+1)*3^e*(∏q∈Q,q))
    (hCS : C∣2^a+1) (three : ¬3∣C) (sub : T⊆Q)
    (roots : ∀q∈Q,q∣2^a+1 → (q∈T ↔ q∣C))
    (edge : ∀q∈Q,∀r∈Q,q∣r+1 → (q∈T ↔ r∈T))
    (incoming : ∀q∈T,q∣C ∨ ∃r∈T,q∣r+1) :
    ∃ t : ℕ, C*(∏p∈T,(p+1)) =
      2^t*3^(∑p∈T,(p+1).factorization 3)*(∏p∈T,p) := by
  let X := C*(∏p∈T,(p+1))
  have hC : 0<C := Nat.pos_of_dvd_of_pos hCS (by positivity)
  have hP : 0<∏p∈T,(p+1) := prod_pos fun p _ => by omega
  have hX : X≠0 := (Nat.mul_pos hC hP).ne'
  have pair (p : ℕ) (hp : p∈Q) : p.Prime ∧ p≠2 := ⟨(hQ p hp).1,(hQ p hp).2.1⟩
  have ker : ∀p,p.Prime → p∣3^e → p∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  have off {p : ℕ} (neq : p≠3) : p∉({3}:Finset ℕ) := by simpa using neq
  obtain ⟨child,root,_⟩ := facts pair ker E
  have support := fun p pr h2 h3 => component_primes hCS sub
    (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
    roots edge incoming (q:=p) pr h2 h3
  have cover : X ∣ (2^a+1)*J*(∏q∈Q,(q+1)) :=
    (mul_dvd_mul hCS (prod_dvd_prod_of_subset T Q (fun r : ℕ => r+1) sub)).trans
      ⟨J,by change (2^a+1)*J*(∏q∈Q,(q+1))=((2^a+1)*(∏q∈Q,(q+1)))*J; ring⟩
  have simple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro bad
    obtain ⟨prime,h2,h3⟩ := hQ p (sub hp)
    exact S_sq pair ker E prime h2 (off h3) ((show p*p∣X by simpa [pow_two] using bad).trans cover)
  have raw := component_factor_all hX (fun p hp => hQ p (sub hp)) support simple
  have v3 : X.factorization 3=∑p∈T,(p+1).factorization 3 := by
    change (C*(∏p∈T,(p+1))).factorization 3=_
    rw [Nat.factorization_mul hC.ne' hP.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd three,zero_add]
    exact Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)
  refine ⟨X.factorization 2,?_⟩
  rw [←v3]
  exact raw

/-- A component with one factor of three has this exact rational abundance. -/
theorem charge_one {a C J e : ℕ} {Q T : Finset ℕ}
    (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*J*(∏q∈Q,(q+1))=2^(a+1)*3^e*(∏q∈Q,q))
    (hCS : C∣2^a+1) (three : ¬3∣C) (sub : T⊆Q)
    (roots : ∀q∈Q,q∣2^a+1 → (q∈T ↔ q∣C))
    (edge : ∀q∈Q,∀r∈Q,q∣r+1 → (q∈T ↔ r∈T))
    (incoming : ∀q∈T,q∣C ∨ ∃r∈T,q∣r+1)
    (one : (∑p∈T,(p+1).factorization 3)=1) :
    ∃ t : ℕ, (∏p∈T,(((p:ℚ)+1)/(p:ℚ)))=3*(2:ℚ)^t/(C:ℚ) := by
  obtain ⟨t,bal⟩ := factorization hQ E hCS three sub roots edge incoming
  rw [one,pow_one] at bal
  have casted : (C:ℚ)*(∏p∈T,((p:ℚ)+1))=(2:ℚ)^t*3*(∏p∈T,(p:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow]
      using congrArg (fun z : ℕ => (z : ℚ)) bal
  have cpos : 0<C := Nat.pos_of_dvd_of_pos hCS (by positivity)
  have cnz : (C:ℚ)≠0 := by exact_mod_cast cpos.ne'
  have pnz : (∏p∈T,(p:ℚ))≠0 := Finset.prod_ne_zero_iff.mpr fun p hp => by
    exact_mod_cast (hQ p (sub hp)).1.ne_zero
  refine ⟨t,?_⟩
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff pnz cnz).mpr
  nlinarith only [casted]

end E5ComponentCharge

namespace CubicChargeGap

/-- The positive dyadic values in a layer with a single ternary factor
jump from below one to above three halves. -/
theorem one_charge {b t C : ℕ} {A : ℚ} (hb : 2 ≤ b)
    (shape : C+2^b=(2^b)^2+1) (hA : 1 ≤ A)
    (value : A*(C:ℚ)=3*(2:ℚ)^t) : (3/2:ℚ) < A := by
  have four : (4:ℚ) ≤ 2^b := by
    calc (4:ℚ) = 2^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb
  have eq : (C:ℚ)+(2:ℚ)^b=((2:ℚ)^b)^2+1 := by exact_mod_cast shape
  have cp : (0:ℚ)<C := by nlinarith [sq_nonneg ((2:ℚ)^b-1)]
  have upper : (C:ℚ) < 2^(b+b) := by
    rw [pow_add]
    nlinarith
  have lower : 3*(2:ℚ)^(b+b) < 4*(C:ℚ) := by
    rw [pow_add]
    nlinarith [sq_pos_of_pos (show (0:ℚ) < 2^b-2 by linarith)]
  by_cases h : t+2 ≤ b+b
  · have m : (2:ℚ)^(t+2) ≤ 2^(b+b) := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at m
    norm_num at m
    have bigger := le_mul_of_one_le_left cp.le hA
    linarith
  · have m : (2:ℚ)^(b+b) ≤ 2^(t+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at m
    apply (mul_lt_mul_iff_of_pos_right cp).mp
    linarith

/-- Natural cyclotomic value and the ratio form of the same scalar gap. -/
theorem one_charge_ratio {b t C : ℕ} (hb : 2 ≤ b) (formula : C=(2^b)^2-2^b+1)
    (hA : 1 ≤ 3*(2:ℚ)^t/C) : (3/2:ℚ) < 3*(2:ℚ)^t/C := by
  have one := Nat.one_le_pow b 2 (by decide)
  have bound : (2:ℕ)^b ≤ (2^b)^2 := by
    simpa only [pow_two,Nat.mul_one] using Nat.mul_le_mul_left (2^b) one
  have shape : C+2^b=(2^b)^2+1 := by omega
  have cp : 0<C := by omega
  exact one_charge hb shape hA (div_mul_cancel₀ _ (by exact_mod_cast cp.ne' : (C:ℚ) ≠ 0))

/-- Abundances multiply on disjoint subsets. The omitted positive prime
factors only increase the full product. -/
theorem disjoint_product_le_two {P S T : Finset ℕ} (sP : S⊆P) (tP : T⊆P)
    (dis : Disjoint S T) (positive : ∀ p∈P,0<p)
    (total : ∏ p∈P,(((p:ℚ)+1)/p) ≤ 2) :
    (∏ p∈S,(((p:ℚ)+1)/p)) * (∏ p∈T,(((p:ℚ)+1)/p)) ≤ 2 := by
  let w (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have good (p : ℕ) (hp : p∈P) : 1 ≤ w p := by
    apply (one_le_div (show (0:ℚ)<p by exact_mod_cast positive p hp)).mpr
    linarith
  have sub : S∪T⊆P := Finset.union_subset sP tP
  have mono := Finset.prod_le_prod_of_subset_of_one_le (f:=w) sub
    (fun _ hp => zero_le_one.trans (good _ (sub hp))) (fun _ hp _ => good _ hp)
  rw [Finset.prod_union dis] at mono
  exact mono.trans total

/-- A product bounded by two cannot contain two disjoint subsets whose
abundances are both at least three halves. -/
theorem disjoint_large_impossible {P S T : Finset ℕ} (sP : S⊆P) (tP : T⊆P)
    (dis : Disjoint S T) (positive : ∀ p∈P,0<p)
    (total : ∏ p∈P,(((p:ℚ)+1)/p) ≤ 2)
    (largeS : 3/2 ≤ ∏ p∈S,(((p:ℚ)+1)/p))
    (largeT : 3/2 ≤ ∏ p∈T,(((p:ℚ)+1)/p)) : False := by
  have upper := disjoint_product_le_two sP tP dis positive total
  have lower := mul_le_mul largeS largeT (by norm_num : (0:ℚ)≤3/2)
    (by linarith : 0 ≤ ∏ p∈S,(((p:ℚ)+1)/p))
  linarith

end CubicChargeGap

namespace NearPowerCharge

private theorem binary_exponent {C d t : ℕ} {A m : ℚ} (j : ℕ)
    (low : (999:ℚ)*2^d ≤ 1000*(C:ℚ)) (high : (1000:ℚ)*C ≤ 1001*2^d)
    (hA : 1 ≤ A) (hA2 : A ≤ 2) (value : A*(C:ℚ)=m*(2:ℚ)^t)
    (below : 1000*m < 999*(2:ℚ)^(j+2)) (above : 2002*(2:ℚ)^j < 1000*m) :
    d=t+j+1 := by
  have cp : (0:ℚ) ≤ C := by positivity
  have positive : (0:ℚ) < 2^t := by positivity
  have atleast := le_mul_of_one_le_left cp hA
  have atmost := mul_le_mul_of_nonneg_right hA2 cp
  have left : ¬t+(j+2)≤d := by
    intro h
    have deg : (2:ℚ)^(t+(j+2)) ≤ 2^d := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at deg
    have vv := mul_lt_mul_of_pos_right below positive
    nlinarith only [atleast, value, low, deg, vv]
  have right : ¬d≤t+j := by
    intro h
    have deg : (2:ℚ)^d ≤ 2^(t+j) := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at deg
    have vv := mul_lt_mul_of_pos_right above positive
    nlinarith only [atmost, value, high, deg, vv]
  omega

/-- A layer within one part in a thousand of its binary scale has a
one-charge abundance in the stated narrow interval. -/
theorem one_charge {C d t : ℕ} {A : ℚ}
    (low : 999*2^d ≤ 1000*C) (high : 1000*C ≤ 1001*2^d)
    (hA : 1 ≤ A) (hA2 : A ≤ 2) (value : A*(C:ℚ)=3*(2:ℚ)^t) :
    (29/20:ℚ) ≤ A ∧ A ≤ 31/20 := by
  have lo : (999:ℚ)*2^d ≤ 1000*(C:ℚ) := by exact_mod_cast low
  have hi : (1000:ℚ)*C ≤ 1001*2^d := by exact_mod_cast high
  have h := binary_exponent 0 lo hi hA hA2 value (by norm_num) (by norm_num)
  have he : d=t+1 := by omega
  rw [he,pow_succ] at lo hi
  have ep : (0:ℚ)<2^t := by positivity
  have cp : (0:ℚ)<C := by linarith
  constructor <;> apply (mul_le_mul_iff_of_pos_right cp).mp <;> linarith

/-- A two-charge layer at this scale always falls below eight sevenths. -/
theorem two_charge {C d t : ℕ} {A : ℚ}
    (low : 999*2^d ≤ 1000*C) (high : 1000*C ≤ 1001*2^d)
    (hA : 1 ≤ A) (hA2 : A ≤ 2) (value : A*(C:ℚ)=9*(2:ℚ)^t) :
    A < (8/7:ℚ) := by
  have lo : (999:ℚ)*2^d ≤ 1000*(C:ℚ) := by exact_mod_cast low
  have hi : (1000:ℚ)*C ≤ 1001*2^d := by exact_mod_cast high
  have h := binary_exponent 2 lo hi hA hA2 value (by norm_num) (by norm_num)
  have he : d=t+3 := by omega
  rw [he,pow_add] at lo
  norm_num at lo
  have ep : (0:ℚ)<2^t := by positivity
  have cp : (0:ℚ)<C := by linarith
  apply (mul_lt_mul_iff_of_pos_right cp).mp
  linarith

/-- The two alternatives with the unexpanded ternary valuation. -/
theorem charge_window {C d t v : ℕ} {A : ℚ}
    (low : 999*2^d ≤ 1000*C) (high : 1000*C ≤ 1001*2^d)
    (hA : 1 ≤ A) (hA2 : A ≤ 2) (value : A*(C:ℚ)=(3:ℚ)^v*2^t) :
    (v=1 → (29/20:ℚ) ≤ A ∧ A ≤ 31/20) ∧ (v=2 → A < (8/7:ℚ)) := by
  constructor
  · rintro rfl
    exact one_charge low high hA hA2 (by simpa using value)
  · rintro rfl
    exact two_charge low high hA hA2 (by norm_num at value ⊢; exact value)

private theorem pow_lower {b : ℕ} (hb : 10 ≤ b) : 1024 ≤ (2:ℕ)^b := by
  calc 1024 = (2:ℕ)^10 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hb

theorem plus_one_band {b : ℕ} (hb : 10 ≤ b) :
    999*2^b ≤ 1000*(2^b+1) ∧ 1000*(2^b+1) ≤ 1001*2^b := by
  have big := pow_lower hb
  omega

theorem cubic_band {b : ℕ} (hb : 10 ≤ b) :
    999*2^(2*b) ≤ 1000*(2^b*(2^b-1)+1) ∧
      1000*(2^b*(2^b-1)+1) ≤ 1001*2^(2*b) := by
  have large := pow_lower hb
  have deg : (2:ℕ)^(2*b)=(2^b)^2 := by rw [Nat.mul_comm 2 b,pow_mul]
  have shape : (2:ℕ)^b*(2^b-1)+1+2^b=(2^b)^2+1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^b≠0 by positivity)
    rw [hk]
    simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
    ring
  have bound : 1000*(2:ℕ)^b ≤ (2^b)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [deg]
  omega

end NearPowerCharge

namespace E1052FiveLeaves

open Finset

/-- The paths through five and seven both enter the sole component of abundance
at least eight sevenths. Their immediate predecessors nineteen and thirteen
then give abundance at least 384/247 in that component. -/
theorem forced_four_component {ι : Type*} {Q : Finset ℕ} (T : ι → Finset ℕ) (d : ι)
    (hQ : ∀ p∈Q, p.Prime)
    (sub : ∀ i, T i⊆Q)
    (cover : ∀ p∈Q, ∃ i, p∈T i)
    (back : ∀ i, ∀ q∈Q, ∀ p∈Q, q∣p+1 → q∈T i → p∈T i)
    (h5 : 5∈Q) (h7 : 7∈Q) (h13 : 13∈Q) (h19 : 19∈Q)
    (others : ∀ i, i≠d → (∏ p∈T i,(((p:ℚ)+1)/p))<8/7)
    (bound : (∏ p∈T d,(((p:ℚ)+1)/p))≤31/20) : False := by
  classical
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have one {i : ι} {p : ℕ} (hp : p∈T i) : 1≤f p := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (hQ p (sub i hp)).pos
    dsimp [f]
    exact (le_div_iff₀ pos).mpr (by linarith)
  have subset_value {i : ι} {U : Finset ℕ} (hs : U⊆T i) :
      (∏ p∈U,f p)≤∏ p∈T i,f p :=
    prod_le_prod_of_subset_of_one_le hs
      (fun _ h => zero_le_one.trans (one (hs h))) (fun _ h _ => one h)
  have anchor {q : ℕ} (hq : q∈Q) (single : 8/7≤f q) : q∈T d := by
    obtain ⟨i,hi⟩ := cover q hq
    by_cases eq : i=d
    · exact eq ▸ hi
    · have singleton : ({q}:Finset ℕ)⊆T i := by simpa using hi
      have val : f q≤∏ p∈T i,f p := by simpa using subset_value singleton
      exact False.elim ((not_lt_of_ge (single.trans val)) (others i eq))
  have five := anchor h5 (by norm_num [f])
  have seven := anchor h7 (by norm_num [f])
  have thirteen := back d 7 h7 13 h13 (by decide) seven
  have nineteen := back d 5 h5 19 h19 (by decide) five
  have four : ({5,7,13,19}:Finset ℕ)⊆T d := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨five,seven,thirteen,nineteen⟩
  have low := subset_value four
  have exactValue : (∏ p∈({5,7,13,19}:Finset ℕ),f p)=384/247 := by
    norm_num [f,Finset.prod_insert]
  rw [exactValue] at low
  exact (by norm_num : ¬(384/247:ℚ)≤31/20) (low.trans bound)

end E1052FiveLeaves

namespace EvenLayer
open Finset
theorem part_value {a C : ℕ} {Q T : Finset ℕ}
    (qp : ∀p∈Q, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏ p∈Q,(p+1))=2^(a+1)*243*(∏ p∈Q,p))
    (cs : C∣2^a+1) (no3 : ¬3∣C) (part : Part Q (2^a+1) C T) :
    ∃ t : ℕ, (∏ p∈T,(((p:ℚ)+1)/p))*(C:ℚ)=
      (3:ℚ)^(∑ p∈T,(p+1).factorization 3)*2^t := by
  obtain ⟨t,bal⟩ := E5ComponentCharge.factorization (J:=256) (e:=5)
    qp E cs no3 part.sub part.root part.edge part.parent
  have casted := congrArg (fun v : ℕ => (v:ℚ)) bal
  simp only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at casted
  have pnz : (∏ p∈T,(p:ℚ))≠0 := Finset.prod_ne_zero_iff.mpr fun p hp => by
    exact_mod_cast (qp p (part.sub hp)).1.ne_zero
  refine ⟨t,?_⟩
  rw [Finset.prod_div_distrib]
  field_simp
  linear_combination casted
end EvenLayer

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private def cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)

private def weight (q : ℕ) : ℚ :=
  if q=3 then 1 else
  if q=31 then 1 else
  if q=5 then 4/3 else
  if q=7 then (8/7)*(56/51) else
  if q=11 then 8/7 else
  if q=13 then 56/51 else
  if q=17 then 12/11 else
  if q=23 then 18/17 else
  if q=29 then 18/17 else cap q

private def custom : Finset ℕ := {3,31,5,7,11,13,17,23,29}
private def active : Finset ℕ := {5,7,11,13,17,23,29}
private def rate : ℚ := 18/17

private lemma cap_mono {q r : ℕ} (hq : 2≤q) (hqr : q≤r) : cap r ≤ cap q := by
  have a : (2:ℚ)≤q := by exact_mod_cast hq
  have b : (q:ℚ)≤r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith : (0:ℚ)<r-1) (by linarith : (0:ℚ)<q-1)).2
  nlinarith

private lemma weight_default {q : ℕ} (hq : q∉custom) : weight q=cap q := by
  simp only [custom,mem_insert,mem_singleton,not_or] at hq
  simp_all [weight]

private theorem weight_bounds {p : ℕ} (hp : p.Prime) (h3 : p≠3) (h31 : p≠31) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p := by
  by_cases h : p∈custom
  · simp only [custom,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [weight,cap] at *
  · rw [weight_default h]
    exact ⟨one_add_le_B hp.two_le,le_rfl⟩

private theorem small_steps (q : ℕ) (hq : q∈active) :
    (∀ k : Fin 8, (q*k.val-1).Prime →
      (1+1/(q:ℚ))*weight (q*k.val-1) ≤ weight q) ∧
    2≤8*q-1 ∧ (1+1/(q:ℚ))*cap (8*q-1) ≤ weight q := by
  simp only [active,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem weight_step {p q : ℕ} (hp : p.Prime) (hp3 : p≠3) (hp31 : p≠31)
    (hq3 : q≠3) (hq31 : q≠31) (hd : q∣p+1) (hne : weight q≠cap q) :
    (1+1/(q:ℚ))*weight p ≤ weight q := by
  have hc : q∈custom := by by_contra h; exact hne (weight_default h)
  have ha : q∈active := by
    simp only [custom,active,mem_insert,mem_singleton] at hc ⊢
    tauto
  have v := small_steps q ha
  obtain ⟨k,hk⟩ := hd
  have h : p=q*k-1 := by omega
  by_cases low : k<8
  · have hh := v.1 ⟨k,low⟩
    change (q*k-1).Prime → (1+1/(q:ℚ))*weight (q*k-1) ≤ weight q at hh
    rw [←h] at hh
    exact hh hp
  · have le := Nat.mul_le_mul_left q (by omega : 8≤k)
    rw [Nat.mul_comm q 8] at le
    have bound := (weight_bounds hp hp3 hp31).2.trans (cap_mono v.2.1 (by omega : 8*q-1≤p))
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans v.2.2

private lemma successor_budget {a : ℕ} {Q : Finset ℕ}
    (hq : ∀ q∈Q, q.Prime ∧ q≠3)
    (E : (2^a+1)*256*(∏ q∈Q,(q+1)) = 2^(a+1)*243*(∏ q∈Q,q)) :
    ∑ q∈Q,(q+1).factorization 3 ≤ 5 := by
  have hd : ∏ q∈Q,(q+1) ∣ 2^(a+1)*243*(∏ q∈Q,q) := by
    rw [←E]
    exact dvd_mul_left _ _
  have nz (q : ℕ) (h : q∈Q) : q≠0 := (hq q h).1.ne_zero
  have pos (q : ℕ) (_ : q∈Q) : q+1≠0 := by omega
  have pn : (∏ q∈Q,q)≠0 := prod_ne_zero_iff.mpr nz
  have sn : (∏ q∈Q,(q+1))≠0 := prod_ne_zero_iff.mpr pos
  have rhs : 2^(a+1)*243*(∏ q∈Q,q)≠0 := Nat.mul_ne_zero (by positivity) pn
  have val := (Nat.factorization_le_iff_dvd sn rhs).mpr hd 3
  have z (q : ℕ) (h : q∈Q) : q.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (hq q h).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hq q h).1).mp d).symm)
  have ht : (2^(a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d))
  have h5 : Nat.factorization 243 3=5 := by decide +kernel
  have sum0 : ∑ q∈Q,q.factorization 3=0 := sum_eq_zero z
  rw [Nat.factorization_prod_apply pos,Nat.factorization_mul (by positivity) pn,
    Finsupp.add_apply,Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,
    Nat.factorization_prod_apply nz,ht,h5,sum0] at val
  omega

private theorem regular {q : ℕ} (hpr : q.Prime) (h2 : q≠2) (h3 : q≠3) (h31 : q≠31)
    (h5 : q≠5) (h11 : q≠11) (hd : 3∣q+1) :
    weight q ≤ rate^((q+1).factorization 3) := by
  by_cases high : 37≤q
  · have v := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1≠0) hd
    calc
      weight q ≤ cap 37 := (weight_bounds hpr h3 h31).2.trans (cap_mono (by decide) high)
      _ ≤ rate := by norm_num [rate,cap]
      _ = rate^1 := by ring
      _ ≤ rate^((q+1).factorization 3) := pow_le_pow_right₀ (by norm_num [rate]) v
  · have chk : ∀ q:Fin 37, q.val.Prime → q.val≠2 → q.val≠3 → q.val≠31 → q.val≠5 → q.val≠11 →
        3∣q.val+1 → weight q.val ≤ rate^((q.val+1).factorization 3) := by decide +kernel
    exact chk ⟨q,by omega⟩ hpr h2 h3 h31 h5 h11 hd

private theorem mixed {T : Finset ℕ} (hp : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠31 ∧ 3∣q+1)
    (budget : ∑ q∈T,(q+1).factorization 3≤5) :
    ∏ q∈T,weight q ≤ rate^5*(if 5∈T then (4/3)/rate else 1)*((8/7)/rate) := by
  classical
  let v (p : ℕ) := (p+1).factorization 3
  let c5 : ℚ := (4/3)/rate
  let c11 : ℚ := (8/7)/rate
  have h5 : 1≤c5 := by norm_num [c5,rate]
  have h11 : 1≤c11 := by norm_num [c11,rate]
  have each (p : ℕ) (h : p∈T) :
      weight p ≤ rate^(v p)*(if p=5 then c5 else 1)*(if p=11 then c11 else 1) := by
    obtain ⟨pr,n2,n3,n31,d⟩ := hp p h
    by_cases a : p=5
    · subst p; decide +kernel
    by_cases b : p=11
    · subst p; decide +kernel
    simpa [a,b,v] using regular pr n2 n3 n31 a b d
  have nonneg (p : ℕ) (h : p∈T) : 0≤weight p := by
    obtain ⟨pr,_,n3,n31,_⟩ := hp p h
    exact (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (weight_bounds pr n3 n31).1
  have bound := prod_le_prod nonneg each
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_ite_eq',prod_ite_eq'] at bound
  have hs : rate^(∑ p∈T,v p) ≤ rate^5 := pow_le_pow_right₀ (by norm_num [rate]) budget
  by_cases f5 : 5∈T <;> by_cases f11 : 11∈T <;>
    simp only [f5,f11,if_true,if_false,mul_one] at bound ⊢ <;>
    norm_num [c5,c11,rate] at hs bound ⊢ <;> linarith

/-- Removing the fixed primes 31 and 61 leaves an abundance too large for
a descendant forest missing either five or seven. -/
theorem five_seven {a : ℕ} {Q : Finset ℕ} (ha : 10≤a)
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠31)
    (E : (2^a+1)*256*(∏ q∈Q,(q+1)) = 2^(a+1)*243*(∏ q∈Q,q)) :
    5∈Q ∧ 7∈Q := by
  classical
  have kernel := prime_dvd_prime_pow (e:=5) Nat.prime_three
  change ∀ c, c.Prime → c∣243 → c∈({3}:Finset ℕ) at kernel
  have bounds (q : ℕ) (hq : q∈Q) := weight_bounds (hQ q hq).1 (hQ q hq).2.2.1 (hQ q hq).2.2.2
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun q h => ⟨(hQ q h).1,(hQ q h).2.1⟩)
    kernel (by decide) E weight bounds (fun p hp q hq d _ diff =>
      weight_step (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2
        (hQ q hq).2.2.1 (hQ q hq).2.2.2 d diff)
  let T := L.filter (fun q => 3∣q+1)
  let M := L.filter (fun q => ¬3∣q+1)
  have subT : T⊆Q := (filter_subset _ _).trans hL
  have subM : M⊆Q := (filter_subset _ _).trans hL
  have mform (q : ℕ) (hq : q∈M) : ∃ k, q+1=2^k := by
    obtain ⟨hql,h3⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact h3 ((mem_singleton.mp (leaf q hql c hc h2 hd)) ▸ hd)
  let w (q : ℕ) : ℚ := if q∈Q then weight q else 1
  have wm (q : ℕ) (h : q∈M) : w q=weight q := by simp [w,subM h]
  have wge (q : ℕ) : 1≤w q := by
    by_cases h : q∈Q
    · simp only [w,if_pos h]
      exact (by positivity : (0:ℚ)≤1/(q:ℚ)) |> fun v => (by linarith [v,(bounds q h).1])
    · simp [w,h]
  have mB := mersenne_bound w M (fun q h => (hQ q (subM h)).1) mform
    (fun q h => ⟨lt_of_lt_of_le zero_lt_one (wge q),(wm q h ▸ (bounds q (subM h)).2)⟩)
    ⟨wge 3,wge 7,wge 31,wge 127⟩
  have meq : ∏ q∈M,w q = ∏ q∈M,weight q := prod_congr rfl wm
  rw [meq] at mB
  have h3 : 3∉Q := fun h => (hQ 3 h).2.2.1 rfl
  have h31 : 31∉Q := fun h => (hQ 31 h).2.2.2 rfl
  have w3 : w 3=1 := by simp [w,h3]
  have w31 : w 31=1 := by simp [w,h31]
  have w127 : w 127≤64/63 := by
    by_cases h : 127∈Q <;> norm_num [w,h,weight,cap]
  rw [w3,w31,one_mul,mul_one] at mB
  have mb : ∏ q∈M,weight q ≤ w 7*(64/63)*(2048/2047) := by
    exact mB.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left w127 (zero_le_one.trans (wge 7))) (by norm_num))
  have s := successor_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have tb := mixed (T:=T) (fun q h => ⟨(hQ q (subT h)).1,(hQ q (subT h)).2.1,(hQ q (subT h)).2.2.1,
    (hQ q (subT h)).2.2.2,(mem_filter.mp h).2⟩)
    ((sum_le_sum_of_subset_of_nonneg subT (fun _ _ _ => Nat.zero_le _)).trans s)
  have tpos : 0≤∏ q∈T,weight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (bounds q (subT h)).1
  have mpos : 0≤∏ q∈M,weight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (bounds q (subM h)).1
  have eq : (∏ q∈T,weight q)*(∏ q∈M,weight q) = ∏ q∈L,weight q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [←eq] at main
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have bound : (2:ℚ) ≤ (1025/1024)*(256/243)*
      ((rate^5*(if 5∈T then (4/3)/rate else 1)*((8/7)/rate))*
        (w 7*(64/63)*(2048/2047))) := by
    have bp := mul_le_mul tb mb mpos (tpos.trans tb)
    have bc := mul_le_mul_of_nonneg_right ap (by norm_num : (0:ℚ)≤256/243)
    norm_num only [Nat.cast_ofNat] at main
    exact main.trans (mul_le_mul bc bp (mul_nonneg tpos mpos) (by norm_num))
  have w7max : w 7 ≤ (8/7)*(56/51) := by
    by_cases h : 7∈Q <;> norm_num [w,h,weight]
  constructor
  · by_contra hn
    have h5T : 5∉T := fun h => hn (subT h)
    rw [if_neg h5T] at bound
    norm_num [rate] at bound w7max
    linarith
  · by_contra hn
    have w7 : w 7=1 := by simp [w,hn]
    rw [w7] at bound
    by_cases h : 5∈T <;> norm_num [h,rate] at bound

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private inductive ParentCase
  | thirteenPaid | thirteenFree | nineteenPaid | nineteenFree
  deriving DecidableEq

private def denied : ParentCase → Finset ℕ
  | .thirteenPaid => {3,31,13}
  | .thirteenFree => {3,31,13,41,83}
  | .nineteenPaid => {3,31,19}
  | .nineteenFree => {3,31,19,29,59}

private def units : ParentCase → ℕ
  | .thirteenPaid | .nineteenPaid => 3
  | .thirteenFree | .nineteenFree => 4

private def betaFive : ParentCase → ℚ
  | .thirteenPaid | .thirteenFree => 112/85
  | .nineteenPaid => 54/43
  | .nineteenFree => 16/13

private def betaSeven : ParentCase → ℚ
  | .thirteenPaid => 32/27
  | .thirteenFree => 7/6
  | .nineteenPaid | .nineteenFree => 96/77

private def parentActive : Finset ℕ :=
  {5,7,11,13,17,19,23,29,37,41,43,47,59,67,73,79,83,97,103,127,137,257}

private def parentWeight (m : ParentCase) (q : ℕ) : ℚ :=
  if q∈denied m then 1 else
  if q=5 then betaFive m else if q=7 then betaSeven m else
  if q=11 then 1728/1541 else if q=13 then 12/11 else if q=17 then 27/25 else
  if q=19 then 56/51 else if q=23 then 96/91 else if q=29 then 45/43 else
  if q=37 then 266/255 else if q=41 then 28/27 else if q=43 then 1584/1541 else
  if q=47 then 36/35 else if q=59 then 45/44 else if q=67 then 51/50 else
  if q=73 then 259/255 else if q=79 then 40/39 else if q=83 then 56/55 else
  if q=97 then 49/48 else if q=103 then 78/77 else if q=127 then 96/95 else
  if q=137 then 92/91 else if q=257 then 1548/1541 else cap q

private def tailRate : ℚ := 36/35
private def smallPayers : Finset ℕ := {5,11,17,23}
private def terminalLimit (m : ParentCase) : ℚ :=
  betaFive m*(1728/1541)*(96/91)*tailRate^(units m-3)

private lemma parent_default (m : ParentCase) {q : ℕ} (hq : q∉parentActive) (hd : q∉denied m) :
    parentWeight m q=cap q := by
  simp only [parentActive,mem_insert,mem_singleton,not_or] at hq
  simp_all [parentWeight]

private theorem parent_bounds (m : ParentCase) {q : ℕ} (hq : q.Prime) (hnot : q∉denied m) :
    1+1/(q:ℚ) ≤ parentWeight m q ∧ parentWeight m q ≤ cap q := by
  by_cases active : q∈parentActive
  · have certificate : ∀ t∈parentActive, t∉denied m →
        1+1/(t:ℚ) ≤ parentWeight m t ∧ parentWeight m t ≤ cap t := by
      cases m <;> decide +kernel
    exact certificate q active hnot
  · rw [parent_default m active hnot]
    exact ⟨one_add_le_B hq.two_le,le_rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem parent_steps (m : ParentCase) :
    ∀ q∈parentActive, q∉denied m →
    (∀ k : Fin 16, (q*k.val-1).Prime →
      (1+1/(q:ℚ))*parentWeight m (q*k.val-1) ≤ parentWeight m q) ∧
    2≤16*q-1 ∧ (1+1/(q:ℚ))*cap (16*q-1) ≤ parentWeight m q := by
  intro q hq allowed
  simp only [parentActive,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases m <;> first | exact False.elim (allowed (by decide)) | decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem parent_step (m : ParentCase) {p q : ℕ}
    (hp : p.Prime) (hpnot : p∉denied m) (hqnot : q∉denied m)
    (hd : q∣p+1) (hne : parentWeight m q≠cap q) :
    (1+1/(q:ℚ))*parentWeight m p ≤ parentWeight m q := by
  have active : q∈parentActive := by by_contra h; exact hne (parent_default m h hqnot)
  obtain ⟨finite,positive,large⟩ := parent_steps m q active hqnot
  obtain ⟨k,hk⟩ := hd
  have h : p=q*k-1 := by omega
  by_cases low : k<16
  · have hh := finite ⟨k,low⟩
    change (q*k-1).Prime → (1+1/(q:ℚ))*parentWeight m (q*k-1) ≤ parentWeight m q at hh
    rw [←h] at hh
    exact hh hp
  · have le := Nat.mul_le_mul_left q (by omega : 16≤k)
    rw [Nat.mul_comm q 16] at le
    have bound := (parent_bounds m hp hpnot).2.trans
      (cap_mono positive (by omega : 16*q-1≤p))
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans large

private theorem parent_regular (m : ParentCase) {q : ℕ} (pr : q.Prime)
    (h2 : q≠2) (allowed : q∉denied m) (hsmall : q∉smallPayers) (hd : 3∣q+1)
    (smooth : ∀ r∈(q+1).primeFactors, r=2 ∨ r=3) :
    parentWeight m q ≤ tailRate^((q+1).factorization 3) := by
  by_cases high : 71≤q
  · have one := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1≠0) hd
    calc
      parentWeight m q ≤ cap 71 := (parent_bounds m pr allowed).2.trans (cap_mono (by decide) high)
      _ ≤ tailRate := by norm_num [tailRate,cap]
      _ = tailRate^1 := by ring
      _ ≤ tailRate^((q+1).factorization 3) := pow_le_pow_right₀ (by norm_num [tailRate]) one
  · have certificate : ∀ t:Fin 71, t.val.Prime → t.val≠2 → t.val∉denied m → t.val∉smallPayers →
        3∣t.val+1 → (∀ r∈(t.val+1).primeFactors, r=2 ∨ r=3) →
        parentWeight m t.val ≤ tailRate^((t.val+1).factorization 3) := by
      cases m <;> decide +kernel
    exact certificate ⟨q,by omega⟩ pr h2 allowed hsmall hd smooth

/-- All subsets of the four exceptional small leaves are checked at their
actual valuations. All remaining leaves have the same upper rate per unit. -/
private theorem parent_mixed (m : ParentCase) {U : Finset ℕ}
    (hp : ∀ q∈U, q.Prime ∧ q≠2 ∧ q∉denied m ∧ 3∣q+1 ∧
        ∀ r∈(q+1).primeFactors, r=2 ∨ r=3)
    (budget : ∑ q∈U,(q+1).factorization 3≤units m) :
    ∏ q∈U,parentWeight m q ≤ terminalLimit m := by
  classical
  let I := U∩smallPayers
  let J := U\I
  have subI : I⊆U := inter_subset_left
  have hIs : I∈smallPayers.powerset := mem_powerset.mpr inter_subset_right
  let v (q : ℕ) := (q+1).factorization 3
  have sumSplit : (∑ q∈J,v q)+(∑ q∈I,v q)=∑ q∈U,v q := sum_sdiff subI
  have prodSplit : (∏ q∈J,parentWeight m q)*(∏ q∈I,parentWeight m q)=∏ q∈U,parentWeight m q :=
    prod_sdiff subI
  have bud : (∑ q∈J,v q)+(∑ q∈I,v q)≤units m := sumSplit.trans_le budget
  have small : (∑ q∈I,v q)≤units m := by omega
  have remaining : (∑ q∈J,v q)≤units m-(∑ q∈I,v q) := by omega
  have pos {A : Finset ℕ} (hA : A⊆U) : ∀ q∈A, 0≤parentWeight m q := by
    intro q hq
    obtain ⟨pr,_,ok,_⟩ := hp q (hA hq)
    exact (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (parent_bounds m pr ok).1
  have tail : (∏ q∈J,parentWeight m q) ≤ tailRate^(units m-(∑ q∈I,v q)) := by
    calc
      _ ≤ ∏ q∈J,tailRate^(v q) := by
        apply prod_le_prod (pos sdiff_subset)
        intro q hq
        obtain ⟨hu,hnot⟩ := mem_sdiff.mp hq
        obtain ⟨pr,n2,ok,hd,smooth⟩ := hp q hu
        exact parent_regular m pr n2 ok (fun h => hnot (mem_inter.mpr ⟨hu,h⟩)) hd smooth
      _ = tailRate^(∑ q∈J,v q) := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num [tailRate]) remaining
  have table : ∀ F∈smallPayers.powerset, (∑ q∈F,(q+1).factorization 3)≤units m →
        (∏ q∈F,parentWeight m q)*tailRate^(units m-(∑ q∈F,(q+1).factorization 3))≤
          terminalLimit m := by
    cases m <;> decide +kernel
  rw [←prodSplit,mul_comm]
  exact (mul_le_mul_of_nonneg_left tail (prod_nonneg (pos subI))).trans (table I hIs small)

private theorem parent_impossible (m : ParentCase) {a z : ℕ} {Q : Finset ℕ} (ha : 10≤a)
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠31)
    (E : (2^a+1)*256*(∏ q∈Q,(q+1)) = 2^(a+1)*243*(∏ q∈Q,q))
    (hz : z∈Q) (hbig : 1048576≤z) (hpay : 3∣z+1)
    (off : ∀ q∈Q, q∉denied m)
    (other : units m=3 → ∃ v∈Q, v≠z ∧ 3∣v+1 ∧
      ∃ c : ℕ, c.Prime ∧ c≠2 ∧ c≠3 ∧ c∣v+1) : False := by
  classical
  have kernel := prime_dvd_prime_pow (e:=5) Nat.prime_three
  change ∀ c, c.Prime → c∣243 → c∈({3}:Finset ℕ) at kernel
  have hb (q : ℕ) (hq : q∈Q) := parent_bounds m (hQ q hq).1 (off q hq)
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun q h => ⟨(hQ q h).1,(hQ q h).2.1⟩)
    kernel (by decide) E (parentWeight m) hb (fun p hp q hq d _ diff =>
      parent_step m (hQ p hp).1 (off p hp) (off q hq) d diff)
  let T := L.filter (fun q => 3∣q+1)
  let M := L.filter (fun q => ¬3∣q+1)
  have subT : T⊆Q := (filter_subset _ _).trans hL
  have subM : M⊆Q := (filter_subset _ _).trans hL
  have mform (q : ℕ) (hq : q∈M) : ∃ k, q+1=2^k := by
    obtain ⟨hql,h3⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact h3 ((mem_singleton.mp (leaf q hql c hc h2 hd)) ▸ hd)
  have mB := mersenne_bound (parentWeight m) M (fun q h => (hQ q (subM h)).1) mform
    (fun q h => ⟨lt_of_lt_of_le (by positivity) (hb q (subM h)).1,(hb q (subM h)).2⟩)
    (by cases m <;> decide +kernel)
  have ms : parentWeight m 3*parentWeight m 7*parentWeight m 31*parentWeight m 127 =
      betaSeven m*(96/95) := by cases m <;> decide +kernel
  rw [ms] at mB
  let U := T.erase z
  have zU : z∉U := notMem_erase z T
  have subU : U⊆Q := (erase_subset z T).trans subT
  have total := successor_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have zv := Nat.prime_three.factorization_pos_of_dvd (by omega : z+1≠0) hpay
  have smallBudget : ∑ q∈U,(q+1).factorization 3≤units m := by
    by_cases paid : units m=3
    · obtain ⟨v,hv,hnv,hd,c,pc,hc2,hc3,edge⟩ := other paid
      have absent : v∉U := by
        intro h
        have vt : v∈T := mem_of_mem_erase h
        have vl : v∈L := (mem_filter.mp vt).1
        exact hc3 (mem_singleton.mp (leaf v vl c pc hc2 edge))
      have both : insert z (insert v U) ⊆ Q := insert_subset hz (insert_subset hv subU)
      have hsum := (sum_le_sum_of_subset_of_nonneg both
        (fun i _ _ => Nat.zero_le ((i+1).factorization 3))).trans total
      have zn : z∉insert v U := by simp [Ne.symm hnv,zU]
      rw [sum_insert zn,sum_insert absent] at hsum
      have vv := Nat.prime_three.factorization_pos_of_dvd (by omega : v+1≠0) hd
      omega
    · have four : units m=4 := by cases m <;> simp_all [units]
      have hsum := (sum_le_sum_of_subset_of_nonneg (insert_subset hz subU)
        (fun i _ _ => Nat.zero_le ((i+1).factorization 3))).trans total
      rw [sum_insert zU] at hsum
      omega
  have small := parent_mixed m (U:=U) (fun q hq => by
    obtain ⟨pr,n2,_,_⟩ := hQ q (subU hq)
    obtain ⟨hmem,hd⟩ := mem_filter.mp (mem_of_mem_erase hq : q∈T)
    refine ⟨pr,n2,off q (subU hq),hd,?_⟩
    intro r hr
    by_cases h2 : r=2
    · exact Or.inl h2
    · exact Or.inr (mem_singleton.mp (leaf q hmem r (Nat.prime_of_mem_primeFactors hr)
        h2 (Nat.dvd_of_mem_primeFactors hr)))) smallBudget
  have ez := (hb z hz).2.trans (cap_mono (by decide : 2≤1048576) hbig)
  have pos {A : Finset ℕ} (hA : A⊆Q) : 0≤∏ q∈A,parentWeight m q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (hA h)).1
  have e3 : ∏ q∈T,parentWeight m q ≤ cap 1048576*terminalLimit m := by
    by_cases here : z∈T
    · rw [← Finset.mul_prod_erase T (parentWeight m) here]
      exact mul_le_mul ez small (pos subU) (by norm_num [cap])
    · have eu : U=T := Finset.erase_eq_of_notMem here
      rw [eu] at small
      exact small.trans (by cases m <;> decide +kernel)
  have all : (∏ q∈T,parentWeight m q)*(∏ q∈M,parentWeight m q) = ∏ q∈L,parentWeight m q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [←all] at main
  have pl : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at pl
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  norm_num only [Nat.cast_ofNat] at main
  have prod_bound := mul_le_mul e3 mB (pos subM) ((pos subT).trans e3)
  have coeff := mul_le_mul_of_nonneg_right ap (by norm_num : (0:ℚ)≤256/243)
  have bad := main.trans (mul_le_mul coeff prod_bound (mul_nonneg (pos subT) (pos subM))
    (by norm_num))
  have low : (1025/1024:ℚ)*(256/243)*
      ((cap 1048576*terminalLimit m)*(betaSeven m*(96/95)*(2048/2047)))<2 := by
    cases m <;> decide +kernel
  exact (not_lt_of_ge bad) low

/-- In the residual exponent-five balance, the smallest feasible predecessors
of seven and five must both occur. Their successors supply seven and five. -/
theorem thirteen_nineteen {a z : ℕ} {Q : Finset ℕ} (ha : 10≤a)
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠31)
    (E : (2^a+1)*256*(∏ q∈Q,(q+1)) = 2^(a+1)*243*(∏ q∈Q,q))
    (hz : z∈Q) (hbig : 1048576≤z) (hpay : 3∣z+1) : 13∈Q ∧ 19∈Q := by
  classical
  have notmem {q r : ℕ} (hq : q∈Q) (hr : r∉Q) : q≠r := fun eq => hr (eq ▸ hq)
  constructor
  · by_contra absent
    by_cases alt : 41∈Q ∨ 83∈Q
    · apply parent_impossible .thirteenPaid ha hQ E hz hbig hpay
      · intro q hq
        simp [denied,(hQ q hq).2.2.1,(hQ q hq).2.2.2,notmem hq absent]
      · intro _
        rcases alt with in41|in83
        · exact ⟨41,in41,by omega,by decide,7,by norm_num,by decide,by decide,by decide⟩
        · exact ⟨83,in83,by omega,by decide,7,by norm_num,by decide,by decide,by decide⟩
    · apply parent_impossible .thirteenFree ha hQ E hz hbig hpay
      · intro q hq
        rw [not_or] at alt
        simp [denied,(hQ q hq).2.2.1,(hQ q hq).2.2.2,notmem hq absent,
          notmem hq alt.1,notmem hq alt.2]
      · intro impossible
        norm_num [units] at impossible
  · by_contra absent
    by_cases alt : 29∈Q ∨ 59∈Q
    · apply parent_impossible .nineteenPaid ha hQ E hz hbig hpay
      · intro q hq
        simp [denied,(hQ q hq).2.2.1,(hQ q hq).2.2.2,notmem hq absent]
      · intro _
        rcases alt with in29|in59
        · exact ⟨29,in29,by omega,by decide,5,by norm_num,by decide,by decide,by decide⟩
        · exact ⟨59,in59,by omega,by decide,5,by norm_num,by decide,by decide,by decide⟩
    · apply parent_impossible .nineteenFree ha hQ E hz hbig hpay
      · intro q hq
        rw [not_or] at alt
        simp [denied,(hQ q hq).2.2.1,(hQ q hq).2.2.2,notmem hq absent,
          notmem hq alt.1,notmem hq alt.2]
      · intro impossible
        norm_num [units] at impossible

end E1052FiveLeaves

namespace ExponentFiveStrip

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- For every prime in the binary source the order argument gives a uniform
lower bound. Only the odd prime condition and the exponent divisibility enter. -/
theorem large_source_order {p a : ℕ} (hp : p.Prime) (hodd : 2<p)
    (ha : 1048576∣a) (hd : p∣2^a+1) : 2097152∣p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have anti : (-1:ZMod p)≠1 := by
    intro h
    have zero : (2:ZMod p)=0 := by linear_combination -h
    have div : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    exact (not_le_of_gt hodd) (Nat.le_of_dvd (by decide) div)
  have hz : (2:ZMod p)^a+1=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hd
  have hneg : (2:ZMod p)^a=-1 := eq_neg_of_add_eq_zero_left hz
  obtain ⟨k,hk⟩ := ha
  let x := (2:ZMod p)^k
  have half : x^1048576=-1 := by
    change ((2:ZMod p)^k)^1048576=-1
    rw [←pow_mul,mul_comm,←hk]
    exact hneg
  have ord : orderOf x=2^(20+1) := orderOf_eq_prime_pow (p:=2) (n:=20)
    (by rw [show (2:ℕ)^20=1048576 by decide,half]; exact anti)
    (by rw [show (2:ℕ)^(20+1)=1048576*2 by decide,pow_mul,half]; norm_num)
  have nonzero : x≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at half
    exact one_ne_zero (neg_eq_zero.mp half.symm)
  have factor := ZMod.orderOf_dvd_card_sub_one nonzero
  rw [ord] at factor
  exact factor

/-- At least one of the five ternary units is consumed by a large ordinary
source prime. The member is in the actual residual support. -/
theorem large_three_payer {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2)
    (E : (2^a+1)*256*(∏ q∈Q,(q+1))=2^(a+1)*243*(∏ q∈Q,q))
    (ha : 1048576∣a) (positive : 0<a) :
    ∃ p∈Q, p%3=2 ∧ 1048576<p ∧ p∣2^a+1 ∧ 3∣p+1 := by
  have even : Even a := even_iff_two_dvd.mpr ((by decide : 2∣1048576).trans ha)
  have seed : (2^a+1)%3=2 := by
    obtain ⟨k,hk⟩ := even
    rw [hk,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨p,pr,div,hm⟩ := exists_prime_mod3 _ seed
  have hn2 : p≠2 := by
    rintro rfl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    rw [pow_succ] at div
    omega
  have hn3 : p≠3 := by omega
  have gt : 2<p := lt_of_le_of_ne pr.two_le hn2.symm
  have big := large_source_order pr gt ha div
  have lb := Nat.le_of_dvd (show 0<p-1 by omega) big
  have kernel : ∀ q : ℕ, q.Prime → q∣243 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  have root := (facts hQ kernel E).2.1
  exact ⟨p,root p pr hn2 (by simpa using hn3) div,hm,by omega,div,by omega⟩

end ExponentFiveStrip

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private def elevenWeight (q : ℕ) : ℚ :=
  if q=3 then 1 else if q=31 then 1 else
  if q=5 then 112/85 else if q=7 then 96/77 else if q=13 then 12/11 else
  if q=17 then 27/25 else if q=19 then 56/51 else if q=23 then 96/91 else
  if q=37 then 266/255 else if q=47 then 36/35 else if q=67 then 51/50 else
  if q=73 then 259/255 else if q=103 then 78/77 else if q=127 then 96/95 else
  if q=137 then 92/91 else cap q

private def elevenCustom : Finset ℕ := {3,31,5,7,13,17,19,23,37,47,67,73,103,127,137}
private def elevenActive : Finset ℕ := {5,7,13,17,19,23,37,47,67,73,103,127,137}
private def elevenRate : ℚ := 36/35

private lemma eleven_default {q : ℕ} (hq : q∉elevenCustom) : elevenWeight q=cap q := by
  simp only [elevenCustom,mem_insert,mem_singleton,not_or] at hq
  simp_all [elevenWeight]

private theorem eleven_bounds {p : ℕ} (hp : p.Prime) (h3 : p≠3) (h31 : p≠31) :
    1+1/(p:ℚ) ≤ elevenWeight p ∧ elevenWeight p ≤ cap p := by
  by_cases h : p∈elevenCustom
  · simp only [elevenCustom,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [elevenWeight,cap] at *
  · rw [eleven_default h]
    exact ⟨one_add_le_B hp.two_le,le_rfl⟩

private theorem eleven_steps (q : ℕ) (hq : q∈elevenActive) :
    (∀ k : Fin 16, (q*k.val-1).Prime →
      (1+1/(q:ℚ))*elevenWeight (q*k.val-1) ≤ elevenWeight q) ∧
    2≤16*q-1 ∧ (1+1/(q:ℚ))*cap (16*q-1) ≤ elevenWeight q := by
  simp only [elevenActive,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem eleven_step {p q : ℕ} (hp : p.Prime) (hp3 : p≠3) (hp31 : p≠31)
    (hq3 : q≠3) (hq31 : q≠31) (hd : q∣p+1) (hne : elevenWeight q≠cap q) :
    (1+1/(q:ℚ))*elevenWeight p ≤ elevenWeight q := by
  have hc : q∈elevenCustom := by by_contra h; exact hne (eleven_default h)
  have ha : q∈elevenActive := by
    simp only [elevenCustom,elevenActive,mem_insert,mem_singleton] at hc ⊢
    tauto
  obtain ⟨hfinite,hzone,htail⟩ := eleven_steps q ha
  obtain ⟨k,hk⟩ := hd
  have h : p=q*k-1 := by omega
  by_cases low : k<16
  · have hh := hfinite ⟨k,low⟩
    change (q*k-1).Prime → (1+1/(q:ℚ))*elevenWeight (q*k-1) ≤ elevenWeight q at hh
    rw [←h] at hh
    exact hh hp
  · have le := Nat.mul_le_mul_left q (by omega : 16≤k)
    rw [Nat.mul_comm q 16] at le
    have bound := (eleven_bounds hp hp3 hp31).2.trans
      (cap_mono hzone (by omega : 16*q-1≤p))
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans htail

private theorem eleven_regular {q : ℕ} (pr : q.Prime) (h2 : q≠2) (h3 : q≠3) (h31 : q≠31)
    (h5 : q≠5) (h11 : q≠11) (h17 : q≠17) (h23 : q≠23) (hd : 3∣q+1)
    (smooth : ∀ r∈(q+1).primeFactors, r=2 ∨ r=3) :
    elevenWeight q ≤ elevenRate^((q+1).factorization 3) := by
  by_cases high : 71≤q
  · have one := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1≠0) hd
    calc
      elevenWeight q ≤ cap 71 := (eleven_bounds pr h3 h31).2.trans (cap_mono (by decide) high)
      _ ≤ elevenRate := by norm_num [elevenRate,cap]
      _ = elevenRate^1 := by ring
      _ ≤ elevenRate^((q+1).factorization 3) := pow_le_pow_right₀ (by norm_num [elevenRate]) one
  · have chk : ∀ t:Fin 71, t.val.Prime → t.val≠2 → t.val≠3 → t.val≠31 →
        t.val≠5 → t.val≠11 → t.val≠17 → t.val≠23 → 3∣t.val+1 →
        (∀ r∈(t.val+1).primeFactors, r=2 ∨ r=3) →
        elevenWeight t.val ≤ elevenRate^((t.val+1).factorization 3) := by decide +kernel
    exact chk ⟨q,by omega⟩ pr h2 h3 h31 h5 h11 h17 h23 hd smooth

private theorem four_small_units {T : Finset ℕ}
    (hp : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠31 ∧ q≠11 ∧ 3∣q+1 ∧
        ∀ r∈(q+1).primeFactors, r=2 ∨ r=3)
    (budget : ∑ q∈T,(q+1).factorization 3≤4) :
    ∏ q∈T,elevenWeight q ≤ (112/85)*(27/25)*(96/91) := by
  classical
  let v (q : ℕ) := (q+1).factorization 3
  let c5 : ℚ := (112/85)/elevenRate
  let c17 : ℚ := (27/25)/elevenRate^2
  let c23 : ℚ := (96/91)/elevenRate
  have each (q : ℕ) (h : q∈T) : elevenWeight q ≤ elevenRate^(v q)*
      (if q=5 then c5 else 1)*(if q=17 then c17 else 1)*(if q=23 then c23 else 1) := by
    obtain ⟨pr,n2,n3,n31,n11,hd,smooth⟩ := hp q h
    by_cases a : q=5
    · subst q; decide +kernel
    by_cases b : q=17
    · subst q; decide +kernel
    by_cases c : q=23
    · subst q; decide +kernel
    simpa [a,b,c,v] using eleven_regular pr n2 n3 n31 a n11 b c hd smooth
  have nonneg (q : ℕ) (h : q∈T) : 0≤elevenWeight q := by
    obtain ⟨pr,_,n3,n31,_⟩ := hp q h
    exact (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (eleven_bounds pr n3 n31).1
  have hcap : elevenRate^(∑ q∈T,v q) ≤ elevenRate^4 :=
    pow_le_pow_right₀ (by norm_num [elevenRate]) budget
  have bound := prod_le_prod nonneg each
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,
      prod_ite_eq',prod_ite_eq',prod_ite_eq'] at bound
  by_cases h5 : 5∈T <;> by_cases h17 : 17∈T <;> by_cases h23 : 23∈T <;>
    simp only [h5,h17,h23,if_true,if_false,mul_one] at bound <;>
    norm_num [c5,c17,c23,elevenRate] at hcap bound ⊢ <;> linarith

/-- An ordinary 3-paying prime above the large-source threshold leaves at most
four 3-adic units for the other leaves. Their abundance forces eleven. -/
theorem eleven_of_large_payer {a z : ℕ} {Q : Finset ℕ} (ha : 10≤a)
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠31)
    (E : (2^a+1)*256*(∏ q∈Q,(q+1)) = 2^(a+1)*243*(∏ q∈Q,q))
    (hz : z∈Q) (hbig : 1048576≤z) (hpay : 3∣z+1) : 11∈Q := by
  classical
  by_contra no11
  have kernel := prime_dvd_prime_pow (e:=5) Nat.prime_three
  change ∀ c, c.Prime → c∣243 → c∈({3}:Finset ℕ) at kernel
  have bounds (q : ℕ) (hq : q∈Q) := eleven_bounds (hQ q hq).1 (hQ q hq).2.2.1 (hQ q hq).2.2.2
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun q h => ⟨(hQ q h).1,(hQ q h).2.1⟩)
    kernel (by decide) E elevenWeight bounds (fun p hp q hq d _ diff =>
      eleven_step (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2
        (hQ q hq).2.2.1 (hQ q hq).2.2.2 d diff)
  let T := L.filter (fun q => 3∣q+1)
  let M := L.filter (fun q => ¬3∣q+1)
  have subT : T⊆Q := (filter_subset _ _).trans hL
  have subM : M⊆Q := (filter_subset _ _).trans hL
  have mform (q : ℕ) (hq : q∈M) : ∃ k, q+1=2^k := by
    obtain ⟨hql,h3⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact h3 ((mem_singleton.mp (leaf q hql c hc h2 hd)) ▸ hd)
  have mB := mersenne_bound elevenWeight M (fun q h => (hQ q (subM h)).1) mform
    (fun q h => ⟨lt_of_lt_of_le (by positivity) (bounds q (subM h)).1,(bounds q (subM h)).2⟩)
    (by norm_num [elevenWeight])
  norm_num [elevenWeight] at mB
  have total := successor_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  let U := T.erase z
  have subU : U⊆Q := (erase_subset z T).trans subT
  have ht := (sum_le_sum_of_subset_of_nonneg (insert_subset hz subU)
    (fun i _ _ => Nat.zero_le ((i+1).factorization 3))).trans total
  have nz : z∉U := notMem_erase z T
  rw [sum_insert nz] at ht
  have positive := Nat.prime_three.factorization_pos_of_dvd (by omega : z+1≠0) hpay
  have left : ∑ q∈U,(q+1).factorization 3≤4 := by omega
  have small := four_small_units (T:=U) (fun q hq => by
    obtain ⟨pr,n2,n3,n31⟩ := hQ q (subU hq)
    obtain ⟨hmem,hd⟩ := mem_filter.mp (mem_of_mem_erase hq : q∈T)
    refine ⟨pr,n2,n3,n31,fun e => no11 (e ▸ subU hq),hd,?_⟩
    intro r hr
    by_cases h2 : r=2
    · exact Or.inl h2
    · exact Or.inr (mem_singleton.mp (leaf q hmem r (Nat.prime_of_mem_primeFactors hr)
        h2 (Nat.dvd_of_mem_primeFactors hr)))) left
  have ez := (bounds z hz).2.trans (cap_mono (by decide : 2≤1048576) hbig)
  have tpos {A : Finset ℕ} (hA : A⊆Q) : 0≤∏ q∈A,elevenWeight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (bounds q (hA h)).1
  have e3 : ∏ q∈T,elevenWeight q ≤ cap 1048576*((112/85)*(27/25)*(96/91)) := by
    by_cases hzT : z∈T
    · rw [← Finset.mul_prod_erase T elevenWeight hzT]
      exact mul_le_mul ez small (tpos subU) (by norm_num [cap])
    · have equ : U=T := Finset.erase_eq_of_notMem hzT
      rw [equ] at small
      exact small.trans (by norm_num [cap])
  have all : (∏ q∈T,elevenWeight q)*(∏ q∈M,elevenWeight q) = ∏ q∈L,elevenWeight q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [←all] at main
  have pl : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at pl
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  norm_num only [Nat.cast_ofNat] at main
  have prod_bound := mul_le_mul e3 mB (tpos subM) ((tpos subT).trans e3)
  have coeff := mul_le_mul_of_nonneg_right ap (by norm_num : (0:ℚ)≤256/243)
  have bad := main.trans (mul_le_mul coeff prod_bound (mul_nonneg (tpos subT) (tpos subM))
    (by norm_num))
  norm_num [cap] at bad

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private def largeWeight (p : ℕ) : ℚ :=
  if p=11 then 9/8 else if p=43 then 33/32 else elevenWeight p

private lemma large_le_eleven (p : ℕ) : largeWeight p ≤ elevenWeight p := by
  by_cases x : p=11
  · subst p; decide +kernel
  by_cases y : p=43
  · subst p; decide +kernel
  simp [largeWeight,x,y]

private lemma large_bounds {p : ℕ} (pr : p.Prime) (h3 : p≠3) (h31 : p≠31) :
    1+1/(p:ℚ)≤largeWeight p ∧ largeWeight p≤cap p := by
  have upper := (large_le_eleven p).trans (eleven_bounds pr h3 h31).2
  refine ⟨?_,upper⟩
  by_cases x : p=11
  · subst p; decide +kernel
  by_cases y : p=43
  · subst p; decide +kernel
  simpa [largeWeight,x,y] using (eleven_bounds pr h3 h31).1

private lemma large_step {p q : ℕ} (pr : p.Prime) (hp3 : p≠3) (hp31 : p≠31)
    (hq3 : q≠3) (hq31 : q≠31) (hd : q∣p+1) (diff : largeWeight q≠cap q) :
    (1+1/(q:ℚ))*largeWeight p ≤ largeWeight q := by
  by_cases special : q=11 ∨ q=43
  · have chk : (∀ k : Fin 8, (q*k.val-1).Prime →
        (1+1/(q:ℚ))*largeWeight (q*k.val-1)≤largeWeight q) ∧
        2≤8*q-1 ∧ (1+1/(q:ℚ))*cap (8*q-1)≤largeWeight q := by
      rcases special with rfl|rfl <;> decide +kernel
    obtain ⟨k,hk⟩ := hd
    have eq : p=q*k-1 := by omega
    by_cases low : k<8
    · have finite := chk.1 ⟨k,low⟩
      change (q*k-1).Prime → (1+1/(q:ℚ))*largeWeight (q*k-1)≤largeWeight q at finite
      rw [←eq] at finite
      exact finite pr
    · have le := Nat.mul_le_mul_left q (by omega : 8≤k)
      rw [Nat.mul_comm q 8] at le
      have val := (large_bounds pr hp3 hp31).2.trans (cap_mono chk.2.1 (by omega : 8*q-1≤p))
      exact (mul_le_mul_of_nonneg_left val (by positivity)).trans chk.2.2
  · rw [not_or] at special
    have same : largeWeight q=elevenWeight q := by simp [largeWeight,special.1,special.2]
    rw [same] at diff ⊢
    exact (mul_le_mul_of_nonneg_left (large_le_eleven p) (by positivity)).trans
      (eleven_step pr hp3 hp31 hq3 hq31 hd diff)

private lemma at_most_two {T : Finset ℕ}
    (hp : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠31 ∧ 3∣q+1)
    (budget : ∑ q∈T,(q+1).factorization 3≤2) :
    ∏ q∈T,largeWeight q ≤ (112/85)*(9/8) := by
  let v (q : ℕ) := (q+1).factorization 3
  let R : ℚ := 9/8
  let corr : ℚ := (112/85)/R
  have each (q : ℕ) (h : q∈T) :
      largeWeight q ≤ R^(v q)*(if q=5 then corr else 1) := by
    obtain ⟨pr,n2,n3,n31,hd⟩ := hp q h
    by_cases five : q=5
    · subst q; decide +kernel
    rw [if_neg five,mul_one]
    have vv := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1≠0) hd
    have init : largeWeight q≤R := by
      by_cases big : 17≤q
      · exact ((large_bounds pr n3 n31).2.trans (cap_mono (by decide : 2≤17) big)).trans
          (by norm_num [cap,R])
      · have chk : ∀ q:Fin 17, q.val.Prime → q.val≠2 → q.val≠3 → q.val≠5 →
            3∣q.val+1 → largeWeight q.val≤R := by decide +kernel
        exact chk ⟨q,by omega⟩ pr n2 n3 five hd
    exact init.trans (by simpa using pow_le_pow_right₀ (by norm_num [R] : 1≤R) vv)
  have nonneg (q : ℕ) (h : q∈T) : 0≤largeWeight q := by
    obtain ⟨pr,_,n3,n31,_⟩ := hp q h
    exact (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (large_bounds pr n3 n31).1
  have bound := prod_le_prod nonneg each
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_ite_eq'] at bound
  have hs : R^(∑ q∈T,v q)≤R^2 := pow_le_pow_right₀ (by norm_num [R]) budget
  by_cases h : 5∈T <;> simp only [h,if_true,if_false,mul_one] at bound <;>
    norm_num [R,corr] at hs bound ⊢ <;> linarith

/-- At most two valuation units can occur among all ordinary primes above
the binary-source threshold, counting valuations with multiplicity. -/
theorem large_payer_budget {a : ℕ} {Q : Finset ℕ} (ha : 10≤a)
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠31)
    (E : (2^a+1)*256*(∏ q∈Q,(q+1)) = 2^(a+1)*243*(∏ q∈Q,q)) :
    ∑ q∈Q.filter (fun q => 1048576≤q),(q+1).factorization 3 ≤ 2 := by
  classical
  by_contra! threeLarge
  have kernel := prime_dvd_prime_pow (e:=5) Nat.prime_three
  change ∀ c, c.Prime → c∣243 → c∈({3}:Finset ℕ) at kernel
  have hb (q : ℕ) (hq : q∈Q) := large_bounds (hQ q hq).1 (hQ q hq).2.2.1 (hQ q hq).2.2.2
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun q h => ⟨(hQ q h).1,(hQ q h).2.1⟩)
    kernel (by decide) E largeWeight hb (fun p hp q hq d _ diff =>
      large_step (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2
        (hQ q hq).2.2.1 (hQ q hq).2.2.2 d diff)
  let T := L.filter (fun q => 3∣q+1)
  let M := L.filter (fun q => ¬3∣q+1)
  let B := Q.filter (fun q => 1048576≤q)
  let U := T.filter (fun q => q<1048576)
  let H := T.filter (fun q => ¬q<1048576)
  have subT : T⊆Q := (filter_subset _ _).trans hL
  have subM : M⊆Q := (filter_subset _ _).trans hL
  have subU : U⊆Q := (filter_subset _ _).trans subT
  have subH : H⊆Q := (filter_subset _ _).trans subT
  have mform (q : ℕ) (hq : q∈M) : ∃ k, q+1=2^k := by
    obtain ⟨hql,h3⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact h3 ((mem_singleton.mp (leaf q hql c hc h2 hd)) ▸ hd)
  have mB := mersenne_bound largeWeight M (fun q h => (hQ q (subM h)).1) mform
    (fun q h => ⟨lt_of_lt_of_le (by positivity) (hb q (subM h)).1,(hb q (subM h)).2⟩)
    (by decide +kernel)
  have mer : largeWeight 3*largeWeight 7*largeWeight 31*largeWeight 127 =
      (96/77:ℚ)*(96/95) := by decide +kernel
  rw [mer] at mB
  have total := successor_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  let v (q : ℕ) := (q+1).factorization 3
  have subUB : U∪B⊆Q := union_subset subU (filter_subset _ _)
  have combined := (sum_le_sum_of_subset_of_nonneg subUB (fun q _ _ => Nat.zero_le (v q))).trans total
  have dis : Disjoint U B := by
    apply disjoint_left.mpr
    intro q hu hb
    have l := (mem_filter.mp hu).2
    have r := (mem_filter.mp hb).2
    omega
  rw [sum_union dis] at combined
  have hlarge : 2< ∑ q∈B,v q := threeLarge
  have limit : ∑ q∈U,v q≤2 := by omega
  have uB := at_most_two (T:=U) (fun q h => by
    obtain ⟨pr,n2,n3,n31⟩ := hQ q (subU h)
    exact ⟨pr,n2,n3,n31,(mem_filter.mp (mem_filter.mp h).1).2⟩) limit
  have hnum : H.card≤5 := by
    calc
      H.card = ∑ _∈H, 1 := by simp
      _ ≤ ∑ q∈H,v q := by
        apply sum_le_sum
        intro q h
        exact Nat.prime_three.factorization_pos_of_dvd (by omega : q+1≠0)
          (mem_filter.mp (mem_filter.mp h).1).2
      _ ≤ 5 := (sum_le_sum_of_subset_of_nonneg subH (fun q _ _ => Nat.zero_le (v q))).trans total
  have pos {A : Finset ℕ} (hA : A⊆Q) : 0≤∏ q∈A,largeWeight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (hA h)).1
  have high : ∏ q∈H,largeWeight q ≤ (cap 1048576)^5 := by
    calc
      _ ≤ ∏ _∈H,cap 1048576 := by
        apply prod_le_prod
        · intro q h
          exact (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb q (subH h)).1
        · intro q h
          have r := (mem_filter.mp h).2
          exact (hb q (subH h)).2.trans (cap_mono (by decide) (by omega))
      _ = (cap 1048576)^H.card := prod_const _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num [cap]) hnum
  have first : (∏ q∈U,largeWeight q)*(∏ q∈H,largeWeight q)=∏ q∈T,largeWeight q :=
    prod_filter_mul_prod_filter_not _ _ _
  have last : (∏ q∈T,largeWeight q)*(∏ q∈M,largeWeight q)=∏ q∈L,largeWeight q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [←last,←first] at main
  have hi := mul_le_mul uB high (pos subH) ((pos subU).trans uB)
  have prodB := mul_le_mul hi mB (pos subM) ((mul_nonneg (pos subU) (pos subH)).trans hi)
  have pl : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at pl
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  norm_num only [Nat.cast_ofNat] at main
  have corr := mul_le_mul_of_nonneg_right ap (by norm_num : (0:ℚ)≤256/243)
  have bad := main.trans (mul_le_mul corr prodB
    (mul_nonneg (mul_nonneg (pos subU) (pos subH)) (pos subM)) (by norm_num))
  norm_num [cap] at bad

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- The Graham terminal-path bound on any closed component with unique
incoming ordinary factors. A terminal prime has no ordinary odd children. -/
theorem component_frontier {T : Finset ℕ} (β : ℕ → ℚ)
    (hT : ∀p∈T, p.Prime ∧ p≠2)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hb : ∀p∈T, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/(p-1:ℚ))
    (step : ∀p∈T, ∀q∈T, q∣p+1 → β q≠((q:ℚ)+1)/(q-1:ℚ) →
      (1+1/(q:ℚ))*β p≤β q) :
    ∃L : Finset ℕ, L⊆T ∧
      (∀p∈L, ∀q, q.Prime → q≠2 → q∣p+1 → q=3) ∧
      (∏p∈T,(((p:ℚ)+1)/p))≤∏q∈L,β q := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({3}:Finset ℕ)
  let L := T.filter (fun p => g p∉T)
  have subL : L⊆T := filter_subset _ _
  have gmem {p : ℕ} (hp : p∈T) (ng : g p≠1) : g p∈T := by
    obtain ⟨pr,n2,n3⟩ := (hg p).2.2.1 ng
    exact closed p hp (g p) pr n2 (by simpa using n3) (hg p).1
  have edges (p : ℕ) (hp : p∈T) (hm : g p∈T) : 2*(g p)≤p+1 :=
    two_mul_le (hT _ hm).1 (hT _ hm).2 (hT p hp).1 (hT p hp).2 (hg p).1
  refine ⟨L,subL,?_,?_⟩
  · intro p hp q pr n2 hd
    have ng := (mem_filter.mp hp).2
    have eq : g p=1 := by by_contra hn; exact ng (gmem (subL hp) hn)
    exact mem_singleton.mp ((hg p).2.1 eq q pr n2 hd)
  · have path : (∏p∈T,(1+1/(p:ℚ)))≤∏q∈L,β q := by
      apply path_bound g β T.card T rfl (fun p hp => (hT p hp).1.pos)
      · intro p hp gh
        have lo := (hT _ gh).1.two_le
        have lim := edges p hp gh
        omega
      · intro p hp r hr gh eq
        exact unique (g p) gh p hp r hr (hg p).1 (eq ▸ (hg r).1)
      · intro p hp
        exact (hb p hp).1
      · intro p hp gh
        by_cases eq : β (g p)=(((g p:ℕ):ℚ)+1)/((g p:ℕ)-1:ℚ)
        · rw [eq]
          exact (mul_le_mul_of_nonneg_left (hb p hp).2 (by positivity)).trans
            (B_step (hT _ gh).1.two_le (edges p hp gh))
        · exact step p hp (g p) gh (hg p).1 eq
    have ratios : (∏p∈T,(((p:ℚ)+1)/p))=∏p∈T,(1+1/(p:ℚ)) :=
      prod_congr rfl fun p hp => by
        have pn : (p:ℚ)≠0 := by exact_mod_cast (hT p hp).1.ne_zero
        rw [add_div,div_self pn]
    exact ratios.trans_le path

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private def lowWeight (no43 : Bool) (q : ℕ) : ℚ :=
  if q=11 then (if no43 then 180/163 else 28/25) else
  if q=43 then 77/75 else if q=109 then 165/163 else
  if q=383 then 256/255 else largeWeight q

private theorem low_le_large (no43 : Bool) (q : ℕ) : lowWeight no43 q≤largeWeight q := by
  by_cases e : q=11
  · subst q; cases no43 <;> decide +kernel
  by_cases f : q=43
  · subst q; cases no43 <;> decide +kernel
  by_cases h : q=109
  · subst q; cases no43 <;> decide +kernel
  by_cases m : q=383
  · subst q; cases no43 <;> decide +kernel
  simp [lowWeight,e,f,h,m]

private theorem low_bounds (mode : Bool) {p : ℕ} (pr : p.Prime) (n3 : p≠3) (n31 : p≠31) :
    1+1/(p:ℚ)≤lowWeight mode p ∧ lowWeight mode p≤cap p := by
  refine ⟨?_,(low_le_large mode p).trans (large_bounds pr n3 n31).2⟩
  by_cases e : p=11
  · subst p; cases mode <;> decide +kernel
  by_cases f : p=43
  · subst p; cases mode <;> decide +kernel
  by_cases h : p=109
  · subst p; cases mode <;> decide +kernel
  by_cases m : p=383
  · subst p; cases mode <;> decide +kernel
  simpa [lowWeight,e,f,h,m] using (large_bounds pr n3 n31).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem low_step (mode : Bool) {p q : ℕ} (pr : p.Prime) (n3 : p≠3) (n31 : p≠31)
    (n257 : p≠257) (n131 : p≠131) (n43 : mode=true → p≠43) (q3 : q≠3) (q31 : q≠31)
    (dvd : q∣p+1) (diff : lowWeight mode q≠cap q) :
    (1+1/(q:ℚ))*lowWeight mode p≤lowWeight mode q := by
  by_cases special : q=11 ∨ q=43 ∨ q=109 ∨ q=383
  · have chk : (∀k : Fin 16, (q*k.val-1).Prime → q*k.val-1≠257 → q*k.val-1≠131 →
        (mode=true → q*k.val-1≠43) →
        (1+1/(q:ℚ))*lowWeight mode (q*k.val-1)≤lowWeight mode q) ∧
        2≤16*q-1 ∧ (1+1/(q:ℚ))*cap (16*q-1)≤lowWeight mode q := by
      rcases special with rfl|rfl|rfl|rfl <;> cases mode <;> decide +kernel
    obtain ⟨k,hk⟩ := dvd
    have eq : p=q*k-1 := by omega
    by_cases low : k<16
    · have test := chk.1 ⟨k,low⟩
      change (q*k-1).Prime → q*k-1≠257 → q*k-1≠131 → (mode=true → q*k-1≠43) →
        (1+1/(q:ℚ))*lowWeight mode (q*k-1)≤lowWeight mode q at test
      rw [←eq] at test
      exact test pr n257 n131 n43
    · have le := Nat.mul_le_mul_left q (by omega : 16≤k)
      rw [Nat.mul_comm q 16] at le
      have bound := (low_bounds mode pr n3 n31).2.trans (cap_mono chk.2.1 (by omega))
      exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans chk.2.2
  · simp only [not_or] at special
    have same : lowWeight mode q=largeWeight q := by
      simp [lowWeight,special.1,special.2.1,special.2.2.1,special.2.2.2]
    rw [same] at diff ⊢
    exact (mul_le_mul_of_nonneg_left (low_le_large mode p) (by positivity)).trans
      (large_step pr n3 n31 q3 q31 dvd diff)

private theorem two_payer_mode (mode : Bool) {T : Finset ℕ} {z : ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hz : z∈T) (big : 508≤z ∨ z=383) (h11 : 11∈T) (no7 : 7∉T)
    (off43 : mode=true → 43∉T) (off127 : mode=false → 127∉T)
    (onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z) :
    (∏p∈T,(((p:ℚ)+1)/p))<9/8-1/32768 := by
  classical
  have no257 : 257∉T := by
    intro h
    have bad := onlyPay 257 h (by decide)
    omega
  have no131 : 131∉T := by
    intro h
    have bad := onlyPay 131 h (by decide)
    omega
  have hb {p : ℕ} (hp : p∈T) := low_bounds mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
  obtain ⟨L,subL,leaf,path⟩ := component_frontier (lowWeight mode)
    (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩) closed unique (fun _ h => hb h)
    (fun p hp q hq hd diff => low_step mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
      (fun eq => no257 (eq ▸ hp)) (fun eq => no131 (eq ▸ hp)) (fun m eq => off43 m (eq ▸ hp))
      (hT q hq).2.2.1 (hT q hq).2.2.2 hd diff)
  let U := L.erase z
  let M := U.erase 11
  have subU : U⊆T := (erase_subset _ _).trans subL
  have subM : M⊆T := (erase_subset _ _).trans subU
  have mform {q : ℕ} (hq : q∈M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c pr n2 hd
    have hU := mem_of_mem_erase hq
    have hL := mem_of_mem_erase hU
    have eq := leaf q hL c pr n2 hd
    rcases onlyPay q (subM hq) (eq ▸ hd) with e|e
    · exact (mem_erase.mp hq).1 e
    · exact (mem_erase.mp hU).1 e
  let β (p : ℕ) := if p=7 ∨ (p=127 ∧ mode=false) then (1:ℚ) else lowWeight mode p
  have same {q : ℕ} (hq : q∈M) : β q=lowWeight mode q := by
    apply if_neg
    rintro (eq|⟨eq,m⟩)
    · exact no7 (eq ▸ subM hq)
    · exact off127 m (eq ▸ subM hq)
  have mer := mersenne_bound β M (fun q h => (hT q (subM h)).1) (fun _ h => mform h)
    (fun q h => by rw [same h]; exact ⟨lt_of_lt_of_le (by positivity) (hb (subM h)).1,(hb (subM h)).2⟩)
    (by cases mode <;> decide +kernel)
  have special : β 3*β 7*β 31*β 127=(if mode then (96/95:ℚ) else 1) := by
    cases mode <;> decide +kernel
  have eqprod := prod_congr (s₁:=M) (s₂:=M) rfl fun _ h => same h
  rw [eqprod,special] at mer
  have bound_erase {V : Finset ℕ} (s : V⊆T) {w : ℕ} (hw : w∈T) :
      (∏q∈V,lowWeight mode q)≤lowWeight mode w*(∏q∈V.erase w,lowWeight mode q) := by
    by_cases hv : w∈V
    · exact le_of_eq (mul_prod_erase V (lowWeight mode) hv).symm
    · rw [erase_eq_of_notMem hv]
      have atw : 1≤lowWeight mode w := by
        have h : (0:ℚ)≤1/(w:ℚ) := by positivity
        linarith [(hb hw).1]
      have pos : 0≤∏q∈V,lowWeight mode q := prod_nonneg fun q h =>
        (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (s h)).1
      simpa using mul_le_mul_of_nonneg_right atw pos
  have zz : lowWeight mode z≤cap 508 := by
    rcases big with hi|rfl
    · exact (hb hz).2.trans (cap_mono (by decide) hi)
    · cases mode <;> decide +kernel
  have eleven : lowWeight mode 11=(if mode then (180/163:ℚ) else 28/25) := by cases mode <;> decide +kernel
  have pU : 0≤∏q∈U,lowWeight mode q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (subU h)).1
  have start := ((path.trans (bound_erase subL hz)).trans (mul_le_mul_of_nonneg_right zz pU))
  have second := (bound_erase subU h11).trans (mul_le_mul_of_nonneg_left mer
    ((by positivity : (0:ℚ)≤1+1/(11:ℚ)).trans (hb h11).1))
  rw [eleven] at second
  have final := start.trans (mul_le_mul_of_nonneg_left second (by norm_num [cap]))
  have numeric : cap 508*((if mode then (180/163:ℚ) else 28/25)*
      ((if mode then (96/95:ℚ) else 1)*(2048/2047)))<9/8-1/32768 := by
    cases mode <;> norm_num [cap]
  exact final.trans_lt numeric

/-- A component in the narrow window around nine eighths cannot have just
eleven and a large source prime as its 3-paying primes. -/
theorem no_large_with_eleven_at_nine_eighths {T : Finset ℕ} {z : ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hz : z∈T) (big : 508≤z ∨ z=383) (h11 : 11∈T)
    (onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z)
    (low : (9/8-1/32768:ℚ)≤∏p∈T,(((p:ℚ)+1)/p))
    (high : (∏p∈T,(((p:ℚ)+1)/p))≤9/8+1/32768) : False := by
  classical
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have one {p : ℕ} (hp : p∈T) : 1≤f p := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (hT p hp).1.pos
    dsimp [f]
    exact (le_div_iff₀ pos).mpr (by linarith)
  have subset_value {V : Finset ℕ} (v : V⊆T) : (∏p∈V,f p)≤∏p∈T,f p :=
    prod_le_prod_of_subset_of_one_le v (fun _ h => zero_le_one.trans (one (v h))) (fun _ h _ => one h)
  have no7 : 7∉T := by
    intro h7
    have one7 : ({7}:Finset ℕ)⊆T := by simpa using h7
    have bad := (subset_value one7).trans high
    norm_num [f] at bad
  by_cases n43 : 43∈T
  · have no127 : 127∉T := by
      intro h127
      have three : ({11,43,127}:Finset ℕ)⊆T := by
        simp only [insert_subset_iff,singleton_subset_iff]
        exact ⟨h11,n43,h127⟩
      have bad := (subset_value three).trans high
      norm_num [f,Finset.prod_insert] at bad
    exact (not_lt_of_ge low) (two_payer_mode false hT closed unique hz big h11 no7 (by simp) (fun _ => no127) onlyPay)
  · exact (not_lt_of_ge low) (two_payer_mode true hT closed unique hz big h11 no7 (fun _ => n43) (by simp) onlyPay)

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private def terminalWeight (no43 : Bool) (q : ℕ) : ℚ :=
  if q=11 then (if no43 then 10/9 else 64/57) else
  if q=43 then 176/171 else if q=257 then 172/171 else largeWeight q

private theorem term_bounds (mode : Bool) {p : ℕ} (pr : p.Prime) (n3 : p≠3) (n31 : p≠31) :
    1+1/(p:ℚ)≤terminalWeight mode p ∧ terminalWeight mode p≤largeWeight p := by
  by_cases x : p=11
  · subst p; cases mode <;> decide +kernel
  by_cases y : p=43
  · subst p; cases mode <;> decide +kernel
  by_cases w : p=257
  · subst p; cases mode <;> decide +kernel
  simp only [terminalWeight,if_neg x,if_neg y,if_neg w]
  exact ⟨(large_bounds pr n3 n31).1,le_rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem term_step (mode : Bool) {p q : ℕ} (pr : p.Prime) (n3 : p≠3) (n31 : p≠31)
    (n43 : mode=true → p≠43) (q3 : q≠3) (q31 : q≠31)
    (dvd : q∣p+1) (diff : terminalWeight mode q≠cap q) :
    (1+1/(q:ℚ))*terminalWeight mode p≤terminalWeight mode q := by
  by_cases special : q=11 ∨ q=43 ∨ q=257
  · have chk : (∀k : Fin 16, (q*k.val-1).Prime → (mode=true → q*k.val-1≠43) →
        (1+1/(q:ℚ))*terminalWeight mode (q*k.val-1)≤terminalWeight mode q) ∧
        2≤16*q-1 ∧ (1+1/(q:ℚ))*cap (16*q-1)≤terminalWeight mode q := by
      rcases special with rfl|rfl|rfl <;> cases mode <;> decide +kernel
    obtain ⟨k,hk⟩ := dvd
    have eq : p=q*k-1 := by omega
    by_cases low : k<16
    · have test := chk.1 ⟨k,low⟩
      change (q*k-1).Prime → (mode=true → q*k-1≠43) →
        (1+1/(q:ℚ))*terminalWeight mode (q*k-1)≤terminalWeight mode q at test
      rw [←eq] at test
      exact test pr n43
    · have le := Nat.mul_le_mul_left q (by omega : 16≤k)
      rw [Nat.mul_comm q 16] at le
      have capP := (term_bounds mode pr n3 n31).2.trans (large_bounds pr n3 n31).2
      have bound := capP.trans (cap_mono chk.2.1 (by omega))
      exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans chk.2.2
  · simp only [not_or] at special
    have same : terminalWeight mode q=largeWeight q := by
      simp [terminalWeight,special.1,special.2.1,special.2.2]
    rw [same] at diff ⊢
    exact (mul_le_mul_of_nonneg_left (term_bounds mode pr n3 n31).2 (by positivity)).trans
      (large_step pr n3 n31 q3 q31 dvd diff)

private theorem no_other_terminal (mode : Bool) {T : Finset ℕ} {z : ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (h11 : 11∈T) (no7 : 7∉T) (off43 : mode=true → 43∉T) (off127 : mode=false → 127∉T)
    (onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z)
    (child : ∃c, c.Prime ∧ c≠2 ∧ c≠3 ∧ c∣z+1) :
    (∏p∈T,(((p:ℚ)+1)/p))<9/8-1/32768 := by
  classical
  obtain ⟨c,pr,n2,n3,cd⟩ := child
  have hb {p : ℕ} (hp : p∈T) :
      1+1/(p:ℚ)≤terminalWeight mode p ∧ terminalWeight mode p≤cap p := by
    obtain ⟨lo,hi⟩ := term_bounds mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
    exact ⟨lo,hi.trans (large_bounds (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2).2⟩
  obtain ⟨L,subL,leaf,path⟩ := component_frontier (terminalWeight mode)
    (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩) closed unique (fun _ h => hb h)
    (fun p hp q hq hd diff => term_step mode (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
      (fun m eq => off43 m (eq ▸ hp)) (hT q hq).2.2.1 (hT q hq).2.2.2 hd diff)
  let M := L.erase 11
  have subM : M⊆T := (erase_subset _ _).trans subL
  have mform {q : ℕ} (hq : q∈M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro r rp r2 rd
    have hL := mem_of_mem_erase hq
    have eq := leaf q hL r rp r2 rd
    rcases onlyPay q (subM hq) (eq ▸ rd) with e|e
    · exact (mem_erase.mp hq).1 e
    · exact n3 (leaf z (e ▸ hL) c pr n2 cd)
  let β (p : ℕ) := if p=7 ∨ (p=127 ∧ mode=false) then (1:ℚ) else terminalWeight mode p
  have same {q : ℕ} (hq : q∈M) : β q=terminalWeight mode q := by
    apply if_neg
    rintro (eq|⟨eq,m⟩)
    · exact no7 (eq ▸ subM hq)
    · exact off127 m (eq ▸ subM hq)
  have mer := mersenne_bound β M (fun q h => (hT q (subM h)).1) (fun _ h => mform h)
    (fun q h => by rw [same h]; exact ⟨lt_of_lt_of_le (by positivity) (hb (subM h)).1,(hb (subM h)).2⟩)
    (by cases mode <;> decide +kernel)
  have special : β 3*β 7*β 31*β 127=(if mode then (96/95:ℚ) else 1) := by
    cases mode <;> decide +kernel
  have equalprod := prod_congr (s₁:=M) (s₂:=M) rfl fun _ h => same h
  rw [equalprod,special] at mer
  have factor : (∏q∈L,terminalWeight mode q)≤terminalWeight mode 11*(∏q∈M,terminalWeight mode q) := by
    by_cases hv : 11∈L
    · exact le_of_eq (mul_prod_erase L (terminalWeight mode) hv).symm
    · have eq : M=L := erase_eq_of_notMem hv
      rw [eq]
      have atw : 1≤terminalWeight mode 11 := by cases mode <;> decide +kernel
      have nonneg : 0≤∏q∈L,terminalWeight mode q := prod_nonneg fun q h =>
        (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (hb (subL h)).1
      simpa using mul_le_mul_of_nonneg_right atw nonneg
  have h11p : 0≤terminalWeight mode 11 := (by positivity : (0:ℚ)≤1+1/(11:ℚ)).trans (hb h11).1
  have final := (path.trans factor).trans (mul_le_mul_of_nonneg_left mer h11p)
  have numeric : terminalWeight mode 11*((if mode then (96/95:ℚ) else 1)*(2048/2047))<9/8-1/32768 := by
    cases mode <;> decide +kernel
  exact final.trans_lt numeric

/-- If a near-nine-eighths component spends exactly one ternary unit at
eleven and exactly one at another prime, this other prime is 47 or 191. -/
theorem second_nine_eighths_payer {T : Finset ℕ} {z : ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hz : z∈T) (hne : z≠11) (h11 : 11∈T) (vz : (z+1).factorization 3=1)
    (onlyPay : ∀p∈T, 3∣p+1 → p=11 ∨ p=z)
    (low : (9/8-1/32768:ℚ)≤∏p∈T,(((p:ℚ)+1)/p))
    (high : (∏p∈T,(((p:ℚ)+1)/p))≤9/8+1/32768) : z=47 ∨ z=191 := by
  classical
  have noLarge := fun (large : 508≤z ∨ z=383) =>
    no_large_with_eleven_at_nine_eighths hT closed unique hz large h11 onlyPay low high
  have small : z<508 := by by_contra! large; exact noLarge (Or.inl large)
  have n383 : z≠383 := fun eq => noLarge (Or.inr eq)
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have one {p : ℕ} (hp : p∈T) : 1≤f p := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (hT p hp).1.pos
    dsimp [f]
    exact (le_div_iff₀ pos).mpr (by linarith)
  have subset_value {V : Finset ℕ} (v : V⊆T) : (∏p∈V,f p)≤∏p∈T,f p :=
    prod_le_prod_of_subset_of_one_le v (fun _ h => zero_le_one.trans (one (v h))) (fun _ h _ => one h)
  have not7 : 7∉T := by
    intro h7
    have s : ({7}:Finset ℕ)⊆T := by simpa using h7
    have h := (subset_value s).trans high
    norm_num [f] at h
  have n5 : z≠5 := by
    intro eq
    have s : ({5}:Finset ℕ)⊆T := by simpa [eq] using hz
    have h := (subset_value s).trans high
    norm_num [f] at h
  have n23 : z≠23 := by
    rintro rfl
    have s : ({11,23}:Finset ℕ)⊆T := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨h11,hz⟩
    have h := (subset_value s).trans high
    norm_num [f,Finset.prod_insert] at h
  have terminal : ∀r∈(z+1).primeFactors, r=2 ∨ r=3 := by
    intro r hr
    by_contra! bad
    have other : ∃c, c.Prime ∧ c≠2 ∧ c≠3 ∧ c∣z+1 :=
      ⟨r,Nat.prime_of_mem_primeFactors hr,bad.1,bad.2,Nat.dvd_of_mem_primeFactors hr⟩
    by_cases h43 : 43∈T
    · have not127 : 127∉T := by
        intro h127
        have s : ({11,43,127}:Finset ℕ)⊆T := by
          simp only [insert_subset_iff,singleton_subset_iff]
          exact ⟨h11,h43,h127⟩
        have h := (subset_value s).trans high
        norm_num [f,Finset.prod_insert] at h
      exact (not_lt_of_ge low) (no_other_terminal false hT closed unique h11 not7 (by simp) (fun _ => not127) onlyPay other)
    · exact (not_lt_of_ge low) (no_other_terminal true hT closed unique h11 not7 (fun _ => h43) (by simp) onlyPay other)
  have sn : z+1≠0 := by omega
  have div3 : 3∣z+1 := by
    simpa only [pow_one] using
      (Nat.prime_three.pow_dvd_iff_le_factorization sn).mpr (show 1≤(z+1).factorization 3 by omega)
  obtain ⟨k,hk⟩ := div3
  obtain ⟨e,he⟩ : ∃e,k=2^e := by
    apply two_pow_of_no_odd_prime
    intro r pr n2 rd
    have rs : r∣z+1 := rd.trans (Dvd.intro_left 3 hk.symm)
    have r3 := (terminal r (Nat.mem_primeFactors.mpr ⟨pr,rs,sn⟩)).resolve_left n2
    subst r
    have square : 3^2∣z+1 := by
      rw [hk]
      simpa only [pow_two] using mul_dvd_mul (dvd_refl 3) rd
    have two := (Nat.prime_three.pow_dvd_iff_le_factorization sn).mp square
    omega
  have form : z+1=3*2^e := hk.trans (by rw [he])
  have short : e<8 := by
    by_contra! big
    have lower := Nat.pow_le_pow_right (by decide : 0<2) big
    norm_num at lower
    omega
  have finite : ∀i:Fin 8, let p:=3*2^i.val-1
      p.Prime → p≠2 → p≠5 → p≠11 → p≠23 → p≠383 → p=47 ∨ p=191 := by decide +kernel
  have answer := finite ⟨e,short⟩
  change (3*2^e-1).Prime → 3*2^e-1≠2 → 3*2^e-1≠5 → 3*2^e-1≠11 → 3*2^e-1≠23 →
      3*2^e-1≠383 → 3*2^e-1=47 ∨ 3*2^e-1=191 at answer
  rw [show 3*2^e-1=z by omega] at answer
  exact answer (hT _ hz).1 (hT _ hz).2.1 n5 hne n23 n383

/-- With exactly two valuation units in the component, its entire support
of 3-paying primes is eleven and one of the two specified terminal primes. -/
theorem classify_nine_eighths_component {T : Finset ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (h11 : 11∈T) (total : ∑p∈T,(p+1).factorization 3=2)
    (low : (9/8-1/32768:ℚ)≤∏p∈T,(((p:ℚ)+1)/p))
    (high : (∏p∈T,(((p:ℚ)+1)/p))≤9/8+1/32768) :
    ∃z∈T, (z=47 ∨ z=191) ∧ ∀p∈T, 3∣p+1 → p=11 ∨ p=z := by
  classical
  let v (p : ℕ) := (p+1).factorization 3
  let V := T.erase 11
  have split := sum_erase_add T v h11
  have at11 : v 11=1 := by decide +kernel
  change ∑p∈T,v p=2 at total
  change (∑p∈V,v p)+v 11=∑p∈T,v p at split
  have sumV : ∑p∈V,v p=1 := by omega
  obtain ⟨z,hz,hn⟩ : ∃z∈V, v z≠0 := by
    by_contra! zero
    have eq := sum_eq_zero zero
    omega
  have cap := (single_le_sum (f:=v) (fun i _ => Nat.zero_le _) hz).trans_eq sumV
  have vz : v z=1 := by omega
  have splitZ := sum_erase_add V v hz
  have empty : ∑p∈V.erase z,v p=0 := by omega
  have hzt := mem_of_mem_erase hz
  have nz := (mem_erase.mp hz).1
  have support (p : ℕ) (hp : p∈T) (hd : 3∣p+1) : p=11 ∨ p=z := by
    by_contra! other
    have remain : p∈V.erase z := mem_erase.mpr ⟨other.2,mem_erase.mpr ⟨other.1,hp⟩⟩
    have zero := (single_le_sum (f:=v) (fun i _ => Nat.zero_le _) remain).trans_eq empty
    have pos : 0<v p := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) hd
    omega
  exact ⟨z,hzt,second_nine_eighths_payer hT closed unique hzt nz h11 vz support low high,support⟩

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- A single 3-paying ordinary prime supports at most its path and the
Mersenne terminal paths. The possible terminal seven is separated. -/
theorem lone_payer_bound {T : Finset ℕ} {z : ℕ}
    (hT : ∀ p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀ p∈T, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀ q∈T, ∀ p∈T, ∀ r∈T, q∣p+1 → q∣r+1 → p=r)
    (hz : z∈T) (paid : 3∣z+1)
    (sole : ∀ p∈T, 3∣p+1 → p=z) :
    (∏ p∈T,(((p:ℚ)+1)/p)) ≤
      (if 1048576≤z then 1048577/1048575 else if z=5 then 112/85 else 9/8) *
        (if 7∈T then 96/77 else 1)*(96/95)*(2048/2047) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({3}:Finset ℕ)
  let L := T.filter (fun p => g p∉T)
  let M := L.erase z
  have subL : L⊆T := filter_subset _ _
  have subM : M⊆T := (erase_subset z L).trans subL
  have bnd {p : ℕ} (hp : p∈T) := large_bounds (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2
  have hgraph (p : ℕ) (hp : g p∈T) : g p≠1 := fun e => Nat.not_prime_one (e ▸ (hT (g p) hp).1)
  have path : (∏p∈T,(1+1/(p:ℚ)))≤∏q∈L,largeWeight q := by
    apply path_bound g largeWeight T.card T rfl (fun p hp => (hT p hp).1.pos)
    · intro p hp gq
      have pc := (hg p).2.2.1 (hgraph p gq)
      have le := two_mul_le pc.1 pc.2.1 (hT p hp).1 (hT p hp).2.1 (hg p).1
      have lo := pc.1.two_le
      omega
    · intro p hp r hr gh he
      exact unique (g p) gh p hp r hr (hg p).1 (he ▸ (hg r).1)
    · intro p hp
      exact (bnd hp).1
    · intro p hp gh
      by_cases eq : largeWeight (g p)=cap (g p)
      · rw [eq]
        have st := two_mul_le (hT _ gh).1 (hT _ gh).2.1 (hT _ hp).1 (hT _ hp).2.1 (hg p).1
        exact (mul_le_mul_of_nonneg_left (bnd hp).2 (by positivity)).trans (B_step (hT _ gh).1.two_le st)
      · exact large_step (hT _ hp).1 (hT _ hp).2.2.1 (hT _ hp).2.2.2
          (hT _ gh).2.2.1 (hT _ gh).2.2.2 (hg p).1 eq
  have mform {q : ℕ} (hq : q∈M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 div
    have ql := mem_of_mem_erase hq
    have out := (mem_filter.mp ql).2
    have eq : g q=1 := by
      by_contra hn
      obtain ⟨pc,n2,n3⟩ := (hg q).2.2.1 hn
      exact out (closed q (subM hq) (g q) pc n2 (by simpa using n3) (hg q).1)
    have c3 := mem_singleton.mp ((hg q).2.1 eq c hc h2 div)
    have qz := sole q (subM hq) (c3 ▸ div)
    exact (mem_erase.mp hq).1 qz
  let β (q : ℕ) := if q=7 ∧ 7∉T then (1:ℚ) else largeWeight q
  have same {q : ℕ} (hq : q∈M) : β q=largeWeight q := by
    apply if_neg
    exact fun ⟨eq,nh⟩ => nh (eq ▸ subM hq)
  have mer := mersenne_bound β M (fun q h => (hT q (subM h)).1) (fun _ h => mform h)
    (fun q h => by rw [same h]; exact ⟨lt_of_lt_of_le (by positivity) (bnd (subM h)).1,(bnd (subM h)).2⟩)
    (by by_cases s : 7∈T <;> simp [β,s] <;> decide +kernel)
  have special : β 3*β 7*β 31*β 127=(if 7∈T then 96/77 else 1)*(96/95) := by
    by_cases s : 7∈T <;> simp [β,s] <;> decide +kernel
  have equalprod := prod_congr (s₁:=M) (s₂:=M) rfl fun _ h => same h
  rw [equalprod,special] at mer
  have zpos : 1≤largeWeight z := by
    have nonneg : (0:ℚ)≤1/(z:ℚ) := by positivity
    linarith [(bnd hz).1]
  have remaining : (∏q∈L,largeWeight q)≤largeWeight z*(∏q∈M,largeWeight q) := by
    by_cases hl : z∈L
    · exact le_of_eq (mul_prod_erase L largeWeight hl).symm
    · have eq : M=L := erase_eq_of_notMem hl
      rw [eq]
      have nonneg : 0≤∏q∈L,largeWeight q := prod_nonneg fun q h =>
        (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (bnd (subL h)).1
      simpa using mul_le_mul_of_nonneg_right zpos nonneg
  have zbound : largeWeight z≤
      (if 1048576≤z then 1048577/1048575 else if z=5 then 112/85 else 9/8) := by
    by_cases huge : 1048576≤z
    · rw [if_pos huge]
      exact (bnd hz).2.trans ((cap_mono (by decide) huge).trans (by norm_num [cap]))
    rw [if_neg huge]
    by_cases eq : z=5
    · subst z; decide +kernel
    rw [if_neg eq]
    by_cases hi : 17≤z
    · exact (bnd hz).2.trans ((cap_mono (by decide) hi).trans (by norm_num [cap]))
    have facts : ∀q:Fin 17, q.val.Prime → q.val≠2 → q.val≠3 → q.val≠5 → 3∣q.val+1 →
        largeWeight q.val≤9/8 := by decide +kernel
    exact facts ⟨z,by omega⟩ (hT _ hz).1 (hT _ hz).2.1 (hT _ hz).2.2.1 eq paid
  have pp : 0≤∏q∈M,largeWeight q := prod_nonneg fun q h =>
    (by positivity : (0:ℚ)≤1+1/(q:ℚ)).trans (bnd (subM h)).1
  have upper := mul_le_mul zbound mer pp ((zero_le_one.trans zpos).trans zbound)
  calc
    _ = ∏p∈T,(1+1/(p:ℚ)) := prod_congr rfl fun p hp => by
      have pn : (p:ℚ)≠0 := by exact_mod_cast (hT p hp).1.ne_zero
      rw [add_div,div_self pn]
    _ ≤ _ := (path.trans remaining).trans (upper.trans_eq (by ring))

end E1052FiveLeaves

namespace E1052FiveLeaves

open Finset

/-- A component with abundance above 29/20 and exactly one paying prime must
spend that unit at five. -/
theorem lone_high_payer_is_five {T : Finset ℕ} {z : ℕ}
    (hT : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hz : z∈T) (paid : 3∣z+1) (sole : ∀p∈T, 3∣p+1 → p=z)
    (low : (29/20:ℚ)≤∏p∈T,(((p:ℚ)+1)/p)) : z=5 := by
  by_contra nf
  have b := low.trans (lone_payer_bound hT closed unique hz paid sole)
  by_cases large : 1048576≤z <;> by_cases seven : 7∈T <;> norm_num [large,seven,nf] at b

/-- No two-component split has one component with only one paying prime and
abundance close to 3/2, and another with abundance at most 13/10. -/
theorem no_one_four_components {Q T U : Finset ℕ} {z : ℕ}
    (hQ : ∀p∈Q, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (ts : T⊆Q) (us : U⊆Q) (cover : ∀p∈Q, p∈T ∨ p∈U)
    (tclosed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (backT : ∀q∈T, ∀p∈Q, q∣p+1 → p∈T)
    (backU : ∀q∈U, ∀p∈Q, q∣p+1 → p∈U)
    (hz : z∈T) (paid : 3∣z+1) (sole : ∀p∈T, 3∣p+1 → p=z)
    (h7 : 7∈Q) (h11 : 11∈Q) (h13 : 13∈Q) (h19 : 19∈Q)
    (lowT : (29/20:ℚ)≤∏p∈T,(((p:ℚ)+1)/p))
    (highT : (∏p∈T,(((p:ℚ)+1)/p))≤31/20)
    (highU : (∏p∈U,(((p:ℚ)+1)/p))≤13/10) : False := by
  classical
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have z5 := lone_high_payer_is_five (fun p h => hQ p (ts h)) tclosed unique hz paid sole lowT
  subst z
  have e11 : 11∈U := (cover 11 h11).resolve_left (fun e => by
    have eq := sole 11 e (by decide)
    omega)
  have subset_value {A V : Finset ℕ} (s : V⊆A) (aQ : A⊆Q) : (∏p∈V,f p)≤∏p∈A,f p := by
    have one {p : ℕ} (hp : p∈A) : 1≤f p := by
      have pos : 0<(p:ℚ) := by exact_mod_cast (hQ p (aQ hp)).1.pos
      dsimp [f]
      exact (le_div_iff₀ pos).mpr (by linarith)
    exact prod_le_prod_of_subset_of_one_le s
      (fun _ h => zero_le_one.trans (one (s h))) (fun _ h _ => one h)
  have seven := (cover 7 h7).resolve_right (fun s7 => by
    have s13 := backU 7 s7 13 h13 (by decide)
    have sub : ({7,11,13}:Finset ℕ)⊆U := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨s7,e11,s13⟩
    have bad := (subset_value sub us).trans highU
    norm_num [f,Finset.prod_insert] at bad)
  have thirteen := backT 7 seven 13 h13 (by decide)
  have nineteen := backT 5 hz 19 h19 (by decide)
  have sub : ({5,7,13,19}:Finset ℕ)⊆T := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hz,seven,thirteen,nineteen⟩
  have bad := (subset_value sub ts).trans highT
  norm_num [f,Finset.prod_insert] at bad

end E1052FiveLeaves

namespace E1052NoThree

open Finset EvenLayer
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

abbrev abundance (T : Finset ℕ) : ℚ := ∏p∈T,(((p:ℚ)+1)/p)
abbrev charge (T : Finset ℕ) : ℕ := ∑p∈T,(p+1).factorization 3

structure Graph (T : Finset ℕ) : Prop where
  ordinary : ∀p∈T, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31
  closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T
  unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r
  square : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1

theorem part_graph {a C : ℕ} {Q T : Finset ℕ}
    (ordinary : ∀p∈Q, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (part : Part Q (2^a+1) C T) : Graph T := by
  have K : ∀q : ℕ,q.Prime → q∣243 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow (e:=5) Nat.prime_three
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts (fun q h => ⟨(ordinary q h).1,(ordinary q h).2.1⟩) K E
  have off {q : ℕ} (n3 : q≠3) : q∉({3}:Finset ℕ) := by simpa using n3
  refine ⟨fun p h => ordinary p (part.sub h),?_,?_,?_⟩
  · intro p hp q pr n2 n3 dv
    have hq := child q pr n2 (off n3) p (part.sub hp) dv
    exact ((part.edge q hq p (part.sub hp) dv).mpr hp)
  · intro q hq p hp r hr
    obtain ⟨pr,n2,n3,_⟩ := ordinary q (part.sub hq)
    exact unique q pr n2 (off n3) p (part.sub hp) r (part.sub hr)
  · intro p hp q pr n2 n3 _ sq
    exact square q pr n2 (off n3) p (part.sub hp) (by simpa only [pow_two] using sq)

theorem assigned_eleven {Q T U : Finset ℕ} (t : T⊆Q) (u : U⊆Q) (cover : ∀p∈Q,p∈T ∨ p∈U)
    (pQ : ∀p∈Q,p.Prime)
    (back : ∀q∈U,∀p∈Q,q∣p+1 → p∈U)
    (h5 : 5∈Q) (h7 : 7∈Q) (h11 : 11∈Q) (h13 : 13∈Q) (h19 : 19∈Q)
    (small : abundance T≤9/8+1/32768) (large : abundance U≤27/16+1/32768) :
    11∈T ∧ 5∉T ∧ 7∉T := by
  classical
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have subval {A V : Finset ℕ} (iv : V⊆A) (aq : A⊆Q) : (∏p∈V,f p)≤abundance A := by
    have one {p : ℕ} (hp : p∈A) : 1≤f p := by
      have pos : 0<(p:ℚ) := by exact_mod_cast (pQ p (aq hp)).pos
      dsimp [f]; exact (le_div_iff₀ pos).mpr (by linarith)
    exact prod_le_prod_of_subset_of_one_le iv
      (fun _ h => zero_le_one.trans (one (iv h))) (fun _ h _ => one h)
  have no5 : 5∉T := by
    intro h
    have x := (subval (singleton_subset_iff.mpr h) t).trans small
    norm_num [f] at x
  have no7 : 7∉T := by
    intro h
    have x := (subval (singleton_subset_iff.mpr h) t).trans small
    norm_num [f] at x
  have five := (cover 5 h5).resolve_left no5
  have seven := (cover 7 h7).resolve_left no7
  have thirteen := back 7 seven 13 h13 (by decide)
  have nineteen := back 5 five 19 h19 (by decide)
  refine ⟨(cover 11 h11).resolve_right (fun eleven => ?_),no5,no7⟩
  have subset : ({5,7,11,13,19}:Finset ℕ)⊆U := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨five,seven,eleven,thirteen,nineteen⟩
  have x := (subval subset u).trans large
  norm_num [f,Finset.prod_insert] at x

theorem unique_payer_from_one {T : Finset ℕ} (fund : ∃p∈T,3∣p+1) (v : charge T=1) :
    ∃z∈T, 3∣z+1 ∧ ∀p∈T,3∣p+1 → p=z := by
  classical
  let w (p : ℕ) := (p+1).factorization 3
  obtain ⟨z,hz,dz⟩ := fund
  have posz : 0<w z := Nat.prime_three.factorization_pos_of_dvd (by omega : z+1≠0) dz
  have sum := sum_erase_add T w hz
  change ∑p∈T,w p=1 at v
  have empty : ∑p∈T.erase z,w p=0 := by omega
  refine ⟨z,hz,dz,?_⟩
  intro p hp dp
  by_contra ne
  have single := (single_le_sum (f:=w) (fun i _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,hp⟩)).trans_eq empty
  have pos : 0<w p := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
  omega

end E1052NoThree

namespace EvenLayer

/-- Both binary factors have a relative error of at most one part in 1048576. -/
private theorem narrow_binary_scale {b C : ℕ} (big : 51≤b)
    (shape : C=2^b+1 ∨ C=cubeFactor b) :
    ∃d : ℕ, 1048575*2^d≤1048576*C ∧ 1048576*C≤1048577*2^d := by
  have large : 1048576≤(2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0<2) (show 20≤b by omega)
  rcases shape with rfl | rfl
  · exact ⟨b,by omega,by omega⟩
  · refine ⟨2*b,?_⟩
    have deg : (2:ℕ)^(2*b)=(2^b)^2 := by rw [Nat.mul_comm 2 b,pow_mul]
    have val : cubeFactor b+2^b=(2^b)^2+1 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^b≠0 by positivity)
      unfold cubeFactor
      rw [hk]
      simp only [Nat.succ_eq_add_one,Nat.add_one_sub_one]
      ring
    have bound : 1048576*(2:ℕ)^b≤(2^b)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ large
    rw [deg]
    constructor <;> omega

private theorem narrow_charge {C d t : ℕ} {A m L U : ℚ} (j : ℕ)
    (low : (1048575:ℚ)*2^d≤1048576*(C:ℚ)) (high : (1048576:ℚ)*C≤1048577*2^d)
    (hA : 1≤A) (hA2 : A≤2) (value : A*(C:ℚ)=m*(2:ℚ)^t)
    (below : 1048576*m<1048575*(2:ℚ)^(j+2)) (above : 2097154*(2:ℚ)^j<1048576*m)
    (hL : 0≤L) (hU : 0≤U)
    (left : L*1048577*(2:ℚ)^(j+1)≤1048576*m)
    (right : 1048576*m≤U*1048575*(2:ℚ)^(j+1)) : L≤A ∧ A≤U := by
  have cp : (0:ℚ)≤C := by positivity
  have ep : (0:ℚ)<2^t := by positivity
  have dp : (0:ℚ)<2^d := by positivity
  have pos : (0:ℚ)<C := by linarith
  have atleast := le_mul_of_one_le_left cp hA
  have atmost := mul_le_mul_of_nonneg_right hA2 cp
  have lhs : ¬t+(j+2)≤d := by
    intro h
    have deg : (2:ℚ)^(t+(j+2))≤2^d := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at deg
    have vv := mul_lt_mul_of_pos_right below ep
    nlinarith only [atleast,value,low,deg,vv]
  have rhs : ¬d≤t+j := by
    intro h
    have deg : (2:ℚ)^d≤2^(t+j) := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at deg
    have vv := mul_lt_mul_of_pos_right above ep
    nlinarith only [atmost,value,high,deg,vv]
  have he : d=t+(j+1) := by omega
  rw [he,pow_add] at low high
  constructor
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    have h1 := mul_le_mul_of_nonneg_left high hL
    have h2 := mul_le_mul_of_nonneg_right left ep.le
    nlinarith only [h1,h2,value]
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    have h1 := mul_le_mul_of_nonneg_left low hU
    have h2 := mul_le_mul_of_nonneg_right right ep.le
    nlinarith only [h1,h2,value]

/-- Dyadic abundance windows for the four nonzero charge allocations of two components. -/
theorem two_charge_bands {b t v C : ℕ} {A : ℚ} (large : 51≤b)
    (shape : C=2^b+1 ∨ C=cubeFactor b) (lo : 1≤A) (hi : A≤2)
    (value : A*(C:ℚ)=(3:ℚ)^v*2^t) :
    (v=1 → (29/20:ℚ)≤A ∧ A≤31/20) ∧
    (v=2 → (9/8-1/32768:ℚ)≤A ∧ A≤9/8+1/32768) ∧
    (v=3 → A≤(27/16+1/32768:ℚ)) ∧ (v=4 → A≤(13/10:ℚ)) := by
  obtain ⟨d,l,u⟩ := narrow_binary_scale large shape
  have low : (1048575:ℚ)*2^d≤1048576*(C:ℚ) := by exact_mod_cast l
  have high : (1048576:ℚ)*C≤1048577*2^d := by exact_mod_cast u
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    exact narrow_charge 0 low high lo hi value (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rintro rfl
    exact narrow_charge 2 low high lo hi value (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rintro rfl
    exact (narrow_charge (L:=0) (U:=27/16+1/32768) 3 low high lo hi value
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · rintro rfl
    exact (narrow_charge (L:=0) (U:=13/10) 5 low high lo hi value
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

end EvenLayer

namespace E5RemainderLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime)

def abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
def cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Once the known nodes include every ternary donor, each remaining terminal
is Mersenne or has all of its odd successor factors in the known set. Two
different terminals use disjoint sets of these known nodes. -/
theorem remainder_bound {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (paid : ∀ p∈Q,3∣p+1 → p∈K)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,cap p)*(∏p∈M,cap p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈K,q∣p+1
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
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    have either : q=3 ∨ q∈K := by simpa [N] using (hg p).2.1 he q pr q2 hd
    rcases either with rfl|hk
    · exact False.elim ((mem_sdiff.mp hpR).2 (paid p (rQ hpR) hd))
    · exact hk
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr))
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

end E5RemainderLeaves

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

def smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}
def roots (K : Finset ℕ) : Finset ℕ := K.filter (fun q => ∀ p∈K,¬q∣p+1)

private theorem small_mersenne {p e : ℕ} (h : p.Prime) (eq : p+1=2^e)
    (small : p<2^29-1) : p∈smallMersenne := by
  have bound : e≤28 := by
    by_contra! large
    have w : (2:ℕ)^29≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pform : p=2^e-1 := by omega
  rw [pform] at h ⊢
  interval_cases e <;> first | decide +kernel | norm_num at h

private theorem cap_anti {p q : ℕ} (hp : 2≤p) (h : p≤q) : cap q≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast hp
  have b : (p:ℚ)≤q := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).2
  nlinarith

private theorem one_cap {p : ℕ} (h : 2≤p) : 1≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast h
  apply (one_le_div (by linarith : 0<(p:ℚ)-1)).2
  linarith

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

private theorem powers_form {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀ q, q.Prime → q≠2 → q∣p+1 → ¬q^2∣p+1) :
    let W := (p+1).primeFactors.erase 2
    p+1=2^(p+1).factorization 2*(∏ q∈W,q) := by
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with bad|good; exact False.elim (ne bad); omega
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have exp (q : ℕ) (hq : q∈(p+1).primeFactors.erase 2) : (p+1).factorization q=1 := by
    obtain ⟨h2, hf⟩ := mem_erase.mp hq
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have x := qp.factorization_pos_of_dvd pos d
    have y : ¬2≤(p+1).factorization q := fun high => simplicity q qp h2 d ((qp.pow_dvd_iff_le_factorization pos).2 high)
    omega
  have rem : (∏q∈(p+1).primeFactors.erase 2,q^(p+1).factorization q)=∏q∈(p+1).primeFactors.erase 2,q := by
    apply prod_congr rfl
    intro q hq
    rw [exp q hq,pow_one]
  have factor := mul_prod_erase (p+1).primeFactors (fun q:ℕ => q^(p+1).factorization q) htwo
  rw [all,rem] at factor
  exact factor.symm

/-- Finite checks over subsets of the available parent labels and binary
exponents at most 31 certify a numerical bound for a fixed known set. -/
theorem finite_upper {Q K D J : Finset ℕ} {hi : ℚ} (f : ℕ → ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (paid : ∀p∈Q,3∣p+1 → p∈K)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : abundance Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈roots K,2≤f k ∧ f k≤2^30)
    (mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p))
    (cert : ∀W∈(roots K).powerset, ∀ wn : W.Nonempty, ∀e : Fin 32,
      let p := 2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨
        p%3≠1 ∨ ¬p.Prime) :
    abundance Q ≤ abundance K*((∏q∈roots K,cap (f q))*((∏p∈J,cap p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := remainder_bound sub valid paid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ abundance K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  have resp (p : ℕ) (hp : p∈H) :
      ∃q∈roots K,q∣p+1 ∧ f q≤p := by
    obtain ⟨q,hq,qd⟩ := (support p hp).1
    have r := subH hp
    have pq := (mem_sdiff.mp r).1
    have pk := (mem_sdiff.mp r).2
    have vu:=valid p pq
    let W := (p+1).primeFactors.erase 2
    have wmem : q∈W := mem_erase.mpr ⟨(valid q (sub hq)).2.1,
      Nat.mem_primeFactors.mpr ⟨(valid q (sub hq)).1,qd,by omega⟩⟩
    have wn : W.Nonempty := ⟨q,wmem⟩
    have subW : W⊆roots K := by
      intro x hx
      obtain ⟨hne,hf⟩:=mem_erase.mp hx
      have d:=Nat.dvd_of_mem_primeFactors hf
      have hk: x∈K := (support p hp).2 x (Nat.prime_of_mem_primeFactors hf) hne d
      exact mem_filter.mpr ⟨hk,unused p hp x hk d⟩
    have form := powers_form vu.1 vu.2.1 (fun u pu u2 ud => by
      by_cases h3:u=3
      · subst u; exact False.elim (pk (paid p pq ud))
      · exact square p pq u pu u2 h3 ud)
    change p+1=2^(p+1).factorization 2*(∏q∈W,q) at form
    have mk := W.min'_mem wn
    have fr := sizes _ (subW mk)
    refine ⟨_,subW mk,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mk),?_⟩
    by_contra! lt
    have prodPositive : 0<∏q∈W,q := prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos)
    have bpow := Nat.mul_le_mul_left (2^(p+1).factorization 2) (show 1≤∏q∈W,q by omega)
    simp only [Nat.mul_one] at bpow
    have ep : (p+1).factorization 2<32 := by
      by_contra! hh
      have z := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have res := cert W (mem_powerset.mpr subW) wn ⟨_,ep⟩
    change f (W.min' wn)≤2^(p+1).factorization 2*(∏q∈W,q)-1 ∨ _ at res
    have eq : 2^(p+1).factorization 2*(∏q∈W,q)-1=p := by omega
    simp only [eq] at res
    have rem := ok p r
    have nzero : p%3≠0 := by
      intro h
      exact vu.2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three vu.1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have no3 : ¬3∣p+1 := fun h => pk (paid p pq h)
    have residue : p%3=1 := by omega
    rcases res with v|v|v|v|v|v
    · omega
    · exact rem.1 v
    · exact rem.2.1 v
    · exact (not_lt_of_ge rem.2.2) v
    · exact v residue
    · exact v vu.1
  choose! g gr gd ge using resp
  have inj : Set.InjOn g ↑H := by
    intro x hx y hy eq
    exact uniq x hx y hy (g x) (mem_filter.mp (gr x hx)).1 (gd x hx) (eq ▸ gd y hy)
  have im : H.image g⊆roots K := by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
    exact gr p hp
  have hpBound : (∏p∈H,cap p)≤∏q∈roots K,cap (f q) := by
    calc _ ≤ ∏p∈H,cap (f (g p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p hp).two_le))
          (fun p hp => cap_anti (sizes _ (gr p hp)).1 (ge p hp))
      _ = ∏x∈H.image g,cap (f x) := (prod_image (f:=fun x : ℕ => cap (f x)) inj).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le im
         (fun _ hx => zero_le_one.trans (one_cap (sizes _ (im hx)).1)) (fun _ hx _ => one_cap (sizes _ hx).1)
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
  have zeroRoots : 0≤∏p∈roots K,cap (f p) := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (sizes p hp).1))
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves

namespace E5Payer47
open Finset E5RemainderLeaves
private def upperLimit : ℚ := 9/8+1/(2:ℚ)^50

structure Inputs (Q : Finset ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  paid : ∀p∈Q,3∣p+1 → p=11 ∨ p=47
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : (9/8:ℚ)≤abundance Q
  high : abundance Q≤upperLimit

private theorem node8 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,47} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61,127} : Finset ℕ)) : False := by
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47} : Finset ℕ) := by
    rcases v.paid p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47} : Finset ℕ)) (D:=({3,5,7,31,61,127} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 424 else if x=47 then 424 else 2) sub ban v.valid confined v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node7 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,47,127} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61,751,1033} : Finset ℕ)) : False := by
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127} : Finset ℕ) := by
    rcases v.paid p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127} : Finset ℕ)) (D:=({3,5,7,31,61,751,1033} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 3723 else if x=47 then 3723 else if x=127 then 3723 else 2) sub ban v.valid confined v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node6 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,47,127,1033} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61,751} : Finset ℕ)) : False := by
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127,1033} : Finset ℕ) := by
    rcases v.paid p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127,1033} : Finset ℕ)) (D:=({3,5,7,31,61,751} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=127 then 6209 else if x=1033 then 6209 else 2) sub ban v.valid confined v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

private theorem node5 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,47,127} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61,751} : Finset ℕ)) : False := by
  by_cases h : 1033∈Q
  · apply node6 v ?_ ban
    rw [show ({11,47,127,1033} : Finset ℕ)=insert 1033 ({11,47,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node7 v sub
    rw [show ({3,5,7,31,61,751,1033} : Finset ℕ)=insert 1033 ({3,5,7,31,61,751} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node4 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,47,127,751} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61,6007} : Finset ℕ)) : False := by
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127,751} : Finset ℕ) := by
    rcases v.paid p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127,751} : Finset ℕ)) (D:=({3,5,7,31,61,6007} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 21342 else if x=127 then 21342 else if x=751 then 21342 else 2) sub ban v.valid confined v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem node3 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,47,127,751,6007} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)) : False := by
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,47,127,751,6007} : Finset ℕ) := by
    rcases v.paid p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,47,127,751,6007} : Finset ℕ)) (D:=({3,5,7,31,61} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 52316 else if x=127 then 52316 else if x=6007 then 52316 else 2) sub ban v.valid confined v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

private theorem node2 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,47,127,751} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)) : False := by
  by_cases h : 6007∈Q
  · apply node3 v ?_ ban
    rw [show ({11,47,127,751,6007} : Finset ℕ)=insert 6007 ({11,47,127,751} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node4 v sub
    rw [show ({3,5,7,31,61,6007} : Finset ℕ)=insert 6007 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

private theorem node1 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,47,127} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)) : False := by
  by_cases h : 751∈Q
  · apply node2 v ?_ ban
    rw [show ({11,47,127,751} : Finset ℕ)=insert 751 ({11,47,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node5 v sub
    rw [show ({3,5,7,31,61,751} : Finset ℕ)=insert 751 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

private theorem node0 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,47} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)) : False := by
  by_cases h : 127∈Q
  · apply node1 v ?_ ban
    rw [show ({11,47,127} : Finset ℕ)=insert 127 ({11,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node8 v sub
    rw [show ({3,5,7,31,61,127} : Finset ℕ)=insert 127 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

theorem exclusion {Q : Finset ℕ} (v : Inputs Q) (el : 11∈Q) (z : 47∈Q)
    (ban : Disjoint Q ({3,5,7,31,61}:Finset ℕ)) : False := by
  exact node0 v (by simp [insert_subset_iff,el,z]) ban

end E5Payer47

namespace E5Cubic191
open Finset E5RemainderLeaves
private def upperLimit : ℚ := 9/8+1/(2:ℚ)^50

structure Inputs (Q : Finset ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  paid : ∀p∈Q,3∣p+1 → p=11 ∨ p=191
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : (9/8:ℚ)≤abundance Q
  high : abundance Q≤upperLimit

private theorem node2 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,191} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,43,61} : Finset ℕ)) : False := by
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,191} : Finset ℕ) := by
    rcases v.paid p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,191} : Finset ℕ)) (D:=({3,5,7,31,43,61} : Finset ℕ)) (J:=({127,8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=11 then 420 else if x=191 then 420 else 2) sub ban v.valid confined v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

private theorem node1 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,43,191} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)) : False := by
  have confined (p : ℕ) (hp : p∈Q) (pay : 3∣p+1) : p∈({11,43,191} : Finset ℕ) := by
    rcases v.paid p hp pay with rfl|rfl <;> decide
  have bounded := E5RemainderLeaves.finite_upper (K:=({11,43,191} : Finset ℕ)) (D:=({3,5,7,31,61} : Finset ℕ)) (J:=({8191,131071,524287} : Finset ℕ))
    (fun x : ℕ => if x=43 then 1742 else if x=191 then 1742 else 2) sub ban v.valid confined v.closed v.unique v.square v.high
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (not_lt_of_ge v.lower) (bounded.trans_lt (by decide +kernel))

private theorem node0 {Q : Finset ℕ} (v : Inputs Q) (sub : ({11,191} : Finset ℕ) ⊆ Q)
    (ban : Disjoint Q ({3,5,7,31,61} : Finset ℕ)) : False := by
  by_cases h : 43∈Q
  · apply node1 v ?_ ban
    rw [show ({11,43,191} : Finset ℕ)=insert 43 ({11,191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨h,sub⟩
  · apply node2 v sub
    rw [show ({3,5,7,31,43,61} : Finset ℕ)=insert 43 ({3,5,7,31,61} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨h,ban⟩

theorem exclusion {Q : Finset ℕ} (v : Inputs Q) (el : 11∈Q) (z : 191∈Q)
    (ban : Disjoint Q ({3,5,7,31,61}:Finset ℕ)) : False := by
  exact node0 v (by simp [insert_subset_iff,el,z]) ban

end E5Cubic191

namespace EvenLayer

private theorem near_geometric_scale {b u C : ℕ} (big : 51≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) :
    2251799813685247*2^(b*(u-1))≤2251799813685248*C ∧ C≤2^(b*(u-1)) := by
  let B := (2:ℕ)^b
  let Y := (2:ℕ)^(b*(u-1))
  have split : b*u=b+b*(u-1) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [ht,Nat.succ_sub_one,Nat.mul_succ,Nat.add_comm]
  have eq : C*(B+1)=B*Y+1 := by simpa only [split,pow_add,B,Y] using shape
  have bbig : 2251799813685248≤B := Nat.pow_le_pow_right (by decide : 0<2) big
  have ybig : 1≤Y := Nat.one_le_pow _ 2 (by decide)
  have ybound := Nat.mul_le_mul_right Y (show 2251799813685247≤B by omega)
  have low : (B+1)*(2251799813685247*Y)≤(B+1)*(2251799813685248*C) := by
    nlinarith only [eq,ybound]
  have high : (B+1)*C≤(B+1)*Y := by nlinarith only [eq,ybig]
  exact ⟨Nat.le_of_mul_le_mul_left low (by positivity),Nat.le_of_mul_le_mul_left high (by positivity)⟩

private theorem quotient_charge {C d t : ℕ} {A m L U : ℚ} (j : ℕ)
    (low : (2251799813685247:ℚ)*2^d≤2251799813685248*(C:ℚ)) (high : (2251799813685248:ℚ)*C≤2251799813685248*2^d)
    (hA : 1≤A) (hA2 : A≤2) (value : A*(C:ℚ)=m*(2:ℚ)^t)
    (below : 2251799813685248*m<2251799813685247*(2:ℚ)^(j+2)) (above : 4503599627370496*(2:ℚ)^j<2251799813685248*m)
    (hL : 0≤L) (hU : 0≤U)
    (left : L*2251799813685248*(2:ℚ)^(j+1)≤2251799813685248*m)
    (right : 2251799813685248*m≤U*2251799813685247*(2:ℚ)^(j+1)) : L≤A ∧ A≤U := by
  have cp : (0:ℚ)≤C := by positivity
  have ep : (0:ℚ)<2^t := by positivity
  have dp : (0:ℚ)<2^d := by positivity
  have pos : (0:ℚ)<C := by linarith
  have atleast := le_mul_of_one_le_left cp hA
  have atmost := mul_le_mul_of_nonneg_right hA2 cp
  have lhs : ¬t+(j+2)≤d := by
    intro h
    have deg : (2:ℚ)^(t+(j+2))≤2^d := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at deg
    have vv := mul_lt_mul_of_pos_right below ep
    nlinarith only [atleast,value,low,deg,vv]
  have rhs : ¬d≤t+j := by
    intro h
    have deg : (2:ℚ)^d≤2^(t+j) := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at deg
    have vv := mul_lt_mul_of_pos_right above ep
    nlinarith only [atmost,value,high,deg,vv]
  have he : d=t+(j+1) := by omega
  rw [he,pow_add] at low high
  constructor
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    have h1 := mul_le_mul_of_nonneg_left high hL
    have h2 := mul_le_mul_of_nonneg_right left ep.le
    nlinarith only [h1,h2,value]
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    have h1 := mul_le_mul_of_nonneg_left low hU
    have h2 := mul_le_mul_of_nonneg_right right ep.le
    nlinarith only [h1,h2,value]


/-- One-sided abundance bounds for every odd geometric quotient. -/
theorem geometric_charge_bands {b u t v C : ℕ} {A : ℚ} (hb : 51≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (lo : 1≤A) (hi : A≤2)
    (value : A*(C:ℚ)=(3:ℚ)^v*2^t) :
    (v=1 → (29/20:ℚ)≤A ∧ A≤31/20) ∧
    (v=2 → (9/8:ℚ)≤A ∧ A≤9/8+1/(2:ℚ)^50) ∧
    (v=3 → A≤(27/16+1/32768:ℚ)) ∧ (v=4 → A≤(13/10:ℚ)) := by
  obtain ⟨l,r⟩ := near_geometric_scale hb hu shape
  let d := b*(u-1)
  have low : (2251799813685247:ℚ)*2^d≤2251799813685248*(C:ℚ) := by exact_mod_cast l
  have rn : (C:ℚ)≤(2:ℚ)^d := by exact_mod_cast r
  have high : (2251799813685248:ℚ)*C≤2251799813685248*2^d :=
    mul_le_mul_of_nonneg_left rn (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    exact quotient_charge 0 low high lo hi value (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rintro rfl
    exact quotient_charge 2 low high lo hi value (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rintro rfl
    exact (quotient_charge (L:=0) (U:=27/16+1/32768) 3 low high lo hi value
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · rintro rfl
    exact (quotient_charge (L:=0) (U:=13/10) 5 low high lo hi value
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

end EvenLayer

namespace E1052NoThree

open Finset EvenLayer
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/- The complementary base component, including a paying binary source prime,
for an arbitrary geometric quotient. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem base_for_quotient {a b k C : ℕ} {Q U : Finset ℕ}
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (even : Even b) (big : 51≤b) (hd : 1048576∣a) (shape : a=b*k)
    (formula : C*(2^b+1)=2^(b*k)+1) (u : Part Q (2^a+1) C U) :
    ∃T : Finset ℕ, Part Q (2^a+1) (2^b+1) T ∧ T∪U=Q ∧ Disjoint T U ∧
      ∃z∈T, 1048576≤z ∧ 3∣z+1 := by
  classical
  let S := 2^a+1
  let B := 2^b+1
  have factor : B*C=S := by
    change (2^b+1)*C=2^a+1
    rw [mul_comm,formula,←shape]
  have bd : B∣S := Dvd.intro _ factor
  have cd : C∣S := Dvd.intro_left _ factor
  have bs := even_binary_mod even
  have b3 : ¬3∣B := by change ¬3∣2^b+1; omega
  obtain ⟨T,ts,roots,edges,_,_,parents,_⟩ := component qp E bd b3
  have t : Part Q S B T := ⟨ts,roots,edges,parents⟩
  have us := u.sub
  have rs := u.root
  have ps := u.parent
  have q2 (p : ℕ) (h : p∈Q) : p.Prime ∧ p≠2 := ⟨(qp p h).1,(qp p h).2.1⟩
  have K : ∀q : ℕ,q.Prime → q∣243 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow (e:=5) Nat.prime_three
  obtain ⟨_,fromRoot,unique,_,sqs,_,_,_⟩ := facts q2 K E
  have off {q : ℕ} (n3 : q≠3) : q∉({3}:Finset ℕ) := by simpa using n3
  have dis := component_disjoint q2 ts us bd cd (show B*C∣S from factor ▸ dvd_refl _)
    (fun q h => sqs q (qp q h).1 (qp q h).2.1 (off (qp q h).2.2))
    (fun q h => unique q (qp q h).1 (qp q h).2.1 (off (qp q h).2.2)) roots rs parents ps
  let F : Fin 3→ℕ := ![B,C,1]
  let V : Fin 3→Finset ℕ := ![T,U,∅]
  have prod : (∏i,F i)=S := by simpa [F,Fin.prod_univ_three] using factor
  have ep : Part Q S 1 ∅ := by
    refine ⟨empty_subset _,?_,?_,?_⟩
    · intro q h _
      simp [(qp q h).1.ne_one]
    · intros; simp
    · intros; simp_all
  have parts : ∀i,Part Q S (F i) (V i) := by intro i; fin_cases i; exact t; exact u; exact ep
  have cover := cover_parts q2 prod parts (all_parents q2 E)
  have cover2 : T∪U=Q := by
    apply subset_antisymm (union_subset ts us)
    intro q h
    obtain ⟨i,hi⟩ := cover q h
    fin_cases i
    · exact mem_union_left _ hi
    · exact mem_union_right _ hi
    · exact False.elim (notMem_empty q hi)
  obtain ⟨z,pr,zB,zm⟩ := exists_prime_mod3 B bs
  have zn2 : z≠2 := by
    rintro rfl
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    change 2∣2^b+1 at zB
    rw [hj,pow_succ] at zB
    omega
  have zS := zB.trans bd
  have zq := fromRoot z pr zn2 (off (by omega)) zS
  have zt := (roots z zq zS).mpr zB
  have bigz := Nat.le_of_dvd (by omega : 0<z-1) (ExponentFiveStrip.large_source_order pr
    (lt_of_le_of_ne pr.two_le zn2.symm) hd zS)
  exact ⟨T,t,cover2,dis,z,zt,by omega,by omega⟩

end E1052NoThree

namespace E1052NoThree

open Finset EvenLayer E1052FiveLeaves

/-- Every proper geometric quotient of the binary source has zero ternary
charge throughout its ordinary-prime component. -/
theorem geometric_quotient_free {a b k C : ℕ} {Q U : Finset ℕ}
    (ordinary : ∀p∈Q, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31)
    (no61 : 61∉Q) (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (ea : Even a) (eb : Even b) (big : 51≤b) (hd : 1048576∣a) (hu : 2≤k)
    (shape : a=b*k) (formula : C*(2^b+1)=2^(b*k)+1) (u : Part Q (2^a+1) C U) :
    ∀p∈U, ¬3∣p+1 := by
  classical
  intro r hr paidR
  have ufund : ∃p∈U,3∣p+1 := ⟨r,hr,paidR⟩
  have qp (q : ℕ) (h : q∈Q) : q.Prime ∧ q≠2 ∧ q≠3 :=
    ⟨(ordinary q h).1,(ordinary q h).2.1,(ordinary q h).2.2.1⟩
  obtain ⟨T,t,uni,dis,z,zt,large,zpay⟩ := base_for_quotient qp E eb big hd shape formula u
  have gt := part_graph ordinary E t
  have gu := part_graph ordinary E u
  have cover (p : ℕ) (hp : p∈Q) : p∈T ∨ p∈U := mem_union.mp (uni.symm ▸ hp)
  have cover' (p : ℕ) (hp : p∈Q) : p∈U ∨ p∈T := (cover p hp).symm
  have backT (q : ℕ) (hq : q∈T) (p : ℕ) (hp : p∈Q) (d : q∣p+1) : p∈T :=
    (t.edge q (t.sub hq) p hp d).mp hq
  have backU (q : ℕ) (hq : q∈U) (p : ℕ) (hp : p∈Q) (d : q∣p+1) : p∈U :=
    (u.edge q (u.sub hq) p hp d).mp hq
  have ha : 10≤a := by
    have grow := Nat.mul_le_mul_left b (show 1≤k by omega)
    rw [Nat.mul_one,←shape] at grow
    omega
  obtain ⟨h5,h7⟩ := five_seven ha ordinary E
  obtain ⟨h13,h19⟩ := thirteen_nineteen ha ordinary E (t.sub zt) large zpay
  have h11 := eleven_of_large_payer ha ordinary E (t.sub zt) large zpay
  have total := ExponentFiveStrip.valuation_sum ea (fun p h => ⟨(qp p h).1,(qp p h).2.2⟩) E
  have sum : charge T+charge U=5 := by
    change (∑p∈T,(p+1).factorization 3)+(∑p∈U,(p+1).factorization 3)=5
    rw [←sum_union dis,uni]
    exact total
  have up {V : Finset ℕ} {p : ℕ} (hp : p∈V) (dv : 3∣p+1) : 1≤charge V := by
    have payment : 1≤(p+1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dv
    exact payment.trans (single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (fun q _ => Nat.zero_le _) hp)
  have posT := up zt zpay
  have posU : 1≤charge U := by obtain ⟨p,h,d⟩ := ufund; exact up h d
  have global := abundance_le (fun p hp => (qp p hp).1) E
  have bounded {V : Finset ℕ} (s : V⊆Q) : 1≤abundance V ∧ abundance V≤2 := by
    let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
    have one {p : ℕ} (hp : p∈Q) : 1≤f p := by
      have pos : 0<(p:ℚ) := by exact_mod_cast (qp p hp).1.pos
      dsimp [f]; exact (le_div_iff₀ pos).mpr (by linarith)
    refine ⟨?_,?_⟩
    · have emp := prod_le_prod_of_subset_of_one_le (f:=f) (empty_subset V)
        (fun p hp => False.elim (notMem_empty p hp)) (fun p hp _ => one (s hp))
      simpa [f] using emp
    · exact (prod_le_prod_of_subset_of_one_le (f:=f) s
        (fun p hp => zero_le_one.trans (one (s hp))) (fun p hp _ => one hp)).trans global
  have ratio : (2^b+1)*C=2^a+1 := by rw [mul_comm,formula,←shape]
  have bd : 2^b+1∣2^a+1 := Dvd.intro _ ratio
  have cd : C∣2^a+1 := Dvd.intro_left _ ratio
  have ma := even_binary_mod ea
  have no3 : ¬3∣2^a+1 := by omega
  obtain ⟨mT,balT⟩ := part_value qp E bd (fun d => no3 (d.trans bd)) t
  obtain ⟨mU,balU⟩ := part_value qp E cd (fun d => no3 (d.trans cd)) u
  change abundance T*((2^b+1:ℕ):ℚ)=(3:ℚ)^(charge T)*2^mT at balT
  change abundance U*(C:ℚ)=(3:ℚ)^(charge U)*2^mU at balU
  have wT := two_charge_bands big (Or.inl (rfl : 2^b+1=2^b+1)) (bounded t.sub).1 (bounded t.sub).2 balT
  have wU := geometric_charge_bands big hu formula (bounded u.sub).1 (bounded u.sub).2 balU
  have notT1 : charge T≠1 := by
    intro one
    obtain ⟨y,hy,py,sole⟩ := unique_payer_from_one ⟨z,zt,zpay⟩ one
    have lim := wT.1 one
    exact no_one_four_components ordinary t.sub u.sub cover gt.closed gt.unique backT backU hy py sole
      h7 h11 h13 h19 lim.1 lim.2 (wU.2.2.2 (by omega))
  have notU1 : charge U≠1 := by
    intro one
    obtain ⟨y,hy,py,sole⟩ := unique_payer_from_one ufund one
    have lim := wU.1 one
    exact no_one_four_components ordinary u.sub t.sub cover' gu.closed gu.unique backU backT hy py sole
      h7 h11 h13 h19 lim.1 lim.2 (wT.2.2.2 (by omega))
  by_cases cT : charge T=2
  · have lowT := wT.2.1 cT
    have ⟨eleven,_,_⟩ := assigned_eleven t.sub u.sub cover (fun p h => (qp p h).1) backU
      h5 h7 h11 h13 h19 lowT.2 (wU.2.2.1 (by omega))
    obtain ⟨x,_,which,support⟩ := classify_nine_eighths_component gt.ordinary gt.closed gt.unique
      eleven cT lowT.1 lowT.2
    have eq := support z zt zpay
    omega
  · have cU : charge U=2 := by omega
    have rawU := wU.2.1 cU
    have lowU : (9/8-1/32768:ℚ)≤abundance U ∧ abundance U≤9/8+1/32768 :=
      ⟨(by norm_num : (9/8-1/32768:ℚ)≤9/8).trans rawU.1,
       rawU.2.trans (by norm_num)⟩
    obtain ⟨eleven,n5,n7⟩ := assigned_eleven u.sub t.sub cover' (fun p h => (qp p h).1) backT
      h5 h7 h11 h13 h19 lowU.2 (wT.2.2.1 (by omega))
    obtain ⟨x,hx,which,support⟩ := classify_nine_eighths_component gu.ordinary gu.closed gu.unique
      eleven cU lowU.1 lowU.2
    have away : Disjoint U ({3,5,7,31,61}:Finset ℕ) := by
      apply disjoint_left.mpr
      intro p hp forbidden
      simp only [mem_insert,mem_singleton] at forbidden
      rcases forbidden with rfl|rfl|rfl|rfl|rfl
      · exact (gu.ordinary 3 hp).2.2.1 rfl
      · exact n5 hp
      · exact n7 hp
      · exact (gu.ordinary 31 hp).2.2.2 rfl
      · exact no61 (u.sub hp)
    rcases which with rfl|rfl
    · exact E5Payer47.exclusion
        ⟨fun p h => qp p (u.sub h),support,gu.closed,gu.unique,gu.square,rawU.1,rawU.2⟩ eleven hx away
    · exact E5Cubic191.exclusion
        ⟨fun p h => qp p (u.sub h),support,gu.closed,gu.unique,gu.square,rawU.1,rawU.2⟩ eleven hx away

end E1052NoThree

namespace E5ExactLevels

open Finset

/-- Component form of the exclusion of a ternary charge in a geometric quotient. -/
abbrev QuotientFreedom : Prop :=
  ∀ {a b u C : ℕ} {Q U : Finset ℕ},
    (∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31) → 61∉Q →
    (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p) →
    Even a → Even b → 51≤b → 1048576∣a → 2≤u → a=b*u →
    C*(2^b+1)=2^(b*u)+1 → EvenLayer.Part Q (2^a+1) C U →
    ∀p∈U,¬3∣p+1

theorem forced_mersenne (free : QuotientFreedom) {a b u : ℕ} {Q : Finset ℕ}
    (ordinary : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31) (no61 : 61∉Q)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (ea : Even a) (eb : Even b) (big : 51≤b) (hd : 1048576∣a)
    (hu : 2≤u) (shape : a=b*u) (ou : Odd u) : (2^(b+1)-1 : ℕ).Prime := by
  have qp (p : ℕ) (hp : p∈Q) : p.Prime ∧ p≠2 ∧ p≠3 :=
    ⟨(ordinary p hp).1,(ordinary p hp).2.1,(ordinary p hp).2.2.1⟩
  have dvd : (2^b+1 : ℕ)∣2^(b*u)+1 := by
    simpa only [one_pow,←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨C,hC⟩ := dvd
  have factor : C*(2^b+1)=2^(b*u)+1 := by rw [hC,Nat.mul_comm]
  have cs : C∣2^a+1 := by rw [shape,hC]; exact dvd_mul_left _ _
  have source := EvenLayer.even_binary_mod ea
  have c3 : ¬3∣C := fun h => (show ¬3∣2^a+1 by omega) (h.trans cs)
  obtain ⟨U,sub,roots,edge,_,parent,payer⟩ :=
    EvenLayer.charged_or_mersenne qp E cs c3 eb (by omega) hu factor
  have part : EvenLayer.Part Q (2^a+1) C U := ⟨sub,roots,edge,parent⟩
  rcases payer with ⟨p,hp,pay⟩ | mersenne
  · exact False.elim ((free ordinary no61 E ea eb big hd hu shape factor part p hp) pay)
  · exact (ordinary _ (sub mersenne)).1

/-- A residue equal to half its modulus fixes an odd geometric multiplier.
If the Mersenne exponent B+1 is composite only multiplier one survives. -/
theorem level_bound (free : QuotientFreedom) {B : ℕ} (bigB : 51≤B)
    (evenB : Even B) (baseDiv : 1048576∣B) (blocked : ¬(B+1).Prime)
    (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeat3 : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (val3 : n.factorization 3=5)
    (residue : padicValNat 2 n%(2*B)=B) : padicValNat 2 n≤B := by
  let a := padicValNat 2 n
  let j := a/(2*B)
  let u := 2*j+1
  have modrep := Nat.mod_add_div a (2*B)
  change a%(2*B)=B at residue
  rw [residue] at modrep
  have form : a=B*u := calc
    a = B+(2*B)*j := modrep.symm
    _ = _ := by dsimp [u]; ring
  have odd : Odd u := ⟨j,rfl⟩
  have dB : B∣a := ⟨u,form⟩
  have hd : 1048576∣a := baseDiv.trans dB
  change a≤B
  by_contra! large
  have more : 2≤u := by
    by_contra! low
    have bound := Nat.mul_le_mul_left B (by omega : u≤1)
    rw [mul_one,←form] at bound
    omega
  obtain ⟨Q,qQ,_,ea,E⟩ := ExponentFiveStrip.stripped_unitary n perfect repeat3 val3 hd
  have ordinary (p : ℕ) (hp : p∈Q) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠31 :=
    ⟨(qQ p hp).2.1,(qQ p hp).2.2.1,(qQ p hp).2.2.2.1,(qQ p hp).2.2.2.2.1⟩
  have no61 : 61∉Q := fun h => (qQ 61 h).2.2.2.2.2 rfl
  have prime := forced_mersenne free ordinary no61 E ea evenB bigB hd more form odd
  exact blocked (Nat.prime_of_pow_sub_one_prime (by omega) prime).2

end E5ExactLevels

namespace E5ExactLevels

/-- Exact Fermat-level 20 child, with an explicit uniform bound. -/
theorem exact_H1 (free : QuotientFreedom) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  refine ⟨2^20,?_⟩
  intro n perfect repeat3 val3 residue
  refine level_bound free (B:=2^20) (by decide) (by decide) (by decide) ?_ n perfect repeat3 val3 ?_
  · exact Nat.not_prime_of_dvd_of_lt (show 17∣(2^20+1 : ℕ) by norm_num) (by decide) (by decide)
  · simpa only [show 2*(2:ℕ)^20=2^21 by decide] using residue

end E5ExactLevels

theorem OMAParent.parentSolution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  exact E5ExactLevels.exact_H1 E1052NoThree.geometric_quotient_free

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1
  obtain ⟨A, hA⟩ := OMAParent.parentSolution
  refine ⟨A, fun n => ?_⟩
  intros
  apply hA n <;> first | assumption | exact Or.inl ‹_› | exact Or.inr (Or.inl ‹_›) | exact Or.inr (Or.inr ‹_›)
