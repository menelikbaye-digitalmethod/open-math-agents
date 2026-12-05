import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-! Pure exponents in the seventh-power core. Geometric component and remainder estimates adapt @VestigeClub (#45124). The finite exclusions adapt @aroth01 (#42246) and our level-24 proof (#47618). -/

/-! Exact bound for the seventh-power core at level 24. The geometric component lemmas are from PR #45124. The prime-window enumeration adapts PR #42246. -/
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


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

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


def layerIndex (b i : ℕ) : ℕ := b*3^i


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

end E5ComponentCharge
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
end ExponentFiveStrip
namespace E1052NoThree

open Finset EvenLayer
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

abbrev abundance (T : Finset ℕ) : ℚ := ∏p∈T,(((p:ℚ)+1)/p)
abbrev charge (T : Finset ℕ) : ℕ := ∑p∈T,(p+1).factorization 3
end E1052NoThree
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

/-! A finite prime-window checker for one of the two components.
The path bound and enumeration adapt @aroth01's #42246. -/
namespace SevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))


def hint (p : ℕ) : ℕ := (if Nat.blt p 2303 then (if Nat.blt p 535 then (if Nat.blt p 187 then (if Nat.blt p 93 then (if Nat.blt p 39 then (if Nat.blt p 25 then (if Nat.blt p 15 then 3 else (if Nat.blt p 21 then 3 else 3)) else (if Nat.blt p 33 then (if Nat.blt p 27 then 5 else 3) else (if Nat.blt p 35 then 3 else 5))) else (if Nat.blt p 65 then (if Nat.blt p 55 then (if Nat.blt p 51 then 3 else 3) else (if Nat.blt p 63 then 5 else 3)) else (if Nat.blt p 85 then (if Nat.blt p 77 then 5 else 7) else (if Nat.blt p 87 then 5 else 3)))) else (if Nat.blt p 141 then (if Nat.blt p 121 then (if Nat.blt p 95 then 3 else (if Nat.blt p 111 then 5 else 3)) else (if Nat.blt p 133 then (if Nat.blt p 123 then 11 else 3) else (if Nat.blt p 135 then 7 else 3))) else (if Nat.blt p 161 then (if Nat.blt p 145 then (if Nat.blt p 143 then 3 else 11) else (if Nat.blt p 155 then 5 else 5)) else (if Nat.blt p 175 then (if Nat.blt p 171 then 7 else 3) else (if Nat.blt p 185 then 5 else 5))))) else (if Nat.blt p 351 then (if Nat.blt p 253 then (if Nat.blt p 207 then (if Nat.blt p 203 then 11 else (if Nat.blt p 205 then 7 else 5)) else (if Nat.blt p 243 then (if Nat.blt p 215 then 3 else 5) else (if Nat.blt p 247 then 3 else 13))) else (if Nat.blt p 287 then (if Nat.blt p 261 then (if Nat.blt p 255 then 11 else 3) else (if Nat.blt p 267 then 3 else 3)) else (if Nat.blt p 323 then (if Nat.blt p 305 then 7 else 5) else (if Nat.blt p 343 then 17 else 7)))) else (if Nat.blt p 411 then (if Nat.blt p 375 then (if Nat.blt p 365 then 3 else (if Nat.blt p 371 then 5 else 7)) else (if Nat.blt p 395 then (if Nat.blt p 381 then 3 else 3) else (if Nat.blt p 407 then 5 else 11))) else (if Nat.blt p 511 then (if Nat.blt p 495 then (if Nat.blt p 415 then 3 else 5) else (if Nat.blt p 507 then 3 else 3)) else (if Nat.blt p 515 then (if Nat.blt p 513 then 7 else 3) else (if Nat.blt p 527 then 5 else 17)))))) else (if Nat.blt p 1375 then (if Nat.blt p 917 then (if Nat.blt p 763 then (if Nat.blt p 611 then (if Nat.blt p 543 then 5 else (if Nat.blt p 575 then 3 else 5)) else (if Nat.blt p 703 then (if Nat.blt p 687 then 13 else 3) else (if Nat.blt p 731 then 19 else 17))) else (if Nat.blt p 791 then (if Nat.blt p 767 then (if Nat.blt p 765 then 7 else 3) else (if Nat.blt p 785 then 13 else 5)) else (if Nat.blt p 815 then (if Nat.blt p 803 then 7 else 11) else (if Nat.blt p 845 then 5 else 5)))) else (if Nat.blt p 1071 then (if Nat.blt p 1015 then (if Nat.blt p 973 then 7 else (if Nat.blt p 975 then 7 else 3)) else (if Nat.blt p 1027 then (if Nat.blt p 1023 then 5 else 3) else (if Nat.blt p 1055 then 13 else 5))) else (if Nat.blt p 1127 then (if Nat.blt p 1083 then (if Nat.blt p 1081 then 3 else 23) else (if Nat.blt p 1115 then 3 else 5)) else (if Nat.blt p 1205 then (if Nat.blt p 1145 then 7 else 5) else (if Nat.blt p 1295 then 5 else 5))))) else (if Nat.blt p 1835 then (if Nat.blt p 1535 then (if Nat.blt p 1463 then (if Nat.blt p 1407 then 5 else (if Nat.blt p 1461 then 3 else 3)) else (if Nat.blt p 1503 then (if Nat.blt p 1501 then 7 else 19) else (if Nat.blt p 1527 then 3 else 3))) else (if Nat.blt p 1631 then (if Nat.blt p 1547 then (if Nat.blt p 1541 then 5 else 23) else (if Nat.blt p 1625 then 7 else 5)) else (if Nat.blt p 1691 then (if Nat.blt p 1673 then 7 else 7) else (if Nat.blt p 1727 then 19 else 11)))) else (if Nat.blt p 2163 then (if Nat.blt p 2047 then (if Nat.blt p 1983 then (if Nat.blt p 1947 then 5 else 3) else (if Nat.blt p 2031 then 3 else 3)) else (if Nat.blt p 2067 then (if Nat.blt p 2065 then 23 else 5) else (if Nat.blt p 2073 then 3 else 3))) else (if Nat.blt p 2195 then (if Nat.blt p 2173 then (if Nat.blt p 2167 then 3 else 11) else (if Nat.blt p 2175 then 41 else 3)) else (if Nat.blt p 2285 then (if Nat.blt p 2255 then 5 else 5) else (if Nat.blt p 2291 then 5 else 29))))))) else (if Nat.blt p 12015 then (if Nat.blt p 4335 then (if Nat.blt p 3215 then (if Nat.blt p 2921 then (if Nat.blt p 2537 then (if Nat.blt p 2321 then 7 else (if Nat.blt p 2375 then 11 else 5)) else (if Nat.blt p 2793 then (if Nat.blt p 2751 then 43 else 3) else (if Nat.blt p 2815 then 3 else 5))) else (if Nat.blt p 3055 then (if Nat.blt p 3007 then (if Nat.blt p 3003 then 23 else 3) else (if Nat.blt p 3047 then 31 else 11)) else (if Nat.blt p 3095 then (if Nat.blt p 3071 then 5 else 37) else (if Nat.blt p 3101 then 5 else 7)))) else (if Nat.blt p 3895 then (if Nat.blt p 3293 then (if Nat.blt p 3245 then 5 else (if Nat.blt p 3263 then 5 else 13)) else (if Nat.blt p 3437 then (if Nat.blt p 3383 then 37 else 17) else (if Nat.blt p 3455 then 7 else 5))) else (if Nat.blt p 4095 then (if Nat.blt p 3903 then (if Nat.blt p 3901 then 5 else 47) else (if Nat.blt p 4063 then 3 else 17)) else (if Nat.blt p 4135 then (if Nat.blt p 4131 then 3 else 3) else (if Nat.blt p 4223 then 5 else 41))))) else (if Nat.blt p 6767 then (if Nat.blt p 5587 then (if Nat.blt p 4511 then (if Nat.blt p 4347 then 3 else (if Nat.blt p 4505 then 3 else 5)) else (if Nat.blt p 4607 then (if Nat.blt p 4571 then 13 else 7) else (if Nat.blt p 5075 then 17 else 5))) else (if Nat.blt p 6095 then (if Nat.blt p 5855 then (if Nat.blt p 5631 then 37 else 3) else (if Nat.blt p 6015 then 5 else 3)) else (if Nat.blt p 6503 then (if Nat.blt p 6335 then 5 else 5) else (if Nat.blt p 6587 then 7 else 7)))) else (if Nat.blt p 9215 then (if Nat.blt p 8127 then (if Nat.blt p 7803 then (if Nat.blt p 7791 then 67 else 3) else (if Nat.blt p 7807 then 3 else 37)) else (if Nat.blt p 8671 then (if Nat.blt p 8381 then 3 else 17) else (if Nat.blt p 9143 then 13 else 41))) else (if Nat.blt p 11263 then (if Nat.blt p 9755 then (if Nat.blt p 9503 then 5 else 13) else (if Nat.blt p 11175 then 5 else 3)) else (if Nat.blt p 11711 then (if Nat.blt p 11705 then 7 else 5) else (if Nat.blt p 12013 then 7 else 41)))))) else (if Nat.blt p 31213 then (if Nat.blt p 18023 then (if Nat.blt p 13823 then (if Nat.blt p 12395 then (if Nat.blt p 12191 then 3 else (if Nat.blt p 12287 then 73 else 11)) else (if Nat.blt p 13517 then (if Nat.blt p 13175 then 5 else 5) else (if Nat.blt p 13715 then 7 else 5))) else (if Nat.blt p 16521 then (if Nat.blt p 16255 then (if Nat.blt p 15615 then 23 else 3) else (if Nat.blt p 16383 then 5 else 3)) else (if Nat.blt p 16895 then (if Nat.blt p 16525 then 3 else 5) else (if Nat.blt p 17343 then 5 else 3)))) else (if Nat.blt p 24027 then (if Nat.blt p 19511 then (if Nat.blt p 18431 then 67 else (if Nat.blt p 19007 then 7 else 83)) else (if Nat.blt p 22527 then (if Nat.blt p 22351 then 109 else 7) else (if Nat.blt p 23411 then 3 else 41))) else (if Nat.blt p 25145 then (if Nat.blt p 24383 then (if Nat.blt p 24031 then 3 else 7) else (if Nat.blt p 24575 then 37 else 5)) else (if Nat.blt p 27035 then (if Nat.blt p 26015 then 5 else 5) else (if Nat.blt p 29267 then 5 else 7))))) else (if Nat.blt p 45055 then (if Nat.blt p 33527 then (if Nat.blt p 32761 then (if Nat.blt p 31215 then 7 else (if Nat.blt p 32511 then 3 else 3)) else (if Nat.blt p 32767 then (if Nat.blt p 32763 then 181 else 3) else (if Nat.blt p 33043 then 7 else 173))) else (if Nat.blt p 36863 then (if Nat.blt p 36047 then (if Nat.blt p 36041 then 13 else 23) else (if Nat.blt p 36575 then 11 else 5)) else (if Nat.blt p 40553 then (if Nat.blt p 38015 then 191 else 5) else (if Nat.blt p 44703 then 107 else 3)))) else (if Nat.blt p 54071 then (if Nat.blt p 49151 then (if Nat.blt p 48063 then (if Nat.blt p 48055 then 5 else 5) else (if Nat.blt p 49145 then 3 else 5)) else (if Nat.blt p 50687 then (if Nat.blt p 49565 then 23 else 5) else (if Nat.blt p 52031 then 7 else 7))) else (if Nat.blt p 62427 then (if Nat.blt p 55295 then (if Nat.blt p 54863 then 139 else 83) else (if Nat.blt p 58535 then 5 else 5)) else (if Nat.blt p 65523 then (if Nat.blt p 65023 then 3 else 7) else (if Nat.blt p 65535 then 3 else 3))))))))
def comp (p : ℕ) : Bool :=
  let d := hint p
  Nat.blt 1 d && Nat.blt d p && (p % d == 0)
/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 2 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 2 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 6).filter (fun j => (3 ^ j * S) % 3 ^ 6 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

structure Spec where
  charge : ℕ
  scale : ℕ
  base : Bool
  deriving DecidableEq

def weight (P : Finset ℕ) : ℚ := ∏p∈P,(1+1/(p:ℚ))
def padding (m : Spec) := 3^(5-m.charge)
def upOkA (m : Spec) (Pi S : ℕ) := Nat.blt (3^m.charge*262145*Pi) (262144*m.scale*S)
def upOk (m : Spec) (X : List ℕ) := upOkA m X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4 else 5

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/

def ledgerLeft (m : Spec) (X : List ℕ) := ledgerLeftA (padding m * succProd X)
def lowOkA (m : Spec) (O : List ℕ) (S Pi N : ℕ) :=
  Nat.ble 5 N && Nat.blt
    (262145*m.scale*S*(N+1)^(O.length+ledgerLeftA (padding m*S)+1))
    (3^m.charge*262144*Pi*(N-1)^(O.length+ledgerLeftA (padding m*S))*(N-3))
def lowOk (m : Spec) (X : List ℕ) (N : ℕ) := lowOkA m (opens X) (succProd X) X.prod N
structure Ctx (P : Finset ℕ) (m : Spec) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1

  led : ¬ 3^6 ∣ ∏ p∈P,(p+1)
  cap : ¬ 3^6 ∣ padding m * ∏ p∈P,(p+1)
  root : m.base=true → ∃r∈P,1048576≤r ∧ 3∣r+1
  lower : (3:ℚ)^m.charge*262144 ≤ 262145*(m.scale:ℚ)*weight P
  upper : 262144*(m.scale:ℚ)*weight P ≤ (3:ℚ)^m.charge*262145
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)


theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p≠2) : comp p=false  := by
  by_contra h
  unfold comp at h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega
theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 2)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 2 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 2 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.


def reserveOk (m : Spec) (X : List ℕ) (S : ℕ) : Bool :=
  ((padding m*S)%729 == 0) ||
    (m.base && (padding m*S)%243 == 0 && !(X.any (fun x => Nat.ble 1048576 x)))

theorem reserve_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk m X (succProd X) = true) : False := by
  simp only [reserveOk,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  rcases hc with full | ⟨⟨base,used⟩,outside⟩
  · have d := prod_mul_dvd h.1 h.2.1 (T:=∅) (Finset.empty_subset _) (by simp)
    simp only [Finset.prod_empty,one_mul] at d
    exact C.cap ((Nat.dvd_of_mod_eq_zero full).trans (Nat.mul_dvd_mul_left _ d))
  · obtain ⟨r,hr,big,d3⟩ := C.root base
    have nr : r ∉ X := by
      intro hin
      have hit : X.any (fun x => Nat.ble 1048576 x) = true :=
        List.any_eq_true.mpr ⟨r,hin,Nat.ble_eq.mpr big⟩
      simp [hit] at outside
    have d := prod_mul_dvd h.1 h.2.1 (T:={r}) (Finset.singleton_subset_iff.mpr hr)
      (fun x hx => (Finset.mem_singleton.mp hx) ▸ nr)
    rw [Finset.prod_singleton] at d
    have d' := Nat.mul_dvd_mul d3 (Nat.dvd_of_mod_eq_zero used)
    rw [mul_left_comm (r+1)] at d'
    exact C.cap (d'.trans (Nat.mul_dvd_mul_left _ d))
theorem cand_mem {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX hc2 fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 6 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp


theorem partial_weight {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) : (succProd X:ℚ)/X.prod ≤ weight P := by
  have pos : ∀x∈X,0<x := fun x hx => (C.hP x (h.1 x hx)).1.pos
  have sub : X.toFinset ⊆ P := fun x hx => h.1 x (List.mem_toFinset.mp hx)
  unfold weight
  rw [←weight_list X pos,←List.prod_toFinset _ h.2.1]
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p hp; positivity
  · intro p hp _; have : (0:ℚ) ≤ 1 / (p:ℚ) := by positivity
    linarith

theorem up_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (chk : upOk m X = true) : False := by
  have pos : (0:ℚ)<X.prod := by exact_mod_cast List.prod_pos (fun x hx => (C.hP x (h.1 x hx)).1.pos)
  have lim := (mul_le_mul_of_nonneg_left (partial_weight C h)
      (by positivity : 0≤262144*(m.scale:ℚ))).trans C.upper
  rw [←mul_div_assoc,div_le_iff₀ pos] at lim
  have v := Nat.blt_eq.mp chk
  exact (not_lt_of_ge lim) (by exact_mod_cast v)
theorem final_ineq {S Pi N E F G : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : F * S * (N + 1) ^ (E + 1) < G * Pi * (N - 1) ^ E * (N - 3)) :
    (F : ℚ) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < G := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (F : ℚ) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      ((F : ℚ) * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        ((Pi : ℚ) * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : Spec} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk m X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change 262145 * m.scale * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft m X + 1) <
    3^m.charge * 262144 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft m X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX hc2
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * (padding m * succProd X) :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      rw [mul_left_comm] at hd
      exact C.cap (hd.trans (Nat.mul_dvd_mul_left _ ((Nat.mul_dvd_mul_right h2 _).trans h1)))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft m X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft m X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft m X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP

  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have lim := final_ineq hN5 hPipos hnum
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at lim
  have hQle := hpath.trans hRbound
  have hs := C.lower
  unfold weight at hs
  rw [←hsplitP] at hs
  have cmp := mul_le_mul_of_nonneg_left hQle
    (by positivity : 0 ≤ (262145:ℚ)*m.scale*((succProd X:ℚ)/X.prod))
  linarith only [hs,cmp,lim]
def search (m : Spec) (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA m Pi S || lowOkA m O S Pi N || reserveOk m X S || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search m holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        search m holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) &&
          search m holes f X (y :: Y) N O S Pi r

theorem sound {m : Spec} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search m holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · exact reserve_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : Spec} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search m holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h


end SevenForest

/-! Transfer of the geometric component decomposition from #45124 to the six arithmetic tests. -/
namespace SevenBridge
open Finset EvenLayer E1052NoThree SevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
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

def scale (v : ℕ) := if v=1 then 2 else if v=2 then 8 else if v=3 then 16 else 64

private theorem bands {d t v C : ℕ} {A : ℚ}
    (l : 1048575*2^d≤1048576*C) (u : 1048576*C≤1048577*2^d)
    (h : 1≤v ∧ v≤4) (lo : 1≤A) (hi : A≤2) (eq : A*(C:ℚ)=(3:ℚ)^v*2^t) :
    (3:ℚ)^v*262144≤262145*(scale v:ℚ)*A ∧ 262144*(scale v:ℚ)*A≤(3:ℚ)^v*262145 := by
  have low : (1048575:ℚ)*2^d≤1048576*(C:ℚ) := by exact_mod_cast l
  have high : (1048576:ℚ)*C≤1048577*2^d := by exact_mod_cast u
  have cases : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · have k := narrow_charge (L:=3*262144/(262145*2)) (U:=3*262145/(262144*2)) 0 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]
  · have k := narrow_charge (L:=9*262144/(262145*8)) (U:=9*262145/(262144*8)) 2 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]
  · have k := narrow_charge (L:=27*262144/(262145*16)) (U:=27*262145/(262144*16)) 3 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]
  · have k := narrow_charge (L:=81*262144/(262145*64)) (U:=81*262145/(262144*64)) 5 low high lo hi eq
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num [scale] at k ⊢
    constructor <;> linarith [k.1,k.2]

private theorem context {Q V : Finset ℕ} {a D : ℕ} {base : Bool}
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (part : Part Q (2^a+1) D V) (small : charge V≤4)
    (big : base=true → ∃r∈V,1048576≤r ∧ 3∣r+1)
    (lim : (3:ℚ)^(charge V)*262144≤262145*(scale (charge V):ℚ)*abundance V ∧
      262144*(scale (charge V):ℚ)*abundance V≤(3:ℚ)^(charge V)*262145) :
    Ctx V ⟨charge V,scale (charge V),base⟩ := by
  classical
  have K : ∀q : ℕ,q.Prime → q∣243 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow (e:=5) Nat.prime_three
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts (fun q h => ⟨(qp q h).1,(qp q h).2.1⟩) K E
  have off {q : ℕ} (n3 : q≠3) : q∉({3}:Finset ℕ) := by simpa using n3
  have nz : (∏p∈V,(p+1))≠0 := Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have score : (∏p∈V,(p+1)).factorization 3=charge V :=
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)
  have same : weight V = abundance V := by
    apply prod_congr rfl
    intro p hp
    have pos : (p:ℚ) ≠ 0 := by exact_mod_cast (qp p (part.sub hp)).1.ne_zero
    field_simp
  refine ⟨fun p h => ⟨(qp p (part.sub h)).1,(qp p (part.sub h)).2.1⟩,?_,?_,?_,?_,?_,big,?_,?_⟩
  · intro q pr n2 n3 p hp dv
    have hq := child q pr n2 (off n3) p (part.sub hp) dv
    exact (part.edge q hq p (part.sub hp) dv).mpr hp
  · intro q pr n2 n3 p hp r hr
    exact unique q pr n2 (off n3) p (part.sub hp) r (part.sub hr)
  · intro q pr n2 n3 p hp
    exact square q pr n2 (off n3) p (part.sub hp)
  · intro bad
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp bad
    omega
  · change ¬3^6 ∣ 3^(5-charge V)*(∏p∈V,(p+1))
    intro bad
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero (by positivity) nz)).mp bad
    rw [Nat.factorization_mul (by positivity) nz,Finsupp.add_apply,score,
      Nat.Prime.factorization_pow Nat.prime_three,Finsupp.single_eq_same] at v
    omega
  · simpa only [same] using lim.1
  · simpa only [same] using lim.2

def RejectPair := ∀ T U : Finset ℕ, ∀ v w : ℕ, 1≤v → 1≤w → v+w=5 → Disjoint T U →
    (∀p∈T∪U, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠23 ∧ p≠137 ∧ p≠547) →
    Ctx T ⟨v,scale v,true⟩ → Ctx U ⟨w,scale w,false⟩ → False

theorem large_impossible (reject : RejectPair) {a b u : ℕ} {Q : Finset ℕ}
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (ban : 23∉Q ∧ 137∉Q ∧ 547∉Q)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (ea : Even a) (eb : Even b) (big : 51≤b) (hd : 1048576∣a)
    (hu : 2≤u) (shape : a=b*u) (ou : Odd u) (blocked : ¬(b+1).Prime) : False := by
  classical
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

  rcases payer with ufund | mersenne
  case inr => exact blocked (Nat.prime_of_pow_sub_one_prime (by omega) (qp _ (sub mersenne)).1).2
  obtain ⟨T,t,uni,dis,z,zt,large,zpay⟩ := base_for_quotient qp E eb big hd shape factor part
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
  have ratio : (2^b+1)*C=2^a+1 := by rw [mul_comm,factor,←shape]
  have bd : 2^b+1∣2^a+1 := Dvd.intro _ ratio
  have cd : C∣2^a+1 := Dvd.intro_left _ ratio
  have ma := even_binary_mod ea
  have no3 : ¬3∣2^a+1 := by omega
  obtain ⟨mT,balT⟩ := part_value qp E bd (fun d => no3 (d.trans bd)) t
  obtain ⟨mU,balU⟩ := part_value qp E cd (fun d => no3 (d.trans cd)) part
  change abundance T*((2^b+1:ℕ):ℚ)=(3:ℚ)^(charge T)*2^mT at balT
  change abundance U*(C:ℚ)=(3:ℚ)^(charge U)*2^mU at balU

  obtain ⟨d,dl,dh⟩ := narrow_binary_scale (C:=2^b+1) big (Or.inl rfl)
  have limT := bands dl dh ⟨posT,by omega⟩ (bounded t.sub).1 (bounded t.sub).2 balT
  obtain ⟨dl',dh'⟩ := near_geometric_scale big hu factor
  have dlU : 1048575*2^(b*(u-1))≤1048576*C := by omega
  have dhU : 1048576*C≤1048577*2^(b*(u-1)) := by omega
  have limU := bands dlU dhU ⟨posU,by omega⟩ (bounded part.sub).1 (bounded part.sub).2 balU
  apply reject T U _ _ posT posU sum dis
  · rw [uni]
    intro p hp
    exact ⟨(qp p hp).1,(qp p hp).2.1,(qp p hp).2.2,fun e => ban.1 (e ▸ hp),
      fun e => ban.2.1 (e ▸ hp),fun e => ban.2.2 (e ▸ hp)⟩
  · exact context qp E t (by omega) (fun _ => ⟨z,zt,large,zpay⟩) limT
  · exact context qp E part (by omega) (by simp) limU

end SevenBridge

/-! Assemble the six arithmetic certificates and recover the exact exponent bound. -/
namespace SevenAssembly
open SevenForest SevenBridge Finset

def Leaf (v s : ℕ) (b : Bool) (Y : List ℕ) :=
  ∀ {P : Finset ℕ}, Ctx P ⟨v,s,b⟩ → St P [] Y 5 → False

private theorem initial {V : Finset ℕ} {Y : List ℕ}
    (ordinary : ∀p∈V, p.Prime ∧ p≠2 ∧ p≠3)
    (ban : ∀ y∈Y,y∉V) : St V [] Y 5 := by
  refine ⟨by simp,by simp,ban,?_⟩
  intro p hp lt
  obtain ⟨pr,n2,n3⟩ := ordinary p hp
  have hl := pr.two_le
  have eq : p=4 := by omega
  subst p
  exact False.elim ((by decide : ¬ Nat.Prime 4) pr)

theorem combine
    (c1 : Leaf 1 2 true [3,23,137,547])
    (c2 : Leaf 2 8 true [3,23,137,547])
    (c3 : Leaf 2 8 false [3,23,137,547])
    (c4 : Leaf 4 64 true [3,23,137,547,5,7])
    (c5 : Leaf 1 2 false [3,23,137,547,5])
    (c6 : Leaf 1 2 false [3,23,137,547,7]) : RejectPair := by
  intro T U v w posT posU total dis qp base quot
  have start {V : Finset ℕ} (sub : V⊆T∪U) {extra : List ℕ} (out : ∀p∈extra,p∉V) :
      St V [] ([3,23,137,547]++extra) 5 := by
    apply initial
    · intro p hp
      have q := qp p (sub hp)
      exact ⟨q.1,q.2.1,q.2.2.1⟩
    · intro p hp h
      have q := qp p (sub h)
      rcases List.mem_append.mp hp with hp|hp
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with e|e|e|e
        exact q.2.2.1 e
        exact q.2.2.2.1 e
        exact q.2.2.2.2.1 e
        exact q.2.2.2.2.2 e
      · exact out p hp h
  have t := start (V:=T) subset_union_left (extra:=[]) (by simp)
  have u := start (V:=U) subset_union_right (extra:=[]) (by simp)
  have cases : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact c1 base t
  · exact c2 base t
  · have e : w=2 := by omega
    subst w
    exact c3 quot u
  · have e : w=1 := by omega
    subst w
    by_cases five : 5∈T
    · exact c5 quot (start subset_union_right (extra:=[5]) (by simpa using disjoint_left.mp dis five))
    by_cases seven : 7∈T
    · exact c6 quot (start subset_union_right (extra:=[7]) (by simpa using disjoint_left.mp dis seven))
    exact c4 base (start subset_union_left (extra:=[5,7]) (by simp [five,seven]))

end SevenAssembly

/-! Integer certificates for the six single-component exclusions. -/
namespace SevenLeaves
open SevenForest

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion1 {P : Finset ℕ} (C : Ctx P ⟨1,2,true⟩) (h : St P [] [3,23,137,547] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion2 {P : Finset ℕ} (C : Ctx P ⟨2,8,true⟩) (h : St P [] [3,23,137,547] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion3 {P : Finset ℕ} (C : Ctx P ⟨2,8,false⟩) (h : St P [] [3,23,137,547] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion4 {P : Finset ℕ} (C : Ctx P ⟨4,64,true⟩) (h : St P [] [3,23,137,547,5,7] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion5 {P : Finset ℕ} (C : Ctx P ⟨1,2,false⟩) (h : St P [] [3,23,137,547,5] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion6 {P : Finset ℕ} (C : Ctx P ⟨1,2,false⟩) (h : St P [] [3,23,137,547,7] 5) : False := by
  exact chunk_sound C [] (by simp) 512 [] _ 5 (by decide) (by decide +kernel) h
end SevenLeaves

/- Uniform corollary of the checked level-24 proof for the same residual prime constraints. -/
namespace SevenLevels
open SevenBridge SevenAssembly SevenLeaves
theorem exact_at_composite_plus_one {a b : ℕ} {Q : Finset ℕ}
    (big : 51≤b) (eb : Even b) (bd : 1048576∣b) (blocked : ¬(b+1).Prime)
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (ban : 23∉Q ∧ 137∉Q ∧ 547∉Q)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (res : a%(2*b)=b) : a=b := by
  have reject := combine (@exclusion1) (@exclusion2) (@exclusion3) (@exclusion4) (@exclusion5) (@exclusion6)
  let j := a/(2*b)
  let u := 2*j+1
  have h := Nat.mod_add_div a (2*b)
  rw [res] at h
  have form : a=b*u := calc
    a = b+(2*b)*j := h.symm
    _ = b*u := by dsimp [u]; ring
  have du : b∣a := ⟨u,form⟩
  have ea := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp eb).trans du)
  by_cases one : u=1
  · simpa [one] using form
  have pos : 2≤u := by dsimp [u] at one ⊢; omega
  exact False.elim (large_impossible reject qp ban E ea eb big (bd.trans du) pos form ⟨j,rfl⟩ blocked)

end SevenLevels

/- The level family under the original unitary-perfect-number assumptions. -/
namespace SevenFamily
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

theorem high_case {n t u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=7)
    (ht : 33≤t) (ou : Odd u) (large : 1<u) (form : padicValNat 2 n=2^t*u) :
    (2^t+1 : ℕ).Prime := by
  classical
  by_contra blocked
  obtain ⟨j,hj⟩ := ou
  have hlevel : padicValNat 2 n % (2*2^t)=2^t := by
    rw [form,hj,show (2:ℕ)^t*(2*j+1)=2^t+(2*2^t)*j by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by have p : 0<(2:ℕ)^t := by positivity
                               omega)
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun big =>
      h3 ((hS p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr big⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num,Nat.dvd_of_factorization_pos (by rw [he]; decide),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have no3 : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E no3
  generalize padicValNat 2 n = a at E hlevel form
  obtain ⟨closed,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (z:=3) (e:=7) (by norm_num)) E
  have h547 : 547 ∈ P := seed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137 : 137 ∈ P := closed 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  have h23 : 23 ∈ P := closed 23 (by norm_num) (by decide) (by decide) 137 h137 (by decide)
  let K : Finset ℕ := {547,137,23}
  let Q := P \ K
  have sub : K ⊆ P := by
    intro p hp
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have ordinary : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have h := (Finset.mem_sdiff.mp hp).1
    exact ⟨(hP p h).1,(hP p h).2,fun e => no3 (e ▸ h)⟩
  have out (p : ℕ) (hp : p ∈ K) : p ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 hp
  have ps := Finset.prod_sdiff (f:=fun p : ℕ => p+1) sub
  have pp := Finset.prod_sdiff (f:=fun p : ℕ => p) sub
  change (∏ p ∈ Q,(p+1))*(∏ p ∈ K,(p+1)) = _ at ps
  change (∏ p ∈ Q,p)*(∏ p ∈ K,p) = _ at pp
  rw [←ps,←pp] at E
  have shifts : (∏ p ∈ K,(p+1)) = 548*138*24 := by decide
  have primes : (∏ p ∈ K,p) = 547*137*23 := by decide
  rw [shifts,primes] at E
  have balance : (2^a+1)*256*(∏ p ∈ Q,(p+1)) = 2^(a+1)*243*(∏ p ∈ Q,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*547*137*23 by decide)
    calc
      _ = (2^a+1)*(1+3^7)*((∏ p ∈ Q,(p+1))*(548*138*24)) := by ring
      _ = _ := E
      _ = _ := by ring
  have ltA := SevenLevels.exact_at_composite_plus_one (a:=a) (b:=2^t) (by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 20≤t)
    omega) (even_iff_two_dvd.mpr (by simpa using (pow_dvd_pow (2:ℕ) (by omega : 1≤t))))
    (pow_dvd_pow (2:ℕ) (show 20≤t by omega)) blocked ordinary
    ⟨out _ (by decide),out _ (by decide),out _ (by decide)⟩ balance hlevel
  have eq : (2:ℕ)^t*u=2^t*1 := by rw [←form,ltA,mul_one]
  exact (Nat.ne_of_gt large) (Nat.eq_of_mul_eq_mul_left (by positivity) eq)

end SevenFamily

/- A successor gap for the exceptional Mersenne leaf in a zero-charge component. -/
namespace SevenGap

theorem near_mersenne {p r : ℕ} (pbig : 11<p) (p3 : p%3=1) (p11 : p%11=6)
    (pr : r.Prime) (oddp : Odd p) (oddr : Odd r) (div : p∣r+1) (free : ¬3∣r+1) :
    8*p≤r+1 := by
  obtain ⟨k,hk⟩ := div
  have even : 2∣p*k := by rw [←hk]; obtain ⟨v,hv⟩ := oddr; omega
  have ek : 2∣k := (Nat.prime_two.dvd_mul.mp even).resolve_left (by obtain ⟨i,hi⟩:=oddp; omega)
  by_contra! small
  have bound : k<8 := by
    by_contra! h
    have le := Nat.mul_le_mul_left p h
    rw [←hk,mul_comm p 8] at le
    omega
  have cases : k=0 ∨ k=2 ∨ k=4 ∨ k=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · omega
  · have d : 11∣r := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pr).mp d
    omega
  · have d : 3∣r := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d
    omega
  · exact free (by omega)

theorem moduli {t : ℕ} (ht : 4≤t) (four : 4∣t) :
    let p := 2^(2^t+1)-1
    p%3=1 ∧ p%11=6 := by
  obtain ⟨k,hk⟩:=four
  have kpos : 0<k := by omega
  obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kpos)
  have step (i : ℕ) : (2:ℕ)^(4*(i+1))%10=6 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show 4*(i+1+1)=4*(i+1)+4 by omega,pow_add,Nat.mul_mod,ih]
      decide
  have b10 : (2:ℕ)^t%10=6 := by simpa [hk,hj,Nat.succ_eq_add_one] using step j
  have b2 : Even ((2:ℕ)^t) := even_iff_two_dvd.mpr (by simpa using (pow_dvd_pow (2:ℕ) (by omega : 1≤t)))
  have z11 : (2:ℕ)^(2^t+1)%11=7 := by
    have h := Nat.mod_add_div ((2:ℕ)^t) 10
    rw [b10] at h
    conv_lhs => rw [show 2^t+1=7+10*(2^t/10) by omega,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
    rw [Nat.mul_mod, Nat.pow_mod 1024]
    norm_num
  have z3 : (2:ℕ)^(2^t+1)%3=2 := by
    obtain ⟨k,h⟩:=b2
    conv_lhs => rw [show (2:ℕ)^t+1=1+2*k by omega,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
    rw [Nat.mul_mod, Nat.pow_mod 4]
    norm_num
  dsimp
  have hp : 0<(2:ℕ)^(2^t+1) := by positivity
  omega

theorem numerical_gap (x : ℚ) (hx : 64≤x) (u : ℕ) (hu : 2≤u) :
    (8*x/(8*x-5))*(8*x/(8*x-2))*(32*x/(32*x-3)) <
      (1+1/x)/(1+1/x^u) := by
  have xp : 0<x := by linarith
  have positiveU : 0<1+1/x^u := by positivity
  have pu := pow_le_pow_right₀ (a:=x) (by linarith : 1≤x) hu
  have inv := one_div_le_one_div_of_le (by positivity : 0<x^2) pu
  have cmp : (1+1/x)/(1+1/x^2) ≤ (1+1/x)/(1+1/x^u) :=
    div_le_div_of_nonneg_left (by positivity) positiveU (by linarith)
  apply lt_of_lt_of_le _ cmp
  have a : 0<8*x-5 := by linarith
  have b : 0<8*x-2 := by linarith
  have c : 0<32*x-3 := by linarith
  rw [div_mul_div_comm,div_mul_div_comm]
  have ratio : (1+1/x)/(1+1/x^2) = (x*x+x)/(x*x+1) := by field_simp
  rw [ratio, div_lt_div_iff₀ (mul_pos (mul_pos a b) c) (by positivity)]
  obtain ⟨z,hz,hpos⟩ := le_iff_exists_nonneg_add.mp hx
  subst x
  nlinarith only [hz, sq_nonneg z, pow_nonneg hz 3, pow_nonneg hz 4]
end SevenGap

/- Remainder bound from the proof in PR 45124. -/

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

/- The zero-charge geometric component cannot occur at a binary level divisible by four. -/
namespace SevenZero
open Finset E5RemainderLeaves

private theorem cap_one {p : ℕ} (h : 2≤p) : (1:ℚ)≤cap p := by
  have h' : (2:ℚ)≤p := by exact_mod_cast h
  unfold cap
  exact (one_le_div (by linarith)).mpr (by linarith)

private theorem cap_mono {p q : ℕ} (h : 2≤p) (le : p≤q) : cap q≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast h
  have c : (p:ℚ)≤q := by exact_mod_cast le
  unfold cap
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxHeartbeats 2000000 in
theorem zero_forest {b u : ℕ} {V : Finset ℕ} (big : 51≤b) (eb : Even b) (hu : 2≤u)
    (ordinary : ∀p∈V,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀p∈V,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈V)
    (unique : ∀q∈V,∀p∈V,∀r∈V,q∣p+1 → q∣r+1 → p=r)
    (free : ∀p∈V,¬3∣p+1)
    (mark : 2^(b+1)-1∈V)
    (moduli : (2^(b+1)-1)%3=1 ∧ (2^(b+1)-1)%11=6)
    (val : abundance V=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) : False := by
  classical
  let p := 2^(b+1)-1
  let s := 2^(b+3)-1
  let B := (2:ℚ)^b
  have Bn : 64≤(2:ℕ)^b := Nat.pow_le_pow_right (by decide : 0<2) (show 6≤b by omega)
  have bigB : 64≤B := by dsimp [B]; exact_mod_cast Bn
  have peq : p+1=2*2^b := by dsimp [p]; rw [pow_succ]; omega
  have seq : s+1=8*2^b := by dsimp [s]; rw [pow_add]; norm_num; omega
  have pp : p∈V := mark
  have pgt : 11<p := by omega
  have cp : (p:ℚ)+1=2*B := by dsimp only [B]; exact_mod_cast peq
  have cs : (s:ℚ)+1=8*B := by dsimp only [B]; exact_mod_cast seq
  have vsmall : abundance V<1+1/B := by
    rw [val]
    apply div_lt_self (by positivity)
    have h : 0<(1:ℚ)/((2:ℚ)^b)^u := by positivity
    linarith
  have gtB (q : ℕ) (hq : q∈V) : 2^b<q := by
    have sub : ({q}:Finset ℕ)⊆V := singleton_subset_iff.mpr hq
    let f (i : ℕ) : ℚ := ((i:ℚ)+1)/i
    have one (i : ℕ) (hi : i∈V) : 1≤f i := by
      have h : (0:ℚ) < (i:ℚ) := by exact_mod_cast (ordinary i hi).1.pos
      exact (one_le_div h).mpr (by linarith)
    have h := prod_le_prod_of_subset_of_one_le (f:=f) sub (fun i hi => zero_le_one.trans (one i (sub hi))) (fun i hi _ => one i hi)
    rw [prod_singleton] at h
    have pos : 0<(q:ℚ) := by exact_mod_cast (ordinary q hq).1.pos
    change ((q:ℚ)+1)/q≤abundance V at h
    rw [add_div,div_self pos.ne'] at h
    by_contra! small
    have lo : (q:ℚ)≤B := by dsimp only [B]; exact_mod_cast small
    have inv := one_div_le_one_div_of_le pos lo
    linarith
  obtain ⟨H,M,hH,hM,edges,leaves,one,_,upper⟩ := remainder_bound (K:={p})
    (singleton_subset_iff.mpr pp) ordinary (fun q h d => (free q h d).elim) closed unique
  have hpR (r : ℕ) (hr : r∈H) : r∈V := (mem_sdiff.mp (hH hr)).1
  have edge (r : ℕ) (hr : r∈H) : p∣r+1 := by
    obtain ⟨q,hq,d⟩ := (edges r hr).1
    rwa [mem_singleton.mp hq] at d
  have limH : (∏r∈H,cap r) ≤ cap (8*p-1) := by
    rcases H.eq_empty_or_nonempty with emp|⟨r,hr⟩
    · simpa [emp] using cap_one (p:=8*p-1) (by omega)
    · have eq : H={r} := by
        ext x
        exact ⟨fun hx => mem_singleton.mpr (one x hx r hr p (mem_singleton_self _) (edge x hx) (edge r hr)),fun hx => (mem_singleton.mp hx) ▸ hr⟩
      rw [eq,prod_singleton]
      have gap := SevenGap.near_mersenne pgt moduli.1 moduli.2 (ordinary r (hpR r hr)).1
        ((ordinary p pp).1.odd_of_ne_two (ordinary p pp).2.1)
        ((ordinary r (hpR r hr)).1.odd_of_ne_two (ordinary r (hpR r hr)).2.1) (edge r hr) (free r (hpR r hr))
      exact cap_mono (by omega) (by omega)
  have mV (q : ℕ) (hq : q∈M) : q∈V := (mem_sdiff.mp (hM hq)).1
  have tail := ForestMersenneTail.leaf_bound (b:=b+3) (by obtain ⟨w,hw⟩:=eb; exact ⟨w+1,by omega⟩)
    (by omega) (M.erase s) (fun q hq => by
      obtain ⟨qs,qm⟩:=mem_erase.mp hq
      have qp := (ordinary q (mV q qm)).1
      obtain ⟨e,he⟩:=leaves q qm
      refine ⟨qp,?_,e,he⟩
      have gt := gtB q (mV q qm)
      have egt : b<e := by
        by_contra! le
        have h:=Nat.pow_le_pow_right (by decide : 0<2) le
        omega
      have pe : (2^e-1:ℕ).Prime := by rwa [←he,Nat.add_sub_cancel] 
      have oe := (Nat.prime_of_pow_sub_one_prime (by omega) pe).2.odd_of_ne_two (by omega)
      have ne : q≠p := by
        intro eq
        exact (mem_sdiff.mp (hM qm)).2 (mem_singleton.mpr eq)
      have n1 : e≠b+1 := by intro eq; rw [eq,pow_succ] at he; omega
      have n3 : e≠b+3 := by intro eq; rw [eq,pow_add] at he; norm_num at he; omega
      have he4 : b+4≤e := by obtain ⟨w,hw⟩:=eb; obtain ⟨v,hv⟩:=oe; omega
      have h:=Nat.pow_le_pow_right (by decide : 0<2) he4
      rw [show b+4=(b+3)+1 by omega,pow_succ] at h
      have pos : 1<(2:ℕ)^(b+3) := one_lt_pow₀ (by decide) (by omega)
      omega)
  change (∏q∈M.erase s,cap q)≤_ at tail
  have stail : (∏q∈M.erase s,cap q)≤32*B/(32*B-3) := by
    convert tail using 1 <;> dsimp [B] <;> rw [pow_add] <;> ring_nf
  have capS := cap_one (p:=s) (by omega)
  have nonneg : ∀q∈M, 0≤cap q := fun q h => zero_le_one.trans (cap_one (ordinary q (mV q h)).1.two_le)
  have ms : (∏q∈M,cap q)≤cap s*(32*B/(32*B-3)) := by
    by_cases hs : s∈M
    · rw [←mul_prod_erase M cap hs]
      exact mul_le_mul_of_nonneg_left stail (by linarith)
    · rw [erase_eq_of_notMem hs] at stail
      exact (le_mul_of_one_le_left (prod_nonneg nonneg) capS).trans (mul_le_mul_of_nonneg_left stail (by linarith))
  have posH := cap_one (p:=8*p-1) (by omega)
  have factors := mul_le_mul limH ms (prod_nonneg nonneg) (zero_le_one.trans posH)
  have cp8 : ((8*p-1:ℕ):ℚ)=8*(p:ℚ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have scalar : abundance {p} * (cap (8*p-1)*(cap s*(32*B/(32*B-3)))) =
      (8*B/(8*B-5))*(8*B/(8*B-2))*(32*B/(32*B-3)) := by
    simp only [abundance,prod_singleton,cap,cp8]
    rw [show (p:ℚ)=2*B-1 by linarith,show (s:ℚ)=8*B-1 by linarith]
    field_simp (disch := linarith) <;> ring
  have prt : 0≤abundance {p} := by simp [abundance]; positivity
  have top:=upper.trans (mul_le_mul_of_nonneg_left factors prt)
  rw [scalar,val] at top
  exact (not_lt_of_ge top) (SevenGap.numerical_gap B bigB u hu)
end SevenZero

namespace SevenHighBridge
open Finset EvenLayer E1052NoThree SevenForest SevenBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
theorem large_impossible (reject : RejectPair) {a b u : ℕ} {Q : Finset ℕ}
    (qp : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) (ban : 23∉Q ∧ 137∉Q ∧ 547∉Q)
    (E : (2^a+1)*256*(∏p∈Q,(p+1))=2^(a+1)*243*(∏p∈Q,p))
    (ea : Even a) (eb : Even b) (big : 51≤b) (hd : 1048576∣a)
    (hu : 2≤u) (shape : a=b*u) (ou : Odd u) (moduli : (2^(b+1)-1)%3=1 ∧ (2^(b+1)-1)%11=6) : False := by
  classical
  have dvd : (2^b+1 : ℕ)∣2^(b*u)+1 := by
    simpa only [one_pow,←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨C,hC⟩ := dvd
  have factor : C*(2^b+1)=2^(b*u)+1 := by rw [hC,Nat.mul_comm]
  have cs : C∣2^a+1 := by rw [shape,hC]; exact dvd_mul_left _ _
  have source := EvenLayer.even_binary_mod ea
  have c3 : ¬3∣C := fun h => (show ¬3∣2^a+1 by omega) (h.trans cs)
  obtain ⟨U,sub,roots,edges,close,unique,incoming,balance⟩ := EvenLayer.component qp E cs c3
  have part : EvenLayer.Part Q (2^a+1) C U := ⟨sub,roots,edges,incoming⟩
  by_cases ufund : ∃p∈U,3∣p+1
  case neg =>
    have free (p : ℕ) (hp : p∈U) : ¬3∣p+1 := fun dv => ufund ⟨p,hp,dv⟩
    obtain ⟨t,bal⟩ := balance free
    have cp := Nat.pos_of_dvd_of_pos cs (by positivity)
    have cr : (0:ℚ)<C := by exact_mod_cast cp
    have ratio := forest_ratio cp (fun p h => (qp p (sub h)).1) bal
    let f (p : ℕ) := ((p:ℚ)+1)/(p:ℚ)
    have ge (p : ℕ) (hp : p∈Q) : 1≤f p := by
      have pr : (0:ℚ)<p := by exact_mod_cast (qp p hp).1.pos
      dsimp [f]
      apply (le_div_iff₀ pr).mpr
      linarith
    have lt := Finset.prod_le_prod_of_subset_of_one_le (f:=f) sub
      (fun p hp => le_trans zero_le_one (ge p (sub hp))) (fun p hp _ => ge p hp)
    have hi : (2:ℚ)^t/C≤2 := by
      rw [←ratio]
      exact lt.trans (abundance_le (fun p h => (qp p h).1) E)
    have lo : (1:ℚ)≤2^t/C := by
      rw [←ratio]
      have fromEmpty := Finset.prod_le_prod_of_subset_of_one_le (f:=f) (Finset.empty_subset U)
        (fun p hp => False.elim (Finset.notMem_empty p hp))
        (fun p hp _ => ge p (sub hp))
      simpa [f] using fromEmpty
    have hi' : 2^t≤2*C := by exact_mod_cast (div_le_iff₀ cr).mp hi
    have lq := (le_div_iff₀ cr).mp lo
    rw [one_mul] at lq
    have lo' : C≤2^t := by exact_mod_cast lq
    have values := ratio.trans (dyadic_value (by omega) hu factor lo' hi')
    have mark : 2^(b+1)-1∈U := by
      refine ForestMersenneTail.forced_even_forest eb (by omega) hu U
        (fun p h => ⟨(qp p (sub h)).1,(qp p (sub h)).2.1⟩) ?_ unique ?_
      · intro p hp q pr n2 div
        exact close p hp q pr n2 (fun eq => free p hp (eq ▸ div)) div
      · rw [←values]
        apply Finset.prod_congr rfl
        intro p hp
        have pr : (p:ℚ)≠0 := by exact_mod_cast (qp p (sub hp)).1.ne_zero
        rw [add_div,div_self pr]
    exact SevenZero.zero_forest big eb hu (fun p h => qp p (sub h)) close unique free mark moduli values
  obtain ⟨T,t,uni,dis,z,zt,large,zpay⟩ := base_for_quotient qp E eb big hd shape factor part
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
  have ratio : (2^b+1)*C=2^a+1 := by rw [mul_comm,factor,←shape]
  have bd : 2^b+1∣2^a+1 := Dvd.intro _ ratio
  have cd : C∣2^a+1 := Dvd.intro_left _ ratio
  have ma := even_binary_mod ea
  have no3 : ¬3∣2^a+1 := by omega
  obtain ⟨mT,balT⟩ := part_value qp E bd (fun d => no3 (d.trans bd)) t
  obtain ⟨mU,balU⟩ := part_value qp E cd (fun d => no3 (d.trans cd)) part
  change abundance T*((2^b+1:ℕ):ℚ)=(3:ℚ)^(charge T)*2^mT at balT
  change abundance U*(C:ℚ)=(3:ℚ)^(charge U)*2^mU at balU

  obtain ⟨d,dl,dh⟩ := SevenBridge.narrow_binary_scale (C:=2^b+1) big (Or.inl rfl)
  have limT := SevenBridge.bands dl dh ⟨posT,by omega⟩ (bounded t.sub).1 (bounded t.sub).2 balT
  obtain ⟨dl',dh'⟩ := SevenBridge.near_geometric_scale big hu factor
  have dlU : 1048575*2^(b*(u-1))≤1048576*C := by omega
  have dhU : 1048576*C≤1048577*2^(b*(u-1)) := by omega
  have limU := SevenBridge.bands dlU dhU ⟨posU,by omega⟩ (bounded part.sub).1 (bounded part.sub).2 balU
  apply reject T U _ _ posT posU sum dis
  · rw [uni]
    intro p hp
    exact ⟨(qp p hp).1,(qp p hp).2.1,(qp p hp).2.2,fun e => ban.1 (e ▸ hp),
      fun e => ban.2.1 (e ▸ hp),fun e => ban.2.2 (e ▸ hp)⟩
  · exact SevenBridge.context qp E t (by omega) (fun _ => ⟨z,zt,large,zpay⟩) limT
  · exact SevenBridge.context qp E part (by omega) (by simp) limU

end SevenHighBridge

/- For the seventh-power core the high binary exponent has no odd multiplier. -/
namespace SevenCapture
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)
theorem pure {n t u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=7)
    (ht : 33≤t) (ou : Odd u) (form : padicValNat 2 n=2^t*u) : u=1 := by
  classical
  by_contra ne
  have large : 1<u := by obtain ⟨i,hi⟩:=ou; omega
  have prime := SevenFamily.high_case hn hS he ht ou large form
  obtain ⟨k,hk⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : t≠0) prime
  have hk2 : 2≤k := by
    by_contra! small
    interval_cases k <;> simp_all
  have four : 4∣t := hk ▸ (pow_dvd_pow (2:ℕ) hk2)
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun big =>
      h3 ((hS p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr big⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num,Nat.dvd_of_factorization_pos (by rw [he]; decide),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have no3 : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E no3
  generalize padicValNat 2 n = a at E form
  obtain ⟨closed,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (z:=3) (e:=7) (by norm_num)) E
  have h547 : 547 ∈ P := seed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137 : 137 ∈ P := closed 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  have h23 : 23 ∈ P := closed 23 (by norm_num) (by decide) (by decide) 137 h137 (by decide)
  let K : Finset ℕ := {547,137,23}
  let Q := P \ K
  have sub : K ⊆ P := by
    intro p hp
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have ordinary : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have h := (Finset.mem_sdiff.mp hp).1
    exact ⟨(hP p h).1,(hP p h).2,fun e => no3 (e ▸ h)⟩
  have out (p : ℕ) (hp : p ∈ K) : p ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 hp
  have ps := Finset.prod_sdiff (f:=fun p : ℕ => p+1) sub
  have pp := Finset.prod_sdiff (f:=fun p : ℕ => p) sub
  change (∏ p ∈ Q,(p+1))*(∏ p ∈ K,(p+1)) = _ at ps
  change (∏ p ∈ Q,p)*(∏ p ∈ K,p) = _ at pp
  rw [←ps,←pp] at E
  have shifts : (∏ p ∈ K,(p+1)) = 548*138*24 := by decide
  have primes : (∏ p ∈ K,p) = 547*137*23 := by decide
  rw [shifts,primes] at E
  have balance : (2^a+1)*256*(∏ p ∈ Q,(p+1)) = 2^(a+1)*243*(∏ p ∈ Q,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*547*137*23 by decide)
    calc
      _ = (2^a+1)*(1+3^7)*((∏ p ∈ Q,(p+1))*(548*138*24)) := by ring
      _ = _ := E
      _ = _ := by ring
  have dv : 2^t∣a := ⟨u,form⟩
  have eb : Even ((2:ℕ)^t) := even_iff_two_dvd.mpr (by simpa using (pow_dvd_pow (2:ℕ) (by omega : 1≤t)))
  have ea := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp eb).trans dv)
  have bd : 1048576∣(2:ℕ)^t := pow_dvd_pow (2:ℕ) (show 20≤t by omega)
  have big : 51≤(2:ℕ)^t := le_trans (by decide : 51≤(2:ℕ)^6) (Nat.pow_le_pow_right (by decide) (by omega))
  have reject := SevenAssembly.combine (@SevenLeaves.exclusion1) (@SevenLeaves.exclusion2)
    (@SevenLeaves.exclusion3) (@SevenLeaves.exclusion4) (@SevenLeaves.exclusion5) (@SevenLeaves.exclusion6)
  exact SevenHighBridge.large_impossible reject ordinary
    ⟨out _ (by decide),out _ (by decide),out _ (by decide)⟩ balance ea eb big (bd.trans dv)
    large form ou (SevenGap.moduli (by omega) four)

end SevenCapture

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := fun _ _ _ hn hs he ht ou form => SevenCapture.pure hn hs he ht ou form
