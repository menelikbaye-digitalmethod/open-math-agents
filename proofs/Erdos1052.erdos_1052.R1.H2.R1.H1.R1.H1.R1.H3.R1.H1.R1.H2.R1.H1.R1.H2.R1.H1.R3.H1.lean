import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R3
import Mathlib

/-! Boundedly many secondary primes suffice for finiteness at fixed ternary exponent.
The disjoint source components and Graham leaf estimates adapt VestigeClub PRs
46557 and 54273, using the ordinary-source square lemma from adammcarter PR 1834.
The cyclotomic divisor budget is the x2 result recorded in desk note 297204. -/
namespace q65

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem q23 {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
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
/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem q38 {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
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

end q65

namespace q70

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem q52 {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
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
The exponents are odd, so the admissible powers form a q52 of ratio four. -/
theorem q53 {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    q52 (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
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

end q70

namespace q67
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace q63
open Finset
theorem q37 {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem q34 {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := q37 hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem q14 {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact q37 hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact q37 hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply q34 hP hK E hc hc2 hcz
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
    apply q34 hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact q34 hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact q34 hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact q37 hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply q34 hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end q63
end q67


/-! The first nonzero Möbius term of an odd cyclotomic factor, with a uniform estimate for the remaining terms. -/
namespace q68
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def q31 (n : ℕ) := (Polynomial.eval (-2 : ℤ) (cyclotomic n ℤ)).natAbs
def q59 (n : ℕ) := (((-2 : ℤ)^n)-1).natAbs
noncomputable def q35 (n : ℕ) : ℚ := q31 n / (2:ℚ)^n.totient
def q39 (n : ℕ) : ℚ := 1+1/(2:ℚ)^n

theorem q22 (n : ℕ) (pos : 0 < n) : ∏i∈n.divisors,q31 i = q59 n := by
  have h := congrArg (evalRingHom (-2:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one pos ℤ)
  simp only [map_prod,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at h
  exact (map_prod Int.natAbsHom _ _).symm.trans (congrArg Int.natAbs h)

theorem q24 {n : ℕ} (odd : Odd n) : q59 n=2^n+1 := by
  unfold q59
  rw [odd.neg_pow,show -(2:ℤ)^n-1= -((2^n+1:ℕ):ℤ) by push_cast; ring]
  exact Int.natAbs_neg _ |>.trans (Int.natAbs_natCast _)

private theorem q32 {n : ℕ} (pos : 0 < n) : q59 n ≠ 0 := by
  have high : (1:ℤ) < 2^n := one_lt_pow₀ (by norm_num) pos.ne'
  rw [q59,ne_eq,Int.natAbs_eq_zero]
  rcases Nat.even_or_odd n with he|ho
  · rw [he.neg_pow]; omega
  · rw [ho.neg_pow]; omega

theorem q57 {n : ℕ} (odd : Odd n) :
    q35 n = ∏ x∈n.divisorsAntidiagonal, (q39 x.2)^(μ x.1) := by
  let g (n : ℕ) : ℚ := (q59 n:ℚ)/2^n
  have prod (m : ℕ) (hm : 0 < m) : ∏i∈m.divisors,q35 i=g m := by
    simp only [q35,prod_div_distrib,←Nat.cast_prod,q22 m hm,Finset.prod_pow_eq_pow_sum,Nat.sum_totient,g]
  have gn (m : ℕ) (hm : 0 < m) : g m ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (q32 hm)) (by positivity)
  have fn (m : ℕ) (hm : 0 < m) : q35 m ≠ 0 := by
    have hn := prod m hm ▸ gn m hm
    exact (prod_ne_zero_iff.mp hn) m (Nat.mem_divisors_self _ hm.ne')
  rw [← (prod_eq_iff_prod_pow_moebius_eq_of_nonzero fn gn).mp prod n odd.pos]
  apply prod_congr rfl
  intro x hx
  have eq := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have od := (Nat.odd_mul.mp (eq ▸ odd)).2
  have val : g x.2=q39 x.2 := by dsimp [g,q39]; rw [q24 od]; push_cast; field_simp
  rw [val]

private theorem q48 (S : Finset ℕ) (i : ℕ) (lower : 2 ≤ i) (large : ∀ j∈S,i ≤ j) :
    (∏ j∈S,q39 j) ≤ (2:ℚ)^i/(2^i-2) := by
  have H := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.geom_bound (z:=2) (v:=1) (c:=1)
    (by decide) S.card S i rfl (by simp only [one_mul]; exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) lower)) large
  simp only [Nat.cast_one,Nat.cast_ofNat,one_mul] at H
  rw [show (1:ℚ)+1=2 by norm_num] at H
  apply le_trans _ H
  apply prod_le_prod (fun j _ => by unfold q39; positivity)
  intro j hj
  have big : (1:ℚ) < 2^j := one_lt_pow₀ (by norm_num) (by have := large j hj; omega)
  unfold q39
  apply (le_div_iff₀ (by linarith)).mpr
  field_simp
  nlinarith

private theorem q43 {n : ℕ} (odd : Odd n) :
    ∃ r b : ℕ, r*b=n ∧ Squarefree r ∧ Odd b ∧
      ∀ x ∈ n.divisorsAntidiagonal, μ x.1 ≠ 0 → x ≠ (r,b) → 3*b ≤ x.2 := by
  let r := n.primeFactors.prod id
  obtain ⟨b,hb⟩ := n.prod_primeFactors_dvd
  have sq : Squarefree r := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr ne)
    · exact fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree
  have ob := (Nat.odd_mul.mp (hb ▸ odd)).2
  refine ⟨r,b,hb.symm,sq,ob,?_⟩
  rintro ⟨c,d⟩ hx mu ne
  have eq : c*d=n := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have sc := moebius_ne_zero_iff_squarefree.mp mu
  have cd : c ∣ n := ⟨d,eq.symm⟩
  have div : c ∣ r := by
    have h := prod_dvd_prod_of_subset c.primeFactors n.primeFactors id (Nat.primeFactors_mono cd odd.pos.ne')
    change c ∣ ∏ p ∈ n.primeFactors, p
    simpa only [id_eq,Nat.prod_primeFactors_of_squarefree sc] using h
  obtain ⟨w,hw⟩ := div
  have cpos : 0 < c := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
  have en : c*d=c*(w*b) := by rw [eq,←Nat.mul_assoc,←hw]; exact hb
  have de := Nat.eq_of_mul_eq_mul_left cpos en
  have ow := (Nat.odd_mul.mp (de ▸ (Nat.odd_mul.mp (eq ▸ odd)).2)).1
  have no : w ≠ 1 := by rintro rfl; simp at hw de; exact ne (Prod.ext hw.symm de)
  have three : 3 ≤ w := by have := Nat.odd_iff.mp ow; omega
  exact de ▸ Nat.mul_le_mul_right b three

private theorem q60 (w : ℚ) (hw : 1 ≤ w) (m : ℤ) (hm : |m|≤1) : w^m ≤ w := by
  have bounds := abs_le.mp hm
  have h : m = -1 ∨ m=0 ∨ m=1 := by omega
  rcases h with rfl|rfl|rfl
  · rw [zpow_neg_one]; exact (inv_le_one_of_one_le₀ hw).trans hw
  · simpa
  · simp

theorem q54 {n : ℕ} (odd : Odd n) (nsq : ¬Squarefree n) :
    ∃ b : ℕ, Odd b ∧ 3 ≤ b ∧ ∃ F : ℚ,
      (F=q35 n ∨ F=(q35 n)⁻¹) ∧
      let B := (2:ℚ)^b
      (1+1/B)/(B^3/(B^3-2)) ≤ F ∧ F ≤ (1+1/B)*(B^3/(B^3-2)) := by
  classical
  obtain ⟨r,b,eq,sq,ob,base⟩ := q43 odd
  have b1 : b ≠ 1 := by rintro rfl; simp at eq; exact nsq (eq ▸ sq)
  have big : 3 ≤ b := by have := Nat.odd_iff.mp ob; omega
  let I := n.divisorsAntidiagonal.erase (r,b)
  let T := I.filter (fun x => μ x.1 ≠ 0)
  let E := ∏x∈T,(q39 x.2)^(μ x.1)
  let B := (2:ℚ)^b
  let U := B^3/(B^3-2)
  have pos (j : ℕ) : 0 < q39 j := by unfold q39; positivity
  have one (j : ℕ) : 1 ≤ q39 j := le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/2^j)
  have ep : 0 < E := prod_pos fun x _ => zpow_pos (pos _) _
  have member : (r,b) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨eq,odd.pos.ne'⟩
  have fac : q35 n = (q39 b)^(μ r)*E := by
    rw [q57 odd,←mul_prod_erase _ _ member]
    congr 1
    dsimp [E,T,I]
    rw [prod_filter]
    apply prod_congr rfl
    intro i hi
    split_ifs with h
    · simp [h]
    · rfl
  have ts (x : ℕ×ℕ) (hx : x∈T) := mem_erase.mp (mem_filter.mp hx).1
  have inj : Set.InjOn (fun x : ℕ×ℕ => x.2) (T : Set (ℕ×ℕ)) := by
    intro x hx y hy h
    have xx := (Nat.mem_divisorsAntidiagonal.mp (ts x hx).2).1
    have yy := (Nat.mem_divisorsAntidiagonal.mp (ts y hy).2).1
    have yp := Nat.right_ne_zero_of_mem_divisorsAntidiagonal (ts y hy).2
    change x.2=y.2 at h
    rw [h] at xx
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero yp) (xx.trans yy.symm)) h
  have bound : (∏x∈T,q39 x.2) ≤ U := by
    rw [←prod_image (f:=q39) inj]
    have h := q48 (T.image Prod.snd) (b*3) (by omega) (by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      simpa [Nat.mul_comm] using base x (ts x hx).2 (mem_filter.mp hx).2 (ts x hx).1)
    simpa only [U,B,pow_mul] using h
  have ub : E ≤ U := (prod_le_prod (fun i _ => (zpow_pos (pos i.2) _).le)
    (fun i _ => q60 _ (one i.2) _ (abs_moebius_le_one (n:=i.1)))).trans bound
  have ib : E⁻¹ ≤ U := by
    dsimp [E]; rw [←prod_inv_distrib]
    apply le_trans _ bound
    apply prod_le_prod (fun i _ => (inv_pos.mpr (zpow_pos (pos i.2) _)).le)
    intro i _
    rw [←zpow_neg]
    exact q60 _ (one _) _ (by simp [abs_moebius_le_one])
  have Upos := lt_of_lt_of_le ep ub
  have lo (w : ℚ) (wp : 0 < w) (hi : w ≤ U) (inv : w⁻¹ ≤ U) :
      q39 b / U ≤ q39 b*w ∧ q39 b*w ≤ q39 b*U := by
    constructor
    · apply (div_le_iff₀ Upos).mpr
      have v := (inv_le_iff_one_le_mul₀ wp).mp inv
      nlinarith only [mul_le_mul_of_nonneg_left v (pos b).le]
    · exact mul_le_mul_of_nonneg_left hi (pos b).le
  have m := abs_moebius_eq_one_of_squarefree sq
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp m with em|em
  · refine ⟨b,ob,big,q39 b*E,Or.inl ?_,lo E ep ub ib⟩
    simp [fac,em]
  · refine ⟨b,ob,big,q39 b*E⁻¹,Or.inr ?_,lo _ (inv_pos.mpr ep) ib (by simpa using ub)⟩
    simp [fac,em,mul_comm]

end q68


/-! A gap in the possible abundancies of an ordinary prime forest with no ternary charge. -/
namespace q68
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem q3 (B : ℚ) (big : 8 ≤ B) :
    4*B/(4*B-3) < (1+1/B)/(B^3/(B^3-2)) ∧
    (1+1/B)*(B^3/(B^3-2)) < B/(B-1) := by
  have p : 0<B := by linarith
  have p1 : 0<B-1 := by linarith
  have p3 : 0<4*B-3 := by linarith
  have p4 : 0<B^3-2 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℚ)≤8) big 3]
  have h := sub_nonneg.mpr big
  set x := B-8 with ex
  have bx : B=8+x := by dsimp [x]; ring
  constructor <;> field_simp [p,p1,p3,p4] <;> apply sub_pos.mp <;> rw [bx] <;> ring_nf <;> positivity

theorem q19 (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ L : Finset ℕ, L ⊆ Q ∧ (∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e) ∧
      (∏ p∈Q,(1+1/(p:ℚ))) ≤ ∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)) := by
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
  exact ⟨L,Finset.filter_subset ..,hleaves,path⟩

theorem q30 {b : ℕ} (bo : Odd b) (big : 3≤b)
    (Q : Finset ℕ) (pr : ∀ q∈Q,q.Prime ∧ q≠2)
    (closed : ∀ p∈Q, ∀ q, q.Prime → q≠2 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ r∈Q,q∣p+1 → q∣r+1 → p=r) :
    let A := ∏p∈Q,(1+1/(p:ℚ))
    let B := (2:ℚ)^b
    ¬ ((1+1/B)/(B^3/(B^3-2)) ≤ A ∧ A ≤ (1+1/B)*(B^3/(B^3-2))) := by
  classical
  intro A B bounds
  have hB : 8 ≤ B := by exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) big
  have gap := q3 B hB
  obtain ⟨L,sub,leaf,cap⟩ := q19 Q pr closed unique
  have late (q : ℕ) (mem : q∈L) : 2^b<q := by
    have all := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p:ℕ => 1+1/(p:ℚ))
      (show ({q}:Finset ℕ) ⊆ Q by simpa using sub mem) (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
    have one : 1+1/(q:ℚ) ≤ A := by simpa [A] using all
    by_contra! low
    have neq : q ≠ 2^b := by
      intro eq
      have dv : 2 ∣ q := eq ▸ dvd_pow_self 2 (by omega)
      exact (pr q (sub mem)).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr q (sub mem)).1).mp dv).symm
    have small : (q:ℚ) ≤ B-1 := by
      have hi : (q:ℚ)+1≤B := by dsimp [B]; exact_mod_cast (show q+1≤2^b by omega)
      linarith
    have qp : 0<(q:ℚ) := by exact_mod_cast (pr q (sub mem)).1.pos
    have inv := one_div_le_one_div_of_le qp small
    have H : B/(B-1)=1+1/(B-1) := by field_simp [show B-1≠0 by linarith]; ring
    linarith [H,gap.2,bounds.2]
  have bound := q70.q53 bo big L (fun q h => ⟨(leaf q h).1,late q h,(leaf q h).2⟩)
  exact (not_lt_of_ge (cap.trans bound)) (gap.1.trans_le bounds.1)
end q68


/-! Each divisor of an odd exponent forces a distinct charge in the odd core. -/
namespace q64
open Finset Polynomial

noncomputable def q31 (S : Finset ℕ) := (eval (-2 : ℤ) (cyclotomic (S.prod id) ℤ)).natAbs

theorem q61 (S : Finset ℕ) (pr : ∀ p∈S, p.Prime) :
    S.powerset.image (fun T => T.prod id) = (S.prod id).divisors := by
  classical
  have nz : S.prod id ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (pr p hp).ne_zero
  have sq : Squarefree (S.prod id) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq diff
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr diff)
    · exact fun p hp => (pr p hp).squarefree
  ext d
  constructor
  · rintro hd
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset T S id (mem_powerset.mp hT),nz⟩
  · intro hd
    have div := (Nat.mem_divisors.mp hd).1
    have sub := Nat.primeFactors_mono div nz
    change d.primeFactors ⊆ (∏ p ∈ S, p).primeFactors at sub
    rw [Nat.primeFactors_prod pr] at sub
    exact mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr sub,Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd div)⟩

theorem q45 (S : Finset ℕ) (pr : ∀ p∈S, p.Prime) (od : Odd (S.prod id)) :
    ∏ T ∈ S.powerset, q31 T = 2^(S.prod id)+1 := by
  classical
  let f (d : ℕ) := (eval (-2:ℤ) (cyclotomic d ℤ)).natAbs
  have inj : Set.InjOn (fun T : Finset ℕ => T.prod id) S.powerset := by
    intro T hT U hU eq
    have e := congrArg Nat.primeFactors eq
    change (∏ p ∈ T, p).primeFactors=(∏ p ∈ U,p).primeFactors at e
    simpa only [Nat.primeFactors_prod (fun p h => pr p ((mem_powerset.mp hT) h)),
      Nat.primeFactors_prod (fun p h => pr p ((mem_powerset.mp hU) h))] using e
  have nz : 0 < S.prod id := prod_pos fun p hp => (pr p hp).pos
  have h := congrArg (evalRingHom (-2:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one nz ℤ)
  simp only [map_prod,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at h
  rw [od.neg_pow] at h
  have n := congrArg Int.natAbsHom h
  rw [map_prod] at n
  have val : ((-(2:ℤ)^(S.prod id)-1).natAbs) = 2^(S.prod id)+1 := by
    rw [show -(2:ℤ)^(S.prod id)-1= -((2^(S.prod id)+1:ℕ):ℤ) by push_cast; ring]
    exact Int.natAbs_neg _ |>.trans (Int.natAbs_natCast _)
  change (∏ i ∈ (S.prod id).divisors, f i) = _ at n
  calc ∏ T ∈ S.powerset, q31 T = ∏ i ∈ S.powerset.image (fun T => T.prod id), f i := (prod_image (f:=f) inj).symm
       _ = _ := by rw [q61 S pr]; exact n.trans val

theorem q18 (S : Finset ℕ) (pr : ∀ p∈S, p.Prime ∧ Odd p) :
    q31 S % 4=3 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S=∅
    · subst S
      norm_num [q31,cyclotomic_one]
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr empty
    have odd : Odd (S.prod id) := by
      apply Nat.odd_iff.mpr
      exact Nat.ModEq.prod_one (n:=2) (f:=id) (fun q hq => Nat.odd_iff.mp (pr q hq).2)
    have big : 2 ≤ S.prod id := (pr p hp).1.two_le.trans (Nat.le_of_dvd odd.pos (dvd_prod_of_mem id hp))
    let A := S.powerset.erase S
    have proper : A.card+1=2^S.card := by
      dsimp [A]; rw [card_erase_add_one (mem_powerset.mpr (by rfl)),card_powerset]
    have poweven : 2 ∣ 2^S.card := dvd_pow_self 2 (card_pos.mpr ⟨p,hp⟩).ne'
    have oa : Odd A.card := Nat.odd_iff.mpr (by omega)
    have modprod := Nat.ModEq.prod (n:=4) (f:=q31) (g:=fun _ => 3) (s:=A) (by
      intro T hT
      obtain ⟨diff,sub⟩ := mem_erase.mp hT
      have hsub := mem_powerset.mp sub
      exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,diff⟩) (fun q hq => pr q (hsub hq)))
    have eqpow : (3:ℕ)^A.card ≡ 3 [MOD 4] := by
      obtain ⟨v,hv⟩ := oa
      rw [hv,pow_succ,pow_mul]
      exact (show (3^2:ℕ) ≡ 1 [MOD 4] by decide).pow v |>.mul_right 3 |>.trans (by simp [Nat.ModEq])
    simp only [prod_const] at modprod
    have other : (∏ T ∈ A, q31 T)%4=3 := modprod.trans eqpow
    have eq := q45 S (fun q hq => (pr q hq).1) odd
    rw [←mul_prod_erase S.powerset q31 (mem_powerset.mpr (by rfl))] at eq
    change q31 S*(∏ T ∈ A, q31 T)=_ at eq
    have even : 4∣2^S.prod id := pow_dvd_pow 2 big
    have m := congrArg (fun x : ℕ => x%4) eq
    change (q31 S*(∏ T ∈ A, q31 T))%4=(2^S.prod id+1)%4 at m
    rw [Nat.mul_mod,other] at m
    omega
end q64
namespace q71
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

theorem q16 (n : ℕ) (hn : n%4=3) : ∃ p, p.Prime ∧ p∣n ∧ p%4=3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p := n.minFac
    have pr : p.Prime := Nat.minFac_prime (by omega)
    have d : p∣n := Nat.minFac_dvd _
    by_cases h : p%4=3
    · exact ⟨p,pr,d,h⟩
    have odd : ¬ 2∣p := fun h => by have := h.trans d; omega
    obtain ⟨k,hk⟩ := d
    have km : k%4=3 := by
      have v := hn
      rw [hk,Nat.mul_mod,show p%4=1 by omega] at v
      simpa using v
    have lt : k<n := by
      have pp := pr.two_le
      have kp : 0<k := by omega
      rw [hk]
      nlinarith
    obtain ⟨z,hz,dz,mz⟩ := ih k lt km
    exact ⟨z,hz,dz.trans ⟨p,hk.trans (Nat.mul_comm ..)⟩,mz⟩

theorem q20 {p t : ℕ} (ho : Odd p) (pr : t.Prime) (nt : t ≠ 2)
    (div : t ∣ 2^p+1) : t%8=1 ∨ t%8=3 := by
  let _ : Fact t.Prime := ⟨pr⟩
  obtain ⟨j,hj⟩ := ho
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at v
  apply (ZMod.exists_sq_eq_neg_two_iff nt).mp
  refine ⟨(2:ZMod t)^(j+1),?_⟩
  rw [←pow_add,show j+1+(j+1)=p+1 by omega,pow_succ]
  linear_combination -2*v

theorem q36 {t : ℕ} (pr : t.Prime) (mod : t%8=3) (bt : 3<t) :
    (t%3=2) ∨ ∃ s : ℕ, s.Prime ∧ s%3=2 ∧ s≠2 ∧ s ∣ t+1 := by
  by_cases m : t%3=2
  · exact Or.inl m
  have d3 : ¬3 ∣ t := fun d => (Nat.ne_of_lt bt) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d)
  let b := (t+1)/4
  have eq : t+1=4*b := by dsimp [b]; omega
  have bm : b%3=2 := by omega
  obtain ⟨s,ps,d,sm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 b bm
  have odd : s≠2 := by rintro rfl; dsimp [b] at d; omega
  exact Or.inr ⟨s,ps,sm,odd,d.trans (eq ▸ dvd_mul_left b 4)⟩
end q71

namespace q68
open Finset q65 q67
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
private theorem q55 {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem q50 {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (q55 hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (q55 hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := q38 h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]


private theorem q6 {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp



private theorem q13 (Q : Finset ℕ) (hp : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) :
    (∏p∈Q,(1+1/(p:ℚ)))≤3/2 := by
  classical
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  obtain ⟨L,sub,hleaves,path⟩ := q19 Q (fun q h => ⟨(hp q h).1,(hp q h).2.1⟩) closed unique
  have late := q70.q53 (b:=3) (by decide) (by decide) (L.erase 7) (by
    intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,e,eq⟩ := hleaves q mem
    refine ⟨pr,?_,e,eq⟩
    have nq := (hp q (sub mem)).2.2
    by_contra! low
    have four := mersenne_small pr eq (by norm_num at low; omega)
    norm_num at low
    omega)
  have bound : (∏q∈L,β q)≤(4/3:ℚ)*(32/29) := by
    by_cases seven : 7∈L
    · rw [←mul_prod_erase L β seven]
      rw [show β 7=(4/3:ℚ) by norm_num [β]]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      norm_num [β] at late ⊢
      exact late
    · rw [erase_eq_of_notMem seven] at late
      norm_num [β] at late ⊢
      linarith
  exact (path.trans bound).trans (by norm_num)

private theorem q29 (x : ℚ) (hlo : 1/2<x) (hhi : x<2) {t k : ℕ}
    (eq : x*(2:ℚ)^k=2^t) : x=1 := by
  have pos : 0<(2:ℚ)^k := by positivity
  rcases lt_trichotomy k t with h|rfl|h
  · have h' := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show k+1≤t by omega)
    rw [pow_succ,←eq] at h'
    nlinarith only [h',mul_lt_mul_of_pos_right hhi pos]
  · exact mul_right_cancel₀ pos.ne' (by simpa using eq : x*(2:ℚ)^k=1*2^k)
  · have h' := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show t+1≤k by omega)
    rw [pow_succ] at h'
    nlinarith only [eq,h',mul_lt_mul_of_pos_right hlo pos]

private theorem q46 {a d t : ℕ} (odd : Odd a) (hd : d∈a.divisors)
    (T : Finset ℕ) (pr : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (closed : ∀ p∈T,∀ q,q.Prime → q≠2 → q∣p+1 → q∈T)
    (unique : ∀ q∈T,∀ p∈T,∀ r∈T,q∣p+1 → q∣r+1 → p=r)
    (eq : q31 d*(∏ p∈T,(p+1)) = 2^t*(∏ p∈T,p)) : False := by
  have da := Nat.dvd_of_mem_divisors hd
  obtain ⟨w,hw⟩ := da
  have od := (Nat.odd_mul.mp (hw ▸ odd)).1
  by_cases sq : Squarefree d
  · have mod : q31 d % 4=3 := by
      have val := q64.q18 d.primeFactors (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (fun he => (Nat.not_even_iff_odd.mpr od)
          (even_iff_two_dvd.mpr (he ▸ Nat.dvd_of_mem_primeFactors hp)))⟩)
      simpa only [q64.q31,id_eq,Nat.prod_primeFactors_of_squarefree sq,q31] using val
    obtain ⟨q,pq,dq,q4⟩ := q71.q16 _ mod
    have n2 : q≠2 := by omega
    have qmem : q∈T := by
      have dv := dq.mul_right (∏ p∈T,(p+1))
      rw [eq] at dv
      rcases pq.dvd_mul.mp dv with h|h
      · exact False.elim (n2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow h)))
      · obtain ⟨s,hs,ds⟩ := (pq.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp h
        rwa [(Nat.prime_dvd_prime_iff_eq pq (pr s hs).1).mp ds]
    have packetdiv : q31 d ∣ 2^a+1 := by
      rw [←q24 odd,←q22 _ odd.pos]; exact dvd_prod_of_mem q31 hd
    have e := q71.q20 odd pq n2 (dq.trans packetdiv)
    have no (s : ℕ) (st : s∈T) (res : s%3=2) : False := by
      have m := closed s st 3 Nat.prime_three (by decide) (by omega)
      exact (pr 3 m).2.2 rfl
    rcases q71.q36 pq (by omega) (by have := (pr q qmem).2.2; omega) with p|⟨s,ps,m,s2,ds⟩
    · exact no q qmem p
    · exact no s (closed q qmem s ps s2 ds) m
  · let A := ∏p∈T,(1+1/(p:ℚ))
    have lower : 1≤A := one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
    have upper : A≤3/2 := q13 T pr closed unique
    have prodpos : (0:ℚ)<((∏p∈T,p : ℕ):ℚ) := by exact_mod_cast prod_pos (fun p h => (pr p h).1.pos)
    have raw : A*(q31 d:ℚ)=(2:ℚ)^t := by
      dsimp [A]; rw [q6 (fun p h => (pr p h).1)]
      rw [div_mul_eq_mul_div]; apply (div_eq_iff prodpos.ne').mpr
      rw [mul_comm _ (q31 d : ℚ)]
      exact_mod_cast eq
    have balance : (A*q35 d)*(2:ℚ)^d.totient = (2:ℚ)^t := by
      rw [←raw]; dsimp [q35]; field_simp
    obtain ⟨b,bo,big,F,sign,lo,hi⟩ := q54 od sq
    let B := (2:ℚ)^b
    have hB : 8≤B := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) big
    have gap := q3 B hB
    have f1 : 1<F := (by dsimp [B] at *; apply (lt_div_iff₀ (by linarith)).mpr; linarith : 1<4*B/(4*B-3)).trans (gap.1.trans_le lo)
    have f2 : F<4/3 := (hi.trans_lt gap.2).trans (by apply (div_lt_iff₀ (by linarith)).mpr; linarith)
    rcases sign with rfl|sign
    · have high : A*q35 d<2 := by nlinarith only [mul_lt_mul_of_pos_left f2 (by linarith : 0<A),upper]
      have low : 1<A*q35 d := by nlinarith only [mul_lt_mul_of_pos_left f1 (by linarith : 0<A),lower]
      exact (ne_of_gt low) (q29 _ (by linarith) high balance)
    · have ep : 0<F := by linarith
      have inv : q35 d=1/F := by rw [sign]; simp
      rw [inv] at balance
      have hlo : 1/2<A/F := (lt_div_iff₀ ep).mpr (by linarith)
      have hhi : A/F<2 := (div_lt_iff₀ ep).mpr (by linarith)
      have val := q29 _ hlo hhi (by simpa only [div_eq_mul_inv,one_mul] using balance)
      have same : A=F := by simpa using (div_eq_iff ep.ne').mp val
      exact q30 bo big T (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) closed unique ⟨lo.trans_eq same.symm,same.trans_le hi⟩

set_option maxHeartbeats 1200000 in
private theorem q40 {a k c extra : ℕ} (co : Odd c) (has3 : 3∣c) {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (divides : (2^a+1)*extra*(∏ q∈Q,(q+1))∣2^k*c*(∏ q∈Q,q))
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι→ℕ)
    (src : (∏ i∈I,C i) ∣ 2^a+1)
    (impossible : ∀ i∈I, ∀ (T : Finset ℕ), (∀p∈T,p.Prime ∧ p≠2 ∧ p≠3) →
      (∀p∈T,∀q,q.Prime → q≠2 → q∣p+1 → q∈T) →
      (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
      ∀t:ℕ, C i*(∏p∈T,(p+1))=2^t*(∏p∈T,p) → False) :
    I.card ≤ ArithmeticFunction.cardFactors c := by
  classical
  obtain ⟨w,hw⟩ := divides
  let K := extra*w
  have E : (2^a+1)*K*(∏q∈Q,(q+1))=2^k*c*(∏q∈Q,q) := by rw [hw]; dsimp [K]; ring
  have pair (q : ℕ) (hq : q∈Q) := And.intro (hQ q hq).1 (hQ q hq).2.1
  have cnz := co.pos.ne'
  have kernel : ∀ q : ℕ, q.Prime → q∣c → q∈c.primeFactors :=
    fun q pr d => Nat.mem_primeFactors.mpr ⟨pr,d,cnz⟩
  have off {q : ℕ} (h : ¬q∣c) : q∉c.primeFactors := fun hq => h (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨child,root,uni,sep,sq,_,_,_⟩ := q63.q14 pair kernel E
  have unique (q : ℕ) (hq : q∈Q) := uni q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have separ (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have divis (i : ι) (hi : i∈I) := (dvd_prod_of_mem C hi).trans src
  have groups (i : ι) (hi : i∈I) := q23 (P:=Q) (D:=1) (divis i hi) unique separ
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose! T sub q9 edge _ inc using groups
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
      have dj := (q9 j hj q hq s).mp qj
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
  let G := (2^a+1)*K*(∏ p∈Q,(p+1))
  have all : (∏ i∈I,X i) ∣ G := by
    simp only [X,prod_mul_distrib]
    rw [←prod_biUnion (fun i hi j hj ne => dis i hi j hj ne)]
    exact mul_dvd_mul (src.trans (dvd_mul_right ..)) (prod_dvd_prod_of_subset _ _ _ unite)
  have Gpos : 0<G := by dsimp only [G]; rw [E]; exact Nat.mul_pos (Nat.mul_pos (by positivity) co.pos) (prod_pos (fun q h => (hQ q h).1.pos))
  have prodpos := Nat.pos_of_dvd_of_pos all Gpos
  have xpos (i : ι) (hi : i∈I) := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem X hi) prodpos
  have hit (i : ι) (hi : i∈I) : ∃ r : ℕ, r.Prime ∧ r∣c ∧ r∣X i := by
    by_contra! none
    have corefree {q : ℕ} (pr : q.Prime) (dvd : q∣X i) : ¬q∣c :=
      fun dc => none q pr dc dvd
    have entries (q : ℕ) (h : q∈T i) : q.Prime ∧ q≠2 ∧ q≠3 := by
      obtain ⟨pr,ne,nd⟩ := hQ q (sub i hi h)
      exact ⟨pr,ne,fun eq => nd (eq ▸ has3)⟩
    have updiv {p q : ℕ} (hp : p∈T i) (dq : q∣p+1) : q∣X i :=
      (dq.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hp)).mul_left (C i)
    have subX := (dvd_prod_of_mem X hi).trans all
    have support (q : ℕ) (pr : q.Prime) (n2 : q≠2) (_n3 : q≠3) : q∣X i ↔ q∈T i := by
      constructor
      · intro hd
        have no := off (corefree pr hd)
        rcases pr.dvd_mul.mp hd with hd|dp
        · have hs := hd.trans (divis i hi)
          exact (q9 i hi q (root q pr n2 no hs) hs).mpr hd
        · obtain ⟨r,hr,dr⟩ := (pr.prime.dvd_finsetProd_iff _).mp dp
          exact (edge i hi q (child q pr n2 no r (sub i hi hr) dr) r (sub i hi hr) dr).mpr hr
      · intro hq
        rcases inc i hi q hq with ds|⟨r,hr,dr⟩
        · exact ds.mul_right _
        · exact updiv hr dr
    have EQ := q50 (xpos i hi).ne' entries support
      (fun q hq hd => q63.q34 pair kernel E (hQ q (sub i hi hq)).1 (hQ q (sub i hi hq)).2.1
        (off (hQ q (sub i hi hq)).2.2) ((show q*q∣X i by simpa [pow_two] using hd).trans subX))
    have z : (X i).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (none 3 Nat.prime_three has3)
    rw [z,pow_zero,mul_one] at EQ
    refine impossible i hi (T i) entries ?_ ?_ _ EQ
    · intro p hp q pr h2 d
      have hq := child q pr h2 (off (corefree pr (updiv hp d))) p (sub i hi hp) d
      exact (edge i hi q hq p (sub i hi hp) d).mpr hp
    · exact fun q hq p hp r hr => unique q (sub i hi hq) p (sub i hi hp) r (sub i hi hr)
  choose! r prime core pay using hit
  let R := ∏i∈I,r i
  have payR : R∣G := (prod_dvd_prod_of_dvd (fun i => r i) X pay).trans all
  have two : R.Coprime (2^k) := Nat.Coprime.prod_left fun i hi =>
    ((prime i hi).coprime_iff_not_dvd.mpr (fun d => (Nat.not_even_iff_odd.mpr co)
      (even_iff_two_dvd.mpr (((Nat.prime_dvd_prime_iff_eq (prime i hi) Nat.prime_two).mp d) ▸ core i hi)))).pow_right _
  have ordinary : R.Coprime (∏p∈Q,p) := Nat.Coprime.prod_left fun i hi =>
    Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (prime i hi) (hQ q hq).1).mpr
      (fun eq => (hQ q hq).2.2 (eq ▸ core i hi))
  change R∣(2^a+1)*K*(∏p∈Q,(p+1)) at payR
  rw [E] at payR
  have dv := two.dvd_of_dvd_mul_left (ordinary.dvd_of_dvd_mul_right payR)
  have count (F : Finset ι) (hf : F ⊆ I) :
      ArithmeticFunction.cardFactors (∏i∈F,r i)=F.card := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      have ii := hf (mem_insert_self i F)
      have sub : F⊆I := fun j h => hf (mem_insert_of_mem h)
      rw [prod_insert hi,ArithmeticFunction.cardFactors_mul (prime i ii).ne_zero
        (prod_pos (fun j h => (prime j (sub h)).pos)).ne',
        ArithmeticFunction.cardFactors_apply_prime (prime i ii),ih sub,card_insert_of_notMem hi]
      omega
  obtain ⟨z,hz⟩ := dv
  have pn : R ≠ 0 := (prod_pos (fun i hi => (prime i hi).pos)).ne'
  have zn : z ≠ 0 := fun eq => cnz (by simpa [eq] using hz)
  have quota := ArithmeticFunction.cardFactors_mul pn zn
  rw [←hz,show ArithmeticFunction.cardFactors R=I.card from count I (Subset.rfl)] at quota
  omega


theorem q42 {a k c D : ℕ} (odd : Odd a) (co : Odd c) (has3 : 3∣c)
    {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (full : (2^a+1)*D*(∏ q∈Q,(q+1))∣2^k*c*(∏ q∈Q,q)) :
    a.divisors.card ≤ ArithmeticFunction.cardFactors c := by
  apply q40 co has3 hQ full a.divisors q31
  · rw [q22 _ odd.pos,q24 odd]
  · intro i hi T pr closed unique t eq
    exact q46 odd hi T pr closed unique eq

end q68


namespace q66
open Finset Filter
open scoped BigOperators Topology

noncomputable def q62 (q : ℕ) : ℕ := orderOf (-2 : ZMod q)
noncomputable def q31 (d : ℕ) : Finset ℕ := by
  classical
  exact (2^d+1).primeFactors.filter (fun q => q ≠ 3 ∧ q62 q = d)

theorem q25 {a q : ℕ} (odd : Odd a) (div : q ∣ 2^a+1) : q62 q ∣ a := by
  apply orderOf_dvd_of_pow_eq_one
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at z
  rw [odd.neg_pow]
  linear_combination -z

theorem q41 {q d : ℕ} (odd : Odd d) (hd : q62 q = d) : q ∣ 2^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have h := pow_orderOf_eq_one (-2 : ZMod q)
  change (-2 : ZMod q)^(q62 q) = 1 at h
  rw [hd, odd.neg_pow] at h
  linear_combination -h

theorem q44 {q : ℕ} (pr : q.Prime) (no : q ≠ 2) : q62 q ∣ q-1 := by
  let _ : Fact q.Prime := ⟨pr⟩
  apply orderOf_dvd_of_pow_eq_one
  apply ZMod.pow_card_sub_one_eq_one
  apply neg_ne_zero.mpr
  intro z
  have dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast z)
  exact no ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dvd)

private theorem q49 {d : ℕ} (hd : 0<d) : (q31 d).card ≤ d := by
  classical
  have sub : q31 d ⊆ (2^d+1).primeFactors := filter_subset ..
  have dv := (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) sub).trans (Nat.prod_primeFactors_dvd _)
  have cap := Nat.le_of_dvd (by positivity : 0<2^d+1) dv
  have lo : (2:ℕ)^(q31 d).card ≤ ∏ q∈q31 d,q := by
    simpa using prod_le_prod' (fun q (hq : q∈q31 d) => (Nat.prime_of_mem_primeFactors (sub hq)).two_le)
  by_contra! bad
  have more := Nat.pow_le_pow_right (by decide : 0<2) (show d+1 ≤ (q31 d).card by omega)
  have big : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  rw [pow_succ] at more
  omega

theorem q10 {d q : ℕ} (hd : 0<d) (hq : q∈q31 d) :
    ∃ j : ℕ, 0<j ∧ q = d*j+1 := by
  obtain ⟨mem,_,ho⟩ := mem_filter.mp hq
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
  have no : q≠2 := by
    rintro rfl
    have hh : Odd ((2:ℕ)^d+1) := (even_two.pow_of_ne_zero hd.ne').add_one
    exact (Nat.not_even_iff_odd.mpr hh) (even_iff_two_dvd.mpr dv)
  obtain ⟨j,hit⟩ := ho ▸ q44 pr no
  have := pr.two_le
  exact ⟨j,by by_contra! bad; simp [show j=0 by omega] at hit; omega,by omega⟩

noncomputable def q7 (q : ℕ) : ℝ := Real.log (1+1/(q:ℝ))
noncomputable def q8 (d : ℕ) : ℝ := ∑ q∈q31 d,q7 q

theorem q21 (q : ℕ) : 0 ≤ q7 q :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity))

theorem q33 (q : ℕ) : q7 q ≤ 1/(q:ℝ) := by
  simpa [q7] using Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<1+1/(q:ℝ))

theorem q1 {J d : ℕ} (jpos : 0<J) (large : J*J ≤ d) :
    q8 d ≤ 2/(J:ℝ) := by
  classical
  have dp : 0<d := (Nat.mul_pos jpos jpos).trans_le large
  let U := (q31 d).filter (fun q => q≤d*J)
  let V := q31 d \ U
  have usub : U ⊆ q31 d := filter_subset ..
  have sub : U ⊆ (range J).image (fun j => d*j+1) := by
    intro q hq
    obtain ⟨j,_,rfl⟩ := q10 dp (usub hq)
    have lim := (mem_filter.mp hq).2
    exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (by omega : d*j<d*J)),rfl⟩
  have uc : U.card ≤ J := (card_le_card sub).trans (card_image_le.trans_eq (card_range J))
  have vc : V.card ≤ d := (card_le_card sdiff_subset).trans (q49 dp)
  have jp : (0:ℝ)<J := by exact_mod_cast jpos
  have dp' : (0:ℝ)<d := by exact_mod_cast dp
  have ju : (J:ℝ)*J≤d := by exact_mod_cast large
  have u : ∑q∈U,q7 q ≤ (J:ℝ)/d := by
    calc
      _ ≤ ∑_q∈U,(1/(d:ℝ)) := by
        apply sum_le_sum; intro q hq
        obtain ⟨j,hj,rfl⟩ := q10 dp (usub hq)
        have h := Nat.le_mul_of_pos_right d hj
        exact (q33 _).trans (one_div_le_one_div_of_le dp' (by exact_mod_cast (show d≤d*j+1 by omega)))
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; simp only [div_eq_mul_inv, one_mul]; gcongr
  have v : ∑q∈V,q7 q ≤ (d:ℝ)/(d*J) := by
    calc
      _ ≤ ∑_q∈V,(1/((d:ℝ)*J)) := by
        apply sum_le_sum; intro q hq
        obtain ⟨mem,out⟩ := mem_sdiff.mp hq
        have lim : d*J<q := by by_contra! le; exact out (mem_filter.mpr ⟨mem,le⟩)
        exact (q33 _).trans (one_div_le_one_div_of_le (mul_pos dp' jp) (by exact_mod_cast lim.le))
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; simp only [div_eq_mul_inv, one_mul]; gcongr
  have eq := sum_sdiff usub (f:=q7)
  change (∑q∈V,q7 q)+(∑q∈U,q7 q)=q8 d at eq
  have h₁ : (J:ℝ)/d ≤ 1/J := (div_le_div_iff₀ dp' jp).mpr (by simpa)
  have h₂ : (d:ℝ)/(d*J)=1/J := by field_simp
  rw [show (2:ℝ)/J = 1/J + 1/J by ring]
  linarith [eq,u,v,h₁,h₂]


noncomputable def q9 (a : ℕ) := (2^a+1).primeFactors.erase 3

theorem q56 {a : ℕ} (odd : Odd a) :
    (∑q∈q9 a,q7 q) = ∑d∈a.divisors,q8 d := by
  classical
  have maps (q : ℕ) (hq : q∈q9 a) : q62 q ∈ a.divisors :=
    Nat.mem_divisors.mpr ⟨q25 odd (Nat.dvd_of_mem_primeFactors (mem_erase.mp hq).2),odd.pos.ne'⟩
  rw [←sum_fiberwise_of_maps_to maps q7]
  apply sum_congr rfl
  intro d hd
  have dv := (Nat.mem_divisors.mp hd).1
  have od := odd.of_dvd_nat dv
  have eq : (q9 a).filter (fun q => q62 q = d) = q31 d := by
    ext q
    constructor
    · intro h
      obtain ⟨mem,ho⟩ := mem_filter.mp h
      obtain ⟨ne,pr⟩ := mem_erase.mp mem
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pr,
        q41 od ho,by positivity⟩,ne,ho⟩
    · intro h
      obtain ⟨mem,ne,ho⟩ := mem_filter.mp h
      obtain ⟨k,hk⟩ := dv
      have seed := pow_orderOf_eq_one (-2 : ZMod q)
      change (-2 : ZMod q)^(q62 q) = 1 at seed
      have value : (-2 : ZMod q)^a=1 := by rw [hk,←ho,pow_mul,seed,one_pow]
      rw [odd.neg_pow] at value
      have div : q ∣ 2^a+1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        linear_combination -value
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors mem,div,by positivity⟩⟩,ho⟩
  rw [eq]
  rfl

end q66


namespace q69
open Finset Set
open scoped Pointwise

theorem q5 (f : ℕ → ℝ) (pos : ∀ n, 0≤f n)
    (small : ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n≥N, f n<ε) :
    (Set.range (fun n => -f n)).IsWF := by
  classical
  rw [Set.isWF_iff_no_descending_seq]
  intro g anti mem
  obtain ⟨j,hj⟩ := mem 0
  have down := anti (show 0<1 by decide)
  have eps : 0 < -g 1 := by linarith [pos j]
  obtain ⟨N,hn⟩ := small _ eps
  let T := (Finset.range N).image (fun n => -f n)
  have contained (n : ℕ) : g (n+1) ∈ T := by
    obtain ⟨i,hi⟩ := mem (n+1)
    have lim := anti.antitone (show 1≤n+1 by omega)
    have lt : i<N := by by_contra! h; linarith [hn i h]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr lt,hi⟩
  exact Set.isWF_iff_no_descending_seq.mp T.finite_toSet.isWF (fun n => g (n+1))
    (fun _ _ h => anti (Nat.succ_lt_succ h)) contained

def q47 (S : Set ℝ) : ℕ → Set ℝ
  | 0 => {0}
  | k+1 => q47 S k ∪ (S + q47 S k)

theorem q26 {S : Set ℝ} (wf : S.IsWF) (k : ℕ) : (q47 S k).IsWF := by
  induction k with
  | zero => exact (Set.finite_singleton (0:ℝ)).isWF
  | succ k ih => exact ih.union (wf.add ih)

theorem q2 {ι : Type*} {S : Set ℝ} (I : Finset ι) (f : ι → ℝ)
    (mem : ∀ i∈I, f i∈S) (k : ℕ) (le : I.card ≤ k) : (∑i∈I,f i) ∈ q47 S k := by
  classical
  induction k generalizing I with
  | zero =>
    have := Finset.card_eq_zero.mp (show I.card=0 by omega)
    simp [this,q47]
  | succ k ih =>
    by_cases small : I.card ≤ k
    · exact Or.inl (ih _ mem small)
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<I.card)
      rw [←Finset.add_sum_erase I f hi]
      exact Or.inr (Set.mem_add.mpr ⟨_,mem i hi,_,ih (I.erase i)
        (fun j h => mem j (Finset.mem_of_mem_erase h))
        (by have := Finset.card_erase_add_one hi; omega),rfl⟩)

theorem q58 {T : Set ℝ} (wt : T.IsWF) (g : ℕ → ℝ) (anti : StrictAnti g) :
    ∃ A : ℕ, ∀ a, g a ∈ T → a ≤ A := by
  classical
  let U := T ∩ Set.range g
  have wf : U.IsWF := wt.mono Set.inter_subset_left
  by_cases non : U.Nonempty
  · obtain ⟨z,hz⟩ := (wf.min_mem non).2
    refine ⟨z,fun a ha => ?_⟩
    have bound := wf.min_le non (show g a ∈ U from ⟨ha,⟨a,rfl⟩⟩)
    by_contra! h
    have := anti h
    linarith
  · exact ⟨0,fun a ha => (non ⟨g a,ha,a,rfl⟩).elim⟩

end q69


namespace q66
open Finset Set
open scoped Pointwise

private theorem q15 : (Set.range (fun n => -q7 n)).IsWF := by
  apply q69.q5 _ q21
  intro ε pos
  obtain ⟨B,hB⟩ := exists_nat_gt (1/ε)
  refine ⟨B,fun n hn => (q33 n).trans_lt ?_⟩
  have low : (1:ℝ)/ε<n := hB.trans_le (by exact_mod_cast hn)
  have pn : (0:ℝ)<n := (by positivity : 0<(1:ℝ)/ε).trans low
  exact (div_lt_iff₀ pn).mpr (by linarith [(div_lt_iff₀ pos).mp low])

private theorem q12 : (Set.range (fun n => -q8 n)).IsWF := by
  apply q69.q5 _ (fun _ => sum_nonneg (fun q _ => q21 q))
  intro ε pos
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/ε)
  have jp : (0:ℝ)<J := (by positivity : (0:ℝ)<2/ε).trans hJ
  refine ⟨J*J,fun n hn => (q1 (by exact_mod_cast jp) hn).trans_lt ?_⟩
  exact (div_lt_iff₀ jp).mpr (by linarith [(div_lt_iff₀ pos).mp hJ])

theorem q11 (K L : ℕ) (w : ℝ) :
    ∃ A : ℕ, ∀ (a : ℕ) (Q : Finset ℕ), Odd a → q9 a ⊆ Q →
      a.divisors.card ≤ K → (Q \ q9 a).card ≤ L →
      q7 (2^a) + ∑q∈Q,q7 q = w → a ≤ A := by
  classical
  let T := q69.q47 (Set.range (fun n => -q8 n)) K +
    q69.q47 (Set.range (fun n => -q7 n)) L
  have wf : T.IsWF := (q69.q26 q12 K).add
    (q69.q26 q15 L)
  have dec : StrictAnti (fun a : ℕ => q7 (2^a)-w) := by
    intro a b lt
    apply sub_lt_sub_right
    apply Real.log_lt_log (by positivity)
    apply add_lt_add_right
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1<2) lt
  obtain ⟨A,cap⟩ := q69.q58 wf _ dec
  refine ⟨A,fun a Q odd sub dc qc eq => cap a ?_⟩
  have x := q69.q2 a.divisors (fun d => -q8 d)
    (fun i _ => Set.mem_range_self i) K dc
  have y := q69.q2 (Q \ q9 a) (fun q => -q7 q)
    (fun i _ => Set.mem_range_self i) L qc
  refine Set.mem_add.mpr ⟨_,x,_,y,?_⟩
  simp only [Finset.sum_neg_distrib]
  linarith [sum_sdiff sub (f:=q7),q56 odd]

theorem q17 {a e k D : ℕ} (odd : Odd a) {Q : Finset ℕ}
    (pr : ∀q∈Q,q.Prime)
    (full : (2^a+1)*D*(∏q∈Q,(q+1)) ∣ 2^k*3^e*(∏q∈Q,q)) :
    q9 a ⊆ Q := by
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  obtain ⟨pq,dv,_⟩ := Nat.mem_primeFactors.mp mem
  have dvd := (((dv.trans (dvd_mul_right ..)).trans (dvd_mul_right ..)).trans full)
  rcases pq.dvd_mul.mp dvd with left|right
  · rcases pq.dvd_mul.mp left with two|three
    · have eq := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow two)
      subst q
      exact ((Nat.not_even_iff_odd.mpr ((even_two.pow_of_ne_zero odd.pos.ne').add_one))
        (even_iff_two_dvd.mpr dv)).elim
    · exact (ne ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp (pq.dvd_of_dvd_pow three))).elim
  · obtain ⟨r,hr,d⟩ := (pq.prime.dvd_finsetProd_iff _).mp right
    exact ((Nat.prime_dvd_prime_iff_eq pq (pr r hr)).mp d) ▸ hr

theorem q27 {a e : ℕ} {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (eq : (2^a+1)*(1+3^e)*(∏q∈Q,(q+1)) = 2^(a+1)*3^e*(∏q∈Q,q)) :
    q7 (2^a) + ∑q∈Q,q7 q = Real.log (2*(3:ℝ)^e/(1+3^e)) := by
  have pp : (0:ℝ)< ∏q∈Q,(q:ℝ) := prod_pos (fun q h => by exact_mod_cast (pr q h).pos)
  have prod : (∏q∈Q,(1+1/(q:ℝ))) = (∏q∈Q,((q:ℝ)+1))/(∏q∈Q,(q:ℝ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl; intro q h
    field_simp [show (q:ℝ)≠0 by exact_mod_cast (pr q h).ne_zero]
  have cast : ((2:ℝ)^a+1)*(1+3^e)*(∏q∈Q,((q:ℝ)+1))=2^(a+1)*3^e*(∏q∈Q,(q:ℝ)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) eq
    push_cast at h
    exact h
  have ratio : (1+1/((2:ℝ)^a))*(∏q∈Q,(1+1/(q:ℝ))) = 2*(3:ℝ)^e/(1+3^e) := by
    rw [prod]
    field_simp [pp.ne']
    rw [pow_succ] at cast
    linarith only [cast]
  have h := congrArg Real.log ratio
  rw [Real.log_mul (by positivity) (by exact (prod_pos (fun q h => by positivity)).ne'),
    Real.log_prod (fun q h => by positivity)] at h
  simpa only [q7,Nat.cast_pow,Nat.cast_ofNat] using h

end q66


/-! Finiteness with boundedly many uncharged secondary primes. -/
namespace q66
open Finset

private theorem q28 {a e : ℕ} {Q : Finset ℕ}
    (good : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : (2^a+1)*(1+3^e)*(∏q∈Q,(q+1)) = 2^(a+1)*3^e*(∏q∈Q,q)) :
    (Q.filter (fun q => 3∣q+1)).card ≤ e := by
  classical
  let T := Q.filter (fun q => 3∣q+1)
  have dv : 3^T.card ∣ ∏q∈Q,(q+1) := by
    have small : (∏_q∈T,3) ∣ ∏q∈T,(q+1) := prod_dvd_prod_of_dvd _ _ (fun _ h => (mem_filter.mp h).2)
    simpa using small.trans (prod_dvd_prod_of_subset _ _ _ (filter_subset ..))
  have full := dv.trans (dvd_mul_left (∏q∈Q,(q+1)) ((2^a+1)*(1+3^e)))
  rw [eq] at full
  have co : Nat.Coprime 3 (∏q∈Q,q) := Nat.Coprime.prod_right (fun q h =>
    (Nat.coprime_primes Nat.prime_three (good q h).1).mpr (good q h).2.2.symm)
  have strip : Nat.Coprime (3^T.card) (2^(a+1)*(∏q∈Q,q)) :=
    (((by decide : Nat.Coprime 3 2).pow_right _).mul_right co).pow_left _
  have dvd : 3^T.card ∣ 3^e := strip.dvd_of_dvd_mul_left (by simpa only [mul_right_comm] using full)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_dvd (by positivity) dvd)

theorem q51 (e K : ℕ) (positive : 0<e) :
    ∃ A : ℕ, ∀ (a : ℕ) (Q : Finset ℕ), Odd a →
    (∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3) →
    (2^a+1)*(1+3^e)*(∏q∈Q,(q+1)) = 2^(a+1)*3^e*(∏q∈Q,q) →
    (Q.filter (fun q => ¬ q ∣ (2^a+1)*(1+3^e) ∧ ¬ 3 ∣ q+1)).card ≤ K → a ≤ A := by
  classical
  obtain ⟨A,cap⟩ := q11 e (((1+3^e:ℕ).primeFactors.card+e)+K)
    (Real.log (2*(3:ℝ)^e/(1+3^e)))
  refine ⟨A,fun a Q oa good eq count => ?_⟩
  have full := dvd_of_eq eq
  have primes := fun q h => (good q h).1
  have sub := q17 oa primes full
  have budget := q68.q42 oa ((by decide : Odd 3).pow) (dvd_pow_self 3 positive.ne')
    (fun q h => ⟨(good q h).1,(good q h).2.1,fun hd =>
      (good q h).2.2 ((Nat.prime_dvd_prime_iff_eq (good q h).1 Nat.prime_three).mp
        ((good q h).1.dvd_of_dvd_pow hd))⟩) full
  rw [ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_three] at budget
  apply cap a Q oa sub budget _ (q27 primes eq)
  let C := (1+3^e:ℕ).primeFactors
  let T := Q.filter (fun q => 3∣q+1)
  let F := Q.filter (fun q => ¬q ∣ (2^a+1)*(1+3^e) ∧ ¬3∣q+1)
  have cover : Q \ q9 a ⊆ (C∪T)∪F := by
    intro q hq
    obtain ⟨mem,out⟩ := mem_sdiff.mp hq
    have np : ¬q∣2^a+1 := fun dv => out (mem_erase.mpr
      ⟨(good q mem).2.2,Nat.mem_primeFactors.mpr ⟨primes q mem,dv,by positivity⟩⟩)
    by_cases d : q ∣ 1+3^e
    · exact mem_union_left _ (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨primes q mem,d,by positivity⟩))
    by_cases charge : 3∣q+1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,charge⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem,fun h => ((primes q mem).dvd_mul.mp h).elim np d,charge⟩)
  have ht : T.card≤e := q28 good eq
  exact (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left ht _)) count))

end q66

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R3.H1 := q66.q51
