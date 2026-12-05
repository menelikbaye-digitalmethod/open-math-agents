import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3

/-!
The fixed elevenfold power of 3 gives a finite support problem after the forced
primes are removed. Use @studer's six-prime cancellation from #35627 and the
ordinary-prime recovery of @npnelson in #42323. Canceling the three additional
primes required by this parent exposes an exact five-unit ternary budget.
The periods modulo 23 and 31 constrain their ordinary prime suppliers.
A nonsquare modulo 5 in the reduced binary term gives a terminal-prime
obstruction when the exponent is prime and is three modulo four.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

private theorem ordinary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 11) :
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ P ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → (q ∈ P ↔ q ∣ n)) ∧
    ({7,17,67,83,331,661}:Finset ℕ) ⊆ P ∧
    (2^a+1)*(1+3^11)*(∏ p∈P,(p+1)) = 2^(a+1)*3^11*(∏ p∈P,p) := by
  have hn0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun hh =>
      h3 ((hu r).mp ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn h3 (by norm_num) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hp (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  refine ⟨hp, by simp, ?_, E1052Strip.forced_fixed child seed, E⟩
  intro q hq q2 q3
  simp [Nat.mem_primeFactors,hq,hn0,q2,q3]

private theorem supports {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 11)
    (h5 : 5 ∣ n) (h11 : 11 ∣ n) (h19 : 19 ∣ n) :
    let a := padicValNat 2 n
    ∃ R V : Finset ℕ, (∀ p, p ∈ R ↔ p.Prime ∧ p ∣ n ∧ p ∉ ({2,3,7,17,67,83,331,661} : Finset ℕ)) ∧
      (2^a+1)*2^13*(∏ p∈R,(p+1)) = 2^(a+1)*3^8*(∏ p∈R,p) ∧
      (∀ p, p ∈ V ↔ p.Prime ∧ p ∣ n ∧
      p ∉ ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ)) ∧
      (2^a+1)*2^18*(∏ p∈V,(p+1)) = 2^(a+1)*(3^6*209)*(∏ p∈V,p) := by
  let F := ({7,17,67,83,331,661} : Finset ℕ)
  let T := ({5,11,19} : Finset ℕ)
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  let R := P \ F
  let V := R \ T
  obtain ⟨hp,h3,memP,core,E⟩ := ordinary hn hu he
  have hR := E1052Strip.strip_eleven core E
  change (2^(padicValNat 2 n)+1)*8192*(∏ p∈R,(p+1)) =
    2^(padicValNat 2 n+1)*6561*(∏ p∈R,p) at hR
  have p5 : 5 ∈ P := (memP 5 (by decide) (by decide) (by decide)).mpr h5
  have p11 : 11 ∈ P := (memP 11 (by decide) (by decide) (by decide)).mpr h11
  have p19 : 19 ∈ P := (memP 19 (by decide) (by decide) (by decide)).mpr h19
  have sub : T ⊆ R := by
    intro p h
    simp only [T,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact mem_sdiff.mpr ⟨p5,by decide⟩
    · exact mem_sdiff.mpr ⟨p11,by decide⟩
    · exact mem_sdiff.mpr ⟨p19,by decide⟩
  refine ⟨R, V, ?_, hR, ?_, ?_⟩
  · intro p
    have hn0 : n ≠ 0 := hn.2.ne'
    have hset : ({2,3,7,17,67,83,331,661} : Finset ℕ) = ({2,3} : Finset ℕ) ∪ F := by decide
    simp only [hset,R,P,mem_sdiff,mem_filter,mem_erase,mem_singleton,mem_union,mem_insert,
      Nat.mem_primeFactors,not_or]
    tauto
  · intro p
    have hn0 : n ≠ 0 := hn.2.ne'
    have hset : ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ) = (({2,3} : Finset ℕ) ∪ F) ∪ T := by decide
    simp only [hset,V,R,P,mem_sdiff,mem_filter,mem_erase,mem_singleton,mem_union,
      mem_insert,Nat.mem_primeFactors,not_or]
    tauto
  · rw [← prod_sdiff (f := fun p : ℕ => p+1) sub, ← prod_sdiff (f := fun p : ℕ => p) sub] at hR
    have u : (∏ p∈T,(p+1)) = 1440 := by decide
    have v : (∏ p∈T,p) = 1045 := by decide
    rw [u,v] at hR
    change (2^(padicValNat 2 n)+1)*2^18*(∏ p ∈ R \ T,(p+1)) =
      2^(padicValNat 2 n+1)*(3^6*209)*(∏ p ∈ R \ T,p)
    nlinarith only [hR]

private theorem exact_budget {a : ℕ} {V : Finset ℕ} (odd : Odd a)
    (hp : ∀ p ∈ V, p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^18*(∏ p∈V,(p+1)) = 2^(a+1)*(3^6*209)*(∏ p∈V,p)) :
    padicValNat 3 a + ∑ p∈V,(p+1).factorization 3 = 5 := by
  have val := congrArg (fun t : ℕ => t.factorization 3) E
  have hn (p : ℕ) (_ : p ∈ V) : p+1 ≠ 0 := by omega
  have hq (p : ℕ) (h : p ∈ V) := (hp p h).1.ne_zero
  have hz (p : ℕ) (h : p ∈ V) : p.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (hp p h).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p h).1).mp d).symm)
  have two (k : ℕ) : (2^k).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h))
  have bin : (2^a+1).factorization 3 = 1 + padicValNat 3 a := by
    rw [Nat.factorization_def _ Nat.prime_three]
    simpa [padicValNat.self (by decide : 1 < 3)] using
      (padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3) (by decide) (by decide) odd)
  have const : ((3:ℕ)^6*209).factorization 3 = 6 := by decide +kernel
  change (((2^a+1)*2^18)*(∏ p∈V,(p+1))).factorization 3 =
    ((2^(a+1)*(3^6*209))*(∏ p∈V,p)).factorization 3 at val
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hn),
    Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hq),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)] at val
  simp only [Finsupp.add_apply,Nat.factorization_prod_apply hn,
    Nat.factorization_prod_apply hq, two, bin, Finset.sum_eq_zero hz, add_zero, zero_add] at val
  rw [const] at val
  omega

private theorem period_excludes {a c k : ℕ} (hk : 0 < k)
    (period : (2 : ZMod c)^k = 1)
    (ban : ∀ i : Fin k, (2 : ZMod c)^i.val+1 ≠ 0) :
    ¬c ∣ 2^a+1 := by
  intro h
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) c).mpr h
  push_cast at z
  have eq : (2 : ZMod c)^a = 2^(a%k) := by
    conv_lhs => rw [←Nat.mod_add_div a k, pow_add, pow_mul, period, one_pow, mul_one]
  rw [eq] at z
  exact ban ⟨a%k,Nat.mod_lt a hk⟩ z

/-- Neither 23 nor 31 divides the binary term. The paid 5 and 7 exclude
229 and 433 as suppliers. The next possible primes are 367 and 557. -/
private theorem named_suppliers {a : ℕ} {V : Finset ℕ}
    (hP : ∀ p ∈ V, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ V) (h7 : 7 ∉ V)
    (E : (2^a+1)*2^18*(∏ p∈V,(p+1)) = 2^(a+1)*(3^6*209)*(∏ p∈V,p)) :
    (23 ∈ V → ∃ r ∈ V, 23 ∣ r+1 ∧ (r = 137 ∨ 367 ≤ r) ∧
      ∀ s ∈ V, 23 ∣ s+1 → s = r) ∧
    (31 ∈ V → ∃ r ∈ V, 31 ∣ r+1 ∧ (r = 61 ∨ 557 ≤ r) ∧
      ∀ s ∈ V, 31 ∣ s+1 → s = r) := by
  have ker (p : ℕ) (pr : p.Prime) (hd : p ∣ 3^6*209) : p ∈ ({3,11,19} : Finset ℕ) := by
    rw [show (209:ℕ)=11*19 by decide] at hd
    rcases pr.dvd_mul.mp hd with h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow h)
      simp [eq]
    · rcases pr.dvd_mul.mp h with h | h
      · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 11)).mp h
        simp [eq]
      · have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 19)).mp h
        simp [eq]
  obtain ⟨child,_,unique,_⟩ := facts hP ker E
  have donor {c : ℕ} (pr : c.Prime) (c2 : c ≠ 2) (h : c ∈ V) (nb : ¬c ∣ 2^a+1) :
      ∃ s ∈ V, c ∣ s+1 := by
    have dl : c ∣ (2^a+1)*2^18*(∏ p∈V,(p+1)) := by
      rw [E]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p : ℕ => p) h) _
    have dn : ¬c ∣ (2^a+1)*2^18 := fun hh => (pr.dvd_mul.mp hh).elim nb
      (fun ht => c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow ht)))
    exact (Prime.dvd_finsetProd_iff pr.prime _).mp ((pr.dvd_mul.mp dl).resolve_left dn)
  constructor
  · intro h
    obtain ⟨r,hr,hd⟩ := donor (by decide : Nat.Prime 23) (by decide) h
      (period_excludes (k:=11) (by decide) (by decide) (by decide))
    refine ⟨r,hr,hd,?_,fun s hs hsd => unique 23 (by decide) (by decide) (by decide) s hs r hr hsd hd⟩
    by_cases large : 367 ≤ r
    · exact Or.inr large
    have no5 := fun hh => h5 (child 5 (by decide) (by decide) (by decide) r hr hh)
    have small : ∀ i : Fin 367, i.val.Prime → 23∣i.val+1 → ¬5∣i.val+1 → i.val=137 := by decide +kernel
    exact Or.inl (small ⟨r,by omega⟩ (hP r hr).1 hd no5)
  · intro h
    obtain ⟨r,hr,hd⟩ := donor (by decide : Nat.Prime 31) (by decide) h
      (period_excludes (k:=5) (by decide) (by decide) (by decide))
    refine ⟨r,hr,hd,?_,fun s hs hsd => unique 31 (by decide) (by decide) (by decide) s hs r hr hsd hd⟩
    by_cases large : 557 ≤ r
    · exact Or.inr large
    have no7 := fun hh => h7 (child 7 (by decide) (by decide) (by decide) r hr hh)
    have small : ∀ i : Fin 557, i.val.Prime → 31∣i.val+1 → ¬7∣i.val+1 → i.val=61 := by decide +kernel
    exact Or.inl (small ⟨r,by omega⟩ (hP r hr).1 hd no7)

namespace ElevenQuinary
private theorem square_residues {l : List ℕ}
    (h : ∀ d ∈ l, d%5 = 1 ∨ d%5 = 4) : l.prod%5 = 1 ∨ l.prod%5 = 4 := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd := h d (by simp)
    have hl := ih (fun p hp => h p (by simp [hp]))
    rw [List.prod_cons, Nat.mul_mod]
    rcases hd with h | h <;> rcases hl with g | g <;> rw [h,g] <;> decide

/-- On the two indicated odd residue classes, an ordinary binary prime has
nonsquare residue modulo 5.  The forced root 3 is first removed exactly once. -/
theorem nonsquare_root {a : ℕ} (a3 : ¬3 ∣ a) (a4 : a%4=3) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q ∣ 2^a+1 ∧ (q%5=2 ∨ q%5=3) := by
  have cases : a%12=7 ∨ a%12=11 := by omega
  have periodic : Nat.ModEq 45 (2^a) (2^(a%12)) := by
    conv_lhs => rw [show a = a%12+12*(a/12) by omega, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (2^(a%12))).mul ((by decide : Nat.ModEq 45 (2^12) 1).pow (a/12))
  change 2^a % 45 = 2^(a%12) % 45 at periodic
  have rem : 2^a%45=38 ∨ 2^a%45=23 := by
    rcases cases with h|h <;> rw [h] at periodic <;> norm_num at periodic <;> omega
  let m := (2^a+1)/3
  have hprod : 2^a+1=3*m := by dsimp [m]; omega
  have good : m%5=3 ∧ ¬3∣m ∧ ¬2∣m := by
    have oddpow : 2 ∣ 2^a := dvd_pow_self 2 (by omega : a≠0)
    dsimp [m]; omega
  have m0 : m ≠ 0 := by omega
  by_contra! hn
  have one (q : ℕ) (mem : q ∈ m.primeFactorsList) : q%5 = 1 ∨ q%5 = 4 := by
    have pr := Nat.prime_of_mem_primeFactorsList mem
    have div := Nat.dvd_of_mem_primeFactorsList mem
    have r5 : q%5 ≠ 0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp (Nat.dvd_of_mod_eq_zero h)
      subst q; omega
    have q2 : q ≠ 2 := by rintro rfl; exact good.2.2 div
    have q3 : q ≠ 3 := by rintro rfl; exact good.2.1 div
    have ndiv : q ∣ 2^a+1 := hprod ▸ div.trans (dvd_mul_left _ _)
    have neg := hn q pr q2 q3 ndiv
    omega
  have result := square_residues one
  rw [Nat.prod_primeFactorsList m0] at result
  omega
private theorem order_bound {a q : ℕ} (ha : a.Prime) (a2 : a≠2) (hq : q.Prime) (q2 : q≠2)
    (q3 : q≠3) (hd : q ∣ 2^a+1) : 2*a ∣ q-1 := by
  let _ : Fact a.Prime := ⟨ha⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have neg := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr hd
  push_cast at neg
  have hneg : (2:ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left neg
  have hp : (4:ZMod q)^a=1 := by
    rw [show (4:ZMod q) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul, hneg]; norm_num
  have h4 : (4:ZMod q)≠1 := by
    intro he
    have hh : ((3:ℕ):ZMod q)=0 := by push_cast; linear_combination he
    exact q3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp hh))
  have hn : (4:ZMod q)≠0 := by
    intro h
    rw [h,zero_pow ha.ne_zero] at hp
    exact zero_ne_one hp
  have d := ZMod.orderOf_dvd_card_sub_one hn
  rw [orderOf_eq_prime hp h4] at d
  have qodd := hq.odd_of_ne_two q2
  exact (ha.coprime_iff_not_dvd.mpr (fun dd => a2 ((Nat.prime_dvd_prime_iff_eq ha Nat.prime_two).mp dd))).symm.mul_dvd_of_dvd_of_dvd (by obtain ⟨k,h⟩ := qodd; omega) d

theorem residual_witness {a : ℕ} {V : Finset ℕ}
    (hp : ∀ p ∈ V, p.Prime ∧ p≠2 ∧ p≠5)
    (E : (2^a+1)*2^18*(∏ p∈V,(p+1))=2^(a+1)*(3^6*209)*(∏ p∈V,p))
    (ha : a.Prime) (big : 512≤a) (a4 : a%4=3) :
    ∃ q ∈ V, q.Prime ∧ 2*a ∣ q-1 ∧ q ∣ 2^a+1 ∧ (q%5=2 ∨ q%5=3) ∧
      (∀ z ∈ V, ¬q ∣ z+1) ∧ ¬∃ p∈V, ∃ r∈V, q+1=2*p ∧ p+1=2*r := by
  have a3 : ¬3 ∣ a := fun h => (by omega : a≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp h).symm
  obtain ⟨q,hq,q2,q3,d,h5⟩ := nonsquare_root a3 a4
  have ord := order_bound ha (by omega) hq q2 q3 d
  have hi := Nat.le_of_dvd (by have := hq.two_le; omega : 0<q-1) ord
  let C := ({3,11,19}:Finset ℕ)
  have covered (c : ℕ) (pr : c.Prime) (dv : c ∣ 3^6*209) : c ∈ C := by
    change c ∣ 3^6*(11*19) at dv
    have eqs : c=3 ∨ c=11 ∨ c=19 := by
      rcases pr.dvd_mul.mp dv with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow h))
      · rcases pr.dvd_mul.mp h with h | h
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 11)).mp h))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 19)).mp h))
    simpa [C] using eqs
  obtain ⟨child,root,_,free,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) covered E
  have qC : q∉C := by simp [C]; omega
  have qV := root q hq q2 qC d
  have no4 (z : ℕ) (zV : z∈V) : z%5≠4 := by
    intro h
    have five := child 5 (by decide) (by decide) (by decide) z zV (by omega)
    exact (hp 5 five).2.2 rfl
  refine ⟨q,qV,hq,ord,d,h5,free q hq q2 qC d,?_⟩
  rintro ⟨p,pV,r,rV,hqp,hpr⟩
  have p4 := no4 p pV
  have r4 := no4 r rV
  omega

end ElevenQuinary

/-- Finite-support restrictions in the 31-present, 23-absent branch of the six-prime cancellation. -/
def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 512 ≤ a → a%2=1 →
    (∀ p ∈ R, p.Prime ∧ p ∉ ({2,3,7,17,67,83,331,661} : Finset ℕ)) →
    ({5,11,19,31} : Finset ℕ) ⊆ R → 23 ∉ R →
    (2^a+1)*2^13*(∏ p∈R,(p+1)) = 2^(a+1)*3^8*(∏ p∈R,p) →
    (37 ∈ R ∧ ((43 ∈ R ∧ 61 ∈ R) ∨ (43 ∈ R ∧ 47 ∈ R ∧ 73 ∈ R) ∨ (47 ∈ R ∧ 61 ∈ R ∧ 73 ∈ R)))

/-- After removing nine known primes, the remaining supports have exactly five ternary units
shared with the exponent, restricted suppliers for 23 and 31, and a nonsquare binary factor
in the specified prime-exponent phase. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (V : Finset ℕ), 512 ≤ a → a%2=1 →
    (∀ p ∈ V, p.Prime ∧ p ∉ ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ)) →
    (2^a+1)*2^18*(∏ p∈V,(p+1)) = 2^(a+1)*(3^6*209)*(∏ p∈V,p) →
    padicValNat 3 a + (∑ p∈V,(p+1).factorization 3) = 5 →
    (23 ∈ V → ∃ r ∈ V, 23 ∣ r+1 ∧ (r=137 ∨ 367 ≤ r) ∧ ∀ s ∈ V, 23 ∣ s+1 → s=r) →
    (31 ∈ V → ∃ r ∈ V, 31 ∣ r+1 ∧ (r=61 ∨ 557 ≤ r) ∧ ∀ s ∈ V, 31 ∣ s+1 → s=r) →
    (a.Prime → a%4=3 → ∃ q ∈ V, q.Prime ∧ 2*a ∣ q-1 ∧ q ∣ 2^a+1 ∧ (q%5=2 ∨ q%5=3) ∧
      (∀ z ∈ V, ¬q ∣ z+1) ∧ ¬∃ p∈V, ∃ r∈V, q+1=2*p ∧ p+1=2*r) →
    (23 ∈ V ∨ (31 ∈ V ∧ 23 ∉ V ∧ (37 ∈ V ∧ ((43 ∈ V ∧ 61 ∈ V) ∨ (43 ∈ V ∧ 47 ∈ V ∧ 73 ∈ V) ∨ (47 ∈ V ∧ 61 ∈ V ∧ 73 ∈ V))))) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H2 := by
  rintro narrow ⟨A, bound⟩
  refine ⟨max 511 A, ?_⟩
  intro n hn hu he odd h5 h11 h19 sides
  let a := padicValNat 2 n
  by_cases small : a ≤ 511
  · exact small.trans (le_max_left _ _)
  have large : 512 ≤ a := by omega
  obtain ⟨R,V,memR,eqR,memV,eqV⟩ := supports hn hu he h5 h11 h19
  have rIn (q : ℕ) (prime : q.Prime) (out : q ∉ ({2,3,7,17,67,83,331,661} : Finset ℕ)) : q ∈ R ↔ q ∣ n :=
    ⟨fun h => ((memR q).mp h).2.1, fun h => (memR q).mpr ⟨prime,h,out⟩⟩
  have vIn (q : ℕ) (prime : q.Prime) (out : q ∉ ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ)) : q ∈ V ↔ q ∣ n :=
    ⟨fun h => ((memV q).mp h).2.1, fun h => (memV q).mpr ⟨prime,h,out⟩⟩
  have valid (p : ℕ) (hp : p ∈ V) : p.Prime ∧ p ∉ ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ) := ⟨((memV p).mp hp).1, ((memV p).mp hp).2.2⟩
  have absent (p : ℕ) (x : p ∈ ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ)) : p ∉ V := fun h => (valid p h).2 x
  have good (p : ℕ) (h : p ∈ V) : p.Prime ∧ p ≠ 2 :=
    ⟨(valid p h).1, fun e => absent 2 (by decide) (e ▸ h)⟩
  have ledger := exact_budget (Nat.odd_iff.mpr odd)
    (fun p h => ⟨(valid p h).1,fun e => absent 3 (by decide) (e ▸ h)⟩) eqV
  obtain ⟨sup23, sup31⟩ := named_suppliers good (absent 5 (by decide)) (absent 7 (by decide)) eqV
  have hp5 (p : ℕ) (h : p ∈ V) : p.Prime ∧ p≠2 ∧ p≠5 :=
    ⟨(good p h).1,(good p h).2, fun e => absent 5 (by decide) (e ▸ h)⟩
  have marked (pr : a.Prime) (a4 : a%4=3) :=
    ElevenQuinary.residual_witness hp5 eqV pr large a4
  apply le_trans (bound a V large odd valid eqV ledger sup23 sup31 marked ?_) (le_max_right _ _)
  by_cases p23 : 23 ∈ V
  · exact Or.inl p23
  right
  have n23 : ¬23 ∣ n := fun h => p23 ((vIn 23 (by decide) (by decide)).mpr h)
  have n31 := sides.resolve_left n23
  refine ⟨(vIn 31 (by decide) (by decide)).mpr n31,p23,?_⟩
  have core : ({5,11,19,31}:Finset ℕ) ⊆ R := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact (rIn 5 (by decide) (by decide)).mpr h5
    · exact (rIn 11 (by decide) (by decide)).mpr h11
    · exact (rIn 19 (by decide) (by decide)).mpr h19
    · exact (rIn 31 (by decide) (by decide)).mpr n31
  have pack := narrow a R large odd
    (fun q h => ⟨((memR q).mp h).1,((memR q).mp h).2.2⟩) core
    (fun h => n23 ((rIn 23 (by decide) (by decide)).mp h)) eqR
  have tr (q : ℕ) (hq : q ∈ ({37,43,47,61,73}:Finset ℕ)) : q ∈ R ↔ q ∈ V := by
    have safe : ∀ p ∈ ({37,43,47,61,73}:Finset ℕ), p.Prime ∧ p ∉ ({2,3,7,17,67,83,331,661} : Finset ℕ) ∧ p ∉ ({2,3,5,7,11,17,19,67,83,331,661} : Finset ℕ) := by decide
    obtain ⟨pp,rs,vs⟩ := safe q hq
    exact (rIn q pp rs).trans (vIn q pp vs).symm
  simpa only [tr 37 (by decide),tr 43 (by decide),tr 47 (by decide),
    tr 61 (by decide),tr 73 (by decide)] using pack

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1
