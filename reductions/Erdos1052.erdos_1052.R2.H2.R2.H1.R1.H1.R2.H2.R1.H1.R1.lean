import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1

/-!
# The three-adic budget of odd seed pairs

The complementary binary seed contains a factor of 3. A residue-19
marked prime forces a distinct residue-2 simple prime in its shift's odd
part, so its grandchild product contributes another factor of 3. There
are two such contributions when both marked primes are residue 19.
The residual balance forces these factors into the fixed core.
The remaining pair bounds separate the 1/1, mixed, and 19/19 cases.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      p % 24 = 1 → r % 24 = 1 →
      (1 + p = 2 * ordCompl[2] (1 + p) ∨ 1 + p = 4 * ordCompl[2] (1 + p)) →
      (1 + r = 2 * ordCompl[2] (1 + r) ∨ 1 + r = 4 * ordCompl[2] (1 + r)) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      min p r ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      ((p % 24 = 1 ∧ r % 24 = 19) ∨ (p % 24 = 19 ∧ r % 24 = 1)) →
      (1 + p = 2 * ordCompl[2] (1 + p) ∨ 1 + p = 4 * ordCompl[2] (1 + p)) →
      (1 + r = 2 * ordCompl[2] (1 + r) ∨ 1 + r = 4 * ordCompl[2] (1 + r)) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      9 ∣ c → min p r ≤ B

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      p % 24 = 19 → r % 24 = 19 →
      (1 + p = 2 * ordCompl[2] (1 + p) ∨ 1 + p = 4 * ordCompl[2] (1 + p)) →
      (1 + r = 2 * ordCompl[2] (1 + r) ∨ 1 + r = 4 * ordCompl[2] (1 + r)) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      27 ∣ c → min p r ≤ B

open Finset

theorem prime_residue {d : ℕ} (hd : d%3=2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ q%3=2 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain ⟨p,hp,hpD⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
    by_cases htwo : p%3=2
    · exact ⟨p,hp,hpD,htwo⟩
    have hzero : p%3≠0 := fun he =>
      (by omega : ¬ 3 ∣ d) ((Nat.dvd_of_mod_eq_zero he).trans hpD)
    have hone : p%3=1 := by omega
    obtain ⟨k,hk⟩ := hpD
    have hmod : k%3=2 := by
      rw [hk,Nat.mul_mod,hone,one_mul,Nat.mod_mod] at hd
      exact hd
    have hlt : k<d := by
      rw [hk]
      exact (show k<2*k by omega).trans_le (Nat.mul_le_mul_right k hp.two_le)
    obtain ⟨q,hq,hqK,hqMod⟩ := ih k hlt hmod
    exact ⟨q,hq,hk.symm ▸ hqK.mul_left p,hqMod⟩

theorem residue_child {p : ℕ} {U : Finset ℕ}
    (hp : p%24=19)
    (shape : 1+p=2*ordCompl[2] (1+p) ∨ 1+p=4*ordCompl[2] (1+p))
    (primes : ∀ q∈U,q.Prime)
    (hdiv : ordCompl[2] (1+p) ∣ ∏ q∈U,q) :
    ∃ q∈U, q ∣ ordCompl[2] (1+p) ∧ 3 ∣ ordCompl[2] (1+q) := by
  let d := ordCompl[2] (1+p)
  change 1+p=2*d ∨ 1+p=4*d at shape
  have hdb : d%3=2 := by
    rcases shape with he | he
    · have even : 2∣d := ⟨d/2,by omega⟩
      exact False.elim (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+p≠0) even)
    · omega
  obtain ⟨q,hq,hqd,mod⟩ := prime_residue hdb
  obtain ⟨r,hr,qr⟩ := (hq.prime.dvd_finsetProd_iff _).mp (hqd.trans hdiv)
  have eq : q=r := (Nat.prime_dvd_prime_iff_eq hq (primes r hr)).mp qr
  have hqU : q∈U := eq.symm ▸ hr
  have h3 : 3∣1+q := ⟨(1+q)/3,by omega⟩
  have split := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  rw [←split] at h3
  have cop : Nat.Coprime 3 (2^(1+q).factorization 2) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by decide)).pow_right _
  exact ⟨q,hqU,hqd,cop.dvd_of_dvd_mul_left h3⟩

theorem prod_three_val {W : Finset ℕ} (pr : ∀ q∈W, q.Prime) :
    (∏ q∈W,q).factorization 3 = if 3∈W then 1 else 0 := by
  classical
  have other {q : ℕ} (hq : q∈W) (ne : q≠3) : q.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q hq)).mp hd).symm
  rw [Nat.factorization_prod_apply (fun q hq => (pr q hq).ne_zero)]
  by_cases h : 3∈W
  · rw [if_pos h,Finset.sum_eq_single_of_mem 3 h (fun q hq ne => other hq ne)]
    simp [Nat.prime_three.factorization]
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun q hq => other hq (fun he => h (he ▸ hq)))

theorem force_core_three {c k : ℕ} {W : Finset ℕ}
    (hc : c≠0) (hk : 2≤k) (pr : ∀ q∈W,q.Prime)
    (excludeThree : 3∣c → 3∉W) (budget : 3^k ∣ c*(∏ q∈W,q)) :
    3^k ∣ c := by
  classical
  have nz : (∏ q∈W,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (pr q hq).ne_zero)
  have le := (Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero hc nz)).mp budget
  rw [Nat.factorization_mul hc nz,Finsupp.coe_add,Pi.add_apply,prod_three_val pr] at le
  have h3 : 3∣c := by
    by_contra no
    rw [Nat.factorization_eq_zero_of_not_dvd no] at le
    split at le <;> omega
  rw [if_neg (excludeThree h3),add_zero] at le
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hc).mpr le

theorem two_grandchildren {U : Finset ℕ} {p r : ℕ} (pr : ∀ q∈U,q.Prime)
    (p19 : p%24=19) (r19 : r%24=19)
    (pShape : 1+p=2*ordCompl[2] (1+p) ∨ 1+p=4*ordCompl[2] (1+p))
    (rShape : 1+r=2*ordCompl[2] (1+r) ∨ 1+r=4*ordCompl[2] (1+r))
    (cop : Nat.Coprime (ordCompl[2] (1+p)) (ordCompl[2] (1+r)))
    (hprod : ordCompl[2] (1+p)*ordCompl[2] (1+r) ∣ ∏ q∈U,q) :
    3^2 ∣ ∏ q∈U,ordCompl[2] (1+q) := by
  let f := fun q : ℕ => ordCompl[2] (1+q)
  have pdiv : ordCompl[2] (1+p) ∣ ∏ q∈U,q := (dvd_mul_right _ _).trans hprod
  have rdiv : ordCompl[2] (1+r) ∣ ∏ q∈U,q := (dvd_mul_left _ _).trans hprod
  obtain ⟨x,hx,hxp,h3x⟩ := residue_child p19 pShape pr pdiv
  obtain ⟨y,hy,hyr,h3y⟩ := residue_child r19 rShape pr rdiv
  have hne : x≠y := fun eq =>
    (pr x hx).not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd hxp (eq.symm ▸ hyr))
  have subset : ({x,y} : Finset ℕ) ⊆ U := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hx
    · exact hy
  calc
    3^2 ∣ f x*f y := by simpa only [pow_two] using (mul_dvd_mul h3x h3y)
    _ = ∏ q∈({x,y} : Finset ℕ),f q := by rw [Finset.prod_pair hne]
    _ ∣ ∏ q∈U,f q := Finset.prod_dvd_prod_of_subset _ _ f subset

theorem seed_cofactor_three {a p r : ℕ} (odd : Odd a) (hp : p.Prime) (hr : r.Prime)
    (p3 : 3<p) (r3 : 3<r) (pair : p*r∣2^a+1) : 3∣(2^a+1)/(p*r) := by
  have seed : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have np : ¬3∣p := fun hd =>
    (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd)
  have nr : ¬3∣r := fun hd =>
    (by omega : 3≠r) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd)
  have rest : ¬3∣p*r := fun hd => (Nat.prime_three.dvd_mul.mp hd).elim np nr
  have e := Nat.div_mul_cancel pair
  exact (Nat.prime_three.dvd_mul.mp (e.symm ▸ seed)).resolve_right rest

theorem multiply_budget {K X Y k : ℕ} (seed : 3∣K) (children : 3^k∣X) (d : K*X∣Y) :
    3^(k+1)∣Y := by
  rw [pow_succ,mul_comm (3^k) 3]
  exact (mul_dvd_mul seed children).trans d

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1.H1 := by
  intro first mixed both c hc power
  obtain ⟨A1,h1⟩ := first c hc power
  obtain ⟨A2,h2⟩ := mixed c hc power
  obtain ⟨A3,h3⟩ := both c hc power
  have b1 : A1≤A1+A2+A3 := by omega
  have b2 : A2≤A1+A2+A3 := by omega
  have b3 : A3≤A1+A2+A3 := by omega
  refine ⟨A1+A2+A3,?_⟩
  intro a S b u ha odd card sub pr bal p r pp rp pair pm rm ne p3 r3 po ro pc rc cross seed sq support
    pClass rClass pShape rShape residual
  let U := (S.erase p).erase r
  let V := (ordCompl[2] (1+p)*ordCompl[2] (1+r)).primeFactors
  let W := U \ V
  let K := (2^a+1)/(p*r)
  let X := ∏ q∈U,ordCompl[2] (1+q)
  have up : ∀ q∈U,q.Prime := fun q hq =>
    (pr q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).1
  have wp : ∀ q∈W,q.Prime := fun q hq => up q (Finset.mem_sdiff.mp hq).1
  have excludeThree : 3∣c → 3∉W := by
    intro hc3 hm
    have hu := (Finset.mem_sdiff.mp hm).1
    exact (pr 3 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).2 (hc3.mul_left _)
  have nz : c≠0 := (Odd.pos hc).ne'
  have seed3 : 3∣K := seed_cofactor_three odd pp rp p3 r3 pair
  change K*X ∣ c*(∏ q∈W,q) at residual
  have one_budget : 3∣X → 9∣c := fun h =>
    force_core_three nz (by decide : 2≤1+1) wp excludeThree
      (multiply_budget seed3 (k:=1) (by simpa only [pow_one] using h) residual)
  have p_child : p%24=19 → 3∣X := by
    intro h
    have pd : ordCompl[2] (1+p) ∣ ∏ q∈U,q := (dvd_mul_right _ _).trans support
    obtain ⟨q,hq,_,h3q⟩ := residue_child h pShape up pd
    exact h3q.trans (Finset.dvd_prod_of_mem (fun t => ordCompl[2] (1+t)) hq)
  have r_child : r%24=19 → 3∣X := by
    intro h
    have rd : ordCompl[2] (1+r) ∣ ∏ q∈U,q := (dvd_mul_left _ _).trans support
    obtain ⟨q,hq,_,h3q⟩ := residue_child h rShape up rd
    exact h3q.trans (Finset.dvd_prod_of_mem (fun t => ordCompl[2] (1+t)) hq)
  rcases pClass with p1 | p19
  · rcases rClass with r1 | r19
    · have le := h1 a S ha odd card sub pr bal p r pp rp pair pm rm ne p3 r3 po ro pc rc cross seed sq support
        p1 r1 pShape rShape residual
      exact le.trans b1
    · have hc9 := one_budget (r_child r19)
      have le := h2 a S ha odd card sub pr bal p r pp rp pair pm rm ne p3 r3 po ro pc rc cross seed sq support
        (Or.inl ⟨p1,r19⟩) pShape rShape residual hc9
      exact le.trans b2
  · rcases rClass with r1 | r19
    · have hc9 := one_budget (p_child p19)
      have le := h2 a S ha odd card sub pr bal p r pp rp pair pm rm ne p3 r3 po ro pc rc cross seed sq support
        (Or.inr ⟨p19,r1⟩) pShape rShape residual hc9
      exact le.trans b2
    · have s2 : 3^2∣X := two_grandchildren up p19 r19 pShape rShape cross support
      have hc27 : 27∣c := force_core_three nz (by decide : 2≤2+1) wp excludeThree
        (multiply_budget seed3 (k:=2) s2 residual)
      have le := h3 a S ha odd card sub pr bal p r pp rp pair pm rm ne p3 r3 po ro pc rc cross seed sq support
        p19 r19 pShape rShape residual hc27
      exact le.trans b3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1_H1_R1
