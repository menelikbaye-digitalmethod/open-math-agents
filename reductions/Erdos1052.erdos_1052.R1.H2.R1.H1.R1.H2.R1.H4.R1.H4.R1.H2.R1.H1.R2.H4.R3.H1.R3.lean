import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3

import Mathlib.Tactic.NormNum.Prime

import Mathlib.Tactic.ReduceModChar



/-! A finite bound on the least remaining prime in the single-repeated-17 branch.

After 3, 5, 7 and 13 are removed, with 67 also removed if present,
the remaining rational product is 65/64 or 4355/4352. A prime p divides
the successor of at most one remaining prime q. Since both primes are
one modulo three, q+1 has the form (6j+2)p. Fourteen explicit rational
weights improve the bound obtained by allowing every cofactor >= 2.
The geometric tails and the small cases are certified separately.

The old lists of five and eleven possible least primes are reduced to three
and six. Three residue classes of the exponent of 17 are excluded separately.
The remaining uniform bounds are the two hypotheses below.

The residual product identity and its supplier argument follow @proxical's
merged reduction #53794. Its endpoint counts are sharpened here.
-/
-- uses note #255334


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R3



/-- The residual equation with 67 absent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (a e : ℕ) (Q : Finset ℕ),
    20 ≤ a → a%8=4 → a.Coprime 4849845 → 256 ≤ e → e%256=0 →
    (∀ d ∈ ({16384,65536,131072} : Finset ℕ), e % (2*d) ≠ d) →
    (∀ p ∈ Q, p.Prime ∧ 64 < p ∧ p≠67 ∧ p%3=1 ∧ ¬7∣p+1) →
    (∀ c ∈ ({5,13} : Finset ℕ), ∃! p, p∈Q ∧ c∣p+1) →
    (∃ r ∈ ({79,103,127} : Finset ℕ), r∈Q ∧ ∀ p∈Q,r≤p) →
    (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*∏ p ∈ Q,(1+1/(p:ℚ)) = 65/64 → a≤A


/-- The residual equation with 67 present. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a e : ℕ) (Q : Finset ℕ),
    20 ≤ a → a%8=4 → a.Coprime 4849845 → 256 ≤ e → e%256=0 →
    (∀ d ∈ ({16384,65536,131072} : Finset ℕ), e % (2*d) ≠ d) →
    (∀ p ∈ Q, p.Prime ∧ 1450 < p ∧ p≠67 ∧ p%3=1 ∧ ¬7∣p+1) →
    (∀ c ∈ ({5,13,67} : Finset ℕ), ∃! p, p∈Q ∧ c∣p+1) →
    (∃ r ∈ ({1663,1741,2143,2311,2719,4159} : Finset ℕ), r∈Q ∧ ∀ p∈Q,r≤p) →
    (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*∏ p ∈ Q,(1+1/(p:ℚ)) = 4355/4352 → a≤A


/-! Two distinct prime divisors of 17^(2^14)+1 have successors divisible
by 5. Candidate factors from FactorDB, checked here. The factor P and its
primality certificate already appeared in CodeWhale44's no-five branch.
The two additional levels 16 and 17 have successor chains with excess valuation at 3. -/
namespace SeedExponent14

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem binpow {p : ℕ} (g : ZMod (p+1)) (k : ℕ) :
    g ^ k = npowBinRecAuto k g := by
  change npowRecAuto k g = _
  rw [npowRec_eq_npowBinRec]

private theorem primeP : Nat.Prime 17787322369 := by
  apply lucas_primality _ (7 : ZMod 17787322369)
  · rw [binpow]; decide +kernel
  · intro q hq hd
    rw [show 17787322369-1 = (2:ℕ)^16*3^2*53*569 by decide] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [binpow]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [binpow]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)).mp h
        subst q; rw [binpow]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 569)).mp h
      subst q; rw [binpow]; decide +kernel

private theorem primeQ : Nat.Prime 29918035969 := by
  apply lucas_primality _ (14 : ZMod 29918035969)
  · rw [binpow]; decide +kernel
  · intro q hq hd
    rw [show 29918035969-1 = (2:ℕ)^16*3*19*8009 by decide] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [binpow]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp h
          subst q; rw [binpow]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp h
        subst q; rw [binpow]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 8009)).mp h
      subst q; rw [binpow]; decide +kernel

private theorem seed {p : ℕ} (h : (17:ZMod p)^16384 = -1) : p ∣ 1+17^16384 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,h,add_neg_cancel]

theorem twin_prime_divisors :
    Nat.Prime 17787322369 ∧ Nat.Prime 29918035969 ∧
    17787322369 ∣ 1+17^16384 ∧ 29918035969 ∣ 1+17^16384 ∧
    5 ∣ 17787322369+1 ∧ 5 ∣ 29918035969+1 :=
  ⟨primeP, primeQ, seed (by rw [binpow]; decide +kernel),
    seed (by rw [binpow]; decide +kernel), by decide, by decide⟩

theorem exclude_level_fourteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) :
    n.factorization 17 % 32768 ≠ 16384 := by
  intro hres
  have hn17 := (hRep 17).mpr rfl
  have h17 : 17 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hn17.1,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans hn17.2.2,hn.2.ne'⟩
  have hs (p : ℕ) (hp : p∈n.primeFactors) (hp2 : p≠2) (hp17 : p≠17) : n.factorization p=1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact hp17 ((hRep p).mp ⟨hprime,hp2,
      (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨hP,hbal⟩ := kernel_balance_one hn h17 (by decide) hs
  have hK (p : ℕ) (hp : p.Prime) (hd : p ∣ 17^n.factorization 17) : p ∈ ({17} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,hseed,_⟩ := facts hP hK hbal
  obtain ⟨pp,pq,dp,dq,fp,fq⟩ := twin_prime_divisors
  have dl := one_add_pow_dvd_of_odd_mul (z:=17) (e0:=16384) hres
  have mp := hseed _ pp (by decide) (by decide) (dp.trans dl)
  have mq := hseed _ pq (by decide) (by decide) (dq.trans dl)
  exact (by decide : 17787322369 ≠ 29918035969)
    (unique 5 (by decide) (by decide) (by decide) _ mp _ mq fp fq)

private theorem primeU : Nat.Prime 1060999004161 := by
  apply lucas_primality _ (7 : ZMod 1060999004161)
  · rw [binpow]; decide +kernel
  · intro q hq hd
    rw [show 1060999004161-1 = (2:ℕ)^19*3^2*5*44971 by decide] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [binpow]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [binpow]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp h
        subst q; rw [binpow]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 44971)).mp h
      subst q; rw [binpow]; decide +kernel

private theorem primeW : Nat.Prime 330301441 := by
  apply lucas_primality _ (22 : ZMod 330301441)
  · rw [binpow]; decide +kernel
  · intro q hq hd
    rw [show 330301441-1 = (2:ℕ)^20*3^2*5*7 by decide] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [binpow]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [binpow]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp h
        subst q; rw [binpow]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp h
      subst q; rw [binpow]; decide +kernel


theorem exclude_large_dyadic_levels {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17) :
    ∀ d ∈ ({16384,65536,131072} : Finset ℕ), n.factorization 17 % (2*d) ≠ d := by
  have hn17 := (hRep 17).mpr rfl
  have h17 : 17 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hn17.1,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans hn17.2.2,hn.2.ne'⟩
  have hs (p : ℕ) (hp : p∈n.primeFactors) (hp2 : p≠2) (hp17 : p≠17) : n.factorization p=1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact hp17 ((hRep p).mp ⟨hprime,hp2,
      (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨hP,hbal⟩ := kernel_balance_one hn h17 (by decide) hs
  have hK (p : ℕ) (hp : p.Prime) (hd : p ∣ 17^n.factorization 17) : p ∈ ({17} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow hd))

  obtain ⟨close,_,unique,_,_,sqfree,hseed,_⟩ := facts hP hK hbal
  have lift (p d : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp17 : p≠17)
      (hpow : (17:ZMod p)^d = -1) (hres : n.factorization 17 % (2*d) = d) :
      p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({17} : Finset ℕ)) := by
    have hd : p ∣ 1+17^d := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,hpow,add_neg_cancel]
    exact hseed _ hp hp2 (by simpa using hp17) (hd.trans (one_add_pow_dvd_of_odd_mul hres))
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · exact exclude_level_fourteen hn hRep
  · intro hres
    have hu := lift 1060999004161 65536 primeU (by decide) (by decide)
      (by rw [binpow]; decide +kernel) hres
    have hu1 := close 47459 (by norm_num) (by decide) (by decide) _ hu (by decide)
    have hu2 := close 102551 (by norm_num) (by decide) (by decide) _ hu (by decide)
    exact (by decide : 47459 ≠ 102551) (unique 3 (by decide) (by decide) (by decide)
      _ hu1 _ hu2 (by decide) (by decide))
  · intro hres
    have hw := lift 330301441 131072 primeW (by decide) (by decide)
      (by rw [binpow]; decide +kernel) hres
    have hw1 := close 251 (by norm_num) (by decide) (by decide) _ hw (by decide)
    exact sqfree 3 (by decide) (by decide) (by decide) _ hw1 (by decide)

end SeedExponent14


/-! Decreasing paths and the possible prime factors at their endpoints. -/

namespace ResidualRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow two_mul_le)

/-- Retain an edge to another residual prime whenever there is one.
The endpoints are exactly the primes whose successor has no residual factor. -/
theorem graph {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
    (unique : ∀ c ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, c ∣ p+1 → c ∣ r+1 → p=r) :
    ∃ g : ℕ → ℕ, (∀ p ∈ Q, g p ∈ Q → g p ∣ p+1 ∧ g p < p) ∧
      (∀ p ∈ Q, ∀ r ∈ Q, g p ∈ Q → g p=g r → p=r) ∧
      (∀ p ∈ Q, g p ∉ Q ↔ ∀ c ∈ Q, ¬ c ∣ p+1) := by
  classical
  let S := fun p : ℕ => Q.filter (fun c => c ∣ p+1)
  let g := fun p : ℕ => if h : (S p).Nonempty then (S p).min' h else 0
  have hzero : 0 ∉ Q := fun h => Nat.not_prime_zero (hQ _ h).1
  have lift (p : ℕ) (h : (S p).Nonempty) : g p ∈ Q ∧ g p ∣ p+1 := by
    have hm := (S p).min'_mem h
    rw [show g p = (S p).min' h by simp [g,h]]
    exact Finset.mem_filter.mp hm
  have good (p : ℕ) (hg : g p ∈ Q) : g p ∣ p+1 := by
    by_cases h : (S p).Nonempty
    · exact (lift p h).2
    · exact (hzero (by simpa [g,h] using hg)).elim
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p hp hg
    have hd := good p hg
    have hstep := two_mul_le (hQ _ hg).1 (hQ _ hg).2 (hQ _ hp).1 (hQ _ hp).2 hd
    have hge := (hQ _ hg).1.two_le
    exact ⟨hd,by omega⟩
  · intro p hp r hr hg he
    exact unique (g p) hg p hp r hr (good p hg) (he ▸ good r (he ▸ hg))
  · intro p _
    constructor
    · intro hg c hc hd
      exact hg (lift p ⟨c,Finset.mem_filter.mpr ⟨hc,hd⟩⟩).1
    · intro hn hg
      exact hn _ hg (good _ hg)

/-- At a path endpoint every available core prime occurs at most once. -/
theorem shape {a e p : ℕ} {P C D : Finset ℕ}
    (hP : ∀ c ∈ P, c.Prime ∧ c ≠ 2)
    (hD : ∀ c ∈ D, c.Prime ∧ c ≠ 2 ∧ c ≠ 17)
    (E : (2^a+1)*(1+17^e)*∏ q ∈ P,(q+1) = 2^(a+1)*17^e*∏ q ∈ P,q)
    (avail : ∀ q ∈ P \ C, ∀ c ∈ C, c ∣ q+1 → c ∈ D)
    (hp : p ∈ P \ C) (endpt : ∀ c ∈ P \ C, ¬ c ∣ p+1) :
    ∃ k j : ℕ, 1 ≤ k ∧ p+1 = 2^k*17^j*∏ c ∈ D.filter (fun c => c ∣ p+1),c := by
  classical
  let U := D.filter (fun c => c ∣ p+1)
  obtain ⟨close,_,_,_,_,sq,_⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have hpP := (Finset.mem_sdiff.mp hp).1
  have hU {c : ℕ} (hc : c ∈ U) : c.Prime ∧ c ≠ 2 ∧ c ≠ 17 :=
    hD c (Finset.mem_filter.mp hc).1
  have h2 : 2 ∉ U := fun h => (hU h).2.1 rfl
  have h17 : 17 ∉ U := fun h => (hU h).2.2 rfl
  have cover : (p+1).primeFactors ⊆ insert 2 (insert 17 U) := by
    intro c hc
    obtain ⟨hc', hd, _⟩ := Nat.mem_primeFactors.mp hc
    by_cases h : c=2
    · simp [h]
    by_cases h' : c=17
    · simp [h']
    have hP' := close c hc' h (by simpa using h') p hpP hd
    have hcC : c ∈ C := by
      by_contra hno
      exact endpt c (Finset.mem_sdiff.mpr ⟨hP',hno⟩) hd
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨avail _ hp _ hcC hd,hd⟩))
  have ex (c : ℕ) (hc : c ∈ U) : (p+1).factorization c = 1 := by
    have hd := (Finset.mem_filter.mp (show c ∈ D.filter _ from hc)).2
    obtain ⟨hprime,hne,hne'⟩ := hU hc
    have hn := sq c hprime hne (by simpa using hne') p hpP
    apply le_antisymm
    · by_contra! big
      have htwo : 2 ≤ (p+1).factorization c := big
      exact hn (by simpa [pow_two] using (hprime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr htwo)
    · exact hprime.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have twodiv : 2 ∣ p+1 := by
    have := (hP p hpP).1.odd_of_ne_two (hP p hpP).2
    obtain ⟨k,hk⟩ := this
    exact ⟨k+1,by omega⟩
  refine ⟨(p+1).factorization 2,(p+1).factorization 17,
    Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) twodiv, ?_⟩
  calc p+1 = ∏ c ∈ (p+1).primeFactors,c^(p+1).factorization c :=
        Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
    _ = ∏ c ∈ insert 2 (insert 17 U), c^(p+1).factorization c := by
        apply Finset.prod_subset cover
        intro c _ hc
        have hz : (p+1).factorization c = 0 := Finsupp.notMem_support_iff.mp (by simpa using hc)
        simp [hz]
    _ = _ := by
        rw [Finset.prod_insert (by simp [h2]),Finset.prod_insert h17,← mul_assoc]
        congr 1
        exact Finset.prod_congr rfl (fun c hc => by rw [ex c hc,pow_one])

end ResidualRoots


namespace ResidualLoss

/-- Each edge from q to c uses at most half the weight of c. The unique
incoming edge at c lets those inequalities be summed over the whole forest. -/
theorem path {Q : Finset ℕ} (g : ℕ → ℕ)
    (lo : ∀ p ∈ Q, 2 ≤ p)
    (step : ∀ q ∈ Q, g q ∈ Q → 2*g q ≤ q+1)
    (inj : ∀ q ∈ Q, ∀ r ∈ Q, g q ∈ Q → g q=g r → q=r) :
    ∑ p ∈ Q, 1/((p:ℚ)+1) ≤
      ∑ p ∈ Q.filter (fun p => g p ∉ Q), 2/((p:ℚ)-1) := by
  classical
  let E := Q.filter (fun q => g q ∈ Q)
  let v := fun p : ℕ => 1/((p:ℚ)-1)
  have cl (p : ℕ) (hp : p∈E) : g p ∈ Q := (Finset.mem_filter.mp hp).2
  have hpos (p : ℕ) (hp : p ∈ Q) : 0 < (p:ℚ)-1 := by
    have h : (2:ℚ) ≤ p := by exact_mod_cast lo p hp
    linarith
  have h1 : ∑ p ∈ Q, 1/((p:ℚ)+1) ≤ ∑ p ∈ Q, v p := by
    apply Finset.sum_le_sum
    intro p hp
    exact one_div_le_one_div_of_le (hpos p hp) (by linarith)
  have h2 : ∑ q ∈ E, 2*(v q) ≤ ∑ q ∈ E, v (g q) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq' := (Finset.mem_filter.mp (show q∈Q.filter _ from hq)).1
    have hC := hpos _ (cl _ hq)
    have hQ := hpos q hq'
    have hs : (2:ℚ)*(g q) ≤ q+1 := by exact_mod_cast step q hq' (cl _ hq)
    dsimp [v]
    field_simp
    nlinarith
  have h3 : ∑ q ∈ E, v (g q) ≤ ∑ p ∈ Q,v p := by
    rw [← Finset.sum_image (f:=v) (g:=g)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.image_subset_iff.mpr cl
      · intro p hp _
        exact (one_div_pos.mpr (hpos p hp)).le
    · intro p hp r hr w
      exact inj p (Finset.mem_filter.mp hp).1 r (Finset.mem_filter.mp hr).1 (cl _ hp) w
  have h4 := Finset.sum_filter_add_sum_filter_not Q (fun p => g p ∈ Q) v
  have h5 := h2.trans h3
  change (∑ q ∈ E,v q) + _ = _ at h4
  rw [← Finset.mul_sum] at h5
  calc ∑ p ∈ Q, 1/((p:ℚ)+1) ≤ ∑ p ∈ Q,v p := h1
    _ ≤ 2* ∑ p ∈ Q.filter (fun p => g p ∉ Q), v p := by linarith
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; dsimp [v]; ring

/-- The relative shortfall of a product is at most the sum of the individual
shortfalls. This is used on the reciprocal of the abundancy identity. -/
theorem product_loss (P : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1) :
    1 - (∏ p ∈ P,(1-f p)) ≤ ∑ p ∈ P,f p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have h := hf x (Finset.mem_insert_self x P)
    have hh (p) (hp : p∈P) := hf p (Finset.mem_insert_of_mem hp)
    have hp : ∏ p ∈ P,(1-f p) ≤ 1 := Finset.prod_le_one (fun p h => by linarith [(hh p h).2]) (fun p h => by linarith [(hh p h).1])
    have prior := ih hh
    rw [Finset.prod_insert hx,Finset.sum_insert hx]
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hp)]

end ResidualLoss


namespace ResidualLoss

private theorem inverse_abundancy {x : ℚ} (hx : 0 < x) :
    (1 + 1 / x)⁻¹ = 1 - 1 / (x+1) := by
  have h1 : x+1 ≠ 0 := by linarith
  have h2 : 1+1/x ≠ 0 := by positivity
  field_simp
  ring

private theorem two_losses {b c : ℚ} (hb : b ≤ 1) (hc : c ≤ 1) :
    1-b*c ≤ (1-b)+(1-c) := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]

theorem residual_budget {a e : ℕ} {Q : Finset ℕ} {R : ℚ}
    (positive : ∀ p ∈ Q, 0 < p)
    (eq : (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*∏ p ∈ Q,(1+1/(p:ℚ)) = R) :
    1-1/R ≤ 1/((2:ℚ)^a+1)+1/((17:ℚ)^e+1)+∑ p ∈ Q,1/((p:ℚ)+1) := by
  let t : ℚ := 1/((2:ℚ)^a+1)
  let u : ℚ := 1/((17:ℚ)^e+1)
  let f := fun p : ℕ => 1/((p:ℚ)+1)
  have hf (p : ℕ) (_ : p ∈ Q) : 0 ≤ f p ∧ f p ≤ 1 := by
    change 0 ≤ 1/((p:ℚ)+1) ∧ 1/((p:ℚ)+1) ≤ 1
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [show (0:ℚ) ≤ p by positivity])⟩
  have hi : 1/R = (1-t)*(1-u)*∏ p ∈ Q,(1-f p) := by
    rw [←eq,one_div, mul_inv, mul_inv, ← Finset.prod_inv_distrib]
    rw [inverse_abundancy (x:=(2:ℚ)^a) (by positivity), inverse_abundancy (x:=(17:ℚ)^e) (by positivity)]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    exact inverse_abundancy (by exact_mod_cast positive p hp)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have tu := two_losses (sub_le_self 1 ht) (sub_le_self 1 hu)
  have htu : (1-t)*(1-u) ≤ 1 := by
    apply mul_le_one₀ (sub_le_self _ ht) _ (sub_le_self _ hu)
    change 0 ≤ 1-1/((17:ℚ)^e+1)
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [show (0:ℚ) ≤ 17^e by positivity]))
  have hprod : ∏ p ∈ Q,(1-f p) ≤ 1 := Finset.prod_le_one
    (fun p hp => sub_nonneg.mpr (hf p hp).2) (fun p hp => sub_le_self 1 (hf p hp).1)
  have comb := two_losses htu hprod
  have rest := product_loss Q f hf
  rw [hi]
  change _ ≤ t+u+∑ p ∈ Q,f p
  linarith

end ResidualLoss


namespace Erdos1052ResidualChain

theorem supplier_form {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p%3=1) (hq3 : q%3=1) (hd : p ∣ q+1) :
    ∃ j : ℕ, q+1=(6*j+2)*p := by
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega : p ≠ 2)
  obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega : q ≠ 2)
  have hp2 : p%2=1 := by omega
  obtain ⟨k, hk⟩ := hd
  have h2 := congrArg (· % 2) hk
  have h3 := congrArg (· % 3) hk
  simp only [Nat.mul_mod p k, hp2, hp3, one_mul, Nat.mod_mod] at h2 h3
  have he : 6*(k/6)+2=k := by omega
  exact ⟨k/6, by rw [he, Nat.mul_comm k, hk]⟩

end Erdos1052ResidualChain

namespace Erdos1052ResidualChain

/-- Sum the edge inequalities using that each prime has at most one supplier. -/
theorem additive_sum (W : ℕ → ℚ)
    (hdom : (∀ p : ℕ, 2≤p → 1/((p:ℚ)+1) ≤ W p ∧ W p ≤ 2/((p:ℚ)-1)))
    (hstep : (∀ p q : ℕ, p.Prime → q.Prime → p%3=1 → q%3=1 → p∣q+1 → 1/((p:ℚ)+1) + W q ≤ W p)) (P : Finset ℕ) (g : ℕ → ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p%3=1)
    (hd : ∀ q∈P, g q∈P → g q ∣ q+1)
    (hinj : ∀ q∈P, ∀ r∈P, g q∈P → g q=g r → q=r) :
    (∑ q∈P, 1/((q:ℚ)+1)) ≤ ∑ p∈P.filter (fun p => g p∉P), W p := by
  classical
  let f (p : ℕ) := 1/((p:ℚ)+1)
  let b := W
  let E := P.filter (fun p => g p∈P)
  have dom (p : ℕ) (hp : p∈P) : f p ≤ b p := by
    exact (hdom p (hP p hp).1.two_le).1
  have esub : E ⊆ P := Finset.filter_subset ..
  have gin (q : ℕ) (hq : q∈E) : g q∈P := (Finset.mem_filter.mp hq).2
  have edge (q : ℕ) (hq : q∈E) : b q ≤ b (g q)-f (g q) := by
    have hp := hP _ (gin q hq)
    have hr := hP q (esub hq)
    change W q ≤ W (g q) - 1/((g q:ℚ)+1)
    linarith only [hstep (g q) q hp.1 hr.1 hp.2 hr.2 (hd q (esub hq) (gin q hq))]
  have htotal : ∑q∈E,b q ≤ ∑p∈P,(b p-f p) := calc
    _ ≤ ∑ q∈E,(b (g q)-f (g q)) := Finset.sum_le_sum edge
    _ = ∑ p∈E.image g,(b p-f p) := by
      rw [Finset.sum_image (fun p hp q hq eq => hinj p (esub hp) q (esub hq) (gin p hp) eq)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr gin)
      (fun p hp _ => sub_nonneg.mpr (dom p hp))
  have heq : (∑p∈P,(b p-f p)) = (∑p∈P,b p) - (∑p∈P,f p) := Finset.sum_sub_distrib b f
  have total := htotal.trans_eq heq
  have split := Finset.sum_filter_add_sum_filter_not P (fun p => g p∈P) b
  change (∑ p∈E,b p) + _ = _ at split
  change (∑q∈P,f q) ≤ ∑p∈P.filter (fun p => g p ∉ P),b p
  linarith only [total,split]

end Erdos1052ResidualChain


namespace ResidualRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow two_mul_le)

/-- The loss of the residual product is charged to roots. A core divisor
can contribute to the shape of at most one root. -/
theorem loss_and_shapes_all {a e : ℕ} {P C D : Finset ℕ}
    (hP : ∀ c ∈ P, c.Prime ∧ c ≠ 2) (hn17 : 17 ∉ P)
    (hD : ∀ c ∈ D, c.Prime ∧ c ≠ 2 ∧ c ≠ 17)
    (E : (2^a+1)*(1+17^e)*∏ q ∈ P,(q+1) = 2^(a+1)*17^e*∏ q ∈ P,q)
    (avail : ∀ q ∈ P \ C, ∀ c ∈ C, c ∣ q+1 → c ∈ D)
    (h3 : ∀ p ∈ P \ C, p%3=1) :
    ∃ L ⊆ P \ C,
      (∑ p ∈ P \ C, 1/((p:ℚ)+1) ≤ ∑ p ∈ L, 2/((p:ℚ)-1)) ∧
      (∀ W : ℕ → ℚ, (∀ p : ℕ, 2≤p → 1/((p:ℚ)+1) ≤ W p ∧ W p ≤ 2/((p:ℚ)-1)) → (∀ p q : ℕ, p.Prime → q.Prime → p%3=1 → q%3=1 → p∣q+1 → 1/((p:ℚ)+1) + W q ≤ W p) → (∑ p ∈ P \ C,1/((p:ℚ)+1)) ≤ ∑ p ∈ L,W p) ∧
      (∀ p ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ p+1 =
        2^k*17^j*∏ c ∈ D.filter (fun c => c ∣ p+1),c) ∧
      (∀ c ∈ D, ∀ p ∈ L, ∀ q ∈ L, c ∣ p+1 → c ∣ q+1 → p=q) := by
  classical
  let Q := P \ C
  have mem {p : ℕ} (hp : p∈Q) : p∈P := (Finset.mem_sdiff.mp hp).1
  obtain ⟨_,_,unique,_⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have once (c : ℕ) (hc : c.Prime) (h2 : c≠2) (h17 : c≠17) :
      ∀ p ∈ Q, ∀ r ∈ Q, c ∣ p+1 → c ∣ r+1 → p=r := by
    intro p hp r hr
    exact unique c hc h2 (by simpa using h17) p (mem hp) r (mem hr)
  obtain ⟨g, edge, same, tip⟩ := graph (fun p hp => hP p (mem hp))
    (fun c hc => once c (hP c (mem hc)).1 (hP c (mem hc)).2 (fun h => hn17 (h ▸ mem hc)))
  let L := Q.filter (fun p => g p ∉ Q)
  have sub : L ⊆ Q := Finset.filter_subset _ _
  refine ⟨L, sub, ResidualLoss.path g (fun p hp => (hP p (mem hp)).1.two_le) ?_ same, ?_, ?_, ?_⟩
  · intro q hq hg
    exact two_mul_le (hP _ (mem hg)).1 (hP _ (mem hg)).2
      (hP _ (mem hq)).1 (hP _ (mem hq)).2 (edge _ hq hg).1
  · intro W hdom hstep
    exact Erdos1052ResidualChain.additive_sum W hdom hstep Q g
      (fun p hp => ⟨(hP p (mem hp)).1, h3 p hp⟩) (fun q hq hg => (edge q hq hg).1) same
  · intro p hp
    exact shape hP hD E avail (sub hp) ((tip p (sub hp)).mp (Finset.mem_filter.mp hp).2)
  · intro c hc p hp q hq
    obtain ⟨hp',hc2,hc17⟩ := hD c hc
    exact once c hp' hc2 hc17 p (sub hp) q (sub hq)

end ResidualRoots


/-- The product of the small prime divisors used in the finite tables. -/
private abbrev sieveModulus : ℕ := 767498852677554752434733073185974684631000245

private theorem prime_coprime_sieve {p : ℕ} (hp : p.Prime) (h : 257 < p) :
    p.Coprime sieveModulus :=
  (hp.coprime_factorial_of_lt h).coprime_dvd_right
    (show sieveModulus ∣ Nat.factorial 257 by decide +kernel)

private abbrev passesSieve (p : ℕ) : Prop := p ≤ 257 ∨ p.Coprime sieveModulus

private theorem prime_passesSieve {p : ℕ} (hp : p.Prime) : passesSieve p := by
  rcases le_or_gt p 257 with h | h
  · exact Or.inl h
  · exact Or.inr (prime_coprime_sieve hp h)

namespace ResidualNumeric
open Finset

private theorem marking (U : Finset ℕ) (d : ℕ → ℕ) (c : ℕ)
    (hone : ∀q∈U, ∀r∈U, c∣d q → c∣d r → q=r) :
    (∑ q∈U, if c∣d q then (1:ℚ) else 0) ≤ 1 := by
  have hc : (U.filter (fun q => c∣d q)).card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    exact hone q (mem_filter.mp hq).1 r (mem_filter.mp hr).1 (mem_filter.mp hq).2 (mem_filter.mp hr).2
  have hq : (((U.filter (fun q => c∣d q)).card : ℕ):ℚ) ≤ 1 := by exact_mod_cast hc
  simpa [←sum_filter] using hq

private theorem marked (R : Finset ℕ) (d : ℕ → ℕ) (c : ℕ)
    (hone : ∀q∈R, ∀r∈R, c∣d q → c∣d r → q=r) (v : ℚ) (hv : 0≤v) :
    (∑q∈R, if c∣d q then v else 0) ≤ v := by
  calc _ = v * ∑q∈R, if c∣d q then (1:ℚ) else 0 := by
            rw [mul_sum]; refine sum_congr rfl fun q _ => ?_; split_ifs <;> simp
       _ ≤ v*1 := mul_le_mul_of_nonneg_left (marking R d c hone) hv
       _ = v := mul_one _

/-- Add any nonnegative charges supported on 5, 13 and 67, each used at most once. -/
theorem charge_sum (U : Finset ℕ) (d : ℕ → ℕ) (W : ℕ → ℚ) (a b c : ℚ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hone : ∀ p ∈ ({5,13,67} : Finset ℕ), ∀q∈U, ∀r∈U, p∣d q → p∣d r → q=r)
    (hw : ∀q∈U, W q ≤ (if 5∣d q then a else 0) + (if 13∣d q then b else 0) + (if 67∣d q then c else 0)) :
    ∑q∈U,W q ≤ a+b+c := by
  have h := sum_le_sum hw
  rw [sum_add_distrib,sum_add_distrib] at h
  exact h.trans (add_le_add (add_le_add (marked U d 5 (hone _ (by decide)) a ha)
    (marked U d 13 (hone _ (by decide)) b hb)) (marked U d 67 (hone _ (by decide)) c hc))

end ResidualNumeric


namespace ResidualNumeric
open Finset

/-- Bound all endpoints with successor a power of two times a power of seventeen. -/
theorem pure_bound_for (L : ℕ) (hL : 258 ≤ L) (W boxW : ℕ → ℚ) (hsmall : ∀q≥L, q.Prime → W q ≤ boxW q)
    (hpos : ∀q≥L, 0 ≤ boxW q) (hbig : ∀q≥L, W q ≤ 2/((q:ℚ)-1)) (R : Finset ℕ) (i j : ℕ → ℕ)
    (hr : ∀q∈R, 0 < i q ∧ L≤q ∧ q%3=1 ∧ q.Prime ∧ q+1=2^(i q)*17^(j q)) :
    ∑ q∈R, W q ≤ (∑ x ∈ (Finset.range 24 ×ˢ Finset.range 7), let q := 2^x.1*17^x.2-1; if 0<x.1 ∧ L≤q ∧ q%3=1 ∧ q.Coprime sieveModulus then boxW q else 0) + 1/1000000 := by
  let weight (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let smallBox := Finset.range 24 ×ˢ Finset.range 7
  let entryFor (l : ℕ) (f : ℕ → ℚ) (i j : ℕ) : ℚ :=
    let q := 2^i*17^j-1
    if (0 < i ∧ l ≤ q ∧ q % 3 = 1 ∧ q.Coprime sieveModulus) then f q else 0
  let geom (x : ℕ × ℕ) : ℚ := (1/2:ℚ)^x.1 * (1/17:ℚ)^x.2

  have geo_bound (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1/2) (n : ℕ) :
      ∑ k ∈ range n, r^k ≤ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ']
      simp only [pow_succ', ← mul_sum, pow_zero]
      nlinarith [mul_le_mul_of_nonneg_left ih h0]

  have rect_bound (S : Finset (ℕ × ℕ)) : ∑ x ∈ S, geom x ≤ 4 := by
    let I := range (S.sup Prod.fst + 1)
    let J := range (S.sup Prod.snd + 1)
    have ss : S ⊆ I ×ˢ J := fun x hx => mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Prod.fst) hx)),
        mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Prod.snd) hx))⟩
    calc
      _ ≤ ∑ x ∈ I ×ˢ J, geom x := sum_le_sum_of_subset_of_nonneg ss (fun _ _ _ => by dsimp only [geom]; positivity)
      _ = (∑ i ∈ I, (1/2:ℚ)^i) * (∑ j ∈ J, (1/17:ℚ)^j) := by
        simp only [geom, sum_product, ← mul_sum, ← sum_mul]
      _ ≤ 2 * 2 := mul_le_mul (geo_bound _ (by norm_num) (by norm_num) _) (geo_bound _ (by norm_num) (by norm_num) _) (sum_nonneg fun _ _ => by positivity) (by norm_num)
      _ = 4 := by norm_num

  have shifted_bound (S : Finset (ℕ × ℕ)) (a b : ℕ)
      (hs : ∀ x ∈ S, a ≤ x.1 ∧ b ≤ x.2) : ∑ x ∈ S, geom x ≤ geom (a,b)*4 := by
    let shift := fun x : ℕ×ℕ => (x.1-a,x.2-b)
    have hi : ∀ x∈S, ∀ y∈S, shift x=shift y → x=y := by
      intro x hx y hy h
      have := hs x hx; have := hs y hy
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      apply Prod.ext <;> dsimp [shift] at h1 h2 <;> omega
    calc
      _ = ∑ x∈S, geom (a,b)*geom (shift x) := sum_congr rfl (fun x hx => by
        obtain ⟨ha,hb⟩ := hs x hx
        simp only [geom,shift]
        nth_rw 1 [show x.1 = a+(x.1-a) by omega]
        nth_rw 1 [show x.2 = b+(x.2-b) by omega]
        rw [pow_add,pow_add]; ring)
      _ = geom (a,b) * ∑ x ∈ S.image shift, geom x := by rw [sum_image hi, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rect_bound _) (by dsimp only [geom]; positivity)

  let val (x : ℕ×ℕ) : ℕ := 2^x.1*17^x.2-1

  have coarse (x : ℕ×ℕ) (h : 3 ≤ val x) : weight (val x) ≤ 4 * geom x := by
    have hp : 0 < 2^x.1*17^x.2 := by positivity
    have hn : val x + 1 = 2^x.1*17^x.2 := by dsimp only [val];omega
    have heq : (val x:ℚ)+1 = (2:ℚ)^x.1*17^x.2 := by exact_mod_cast hn
    have hl : (3:ℚ) ≤ val x := by exact_mod_cast h
    dsimp only [weight, geom]
    rw [one_div_pow, one_div_pow, one_div_mul_one_div, ← heq, mul_one_div]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

  have grid_bound (L : ℕ) (hL : 258 ≤ L) (W boxW : ℕ → ℚ) (hsmall : ∀q≥L, q.Prime → W q ≤ boxW q)
      (hpos : ∀q≥L, 0 ≤ boxW q) (hbig : ∀q≥L, W q ≤ weight q) (X : Finset (ℕ×ℕ))
      (hx : ∀ x∈X, 0<x.1 ∧ L≤val x ∧ val x % 3=1 ∧ (val x).Prime) :
      ∑ x∈X, W (val x) ≤ (∑ x∈smallBox, entryFor L boxW x.1 x.2) + 1/1000000 := by
    let A := X.filter (fun x => 24 ≤ x.1)
    let U := X.filter (fun x => ¬ 24 ≤ x.1)
    let B := U.filter (fun x => 7 ≤ x.2)
    let E := U.filter (fun x => ¬ 7 ≤ x.2)
    have split1 := sum_filter_add_sum_filter_not X (fun x => 24 ≤ x.1) (fun x => W (val x))
    have split2 := sum_filter_add_sum_filter_not U (fun x => 7 ≤ x.2) (fun x => W (val x))
    have cost (V : Finset (ℕ×ℕ)) (hv : V ⊆ X) (a b : ℕ) (hs : ∀ x∈V, a≤x.1 ∧ b≤x.2) :
        ∑ x∈V, W (val x) ≤ 4*(geom (a,b)*4) := calc
      _ ≤ ∑ x∈V, 4*geom x := sum_le_sum fun x h => (hbig _ (hx x (hv h)).2.1).trans (coarse x (by have := (hx x (hv h)).2.1; omega))
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (shifted_bound V a b hs) (by norm_num)
    have hA := cost A (filter_subset ..) 24 0 (fun x h => ⟨(mem_filter.mp h).2,Nat.zero_le _⟩)
    have hB := cost B ((filter_subset ..).trans (filter_subset ..)) 0 7 (fun x h => ⟨Nat.zero_le _,(mem_filter.mp h).2⟩)
    have esub : E ⊆ smallBox := by
      intro x he
      obtain ⟨hu,hs⟩ := mem_filter.mp he
      obtain ⟨_,hf⟩ := mem_filter.mp hu
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    have he : ∑ x∈E, W (val x) ≤ ∑ x∈smallBox, entryFor L boxW x.1 x.2 := calc
      _ ≤ ∑ x∈E, entryFor L boxW x.1 x.2 := sum_le_sum (fun x h => by
        obtain ⟨hi,hl,h3,hp⟩ := hx x (mem_filter.mp (mem_filter.mp h).1).1
        change W (val x) ≤ if 0<x.1 ∧ L≤val x ∧ val x%3=1 ∧ (val x).Coprime sieveModulus then boxW (val x) else 0
        rw [if_pos ⟨hi,hl,h3,prime_coprime_sieve hp (by omega)⟩]
        exact hsmall _ hl hp)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg esub (fun x _ _ => by
        change 0 ≤ if 0<x.1 ∧ L≤val x ∧ val x%3=1 ∧ (val x).Coprime sieveModulus then boxW (val x) else 0
        split_ifs with h
        · exact hpos _ h.2.1
        · exact le_rfl)
    change (∑ x∈A,W (val x)) + (∑ x∈U,W (val x)) = _ at split1
    change (∑ x∈B,W (val x)) + (∑ x∈E,W (val x)) = _ at split2
    norm_num [geom] at hA hB
    linarith only [split1,split2,hA,hB,he]


  change (∑ q∈R, W q) ≤ (∑ x∈smallBox, entryFor L boxW x.1 x.2) + 1/1000000
  let f := fun p => (i p,j p)
  have hval : ∀ q∈R, val (f q) = q := fun q h => by simp only [val,f,← (hr q h).2.2.2.2,Nat.add_sub_cancel]
  have hinj : ∀ q∈R, ∀ r∈R, f q = f r → q=r := fun q hq r hR he => (hval q hq).symm.trans ((congrArg val he).trans (hval r hR))
  have hh := grid_bound L hL W boxW hsmall hpos hbig (R.image f) (fun x hx => by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2,h3,h4,_⟩ := hr q hq
    rw [hval q hq]
    exact ⟨h1,h2,h3,h4⟩)
  rw [sum_image hinj] at hh
  exact (sum_congr rfl (fun q h => congrArg W (hval q h).symm)).le.trans hh

end ResidualNumeric


namespace WeightCertificate
open Finset

/-- The finite tests cover the small masks. Away from them the elementary
upper bound 2/(q-1) is already below the allocated charge. -/
private theorem extend_table (W : ℕ → ℚ) (base : ∀q≥2, W q ≤ 2/((q:ℚ)-1))
    {lo t I d i j q floorPrice : ℕ} (price : ℕ → ℕ)
    (hd : 0 < d) (hlo : lo ≤ q) (hlo' : 2 ≤ lo) (hij : q+1=2^i*17^j*d)
    (hp : q.Prime) (h3 : q%3=1) (hI : t < 2^I) (hJ : t < 17^4)
    (hfloor : floorPrice ≤ price d) (hprod : 2000000 ≤ floorPrice*(t-1))
    (tab : ∀ i ∈ range I, ∀ j ∈ range 4, let x := 2^i*17^j*d-1
       lo ≤ x → x<t → passesSieve x → x%3=1 → W x ≤ (price d:ℚ)/1000000) :
    W q ≤ (price d:ℚ)/1000000 := by
  by_cases low : q<t
  · have hi' : 2^i ≤ q+1 := by
      rw [hij]
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hd)
    have hj' : 17^j ≤ q+1 := by
      rw [hij]
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hd)
    have hi : i < I := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have hj : j < 4 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<17) h
      omega
    have hh := tab i (mem_range.mpr hi) j (mem_range.mpr hj)
    dsimp only at hh
    rw [←hij, Nat.add_sub_cancel] at hh
    exact hh hlo low (prime_passesSieve hp) h3
  · have htmp := hprod.trans (Nat.mul_le_mul hfloor (Nat.sub_le_sub_right (Nat.le_of_not_gt low) 1))
    have qone : 1 ≤ q := by omega
    have h : (2000000:ℚ) ≤ (price d:ℚ)*((q:ℚ)-1) := by
      have h' : (2000000:ℚ) ≤ (price d:ℚ)*((q-1:ℕ):ℚ) := by exact_mod_cast htmp
      simpa only [Nat.cast_sub qone, Nat.cast_one] using h'
    have hq : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    apply (base q (by omega)).trans
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

/- One rational weight works for both branches. The listed values are
in millionths. Each exceptional weight covers its own loss and its largest
possible supplier. Cofactors beyond 2 and 8 are at least 14. -/
set_option maxRecDepth 150000 in
set_option maxHeartbeats 12000000 in
theorem exists_weight : ∃ W : ℕ → ℚ,
      (∀ p : ℕ, 2≤p → 1/((p:ℚ)+1) ≤ W p ∧ W p ≤ 2/((p:ℚ)-1)) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p%3=1 → q%3=1 → p∣q+1 → 1/((p:ℚ)+1) + W q ≤ W p) ∧
      (∑ x ∈ (Finset.range 24 ×ˢ Finset.range 7), let q := 2^x.1*17^x.2-1; if 0<x.1 ∧ 271≤q ∧ q%3=1 ∧ q.Coprime sieveModulus then W q else 0) ≤ 11000/1000000 ∧
      (∑ x ∈ (Finset.range 24 ×ˢ Finset.range 7), let q := 2^x.1*17^x.2-1; if 0<x.1 ∧ 5119≤q ∧ q%3=1 ∧ q.Coprime sieveModulus then W q else 0) ≤ 230/1000000 ∧
      (∀ d ∈ ({5,13,65} : Finset ℕ), ∀ i j q : ℕ, q+1=2^i*17^j*d → 271≤q → q.Prime → q%3=1 → W q ≤ (((if 5∣d then 1570 else 0) + (if 13∣d then 2270 else 0) : ℕ):ℚ)/1000000) ∧
      (∀ d ∈ ({5,13,65,67,335,871,4355} : Finset ℕ), ∀ i j q : ℕ, q+1=2^i*17^j*d → 5119≤q → q.Prime → q%3=1 → W q ≤ (((if 5∣d then 224 else 0) + (if 13∣d then 142 else 0) + (if 67∣d then 85 else 0) : ℕ):ℚ)/1000000) := by
  let S : Finset ℕ := {271,541,577,1087,1153,5119,5779,6967,8191,13933,16381,18223,78607,131071}
  let ticks (p : ℕ) : ℕ :=
    if p=271 then 5985 else
    if p=541 then 2308 else
    if p=577 then 2722 else
    if p=1087 then 1051 else
    if p=1153 then 991 else
    if p=5119 then 224 else
    if p=5779 then 198 else
    if p=6967 then 227 else
    if p=8191 then 193 else
    if p=13933 then 83 else
    if p=16381 then 70 else
    if p=18223 then 63 else
    if p=78607 then 15 else
    if p=131071 then 9 else 0
  let W (p : ℕ) : ℚ := if p∈S then (ticks p:ℚ)/1000000 else 2/((p:ℚ)-1)
  have finite : ∀ p ∈ S,
      1/((p:ℚ)+1) ≤ W p ∧ W p ≤ 2/((p:ℚ)-1) ∧
      (passesSieve (2*p-1) → 1/((p:ℚ)+1)+W (2*p-1) ≤ W p) ∧
      (passesSieve (8*p-1) → 1/((p:ℚ)+1)+W (8*p-1) ≤ W p) ∧
      1/((p:ℚ)+1)+2/(14*(p:ℚ)-2) ≤ W p := by
    dsimp only [S,W,ticks]
    decide +kernel
  have dom (p : ℕ) (hp : 2≤p) : 1/((p:ℚ)+1) ≤ W p ∧ W p ≤ 2/((p:ℚ)-1) := by
    by_cases hs : p∈S
    · exact ⟨(finite p hs).1,(finite p hs).2.1⟩
    · have pos : 0 < (p:ℚ)-1 := by
        have htwo : (2:ℚ) ≤ p := by exact_mod_cast hp
        linarith
      rw [show W p = 2/((p:ℚ)-1) by simp [W,hs]]
      refine ⟨?_,le_rfl⟩
      rw [div_le_div_iff₀ (by positivity) pos]
      linarith
  have step (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp3 : p%3=1) (hq3 : q%3=1)
      (hd : p∣q+1) : 1/((p:ℚ)+1)+W q ≤ W p := by
    obtain ⟨j, eq⟩ := Erdos1052ResidualChain.supplier_form hp hq hp3 hq3 hd
    have pos : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    have posq : (2:ℚ) ≤ q := by exact_mod_cast hq.two_le
    have upper := (dom q hq.two_le).2
    by_cases hs : p∈S
    · rcases j with _ | j
      · have he : q=2*p-1 := by simp at eq; omega
        subst q
        exact (finite p hs).2.2.1 (prime_passesSieve hq)
      rcases j with _ | j
      · have he : q=8*p-1 := by norm_num at eq; omega
        subst q
        exact (finite p hs).2.2.2.1 (prime_passesSieve hq)
      have mult : 14*p ≤ q+1 := by
        rw [eq]
        exact Nat.mul_le_mul_right p (by omega : 14 ≤ 6*(j+2)+2)
      have cast : (14:ℚ)*p ≤ q+1 := by exact_mod_cast mult
      have tail := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤2)
        (by linarith : (0:ℚ)<14*p-2) (by linarith : (14:ℚ)*p-2 ≤ q-1)
      linarith only [upper,tail,(finite p hs).2.2.2.2]
    · have mult : 2*p ≤ q+1 := by
        rw [eq]
        exact Nat.mul_le_mul_right p (by omega : 2 ≤ 6*j+2)
      have cast : (2:ℚ)*p ≤ q+1 := by exact_mod_cast mult
      have v : 2/((q:ℚ)-1) ≤ 1/((p:ℚ)-1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have u := one_div_le_one_div_of_le (by linarith : (0:ℚ)<p-1) (by linarith : (p:ℚ)-1≤p+1)
      rw [show W p = 2/((p:ℚ)-1) by simp [W,hs]]
      calc
        1/((p:ℚ)+1) + W q ≤ 1/((p:ℚ)-1) + 1/((p:ℚ)-1) := add_le_add u (upper.trans v)
        _ = 2/((p:ℚ)-1) := by ring
  refine ⟨W,dom,step,?_,?_,?_,?_⟩
  · dsimp only [S,W,ticks]
    decide +kernel
  · dsimp only [S,W,ticks]
    decide +kernel
  · let price := fun d : ℕ => ((if 5∣d then 1570 else 0) + (if 13∣d then 2270 else 0) : ℕ)
    have low : ∀ d ∈ ({5,13,65} : Finset ℕ), ∀ i ∈ range 12, ∀ j ∈ range 4,
        let q := 2^i*17^j*d-1
        271≤q → q<2000 → passesSieve q → q%3=1 → W q ≤ (price d:ℚ)/1000000 := by
      dsimp only [S,W,ticks,price]
      decide +kernel
    have prices : ∀ d ∈ ({5,13,65} : Finset ℕ), 0<d ∧ 1570≤price d := by
      dsimp only [price]
      decide +kernel
    intro d hd i j q he hl hp h3
    exact extend_table W (fun q hq => (dom q hq).2) price (prices d hd).1 hl (by decide) he hp h3
      (by decide : 2000<2^12) (by decide) (prices d hd).2 (by decide) (low d hd)
  · let price := fun d : ℕ => ((if 5∣d then 224 else 0) + (if 13∣d then 142 else 0) + (if 67∣d then 85 else 0) : ℕ)
    have low : ∀ d ∈ ({5,13,65,67,335,871,4355} : Finset ℕ), ∀ i ∈ range 16, ∀ j ∈ range 4,
        let q := 2^i*17^j*d-1
        5119≤q → q<25000 → passesSieve q → q%3=1 → W q ≤ (price d:ℚ)/1000000 := by
      dsimp only [S,W,ticks,price]
      decide +kernel
    have prices : ∀ d ∈ ({5,13,65,67,335,871,4355} : Finset ℕ), 0<d ∧ 85≤price d := by
      dsimp only [price]
      decide +kernel
    intro d hd i j q he hl hp h3
    exact extend_table W (fun q hq => (dom q hq).2) price (prices d hd).1 hl (by decide) he hp h3
      (by decide : 25000<2^16) (by decide) (prices d hd).2 (by decide) (low d hd)

end WeightCertificate


namespace ResidualSharp
open Finset

private theorem masks_present {d : ℕ} (h : d ∣ 4355) (hne : d ≠ 1) : d ∈ ({5,13,65,67,335,871,4355} : Finset ℕ) := by
  have hset : Nat.divisors 4355 = insert 1 ({5,13,65,67,335,871,4355} : Finset ℕ) := by decide +kernel
  simpa [hset,hne] using (Nat.mem_divisors.mpr ⟨h,(by decide : 4355 ≠ 0)⟩)

private theorem masks_absent {d : ℕ} (h : d ∣ 65) (hne : d ≠ 1) : d ∈ ({5,13,65}:Finset ℕ) := by
  have hset : Nat.divisors 65 = {1,5,13,65} := by decide
  simpa [hset,hne] using (Nat.mem_divisors.mpr ⟨h,(by decide : 65 ≠ 0)⟩)

private theorem mass (W : ℕ → ℚ) (dom : (∀ p : ℕ, 2≤p → 1/((p:ℚ)+1) ≤ W p ∧ W p ≤ 2/((p:ℚ)-1)))
    (pure_absent : (∑ x ∈ (Finset.range 24 ×ˢ Finset.range 7), let q := 2^x.1*17^x.2-1; if 0<x.1 ∧ 271≤q ∧ q%3=1 ∧ q.Coprime sieveModulus then W q else 0) ≤ 11000/1000000)
    (pure_present : (∑ x ∈ (Finset.range 24 ×ˢ Finset.range 7), let q := 2^x.1*17^x.2-1; if 0<x.1 ∧ 5119≤q ∧ q%3=1 ∧ q.Coprime sieveModulus then W q else 0) ≤ 230/1000000)
    (special_absent : (∀ d ∈ ({5,13,65} : Finset ℕ), ∀ i j q : ℕ, q+1=2^i*17^j*d → 271≤q → q.Prime → q%3=1 → W q ≤ (((if 5∣d then 1570 else 0) + (if 13∣d then 2270 else 0) : ℕ):ℚ)/1000000))
    (special_present : (∀ d ∈ ({5,13,65,67,335,871,4355} : Finset ℕ), ∀ i j q : ℕ, q+1=2^i*17^j*d → 5119≤q → q.Prime → q%3=1 → W q ≤ (((if 5∣d then 224 else 0) + (if 13∣d then 142 else 0) + (if 67∣d then 85 else 0) : ℕ):ℚ)/1000000))
    (b : Bool) (R : Finset ℕ) (i j d : ℕ → ℕ)
    (hp : ∀ q∈R, q.Prime ∧ q%3=1 ∧ (if b then 5119 else 271) ≤ q ∧
      0 < i q ∧ q+1=2^(i q)*17^(j q)*d q ∧ d q ∣ (if b then 4355 else 65))
    (hone : ∀ c ∈ ({5,13,67} : Finset ℕ), ∀q∈R, ∀r∈R, c∣d q → c∣d r → q=r) :
    (∑q∈R,W q) ≤ (if b then 682 else 14841)/1000000 := by
  let P := R.filter (fun q => d q = 1)
  let U := R.filter (fun q => ¬d q = 1)
  let L : ℕ := if b then 5119 else 271
  have hL : 258 ≤ L := by cases b <;> decide
  have hP := ResidualNumeric.pure_bound_for L hL W W (fun q _ _ => le_rfl)
      (fun q h => le_trans (by positivity) (dom q (by omega)).1) (fun q h => (dom q (by omega)).2) P i j (fun q hq => by
    obtain ⟨hm,hd⟩ := mem_filter.mp hq
    obtain ⟨hpr,h3,hl,hi,he,_⟩ := hp q hm
    exact ⟨hi,hl,h3,hpr,by simpa [hd] using he⟩)
  have uniqueU : ∀ c ∈ ({5,13,67}:Finset ℕ), ∀q∈U,∀r∈U,c∣d q→c∣d r→q=r :=
    fun c hc q hq r hr => hone c hc q (mem_filter.mp hq).1 r (mem_filter.mp hr).1
  have split := sum_filter_add_sum_filter_not R (fun q => d q = 1) W
  change (∑ q∈P,W q) + (∑ q∈U,W q) = _ at split
  cases b with
  | false =>
    have hU := ResidualNumeric.charge_sum U d W (1570/1000000) (2270/1000000) 0
      (by norm_num) (by norm_num) (by norm_num) uniqueU (by
        intro q hq
        obtain ⟨hm,hn⟩ := mem_filter.mp hq
        obtain ⟨hpr,h3,hl,_,he,hd⟩ := hp q hm
        refine (special_absent (d q) (masks_absent hd hn) (i q) (j q) q he hl hpr h3).trans_eq ?_
        split_ifs <;> norm_num)
    change ∑ q∈P,W q ≤ (∑ x ∈ (Finset.range 24 ×ˢ Finset.range 7), let q := 2^x.1*17^x.2-1; if 0<x.1 ∧ 271≤q ∧ q%3=1 ∧ q.Coprime sieveModulus then W q else 0) + 1/1000000 at hP
    change _ ≤ (14841:ℚ)/1000000
    linarith only [split,hP,pure_absent,hU]
  | true =>
    have hU := ResidualNumeric.charge_sum U d W (224/1000000) (142/1000000) (85/1000000)
      (by norm_num) (by norm_num) (by norm_num) uniqueU (by
        intro q hq
        obtain ⟨hm,hn⟩ := mem_filter.mp hq
        obtain ⟨hpr,h3,hl,_,he,hd⟩ := hp q hm
        refine (special_present (d q) (masks_present hd hn) (i q) (j q) q he hl hpr h3).trans_eq ?_
        split_ifs <;> norm_num)
    change ∑ q∈P,W q ≤ (∑ x ∈ (Finset.range 24 ×ˢ Finset.range 7), let q := 2^x.1*17^x.2-1; if 0<x.1 ∧ 5119≤q ∧ q%3=1 ∧ q.Coprime sieveModulus then W q else 0) + 1/1000000 at hP
    change _ ≤ (682:ℚ)/1000000
    linarith only [split,hP,pure_present,hU]

theorem cutoff (b : Bool) (a e : ℕ) (Q L : Finset ℕ) :
    let D : Finset ℕ := if b then {5,13,67} else {5,13}
    20 ≤ a → 256 ≤ e → L ⊆ Q → (∀ p ∈ Q, p.Prime ∧ p%3=1) →
    (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*∏ p ∈ Q,(1+1/(p:ℚ)) =
      (if b then 4355/4352 else 65/64) →
    (∑ p ∈ Q,1/((p:ℚ)+1)) ≤ ∑ p ∈ L,2/((p:ℚ)-1) →
    (∀ W : ℕ → ℚ, (∀ p : ℕ, 2≤p → 1/((p:ℚ)+1) ≤ W p ∧ W p ≤ 2/((p:ℚ)-1)) → (∀ p q : ℕ, p.Prime → q.Prime → p%3=1 → q%3=1 → p∣q+1 → 1/((p:ℚ)+1) + W q ≤ W p) → (∑ p ∈ Q,1/((p:ℚ)+1)) ≤ ∑ p ∈ L,W p) →
    (∀ p ∈ L, ∃ k j : ℕ, 1≤k ∧ p+1 = 2^k*17^j*∏ c∈D.filter (fun c=>c∣p+1),c) →
    (∀ c ∈ D, ∀ p ∈ L, ∀ q ∈ L, c∣p+1 → c∣q+1 → p=q) →
    ∃ p ∈ Q, p < (if b then 5119 else 271) := by
  classical
  intro D ha he hsub hQ eq _ chains hshape unique
  by_contra! hlo
  let d := fun p : ℕ => ∏ c∈D.filter (fun c => c∣p+1), c
  have total (q : ℕ) : ∃ i j : ℕ, q∈L → 0 < i ∧ q+1=2^i*17^j*d q := by
    by_cases hq:q∈L
    · obtain ⟨i,j,hij⟩ := hshape q hq
      exact ⟨i,j,fun _=>hij⟩
    · exact ⟨0,0,fun h=>(hq h).elim⟩
  choose i j hij using total
  have hc : (∏ c∈D,c) = (if b then 4355 else 65) := by cases b <;> decide
  have hd (q : ℕ) : d q ∣ (if b then 4355 else 65) := by
    rw [←hc]; exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset ..)
  have hdq (q : ℕ) (hq : q∈L) : d q ∣ q+1 := by
    rw [(hij q hq).2]; exact dvd_mul_left ..
  have hD : ∀ b : Bool, ∀ c∈({5,13,67}:Finset ℕ), c ∣ (if b then 4355 else 65) →
      c ∈ (if b then {5,13,67} else {5,13} : Finset ℕ) := by decide +kernel
  obtain ⟨W,dom,step,pureA,pureB,specialA,specialB⟩ := WeightCertificate.exists_weight
  have m := mass W dom pureA pureB specialA specialB b L i j d (fun q hq => ⟨(hQ q (hsub hq)).1,(hQ q (hsub hq)).2,hlo q (hsub hq),
    (hij q hq).1,(hij q hq).2,hd q⟩) (fun c hc p hp q hq hc1 hc2 =>
    unique c (hD b c hc (hc1.trans (hd p))) p hp q hq (hc1.trans (hdq p hp)) (hc2.trans (hdq q hq)))
  have low := ResidualLoss.residual_budget (fun q hq => (hQ q hq).1.pos) eq
  have high := (chains W dom step).trans m
  have h2 : 1/((2:ℚ)^a+1) ≤ 1/((2:ℚ)^20+1) := one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha) _)
  have h17 : 1/((17:ℚ)^e+1) ≤ 1/((17:ℚ)^6+1) := one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤17) (show 6≤e by omega)) _)
  cases b <;> norm_num at low high h2 h17 <;> linarith only [low,high,h2,h17]

end ResidualSharp


namespace ResidualDispatch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)

-- The residual equation, supplier proof, and core removal below are adapted
-- from @proxical's PR #53794. The smaller least-prime lists use the new cutoff.
private theorem residual_eq {a e : ℕ} {P C : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (sub : C ⊆ P) (core : R * (∏ p ∈ C, (1 + 1 / (p : ℚ))) = 2) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = R := by
  have eq := balance_q hP (by positivity : 0 < 17 ^ e) E
  have seed : ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) = 1 + 1 / (17 : ℚ) ^ e := by
    push_cast
    field_simp
    ring
  rw [seed, ← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) sub] at eq
  have pos : 0 < ∏ p ∈ C, (1 + 1 / (p : ℚ)) := Finset.prod_pos fun _ _ => by positivity
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc, eq, core]

private theorem no_seed_fourth {c : ℕ} (hc : c ∈ ({5,13,67} : Finset ℕ)) (x : ℕ) :
    ¬ c ∣ x ^ 4 + 1 := by
  have all (m : ℕ) (hm : 0 < m) (tab : ∀ j : Fin m, (j.val ^ 4 % m + 1) % m ≠ 0) :
      ¬ m ∣ x ^ 4 + 1 := by
    intro hd
    have h := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.pow_mod] at h
    exact tab ⟨x % m, Nat.mod_lt x hm⟩ (by simpa [Nat.add_mod] using h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> exact all _ (by decide) (by decide +kernel)

/-- The two power components cannot supply 5, 13 or 67. Each such simple prime
must instead divide the successor of a unique remaining prime. -/
private theorem suppliers {a e : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 4 ∣ a) (he : 4 ∣ e) {c : ℕ} (hc : c ∈ ({5,13,67} : Finset ℕ))
    (hcP : c ∈ P) (none : ∀ p ∈ C, ¬ c ∣ p + 1) :
    ∃! p, p ∈ P \ C ∧ c ∣ p + 1 := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := he
  have h2 : ¬ c ∣ 2 ^ (4 * i) + 1 := by
    rw [Nat.mul_comm 4 i, pow_mul]
    exact no_seed_fourth hc _
  have h17 : ¬ c ∣ 1 + 17 ^ (4 * j) := by
    rw [Nat.mul_comm 4 j, pow_mul, Nat.add_comm]
    exact no_seed_fourth hc _
  have hcPrime := (hP c hcP).1
  have hd : c ∣ (2 ^ (4 * i) + 1) * (1 + 17 ^ (4 * j)) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hcP).mul_left _
  have hdProd := (hcPrime.dvd_mul.mp hd).resolve_left (fun h => (hcPrime.dvd_mul.mp h).elim h2 h17)
  obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hcPrime.prime _).mp hdProd
  obtain ⟨_, _, unique, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E
  have ne17 : c ∉ ({17} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    omega
  exact ⟨p, ⟨Finset.mem_sdiff.mpr ⟨hp, fun h => none p h hdiv⟩, hdiv⟩,
    fun q hq => unique c hcPrime (hP c hcP).2 ne17 q (Finset.mem_sdiff.mp hq.1).1 p hp hq.2 hdiv⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
private theorem least_list (b : Bool) (p k j d : ℕ) (hp : p.Prime)
    (hl : (if b then 1450 else 64) < p) (hu : p < (if b then 6967 else 577))
    (h67 : p≠67) (hm : p%3=1)
    (hd : d ∣ (if b then 4355 else 65)) (heq : p+1=2^k*17^j*d) :
    p ∈ (if b then ({1663,1741,2143,2311,2719,4159,5119,5779} : Finset ℕ)
         else {79,103,127,271}) := by
  have hdpos : 0<d := by cases b <;> exact Nat.pos_of_dvd_of_pos hd (by decide)
  have hk : k < 14 := by
    by_contra! ge
    have hk' := Nat.pow_le_pow_right (by decide : 0<2) ge
    have h := Nat.le_mul_of_pos_right (2^k) (by positivity : 0<17^j*d)
    rw [mul_assoc] at heq
    cases b <;> simp at hu <;> omega
  have hj : j < 4 := by
    by_contra! ge
    have hj' := Nat.pow_le_pow_right (by decide : 0<17) ge
    have h1 := Nat.le_mul_of_pos_left (17^j) (by positivity : 0<2^k)
    have h2 := Nat.le_mul_of_pos_right (2^k*17^j) hdpos
    cases b <;> simp at hu <;> omega
  let masks : Finset ℕ := if b then {1,5,13,65,67,335,871,4355} else {1,5,13,65}
  have maskEq : Nat.divisors (if b then 4355 else 65) = masks := by
    cases b <;> decide +kernel
  have table : ∀ k' : Fin 14, ∀ j' : Fin 4, ∀ d' ∈ masks,
      let r := 2^k'.val*17^j'.val*d'-1
      (if b then 1450 else 64) < r → r < (if b then 6967 else 577) → r≠67 →
      r%3=1 → r.Prime → r ∈ (if b then ({1663,1741,2143,2311,2719,4159,5119,5779} : Finset ℕ)
         else {79,103,127,271}) := by
    cases b <;> decide +kernel
  have htab := table ⟨k,hk⟩ ⟨j,hj⟩ d (maskEq ▸ Nat.mem_divisors.mpr ⟨hd,by cases b <;> decide⟩)
  dsimp only at htab
  rw [←heq, Nat.add_sub_cancel] at htab
  exact htab hl hu h67 hm hp

/-- A bound at the graph roots and a bound on the remaining listed cases
suffice for the assigned uniform bound. -/
theorem reduce
    (lim : Bool → ℕ) (hlim : ∀ b, lim b ≤ (if b then 6967 else 577))
    (cutoff : ∀ (b : Bool) (a e : ℕ) (Q L : Finset ℕ),
      let D : Finset ℕ := if b then {5,13,67} else {5,13}
      20 ≤ a → 256 ≤ e → L ⊆ Q → (∀ p ∈ Q, p.Prime ∧ p%3=1) →
      (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*∏ p ∈ Q,(1+1/(p:ℚ)) =
        (if b then 4355/4352 else 65/64) →
      (∑ p ∈ Q,1/((p:ℚ)+1)) ≤ ∑ p ∈ L,2/((p:ℚ)-1) →
      (∀ W : ℕ → ℚ, (∀ p : ℕ, 2≤p → 1/((p:ℚ)+1) ≤ W p ∧ W p ≤ 2/((p:ℚ)-1)) → (∀ p q : ℕ, p.Prime → q.Prime → p%3=1 → q%3=1 → p∣q+1 → 1/((p:ℚ)+1) + W q ≤ W p) → (∑ p ∈ Q,1/((p:ℚ)+1)) ≤ ∑ p ∈ L,W p) →
      (∀ p ∈ L, ∃ k j : ℕ, 1≤k ∧ p+1 = 2^k*17^j*∏ c∈D.filter (fun c=>c∣p+1),c) →
      (∀ c ∈ D, ∀ p ∈ L, ∀ q ∈ L, c∣p+1 → c∣q+1 → p=q) →
      ∃ p ∈ Q, p < lim b)
    (remaining : ∃ A : ℕ, ∀ (b : Bool) (a e : ℕ) (Q : Finset ℕ),
      let D : Finset ℕ := if b then {5,13,67} else {5,13}
      20 ≤ a → a%8=4 → a.Coprime 4849845 → 256 ≤ e → e%256=0 →
      (∀ d ∈ ({16384,65536,131072} : Finset ℕ), e % (2*d) ≠ d) →
      (∀ p ∈ Q, p.Prime ∧ (if b then 1450 else 64) < p ∧ p≠67 ∧ p%3=1 ∧ ¬7∣p+1) →
      (∀ c ∈ D, ∃! p, p∈Q ∧ c∣p+1) →
      (∃ r ∈ (if b then ({1663,1741,2143,2311,2719,4159,5119,5779} : Finset ℕ)
          else {79,103,127,271}).filter (fun r=>r < lim b), r∈Q ∧ ∀ p∈Q,r≤p) →
      (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*∏ p ∈ Q,(1+1/(p:ℚ)) =
        (if b then 4355/4352 else 65/64) → a≤A) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3.H1 := by
  classical
  obtain ⟨A, hA⟩ := remaining
  refine ⟨max 19 A, fun n hn hrep he256 ha8 cop h7n h5n h13n gap gap67 => ?_⟩
  let a := padicValNat 2 n
  let e := n.factorization 17
  change a ≤ _
  by_cases ha : 20 ≤ a
  swap
  · omega
  have prime17 : Nat.Prime 17 := by decide
  have h2e := (prime17.pow_dvd_iff_le_factorization hn.2.ne').mp ((hrep 17).mpr rfl).2.2
  change e % 256 = 0 at he256
  change a % 8 = 4 at ha8
  change 2 ≤ e at h2e
  have he : 256 ≤ e := by omega
  have ha4 : 4 ∣ a := by omega
  have he4 : 4 ∣ e := by omega
  obtain ⟨h17n, simple⟩ := simple_of_unique_repeated hn.2.ne' hrep
  obtain ⟨hP, E⟩ := kernel_balance_one hn
      (Nat.mem_primeFactors.mpr ⟨prime17, h17n, hn.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p at E
  have pf {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have ne17 {p : ℕ} (hp : p ∈ P) : p ≠ 17 := by simpa using (Finset.mem_filter.mp hp).2
  have mem (p : ℕ) (pr : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨pr, hd, hn.2.ne'⟩⟩,
      by simpa using h17⟩
  have h5 := mem 5 (by decide) (by decide) (by decide) h5n
  have h7 := mem 7 (by decide) (by decide) (by decide) h7n
  have h13 := mem 13 (by decide) (by decide) (by decide) h13n
  obtain ⟨close, _, unique, _⟩ := facts hP (prime_dvd_prime_pow prime17) E
  have h3 := close 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  let C : Finset ℕ := {3,5,7,13}
  have core : C ⊆ P := by
    intro p hp
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have blocked (p : ℕ) (hp : p ∈ P \ C) : ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 := by
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hp
    constructor
    · intro hd
      have eq := unique 3 (by decide) (by decide) (by decide) p hpP 5 h5 hd (by decide)
      exact hpC (eq ▸ (by decide : 5 ∈ C))
    · intro hd
      have eq := unique 7 (by decide) (by decide) (by decide) p hpP 13 h13 hd (by decide)
      exact hpC (eq ▸ (by decide : 13 ∈ C))
  have available (p : ℕ) (hp : p ∈ P \ C) (c : ℕ) (hc : c ∈ C) (hd : c ∣ p + 1) :
      c ∈ ({5,13} : Finset ℕ) := by
    obtain ⟨h3', h7'⟩ := blocked p hp
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    rcases hc with rfl | rfl | rfl | rfl
    · exact (h3' hd).elim
    · exact Or.inl rfl
    · exact (h7' hd).elim
    · exact Or.inr rfl
  have n17 : 17∉P := fun h => ne17 h rfl
  have finish (b : Bool) (F : Finset ℕ)
      (fsub : F ⊆ P) (D : Finset ℕ) (dEq : D=if b then {5,13,67} else {5,13})
      (av : ∀ p∈P \ F, ∀ c∈F, c∣p+1 → c∈D)
      (pr : ∀ p∈P \ F, (if b then 1450 else 64) < p ∧ p≠67 ∧ ¬3∣p+1 ∧ ¬7∣p+1)
      (supply : ∀ c∈D, ∃! p, p∈P \ F ∧ c∣p+1)
      (coreEq : (if b then 4355/4352 else 65/64)*(∏ p∈F,(1+1/(p:ℚ)))=2) : a≤A := by
    let Q := P \ F
    have primes (p : ℕ) (hp : p∈Q) : p.Prime ∧ p%3=1 := by
      have pp := (hP p (Finset.mem_sdiff.mp hp).1).1
      obtain ⟨hl,_,hn3,_⟩ := pr p hp
      have hne : p≠3 := by cases b <;> simp at hl <;> omega
      have hnot : ¬ 3∣p := fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm
      exact ⟨pp,by omega⟩
    have Dpr (p : ℕ) (hp : p∈D) : p.Prime ∧ p≠2 ∧ p≠17 := by
      rw [dEq] at hp
      cases b
      · simp at hp
        rcases hp with rfl|rfl <;> decide
      · simp at hp
        rcases hp with rfl|rfl|rfl <;> decide
    have eq := residual_eq hP E fsub coreEq
    obtain ⟨L,sub,loss,depths,shape,one⟩ := ResidualRoots.loss_and_shapes_all hP n17 Dpr E av
      (fun p hp => (primes p hp).2)
    obtain ⟨x,hx,hxlt⟩ := cutoff b a e Q L ha he sub primes eq loss depths
      (by simpa only [dEq] using shape) (by simpa only [dEq] using one)
    have hQ : Q.Nonempty := ⟨x,hx⟩
    let r := Q.min' hQ
    have hr : r∈Q := Q.min'_mem hQ
    have least (p : ℕ) (hp : p∈Q) : r≤p := Q.min'_le p hp
    have rh := (least x hx).trans_lt hxlt
    have noChild (c : ℕ) (hc : c∈Q) (hd : c∣r+1) : False := by
      have hcP := hP c (Finset.mem_sdiff.mp hc).1
      have hrP := hP r (Finset.mem_sdiff.mp hr).1
      have := two_mul_le hcP.1 hcP.2 hrP.1 hrP.2 hd
      have := hcP.1.two_le
      have := least c hc
      omega
    obtain ⟨k,j,_,form⟩ := ResidualRoots.shape hP Dpr E av hr noChild
    let d := ∏ c∈D.filter (fun c=>c∣r+1),c
    have dd : d∣(if b then 4355 else 65) := by
      have h := Finset.prod_dvd_prod_of_subset _ D id (Finset.filter_subset (fun c=>c∣r+1) D)
      change d ∣ ∏ c∈D,c at h
      have prodEq : (∏c∈D,c) = (if b then 4355 else 65) := by rw [dEq]; cases b <;> decide +kernel
      exact prodEq ▸ h
    have listed := least_list b r k j d (primes r hr).1 (pr r hr).1 (rh.trans_le (hlim b))
      (pr r hr).2.1 (primes r hr).2 dd form
    exact hA b a e Q ha ha8 cop he he256 (SeedExponent14.exclude_large_dyadic_levels hn hrep)
      (fun p hp => ⟨(primes p hp).1,(pr p hp).1,(pr p hp).2.1,(primes p hp).2,(pr p hp).2.2.2⟩)
      (by simpa only [dEq] using supply) ⟨r,Finset.mem_filter.mpr ⟨listed,rh⟩,hr,least⟩ eq
  by_cases h67 : 67 ∈ P
  · let F := insert 67 C
    let D : Finset ℕ := {5,13,67}
    have fsub : F ⊆ P := Finset.insert_subset h67 core
    have rem {p : ℕ} (hp : p ∈ P \ F) : p ∈ P \ C :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, fun h =>
        (Finset.mem_sdiff.mp hp).2 (Finset.mem_insert_of_mem h)⟩
    have gd (p : ℕ) (hp : p ∈ P \ F) : 1450 < p := by
      obtain ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
      apply gap67 (Nat.dvd_of_mem_primeFactors (pf h67)) p (pf hpP)
      have h2 := (hP p hpP).2
      have h17 := ne17 hpP
      simp only [F, C, Finset.mem_insert, Finset.mem_singleton, not_or] at hpF ⊢
      exact ⟨h2, hpF.2.1, hpF.2.2.1, hpF.2.2.2.1, hpF.2.2.2.2, h17, hpF.1⟩
    have av (p : ℕ) (hp : p ∈ P \ F) (c : ℕ) (hc : c ∈ F) (hd : c ∣ p + 1) : c ∈ D := by
      rcases Finset.mem_insert.mp hc with rfl | h
      · decide
      · have hh := available p (rem hp) c h hd
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
        exact hh.elim Or.inl (fun h => Or.inr (Or.inl h))
    have supply (c : ℕ) (hc : c ∈ D) : ∃! q, q ∈ P \ F ∧ c ∣ q + 1 := by
      have subD : D ⊆ F := by decide
      have no : ∀ c ∈ D, ∀ p ∈ F, ¬ c ∣ p + 1 := by decide +kernel
      exact suppliers hP E ha4 he4 hc (fsub (subD hc)) (no c hc)
    have out := finish true F fsub D rfl av (fun p hp =>
      ⟨gd p hp,by intro h; exact (Finset.mem_sdiff.mp hp).2 (h ▸ Finset.mem_insert_self 67 C),blocked p (rem hp)⟩)
      supply (by decide +kernel)
    omega
  · let D : Finset ℕ := {5,13}
    have gd (p : ℕ) (hp : p ∈ P \ C) : 64 < p := by
      obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hp
      apply gap p (pf hpP)
      have h2 := (hP p hpP).2
      have h17 := ne17 hpP
      simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hpC ⊢
      exact ⟨h2, hpC.1, hpC.2.1, hpC.2.2.1, hpC.2.2.2, h17⟩
    have no67 {q : ℕ} (hq : q ∈ P \ C) : q ≠ 67 := fun heq => h67 (heq ▸ (Finset.mem_sdiff.mp hq).1)
    have subD : D ⊆ ({5,13,67}:Finset ℕ) := by decide
    have supply (c : ℕ) (hc : c ∈ D) : ∃! q, q ∈ P \ C ∧ c ∣ q + 1 := by
      have subC : D ⊆ C := by decide
      have no : ∀ c ∈ D, ∀ p ∈ C, ¬ c ∣ p + 1 := by decide +kernel
      exact suppliers hP E ha4 he4 (subD hc) (core (subC hc)) (no c hc)
    have out := finish false C core D rfl available (fun p hp => ⟨gd p hp,no67 hp,blocked p hp⟩)
      supply (by decide +kernel)
    omega

end ResidualDispatch


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  let limit : Bool → ℕ := fun b => if b then 5119 else 271
  apply ResidualDispatch.reduce limit (by intro b; cases b <;> decide) ResidualSharp.cutoff
  refine ⟨max A B, ?_⟩
  intro b a e Q
  dsimp only
  intro ha h8 hcop he h256 hlevels primes suppliers least eq
  cases b with
  | false =>
    have filters : ({79,103,127,271} : Finset ℕ).filter (fun r => r < limit false) =
        ({79,103,127} : Finset ℕ) := by decide
    change ∃ r ∈ ({79,103,127,271} : Finset ℕ).filter (fun r => r < limit false), r∈Q ∧ ∀ p∈Q,r≤p at least
    rw [filters] at least
    exact (hA a e Q ha h8 hcop he h256 hlevels primes suppliers
      least eq).trans (Nat.le_max_left _ _)
  | true =>
    have filters : ({1663,1741,2143,2311,2719,4159,5119,5779} : Finset ℕ).filter
        (fun r => r < limit true) = ({1663,1741,2143,2311,2719,4159} : Finset ℕ) := by decide
    change ∃ r ∈ ({1663,1741,2143,2311,2719,4159,5119,5779} : Finset ℕ).filter (fun r => r < limit true), r∈Q ∧ ∀ p∈Q,r≤p at least
    rw [filters] at least
    exact (hB a e Q ha h8 hcop he h256 hlevels primes suppliers
      least eq).trans (Nat.le_max_right _ _)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R3
