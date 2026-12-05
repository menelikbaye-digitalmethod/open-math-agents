import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1
-- Credit: @AlfredMelson

/-!
Let D be the number of prime-power components whose unitary sum 1+u^e is
divisible by 3. Let M be the total multiplicity in n of the repeated odd
primes congruent to 2 modulo 3. Let J count the components whose unitary sum
has only 2 and primes congruent to 1 modulo 3 as prime factors.

We prove that the number of distinct prime divisors of n is at most 2D+M+J.
A component outside the last family either supplies 3 or supplies an odd prime
q congruent to 2 modulo 3. A simple receiver q is itself a donor to 3, since
3 divides q+1. Across all components a repeated receiver can occur at most
v_q(n) times, by the unitary product identity. This gives the bound even
when many components share prime divisors.

We also give arbitrarily long families of explicit arithmetic tests on D+M.
At each odd-prime power step the quotient of nested component sums has a new
prime congruent to 2 modulo 3. The tests can be added across any chosen set
of components without requiring their witness primes to be disjoint.

H1 bounds the number D of donors to 3. At each fixed donor budget H2 bounds M.
For fixed bounds on D and M, H3 bounds only J. Combining the estimates with
the finiteness theorem for fixed prime-support size bounds the binary exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem quotient_valuation {p q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqx : q ∣ x + 1) (hpodd : Odd p) :
    padicValNat q ((x^p+1)/(x+1)) = padicValNat q p := by
  let : Fact q.Prime := ⟨hq⟩
  have hd : x + 1 ∣ x^p + 1 := by simpa using hpodd.nat_add_dvd_pow_add_pow x 1
  have hqx' : ¬ q ∣ x := by
    intro h
    have : q ∣ 1 := (Nat.dvd_add_right h).mp hqx
    exact hq.not_dvd_one this
  rw [padicValNat.div_of_dvd hd]
  have hl := padicValNat.pow_add_pow (hq.odd_of_ne_two hq2) hqx hqx' hpodd
  simp only [one_pow] at hl
  omega

theorem fresh_prime {x p : ℕ} (hx3 : x % 3 = 1) (hx2 : 2 ∣ x ∨ x%4=1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hpx : p ∣ x+1) :
    ∃ q, q.Prime ∧ q % 3 = 2 ∧ q ≠ 2 ∧ ¬q ∣ x+1 ∧ q ∣ x^p+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let Q := (x^p+1)/(x+1)
  have hpodd := hp.odd_of_ne_two hp2
  have hd : x+1 ∣ x^p+1 := by simpa using hpodd.nat_add_dvd_pow_add_pow x 1
  have he : Q * (x+1) = x^p+1 := Nat.div_mul_cancel hd
  have hQ : Q ≠ 0 := by intro h; rw [h,zero_mul] at he; omega
  have hval : padicValNat p Q = 1 := by
    rw [quotient_valuation hp hp2 hpx hpodd, padicValNat_self]
  have hdp : p ∣ Q := dvd_of_one_le_padicValNat (by omega)
  let R := Q / p
  have hR : R * p = Q := Nat.div_mul_cancel hdp
  have hR0 : R ≠ 0 := by intro h; rw [h,zero_mul] at hR; exact hQ hR.symm
  have hpR : ¬ p ∣ R := by
    apply mt (dvd_iff_padicValNat_ne_zero hR0).mp
    simp [R,padicValNat.div hdp,hval]
  have hxpow : x^p % 3 = 1 := by
    have h : x ≡ 1 [MOD 3] := hx3
    simpa [Nat.ModEq] using h.pow p
  have hQ3 : Q % 3 = 1 := by
    have h := congrArg (fun t : ℕ => t % 3) he
    change (Q * (x+1)) % 3 = (x^p+1) % 3 at h
    rw [Nat.mul_mod, Nat.add_mod, hx3, Nat.add_mod (x^p), hxpow] at h
    change (Q % 3 * 2) % 3 = 2 at h
    omega
  have hR3 : R % 3 = 2 := by
    have h := congrArg (fun t : ℕ => t % 3) hR
    change (R*p)%3 = Q%3 at h
    rw [Nat.mul_mod, hp3, hQ3] at h
    omega
  obtain ⟨q,hq,hqR,hq3⟩ := exists_prime_mod3 R hR3
  have hqQ : q ∣ Q := hqR.trans (hR ▸ dvd_mul_right R p)
  have hqBig : q ∣ x^p+1 := hqQ.trans (he ▸ dvd_mul_right Q (x+1))
  have hq2 : q ≠ 2 := by
    rintro rfl
    rcases hx2 with hx2 | h4
    · have h2 := dvd_pow hx2 hp.ne_zero
      exact (by omega : ¬2 ∣ x^p+1) hqBig
    · have h4p : x^p % 4 = 1 := by
        have h : x ≡ 1 [MOD 4] := h4
        simpa [Nat.ModEq] using h.pow p
      have h2Q := hqQ
      have h2x : 2 ∣ x+1 := by omega
      have h4d := Nat.mul_dvd_mul h2Q h2x
      rw [he] at h4d
      change 4 ∣ x^p+1 at h4d
      omega
  refine ⟨q,hq,hq3,hq2,?_,hqBig⟩
  intro hqx
  let : Fact q.Prime := ⟨hq⟩
  have hqp : q ≠ p := by rintro rfl; exact hpR hqR
  have hv := quotient_valuation hq hq2 hqx hpodd
  have hn : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  change padicValNat q Q = _ at hv
  rw [padicValNat.eq_zero_of_not_dvd hn] at hv
  exact ((dvd_iff_padicValNat_ne_zero hQ).mp hqQ) hv
theorem many_prime_divisors {x p : ℕ} (hx3 : x % 3 = 1) (hx2 : 2 ∣ x ∨ x%4=1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (hpx : p ∣ x+1) (j : ℕ) :
    ∃ A : Finset ℕ, A.card = j+1 ∧
      ∀ q ∈ A, q.Prime ∧ q % 3 = 2 ∧ q ≠ 2 ∧ q ∣ x^(p^j)+1 := by
  induction j with
  | zero =>
    refine ⟨{p}, by simp, ?_⟩
    intro q hq
    obtain rfl : q = p := Finset.mem_singleton.mp hq
    exact ⟨hp,hp3,hp2,by simpa using hpx⟩
  | succ j ih =>
    obtain ⟨A,hA,ha⟩ := ih
    let X := x^(p^j)
    have hpodd := hp.odd_of_ne_two hp2
    have hD : x+1 ∣ X+1 := by simpa [X] using (hpodd.pow (n := j)).nat_add_dvd_pow_add_pow x 1
    have hX3 : X % 3 = 1 := by
      have hm : x ≡ 1 [MOD 3] := hx3
      simpa [Nat.ModEq,X] using hm.pow (p^j)
    have hX2 : 2 ∣ X ∨ X%4=1 := by
      rcases hx2 with h | h
      · exact Or.inl (dvd_pow h (pow_ne_zero _ hp.ne_zero))
      · have hc : x ≡ 1 [MOD 4] := h
        exact Or.inr (by simpa [Nat.ModEq,X] using hc.pow (p^j))
    obtain ⟨q,hq,hq3,hq2,hnew,hqbig⟩ := fresh_prime hX3 hX2 hp hp2 hp3 (hpx.trans hD)
    have hnot : q ∉ A := fun h => hnew (ha q h).2.2.2
    have hstep : X+1 ∣ X^p+1 := by simpa using hpodd.nat_add_dvd_pow_add_pow X 1
    refine ⟨insert q A, by rw [Finset.card_insert_of_notMem hnot,hA], ?_⟩
    intro r hr
    rw [pow_succ p j,pow_mul]
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨hq,hq3,hq2,hqbig⟩
    · exact ⟨(ha r hr).1,(ha r hr).2.1,(ha r hr).2.2.1,((ha r hr).2.2.2).trans hstep⟩



open OMA.R_Erdos1052_erdos_1052_R1

theorem donor_balance {n q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hq : q ≠ 2) :
    ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization q = n.factorization q := by
  have h := congrArg (fun t : ℕ => t.factorization q) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization q =
    (2*n).factorization q at h
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  simpa only [Nat.factorization_prod hne,
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hu.2.ne',
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_apply,
    if_neg (Ne.symm hq), zero_add] using h

theorem incidence_bound {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (A : ℕ → Finset ℕ) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2)
    (hA : ∀ p∈n.primeFactors, A p ⊆ Q)
    (hd : ∀ p∈n.primeFactors, ∀ q∈A p, q ∣ 1+p^n.factorization p) :
    ∑ p ∈ n.primeFactors, (A p).card ≤ ∑ q ∈ Q, n.factorization q := by
  calc
    _ = ∑ p ∈ n.primeFactors, ∑ q ∈ Q, (if q ∈ A p then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      have hs : Q.filter (fun q => q ∈ A p) = A p := by
        ext q
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨hA p hp h,h⟩⟩
      simp [hs]
    _ = ∑ q ∈ Q, ∑ p ∈ n.primeFactors, (if q ∈ A p then 1 else 0) := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      rw [← donor_balance hu (hQ q hq).2]
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with hm
      · exact (hQ q hq).1.factorization_pos_of_dvd (by positivity) (hd p hp q hm)
      · exact Nat.zero_le _


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

/-- Across arbitrarily many components, each occurrence of an odd prime congruent
to two modulo three can be charged to a donor to three or a repeated receiver. -/
theorem component_capacity {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (A : ℕ → Finset ℕ)
    (hA : ∀ u ∈ n.primeFactors, ∀ q ∈ A u, q.Prime ∧ q ≠ 2 ∧ q%3=2 ∧
      q ∣ 1+u^n.factorization u) :
    (∑ u ∈ n.primeFactors, (A u).card) ≤
      (n.primeFactors.filter (fun u => 3 ∣ 1+u^n.factorization u)).card +
      ∑ q ∈ n.primeFactors.filter (fun q => q≠2 ∧ q%3=2 ∧ 2≤n.factorization q),
        n.factorization q := by
  let P := n.primeFactors
  let Q := P.filter (fun q => q≠2 ∧ q%3=2)
  let L := Q.filter (fun q => n.factorization q=1)
  let R := P.filter (fun q => q≠2 ∧ q%3=2 ∧ 2≤n.factorization q)
  let D := P.filter (fun u => 3 ∣ 1+u^n.factorization u)
  have hLQ : L ⊆ Q := Finset.filter_subset _ _
  have hQP : Q ⊆ P := Finset.filter_subset _ _
  have hinc := incidence_bound hu A Q
    (fun q hq => ⟨Nat.prime_of_mem_primeFactors (hQP hq),(Finset.mem_filter.mp hq).2.1⟩)
    (by
      intro u hu' q hq
      obtain ⟨hp,h2,h3,hd⟩ := hA u hu' q hq
      have hqn := dvd_of_dvd_two_mul (cop2 hp h2) (dvd_two_mul_of_src hu hu' hd)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hqn,hu.2.ne'⟩,h2,h3⟩)
    (fun u h q hq => (hA u h q hq).2.2.2)
  have hsum : ∑ q ∈ L, n.factorization q = L.card := by
    calc _ = ∑ _q ∈ L, 1 := Finset.sum_congr rfl fun q h => (Finset.mem_filter.mp h).2
         _ = _ := by simp
  have hLD : L ⊆ D := by
    intro q hq
    obtain ⟨hQ,he⟩ := Finset.mem_filter.mp hq
    have h3 := (Finset.mem_filter.mp hQ).2.2
    apply Finset.mem_filter.mpr
    exact ⟨hQP hQ,by rw [he,pow_one]; omega⟩
  have hR : Q \ L = R := by
    ext q
    simp only [R,L,Q,Finset.mem_sdiff,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hP,h2,h3⟩,hx⟩
      have hpos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hP
      exact ⟨hP,h2,h3,by by_contra! h; exact hx ⟨⟨hP,h2,h3⟩,by omega⟩⟩
    · rintro ⟨hP,h2,h3,he⟩
      exact ⟨⟨hP,h2,h3⟩,fun h => by have := h.2; omega⟩
  have hsplit : (∑ q ∈ Q \ L, n.factorization q) + (∑ q ∈ L, n.factorization q) =
      ∑ q ∈ Q, n.factorization q := Finset.sum_sdiff hLQ
  rw [hR,hsum] at hsplit
  have hle := Finset.card_le_card hLD
  change _ ≤ D.card + ∑ q ∈ R, n.factorization q
  omega

/-- Every source outside the residue-restricted family either supplies three
or spends at least one unit of the odd-prime capacity. -/
theorem support_bound {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors
    let f := fun u => 1+u^n.factorization u
    let D := P.filter (fun u => 3 ∣ f u)
    let R := P.filter (fun q => q≠2 ∧ q%3=2 ∧ 2≤n.factorization q)
    let E := P.filter (fun u => ¬3 ∣ f u ∧
      ((f u).primeFactors.filter (fun q => q≠2 ∧ q%3=2)) = ∅)
    P.card ≤ 2*D.card + (∑ q ∈ R, n.factorization q) + E.card := by
  intro P f D R E
  let A := fun u => (f u).primeFactors.filter (fun q => q≠2 ∧ q%3=2)
  have hcap := component_capacity hu A (by
    intro u _ q h
    obtain ⟨hm,hn,hr⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    exact ⟨hp,hn,hr,hd⟩)
  change (∑ u ∈ P, (A u).card) ≤ D.card + (∑ q ∈ R, n.factorization q) at hcap
  have hcard (U : Finset ℕ) (hU : U ⊆ P) :
      (∑ u ∈ P, if u∈U then 1 else 0) = U.card := by
    rw [← Finset.sum_filter]
    have heq : P.filter (fun u => u ∈ U) = U := by
      ext u
      exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨hU h,h⟩⟩
    simp [heq]
  have hcover : P.card ≤ D.card + E.card + ∑ u ∈ P, (A u).card := by
    rw [← hcard D (Finset.filter_subset _ _),← hcard E (Finset.filter_subset _ _),
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    calc
      _ = ∑ _u ∈ P, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro u hu'
        by_cases hd : u∈D
        · simp only [if_pos hd]; omega
        by_cases he : u∈E
        · simp only [if_neg hd, if_pos he]; omega
        have hn : (A u).Nonempty := by
          apply Finset.nonempty_iff_ne_empty.mpr
          intro hz
          exact he (Finset.mem_filter.mpr ⟨hu',fun h => hd (Finset.mem_filter.mpr ⟨hu',h⟩),hz⟩)
        simpa [hd,he] using Finset.card_pos.mpr hn
  omega

/-- Towers in different components can be counted separately, including when
their prime witnesses coincide. -/
theorem tower_capacity {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (hT : T ⊆ n.primeFactors) (j : ℕ → ℕ)
    (ht : ∀ u ∈ T, ∃ x r : ℕ, x%3=1 ∧ (2 ∣ x ∨ x%4=1) ∧
      r.Prime ∧ r≠2 ∧ r%3=2 ∧ r ∣ x+1 ∧ x^(r^(j u))+1 ∣ 1+u^n.factorization u) :
    (∑ u ∈ T, (j u+1)) ≤
      (n.primeFactors.filter (fun u => 3 ∣ 1+u^n.factorization u)).card +
      ∑ q ∈ n.primeFactors.filter (fun q => q≠2 ∧ q%3=2 ∧ 2≤n.factorization q),
        n.factorization q := by
  let A := fun u : ℕ => (1+u^n.factorization u).primeFactors.filter (fun q => q≠2 ∧ q%3=2)
  have ha (u : ℕ) (hu' : u ∈ T) : j u+1 ≤ (A u).card := by
    obtain ⟨x,r,hx,hpar,hr,hr2,hr3,hrx,hd⟩ := ht u hu'
    obtain ⟨B,hcard,hB⟩ := many_prime_divisors hx hpar hr hr2 hr3 hrx (j u)
    have hsub : B ⊆ A u := by
      intro q hq
      obtain ⟨hp,hm,h2,hf⟩ := hB q hq
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hf.trans hd,by omega⟩,h2,hm⟩
    exact hcard ▸ Finset.card_le_card hsub
  calc
    _ ≤ ∑ u ∈ T, (A u).card := Finset.sum_le_sum ha
    _ ≤ ∑ u ∈ n.primeFactors, (A u).card := Finset.sum_le_sum_of_subset_of_nonneg hT
      (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := component_capacity hu A (by
      intro u _ q h
      obtain ⟨hm,hn,hr⟩ := Finset.mem_filter.mp h
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
      exact ⟨hp,hn,hr,hd⟩)

/-- Uniform bound on the number of prime-power components donating to 3. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (n.primeFactors.filter (fun u => 3 ∣ 1+u^n.factorization u)).card ≤ B

/-- Bound on the multiplicity of repeated odd 2-mod-3 primes for fixed donor budget. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (n.primeFactors.filter (fun u => 3 ∣ 1+u^n.factorization u)).card ≤ B →
    (∑ q ∈ n.primeFactors.filter (fun q => q≠2 ∧ q%3=2 ∧ 2≤n.factorization q), n.factorization q) ≤ C

/-- Bound on the components with only 2 and 1-mod-3 prime factors in their sums. -/
def H3 : Prop :=
  ∀ B C : ℕ, ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (n.primeFactors.filter (fun u => 3 ∣ 1+u^n.factorization u)).card ≤ B →
    (∑ q ∈ n.primeFactors.filter (fun q => q≠2 ∧ q%3=2 ∧ 2≤n.factorization q), n.factorization q) ≤ C →
    (n.primeFactors.filter (fun u => ¬3 ∣ 1+u^n.factorization u ∧
      ((1+u^n.factorization u).primeFactors.filter (fun q => q≠2 ∧ q%3=2)) = ∅)).card ≤ J

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨B,hB⟩ hM hE
  obtain ⟨C,hC⟩ := hM B
  obtain ⟨J,hJ⟩ := hE B C
  let V := ⋃ k ∈ Set.Iic (2*B+C+J), {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=k}
  have hf : V.Finite := (Set.finite_Iic _).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨U,upper⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨U,fun n hn S hs hc hbad hre => ?_⟩
  have d := hB n hn S hs hc hbad hre
  have m := hC n hn S hs hc hbad hre d
  have e := hJ n hn S hs hc hbad hre d m
  have hbound := support_bound hn
  dsimp only at hbound
  have card : n.primeFactors.card ≤ 2*B+C+J := by omega
  apply upper
  apply Set.mem_image_of_mem
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card,card,hn,rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2
