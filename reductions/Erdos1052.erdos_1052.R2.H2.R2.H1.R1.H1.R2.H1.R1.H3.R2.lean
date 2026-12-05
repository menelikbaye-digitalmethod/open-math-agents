import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1.H3.R2 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1.H3
-- Credit: @muhuuh

/-!
# One fixed core prime spent by an escaping marked shift

Some core prime t divides one of the two marked shifts in every sample. There
are finitely many core primes and the target is symmetric in p and r. So
after a swap and a subsequence one fixed t divides 1+p n for every n.

In the balance at t the right side has t-adic valuation v_t(c). Each q in S n
is a prime other than t. The left side contains (2^a+1)σ*(c)·shifts(E) for
every E ⊆ S n. A finite D ⊆ L lies in S n for all late n. The escaping p n
then lies outside D. So t has a deficit on every finite part of L, and the
marked shift spends at least one unit of it.

Two cases remain. In the first, some finite E ⊆ L leaves exactly one unit.
Then 1+p n spends exactly that unit for all late n. The prime t divides
neither 2^a+1 nor 1+r n, nor any other shift of S n outside E. In the second
case, every finite part of L leaves at least two units of t.

Both cases also record that 8 divides neither marked shift. A prime p dividing
2^a+1 is not 7 mod 8: otherwise 2 is a square mod p and 2^((p-1)/2)=1 with
(p-1)/2 odd, while 2^a=-1 raised to that odd power gives -1.

The parent is @manolosake's #45835. The budget argument follows the unit
valuation and spending notes #245858 (@sitrucp), #248741 (@manolosake) and
#267552 (@strantalis). The mod 8 observation is also in #245858. The
four-case reduction R1 of the same step is by @strantalis.
-/
-- uses note #245858
-- uses note #248741
-- uses note #267552
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R2

open Finset Filter Topology Classical

/-- One unit of the hitting core prime is left, and the marked shift spends exactly it. -/
def H1 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∃ t ∈ c.primeFactors, ∃ E : Finset ℕ, (E : Set ℕ) ⊆ L ∧
        (σ c*(∏ q ∈ E, (1+q))).factorization t + 1 = c.factorization t ∧
        ∀ n, (E : Set ℕ) ⊆ S n ∧ p n ∉ E ∧ r n ∉ E ∧ t ∣ 1+p n ∧ ¬t^2 ∣ 1+p n ∧
          ¬t ∣ 2^(a n)+1 ∧ ¬t ∣ 1+r n ∧ ¬8 ∣ 1+p n ∧ ¬8 ∣ 1+r n ∧
          ∀ q ∈ S n, q ∉ E → q ≠ p n → ¬t ∣ 1+q) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

/-- The hitting core prime keeps at least two free units on every finite part of the limit. -/
def H2 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∃ t ∈ c.primeFactors, (∀ n, t ∣ 1+p n ∧ ¬8 ∣ 1+p n ∧ ¬8 ∣ 1+r n) ∧
        ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t + 2 ≤ c.factorization t) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

section Proof

/-- The unitary divisor sum of 2^a c with c odd splits off the factor 2^a+1. -/
private theorem sigma_split {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) =
      (2^a+1) * ∏ q ∈ c.primeFactors, (1+q^c.factorization q) := by
  have h2c : ¬ 2 ∣ c := by obtain ⟨z,hz⟩ := hc; omega
  have hpf : (2^a*c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (Nat.two_pow_pos a).ne' hc.pos.ne',
      Nat.primeFactors_prime_pow ha.ne' Nat.prime_two, ← Finset.insert_eq]
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hval : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, Nat.add_zero]
  rw [hpf, Finset.prod_insert h2, hval, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : q ≠ 2 := fun e => h2 (e ▸ hq)
  have hz : (2^a).factorization q = 0 := by
    rw [Nat.prime_two.factorization_pow]
    simp [Ne.symm hq2]
  rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply, hz, Nat.zero_add]

/-- Everything a sub-support E supplies divides the right side of the balance. -/
private theorem supply_dvd {a c : ℕ} {S E : Finset ℕ} (ha : 0 < a) (hc : Odd c) (hE : E ⊆ S)
    (hbal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q))*(∏ q ∈ S, (1+q)) =
      (2*(2^a*c))*(∏ q ∈ S, q)) :
    (2^a+1) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * (∏ q ∈ E, (1+q)) ∣
      c * (2^(a+1) * ∏ q ∈ S, q) := by
  have h1 : (∏ q ∈ E, (1+q)) ∣ ∏ q ∈ S, (1+q) := Finset.prod_dvd_prod_of_subset E S _ hE
  rw [← sigma_split ha hc]
  have h2 := mul_dvd_mul_left (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) h1
  rw [hbal] at h2
  refine h2.trans (dvd_of_eq ?_)
  ring

/-- The t-part of the right side of the balance is the t-part of c. -/
private theorem core_dvd {a c t k : ℕ} {S : Finset ℕ} (hc : Odd c) (ht : t.Prime) (htc : t ∣ c)
    (hq : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c) (h : t^k ∣ c * (2^(a+1) * ∏ q ∈ S, q)) : t^k ∣ c := by
  have ht2 : t ≠ 2 := by
    rintro rfl
    obtain ⟨z,hz⟩ := hc
    omega
  have cop2 : Nat.Coprime t (2^(a+1)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes ht Nat.prime_two).mpr ht2)
  have copS : Nat.Coprime t (∏ q ∈ S, q) := by
    apply Nat.Coprime.prod_right
    intro q hqS
    obtain ⟨qp, nd⟩ := hq q hqS
    apply (Nat.coprime_primes ht qp).mpr
    rintro rfl
    exact nd (htc.trans (dvd_mul_left _ _))
  exact (Nat.Coprime.pow_left k (cop2.mul_right copS)).dvd_of_dvd_mul_right h

/-- The budget at t: a power of t dividing a supplied part has exponent at most v_t(c). -/
private theorem spend {a c t k : ℕ} {S E : Finset ℕ} {X : ℕ} (ha : 0 < a) (hc : Odd c)
    (ht : t.Prime) (htc : t ∣ c) (hq : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hbal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q))*(∏ q ∈ S, (1+q)) =
      (2*(2^a*c))*(∏ q ∈ S, q)) (hE : E ⊆ S)
    (hX : X ∣ (2^a+1) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * (∏ q ∈ E, (1+q)))
    (hk : t^k ∣ X) : k ≤ c.factorization t :=
  (ht.pow_dvd_iff_le_factorization hc.pos.ne').mp
    (core_dvd hc ht htc hq (hk.trans (hX.trans (supply_dvd ha hc hE hbal))))

/-- A prime divisor of 2^a+1 is not 7 mod 8: otherwise 2 is a square mod p, so
2^((p-1)/2)=1 with (p-1)/2 odd, and raising 2^a=-1 to that power gives -1=1. -/
private theorem not_eight_dvd_shift {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hd : p ∣ 2^a+1) :
    ¬ 8 ∣ 1+p := by
  intro h8
  have h7 : p % 8 = 7 := by omega
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h7)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hdv := (ZMod.natCast_eq_zero_iff 2 p).mp h'
    have := Nat.le_of_dvd (by norm_num) hdv
    omega
  have heul : (2 : ZMod p)^(p/2) = 1 := (ZMod.euler_criterion p h2ne).mp hsq
  have hneg : (2 : ZMod p)^a = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr hd
    push_cast at h0
    linear_combination h0
  have hodd : Odd (p/2) := Nat.odd_iff.mpr (by omega)
  have e1 : ((2 : ZMod p)^a)^(p/2) = -1 := by rw [hneg, hodd.neg_one_pow]
  have e2 : ((2 : ZMod p)^a)^(p/2) = 1 := by rw [← pow_mul, mul_comm, pow_mul, heul, one_pow]
  have e3 : (-1 : ZMod p) = 1 := e1.symm.trans e2
  exact h2ne (by linear_combination -e3)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H3 := by
  intro one two c a S p r L hc hpow sample stable gain deficit rays escape
  classical
  -- one core prime divides a marked shift infinitely often
  have hitAt (n : ℕ) : ∃ t ∈ c.primeFactors, t ∣ 1+p n ∨ t ∣ 1+r n := by
    rcases (sample n).2.2.2.2.2.2.2.2.2.2.2.2.2 with h | h
    · obtain ⟨t, tp, t1, t2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact ⟨t, Nat.mem_primeFactors.mpr ⟨tp, t2, hc.pos.ne'⟩, Or.inl t1⟩
    · obtain ⟨t, tp, t1, t2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact ⟨t, Nat.mem_primeFactors.mpr ⟨tp, t2, hc.pos.ne'⟩, Or.inr t1⟩
  have hfreq : ∃ t ∈ c.primeFactors, ∃ᶠ n in atTop, t ∣ 1+p n ∨ t ∣ 1+r n := by
    by_contra none
    simp only [not_exists, not_and, Filter.not_frequently] at none
    obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset c.primeFactors).mpr none).exists
    obtain ⟨t, ht, h⟩ := hitAt n
    exact hn t ht h
  obtain ⟨t, ht, htf⟩ := hfreq
  clear hitAt
  wlog hp : ∃ᶠ n in atTop, t ∣ 1+p n generalizing p r with H
  · have hr : ∃ᶠ n in atTop, t ∣ 1+r n :=
      (Filter.frequently_or_distrib.mp htf).resolve_left hp
    refine H r p (fun n => ?_) ?_ (by simpa only [or_comm] using htf) hr
    · obtain ⟨h1,h2,h3,h4,h5,pm,rm,ne,pair,p3,r3,po,ro,hit⟩ := sample n
      exact ⟨h1,h2,h3,h4,h5,rm,pm,ne.symm,by rwa [mul_comm],r3,p3,ro,po,hit.symm⟩
    · simpa only [min_comm] using escape
  obtain ⟨tp, htc, -⟩ := Nat.mem_primeFactors.mp ht
  -- shorthand facts of one sample
  have pos (n : ℕ) : 0 < a n := by have := (sample n).1; omega
  have hq (n : ℕ) := (sample n).2.2.2.1
  have hbal (n : ℕ) := (sample n).2.2.2.2.1
  have pm (n : ℕ) := (sample n).2.2.2.2.2.1
  have rm (n : ℕ) := (sample n).2.2.2.2.2.2.1
  have ne (n : ℕ) := (sample n).2.2.2.2.2.2.2.1
  -- both marked primes divide the binary seed, so neither is 7 mod 8
  have eight (n : ℕ) : ¬8 ∣ 1+p n ∧ ¬8 ∣ 1+r n := by
    obtain ⟨-,-,-,hqs,-,pmn,rmn,-,pair,p3,r3,-⟩ := sample n
    exact ⟨not_eight_dvd_shift (hqs _ pmn).1 p3 ((dvd_mul_right _ _).trans pair),
      not_eight_dvd_shift (hqs _ rmn).1 r3 ((dvd_mul_left _ _).trans pair)⟩
  -- a finite part of L sits in every late sample, below both marks
  have late (D : Finset ℕ) (hD : (D : Set ℕ) ⊆ L) :
      ∀ᶠ n in atTop, (∀ q ∈ D, q ∈ S n) ∧ D.sup id < min (p n) (r n) :=
    ((Filter.eventually_all_finset D).mpr (fun q hqD => (stable q).mono
      (fun n h => h.mpr (hD (Finset.mem_coe.mpr hqD))))).and (escape.eventually_gt_atTop _)
  have outside {D : Finset ℕ} {x : ℕ} (h : D.sup id < x) : x ∉ D := fun hx => by
    have := Finset.le_sup (f := id) hx
    simp only [id] at this
    omega
  -- the hitting prime has a deficit on every finite part of L
  have defT (D : Finset ℕ) (hD : (D : Set ℕ) ⊆ L) :
      ((∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * ∏ q ∈ D, (1+q)).factorization t + 1
        ≤ c.factorization t := by
    obtain ⟨n, hn, hsub, hlt⟩ := (hp.and_eventually (late D hD)).exists
    have pD : p n ∉ D := outside (lt_of_lt_of_le hlt (min_le_left _ _))
    apply spend (pos n) hc tp htc (hq n) (hbal n) (E := insert (p n) D)
      (X := (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * (∏ q ∈ D, (1+q)) * (1+p n))
    · intro q hqE
      rcases Finset.mem_insert.mp hqE with rfl | h
      · exact pm n
      · exact hsub q h
    · rw [Finset.prod_insert pD]
      exact Dvd.intro (2^(a n)+1) (by ring)
    · rw [pow_succ]
      exact mul_dvd_mul (Nat.ordProj_dvd _ t) hn
  by_cases oneUnit : ∃ E : Finset ℕ, (E : Set ℕ) ⊆ L ∧
      ((∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * ∏ q ∈ E, (1+q)).factorization t + 1
        = c.factorization t
  · obtain ⟨E, hE, hv⟩ := oneUnit
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop (hp.and_eventually (late E hE))
    refine one c (a ∘ φ) (S ∘ φ) (p ∘ φ) (r ∘ φ) L hc hpow (fun n => sample (φ n))
      (fun q => hφ.tendsto_atTop.eventually (stable q)) gain deficit rays ?_
      (escape.comp hφ.tendsto_atTop)
    refine ⟨t, ht, E, hE, hv, fun n => ?_⟩
    obtain ⟨hn, hsub, hlt⟩ := hφP n
    set m := φ n
    set Y := (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * ∏ q ∈ E, (1+q) with hY
    have pE : p m ∉ E := outside (lt_of_lt_of_le hlt (min_le_left _ _))
    have rE : r m ∉ E := outside (lt_of_lt_of_le hlt (min_le_right _ _))
    have subP : insert (p m) E ⊆ S m := by
      intro q hqE
      rcases Finset.mem_insert.mp hqE with rfl | h
      · exact pm m
      · exact hsub q h
    have baseDvd : Y * (1+p m) ∣
        (2^(a m)+1) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
          ∏ q ∈ insert (p m) E, (1+q) := by
      rw [Finset.prod_insert pE]
      exact Dvd.intro (2^(a m)+1) (by rw [hY]; ring)
    have tY := Nat.ordProj_dvd Y t
    have others : ∀ q ∈ S m, q ∉ E → q ≠ p m → ¬t ∣ 1+q := by
      intro q hqS hqE hqp hdiv
      have qE : q ∉ insert (p m) E := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hqp, hqE⟩
      have sub2 : insert q (insert (p m) E) ⊆ S m := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · exact hqS
        · exact subP h
      have key := spend (pos m) hc tp htc (hq m) (hbal m) sub2 (X := Y * (1+p m) * (1+q))
        (k := Y.factorization t + 2)
        (by
          rw [Finset.prod_insert qE, Finset.prod_insert pE]
          exact Dvd.intro (2^(a m)+1) (by rw [hY]; ring))
        (by rw [pow_add, pow_two, ← mul_assoc]; exact mul_dvd_mul (mul_dvd_mul tY hn) hdiv)
      omega
    refine ⟨fun x hx => hsub x (Finset.mem_coe.mp hx), pE, rE, hn, ?_, ?_, ?_,
      (eight m).1, (eight m).2, others⟩
    · intro h2
      have key := spend (pos m) hc tp htc (hq m) (hbal m) subP (X := Y * (1+p m))
        (k := Y.factorization t + 2) baseDvd (by rw [pow_add]; exact mul_dvd_mul tY h2)
      omega
    · intro h2
      have key := spend (pos m) hc tp htc (hq m) (hbal m) subP
        (X := Y * (1+p m) * (2^(a m)+1)) (k := Y.factorization t + 2)
        (by
          rw [Finset.prod_insert pE]
          exact Dvd.intro 1 (by rw [hY]; ring))
        (by rw [pow_add, pow_two, ← mul_assoc]; exact mul_dvd_mul (mul_dvd_mul tY hn) h2)
      omega
    · exact others (r m) (rm m) rE (ne m).symm
  · obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hp
    refine two c (a ∘ φ) (S ∘ φ) (p ∘ φ) (r ∘ φ) L hc hpow (fun n => sample (φ n))
      (fun q => hφ.tendsto_atTop.eventually (stable q)) gain deficit rays ?_
      (escape.comp hφ.tendsto_atTop)
    refine ⟨t, ht, fun n => ⟨hφP n, eight (φ n)⟩, fun D hD => ?_⟩
    have h1 := defT D hD
    have h2 : ¬ (((∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * ∏ q ∈ D, (1+q)).factorization t + 1
        = c.factorization t) := fun h => oneUnit ⟨D, hD, h⟩
    show ((∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * ∏ q ∈ D, (1+q)).factorization t + 2
        ≤ c.factorization t
    omega

end Proof
end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R2
