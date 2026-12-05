import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1.H3.R2.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1.H3.R2.H1
-- Credit: @muhuuh

/-!
# The other marked shift when one unit of t is left

Split on whether the other marked shift 1+r n also meets the core.

If some core prime s divides 1+r n infinitely often, pass to that subsequence.
Then s divides 1+r n for every n. The budget at s from the balance gives s a
deficit on every finite part of L, as for t, because r n escapes. Here t keeps
its normalization from the parent step.

Otherwise, eventually no core prime divides 1+r n, so 1+r n is coprime to c.
Any odd prime l dividing 1+r n then divides the right side 2^(a+1)·c·prod(S n)
but not 2^(a+1)·c. So l is a simple prime of S n. Since the support primes are
distinct, l divides 1+r n exactly once. With the parent's ¬8 ∣ 1+r n this pins
1+r n to 2 or 4 times a squarefree product of support primes.

The parent reduction is Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H1.R1.H3.R2 (@muhuuh). The unit-supply idea follows notes
#245858 (@sitrucp) and #267552 (@strantalis).
-/
-- uses note #245858
-- uses note #267552
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R2_H1_R1

open Finset Filter Topology Classical

/-- One unit left, and the other marked shift meets the core at a prime s with its own deficit. -/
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
    (∃ s ∈ c.primeFactors, (∀ n, s ∣ 1+r n) ∧ ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization s < c.factorization s) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

/-- One unit left, and the other marked shift avoids the core: its odd part is a squarefree product of support primes. -/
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
    (∃ t ∈ c.primeFactors, ∃ E : Finset ℕ, (E : Set ℕ) ⊆ L ∧
        (σ c*(∏ q ∈ E, (1+q))).factorization t + 1 = c.factorization t ∧
        ∀ n, (E : Set ℕ) ⊆ S n ∧ p n ∉ E ∧ r n ∉ E ∧ t ∣ 1+p n ∧ ¬t^2 ∣ 1+p n ∧
          ¬t ∣ 2^(a n)+1 ∧ ¬t ∣ 1+r n ∧ ¬8 ∣ 1+p n ∧ ¬8 ∣ 1+r n ∧
          ∀ q ∈ S n, q ∉ E → q ≠ p n → ¬t ∣ 1+q) →
    (∀ n, Nat.Coprime (1+r n) c ∧
        ∀ l, l.Prime → l ∣ 1+r n → l = 2 ∨ (l ∈ S n ∧ ¬l^2 ∣ 1+r n)) →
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

/-- A core prime dividing an escaping shift infinitely often has a deficit on
every finite part of the limit: eventually D and the escaping prime both lie in S n. -/
private theorem deficit_of_hit {c t : ℕ} {a x : ℕ → ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (hc : Odd c) (ht : t ∈ c.primeFactors) (pos : ∀ n, 0 < a n)
    (hq : ∀ n, ∀ q ∈ S n, q.Prime ∧ ¬q ∣ 2^(a n)*c)
    (hbal : ∀ n, (∏ q ∈ (2^(a n)*c).primeFactors, (1+q^(2^(a n)*c).factorization q))*
      (∏ q ∈ S n, (1+q)) = (2*(2^(a n)*c))*(∏ q ∈ S n, q))
    (xm : ∀ n, x n ∈ S n) (stable : ∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L)
    (esc : Tendsto x atTop atTop) (hit : ∃ᶠ n in atTop, t ∣ 1 + x n)
    (D : Finset ℕ) (hD : (D : Set ℕ) ⊆ L) :
    ((∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * ∏ q ∈ D, (1+q)).factorization t
      < c.factorization t := by
  obtain ⟨tp, htc, -⟩ := Nat.mem_primeFactors.mp ht
  have late : ∀ᶠ n in atTop, (∀ q ∈ D, q ∈ S n) ∧ D.sup id < x n :=
    ((Filter.eventually_all_finset D).mpr (fun q hqD => (stable q).mono
      (fun n h => h.mpr (hD (Finset.mem_coe.mpr hqD))))).and (esc.eventually_gt_atTop _)
  obtain ⟨n, hn, hsub, hlt⟩ := (hit.and_eventually late).exists
  have xD : x n ∉ D := fun hx => by
    have := Finset.le_sup (f := id) hx
    simp only [id] at this
    omega
  have key := spend (pos n) hc tp htc (hq n) (hbal n) (E := insert (x n) D)
    (X := (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * (∏ q ∈ D, (1+q)) * (1+x n))
    (k := ((∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * ∏ q ∈ D, (1+q)).factorization t + 1)
    (by
      intro q hqE
      rcases Finset.mem_insert.mp hqE with rfl | h
      · exact xm n
      · exact hsub q h)
    (by
      rw [Finset.prod_insert xD]
      exact Dvd.intro (2^(a n)+1) (by ring))
    (by rw [pow_succ]; exact mul_dvd_mul (Nat.ordProj_dvd _ t) hn)
  omega

/-- A shift with no core prime factor: its odd prime factors are simple primes
of the support, each dividing it once, since c is the only non-squarefree part
of the right side of the balance. -/
private theorem free_shift {a c x : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hq : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hbal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q))*(∏ q ∈ S, (1+q)) =
      (2*(2^a*c))*(∏ q ∈ S, q)) (hx : x ∈ S)
    (free : ∀ t ∈ c.primeFactors, ¬ t ∣ 1+x) :
    Nat.Coprime (1+x) c ∧ ∀ l, l.Prime → l ∣ 1+x → l = 2 ∨ (l ∈ S ∧ ¬l^2 ∣ 1+x) := by
  have nc (l : ℕ) (hl : l.Prime) (h : l ∣ 1+x) : ¬ l ∣ c := fun hlc =>
    free l (Nat.mem_primeFactors.mpr ⟨hl, hlc, hc.pos.ne'⟩) h
  refine ⟨?_, fun l hl hd => ?_⟩
  · by_contra h
    obtain ⟨l, hl, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact nc l hl h1 h2
  by_cases h2 : l = 2
  · exact Or.inl h2
  right
  have hX : 1+x ∣ (2^(a+1)*c) * ∏ q ∈ S, q := by
    have h1 : 1+x ∣ ∏ q ∈ S, (1+q) := Finset.dvd_prod_of_mem (fun q => 1+q) hx
    refine (h1.trans (Dvd.intro_left _ hbal)).trans (dvd_of_eq ?_)
    ring
  have cop : Nat.Coprime l (2^(a+1)*c) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes hl Nat.prime_two).mpr h2))
      ((Nat.Prime.coprime_iff_not_dvd hl).mpr (nc l hl hd))
  have hP : l ∣ ∏ q ∈ S, q := cop.dvd_of_dvd_mul_left (hd.trans hX)
  obtain ⟨q, hqS, hdq⟩ := (Prime.dvd_finsetProd_iff hl.prime (fun q => q)).mp hP
  have hlS : l ∈ S := ((Nat.prime_dvd_prime_iff_eq hl (hq q hqS).1).mp hdq) ▸ hqS
  refine ⟨hlS, fun hsq => ?_⟩
  have hP2 : l^2 ∣ ∏ q ∈ S, q := (Nat.Coprime.pow_left 2 cop).dvd_of_dvd_mul_left (hsq.trans hX)
  have hsplit : ∏ q ∈ S, q = l * ∏ q ∈ S.erase l, q :=
    (Finset.mul_prod_erase S (fun q => q) hlS).symm
  rw [hsplit, pow_two] at hP2
  have hP3 : l ∣ ∏ q ∈ S.erase l, q := Nat.dvd_of_mul_dvd_mul_left hl.pos hP2
  obtain ⟨q', hq'S, hdq'⟩ := (Prime.dvd_finsetProd_iff hl.prime (fun q => q)).mp hP3
  have hne := Finset.ne_of_mem_erase hq'S
  have hmem := Finset.mem_of_mem_erase hq'S
  exact hne ((Nat.prime_dvd_prime_iff_eq hl (hq q' hmem).1).mp hdq').symm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R2.H1 := by
  intro one two c a S p r L hc hpow sample stable gain deficit rays unit escape
  classical
  have pos (n : ℕ) : 0 < a n := by have := (sample n).1; omega
  have hq (n : ℕ) := (sample n).2.2.2.1
  have hbal (n : ℕ) := (sample n).2.2.2.2.1
  have rm (n : ℕ) := (sample n).2.2.2.2.2.2.1
  have rEsc : Tendsto r atTop atTop := tendsto_atTop_mono (fun n => min_le_right _ _) escape
  obtain ⟨t, ht, E, hE, hv, hall⟩ := unit
  by_cases hr : ∃ s ∈ c.primeFactors, ∃ᶠ n in atTop, s ∣ 1 + r n
  · obtain ⟨s, hs, hfr⟩ := hr
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfr
    exact one c (a ∘ φ) (S ∘ φ) (p ∘ φ) (r ∘ φ) L hc hpow (fun n => sample (φ n))
      (fun q => hφ.tendsto_atTop.eventually (stable q)) gain deficit rays
      ⟨t, ht, E, hE, hv, fun n => hall (φ n)⟩
      ⟨s, hs, hφP, fun D hD => deficit_of_hit hc hs pos hq hbal rm stable rEsc hfr D hD⟩
      (escape.comp hφ.tendsto_atTop)
  · have ev : ∀ᶠ n in atTop, ∀ s ∈ c.primeFactors, ¬ s ∣ 1 + r n := by
      simp only [not_exists, not_and, Filter.not_frequently] at hr
      exact (Filter.eventually_all_finset c.primeFactors).mpr hr
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop ev.frequently
    exact two c (a ∘ φ) (S ∘ φ) (p ∘ φ) (r ∘ φ) L hc hpow (fun n => sample (φ n))
      (fun q => hφ.tendsto_atTop.eventually (stable q)) gain deficit rays
      ⟨t, ht, E, hE, hv, fun n => hall (φ n)⟩
      (fun n => free_shift hc (hq (φ n)) (hbal (φ n)) (rm (φ n)) (hφP n))
      (escape.comp hφ.tendsto_atTop)

end Proof
end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R2_H1_R1
