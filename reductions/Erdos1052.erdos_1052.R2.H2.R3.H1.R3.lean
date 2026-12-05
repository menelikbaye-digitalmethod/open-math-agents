import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3

/-!
# Descending trees from the prime factors of the variable seed

A shift edge from p to q records q < p and q ∣ p+1 within the simple support.
For each Mersenne vertex take its largest ancestor by prime value. Above the
fixed core divisor sum this ancestor must divide the variable seed, even when
the leaf is separated from that seed by an arbitrarily long chain.
H1 counts the occupied largest ancestors; H2 bounds the leaves reachable from
one seed prime. Both bounds are necessary, as shown after main.

The core factorization lemma is reused from @Progren's merged reduction R1.
-/
-- uses note #155458
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3

open scoped Classical

/-- Number of different largest ancestors in the variable seed. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      (S.filter (fun r => r ∣ 2^a+1 ∧ ∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧
        reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

/-- Number of Mersenne vertices in one seed prime's descendant tree. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
      ∀ r ∈ S, r ∣ 2^a+1 →
        (S.filter (fun q => ordCompl[2] (1+q) = 1 ∧ reaches r q)).card ≤ K

/-- Factorization of `σ*(2^a * c)` for positive `a` and odd `c`. -/
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]


private theorem prime_source {a c r : ℕ} {S : Finset ℕ}
    (hr : r ∈ S) (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (ha : 0 < a) (hc : Odd c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    r ∣ 2^a+1 ∨ r ∣ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) ∨
      ∃ p ∈ S, r < p ∧ r ∣ 1+p := by
  have hdiv := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hr) (2*(2^a*c))
  change r ∣ 2*(2^a*c)*(∏ p ∈ S, p) at hdiv
  rw [← hbal, sigma_power_two_times ha hc] at hdiv
  have hprime := (hp r hr).1
  rcases hprime.dvd_mul.mp hdiv with h | h
  · exact (hprime.dvd_mul.mp h).elim Or.inl (fun h => Or.inr (Or.inl h))
  obtain ⟨p, hps, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp h
  refine Or.inr (Or.inr ⟨p, hps, ?_, hd⟩)
  have hn (x) (hx : x ∈ S) : x ≠ 2 := by
    rintro rfl
    exact (hp 2 hx).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have ⟨i, hi⟩ := hprime.odd_of_ne_two (hn r hr)
  have ⟨j, hj⟩ := (hp p hps).1.odd_of_ne_two (hn p hps)
  have hl := Nat.le_of_dvd (by omega : 0 < 1+p) hd
  have hne : r ≠ p := by
    rintro rfl
    exact hprime.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl r)).mpr hd)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 := by
  classical
  intro h₁ h₂ c hc hcf
  obtain ⟨B, hB⟩ := h₁ c hc hcf
  obtain ⟨L, hL⟩ := h₂ c hc hcf
  let C := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  refine ⟨C+1+B*L, ?_⟩
  intro a S b u ha hcard hsub hp hbal
  let reach := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
  let M := S.filter (fun q => ordCompl[2] (1+q) = 1)
  let D := fun r => S.filter (fun q => ordCompl[2] (1+q) = 1 ∧ reach r q)
  let R := S.filter (fun r => r ∣ 2^a+1 ∧ ∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧
    reach r q ∧ ∀ t ∈ S, reach t q → t ≤ r)
  have hb' : R.card ≤ B := hB a S ha hcard hsub hp hbal
  have hl' : ∀ r ∈ R, (D r).card ≤ L := by
    intro r hr
    obtain ⟨hs, hd, _⟩ := Finset.mem_filter.mp hr
    exact hL a S ha hcard hsub hp hbal r hs hd
  have cover : M ⊆ Finset.range (C+1) ∪ R.biUnion D := by
    intro q hq
    obtain ⟨hqs, hqm⟩ := Finset.mem_filter.mp hq
    by_cases hsmall : q ≤ C
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    let A := S.filter (fun t => reach t q)
    have hqa : q ∈ A := Finset.mem_filter.mpr ⟨hqs, Relation.ReflTransGen.refl⟩
    let r := A.max' ⟨q, hqa⟩
    have hra : r ∈ A := Finset.max'_mem A _
    obtain ⟨hrs, hrq⟩ := Finset.mem_filter.mp hra
    have hmax (t) (ht : t ∈ S) (htq : reach t q) : t ≤ r :=
      Finset.le_max' A _ (Finset.mem_filter.mpr ⟨ht, htq⟩)
    have hseed : r ∣ 2^a+1 := by
      rcases prime_source hrs hp (by omega : 0 < a) hc hbal with h | h | ⟨p, hps, hlt, hd⟩
      · exact h
      · have hpos : 0 < C := Finset.prod_pos fun i _ => by positivity
        have := Nat.le_of_dvd hpos h
        have := Finset.le_max' A q hqa
        change q ≤ r at this
        omega
      · have hpr : reach p r := Relation.ReflTransGen.single ⟨hrs, hlt, hd⟩
        have := hmax p hps (hpr.trans hrq)
        omega
    have hrr : r ∈ R := Finset.mem_filter.mpr ⟨hrs, hseed, q, hqs, hqm, hrq, hmax⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨r, hrr, Finset.mem_filter.mpr ⟨hqs, hqm, hrq⟩⟩)
  calc
    M.card ≤ _ := Finset.card_le_card cover
    _ ≤ (Finset.range (C+1)).card + (R.biUnion D).card := Finset.card_union_le _ _
    _ ≤ C+1+B*L := by
      rw [Finset.card_range]
      gcongr
      calc
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ R, L := Finset.sum_le_sum hl'
        _ = R.card * L := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hb'

/-- The original bound supplies both estimates with the very same constant. -/
theorem estimates_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1) : H1 ∧ H2 := by
  classical
  constructor
  · intro c hc hf
    obtain ⟨K, hK⟩ := h c hc hf
    refine ⟨K, ?_⟩
    intro a S b u ha hn hi hp hbal
    let reach := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1+p)
    let M := S.filter (fun q => ordCompl[2] (1+q) = 1)
    let R := S.filter (fun r => r ∣ 2^a+1 ∧ ∃ q ∈ S, ordCompl[2] (1+q) = 1 ∧
      reach r q ∧ ∀ t ∈ S, reach t q → t ≤ r)
    have pick (r : R) : ∃ q : M, reach r.val q.val ∧
        ∀ t ∈ S, reach t q.val → t ≤ r.val := by
      obtain ⟨_, _, q, hqs, hqm, hrq, hmax⟩ := Finset.mem_filter.mp r.property
      exact ⟨⟨q, Finset.mem_filter.mpr ⟨hqs, hqm⟩⟩, hrq, hmax⟩
    choose f hreach hmax using pick
    have hinj : Function.Injective f := by
      intro r s hrs
      apply Subtype.ext
      apply le_antisymm
      · apply hmax s r.val (Finset.mem_filter.mp r.property).1
        rw [← hrs]
        exact hreach r
      · apply hmax r s.val (Finset.mem_filter.mp s.property).1
        rw [hrs]
        exact hreach s
    have hcard : R.card ≤ M.card := by simpa using Fintype.card_le_of_injective f hinj
    exact hcard.trans (hK a S ha hn hi hp hbal)
  · intro c hc hf
    obtain ⟨K, hK⟩ := h c hc hf
    refine ⟨K, ?_⟩
    intro a S b u ha hn hi hp hbal reach r _ _
    apply le_trans _ (hK a S ha hn hi hp hbal)
    exact Finset.card_le_card (fun q hq =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3
