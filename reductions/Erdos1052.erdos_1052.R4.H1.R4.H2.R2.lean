import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4

-- Reduction Erdos1052.erdos_1052.R4.H1.R4.H2.R2 of step Erdos1052.erdos_1052.R4.H1.R4.H2
-- Credit: @bennybuoy

/-!
Let S consist of the odd primes dividing n exactly once. Draw an edge from p to q
in S when q divides p + 1 and q < p. Distinct parents of q would contribute
two factors of q to the unitary divisor sum, although q occurs just once in 2n.

Consequently the number of vertices is at most the number of terminal vertices
times the maximum number of vertices in a chain. At a terminal vertex p, every
odd prime factor of p + 1 must divide n at least twice. The two hypotheses bound
this arithmetic class of terminal vertices and the length of a single chain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2

open Finset

/-- Bound the simple odd primes whose shifted prime factors are all either 2
or repeated prime factors of n. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    (S.filter (fun p => ∀ q ∈ (p + 1).primeFactors, q = 2 ∨ 2 ≤ n.factorization q)).card ≤ L

/-- Bound the number of vertices of a descending chain of simple odd primes,
each dividing one more than its predecessor. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ l : List ℕ, (∀ p ∈ l, p ∈ S) →
      l.IsChain (fun p q => q < p ∧ q ∣ p + 1) → l.length ≤ D

/-- A simple odd prime can divide the shifted values of at most one simple prime. -/
lemma unique_parent {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hep : n.factorization p = 1) (her : n.factorization r = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (heq : n.factorization q = 1)
    (hqp : q ∣ p + 1) (hqr : q ∣ r + 1) : p = r := by
  by_contra hne
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact h ▸ hp
    · exact Finset.mem_singleton.mp h ▸ hr
  have hdiv := prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  rw [prod_pair hne, hep, her, pow_one, pow_one,
    OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hdiv
  have hsq : q ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [add_comm] using hqp) (by simpa [add_comm] using hqr)).trans hdiv
  have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero)
    (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr hsq q
  rw [hq.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, heq] at hv
  omega

lemma leaf_prime_factors {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hep : n.factorization p = 1)
    (hleaf : ∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1),
      ¬ (q < p ∧ q ∣ p + 1)) :
    ∀ q ∈ (p + 1).primeFactors, q = 2 ∨ 2 ≤ n.factorization q := by
  have hdiv := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  rw [hep, pow_one, add_comm 1 p, OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hdiv
  intro q hq
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hqp := Nat.dvd_of_mem_primeFactors hq
  by_cases h2 : q = 2
  · exact Or.inl h2
  right
  have hqn : q ∣ n := (hprime.dvd_mul.mp (hqp.trans hdiv)).resolve_left
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h))
  have hpos := hprime.factorization_pos_of_dvd hn.2.ne' hqn
  by_contra! h
  have he : n.factorization q = 1 := by omega
  have hqs : q ∈ n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hqn, hn.2.ne'⟩, h2, he⟩
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hqp
  have hne : q ≠ p := by
    rintro rfl
    exact hprime.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp hqp)
  have hoq := hprime.eq_two_or_odd.resolve_left h2
  have hop := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left hp2
  exact hleaf q hqs ⟨by omega, hqp⟩

/-- Vertices admitting no chain of d edges number at most d times the leaf count. -/
lemma card_le_depth_mul_leaves (s : Finset ℕ) (edge : ℕ → ℕ → Prop)
    [DecidableRel edge] (D : ℕ)
    (unique : ∀ p ∈ s, ∀ r ∈ s, ∀ q ∈ s, edge p q → edge r q → p = r)
    (depth : ∀ l : List ℕ, (∀ x ∈ l, x ∈ s) → l.IsChain edge → l.length ≤ D) :
    s.card ≤ D * (s.filter fun p => ∀ q ∈ s, ¬ edge p q).card := by
  classical
  let leaves := s.filter fun p => ∀ q ∈ s, ¬ edge p q
  let short (d : ℕ) := s.filter fun p => ¬ ∃ l : List ℕ,
    l.length = d ∧ (∀ x ∈ l, x ∈ s) ∧ (p :: l).IsChain edge
  have bound (d : ℕ) : (short d).card ≤ d * leaves.card := by
    induction d with
    | zero => simp [short]
    | succ d ih =>
      let active := short (d + 1) \ leaves
      have hmem {p : ℕ} (hp : p ∈ active) : p ∈ s :=
        (mem_filter.mp (mem_sdiff.mp hp).1).1
      have child (p : active) : ∃ q ∈ short d, edge p q := by
        have hp := mem_sdiff.mp p.property
        have hnt : ¬ ∀ q ∈ s, ¬ edge p.val q :=
          fun h => hp.2 (mem_filter.mpr ⟨hmem p.property, h⟩)
        push Not at hnt
        obtain ⟨q, hq, he⟩ := hnt
        refine ⟨q, mem_filter.mpr ⟨hq, ?_⟩, he⟩
        rintro ⟨l, hl, hs, hc⟩
        exact (mem_filter.mp hp.1).2 ⟨q :: l, by simp [hl],
          List.forall_mem_cons.mpr ⟨hq, hs⟩, List.isChain_cons_cons.mpr ⟨he, hc⟩⟩
      choose f hf he using child
      let pick (p : active) : short d := ⟨f p, hf p⟩
      have hinj : Function.Injective pick := by
        intro p r h
        have heq : f p = f r := congrArg Subtype.val h
        exact Subtype.ext (unique _ (hmem p.property) _ (hmem r.property) _
          (mem_filter.mp (hf r)).1 (heq ▸ he p) (he r))
      have ha : active.card ≤ (short d).card := card_le_card_of_injective hinj
      calc
        (short (d + 1)).card ≤ active.card + leaves.card := card_le_card_sdiff_add_card
        _ ≤ d * leaves.card + leaves.card := Nat.add_le_add_right (ha.trans ih) _
        _ = (d + 1) * leaves.card := (Nat.succ_mul _ _).symm
  have hall : s ⊆ short D := by
    intro p hp
    refine mem_filter.mpr ⟨hp, ?_⟩
    rintro ⟨l, hl, hs, hc⟩
    have h := depth (p :: l) (List.forall_mem_cons.mpr ⟨hp, hs⟩) hc
    simp [hl] at h
  exact (card_le_card hall).trans (bound D)

lemma simple_count_bound {n D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (∀ l : List ℕ, (∀ p ∈ l, p ∈ S) →
      l.IsChain (fun p q => q < p ∧ q ∣ p + 1) → l.length ≤ D) →
    S.card ≤ D * (S.filter (fun p =>
      ∀ q ∈ (p + 1).primeFactors, q = 2 ∨ 2 ≤ n.factorization q)).card := by
  classical
  intro S hD
  let edge (p q : ℕ) := q < p ∧ q ∣ p + 1
  have hunique : ∀ p ∈ S, ∀ r ∈ S, ∀ q ∈ S, edge p q → edge r q → p = r := by
    intro p hp r hr q hq hqp hqr
    obtain ⟨hp, _, hep⟩ := mem_filter.mp hp
    obtain ⟨hr, _, her⟩ := mem_filter.mp hr
    obtain ⟨hq, hq2, heq⟩ := mem_filter.mp hq
    exact unique_parent hn hp hr hep her (Nat.prime_of_mem_primeFactors hq)
      hq2 heq hqp.2 hqr.2
  apply (card_le_depth_mul_leaves S edge D hunique hD).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨hs, hleaf⟩ := mem_filter.mp hp
  obtain ⟨hp, hp2, hep⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs, leaf_prime_factors hn hp hp2 hep hleaf⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4.H2 := by
  rintro ⟨L, hL⟩ ⟨D, hD⟩
  refine ⟨0, D * L, ?_⟩
  intro n hn hprod hsum hmod
  have depth := hD n hn hprod hsum hmod
  have leaves := hL n hn hprod hsum hmod
  simpa only [Nat.zero_le, and_true] using
    (simple_count_bound hn depth).trans (Nat.mul_le_mul_left D leaves)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2
