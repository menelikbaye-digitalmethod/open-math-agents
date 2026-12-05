import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1


/-!
# Consecutive prime halves of Fermat factors in a unitary-perfect number

At a high Fermat level every seed prime has the form q = 2^29*m + 1.
Follow 28 consecutive halves of the shifts, starting at q. Uniformly many
exceptional roots suffice to absorb every encounter with a small odd factor
at any of these depths. If all the halves are prime, m is divisible by
3, 5, 11, 13, 19 and 29. Otherwise the first composite half is squarefree
and all its prime factors are large simple primes outside the seed.

The one-generation valuation argument in PR 45012 by Mapika motivates the
support estimate. The argument below counts the preimages of exceptional
parents across all 28 levels and sieves the long chain using complete
residue orbits. Uniform bounds for the two remaining families are open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/-- Bound the prime runs whose bottom coefficient passes all six congruences. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ max 29 (max c M) < m ∧
          (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧
          ∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m)).card ≤ K

/-- Bound first composite halves supported on distinct large nonseed primes. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ m : ℕ, q = 2^29*m+1 ∧ max 29 (max c M) < m ∧
          ∃ k < 28, (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
            ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
            ∀ p ∈ (2^(k+1)*m+1).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1)).card ≤ K

/-- A complete orbit of powers of two sieves the bottom coefficient of a prime chain. -/
theorem orbit_sieve {m l : ℕ} (hl : 1 < l) (size : l ≤ m)
    (cover : ∀ r : Fin l, 0 < r.val → ∃ j : Fin 28, l ∣ 2 ^ (j.val+1) * r.val + 1)
    (pr : ∀ j : Fin 28, (2 ^ (j.val+1) * m + 1).Prime) : l ∣ m := by
  by_contra h
  let r : Fin l := ⟨m % l, Nat.mod_lt _ (by omega)⟩
  have pos : 0 < r.val := Nat.pos_of_ne_zero (fun e => h (Nat.dvd_iff_mod_eq_zero.mpr e))
  obtain ⟨j,hj⟩ := cover r pos
  have eqn := ((Nat.mod_modEq m l).mul_left (2 ^ (j.val+1))).add_right 1
  have hdiv := Nat.modEq_zero_iff_dvd.mp (eqn.symm.trans (Nat.modEq_zero_iff_dvd.mpr hj))
  have high : m ≤ 2 ^ (j.val+1) * m := Nat.le_mul_of_pos_left _ (by positivity)
  rcases (Nat.dvd_prime (pr j)).mp hdiv with e | e <;> omega

/- The 28 successive potential prime halves sieve six entire multiplicative groups. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chain_sieve {m : ℕ} (hm : 29 ≤ m)
    (pr : ∀ j : Fin 28, (2 ^ (j.val+1) * m + 1).Prime) :
    ∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m := by
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply orbit_sieve (by decide) (by omega) _ pr <;> decide

theorem odd_part_next (m j : ℕ) :
    ordCompl[2] (1 + (2^(j+1+1)*m+1)) = 2^(j+1)*m+1 := by
  have shift : 1 + (2^(j+1+1)*m+1) = 2^1*(2^(j+1)*m+1) := by rw [pow_succ (2 : ℕ) (j+1)]; ring
  rw [shift, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
  right
  have e : 2^(j+1)*m+1 = 2*(2^j*m)+1 := by rw [pow_succ]; ring
  rw [e]
  omega

/-- A high Fermat level gives the prescribed number of successive integral halves. -/
theorem chain_parameter {q t : ℕ} (prime : q.Prime) (odd : q ≠ 2)
    (hF : q ∣ 2^(2^t)+1) (large : 28 ≤ t) : ∃ m : ℕ, q = 2^29*m + 1 := by
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt prime odd hF
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le large
  refine ⟨k*2^v, ?_⟩
  have e : 28 + v + 1 = 29 + v := by omega
  rw [hk,e,pow_add]
  ring

/-- The excluded parents collectively use at most the valuations available at the small primes. -/
theorem exceptional_parents {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (M : ℕ)
    (hc : c ≠ 0) (pr : ∀ q ∈ S, q.Prime) (pos : ∀ q ∈ S, d q ≠ 0)
    (div : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q) :
    ∃ B : Finset ℕ,
      B.card ≤ ∑ p ∈ Finset.range (M+1), (c.factorization p + 1) ∧
      ∀ q ∈ S, q ∉ B → ∀ p ∈ (d q).primeFactors, M < p := by
  classical
  let P := (Finset.range (M+1)).filter Nat.Prime
  let B := P.biUnion fun p => S.filter fun q => p ∣ d q
  refine ⟨B, ?_, ?_⟩
  · calc
      B.card ≤ ∑ p ∈ P, (S.filter fun q => p ∣ d q).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, (c.factorization p + 1) := by
        apply Finset.sum_le_sum
        intro p pm
        have h := demand_budget hc pr pos div (Finset.mem_filter.mp pm).2
        split at h <;> omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  · intro q hq hB p ph
    by_contra! small
    apply hB
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors ph⟩,
      Finset.mem_filter.mpr ⟨hq, Nat.dvd_of_mem_primeFactors ph⟩⟩

/-- At any of 28 specified depths each exceptional parent has at most one ancestral root. -/
theorem exceptional_roots (B : Finset ℕ) :
    ∃ E : Finset ℕ, E.card ≤ 28 * B.card ∧
      ∀ m j : ℕ, j < 28 → 2^(j+1+1)*m+1 ∈ B → 2^29*m+1 ∈ E := by
  classical
  let E := (Finset.range 28).biUnion fun i =>
    B.image (fun r : ℕ => 2^i*(r-1)+1)
  refine ⟨E, ?_, ?_⟩
  · calc
      E.card ≤ ∑ i ∈ Finset.range 28, (B.image (fun r : ℕ => 2^i*(r-1)+1)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range 28, B.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = _ := by simp
  · intro m j hj hb
    have e : (27-j) + (j+1+1) = 29 := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨27-j, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨_,hb,?_⟩⟩
    simp only [Nat.add_sub_cancel]
    rw [← mul_assoc, ← pow_add, e]

/-- The full seed together with a clean odd half divides the simple-prime product times the core.
    Valuations then put each factor in S once, outside the seed. -/
theorem half_support {c seed h M : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hz : seed ≠ 0) (hh : h ≠ 0) (hp : ∀ p ∈ S, p.Prime)
    (div : seed*h ∣ c * ∏ p ∈ S, p)
    (big : ∀ p ∈ h.primeFactors, c ≤ M ∧ M < p) :
    Squarefree h ∧ ∀ p ∈ h.primeFactors, M < p ∧ p ∈ S ∧ ¬ p ∣ seed := by
  classical
  have hprod : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p ph => (hp p ph).ne_zero)
  have budget (p : ℕ) (ph : p ∈ h.primeFactors) :
      seed.factorization p + h.factorization p ≤ if p ∈ S then 1 else 0 := by
    have pc : ¬ p ∣ c := fun d => (not_le_of_gt ((big p ph).1.trans_lt (big p ph).2))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) d)
    have v := (Nat.factorization_le_iff_dvd (mul_ne_zero hz hh) (mul_ne_zero hc hprod)).mpr div p
    simpa [Nat.factorization_mul hc hprod, Nat.factorization_mul hz hh,
      factorization_prime_prod hp, Nat.factorization_eq_zero_of_not_dvd pc] using v
  constructor
  · apply Nat.squarefree_of_factorization_le_one hh
    intro p
    by_cases ph : p ∈ h.primeFactors
    · have v := budget p ph
      split at v <;> omega
    · exact le_of_eq_of_le (Finsupp.notMem_support_iff.mp ph) (by decide)
  · intro p ph
    have v := budget p ph
    have pp := Nat.prime_of_mem_primeFactors ph
    have vp := pp.factorization_pos_of_dvd hh (Nat.dvd_of_mem_primeFactors ph)
    by_cases ps : p ∈ S
    · rw [if_pos ps] at v
      exact ⟨(big p ph).2, ps, fun d => by have := pp.factorization_pos_of_dvd hz d; omega⟩
    · rw [if_neg ps] at v
      omega

/-- Descend from the seed until the first missing simple prime, or finish the prime run. -/
theorem first_fork {m M seed : ℕ} {S : Finset ℕ} (hm : 29 ≤ m)
    (pr : ∀ p ∈ S, p.Prime) (root : 2^29*m+1 ∈ S)
    (clean : ∀ j < 28, 2^(j+1+1)*m+1 ∈ S →
      Squarefree (2^(j+1)*m+1) ∧ ∀ p ∈ (2^(j+1)*m+1).primeFactors,
        M < p ∧ p ∈ S ∧ ¬ p ∣ seed) :
    ((∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧ ∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m) ∨
    ∃ k < 28, (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
      ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
      ∀ p ∈ (2^(k+1)*m+1).primeFactors, M < p ∧ p ∈ S ∧ ¬ p ∣ seed := by
  classical
  let f := fun j : ℕ => 2^(j+1)*m+1
  by_cases all : ∀ j < 28, f j ∈ S
  · exact Or.inl ⟨all, chain_sieve hm (fun j => pr _ (all j.val j.isLt))⟩
  push Not at all
  obtain ⟨w,hw,missing⟩ := all
  let A := (Finset.range 28).filter (fun j => f j ∉ S)
  have nonempty : A.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw,missing⟩⟩
  let k := A.max' nonempty
  have km := Finset.mem_filter.mp (Finset.max'_mem A nonempty)
  have hk : k < 28 := Finset.mem_range.mp km.1
  have high (j : ℕ) (lo : k < j) (hi : j ≤ 28) : f j ∈ S := by
    rcases hi.eq_or_lt with rfl | hlt
    · exact root
    · by_contra miss
      have jm : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,miss⟩
      exact (not_le_of_gt lo) (Finset.le_max' A j jm)
  have info := clean k hk (high (k+1) (by omega) (by omega))
  refine Or.inr ⟨k,hk,high,?_,info⟩
  intro prime
  exact km.2 (info.2 _ (Nat.mem_primeFactors.mpr ⟨prime,dvd_refl _,prime.ne_zero⟩)).2.1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.H1 := by
  classical
  intro runs forks c hc hpower
  obtain ⟨L,U,hu⟩ := runs c hc hpower
  obtain ⟨T,V,hv⟩ := forks c hc hpower
  let Z := max c (max L T)
  let W := max 29 Z
  let Low := (Finset.range 28).biUnion fun t : ℕ => (2^(2^t)+1 : ℕ).primeFactors
  let Short := Finset.range (2^29*W+2)
  let budget := ∑ p ∈ Finset.range (Z+1), (c.factorization p+1)
  refine ⟨Low.card + (Short.card + (28*budget + (U+V))), ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize hu a S ha ht card box hp bal
  specialize hv a S ha ht card box hp bal
  let F := 2^(2^a.factorization 2)+1
  let R := S.filter (fun q => q ∣ F ∧ ∃ m : ℕ, q = 2^29*m+1 ∧ max 29 (max c L) < m ∧
    (∀ j < 28, 2^(j+1)*m+1 ∈ S) ∧ ∀ l ∈ ({3,5,11,13,19,29} : Finset ℕ), l ∣ m)
  let A := S.filter (fun q => q ∣ F ∧ ∃ m : ℕ, q = 2^29*m+1 ∧ max 29 (max c T) < m ∧
    ∃ k < 28, (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
      ¬ (2^(k+1)*m+1).Prime ∧ Squarefree (2^(k+1)*m+1) ∧
      ∀ p ∈ (2^(k+1)*m+1).primeFactors, max c T < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1)
  change R.card ≤ U at hu
  change A.card ≤ V at hv
  have pc : c ≤ Z := le_max_left .. 
  have lz : max c L ≤ Z := max_le pc ((le_max_left L T).trans (le_max_right ..))
  have tz : max c T ≤ Z := max_le pc ((le_max_right L T).trans (le_max_right ..))
  have prime (q) (h : q ∈ S) := (hp q h).1
  have odd (q) (h : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp _ h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  let d := fun r : ℕ => ordCompl[2] (1+r)
  let core := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  have ledger := odd_balance_eq (by omega : 0 < a) hc (fun p h => ⟨prime p h,odd p h⟩) bal
  change (2^a+1)*core*(∏ r ∈ S, d r) = c * ∏ p ∈ S, p at ledger
  have div : (∏ r ∈ S, d r) ∣ c * ∏ p ∈ S, p := ledger ▸ dvd_mul_left _ _
  have pos (r : ℕ) (_ : r ∈ S) : d r ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+r ≠ 0)).ne'
  obtain ⟨B,hB,hclean⟩ := exceptional_parents Z hc.pos.ne' prime pos div
  obtain ⟨E,hE,encounter⟩ := exceptional_roots B
  have incl : S.filter (fun q => q ∣ F) ⊆ Low ∪ (Short ∪ (E ∪ (R ∪ A))) := by
    intro q qh
    obtain ⟨qs,qf⟩ := Finset.mem_filter.mp qh
    by_cases low : a.factorization 2 < 28
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨a.factorization 2, Finset.mem_range.mpr low,
        Nat.mem_primeFactors.mpr ⟨prime q qs, qf, Nat.succ_ne_zero _⟩⟩
    apply Finset.mem_union_right
    obtain ⟨m,qm⟩ := chain_parameter (prime q qs) (odd q qs) qf (by omega)
    by_cases small : m ≤ W
    · apply Finset.mem_union_left
      apply Finset.mem_range.mpr
      have := Nat.mul_le_mul_left (2^29) small
      omega
    apply Finset.mem_union_right
    by_cases exceptional : q ∈ E
    · exact Finset.mem_union_left _ exceptional
    apply Finset.mem_union_right
    have clean (j : ℕ) (hj : j < 28) (ps : 2^(j+1+1)*m+1 ∈ S) :
        Squarefree (2^(j+1)*m+1) ∧ ∀ p ∈ (2^(j+1)*m+1).primeFactors,
          Z < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 := by
      let r := 2^(j+1+1)*m+1
      have rb : r ∉ B := fun h => exceptional (qm ▸ encounter m j hj h)
      have half : d r = 2^(j+1)*m+1 := odd_part_next m j
      have separate : (2^a+1)*d r ∣ c * ∏ p ∈ S, p := by
        rw [← ledger, mul_assoc]
        exact Nat.mul_dvd_mul_left _ ((Finset.dvd_prod_of_mem d ps).trans (dvd_mul_left _ _))
      rw [half] at separate
      exact half_support hc.pos.ne' (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) prime separate
        (fun p ph => ⟨pc, hclean r ps rb p (half.symm ▸ ph)⟩)
    have mW : W < m := by omega
    obtain run | fork := first_fork ((le_max_left 29 Z).trans (Nat.le_of_lt mW))
      prime (qm ▸ qs) clean
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs,qf,m,qm,
        (max_le_max_left 29 lz).trans_lt mW,run⟩)
    · obtain ⟨k,hk,chain,no,sf,supp⟩ := fork
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨qs,qf,m,qm,
        (max_le_max_left 29 tz).trans_lt mW,k,hk,chain,no,sf,
        fun p ph => ⟨tz.trans_lt (supp p ph).1, (supp p ph).2⟩⟩)
  have ee : E.card ≤ 28 * budget := hE.trans (Nat.mul_le_mul_left 28 hB)
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left ((Finset.card_union_le ..).trans
        (Nat.add_le_add ee ((Finset.card_union_le ..).trans (Nat.add_le_add hu hv)))) _)) _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2
