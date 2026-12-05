import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1

/-!
# Simple successors of Fermat-seed primes

For fixed odd powerful core c, discard uniformly many Fermat roots whose
half-successor meets a prescribed small prime. Every remaining half is a
squarefree product of large simple primes outside the full seed. The new
children concern unary and branching successors respectively. The two
uniform estimates in the children are open.

The seed decomposition, odd balance, and demand budget are from the merged
parent and its ancestors. Graham's squarefree-odd-part classification is a
benchmark for c=1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/-- Bound the Fermat roots with a large simple prime half-successor. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let h := (1+q)/2
        q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
        1+q = 2*h ∧ Squarefree h ∧
        (∀ p ∈ h.primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
          ∀ r ∈ S, r ≠ q → ¬ p ∣ ordCompl[2] (1+r)) ∧ h.Prime)).card ≤ K

/-- Bound the Fermat roots whose halves branch into distinct large nonseed primes. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let h := (1+q)/2
        q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
        1+q = 2*h ∧ Squarefree h ∧
        (∀ p ∈ h.primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
          ∀ r ∈ S, r ≠ q → ¬ p ∣ ordCompl[2] (1+r)) ∧ 2 ≤ h.primeFactors.card)).card ≤ K

/-- For an even exponent a, any Fermat prime divisor q has q+1 twice an odd number. -/
theorem half_shift {t q : ℕ} (ht : 1 ≤ t) (hq : q.Prime) (hne : q ≠ 2)
    (hF : q ∣ 2 ^ (2 ^ t) + 1) :
    1+q = 2*((1+q)/2) ∧ ordCompl[2] (1+q) = (1+q)/2 ∧ 1 < (1+q)/2 := by
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hne hF
  obtain ⟨v,hv⟩ : ∃ v, t = v+1 := ⟨t-1, by omega⟩
  rw [hv, pow_succ, pow_succ] at hj
  have hform : q = 4*(j * 2^v)+1 := by rw [hj]; ring
  have hhalf : (1+q)/2 = 2*(j*2^v)+1 := by omega
  have even : 1+q = 2^1*((1+q)/2) := by omega
  have hodd : ¬ 2 ∣ ((1+q)/2) := by omega
  refine ⟨by simpa using even, ?_, by have := hq.two_le; omega⟩
  calc
    ordCompl[2] (1+q) = ordCompl[2] (2^1*((1+q)/2)) := congrArg (fun z : ℕ => ordCompl[2] z) even
    _ = ordCompl[2] ((1+q)/2) := Nat.ordCompl_self_pow_mul _ _ Nat.prime_two
    _ = _ := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr hodd)

/-- Clean half-successors are squarefree and avoid every prime in the full seed. -/
theorem clean_support {c seed h M : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hz : seed ≠ 0) (hh : h ≠ 0) (hp : ∀ p ∈ S, p.Prime)
    (balance : seed*h ∣ c * ∏ p ∈ S, p)
    (clean : ∀ p ∈ h.primeFactors, max c M < p) :
    Squarefree h ∧ (∀ p ∈ h.primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ seed) := by
  classical
  have hprod : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have budget (p : ℕ) (ph : p ∈ h.primeFactors) :
      seed.factorization p + h.factorization p ≤ (if p ∈ S then 1 else 0) := by
    have hpc : ¬ p ∣ c := fun hd => (not_le_of_gt ((le_max_left c M).trans_lt (clean p ph))) (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hd)
    have v := (Nat.factorization_le_iff_dvd (mul_ne_zero hz hh) (mul_ne_zero hc hprod)).mpr balance p
    simpa [Nat.factorization_mul hc hprod, Nat.factorization_mul hz hh, factorization_prime_prod hp,
      Nat.factorization_eq_zero_of_not_dvd hpc] using v
  constructor
  · apply Nat.squarefree_of_factorization_le_one hh
    intro p
    by_cases ph : p ∈ h.primeFactors
    · have b := budget p ph
      split at b <;> omega
    · exact le_of_eq_of_le (Finsupp.notMem_support_iff.mp ph) (by decide)
  · intro p ph
    have b := budget p ph
    have ppri := Nat.prime_of_mem_primeFactors ph
    have vh := ppri.factorization_pos_of_dvd hh (Nat.dvd_of_mem_primeFactors ph)
    by_cases pS : p ∈ S
    · rw [if_pos pS] at b
      exact ⟨clean p ph,pS, fun hs => by have := ppri.factorization_pos_of_dvd hz hs; omega⟩
    · rw [if_neg pS] at b
      omega

/-- A squarefree composite greater than one has at least two distinct prime factors. -/
theorem branching {h : ℕ} (hs : Squarefree h) (large : 1 < h) (hn : ¬ h.Prime) :
    2 ≤ h.primeFactors.card := by
  have prod := Nat.prod_primeFactors_of_squarefree hs
  by_contra! small
  interval_cases hx : h.primeFactors.card
  · rw [Finset.card_eq_zero.mp hx] at prod
    simp at prod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hx
    have pm : p ∈ h.primeFactors := hp ▸ Finset.mem_singleton_self p
    have pp := Nat.prime_of_mem_primeFactors pm
    rw [hp] at prod
    simp at prod
    exact hn (prod ▸ pp)

/-- Discarding shifts divisible by any prime in a finite set costs a core-dependent budget. -/
theorem discard_small {c : ℕ} {S P : Finset ℕ} {d : ℕ → ℕ}
    (hc : c ≠ 0) (hp : ∀ p ∈ S, p.Prime) (hd : ∀ q ∈ S, d q ≠ 0)
    (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q)
    (primes : ∀ p ∈ P, p.Prime) :
    (P.biUnion (fun p => S.filter (fun q => p ∣ d q))).card ≤
      ∑ p ∈ P, (c.factorization p + 1) := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
  intro p pm
  have bound := demand_budget hc hp hd balance (primes p pm)
  exact bound.trans (Nat.add_le_add_left (by split <;> decide) _)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.H1 := by
  classical
  intro unary branch c hc hpower
  obtain ⟨L,U,hu⟩ := unary c hc hpower
  obtain ⟨T,B,hb⟩ := branch c hc hpower
  let M := max L T
  let P := (Finset.range (max c M + 1)).filter Nat.Prime
  refine ⟨(∑ p ∈ P, (c.factorization p+1)) + (U+B), ?_⟩
  intro a S
  dsimp only
  intro ha ht hcard hbox hp hbal
  specialize hu a S ha ht hcard hbox hp hbal
  specialize hb a S ha ht hcard hbox hp hbal
  let F := 2 ^ (2 ^ a.factorization 2) + 1
  let d := fun q : ℕ => ordCompl[2] (1+q)
  let Small := P.biUnion (fun p => S.filter (fun q => p ∣ d q))
  let Good := fun (cutoff q : ℕ) => let h := (1+q)/2
    q ∣ F ∧ 1+q = 2*h ∧ Squarefree h ∧
    (∀ p ∈ h.primeFactors, max c cutoff < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1 ∧
      ∀ r ∈ S, r ≠ q → ¬ p ∣ d r)
  let One := S.filter (fun q => Good L q ∧ ((1+q)/2).Prime)
  let Many := S.filter (fun q => Good T q ∧ 2 ≤ ((1+q)/2).primeFactors.card)
  have hu' : One.card ≤ U := by simpa [One,Good,F,d,and_assoc] using hu
  have hb' : Many.card ≤ B := by simpa [Many,Good,F,d,and_assoc] using hb
  have primeS (q) (hq : q ∈ S) := (hp q hq).1
  have oddS (q) (hq : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hp _ hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have balance := odd_balance_eq (by omega : 0 < a) hc (fun q h => ⟨primeS q h,oddS q h⟩) hbal
  let core := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  change (2^a+1)*core*(∏ q ∈ S, d q) = c * ∏ q ∈ S, q at balance
  have hbalD : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q := balance ▸ dvd_mul_left _ _
  have dpos (q : ℕ) : d q ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne'
  have little : Small.card ≤ ∑ p ∈ P, (c.factorization p+1) :=
    discard_small hc.pos.ne' primeS (fun q _ => dpos q) hbalD
      (fun p ph => (Finset.mem_filter.mp ph).2)
  have incl : S.filter (fun q => q ∣ F) ⊆ Small ∪ (One ∪ Many) := by
    intro q hq
    obtain ⟨qs, qF⟩ := Finset.mem_filter.mp hq
    by_cases bad : q ∈ Small
    · exact Finset.mem_union_left _ bad
    apply Finset.mem_union_right
    obtain ⟨twice,half,large⟩ := half_shift ht (primeS q qs) (oddS q qs) qF
    change d q = (1+q)/2 at half
    have clean : ∀ p ∈ ((1+q)/2).primeFactors, max c M < p := by
      intro p ph
      by_contra! hlo
      apply bad
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        Nat.prime_of_mem_primeFactors ph⟩, Finset.mem_filter.mpr ⟨qs, half.symm ▸ Nat.dvd_of_mem_primeFactors ph⟩⟩
    have hdiv : (2^a+1)*((1+q)/2) ∣ c * ∏ p ∈ S, p := by
      rw [← balance, ← half, mul_assoc]
      exact Nat.mul_dvd_mul_left _ ((Finset.dvd_prod_of_mem d qs).trans (dvd_mul_left _ _))
    obtain ⟨sf,support⟩ := clean_support hc.pos.ne' (by positivity) (by omega) primeS hdiv clean
    have good (cutoff : ℕ) (bound : cutoff ≤ M) : Good cutoff q := by
      refine ⟨qF,twice,sf,?_⟩
      intro p ph
      obtain ⟨big,ps,pseed⟩ := support p ph
      refine ⟨(max_le_max_left c bound).trans_lt big, ps, pseed, ?_⟩
      intro r rs ne share
      have pdq : p ∣ d q := half.symm ▸ Nat.dvd_of_mem_primeFactors ph
      have unique := demand_budget hc.pos.ne' primeS (fun z _ => dpos z) hbalD
        (Nat.prime_of_mem_primeFactors ph)
      have pc : ¬ p ∣ c := fun hd => (not_le_of_gt ((le_max_left c M).trans_lt big)) (Nat.le_of_dvd hc.pos hd)
      rw [Nat.factorization_eq_zero_of_not_dvd pc, if_pos ps] at unique
      exact ne (Finset.card_le_one.mp unique r (Finset.mem_filter.mpr ⟨rs,share⟩)
        q (Finset.mem_filter.mpr ⟨qs,pdq⟩))
    by_cases pr : ((1+q)/2).Prime
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs,good L (le_max_left ..),pr⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨qs,good T (le_max_right ..),branching sf large pr⟩)
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add little ((Finset.card_union_le ..).trans (Nat.add_le_add hu' hb'))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1
