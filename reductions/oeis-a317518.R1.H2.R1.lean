import OMAReductions.R_oeis_a317518_R1
import Mathlib

/-!
Jon E. Schoenfield's proposed final term is a member of OEIS A317518. The
divisor-count record is verified using the multiplicative ratio d(n)^6/n.
Its local bounds leave 2048 exponent assignments for any smaller number
with as many divisors. Each is excluded by its value or its divisor count.
The next square differs from the proposed term by 1916898 squared.
-/

namespace HighlyCompositeGap

open Finset

private def endpoint : ℕ := 7675044034503567507122937600
private def endpointCount : ℕ := 5971968
private def cutoff : ℚ := 10805967 / 12800000

private def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
private def support : Finset ℕ := primes.toFinset

private def reference (p : ℕ) : ℕ :=
  if p ∉ support then 0 else
  match p with
  | 2 => 8
  | 3 => 4
  | 5 => 3
  | 7 | 11 => 2
  | 67 | 71 | 73 => 0
  | _ => 1

private def allowed (p : ℕ) : List ℕ :=
  match p with
  | 2 => [6,7,8,9]
  | 3 => [4,5]
  | 5 => [2,3]
  | 7 => [2]
  | 11 | 13 => [1,2]
  | 59 | 61 | 67 | 71 | 73 => [0,1]
  | _ => [1]

private def localRatio (p e : ℕ) : ℚ :=
  ((e + 1 : ℚ)^6 / (p : ℚ)^e) / (((reference p + 1 : ℚ)^6) / (p : ℚ)^reference p)

private theorem missing_reference {p : ℕ} (h : p ∉ support) : reference p = 0 := by
  simp [reference, h]

private theorem localRatio_nonneg (p e : ℕ) : 0 ≤ localRatio p e := by
  unfold localRatio
  positivity

private theorem large_ratio {p e : ℕ} (hp : 76 ≤ p) (off : p ∉ support) :
    localRatio p e ≤ 1 ∧ (0 < e → localRatio p e ≤ cutoff) := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  simp only [localRatio, missing_reference off, Nat.cast_zero, zero_add, one_pow, pow_zero,
    div_one]
  have stepBound (k : ℕ) : ((k + 1 : ℚ)^6) ≤ (64 : ℚ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h : (k + 1 + 1 : ℚ) ≤ 2 * (k + 1) := by linarith [Nat.cast_nonneg (α := ℚ) k]
      rw [Nat.cast_succ, pow_succ (64 : ℚ)]
      calc
        (↑k + 1 + 1 : ℚ)^6 ≤ (2 * (↑k + 1))^6 :=
          pow_le_pow_left₀ (by positivity) h 6
        _ = (↑k + 1 : ℚ)^6 * 64 := by ring
        _ ≤ 64^k * 64 := mul_le_mul_of_nonneg_right ih (by norm_num)
  have rBound (k : ℕ) : ((k + 1 : ℚ)^6) / (p : ℚ)^k ≤ (64 / (p : ℚ))^k := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (stepBound k) (by positivity)
  have ratio76 : 64 / (p : ℚ) ≤ 64 / 76 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hp)
  have baseNonneg : 0 ≤ 64 / (p : ℚ) := by positivity
  have baseLe : 64 / (p : ℚ) ≤ 1 := ratio76.trans (by norm_num)
  refine ⟨(rBound e).trans (pow_le_one₀ baseNonneg baseLe), ?_⟩
  rintro epos
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  apply (rBound (e+1)).trans
  rw [pow_succ]
  calc
    (64 / (p : ℚ))^e * (64 / (p : ℚ)) ≤ 1 * (64 / (p : ℚ)) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ baseNonneg baseLe) baseNonneg
    _ ≤ cutoff := by simpa only [one_mul] using ratio76.trans (by norm_num [cutoff])

private theorem product_ratio (S : Finset ℕ) (e : ℕ → ℕ) :
    (∏ p ∈ S, localRatio p (e p)) =
      (((∏ p ∈ S, (e p + 1 : ℚ))^6) / (∏ p ∈ S, (p : ℚ)^e p)) /
      (((∏ p ∈ S, (reference p + 1 : ℚ))^6) / (∏ p ∈ S, (p : ℚ)^reference p)) := by
  simp only [localRatio, Finset.prod_div_distrib, Finset.prod_pow]

private theorem reference_value (S : Finset ℕ) (contains : support ⊆ S) :
    (∏ p ∈ S, (p : ℚ)^reference p) = 780296143507862696557498656000 := by
  rw [← Finset.prod_subset contains (fun p _ hp => by simp [missing_reference hp])]
  decide +kernel

private theorem reference_count (S : Finset ℕ) (contains : support ⊆ S) :
    (∏ p ∈ S, (reference p + 1 : ℚ)) = 13271040 := by
  rw [← Finset.prod_subset contains (fun p _ hp => by simp [missing_reference hp])]
  decide +kernel

private theorem belowProduct (m : ℕ) (mpos : 0 < m) (below : m < endpoint)
    (count : endpointCount ≤ m.divisors.card) (S : Finset ℕ)
    (primeSub : m.primeFactors ⊆ S) (tableSub : support ⊆ S) :
    cutoff < ∏ p ∈ S, localRatio p (m.factorization p) := by
  have value : (∏ p ∈ S, (p : ℚ)^m.factorization p) = m := by
    rw [← Finset.prod_subset primeSub (fun p _ hp => by
      simp [show m.factorization p = 0 from Finsupp.notMem_support_iff.mp hp])]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization mpos.ne').symm
  have divisors : (∏ p ∈ S, (m.factorization p + 1 : ℚ)) = m.divisors.card := by
    rw [← Finset.prod_subset primeSub (fun p _ hp => by
      simp [show m.factorization p = 0 from Finsupp.notMem_support_iff.mp hp])]
    rw [Nat.card_divisors mpos.ne', Nat.cast_prod]
    simp
  rw [product_ratio, value, divisors, reference_count S tableSub, reference_value S tableSub]
  have c : (endpointCount : ℚ)^6 ≤ (m.divisors.card : ℚ)^6 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast count) 6
  have epos : (0 : ℚ) < endpoint := by norm_num [endpoint]
  have mposQ : (0 : ℚ) < m := by exact_mod_cast mpos
  have b : (m : ℚ) < endpoint := by exact_mod_cast below
  have strict : (endpointCount : ℚ)^6 / (endpoint : ℚ) < (m.divisors.card : ℚ)^6 / m := by
    calc
      _ < (endpointCount : ℚ)^6 / m := by
        apply div_lt_div_of_pos_left (by norm_num [endpointCount]) mposQ b
      _ ≤ _ := div_le_div_of_nonneg_right c mposQ.le
  calc
    cutoff = ((endpointCount : ℚ)^6 / (endpoint : ℚ)) /
      ((13271040 : ℚ)^6 / 780296143507862696557498656000) := by
        norm_num [cutoff, endpoint, endpointCount]
    _ < _ := div_lt_div_of_pos_right strict (by norm_num)

private def RowCorrect (p : ℕ) : Prop :=
  ∀ e : Fin 93, localRatio p e ≤ 1 ∧ (cutoff < localRatio p e → e.val ∈ allowed p)

private instance (p : ℕ) : Decidable (RowCorrect p) := by
  unfold RowCorrect
  infer_instance

private theorem smallPrimeTable : ∀ p : Fin 76, p.val ∈ support ↔ p.val.Prime := by
  decide +kernel

private theorem supportFacts (p : ℕ) (hp : p ∈ support) : p.Prime ∧ p < 76 := by
  have bound : ∀ n ∈ support, n < 76 := by decide +kernel
  exact ⟨smallPrimeTable ⟨p,bound p hp⟩ |>.mp hp, bound p hp⟩

private theorem rowsCorrect (p : ℕ) (hp : p ∈ support) : RowCorrect p := by
  have choices : ∀ p ∈ support, RowCorrect p := by
    intro n hn
    simp only [support, List.mem_toFinset, primes, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact choices p hp

private theorem factorExponentBound {m p : ℕ} (mpos : 0 < m) (below : m < endpoint)
    (hp : p.Prime) : m.factorization p < 93 := by
  have power := Nat.le_of_dvd mpos (Nat.ordProj_dvd m p)
  by_contra! h
  have b : (2 : ℕ)^93 ≤ p^m.factorization p :=
    (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_le_pow_left hp.two_le _)
  have c : endpoint < (2 : ℕ)^93 := by decide +kernel
  omega

private theorem factorConstraints {m : ℕ} (mpos : 0 < m) (below : m < endpoint)
    (count : endpointCount ≤ m.divisors.card) :
    m.primeFactors ⊆ support ∧ ∀ p ∈ support, m.factorization p ∈ allowed p := by
  let S := m.primeFactors ∪ support
  have total := belowProduct m mpos below count S Finset.subset_union_left Finset.subset_union_right
  have leOne (p : ℕ) (hm : p ∈ S) : localRatio p (m.factorization p) ≤ 1 := by
    by_cases listed : p ∈ support
    · exact (rowsCorrect p listed ⟨_, factorExponentBound mpos below (supportFacts p listed).1⟩).1
    · have prime := Nat.prime_of_mem_primeFactors ((Finset.mem_union.mp hm).resolve_right listed)
      have big : 76 ≤ p := by
        by_contra! h
        exact listed ((smallPrimeTable ⟨p,h⟩).mpr prime)
      exact (large_ratio big listed).1
  have necessary (p : ℕ) (hm : p ∈ S) : cutoff < localRatio p (m.factorization p) := by
    have other : (∏ r ∈ S.erase p, localRatio r (m.factorization r)) ≤ 1 := by
      simpa using Finset.prod_le_prod (s := S.erase p) (g := fun _ => (1 : ℚ))
        (fun r _ => localRatio_nonneg r _) (fun r hr => leOne r (Finset.mem_of_mem_erase hr))
    rw [← Finset.prod_erase_mul S _ hm] at total
    exact total.trans_le (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right other (localRatio_nonneg p _))
  constructor
  · intro p hm
    by_contra notListed
    have prime := Nat.prime_of_mem_primeFactors hm
    have big : 76 ≤ p := by
      by_contra! h
      exact notListed ((smallPrimeTable ⟨p,h⟩).mpr prime)
    have epos : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
    exact (not_lt_of_ge ((large_ratio big notListed).2 epos)) (necessary p (Finset.mem_union_left _ hm))
  · intro p hp
    exact (rowsCorrect p hp ⟨_, factorExponentBound mpos below (supportFacts p hp).1⟩).2
      (necessary p (Finset.mem_union_right _ hp))

private def enumerate : List ℕ → List (ℕ × ℕ)
  | [] => [(1,1)]
  | p :: tail => (allowed p).flatMap fun e =>
      (enumerate tail).map fun (n,t) => (p^e * n, (e+1)*t)

private theorem enumerate_complete (ps : List ℕ) (e : ℕ → ℕ)
    (choices : ∀ p ∈ ps, e p ∈ allowed p) :
    ((ps.map (fun p => p^e p)).prod, (ps.map (fun p => e p + 1)).prod) ∈ enumerate ps := by
  induction ps with
  | nil => simp [enumerate]
  | cons p tail ih =>
    simp only [enumerate, List.map_cons, List.prod_cons, List.mem_flatMap, List.mem_map]
    exact ⟨e p, choices p (by simp), _, ih (fun q hq => choices q (by simp [hq])), rfl⟩

private theorem product_list {β : Type*} [CommMonoid β] (f : ℕ → β) (ps : List ℕ) (h : ps.Nodup) :
    (ps.map f).prod = ∏ p ∈ ps.toFinset, f p := by
  induction ps with
  | nil => simp
  | cons p tail ih =>
    simp only [List.nodup_cons] at h
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert (by simpa using h.1), ih h.2]

private def safePair (pair : ℕ × ℕ) : Bool := decide (endpoint ≤ pair.1 ∨ pair.2 < endpointCount)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
private theorem each_candidate_safe : (enumerate primes).all safePair = true := by
  decide +kernel

private theorem safe_of_mem {pairs : List (ℕ × ℕ)} (all : pairs.all safePair = true)
    {pair : ℕ × ℕ} (member : pair ∈ pairs) : endpoint ≤ pair.1 ∨ pair.2 < endpointCount := by
  simpa only [safePair, decide_eq_true_eq] using List.all_eq_true.mp all pair member

set_option maxHeartbeats 2000000 in
private theorem belowCount {m : ℕ} (mpos : 0 < m) (below : m < endpoint) :
    m.divisors.card < endpointCount := by
  by_contra! count
  obtain ⟨factorSupport, allowedValues⟩ := factorConstraints mpos below count
  have prodEq (f : ℕ → ℕ) (zero : ∀ p, m.factorization p = 0 → f p = 1) :
      (∏ p ∈ support, f p) = ∏ p ∈ m.primeFactors, f p := by
    symm
    exact Finset.prod_subset factorSupport (fun p _ h => zero p (Finsupp.notMem_support_iff.mp h))
  have nd : primes.Nodup := by decide +kernel
  have valueEq : (primes.map (fun p => p^m.factorization p)).prod = m :=
    (product_list _ _ nd).trans ((prodEq _ (fun p h => by simp [h])).trans
      (Nat.prod_primeFactors_pow_factorization mpos.ne').symm)
  have countEq : (primes.map (fun p => m.factorization p+1)).prod = m.divisors.card :=
    (product_list _ _ nd).trans ((prodEq _ (fun p h => by simp [h])).trans
      (Nat.card_divisors mpos.ne').symm)
  have cand : (m, m.divisors.card) ∈ enumerate primes := by
    have found := enumerate_complete primes m.factorization
      (fun p fromList => allowedValues p (List.mem_toFinset.mpr fromList))
    rwa [countEq, valueEq] at found
  have result : endpoint ≤ m ∨ m.divisors.card < endpointCount := safe_of_mem each_candidate_safe cand
  exact result.elim (not_le_of_gt below) (not_lt_of_ge count)

private def endpointExponent (p : ℕ) : ℕ :=
  if p ∉ support then 0 else
  match p with
  | 2 => 8
  | 3 => 5
  | 5 | 7 | 11 => 2
  | 61 | 67 | 71 | 73 => 0
  | _ => 1

private noncomputable def endpointFactors : ℕ →₀ ℕ :=
  Finsupp.onFinset support endpointExponent (fun p ne => by
    by_contra off
    exact ne (by simp [endpointExponent, off]))

private theorem endpointFactors_le : endpointFactors.support ⊆ support := by
  intro p hp
  by_contra off
  exact (Finsupp.mem_support_iff.mp hp) (by simp [endpointFactors, endpointExponent, off])

private theorem endpoint_divisors : endpoint.divisors.card = endpointCount := by
  have prod : endpointFactors.prod (· ^ ·) = endpoint := by
    rw [Finsupp.prod_of_support_subset endpointFactors endpointFactors_le _ (fun p _ => pow_zero p)]
    simp only [endpointFactors, Finsupp.onFinset_apply]
    decide +kernel
  have factors : endpoint.factorization = endpointFactors := by
    rw [← prod]
    exact Nat.prod_pow_factorization_eq_self (fun p hp => (supportFacts p (endpointFactors_le hp)).1)
  have nonzero : endpoint ≠ 0 := by decide +kernel
  rw [Nat.card_divisors nonzero, ← Nat.prod_factorization_eq_prod_primeFactors (fun _ e => e+1), factors]
  rw [Finsupp.prod_of_support_subset endpointFactors endpointFactors_le _ (fun _ _ => rfl)]
  simp only [endpointFactors, Finsupp.onFinset_apply]
  decide +kernel

theorem endpoint_member : endpoint ∈ OMA.S_oeis_a317518.terms := by
  refine ⟨⟨by decide +kernel, ?_⟩, 1916898, ?_⟩
  · intro m hm bound
    rw [endpoint_divisors]
    exact belowCount hm bound
  · have root : ⌈Real.sqrt (endpoint : ℝ)⌉₊ = 87607328657502 := by
      apply (Nat.ceil_eq_iff (by decide)).mpr
      constructor
      · rw [← Real.sqrt_sq (by positivity : 0 ≤ (((87607328657502 : ℕ)-1 : ℕ) : ℝ))]
        exact Real.sqrt_lt_sqrt (by positivity) (by norm_num [endpoint])
      · apply Real.sqrt_le_iff.mpr
        norm_num [endpoint]
    rw [root]
    decide +kernel

theorem actual_endpoint_member : 7675044034503567507122937600 ∈ OMA.S_oeis_a317518.terms :=
  endpoint_member

end HighlyCompositeGap

namespace OMA.R_oeis_a317518_R1_H2_R1

open OMA.S_oeis_a317518

/-- There is no larger highly composite perfect square. -/
def H1 : Prop := ∀ n : ℕ, 7675044034503567507122937600 < n →
  HighlyComposite n → ∀ s : ℕ, n ≠ s^2

/-- No larger highly composite number has a positive square gap to its next square. -/
def H2 : Prop := ∀ n d : ℕ, 7675044034503567507122937600 < n →
  HighlyComposite n → 0 < d → (⌈Real.sqrt (n : ℝ)⌉₊)^2 ≠ n + d^2

theorem main : H1 → H2 → OMA.R_oeis_a317518_R1.H2 := by
  intro squareCase positiveGap
  refine ⟨HighlyCompositeGap.actual_endpoint_member, ?_⟩
  intro n member
  by_contra! later
  obtain ⟨highly, d, gap⟩ := member
  by_cases d0 : d = 0
  · exact squareCase n later highly _ (by simpa [d0] using gap.symm)
  · exact positiveGap n d later highly (Nat.pos_of_ne_zero d0) gap

end OMA.R_oeis_a317518_R1_H2_R1

