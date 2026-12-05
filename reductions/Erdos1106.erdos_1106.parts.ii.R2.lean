import FormalConjectures.ErdosProblems.«1106»

/-!
# Large-Prime Multiplicity vs. Pairwise GCD Reduction of Erdős Problem 1106 (Part ii)

Reduces Erdős Problem 1106(ii) (`∀ᶠ n in atTop, #(∏ i ∈ Icc 1 n, partitionNumber i).primeFactors > n`)
into two analytic-number-theory subproblems at the prime cutoff `q > n`:
1. `H1`: Large-prime multiplicity lower bound (`∑ i ∈ Icc 1 n, ω_{>n}(p(i)) ≥ 2 * n` eventually;
   heuristically `~ (1/2) * n * log n`).
2. `H2`: Large-prime pairwise GCD collision ceiling
   (`∑_{1 ≤ i < j ≤ n} ω_{>n}(gcd(p(i), p(j))) < n` eventually; heuristically `~ n / (2 * log n)`).

`main` proves `H1 → H2 → Erdos1106.erdos_1106.parts.ii` via exact double counting over
`S = {q ∈ (∏ i ∈ Icc 1 n, p(i)).primeFactors | n < q}` and the star inequality
`|A| ≤ 1 + ∑ i ∈ A, |{j ∈ A | i < j}|` for every nonempty finite set `A ⊆ ℕ`.
-/

-- Reduction Erdos1106.erdos_1106.parts.ii.R2 of Erdős Problem 1106 — ii
-- Credit: @happycamper

namespace OMA.R_Erdos1106_erdos_1106_parts_ii_R2

open Nat Finset Filter

/-- Large-prime multiplicity lower bound: for all sufficiently large `n`, the partition numbers
`p(1), ..., p(n)` collectively carry at least `2 * n` prime-factor incidences with primes `q > n`.
Heuristically this sum is asymptotic to `(1/2) * n * log n`. -/
def H1 : Prop :=
  ∀ᶠ n in atTop,
    2 * n ≤ ∑ i ∈ Icc 1 n, #((Nat.partitionNumber i).primeFactors.filter (n < ·))

/-- Large-prime pairwise GCD collision ceiling: for all sufficiently large `n`, the total number of
shared prime factors `q > n` across all unordered pairs `1 ≤ i < j ≤ n` is strictly less than `n`.
Heuristically this sum is asymptotic to `n / (2 * log n) = o(n)`. -/
def H2 : Prop :=
  ∀ᶠ n in atTop,
    ∑ i ∈ Icc 1 n, ∑ j ∈ Ioc i n,
      #((Nat.gcd (Nat.partitionNumber i) (Nat.partitionNumber j)).primeFactors.filter (n < ·)) < n

lemma partitionNumber_pos (i : ℕ) : 0 < Nat.partitionNumber i := by
  have hne : Nonempty (Nat.Partition i) :=
    ⟨{ parts := Multiset.replicate i 1
       parts_pos := fun hx => by
         rw [Multiset.mem_replicate] at hx
         omega
       parts_sum := by simp }⟩
  simpa [Nat.partitionNumber] using Fintype.card_pos (α := Nat.Partition i)

lemma partitionNumber_ne_zero (i : ℕ) : Nat.partitionNumber i ≠ 0 :=
  (partitionNumber_pos i).ne'

lemma prod_partitionNumber_ne_zero (n : ℕ) :
    (∏ i ∈ Icc 1 n, Nat.partitionNumber i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => partitionNumber_ne_zero i

lemma card_le_one_add_sum_gt {A : Finset ℕ} (hA : A.Nonempty) :
    #A ≤ 1 + ∑ i ∈ A, #(A.filter (i < ·)) := by
  let a := A.min' hA
  have ha : a ∈ A := A.min'_mem hA
  have hsub : A.erase a ⊆ A.filter (a < ·) := by
    intro j hj
    rw [mem_erase] at hj
    rw [mem_filter]
    exact ⟨hj.2, lt_of_le_of_ne (A.min'_le j hj.2) (Ne.symm hj.1)⟩
  have h1 : #A - 1 ≤ #(A.filter (a < ·)) := by
    rw [← card_erase_of_mem ha]
    exact card_le_card hsub
  have h2 : #(A.filter (a < ·)) ≤ ∑ i ∈ A, #(A.filter (i < ·)) :=
    single_le_sum (f := fun i => #(A.filter (i < ·))) (fun _ _ => Nat.zero_le _) ha
  have hpos : 1 ≤ #A := card_pos.mpr hA
  omega

lemma sum_single_eq (n : ℕ) :
    ∑ i ∈ Icc 1 n, #((Nat.partitionNumber i).primeFactors.filter (n < ·)) =
      ∑ q ∈ (∏ i ∈ Icc 1 n, Nat.partitionNumber i).primeFactors.filter (n < ·),
        #((Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i)) := by
  set S := (∏ i ∈ Icc 1 n, Nat.partitionNumber i).primeFactors.filter (n < ·)
  have hP0 : (∏ i ∈ Icc 1 n, Nat.partitionNumber i) ≠ 0 := prod_partitionNumber_ne_zero n
  have hlhs :
      ∑ i ∈ Icc 1 n, #((Nat.partitionNumber i).primeFactors.filter (n < ·)) =
        ∑ i ∈ Icc 1 n, ∑ q ∈ S, if q ∣ Nat.partitionNumber i then 1 else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [S, mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hq, hqi, _⟩, hnq⟩
      exact ⟨⟨⟨hq, hqi.trans (Finset.dvd_prod_of_mem _ hi), hP0⟩, hnq⟩, hqi⟩
    · rintro ⟨⟨⟨hq, _, _⟩, hnq⟩, hqi⟩
      exact ⟨⟨hq, hqi, partitionNumber_ne_zero i⟩, hnq⟩
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_boole, Nat.cast_id]

lemma sum_pairs_eq (n : ℕ) :
    ∑ i ∈ Icc 1 n, ∑ j ∈ Ioc i n,
        #((Nat.gcd (Nat.partitionNumber i) (Nat.partitionNumber j)).primeFactors.filter (n < ·)) =
      ∑ q ∈ (∏ i ∈ Icc 1 n, Nat.partitionNumber i).primeFactors.filter (n < ·),
        ∑ i ∈ (Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i),
          #(((Icc 1 n).filter (fun j => q ∣ Nat.partitionNumber j)).filter (i < ·)) := by
  set S := (∏ i ∈ Icc 1 n, Nat.partitionNumber i).primeFactors.filter (n < ·)
  have hP0 : (∏ i ∈ Icc 1 n, Nat.partitionNumber i) ≠ 0 := prod_partitionNumber_ne_zero n
  have hlhs :
      ∑ i ∈ Icc 1 n, ∑ j ∈ Ioc i n,
          #((Nat.gcd (Nat.partitionNumber i) (Nat.partitionNumber j)).primeFactors.filter (n < ·)) =
        ∑ i ∈ Icc 1 n, ∑ j ∈ Ioc i n, ∑ q ∈ S,
          if q ∣ Nat.partitionNumber i ∧ q ∣ Nat.partitionNumber j then 1 else 0 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    have hg0 : Nat.gcd (Nat.partitionNumber i) (Nat.partitionNumber j) ≠ 0 := by
      intro hg
      exact partitionNumber_ne_zero i (Nat.gcd_eq_zero_iff.mp hg).1
    simp only [S, mem_filter, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hq, ⟨hqi, hqj⟩, _⟩, hnq⟩
      exact ⟨⟨⟨hq, hqi.trans (Finset.dvd_prod_of_mem _ hi), hP0⟩, hnq⟩, ⟨hqi, hqj⟩⟩
    · rintro ⟨⟨⟨hq, _, _⟩, hnq⟩, ⟨hqi, hqj⟩⟩
      exact ⟨⟨hq, ⟨hqi, hqj⟩, hg0⟩, hnq⟩
  rw [hlhs]
  have hswap :
      (∑ i ∈ Icc 1 n, ∑ j ∈ Ioc i n, ∑ q ∈ S,
          if q ∣ Nat.partitionNumber i ∧ q ∣ Nat.partitionNumber j then 1 else 0) =
        ∑ q ∈ S, ∑ i ∈ Icc 1 n, ∑ j ∈ Ioc i n,
          if q ∣ Nat.partitionNumber i ∧ q ∣ Nat.partitionNumber j then 1 else 0 := by
    calc
      _ = ∑ i ∈ Icc 1 n, ∑ q ∈ S, ∑ j ∈ Ioc i n,
            if q ∣ Nat.partitionNumber i ∧ q ∣ Nat.partitionNumber j then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hqi : q ∣ Nat.partitionNumber i
  · simp only [hqi, true_and, if_true]
    rw [card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_Ioc, mem_Icc]
    rw [mem_Icc] at hi
    constructor
    · rintro ⟨⟨hij, hjn⟩, hqj⟩
      exact ⟨⟨⟨le_trans hi.1 (le_of_lt hij), hjn⟩, hqj⟩, hij⟩
    · rintro ⟨⟨⟨_, hjn⟩, hqj⟩, hij⟩
      exact ⟨⟨hij, hjn⟩, hqj⟩
  · simp only [hqi, false_and, if_false, Finset.sum_const_zero]

theorem main : H1 → H2 → type_of% @Erdos1106.erdos_1106.parts.ii := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2
  rw [sum_single_eq] at hn1
  rw [sum_pairs_eq] at hn2
  let S := (∏ i ∈ Icc 1 n, Nat.partitionNumber i).primeFactors.filter (n < ·)
  have hbound :
      ∑ q ∈ S, #((Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i)) ≤
        #S + ∑ q ∈ S,
          ∑ i ∈ (Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i),
            #(((Icc 1 n).filter (fun j => q ∣ Nat.partitionNumber j)).filter (i < ·)) := by
    calc
      ∑ q ∈ S, #((Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i))
        ≤ ∑ q ∈ S, (1 + ∑ i ∈ (Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i),
            #(((Icc 1 n).filter (fun j => q ∣ Nat.partitionNumber j)).filter (i < ·))) := by
          refine Finset.sum_le_sum fun q hq => ?_
          apply card_le_one_add_sum_gt
          simp only [S, mem_filter, Nat.mem_primeFactors] at hq
          rcases hq.1.1.prime.dvd_finsetProd_iff _ |>.mp hq.1.2.1 with ⟨i, hi, hqi⟩
          exact ⟨i, mem_filter.mpr ⟨hi, hqi⟩⟩
      _ = #S + ∑ q ∈ S,
            ∑ i ∈ (Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i),
              #(((Icc 1 n).filter (fun j => q ∣ Nat.partitionNumber j)).filter (i < ·)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hS_le : #S ≤ #(∏ i ∈ Icc 1 n, Nat.partitionNumber i).primeFactors :=
    card_filter_le _ _
  have hn1' : 2 * n ≤ ∑ q ∈ S, #((Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i)) := hn1
  have hn2' :
      ∑ q ∈ S, ∑ i ∈ (Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i),
        #(((Icc 1 n).filter (fun j => q ∣ Nat.partitionNumber j)).filter (i < ·)) < n := hn2
  change #(∏ i ∈ Icc 1 n, Nat.partitionNumber i).primeFactors > n
  omega

end OMA.R_Erdos1106_erdos_1106_parts_ii_R2
