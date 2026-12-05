import OMAStatements.S_oeis_a333111
import Mathlib

/-!
At a prime-indexed choice there is a single forbidden residue class. If a
positive number is omitted, it eventually equals the least positive member
of that class at every such choice. This allows at most one omission and
reduces the permutation conjecture to two parity recurrence statements.
-/

namespace OMA.R_oeis_a333111_R1

open OMA.S_oeis_a333111

private def candidates (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ k ∉ terms n ∧ Nat.Coprime (n + 2) ((terms n).sum + k)}

private theorem member_le_sum {k : ℕ} {l : List ℕ} (hm : k ∈ l) : k ≤ l.sum := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hm with eq | seen
    · omega
    · have := ih seen
      omega

private theorem has_candidate (n : ℕ) : (candidates n).Nonempty := by
  let s := (terms n).sum
  let m := (n + 1) * s + n + 3
  have lower : s ≤ (n + 1) * s := by
    simpa only [one_mul] using Nat.mul_le_mul_right s (show 1 ≤ n + 1 by omega)
  have big : s < m := by dsimp [m]; omega
  have total : s + m = 1 + (s + 1) * (n + 2) := by
    dsimp [m]
    ring
  refine ⟨m, by omega, ?_, ?_⟩
  · intro seen
    exact (not_le_of_gt big) (member_le_sum seen)
  · change Nat.Coprime (n + 2) (s + m)
    rw [total, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right _

private theorem selected (n : ℕ) : a (n + 1) ∈ candidates n := by
  change sInf (candidates n) ∈ candidates n
  exact Nat.sInf_mem (has_candidate n)

private theorem selection_le {n k : ℕ} (h : k ∈ candidates n) : a (n + 1) ≤ k := by
  change sInf (candidates n) ≤ k
  exact Nat.sInf_le h

private theorem chosen_positive {i : ℕ} (iPos : 1 ≤ i) : 1 ≤ a i := by
  cases i with
  | zero => omega
  | succ n => exact (selected n).1

private theorem occurrence {m n : ℕ} :
    m ∈ terms n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ a i = m := by
  induction n with
  | zero =>
    simp only [terms, List.not_mem_nil, false_iff]
    rintro ⟨i, lo, hi, _⟩
    omega
  | succ n ih =>
    change m ∈ a (n + 1) :: terms n ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 1 ∧ a i = m
    rw [List.mem_cons, ih]
    constructor
    · rintro (here | ⟨i, pos, bound, eq⟩)
      · exact ⟨n + 1, by omega, le_rfl, here.symm⟩
      · exact ⟨i, pos, by omega, eq⟩
    · rintro ⟨i, pos, bound, eq⟩
      by_cases last : i = n + 1
      · exact Or.inl (by rw [← last]; exact eq.symm)
      · exact Or.inr ⟨i, pos, by omega, eq⟩

private theorem positive_injective : Set.InjOn a {i : ℕ | 1 ≤ i} := by
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  have unequal {i j : ℕ} (ip : 1 ≤ i) (lt : i < j) : a i ≠ a j := by
    intro same
    cases j with
    | zero => omega
    | succ n =>
      have seen : a (n + 1) ∈ terms n := occurrence.mpr ⟨i, ip, by omega, same⟩
      exact (selected n).2.1 seen
  obtain lt | rfl | gt := lt_trichotomy i j
  · exact (unequal hi lt eq).elim
  · rfl
  · exact (unequal hj gt eq.symm).elim

private theorem eventually_large (m : ℕ) : ∃ N : ℕ, ∀ i ≥ N, m < a i := by
  let early : Set ℕ := {i | 1 ≤ i ∧ a i ≤ m}
  have finiteImage : (a '' early).Finite := (Set.finite_Iic m).subset (by
    rintro _ ⟨i, hi, rfl⟩
    exact hi.2)
  have finite : early.Finite := finiteImage.of_finite_image (positive_injective.mono fun _ h => h.1)
  obtain ⟨N, bound⟩ := finite.bddAbove
  refine ⟨N + 1, fun i large => ?_⟩
  by_contra! small
  have le : i ≤ N := bound (show i ∈ early from ⟨by omega, small⟩)
  omega

private theorem forbidden_residue {p S m : ℕ} (mPos : 0 < m) (mSmall : m < p)
    (div : p ∣ S + m) : p - S % p = m := by
  have pPos : 0 < p := by omega
  have rSmall : S % p < p := Nat.mod_lt _ pPos
  have add : S % p + m ≡ S + m [MOD p] :=
    (Nat.mod_modEq S p).add (Nat.ModEq.refl m)
  have div' : p ∣ S % p + m := Nat.modEq_zero_iff_dvd.mp (add.trans div.modEq_zero_nat)
  obtain ⟨q, hq⟩ := div'
  have qPos : 0 < q := by
    by_contra! zero
    have : q = 0 := by omega
    simp [this] at hq
    omega
  have qLt : q < 2 := by
    by_contra! big
    have lower := Nat.mul_le_mul_left p big
    omega
  have qOne : q = 1 := by omega
  simp only [qOne, Nat.mul_one] at hq
  omega

private theorem persistent_obstruction {m : ℕ} (pos : 1 ≤ m)
    (omitted : ∀ i : ℕ, 1 ≤ i → a i ≠ m) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → p - (terms (p - 2)).sum % p = m := by
  obtain ⟨K, large⟩ := eventually_large m
  refine ⟨K + m + 2, fun p hp prime => ?_⟩
  have nextLarge : m < a (p - 2 + 1) := large _ (by omega)
  by_contra obstruction
  have nondiv : ¬ p ∣ (terms (p - 2)).sum + m := fun divides =>
    obstruction (forbidden_residue pos (by omega) divides)
  have coprime := prime.coprime_iff_not_dvd.mpr nondiv
  have noEarlier : m ∉ terms (p - 2) := by
    intro seen
    obtain ⟨i, hi, _, eq⟩ := occurrence.mp seen
    exact omitted i hi eq
  have qualifies : m ∈ candidates (p - 2) := by
    refine ⟨pos, noEarlier, ?_⟩
    rwa [show p - 2 + 2 = p by omega]
  exact (not_le_of_gt nextLarge) (selection_le qualifies)

/-- The range of the sequence can omit at most one positive integer. -/
theorem unique_possible_omission {m k : ℕ} (mPos : 1 ≤ m) (kPos : 1 ≤ k)
    (omitM : ∀ i : ℕ, 1 ≤ i → a i ≠ m) (omitK : ∀ i : ℕ, 1 ≤ i → a i ≠ k) :
    m = k := by
  obtain ⟨M, hm⟩ := persistent_obstruction mPos omitM
  obtain ⟨K, hk⟩ := persistent_obstruction kPos omitK
  obtain ⟨p, bound, prime⟩ := Nat.exists_infinite_primes (max M K)
  exact (hm p ((le_max_left _ _).trans bound) prime).symm.trans
    (hk p ((le_max_right _ _).trans bound) prime)

/-- Even least forbidden residues occur at arbitrarily large prime stages. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ Even (p - (terms (p - 2)).sum % p)

/-- Odd least forbidden residues occur at arbitrarily large prime stages. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ Odd (p - (terms (p - 2)).sum % p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333111.main := by
  intro evenOften oddOften
  refine ⟨fun i hi => chosen_positive hi, positive_injective, ?_⟩
  intro m pos
  change 1 ≤ m at pos
  change ∃ i : ℕ, 1 ≤ i ∧ a i = m
  by_contra! omitted
  obtain ⟨N, stable⟩ := persistent_obstruction pos omitted
  obtain ⟨p, hp, primeP, even⟩ := evenOften N
  obtain ⟨q, hq, primeQ, odd⟩ := oddOften N
  rw [stable p hp primeP] at even
  rw [stable q hq primeQ] at odd
  have evenRemainder := Nat.even_iff.mp even
  have oddRemainder := Nat.odd_iff.mp odd
  omega

end OMA.R_oeis_a333111_R1
