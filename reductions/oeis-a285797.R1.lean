import OMAStatements.S_oeis_a285797

/-!
# Reduction of A285797
Every even eligible summand is twice an odd squarefree number with an even
number of prime factors. Thus two even summands can only sum to a multiple of four.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a285797_R1

open OMA.S_oeis_a285797

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 57 < n →
    ∃ a b : ℕ, IsOddDistinctPrimeProduct a ∧ IsOddDistinctPrimeProduct b ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n →
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ Squarefree u ∧ Squarefree v ∧
      Even u.primeFactors.card ∧ Odd v.primeFactors.card ∧ n = 2 * u + v

def H3 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 = 2 →
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ Squarefree u ∧ Squarefree v ∧
      Odd u.primeFactors.card ∧ Odd v.primeFactors.card ∧ n = u + v

def H4 : Prop :=
  ∀ n : ℕ, 300 < n → 4 ∣ n →
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ Squarefree u ∧ Squarefree v ∧
      ((Odd u.primeFactors.card ∧ Odd v.primeFactors.card ∧ n = u + v) ∨
       (Even u.primeFactors.card ∧ Even v.primeFactors.card ∧ n = 2 * (u + v)))

theorem primeFactors_card_two_mul {u : ℕ} (hu : Odd u) :
    (2 * u).primeFactors.card = u.primeFactors.card + 1 := by
  obtain ⟨k, hk⟩ := hu
  have hu0 : u ≠ 0 := by omega
  have hx : 2 ∉ u.primeFactors := by
    intro h
    have hd := Nat.dvd_of_mem_primeFactors h
    omega
  rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) hu0, Nat.prime_two.primeFactors,
    Finset.singleton_union, Finset.card_insert_of_notMem hx]

theorem eligible_two_mul_iff {u : ℕ} :
    IsOddDistinctPrimeProduct (2 * u) ↔ Odd u ∧ Squarefree u ∧ Even u.primeFactors.card := by
  constructor
  · rintro ⟨hsq, hcard⟩
    obtain ⟨hc, _, hsu⟩ := Nat.squarefree_mul_iff.mp hsq
    have hu := Nat.coprime_two_left.mp hc
    rw [primeFactors_card_two_mul hu] at hcard
    obtain ⟨k, hk⟩ := hcard
    exact ⟨hu, hsu, ⟨k, by omega⟩⟩
  · rintro ⟨hu, hsu, ⟨k, hk⟩⟩
    refine ⟨(Nat.squarefree_mul hu.coprime_two_left).mpr
      ⟨Nat.prime_two.squarefree, hsu⟩, ?_⟩
    rw [primeFactors_card_two_mul hu]
    exact ⟨k, by omega⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a285797.main := by
  intro h1 h2 h3 h4 n hn
  by_cases hsmall : n ≤ 300
  · exact h1 n hsmall hn
  have hlarge : 300 < n := by omega
  by_cases hodd : Odd n
  · obtain ⟨u, v, hu, _, hsu, hsv, hcu, hcv, hsum⟩ := h2 n hlarge hodd
    exact ⟨2 * u, v, eligible_two_mul_iff.mpr ⟨hu, hsu, hcu⟩, ⟨hsv, hcv⟩, hsum⟩
  have heven : n % 2 = 0 := by
    by_contra h
    exact hodd ⟨n / 2, by omega⟩
  by_cases hmod : n % 4 = 2
  · obtain ⟨u, v, _, _, hsu, hsv, hcu, hcv, hsum⟩ := h3 n hlarge hmod
    exact ⟨u, v, ⟨hsu, hcu⟩, ⟨hsv, hcv⟩, hsum⟩
  have hdiv : 4 ∣ n := ⟨n / 4, by omega⟩
  obtain ⟨u, v, hu, hv, hsu, hsv, h⟩ := h4 n hlarge hdiv
  rcases h with ⟨hcu, hcv, hsum⟩ | ⟨hcu, hcv, hsum⟩
  · exact ⟨u, v, ⟨hsu, hcu⟩, ⟨hsv, hcv⟩, hsum⟩
  · exact ⟨2 * u, 2 * v, eligible_two_mul_iff.mpr ⟨hu, hsu, hcu⟩,
      eligible_two_mul_iff.mpr ⟨hv, hsv, hcv⟩, by omega⟩

end OMA.R_oeis_a285797_R1
