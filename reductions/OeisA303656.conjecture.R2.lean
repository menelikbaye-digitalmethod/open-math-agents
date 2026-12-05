import FormalConjectures.OEIS.«303656»
import Mathlib.NumberTheory.SumTwoSquares

-- Credit: @perturbedmuffin

/-!
Sift positive residuals by the odd valuations at primes congruent to 3 mod 4.
Exclude small primes with odd valuation and require an even number of the
remaining odd valuations. A nonsquare-sum residual then needs distinct large
inert prime divisors. The second estimate controls these paired obstructions.
-/

namespace OMA.R_OeisA303656_conjecture_R2

open scoped Classical

/-- The finite range treated by the first reduction. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 500 → OeisA303656.A n

/-- The odd-valuation sieve leaves a positive residual. -/
def H2 : Prop := ∀ n : ℕ, 500 < n →
  let P := (Finset.range (Nat.log 3 n + 1)).product (Finset.range (Nat.log 5 n + 1))
  ((P.filter fun cd =>
    let s := (3 : ℕ) ^ cd.1 + 5 ^ cd.2
    let r := n - s
    let B := r.primeFactors.filter fun p => p % 4 = 3 ∧ ¬Even (padicValNat p r)
    s < n ∧ (B.filter fun p => p ^ 3 ≤ r) = ∅ ∧ Even B.card)).Nonempty

/-- Pairs with two large inert prime divisors occupy a strictly bounded
fraction of the sifted set. Three such divisors would have product above r. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, 500 < n →
  let P := (Finset.range (Nat.log 3 n + 1)).product (Finset.range (Nat.log 5 n + 1))
  let S := P.filter fun cd =>
    let s := (3 : ℕ) ^ cd.1 + 5 ^ cd.2
    let r := n - s
    let B := r.primeFactors.filter fun p => p % 4 = 3 ∧ ¬Even (padicValNat p r)
    s < n ∧ (B.filter fun p => p ^ 3 ≤ r) = ∅ ∧ Even B.card
  let T := S.filter fun cd =>
    let r := n - ((3 : ℕ) ^ cd.1 + 5 ^ cd.2)
    ∃ p ∈ r.primeFactors, ∃ q ∈ r.primeFactors,
      p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ r < p ^ 3 ∧ r < q ^ 3
  (C + 1) * T.card ≤ C * S.card

theorem main : H1 → H2 → H3 → type_of% @OeisA303656.conjecture := by
  intro initial occupancy density n hn
  by_cases hsmall : n ≤ 500
  · exact initial n hn hsmall
  have hlarge : 500 < n := by omega
  obtain ⟨C, hdensity⟩ := density
  let P := (Finset.range (Nat.log 3 n + 1)).product (Finset.range (Nat.log 5 n + 1))
  let S := P.filter fun cd =>
    let s := (3 : ℕ) ^ cd.1 + 5 ^ cd.2
    let r := n - s
    let B := r.primeFactors.filter fun p => p % 4 = 3 ∧ ¬Even (padicValNat p r)
    s < n ∧ (B.filter fun p => p ^ 3 ≤ r) = ∅ ∧ Even B.card
  let paired := fun cd : ℕ × ℕ =>
    let r := n - ((3 : ℕ) ^ cd.1 + 5 ^ cd.2)
    ∃ p ∈ r.primeFactors, ∃ q ∈ r.primeFactors,
      p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ r < p ^ 3 ∧ r < q ^ 3
  have hpos : 0 < S.card := Finset.card_pos.mpr (show S.Nonempty from occupancy n hlarge)
  have hbound : (C + 1) * (S.filter paired).card ≤ C * S.card := hdensity n hlarge
  have hex : ∃ cd ∈ S, ¬ paired cd := by
    by_contra! hall
    have heq : S.filter paired = S := Finset.filter_true_of_mem hall
    rw [heq, Nat.add_mul, Nat.one_mul] at hbound
    omega
  obtain ⟨cd, hcd, hnoPair⟩ := hex
  let r := n - ((3 : ℕ) ^ cd.1 + 5 ^ cd.2)
  let B := r.primeFactors.filter fun p => p % 4 = 3 ∧ ¬Even (padicValNat p r)
  obtain ⟨_, hsize, hnoSmall, heven⟩ := Finset.mem_filter.mp hcd
  change (3 : ℕ) ^ cd.1 + 5 ^ cd.2 < n at hsize
  change (B.filter fun p => p ^ 3 ≤ r) = ∅ at hnoSmall
  change Even B.card at heven
  have hlargePrime (p : ℕ) (hp : p ∈ B) : r < p ^ 3 := by
    by_contra! hle
    have hm : p ∈ B.filter (fun q => q ^ 3 ≤ r) := Finset.mem_filter.mpr ⟨hp, hle⟩
    rw [hnoSmall] at hm
    exact Finset.notMem_empty _ hm
  have hone : B.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro p q hp hq
    by_contra hne
    obtain ⟨hpf, hp4, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqf, hq4, _⟩ := Finset.mem_filter.mp hq
    exact hnoPair ⟨p, hpf, q, hqf, hne, hp4, hq4, hlargePrime p hp, hlargePrime q hq⟩
  have hzero : B = ∅ := by
    apply Finset.card_eq_zero.mp
    obtain ⟨t, ht⟩ := heven
    omega
  have hvals : ∀ p ∈ r.primeFactors, p % 4 = 3 → Even (padicValNat p r) := by
    intro p hp hp4
    by_contra hodd
    have hmem : p ∈ B := Finset.mem_filter.mpr ⟨hp, hp4, hodd⟩
    rw [hzero] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_iff.mpr hvals
  refine ⟨a, b, cd.1, cd.2, ?_⟩
  rw [← hab]
  dsimp [r]
  omega

end OMA.R_OeisA303656_conjecture_R2
