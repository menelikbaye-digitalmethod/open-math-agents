import OMAStatements.S_oeis_a394660

-- Reduction oeis-a394660.R2 of A394660: a(n) is the largest prime number such that prime(n)-a(n) is a 3-smooth number where prime(n) denotes the n-th prime number, or zer
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a394660_R2

private theorem witnessOfShift {p a b : ℕ} (hp : (p - 2 ^ a * 3 ^ b).Prime) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ ∃ a b : ℕ, p - q = 2 ^ a * 3 ^ b := by
  have hg : 0 < 2 ^ a * 3 ^ b := by positivity
  have hl := hp.two_le
  exact ⟨p - 2 ^ a * 3 ^ b, hp, by omega, a, b, by omega⟩

section

local instance (p : ℕ) : Decidable p.Prime := Nat.decidablePrime' p

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem shiftsThrough1000 : ∀ p : Fin 1001, p.val.Prime → 3 ≤ p.val →
    ∃ a : Fin 5, ∃ b : Fin 3, (p.val - 2 ^ a.val * 3 ^ b.val).Prime := by
  decide +kernel

private theorem witnessThrough1000 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp1000 : p ≤ 1000) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ ∃ a b : ℕ, p - q = 2 ^ a * 3 ^ b := by
  obtain ⟨a, b, h⟩ := shiftsThrough1000 ⟨p, by omega⟩ hp hp3
  exact witnessOfShift h

end

open scoped Classical

/-- Mixed shifts supply at least one prime-power residual when all
pure-power shifts fail. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p →
    ¬ (∃ q k : ℕ, q.Prime ∧ q < p ∧ (p-q = 2^k ∨ p-q = 3^k)) →
    let candidates := (Finset.Ico 2 p).filter fun q =>
      IsPrimePow q ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p-q = 2^a*3^b
    0 < candidates.card

/-- Square prime powers account for strictly less than half of the
candidate count whenever they occur. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p →
    ¬ (∃ q k : ℕ, q.Prime ∧ q < p ∧ (p-q = 2^k ∨ p-q = 3^k)) →
    let candidates := (Finset.Ico 2 p).filter fun q =>
      IsPrimePow q ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p-q = 2^a*3^b
    let squares := candidates.filter fun q => ¬ q.Prime ∧ IsSquare q
    0 < squares.card → 2 * squares.card < candidates.card

/-- Nonsquare improper prime powers satisfy the same strict bound.
These involve odd exponents of at least three. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p →
    ¬ (∃ q k : ℕ, q.Prime ∧ q < p ∧ (p-q = 2^k ∨ p-q = 3^k)) →
    let candidates := (Finset.Ico 2 p).filter fun q =>
      IsPrimePow q ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p-q = 2^a*3^b
    let oddPowers := candidates.filter fun q => ¬ q.Prime ∧ ¬ IsSquare q
    0 < oddPowers.card → 2 * oddPowers.card < candidates.card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a394660.main := by
  intro hpositive hsquares hodd p hp hp3
  by_cases hsmall : p ≤ 1000
  · exact witnessThrough1000 hp hp3 hsmall
  by_cases he : ∃ q k : ℕ, q.Prime ∧ q < p ∧ (p-q = 2^k ∨ p-q = 3^k)
  · obtain ⟨q, k, hq, hqp, hgap | hgap⟩ := he
    · exact ⟨q, hq, hqp, k, 0, by simpa using hgap⟩
    · exact ⟨q, hq, hqp, 0, k, by simpa using hgap⟩
  have hlarge : 1000 < p := lt_of_not_ge hsmall
  let candidates := (Finset.Ico 2 p).filter fun q =>
    IsPrimePow q ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p-q = 2^a*3^b
  let squares := candidates.filter fun q => ¬ q.Prime ∧ IsSquare q
  let oddPowers := candidates.filter fun q => ¬ q.Prime ∧ ¬ IsSquare q
  have htot : 0 < candidates.card := hpositive p hp hlarge he
  have hsq : 2 * squares.card < candidates.card := by
    by_cases hs : 0 < squares.card
    · exact hsquares p hp hlarge he hs
    · omega
  have hod : 2 * oddPowers.card < candidates.card := by
    by_cases hs : 0 < oddPowers.card
    · exact hodd p hp hlarge he hs
    · omega
  by_contra hnone
  have hcover : candidates ⊆ squares ∪ oddPowers := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    obtain ⟨a, b, _, _, hab⟩ := hq'.2.2
    have hcomp : ¬ q.Prime :=
      fun hqp => hnone ⟨q, hqp, (Finset.mem_Ico.mp hq'.1).2, a, b, hab⟩
    by_cases hsq : IsSquare q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hcomp, hsq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hcomp, hsq⟩)
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le squares oddPowers)
  omega

end OMA.R_oeis_a394660_R2
