import FormalConjectures.OEIS.«261627»

-- Reduction OeisA261627.conjecture_1.R2 of OEIS A261627
-- Credit: @perturbedmuffin

/-!
An excess of prime-power triples over the exceptional candidates forces a
prime triple. Odd residues other than 1 mod 8 discard even-exponent powers.
-/

namespace OMA.R_OeisA261627_conjecture_1_R2

open scoped Classical

/-- Verify the known finite range, keeping the finite search separate
from the uniform prime-power estimate. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 1000000000 → 0 < OeisA261627.a n

/-- The shifted triples that pass the mod-8 screen and consist of prime powers
outnumber the candidates that can be lost to a composite prime power in any
of the three positions. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 < n →
    let c : ℕ := if n % 2 = 1 then 1 else 2
    let ok (m : ℕ) := m % 2 = 1 ∧ m % 8 ≠ 1 ∧ IsPrimePow m
    let candidates := (Finset.range (n + 1)).filter (fun p =>
      let k := p * c - 1
      k < n ∧ ok p ∧ ok (n - k) ∧ ok (n + k))
    let improper := (Finset.range (2 * n + 1)).filter (fun m => ok m ∧ ¬ m.Prime)
    3 * improper.card < candidates.card

theorem main : H1 → H2 → type_of% @OeisA261627.conjecture_1 := by
  intro hfinite huniform n hn
  by_cases hsmall : n ≤ 1000000000
  · exact hfinite n hn hsmall
  let c : ℕ := if n % 2 = 1 then 1 else 2
  let shift (p : ℕ) := p * c - 1
  let lower (p : ℕ) := n - shift p
  let upper (p : ℕ) := n + shift p
  let ok (m : ℕ) := m % 2 = 1 ∧ m % 8 ≠ 1 ∧ IsPrimePow m
  let candidates := (Finset.range (n + 1)).filter
    (fun p => shift p < n ∧ ok p ∧ ok (lower p) ∧ ok (upper p))
  let improper := (Finset.range (2 * n + 1)).filter (fun m => ok m ∧ ¬ m.Prime)
  have hmany : 3 * improper.card < candidates.card := huniform n (lt_of_not_ge hsmall)
  have hm {p : ℕ} (hp : p ∈ candidates) :
      p < n + 1 ∧ shift p < n ∧ ok p ∧ ok (lower p) ∧ ok (upper p) := by
    obtain ⟨hp, hconditions⟩ := Finset.mem_filter.mp hp
    exact ⟨Finset.mem_range.mp hp, hconditions⟩
  have hshift : Set.InjOn shift (candidates : Set ℕ) := by
    intro p hp q hq he
    have hpodd : p % 2 = 1 := (hm hp).2.2.1.1
    have hqodd : q % 2 = 1 := (hm hq).2.2.1.1
    dsimp [shift, c] at he
    split at he <;> omega
  have himproper (f : ℕ → ℕ)
      (hmap : ∀ p ∈ candidates, f p < 2 * n + 1 ∧ ok (f p))
      (hinj : Set.InjOn f (candidates : Set ℕ)) :
      (candidates.filter (fun p => ¬ (f p).Prime)).card ≤ improper.card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hp, hnprime⟩ := Finset.mem_filter.mp hp
      obtain ⟨hbound, hok⟩ := hmap p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbound, hok, hnprime⟩
    · intro p hp q hq he
      exact hinj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he
  let badInput := candidates.filter (fun p => ¬ p.Prime)
  let badLower := candidates.filter (fun p => ¬ (lower p).Prime)
  let badUpper := candidates.filter (fun p => ¬ (upper p).Prime)
  have hbInput : badInput.card ≤ improper.card := by
    apply himproper id
    · intro p hp
      change p < 2 * n + 1 ∧ ok p
      exact ⟨by have := (hm hp).1; omega, (hm hp).2.2.1⟩
    · intro p hp q hq he
      exact he
  have hbLower : badLower.card ≤ improper.card := by
    apply himproper lower
    · intro p hp
      exact ⟨by dsimp [lower]; omega, (hm hp).2.2.2.1⟩
    · intro p hp q hq he
      apply hshift hp hq
      have hp' := (hm hp).2.1
      have hq' := (hm hq).2.1
      dsimp [lower] at he
      omega
  have hbUpper : badUpper.card ≤ improper.card := by
    apply himproper upper
    · intro p hp
      have hbound := (hm hp).2.1
      exact ⟨by dsimp [upper]; omega, (hm hp).2.2.2.2⟩
    · intro p hp q hq he
      apply hshift hp hq
      dsimp [upper] at he
      omega
  by_contra! hnone
  have hsubset : candidates ⊆ badInput ∪ badLower ∪ badUpper := by
    intro p hp
    by_cases h₀ : p.Prime
    swap
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h₀⟩))
    by_cases h₁ : (lower p).Prime
    swap
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h₁⟩))
    by_cases h₂ : (upper p).Prime
    swap
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h₂⟩)
    have hwitness : 0 < OeisA261627.a n := by
      unfold OeisA261627.a
      apply Finset.card_pos.mpr
      exact ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hm hp).1, h₀, (hm hp).2.1, h₁, h₂⟩⟩
    exact (not_lt_of_ge hnone hwitness).elim
  have hcard := Finset.card_le_card hsubset
  have hunion := Finset.card_union_le (badInput ∪ badLower) badUpper
  have hunion' := Finset.card_union_le badInput badLower
  omega

end OMA.R_OeisA261627_conjecture_1_R2
