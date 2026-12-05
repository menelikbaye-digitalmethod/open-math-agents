import OMAReductions.R_Erdos945_erdos_945_R1

-- Reduction Erdos945.erdos_945.R1.H1.R2 of step Erdos945.erdos_945.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos945_erdos_945_R1_H1_R2

open Finset
open scoped Classical

/-- The interval positions hit by small prime squares have density at most 7/8. -/
def H1 : Prop :=
  ∀ n L : ℕ, 64 ≤ L →
    ((Ioc n (n + L)).filter fun q =>
      ∃ p : ℕ, p.Prime ∧ p ≤ L / 8 ∧ p * p ∣ q).card ≤ 7 * L / 8

/-- Bound the positions hit by a prime square whose cofactor is at least the prime. -/
def H2 : Prop :=
  ∃ A D : ℕ, ∀ m n L : ℕ, n ≤ 2 ^ m → D * (m + 1) ^ A ≤ L →
    16 * ((Ioc n (n + L)).filter fun q =>
      ∃ p : ℕ, p.Prime ∧ L / 8 < p ∧ p ^ 3 ≤ q ∧ p * p ∣ q).card < L

/-- Bound the positions hit by a large prime square with cofactor below the prime. -/
def H3 : Prop :=
  ∃ A D : ℕ, ∀ m n L : ℕ, n ≤ 2 ^ m → D * (m + 1) ^ A ≤ L →
    16 * ((Ioc n (n + L)).filter fun q =>
      ∃ p a : ℕ, p.Prime ∧ L / 8 < p ∧ a < p ∧ q = (p * p) * a).card < L

theorem main : H1 → H2 → H3 → OMA.R_Erdos945_erdos_945_R1.H1 := by
  intro smallBound middleBound largeBound
  obtain ⟨A₂, D₂, middleBound⟩ := middleBound
  obtain ⟨A₃, D₃, largeBound⟩ := largeBound
  let A := max A₂ A₃
  let D := 64 + D₂ + D₃
  refine ⟨A, D, ?_⟩
  intro m n hn
  let L := D * (m + 1) ^ A
  have hscale {a d : ℕ} (ha : a ≤ A) (hd : d ≤ D) : d * (m + 1) ^ a ≤ L :=
    Nat.mul_le_mul hd (Nat.pow_le_pow_right (by omega) ha)
  have hL : 64 ≤ L := by
    simpa using hscale (a := 0) (d := 64) (Nat.zero_le A) (by dsimp [D]; omega)
  have h₂ := middleBound m n L hn
    (hscale (le_max_left _ _) (by dsimp [D]; omega))
  have h₃ := largeBound m n L hn
    (hscale (le_max_right _ _) (by dsimp [D]; omega))
  let I := Ioc n (n + L)
  let small := I.filter fun q => ∃ p : ℕ, p.Prime ∧ p ≤ L / 8 ∧ p * p ∣ q
  let middle := I.filter fun q => ∃ p : ℕ, p.Prime ∧ L / 8 < p ∧ p ^ 3 ≤ q ∧ p * p ∣ q
  let large := I.filter fun q =>
    ∃ p a : ℕ, p.Prime ∧ L / 8 < p ∧ a < p ∧ q = (p * p) * a
  have hs : small.card ≤ 7 * L / 8 := smallBound n L hL
  change 16 * middle.card < L at h₂
  change 16 * large.card < L at h₃
  change ∃ q : ℕ, n < q ∧ q ≤ n + L ∧ Squarefree q
  by_contra hnone
  have cover : I ⊆ (small ∪ middle) ∪ large := by
    intro q hq
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hq
    have hbad : ¬ Squarefree q := fun hfree => hnone ⟨q, hlo, hhi, hfree⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨p, hp, hd⟩ := hbad
    by_cases hsmall : p ≤ L / 8
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq, p, hp, hsmall, hd⟩))
    · have hlarge : L / 8 < p := Nat.lt_of_not_ge hsmall
      obtain ⟨a, ha⟩ := hd
      by_cases hap : p ≤ a
      · have hc : p ^ 3 ≤ q := by
          rw [ha]
          simpa only [pow_succ, pow_zero, one_mul] using Nat.mul_le_mul_left (p * p) hap
        exact mem_union_left _
          (mem_union_right _ (mem_filter.mpr ⟨hq, p, hp, hlarge, hc, ⟨a, ha⟩⟩))
      · exact mem_union_right _
          (mem_filter.mpr ⟨hq, p, a, hp, hlarge, Nat.lt_of_not_ge hap, ha⟩)
  have hcard : I.card = L := by simp [I]
  have hcount := (card_le_card cover).trans (card_union_le (small ∪ middle) large)
  have hsum := card_union_le small middle
  omega

end OMA.R_Erdos945_erdos_945_R1_H1_R2
