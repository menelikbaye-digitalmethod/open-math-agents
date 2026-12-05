import OMAReductions.R_mo_489584_R3

/-!
# Three forced coins around the first repair in the ratio 16, 21, 26

Two different three-coin sums at each of 31, 33 and 36, scaled by the same
power of two, force three distinct smaller binary denominations to participate
in shorter sums. The second small denomination cannot be twice the first. The first target is below the next binary block and two are above it.
-/

-- Credit: @csjune

namespace OMA.R_mo_489584_R3_H1_R1

open OMA.S_mo_489584

/-- With unbounded gaps, all three off-grid repairs are necessary at every scale. -/
def H1 : Prop := ∀ (S : Set ℕ) (e : ℕ), UniqueSSR S →
    (∀ j ≤ e+4, 2^j ∈ S) →
    (∀ x ∈ S, x < 21*2^e → ∃ j ≤ e+4, x = 2^j) →
    21*2^e ∈ S → 26*2^e ∈ S →
    (¬(∃ D : ℕ, ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a+D)) →
    3 ≤ e ∧ ∃ i j l : ℕ, i < e ∧ j < e ∧ l < e ∧
      i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ j ≠ i+1 ∧
      31*2^e - 2^i ∈ S ∧ 33*2^e - 2^j ∈ S ∧ 36*2^e - 2^l ∈ S

/-- The surviving scales have a prescribed coin in each of three disjoint intervals. -/
def H2 : Prop := ∀ (S : Set ℕ) (e : ℕ), (∀ a ∈ S, 0 < a) →
    (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) → UniqueSSR S →
    (∀ j ≤ e+4, 2^j ∈ S) →
    (∀ x ∈ S, x < 21*2^e → ∃ j ≤ e+4, x = 2^j) →
    21*2^e ∈ S → 26*2^e ∈ S →
    (3 ≤ e ∧ ∃ i j l : ℕ, i < e ∧ j < e ∧ l < e ∧
      i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ j ≠ i+1 ∧
      31*2^e - 2^i ∈ S ∧ 33*2^e - 2^j ∈ S ∧ 36*2^e - 2^l ∈ S) →
    ∃ D : ℕ, ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a+D

/-- All configurations outside this infinite scaled family. -/
def H3 : Prop :=
  ∀ (S : Set ℕ), (∀ a ∈ S, 0 < a) → (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2*a) → UniqueSSR S →
    ∀ k A r t C : ℕ, (∀ j ≤ k, 2^j ∈ S) →
    (∀ x ∈ S, x < A → ∃ j ≤ k, x = 2^j) → A = 2^k+r → 0 < r → r < 2^k →
    A ∈ S → C ∈ S → A < C → C ≤ A+t → t ≤ r → 8*t ≤ 5*2^k → 13*t ≤ 5*A →
    (A+t-C).bitIndices.length < t.bitIndices.length →
    (A+t)/2^k + ((A+t)%2^k).bitIndices.length = t.bitIndices.length+1 →
    C < 2*2^k →
    (¬∃ e : ℕ, k=e+4 ∧ A=21*2^e ∧ C=26*2^e) →
    ∃ D : ℕ, ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a+D

theorem main : H1 → H2 → H3 → OMA.R_mo_489584_R3.H1 := by
  intro force scaled other S pos grow uniq k A r t C pref first ha hr hb hA hC
    hac hct htr h8 h13 hw ht hc
  by_cases shape : ∃ e : ℕ, k=e+4 ∧ A=21*2^e ∧ C=26*2^e
  · obtain ⟨e, rfl, rfl, rfl⟩ := shape
    by_contra hg
    exact hg (scaled S e pos grow uniq pref first hA hC (force S e uniq pref first hA hC hg))
  · exact other S pos grow uniq k A r t C pref first ha hr hb hA hC hac hct htr h8 h13 hw ht hc shape

end OMA.R_mo_489584_R3_H1_R1
