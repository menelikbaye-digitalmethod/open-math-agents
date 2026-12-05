import OMAReductions.R_Singmaster_singmaster_R1
import Mathlib

/-! The analytic estimates and their arithmetic transfer to at most two
left-half representatives are independent proof obligations. Reflection
then covers the whole interior. -/

namespace OMA.R_Singmaster_singmaster_R1_H2_R1

open Real Filter Finset
open scoped Asymptotics

/-- Quantitative ordinary prime number theorem. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ (Chebyshev.psi - id) =O[atTop]
    fun x : ℝ => x * exp (-c * (log x) ^ ((1 : ℝ) / 10))

/-- Short high-frequency sums for a mixed reciprocal phase. -/
def H2 : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ a b : ℝ,
    |a| ≤ 2 * exp ((4 * log X) ^ ((59 : ℝ) / 40)) → |b| ≤ exp ((4 * log X) ^ ((59 : ℝ) / 40)) →
    ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ 1 + (4 * log X) ^ ((19 : ℝ) / 40) →
    X ^ ((1 : ℝ) / 5) ≤ |a| / X + |b| / X ^ j →
    ∀ u ∈ Set.Icc X (X + X / (log X) ^ 100),
      ‖∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ u),
        Complex.exp (2 * (π : ℂ) * Complex.I * ((a / n + b / (n : ℝ) ^ j : ℝ) : ℂ))‖ ≤ X / (log X) ^ 124

/-- Given the two analytic estimates, at most two representatives cover
the left half of every sufficiently large interior level. -/
def H3 : Prop :=
  (∃ c : ℝ, 0 < c ∧ (Chebyshev.psi - id) =O[atTop]
    fun x : ℝ => x * exp (-c * (log x) ^ ((1 : ℝ) / 10))) →
  (∀ᶠ X : ℝ in atTop, ∀ a b : ℝ,
    |a| ≤ 2 * exp ((4 * log X) ^ ((59 : ℝ) / 40)) → |b| ≤ exp ((4 * log X) ^ ((59 : ℝ) / 40)) →
    ∀ j : ℕ, 2 ≤ j → (j : ℝ) ≤ 1 + (4 * log X) ^ ((19 : ℝ) / 40) →
    X ^ ((1 : ℝ) / 5) ≤ |a| / X + |b| / X ^ j →
    ∀ u ∈ Set.Icc X (X + X / (log X) ^ 100),
      ‖∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ u),
        Complex.exp (2 * (π : ℂ) * Complex.I * ((a / n + b / (n : ℝ) ^ j : ℝ) : ℂ))‖ ≤ X / (log X) ^ 124) →
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 1 < t → ∃ A : Finset (ℕ × ℕ), A.card ≤ 2 ∧
    ∀ p ∈ Singmaster.solutions t, exp (log (p.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (p.2 : ℝ) → 2 * p.2 ≤ p.1 → p ∈ A

theorem main : H1 → H2 → H3 → OMA.R_Singmaster_singmaster_R1.H2 := by
  classical
  intro pnt sums transfer
  obtain ⟨T,large⟩ := transfer pnt sums
  let cutoff (n : ℕ) := exp (log (n:ℝ) ^ ((3:ℝ)/4))
  let S (t : ℕ) := {p : ℕ × ℕ | p ∈ Singmaster.solutions t ∧ cutoff p.1 ≤ (p.2:ℝ) ∧
    (p.2:ℝ) + cutoff p.1 ≤ (p.1:ℝ)}
  let small := (Finset.range T).sup fun t => (S t).ncard
  refine ⟨max 4 small, ?_⟩
  intro t ht
  change (S t).ncard ≤ _
  by_cases hT : T ≤ t
  · obtain ⟨A,hA,cover⟩ := large t hT ht
    let mirror (q : ℕ × ℕ) := (q.1, q.1 - q.2)
    have inside : S t ⊆ ↑(A ∪ A.image mirror) := by
      rintro ⟨n,k⟩ ⟨sol,lo,hi⟩
      change (n,k) ∈ A ∪ A.image mirror
      obtain ⟨hk, hkn, choose⟩ := sol
      by_cases left : 2*k ≤ n
      · exact mem_union_left _ (cover (n,k) ⟨hk,hkn,choose⟩ lo left)
      · apply mem_union_right
        apply mem_image.mpr
        refine ⟨(n,n-k), cover (n,n-k) ⟨by omega,by omega,(Nat.choose_symm hkn.le).trans choose⟩ ?_ (by dsimp; omega), ?_⟩
        · change cutoff n ≤ ((n-k:ℕ):ℝ)
          rw [Nat.cast_sub hkn.le]
          exact le_sub_iff_add_le.mpr (by simpa only [add_comm] using hi)
        · dsimp [mirror]; rw [Nat.sub_sub_self hkn.le]
    have bd := Set.ncard_le_ncard inside (A ∪ A.image mirror).finite_toSet
    rw [Set.ncard_coe_finset] at bd
    have union := Finset.card_union_le A (A.image mirror)
    have image := Finset.card_image_le (f:=mirror) (s:=A)
    exact (show (S t).ncard ≤ 4 by omega).trans (le_max_left _ _)
  · exact (Finset.le_sup (f:=fun u => (S u).ncard) (Finset.mem_range.mpr (lt_of_not_ge hT))).trans (le_max_right _ _)

end OMA.R_Singmaster_singmaster_R1_H2_R1
