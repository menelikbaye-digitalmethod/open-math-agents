import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R4.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R3.H1.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2

open Finset
open scoped Classical

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let edge := fun p r : ℕ => r ∣ p^n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2*n.factorization p
    4 ≤ S.card → ∀ p ∈ R, (R.filter (edge p)).card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let edge := fun p r : ℕ => r ∣ p^n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2*n.factorization p
    4 ≤ S.card → ∀ (X : Finset ℕ) (f : ℕ → ℕ), X ⊆ R →
      Set.InjOn f (X : Set ℕ) → (∀ p ∈ X, f p ∈ R ∧ edge p (f p)) → X.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.H2 := by
  classical
  rintro ⟨D, hD⟩ ⟨M, hM⟩
  refine ⟨M * D, ?_⟩
  intro n hn S R₀ four
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let edge := fun p r : ℕ => r ∣ p^n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2*n.factorization p
  let T := R.filter (fun r => ∃ p ∈ R, edge p r)
  have src (r : ℕ) (hr : r ∈ T) : ∃ p ∈ R, edge p r := (mem_filter.mp hr).2
  choose! g hg he using src
  let X := T.image g
  have rep (p : ℕ) (hp : p ∈ X) : ∃ r ∈ T, g r = p := mem_image.mp hp
  choose! f hf hgf using rep
  have sub : X ⊆ R := by
    intro p hp
    simpa [hgf p hp] using hg (f p) (hf p hp)
  have inj : Set.InjOn f (X : Set ℕ) := by
    intro p hp q hq eq
    exact (hgf p hp).symm.trans ((congrArg g eq).trans (hgf q hq))
  have size := hM n hn four X f sub inj (by
    intro p hp
    exact ⟨(mem_filter.mp (hf p hp)).1, by simpa only [hgf p hp] using he (f p) (hf p hp)⟩)
  have fiber (p : ℕ) (hp : p ∈ X) : (T.filter (fun r => g r = p)).card ≤ D := by
    apply le_trans _ (hD n hn four p (sub hp))
    apply card_le_card
    intro r hr
    obtain ⟨ht, eq⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, eq ▸ he r ht⟩
  change T.card ≤ M * D
  calc
    T.card = ∑ p ∈ X, (T.filter (fun r => g r = p)).card := card_eq_sum_card_image g T
    _ ≤ ∑ _p ∈ X, D := sum_le_sum fiber
    _ = X.card * D := by simp
    _ ≤ M * D := Nat.mul_le_mul_right D size

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2
