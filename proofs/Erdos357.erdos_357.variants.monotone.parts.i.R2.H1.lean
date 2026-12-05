import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R2
import Mathlib

namespace A9E357M

open Filter Asymptotics

theorem key_bound (n k M : ℕ) (a : Fin k → ℤ) (hr : Set.range a ⊆ Set.Icc 1 (n : ℤ))
    (hm : Monotone a) (hd : Erdos357.HasDistinctSums a)
    (hN : n < M * k → ∀ a : Fin k → ℕ, Monotone a → (∀ i : Fin k, 1 ≤ a i ∧ a i ≤ n) →
      ∃ u₁ v₁ u₂ v₂ : Fin k, u₁ ≤ v₁ ∧ u₂ ≤ v₂ ∧ (u₁ ≠ u₂ ∨ v₁ ≠ v₂) ∧
        (∑ i ∈ Finset.Icc u₁ v₁, a i) = (∑ i ∈ Finset.Icc u₂ v₂, a i)) :
    M * k ≤ n := by
  by_contra hlt
  push_neg at hlt
  have hmem : ∀ i, a i ∈ Set.Icc (1 : ℤ) n := fun i => hr ⟨i, rfl⟩
  set a' : Fin k → ℕ := fun i => (a i).toNat with ha'def
  have ha' : ∀ i, (a' i : ℤ) = a i := fun i => Int.toNat_of_nonneg (by linarith [(hmem i).1])
  have hsm : Monotone a' := by
    intro i j hij
    have := hm hij
    have h1 := ha' i
    have h2 := ha' j
    omega
  have hb : ∀ i, 1 ≤ a' i ∧ a' i ≤ n := by
    intro i
    obtain ⟨h3a, h3b⟩ := hmem i
    have h4 := ha' i
    constructor <;> omega
  obtain ⟨u₁, v₁, u₂, v₂, h1, h2, hne, hsum⟩ := hN hlt a' hsm hb
  have hI : Finset.Icc u₁ v₁ = Finset.Icc u₂ v₂ := by
    apply hd
    · simp [Set.ordConnected_Icc]
    · simp [Set.ordConnected_Icc]
    · simp only
      have hz : ((∑ i ∈ Finset.Icc u₁ v₁, a' i : ℕ) : ℤ) =
          ((∑ i ∈ Finset.Icc u₂ v₂, a' i : ℕ) : ℤ) := by rw [hsum]
      push_cast at hz
      simpa [ha'] using hz
  have m1 : u₁ ∈ Finset.Icc u₂ v₂ := hI ▸ Finset.mem_Icc.mpr ⟨le_refl _, h1⟩
  have m2 : u₂ ∈ Finset.Icc u₁ v₁ := hI ▸ Finset.mem_Icc.mpr ⟨le_refl _, h2⟩
  have m3 : v₁ ∈ Finset.Icc u₂ v₂ := hI ▸ Finset.mem_Icc.mpr ⟨h1, le_refl _⟩
  have m4 : v₂ ∈ Finset.Icc u₁ v₁ := hI ▸ Finset.mem_Icc.mpr ⟨h2, le_refl _⟩
  rw [Finset.mem_Icc] at m1 m2 m3 m4
  rcases hne with h | h
  · exact h (le_antisymm m2.1 m1.1)
  · exact h (le_antisymm m3.2 m4.2)

theorem f_bound (n M : ℕ)
    (hN : ∀ k : ℕ, n < M * k → ∀ a : Fin k → ℕ, Monotone a → (∀ i : Fin k, 1 ≤ a i ∧ a i ≤ n) →
      ∃ u₁ v₁ u₂ v₂ : Fin k, u₁ ≤ v₁ ∧ u₂ ≤ v₂ ∧ (u₁ ≠ u₂ ∨ v₁ ≠ v₂) ∧
        (∑ i ∈ Finset.Icc u₁ v₁, a i) = (∑ i ∈ Finset.Icc u₂ v₂, a i)) (hM : 1 ≤ M) :
    M * Erdos357.h n ≤ n := by
  have : Erdos357.h n ≤ n / M := by
    unfold Erdos357.h
    apply csSup_le'
    rintro k ⟨a, hr, hm, hd⟩
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact key_bound n k M a hr hm hd (hN k)
  calc M * Erdos357.h n ≤ M * (n / M) := Nat.mul_le_mul_left _ this
    _ ≤ n := Nat.mul_div_le n M

theorem solution :
    (∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k : ℕ, n < M * k →
    ∀ a : Fin k → ℕ, Monotone a → (∀ i : Fin k, 1 ≤ a i ∧ a i ≤ n) →
      ∃ u₁ v₁ u₂ v₂ : Fin k, u₁ ≤ v₁ ∧ u₂ ≤ v₂ ∧ (u₁ ≠ u₂ ∨ v₁ ≠ v₂) ∧
        (∑ i ∈ Finset.Icc u₁ v₁, a i) = (∑ i ∈ Finset.Icc u₂ v₂, a i)) →
  Asymptotics.IsLittleO Filter.atTop (fun n ↦ (Erdos357.h n : ℝ)) (fun n ↦ (n : ℝ)) := by
  intro hyp
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set M : ℕ := ⌈1 / c⌉₊ + 1 with hMdef
  have hM : 1 ≤ M := by omega
  have hMc : 1 / c < (M : ℝ) := by
    rw [hMdef]; push_cast
    linarith [Nat.le_ceil (1 / c)]
  have hMpos : (0 : ℝ) < M := by positivity
  have hcM : 1 ≤ c * M := by
    rw [div_lt_iff₀ hc] at hMc
    linarith
  obtain ⟨N₀, hN⟩ := hyp M hM
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hb := f_bound n M (hN n hn) hM
  have hb' : (M : ℝ) * (Erdos357.h n : ℝ) ≤ n := by exact_mod_cast hb
  rw [Real.norm_natCast, Real.norm_natCast]
  have hf0 : (0 : ℝ) ≤ Erdos357.h n := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

end A9E357M

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R2.H1 := A9E357M.solution
