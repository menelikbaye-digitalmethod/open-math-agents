import OMAStatements.S_oeis_a282290

/-!
Split the conjecture at 200 and separate the tail by residue modulo 4.
In residue 1, every squarefree witness uses a shift of residue other than 1.
-- Credit: @gblacher2
-/

namespace OMA.R_oeis_a282290_R1

open OMA.S_oeis_a282290

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 200 → 8 < n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n % 4 ≠ 1 → 0 < a n

def H3 : Prop :=
  ∀ n : ℕ, 200 < n → n % 4 = 1 →
    ∃ u : ℕ, u ≤ n ∧ u % 4 ≠ 1 ∧ IsProperPrimePow u ∧ IsSquarefreeGtOne (n - u)

/-- For residue 1 modulo 4, a shift of residue 1 would leave a multiple of 4. -/
theorem pos_iff_admissible_shift {n : ℕ} (hn : n % 4 = 1) :
    0 < a n ↔
      ∃ u : ℕ, u ≤ n ∧ u % 4 ≠ 1 ∧ IsProperPrimePow u ∧ IsSquarefreeGtOne (n - u) := by
  unfold a
  rw [Finset.card_pos]
  constructor
  · rintro ⟨u, hu⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨hbound, hpow, hsq⟩ := hu
    have hle : u ≤ n := by omega
    refine ⟨u, hle, ?_, hpow, hsq⟩
    intro hmod
    have hdvd : 4 ∣ n - u := Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq.2 2 Nat.prime_two) hdvd
  · rintro ⟨u, hle, _, hpow, hsq⟩
    refine ⟨u, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpow, hsq⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282290.main := by
  intro h1 h2 h3 n hn
  by_cases hsmall : n ≤ 200
  · exact h1 n hsmall hn
  have hlarge : 200 < n := by omega
  by_cases hres : n % 4 = 1
  · exact (pos_iff_admissible_shift hres).mpr (h3 n hlarge hres)
  · exact h2 n hlarge hres

end OMA.R_oeis_a282290_R1
