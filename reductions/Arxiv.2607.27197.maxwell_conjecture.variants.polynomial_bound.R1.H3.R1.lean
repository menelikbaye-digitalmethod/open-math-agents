import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1

/-!
# Transfer the full-span count to configurations without balanced equilibria

At a balanced equilibrium the signed inverse-cube weights sum to zero.
The first step varies one additional charge and preserves a finite sample.
The second step asks for an upper bound only on configurations where division
by the sum of the weights is valid at every equilibrium.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R1
open Arxiv.«2607.27197»

/-- Insert a charge to avoid balance at every equilibrium while retaining a
given finite count of nondegenerate equilibria. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    ∀ k : ℕ, k ≤ (nondegenerateEquilibria q a).encard →
      ∃ (t : ℝ) (b : EuclideanSpace ℝ (Fin 3)),
        0 < t ∧ b ∉ Set.range a ∧
        (∀ x ∈ equilibria (Fin.cons t q) (Fin.cons b a),
          ∑ j, (Fin.cons t q : Fin (n + 1) → ℝ) j / ‖x - (Fin.cons b a : Fin (n+1) → EuclideanSpace ℝ (Fin 3)) j‖ ^ 3 ≠ 0) ∧
        k ≤ (nondegenerateEquilibria (Fin.cons t q) (Fin.cons b a)).encard

/-- Bound the nondegenerate equilibria in full span when every equilibrium
has a well-defined signed barycenter. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → affineSpan ℝ (Set.range a) = ⊤ →
    (∀ x ∈ equilibria q a, ∑ j, q j / ‖x - a j‖ ^ 3 ≠ 0) →
    (nondegenerateEquilibria q a).encard ≤ (C * n ^ d : ℕ)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1.H3 := by
  intro hinsert hbound
  obtain ⟨C, d, hC⟩ := hbound
  refine ⟨C * 2 ^ d, d, ?_⟩
  intro n hn q a ha hq hnd hspan
  by_contra! hlarge
  let B := C * 2 ^ d * n ^ d
  have hsample : ((B + 1 : ℕ) : ℕ∞) ≤ (equilibria q a).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  have hsub : equilibria q a ⊆ nondegenerateEquilibria q a :=
    fun x hx => ⟨hx, hnd x hx⟩
  obtain ⟨t, b, ht, hb, hunbalanced, hk⟩ :=
    hinsert n hn q a ha hq (B+1) (hsample.trans (Set.encard_mono hsub))
  have hp : ∀ j, (Fin.cons t q : Fin (n+1) → ℝ) j ≠ 0 := Fin.forall_fin_succ.mpr ⟨ht.ne', hq⟩
  have hspan' : affineSpan ℝ (Set.range (Fin.cons b a)) = ⊤ := by
    apply top_unique
    rw [← hspan, Fin.range_cons]
    exact affineSpan_mono ℝ (Set.subset_insert _ _)
  have hsmall := hk.trans (hC (n+1) (by omega) _ _ (Fin.cons_injective_of_injective hb ha) hp
    hspan' hunbalanced)
  have harith : C * (n+1) ^ d ≤ B := calc
    C * (n+1) ^ d ≤ C * (2*n) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
    _ = B := by simp only [B, mul_pow, mul_assoc]
  have hfalse : B+1 ≤ B := (by exact_mod_cast hsmall : B+1 ≤ C * (n+1)^d) |>.trans harith
  exact (Nat.not_succ_le_self B) hfalse

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H3_R1
