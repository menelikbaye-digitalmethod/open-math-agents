import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R1

open Filter Real

/-- Quantitative cyclic Ramsey bound on the circle of circumference twice N.
A nonzero residue is enough: the transfer coloring distinguishes its two halves. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 3 = 0 → ∀ᶠ N : ℕ in atTop,
    ∀ (U : Finset ℕ) (g : ℕ → ℕ), (U.card : ℝ) ≤ 8 * (log N) ^ 3 →
      (∀ x < 2 * N, g x ∈ U) →
      ∃ b s : ℕ, 0 < s ∧ s < 2 * N ∧
        ∀ j < k, g ((b + j * s) % (2 * N)) = g (b % (2 * N))

/-- Lift an interval coloring to the doubled circle using a half indicator.
In a monochromatic run all representatives lie in one half, so consecutive
signed differences are equal. Reverse a descending run before projecting. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ (T : Finset ℕ) (f : ℕ → ℕ),
    (∀ x ∈ Finset.Icc 1 N, f x ∈ T) →
    ∃ (U : Finset ℕ) (g : ℕ → ℕ), U.card ≤ 2 * T.card ∧
      (∀ x < 2 * N, g x ∈ U) ∧
      ∀ k b s : ℕ, 2 ≤ k → 0 < s → s < 2 * N →
        (∀ j < k, g ((b + j * s) % (2 * N)) = g (b % (2 * N))) →
        ∃ a d c : ℕ, 0 < d ∧ ∀ j < k,
          a + j * d ∈ Finset.Icc 1 N ∧ f (a + j * d) = c

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1.H1 := by
  intro cyclic lift k hk hmod
  filter_upwards [cyclic k hk hmod, eventually_gt_atTop (0 : ℕ)] with N hcyc hN
  intro T f hcard hf
  obtain ⟨U, g, hsize, hcolors, htransfer⟩ := lift N hN T f hf
  have hreal : (U.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hsize
  obtain ⟨b, s, hs, hsN, hrun⟩ := hcyc U g (by linarith) hcolors
  exact htransfer k b s (by omega) hs hsN hrun

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R1_H1_R1
