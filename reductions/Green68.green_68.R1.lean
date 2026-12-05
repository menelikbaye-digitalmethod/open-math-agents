import FormalConjectures.GreensOpenProblems.«68»

-- Reduction Green68.green_68.R1 of Ben Green's Open Problem 68
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Green 68: only arcs below Voloch's size matter

`green_68` asks that every arc `A` in `F_p^2` (a set meeting each line in at most 2 points) have
all but `ε p` of its points on one nonzero curve of degree at most 3, for every large prime `p`.

* `H1` is Voloch's theorem (J. Geom. 38 (1990), 198-200; Ball and Lavrauw, Theorem 52), the
  sibling row `Green68.green_68.variants.voloch`, word for word: for odd `p`, an arc with more than
  `(44 / 45) p + 8 / 9` points lies on a nonzero conic. It has a merged proof
  (`proofs/Green68.green_68.variants.voloch.lean`, PR 48646 by @Genbox, assembling the reduction
  `voloch.R1` of @marcusbuffett, PR 5579, with steps by @mattdorman, PR 20777, and @marcusbuffett,
  PR 6061).
* `H2` is the open core: `green_68` for arcs with at most `(44 / 45) p + 8 / 9` points. This is
  the regime of the question; for larger arcs a conic already contains every point.

`main` takes `p₀` from `H2` (at least 3, so `p` is odd), and for a large arc uses the conic from
`H1`, which has degree at most `2 ≤ 3` and no point of `A` off it.
-/

namespace OMA.R_Green68_green_68_R1

open Green68

/-- Voloch's theorem: an arc of more than `(44 / 45) p + 8 / 9` points of `F_p^2`, `p` odd,
lies on a nonzero conic. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
      (44 : ℝ) / 45 * p + 8 / 9 < A.card →
        ∃ F : MvPolynomial (Fin 2) (ZMod p),
          F ≠ 0 ∧ F.totalDegree ≤ 2 ∧ ∀ a ∈ A, MvPolynomial.eval a F = 0

/-- Open core: `green_68` for arcs of at most `(44 / 45) p + 8 / 9` points. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
      (A.card : ℝ) ≤ (44 : ℝ) / 45 * p + 8 / 9 →
        ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
          (numOffCurve F A : ℝ) ≤ ε * p

theorem main : H1 → H2 → type_of% @Green68.green_68 := by
  intro h1 h2 ε hε
  obtain ⟨p₀, hp₀⟩ := h2 ε hε
  refine ⟨max p₀ 3, fun p _ hp A hA => ?_⟩
  by_cases hc : (A.card : ℝ) ≤ (44 : ℝ) / 45 * p + 8 / 9
  · exact hp₀ p (le_trans (le_max_left _ _) hp) A hA hc
  · have hp2 : p ≠ 2 := by
      have : 3 ≤ p := le_trans (le_max_right _ _) hp
      omega
    obtain ⟨F, hF, hd, hv⟩ := h1 p hp2 A hA (lt_of_not_ge hc)
    refine ⟨F, hF, le_trans hd (by norm_num), ?_⟩
    rw [(numOffCurve_eq_zero_iff F A).mpr hv]
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    simp only [Nat.cast_zero]
    positivity

end OMA.R_Green68_green_68_R1
