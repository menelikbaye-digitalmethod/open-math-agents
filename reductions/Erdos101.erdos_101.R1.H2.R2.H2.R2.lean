import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2

/-!
# Reduction of off-curve four-point line incidence via irreducible component factorization

We split `OMA.R_Erdos101_erdos_101_R1_H2_R2.H2` into:
1. `H1`: Irreducible factorization cover of any nonzero bivariate polynomial `F` of degree
   `4 ≤ deg F ≤ d` into at most `d` irreducible divisors `G ∈ C` (`1 ≤ deg G ≤ d`) whose zero
   sets cover `{F = 0}`.
2. `H2`: Incidence bound for four-point lines not contained in any irreducible component
   `G ∈ C` of a degree-bounded irreducible cover of `S`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical Finset

/-- Every nonzero polynomial `F ∈ ℝ[X, Y]` with `4 ≤ totalDegree F ≤ d` admits a finite set `C`
of at most `d` irreducible divisors of positive degree `≤ d` whose zero loci cover `{F = 0}`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d ∧
      (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d ∧ G ∣ F) ∧
      (∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0)

/-- Quadratic incidence bound for four-point lines avoiding every irreducible curve component
in a bounded-size cover `C` of `S`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
        (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d) →
        (∀ p ∈ S, ∃ G ∈ C, eval (fun i => p i) G = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ G ∈ C, ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) G ≠ 0) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2.H2 := by
  intro h1 h2 d ε hε
  obtain ⟨N, hBound⟩ := h2 d ε hε
  refine ⟨N, ?_⟩
  intro n hn S hS hcap F hFne hdeg4 hdegd hvan A hA
  obtain ⟨C, hCcard, hCprop, hCcov⟩ := h1 d F hFne hdeg4 hdegd
  refine hBound n hn S hS hcap C hCcard (fun G hG => ?_) (fun p hp => hCcov p (hvan p hp)) A ?_
  · obtain ⟨hirr, h1d, hd, _⟩ := hCprop G hG
    exact ⟨hirr, h1d, hd⟩
  · intro L hL
    obtain ⟨hL4, p, hpL, hpF⟩ := hA L hL
    refine ⟨hL4, fun G hG => ⟨p, hpL, ?_⟩⟩
    obtain ⟨Q, hFQ⟩ := (hCprop G hG).2.2.2
    intro hpG
    apply hpF
    rw [hFQ, map_mul, hpG, zero_mul]

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2
