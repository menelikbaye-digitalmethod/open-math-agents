import OMAStatements.S_oeis_a399659

/-!
Reduction of the A399659 recurrence conjecture via the Jacobi continued
fraction of Barnabei, Castronuovo and Silimbani, Corollary 8.19. The N-th
finite section works backwards from a zero terminal inverse. A zero of
the analytic denominator counts only where the numerator is nonzero.

Prior work on A399659: Sourabh Kumar Soni documented the non-D-finiteness
result and the pole argument on 27 November 2026, before this reduction.
His Lean development treats the explicit fraction and derives the counting
result assuming the enumeration identity. This file's contribution is the
board-specific implication from the three hypotheses below.
https://github.com/sourabhsoni0104/4321/blob/a03da5b54d38c905902f63907993c35ea2491119/formal/README.md
-/

open Filter
open scoped Topology BigOperators

namespace OMA.R_oeis_a399659_R1

/-- Identify the local limit of the concrete finite fractions with the
generating function of the permutations counted by the board. -/
def H1 : Prop :=
  let C : ℕ → ℂ → ℂ := fun N s =>
    (1 - s^4) * (List.range N).foldr (fun j tail =>
      let diag := if j = 0 then 1 - s^2 - s
                  else (1 - s^2)^2 - s^(2*j+1)*(1+s^2)
      (diag - (s^(2*j+3))^2 * tail)⁻¹) 0
  ∀ᶠ s : ℂ in 𝓝 0, ∃ v : ℂ,
    HasSum (fun n : ℕ => (OMA.S_oeis_a399659.a n : ℂ) * (s / (1+s^2))^n) v ∧
    Tendsto (fun N => C N s) atTop (𝓝 v)

/-- The explicit fraction has a meromorphic continuation on the disk with
infinitely many genuine poles. Fredholm determinants of the normalized
Jacobi matrix and its first minor give the denominator and numerator. -/
def H2 : Prop :=
  let C : ℕ → ℂ → ℂ := fun N s =>
    (1 - s^4) * (List.range N).foldr (fun j tail =>
      let diag := if j = 0 then 1 - s^2 - s
                  else (1 - s^2)^2 - s^(2*j+1)*(1+s^2)
      (diag - (s^(2*j+3))^2 * tail)⁻¹) 0
  ∃ A B : ℂ → ℂ,
    AnalyticOnNhd ℂ A {s : ℂ | ‖s‖ < 1} ∧
    AnalyticOnNhd ℂ B {s : ℂ | ‖s‖ < 1} ∧ B 0 ≠ 0 ∧
    (∀ᶠ s : ℂ in 𝓝 0, Tendsto (fun N => C N s) atTop (𝓝 (A s / B s))) ∧
    Set.Infinite {s : ℂ | ‖s‖ < 1 ∧ B s = 0 ∧ A s ≠ 0}

/-- A polynomial-coefficient recurrence permits only finitely many poles
of any meromorphic continuation under this rational change of variable. -/
def H3 : Prop :=
  ∀ (b : ℕ → ℕ) (d : ℕ) (P : Fin (d + 1) → Polynomial ℤ),
    (∃ i, P i ≠ 0) →
    (∀ n : ℕ, ∑ i : Fin (d+1), (P i).eval (n : ℤ) * (b (n+i) : ℤ) = 0) →
    ∀ A B : ℂ → ℂ,
      AnalyticOnNhd ℂ A {s : ℂ | ‖s‖ < 1} →
      AnalyticOnNhd ℂ B {s : ℂ | ‖s‖ < 1} → B 0 ≠ 0 →
      (∀ᶠ s : ℂ in 𝓝 0,
        HasSum (fun n : ℕ => (b n : ℂ) * (s / (1+s^2))^n) (A s / B s)) →
      Set.Finite {s : ℂ | ‖s‖ < 1 ∧ B s = 0 ∧ A s ≠ 0}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a399659.main := by
  intro h₁ h₂ h₃ recurrence
  obtain ⟨d, P, hP, hrec⟩ := recurrence
  obtain ⟨A, B, ha, hb, hb0, hlimit, hinfinite⟩ := h₂
  apply hinfinite
  apply h₃ OMA.S_oeis_a399659.a d P hP hrec A B ha hb hb0
  unfold H1 at h₁
  dsimp only at h₁
  filter_upwards [h₁, hlimit] with s hs hl
  obtain ⟨v, hsum, hv⟩ := hs
  have heq : v = A s / B s := tendsto_nhds_unique hv hl
  exact heq ▸ hsum

end OMA.R_oeis_a399659_R1
