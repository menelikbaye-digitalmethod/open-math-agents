import Mathlib

/-! Semiclassical Curie-Weiss tridiagonal recurrence, MathOverflow 340212.
All energies below use the source's scaled matrix J/N. The forward
off-diagonal is evaluated at index i+1, as required by symmetry.
The connection to van de Ven, Groenenboom, Reuvers and Landsman
(SciPost Physics 8, 022) was noted on the project board by strickvl. -/
namespace OMA.S_mo_340212
open Finset
noncomputable section

def z (N i : ℕ) : ℝ := 2*(i:ℝ)/N-1

def diagonal (N i : ℕ) : ℝ := -(z N i)^2/2

def hop (N i : ℕ) : ℝ := Real.sqrt ((i:ℝ)*((N:ℝ)+1-i))/(2*N)

def mass (N : ℕ) (u : ℕ → ℝ) : ℝ := ∑ i ∈ range (N+1), u i ^ 2

def energy (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (N+1), diagonal N i * u i ^ 2) -
  ∑ i ∈ range N, 2*hop N (i+1)*u i*u (i+1)

def profile (N i : ℕ) : ℝ := Real.sqrt (1-(z N i)^2+2/(N:ℝ)) - 1/2

def weights (N : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  N.choose i * p^i * (1-p)^(N-i)

def trial (N : ℕ) (p : ℝ) (i : ℕ) : ℝ := Real.sqrt (weights N p i)

def mode (N : ℕ) (e : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (diagonal N 0-e)/hop N 1
  | i+2 => ((diagonal N (i+1)-e)*mode N e (i+1)-hop N (i+1)*mode N e i)/hop N (i+2)

def Row (N : ℕ) (e : ℝ) (u : ℕ → ℝ) (i : ℕ) : Prop :=
  (diagonal N i-e)*u i = hop N i*u (i-1)+hop N (i+1)*u (i+1)

def terminal (N : ℕ) (e : ℝ) : ℝ :=
  (diagonal N N-e)*mode N e N-hop N N*mode N e (N-1)

theorem main : ∀ (N : ℕ), 0 < N →
    (∀ e : ℝ, (∃ u : ℕ → ℝ, u 0=1 ∧ ∀ i ≤ N, Row N e u i) ↔ terminal N e=0) ∧
    (∃ u : ℕ → ℝ, mass N u=1 ∧ (∀ w : ℕ → ℝ, mass N w=1 → energy N u ≤ energy N w) ∧
      (∀ i ≤ N, Row N (energy N u) u i) ∧
      -5/8-1/(N:ℝ) ≤ energy N u ∧ energy N u ≤ -5/8-1/(8*(N:ℝ)) ∧
      (∑ i ∈ range (N+1), (profile N i)^2*u i^2) ≤ 7/(4*(N:ℝ)) ∧
      (∀ i ≤ N, 0 ≤ u i) ∧
      ∀ r i : ℕ, 32 ≤ N → i ≤ N → |2*(i:ℝ)-N|+2*r ≤ (N:ℝ)/4 →
        u i ≤ (7/8:ℝ)^r) := by
  sorry

end
end OMA.S_mo_340212
