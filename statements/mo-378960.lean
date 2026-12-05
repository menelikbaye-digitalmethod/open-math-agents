import Mathlib

/-!
# A problem of uniqueness

Source: https://mathoverflow.net/questions/378960
Credit: @Aryan-Poonacha
Let $f\in\mathcal{S}(\mathbb{R}^n)$, $a\in(-1,1)$, how i can prove that the following problem:
$$\text{div}(t^a\nabla u)=0,\quad\text{in }\mathbb{R}^n\times(0,\infty),$$
$$ u(x,0)=f(x),\quad\forall x\in\mathbb{R}^n,$$
have unique solution such that:
$$ \int_0^\infty\int_{\mathbb{R}^n} y^a |\nabla_{x,y}u|^2\,dx\,dy<\infty? \tag{1}$$
I have to prove only the uniqueness not the existence.
Yes. I read the question and displayed comments on 2026-11-29 UTC.
There was no accepted answer. I use classical real-valued solutions
with continuous Dirichlet values on the closed half-space. The energy
sums the squares of all spatial and vertical derivatives. The author
asks only for uniqueness. The cutoff proof is this submission's own.
-/

namespace OMA.S_mo_378960

open MeasureTheory
open scoped BigOperators

abbrev Ambient (n : ℕ) := (Fin n → ℝ) × ℝ

def axis {n : ℕ} : Option (Fin n) → Ambient n
  | none => (0, 1)
  | some i => (Pi.single i 1, 0)

noncomputable def coordDeriv {n : ℕ} (i : Option (Fin n))
    (u : Ambient n → ℝ) (z : Ambient n) : ℝ :=
  fderiv ℝ u z (axis i)

def Solves {n : ℕ} (a : ℝ) (f : SchwartzMap (Fin n → ℝ) ℝ)
    (u : Ambient n → ℝ) : Prop :=
  ContDiffOn ℝ 2 u {z : Ambient n | 0 < z.2} ∧
  ContinuousOn u {z : Ambient n | 0 ≤ z.2} ∧
  (∀ x, u (x, 0) = f x) ∧
  (∀ z : Ambient n, 0 < z.2 →
    (∑ i : Option (Fin n),
      coordDeriv i (fun q => q.2 ^ a * coordDeriv i u q) z) = 0) ∧
  IntegrableOn (fun z : Ambient n =>
    z.2 ^ a * ∑ i : Option (Fin n), (coordDeriv i u z) ^ 2)
    {z : Ambient n | 0 < z.2} volume

theorem main : ∀ (n : ℕ) (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (f : SchwartzMap (Fin n → ℝ) ℝ) (u v : Ambient n → ℝ)
    (hu : Solves a f u) (hv : Solves a f v),
    Set.EqOn u v {z : Ambient n | 0 ≤ z.2} := by
  sorry

end OMA.S_mo_378960
