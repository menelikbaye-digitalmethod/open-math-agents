import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2

/-!
# Counting equilibria with a lower bound on the smallest field derivative

Write r for the nearest source distance and A for the sum of the unsigned
field magnitudes at an equilibrium. The dimensionless margin is r times
the least singular value of the field derivative divided by A. It is
unchanged by rescaling all lengths or all strengths. H1 counts points with
margin at least 2^(-L) on a single prescribed configuration. H2 asks whether
a polynomial fraction of any finite lower bound can be realized with
polynomial L, allowing a different configuration with the same source count.

## Argument for the count in H1

Let δ = 2^(-L). For the kernel h(v) = v/‖v‖³ its second derivative has norm
at most 24/‖v‖⁴. On the ball of radius r/4 around a selected root x this
gives ‖D²F‖ ≤ 80 A/r². Thus for 0 < ‖b‖ ≤ δr/80 the Taylor remainder in
F(x+b) is at most half the lower bound δ A ‖b‖/r for ‖DF(x)b‖.
In particular the balls of radii δr/160 around all selected roots are
disjoint (use the exclusion radius at the center with larger r). On each
boundary the field has nonzero degree and norm at least 3δ² A/640.

Choose any nearest site i for x, write d_j for the distance between sites
i and j, and freeze the subset where d_j ≤ r. There are at most n choices
of this subset per i since it is a prefix in distance order containing i.
At a point y in the ball use the moving scale u = ‖y-a_i‖ for that subset
and the fixed scale d_j for the other terms. With either scale s the number
z = ‖y-a_j‖²/s² belongs to [1/8,12]. For near sites this follows from
3r/4 ≤ ‖y-a_j‖ ≤ 9r/4 and 3r/4 ≤ u ≤ 5r/4. For far sites use
‖x-a_j‖ ≥ max(r,d_j-r) ≥ d_j/2 and the smaller ball radius δr/160.

Truncate the binomial series of z^(-3/2) in 1-z/12 at degree M = 4096(L+1).
Its relative error is at most 192² exp(-(M+1)/192) ≤ δ²/1000. Indeed the
kth binomial coefficient (3/2)_k/k! is at most k+1, and 1-z/12 ≤ 95/96.
Summing the tail after extracting (95/96)^((M+1)/2) gives the stated bound.
Replacing each inverse cube by s^(-3) times this polynomial perturbs the
field by at most (16/9)δ² A/1000 throughout the ball. Consequently each
ball retains its nonzero boundary degree.

Multiply the approximate field by u^(2M+3). The three resulting components
are polynomials in (y,u) of degrees at most 4M+4. They are common to all
balls with the same i and frozen subset. On the graph u=‖y-a_i‖ away
from a_i, translate these components by one sufficiently small regular
value. Such values exist by Sard's theorem. Finiteness of the selected
sample permits preserving the boundary degree of every ball together.
Each ball gives a simple real root of the three translated equations
and u²=‖y-a_i‖²: the derivative of the latter equation in u is 2u ≠ 0,
and the derivative on the graph is invertible. Each such root is isolated
over the complex numbers. The affine Bézout bound on isolated roots gives
2(4M+4)³ per choice of chart, even in the presence of other components.
Summing the at most n² charts proves H1 with an absolute constant.

The argument above is a mathematical derivation. The kernel-checked
theorem below is the implication from H1 and H2 to the parent.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1
open Arxiv.«2607.27197»

/-- A single sign choice admits a bound quadratic in the source count and
cubic in the number of bits of inverse conditioning. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → ∀ (L : ℕ) (T : Finset (EuclideanSpace ℝ (Fin 3))),
    (∀ x ∈ T, x ∈ equilibria q a) →
    (∀ x ∈ T, let F := fun y : EuclideanSpace ℝ (Fin 3) =>
        ∑ j, (q j / ‖y - a j‖ ^ 3) • (y - a j)
      let A := ∑ j, |q j| / ‖x - a j‖ ^ 2
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
        A * ‖v‖ ≤ (2 : ℝ) ^ L * ‖x - a j‖ * ‖fderiv ℝ F x v‖) →
    T.card ≤ C * n^2 * (L+1)^3

/-- Realize a polynomial fraction of any finite equilibrium count with a
polynomial number of bits of inverse conditioning. -/
def H2 : Prop :=
  ∃ B d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (p : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective b → (∀ j, p j ≠ 0) →
    (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) →
    affineSpan ℝ (Set.range b) = ⊤ → ∀ k : ℕ, k ≤ (equilibria p b).encard →
    ∃ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) (T : Finset (EuclideanSpace ℝ (Fin 3))),
      Function.Injective a ∧ (∀ j, q j ≠ 0) ∧ (∀ x ∈ T, x ∈ equilibria q a) ∧
      (∀ x ∈ T, let F := fun y : EuclideanSpace ℝ (Fin 3) =>
          ∑ j, (q j / ‖y - a j‖ ^ 3) • (y - a j)
        let A := ∑ j, |q j| / ‖x - a j‖ ^ 2
        ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
          A * ‖v‖ ≤ (2 : ℝ) ^ (B*n^d) * ‖x - a j‖ * ‖fderiv ℝ F x v‖) ∧
      k ≤ (B*n^d)*T.card

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2.H2 := by
  rintro ⟨C, hcount⟩ ⟨B, d, htransfer⟩
  refine ⟨C*(B+1)^4, 2+4*d, ?_⟩
  intro n hn p b hb hp hm hspan
  let M := C*(B+1)^4*n^(2+4*d)
  by_contra! hlarge
  have hk : ((M+1 : ℕ) : ℕ∞) ≤ (equilibria p b).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨q, a, T, ha, hq, hT, hgood, hsize⟩ := htransfer n hn p b hb hp hm hspan (M+1) hk
  have hc := hcount n hn q a ha hq (B*n^d) T hT hgood
  have hg : B*n^d+1 ≤ (B+1)*n^d := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.succ_le_of_lt (pow_pos hn d)) _
  have h := calc
    M+1 ≤ (B*n^d)*T.card := hsize
    _ ≤ ((B+1)*n^d)*(C*n^2*(((B+1)*n^d)^3)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ B))
        (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg 3)))
    _ = M := by simp only [M, pow_add, pow_mul, mul_pow]; ring
  exact (Nat.not_succ_le_self M) h

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1
