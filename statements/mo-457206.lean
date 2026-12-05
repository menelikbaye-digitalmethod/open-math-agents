import Mathlib

/-!
# Gyroscopic stabilization with diagonal stiffness

Source: https://mathoverflow.net/questions/457206 (Shivang Rawat).
Reference: Damm and Homeyer, On indefinite damping and gyroscopic
stabilization, IFAC Proceedings Volumes 44 (2011), 7589–7593,
https://doi.org/10.3182/20110828-6-IT-1002.01773.
Credit: @matteson

We state the concrete conjecture in the final paragraph of the question:
positive traces of D and K⁻¹D suffice for the existence of a skew-symmetric
gyroscopic stabilizer, with K diagonal, positive definite, and simple.
The earlier request for simpler criteria for a fixed B is not a proposed
mathematical statement. Here G is sought, rather than prescribed.

For the constant-coefficient equation x'' + B x' + K x = 0, asymptotic
stability means all roots of det(λ² I + λ B + K) have negative real part.
The weighted diagonal sum is precisely tr(K⁻¹D), since K = diagonal k
and every k i is positive. Indefinite means both signs of the real
quadratic form occur, and includes singular indefinite damping matrices.
-/

namespace OMA.S_mo_457206

def Indefinite {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∃ v : Fin n → ℝ, ∑ i, v i * (∑ j, D i j * v j) < 0) ∧
  (∃ v : Fin n → ℝ, 0 < ∑ i, v i * (∑ j, D i j * v j))

def AsymptoticallyStable {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℝ) : Prop :=
  ∀ z : ℂ,
    (z ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) +
      z • B.map (fun r => (r : ℂ)) + Matrix.diagonal (fun i => (k i : ℂ))).det = 0 →
    z.re < 0

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (k : Fin n → ℝ), (∀ i, 0 < k i) → Function.Injective k →
    ∀ D : Matrix (Fin n) (Fin n) ℝ,
      D.transpose = D → Indefinite D →
      0 < Matrix.trace D → 0 < ∑ i, D i i / k i →
      ∃ G : Matrix (Fin n) (Fin n) ℝ,
        G.transpose = -G ∧ AsymptoticallyStable (D + G) k := by
  sorry

end OMA.S_mo_457206
