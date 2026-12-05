import Mathlib

/-!
# An elementary geometric inequality of spinorial origin

Source: https://mathoverflow.net/questions/449548
Credit: @LordMike

'Let there be given $\psi_a \in S^3 \subset \mathbb{C}^2$ and $v_a \in S^2 \subset \mathbb{R}^3$ for
$a = 1, \ldots, 4$, which are assumed to satisfy the following relations:
$$ \psi_a \psi_a^* = \frac{1}{2}\left(\mathbf{1} + \sum_{i=1}^3 v_{ai} \sigma_i\right) $$ [...] Define
$$ \langle \psi_1 \odot \psi_3, \psi_2 \odot \psi_4 \rangle = \langle \psi_1, \psi_2 \rangle
\langle \psi_3, \psi_4 \rangle + \langle \psi_1, \psi_4 \rangle \langle \psi_3, \psi_2 \rangle, $$
where $\langle ., . \rangle$ is the standard hermitian inner product on $\mathbb{C}^2$, assumed to be
complex antilinear in the first argument and complex linear in the second argument [...] A
calculation shows that
$$ 4 | \langle \psi_1 \odot \psi_3, \psi_2 \odot \psi_4 \rangle |^2 = 2 (1 + (v_1, v_2))(1 + (v_3, v_4))
+ 2 (1 + (v_1, v_4))(1 + (v_2, v_3)) - (1 - (v_1, v_3))(1 - (v_2, v_4)), $$
where $(., .)$ denotes the Euclidean inner product in $\mathbb{R}^3$. In particular, we have that the
RHS is non-negative, for any $4$ points $v_a \in S^2$ [...] I think the main question I am interested
in though is how to characterize the $v$'s for which the RHS vanishes (starting with the case I wrote
down). [...] Edit 2: it turns out one can prove non-negativity of the RHS for the special case above
using [...] a squared version of Ptolemy's inequality, [...] It is also possible to characterize the
equality case using the equality case of Ptolemy's inequality and the equality case of the elementary
formula in 3. I am still interested in higher degree cases though [...]'

Reading used here. Indices are shifted to `0..3`. `f` is the right-hand side for four unit vectors
`v a` of `EuclideanSpace ℝ (Fin 3)`. The statement has three parts.
* The displayed identity: if `ψ a ∈ ℂ²` satisfies `ψ_a ψ_a^* = (1 + v_a · σ) / 2` (written out
  entrywise with the Pauli matrices `σ₁ = !![0, 1; 1, 0]`, `σ₂ = !![0, -i; i, 0]`,
  `σ₃ = !![1, 0; 0, -1]`), then `4 |⟨ψ₀,ψ₁⟩⟨ψ₂,ψ₃⟩ + ⟨ψ₀,ψ₃⟩⟨ψ₂,ψ₁⟩|² = f`, where `⟨ , ⟩` is
  antilinear in the first argument (Mathlib's convention, and the source's).
* `0 ≤ f` for all four points of the unit sphere.
* The zero set: `f = 0` exactly when the four points `v₀, -v₁, v₂, -v₃` of the sphere satisfy
  `|v₀+v₁| |v₂+v₃| = |v₀+v₃| |v₁+v₂|` and `|v₀-v₂| |v₁-v₃| = 2 |v₀+v₁| |v₂+v₃|`; that is, equality
  holds in Ptolemy's inequality for the quadruple `v₀, -v₁, v₂, -v₃` and the two products of
  opposite sides are equal. These are the equality cases named in the source's Edit 2. When the
  four points are distinct this says they form a harmonic quadruple (cross-ratio `-1`) on a circle
  of the sphere; the only other zeros are those where three of the four points coincide.

Narrowing: only the degree-four case written down in the source is stated. In Edit 2 the asker
says that for this case non-negativity follows from a squared Ptolemy inequality and that the
equality case can be characterized, but gives no explicit characterization; the third part states
one. The source's remaining interest, the analogous expressions for six or more points, has no
precise formulation there (the right-hand sides are not written down) and is not formalized.
-/

namespace OMA.S_mo_449548

open scoped InnerProductSpace ComplexConjugate

theorem main : ∀ v : Fin 4 → EuclideanSpace ℝ (Fin 3), (∀ a, ‖v a‖ = 1) →
    ∀ f : ℝ, f = 2 * (1 + ⟪v 0, v 1⟫_ℝ) * (1 + ⟪v 2, v 3⟫_ℝ) + 2 * (1 + ⟪v 0, v 3⟫_ℝ) * (1 + ⟪v 1, v 2⟫_ℝ)
        - (1 - ⟪v 0, v 2⟫_ℝ) * (1 - ⟪v 1, v 3⟫_ℝ) →
    (∀ ψ : Fin 4 → EuclideanSpace ℂ (Fin 2),
      (∀ a, (Matrix.of fun i j => ψ a i * conj (ψ a j)) = (1 / 2 : ℂ) •
        !![(1 + v a 2 : ℂ), v a 0 - v a 1 * Complex.I; v a 0 + v a 1 * Complex.I, 1 - v a 2]) →
      4 * ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 = f) ∧
    0 ≤ f ∧
    (f = 0 ↔ ‖v 0 + v 1‖ * ‖v 2 + v 3‖ = ‖v 0 + v 3‖ * ‖v 1 + v 2‖ ∧
      ‖v 0 - v 2‖ * ‖v 1 - v 3‖ = 2 * (‖v 0 + v 1‖ * ‖v 2 + v 3‖)) := by
  sorry

end OMA.S_mo_449548
