import Mathlib

/-!
# Spinor generators from Clifford matrices represent so(n, m) for every signature

Source: https://mathoverflow.net/questions/102180

Question (MathOverflow 102180, 2012, titled `Representation theory of (anti)self-dual tensors`).
Let `S^{μν}` be a basis of the Lie algebra of `SO(n, m)`, with
`[S^{μν}, S^{λρ}] = i (g^{μρ} S^{νλ} + g^{νλ} S^{μρ} - g^{μλ} S^{νρ} - g^{νρ} S^{μλ})`,
where `g = diag(-1, ..., -1 (m times), 1, ..., 1 (n times))`. The first bullet of the post says:
at least for `m = 1` (Lorentz case), if one can find matrices `Γ^μ` satisfying the corresponding
Clifford algebra (printed as `[Γ^μ, Γ^ν] = 2 g^{μν}`), then a representation of the `SO(n, 1)` Lie
algebra is given by `S^{μν} = (i/4) [Γ^μ, Γ^ν]`. It then asks: `Does the above construction work for
arbitrary m, especially m = 0, 2` and what is the global understanding for why this should work?

`main` is the affirmative answer to the yes/no part: for EVERY `m` and `n`, every matrix size `d`
and every family of complex `d × d` matrices `Γ^μ` (`μ` ranging over the `m + n` indices) that
satisfies the Clifford relations for `g`, the matrices `S^{μν} = (i/4) [Γ^μ, Γ^ν]` are antisymmetric
in `μ ν` (as the generators of `so(n, m)` are) and satisfy the displayed bracket relations for all
values of the four indices. Nothing is assumed about the signature `(n, m)`.

Conventions and reading choices.
* Clifford relation. The source prints a commutator, `[Γ^μ, Γ^ν] = 2 g^{μν}`. That literal reading
  cannot hold (for `μ = ν` it says `0 = 2 g^{μμ}` with `g^{μμ} = ±1`, so it is unsatisfiable in every
  nonzero algebra), and the post itself calls the relation the Clifford algebra, whose defining
  relation is the ANTICOMMUTATOR `Γ^μ Γ^ν + Γ^ν Γ^μ = 2 g^{μν} · 1`. This is what is formalized
  (`CliffordRel`); the right-hand side is `2 g^{μν}` times the identity matrix.
* `[A, B] = A B - B A` is the matrix commutator (Mathlib's Lie bracket of an associative ring).
  `i` is the imaginary unit `Complex.I`; all matrices are complex, since `S` involves `i`.
* The index set is `Fin (m + n)`, 0-based. `g` is the diagonal matrix with `m` entries `-1`
  (indices `μ < m`) followed by `n` entries `+1`, exactly as in the source. For this diagonal `±1`
  matrix the inverse metric equals the metric, so `g^{μν}` is `metric m n μ ν`.
* The source's `λ` is called `κ` here (`λ` is a Lean keyword). Upper indices are written as function
  arguments; there is no distinction between upper and lower indices.
* `d` is arbitrary (any matrix size, including the degenerate sizes where the hypothesis is
  trivially satisfied); no hypothesis such as irreducibility or minimal size is added.
* Scope. Only the first, precise yes/no question of the post is formalized. The other requests
  ask for explanations rather than for a claim and are not formalized: the global understanding
  of why the construction works; the `m ≠ 1` generalization of the spinorial representations
  (second bullet); and the post's main question (third bullet) on how the spinor construction
  gives the self-dual and anti-self-dual parts `F_{alpha beta}`, `Fbar_{alphadot betadot}` of a
  2-form `F_{mu nu}` and their `(1,0)` and `(0,1)` meaning, which depends on index conventions
  that the post does not fix.
-/

namespace OMA.S_mo_102180

/-- The metric `g = diag(-1, ..., -1, 1, ..., 1)` with `m` entries `-1` followed by `n` entries `1`,
indexed by `Fin (m + n)`: the diagonal entry at the 0-based index `μ` is `-1` if `μ < m` and `1`
otherwise. -/
noncomputable def metric (m n : ℕ) : Matrix (Fin (m + n)) (Fin (m + n)) ℂ :=
  Matrix.diagonal fun μ => if (μ : ℕ) < m then -1 else 1

/-- The Clifford relations for a family `Γ^μ` of `d × d` complex matrices and the metric `g`:
`Γ^μ Γ^ν + Γ^ν Γ^μ = 2 g^{μν} · 1` for all `μ, ν`. -/
def CliffordRel {m n d : ℕ} (Γ : Fin (m + n) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ μ ν, Γ μ * Γ ν + Γ ν * Γ μ = (2 * metric m n μ ν) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- The spinor generators `S^{μν} = (i/4) [Γ^μ, Γ^ν]`, with `[A, B] = A B - B A`. -/
noncomputable def spin {m n d : ℕ} (Γ : Fin (m + n) → Matrix (Fin d) (Fin d) ℂ)
    (μ ν : Fin (m + n)) : Matrix (Fin d) (Fin d) ℂ :=
  (Complex.I / 4) • ⁅Γ μ, Γ ν⁆

/-- For every `m`, `n`, matrix size `d` and every family of matrices `Γ^μ` satisfying the Clifford
relations for `g`, the matrices `S^{μν} = (i/4) [Γ^μ, Γ^ν]` are antisymmetric in `μ ν` and satisfy
`[S^{μν}, S^{κρ}] = i (g^{μρ} S^{νκ} + g^{νκ} S^{μρ} - g^{μκ} S^{νρ} - g^{νρ} S^{μκ})` for all
`μ ν κ ρ`; that is, they represent the Lie algebra of `SO(n, m)` as given in the question. -/
theorem main :
    ∀ (m n d : ℕ) (Γ : Fin (m + n) → Matrix (Fin d) (Fin d) ℂ),
      CliffordRel Γ →
      (∀ μ ν, spin Γ ν μ = -spin Γ μ ν) ∧
      (∀ μ ν κ ρ,
        ⁅spin Γ μ ν, spin Γ κ ρ⁆ =
          Complex.I • (metric m n μ ρ • spin Γ ν κ + metric m n ν κ • spin Γ μ ρ
            - metric m n μ κ • spin Γ ν ρ - metric m n ν ρ • spin Γ μ κ)) := by
  sorry

end OMA.S_mo_102180
