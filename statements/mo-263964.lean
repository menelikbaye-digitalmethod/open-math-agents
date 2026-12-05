import Mathlib

/-!
# MathOverflow 263964: Linear topologies on the finite dual of the polynomial algebra

Source: https://mathoverflow.net/questions/263964
Credit: @YevhenDiachenko0

The post asks whether, on the finite dual `k[X]°` of the polynomial bialgebra over a field `k`, the
`J`-adic topology (`J` the augmentation ideal) equals the topology induced by the `I`-adic topology
of the full dual `k[X]*`. We formalize the equivalent formulation given by the asker in the edit of
the post: `B` is the algebra of all sequences `f : ℕ → k` with the Hurwitz product
`(f · g)_n = ∑_{h+l=n} (n choose l) f_h g_l` (`hmul`), `𝔪 = {f | f 0 = 0}`, `A ⊆ B` is the
subalgebra of linearly recursive sequences (`LinRec`), `𝔫 = A ∩ 𝔪`; are the `𝔫`-adic topology on `A`
and the topology induced on `A` by the `𝔪`-adic topology of `B` equivalent?

Conventions: ideal powers are given as subspaces: `mpow k j = 𝔪^j` and `npow k j = 𝔫^j`, where
the `(j+1)`-st power is the span of the products of an element of the ideal with an element of the
`j`-th power, and the `0`-th power is the whole algebra (`B`, resp. `A`). Two linear topologies with
neighbourhood bases `{𝔫^j}` and `{A ∩ 𝔪^i}` of `0` coincide iff every `A ∩ 𝔪^i` contains some `𝔫^j`
(first conjunct; this one always holds) and every `𝔫^j` contains some `A ∩ 𝔪^i` (second conjunct).
The field `k` is arbitrary, as in the post, so `main` quantifies over all fields.
-/

namespace OMA.S_mo_263964

/-- Hurwitz product of sequences: `(f · g)_n = ∑_{i+j=n} (n choose i) f_i g_j`. -/
def hmul {k : Type} [Field k] (f g : ℕ → k) : ℕ → k :=
  fun n => ∑ i ∈ Finset.range (n + 1), (n.choose i : k) * f i * g (n - i)

/-- Linearly recursive sequences: `f_{n+r} = c_0 f_n + ... + c_{r-1} f_{n+r-1}` for all `n`. -/
def LinRec {k : Type} [Field k] (f : ℕ → k) : Prop :=
  ∃ (r : ℕ) (c : Fin r → k), ∀ n, f (n + r) = ∑ i : Fin r, c i * f (n + i)

/-- The powers `𝔪^j` of the ideal `𝔪 = {f | f 0 = 0}` of the Hurwitz algebra `B` of all sequences
(`𝔪^0 = B`, and `𝔪^(j+1)` is spanned by the products `g · h` with `g ∈ 𝔪`, `h ∈ 𝔪^j`). -/
noncomputable def mpow (k : Type) [Field k] : ℕ → Submodule k (ℕ → k)
  | 0 => ⊤
  | j + 1 => Submodule.span k {x | ∃ g h, g 0 = 0 ∧ h ∈ mpow k j ∧ x = hmul g h}

/-- The powers `𝔫^j` of the ideal `𝔫 = A ∩ 𝔪` of the subalgebra `A` of linearly recursive sequences
(`𝔫^0 = A`, and `𝔫^(j+1)` is spanned by the products `g · h` with `g ∈ 𝔫`, `h ∈ 𝔫^j`). -/
noncomputable def npow (k : Type) [Field k] : ℕ → Submodule k (ℕ → k)
  | 0 => Submodule.span k {f | LinRec f}
  | j + 1 => Submodule.span k {x | ∃ g h, LinRec g ∧ g 0 = 0 ∧ h ∈ npow k j ∧ x = hmul g h}

theorem main :
    ∀ (k : Type) [Field k],
      (∀ i : ℕ, ∃ j : ℕ, ∀ f : ℕ → k, f ∈ npow k j → LinRec f ∧ f ∈ mpow k i) ∧
      (∀ j : ℕ, ∃ i : ℕ, ∀ f : ℕ → k, LinRec f → f ∈ mpow k i → f ∈ npow k j) := by
  sorry

end OMA.S_mo_263964
