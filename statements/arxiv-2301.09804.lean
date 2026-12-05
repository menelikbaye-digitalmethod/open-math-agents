import Mathlib

/-!
# Asymptotic properties of tensor powers in symmetric tensor categories

Source: https://arxiv.org/abs/2301.09804
-- Credit: @max-otc

Let `G` be a group and `V` a finite dimensional representation of `G` over an algebraically
closed field `k` of characteristic `p > 0`. Let `d_n(V)` be the number of indecomposable
summands of `V^{⊗n}` of nonzero dimension mod `p`. The limit `δ(V) = lim d_n(V)^{1/n}` exists
(and is `≥ 1` iff `V` has an indecomposable summand of nonzero dimension mod `p`), and
`c(V) = liminf d_n(V) / δ(V)^n ∈ [0,1]`. The source shows that in this case `c(V) > 0` and
`log (c(V)⁻¹) = O(δ(V)²)`, and conjectures that in fact `log (c(V)⁻¹) = O(δ(V))`.

Claim formalized (the conjecture): for every prime `p` there is a constant `C` such that for
every algebraically closed field `k` of characteristic `p`, every group `G` and every finite
dimensional representation `V` of `G` over `k` having an indecomposable summand of nonzero
dimension mod `p`, one has `c(V) > 0` and `log (c(V)⁻¹) ≤ C * δ(V)`.

Conventions: `d_n` is computed from a decomposition of `V^{⊗n}` (the `n`-fold
`PiTensorProduct`, with `G` acting diagonally) into `G`-invariant indecomposable subspaces,
counting those whose `k`-dimension is not divisible by `p`. By Krull–Schmidt this count does not
depend on the decomposition, so `d` takes the `sSup` of the (singleton) set of achievable counts.
`δ` is `limUnder atTop` of `d_n ^ (1/n)`, and `c` is `Filter.liminf` of `d_n / δ ^ n`.
`G` and `k` range over `Type` (only the image of `G` in `GL(V)` matters).
-/

namespace OMA.S_arxiv_2301_09804

open Filter

/-- The diagonal action of `g : G` on `V^{⊗n}`. -/
noncomputable def tpowAct {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) (g : G) :
    PiTensorProduct k (fun _ : Fin n => V) →ₗ[k] PiTensorProduct k (fun _ : Fin n => V) :=
  PiTensorProduct.map (fun _ : Fin n => ρ g)

/-- A subspace of `V^{⊗n}` is `G`-invariant. -/
def IsInvSub {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ)
    (W : Submodule k (PiTensorProduct k (fun _ : Fin n => V))) : Prop :=
  ∀ g : G, ∀ w ∈ W, tpowAct ρ n g w ∈ W

/-- A `G`-invariant subspace of `V^{⊗n}` is indecomposable: nonzero and not a direct sum of
two nonzero invariant subspaces. -/
def IsIndecSub {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ)
    (W : Submodule k (PiTensorProduct k (fun _ : Fin n => V))) : Prop :=
  IsInvSub ρ n W ∧ W ≠ ⊥ ∧
    ∀ A B : Submodule k (PiTensorProduct k (fun _ : Fin n => V)),
      IsInvSub ρ n A → IsInvSub ρ n B → A ⊔ B = W → Disjoint A B → A = ⊥ ∨ B = ⊥

/-- `d_n(V)`: the number of indecomposable summands of `V^{⊗n}` of dimension not divisible
by `p`. -/
noncomputable def d {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (p n : ℕ) : ℕ :=
  sSup {x : ℕ | ∃ (m : ℕ) (W : Fin m → Submodule k (PiTensorProduct k (fun _ : Fin n => V))),
    (∀ i, IsIndecSub ρ n (W i)) ∧ DirectSum.IsInternal W ∧
      x = Nat.card {i : Fin m // ¬ p ∣ Module.finrank k (W i)}}

/-- `δ(V) = lim d_n(V)^{1/n}`. -/
noncomputable def delta {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (p : ℕ) : ℝ :=
  limUnder atTop (fun n : ℕ => ((d ρ p n : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)))

/-- `c(V) = liminf d_n(V) / δ(V)^n`. -/
noncomputable def cconst {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (p : ℕ) : ℝ :=
  liminf (fun n : ℕ => ((d ρ p n : ℕ) : ℝ) / (delta ρ p) ^ n) atTop

theorem main : ∀ p : ℕ, p.Prime → ∃ C : ℝ,
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
      (G : Type) [Group G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V),
      1 ≤ d ρ p 1 →
        0 < cconst ρ p ∧ Real.log ((cconst ρ p)⁻¹) ≤ C * delta ρ p := by
  sorry

end OMA.S_arxiv_2301_09804
