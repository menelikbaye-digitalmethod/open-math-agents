import Mathlib

/-!
# MathOverflow 104837: Regarding a proof in Bourbaki's Topological Vector Spaces

Source: https://mathoverflow.net/questions/104837
Credit: @YevhenDiachenko0

The post formulates the last part of a proposition as follows. `K` is the real or complex field,
`X` a compact Hausdorff space, `D` a dense subset of `X`, `A` a nonempty set of continuous
`K`-valued functions on `X`, and `Ā` the closure of `A` in the product space `K^X`. Statements:
(a) `sup_{f ∈ A} |f(x)| < ∞` for each `x ∈ X`; (b) for each sequence `(f_m)` in `A` and each
sequence `(x_n)` in `D`, if the iterated limits `δ = lim_m lim_n f_m(x_n)` and
`γ = lim_n lim_m f_m(x_n)` exist, then `δ = γ`; (c) every `u ∈ Ā` is continuous. The post says
`(a) and (b) imply (c)` and asks about one step of the proof for `u ∈ Ā`: `Since u(X) is a compact
subset in K ...  Why this is true? (Actually one only needs the set {u(x_m)} to be bounded in K,
but still I don't know a proof)`.

`main` is that step in its weakest form: under (a) and (b), every `u ∈ Ā` is bounded on `X`.
Since a continuous function on the compact space `X` is bounded, `main` follows from (c), so a
refutation of `main` also refutes `(a) and (b) imply (c)` as formulated in the post, and the
compactness of `u(X)`.

Conventions: `K` is any `RCLike` field; the closure is taken in `X → K` with the product topology;
in (b) the sequences are arbitrary sequences `ℕ → X → K` in `A` and `ℕ → X` in `D`, and the
existence of the iterated limits is expressed by the inner limits `L m`, `R n` (for every index)
and the outer limits `δ`, `γ`, all in `K`.
-/

namespace OMA.S_mo_104837

open Filter Topology

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (D : Set X) (A : Set (X → 𝕜)), Dense D → A.Nonempty →
    (∀ f ∈ A, Continuous f) →
    (∀ x : X, ∃ C : ℝ, ∀ f ∈ A, ‖f x‖ ≤ C) →
    (∀ (f : ℕ → X → 𝕜) (x : ℕ → X), (∀ m, f m ∈ A) → (∀ n, x n ∈ D) →
      ∀ (L R : ℕ → 𝕜) (δ γ : 𝕜),
        (∀ m, Tendsto (fun n => f m (x n)) atTop (𝓝 (L m))) → Tendsto L atTop (𝓝 δ) →
        (∀ n, Tendsto (fun m => f m (x n)) atTop (𝓝 (R n))) → Tendsto R atTop (𝓝 γ) →
        δ = γ) →
    ∀ u ∈ closure A, ∃ C : ℝ, ∀ x : X, ‖u x‖ ≤ C := by
  sorry

end OMA.S_mo_104837
