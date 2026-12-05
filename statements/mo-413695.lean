import Mathlib

/-!
# Weak convergence in L²(0, T; L²(Ω)) versus a.e. pointwise weak convergence

Source: https://mathoverflow.net/questions/413695

If `u_n ⇀ u` weakly in `L²(0, T; L²(Ω))`, where `Ω` is a bounded open subset of `ℝⁿ`,
must there exist a subsequence `(u_{n_k})` such that `u_{n_k}(t) ⇀ u(t)` weakly in
`L²(Ω)` for almost every `t ∈ [0, T]`?

Conventions:
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with `1 ≤ n` (real scalars), and `Ω` is an open,
  bounded, nonempty subset equipped with restricted Lebesgue measure `volume.restrict Ω`.
* `L²(Ω)` is `MeasureTheory.Lp ℝ 2 (volume.restrict Ω)`, and `L²(0, T; L²(Ω))` is the
  Bochner space `MeasureTheory.Lp (SpaceL2 Ω) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))` for
  `0 < T` (whose almost-everywhere relation agrees with `[0, T]`, since `{0, T}` has
  Lebesgue measure zero).
* Weak convergence in a normed space `H` is convergence in `WeakSpace ℝ H` via
  `toWeakSpace ℝ H`.
* The source asks a yes/no question; `main` states the affirmative answer, and a disproof
  would answer no.
-/

namespace OMA.S_mo_413695

open MeasureTheory Filter Topology

/-- The spatial space `L²(Ω)` for `Ω ⊆ ℝⁿ`. -/
noncomputable abbrev SpaceL2 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Type :=
  Lp ℝ 2 (volume.restrict Ω)

/-- The Bochner space `L²(0, T; L²(Ω))`. -/
noncomputable abbrev TimeSpaceL2 {n : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Type :=
  Lp (SpaceL2 Ω) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))

/-- Affirmative answer to MathOverflow 413695: if `uₙ ⇀ u` weakly in `L²(0, T; L²(Ω))`
for a bounded open nonempty `Ω ⊆ ℝⁿ` and `T > 0`, then some subsequence `u_{φ k}(t)`
converges weakly in `L²(Ω)` to `u(t)` for a.e. `t ∈ (0, T)`. -/
theorem main :
    ∀ (n : ℕ) (_ : 1 ≤ n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (_ : IsOpen Ω) (_ : Bornology.IsBounded Ω) (_ : Ω.Nonempty)
      (T : ℝ) (_ : 0 < T)
      (u : ℕ → TimeSpaceL2 T Ω) (u_lim : TimeSpaceL2 T Ω),
      Tendsto (fun k => toWeakSpace ℝ (TimeSpaceL2 T Ω) (u k)) atTop
        (𝓝 (toWeakSpace ℝ (TimeSpaceL2 T Ω) u_lim)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
          Tendsto (fun k => toWeakSpace ℝ (SpaceL2 Ω) ((u (φ k) : ℝ → SpaceL2 Ω) t)) atTop
            (𝓝 (toWeakSpace ℝ (SpaceL2 Ω) ((u_lim : ℝ → SpaceL2 Ω) t))) := by
  sorry

end OMA.S_mo_413695
