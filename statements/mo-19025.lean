import Mathlib

/-!
# Homotopy equivalences and cores

Source: https://mathoverflow.net/questions/19025
Credit: @pankajarm

What is stated: question 3 has a negative answer. There are locally compact Hausdorff spaces
`M`, `M'` and continuous maps `f : M → M'`, `g : M' → M` that are mutually inverse homotopy
equivalences (`g ∘ f` is homotopic to the identity of `M` and `f ∘ g` to the identity of `M'`),
such that the data `(f, g, M, M')` is not finitely-cored (there are no `N`, `N'` with `g ∘ f`
the identity on `C^N(M) = (g ∘ f)^N (M)` and `f ∘ g` the identity on `C^N'(M') = (f ∘ g)^N' (M')`),
and such that `C_∞(M) = ⋂_{n ≥ 1} (g ∘ f)^n (M)` is not homeomorphic to
`C_∞(M') = ⋂_{n ≥ 1} (f ∘ g)^n (M')`.
Reading choices: `C^n(M)` is the range of the `n`-th iterate of `g ∘ f`, and `C_∞` is the
intersection over `n ≥ 1` (written `n + 1` with `n : ℕ`), carrying the subspace topology;
homotopy is `ContinuousMap.Homotopic`; not homeomorphic means there is no `Homeomorph`.
Asks left out: questions 1 and 2 (which data are finitely-cored, and when a homotopy equivalence
can be deformed to a finitely-cored one), and the follow-up asking for conditions under which
the two cores are homeomorphic.
How it is settled: refuted by the example `M = ℝ`, `M' = [0, ∞)`, `f x = |x|`,
`g y = y cos (π y)`; both composites are surjective, so the cores are `ℝ` and `[0, ∞)`,
which are not homeomorphic. Details in the proof file.
-/

namespace OMA.S_mo_19025

theorem main : ∃ (M M' : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace M')
    (_ : LocallyCompactSpace M) (_ : LocallyCompactSpace M') (_ : T2Space M) (_ : T2Space M')
    (f : C(M, M')) (g : C(M', M)),
    (g.comp f).Homotopic (ContinuousMap.id M) ∧
    (f.comp g).Homotopic (ContinuousMap.id M') ∧
    (¬ ∃ N N' : ℕ, (∀ x ∈ Set.range ((⇑g ∘ ⇑f)^[N]), g (f x) = x) ∧
      (∀ y ∈ Set.range ((⇑f ∘ ⇑g)^[N']), f (g y) = y)) ∧
    ¬ Nonempty (↥(⋂ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n + 1])) ≃ₜ
      ↥(⋂ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n + 1]))) := by sorry

end OMA.S_mo_19025
