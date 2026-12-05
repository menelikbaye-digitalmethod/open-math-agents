import Mathlib

/-!
# Least number of hyperplanes covering a finite vector space with trivial intersection

Source: https://mathoverflow.net/questions/482071

The question ("Dual of blocking sets in finite geometry"): let `V` be an `n`-dimensional
vector space over the finite field with `q` elements, and let `W₁, …, Wₘ` be hyperplanes of
`V` with `V = W₁ ∪ ⋯ ∪ Wₘ` and `0 = W₁ ∩ ⋯ ∩ Wₘ`. The asker wants a lower bound for `m` in
terms of `n` and `q`, and notes that for `n = 2` one has `m = q + 1`.

`main` states the sharp answer: the least such `m` is exactly `n + q - 1`. Its `lowerBounds`
part is the requested lower bound `m ≥ n + q - 1` for every such family, and the membership
part shows this bound cannot be improved (it is attained). For `n = 2` it gives `q + 1`, the
asker's example. (An answer on the source page cites Lemma 2.3 and Remark 2.4 of Lee, Popiel,
Verret, *Derangements in permutation groups with two orbits*, arXiv:2506.11396.)

Conventions:
* `F` is an arbitrary finite field and `q = Fintype.card F` (so every prime power `q` occurs);
  `V` is an arbitrary finite-dimensional `F`-vector space with `n = Module.finrank F V`.
* A hyperplane of `V` is a subspace of dimension `n - 1` (equivalently, the kernel of a
  nonzero linear functional).
* A family `W₁, …, Wₘ` is a map `W : Fin m → Submodule F V`; repetitions are allowed. This does
  not change the minimum: deleting a repeated hyperplane keeps both conditions.
* The union condition is `⋃ i, (W i : Set V) = Set.univ` and the intersection condition is
  `⨅ i, W i = ⊥`.
* We assume `n ≥ 2`. Mathematically this is the only case in which such a family exists: for
  `n = 1` the only hyperplane is `{0}`, which does not cover `V`, and for `n = 0` the space `V`
  has no hyperplanes at all. Formally, the hypothesis also excludes `n = 0`, where the natural
  number `n - 1` would truncate to `0`.
-/

namespace OMA.S_mo_482071

universe u v

theorem main : ∀ (F : Type u) (V : Type v) [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (n q : ℕ), Module.finrank F V = n → Fintype.card F = q → 2 ≤ n →
    IsLeast {m : ℕ | ∃ W : Fin m → Submodule F V,
        (∀ i, Module.finrank F (W i) = n - 1) ∧
        (⋃ i, (W i : Set V)) = Set.univ ∧
        (⨅ i, W i) = ⊥}
      (n + q - 1) := by
  sorry

end OMA.S_mo_482071
