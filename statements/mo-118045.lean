import Mathlib
/-! # Chow–Künneth motivic decomposition for dummies
https://mathoverflow.net/questions/118045

The low-road explanation in terms of probes: for any motive T, a map from T into X is exactly a tuple of maps into the projector pieces. In the idempotent completion, maps into (X,p) are the maps fixed by postcomposition with p. Under realization the tuple just records the ordinary homogeneous components. The ring R models endocorrespondences (composition as multiplication, diagonal as 1); M models maps from an arbitrary probe, with the postcomposition action (equivalently use the integral correspondence ring for additive actions).
-/
namespace OMA.S_mo_118045
open scoped BigOperators

theorem main : ∀ {ι R M : Type} [Fintype ι] [Ring R] [AddCommGroup M] [Module R M]
    (p : ι → R) (idem : ∀ i, p i * p i = p i)
    (orth : ∀ i j, i ≠ j → p i * p j = 0) (diag : ∑ i, p i = 1),
    ∃ e : M ≃ (∀ i, {x : M // p i • x = x}),
      (∀ x i, (e x i).val = p i • x) ∧
      (∀ v, e.symm v = ∑ i, (v i).val) ∧
      (∀ (H : ι → Type) [∀ j, AddCommGroup (H j)] (cl : M →+ ∀ j, H j),
        (∀ i x j, (i = j → cl (p i • x) j = cl x j) ∧ (i ≠ j → cl (p i • x) j = 0)) →
        ∀ i (v : {x : M // p i • x = x}) j, i ≠ j → cl v.val j = 0) := by sorry
end OMA.S_mo_118045
