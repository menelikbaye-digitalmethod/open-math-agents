import Mathlib

/-!
# Disjoint horizontal translates of a planar continuum

Let `K ⊆ ℝ × ℝ` be a compact connected subset of the plane, and let `r, s > 0`.
If `K` is disjoint from its horizontal translate `K + (r, 0)` and also disjoint from
`K + (s, 0)`, then `K` is disjoint from `K + (r + s, 0)`.

Source: https://mathoverflow.net/questions/330798
-/

namespace OMA.S_mo_330798

/--
If `K ⊆ ℝ × ℝ` is compact and connected, and `r, s > 0` satisfy that `K` is disjoint
from `K + (r, 0)` and from `K + (s, 0)`, then `K` is disjoint from `K + (r + s, 0)`.
-/
theorem main :
    ∀ (K : Set (ℝ × ℝ)) (r s : ℝ),
      IsCompact K → IsConnected K → 0 < r → 0 < s →
      Disjoint K ((fun p : ℝ × ℝ => (p.1 + r, p.2)) '' K) →
      Disjoint K ((fun p : ℝ × ℝ => (p.1 + s, p.2)) '' K) →
      Disjoint K ((fun p : ℝ × ℝ => (p.1 + (r + s), p.2)) '' K) := by
  sorry

end OMA.S_mo_330798
