import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Non-uniform Ray-Chaudhuri-Wilson (generalized Fisher's inequality)

Source: https://mathoverflow.net/questions/258440
Credit: @yhay81

The question defines a `t`-design on `v` points with block size `k` and index `λ`: a
collection `𝓑` of subsets of a `v`-element set `V` such that (a) every block has `k` elements
and (b) every `t`-element subset `T` of `V` lies in exactly `λ` blocks. It asks for lower bounds
on `b = |𝓑|` when (a) is dropped. A comment says: "We have `λ C(v, t) = b C(k, t)` by counting
pairs `T ⊂ B`, `|T| = t`, `B ∈ 𝓑`".

Stated here: that identity, for a finite type `V` with `v` elements and a finite family `𝓑`
of subsets of `V` with properties (a) and (b).

Not stated here: the question itself (lower bounds on `b` for non-uniform block sizes) and the
Ray-Chaudhuri-Wilson inequality quoted in it.
-/

namespace OMA.S_mo_258440

/-- Double counting in a `t`-design: `λ C(v, t) = b C(k, t)`. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (𝓑 : Finset (Finset V)) (t k l : ℕ),
      (∀ B ∈ 𝓑, B.card = k) →
      (∀ T : Finset V, T.card = t → (𝓑.filter (fun B => T ⊆ B)).card = l) →
        l * (Fintype.card V).choose t = 𝓑.card * k.choose t := by
  sorry

end OMA.S_mo_258440
