import Mathlib

/-!
# The Borel class of a subset of $\mathbb Z^\omega$

Source: https://mathoverflow.net/questions/365160
Credit: @lucataco

The question (asked by D.S. Lipham). Define `F(t) = ln(t + 1)` for `t ≥ 0`. For each sequence of
integers `s = s_0 s_1 s_2 ... ∈ ℤ^ω` define `t*_s = sup_{n ≥ 0} F^n(|s_n|)`, where `F^n` is the
`n`-fold composition of `F`. Let `σ` be the shift mapping on `ℤ^ω`, so
`σ(s_0 s_1 s_2 ...) = s_1 s_2 s_3 ...`, and let `σ^k` be the `k`-fold composition of `σ`. Is the set
`𝕊 := {s ∈ ℤ^ω : t*_{σ^k(s)} → ∞ as k → ∞}` an `F_σδ`-subset of `ℤ^ω`? Here `ℤ` has the discrete
topology and `ℤ^ω` the product topology.

Status on the page: answered, and the answer is No. Ville Salo (answer 365515, the only answer, not
accepted) shows that every `Σ^0_3` subset of the Cantor space reduces continuously to `𝕊`, so `𝕊`
is not `F_σδ`. The asker also added an edit to the question saying that a later paper of his (the
space from complex dynamics that motivated the question is not an Erdős space factor) implies that
`𝕊` is not `F_σδ`. So the negative answer is not new.

What `main` states: the affirmative answer to the question as asked, namely that `𝕊` is an `F_σδ`
subset of `ℤ^ω`. Since the true answer is No, the proof file contains a disproof of `main`. That
disproof does not follow the reduction in the answer on the page; it is a direct Baire category
argument, explained at the top of the proof file.

Encoding.
* `ℤ^ω` is the type `ℕ → ℤ` with Mathlib's product topology; the topology of `ℤ` is discrete.
* `F t = Real.log (t + 1)`. It is defined for every real `t`, but it is only ever applied to
  numbers `≥ 0` (absolute values of integers and their iterates under `F`), as in the question.
* `tStar s` is `t*_s`: the supremum over `n : ℕ` (so `n ≥ 0`, and `F^[0]` is the identity) of
  `F^[n] |s n|`, taken in the extended reals `EReal`, so that it is `⊤ = +∞` when the numbers
  `F^n(|s_n|)` are unbounded.
* `shift` is `σ` and `shift^[k]` is `σ^k`.
* `SS` is `𝕊`: the set of `s` for which `k ↦ tStar (shift^[k] s)` tends to `⊤` in `EReal`. With this
  reading a sequence for which all `t*_{σ^k(s)}` equal `+∞` belongs to `𝕊`. The question does not
  say what happens in that case; the disproof only uses sequences for which every `t*_{σ^k(s)}` is
  finite, so it does not depend on this choice.
* `F_σδ` means a countable intersection of countable unions of closed sets. `main` asks for closed
  sets `C n m` (`n m : ℕ`) with `SS = ⋂ n, ⋃ m, C n m`. Finite or empty unions and intersections
  are covered, because the family may repeat sets and both `∅` and the whole space are closed.

Not stated here: nothing of the question itself is left out (it is a single yes/no question). The
motivation (Erdős space factors in complex dynamics) and the further remarks in the comments and in
the answer (for instance that `𝕊` is not `G_δσ` either) are not part of `main`.
-/

namespace OMA.S_mo_365160

open Filter Topology

/-- `F t = ln (t + 1)`. -/
noncomputable def F (t : ℝ) : ℝ := Real.log (t + 1)

/-- `t*_s = sup_{n ≥ 0} F^n (|s_n|)`, a supremum taken in the extended reals. -/
noncomputable def tStar (s : ℕ → ℤ) : EReal :=
  ⨆ n : ℕ, ((F^[n] ((|s n| : ℤ) : ℝ) : ℝ) : EReal)

/-- The shift `σ (s_0 s_1 s_2 ...) = s_1 s_2 s_3 ...`. -/
def shift (s : ℕ → ℤ) : ℕ → ℤ := fun n => s (n + 1)

/-- The set `𝕊` of the question: the sequences `s` with `t*_{σ^k s} → ∞` as `k → ∞`. -/
def SS : Set (ℕ → ℤ) :=
  {s | Tendsto (fun k : ℕ => tStar (shift^[k] s)) atTop (𝓝 ⊤)}

theorem main : ∃ C : ℕ → ℕ → Set (ℕ → ℤ),
    (∀ n m, IsClosed (C n m)) ∧ SS = ⋂ n, ⋃ m, C n m := by
  sorry

end OMA.S_mo_365160
