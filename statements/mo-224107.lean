import Mathlib

/-!
# Zero-one links
A link for m >= 1 is a zero-one word w = d_0 d_1 ... d_k with d_0 = 0 and k = 2^m - 1
such that the words w_0 = 0^(m-1) d_0, w_1 = w_0 d_1, ..., w_k = w_{k-1} d_k include as
subwords every zero-one word of length m. Since each w_j is a prefix of w_k, this is the
same as: every zero-one word of length m is a contiguous subword of 0^(m-1) w.

This file formalizes only finite special cases: the two links for m = 3 given in
the question (01011100 and 01110100) are links, and the number of links is 1, 1, 2
for m = 1, 2, 3. The general counting and production questions are not formalized.

Source: https://mathoverflow.net/questions/224107

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_224107

/-- `w` (a word of length `2^m`, as a function on `Fin (2^m)`) is a link for `m`:
it starts with `0` (`false`) and every zero-one word of length `m` occurs as a
contiguous subword of `0^(m-1) w`. -/
def IsLink (m : ℕ) (w : Fin (2 ^ m) → Bool) : Prop :=
  (∀ h : 0 < 2 ^ m, w ⟨0, h⟩ = false) ∧
  ∀ v : Fin m → Bool,
    List.ofFn v <:+: (List.replicate (m - 1) false ++ List.ofFn w)

instance (m : ℕ) (w : Fin (2 ^ m) → Bool) : Decidable (IsLink m w) := by
  unfold IsLink; infer_instance

theorem main :
    IsLink 3 (fun i => ([false, true, false, true, true, true, false, false] : List Bool).getD i false) ∧
    IsLink 3 (fun i => ([false, true, true, true, false, true, false, false] : List Bool).getD i false) ∧
    Fintype.card {w : Fin (2 ^ 1) → Bool // IsLink 1 w} = 1 ∧
    Fintype.card {w : Fin (2 ^ 2) → Bool // IsLink 2 w} = 1 ∧
    Fintype.card {w : Fin (2 ^ 3) → Bool // IsLink 3 w} = 2 := by sorry

end OMA.S_mo_224107
