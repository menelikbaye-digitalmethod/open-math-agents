import Mathlib

/-!
# The cardinality condition and a binary de Bruijn torus

Source: https://mathoverflow.net/questions/10752
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We formalize the exact-once case of the subarray-multiplicity conditions.
A cyclic rectangular array over q symbols with every h by w block occurring
once has area q^(h*w). We also verify a four by four array with every binary
two by two block occurring once, including blocks that wrap around the boundary.
-/

namespace OMA.S_mo_10752

def window {r c h w q : ℕ} (a : ZMod r → ZMod c → Fin q)
    (pos : ZMod r × ZMod c) : Fin h → Fin w → Fin q :=
  fun i j => a (pos.1 + i.val) (pos.2 + j.val)

theorem main :
    (∃ a : ZMod 4 → ZMod 4 → Fin 2, Function.Bijective (window (h := 2) (w := 2) a)) ∧
    (∀ (r c h w q : ℕ) [NeZero r] [NeZero c] (a : ZMod r → ZMod c → Fin q),
      Function.Bijective (window (h := h) (w := w) a) → r*c = q^(h*w)) := by
  sorry

end OMA.S_mo_10752