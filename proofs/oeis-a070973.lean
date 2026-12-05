import OMAStatements.S_oeis_a070973
import Mathlib
-- Original disproof: @3e3dev, commit 87cdbe5964473d705fe9cb5ad7156e51e6a411bc.
-- Use Nat.nonempty_of_sInf_eq_succ and the least-index-zero simplification.

/-!
# A070973: the surjectivity conjunct fails at `n = 1`

With `a x = sInf {k | x ∣ 3 ^ k / 2 ^ k}`, the value `1` is never attained: if `a x = 1`
then the set is nonempty, so `x ∣ 3 ^ 1 / 2 ^ 1 = 1`, hence `x = 1`; but `k = 0` then lies
in the set, forcing `a 1 = 0`. (Indeed `floor((3/2)^0) = floor((3/2)^1) = 1`.)
-/

open OMA.S_oeis_a070973 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a070973.main) := by
  intro h
  obtain ⟨x, _, hax⟩ := h.2 1
  unfold OMA.S_oeis_a070973.a at hax
  have hmem := Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ hax)
  aesop
