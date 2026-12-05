import Mathlib

namespace OMA.S_oeis_a198256

/-!
# OEIS A198256

Row sums of A197653: number of meanders of length 4*(n+1) composed of arcs of equal length
and central angle 90 degrees (m = 4).

Definition of a meander (from OEIS A198256 Comments):
A binary curve C is a triple (m, S, dir) with m = 4 such that:
(a) S is a list of length 4*(n+1) with values in {L, R} starting with L (encoded as true = L, false = R),
(b) dir is a list of 4 different values (ZMod 4), each entry of S being allocated a value of dir
    starting at 0,
(c) consecutive Ls increment the index of dir (mod 4),
(d) consecutive Rs decrement the index of dir (mod 4), while L-R and R-L transitions keep dir unchanged,
(e) 4 divides the length of S, and
(f) C is a meander if each value of dir in ZMod 4 occurs length(S)/4 = n + 1 times.

OEIS Formula (Peter Bala, Mar 21 2023):
  Conjecture 1: a(n) = Sum_{k = 0..n} binomial(n+1, k)^2 * binomial(n, k)^2.
-/

/-- Direction sequence `dirAt S i : ZMod 4` allocated to a word `S : Fin (4 * (n + 1)) → Bool`
(`true = L`, `false = R`), starting at `0`, incrementing on consecutive `L`s (`true, true`),
decrementing on consecutive `R`s (`false, false`), and unchanged on `L-R` or `R-L`. -/
def dirAt {n : ℕ} (S : Fin (4 * (n + 1)) → Bool) : ℕ → ZMod 4
  | 0 => 0
  | i + 1 =>
    if h : i + 1 < 4 * (n + 1) then
      let prev := S ⟨i, by omega⟩
      let curr := S ⟨i + 1, h⟩
      if prev = true ∧ curr = true then dirAt S i + 1
      else if prev = false ∧ curr = false then dirAt S i - 1
      else dirAt S i
    else dirAt S i

/-- Membership predicate for meanders of length `4 * (n + 1)` with `m = 4`:
starts with `L` (`true`) and visits each direction in `ZMod 4` exactly `n + 1` times. -/
def IsMeander (n : ℕ) (S : Fin (4 * (n + 1)) → Bool) : Prop :=
  S ⟨0, by omega⟩ = true ∧
    ∀ d : ZMod 4, (Finset.univ.filter (fun i : Fin (4 * (n + 1)) => dirAt S i.1 = d)).card = n + 1

instance (n : ℕ) (S : Fin (4 * (n + 1)) → Bool) : Decidable (IsMeander n S) := by
  unfold IsMeander; infer_instance

/-- OEIS A198256: number of meanders of length `4 * (n + 1)` (`n >= 0`). -/
def a198256 (n : ℕ) : ℕ :=
  (Finset.univ.filter (IsMeander n)).card

/-- Peter Bala's Conjecture 1 (OEIS A198256):
`a(n) = Sum_{k = 0..n} binomial(n+1, k)^2 * binomial(n, k)^2`. -/
theorem main :
    ∀ n : ℕ, a198256 n = ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) k) ^ 2 * (Nat.choose n k) ^ 2 := by
  sorry

end OMA.S_oeis_a198256
