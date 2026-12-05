import Mathlib

/-!
# Integrals of power towers

Source: https://mathoverflow.net/questions/324203
Credit: @journeyseeker29-dotcom

`S_n` is the set of functions of `x ∈ [0,1]` built from `n` copies of `x` using exponentiation and
parentheses (`S_1 = {x}`, `S_2 = {x^x}`, `S_3 = {x^(x^x), (x^x)^x}`, ...), where expressions giving the
same function on `[0,1]` are identified. Integrate every function of `S_n` over `[0,1]`, sort the
results, and plot them against their indices rescaled to `[0,1]`, joining consecutive points by
segments. The question: does this sequence of graphs converge at every point of `[0,1]`? We state
the positive answer (pointwise convergence on `[0,1]`).

Reading choices:
* The source takes the value at `x = 0` to be the right limit (equivalently `0^0 = 1`). We compare
  functions and integrate on `(0,1]` (`Set.Ioc 0 1`): two expressions agree on `[0,1]` with that
  convention iff they agree on `(0,1]` (they are continuous from the right at `0`), and the value at
  one point does not change an integral.
* For the rescaled plot, the sorted integrals `v_0 ≤ ... ≤ v_{N-1}` (`N = |S_n|`, counted with
  multiplicity when distinct functions have equal integrals) sit at abscissae `i / (N - 1)`, and the
  graph is their piecewise linear interpolation. For `N = 1` (`n ≤ 2`) the graph is the constant `v_0`.
* `S_n` is finite; the definition uses its `Finset` when finite (classical choice), which is the case
  for every `n`.
-/

namespace OMA.S_mo_324203

/-- A parenthesized power tower built from copies of the variable. -/
inductive Tower
  | var : Tower
  | pow : Tower → Tower → Tower

namespace Tower

/-- The number of copies of `x` in a tower. -/
def size : Tower → ℕ
  | var => 1
  | pow a b => size a + size b

/-- The real function given by a tower (real power `Real.rpow`). -/
noncomputable def eval : Tower → ℝ → ℝ
  | var => fun x => x
  | pow a b => fun x => eval a x ^ eval b x

end Tower

/-- The domain `(0,1]`. -/
abbrev Dom := Set.Ioc (0 : ℝ) 1

/-- `S n`: the functions on `(0,1]` given by towers with `n` copies of `x` (as a set, so equal
functions are identified). -/
def S (n : ℕ) : Set (Dom → ℝ) := {f | ∃ t : Tower, t.size = n ∧ f = fun x : Dom => t.eval (x : ℝ)}

open Classical in
/-- `S n` as a finite set. -/
noncomputable def SFinset (n : ℕ) : Finset (Dom → ℝ) :=
  if h : (S n).Finite then h.toFinset else ∅

open Classical in
/-- The integral over `(0,1]` of a function on `(0,1]`. -/
noncomputable def integral01 (f : Dom → ℝ) : ℝ :=
  ∫ x in Set.Ioc (0 : ℝ) 1, (if h : x ∈ Set.Ioc (0 : ℝ) 1 then f ⟨x, h⟩ else 0)

/-- The sorted list of the integrals over `(0,1]` of the functions in `S n`. -/
noncomputable def sortedIntegrals (n : ℕ) : List ℝ :=
  ((SFinset n).val.map integral01).sort (· ≤ ·)

/-- The rescaled polygonal graph through the points `(i / (N - 1), v_i)`. -/
noncomputable def graph (n : ℕ) (s : ℝ) : ℝ :=
  let L := sortedIntegrals n
  let N := L.length
  if N ≤ 1 then L.getD 0 0 else
    let pos := s * ((N : ℝ) - 1)
    let i := ⌊pos⌋₊
    let θ := pos - i
    L.getD i 0 + θ * (L.getD (i + 1) (L.getD i 0) - L.getD i 0)

/-- The graphs converge at every point of `[0,1]`. -/
theorem main : ∃ g : ℝ → ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    Filter.Tendsto (fun n => graph n s) Filter.atTop (nhds (g s)) := by
  sorry

end OMA.S_mo_324203
