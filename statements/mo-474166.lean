import Mathlib

/-!
# Another (unique) algorithm for A329369

Source: https://mathoverflow.net/questions/474166
Credit: Sudharsan Rajendiran

The asker (Mikhail Kurkov) conjectures that an explicit vector algorithm, which avoids binomial
coefficients, computes the sequence A329369, and gives a PARI/GP program `a1(n)` implementing it
together with the check `test(n) = a(n) == a1(n)`. We state that this check holds for every `n ≥ 0`.

Formalisation conventions:
* A329369 is characterised, as in the question and in its PARI program `a(n)`, by `a(0) = 1` and
  `a(2^m (2k+1)) = Σ_{j=0..m} C(m+1, j) a(2^j k)` for all `m, k ≥ 0` (Ehrenborg and Steingrimsson,
  Proposition 2.5). This determines `a` uniquely, so we quantify over every `a : ℕ → ℕ` with these
  properties.
* `a1` is a literal transcription of the PARI program `a1(n)`. PARI vectors (1-indexed) are modelled by
  functions `ℕ → ℕ`; all indices the program reads are within the vector lengths, so entries outside
  those lengths are never used. PARI vector assignment copies, so each assignment is a new function.
  `valuation(x, 2)` is `padicValNat 2 x`, and `x >> b`, `x << b` are `x / 2^b`, `x * 2^b`.
* The while loop building `v1` is run with fuel `A` (each pass at least halves `A`, so it ends
  well before the fuel runs out); `v1` is then reversed as by `Vecrev`.
-/

namespace OMA.S_mo_474166

/-- The while loop: record `B = valuation(A, 2)` and replace `A` by `(A >> (B+1)) << B`, until `A = 0`
(first argument is fuel). -/
def vals : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, A =>
    if A = 0 then []
    else padicValNat 2 A :: vals f (A / 2 ^ (padicValNat 2 A + 1) * 2 ^ padicValNat 2 A)

/-- One pass of the `j` loop, for the given vector `v3`; the state is `(v2, v4, v5)`. -/
def jStep (v3 : ℕ → ℕ) (st : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)) (j : ℕ) :
    (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) :=
  let v2' : ℕ → ℕ := fun k =>
    if k = 1 then v3 (j - 1)
    else if k = 2 then v3 j
    else if 3 ≤ k ∧ k ≤ j then st.2.2 1 + (k - 1) * st.2.2 2 + ∑ s ∈ Finset.Ico 3 k, st.2.2 s
    else st.1 k
  (v2', Function.update st.2.1 j (v2' 1 + j * v2' 2 + ∑ s ∈ Finset.Icc 3 j, v2' s), v2')

/-- One pass of the `i` loop (0-indexed `i`, so PARI's `v1[i]` is `v1.getD i 0`); the state is
`(v2, v3, v5)`. -/
def iStep (v1 : List ℕ) (st : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)) (i : ℕ) :
    (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) :=
  let A := v1.getD i 0
  let v3 : ℕ → ℕ := if i = 0 then fun _ => 1 else st.2.1
  let r := (List.range A).foldl (fun s t => jStep v3 s (t + 2)) ((fun _ => 0), v3, st.2.2)
  let v3' : ℕ → ℕ :=
    if i + 1 < v1.length then fun j => r.2.1 (j + A - v1.getD (i + 1) 0) else v3
  (r.1, v3', r.2.2)

/-- The asker's PARI program `a1(n)`. -/
def a1 (n : ℕ) : ℕ :=
  let A0 := (n + 1) / 2 ^ padicValNat 2 (n + 1) - 1
  if A0 = 0 then 1
  else
    let v1 := (vals A0 A0).reverse
    let fin := (List.range v1.length).foldl (iStep v1) ((fun _ => 0), (fun _ => 0), (fun _ => 0))
    let A := v1.getD (v1.length - 1) 0
    (∑ s ∈ Finset.Icc 1 (A + 1), fin.1 s) + A * fin.1 2

theorem main :
    ∀ a : ℕ → ℕ, a 0 = 1 →
      (∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
        ∑ j ∈ Finset.range (m + 1), (m + 1).choose j * a (2 ^ j * k)) →
      ∀ n : ℕ, a n = a1 n := by
  sorry

end OMA.S_mo_474166
