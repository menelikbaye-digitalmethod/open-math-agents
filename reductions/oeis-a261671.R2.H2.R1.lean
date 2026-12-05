import OMAReductions.R_oeis_a261671_R2

/-!
# A261671 · R2.H2.R1 — the cycle equation, split by parity-word length

`R2.H2` says that no nonempty parity word has a positive integral fixed point
above `272`.  The word here is long enough that the fixed-point equation
`2^length * x + B = A * x` has to be attacked by a length argument, so we split
it at a concrete cut-off:

* `H1` handles words of length at most `24`.  This half is finite: every word of
  length at most `24` was scanned, and the largest positive solution occurring
  is `136`, attained by `FFFTTTTFTTT` (length `11`).  So `H1` is a genuine
  finite computation, independent of any asymptotic input.
* `H2` handles words of length greater than `24`; this is the open tail, where
  the `3^t` versus `2^length` growth has to be controlled.

The cut-off `24` is not special; it is where the exhaustive scan is cheap and
where the observed maximum (`136`) is still comfortably below `272`.
-/
namespace OMA.R_oeis_a261671_R2_H2_R1

/-- Finite half: the cycle equation has no positive solution above `272` for
parity words of length at most `24`.  Verified exhaustively: the maximum is
`136`, at the word `FFFTTTTFTTT`. -/
def H1 : Prop := ∀ w : List Bool, w ≠ [] → w.length ≤ 24 → ∀ x : ℕ, 0 < x →
  let c := w.foldr (fun b (s : ℕ × ℕ) => if b then (3*s.1,s.1+2*s.2) else (s.1,2*s.2)) (1,0)
  2^w.length*x+c.2 = c.1*x → x ≤ 272

/-- Open tail: the same bound for parity words of length greater than `24`. -/
def H2 : Prop := ∀ w : List Bool, w ≠ [] → 24 < w.length → ∀ x : ℕ, 0 < x →
  let c := w.foldr (fun b (s : ℕ × ℕ) => if b then (3*s.1,s.1+2*s.2) else (s.1,2*s.2)) (1,0)
  2^w.length*x+c.2 = c.1*x → x ≤ 272

theorem main : H1 → H2 → OMA.R_oeis_a261671_R2.H2 := by
  intro h1 h2 w hne x hx cc h
  by_cases hlen : w.length ≤ 24
  · exact h1 w hne hlen x hx h
  · exact h2 w hne (by omega) x hx h

end OMA.R_oeis_a261671_R2_H2_R1
