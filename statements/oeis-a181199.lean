import Mathlib

/-!
# OEIS A181199: 5 X n matrices increasing in four directions

Source: https://oeis.org/A181199
Credit: Sudharsan Rajendiran

A181199(n) (offset 1) is the number of 5 X n matrices containing a permutation of `1..5*n` in
increasing order rowwise, columnwise, diagonally and (downwards) antidiagonally. Christoph Koutschan
(Feb 2023) gives a conjectured linear recurrence of order 3 and degree 24,
`c3(n) a(n+3) + c2(n) a(n+2) + c1(n) a(n+1) + c0(n) a(n) = 0`. No range is stated; it holds
numerically from `n = 1` (the offset), and we state it for all `n ≥ 1` as an identity over `ℤ`.

Conventions: a filling is a bijection `M : Fin 5 × Fin n ≃ Fin (5 * n)` (only the relative order of
entries matters, so `0..5n-1` replaces `1..5n`). Increasing rowwise: `M (i, j) < M (i, j+1)`;
columnwise: `M (i, j) < M (i+1, j)`; diagonally: `M (i, j) < M (i+1, j+1)`; downwards
antidiagonally: `M (i, j+1) < M (i+1, j)`, whenever the cells exist.
-/

namespace OMA.S_oeis_a181199

/-- The four monotonicity conditions on a filling of the 5 X n matrix. -/
def Valid {n : ℕ} (M : Fin 5 × Fin n ≃ Fin (5 * n)) : Prop :=
  ∀ i i' : Fin 5, ∀ j j' : Fin n,
    ((i = i' ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j) < M (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ j = j') → M (i, j) < M (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j) < M (i', j')) ∧
    (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j') < M (i', j))

open Classical in
/-- A181199(n): the number of valid fillings. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun M : Fin 5 × Fin n ≃ Fin (5 * n) => Valid M)).card

/-- Koutschan's recurrence, for all `n ≥ 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      3*((n : ℤ) + 2)^2*(2*(n : ℤ) + 3)*(2*(n : ℤ) + 5)^2*(3*(n : ℤ) + 7)*(3*(n : ℤ) + 8)*(4*(n : ℤ) + 9)*(4*(n : ℤ) + 11)*(137855872*(n : ℤ)^11 + 860969696*(n : ℤ)^10 + 2047036856*(n : ℤ)^9 + 2032587274*(n : ℤ)^8 - 24192441*(n : ℤ)^7 - 1894061166*(n : ℤ)^6 - 1671661480*(n : ℤ)^5 - 524330624*(n : ℤ)^4 + 36004789*(n : ℤ)^3 + 62751860*(n : ℤ)^2 + 13865604*(n : ℤ) + 927360)*((n : ℤ) + 3)^4*(a (n + 3) : ℤ) - ((n : ℤ) + 2)^2*(2*(n : ℤ) + 3)*(717088749346816*(n : ℤ)^21 + 14962008250398720*(n : ℤ)^20 + 139665528127686656*(n : ℤ)^19 + 760770273998231808*(n : ℤ)^18 + 2616700630350746208*(n : ℤ)^17 + 5556799141672247640*(n : ℤ)^16 + 5462710847171622988*(n : ℤ)^15 - 6080171043591548610*(n : ℤ)^14 - 31771892184486994333*(n : ℤ)^13 - 54791308745183340309*(n : ℤ)^12 - 46634308960957698567*(n : ℤ)^11 - 1215620047630796049*(n : ℤ)^10 + 48833460779191449763*(n : ℤ)^9 + 65692918122110754573*(n : ℤ)^8 + 47097079083848116511*(n : ℤ)^7 + 19628106098287909191*(n : ℤ)^6 + 3499276436019940446*(n : ℤ)^5 - 850259283025327524*(n : ℤ)^4 - 685802053101717288*(n : ℤ)^3 - 180089041888657440*(n : ℤ)^2 - 22603977271411200*(n : ℤ) - 1104708217536000)*(a (n + 2) : ℤ) - 15*(2*(n : ℤ) + 1)*(5*(n : ℤ) + 6)*(5*(n : ℤ) + 7)*(5*(n : ℤ) + 8)*(5*(n : ℤ) + 9)*(9113927409664*(n : ℤ)^19 + 166164038596608*(n : ℤ)^18 + 1357324488921088*(n : ℤ)^17 + 6541981632511232*(n : ℤ)^16 + 20586994844739808*(n : ℤ)^15 + 44061606220301336*(n : ℤ)^14 + 64302800289940820*(n : ℤ)^13 + 61042725728660150*(n : ℤ)^12 + 30740208891967721*(n : ℤ)^11 - 3351043407516635*(n : ℤ)^10 - 17410620603191989*(n : ℤ)^9 - 12634296322883951*(n : ℤ)^8 - 4487751704725767*(n : ℤ)^7 - 793918042456325*(n : ℤ)^6 - 54713722756179*(n : ℤ)^5 + 42448206362469*(n : ℤ)^4 + 50327965592874*(n : ℤ)^3 + 21777752002716*(n : ℤ)^2 + 4014999151560*(n : ℤ) + 257403484800)*(a (n + 1) : ℤ) + 25*(2*(n : ℤ) - 1)^2*(2*(n : ℤ) + 1)*(4*(n : ℤ) - 1)*(4*(n : ℤ) + 1)*(5*(n : ℤ) + 1)*(5*(n : ℤ) + 2)*(5*(n : ℤ) + 3)*(5*(n : ℤ) + 4)*(5*(n : ℤ) + 6)*(5*(n : ℤ) + 7)*(5*(n : ℤ) + 8)*(5*(n : ℤ) + 9)*(137855872*(n : ℤ)^11 + 2377384288*(n : ℤ)^10 + 18238806776*(n : ℤ)^9 + 81945774178*(n : ℤ)^8 + 238738633847*(n : ℤ)^7 + 471293180347*(n : ℤ)^6 + 638861237719*(n : ℤ)^5 + 588363536007*(n : ℤ)^4 + 354332674386*(n : ℤ)^3 + 128320688700*(n : ℤ)^2 + 23068181160*(n : ℤ) + 1077753600)*(a n : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a181199
