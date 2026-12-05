import Mathlib

/-!
# OEIS A269021: permutations of [2n] with an increasing subsequence of length n

Source: https://oeis.org/A269021
Credit: Sudharsan Rajendiran

A269021(n) is the number of permutations of `[2n]` containing an increasing subsequence of length
`n` (offset 0). Manuel Kauers and Christoph Koutschan (Mar 2023) give a conjectured linear recurrence
of order 4 with polynomial coefficients, `c0(n) a(n) + c1(n) a(n+1) + ... + c4(n) a(n+4) = 0`. No range
is stated; it holds numerically from `n = 0`, and we state it for all `n ≥ 0` as an identity over `ℤ`.

Conventions: a permutation of `[2n]` is `σ : Equiv.Perm (Fin (2 * n))`; it contains an increasing
subsequence of length `n` if there is a strictly increasing `s : Fin n → Fin (2 * n)` such that
`σ ∘ s` is strictly increasing. For `n = 0` the empty permutation counts, so `a 0 = 1`.
-/

namespace OMA.S_oeis_a269021

open Classical in
/-- A269021(n): permutations of `[2n]` with an increasing subsequence of length `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * n)) =>
    ∃ s : Fin n → Fin (2 * n), StrictMono s ∧ StrictMono (σ ∘ s))).card

/-- The Kauers-Koutschan recurrence, for all `n ≥ 0`. -/
theorem main :
    ∀ n : ℕ,
      -64*(1 + (n : ℤ))^2*(2 + (n : ℤ))^2*(3 + (n : ℤ))*(1 + 2*(n : ℤ))^2*(3 + 2*(n : ℤ))^2*(5 + 2*(n : ℤ))^2*(549760 + 3266000*(n : ℤ) + 7264534*(n : ℤ)^2 + 8663374*(n : ℤ)^3 + 6333869*(n : ℤ)^4 + 3012795*(n : ℤ)^5 + 952323*(n : ℤ)^6 + 198469*(n : ℤ)^7 + 26156*(n : ℤ)^8 + 1968*(n : ℤ)^9 + 64*(n : ℤ)^10)*(a n : ℤ) + 16*(2 + (n : ℤ))^2*(3 + (n : ℤ))*(3 + 2*(n : ℤ))^2*(5 + 2*(n : ℤ))^2*(-5543040 - 487964*(n : ℤ) + 78563984*(n : ℤ)^2 + 229526554*(n : ℤ)^3 + 325846005*(n : ℤ)^4 + 284054698*(n : ℤ)^5 + 165789363*(n : ℤ)^6 + 67385886*(n : ℤ)^7 + 19359535*(n : ℤ)^8 + 3917758*(n : ℤ)^9 + 545913*(n : ℤ)^10 + 49788*(n : ℤ)^11 + 2672*(n : ℤ)^12 + 64*(n : ℤ)^13)*(a (n + 1) : ℤ) - 4*(3 + (n : ℤ))*(5 + 2*(n : ℤ))^2*(-250467360 - 946158512*(n : ℤ) - 562569136*(n : ℤ)^2 + 3271711596*(n : ℤ)^3 + 9313604242*(n : ℤ)^4 + 12741784568*(n : ℤ)^5 + 11118771121*(n : ℤ)^6 + 6753094929*(n : ℤ)^7 + 2966908118*(n : ℤ)^8 + 959068672*(n : ℤ)^9 + 228837227*(n : ℤ)^10 + 39928763*(n : ℤ)^11 + 4969164*(n : ℤ)^12 + 419248*(n : ℤ)^13 + 21568*(n : ℤ)^14 + 512*(n : ℤ)^15)*(a (n + 2) : ℤ) + 2*(-1300242000 - 6360099840*(n : ℤ) - 10812498240*(n : ℤ)^2 - 778719870*(n : ℤ)^3 + 27672902302*(n : ℤ)^4 + 55047935941*(n : ℤ)^5 + 60004107039*(n : ℤ)^6 + 43766004538*(n : ℤ)^7 + 22820793074*(n : ℤ)^8 + 8747566435*(n : ℤ)^9 + 2488583381*(n : ℤ)^10 + 523718876*(n : ℤ)^11 + 80260596*(n : ℤ)^12 + 8677944*(n : ℤ)^13 + 624800*(n : ℤ)^14 + 26752*(n : ℤ)^15 + 512*(n : ℤ)^16)*(a (n + 3) : ℤ) - 3*(4 + (n : ℤ))*(8 + 3*(n : ℤ))*(10 + 3*(n : ℤ))*(-15900 - 61278*(n : ℤ) - 68928*(n : ℤ)^2 + 48699*(n : ℤ)^3 + 204716*(n : ℤ)^4 + 233810*(n : ℤ)^5 + 143536*(n : ℤ)^6 + 52389*(n : ℤ)^7 + 11324*(n : ℤ)^8 + 1328*(n : ℤ)^9 + 64*(n : ℤ)^10)*(a (n + 4) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a269021
