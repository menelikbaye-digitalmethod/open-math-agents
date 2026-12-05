import Mathlib

/-!
# Partial orders on tabloids

Source: https://mathoverflow.net/questions/222508
Credit: @zarnab222-dev

The asker quotes Lemma 2.5.8 of Sagan's book (for v_1, ..., v_m in M^mu, if each v_i has a tabloid t_i appearing
in it that is maximum in v_i, and the t_i are all distinct, then v_1, ..., v_m are linearly independent), which
Sagan proves for the dominance order, and asserts: However, it remains true for any partial order on tabloids.
This file states that assertion: the lemma holds for every partial order on the mu-tabloids.
Conventions: mu = (mu_0 >= mu_1 >= ...) is a partition of n with l parts; a mu-tabloid is encoded by the map
sending each number k in {0, ..., n-1} to the row containing it (row r has mu_r entries), which is exactly the
data of a row tabloid; M^mu is the complex vector space of formal combinations of tabloids, i.e. functions
from tabloids to the complex numbers, and t appears in v means v t /= 0; t_i maximum in v_i means every tabloid
appearing in v_i is less than or equal to t_i.
-/

namespace OMA.S_mo_222508

/-- Row tabloids of shape `μ`: assignments of the numbers `0, ..., n-1` to rows with row `r` of size `μ r`. -/
abbrev Tab (n l : ℕ) (μ : Fin l → ℕ) : Type :=
  {f : Fin n → Fin l // ∀ r : Fin l, (Finset.univ.filter (fun k => f k = r)).card = μ r}

theorem main : ∀ (n l : ℕ) (μ : Fin l → ℕ), Antitone μ → ∑ r, μ r = n →
    ∀ (P : PartialOrder (Tab n l μ)) (m : ℕ) (v : Fin m → (Tab n l μ → ℂ)) (t : Fin m → Tab n l μ),
      (∀ i, v i (t i) ≠ 0) →
      (∀ i s, v i s ≠ 0 → @LE.le (Tab n l μ) P.toLE s (t i)) →
      Function.Injective t →
      LinearIndependent ℂ v := by
  sorry

end OMA.S_mo_222508
