import Mathlib

/-!
# Square roots modulo m in a short interval
For the finite case m = 101 and A = 4, the unnormalized roots appearing in
S(A,m) are exactly 1, 2, 99 and 100. Dividing by 101 gives their normalized
positions in the interval [0,1).

Source: https://mathoverflow.net/questions/446424
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_446424

theorem main : (Finset.Icc 1 100 |>.filter
    (fun x : ℕ => x^2 % 101 ∈ Finset.Icc 1 4)) =
      ({1, 2, 99, 100} : Finset ℕ) := by sorry

end OMA.S_mo_446424