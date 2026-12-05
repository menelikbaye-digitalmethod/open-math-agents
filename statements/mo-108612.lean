import Mathlib

/-!
# Distribution of fibers of Euler-Phi

Source: https://mathoverflow.net/questions/108612
Credit: @bry789123-star

The post starts from the fact that the number of solutions to the equation `φ(x) = n` is finite
for any `n`, where `φ` is Euler's totient function, and asks how the size of these fibres is
distributed. The finiteness statement is the part with an exact formulation, and it is what is
stated here: every fibre of `φ` over the natural numbers is a finite set. (Mathlib sets `φ 0 = 0`,
so the fibre over `0` is `{0}`.)
-/

namespace OMA.S_mo_108612

theorem main : ∀ n : ℕ, {x : ℕ | Nat.totient x = n}.Finite := by
  sorry

end OMA.S_mo_108612
