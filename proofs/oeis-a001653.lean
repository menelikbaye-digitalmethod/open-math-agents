import OMAStatements.S_oeis_a001653
-- Credit: @romechenko (original solution, PR #17116).

-- Shorter proof of the existing solution: use the product of the two root gaps
-- and well-founded recursion directly on the positive integer first coordinate.
open OMA.S_oeis_a001653

private theorem descend (x y : ℤ) (hx : 0 < x) (hxy : x < y)
    (h : x^2-6*x*y+y^2 = -4) : ∃ n : ℕ, x = a n ∧ y = a (n+1) := by
  by_cases e : x = 1
  · subst x
    have h' : (y-1)*(y-5) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with h' | h'
    · omega
    · exact ⟨0,rfl,by change y = 5; omega⟩
  · let z := 6*x-y
    have hp : y*z = x^2+4 := by dsimp [z]; nlinarith
    have hz : 0 < z := pos_of_mul_pos_right (by rw [hp]; positivity) (by omega : 0 ≤ y)
    have hzx : z < x := by
      by_contra! H
      have H' := mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr H)
      dsimp [z] at H'
      have hx' : 2 ≤ x := by omega
      nlinarith [sq_nonneg (x-1)]
    obtain ⟨n,hn,hn'⟩ := descend z x hz hzx (by dsimp [z]; linear_combination h)
    refine ⟨n+1,hn',?_⟩
    rw [a,← hn',← hn]
    dsimp [z]
    ring
termination_by x.toNat
decreasing_by omega

theorem OMA.solution : type_of% @OMA.S_oeis_a001653.main := by
  intro x y hx hxy
  refine ⟨descend x y hx hxy,?_⟩
  clear hx hxy
  rintro ⟨n,rfl,rfl⟩
  induction n with
  | zero => decide
  | succ n ih =>
    change a (n+1)^2-6*a (n+1)*a (n+2)+a (n+2)^2 = -4
    rw [a]
    linear_combination ih
