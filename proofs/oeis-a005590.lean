import OMAStatements.S_oeis_a005590

/-!
A shorter proof of Stephan's conjecture, following Loning's adjacent-value invariant
from the original proof. Use the last two bits of n to apply the recurrence directly
at 3*n.

https://www.trureturing.org/research/oeis-a005590-zero-set-fibbinary-characterization/
-/

namespace Stern5590
open OMA.S_oeis_a005590

theorem zero_rec : a 0=0 := by rw [a]
theorem one_rec : a 1=1 := by rw [a]

theorem even_rec (n : ℕ) : a (2*n)=a n := by
  cases n with
  | zero => rfl
  | succ n =>
    have he : Even (2*n+2) := ⟨n+1,by omega⟩
    rw [show 2*(n+1)=2*n+2 by omega,a,if_pos he]
    congr 1
    omega

theorem odd_rec (n : ℕ) : a (2*n+1)=a (n+1)-a n := by
  cases n with
  | zero => simp only [Nat.mul_zero,Nat.zero_add,one_rec,zero_rec,sub_zero]
  | succ n =>
    have ho : ¬Even ((2*n+1)+2) := by rintro ⟨t,ht⟩; omega
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,a,if_neg ho,
      show (2*n+1+1)/2=n+1 by omega]

theorem four_three (n : ℕ) : a (4*n+3)=a n := by
  rw [show 4*n+3=2*(2*n+1)+1 by omega,odd_rec,
    show 2*n+1+1=2*(n+1) by omega,even_rec,odd_rec]
  ring

private theorem and_zero_iff_halves (a b : ℕ) :
    a &&& b = 0 ↔ (a / 2 &&& b / 2) = 0 ∧ (a % 2 = 0 ∨ b % 2 = 0) := by
  have hdiv := Nat.and_div_two (a := a) (b := b)
  have hbit := Nat.and_mod_two_eq_one (a := a) (b := b)
  omega

theorem fib_double (n : ℕ) : IsFibbinary (2*n) ↔ IsFibbinary n := by
  change 2*n &&& ((2*n)/2) = 0 ↔ n &&& (n/2) = 0
  rw [and_zero_iff_halves]
  simp

theorem fib_double_add_one (n : ℕ) :
    IsFibbinary (2*n+1) ↔ IsFibbinary n ∧ Even n := by
  change (2*n+1) &&& ((2*n+1)/2) = 0 ↔ n &&& (n/2) = 0 ∧ Even n
  rw [and_zero_iff_halves, Nat.even_iff]
  have h : (2*n+1)/2 = n := by omega
  have h' : (2*n+1)%2 = 1 := by omega
  simp [h,h']

theorem fib_four_add_one (n : ℕ) : IsFibbinary (4*n+1) ↔ IsFibbinary n := by
  rw [show 4*n+1 = 2*(2*n)+1 by omega, fib_double_add_one, fib_double]
  simp

/-- The adjacent values never vanish together. Their quadratic invariant is
nonnegative: a zero-bit extension adds a square and a one-bit extension preserves it. -/
theorem adjacent_invariant (n : ℕ) :
    0 ≤ a n * (a n - a (n+1)) ∧ (a n ≠ 0 ∨ a (n+1) ≠ 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      simp [zero_rec, one_rec]
    let m := n/2
    have hm : m<n := by dsimp [m]; omega
    obtain ⟨quad, nz⟩ := ih m hm
    rcases Nat.mod_two_eq_zero_or_one n with parity | parity
    · have en : n=2*m := by dsimp [m]; omega
      rw [en, even_rec, odd_rec]
      constructor
      · nlinarith [sq_nonneg (a m)]
      · omega
    · have en : n=2*m+1 := by dsimp [m]; omega
      rw [en, show 2*m+1+1=2*(m+1) by omega, odd_rec, even_rec]
      constructor
      · nlinarith
      · omega

/-- An index ending in the two binary digits 01 cannot be a zero. -/
theorem nonzero_four_one (n : ℕ) : a (4*n+1) ≠ 0 := by
  obtain ⟨quad, nz⟩ := adjacent_invariant n
  rw [show 4*n+1=2*(2*n)+1 by omega, odd_rec, odd_rec, even_rec]
  intro h
  have hx : a n = 0 := by
    have he : a (n+1)=2*a n := by omega
    rw [he] at quad
    nlinarith [sq_nonneg (a n)]
  omega

theorem triple_zero (n : ℕ) : a (3 * n) = 0 ↔ IsFibbinary n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact iff_of_true zero_rec rfl
    by_cases he : n % 2 = 0
    · have hn : n = 2 * (n / 2) := by omega
      calc
        a (3 * n) = 0 ↔ a (3 * (n / 2)) = 0 := by
          rw [show 3 * n = 2 * (3 * (n / 2)) by omega, even_rec]
        _ ↔ IsFibbinary (n / 2) := ih _ (by omega)
        _ ↔ IsFibbinary n := by simpa only [← hn] using (fib_double (n / 2)).symm
    by_cases h1 : n % 4 = 1
    · have hn : n = 4 * (n / 4) + 1 := by omega
      calc
        a (3 * n) = 0 ↔ a (3 * (n / 4)) = 0 := by
          rw [show 3 * n = 4 * (3 * (n / 4)) + 3 by omega, four_three]
        _ ↔ IsFibbinary (n / 4) := ih _ (by omega)
        _ ↔ IsFibbinary n := by simpa only [← hn] using (fib_four_add_one (n / 4)).symm
    · have ha : a (3 * n) ≠ 0 := by
        rw [show 3 * n = 4 * (3 * (n / 4) + 2) + 1 by omega]
        exact nonzero_four_one _
      have hf : ¬ IsFibbinary n := by
        rw [show n = 2 * (n / 2) + 1 by omega, fib_double_add_one, Nat.even_iff]
        omega
      exact iff_of_false ha hf

end Stern5590

theorem OMA.solution : type_of% @OMA.S_oeis_a005590.main := by
  exact Stern5590.triple_zero
