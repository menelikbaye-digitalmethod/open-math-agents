import FormalConjectures.Wikipedia.Andrica
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
A lower bound for the mass of all prime powers and an upper bound for the contribution
of proper prime powers leave positive mass supported on primes. The first bound is the
short-interval analytic input. The second concerns the sparser set of higher powers.
-/

open Filter

namespace OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2

/-- A lower bound for the von Mangoldt mass on a square-root length interval. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop,
  let p := n.nth Nat.Prime
  Real.sqrt p / 2 < ∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt), ArithmeticFunction.vonMangoldt k

/-- An upper bound for the contribution of higher prime powers on the same interval. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  let p := n.nth Nat.Prime
  (∑ k ∈ Finset.Ioc p (p + 2 * p.sqrt) with ¬ k.Prime, ArithmeticFunction.vonMangoldt k)
    ≤ Real.sqrt p / 2

theorem main : H1 → H2 → type_of% @Andrica.andrica_conjecture.ferreira_large_n := by
  intro h1 h2
  filter_upwards [h1, h2] with n hmass herr
  let p := n.nth Nat.Prime
  let S := Finset.Ioc p (p + 2 * p.sqrt)
  change Real.sqrt p / 2 < ∑ k ∈ S, ArithmeticFunction.vonMangoldt k at hmass
  change (∑ k ∈ S with ¬ k.Prime, ArithmeticFunction.vonMangoldt k) ≤ Real.sqrt p / 2 at herr
  obtain ⟨q, hq, hprime⟩ : ∃ q ∈ S, Nat.Prime q := by
    by_contra! h
    have heq : S.filter (fun k => ¬ k.Prime) = S := Finset.filter_eq_self.mpr h
    rw [heq] at herr
    exact (not_lt_of_ge herr) hmass
  -- The final prime-gap argument follows the merged proof of ferreira_large_n.R1.H2.
  obtain ⟨hpq, hbound⟩ := Finset.mem_Ioc.mp hq
  have hnext : (n+1).nth Nat.Prime ≤ q :=
    le_of_not_gt fun h => hpq.not_ge (Nat.le_nth_of_lt_nth_succ h hprime)
  have hgap : ((n+1).nth Nat.Prime : ℝ) ≤ (p : ℝ) + 2 * (p.sqrt : ℝ) := by
    exact_mod_cast hnext.trans hbound
  change Real.sqrt _ - Real.sqrt p < 1
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.nat_sqrt_le_real_sqrt (a := p)]

end OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R2
