import FormalConjectures.ErdosProblems.«409»
import Mathlib

/-!
Erdős 409 (`isBigO`): `c n = O(√n)` for the prime-hitting time of `n ↦ φ(n) + 1`.
For composite `n = p * q` with `p = n.minFac ≤ q`, `φ(n) + q ≤ n` and `√n ≤ q`,
so `√(φ(n) + 1) ≤ √n - 1/3` for `n ≥ 9`. Strong induction gives `c n ≤ 3√n`.
-/

namespace OMA.Erdos409Bound

open Filter

lemma totient_add_quot_le (p q : ℕ) (hp : p.Prime) : (p * q).totient + q ≤ p * q := by
  induction q using Nat.strong_induction_on with | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    by_cases hd : p ∣ q
    · obtain ⟨r, rfl⟩ := hd
      rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p r), ← Nat.mul_add]
      exact Nat.mul_le_mul_left p (ih r (by nlinarith [hp.two_le]))
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      have := Nat.mul_le_mul_left (p - 1) (Nat.totient_le q)
      have := hp.pos; nlinarith [show (p - 1 + 1) * q = p * q by rw [Nat.sub_add_cancel this]]

lemma bound (c : ℕ → ℕ) (hc : ∀ n > 0, IsLeast {i | ((fun x => x.totient + 1)^[i] n).Prime} (c n))
    (n : ℕ) (hn : 0 < n) : (c n : ℝ) ≤ 3 * Real.sqrt n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
    by_cases hp : n.Prime
    · have : c n = 0 := Nat.eq_zero_of_le_zero ((hc n hn).2 (by simpa using hp))
      simp [this]
    by_cases hn9 : 9 ≤ n
    · let p := n.minFac
      have hpp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨q, hq⟩ : p ∣ n := Nat.minFac_dvd n
      have hpSq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
      have hpq : p ≤ q := Nat.le_of_mul_le_mul_left (by rwa [hq, pow_two] at hpSq) hpp.pos
      have hroot : Real.sqrt n ≤ q := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast (by rw [hq, pow_two]; exact Nat.mul_le_mul_right q hpq : n ≤ q ^ 2)⟩
      have hdec : (n.totient : ℝ) + q ≤ n := by exact_mod_cast (hq ▸ totient_add_quot_le p q hpp)
      have h2 : (3 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn9)
      have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      have hsd : Real.sqrt (n.totient + 1 : ℕ) ≤ Real.sqrt n - 1 / 3 :=
        Real.sqrt_le_iff.2 (by push_cast; constructor <;> nlinarith)
      have hlt : n.totient + 1 < n := by_contra fun h => by
        have := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n.totient + 1 : ℕ) by exact_mod_cast not_lt.1 h); linarith
      have hi := ih (n.totient + 1) hlt (by positivity)
      have hst : (c n : ℝ) ≤ (c (n.totient + 1) : ℝ) + 1 := by
        exact_mod_cast (hc n hn).2 (by
          change ((fun x => x.totient + 1)^[c (n.totient + 1) + 1] n).Prime
          rw [Function.iterate_succ_apply]; exact (hc _ (by positivity)).1)
      linarith
    · have hc1 : (c n : ℝ) ≤ 1 := by exact_mod_cast (hc n hn).2 (by interval_cases n <;> decide)
      have hs : (1 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
      linarith

end OMA.Erdos409Bound

noncomputable def OMA.answer : ℕ → ℝ := fun n => Real.sqrt n

open Filter in
theorem OMA.solution : Erdos409.erdos_409.parts.i.isBigO.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.parts.i.isBigO := by
  intro h; rw [h]; intro c hc
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [OMA.answer, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact OMA.Erdos409Bound.bound c hc n (by omega)
