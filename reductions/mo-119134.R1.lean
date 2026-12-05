import OMAStatements.S_mo_119134

/-! Reduction via the modified Bessel recurrence at argument one.
The series recurrence follows by shifting its factorial coefficients. The two
inputs are the Poisson limit and linear independence at the two initial indices. -/

namespace OMA.R_mo_119134_R1

open Filter OMA.S_mo_119134
open scoped Topology

def H1 : Prop :=
  let f (s : ℕ) : ℝ := Real.exp (-1) * ∑' k : ℕ,
    1 / ((2 : ℝ) ^ (2*k+s) * (k.factorial : ℝ) * ((k+s).factorial : ℝ))
  ∀ r s : ℕ, Tendsto (fun m => netGainProbability m r s) atTop (𝓝 (f s))

def H2 : Prop :=
  let f (s : ℕ) : ℝ := Real.exp (-1) * ∑' k : ℕ,
    1 / ((2 : ℝ) ^ (2*k+s) * (k.factorial : ℝ) * ((k+s).factorial : ℝ))
  ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → Irrational ((a:ℝ)*f 0 + (b:ℝ)*f 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_119134.main := by
  intro hlim hbase r s
  let f (s : ℕ) : ℝ := Real.exp (-1) * ∑' k : ℕ,
    1 / ((2 : ℝ) ^ (2*k+s) * (k.factorial : ℝ) * ((k+s).factorial : ℝ))
  change ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → Irrational ((a:ℝ)*f 0 + (b:ℝ)*f 1) at hbase
  have hrec (s : ℕ) : f (s+2) = f s - 2 * ((s:ℝ)+1) * f (s+1) := by
    let A (k j : ℕ) : ℝ := 1 / ((2:ℝ) ^ (2*k+j) * (k.factorial:ℝ) * ((k+j).factorial:ℝ))
    let C := 2 * ((s:ℝ)+1)
    have hs (j : ℕ) : Summable (fun k => A k j) := by
      have hg := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      apply Summable.of_nonneg_of_le (fun k => by dsimp [A]; positivity) ?_ hg
      intro k
      dsimp only [A]
      rw [one_div_pow]
      apply one_div_le_one_div_of_le (by positivity)
      have hpow : (2:ℝ)^k ≤ 2^(2*k+j) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hk : (1:ℝ) ≤ (k.factorial:ℝ) := by exact_mod_cast (show 1 ≤ k.factorial from Nat.factorial_pos _)
      have hj : (1:ℝ) ≤ ((k+j).factorial:ℝ) := by exact_mod_cast (show 1 ≤ (k+j).factorial from Nat.factorial_pos _)
      exact hpow.trans ((le_mul_of_one_le_right (by positivity) hk).trans (le_mul_of_one_le_right (by positivity) hj))
    let d (k : ℕ) := A k s - C * A k (s+1)
    have hz : d 0 = 0 := by
      dsimp only [d, A, C]
      simp only [Nat.mul_zero, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, mul_one,
        pow_succ (2:ℝ) s, Nat.factorial_succ s, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp (disch := positivity) <;> ring
    have hstep (k : ℕ) : d (k+1) = A k (s+2) := by
      dsimp only [d, A, C]
      simp only [show 2 * (k+1) + s = 2*k+(s+2) by omega,
        show 2 * (k+1) + (s+1) = (2*k+(s+2))+1 by omega,
        show k+1+s = (k+s)+1 by omega,
        show k+1+(s+1) = (k+s+1)+1 by omega,
        show k+(s+2) = (k+s+1)+1 by omega,
        pow_succ (2:ℝ) (2*k+(s+2)), Nat.factorial_succ k,
        Nat.factorial_succ (k+s+1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp (disch := positivity) <;> ring
    have hd : Summable d := (hs s).sub ((hs (s+1)).mul_left C)
    have ht : (∑' k, A k (s+2)) = (∑' k, A k s) - C * ∑' k, A k (s+1) := calc
      _ = ∑' k, d (k+1) := tsum_congr fun k => (hstep k).symm
      _ = ∑' k, d k := by simpa only [hz, zero_add] using hd.tsum_eq_zero_add.symm
      _ = _ := by
        dsimp only [d]
        rw [(hs s).tsum_sub ((hs (s+1)).mul_left C), tsum_mul_left]
    change Real.exp (-1) * (∑' k, A k (s+2)) =
      Real.exp (-1) * (∑' k, A k s) - C * (Real.exp (-1) * ∑' k, A k (s+1))
    rw [ht]
    ring
  have h (n : ℕ) : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 →
      Irrational ((a:ℝ)*f n + (b:ℝ)*f (n+1)) := by
    induction n with
    | zero => exact hbase
    | succ n ih =>
      intro a b hab
      let c : ℤ := a - 2 * ((n:ℤ)+1) * b
      have hbc : b ≠ 0 ∨ c ≠ 0 := by
        by_cases hb : b = 0
        · right
          simpa [c, hb] using (hab.resolve_right (by simp [hb]))
        · exact Or.inl hb
      have he : (a:ℝ)*f (n+1) + (b:ℝ)*f (n+2) =
          (b:ℝ)*f n + (c:ℝ)*f (n+1) := by
        rw [hrec n]
        dsimp [c]
        push_cast
        ring
      change Irrational ((a:ℝ)*f (n+1) + (b:ℝ)*f (n+2))
      rw [he]
      exact ih b c hbc
  refine ⟨f s, hlim r s, ?_⟩
  simpa using (h s 1 0 (Or.inl one_ne_zero))

end OMA.R_mo_119134_R1
