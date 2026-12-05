import OMAReductions.R_mse_548549_R1
import Mathlib

/-!
# A finite sieve for repdigit primes
Credit: @csjune

Only the digits 2, 6 and 8 can give a prime after the first digit. Each fixed
sieve misses all three sequences on a common progression of digit lengths.
The remaining estimate asks when the least surviving value lies below the
square of the next possible prime factor.
-/

namespace OMA.R_mse_548549_R1_H2_R1

open OMA.S_mse_548549

theorem last_digit (d n : ℕ) : ddd d n ≡ 1 + d [MOD 10] := by
  unfold ddd
  have h : (∑ i ∈ Finset.range (n+1), (10 : ℕ)^i) ≡ 1 [MOD 10] := by
    rw [geom_sum_succ]
    simp [Nat.ModEq, Nat.add_mod]
  simpa using (h.mul_left d).add_left 1

theorem strictly_increasing (d : ℕ) (hd : 0 < d) : StrictMono (ddd d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [ddd, Finset.sum_range_succ (f := fun i ↦ (10 : ℕ)^i) (n+1), Nat.mul_add]
  have : 0 < d * 10^(n+1) := Nat.mul_pos hd (by positivity)
  omega

theorem two_le_value {d : ℕ} (hd : 0 < d) (n : ℕ) : 2 ≤ ddd d n := by
  have h : 2 ≤ ddd d 0 := by simpa [ddd] using (show 2 ≤ 1+d by omega)
  exact h.trans ((strictly_increasing d hd).monotone (Nat.zero_le n))

theorem eligible_of_prime {d n : ℕ} (hd : 1 ≤ d) (h8 : d ≤ 8) (hn : 1 ≤ n)
    (hp : (ddd d n).Prime) : d = 2 ∨ d = 6 ∨ d = 8 := by
  have hlarge : 5 < ddd d n := by
    have hsmall : 5 < ddd d 1 := by norm_num [ddd, Finset.sum_range_succ]; omega
    exact hsmall.trans_le ((strictly_increasing d hd).monotone hn)
  have h2 : ¬ 2 ∣ 1 + d := fun h ↦ by
    have he := (Nat.dvd_prime hp).mp (((last_digit d n).dvd_iff (by decide : 2 ∣ 10)).mpr h)
    omega
  have h5 : ¬ 5 ∣ 1 + d := fun h ↦ by
    have he := (Nat.dvd_prime hp).mp (((last_digit d n).dvd_iff (by decide : 5 ∣ 10)).mpr h)
    omega
  omega

/-- Any fixed trial-division bound is simultaneously avoided at multiples of a period. -/
def H1 : Prop := ∀ B : ℕ, ∃ T : ℕ, 0 < T ∧ ∀ k : ℕ, 0 < k →
  ∀ d : ℕ, (d = 2 ∨ d = 6 ∨ d = 8) → B < (ddd d (k*T-1)).minFac

/-- Beyond every length threshold, some sieve leaves its least candidate below the square cutoff. -/
def H2 : Prop := ∀ N : ℕ, ∃ B : ℕ,
  sInf {v : ℕ | ∃ d, (d = 2 ∨ d = 6 ∨ d = 8) ∧
    ∃ n, N < n ∧ v = ddd d n ∧ B < v.minFac} < (B+1)^2

theorem bound_of_infinitely_many (hp : OMA.R_mse_548549_R1.H2) : H2 := by
  obtain ⟨d, hd, h8, hinf⟩ := hp
  intro N
  obtain ⟨n, ⟨hn, hprime⟩, hN⟩ := hinf.exists_gt N
  have hel := eligible_of_prime hd h8 hn hprime
  let v := ddd d n
  have hv : 2 ≤ v := hprime.two_le
  have hfac : v.minFac = v := hprime.minFac_eq
  refine ⟨v-1, lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) ⟨d, hel, n, hN, rfl, ?_⟩) ?_⟩
  · change v - 1 < v.minFac
    omega
  · change v < (v-1+1)^2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ v)]
    rw [sq]
    exact lt_mul_of_one_lt_right (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_mse_548549_R1.H2 := by
  intro hs hc
  let A (d : ℕ) : Set ℕ := {n | 1 ≤ n ∧ (ddd d n).Prime}
  have hunion : (A 2 ∪ A 6 ∪ A 8).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨B, hB⟩ := hc N
    let S : Set ℕ := {v | ∃ d : ℕ, (d = 2 ∨ d = 6 ∨ d = 8) ∧
      ∃ n, N < n ∧ v = ddd d n ∧ B < v.minFac}
    obtain ⟨T, hT, hperiod⟩ := hs B
    have hk : N+2 ≤ (N+2)*T := Nat.le_mul_of_pos_right _ hT
    have hne : S.Nonempty := ⟨_, 2, Or.inl rfl, (N+2)*T-1, by omega, rfl,
      hperiod (N+2) (by omega) 2 (Or.inl rfl)⟩
    obtain ⟨d, hd, n, hn, hv, hrough⟩ := (csInf_mem hne : sInf S ∈ S)
    have hdpos : 0 < d := by rcases hd with rfl|rfl|rfl <;> decide
    have htwo := two_le_value hdpos n
    have hp : (ddd d n).Prime := by
      by_contra hcomp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < ddd d n) hcomp
      change sInf S < (B+1)^2 at hB
      rw [hv] at hB hrough
      exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_left (by omega : B+1 ≤ (ddd d n).minFac) 2) hsq)) hB
    have hmem : n ∈ A d := ⟨by omega, hp⟩
    refine ⟨n, ?_, hn⟩
    rcases hd with rfl|rfl|rfl
    · exact Or.inl (Or.inl hmem)
    · exact Or.inl (Or.inr hmem)
    · exact Or.inr hmem
  rcases Set.infinite_union.mp hunion with h|h
  · rcases Set.infinite_union.mp h with h|h
    · exact ⟨2, by decide, by decide, h⟩
    · exact ⟨6, by decide, by decide, h⟩
  · exact ⟨8, by decide, by decide, h⟩

end OMA.R_mse_548549_R1_H2_R1
