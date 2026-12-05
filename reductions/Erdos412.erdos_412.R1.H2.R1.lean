import OMAReductions.R_Erdos412_erdos_412_R1

-- Reduction Erdos412.erdos_412.R1.H2.R1 of step Erdos412.erdos_412.R1.H2
-- Credit: @Alewawa

/-! A reduction using the parity of the sum of divisors. -/

namespace OMA.R_Erdos412_erdos_412_R1_H2_R1

open ArithmeticFunction.sigma

/-- Every orbit confined to odd squares meets an orbit starting at an even seed. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ k : ℕ, Odd ((σ 1)^[k] n) ∧ IsSquare ((σ 1)^[k] n)) →
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧
      ∃ i j : ℕ, (σ 1)^[i] n = (σ 1)^[j] m

/-- Every even seed at least 2 has an orbit that meets the orbit of 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∃ i j : ℕ, (σ 1)^[i] n = (σ 1)^[j] 2

private theorem even_sigma_of_odd_nonsquare {n : ℕ} (hn : Odd n)
    (hs : ¬ IsSquare n) : Even (σ 1 n) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ArithmeticFunction.sigma_one_apply, Nat.cast_sum,
    ← Nat.sum_divisorsAntidiagonal (fun a _ => (a : ZMod 2))]
  have odd_factor (a : ℕ × ℕ) (ha : a ∈ n.divisorsAntidiagonal) :
      (a.1 : ZMod 2) = 1 :=
    ZMod.natCast_eq_one_iff_odd.mpr
      (hn.of_dvd_nat (Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal ha)))
  refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
  · intro a ha
    rw [odd_factor a ha, odd_factor a.swap (Nat.swap_mem_divisorsAntidiagonal.mpr ha)]
    decide
  · intro a ha _ hfix
    have heq : a.2 = a.1 := congrArg Prod.fst hfix
    exact hs ⟨a.1, by simpa only [heq] using (Nat.mem_divisorsAntidiagonal.mp ha).1.symm⟩
  · intro a ha
    exact Nat.swap_mem_divisorsAntidiagonal.mpr ha
  · intro a _
    exact Prod.swap_swap a

private theorem two_le_iterate_sigma {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    2 ≤ (σ 1)^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans ?_
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors_self _ (by omega))

theorem main : H1 → H2 → OMA.R_Erdos412_erdos_412_R1.H2 := by
  intro h1 h2 n hn
  have hmeet : ∃ m : ℕ, 2 ≤ m ∧ Even m ∧
      ∃ i j : ℕ, (σ 1)^[i] n = (σ 1)^[j] m := by
    by_cases h : ∃ k : ℕ, Even ((σ 1)^[k] n)
    · obtain ⟨k, hk⟩ := h
      exact ⟨_, two_le_iterate_sigma hn k, hk, k, 0, rfl⟩
    · have hodd (k : ℕ) : Odd ((σ 1)^[k] n) :=
        Nat.not_even_iff_odd.mp (fun hk => h ⟨k, hk⟩)
      apply h1 n hn
      intro k
      refine ⟨hodd k, ?_⟩
      by_contra hs
      apply h
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact even_sigma_of_odd_nonsquare (hodd k) hs
  obtain ⟨m, hm, heven, i, j, hij⟩ := hmeet
  obtain ⟨u, v, huv⟩ := h2 m hm heven
  let k := max j u
  refine ⟨k - j + i, k - u + v, ?_⟩
  calc
    (σ 1)^[k - j + i] n = (σ 1)^[k] m := by
      rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (le_max_left j u)]
    _ = (σ 1)^[k - u + v] 2 := by
      rw [Function.iterate_add_apply, ← huv, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (le_max_right j u)]

end OMA.R_Erdos412_erdos_412_R1_H2_R1
