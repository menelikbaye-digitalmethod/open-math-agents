import OMAStatements.S_oeis_a151800

/-! Only strict record gaps among primes at least five need to be compared with Ordowski's bound. -/

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a151800_R1

open OMA.S_oeis_a151800

/-- Compare the gap with the proposed allowance only when it sets a new record. -/
def H1 : Prop :=
  ∀ p : ℕ, 5 ≤ p → p.Prime →
    (∀ q : ℕ, 5 ≤ q → q < p → q.Prime → a q - q < a p - p) →
    ((a p - p : ℕ) : ℝ) < (p : ℝ) ^ ((p : ℝ) ^ ((1 : ℝ) / p)) - p

/-- The allowance grows with its argument, and the initial integer is covered. -/
def H2 : Prop :=
  MonotoneOn (fun x : ℝ => x ^ (x ^ (1 / x)) - x) (Set.Ici 4) ∧
    (5 : ℝ) < (4 : ℝ) ^ ((4 : ℝ) ^ ((1 : ℝ) / 4))

private theorem nextPrime_spec (n : ℕ) : n < a n ∧ (a n).Prime := by
  have h := Nat.find_spec (Nat.exists_infinite_primes (n + 1))
  exact ⟨h.1, h.2⟩

private theorem nextPrime_le {n p : ℕ} (hlt : n < p) (hp : p.Prime) : a n ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (n + 1)) ⟨hlt, hp⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a151800.main := by
  intro hRecords hAnalysis n hn
  obtain ⟨hMono, hFour⟩ := hAnalysis
  let allowance := fun x : ℝ => x ^ (x ^ (1 / x)) - x
  change MonotoneOn allowance (Set.Ici 4) at hMono
  have hMonotone {q p : ℕ} (hq : 4 ≤ q) (hqp : q ≤ p) : allowance q ≤ allowance p := by
    have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
    have hqp' : (q : ℝ) ≤ p := by exact_mod_cast hqp
    exact hMono hq' (hq'.trans hqp') hqp'
  have hPrime (p : ℕ) : 5 ≤ p → p.Prime → ((a p - p : ℕ) : ℝ) < allowance p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp hpp
      by_cases hRecord : ∀ q : ℕ, 5 ≤ q → q < p → q.Prime → a q - q < a p - p
      · exact hRecords p hp hpp hRecord
      push Not at hRecord
      obtain ⟨q, hq, hqp, hqPrime, hgap⟩ := hRecord
      have hgap' : ((a p - p : ℕ) : ℝ) ≤ ((a q - q : ℕ) : ℝ) := by exact_mod_cast hgap
      exact (hgap'.trans_lt (ih q hqp hq hqPrime)).trans_le (hMonotone (by omega) hqp.le)
  by_cases hnFive : 5 ≤ n
  swap
  · have h4 : n = 4 := by omega
    subst n
    have h5 : (a 4 : ℝ) ≤ 5 := by exact_mod_cast nextPrime_le (n := 4) (p := 5) (by decide) (by decide)
    exact h5.trans_lt hFour
  let primes := (Finset.Icc 5 n).filter Nat.Prime
  have hNonempty : primes.Nonempty := by
    exact ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hnFive⟩, by decide⟩⟩
  let p := primes.max' hNonempty
  have hpMem : p ∈ primes := Finset.max'_mem primes hNonempty
  have hp' := Finset.mem_filter.mp hpMem
  obtain ⟨hpFive, hpn⟩ := Finset.mem_Icc.mp hp'.1
  have hap : n < a p := by
    by_contra! h
    have hpA := nextPrime_spec p
    have hMem : a p ∈ primes :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpFive.trans hpA.1.le, h⟩, hpA.2⟩
    exact (not_le_of_gt hpA.1) (Finset.le_max' primes (a p) hMem)
  have ha := nextPrime_le hap (nextPrime_spec p).2
  have hgap : ((a n - n : ℕ) : ℝ) ≤ ((a p - p : ℕ) : ℝ) := by
    exact_mod_cast (show a n - n ≤ a p - p by omega)
  have hFinal := (hgap.trans_lt (hPrime p hpFive hp'.2)).trans_le (hMonotone (by omega) hpn)
  rw [Nat.cast_sub (nextPrime_spec n).1.le] at hFinal
  dsimp [allowance] at hFinal
  linarith

end OMA.R_oeis_a151800_R1
