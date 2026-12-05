import FormalConjectures.OEIS.«237348»

-- Credit: @perturbedmuffin

/-!
Extend the second prime index to all integers j in the same
prime-counting fibre. The first test is constant throughout the fibre,
and the second test is an ordinary shifted-prime test at rank j.
A prime point j in a successful fibre gives the nested prime index.
This separates ordinary shifted-prime supply, incidence across fibres,
and sampling at their prime endpoints.
-/

namespace OMA.R_OeisA237348_conjecture_2_R2

private def threshold : Fin 10 → ℕ := ![2, 11, 4, 15, 31, 4, 2, 77, 4, 7]

private def shift (d : Fin 10) : ℕ := 2 * (d.val + 1)

private noncomputable def rankPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

private noncomputable def firstRanks (d : Fin 10) (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun k => (rankPrime k + shift d).Prime

private noncomputable def fibres (d : Fin 10) (n : ℕ) : Finset ℕ :=
  (Finset.Ico 2 (rankPrime n)).filter fun j =>
    let m := Nat.primeCounting j
    0 < m ∧ m < n ∧ (rankPrime (n - m) + shift d).Prime ∧
      (rankPrime j + shift d).Prime

private noncomputable def primePoints (d : Fin 10) (n : ℕ) : Finset ℕ :=
  (fibres d n).filter Nat.Prime

private theorem rank_at_prime {j : ℕ} (hp : j.Prime) :
    rankPrime (Nat.primeCounting j) = j := by
  have hcount : Nat.primeCounting j = Nat.count Nat.Prime j + 1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ]
    simp [hp]
  rw [rankPrime, hcount, Nat.add_sub_cancel, Nat.nth_count hp]

/-- Ordinary shifted prime pairs have positive supply on the rank scale
with logarithmic loss. -/
def H1 : Prop := ∃ C : ℕ, ∀ (d : Fin 10) (n : ℕ), threshold d < n →
  n ≤ C * (n.log2 + 1) * (firstRanks d n).card

/-- The interval fibres of prime counting retain a fixed proportion of
the ordinary shifted-prime supply when the second shift is tested. -/
def H2 : Prop := ∃ K : ℕ, ∀ (d : Fin 10) (n : ℕ), threshold d < n →
  (firstRanks d n).card ≤ K * (fibres d n).card

/-- Prime endpoints capture a share of the successful fibre points with
at most a squared logarithmic loss. -/
def H3 : Prop := ∃ D : ℕ, ∀ (d : Fin 10) (n : ℕ), threshold d < n →
  (fibres d n).card ≤ D * (n.log2 + 1) ^ 2 * (primePoints d n).card

theorem main : H1 → H2 → H3 → type_of% @OeisA237348.conjecture_2 := by
  intro hfirst hfibres hprime d n hn
  change threshold d < n at hn
  obtain ⟨C, hC⟩ := hfirst
  obtain ⟨K, hK⟩ := hfibres
  obtain ⟨D, hD⟩ := hprime
  have ha : 0 < (firstRanks d n).card := by
    by_contra! h
    have hz : (firstRanks d n).card = 0 := by omega
    have hbound := hC d n hn
    rw [hz, Nat.mul_zero] at hbound
    omega
  have hf : 0 < (fibres d n).card := by
    by_contra! h
    have hz : (fibres d n).card = 0 := by omega
    have hbound := hK d n hn
    rw [hz, Nat.mul_zero] at hbound
    omega
  have hp : 0 < (primePoints d n).card := by
    by_contra! h
    have hz : (primePoints d n).card = 0 := by omega
    have hbound := hD d n hn
    rw [hz, Nat.mul_zero] at hbound
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
  obtain ⟨hjf, hjp⟩ := Finset.mem_filter.mp hj
  obtain ⟨_, hmpos, hmn, hp₁, hp₂⟩ := Finset.mem_filter.mp hjf
  refine ⟨n - Nat.primeCounting j, Nat.primeCounting j, by omega, hmpos, by omega, hp₁, ?_⟩
  change (rankPrime (rankPrime (Nat.primeCounting j)) + shift d).Prime
  rw [rank_at_prime hjp]
  exact hp₂

end OMA.R_OeisA237348_conjecture_2_R2
