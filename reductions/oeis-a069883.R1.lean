import OMAStatements.S_oeis_a069883

-- Reduction oeis-a069883.R1 of A069883: Smallest nontrivial palindromic n-th perfect power (a(n) >1 for n>1).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a069883_R1

open OMA.S_oeis_a069883

-- Nontrivial palindromic perfect powers occur at only bounded prime exponents.
def H1 : Prop :=
  ∃ P : ℕ, ∀ p k : ℕ, p.Prime → 1 < k → IsPalindromicPower p k → p ≤ P

-- For each fixed prime, the exponents which are powers of that prime have bounded height.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ E : ℕ, ∀ j k : ℕ, 1 < k → IsPalindromicPower (p ^ j) k → j ≤ E

lemma power_of_divisor {d n k : ℕ} (hd : d ∣ n) (hk : IsPalindromicPower n k) :
    IsPalindromicPower d k := by
  obtain ⟨hpal, m, rfl⟩ := hk
  obtain ⟨j, rfl⟩ := hd
  exact ⟨hpal, m ^ j, by rw [Nat.mul_comm d j, pow_mul]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069883.main := by
  classical
  rintro ⟨P, hP⟩ heights
  have choices : ∀ p : ℕ, ∃ E : ℕ,
      p.Prime → ∀ j k : ℕ, 1 < k → IsPalindromicPower (p ^ j) k → j ≤ E := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨E, hE⟩ := heights p hp
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose bound hbound using choices
  let E := (Finset.range (P + 1)).sup bound
  let cap := P.factorial ^ E
  have hcap : 0 < cap := pow_pos (Nat.factorial_pos P) _
  have support_bound {n k : ℕ} (hn : 0 < n) (hk : 1 < k)
      (hpal : IsPalindromicPower n k) : n ≤ cap := by
    apply Nat.le_of_dvd hcap
    apply (Nat.factorization_prime_le_iff_dvd hn.ne' hcap.ne').mp
    intro p hp
    by_cases hpn : p ∣ n
    · have hpP := hP p k hp hk (power_of_divisor hpn hpal)
      have hpow : p ^ n.factorization p ∣ n :=
        (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
      have hexp := hbound p hp (n.factorization p) k hk (power_of_divisor hpow hpal)
      have hsup : bound p ≤ E := Finset.le_sup (f := bound) (Finset.mem_range.mpr (by omega))
      have hfac : 1 ≤ P.factorial.factorization p :=
        (hp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero P)).mp (Nat.dvd_factorial hp.pos hpP)
      calc
        n.factorization p ≤ E := hexp.trans hsup
        _ ≤ E * P.factorial.factorization p := by
          simpa only [mul_one] using Nat.mul_le_mul_left E hfac
        _ = cap.factorization p := by simp [cap, Nat.factorization_pow]
    · simp [Nat.factorization_eq_zero_of_not_dvd hpn]
  refine ⟨(Finset.range (cap + 1)).sup a, ?_⟩
  intro n hn
  let feasible : Set ℕ := {k : ℕ | IsPalindromicPower n k ∧ (1 < k ∨ (n = 1 ∧ k = 1))}
  by_cases h : feasible.Nonempty
  · obtain ⟨k, hk, hcase⟩ := h
    have hle : n ≤ cap := by
      rcases hcase with hgt | ⟨hOne, _⟩
      · exact support_bound hn hgt hk
      · omega
    exact Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
  · change sInf feasible ≤ _
    simp [Set.not_nonempty_iff_eq_empty.mp h]

end OMA.R_oeis_a069883_R1
