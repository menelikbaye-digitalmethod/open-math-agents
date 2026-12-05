import OMAStatements.S_mo_374173

namespace OMA.R_mo_374173_R1

open OMA.S_mo_374173 Finset Finset.Nat

/-!
Credit: @Katsurado

At the first prime power, Lucas' theorem makes the images finite digit
product sets. H1 proposes that a prime already excludes every index apart
from the nine known universal numbers and eight exceptions. This is a
stronger, unproved first-power sieve conjecture. H2 is a separate, finite
calculation at prime squares for those eight exceptions.

For every exponent, the argument below proves that one period of length
p^(a + floor(log_p k)) suffices. This is the classical binomial period
of Kwong, Minimum periods of binomial coefficients modulo M (1989).
-/

/-- Outside the two lists there is a missing residue at the first power. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k →
    k ∉ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ) →
    k ∉ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ) →
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ∧
      ∀ n < p ^ (1 + Nat.log p k), ¬ Nat.ModEq p (n.choose k) r

/-- Finite prime-square tests on the eight remaining indices. -/
def H2 : Prop :=
  ∀ k ∈ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ),
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ^ 2 ∧
      ∀ n < p ^ (2 + Nat.log p k), ¬ Nat.ModEq (p ^ 2) (n.choose k) r

private theorem choose_period (p a k n : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Nat.ModEq (p^a) (n.choose k) ((n % (p^(a + Nat.log p k))).choose k) := by
  let T := p^(a + Nat.log p k)
  have hkT : k < T := (Nat.lt_pow_succ_log_self hp.one_lt k).trans_le
    (Nat.pow_le_pow_right hp.pos (show (Nat.log p k).succ ≤ a + Nat.log p k by omega))
  have divides (j : ℕ) (hj : j ≠ 0) (hjk : j ≤ k) : p^a ∣ T.choose j := by
    have hjT : j ≤ T := hjk.trans hkT.le
    have hval : j.factorization p ≤ Nat.log p k := Nat.le_log_of_pow_le hp.one_lt
      ((Nat.le_of_dvd (show 0 < j by omega) ((hp.pow_dvd_iff_le_factorization hj).2 le_rfl)).trans hjk)
    apply (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hjT).ne').2
    dsimp [T]
    rw [Nat.factorization_choose_prime_pow hp hjT hj]
    omega
  have step (t : ℕ) : Nat.ModEq (p^a) ((T+t).choose k) (t.choose k) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.add_choose_eq, sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Nat.cast_sum, Nat.cast_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hzero
      have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
      rw [(ZMod.natCast_eq_zero_iff _ _).2 (divides j hzero hjk), zero_mul]
    · simp
  have repeat_step (s t : ℕ) : Nat.ModEq (p^a) ((T*s+t).choose k) (t.choose k) := by
    induction s with
    | zero => simp [Nat.ModEq]
    | succ s ih =>
      rw [Nat.mul_succ, show T*s+T+t=T+(T*s+t) by omega]
      exact (step _).trans ih
  have h := repeat_step (n/T) (n%T)
  rwa [Nat.add_comm (T*(n/T)), Nat.mod_add_div] at h

theorem main : H1 → H2 → type_of% @OMA.S_mo_374173.main := by
  intro first square k hk hu
  by_contra outside
  have rule_out (p a r : ℕ) (hp : p.Prime) (hle : p ≤ k) (ha : 0 < a)
      (miss : ∀ n < p^(a+Nat.log p k), ¬ Nat.ModEq (p^a) (n.choose k) r) : False := by
    obtain ⟨n, hn⟩ := hu p hp hle a r
    exact miss _ (Nat.mod_lt _ (pow_pos hp.pos _)) ((choose_period p a k n hp ha).symm.trans hn)
  by_cases exceptional : k ∈ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ)
  · obtain ⟨p, r, hp, hle, _, miss⟩ := square k exceptional
    exact rule_out p 2 r hp hle (by decide) miss
  · obtain ⟨p, r, hp, hle, _, miss⟩ := first k hk outside exceptional
    exact rule_out p 1 r hp hle (by decide) (by simpa only [pow_one] using miss)

end OMA.R_mo_374173_R1
