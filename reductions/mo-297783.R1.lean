import OMAStatements.S_mo_297783
import Mathlib

/-! Paseman's conjecture splits into the large-prime-factor winning rule and the
jump bound for jumps that skip at least two multiples. -/

namespace OMA.R_mo_297783_R1

open OMA.S_mo_297783

/-- At a positive power of a prime there is only one possible winner. -/
private theorem sieve_prime_power {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sieve (p ^ (a + 1)) = p := by
  have hpMem : p ∈ primeDivisors (p ^ (a + 1)) := by
    have hd := dvd_pow_self p (Nat.succ_ne_zero a)
    simp only [primeDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (pow_pos hp.pos _) hd), hp, hd⟩
  have huniq {q : ℕ} (hq : q ∈ primeDivisors (p ^ (a + 1))) : q = p := by
    simp only [primeDivisors, List.mem_filter, decide_eq_true_eq] at hq
    exact (Nat.prime_dvd_prime_iff_eq hq.2.1 hp).mp (hq.2.1.dvd_of_dvd_pow hq.2.2)
  unfold sieve select
  cases h : (primeDivisors (p ^ (a + 1))).argmin (lastVisit (p ^ (a + 1))) with
  | none =>
    rw [List.argmin_eq_none.mp h] at hpMem
    exact (List.not_mem_nil hpMem).elim
  | some q =>
    have hq : q ∈ (primeDivisors (p ^ (a + 1))).argmin (lastVisit (p ^ (a + 1))) := by
      simp [h]
    exact huniq (List.argmin_mem hq)

/-- The factor of the prime in the squared jump inequality can be canceled. -/
private theorem jump_bound_iff {p k l : ℕ} (hp : 0 < p) :
    (l * p - k * p) ^ 2 < 16 * (k * p) ↔ (l - k) ^ 2 * p < 16 * k := by
  rw [← Nat.sub_mul, mul_pow, pow_two p, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_lt_mul_right hp

/-- A missed multiple lies strictly between two consecutive visits of its prime. -/
private theorem visits_around {p M : ℕ} (hp : p.Prime) (hM : 2 ≤ M)
    (hmiss : sieve (M * p) ≠ p) :
    ∃ k l : ℕ, 0 < k ∧ k < M ∧ M < l ∧
      sieve (k * p) = p ∧ sieve (l * p) = p ∧
      ∀ j : ℕ, k < j → j < l → sieve (j * p) ≠ p := by
  let k := Nat.findGreatest (fun j ↦ sieve (j * p) = p) (M - 1)
  have hfirst : sieve (1 * p) = p := by simpa using sieve_prime_power hp 0
  have hk : 0 < k :=
    Nat.findGreatest_pos.2 ⟨1, Nat.one_pos, by omega, hfirst⟩
  have ⟨hkM, hwin, hbefore⟩ := (Nat.findGreatest_eq_iff.mp
    (rfl : Nat.findGreatest (fun j ↦ sieve (j * p) = p) (M - 1) = k))
  have hex : ∃ j : ℕ, M < j ∧ sieve (j * p) = p := by
    refine ⟨p ^ M, Nat.lt_pow_self hp.one_lt, ?_⟩
    rw [← pow_succ]
    exact sieve_prime_power hp M
  let l := Nat.find hex
  have ⟨hMl, hl⟩ := Nat.find_spec hex
  refine ⟨k, l, hk, by omega, hMl, hwin hk.ne', hl, ?_⟩
  intro j hjk hjl hj
  rcases lt_trichotomy j M with h | rfl | h
  · exact hbefore hjk (by omega) hj
  · exact hmiss hj
  · exact Nat.find_min hex hjl ⟨h, hj⟩

/-- A sufficiently large prime factor wins the visit at its multiple. -/
def H1 : Prop :=
  ∀ p M : ℕ, p.Prime → 2 ≤ M → 4 * (M - 1) ≤ p → sieve (p * M) = p

/-- The jump bound holds when at least two intervening multiples are skipped. -/
def H2 : Prop :=
  ∀ p k l : ℕ, p.Prime → 0 < k → k + 3 ≤ l →
    sieve (k * p) = p → sieve (l * p) = p →
    (∀ j : ℕ, k < j → j < l → sieve (j * p) ≠ p) →
    (l - k) ^ 2 * p < 16 * k

section Reduction

/-- The two conditions are jointly equivalent to the full jump bound. -/
private theorem conjecture_iff : Conjecture ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro p M hp hM hlarge
      by_contra hmiss
      have hmiss' : sieve (M * p) ≠ p := by simpa only [mul_comm M p] using hmiss
      obtain ⟨k, l, hk, hkM, hMl, hstart, hend, hgap⟩ := visits_around hp hM hmiss'
      have hbound := (jump_bound_iff hp.pos).1 (h p k l hp hk (by omega) hstart hend hgap)
      have hsquare : 4 ≤ (l - k) ^ 2 := by
        have htwo : 2 ≤ l - k := by omega
        simpa [pow_two] using Nat.mul_le_mul htwo htwo
      have hcontra : 16 * k ≤ (l - k) ^ 2 * p := calc
        16 * k ≤ 16 * (M - 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (4 * (M - 1)) := by ring
        _ ≤ 4 * p := Nat.mul_le_mul_left _ hlarge
        _ ≤ _ := Nat.mul_le_mul_right _ hsquare
      exact (not_le_of_gt hbound) hcontra
    · intro p k l hp hk hlong hstart hend hgap
      exact (jump_bound_iff hp.pos).1 (h p k l hp hk (by omega) hstart hend hgap)
  · rintro ⟨h₁, h₂⟩ p k l hp hk hskip hstart hend hgap
    apply (jump_bound_iff hp.pos).2
    by_cases hlong : k + 3 ≤ l
    · exact h₂ p k l hp hk hlong hstart hend hgap
    · have hsmall : p < 4 * k := by
        by_contra! hlarge
        have hwin := h₁ p (k + 1) hp (by omega) (by simpa using hlarge)
        exact hgap (k + 1) (by omega) hskip (by simpa only [mul_comm (k + 1) p] using hwin)
      have htwo : l - k = 2 := by omega
      rw [htwo]
      omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_297783.main := by
  intro h₁ h₂
  exact ⟨fun _ ↦ conjecture_iff.mpr ⟨h₁, h₂⟩, fun _ ↦ trivial⟩

end Reduction
end OMA.R_mo_297783_R1
