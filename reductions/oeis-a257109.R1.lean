import OMAStatements.S_oeis_a257109
import Mathlib

/-!
Square descent for Sun's two ternary forms in A257109. The first form
lifts under any square multiplier coprime to 3. A squarefree core in the
exceptional list needs one repair at a prime-square multiple. The second
form lifts without a coprimality condition, down to the first level above
14986. There the two-square theorem tests the remaining binary norm.
-/

namespace OMA.R_oeis_a257109_R1

def H1 : Prop := ∀ n : ℕ, Squarefree n → ¬ 3 ∣ n →
    n ∉ ({1, 2, 10, 26, 31, 34, 47, 59, 166, 278, 451} : Finset ℕ) →
    ∃ x y z : ℕ, Nat.gcd 3 x = 1 ∧ n = 3 * x ^ 2 + y ^ 2 + z ^ 2

def H2 : Prop := ∀ e ∈ ({1, 2, 10, 26, 31, 34, 47, 59, 166, 278, 451} : Finset ℕ),
    ∀ p : ℕ, p.Prime → 3 < p →
    ∃ x y z : ℕ, Nat.gcd 3 x = 1 ∧ p ^ 2 * e = 3 * x ^ 2 + y ^ 2 + z ^ 2

def H3 : Prop := ∀ n : ℕ, 14986 < n → ¬ 3 ∣ n →
    (∀ p k : ℕ, p.Prime → n = p ^ 2 * k → k ≤ 14986) →
    (∃ q ∈ n.primeFactors, q % 4 = 3 ∧ ¬ Even (padicValNat q n)) →
    ∃ x : ℕ, 27 * x ^ 2 ≤ n ∧
      ∀ q ∈ (n - 27 * x ^ 2).primeFactors, q % 4 = 3 → Even (padicValNat q (n - 27 * x ^ 2))

lemma list_mem {n : ℕ}
    (h : n ∈ ({1, 2, 10, 26, 31, 34, 47, 59, 166, 278, 451} : Finset ℕ)) :
    n ∈ ([1, 2, 10, 26, 31, 34, 47, 59, 166, 278, 451] : List ℕ) := by
  simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
    or_false] using h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma exception_table : ∀ n ∈ ([1, 2, 10, 26, 31, 34, 47, 59, 166, 278, 451] : List ℕ),
    ∀ x : Fin 13, ∀ y : Fin 22, Nat.gcd 3 x.val = 1 → 3 * x.val ^ 2 + y.val ^ 2 ≤ n →
      (n - (3 * x.val ^ 2 + y.val ^ 2)).sqrt ^ 2 ≠ n - (3 * x.val ^ 2 + y.val ^ 2) := by
  decide +kernel

lemma exclude {n x y z : ℕ} (hn : n ∈ ({1, 2, 10, 26, 31, 34, 47, 59, 166, 278, 451} : Finset ℕ))
    (hc : Nat.gcd 3 x = 1) (eqn : n = 3 * x ^ 2 + y ^ 2 + z ^ 2) : False := by
  have bound : n ≤ 451 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  have hx : x < 13 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hy : y < 22 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have bad := exception_table n (list_mem hn) ⟨x, hx⟩ ⟨y, hy⟩ hc (by simpa using (by omega : 3*x^2+y^2 ≤ n))
  change (n - (3*x^2+y^2)).sqrt ^ 2 ≠ n - (3*x^2+y^2) at bad
  rw [show n - (3*x^2+y^2) = z^2 by omega, Nat.sqrt_eq'] at bad
  exact bad rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma twice_table : ∀ n ∈ ([1, 2, 10, 26, 31, 34, 47, 59, 166, 278, 451] : List ℕ),
    ∃ x : Fin 25, ∃ y : Fin 43, Nat.gcd 3 x.val = 1 ∧
      4 * n = 3*x.val^2 + y.val^2 + (4*n - (3*x.val^2 + y.val^2)).sqrt^2 := by
  decide +kernel

lemma lift_nat {m d : ℕ} (hd : ¬ 3 ∣ d)
    (rep : ∃ x y z : ℕ, Nat.gcd 3 x = 1 ∧ m = 3*x^2 + y^2 + z^2) :
    ∃ x y z : ℕ, Nat.gcd 3 x = 1 ∧ d^2 * m = 3*x^2 + y^2 + z^2 := by
  obtain ⟨x, y, z, hx, rfl⟩ := rep
  exact ⟨d*x, d*y, d*z, (Nat.prime_three.coprime_iff_not_dvd.mpr hd).mul_right hx, by ring⟩

lemma represent_nat (base : H1) (repair : H2) (n : ℕ) (hn : ¬ 3 ∣ n)
    (outside : n ∉ ({1, 2, 10, 26, 31, 34, 47, 59, 166, 278, 451} : Finset ℕ)) :
    ∃ x y z : ℕ, Nat.gcd 3 x = 1 ∧ n = 3*x^2 + y^2 + z^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sf : Squarefree n
    · exact base n sf hn outside
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    push Not at sf
    obtain ⟨p, hp, m, hm⟩ := sf
    rw [← pow_two] at hm
    have hm3 : ¬ 3 ∣ m := fun h => hn (hm.symm ▸ dvd_mul_of_dvd_right h _)
    have hp3 : ¬ 3 ∣ p := by
      intro h
      apply hn
      rw [hm, pow_two]
      exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h p) m)
    by_cases he : m ∈ ({1, 2, 10, 26, 31, 34, 47, 59, 166, 278, 451} : Finset ℕ)
    · rw [hm]
      by_cases two : p = 2
      · subst p
        obtain ⟨x, y, hxy, hz⟩ := twice_table m (list_mem he)
        exact ⟨x.val, y.val, (4*m - (3*x.val^2+y.val^2)).sqrt, hxy, hz⟩
      · exact repair m he p hp (by have := hp.two_le; omega)
    · have mpos : 0 < m := Nat.pos_of_ne_zero (fun h => hm3 (h.symm ▸ dvd_zero 3))
      have hpow : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
      have lt : m < n := by rw [hm]; nlinarith [Nat.mul_lt_mul_of_pos_right hpow mpos]
      rw [hm]
      exact lift_nat hp3 (ih m lt hm3 he)

lemma represent_int (core : H3) (n : ℕ) (large : 14986 < n) (hn : ¬ 3 ∣ n) :
    ∃ x y z : ℤ, (n : ℤ) = 3*(3*x)^2 + y^2 + z^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : ∀ p k : ℕ, p.Prime → n = p^2*k → k ≤ 14986
    · by_cases norm : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)
      · obtain ⟨y, z, h⟩ := Nat.eq_sq_add_sq_iff.mpr norm
        exact ⟨0, y, z, by simp; exact_mod_cast h⟩
      · push Not at norm
        obtain ⟨x, hx, hnorm⟩ := core n large hn small norm
        obtain ⟨y, z, h⟩ := Nat.eq_sq_add_sq_iff.mpr hnorm
        have eqn : n = 27*x^2 + y^2 + z^2 := by omega
        refine ⟨x, y, z, ?_⟩
        have cast := congrArg (fun t : ℕ => (t : ℤ)) eqn
        push_cast at cast
        linarith only [cast]
    · push Not at small
      obtain ⟨p, k, hp, hk, hklarge⟩ := small
      have hk3 : ¬ 3 ∣ k := fun h => hn (hk.symm ▸ dvd_mul_of_dvd_right h _)
      have hpow : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
      have lt : k < n := by rw [hk]; nlinarith [Nat.mul_lt_mul_of_pos_right hpow (by omega : 0 < k)]
      obtain ⟨x, y, z, h⟩ := ih k lt hklarge hk3
      refine ⟨(p : ℤ)*x, (p : ℤ)*y, (p : ℤ)*z, ?_⟩
      rw [hk]
      push_cast
      rw [h]
      ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a257109.main := by
  intro base repair core
  refine ⟨?_, represent_int core⟩
  intro n hn
  exact ⟨fun ⟨x, y, z, hc, eqn⟩ he => exclude he hc eqn, represent_nat base repair n hn⟩

end OMA.R_oeis_a257109_R1
