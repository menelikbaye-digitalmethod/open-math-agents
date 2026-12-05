import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2

/-!
# McEachen's conjecture for primes congruent to 2 modulo 480059903

Hennyrick's prime-index witness (PR 1354) supplies the factor 480059903 at
the prime 5280658931. The divisibility persists by harshshah1618's recurrence
identity. Following diregoblin's fixed-factor argument (desk note 113360),
it suffices to cover the cofactors before that index. Here the common divisor
of 210 and each cofactor from 2 through 10 covers that entire interval.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R1

open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (prime_mod_three_two x_dvd_succ)
open OMA.R_OeisA135508_conjecture_R1_H2_R2 (dvd_x_of_value value_of_noncoprime)

private theorem persists {d m n : ℕ} (hm : 1 ≤ m) (later : m ≤ n) (hd : d ∣ x m) :
    d ∣ x n := by
  induction n, later using Nat.le_induction with
  | base => exact hd
  | succ n hn ih => exact ih.trans (x_dvd_succ n (by omega))

private theorem prime_witness {r q : ℕ} (hr : r.Prime) (hr5 : 5 < r)
    (residue : r % 3 = 2) (factor : q ∣ r + 2) : q ∣ x r := by
  have three : OMA.R_OeisA135508_conjecture_R1.H1 :=
    fun n hn => persists (m := 4) (by decide) hn (by decide)
  exact dvd_x_of_value (by omega) (le_refl r) (prime_mod_three_two three hr residue (by omega)) factor

private theorem small_factors : 210 ∣ x 47 := by
  have thirty : 30 ∣ x 47 := persists (m := 4) (by decide) (by decide) (by decide)
  have seven : 7 ∣ x 47 := prime_witness (by decide) (by decide) (by decide) (by decide)
  exact (by decide : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd thirty seven

/-- A proper divisor present by index 11q−2 suffices for every cofactor. -/
theorem common_factor_of_early_divisor {N q : ℕ} (large : 47 ≤ q) (proper : q < N)
    (divides : q ∣ N) (early : q ∣ x (11 * q - 2)) : ¬ Nat.Coprime (x (N - 1)) N := by
  obtain ⟨k, hk⟩ := divides
  have two : 2 ≤ k := by
    by_contra! small
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp_all
  by_cases later : 11 ≤ k
  · have bound : 11 * q ≤ N := calc
      11 * q ≤ k * q := Nat.mul_le_mul_right q later
      _ = N := by rw [hk, Nat.mul_comm]
    exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < q)
      (persists (m := 11 * q - 2) (by omega) (by omega) early) ⟨k, hk⟩
  · have hit : 1 < Nat.gcd 210 k := by
      have ten : k ≤ 10 := by omega
      interval_cases k <;> decide
    have stock : 210 ∣ x (N - 1) := persists (m := 47) (by decide) (by omega) small_factors
    have cofactor : k ∣ N := hk ▸ dvd_mul_left k q
    exact Nat.not_coprime_of_dvd_of_dvd hit ((Nat.gcd_dvd_left _ _).trans stock)
      ((Nat.gcd_dvd_right _ _).trans cofactor)

private theorem witness_prime : Nat.Prime 5280658931 := by
  let g : ZMod 5280658931 := 2
  let factors : List ℕ := [2, 5, 1831, 288403]
  have product : 5280658931 - 1 = factors.prod := by decide
  have primes : ∀ f ∈ factors, f.Prime := by
    intro f mem
    simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> norm_num1
  apply lucas_primality 5280658931 g (by dsimp [g]; reduce_mod_char)
  intro q hq divides
  rw [product] at divides
  obtain ⟨f, mem, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp divides
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f mem)).mp hd
  simp only [factors, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> dsimp [g] <;> reduce_mod_char <;> decide

/-- Hennyrick's prime-index criterion at r = 11 · 480059903 − 2. -/
theorem factor_at_witness : 480059903 ∣ x (11 * 480059903 - 2) :=
  prime_witness (r := 5280658931) witness_prime (by decide) (by decide) (by decide)

/-- The full prime progression in the original sequence, including its first prime 2. -/
theorem prime_progression (p : ℕ) (hp : p.Prime) (residue : p % 480059903 = 2) :
    a (p - 1) = p := by
  by_cases first : p = 2
  · subst p
    exact OeisA135508.a_1
  have next : p ≠ 480059905 := by
    rintro rfl
    exact (by norm_num1 : ¬ Nat.Prime 480059905) hp
  have repr : 2 + 480059903 * (p / 480059903) = p := by
    simpa only [residue] using Nat.mod_add_div p 480059903
  have divides : 480059903 ∣ p - 2 := ⟨p / 480059903, by omega⟩
  apply value_of_noncoprime hp (by omega)
  simpa only [Nat.sub_sub] using common_factor_of_early_divisor
    (by decide) (by omega) divides factor_at_witness

/-- The early-divisor case, proved by the finite cofactor argument above. -/
def H1 : Prop :=
  ∀ N q : ℕ, 47 ≤ q → q < N → q ∣ N → q ∣ x (11 * q - 2) → ¬ Nat.Coprime (x (N - 1)) N

/-- Semiprimes still requiring a common factor after both index tests. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) →
    (¬ ∃ q : ℕ, 47 ≤ q ∧ q < p - 2 ∧ q ∣ p - 2 ∧ q ∣ x (11 * q - 2)) →
    ¬ Nat.Coprime (x (p - 3)) (p - 2)

theorem early_divisors : H1 := fun _ _ large proper divides early =>
  common_factor_of_early_divisor large proper divides early

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R2.H1 := by
  intro timely rest p hp five residue composite semiprime noIndex
  by_cases found : ∃ q : ℕ, 47 ≤ q ∧ q < p - 2 ∧ q ∣ p - 2 ∧ q ∣ x (11 * q - 2)
  · obtain ⟨q, large, proper, divides, early⟩ := found
    simpa only [Nat.sub_sub] using timely (p - 2) q large proper divides early
  · exact rest p hp five residue composite semiprime noIndex found

theorem semiprime_iff_remaining : OMA.R_OeisA135508_conjecture_R1_H2_R2.H1 ↔ H2 :=
  ⟨fun parent p hp five residue composite semiprime noIndex _ =>
    parent p hp five residue composite semiprime noIndex, main early_divisors⟩

end OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R1
