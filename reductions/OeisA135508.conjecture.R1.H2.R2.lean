import OMAReductions.R_OeisA135508_conjecture_R1

/-!
# Divisors at composite indices in McEachen's recurrence

harshshah1618's reduction R1 supplies the recurrence multiplier and prime-input
criterion. MattGaiser's R2 uses persistence of divisibility. MacChan1203
observed the square multiplier in note 145944. diregoblin gave the full
prime-square case and a restriction on composite indices for close semiprimes
in note 113360. Here any earlier d supported on the prime factors of p−2
can be used. Hennyrick's prime-index witness (PR 1354) introduces a divisor
through a known value a(t−1) = t at a prime t > 5 congruent to 2 modulo 3.
The transfer below accepts any such sequence value. For the least factor
480059903, Hennyrick's earlier test also applies at the prime 5280658931.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2

open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (a_eq_div_gcd prime_target_iff x_dvd_succ x_succ_fact)

private theorem x_dvd_later {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : x m ∣ x n := by
  induction n, hmn using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n h ih => exact ih.trans (x_dvd_succ n (by omega))

/-- A prime shared with N persists to every term from index d onward. -/
theorem common_factor_by {N d n : ℕ} (hd : 2 ≤ d) (by_index : d ≤ n)
    (support : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ N)
    (shift : 1 < Nat.gcd (d + 2) N) : ¬ Nat.Coprime (x n) N := by
  have prior : 1 ≤ d - 1 := by omega
  by_cases clear : Nat.Coprime (x (d - 1)) d
  · have step := x_succ_fact (d - 1) prior
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d), clear.gcd_eq_one, Nat.div_one,
      Nat.add_comm 2 d] at step
    have enters : d + 2 ∣ x d := by rw [step]; exact dvd_mul_left _ _
    exact Nat.not_coprime_of_dvd_of_dvd shift
      (((Nat.gcd_dvd_left _ _).trans enters).trans (x_dvd_later (by omega) by_index))
      (Nat.gcd_dvd_right _ _)
  · obtain ⟨q, hq, hx, hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp clear
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt
      (hx.trans (x_dvd_later prior (by omega))) (support q hq hqd)

/-- The prime-input criterion written in terms of the running product at p−3. -/
theorem value_of_noncoprime {p : ℕ} (hp : p.Prime) (five : 5 ≤ p)
    (common : ¬ Nat.Coprime (x (p - 3)) (p - 2)) : a (p - 1) = p := by
  change Nat.gcd (x (p - 3)) (p - 2) ≠ 1 at common
  have positive := Nat.gcd_pos_of_pos_right (x (p - 3)) (show 0 < p - 2 by omega)
  apply (prime_target_iff hp five).2
  rw [a_eq_div_gcd _ (by omega), show p - 3 + 1 = p - 2 by omega]
  exact ne_of_lt (Nat.div_lt_self (by omega) (by omega))

/-- McEachen's original sequence value from an index strictly before p−2. -/
theorem value_of_index {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (before : d < p - 2)
    (support : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2)
    (shift : 1 < Nat.gcd (d + 2) (p - 2)) : a (p - 1) = p :=
  value_of_noncoprime hp (by omega) (common_factor_by hd (by omega) support shift)

/-- A proper divisor of p−2 automatically meets the prime-support condition. -/
theorem value_of_divisor {p d : ℕ} (hp : p.Prime) (hd : 2 ≤ d) (before : d < p - 2)
    (divides : d ∣ p - 2) (shift : 1 < Nat.gcd (d + 2) (p - 2)) :
    a (p - 1) = p :=
  value_of_index hp hd before (fun _ _ h => h.trans divides) shift

/-- A concrete composite index is 85, with gcd(85+2,2465)=29. -/
theorem small_value : a 2466 = 2467 :=
  value_of_divisor (p := 2467) (d := 85) (by norm_num1) (by decide)
    (by decide) (by decide) (by decide)

/-- Mathlib's Lucas test with the complete prime factorization of the predecessor. -/
private theorem lucas_of_list {p : ℕ} (g : ZMod p) (factors : List ℕ)
    (product : p - 1 = factors.prod) (primes : ∀ f ∈ factors, f.Prime)
    (full : g ^ (p - 1) = 1) (parts : ∀ f ∈ factors, g ^ ((p - 1) / f) ≠ 1) : p.Prime := by
  apply lucas_primality p g full
  intro q hq divides
  rw [product] at divides
  obtain ⟨f, mem, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp divides
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f mem)).mp hd
  exact parts _ mem

theorem large_prime : Nat.Prime 1715357508890911939 := by
  apply lucas_of_list (7 : ZMod 1715357508890911939)
    [2, 3, 3, 3, 3, 13, 23, 1867, 15307, 1239179] (by decide)
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · reduce_mod_char
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

/-- Here d = 1000199 * 1714651 and gcd(d+2,p−2) = 1000213. -/
theorem large_value : a 1715357508890911938 = 1715357508890911939 :=
  value_of_divisor (p := 1715357508890911939) (d := 1000199 * 1714651)
    large_prime (by decide) (by decide) (by decide) (by decide)

/-- Every divisor of t+2 divides x(n) for all n ≥ t once a(t−1) = t is known. -/
theorem dvd_x_of_value {q t n : ℕ} (ht : 2 ≤ t) (later : t ≤ n)
    (value : a (t - 1) = t) (factor : q ∣ t + 2) : q ∣ x n := by
  have step := OMA.R_OeisA135508_conjecture_R1.x_succ_mul_a (t - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), value] at step
  have enters : q ∣ x t := by rw [step]; exact dvd_mul_of_dvd_right factor _
  exact enters.trans (x_dvd_later (by omega) later)

/-- A composite N other than a product of two primes is at least its least factor cubed.
This is the size comparison in MattGaiser's cubic-introduction reduction (PR 8354). -/
theorem minFac_cube_le_of_not_semiprime {N : ℕ} (two : 2 ≤ N) (composite : ¬ N.Prime)
    (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ N = u * v) : N.minFac ^ 3 ≤ N := by
  let q := N.minFac
  let r := N / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have prod : q * r = N := Nat.mul_div_cancel' (Nat.minFac_dvd N)
  have square : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) composite
  have hqr : q ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ hq.pos
    simpa only [← pow_two, prod] using square
  have hr : 2 ≤ r := hq.two_le.trans hqr
  have composite_r : ¬ r.Prime := fun prime => not_two ⟨q, r, hq, prime, prod.symm⟩
  have r_dvd : r ∣ N := by rw [← prod]; exact dvd_mul_left _ _
  have least : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
    ((Nat.minFac_dvd r).trans r_dvd)
  have bound : q ^ 2 ≤ r := (Nat.pow_le_pow_left least 2).trans
    (Nat.minFac_sq_le_self (by omega) composite_r)
  calc
    q ^ 3 = q * q ^ 2 := by ring
    _ ≤ q * r := Nat.mul_le_mul_left q bound
    _ = N := prod

/-- A sequence value strictly before the cube gives a common factor at index N−1. -/
theorem common_factor_of_value_before_cube {N t : ℕ} (two : 2 ≤ N) (composite : ¬ N.Prime)
    (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ N = u * v)
    (ht : 2 ≤ t) (early : t < N.minFac ^ 3) (value : a (t - 1) = t)
    (factor : N.minFac ∣ t + 2) : ¬ Nat.Coprime (x (N - 1)) N := by
  have cube := minFac_cube_le_of_not_semiprime two composite not_two
  exact Nat.not_coprime_of_dvd_of_dvd (Nat.minFac_prime (by omega : N ≠ 1)).one_lt
    (dvd_x_of_value ht (by omega) value factor) (Nat.minFac_dvd N)

/-- Transfer a verified term below the least prime factor's cube to McEachen's value at p−1. -/
theorem value_of_term_before_cube {p t : ℕ} (hp : p.Prime) (five : 5 ≤ p)
    (composite : ¬ (p - 2).Prime) (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v)
    (ht : 2 ≤ t) (early : t < (p - 2).minFac ^ 3) (value : a (t - 1) = t)
    (factor : (p - 2).minFac ∣ t + 2) : a (p - 1) = p := by
  apply value_of_noncoprime hp five
  simpa only [Nat.sub_sub] using
    common_factor_of_value_before_cube (by omega : 2 ≤ p - 2) composite not_two ht early value factor

/-- The fixed least factor divides the shift of the previously verified large value. -/
theorem common_factor_minFac_480059903 {N : ℕ} (two : 2 ≤ N) (composite : ¬ N.Prime)
    (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ N = u * v)
    (least : N.minFac = 480059903) : ¬ Nat.Coprime (x (N - 1)) N := by
  apply common_factor_of_value_before_cube (t := 1715357508890911939) two composite not_two
    (by decide) _ large_value
  · rw [least]; decide
  · rw [least]; decide

/-- McEachen's value throughout the H2 family with least prime factor 480059903. -/
theorem value_minFac_480059903 {p : ℕ} (hp : p.Prime) (five : 5 ≤ p)
    (composite : ¬ (p - 2).Prime)
    (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v)
    (least : (p - 2).minFac = 480059903) : a (p - 1) = p := by
  apply value_of_noncoprime hp five
  simpa only [Nat.sub_sub] using
    common_factor_minFac_480059903 (by omega : 2 ≤ p - 2) composite not_two least

/-- Remaining semiprime predecessors when no qualifying index occurs. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) → ¬ Nat.Coprime (x (p - 3)) (p - 2)

/-- Remaining predecessors with at least three prime factors counted with multiplicity
and least prime factor different from 480059903. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) → (p - 2).minFac ≠ 480059903 →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) → ¬ Nat.Coprime (x (p - 3)) (p - 2)

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1.H2 := by
  intro two more p hp five residue composite
  by_cases found : ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)
  · obtain ⟨d, hd, before, support, shift⟩ := found
    exact common_factor_by hd (by omega) support shift
  · by_cases semi : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v
    · exact two p hp five residue composite semi found
    · by_cases fixed : (p - 2).minFac = 480059903
      · simpa only [Nat.sub_sub] using
          common_factor_minFac_480059903 (by omega : 2 ≤ p - 2) composite semi fixed
      · exact more p hp five residue composite semi fixed found

end OMA.R_OeisA135508_conjecture_R1_H2_R2
