import OMAReductions.R_oeis_a297844_R1

/-! On even inputs with a prime larger than its cofactor, the original divisor
sum becomes twice a prime fifth power times the ordinary fifth-power divisor
sum of the cofactor. Conversely, an even cofactor with an ordinary fifth-power
divisor sum would generate counterexamples with every larger prime. -/

namespace OMA.R_oeis_a297844_R1_H1_R1

open Finset OMA.S_oeis_a297844

def H1 : Prop := ∀ cofactor : ℕ, 2 < cofactor → Even cofactor →
  (∀ small : ℕ, small.Prime → Odd small → cofactor = 2 * small → small % 32 = 31) →
  ∀ root : ℕ, (∑ divisor ∈ cofactor.divisors, divisor ^ 5) ≠ root ^ 5

def H2 : Prop := ∀ root input : ℕ, 1 < input → ¬ input.Prime → Even input →
  (∀ prime cofactor : ℕ, prime.Prime → input = prime * cofactor → prime ≤ cofactor) →
  a input = 2 * root ^ 5 → root.Prime

theorem split_divisors (prime cofactor : ℕ) (primality : prime.Prime) (positive : 0 < cofactor) :
    (prime * cofactor).divisors = cofactor.divisors ∪ cofactor.divisors.image (prime * ·) := by
  ext divisor
  rw [mem_union, mem_image]
  have nonzero := (Nat.mul_pos primality.pos positive).ne'
  constructor
  · intro present
    have divides := (Nat.mem_divisors.mp present).1
    by_cases multiple : prime ∣ divisor
    · obtain ⟨smaller, rfl⟩ := multiple
      exact Or.inr ⟨smaller, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left primality.pos divides,
        positive.ne'⟩, rfl⟩
    · have coprime := (primality.coprime_iff_not_dvd.mpr multiple).symm
      exact Or.inl (Nat.mem_divisors.mpr ⟨coprime.dvd_of_dvd_mul_left divides, positive.ne'⟩)
  · rintro (present | ⟨smaller, present, rfl⟩)
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp present).1.trans (Nat.dvd_mul_left _ _), nonzero⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left prime (Nat.mem_divisors.mp present).1, nonzero⟩

theorem split_disjoint (prime cofactor : ℕ) (positive : 0 < cofactor) (larger : cofactor < prime) :
    Disjoint cofactor.divisors (cofactor.divisors.image (prime * ·)) := by
  rw [Finset.disjoint_left]
  intro divisor present image
  obtain ⟨small, member, rfl⟩ := mem_image.mp image
  have upper := Nat.le_of_dvd positive (Nat.mem_divisors.mp present).1
  have smallPositive := Nat.pos_of_mem_divisors member
  have lower := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < prime) smallPositive) (Nat.dvd_mul_right prime small)
  omega

theorem separated_formula (prime cofactor : ℕ) (primality : prime.Prime)
    (positive : 0 < cofactor) (larger : cofactor < prime) :
    a (prime * cofactor) = 2 * (prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5) := by
  have injective : Function.Injective (prime * ·) := fun _ _ => Nat.eq_of_mul_eq_mul_left primality.pos
  rw [a, split_divisors prime cofactor primality positive, sum_union (split_disjoint prime cofactor positive larger),
    sum_image (fun _ _ _ _ eq => injective eq)]
  have smallSum : (∑ divisor ∈ cofactor.divisors, max divisor (prime * cofactor / divisor) ^ 5) =
      prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5 := by
    calc
      _ = ∑ divisor ∈ cofactor.divisors, prime ^ 5 * (cofactor / divisor) ^ 5 := by
        apply sum_congr rfl
        intro divisor mem
        have div := (Nat.mem_divisors.mp mem).1
        have small := Nat.le_of_dvd positive div
        have nonzero := Nat.pos_of_mem_divisors mem
        have quotientPositive := Nat.div_pos small nonzero
        have lower := Nat.le_of_dvd (Nat.mul_pos primality.pos quotientPositive) (Nat.dvd_mul_right prime (cofactor / divisor))
        rw [Nat.mul_div_assoc prime div, max_eq_right (by omega), mul_pow]
      _ = _ := by rw [← Finset.mul_sum, Nat.sum_div_divisors cofactor (fun divisor => divisor ^ 5)]
  have largeSum : (∑ divisor ∈ cofactor.divisors, max (prime * divisor) (prime * cofactor / (prime * divisor)) ^ 5) =
      prime ^ 5 * ∑ divisor ∈ cofactor.divisors, divisor ^ 5 := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro divisor mem
    have bound := Nat.div_le_self cofactor divisor
    have lower := Nat.le_of_dvd (Nat.mul_pos primality.pos (Nat.pos_of_mem_divisors mem)) (Nat.dvd_mul_right prime divisor)
    rw [Nat.mul_div_mul_left _ _ primality.pos, max_eq_left (by omega), mul_pow]
  rw [smallSum, largeSum, two_mul]

theorem ordinary_separated (prime cofactor : ℕ) (primality : prime.Prime)
    (positive : 0 < cofactor) (larger : cofactor < prime) :
    (∑ divisor ∈ (prime * cofactor).divisors, divisor ^ 5) =
      (1 + prime ^ 5) * ∑ divisor ∈ cofactor.divisors, divisor ^ 5 := by
  have injective : Function.Injective (prime * ·) := fun _ _ => Nat.eq_of_mul_eq_mul_left primality.pos
  rw [split_divisors prime cofactor primality positive, sum_union (split_disjoint prime cofactor positive larger),
    sum_image (fun _ _ _ _ eq => injective eq)]
  simp only [mul_pow, ← Finset.mul_sum]
  ring

theorem fifth_equivalence (prime cofactor root : ℕ) (primality : prime.Prime)
    (positive : 0 < cofactor) (larger : cofactor < prime) :
    a (prime * cofactor) = 2 * root ^ 5 ↔ ∃ smaller : ℕ, root = prime * smaller ∧
      (∑ divisor ∈ cofactor.divisors, divisor ^ 5) = smaller ^ 5 := by
  rw [separated_formula prime cofactor primality positive larger]
  constructor
  · intro equality
    have power := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) equality
    have divides : prime ∣ root ^ 5 := by
      rw [← power]; exact (dvd_pow_self prime (by decide : (5 : ℕ) ≠ 0)).trans (Nat.dvd_mul_right _ _)
    obtain ⟨smaller, rfl⟩ := primality.dvd_of_dvd_pow divides
    rw [mul_pow] at power
    exact ⟨smaller, rfl, Nat.eq_of_mul_eq_mul_left (pow_pos primality.pos _) power⟩
  · rintro ⟨smaller, rfl, form⟩; rw [form, mul_pow]

theorem even_cofactor_obstruction (target : OMA.R_oeis_a297844_R1.H1)
    (cofactor root : ℕ) (nontrivial : 1 < cofactor) (parity : Even cofactor) :
    (∑ divisor ∈ cofactor.divisors, divisor ^ 5) ≠ root ^ 5 := by
  intro fifth
  obtain ⟨prime, lower, primality⟩ := Nat.exists_infinite_primes (cofactor + 1)
  have larger : cofactor < prime := by omega
  have positive : 0 < cofactor := by omega
  have significant : cofactor ^ 5 ≤ ∑ divisor ∈ cofactor.divisors, divisor ^ 5 :=
    Finset.single_le_sum (fun divisor _ => Nat.zero_le (divisor ^ 5)) (Nat.mem_divisors.mpr ⟨dvd_rfl, positive.ne'⟩)
  have rootLarge : root ≠ 1 := by
    intro unit
    rw [fifth, unit, one_pow] at significant
    have bound := Nat.pow_le_pow_left (by omega : 2 ≤ cofactor) 5
    omega
  have equals := (fifth_equivalence prime cofactor (prime * root) primality positive larger).mpr ⟨root, rfl, fifth⟩
  have wanted := target (prime * root) (prime * cofactor) (by nlinarith only [larger, nontrivial])
    (Nat.not_prime_mul primality.ne_one (by omega)) (parity.mul_left _) equals
  exact Nat.not_prime_mul primality.ne_one rootLarge wanted

theorem two_sigma : (∑ divisor ∈ (2 : ℕ).divisors, divisor ^ 5) = 33 := by decide

theorem two_not_fifth (root : ℕ) : 33 ≠ root ^ 5 := by
  intro impossible
  by_cases small : root ≤ 2
  · have bound := Nat.pow_le_pow_left small 5; omega
  · have bound := Nat.pow_le_pow_left (by omega : 3 ≤ root) 5; omega

theorem twice_prime_cofactor (small root : ℕ) (prime : small.Prime) (odd : Odd small)
    (equation : (∑ divisor ∈ (2 * small).divisors, divisor ^ 5) = root ^ 5) : small % 32 = 31 := by
  have greater : 2 < small := by have := prime.two_le; obtain ⟨half, h⟩ := odd; omega
  rw [Nat.mul_comm 2 small, ordinary_separated small 2 prime (by decide) greater, two_sigma, Nat.mul_comm] at equation
  have table : ∀ residue value : Fin 32, residue.val % 2 = 1 →
      33 * (1 + residue.val ^ 5) ≡ value.val ^ 5 [MOD 32] → residue.val = 31 := by decide
  have fromSmall : small ≡ small % 32 [MOD 32] := (Nat.mod_modEq _ _).symm
  have fromRoot : root ≡ root % 32 [MOD 32] := (Nat.mod_modEq _ _).symm
  have transported := ((fromSmall.pow 5).add_left 1).mul_left 33
  have equality : 33 * (1 + (small % 32) ^ 5) ≡ (root % 32) ^ 5 [MOD 32] := by
    apply transported.symm.trans
    rw [equation]; exact fromRoot.pow 5
  apply table ⟨small % 32, Nat.mod_lt _ (by decide)⟩ ⟨root % 32, Nat.mod_lt _ (by decide)⟩ _ equality
  obtain ⟨half, h⟩ := odd; change small % 32 % 2 = 1; omega

theorem main : H1 → H2 → OMA.R_oeis_a297844_R1.H1 := by
  intro ordinary balanced root input nontrivial composite even equality
  by_cases separated : ∃ prime cofactor : ℕ, prime.Prime ∧ input = prime * cofactor ∧ cofactor < prime
  · obtain ⟨prime, cofactor, primality, rfl, larger⟩ := separated
    have positive : 0 < cofactor := Nat.pos_of_ne_zero fun zero => by
      rw [zero, Nat.mul_zero] at nontrivial
      omega
    have notUnit : cofactor ≠ 1 := by intro unit; simp [unit, primality] at composite
    have primeOdd : Odd prime := primality.odd_of_ne_two (by omega)
    have cofactorEven : Even cofactor := by
      rcases Nat.even_or_odd cofactor with good | bad
      · exact good
      · obtain ⟨halfOdd, oddEq⟩ := primeOdd.mul bad
        obtain ⟨halfEven, evenEq⟩ := even
        omega
    obtain ⟨smaller, _, fifth⟩ := (fifth_equivalence prime cofactor root primality positive larger).mp equality
    by_cases two : cofactor = 2
    · rw [two, two_sigma] at fifth; exact (two_not_fifth smaller fifth).elim
    · have restrict : ∀ small : ℕ, small.Prime → Odd small → cofactor = 2 * small → small % 32 = 31 := by
        intro small isPrime isOdd eq
        exact twice_prime_cofactor small smaller isPrime isOdd (eq ▸ fifth)
      exact (ordinary cofactor (by omega) cofactorEven restrict smaller fifth).elim
  · exact balanced root input nontrivial composite even
      (fun prime cofactor hp eq => le_of_not_gt fun gt => separated ⟨prime, cofactor, hp, eq, gt⟩) equality

end OMA.R_oeis_a297844_R1_H1_R1
