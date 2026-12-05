import OMAReductions.R_oeis_a387940_R1

/-!
Gonzalo Martínez's OEIS entry A387940 gives the two square identities used here.
We verify the interval from 301 through 2348. Above it, the outstanding prime
pairs have no witness at or below 19. For a gap divisible by 3, the primes
occupy the same residue modulo 3. For the other gaps, their order of residues
is forced by the gap.
-/
namespace OMA.R_oeis_a387940_R1_H2_R1

/-- Outstanding prime pairs for gaps divisible by 3. -/
def H1 : Prop := ∀ n : ℕ, 2348 < n → 3 ∣ n →
    ¬ (Squarefree (2*n+1) ∧ (2*n+1).IsSemiprime) →
    (∀ p ≤ 19, Nat.Prime p → ¬ Nat.Prime (2*n+p)) →
    ∃ p : ℕ, p.Prime ∧ (2*n+p).Prime

/-- Outstanding prime pairs for gaps nonzero modulo 3. -/
def H2 : Prop := ∀ n : ℕ, 2348 < n → ¬ 3 ∣ n →
    ¬ (Squarefree (2*n+1) ∧ (2*n+1).IsSemiprime) →
    (∀ p ≤ 19, Nat.Prime p → ¬ Nat.Prime (2*n+p)) →
    ∃ p : ℕ, p % 3 = (2*n) % 3 ∧ p.Prime ∧ (2*n+p).Prime

lemma square_of_prime_pair (n p : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hq : (2*n+p).Prime) :
    ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n^2+k) := by
  refine ⟨p*(2*n+p), ?_, hp.mul_isAlmostPrime_two hq, n+p, by ring⟩
  apply Nat.squarefree_mul_iff.mpr
  exact ⟨(Nat.coprime_primes hp hq).mpr (by omega), hp.prime.squarefree, hq.prime.squarefree⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma finite_prime_pairs (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 2348) :
    ∃ p : ℕ, p.Prime ∧ (2*n+p).Prime := by
  have cert : ((List.range' 301 2048).all fun m =>
      ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
        97,101,103,107,109,113,127,131,137,139,149,151,157] : List ℕ).any fun p =>
        decide (p.Prime ∧ p ≤ 160) && ((List.range 72).all fun d =>
          (2*m+p) % (d+2) != 0)) = true := by decide +kernel
  obtain ⟨p, _, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert n
    (List.mem_range'_1.mpr ⟨hlo, by omega⟩))
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne] at h
  refine ⟨p, h.1.1, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩⟩
  intro d htwo hd dvd
  have hs : (2*n+p).sqrt < 72 := Nat.sqrt_lt.mpr (by omega)
  have he := h.2 (d-2) (by omega)
  rw [Nat.sub_add_cancel htwo] at he
  exact he (Nat.mod_eq_zero_of_dvd dvd)

lemma forced_residue {n p : ℕ} (hn : ¬3 ∣ n) (hp3 : 3 < p) (hp : p.Prime) (hq : (2*n+p).Prime) :
    p % 3 = (2*n) % 3 := by
  have avoids (q : ℕ) (prime : q.Prime) (bound : 3 < q) : ¬ 3 ∣ q := by
    intro h
    rcases (Nat.dvd_prime prime).1 h with e | e <;> omega
  have h1 := avoids p hp hp3
  have h2 := avoids (2*n+p) hq (by omega)
  have ga : (2*n) % 3 ≠ 0 := by
    intro e
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero e) with h | h
    · norm_num at h
    · exact hn h
  have pa : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have na : (2*n) % 3 = 1 ∨ (2*n) % 3 = 2 := by omega
  have avoidSum : (2*n+p) % 3 ≠ 0 := fun e => h2 (Nat.dvd_of_mod_eq_zero e)
  rw [Nat.add_mod] at avoidSum
  rcases pa with a | a <;> rcases na with b | b <;> simp_all

lemma admissible_pairs {n : ℕ} (hn : ¬ 3 ∣ n)
    (absent : ∀ p ≤ 19, Nat.Prime p → ¬ Nat.Prime (2*n+p)) :
    (∃ p : ℕ, p.Prime ∧ (2*n+p).Prime) ↔
      ∃ p : ℕ, p % 3 = (2*n) % 3 ∧ p.Prime ∧ (2*n+p).Prime := by
  constructor
  · rintro ⟨p, hp, hq⟩
    have bound : ¬ p ≤ 19 := fun hle => absent p hle hp hq
    exact ⟨p, forced_residue hn (by omega) hp hq, hp, hq⟩
  · rintro ⟨p, _, hp, hq⟩
    exact ⟨p, hp, hq⟩

theorem main : H1 → H2 → OMA.R_oeis_a387940_R1.H2 := by
  intro same opposite n hn hpos
  by_cases direct : Squarefree (2*n+1) ∧ (2*n+1).IsSemiprime
  · exact ⟨2*n+1, direct.1, direct.2, n+1, by ring⟩
  suffices pair : ∃ p : ℕ, p.Prime ∧ (2*n+p).Prime by
    obtain ⟨p, hp, hq⟩ := pair
    exact square_of_prime_pair n p hpos hp hq
  by_cases bounded : n ≤ 2348
  · exact finite_prime_pairs n hn bounded
  by_cases small : ∃ p ≤ 19, Nat.Prime p ∧ Nat.Prime (2*n+p)
  · obtain ⟨p, _, hp, hq⟩ := small
    exact ⟨p, hp, hq⟩
  have absent (p : ℕ) (hle : p ≤ 19) (hp : p.Prime) : ¬ (2*n+p).Prime :=
    fun hq => small ⟨p, hle, hp, hq⟩
  by_cases multiple : 3 ∣ n
  · exact same n (by omega) multiple direct absent
  exact (admissible_pairs multiple absent).mpr (opposite n (by omega) multiple direct absent)

end OMA.R_oeis_a387940_R1_H2_R1
