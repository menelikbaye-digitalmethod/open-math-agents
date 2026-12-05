import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1
import Mathlib.NumberTheory.Multiplicity

/-! Separate Graham’s squarefree case from the case with a repeated odd prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2

-- The exponent bound from S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r ≤ 1) → padicValNat 2 n ≤ 6

-- In the remaining case a repeated odd prime lies strictly below the seed prime P.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 → P ∣ 2 ^ a + 1 → 2 ^ a + 1 ∣ n →
    ¬ P ∣ a → r ∈ n.primeFactors → 3 ≤ r → r < P → 2 ≤ n.factorization r →
    a ≤ A

lemma seed_prime_not_dvd_exponent {P a n : ℕ} (hp : P.Prime) (hp5 : 5 ≤ P)
    (hn : n ≠ 0) (hv : n.factorization P = 1)
    (hs : P ∣ 2 ^ a + 1) (hd : 2 ^ a + 1 ∣ n) : ¬ P ∣ a := by
  rintro ⟨k, rfl⟩
  let _ : Fact P.Prime := ⟨hp⟩
  let x : ℕ := 2 ^ k
  have he : 2 ^ (P * k) = x ^ P := by rw [mul_comm, pow_mul]
  rw [he] at hs hd
  have hx : P ∣ x + 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ P).mpr hs
    push_cast at hz
    rw [ZMod.pow_card] at hz
    exact (ZMod.natCast_eq_zero_iff _ P).mp (by push_cast; exact hz)
  have ho := hp.odd_of_ne_two (by omega)
  have hval := padicValNat.pow_add_pow ho hx (by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hx)) ho
  rw [one_pow, padicValNat.self hp.one_lt] at hval
  have hlo : 1 ≤ padicValNat P (x + 1) :=
    (padicValNat_dvd_iff_le (by positivity)).mp (by simpa using hx)
  have hsq : P ^ 2 ∣ x ^ P + 1 :=
    (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)
  have := (hp.pow_dvd_iff_le_factorization hn).mp (hsq.trans hd)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1.H1 := by
  rintro hG ⟨A, hA⟩
  refine ⟨max 6 A, ?_⟩
  intro n P hn a hP h5 hmax hv hs _ hd _ _ _ _ _
  by_cases h : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r ≤ 1
  · exact (hG n hn h).trans (le_max_left _ _)
  · push Not at h
    obtain ⟨r, hr, hr2, hre⟩ := h
    have hrlo := (Nat.prime_of_mem_primeFactors hr).two_le
    have hrle := hmax r hr
    have hrne : r ≠ P := by rintro rfl; omega
    have hpa := seed_prime_not_dvd_exponent (Nat.prime_of_mem_primeFactors hP)
      h5 hn.2.ne' hv hs hd
    exact (hA n P r hn hP h5 hmax hv hs hd hpa hr (by omega) (by omega) hre).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R2
