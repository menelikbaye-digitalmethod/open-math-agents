import OMAReductions.R_Erdos821_erdos_821_variants_erdos_R1
import Mathlib

/-! Separate the smooth shifted-prime count from its logarithmic loss. -/
namespace OMA.R_Erdos821_erdos_821_variants_erdos_R1_H1_R1

open Filter

theorem witnessesOfSmoothShiftedPrimes
    (supply : ∀ᶠ t : ℕ in atTop, ∃ P : Finset ℕ, t^5 * t.sqrt ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ p ≤ t^6 ∧ ∀ q ∈ (p-1).primeFactors, q ≤ t^2) :
    ∀ᶠ t : ℕ in atTop, ∃ W : Finset (ℕ × ℕ), t^5 * t.sqrt ≤ W.card ∧
      ∀ w ∈ W, w.1.Prime ∧ w.1 ≤ t^6 ∧ w.2 ∈ (w.1-1).divisors ∧
        (∀ q ∈ w.2.primeFactors, q ≤ t^2) ∧ (w.1-1)/w.2 ≤ t^2 := by
  filter_upwards [supply, eventually_ge_atTop (1 : ℕ)] with t hs ht
  obtain ⟨P, cardP, properties⟩ := hs
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun p => (p,p-1), fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨P.map emb, by simpa using cardP, ?_⟩
  intro w hw
  obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨prime, size, smooth⟩ := properties p hp
  have pos : 0 < p-1 := by have := prime.two_le; omega
  change p.Prime ∧ p ≤ t^6 ∧ p-1 ∈ (p-1).divisors ∧
    (∀ q ∈ (p-1).primeFactors, q ≤ t^2) ∧ (p-1)/(p-1) ≤ t^2
  exact ⟨prime,size,Nat.mem_divisors.mpr ⟨dvd_rfl,pos.ne'⟩,smooth,
    by rw [Nat.div_self pos]; exact Nat.one_le_pow 2 t (by omega)⟩


/-- A shifted-prime lower bound with a fixed logarithmic loss. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, ∃ P : Finset ℕ,
    (t : ℝ)^6 ≤ (P.card : ℝ) * Real.log ((t : ℝ)^6)^C ∧
    ∀ p ∈ P, p.Prime ∧ p ≤ t^6 ∧ ∀ q ∈ (p-1).primeFactors, q ≤ t^2

/-- The power saving absorbs a fixed logarithmic loss. -/
def H2 : Prop := ∀ C : ℝ, ∀ᶠ t : ℕ in atTop,
  ((t^5 * t.sqrt : ℕ) : ℝ) * Real.log ((t : ℝ)^6)^C ≤ (t : ℝ)^6

theorem main : H1 → H2 → OMA.R_Erdos821_erdos_821_variants_erdos_R1.H1 := by
  rintro ⟨C, supply⟩ arithmetic
  apply witnessesOfSmoothShiftedPrimes
  filter_upwards [supply, arithmetic C, eventually_ge_atTop (2 : ℕ)] with t hP hb ht
  obtain ⟨P, hcount, properties⟩ := hP
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht6 : (1 : ℝ) < (t : ℝ)^6 := one_lt_pow₀ (by linarith) (by decide)
  have hpositive : 0 < Real.log ((t : ℝ)^6)^C :=
    Real.rpow_pos_of_pos (Real.log_pos ht6) _
  refine ⟨P, ?_, properties⟩
  exact_mod_cast (le_of_mul_le_mul_right (hb.trans hcount) hpositive)

end OMA.R_Erdos821_erdos_821_variants_erdos_R1_H1_R1
