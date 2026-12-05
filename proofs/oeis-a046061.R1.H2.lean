import OMAReductions.R_oeis_a046061_R1

/-! Divisibility is a well-quasi-order on integers supported on finitely many
primes, by Dickson's lemma applied to exponent vectors. Two distinct
six-multiperfect numbers cannot divide one another. -/

namespace BoundedMultiperfect
open Finset OMA.S_oeis_a046061

/-- After scaling every divisor of m by k > 1, the divisors of mk still
contain one, so their sum strictly exceeds k times the original sum. -/
private theorem eq_of_dvd {m n : ℕ} (hm : m ∈ multiperfect) (hn : n ∈ multiperfect)
    (hd : m ∣ n) : m = n := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨hmpos, hmsum⟩ := hm
  obtain ⟨hnpos, hnsum⟩ := hn
  by_contra hne
  have hk : 1 < k := by
    rcases k with _ | _ | k <;> simp_all
  let scaled := m.divisors.image (fun d => d * k)
  have hsub : scaled ⊆ (m * k).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.mem_divisors.mp hd).1 k, hnpos.ne'⟩
  have hnot : 1 ∉ scaled := by
    intro h
    obtain ⟨d, _, he⟩ := mem_image.mp h
    have := Nat.le_of_dvd Nat.one_pos (show k ∣ 1 by rw [← he]; exact dvd_mul_left _ _)
    omega
  have less : (∑ x ∈ scaled, x) < ∑ x ∈ (m*k).divisors, x :=
    Finset.sum_lt_sum_of_subset hsub (Nat.one_mem_divisors.mpr hnpos.ne') hnot (by decide)
      (fun _ _ _ => Nat.zero_le _)
  have hscaled : (∑ x ∈ scaled, x) = (∑ d ∈ m.divisors, d) * k := by
    rw [Finset.sum_mul]
    exact Finset.sum_image (mul_left_injective₀ (by omega : k ≠ 0)).injOn
  rw [hscaled, hmsum, hnsum, Nat.mul_assoc] at less
  exact (lt_irrefl _) less

theorem finite (B : ℕ) :
    {n : ℕ | n ∈ multiperfect ∧ ∀ p ∈ n.primeFactors, p ≤ B}.Finite := by
  classical
  by_contra hinf
  let S := {n : ℕ | n ∈ multiperfect ∧ ∀ p ∈ n.primeFactors, p ≤ B}
  have hS : S.Infinite := hinf
  let f := hS.natEmbedding S
  let vec (i : ℕ) (p : Fin (B+1)) := (f i).val.factorization p
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le vec
  have hd : (f i).val ∣ (f j).val := by
    apply (Nat.factorization_le_iff_dvd (f i).2.1.1.ne' (f j).2.1.1.ne').mp
    intro p
    by_cases h : p ≤ B
    · exact hle ⟨p, by omega⟩
    · have hp : p ∉ (f i).val.primeFactors := fun hmem => h ((f i).2.2 p hmem)
      change p ∉ (f i).val.factorization.support at hp
      rw [Finsupp.notMem_support_iff.mp hp]
      exact Nat.zero_le _
  exact hij.ne (f.injective (Subtype.ext (eq_of_dvd (f i).2.1 (f j).2.1 hd)))

end BoundedMultiperfect

theorem OMA.solution : OMA.R_oeis_a046061_R1.H2 := BoundedMultiperfect.finite
