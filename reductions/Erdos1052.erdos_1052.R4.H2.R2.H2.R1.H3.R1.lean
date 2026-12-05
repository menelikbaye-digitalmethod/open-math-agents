import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1

/-! Encode each high prime power by a divisor of the unitary perfect number. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R4
open OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1 (three_dvd_one_add_mod3_two_odd)

/-- Count divisors d for which 2d - 1 is an exact square prime power. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ D : Finset ℕ,
    (∀ d ∈ D, d ∣ n ∧ 61 ≤ d ∧ d % 4 = 1 ∧ ¬ 5 ∣ d ∧
      ∃ p ∈ n.primeFactors, 7 ≤ p ∧ Even (n.factorization p) ∧
        2 * d = 1 + p ^ n.factorization p) → D.card ≤ B

/-- Count divisors d for which the prime 2d - 1 occurs to odd exponent at least three. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ D : Finset ℕ,
    (∀ d ∈ D, d ∣ n ∧ 4 ≤ d ∧ d % 3 = 1 ∧
      ∃ p ∈ n.primeFactors, 2 * d = 1 + p ∧
        3 ≤ n.factorization p ∧ Odd (n.factorization p)) → D.card ≤ C

lemma half_dvd {x n : ℕ} (he : x % 2 = 0) (hd : x ∣ 2 * n) : x / 2 ∣ n := by
  have hx : 2 * (x / 2) = x := by omega
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hx.symm ▸ hd : 2 * (x / 2) ∣ 2 * n)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1.H3 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C, fun n hn _ _ _ => ?_⟩
  let S := n.primeFactors.filter (fun p => 7 ≤ p ∧ 2 ≤ n.factorization p ∧
    121 ≤ p ^ n.factorization p ∧ ¬ 3 ∣ 1 + p ^ n.factorization p ∧
    (Even (n.factorization p) →
      (1 + p ^ n.factorization p) % 8 = 2 ∧ ¬ 5 ∣ 1 + p ^ n.factorization p))
  change S.card ≤ B + C
  let E := S.filter (fun p => Even (n.factorization p))
  let O := S.filter (fun p => ¬ Even (n.factorization p))
  let f := fun p => (1 + p ^ n.factorization p) / 2
  let g := fun p : ℕ => (1 + p) / 2
  have link (p : ℕ) (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← balance_eq hn]
    exact Finset.dvd_prod_of_mem _ hp
  have evenData {p} (hp : p ∈ E) :
      p ∈ n.primeFactors ∧ (1 + p ^ n.factorization p) % 8 = 2 := by
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, _, _, _, _, hc⟩ := Finset.mem_filter.mp hs
    exact ⟨hm, (hc he).1⟩
  have oddBase {p} (hp : p ∈ O) : Odd p := by
    obtain ⟨hs, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, h7, _⟩ := Finset.mem_filter.mp hs
    exact (Nat.prime_of_mem_primeFactors hm).odd_of_ne_two (by omega)
  have eBound := hB n hn (E.image f) (by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, h7, _, h121, _, hc⟩ := Finset.mem_filter.mp hs
    obtain ⟨h8, h5⟩ := hc he
    dsimp [f]
    exact ⟨half_dvd (by omega) (link p hm), by omega, by omega, by omega,
      p, hm, h7, he, by omega⟩)
  have oBound := hC n hn (O.image g) (by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, h7, h2, _, h3, _⟩ := Finset.mem_filter.mp hs
    have ho := Nat.not_even_iff_odd.mp he
    have hpow : 1 + p ∣ 1 + p ^ n.factorization p := by
      simpa using ho.nat_add_dvd_pow_add_pow 1 p
    have hnot : p % 3 ≠ 2 := fun h => h3 (three_dvd_one_add_mod3_two_odd h ho)
    have hnz : p % 3 ≠ 0 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three
        (Nat.prime_of_mem_primeFactors hm)).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    obtain ⟨k, hk⟩ := oddBase hp
    obtain ⟨j, hj⟩ := ho
    dsimp [g]
    exact ⟨half_dvd (by omega) (hpow.trans (link p hm)), by omega, by omega,
      p, hm, by omega, by omega, Nat.not_even_iff_odd.mp he⟩)
  rw [Finset.card_image_of_injOn] at eBound
  · rw [Finset.card_image_of_injOn] at oBound
    · have h := Finset.card_filter_add_card_filter_not (s := S)
          (fun p => Even (n.factorization p))
      change E.card + O.card = S.card at h
      omega
    · intro p hp q hq heq
      obtain ⟨k, hk⟩ := oddBase hp
      obtain ⟨j, hj⟩ := oddBase hq
      change (1 + p) / 2 = (1 + q) / 2 at heq
      omega
  · intro p hp q hq heq
    obtain ⟨hpm, hp8⟩ := evenData hp
    obtain ⟨hqm, hq8⟩ := evenData hq
    apply injOn_ppow n hpm hqm
    dsimp [f] at heq ⊢
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H3_R1
