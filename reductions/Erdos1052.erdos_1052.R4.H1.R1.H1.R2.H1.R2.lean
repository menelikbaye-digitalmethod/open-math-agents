import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2

/-! Extract disjoint prime pairs from the shifted seed factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2

/-- Choose one source per image point. The resulting descending paths admit
an alternating edge coloring, whose larger class is a matching. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ S, f p < p) →
    ∃ T ⊆ S, Set.InjOn f (T : Set ℕ) ∧ Disjoint T (T.image f) ∧
      (S.image f).card ≤ 2 * T.card

/-- Bound disjoint pairs of primes using the shortened seed at each recipient
and the strict surplus of its valuation above its contribution to the seed. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    ∀ T : Finset ℕ,
    let f := fun p : ℕ => (ordCompl[2] (p + 1)).minFac
    Set.InjOn f (T : Set ℕ) → Disjoint T (T.image f) →
    (∀ p ∈ T, p.Prime ∧ 3 < p ∧ n.factorization p = 1 ∧
      p ∣ 1 + 2 ^ (ordCompl[f p] (n.factorization 2)) ∧
      (1 + 2 ^ n.factorization 2).factorization (f p) < n.factorization (f p)) →
    T.card ≤ C

open OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2.H1 := by
  rintro hmatch ⟨C, hC⟩
  refine ⟨2 * C, fun n hn ha => ?_⟩
  let S := (n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ 1 + 2 ^ n.factorization 2)).erase 3
  let f := fun p : ℕ => (ordCompl[2] (p + 1)).minFac
  have spec (p) (hp : p ∈ S) : p ∈ n.primeFactors ∧ p.Prime ∧ 3 < p ∧
      n.factorization p = 1 ∧ p ∣ 1 + 2 ^ n.factorization 2 ∧
      (f p).Prime ∧ f p ≠ 2 ∧ f p ∣ 1 + p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpn, hp2, he, hd⟩ := Finset.mem_filter.mp hmem
    have hpr := Nat.prime_of_mem_primeFactors hpn
    have hgt : 3 < p := by have := hpr.two_le; omega
    exact ⟨hpn, hpr, hgt, he, hd, least_odd_shift_factor hpr hgt hd⟩
  obtain ⟨T, hT, hinj, hdis, hcard⟩ := hmatch S f (by
    intro p hp
    obtain ⟨_, hpr, hgt, _, _, hq, hq2, hd⟩ := spec p hp
    have := OMA.R_Erdos1052_erdos_1052_R4_H1_R1.two_mul_le_of_odd_prime_dvd_one_add_odd
      hq hq2 (hpr.odd_of_ne_two (by omega)) hd
    omega)
  apply hcard.trans
  apply Nat.mul_le_mul_left
  apply hC n hn ha T hinj hdis
  intro p hp
  obtain ⟨hpn, hpr, hgt, he, hs, hq, hq2, hd⟩ := spec p (hT hp)
  refine ⟨hpr, hgt, he, shortened_seed hpr (by omega) hq hq2 hs hd, ?_⟩
  have hv := shift_capacity hn ha hq hq2 (F := {p}) (by
    intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    exact ⟨hpn, by omega, he, hd⟩)
  change (1 + 2 ^ n.factorization 2).factorization (f p) < n.factorization (f p)
  simp only [Finset.card_singleton] at hv
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2
