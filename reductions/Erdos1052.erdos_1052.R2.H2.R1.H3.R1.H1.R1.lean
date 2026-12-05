import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1
-- Credit: @ChristFollower873461

/-! In a stripped balance, direct an edge p → q when the support prime q divides
p+1. A uniform path-depth bound and a uniform dyadic jump bound constrain different
parts of this graph. A local divisibility statement controls all odd factors of a
shift by d and the lower neighbours. Iterating this estimate from the leaves bounds
every vertex, then the odd binary seed and finally a. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1

/-- Uniform height of the directed prime-divisor graph, ignoring jump sizes. -/
def H1 : Prop := ∀ d k : ℕ, (Odd d ∧ 1 < d ∧ d < 2^k ∧ 2^k < 2*d ∧ d.primeFactors.card = 1 ∧
  ¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
    2^k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q+1))) → ∃ h : ℕ, ∀ (a : ℕ) (T : Finset ℕ), (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
    (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) →
  ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ h) ∧
    ∀ p ∈ T, ∀ q ∈ T, q ∣ p+1 → rank q < rank p

/-- Uniform size of the dyadic part of a single shift, irrespective of path depth. -/
def H2 : Prop := ∀ d k : ℕ, (Odd d ∧ 1 < d ∧ d < 2^k ∧ 2^k < 2*d ∧ d.primeFactors.card = 1 ∧
  ¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
    2^k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q+1))) → ∃ J : ℕ, ∀ (a : ℕ) (T : Finset ℕ), (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
    (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) →
  ∀ p ∈ T, (p+1).factorization 2 ≤ J

/-- The local odd demand of a vertex is supported by d and just the neighbours
of that vertex (each neighbour has only one copy in the balance). -/
def H3 : Prop := ∀ (d k a : ℕ) (T : Finset ℕ), (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
    (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) → ∀ p ∈ T,
  ordCompl[2] (p+1) ∣ d * (∏ q ∈ T.filter (fun q => q ∣ p+1), q)

private theorem prod_bound {T : Finset ℕ} {B : ℕ} (hb : ∀ q ∈ T, q ≤ B) :
    (∏ q ∈ T, q) ≤ (B+1)^(B+1) := by
  have hs : T ⊆ Finset.range (B+1) := fun q hq => Finset.mem_range.mpr (by have := hb q hq; omega)
  have hc : T.card ≤ B+1 := by simpa using Finset.card_le_card hs
  calc
    (∏ q ∈ T, q) ≤ ∏ _q ∈ T, (B+1) := Finset.prod_le_prod' fun q hq => by have := hb q hq; omega
    _ = (B+1)^T.card := by simp
    _ ≤ (B+1)^(B+1) := Nat.pow_le_pow_right (by omega) hc

private theorem seed_dvd {d k a : ℕ} {T : Finset ℕ} (hb : (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
    (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p))) :
    2^a+1 ∣ d*(∏ p ∈ T, p) := by
  obtain ⟨ha, _, eq⟩ := hb
  have hpos : 0 < a := by omega
  have he : 2 ∣ 2^a := dvd_pow_self 2 hpos.ne'
  have hcop : (2^a+1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  apply (hcop.pow_right (a+1-k)).dvd_of_dvd_mul_left
  rw [←mul_assoc, ←eq]
  exact dvd_mul_right _ _

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.H1 := by
  intro height jumps localOdd d k hd hgt hlo hhi hcard hgraham
  have had : (Odd d ∧ 1 < d ∧ d < 2^k ∧ 2^k < 2*d ∧ d.primeFactors.card = 1 ∧
  ¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
    2^k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q+1))) := ⟨hd, hgt, hlo, hhi, hcard, hgraham⟩
  obtain ⟨H, hH⟩ := height d k had
  obtain ⟨J, hJ⟩ := jumps d k had
  have bound (n : ℕ) : ∃ B : ℕ, ∀ (a : ℕ) (T : Finset ℕ), (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
    (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) →
      ∀ rank : ℕ → ℕ, (∀ p ∈ T, ∀ q ∈ T, q ∣ p+1 → rank q < rank p) →
        ∀ p ∈ T, rank p < n → p ≤ B := by
    induction n with
    | zero => exact ⟨0, fun _ _ _ _ _ _ _ hr => by omega⟩
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨2^J*(d*((B+1)^(B+1))), ?_⟩
      intro a T hb rank hdec p hp hr
      have children (q) (hq : q ∈ T.filter (fun q => q ∣ p+1)) : q ≤ B := by
        obtain ⟨hqT, hdvd⟩ := Finset.mem_filter.mp hq
        have hlt := hdec p hp q hqT hdvd
        exact hB a T hb rank hdec q hqT (by omega)
      have hprod := prod_bound children
      have hpositive : 0 < d*(∏ q ∈ T.filter (fun q => q ∣ p+1), q) := by
        apply Nat.mul_pos (by omega)
        exact Finset.prod_pos fun q hq => (hb.2.1 q (Finset.mem_filter.mp hq).1).1.pos
      have hodd := Nat.le_of_dvd hpositive (localOdd d k a T hb p hp)
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (hJ a T hb p hp)
      have hdecomp := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
      calc
        p ≤ p+1 := by omega
        _ = 2^((p+1).factorization 2)*ordCompl[2] (p+1) := hdecomp.symm
        _ ≤ 2^J*(d*((B+1)^(B+1))) := Nat.mul_le_mul hpow
          (hodd.trans (Nat.mul_le_mul_left d hprod))
  obtain ⟨B, hB⟩ := bound (H+1)
  apply (Set.finite_Iic (d*((B+1)^(B+1)))).subset
  intro a ha
  obtain ⟨hak, T, hT, eq⟩ := ha
  have hb : (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
    (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) := ⟨hak, hT, eq⟩
  obtain ⟨rank, hmax, hdec⟩ := hH a T hb
  have hbT := prod_bound (fun p hp => hB a T hb rank hdec p hp (Nat.lt_succ_of_le (hmax p hp)))
  have hpositive : 0 < d*(∏ p ∈ T, p) := Nat.mul_pos (by omega) (Finset.prod_pos fun p hp => (hT p hp).1.pos)
  have hseed := Nat.le_of_dvd hpositive (seed_dvd hb)
  have hexp := Nat.lt_two_pow_self (n := a)
  change a ≤ d*((B+1)^(B+1))
  exact (show a ≤ d*(∏ p ∈ T, p) by omega).trans (Nat.mul_le_mul_left d hbT)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1
