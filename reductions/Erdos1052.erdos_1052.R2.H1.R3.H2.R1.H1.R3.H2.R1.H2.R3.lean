import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1

/-!
# Rational Abundancy Bounds and Simple Odd-Prime Non-Collision Reduction

Splits Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H2 into four components:
1. H1: Rational abundancy factorization over repeated (R) and simple (S) odd primes and the
   lower bound 4/3 <= P_R * P_S.
2. H2: Strict upper bounds P_R * P_S < 2, P_S < 2, and prod_{p in S} (1 + p) < 2 * prod_{p in S} p.
3. H3: Simple odd-prime non-collision: any odd prime r with v_r(n) <= 1 divides at most one
   unitary factor 1 + p ^ v_p(n).
4. H4: The open core enriched with these rational abundancy and non-collision invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R3

open scoped Classical

/-- Rational abundancy partition into repeated (R) and simple (S) odd primes with 4/3 lower bound. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    1 ≤ padicValNat 2 n ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 ∧
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹))

/-- Strict upper bounds on the odd rational abundancy and simple-prime product. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    1 ≤ padicValNat 2 n →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 ∧
    (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 ∧
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p

/-- No odd prime r with v_r(n) <= 1 can divide two distinct unitary factors 1 + p ^ v_p(n). -/
def H3 : Prop :=
  ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime → r ≠ 2 → n.factorization r ≤ 1 →
    ∀ b ∈ n.primeFactors, ∀ c ∈ n.primeFactors, b ≠ c →
      r ∣ 1 + b ^ n.factorization b → ¬ r ∣ 1 + c ^ n.factorization c

/-- Open core enriched with rational abundancy and simple odd-prime non-collision invariants. -/
def H4 : Prop :=
  ∀ c D : ℕ, 0 < D → ∃ H K A B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + (p : ℚ)⁻¹)) →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    (∀ r : ℕ, r.Prime → r ≠ 2 → n.factorization r ≤ 1 →
      ∀ b ∈ n.primeFactors, ∀ c ∈ n.primeFactors, b ≠ c →
        r ∣ 1 + b ^ n.factorization b → ¬ r ∣ 1 + c ^ n.factorization c) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      (H:ℚ) < ∑q∈R,1/(q:ℚ) →
      let V:=P.filter (fun p=>∀q∈P,¬q∣p+1)
      let J:=fun p : ℕ=>((p+1).primeFactors.erase 2).filter (fun q=>(p+1).factorization q=1)
      ∃E : Finset ℕ,E⊆R ∧ (∑q∈E,1/(q:ℚ))≤H ∧
        (∑p∈V.filter (fun p=>A<p ∧ p≤ m ∧ K<(J p\E).card),1/((p:ℚ)+1))≤1/(D:ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 c D hD
  obtain ⟨H, K, A, B, hHK⟩ := h4 c D hD
  refine ⟨H, K, A, B, fun n hn => ?_⟩
  obtain ⟨ha, hEq, hlo⟩ := h1 n hn
  obtain ⟨_, _, hSnat⟩ := h2 n ha hEq
  have hnc := fun r hr hr2 hle => h3 n r hn hr hr2 hle
  exact hHK n hn hlo hSnat hnc

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R3
