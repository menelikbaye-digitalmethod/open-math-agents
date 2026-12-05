import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1

/-! The squared residue counts measure ordered pairs occupying the same progression.
Each count is divided by the actual progression length. The initial incomplete
row is discarded so that every witness has the positive indexing in the target. -/

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R1.H2
-- Credit: @RGerhardt-Pressmind

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1

open scoped BigOperators

/-- A high normalized collision count gives the required gain on one complete residue progression. -/
def H1 : Prop :=
  ∀ (N q : ℕ) (S : Finset ℕ) (F c : ℝ), 0 < q → 3*(q:ℝ) ≤ F → F ≤ N →
    0 ≤ c → S ⊆ Finset.Icc 1 N →
    let T := S.filter (q ≤ ·)
    let w := fun r => ((T.filter (fun x => x%q = r)).card : ℝ)
    (1+c)*(S.card:ℝ)^2/N < ∑ r ∈ Finset.range q, (w r)^2/(((N-r)/q:ℕ):ℝ) →
    ∃ r < q, let M := (N-r)/q
      1 ≤ M ∧ (∀ j ∈ Finset.Icc 1 M, r+q*j ∈ Finset.Icc 1 N) ∧
      (N:ℝ)/F ≤ M ∧ (1+c)*((S.card:ℝ)/N)*M ≤
        (((Finset.Icc 1 M).filter (fun j => r+q*j ∈ S)).card : ℝ)

/-- The Fourier-uniform problem when every short modulus has small normalized collision count. -/
def H2 : Prop :=
  ∃ A B c0 η : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 16 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 10 * S.card ≤ 9 * N →
      let F := Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B)
      let fhat : ℝ → ℂ := fun θ =>
        ∑ n ∈ Finset.Icc 1 N,
          (((if n ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * θ * (n : ℝ) : ℝ) : ℂ) * Complex.I)
      F ≤ (N : ℝ) →
      (∀ θ : ℝ, ‖fhat θ‖ < η * (S.card : ℝ)) →
      (∀ q : ℕ, 0 < q → 3*(q:ℝ) ≤ F →
        (∑ r ∈ Finset.range q,
          ((((S.filter (q ≤ ·)).filter (fun x => x%q=r)).card:ℝ)^2 /
            (((N-r)/q:ℕ):ℝ))) ≤ (1+c0)*(S.card:ℝ)^2/N) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / F ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1.H2 := by
  rintro increment ⟨A,B,c,η,hA,hB,hc,hη,hη₁,hard⟩
  refine ⟨A,B,c,η,hA,hB,hc,hη,hη₁,?_⟩
  intro N S hN hS hf hs hd
  dsimp only
  let F := Real.exp (A*Real.log (4*(N:ℝ)/(S.card:ℝ))^B)
  intro hF hhat
  by_cases low : ∀ q : ℕ, 0 < q → 3*(q:ℝ) ≤ F →
      (∑ r ∈ Finset.range q,
        ((((S.filter (q ≤ ·)).filter (fun x => x%q=r)).card:ℝ)^2 /
          (((N-r)/q:ℕ):ℝ))) ≤ (1+c)*(S.card:ℝ)^2/N
  · exact hard N S hN hS hf hs hd hF hhat low
  · push Not at low
    obtain ⟨q,hq,hqF,high⟩ := low
    obtain ⟨r,_,hm,hr,hl,hgain⟩ := increment N q S F c hq hqF hF hc.le hS high
    exact ⟨r,q,(N-r)/q,hq,hm,hr,hl,hgain⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1
