import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1

/-! A candidate without a density increment must have small triangularly weighted short-shift counts
on every subset of its support. The length of the resulting arithmetic progression is fixed in advance. -/

-- Credit: @RGerhardt-Pressmind

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1_H2_R1

open scoped BigOperators

/-- A finite density increment from weighted positive shifts, including endpoint windows. -/
def H1 : Prop :=
  ∀ {N q L : ℕ} {S T : Finset ℕ} {c : ℝ}, 0<q → 0<L → L≤(N-(q-1))/q →
    0≤c → T⊆S → (∀ x∈T, q≤x ∧ x≤N) →
    (1+c)*((S.card:ℝ)/N)*(T.card:ℝ)*(L:ℝ)^2 <
      ((L*T.card+2*(∑ h ∈ Finset.Icc 1 L,
        (L-h)*(T.filter (fun x => x+q*h∈T)).card):ℕ):ℝ) →
    ∃ b, b+q*L≤N ∧ (1+c)*((S.card:ℝ)/N)*L <
      (((Finset.Icc 1 L).filter (fun j => b+q*j∈S)).card:ℝ)

/-- The unresolved linear-Fourier-uniform case when all eligible local shift tests are below threshold. -/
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
      (∀ (q L : ℕ) (T : Finset ℕ), 0<q → 0<L → L≤(N-(q-1))/q → (N:ℝ)/F≤L →
        T⊆S → (∀ x∈T, q≤x) →
        ((L*T.card+2*(∑ h ∈ Finset.Icc 1 L, (L-h)*(T.filter (fun x => x+q*h∈T)).card):ℕ):ℝ) ≤
          (1+c0)*((S.card:ℝ)/N)*(T.card:ℝ)*(L:ℝ)^2) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / F ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1.H2 := by
  rintro gain ⟨A,B,c,η,hA,hB,hc,hη,hη₁,hard⟩
  refine ⟨A,B,c,η,hA,hB,hc,hη,hη₁,?_⟩
  intro N S hN hS hf hs hd
  dsimp only
  let F := Real.exp (A*Real.log (4*(N:ℝ)/(S.card:ℝ))^B)
  intro hF hhat full
  by_cases low : ∀ (q L : ℕ) (T : Finset ℕ), 0<q → 0<L → L≤(N-(q-1))/q →
      (N:ℝ)/F≤L → T⊆S → (∀ x∈T, q≤x) →
      ((L*T.card+2*(∑ h ∈ Finset.Icc 1 L, (L-h)*(T.filter (fun x => x+q*h∈T)).card):ℕ):ℝ) ≤
        (1+c)*((S.card:ℝ)/N)*(T.card:ℝ)*(L:ℝ)^2
  · exact hard N S hN hS hf hs hd hF hhat full low
  · push Not at low
    obtain ⟨q,L,T,hq,hl,fit,length,sub,bound,rich⟩ := low
    obtain ⟨b,hb,hgain⟩ := gain hq hl fit hc.le sub
      (fun x hx => ⟨bound x hx,(Finset.mem_Icc.mp (hS (sub hx))).2⟩) rich
    refine ⟨b,q,L,hq,hl,?_,length,hgain.le⟩
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hu := Nat.mul_le_mul_left q hj'.2
    have hn : q≤q*j := by simpa using Nat.mul_le_mul_left q hj'.1
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R1_H2_R1_H2_R1
