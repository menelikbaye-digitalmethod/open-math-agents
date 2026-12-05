import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3

/-! A Q by Q grid cuts the ambient interval into Q consecutive blocks and
cuts each block into the Q residue classes. Each cell has M points.
H1 transports any starting length to a bounded dilation carrying an exact
maximizer whose cells nearly attain their own four-free extremal number.
H2 asks for an explicit better competitor for one cell of any unusually
large four-free set. Its threshold uses only the three-term extremal number.
The exponent from H2 is preserved at first crossings. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3

open Erdos142 Finset

def H1 : Prop :=
  ∀ Q p : ℕ, 2 ≤ Q → 2 ≤ p →
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 0 < n → ∃ (M : ℕ) (A : Finset ℕ), 0 < M ∧
      Q*Q*M ≤ B*n ∧ r 3 (Q*Q*M)*n ≤ (Q*Q*M)*r 3 n ∧ r 4 n ≤ A.card ∧
      A.card = r 4 (Q*Q*M) ∧ A ⊆ Icc 1 (Q*Q*M) ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ i < Q, ∀ j < Q, ∀ T : Finset ℕ, T ⊆ Icc 1 M → (T : Set ℕ).IsAPOfLengthFree 4 →
        (p-1)*T.card ≤ p*
        ((range M).filter (fun u => 1+i*(Q*M)+j+u*Q ∈ A)).card

def H2 : Prop :=
  ∃ (Q p : ℕ) (θ C : ℝ), 2 ≤ Q ∧ 2 ≤ p ∧ 1/2 < θ ∧ 0 < C ∧
    ∀ (M : ℕ) (A : Finset ℕ), 0 < M → A ⊆ Icc 1 (Q*Q*M) →
      (A : Set ℕ).IsAPOfLengthFree 4 →
      C*(Q*Q*M:ℕ)*((r 3 (Q*Q*M):ℝ)/(Q*Q*M:ℕ))^θ < A.card →
      ∃ i < Q, ∃ j < Q, ∃ T : Finset ℕ, T ⊆ Icc 1 M ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧
        p*((range M).filter (fun u => 1+i*(Q*M)+j+u*Q ∈ A)).card < (p-1)*T.card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H1 := by
  rintro transport ⟨Q,p,θ,C,hQ,hp,hθ,hC,deficit⟩
  obtain ⟨B,hB,next⟩ := transport Q p hQ hp
  refine ⟨θ,C*B,hθ,by positivity,?_⟩
  intro m n hn crossing _
  obtain ⟨M,A,hM,size,mono,large,_,inside,free,optimal⟩ := next n hn
  let N := Q*Q*M
  have hN : 0<N := by dsimp [N]; positivity
  have tight : (A.card:ℝ) ≤ C*N*((r 3 N:ℝ)/N)^θ := by
    by_contra! oversized
    obtain ⟨i,hi,j,hj,T,hT,hf,better⟩ := deficit M A hM inside free oversized
    exact (optimal i hi j hj T hT hf).not_gt better
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have ratio : (r 3 N:ℝ)/N ≤ (r 3 n:ℝ)/n := by
    rw [div_le_div_iff₀ hN' hn']
    simpa only [mul_comm (r 3 n:ℝ)] using
      (show (r 3 N:ℝ)*n ≤ N*(r 3 n:ℝ) by exact_mod_cast mono)
  have eq : (r 3 n:ℝ)/n = 1/2^m := by
    rw [div_eq_div_iff hn'.ne' (by positivity)]
    have c : (2:ℝ)^m*(r 3 n:ℝ) = n := by exact_mod_cast crossing
    linarith only [c]
  rw [eq] at ratio
  have power := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (r 3 N:ℝ)/N) ratio
    (show 0 ≤ θ by linarith)
  have vol : (N:ℝ) ≤ (B:ℝ)*n := by exact_mod_cast size
  calc
    (r 4 n:ℝ) ≤ A.card := by exact_mod_cast large
    _ ≤ C*N*((r 3 N:ℝ)/N)^θ := tight
    _ ≤ C*((B:ℝ)*n)*((1:ℝ)/2^m)^θ := by gcongr
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3
