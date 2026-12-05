import OMAReductions.R_oeis_a316189_R1

-- Reduction oeis-a316189.R1.H1.R1 of step oeis-a316189.R1.H1
-- Credit: @fluorine

/-! Split at `m = 9787424`: each half fits one certificate file. -/

namespace OMA.R_oeis_a316189_R1_H1_R1

/-- Terms with `m < 9787424`; the bound is their floor sum at `10^-25`. -/
def H1 : Prop :=
  (3577451467977760560411231 / 10 ^ 25 : ℚ) ≤
    ∑ m ∈ (Finset.range 9787424).filter (fun m => (m^2+1).Prime ∧ ((m+2)^2+1).Prime),
      (1/((m:ℚ)^2+1)+1/(((m:ℚ)+2)^2+1))

/-- Terms with `9787424 ≤ m < 21826615` supply the rest of the bound. -/
def H2 : Prop :=
  (357745147 / 1000000000 - 3577451467977760560411231 / 10 ^ 25 : ℚ) ≤
    ∑ m ∈ (Finset.Ico (9787424 : ℕ) 21826615).filter
        (fun m : ℕ => (m^2+1).Prime ∧ ((m+2)^2+1).Prime),
      (1/((m:ℚ)^2+1)+1/(((m:ℚ)+2)^2+1))

theorem main : H1 → H2 → OMA.R_oeis_a316189_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_oeis_a316189_R1.H1
  rw [Finset.sum_filter] at h1 h2 ⊢
  rw [← Finset.sum_range_add_sum_Ico _ (show 9787424 ≤ 21826615 by norm_num)]
  linarith

end OMA.R_oeis_a316189_R1_H1_R1
