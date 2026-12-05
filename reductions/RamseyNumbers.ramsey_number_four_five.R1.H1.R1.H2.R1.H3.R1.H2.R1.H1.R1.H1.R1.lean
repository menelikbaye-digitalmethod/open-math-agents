import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1

-- Credit: @diegocp01
/-!
Splits the existing mask433344 cube x11=true on Boolean variable25.
Both branches have independently generated resolution certificates below the
per-file512KiB limit. The original CNF is reused from @cole-dexter's merged
PR80077, following @akhtyamovpavel's graph reduction PR67907.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
open private baseF cube1 validCl from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a : Nat → Bool, a 25 = true →
    (∀ cl ∈ baseF, validCl a cl) → ¬ ∀ cl ∈ cube1, validCl a cl

def H2 : Prop :=
  ∀ a : Nat → Bool, a 25 = false →
    (∀ cl ∈ baseF, validCl a cl) → ¬ ∀ cl ∈ cube1, validCl a cl

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a hF hC
  cases ha : a 25 with
  | false => exact h2 a ha hF hC
  | true => exact h1 a ha hF hC

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
