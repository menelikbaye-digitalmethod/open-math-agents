import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R1.H1.R1.H1
-- Credit: @weed1231

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro S p u v hp hpS hbalance hno
  have hprod : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hpS
  have hd : p ∣ u * (∏ q ∈ S, (1 + q)) := by
    rw [hbalance]
    exact dvd_mul_of_dvd_right hprod v
  rcases hp.dvd_mul.mp hd with hu | hs
  · exact hu
  · obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => 1 + q)).mp hs
    exact ((hno q hq) hdiv).elim
