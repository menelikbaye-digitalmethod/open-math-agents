import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4
import Mathlib

/-! Replacing `m` by its residue preserves divisibility by `p ^ s`. The positive sum of that residue
and `j` is therefore at least `p ^ s`. -/

-- First proof: @Hankyone (#55245).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4.H2 := by
  intro m j p r hp hj hjp hdvd s hs1 hsr
  have hd : p ^ s ∣ m % p ^ s + j := by
    simpa only [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod] using (pow_dvd_pow p hsr).trans hdvd
  have h := Nat.le_of_dvd (Nat.add_pos_right _ hj) hd
  have hpow : p ≤ p ^ s := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hs1
  omega
