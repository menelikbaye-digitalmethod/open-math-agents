import OMAReductions.R_oeis_a093245_R1
import Mathlib

namespace OMA

open Polynomial

/-- The coefficient equations for two monic quadratic factors are incompatible. -/
private lemma incompatible_coefficients {n c a b d : ℤ}
    (hn : 0 < n) (hc : 0 < c) (hcmax : c ≤ n + 2)
    (h₂ : b + a * (-a) + d = 2 * n) (h₁ : b * (-a) + a * d = 0)
    (h₀ : b * d = n ^ 2 + c) : False := by
  by_cases ha : a = 0
  · have hsum : b + d = 2 * n := by simpa [ha] using h₂
    have hd : d = 2 * n - b := by omega
    rw [hd] at h₀
    nlinarith only [h₀, hc, sq_nonneg (b - n)]
  have hzero : a * (d - b) = 0 := by linear_combination h₁
  have hd : d = b := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ha)
  subst d
  have ha_sq : a ^ 2 = 2 * b - 2 * n := by nlinarith only [h₂]
  have hnb : n < b := by nlinarith only [ha_sq, sq_pos_of_ne_zero ha]
  have hb : b < n + 2 := by
    by_contra! h
    have hsq : (n + 2) ^ 2 ≤ b ^ 2 := sq_le_sq' (by omega) h
    nlinarith only [hn, hcmax, h₀, hsq]
  have hb' : b = n + 1 := by omega
  have ha_two : a * a = 2 := by rw [hb'] at ha_sq; nlinarith only [ha_sq]
  exact Int.sq_ne_two_mod_four a (by rw [ha_two]; decide)

private lemma irreducible_quartic {n c : ℤ} (hn : 0 < n) (hc : 0 < c) (hcmax : c ≤ n + 2) :
    Irreducible (((X : ℤ[X]) ^ 2 + C n) ^ 2 + C c) := by
  let P : ℤ[X] := (X ^ 2 + C n) ^ 2 + C c
  change Irreducible P
  have hdeg : P.natDegree = 4 := by
    simp only [P, natDegree_add_C, natDegree_pow, natDegree_X]
  have hexpand : P = X ^ 4 + C (2 * n) * X ^ 2 + C (n ^ 2 + c) := by
    dsimp [P]
    simp only [map_mul, map_add, map_pow, map_ofNat]
    ring
  have hmon : P.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one 4 hdeg.le
    rw [hexpand]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
    norm_num
  have no_linear (f g : ℤ[X]) (hf : f.Monic) (hf1 : f.natDegree = 1)
      (hfg : f * g = P) : False := by
    have hz : P.eval (-f.coeff 0) = 0 := by
      rw [← hfg, eval_mul, hf.eq_X_add_C hf1]
      simp
    have hp : 0 < P.eval (-f.coeff 0) := by
      simpa only [P, eval_add, eval_pow, eval_X, eval_C] using
        add_pos_of_nonneg_of_pos (sq_nonneg ((-f.coeff 0) ^ 2 + n)) hc
    exact hp.ne' hz
  refine hmon.irreducible_iff_natDegree.mpr ⟨?_, ?_⟩
  · intro h
    simp [h] at hdeg
  · intro f g hf hg hfg
    by_contra! h
    have hsum : f.natDegree + g.natDegree = 4 := by
      rw [← hf.natDegree_mul hg, hfg, hdeg]
    have hnf : f.natDegree ≠ 1 := fun hf1 => no_linear f g hf hf1 hfg
    have hng : g.natDegree ≠ 1 := fun hg1 => no_linear g f hg hg1 (by rwa [mul_comm])
    have hdf : f.natDegree = 2 := by omega
    have hdg : g.natDegree = 2 := by omega
    have hf₂ : f.coeff 2 = 1 := hdf ▸ hf.coeff_natDegree
    have hg₂ : g.coeff 2 = 1 := hdg ▸ hg.coeff_natDegree
    have hf₃ : f.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hg₃ : g.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    -- Compare the four coefficients below the leading term.
    have coeff_eq (k : ℕ) :
        (∑ i ∈ Finset.range (k + 1), f.coeff i * g.coeff (k - i)) =
          (X ^ 4 + C (2 * n) * X ^ 2 + C (n ^ 2 + c)).coeff k := by
      rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j),
        ← coeff_mul, hfg, hexpand]
    have h₃ := coeff_eq 3
    have h₂ := coeff_eq 2
    have h₁ := coeff_eq 1
    have h₀ := coeff_eq 0
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C] at h₃ h₂ h₁ h₀
    norm_num [Finset.sum_range_succ, hf₂, hg₂, hf₃, hg₃] at h₃ h₂ h₁ h₀
    have hlinear : g.coeff 1 = -f.coeff 1 := by omega
    rw [hlinear] at h₂ h₁
    exact incompatible_coefficients hn hc hcmax h₂ h₁ h₀

end OMA

theorem OMA.solution : OMA.R_oeis_a093245_R1.H2 := by
  intro n hn _ c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have hcpos : 0 < c := by omega
  have hcmax : c ≤ n + 2 := by omega
  apply OMA.irreducible_quartic
  · exact_mod_cast hn
  · exact_mod_cast hcpos
  · exact_mod_cast hcmax
