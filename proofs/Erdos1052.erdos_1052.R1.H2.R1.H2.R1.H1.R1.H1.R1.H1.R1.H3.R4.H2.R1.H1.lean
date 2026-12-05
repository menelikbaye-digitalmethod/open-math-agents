import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R4_H2_R1
import Mathlib.Tactic.NormNum.Prime

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R4_H2_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem E1052_exclude2161 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsize : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hnot23 : ¬ 23 ∣ n) (hcard : 2 ≤ S.card) (h974 : 974849 ∈ S)
    (hres : n.factorization 974849 % 16 = 8) : False := by
  classical
  have hz := (hS 974849).mp h974
  have h974n : 974849 ∣ n := (dvd_pow_self 974849 (by decide : 2 ≠ 0)).trans hz.2.2
  have h2161raw : 2161 ∣ 2 * n :=
    ((by decide : 2161 ∣ (974849 : ℕ)^8 + 1).trans
      (layer (z := 974849) (d := 8) hres)).trans (ufac hn hz.1 h974n)
  have h2161 : 2161 ∣ n :=
    (by decide : Nat.Coprime 2161 2).dvd_of_dvd_mul_left h2161raw
  have hp : Nat.Prime 2161 := by norm_num
  have hpos := hp.dvd_iff_one_le_factorization hn.2.ne' |>.mp h2161
  have hrep : 2 ≤ n.factorization 2161 := by
    by_contra! h
    have he : n.factorization 2161 = 1 := le_antisymm (by omega) hpos
    have hd := ufac hn hp h2161
    rw [he, pow_one] at hd
    have h23 : 23 ∣ n := (by decide : Nat.Coprime 23 2).dvd_of_dvd_mul_left
      ((by decide : 23 ∣ (2161 : ℕ) + 1).trans hd)
    exact hnot23 h23
  have hmem : 2161 ∈ S :=
    (hS _).mpr ⟨hp, by decide, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hrep⟩
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hden (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have hc : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hsize z hz).2
    linarith only [hc]
  have hone (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (hden z hz)).mpr
    have hz0 : 0 ≤ (S.card : ℚ) := Nat.cast_nonneg _
    linarith only [hz0]
  have hrem : 1 ≤ ∏ z ∈ S.erase 2161, f z :=
    Finset.one_le_prod (fun z hz => hone z (Finset.mem_of_mem_erase hz))
  have hle : f 2161 ≤ ∏ z ∈ S, f z := by
    rw [← Finset.prod_erase_mul S f hmem]
    exact le_mul_of_one_le_left (zero_le_one.trans (hone 2161 hmem)) hrem
  have hbound := (div_le_iff₀ (hden 2161 hmem)).mp (hle.trans hprod)
  have hc : (2 : ℚ) ≤ S.card := by exact_mod_cast hcard
  norm_num at hbound
  linarith only [hbound, hc]

/-- The residue class forces 2161. A simple factor 2161 forces 23;
a repeated factor alone exceeds the allowed product. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R4_H2_R1.H1 := by
  classical
  refine ⟨0, ?_⟩
  intro n hn _ S hS hsize hprod _ _ _ _ _ _ _ _ _ hsmall _ _ _ _
    hcard _ _ _ _ _ h974 _ _ _ hres
  apply False.elim (E1052_exclude2161 hn S hS hsize hprod ?_ hcard h974 hres)
  intro h23
  have he := hsmall 23 (by decide) h23 (by decide)
  revert he
  decide
