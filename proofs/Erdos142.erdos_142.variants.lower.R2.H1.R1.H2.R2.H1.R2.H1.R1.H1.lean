import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1
import Mathlib.Combinatorics.Additive.AP.Three.Behrend



open Finset Real

private lemma cyclic_lift {N : ℕ} {S : Finset ℕ} (hS : S ⊆ range N)
    (hfree : ThreeAPFree (S : Set ℕ)) :
    ∃ T : Finset (ZMod (2*N+1)), ThreeAPFree (T : Set (ZMod (2*N+1))) ∧
      T.card = S.card := by
  let cast (a : ℕ) : ZMod (2*N+1) := a
  have bound {a : ℕ} (ha : a ∈ S) : a < N := mem_range.mp (hS ha)
  have inj {a b : ℕ} (ha : a < 2*N+1) (hb : b < 2*N+1)
      (he : cast a = cast b) : a = b := by
    simpa only [cast, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb]
      using congrArg ZMod.val he
  refine ⟨S.image cast, ?_, card_image_of_injOn (fun a ha b hb he =>
    inj (by have := bound ha; omega) (by have := bound hb; omega) he)⟩
  intro a ha b hb c hc he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp ha)
  obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hb)
  obtain ⟨z, hz, rfl⟩ := mem_image.mp (mem_coe.mp hc)
  have hx' := bound hx
  have hy' := bound hy
  have hz' := bound hz
  have he' : x + z = y + y := inj (by omega) (by omega)
    (by simpa only [cast, Nat.cast_add] using he)
  exact congrArg cast (hfree hx hy hz he')

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1.H1 := by
  let K := ⌈9 * exp 64⌉₊
  refine ⟨K, ?_⟩
  intro N a hN ha
  obtain ⟨S, hS, hCard, hFree⟩ := rothNumberNat_spec N
  obtain ⟨D, hD, hSize⟩ := cyclic_lift hS hFree
  refine ⟨D, hD, ?_⟩
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : (0 : ℝ) < N := by positivity
  let u := √(log (N : ℝ))
  have hu : u ^ 2 = log (N : ℝ) := sq_sqrt (log_nonneg hN₁)
  have ha' : (a : ℝ)^4 ≤ (N : ℝ)^3 := by exact_mod_cast ha
  have ha₀ : (0 : ℝ) ≤ a := by positivity
  have hpow : (a : ℝ) ≤ (N : ℝ) ^ (3/4 : ℝ) := by
    have h := rpow_le_rpow (pow_nonneg ha₀ _) ha' (by norm_num : (0 : ℝ) ≤ 1/4)
    rw [← rpow_natCast_mul ha₀ 4, ← rpow_natCast_mul hN₀.le 3] at h
    simpa [div_eq_mul_inv] using h
  have hlarge : (a : ℝ) ≤ exp 64 * ((N : ℝ) * exp (-8*u)) :=
    hpow.trans (calc
      _ = exp (log (N : ℝ) * (3/4)) := rpow_def_of_pos hN₀ _
      _ ≤ exp (64 + (log (N : ℝ) + -8*u)) := exp_le_exp.mpr (by
        nlinarith only [sq_nonneg (u-16), hu])
      _ = _ := by rw [exp_add, exp_add, exp_log hN₀])
  have hBehrend : (N : ℝ) * exp (-4*u) ≤ (D.card : ℝ) := by
    rw [hSize, hCard]
    exact Behrend.roth_lower_bound
  have hSquare : (N : ℝ)^2 * exp (-8*u) ≤ (D.card : ℝ)^2 := by
    calc
      _ = ((N : ℝ) * exp (-4*u))^2 := by
        rw [mul_pow, pow_two (exp _), ← exp_add]
        congr 2
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hBehrend 2
  have hK : 9 * exp 64 ≤ (K : ℝ) := Nat.le_ceil _
  have hResult : (a : ℝ) * (2*(N : ℝ)+1)^2 ≤ (K : ℝ) * N * (D.card : ℝ)^2 := by
    calc
      _ ≤ (a : ℝ) * (3*(N : ℝ))^2 := by gcongr; linarith only [hN₁]
      _ ≤ (exp 64 * ((N : ℝ) * exp (-8*u))) * (3*(N : ℝ))^2 := by gcongr
      _ = (9 * exp 64) * (N : ℝ) * ((N : ℝ)^2 * exp (-8*u)) := by ring
      _ ≤ (9 * exp 64) * (N : ℝ) * (D.card : ℝ)^2 := by gcongr
      _ ≤ _ := by gcongr
  exact_mod_cast hResult
