import OMAStatements.S_mo_352173
import Mathlib

-- Problem: characters of sets of representations closed under tensor product (MathOverflow 352173)
-- Counterexample: G = Multiplicative ℤ, U = the one-dimensional characters n ↦ a ^ n with a a
-- positive real. U is closed under tensor product and proper (n ↦ (-1) ^ n is not in U), but no
-- g ≠ 1 has χ(g) = χ(1) for all of U, since 2 ^ n ≠ 1 for n ≠ 0.

namespace OMA.P352173

open OMA.S_mo_352173

abbrev G := Multiplicative ℤ

/-- The one-dimensional representation `n ↦ a ^ n`. -/
noncomputable def chr (a : ℂˣ) : CRep G where
  V := ℂ
  ρ :=
    { toFun := fun g => ((a ^ (Multiplicative.toAdd g) : ℂˣ) : ℂ) • LinearMap.id
      map_one' := by ext; simp
      map_mul' := by
        intro g h
        ext
        simp [zpow_add, mul_comm] }

theorem chr_apply (a : ℂˣ) (g : G) (x : ℂ) :
    (chr a).ρ g x = ((a ^ (Multiplicative.toAdd g) : ℂˣ) : ℂ) * x := rfl

theorem chr_irrep (a : ℂˣ) : IsIrrep (chr a) := by
  refine ⟨inferInstanceAs (FiniteDimensional ℂ ℂ), ?_⟩
  exact
    { exists_pair_ne := ⟨⊥, ⊤, by
        intro h
        have h2 := congrArg Subrepresentation.toSubmodule h
        exact (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤) h2⟩
      eq_bot_or_eq_top := by
        intro W
        rcases eq_bot_or_eq_top (show Submodule ℂ ℂ from W.toSubmodule) with h | h
        · exact Or.inl (Subrepresentation.toSubmodule_injective (by exact h))
        · exact Or.inr (Subrepresentation.toSubmodule_injective (by exact h)) }

theorem iso_eq (a b : ℂˣ) (h : Iso (chr a) (chr b)) : (a : ℂ) = b := by
  obtain ⟨e⟩ := h
  let f : ℂ →ₗ[ℂ] ℂ := e.toLinearEquiv.toLinearMap
  have h1 : f (((a ^ (1 : ℤ) : ℂˣ) : ℂ) * 1) = ((b ^ (1 : ℤ) : ℂˣ) : ℂ) * f 1 :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (Multiplicative.ofAdd 1)) (1 : ℂ)
  have hne : f 1 ≠ 0 := by
    intro h0
    have hinj : Function.Injective f := e.toLinearEquiv.injective
    exact one_ne_zero (hinj (by rw [map_zero]; exact h0))
  rw [← smul_eq_mul, f.map_smul, smul_eq_mul] at h1
  simp only [zpow_one] at h1
  exact mul_right_cancel₀ hne h1

theorem chi_chr (a : ℂˣ) (g : G) :
    χ (chr a) g = ((a ^ (Multiplicative.toAdd g) : ℂˣ) : ℂ) := by
  show LinearMap.trace ℂ ℂ (((a ^ (Multiplicative.toAdd g) : ℂˣ) : ℂ) • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id]
  simp

theorem tensor_iso (a b : ℂˣ) :
    Iso (tensor (chr a) (chr b)) (dsum (fun _ : Fin 1 => chr (a * b))) := by
  refine ⟨Representation.Equiv.mk
    ((TensorProduct.lid ℂ ℂ).trans (DirectSum.lid ℂ ℂ (Fin 1)).symm) ?_⟩
  intro g
  apply TensorProduct.ext'
  intro (x : ℂ) (y : ℂ)
  apply DFinsupp.ext
  intro i
  fin_cases i
  show (DirectSum.lof ℂ (Fin 1) (fun _ => ℂ) 0
      (TensorProduct.lid ℂ ℂ (TensorProduct.map ((chr a).ρ g) ((chr b).ρ g) (x ⊗ₜ y)))) 0 =
    (chr (a * b)).ρ g ((DirectSum.lof ℂ (Fin 1) (fun _ => ℂ) 0
      (TensorProduct.lid ℂ ℂ (x ⊗ₜ y))) 0)
  simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  show TensorProduct.lid ℂ ℂ ((((a ^ Multiplicative.toAdd g : ℂˣ) : ℂ) * x) ⊗ₜ[ℂ]
      (((b ^ Multiplicative.toAdd g : ℂˣ) : ℂ) * y)) =
    (((a * b) ^ Multiplicative.toAdd g : ℂˣ) : ℂ) * TensorProduct.lid ℂ ℂ (x ⊗ₜ[ℂ] y)
  simp only [TensorProduct.lid_tmul, smul_eq_mul, mul_zpow, Units.val_mul]
  ring

def U : Set (CRep G) :=
  {π | ∃ a : ℂˣ, 0 < (a : ℂ).re ∧ (a : ℂ).im = 0 ∧ π = chr a}

end OMA.P352173

open OMA.S_mo_352173 OMA.P352173 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352173.main) := by
  intro hmain
  have key := hmain G U ⟨chr 1, 1, by simp, by simp, rfl⟩
    (by rintro π ⟨a, -, -, rfl⟩; exact chr_irrep a)
    (by
      rintro π ⟨a, ha1, ha2, rfl⟩ μ ⟨b, hb1, hb2, rfl⟩
      refine ⟨1, fun _ => chr (a * b), ?_, tensor_iso a b⟩
      intro i
      refine ⟨a * b, ?_, ?_, rfl⟩
      · simp [Complex.mul_re, ha2, hb2]; positivity
      · simp [Complex.mul_im, ha2, hb2])
  have hL : ∃ π : CRep G, IsIrrep π ∧ ∀ σ ∈ U, ¬ Iso π σ := by
    refine ⟨chr (-1), chr_irrep _, ?_⟩
    rintro σ ⟨a, ha1, -, rfl⟩ h
    have := iso_eq _ _ h
    rw [← this] at ha1
    norm_num at ha1
  obtain ⟨g, hg, hall⟩ := key.1 hL
  have h2 := hall (chr (Units.mk0 2 two_ne_zero)) ⟨_, by simp, by simp, rfl⟩
  rw [chi_chr, chi_chr] at h2
  simp only [toAdd_one, zpow_zero, Units.val_one, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at h2
  have h3' : ((((2 : ℝ) ^ (Multiplicative.toAdd g) : ℝ)) : ℂ) = 1 := by
    push_cast; exact h2
  have h3 : ((2 : ℝ) ^ (Multiplicative.toAdd g) : ℝ) = 1 := by
    exact_mod_cast h3'
  rw [zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h3
  exact hg (by simpa using congrArg Multiplicative.ofAdd h3)
