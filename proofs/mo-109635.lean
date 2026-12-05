import OMAStatements.S_mo_109635
import Mathlib
theorem hd_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : OMA.S_mo_109635.Cube n) :
    hammingDist (Equiv.arrowCongr σ (Equiv.refl Bool) x)
      (Equiv.arrowCongr σ (Equiv.refl Bool) y) = hammingDist x y := by
  unfold hammingDist
  apply Finset.card_equiv σ.symm
  intro i
  simp

noncomputable def permAut {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_109635.CodeAut (∅ : Set (OMA.S_mo_109635.Cube n)) :=
  ⟨Equiv.arrowCongr σ (Equiv.refl Bool), fun x y => hd_perm σ x y, fun x => by simp⟩

theorem permAut_inj {n : ℕ} : Function.Injective (permAut (n := n)) := by
  intro σ τ h
  have h2 := congrArg (fun e => (e.1 : Equiv.Perm _)) h
  simp only [permAut] at h2
  apply Equiv.symm_bijective.injective
  ext i
  have h3 := congrArg (fun e : Equiv.Perm (OMA.S_mo_109635.Cube n) => e (fun j => decide (j = σ.symm i))) h2
  have h4 := congrFun h3 i
  simp [Equiv.arrowCongr_apply] at h4
  rw [h4]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109635.main) := by
  rintro ⟨c, hc, N, hN⟩
  have h := hN (N + 2) (by omega) ∅ (by simp)
  have hcard : (Nat.factorial (N+2) : ℝ) ≤ Nat.card (OMA.S_mo_109635.CodeAut (∅ : Set (OMA.S_mo_109635.Cube (N+2)))) := by
    have : Finite (OMA.S_mo_109635.CodeAut (∅ : Set (OMA.S_mo_109635.Cube (N+2)))) := by
      unfold OMA.S_mo_109635.CodeAut; infer_instance
    have := Nat.card_le_card_of_injective _ (permAut_inj (n := N+2))
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    exact_mod_cast this
  have hpos : (0:ℝ) < (Nat.factorial (N+2) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hgt : (1:ℝ) < ((N+2 : ℕ) : ℝ) ^ (c * (N+2 : ℕ)) := by
    apply Real.one_lt_rpow
    · push_cast; linarith
    · positivity
  have : (Nat.factorial (N+2) : ℝ) / ((N+2 : ℕ) : ℝ) ^ (c * (N+2 : ℕ)) < Nat.factorial (N+2) := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

