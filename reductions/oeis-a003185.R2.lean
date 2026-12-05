import OMAStatements.S_oeis_a003185

-- Credit: @bennybuoy
namespace OMA.R_oeis_a003185_R2

open CongruenceSubgroup UpperHalfPlane

-- The initial dimension can be computed from weight-four modular symbols.
def H1 : Prop := Module.finrank ℂ (CuspForm (Gamma0 96) 4) = 40

-- At weight six the level-96 cusp eta products already give a coefficient matrix of rank 32
-- modulo 101 when truncated to exponents 1 through 32.
def H2 : Prop :=
  Function.Surjective (fun (f : CuspForm (Gamma0 96) 6) (i : Fin 32) =>
    (qExpansion 1 f).coeff (i.val + 1))

-- The oldform 2 E₂(96z) - E₂(48z) has constant term one and its
-- first possible nonconstant term has exponent 48.
def H3 : Prop :=
  ∃ E : ModularForm (Gamma0 96) 2, 33 ≤ (1 - qExpansion 1 E).order

-- The eta quotient with exponents 2, -4, -6, 12 at divisors 16, 32, 48, 96
-- has weight two and divisor 32 times the cusp at infinity. Division therefore
-- preserves cuspidality precisely when coefficients 1 through 32 vanish.
def H4 : Prop :=
  ∃ D : ModularForm (Gamma0 96) 2, (∀ z, D z ≠ 0) ∧
    ∀ (k : ℤ) (f : CuspForm (Gamma0 96) (k + 2)),
      (∀ i : Fin 32, (qExpansion 1 f).coeff (i.val + 1) = 0) ↔
        ∃ g : CuspForm (Gamma0 96) k, g.mulModularForm D = f

lemma level_period : (1 : ℝ) ∈
    (Gamma0 96 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

lemma interpolate (base : H2) (oldform : H3) (n : ℕ) :
    Function.Surjective (fun (f : CuspForm (Gamma0 96) (2 * (n : ℤ) + 6)) (i : Fin 32) =>
      (qExpansion 1 f).coeff (i.val + 1)) := by
  obtain ⟨E, hE⟩ := oldform
  induction n with
  | zero => simpa [H2] using base
  | succ n ih =>
    intro v
    obtain ⟨f, hf⟩ := ih v
    refine ⟨CuspForm.mcast (by push_cast; ring) (f.mulModularForm E), ?_⟩
    funext i
    change (qExpansion 1 (⇑f * ⇑E)).coeff (i.val + 1) = v i
    rw [ModularForm.qExpansion_mul_coe one_pos level_period f E]
    have hi : i.val + 1 < 33 := by omega
    have horder : ((i.val + 1 : ℕ) : ℕ∞) < (1 - qExpansion 1 E).order :=
      (show ((i.val + 1 : ℕ) : ℕ∞) < 33 by exact_mod_cast hi).trans_le hE
    have hcoeff := PowerSeries.coeff_mul_one_sub_of_lt_order
      (φ := qExpansion 1 f) (i.val + 1) horder
    rw [sub_sub_cancel] at hcoeff
    exact hcoeff.trans (congrFun hf i)

lemma dimension_step (k : ℤ) [FiniteDimensional ℂ (CuspForm (Gamma0 96) k)]
    (division : H4)
    (surj : Function.Surjective (fun (f : CuspForm (Gamma0 96) (k + 2)) (i : Fin 32) =>
      (qExpansion 1 f).coeff (i.val + 1))) :
    Module.finrank ℂ (CuspForm (Gamma0 96) (k + 2)) =
      Module.finrank ℂ (CuspForm (Gamma0 96) k) + 32 := by
  obtain ⟨D, hD, divide⟩ := division
  let mulD : CuspForm (Gamma0 96) k →ₗ[ℂ] CuspForm (Gamma0 96) (k + 2) :=
    { toFun := fun f => f.mulModularForm D
      map_add' := by intro f g; ext z; exact add_mul _ _ _
      map_smul' := by intro a f; ext z; exact mul_assoc _ _ _ }
  let jet : CuspForm (Gamma0 96) (k + 2) →ₗ[ℂ] (Fin 32 → ℂ) :=
    { toFun := fun f i => (qExpansion 1 f).coeff (i.val + 1)
      map_add' := by
        intro f g
        funext i
        change (qExpansion 1 (⇑f + ⇑g)).coeff _ = _
        rw [ModularForm.qExpansion_add one_pos level_period f g, map_add]
        rfl
      map_smul' := by
        intro a f
        funext i
        change (qExpansion 1 (a • ⇑f)).coeff _ = _
        rw [ModularForm.qExpansion_smul one_pos level_period a f, map_smul]
        rfl }
  have inj : Function.Injective mulD := by
    intro f g h
    ext z
    exact mul_right_cancel₀ (hD z) (congrArg (fun u : CuspForm _ (k + 2) => u z) h)
  have hExact : Function.Exact mulD jet := by
    intro f
    exact (funext_iff).trans (divide k f)
  let : FiniteDimensional ℂ (CuspForm (Gamma0 96) (k + 2)) :=
    Module.Finite.of_exact hExact surj
  have h := jet.finrank_range_add_finrank_ker
  rw [hExact.linearMap_ker_eq, LinearMap.finrank_range_of_inj inj,
    LinearMap.range_eq_top.mpr (show Function.Surjective jet from surj),
    finrank_top, Module.finrank_fin_fun] at h
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a003185.main := by
  intro base jets oldform division n
  have dim (m : ℕ) : Module.finrank ℂ (CuspForm (Gamma0 96) (2 * (m : ℤ) + 4)) =
      32 * m + 40 := by
    induction m with
    | zero => simpa [H1] using base
    | succ m ih =>
      let k := 2 * (m : ℤ) + 4
      let : FiniteDimensional ℂ (CuspForm (Gamma0 96) k) :=
        FiniteDimensional.of_finrank_pos (by dsimp [k]; rw [ih]; omega)
      have hw : k + 2 = 2 * (m : ℤ) + 6 := by dsimp [k]; ring
      have step := dimension_step k division (by rw [hw]; exact interpolate jets oldform m)
      rw [show 2 * ((m + 1 : ℕ) : ℤ) + 4 = k + 2 by dsimp [k]; ring]
      rw [step, show Module.finrank ℂ (CuspForm (Gamma0 96) k) = _ from ih]
      omega
  rw [show 2 * ((n : ℤ) + 2) = 2 * (n : ℤ) + 4 by ring, dim]
  unfold OMA.S_oeis_a003185.a
  push_cast
  ring

end OMA.R_oeis_a003185_R2
