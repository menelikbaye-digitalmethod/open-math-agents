import OMAStatements.S_mo_218919

open Matrix

namespace OpusFour

theorem exists_congr_one (r : ℕ) (S : Matrix (Fin r) (Fin r) ℂ) (hS : Sᵀ = S) (hd : S.det ≠ 0) :
    ∃ M : Matrix (Fin r) (Fin r) ℂ, Mᵀ * S * M = 1 := by
  set B := Matrix.toBilin' S with hB
  have hsymm : LinearMap.IsSymm B := by
    rw [← LinearMap.BilinForm.isSymm_iff]
    constructor
    intro x y
    simp only [hB, Matrix.toBilin'_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : S j i = S i j := congrFun (congrFun hS i) j
    rw [this]; ring
  letI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  set e := finCongr (Module.finrank_fin_fun ℂ (n := r))
  set w := v.reindex e with hw
  have hwo : B.iIsOrtho w := by
    intro i j hij
    show B (w i) (w j) = 0
    rw [hw, Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hv (fun h => hij (e.symm.injective h))
  have hnd := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' S hd
  have hdiag := hwo.not_isOrtho_basis_self_of_nondegenerate hnd
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (B (w i) (w i)) two_pos
  have hs0 : ∀ i, s i ≠ 0 := by
    intro i h
    apply hdiag i
    rw [← hs i, h]; ring
  refine ⟨Matrix.of fun k i => w i k * (s i)⁻¹, ?_⟩
  ext i j
  have key : ((Matrix.of fun k i => w i k * (s i)⁻¹)ᵀ * S * Matrix.of fun k i => w i k * (s i)⁻¹) i j
      = (s i)⁻¹ * (s j)⁻¹ * B (w i) (w j) := by
    simp only [hB, Matrix.toBilin'_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [key]
  by_cases hij : i = j
  · subst hij
    rw [← hs i, Matrix.one_apply_eq]
    field_simp [hs0 i]
  · rw [hwo hij, Matrix.one_apply_ne hij]
    ring

theorem exists_gTg (r : ℕ) (S : Matrix (Fin r) (Fin r) ℂ) (hS : Sᵀ = S) (hd : S.det = 1) :
    ∃ g : Matrix.SpecialLinearGroup (Fin r) ℂ, (g : Matrix (Fin r) (Fin r) ℂ)ᵀ * g = S := by
  obtain ⟨M, hM⟩ := exists_congr_one r S hS (by rw [hd]; exact one_ne_zero)
  have hdetM : M.det * M.det = 1 := by
    have := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd, Matrix.det_one] at this
    rw [← this]; ring
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdetM)
  have hMt : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact hMu
  set A := M⁻¹ with hA
  have hAA : Aᵀ * A = S := by
    calc Aᵀ * A = (Mᵀ)⁻¹ * M⁻¹ := by rw [hA, Matrix.transpose_nonsing_inv]
      _ = (Mᵀ)⁻¹ * (Mᵀ * S * M) * M⁻¹ := by rw [hM, Matrix.mul_one]
      _ = S := by
        rw [Matrix.mul_assoc Mᵀ, Matrix.nonsing_inv_mul_cancel_left _ _ hMt,
          Matrix.mul_nonsing_inv_cancel_right _ _ hMu]
  have hdA : A.det * A.det = 1 := by
    have := congrArg Matrix.det hAA
    rw [Matrix.det_mul, Matrix.det_transpose, hd] at this
    exact this
  rcases mul_self_eq_one_iff.mp hdA with h1 | h1
  · exact ⟨⟨A, h1⟩, hAA⟩
  · have hne : Nonempty (Fin r) := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      rw [Matrix.det_isEmpty] at h1
      norm_num at h1
    obtain ⟨i0⟩ := hne
    set D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => if i = i0 then (-1 : ℂ) else 1 with hD
    have hDD : Dᵀ * D = 1 := by
      rw [hD, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      split_ifs <;> norm_num
    have hdD : D.det = -1 := by
      rw [hD, Matrix.det_diagonal]
      simp [Finset.prod_ite_eq']
    refine ⟨⟨D * A, ?_⟩, ?_⟩
    · rw [Matrix.det_mul, hdD, h1]; norm_num
    · show (D * A)ᵀ * (D * A) = S
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ, hDD, Matrix.one_mul, hAA]

theorem contG (r : ℕ) :
    Continuous (fun g : Matrix.SpecialLinearGroup (Fin r) ℂ => (g : Matrix (Fin r) (Fin r) ℂ)) :=
  continuous_iff_le_induced.mpr fun _ a => a

instance act (r : ℕ) :
    MulAction (Matrix.SpecialLinearGroup (Fin r) ℂ) (OMA.S_mo_218919.SymDetOne r) where
  smul h S := ⟨((h⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ * S.1 *
      ((h⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ), by
      simp [Matrix.transpose_mul, S.2.1, Matrix.mul_assoc], by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, S.2.2,
        Matrix.SpecialLinearGroup.det_coe]; ring⟩
  one_smul S := by
    apply Subtype.ext
    change (((1 : Matrix.SpecialLinearGroup (Fin r) ℂ)⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) :
      Matrix (Fin r) (Fin r) ℂ)ᵀ * S.1 * (((1 : Matrix.SpecialLinearGroup (Fin r) ℂ)⁻¹ :
      Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = S.1
    simp
  mul_smul a b S := by
    apply Subtype.ext
    change (((a * b)⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ * S.1 *
      (((a * b)⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) =
      ((a⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ *
      (((b⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ * S.1 *
      ((b⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) *
      ((a⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

theorem smul_val (r : ℕ) (h : Matrix.SpecialLinearGroup (Fin r) ℂ) (S : OMA.S_mo_218919.SymDetOne r) :
    ((h • S : OMA.S_mo_218919.SymDetOne r) : Matrix (Fin r) (Fin r) ℂ) =
      ((h⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ * S.1 *
      ((h⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := rfl

instance contSMul (r : ℕ) :
    ContinuousSMul (Matrix.SpecialLinearGroup (Fin r) ℂ) (OMA.S_mo_218919.SymDetOne r) := by
  constructor
  apply Continuous.subtype_mk
  have h1 : Continuous fun p : Matrix.SpecialLinearGroup (Fin r) ℂ × OMA.S_mo_218919.SymDetOne r =>
      ((p.1⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) :=
    (contG r).comp (continuous_inv.comp continuous_fst)
  have h2 : Continuous fun p : Matrix.SpecialLinearGroup (Fin r) ℂ × OMA.S_mo_218919.SymDetOne r =>
      (p.2 : Matrix (Fin r) (Fin r) ℂ) := continuous_subtype_val.comp continuous_snd
  exact ((h1.matrix_transpose).matrix_mul h2).matrix_mul h1

def one (r : ℕ) : OMA.S_mo_218919.SymDetOne r := ⟨1, by simp, by simp⟩

theorem inv_smul_one (r : ℕ) (g : Matrix.SpecialLinearGroup (Fin r) ℂ) :
    ((g⁻¹ • one r : OMA.S_mo_218919.SymDetOne r) : Matrix (Fin r) (Fin r) ℂ) =
      (g : Matrix (Fin r) (Fin r) ℂ)ᵀ * g := by
  rw [smul_val]
  simp [one]

instance pretrans (r : ℕ) :
    MulAction.IsPretransitive (Matrix.SpecialLinearGroup (Fin r) ℂ) (OMA.S_mo_218919.SymDetOne r) := by
  have hall : ∀ S : OMA.S_mo_218919.SymDetOne r, ∃ a : Matrix.SpecialLinearGroup (Fin r) ℂ, a • one r = S := by
    intro S
    obtain ⟨g, hg⟩ := exists_gTg r S.1 S.2.1 S.2.2
    exact ⟨g⁻¹, Subtype.ext (by rw [inv_smul_one, hg])⟩
  constructor
  intro S T
  obtain ⟨a, ha⟩ := hall S
  obtain ⟨b, hb⟩ := hall T
  refine ⟨b * a⁻¹, ?_⟩
  rw [mul_smul, ← ha, inv_smul_smul, hb]

theorem closedEmbG (r : ℕ) :
    Topology.IsClosedEmbedding (fun g : Matrix.SpecialLinearGroup (Fin r) ℂ => (g : Matrix (Fin r) (Fin r) ℂ)) := by
  refine ⟨⟨⟨rfl⟩, Subtype.val_injective⟩, ?_⟩
  have : Set.range (fun g : Matrix.SpecialLinearGroup (Fin r) ℂ => (g : Matrix (Fin r) (Fin r) ℂ)) =
      {M | M.det = 1} := by
    ext M
    constructor
    · rintro ⟨g, rfl⟩
      exact g.2
    · intro h
      exact ⟨⟨M, h⟩, rfl⟩
  rw [this]
  exact isClosed_eq (continuous_id.matrix_det) continuous_const

theorem closedEmbX (r : ℕ) :
    Topology.IsClosedEmbedding (fun S : OMA.S_mo_218919.SymDetOne r => (S : Matrix (Fin r) (Fin r) ℂ)) := by
  refine ⟨⟨⟨rfl⟩, Subtype.val_injective⟩, ?_⟩
  have : Set.range (fun S : OMA.S_mo_218919.SymDetOne r => (S : Matrix (Fin r) (Fin r) ℂ)) =
      {M | Mᵀ = M} ∩ {M | M.det = 1} := by
    ext M
    constructor
    · rintro ⟨S, rfl⟩
      exact S.2
    · intro h
      exact ⟨⟨M, h⟩, rfl⟩
  rw [this]
  exact (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
    (isClosed_eq (continuous_id.matrix_det) continuous_const)

instance sigmaG (r : ℕ) : SigmaCompactSpace (Matrix.SpecialLinearGroup (Fin r) ℂ) := by
  haveI : SigmaCompactSpace (Matrix (Fin r) (Fin r) ℂ) := inferInstanceAs (SigmaCompactSpace (Fin r → Fin r → ℂ))
  exact (closedEmbG r).sigmaCompactSpace

instance locX (r : ℕ) : LocallyCompactSpace (OMA.S_mo_218919.SymDetOne r) := by
  haveI : LocallyCompactSpace (Matrix (Fin r) (Fin r) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin r → Fin r → ℂ))
  exact (closedEmbX r).locallyCompactSpace

theorem openF (r : ℕ) :
    IsOpenMap (fun g : Matrix.SpecialLinearGroup (Fin r) ℂ =>
      (⟨(g : Matrix (Fin r) (Fin r) ℂ)ᵀ * g, by simp [Matrix.transpose_mul], by simp [Matrix.det_mul]⟩ :
        OMA.S_mo_218919.SymDetOne r)) := by
  have h1 := isOpenMap_smul_of_sigmaCompact (G := Matrix.SpecialLinearGroup (Fin r) ℂ) (one r)
  have h2 : IsOpenMap (fun g : Matrix.SpecialLinearGroup (Fin r) ℂ => g⁻¹) :=
    (Homeomorph.inv (Matrix.SpecialLinearGroup (Fin r) ℂ)).isOpenMap
  have h3 := h1.comp h2
  convert h3 using 1
  funext g
  apply Subtype.ext
  exact (inv_smul_one r g).symm

end OpusFour

theorem OMA.solution : type_of% @OMA.S_mo_218919.main := by
  intro r
  let F : Matrix.SpecialLinearGroup (Fin r) ℂ → OMA.S_mo_218919.SymDetOne r := fun g =>
    ⟨(g : Matrix (Fin r) (Fin r) ℂ)ᵀ * g, by simp [Matrix.transpose_mul], by simp [Matrix.det_mul]⟩
  have hinv : ∀ a b : Matrix.SpecialLinearGroup (Fin r) ℂ,
      (MulAction.orbitRel (OMA.S_mo_218919.SO r) (Matrix.SpecialLinearGroup (Fin r) ℂ)) a b →
        F a = F b := by
    intro a b hab
    obtain ⟨k, hk⟩ := MulAction.orbitRel_apply.mp hab
    subst hk
    apply Subtype.ext
    have hk2 : ((k : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ *
        ((k : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = 1 := k.2
    show ((((k : Matrix.SpecialLinearGroup (Fin r) ℂ) * b : Matrix.SpecialLinearGroup (Fin r) ℂ) :
        Matrix (Fin r) (Fin r) ℂ))ᵀ * (((k : Matrix.SpecialLinearGroup (Fin r) ℂ) * b :
        Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) =
        (b : Matrix (Fin r) (Fin r) ℂ)ᵀ * b
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (b : Matrix (Fin r) (Fin r) ℂ), hk2, Matrix.one_mul]
  let L : OMA.S_mo_218919.Orbits r → OMA.S_mo_218919.SymDetOne r := Quotient.lift F hinv
  have hinj : Function.Injective L := by
    intro x y hxy
    induction x using Quotient.inductionOn with
    | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
    have hab : (a : Matrix (Fin r) (Fin r) ℂ)ᵀ * a = (b : Matrix (Fin r) (Fin r) ℂ)ᵀ * b :=
      congrArg Subtype.val hxy
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    have hmem : a * b⁻¹ ∈ OMA.S_mo_218919.SO r := by
      show ((a * b⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ *
        ((a * b⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = 1
      have hbb : (b : Matrix (Fin r) (Fin r) ℂ) * ((b⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) :
          Matrix (Fin r) (Fin r) ℂ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
      calc _ = ((b⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ *
            ((a : Matrix (Fin r) (Fin r) ℂ)ᵀ * a) *
            ((b⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
              simp only [Matrix.mul_assoc]
        _ = ((b : Matrix (Fin r) (Fin r) ℂ) * ((b⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) :
            Matrix (Fin r) (Fin r) ℂ))ᵀ * ((b : Matrix (Fin r) (Fin r) ℂ) *
            ((b⁻¹ : Matrix.SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) := by
              rw [hab, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hbb, Matrix.transpose_one, Matrix.one_mul]
    refine ⟨⟨a * b⁻¹, hmem⟩, ?_⟩
    show (a * b⁻¹) * b = a
    rw [inv_mul_cancel_right]
  have hsurj : Function.Surjective L := by
    intro S
    obtain ⟨g, hg⟩ := OpusFour.exists_gTg r S.1 S.2.1 S.2.2
    exact ⟨Quotient.mk _ g, Subtype.ext hg⟩
  let e0 := Equiv.ofBijective L ⟨hinj, hsurj⟩
  have hFc : Continuous F :=
    Continuous.subtype_mk (((OpusFour.contG r).matrix_transpose).matrix_mul (OpusFour.contG r)) _
  have hc : Continuous e0 := Continuous.quotient_lift hFc hinv
  have ho : IsOpenMap e0 := by
    intro U hU
    have heq : e0 '' U = F '' (Quotient.mk _ ⁻¹' U) := by
      rw [show F = L ∘ Quotient.mk _ from rfl, Set.image_comp,
        Set.image_preimage_eq _ Quotient.mk_surjective]
      rfl
    rw [heq]
    exact OpusFour.openF r _ (hU.preimage continuous_quotient_mk')
  exact ⟨e0.toHomeomorphOfContinuousOpen hc ho, fun g => rfl⟩

