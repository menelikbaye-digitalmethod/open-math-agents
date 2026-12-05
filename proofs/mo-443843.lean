import OMAStatements.S_mo_443843

-- Credit: @Oceanswave
-- Disproof of mo-443843 using g = sl_2(C) x sl_2(C), its maximal unipotent subalgebra
-- n = C(e, 0) + C(0, e), and the 2-dimensional nilpotent n-module where both (e, 0) and (0, e)
-- act as the same nonzero strictly upper-triangular matrix E. If N were a direct summand of
-- a finite-dimensional g-module M, then T = p ∘ σ(h, -h) ∘ j would satisfy both
-- [T, E] = 2E and [T, E] = -2E, contradicting E ≠ 0.

namespace OMA.P_mo_443843

open OMA.S_mo_443843

private def Sl2 : Type := ℂ × ℂ × ℂ

private instance : AddCommGroup Sl2 := inferInstanceAs (AddCommGroup (ℂ × ℂ × ℂ))
private instance : Module ℂ Sl2 := inferInstanceAs (Module ℂ (ℂ × ℂ × ℂ))
private instance : FiniteDimensional ℂ Sl2 := inferInstanceAs (FiniteDimensional ℂ (ℂ × ℂ × ℂ))

private lemma sl2_ext {x y : Sl2} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) :
    x = y := Prod.ext h1 (Prod.ext h2 h3)

private lemma add_1 (x y : Sl2) : (x + y).1 = x.1 + y.1 := rfl
private lemma add_21 (x y : Sl2) : (x + y).2.1 = x.2.1 + y.2.1 := rfl
private lemma add_22 (x y : Sl2) : (x + y).2.2 = x.2.2 + y.2.2 := rfl
private lemma sub_1 (x y : Sl2) : (x - y).1 = x.1 - y.1 := rfl
private lemma sub_21 (x y : Sl2) : (x - y).2.1 = x.2.1 - y.2.1 := rfl
private lemma sub_22 (x y : Sl2) : (x - y).2.2 = x.2.2 - y.2.2 := rfl
private lemma neg_1 (x : Sl2) : (-x).1 = -x.1 := rfl
private lemma neg_21 (x : Sl2) : (-x).2.1 = -x.2.1 := rfl
private lemma neg_22 (x : Sl2) : (-x).2.2 = -x.2.2 := rfl
private lemma smul_1 (c : ℂ) (x : Sl2) : (c • x).1 = c * x.1 := rfl
private lemma smul_21 (c : ℂ) (x : Sl2) : (c • x).2.1 = c * x.2.1 := rfl
private lemma smul_22 (c : ℂ) (x : Sl2) : (c • x).2.2 = c * x.2.2 := rfl
private lemma zero_1 : (0 : Sl2).1 = 0 := rfl
private lemma zero_21 : (0 : Sl2).2.1 = 0 := rfl
private lemma zero_22 : (0 : Sl2).2.2 = 0 := rfl

private instance : Bracket Sl2 Sl2 where
  bracket x y :=
    (2 * (x.2.1 * y.1 - x.1 * y.2.1),
     x.1 * y.2.2 - x.2.2 * y.1,
     2 * (x.2.2 * y.2.1 - x.2.1 * y.2.2))

private lemma br_1 (x y : Sl2) : ⁅x, y⁆.1 = 2 * (x.2.1 * y.1 - x.1 * y.2.1) := rfl
private lemma br_21 (x y : Sl2) : ⁅x, y⁆.2.1 = x.1 * y.2.2 - x.2.2 * y.1 := rfl
private lemma br_22 (x y : Sl2) : ⁅x, y⁆.2.2 = 2 * (x.2.2 * y.2.1 - x.2.1 * y.2.2) := rfl

private instance : LieRing Sl2 where
  add_lie x y z := by apply sl2_ext <;> simp only [add_1, add_21, add_22, br_1, br_21, br_22] <;> ring
  lie_add x y z := by apply sl2_ext <;> simp only [add_1, add_21, add_22, br_1, br_21, br_22] <;> ring
  lie_self x := by apply sl2_ext <;> simp only [zero_1, zero_21, zero_22, br_1, br_21, br_22] <;> ring
  leibniz_lie x y z := by apply sl2_ext <;> simp only [add_1, add_21, add_22, br_1, br_21, br_22] <;> ring

private instance : LieAlgebra ℂ Sl2 where
  lie_smul c x y := by apply sl2_ext <;> simp only [smul_1, smul_21, smul_22, br_1, br_21, br_22] <;> ring

private abbrev G : Type := Sl2 × Sl2

private lemma g_add_1 (x y : G) : (x + y).1 = x.1 + y.1 := rfl
private lemma g_add_2 (x y : G) : (x + y).2 = x.2 + y.2 := rfl
private lemma g_sub_1 (x y : G) : (x - y).1 = x.1 - y.1 := rfl
private lemma g_sub_2 (x y : G) : (x - y).2 = x.2 - y.2 := rfl
private lemma g_smul_1 (c : ℂ) (x : G) : (c • x).1 = c • x.1 := rfl
private lemma g_smul_2 (c : ℂ) (x : G) : (c • x).2 = c • x.2 := rfl
private lemma g_zero_1 : (0 : G).1 = 0 := rfl
private lemma g_zero_2 : (0 : G).2 = 0 := rfl
private lemma g_br_1 (x y : G) : ⁅x, y⁆.1 = ⁅x.1, y.1⁆ := rfl
private lemma g_br_2 (x y : G) : ⁅x, y⁆.2 = ⁅x.2, y.2⁆ := rfl

private def eS : Sl2 := (1, 0, 0)
private def hS : Sl2 := (0, 1, 0)
private def fS : Sl2 := (0, 0, 1)

private lemma eS_1 : eS.1 = 1 := rfl
private lemma eS_21 : eS.2.1 = 0 := rfl
private lemma eS_22 : eS.2.2 = 0 := rfl
private lemma hS_1 : hS.1 = 0 := rfl
private lemma hS_21 : hS.2.1 = 1 := rfl
private lemma hS_22 : hS.2.2 = 0 := rfl
private lemma fS_1 : fS.1 = 0 := rfl
private lemma fS_21 : fS.2.1 = 0 := rfl
private lemma fS_22 : fS.2.2 = 1 := rfl

private def E1 : G := (eS, 0)
private def H1 : G := (hS, 0)
private def F1 : G := (fS, 0)
private def E2 : G := (0, eS)
private def H2 : G := (0, hS)
private def F2 : G := (0, fS)

private lemma br_eS_fS : ⁅eS, fS⁆ = hS := by
  apply sl2_ext <;> simp only [br_1, br_21, br_22, eS_1, eS_21, eS_22, fS_1, fS_21, fS_22, hS_1, hS_21, hS_22] <;> ring
private lemma br_fS_eS : ⁅fS, eS⁆ = -hS := by
  apply sl2_ext <;> simp only [br_1, br_21, br_22, neg_1, neg_21, neg_22, eS_1, eS_21, eS_22, fS_1, fS_21, fS_22, hS_1, hS_21, hS_22] <;> ring
private lemma br_hS_eS : ⁅hS, eS⁆ = (2 : ℂ) • eS := by
  apply sl2_ext <;> simp only [br_1, br_21, br_22, smul_1, smul_21, smul_22, eS_1, eS_21, eS_22, hS_1, hS_21, hS_22] <;> ring
private lemma br_eS_hS : ⁅eS, hS⁆ = (-2 : ℂ) • eS := by
  apply sl2_ext <;> simp only [br_1, br_21, br_22, smul_1, smul_21, smul_22, eS_1, eS_21, eS_22, hS_1, hS_21, hS_22] <;> ring
private lemma br_hS_fS : ⁅hS, fS⁆ = (-2 : ℂ) • fS := by
  apply sl2_ext <;> simp only [br_1, br_21, br_22, smul_1, smul_21, smul_22, fS_1, fS_21, fS_22, hS_1, hS_21, hS_22] <;> ring
private lemma br_fS_hS : ⁅fS, hS⁆ = (2 : ℂ) • fS := by
  apply sl2_ext <;> simp only [br_1, br_21, br_22, smul_1, smul_21, smul_22, fS_1, fS_21, fS_22, hS_1, hS_21, hS_22] <;> ring
private lemma sl2_br_ff (x : Sl2) : ⁅fS, ⁅fS, x⁆⁆ = (-2 * x.1) • fS := by
  apply sl2_ext <;> simp only [br_1, br_21, br_22, smul_1, smul_21, smul_22, fS_1, fS_21, fS_22] <;> ring
private lemma sl2_br_ee (x : Sl2) : ⁅eS, ⁅eS, x⁆⁆ = (-2 * x.2.2) • eS := by
  apply sl2_ext <;> simp only [br_1, br_21, br_22, smul_1, smul_21, smul_22, eS_1, eS_21, eS_22] <;> ring
private lemma sl2_br_e0 (x : Sl2) (ha : x.1 = 0) (hc : x.2.2 = 0) : ⁅eS, x⁆ = (-2 * x.2.1) • eS := by
  apply sl2_ext <;> simp only [br_1, br_21, br_22, smul_1, smul_21, smul_22, eS_1, eS_21, eS_22, ha, hc] <;> ring

private lemma not_solvable_of_triple (I : LieIdeal ℂ G)
    (E H F : G) (hE : E ∈ I) (hH : H ∈ I) (hF : F ∈ I) (hE0 : E ≠ 0)
    (hEF : ⁅E, F⁆ = H) (hHE : ⁅H, E⁆ = (2 : ℂ) • E) (hHF : ⁅H, F⁆ = (-2 : ℂ) • F) :
    ¬ LieAlgebra.IsSolvable I := by
  intro hsolv
  have hmem : ∀ k : ℕ,
      (⟨E, hE⟩ : I) ∈ LieAlgebra.derivedSeries ℂ I k ∧
      (⟨H, hH⟩ : I) ∈ LieAlgebra.derivedSeries ℂ I k ∧
      (⟨F, hF⟩ : I) ∈ LieAlgebra.derivedSeries ℂ I k := by
    intro k
    induction k with
    | zero => exact ⟨LieSubmodule.mem_top _, LieSubmodule.mem_top _, LieSubmodule.mem_top _⟩
    | succ k ih =>
      obtain ⟨hEk, hHk, hFk⟩ := ih
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        ← LieAlgebra.derivedSeries_def]
      refine ⟨?_, ?_, ?_⟩
      · have h1 := SMulMemClass.smul_mem ((2 : ℂ)⁻¹) (LieSubmodule.lie_mem_lie hHk hEk)
        have h2 : (2 : ℂ)⁻¹ • ⁅(⟨H, hH⟩ : I), (⟨E, hE⟩ : I)⁆ = (⟨E, hE⟩ : I) := by
          apply Subtype.ext; change (2 : ℂ)⁻¹ • ⁅H, E⁆ = E; rw [hHE, smul_smul]; norm_num
        rwa [h2] at h1
      · have h1 := LieSubmodule.lie_mem_lie hEk hFk
        have h2 : ⁅(⟨E, hE⟩ : I), (⟨F, hF⟩ : I)⁆ = (⟨H, hH⟩ : I) := Subtype.ext hEF
        rwa [h2] at h1
      · have h1 := SMulMemClass.smul_mem ((-2 : ℂ)⁻¹) (LieSubmodule.lie_mem_lie hHk hFk)
        have h2 : (-2 : ℂ)⁻¹ • ⁅(⟨H, hH⟩ : I), (⟨F, hF⟩ : I)⁆ = (⟨F, hF⟩ : I) := by
          apply Subtype.ext; change (-2 : ℂ)⁻¹ • ⁅H, F⁆ = F; rw [hHF, smul_smul]; norm_num
        rwa [h2] at h1
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable ℂ I
  have hEk := (hmem k).1
  rw [hk, LieSubmodule.mem_bot] at hEk
  exact hE0 (congrArg Subtype.val hEk)

private lemma ideal_extract (I : LieIdeal ℂ G) (E H F : G)
    (hEF : ⁅E, F⁆ = H) (hFE : ⁅F, E⁆ = -H) (hHE : ⁅H, E⁆ = (2 : ℂ) • E)
    (hEH : ⁅E, H⁆ = (-2 : ℂ) • E) (hHF : ⁅H, F⁆ = (-2 : ℂ) • F) (hFH : ⁅F, H⁆ = (2 : ℂ) • F)
    (hE0 : E ≠ 0) (hmem : E ∈ I ∨ F ∈ I) : ¬ LieAlgebra.IsSolvable I := by
  have htriple : E ∈ I ∧ H ∈ I ∧ F ∈ I := by
    rcases hmem with hE | hF
    · have hH : H ∈ I := by
        have h1 := I.smul_mem' (-1 : ℂ) (I.lie_mem (x := F) hE)
        have h2 : (-1 : ℂ) • ⁅F, E⁆ = H := by rw [hFE]; simp
        rwa [h2] at h1
      have hF : F ∈ I := by
        have h1 := I.smul_mem' ((2 : ℂ)⁻¹) (I.lie_mem (x := F) hH)
        have h2 : (2 : ℂ)⁻¹ • ⁅F, H⁆ = F := by rw [hFH, smul_smul]; norm_num
        rwa [h2] at h1
      exact ⟨hE, hH, hF⟩
    · have hH : H ∈ I := by
        have h1 : ⁅E, F⁆ ∈ I := I.lie_mem hF
        rwa [hEF] at h1
      have hE : E ∈ I := by
        have h1 := I.smul_mem' ((-2 : ℂ)⁻¹) (I.lie_mem (x := E) hH)
        have h2 : (-2 : ℂ)⁻¹ • ⁅E, H⁆ = E := by rw [hEH, smul_smul]; norm_num
        rwa [h2] at h1
      exact ⟨hE, hH, hF⟩
  exact not_solvable_of_triple I E H F htriple.1 htriple.2.1 htriple.2.2 hE0 hEF hHE hHF

private lemma inv_smul_mem {I : LieIdeal ℂ G} {c : ℂ} {y : G} (hc : c ≠ 0) (h : c • y ∈ I) :
    y ∈ I := by
  have h1 := I.smul_mem' c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1

private lemma rad_eq_bot : LieAlgebra.radical ℂ G = ⊥ := by
  rw [LieAlgebra.radical, sSup_eq_bot]
  intro I hI
  rw [Set.mem_ofPred_eq] at hI
  by_contra hne
  have hex : ∃ x ∈ I, x ≠ (0 : G) := by
    by_contra hall
    apply hne
    ext x
    rw [LieSubmodule.mem_bot]
    refine ⟨fun hx => ?_, fun hx => hx ▸ I.zero_mem⟩
    by_contra hx0
    exact hall ⟨x, hx, hx0⟩
  obtain ⟨x, hxI, hx0⟩ := hex
  have hcoord : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
    by_contra h
    exact hx0 (Prod.ext (by tauto) (by tauto))
  rcases hcoord with hx1 | hx2
  · refine ideal_extract I E1 H1 F1 (Prod.ext br_eS_fS (lie_zero 0))
      (Prod.ext br_fS_eS (by simp [F1, E1, H1])) (Prod.ext br_hS_eS (by simp [H1, E1]))
      (Prod.ext br_eS_hS (by simp [H1, E1])) (Prod.ext br_hS_fS (by simp [H1, F1]))
      (Prod.ext br_fS_hS (by simp [H1, F1]))
      (fun h => by have h1 : (1 : ℂ) = 0 := congrArg (fun z : G => z.1.1) h; norm_num at h1)
      ?_ hI
    by_cases ha : x.1.1 ≠ 0
    · right
      have h1 : ⁅F1, ⁅F1, x⁆⁆ ∈ I := I.lie_mem (I.lie_mem hxI)
      have h2 : ⁅F1, ⁅F1, x⁆⁆ = (-2 * x.1.1) • F1 :=
        Prod.ext (sl2_br_ff x.1) (by simp [F1])
      rw [h2] at h1
      exact inv_smul_mem (mul_ne_zero (by norm_num) ha) h1
    · by_cases hc : x.1.2.2 ≠ 0
      · left
        have h1 : ⁅E1, ⁅E1, x⁆⁆ ∈ I := I.lie_mem (I.lie_mem hxI)
        have h2 : ⁅E1, ⁅E1, x⁆⁆ = (-2 * x.1.2.2) • E1 :=
          Prod.ext (sl2_br_ee x.1) (by simp [E1])
        rw [h2] at h1
        exact inv_smul_mem (mul_ne_zero (by norm_num) hc) h1
      · left
        have ha0 : x.1.1 = 0 := of_not_not ha
        have hc0 : x.1.2.2 = 0 := of_not_not hc
        have hb : x.1.2.1 ≠ 0 := fun hb0 => hx1 (sl2_ext ha0 hb0 hc0)
        have h1 : ⁅E1, x⁆ ∈ I := I.lie_mem hxI
        have h2 : ⁅E1, x⁆ = (-2 * x.1.2.1) • E1 :=
          Prod.ext (sl2_br_e0 x.1 ha0 hc0) (by simp [E1])
        rw [h2] at h1
        exact inv_smul_mem (mul_ne_zero (by norm_num) hb) h1
  · refine ideal_extract I E2 H2 F2 (Prod.ext (lie_zero 0) br_eS_fS)
      (Prod.ext (by simp [F2, E2, H2]) br_fS_eS) (Prod.ext (by simp [H2, E2]) br_hS_eS)
      (Prod.ext (by simp [H2, E2]) br_eS_hS) (Prod.ext (by simp [H2, F2]) br_hS_fS)
      (Prod.ext (by simp [H2, F2]) br_fS_hS)
      (fun h => by have h1 : (1 : ℂ) = 0 := congrArg (fun z : G => z.2.1) h; norm_num at h1)
      ?_ hI
    by_cases ha : x.2.1 ≠ 0
    · right
      have h1 : ⁅F2, ⁅F2, x⁆⁆ ∈ I := I.lie_mem (I.lie_mem hxI)
      have h2 : ⁅F2, ⁅F2, x⁆⁆ = (-2 * x.2.1) • F2 :=
        Prod.ext (by simp [F2]) (sl2_br_ff x.2)
      rw [h2] at h1
      exact inv_smul_mem (mul_ne_zero (by norm_num) ha) h1
    · by_cases hc : x.2.2.2 ≠ 0
      · left
        have h1 : ⁅E2, ⁅E2, x⁆⁆ ∈ I := I.lie_mem (I.lie_mem hxI)
        have h2 : ⁅E2, ⁅E2, x⁆⁆ = (-2 * x.2.2.2) • E2 :=
          Prod.ext (by simp [E2]) (sl2_br_ee x.2)
        rw [h2] at h1
        exact inv_smul_mem (mul_ne_zero (by norm_num) hc) h1
      · left
        have ha0 : x.2.1 = 0 := of_not_not ha
        have hc0 : x.2.2.2 = 0 := of_not_not hc
        have hb : x.2.2.1 ≠ 0 := fun hb0 => hx2 (sl2_ext ha0 hb0 hc0)
        have h1 : ⁅E2, x⁆ ∈ I := I.lie_mem hxI
        have h2 : ⁅E2, x⁆ = (-2 * x.2.2.1) • E2 :=
          Prod.ext (by simp [E2]) (sl2_br_e0 x.2 ha0 hc0)
        rw [h2] at h1
        exact inv_smul_mem (mul_ne_zero (by norm_num) hb) h1

private def unipN : LieSubalgebra ℂ G where
  carrier := {x : G | x.1.2.1 = 0 ∧ x.1.2.2 = 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2 = 0}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, g_add_1, g_add_2, add_21, add_22] at hx hy ⊢
    exact ⟨by rw [hx.1, hy.1, add_zero], by rw [hx.2.1, hy.2.1, add_zero],
      by rw [hx.2.2.1, hy.2.2.1, add_zero], by rw [hx.2.2.2, hy.2.2.2, add_zero]⟩
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, g_zero_1, g_zero_2, zero_21, zero_22, and_self]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, g_smul_1, g_smul_2, smul_21, smul_22] at hx ⊢
    exact ⟨by rw [hx.1, mul_zero], by rw [hx.2.1, mul_zero],
      by rw [hx.2.2.1, mul_zero], by rw [hx.2.2.2, mul_zero]⟩
  lie_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, g_br_1, g_br_2, br_21, br_22] at hx hy ⊢
    rw [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
    norm_num

private lemma iter_br_fS (u : Sl2) (hu : u.1 = 0) (k : ℕ) :
    (fun z : Sl2 => ⁅u, z⁆)^[k] fS = (-2 * u.2.1) ^ k • fS := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lie_smul]
    have huf : ⁅u, fS⁆ = (-2 * u.2.1) • fS := by
      apply sl2_ext <;>
        simp only [br_1, br_21, br_22, smul_1, smul_21, smul_22, fS_1, fS_21, fS_22, hu] <;> ring
    rw [huf, smul_smul, ← pow_succ]

private lemma iter_toEnd_fst (w : G) (y : Sl2) (k : ℕ) :
    ((LieModule.toEnd ℂ G G w) ^ k) (y, 0) = ((fun z : Sl2 => ⁅w.1, z⁆)^[k] y, 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LieModule.toEnd_apply_apply,
      Function.iterate_succ_apply']
    exact Prod.ext rfl (lie_zero w.2)

private lemma iter_toEnd_snd (w : G) (y : Sl2) (k : ℕ) :
    ((LieModule.toEnd ℂ G G w) ^ k) (0, y) = (0, (fun z : Sl2 => ⁅w.2, z⁆)^[k] y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LieModule.toEnd_apply_apply,
      Function.iterate_succ_apply']
    exact Prod.ext (lie_zero w.1) rfl

private lemma h_zero_of_nilp_fst {w : G} (hw1 : w.1.1 = 0)
    (hnil : IsNilpotent (LieModule.toEnd ℂ G G w)) : w.1.2.1 = 0 := by
  obtain ⟨k, hk⟩ := hnil
  have h0 : ((LieModule.toEnd ℂ G G w) ^ k) (fS, 0) = 0 := by rw [hk]; rfl
  rw [iter_toEnd_fst, iter_br_fS w.1 hw1] at h0
  have h2 : (-2 * w.1.2.1) ^ k * 1 = 0 := congrArg (fun z : G => z.1.2.2) h0
  rw [mul_one] at h2
  have h3 : -2 * w.1.2.1 = 0 := eq_zero_of_pow_eq_zero h2
  linear_combination (-1 / 2 : ℂ) * h3

private lemma h_zero_of_nilp_snd {w : G} (hw2 : w.2.1 = 0)
    (hnil : IsNilpotent (LieModule.toEnd ℂ G G w)) : w.2.2.1 = 0 := by
  obtain ⟨k, hk⟩ := hnil
  have h0 : ((LieModule.toEnd ℂ G G w) ^ k) (0, fS) = 0 := by rw [hk]; rfl
  rw [iter_toEnd_snd, iter_br_fS w.2 hw2] at h0
  have h2 : (-2 * w.2.2.1) ^ k * 1 = 0 := congrArg (fun z : G => z.2.2.2) h0
  rw [mul_one] at h2
  have h3 : -2 * w.2.2.1 = 0 := eq_zero_of_pow_eq_zero h2
  linear_combination (-1 / 2 : ℂ) * h3

private lemma unipN_max : Maximal Unipotent unipN := by
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨h1, h2, h3, h4⟩ := x.2
    refine ⟨3, LinearMap.ext fun y => ?_⟩
    rw [Module.End.pow_apply, LinearMap.zero_apply]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      LieModule.toEnd_apply_apply]
    refine Prod.ext (sl2_ext ?_ ?_ ?_) (sl2_ext ?_ ?_ ?_)
    all_goals
      simp only [g_br_1, g_br_2, br_1, br_21, br_22, g_zero_1, g_zero_2, zero_1, zero_21, zero_22]
      try rw [h1, h2]
      try rw [h3, h4]
      ring
  · intro m hm hle v hv
    have hE1 : E1 ∈ m := hle ⟨rfl, rfl, rfl, rfl⟩
    have hE2 : E2 ∈ m := hle ⟨rfl, rfl, rfl, rfl⟩
    let w : G := v - (v.1.1 • E1 + v.2.1 • E2)
    have hw : w ∈ m := sub_mem hv (add_mem (m.smul_mem v.1.1 hE1) (m.smul_mem v.2.1 hE2))
    have hw1 : w.1.1 = 0 := by
      change v.1.1 - (v.1.1 * 1 + v.2.1 * 0) = 0; ring
    have hw2 : w.2.1 = 0 := by
      change v.2.1 - (v.1.1 * 0 + v.2.1 * 1) = 0; ring
    have hb1 : w.1.2.1 = 0 := h_zero_of_nilp_fst hw1 (hm ⟨w, hw⟩)
    have hb2 : w.2.2.1 = 0 := h_zero_of_nilp_snd hw2 (hm ⟨w, hw⟩)
    have hu1 : ⁅E1, w⁆ ∈ m := m.lie_mem hE1 hw
    have hu1_e : (⁅E1, w⁆ : G).1.1 = 0 := by
      change 2 * (0 * w.1.1 - 1 * w.1.2.1) = 0; rw [hb1]; ring
    have hc1 : (⁅E1, w⁆ : G).1.2.1 = 0 := h_zero_of_nilp_fst hu1_e (hm ⟨⁅E1, w⁆, hu1⟩)
    have hu2 : ⁅E2, w⁆ ∈ m := m.lie_mem hE2 hw
    have hu2_e : (⁅E2, w⁆ : G).2.1 = 0 := by
      change 2 * (0 * w.2.1 - 1 * w.2.2.1) = 0; rw [hb2]; ring
    have hc2 : (⁅E2, w⁆ : G).2.2.1 = 0 := h_zero_of_nilp_snd hu2_e (hm ⟨⁅E2, w⁆, hu2⟩)
    have hv_b1 : v.1.2.1 = 0 := by
      change v.1.2.1 - (v.1.1 * 0 + v.2.1 * 0) = 0 at hb1; linear_combination hb1
    have hv_c1 : v.1.2.2 = 0 := by
      change 1 * (v.1.2.2 - (v.1.1 * 0 + v.2.1 * 0)) - 0 * w.1.1 = 0 at hc1
      linear_combination hc1
    have hv_b2 : v.2.2.1 = 0 := by
      change v.2.2.1 - (v.1.1 * 0 + v.2.1 * 0) = 0 at hb2; linear_combination hb2
    have hv_c2 : v.2.2.2 = 0 := by
      change 1 * (v.2.2.2 - (v.1.1 * 0 + v.2.1 * 0)) - 0 * w.2.1 = 0 at hc2
      linear_combination hc2
    exact ⟨hv_b1, hv_c1, hv_b2, hv_c2⟩

private def Emat : Module.End ℂ (Fin 2 → ℂ) where
  toFun v := fun i => if i = 0 then v 1 else 0
  map_add' u v := by ext i; by_cases hi : i = 0 <;> simp [hi]
  map_smul' c v := by ext i; by_cases hi : i = 0 <;> simp [hi]

private lemma Emat_sq : Emat * Emat = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  change (if i = 0 then (if (1 : Fin 2) = 0 then v 1 else 0) else 0) = 0
  by_cases hi : i = 0 <;> simp [hi]

private def rho : unipN →ₗ⁅ℂ⁆ Module.End ℂ (Fin 2 → ℂ) where
  toFun x := (x.1.1.1 + x.1.2.1) • Emat
  map_add' x y := by
    change ((x.1.1 + y.1.1).1 + (x.1.2 + y.1.2).1) • Emat =
      (x.1.1.1 + x.1.2.1) • Emat + (y.1.1.1 + y.1.2.1) • Emat
    simp only [add_1, ← add_smul]
    congr 1; ring
  map_smul' c x := by
    change ((c • x.1.1).1 + (c • x.1.2).1) • Emat = c • ((x.1.1.1 + x.1.2.1) • Emat)
    simp only [smul_1, smul_smul]
    congr 1; ring
  map_lie' := by
    intro x y
    obtain ⟨hx1, _, hx3, _⟩ := x.2
    obtain ⟨hy1, _, hy3, _⟩ := y.2
    change ((⁅x.1, y.1⁆ : G).1.1 + (⁅x.1, y.1⁆ : G).2.1) • Emat =
      ⁅(x.1.1.1 + x.1.2.1) • Emat, (y.1.1.1 + y.1.2.1) • Emat⁆
    have hlhs : (⁅x.1, y.1⁆ : G).1.1 + (⁅x.1, y.1⁆ : G).2.1 = 0 := by
      simp only [g_br_1, g_br_2, br_1, hx1, hx3, hy1, hy3]; ring
    rw [hlhs, zero_smul]
    change 0 = ((x.1.1.1 + x.1.2.1) • Emat) * ((y.1.1.1 + y.1.2.1) • Emat) -
      ((y.1.1.1 + y.1.2.1) • Emat) * ((x.1.1.1 + x.1.2.1) • Emat)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, Emat_sq, smul_zero, smul_zero, sub_zero]

private lemma rho_nilp : ∀ x : unipN, IsNilpotent (rho x) := by
  intro x
  refine ⟨2, ?_⟩
  change ((x.1.1.1 + x.1.2.1) • Emat) ^ 2 = 0
  rw [pow_two, smul_mul_smul_comm, Emat_sq, smul_zero]

private lemma comm_weight {M : Type} [AddCommGroup M] [Module ℂ M]
    (σ : G →ₗ⁅ℂ⁆ Module.End ℂ M) (j : (Fin 2 → ℂ) →ₗ[ℂ] M) (p : M →ₗ[ℂ] (Fin 2 → ℂ))
    (hpj : p.comp j = LinearMap.id)
    (heq : ∀ x : unipN, (σ (x : G)).comp j = j.comp (rho x) ∧ p.comp (σ (x : G)) = (rho x).comp p)
    (H : G) (x : unipN) (c : ℂ) (hHx : ⁅H, (x : G)⁆ = c • (x : G)) (v : Fin 2 → ℂ) :
    p (σ H (j (rho x v))) - rho x (p (σ H (j v))) = c • rho x v := by
  have hj : σ (x : G) (j v) = j (rho x v) :=
    congrArg (fun f : (Fin 2 → ℂ) →ₗ[ℂ] M => f v) (heq x).1
  have hp : p (σ (x : G) (σ H (j v))) = rho x (p (σ H (j v))) :=
    congrArg (fun f : M →ₗ[ℂ] (Fin 2 → ℂ) => f (σ H (j v))) (heq x).2
  have hpj_v : p (j (rho x v)) = rho x v :=
    congrArg (fun f : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) => f (rho x v)) hpj
  calc
    p (σ H (j (rho x v))) - rho x (p (σ H (j v)))
        = p (σ H (σ (x : G) (j v))) - p (σ (x : G) (σ H (j v))) := by rw [hj, hp]
    _ = p (σ H (σ (x : G) (j v)) - σ (x : G) (σ H (j v))) := (map_sub p _ _).symm
    _ = p ((⁅σ H, σ (x : G)⁆) (j v)) := rfl
    _ = p ((σ ⁅H, (x : G)⁆) (j v)) := by rw [← LieHom.map_lie]
    _ = p ((σ (c • (x : G))) (j v)) := by rw [hHx]
    _ = p (c • (σ (x : G) (j v))) := by rw [map_smul]; rfl
    _ = c • p (σ (x : G) (j v)) := map_smul p c _
    _ = c • rho x v := by rw [hj, hpj_v]

private lemma no_summand
    (M : Type) [AddCommGroup M] [Module ℂ M]
    (σ : G →ₗ⁅ℂ⁆ Module.End ℂ M) (j : (Fin 2 → ℂ) →ₗ[ℂ] M) (p : M →ₗ[ℂ] (Fin 2 → ℂ))
    (hpj : p.comp j = LinearMap.id)
    (heq : ∀ x : unipN, (σ (x : G)).comp j = j.comp (rho x) ∧ p.comp (σ (x : G)) = (rho x).comp p) :
    False := by
  let H : G := (hS, -hS)
  let x1 : unipN := ⟨E1, ⟨rfl, rfl, rfl, rfl⟩⟩
  let x2 : unipN := ⟨E2, ⟨rfl, rfl, rfl, rfl⟩⟩
  have hHx1 : ⁅H, (x1 : G)⁆ = (2 : ℂ) • (x1 : G) :=
    Prod.ext br_hS_eS (by simp [H, x1, E1])
  have hHx2 : ⁅H, (x2 : G)⁆ = (-2 : ℂ) • (x2 : G) := by
    refine Prod.ext (by simp [H, x2, E2]) ?_
    change ⁅-hS, eS⁆ = (-2 : ℂ) • eS
    rw [neg_lie, br_hS_eS, ← neg_smul]
  have hrho1 : rho x1 = Emat := by change ((1 : ℂ) + 0) • Emat = Emat; simp
  have hrho2 : rho x2 = Emat := by change ((0 : ℂ) + 1) • Emat = Emat; simp
  let v : Fin 2 → ℂ := fun i => if i = 0 then 0 else 1
  have h1 := comm_weight σ j p hpj heq H x1 2 hHx1 v
  have h2 := comm_weight σ j p hpj heq H x2 (-2) hHx2 v
  rw [hrho1] at h1; rw [hrho2] at h2
  have heq_smul : (2 : ℂ) • Emat v = (-2 : ℂ) • Emat v := h1.symm.trans h2
  have h0 : ((2 : ℂ) • Emat v) 0 = ((-2 : ℂ) • Emat v) 0 := congrArg (fun f => f 0) heq_smul
  have hEv0 : Emat v 0 = 1 := by simp [Emat, v]
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hEv0] at h0
  norm_num at h0

end OMA.P_mo_443843

open OMA.P_mo_443843 OMA.S_mo_443843 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main) := by
  intro hmain
  obtain ⟨M, _, _, _, σ, j, p, hpj, heq⟩ :=
    hmain G rad_eq_bot unipN unipN_max (Fin 2 → ℂ) rho rho_nilp
  exact no_summand M σ j p hpj heq
