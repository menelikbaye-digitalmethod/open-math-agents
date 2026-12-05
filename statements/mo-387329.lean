import Mathlib

namespace OMA.S_mo_387329

section Cohomology

variable (G A : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [MulDistribMulAction G A] [ContinuousSMul G A]

def Cocycle2 : Type _ :=
  { c : C(G × G, Subgroup.center A) //
    ∀ g₁ g₂ g₃ : G,
      (g₁ • (c (g₂, g₃) : A)) * (c (g₁, g₂ * g₃) : A) =
      (c (g₁ * g₂, g₃) : A) * (c (g₁, g₂) : A) }

def CoboundaryRel (c₁ c₂ : Cocycle2 G A) : Prop :=
  ∃ b : C(G, Subgroup.center A), ∀ g h : G,
    (c₁.1 (g, h) : A) * ((c₂.1 (g, h) : A))⁻¹ =
    (b g : A) * (g • (b h : A)) * ((b (g * h) : A))⁻¹

def coboundarySetoid : Setoid (Cocycle2 G A) where
  r := CoboundaryRel G A
  iseqv := by
    have smul_mem_center : ∀ (g : G) {z : A}, z ∈ Subgroup.center A →
        g • z ∈ Subgroup.center A := by
      intro g z hz
      rw [Subgroup.mem_center_iff] at hz ⊢
      intro a
      have h := congrArg (fun x => g • x) (hz (g⁻¹ • a))
      simp only [smul_mul', smul_inv_smul] at h
      exact h
    constructor
    · intro c
      refine ⟨⟨fun _ => 1, continuous_const⟩, fun g h => ?_⟩
      simp
    · rintro c₁ c₂ ⟨b, hb⟩
      refine ⟨⟨fun g => (b g)⁻¹, continuous_inv.comp b.continuous⟩, fun g h => ?_⟩
      have hbgh : (b (g * h) : A) ∈ Subgroup.center A := (b (g * h)).2
      have h1 := hb g h
      have hc21 : (c₂.1 (g, h) : A) * ((c₁.1 (g, h) : A))⁻¹ =
          ((c₁.1 (g, h) : A) * ((c₂.1 (g, h) : A))⁻¹)⁻¹ := by
        rw [mul_inv_rev, inv_inv]
      rw [hc21, h1]
      simp only [Subgroup.coe_inv, ContinuousMap.coe_mk]
      rw [mul_inv_rev, mul_inv_rev, inv_inv]
      have hc1 : (b (g * h) : A) * (g • (b h : A))⁻¹ = (g • (b h : A))⁻¹ * (b (g * h) : A) :=
        (Subgroup.mem_center_iff.mp hbgh _).symm
      have hc2 : (b (g * h) : A) * (b g : A)⁻¹ = (b g : A)⁻¹ * (b (g * h) : A) :=
        (Subgroup.mem_center_iff.mp hbgh _).symm
      have hcg : (g • (b h : A))⁻¹ * (b g : A)⁻¹ = (b g : A)⁻¹ * (g • (b h : A))⁻¹ :=
        Subgroup.mem_center_iff.mp ((Subgroup.center A).inv_mem (b g).2) _
      rw [← mul_assoc, hc1, mul_assoc, hc2, ← mul_assoc, hcg, mul_assoc, ← smul_inv', ← mul_assoc]
    · rintro c₁ c₂ c₃ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
      refine ⟨⟨fun g => b₁ g * b₂ g, b₁.continuous.mul b₂.continuous⟩, fun g h => ?_⟩
      have h1 := hb₁ g h
      have h2 := hb₂ g h
      have hb1h : g • (b₁ h : A) ∈ Subgroup.center A := smul_mem_center g (b₁ h).2
      have hb1gh : (b₁ (g * h) : A) ∈ Subgroup.center A := (b₁ (g * h)).2
      have hprod : (c₁.1 (g, h) : A) * ((c₃.1 (g, h) : A))⁻¹ =
          ((c₁.1 (g, h) : A) * ((c₂.1 (g, h) : A))⁻¹) *
          ((c₂.1 (g, h) : A) * ((c₃.1 (g, h) : A))⁻¹) := by
        calc (c₁.1 (g, h) : A) * ((c₃.1 (g, h) : A))⁻¹
            = (c₁.1 (g, h) : A) * (((c₂.1 (g, h) : A))⁻¹ * (c₂.1 (g, h) : A)) *
                ((c₃.1 (g, h) : A))⁻¹ := by rw [inv_mul_cancel, mul_one]
          _ = ((c₁.1 (g, h) : A) * ((c₂.1 (g, h) : A))⁻¹) *
                ((c₂.1 (g, h) : A) * ((c₃.1 (g, h) : A))⁻¹) := by simp only [mul_assoc]
      rw [hprod, h1, h2]
      simp only [Subgroup.coe_mul, ContinuousMap.coe_mk, smul_mul', mul_inv_rev]
      have hcomm1 : (b₁ (g * h) : A)⁻¹ * (b₂ g : A) = (b₂ g : A) * (b₁ (g * h) : A)⁻¹ :=
        (Subgroup.mem_center_iff.mp ((Subgroup.center A).inv_mem hb1gh) _).symm
      have hcomm2 : (b₁ (g * h) : A)⁻¹ * (g • (b₂ h : A)) =
          (g • (b₂ h : A)) * (b₁ (g * h) : A)⁻¹ :=
        (Subgroup.mem_center_iff.mp ((Subgroup.center A).inv_mem hb1gh) _).symm
      have hcomm3 : (g • (b₁ h : A)) * (b₂ g : A) = (b₂ g : A) * (g • (b₁ h : A)) :=
        (Subgroup.mem_center_iff.mp hb1h _).symm
      calc (b₁ g : A) * (g • (b₁ h : A)) * (b₁ (g * h) : A)⁻¹ *
              ((b₂ g : A) * (g • (b₂ h : A)) * (b₂ (g * h) : A)⁻¹)
          = (b₁ g : A) * (g • (b₁ h : A)) * ((b₁ (g * h) : A)⁻¹ * (b₂ g : A)) *
              (g • (b₂ h : A)) * (b₂ (g * h) : A)⁻¹ := by simp only [mul_assoc]
        _ = (b₁ g : A) * ((g • (b₁ h : A)) * (b₂ g : A)) *
              ((b₁ (g * h) : A)⁻¹ * (g • (b₂ h : A))) * (b₂ (g * h) : A)⁻¹ := by
            rw [hcomm1]; simp only [mul_assoc]
        _ = (b₁ g : A) * (b₂ g : A) * ((g • (b₁ h : A)) * (g • (b₂ h : A))) *
              ((b₁ (g * h) : A)⁻¹ * (b₂ (g * h) : A)⁻¹) := by
            rw [hcomm3, hcomm2]; simp only [mul_assoc]
        _ = (b₁ g : A) * (b₂ g : A) * (g • (b₁ h : A) * g • (b₂ h : A)) *
              ((b₂ (g * h) : A)⁻¹ * (b₁ (g * h) : A)⁻¹) := by
            have hc4 : (b₁ (g * h) : A)⁻¹ * (b₂ (g * h) : A)⁻¹ =
                (b₂ (g * h) : A)⁻¹ * (b₁ (g * h) : A)⁻¹ :=
              (Subgroup.mem_center_iff.mp ((Subgroup.center A).inv_mem hb1gh) _).symm
            rw [hc4]

def H2Cont : Type _ := Quotient (coboundarySetoid G A)

def res (H : Subgroup G) (ξ : H2Cont G A) : H2Cont H A :=
  Quotient.lift (s := coboundarySetoid G A)
    (fun c => Quotient.mk (coboundarySetoid H A)
      ⟨⟨fun p => c.1 (p.1.1, p.2.1),
          c.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))⟩,
        fun g₁ g₂ g₃ => c.2 g₁.1 g₂.1 g₃.1⟩)
    (fun _ _ ⟨b, hb⟩ => @Quotient.sound _ (coboundarySetoid H A) _ _
      (show CoboundaryRel H A _ _ from
        ⟨⟨fun g => b g.1, b.continuous.comp continuous_subtype_val⟩,
          fun g h => hb g.1 h.1⟩))
    ξ

def IsNeutral (ξ : H2Cont G A) : Prop :=
  ∃ (c : Cocycle2 G A) (f : C(G, A ⧸ Subgroup.center A)) (s : C(G, A)),
    Quotient.mk (coboundarySetoid G A) c = ξ ∧
    (∀ g, QuotientGroup.mk (s g) = f g) ∧
    (∀ g h : G, (c.1 (g, h) : A) = s g * (g • s h) * (s (g * h))⁻¹)

end Cohomology

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (A : Type) (_ : Group A) (_ : Finite A) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
      (_ : IsTopologicalGroup A) (_ : MulDistribMulAction G A) (_ : ContinuousSMul G A)
      (G₁ G₂ : Subgroup G) (ξ : H2Cont G A),
      IsOpen (G₁ : Set G) ∧ IsOpen (G₂ : Set G) ∧
      G₁.index ≠ 0 ∧ G₂.index ≠ 0 ∧ Nat.gcd G₁.index G₂.index = 1 ∧
      IsNeutral G₁ A (res G A G₁ ξ) ∧ IsNeutral G₂ A (res G A G₂ ξ) ∧ ¬ IsNeutral G A ξ := by
  sorry

end OMA.S_mo_387329
