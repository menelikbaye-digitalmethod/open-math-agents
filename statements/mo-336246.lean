import Mathlib

/-!
# Geodesics (Local vs Global)
[Source](https://mathoverflow.net/questions/336246)
-/

namespace OMA.S_mo_336246

open Set Manifold

theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {H : Type*} [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H)
      {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
      [∀ x : M, ENorm (TangentSpace I x)]
      [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
      [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
      [IsRiemannianManifold I M]
      (p q : M) (γ : ℝ → M) (a b : ℝ),
      a ≤ b → γ a = p → γ b = q →
      CMDiff[Icc a b] ⊤ γ →
      pathELength I γ a b = riemannianEDist I p q →
      riemannianEDist I p q ≠ ⊤ →
      ∀ r : ℕ, 0 < r →
        ∃ t : Fin (r + 1) → ℝ,
          t 0 = a ∧ t ⟨r, Nat.lt_succ_self r⟩ = b ∧
          (∀ i : Fin r, t i.castSucc ≤ t i.succ) ∧
          (∀ i : Fin r,
            CMDiff[Icc (t i.castSucc) (t i.succ)] ⊤ γ ∧
            ∀ s ∈ Icc (t i.castSucc) (t i.succ),
              ∀ s' ∈ Icc (t i.castSucc) (t i.succ),
                s ≤ s' → pathELength I γ s s' = riemannianEDist I (γ s) (γ s')) ∧
          (∀ i : Fin r, ∀ hi : (i : ℕ) + 1 < r,
            γ (t i.succ) ∈
              (γ '' Icc (t i.castSucc) (t i.succ)) ∩
              (γ '' Icc (t ⟨i + 1, Nat.lt_succ_of_lt hi⟩) (t ⟨i + 2, Nat.add_lt_add_right hi 1⟩))) ∧
          (∀ hr : 0 < r, p ∈ γ '' Icc (t 0) (t ⟨1, Nat.succ_lt_succ hr⟩)) ∧
          (∀ hr : 0 < r, q ∈ γ '' Icc (t ⟨r - 1, Nat.lt_succ_of_lt (Nat.sub_lt hr Nat.one_pos)⟩)
            (t ⟨r, Nat.lt_succ_self r⟩)) ∧
          (⋃ i : Fin r, γ '' Icc (t i.castSucc) (t i.succ)) = γ '' Icc a b := by
  sorry

end OMA.S_mo_336246
