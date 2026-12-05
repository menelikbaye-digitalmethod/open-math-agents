import OMAStatements.S_mo_239356
import Mathlib
open OMA.S_mo_239356
 theorem OMA.solution : type_of% @OMA.S_mo_239356.main := by
  classical
  intro K R _ _ _ _ _ _ _ ⟨t,b,hb⟩ M N _ _ _ _ _ _ _ _ _ r d a ha _ _
  haveI : FiniteDimensional K N := by
    cases subsingleton_or_nontrivial N with
    | inl h => infer_instance
    | inr h =>
      obtain ⟨x,hx⟩ := exists_ne (0 : N)
      let q : R →ₗ[R] N := LinearMap.toSpanSingleton R N x
      have hq : q.range = ⊤ := by
        rcases eq_bot_or_eq_top q.range with h|h
        · exfalso
          apply hx
          have := LinearMap.congr_fun (LinearMap.range_eq_bot.mp h) 1
          simpa [q] using this
        · exact h
      let E : (Fin t → Module.End R N) →ₗ[K] N := { toFun f := ∑ i, f i (b i • x), map_add' := by intro f g; simp [Finset.sum_add_distrib], map_smul' := by intro c f; change (∑ i, c • (f i (b i • x))) = c • ∑ i, f i (b i • x); rw [Finset.smul_sum] }
      apply Module.Finite.of_surjective E
      intro y
      obtain ⟨s,rfl⟩ := LinearMap.range_eq_top.mp hq y
      obtain ⟨c,hc,hs⟩ := hb s
      let f (i : Fin t) : Module.End R N := { toFun := fun z => c i • z, map_add' := smul_add _, map_smul' := by intro u z; change c i • (u • z) = u • (c i • z); rw [← mul_smul, ← mul_smul, hc] }
      refine ⟨f, ?_⟩
      change (∑ i, c i • b i • x) = s • x
      rw [hs,Finset.sum_smul]; simp only [mul_smul]
  have term (n : ℕ) : FiniteDimensional K (F R r n →ₗ[R] N) := by
    let B := Pi.basisFun R (Fin (r n))
    let T : (F R r n →ₗ[R] N) →ₗ[K] (Fin (r n) → N) := { toFun := fun f i => f (B i), map_add' := by intros; rfl, map_smul' := by intros; rfl }
    apply FiniteDimensional.of_injective T
    intro f g h
    apply B.ext
    exact congrFun h
  constructor
  · letI := term 0
    apply FiniteDimensional.of_injective (pre (K := K) (N := N) a)
    intro f g h
    ext x
    obtain ⟨y,rfl⟩ := ha x
    exact LinearMap.congr_fun h y
  · intro n
    letI := term (n+1)
    dsimp only
    infer_instance
