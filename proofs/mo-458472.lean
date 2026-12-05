import OMAStatements.S_mo_458472
import Mathlib

open OMA.S_mo_458472
open scoped TensorProduct
universe u

section
variable {K A M : Type u} [CommRing K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

private theorem tm (a : A) (m : M) : mult K A M (a ⊗ₜ[K] m) = a • m := rfl

private def j : M →ₗ[K] A ⊗[K] M := TensorProduct.mk K A M 1

private theorem cs : HasConnection K A M ↔ Splits K A M := by
  constructor
  · rintro ⟨D, hz, hD⟩
    let S := j - D
    have ha (a : A) (m : M) : S (a • m) = a • S m := by
      change (1 : A) ⊗ₜ[K] (a • m) - D (a • m) = a • ((1 : A) ⊗ₜ[K] m - D m)
      rw [hD, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      abel
    refine ⟨{ toFun := S, map_add' := map_add S, map_smul' := ha }, ?_⟩
    intro m
    change mult K A M ((1 : A) ⊗ₜ[K] m - D m) = m
    rw [map_sub, tm, one_smul, hz, sub_zero]
  · rintro ⟨s, hs⟩
    refine ⟨j - s.restrictScalars K, ?_, ?_⟩
    · intro m
      change mult K A M ((1 : A) ⊗ₜ[K] m - s m) = 0
      rw [map_sub, tm, one_smul, hs, sub_self]
    · intro a m
      change (1 : A) ⊗ₜ[K] (a • m) - s (a • m) = a • ((1 : A) ⊗ₜ[K] m - s m) + _
      rw [map_smul s, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      abel

private theorem sr : Splits K A M ↔ RelativeProjective K A M := by
  constructor
  · rintro ⟨s, hs⟩ X Y _ _ _ _ _ _ _ _ p f ⟨t, ht⟩
    let F : A ⊗[K] M →ₗ[A] X := (mult K A X).comp
      (TensorProduct.AlgebraTensorModule.map LinearMap.id (t.comp (f.restrictScalars K)))
    have hFp (x : A ⊗[K] M) : p (F x) = f (mult K A M x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul b m => simp [F, tm, ht]
      | add x y hx hy => simp [hx, hy]
    refine ⟨F.comp s, fun m => ?_⟩
    change p (F (s m)) = f m
    rw [hFp, hs]
  · intro h
    exact h (A ⊗[K] M) M (mult K A M) LinearMap.id
      ⟨j, fun m => by change mult K A M ((1 : A) ⊗ₜ[K] m) = m; rw [tm, one_smul]⟩

end

private theorem fieldCase {K A M : Type u} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] :
  HasConnection K A M ↔ Module.Projective A M := by
  rw [cs, sr]
  constructor
  · intro h
    apply Module.Projective.of_lifting_property
    intro X Y _ _ _ _ p f hp
    letI : Module K X := Module.compHom X (algebraMap K A)
    letI : Module K Y := Module.compHom Y (algebraMap K A)
    letI : IsScalarTower K A X := IsScalarTower.of_compHom K A X
    letI : IsScalarTower K A Y := IsScalarTower.of_compHom K A Y
    obtain ⟨t, ht⟩ := (p.restrictScalars K).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
    obtain ⟨g, hg⟩ := h X Y p f ⟨t, fun y => LinearMap.congr_fun ht y⟩
    exact ⟨g, LinearMap.ext hg⟩
  · intro h X Y _ _ _ _ _ _ _ _ p f hs
    letI := h
    obtain ⟨t, ht⟩ := hs
    obtain ⟨g, hg⟩ := Module.projective_lifting_property p f (fun y => ⟨t y, ht y⟩)
    exact ⟨g, fun m => LinearMap.congr_fun hg m⟩

private def mapA {K A X Y : Type u} [CommRing K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
    [AddCommGroup Y] [Module A Y] [Module K Y] [IsScalarTower K A Y]
    (q : X →ₗ[A] Y) : A ⊗[K] X →ₗ[A] A ⊗[K] Y :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id (q.restrictScalars K)

private theorem naturalMult {K A X Y : Type u} [CommRing K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
    [AddCommGroup Y] [Module A Y] [Module K Y] [IsScalarTower K A Y]
    (q : X →ₗ[A] Y) (x : A ⊗[K] X) : mult K A Y (mapA (K := K) q x) = q (mult K A X x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [mapA, tm]
  | add x y hx hy => simp [hx, hy]

theorem OMA.solution : type_of% @OMA.S_mo_458472.main := by
  refine ⟨fun K A M _ _ _ _ _ _ _ => ⟨cs, sr⟩, ?_⟩
  intro K A M _ _ _ _ _ _ _
  refine ⟨fieldCase, ?_, ?_⟩
  · intro P _ _ _ _ h
    exact Classical.axiomOfChoice (fun n => fieldCase.mpr (h n))
  · intro P₀ P₁ _ _ _ _ _ _ _ _ d q hex hq D₀ D₁ h₀ h₁
    let F := mapA (K := K) d
    let G := mapA (K := K) q
    let B := D₀.comp (d.restrictScalars K) - (F.restrictScalars K).comp D₁
    refine ⟨?_, ?_⟩
    · refine ⟨{ toFun := B, map_add' := map_add B, map_smul' := ?_ }, fun x => rfl⟩
      intro a x
      change D₀ (d (a • x)) - F (D₁ (a • x)) = a • (D₀ (d x) - F (D₁ x))
      rw [map_smul d, h₀.2, h₁.2, map_add, map_sub, map_smul F, smul_sub]
      change _ + _ - (_ + ((1 : A) ⊗ₜ[K] d (a • x) - a ⊗ₜ[K] d x)) = _
      rw [map_smul d]
      abel
    · intro hd
      have hz (x : P₀) (hx : q x = 0) : G (D₀ x) = 0 := by
        obtain ⟨z, rfl⟩ := (hex x).mp hx
        have hd' : D₀ (d z) = F (D₁ z) := hd z
        rw [hd']
        generalize D₁ z = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a y =>
          change a ⊗ₜ[K] q (d y) = 0
          rw [(hex (d y)).mpr ⟨y, rfl⟩, TensorProduct.tmul_zero]
        | add x y hx hy => simp [hx, hy]
      obtain ⟨t, ht⟩ := (q.restrictScalars K).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
      have ht' (m : M) : q (t m) = m := LinearMap.congr_fun ht m
      let E := ((G.restrictScalars K).comp D₀).comp t
      have he (x : P₀) : E (q x) = G (D₀ x) := by
        have hh := hz (t (q x) - x) (by rw [map_sub, ht', sub_self])
        simpa [E, map_sub, sub_eq_zero] using hh
      refine ⟨E, ⟨?_, ?_⟩, he⟩
      · intro m
        obtain ⟨x, rfl⟩ := hq m
        rw [he, naturalMult, h₀.1, map_zero]
      · intro a m
        obtain ⟨x, rfl⟩ := hq m
        rw [← map_smul q a x, he, he, h₀.2, map_add, map_sub, map_smul G]
        rfl
