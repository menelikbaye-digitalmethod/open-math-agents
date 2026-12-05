import OMAStatements.S_mo_283894
import Mathlib
open Polynomial
universe u
private def liftMap {k : Type u} [Field k] {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B] [Module k[X] A] [Module k[X] B] [IsScalarTower k k[X] A] [IsScalarTower k k[X] B] (f : A →ₗ[k] B) (h : ∀ a, f ((X : k[X]) • a) = (X : k[X]) • f a) : A →ₗ[k[X]] B where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro p a
    change f (p • a) = p • f a
    induction p using Polynomial.induction_on generalizing a with
    | C c => change f ((algebraMap k k[X] c) • a) = (algebraMap k k[X] c) • f a; simp only [IsScalarTower.algebraMap_smul, map_smul]
    | add p q hp hq => simp [add_smul, hp, hq]
    | monomial n c ih => rw [pow_succ, ← mul_assoc, mul_smul, ih, h, mul_smul (C c * X ^ n) X]

theorem OMA.solution : type_of% @OMA.S_mo_283894.main := by
  intro k _ _ M E _ _ _ _ _ _ _ _ _ i hi d hd
  let x : k[X] := X
  let j := i.restrictScalars k
  let xM := (LinearMap.lsmul k[X] M x).restrictScalars k
  let xE := (LinearMap.lsmul k[X] E x).restrictScalars k
  let a : E × M →ₗ[k] E × M := ((xE.comp (.fst k E M) - j.comp (.snd k E M))).prod (xM.comp (.snd k E M))
  let b : E × E →ₗ[k] E × E := ((xE.comp (.fst k E E) - .snd k E E)).prod (xE.comp (.snd k E E))
  let A := Module.AEval'.of a
  let B := Module.AEval'.of b
  let f := B.toLinearMap.comp (((LinearMap.fst k E M).prod (j.comp (.snd k E M))).comp A.symm.toLinearMap)
  let g := ((LinearMap.fst k E M) + (j.comp d).comp (.snd k E M)).comp A.symm.toLinearMap
  let F := liftMap f (by
    intro z
    obtain ⟨⟨v,m⟩,rfl⟩ := A.surjective z
    rw [Module.AEval'.X_smul_of]
    change B (x • v - i m, i (x • m)) = (X : k[X]) • B (v,i m)
    rw [Module.AEval'.X_smul_of, i.map_smul]; rfl)
  let G := liftMap g (by
    intro z
    obtain ⟨⟨v,m⟩,rfl⟩ := A.surjective z
    rw [Module.AEval'.X_smul_of]
    change x • v - i m + i (d (x • m)) = x • (v + i (d m))
    rw [hd, map_add, i.map_smul, smul_add]; abel)
  have hin : Function.Injective F := by
    intro z w hw
    obtain ⟨⟨v,m⟩,rfl⟩ := A.surjective z
    obtain ⟨⟨t,n⟩,rfl⟩ := A.surjective w
    change B (v,i m) = B (t,i n) at hw
    have h := B.injective hw
    cases Prod.mk.inj h with | intro h₁ h₂ => rw [h₁, hi h₂]
  obtain ⟨H,hH⟩ := Module.Injective.out F hin G
  have key (v : E) (m : M) : H (B (v,i m)) = v + i (d m) := hH (A (v,m))
  have left (v : E) : H (B (v,0)) = v := by simpa using key v 0
  let D := ((H.restrictScalars k).comp B.toLinearMap).comp (LinearMap.inr k E E)
  refine ⟨D, ?_, fun m => by simpa [D] using key 0 m⟩
  intro e
  have he := H.map_smul (X : k[X]) (B (0,e))
  rw [Module.AEval'.X_smul_of] at he
  change H (B (x • (0:E) - e, x • e)) = x • D e at he
  rw [smul_zero, zero_sub, show ((-e,x • e) : E × E) = (-e,0) + (0,x • e) by simp, B.map_add, H.map_add, left] at he
  change D (x • e) = x • D e + e
  change -e + D (x • e) = x • D e at he
  rw [← he]; abel
