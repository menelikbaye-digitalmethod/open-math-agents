import OMAStatements.S_mo_429546
import Mathlib

open OMA.S_mo_429546

private theorem ex (A : Type) [AddCommGroup A] [Module ℂ A]
    (B : Type) [AddCommGroup B] [Module ℂ B] [Subsingleton B] :
    Function.Exact (0 : A →ₗ[ℂ] B) (0 : B →ₗ[ℂ] A) := by
  intro y
  constructor
  · intro _
    exact ⟨0, Subsingleton.elim _ _⟩
  · intro _
    simp

private theorem exi (A B : Type) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] :
    Function.Exact (LinearMap.id : A →ₗ[ℂ] A) (0 : A →ₗ[ℂ] B) := by
  intro y
  exact ⟨fun _ => ⟨y, rfl⟩, fun _ => by simp⟩

private theorem exe (A B : Type) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] :
    Function.Exact (0 : B →ₗ[ℂ] A) (LinearMap.id : A →ₗ[ℂ] A) := by
  intro y
  simp only [LinearMap.id_apply, Set.mem_range, LinearMap.zero_apply]
  exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

private def splitTriangle : Triangle ℂ ℂ (ℂ × ℂ) where
  f := 0
  g := LinearMap.inl ℂ ℂ ℂ
  h := LinearMap.snd ℂ ℂ ℂ
  fg := by
    intro y
    simp [Set.mem_range, Prod.ext_iff, eq_comm]
  gh := by
    rintro ⟨x,y⟩
    change y = 0 ↔ ∃ t : ℂ, (t, 0) = (x, y)
    exact ⟨fun h => ⟨x, by simp [h]⟩, fun ⟨_, h⟩ => (congrArg Prod.snd h).symm⟩
  hf := by
    intro y
    exact ⟨fun _ => ⟨(0,y), rfl⟩, fun _ => by simp⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429546.main) := by
  intro H
  let Z := Fin 0 → ℂ
  let T : Triangle ℂ Z ℂ := ⟨0, 0, LinearMap.id, ex ℂ Z, exe ℂ Z, exi ℂ Z⟩
  let S : Triangle Z ℂ ℂ := ⟨0, LinearMap.id, 0, exe ℂ Z, exi ℂ Z, ex ℂ Z⟩
  let Q : Triangle ℂ ℂ Z := ⟨LinearMap.id, 0, 0, exi ℂ Z, ex ℂ Z, exe ℂ Z⟩
  have h := H ℂ Z Z ℂ ℂ ℂ (ℂ × ℂ) Z T S 0 0 splitTriangle Q
    (by ext x; simp [T,S]) (by simp [T,S,splitTriangle])
    (by simp [T,S,splitTriangle]) (by simp [T,S,Q]) (by simp [T,S,Q])
  simp [Z, Module.finrank_prod, Module.finrank_pi] at h
