import OMAStatements.S_arxiv_2012_03279
import Mathlib

namespace OMA.S_arxiv_2012_03279

private def adj (i j : Fin 5) : Bool :=
  decide ((i, j) ∈ edges ∨ (j, i) ∈ edges)

private def titsMat (i : Fin 5) : Matrix (Fin 5) (Fin 5) (ZMod 3) :=
  Matrix.of fun r c =>
    if r = i then
      if c = i then (2 : ZMod 3) else if adj i c then (1 : ZMod 3) else 0
    else
      if r = c then (1 : ZMod 3) else 0

private lemma titsMat_sq (i : Fin 5) : titsMat i * titsMat i = 1 := by
  fin_cases i <;> decide

private def titsUnit (i : Fin 5) : (Matrix (Fin 5) (Fin 5) (ZMod 3))ˣ where
  val := titsMat i
  inv := titsMat i
  val_inv := titsMat_sq i
  inv_val := titsMat_sq i

private lemma titsUnit_sq (i : Fin 5) : titsUnit i ^ 2 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, sq]
  exact titsMat_sq i

private lemma titsMat_edge_cube (p : Fin 5 × Fin 5) (hp : p ∈ edges) :
    (titsMat p.1 * titsMat p.2) * (titsMat p.1 * titsMat p.2) * (titsMat p.1 * titsMat p.2) = 1 := by
  rcases p with ⟨i, j⟩
  simp only [edges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma titsMat_nonedge_sq (p : Fin 5 × Fin 5) (hp : p ∈ nonedges) :
    (titsMat p.1 * titsMat p.2) * (titsMat p.1 * titsMat p.2) = 1 := by
  rcases p with ⟨i, j⟩
  simp only [nonedges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def titsHom : CoverPresentation →* (Matrix (Fin 5) (Fin 5) (ZMod 3))ˣ :=
  PresentedGroup.toGroup (f := titsUnit) (by
    intro r hr
    rcases hr with (⟨i, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · simp only [map_pow, FreeGroup.lift_apply_of]
      exact titsUnit_sq i
    · simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      apply Units.ext
      change (titsMat p.1 * titsMat p.2) ^ 3 = 1
      rw [pow_succ, pow_succ, pow_one]
      exact titsMat_edge_cube p hp
    · simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
      apply Units.ext
      change (titsMat p.1 * titsMat p.2) ^ 2 = 1
      rw [sq]
      exact titsMat_nonedge_sq p hp)

private def gen (i : Fin 5) : CoverPresentation :=
  PresentedGroup.of i

private def uElem : CoverPresentation :=
  (gen 1 * gen 2 * gen 1 * gen 3) ^ 2

private def vElem : CoverPresentation :=
  gen 0 * uElem * gen 0

private lemma monodromy_gen (i : Fin 5) : monodromy (gen i) = transposition i := rfl

private lemma uElem_mem_ker : uElem ∈ monodromy.ker := by
  rw [MonoidHom.mem_ker]
  simp only [uElem, map_pow, map_mul, monodromy_gen]
  ext x
  fin_cases x <;> decide

private lemma vElem_mem_ker : vElem ∈ monodromy.ker := by
  rw [MonoidHom.mem_ker]
  have hu : monodromy uElem = 1 := uElem_mem_ker
  simp only [vElem, map_mul, hu, mul_one, monodromy_gen]
  ext x
  fin_cases x <;> decide

private lemma tits_not_comm : titsHom uElem * titsHom vElem ≠ titsHom vElem * titsHom uElem := by
  intro h
  have hval := congrArg Units.val h
  simp only [Units.val_mul, uElem, vElem, map_pow, map_mul] at hval
  have hgen : ∀ i : Fin 5, (titsHom (gen i)).val = titsMat i := by
    intro i
    have h1 : titsHom (gen i) = titsUnit i := PresentedGroup.toGroup.of (f := titsUnit) _
    rw [h1]
    rfl
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, hgen] at hval
  revert hval
  decide

private lemma disproof_aux : ¬ (type_of% @OMA.S_arxiv_2012_03279.main) := by
  rintro ⟨ι, ⟨e⟩⟩
  let uK : monodromy.ker := ⟨uElem, uElem_mem_ker⟩
  let vK : monodromy.ker := ⟨vElem, vElem_mem_ker⟩
  have hcomm_ker : uK * vK = vK * uK := by
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have hcomm_G : uElem * vElem = vElem * uElem := congrArg Subtype.val hcomm_ker
  apply tits_not_comm
  rw [← map_mul, hcomm_G, map_mul]

end OMA.S_arxiv_2012_03279

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_03279.main) :=
  OMA.S_arxiv_2012_03279.disproof_aux
