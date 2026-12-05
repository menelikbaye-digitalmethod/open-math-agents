import OMAStatements.S_mo_470925

namespace OMA.X_mo_470925

open OMA.S_mo_470925

private lemma point_mem_open {k : Type*} [Field k] (g : GLTwo k) :
    point g ∈ glOpen k := by
  change MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => g.val ij.1 ij.2)
      (Matrix.mvPolynomialX (Fin 2) (Fin 2) k).det ≠ 0
  rw [Matrix.eval_det_mvPolynomialX]
  exact g.det_ne_zero

private lemma in_identity {k : Type*} [Field k] (g : GLTwo k) : inIdentityComponent g := by
  have hopen : IsPreirreducible (glOpen k : Set _) :=
    (show IsPreirreducible (Set.univ : Set (PrimeSpectrum (Coord k))) from
      PreirreducibleSpace.isPreirreducible_univ).open_subset (glOpen k).isOpen (Set.subset_univ _)
  exact hopen.isPreconnected.subset_connectedComponentIn (point_mem_open (1 : GLTwo k))
    (Set.Subset.rfl) (point_mem_open g)

end OMA.X_mo_470925

open OMA.S_mo_470925 OMA.X_mo_470925 in
theorem OMA.solution : type_of% @OMA.S_mo_470925.main := by
  intro p _ F _ _ S ρ _
  exact ⟨fun σ _ => in_identity (ρ σ), fun _ _ => bot_le⟩

