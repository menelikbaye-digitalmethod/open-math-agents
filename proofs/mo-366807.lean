import OMAStatements.S_mo_366807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366807.main := by
  intro X t c m ne
  obtain ⟨x⟩ := ne
  let e := chartAt ℂ x
  have hn : e.target.Nonempty := ⟨e x, e.map_source (mem_chart_source ℂ x)⟩
  have hi : e.target.Infinite := by
    intro hf
    have heq : e.target = Set.univ := (show IsClopen e.target from ⟨hf.isClosed, e.open_target⟩).eq_univ hn
    exact Set.infinite_univ (heq ▸ hf)
  letI : Infinite e.target := hi.to_subtype
  have hinj : Function.Injective (fun y : e.target => e.symm y.1) := by
    intro a b hab
    apply Subtype.ext
    exact e.symm.injOn a.2 b.2 hab
  letI : Infinite X := Infinite.of_injective (fun y : e.target => e.symm y.1) hinj
  let f : X → {f : ℂ → X // ContMDiff (modelWithCornersSelf ℂ ℂ)
      (modelWithCornersSelf ℂ ℂ) ⊤ f} := fun y => ⟨fun _ => y, contMDiff_const⟩
  exact Infinite.of_injective f (by
    intro a b h
    exact congrArg (fun g => g.1 (0 : ℂ)) h)
