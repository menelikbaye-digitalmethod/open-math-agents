import OMAStatements.S_mo_180148
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_180148

private def vertex {n : ℕ} (hn : 0 < n) (i : Fin (n+1)) : Face n := ⟨{i}, Finset.singleton_nonempty _, by intro e; have h := congrArg Finset.card e; simp at h; omega⟩
private def tip {n : ℕ} (hn : 0 < n) (i : Fin (n+1)) : ↥(vertex hn i).val := ⟨i, Finset.mem_singleton_self _⟩
private theorem impossibleFace (s : Face 0) : False := by
  obtain ⟨i, hi⟩ := s.property.1
  apply s.property.2
  apply Finset.eq_univ_of_forall
  intro j
  have e : j = i := Fin.ext (by omega)
  rwa [e]

theorem OMA.solution : type_of% @OMA.S_mo_180148.main := by
  intro C _ _ A n
  constructor
  · intro h
    by_cases hn : 0 < n
    · exact Or.inl hn
    · have : n = 0 := by omega
      subst n
      right
      classical
      have un (X : C) := h X (fun j => (impossibleFace j).elim) (fun j => (impossibleFace j).elim)
      let d (X : C) := (un X).exists.choose
      refine ⟨IsInitial.ofUniqueHom (fun X => Limits.Sigma.ι (fun _ : Fin 1 => A) 0 ≫ d X) ?_⟩
      intro X f
      have eq : Limits.Sigma.desc (fun _ : Fin 1 => f) = d X := (un X).unique (fun j => (impossibleFace j).elim) (un X).exists.choose_spec
      rw [← eq, Limits.Sigma.ι_desc]
  · intro cond
    rcases cond with hn | h0
    · intro X legs compat
      let a (i : Fin (n+1)) := legs (vertex hn i) (tip hn i)
      refine ⟨Limits.Sigma.desc a, ?_, ?_⟩
      · intro s i
        rw [Limits.Sigma.ι_desc]
        exact compat (vertex hn i.val) s (Finset.singleton_subset_iff.mpr i.property) (tip hn i.val)
      · intro m hm
        apply Limits.Sigma.hom_ext; intro i
        rw [Limits.Sigma.ι_desc]
        exact hm (vertex hn i) (tip hn i)
    · let h := Classical.choice h0
      intro X legs compat
      refine ⟨Limits.Sigma.desc (fun _ => h.to X), ?_, ?_⟩
      · intro s i; apply h.hom_ext
      · intro m _; apply Limits.Sigma.hom_ext; intro i; apply h.hom_ext
