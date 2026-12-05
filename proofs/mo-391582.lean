import OMAStatements.S_mo_391582
import Mathlib
open OMA.S_mo_391582
private def diag : S →ₗ[ℂ] V := LinearMap.id.prod LinearMap.id
private def alt : S →ₗ[ℂ] V where
  toFun s := (d s,-d s)
  map_add' := by intro x y; ext <;> simp [d] <;> ring
  map_smul' := by intro a x; ext <;> simp [d]
private theorem irr (M : Submodule ℂ S) (h : ∀ s ∈ M, d s ∈ M ∧ r s ∈ M) : M = ⊥ ∨ M = ⊤ := by
  by_cases hz : M = ⊥
  · exact Or.inl hz
  right
  obtain ⟨⟨a,b⟩, hm, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  have axis (x y : ℂ) (hxy : (x,y) ∈ M) (hx : x ≠ 0) : ((1,0) : S) ∈ M := by
    have hh := M.smul_mem ( (2*x)⁻¹) (M.add_mem hxy (h _ hxy).1)
    convert hh using 1 <;> ext <;> simp [d, smul_eq_mul] <;> field_simp <;> ring
  have e : ((1,0) : S) ∈ M := by
    by_cases ha : a = 0
    · exact axis b a (h _ hm).2 (by intro hb; apply hn; simp [ha,hb])
    · exact axis a b hm ha
  apply Submodule.eq_top_iff'.2
  rintro ⟨x,y⟩
  simpa [r, smul_eq_mul] using M.add_mem (M.smul_mem x e) (M.smul_mem y (h _ e).2)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391582.main) := by
  intro h
  have hi (f : S →ₗ[ℂ] V) (hf : ∀ s, f (d s) = D (f s) ∧ f (r s) = R (f s)) : f.range ≤ iso := le_iSup_of_le f (le_iSup_of_le hf le_rfl)
  have hd := hi diag (by intro s; exact ⟨rfl,rfl⟩)
  have ha := hi alt (by intro s; constructor <;> ext <;> simp [alt,d,D,r,R])
  have eq := h irr diag.range hd (by rintro _ ⟨s,rfl⟩; exact ⟨⟨d s,rfl⟩,⟨r s,rfl⟩⟩) (by
    apply Submodule.eq_top_iff'.2
    rintro ⟨x,y⟩
    let P : Polynomial ℂ := Polynomial.C (2:ℂ)⁻¹ * (1 + Polynomial.X)
    let Q : Polynomial ℂ := Polynomial.C (2:ℂ)⁻¹ * (1 - Polynomial.X)
    have gen (p : Polynomial ℂ) (s : S) := Submodule.subset_span (R := ℂ) (s := {v | ∃ p w, w ∈ diag.range ∧ v = act p w}) (a := act p (diag s)) ⟨p,diag s,⟨s,rfl⟩,rfl⟩
    have gg := Submodule.add_mem _ (gen P x) (gen Q y)
    norm_num [act,P,Q,diag] at gg ⊢
    exact gg)
  have le : iso ≤ diag.range := by
    rw [eq]; apply Submodule.span_le.2
    rintro _ ⟨p,hp,_,⟨s,rfl⟩,rfl⟩
    have he := congrArg (Polynomial.eval (1:ℂ)) hp
    simp [Polynomial.eval_comp] at he
    exact ⟨p.eval 1 • s, by simp [act,diag,he]⟩
  obtain ⟨s,hs⟩ := le (ha (show alt ((1,0):S) ∈ alt.range from ⟨_,rfl⟩))
  have h1 := congrArg (fun v : V => v.1.1) hs
  have h2 := congrArg (fun v : V => v.2.1) hs
  simp [diag,alt,d] at h1 h2
  grind
