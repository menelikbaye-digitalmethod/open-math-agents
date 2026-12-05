import OMAStatements.S_mo_458191
import Mathlib
open OMA.S_mo_458191

private theorem rowDim : simpleDim (⊤ : Submodule K (Fin 1 → K)) = 1 := by
  let S : Submodule K (Fin 1 → K) := ⊤
  have hr : rad S = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h := hx (⟨fun _ => 1, by simp [S]⟩ : S)
    change x = 0
    apply Subtype.ext
    funext i
    fin_cases i
    simpa using h
  unfold simpleDim
  change Module.finrank K (S ⧸ rad S) = 1
  rw [Submodule.finrank_quotient, hr]
  simp [S]

private theorem hookDim : simpleDim (aug 4).ker = 2 := by
  let S := (aug 4).ker
  have hs : Module.finrank K S = 3 := by
    have h := (aug 4).finrank_range_add_finrank_ker
    have htop : (aug 4).range = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro a
      exact ⟨![a,0,0,0], by simp [aug, Fin.sum_univ_succ]⟩
    rw [htop] at h
    simp at h
    dsimp [S]
    omega
  have test : ∀ x : Fin 4 → K,
      (∀ y : Fin 4 → K, (∑ i, y i) = 0 → (∑ i, x i * y i) = 0) ↔
      ∀ i, x i = x 0 := by decide
  have hc (x : rad S) (i : Fin 4) : x.val.val i = x.val.val 0 :=
    (test _).mp (fun y hy => x.property ⟨y, hy⟩) i
  let ev : rad S →ₗ[K] K :=
    { toFun := fun x => x.val.val 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hb : Function.Bijective ev := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact (hc x i).trans (h.trans (hc y i).symm)
    · intro a
      have hsum : ∀ c : K, (∑ _ : Fin 4, c) = 0 := by decide
      exact ⟨⟨⟨fun _ => a, hsum a⟩, fun y => (test _).mpr (fun _ => rfl) y.val y.property⟩, rfl⟩
  have hr := (LinearEquiv.ofBijective ev hb).finrank_eq
  simp at hr
  unfold simpleDim
  change Module.finrank K (S ⧸ rad S) = 2
  rw [Submodule.finrank_quotient, hs, hr]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458191.main) := by
  rintro ⟨F,h⟩
  obtain ⟨h₁,h₂⟩ := h 4 le_rfl
  rw [rowDim] at h₁
  rw [hookDim] at h₂
  change F 4 [] = 1 at h₁
  change F 4 [] = 2 at h₂
  omega
