import OMAStatements.S_arxiv_2007_01660
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_01660.main) := by
  intro h
  have hE := h PUnit ℝ ℝ PUnit PUnit PUnit PUnit ℝ ℝ (MonoidHom.id PUnit) (fun _ _ v => v)
    0 0 0 (fun a b _ => Subsingleton.elim a b) ⟨0, fun _ _ => rfl⟩
  obtain ⟨R, Γ, _, _, _, add, module, _, _, hsum, _⟩ := hE
  set D := OMA.S_arxiv_2007_01660.full {a : ℝ | ∀ (p : PUnit) (v : PUnit), v = v}
    (fun (h : PUnit) (a : ℝ) => h • a) with hD
  let mk : ∀ (U : Set D.val), U.Nonempty →
      OMA.S_arxiv_2007_01660.Extension
        (OMA.S_arxiv_2007_01660.ymtAction (C := ℝ) (F := ℝ) (B := ℝ) 0 0 0)
        (fun (h : PUnit) (a : ℝ) => h • a) D.val := fun U hU =>
    { correctionDomain := U
      nonempty := hU
      extendedAction := fun _ => 0
      gaugeInvariant := fun _ _ _ => rfl
      correction := fun _ => 0
      delta := fun _ => 0
      agrees := fun _ => by simp [OMA.S_arxiv_2007_01660.ymtAction] }
  have p0 : (⟨0, Set.mem_univ _⟩ : D.val) ∈ ({⟨0, Set.mem_univ _⟩} : Set D.val) := rfl
  let x := mk {⟨0, Set.mem_univ _⟩} ⟨_, p0⟩
  let y := mk Set.univ ⟨⟨0, Set.mem_univ _⟩, Set.mem_univ _⟩
  have self : ∀ U hU, OMA.S_arxiv_2007_01660.IsSum (mk U hU) (mk U hU) (mk U hU) := by
    intro U hU
    refine ⟨fun _ => by simp [mk], fun _ => by simp [mk], fun _ _ _ _ => by simp [mk]⟩
  have zero : ∀ U hU, mk U hU = @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (add D).toZero) := by
    intro U hU
    have hs := hsum D _ _ _ (self U hU)
    let _i := add D
    have h2 : mk U hU + mk U hU = mk U hU + 0 := by rw [add_zero]; exact hs
    exact add_left_cancel h2
  have hxy : x = y := (zero _ _).trans (zero _ _).symm
  have : ({⟨0, Set.mem_univ _⟩} : Set D.val) = Set.univ := congrArg (fun e => e.correctionDomain) hxy
  have h1 : (⟨1, Set.mem_univ _⟩ : D.val) ∈ ({⟨0, Set.mem_univ _⟩} : Set D.val) := by
    rw [this]; trivial
  have h2 := congrArg Subtype.val h1
  norm_num at h2
