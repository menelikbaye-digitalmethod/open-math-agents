import OMAStatements.S_mo_252265
import Mathlib

open CategoryTheory Opposite OMA.S_mo_252265

private def splice {I : Type} [PartialOrder I] [OrderTop I]
    {k : ℕ} (t : Fin (k+1) →o Fin 2) (c : Fin (k+1) →o I) : Fin (k+1) →o I :=
  ⟨fun i => if t i = 0 then c i else ⊤, by
    intro i j hij
    dsimp
    by_cases hj : t j = 0
    · have hi : t i = 0 := le_antisymm (hj ▸ t.monotone hij) (Fin.zero_le _)
      simp [hi, hj, c.monotone hij]
    · simp [hj]⟩

private theorem splice_le {I : Type} [PartialOrder I] [OrderTop I]
    {k : ℕ} (t : Fin (k+1) →o Fin 2) (c : Fin (k+1) →o I) (i : Fin (k+1)) :
    c i ≤ splice t c i := by
  change c i ≤ (if t i = 0 then c i else ⊤)
  split <;> simp

private def transport {I : Type} [PartialOrder I] (F : I ⥤ SSet.{0})
    (n : SimplexCategory) {i j : I} (h : i ≤ j) :
    (F.obj i).obj (op n) → (F.obj j).obj (op n) :=
  (F.map (homOfLE h)).app (op n)

private theorem transport_trans {I : Type} [PartialOrder I] (F : I ⥤ SSet.{0})
    (n : SimplexCategory) {i j k : I} (h : i ≤ j) (h' : j ≤ k) (x : (F.obj i).obj (op n)) :
    transport F n h' (transport F n h x) = transport F n (h.trans h') x := by
  unfold transport
  have e : homOfLE (h.trans h') = homOfLE h ≫ homOfLE h' := Subsingleton.elim _ _
  rw [e, F.map_comp]
  rfl

private theorem transport_id {I : Type} [PartialOrder I] (F : I ⥤ SSet.{0})
    (n : SimplexCategory) (i : I) (x : (F.obj i).obj (op n)) : transport F n (le_refl i) x = x := by
  unfold transport
  rw [show homOfLE (le_refl i) = 𝟙 i from Subsingleton.elim _ _, F.map_id]
  rfl

private theorem transport_natural {I : Type} [PartialOrder I] (F : I ⥤ SSet.{0})
    {m n : SimplexCategory} (a : m ⟶ n) {i j : I} (h : i ≤ j) (x : (F.obj i).obj (op n)) :
    (F.obj j).map a.op (transport F n h x) = transport F m h ((F.obj i).map a.op x) := by
  exact (ConcreteCategory.congr_hom ((F.map (homOfLE h)).naturality a.op) x).symm

theorem OMA.solution : type_of% @OMA.S_mo_252265.main := by
  intro I _ _ F
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n a x
    rcases x with ⟨c,z⟩
    exact (transport_trans F m (c.monotone (Fin.zero_le (a.toOrderHom 0))) (le_top : c (a.toOrderHom 0) ≤ ⊤) ((F.obj (c 0)).map a.op z)).trans (transport_natural F a (le_top : c 0 ≤ ⊤) z).symm
  · intro m n a z
    refine Sigma.ext (by rfl) ?_
    exact heq_of_eq (transport_id F m ⊤ ((F.obj ⊤).map a.op z))
  · intro n z
    exact transport_id F n ⊤ z
  let H (n : SimplexCategory) (t : Fin (n.len + 1) →o Fin 2) (x : Replacement I F n) : Replacement I F n :=
    ⟨splice t x.1, transport F n (splice_le t x.1 0) x.2⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro m n a t x
    rcases x with ⟨c,z⟩
    refine Sigma.ext (by rfl) ?_
    let h₁ := splice_le t c 0
    let h₂ := (splice t c).monotone (Fin.zero_le (a.toOrderHom 0))
    let h₃ := c.monotone (Fin.zero_le (a.toOrderHom 0))
    let h₄ := splice_le (t.comp a.toOrderHom) (c.comp a.toOrderHom) 0
    let y := (F.obj (c 0)).map a.op z
    apply heq_of_eq
    exact ((congrArg (transport F m h₂) (transport_natural F a h₁ z)).trans (transport_trans F m h₁ h₂ y)).trans (transport_trans F m h₃ h₄ y).symm
  · intro n x
    rcases x with ⟨c,z⟩
    refine Sigma.ext (by rfl) ?_
    exact heq_of_eq (transport_id F n (c 0) z)
  · intro n x
    rcases x with ⟨c,z⟩
    rfl
