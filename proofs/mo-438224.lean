import OMAStatements.S_mo_438224
import Mathlib
open OMA.S_mo_438224

theorem OMA.solution : type_of% @OMA.S_mo_438224.main := by
  classical
  intro W P R V m n Φ
  have mem (i : Fin m) (x : Fin (n i) → W) (w : W) :
      w ∈ (⋃ q, mismatch R V (Φ i) x q) ↔
        ∃ q, ¬ (satisfies R V q w ↔ denote R V (Φ i) x (fun _ => q)) := by
    simp [mismatch]
  have candidate (A : (i : Fin m) → (Fin (n i) → W) → W) :
      IsALM R V n Φ A ↔ ∀ i x, A i x ∉ ⋃ q, mismatch R V (Φ i) x q := by
    constructor
    · intro h i x hw
      obtain ⟨q,hq⟩ := (mem i x _).mp hw
      exact hq (h i x q)
    · intro h i x q
      by_contra hq
      exact h i x ((mem i x _).mpr ⟨q,hq⟩)
  have obstruction : (¬ ∃ A, IsALM R V n Φ A) ↔
      ∃ i x, (⋃ q, mismatch R V (Φ i) x q) = Set.univ := by
    constructor
    · intro h
      by_contra hn
      have e (i : Fin m) (x : Fin (n i) → W) :
          ∃ w, w ∉ ⋃ q, mismatch R V (Φ i) x q := by
        by_contra hnone
        apply hn
        refine ⟨i, x, Set.eq_univ_of_forall ?_⟩
        intro w
        by_contra hw
        exact hnone ⟨w,hw⟩
      exact h ⟨fun i x => (e i x).choose, (candidate _).2 (fun i x => (e i x).choose_spec)⟩
    · rintro ⟨i,x,h⟩ ⟨A,hA⟩
      exact (candidate _).1 hA i x (by rw [h]; exact Set.mem_univ _)
  refine ⟨candidate, obstruction, ?_⟩
  intro inst
  rw [obstruction]
  constructor
  · rintro ⟨i,x,h⟩
    have e (w : W) : ∃ q, w ∈ mismatch R V (Φ i) x q :=
      Set.mem_iUnion.mp (show w ∈ ⋃ q, mismatch R V (Φ i) x q by rw [h]; exact Set.mem_univ _)
    let f (w : W) := (e w).choose
    let s := Finset.univ.image f
    refine ⟨i,x,s,Finset.card_image_le.trans_eq (Finset.card_univ),Set.eq_univ_of_forall ?_⟩
    intro w
    exact Set.mem_iUnion.mpr ⟨f w, Set.mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩, (e w).choose_spec⟩⟩
  · rintro ⟨i,x,s,_,h⟩
    refine ⟨i,x,Set.eq_univ_of_forall ?_⟩
    intro w
    have hw : w ∈ ⋃ q ∈ s, mismatch R V (Φ i) x q := by rw [h]; exact Set.mem_univ _
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hw
    obtain ⟨_,hq⟩ := Set.mem_iUnion.mp hq
    exact Set.mem_iUnion.mpr ⟨q,hq⟩
