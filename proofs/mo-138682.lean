import OMAStatements.S_mo_138682
import Mathlib

namespace W209_138682
open Set OMA.S_mo_138682

variable {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
  (f : ∀ i j, i ≤ j → sSupHom (X i) (X j))

theorem compat_hull (A : Set (Sigma X)) : Compatible f (hull f A) := by
  constructor
  · intro i u
    simp only [hull, Set.mem_sInter, Set.mem_ofPred_eq]
    constructor
    · intro h x hx S hS
      exact (hS.2.1 i u).1 (h S hS) x hx
    · intro h S hS
      exact (hS.2.1 i u).2 (fun x hx => h x hx S hS)
  · intro i j hij x
    simp only [hull, Set.mem_sInter, Set.mem_ofPred_eq]
    constructor
    · intro h S hS
      exact (hS.2.2 i j hij x).1 (h S hS)
    · intro h S hS
      exact (hS.2.2 i j hij x).2 (h S hS)

theorem subset_hull (A : Set (Sigma X)) : A ⊆ hull f A := by
  intro p hp
  simp only [hull, Set.mem_sInter, Set.mem_ofPred_eq]
  intro S hS
  exact hS.1 hp

theorem hull_min {A S : Set (Sigma X)} (hA : A ⊆ S) (hS : Compatible f S) : hull f A ⊆ S := by
  intro p hp
  simp only [hull, Set.mem_sInter, Set.mem_ofPred_eq] at hp
  exact hp S ⟨hA, hS⟩

theorem compat_le {Y : Type} [CompleteLattice Y] (g : ∀ i, sSupHom (X i) Y)
    (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x) (c : Y) :
    Compatible f {p : Sigma X | g p.1 p.2 ≤ c} := by
  constructor
  · intro i u
    simp only [Set.mem_ofPred_eq, map_sSup, sSup_le_iff, Set.mem_image]
    constructor
    · intro h x hx
      exact h _ ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      exact h x hx
  · intro i j hij x
    simp only [Set.mem_ofPred_eq, hg]

end W209_138682

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_138682.main := by
  intro I _ X _ f
  let J : Set (OMA.S_mo_138682.ClosedSets f) → OMA.S_mo_138682.ClosedSets f :=
    fun S => ⟨OMA.S_mo_138682.hull f (⋃₀ (Subtype.val '' S)), W209_138682.compat_hull f _⟩
  let e : ∀ i, X i → OMA.S_mo_138682.ClosedSets f :=
    fun i x => ⟨OMA.S_mo_138682.hull f {⟨i, x⟩}, W209_138682.compat_hull f _⟩
  have hJ : ∀ (A : Set (OMA.S_mo_138682.ClosedSets f)) (S : OMA.S_mo_138682.ClosedSets f),
      (J A).val ⊆ S.val ↔ ∀ T : OMA.S_mo_138682.ClosedSets f, T ∈ A → T.val ⊆ S.val := by
    intro A S
    constructor
    · intro h T hT
      exact (Set.subset_sUnion_of_mem (Set.mem_image_of_mem Subtype.val hT)).trans
        ((W209_138682.subset_hull f _).trans h)
    · intro h
      apply W209_138682.hull_min f _ S.2
      rintro p ⟨_, ⟨T, hT, rfl⟩, hp⟩
      exact h T hT hp
  have he : ∀ i x (S : OMA.S_mo_138682.ClosedSets f), (e i x).val ⊆ S.val ↔ (⟨i, x⟩ : Sigma X) ∈ S.val := by
    intro i x S
    constructor
    · intro h
      exact h (W209_138682.subset_hull f _ rfl)
    · intro h
      exact W209_138682.hull_min f (by simpa using h) S.2
  have hext : ∀ S T : OMA.S_mo_138682.ClosedSets f, S.val ⊆ T.val → T.val ⊆ S.val → S = T :=
    fun S T h1 h2 => Subtype.ext (Set.Subset.antisymm h1 h2)
  -- every closed set is the join of the generators it contains
  have hgen : ∀ S : OMA.S_mo_138682.ClosedSets f, J ((fun p : Sigma X => e p.1 p.2) '' S.val) = S := by
    intro S
    apply hext
    · rw [hJ]
      rintro _ ⟨p, hp, rfl⟩
      exact (he p.1 p.2 S).2 hp
    · intro p hp
      have : (e p.1 p.2).val ⊆ (J ((fun p : Sigma X => e p.1 p.2) '' S.val)).val :=
        (hJ _ _).1 subset_rfl _ ⟨p, hp, rfl⟩
      exact (he p.1 p.2 _).1 this
  refine ⟨J, e, fun S => rfl, hJ, fun i x => rfl, ?_, ?_, ?_⟩
  · intro i u
    apply hext
    · rw [he]
      apply ((J (e i '' u)).2.1 i u).2
      intro x hx
      have : (e i x).val ⊆ (J (e i '' u)).val := (hJ _ _).1 subset_rfl _ ⟨x, hx, rfl⟩
      exact (he i x _).1 this
    · rw [hJ]
      rintro _ ⟨x, hx, rfl⟩
      rw [he]
      exact ((e i (sSup u)).2.1 i u).1 ((he i _ _).1 subset_rfl) x hx
  · intro i j h x
    apply hext
    · rw [he]
      exact ((e i x).2.2 i j h x).2 ((he i x _).1 subset_rfl)
    · rw [he]
      exact ((e j (f i j h x)).2.2 i j h x).1 ((he j _ _).1 subset_rfl)
  · intro Y _ g hg
    let G : OMA.S_mo_138682.ClosedSets f → Y := fun S => sSup ((fun p : Sigma X => g p.1 p.2) '' S.val)
    have hGmono : ∀ S T : OMA.S_mo_138682.ClosedSets f, S.val ⊆ T.val → G S ≤ G T :=
      fun S T h => sSup_le_sSup (Set.image_mono h)
    have hGle : ∀ (S : OMA.S_mo_138682.ClosedSets f) (c : Y),
        G S ≤ c ↔ S.val ⊆ {p : Sigma X | g p.1 p.2 ≤ c} := by
      intro S c
      simp only [G, sSup_le_iff, Set.forall_mem_image]
      rfl
    have hGe : ∀ i x, G (e i x) = g i x := by
      intro i x
      apply le_antisymm
      · rw [hGle]
        exact W209_138682.hull_min f (by simp) (W209_138682.compat_le f g hg _)
      · exact le_sSup ⟨⟨i, x⟩, W209_138682.subset_hull f _ rfl, rfl⟩
    have hGJ : ∀ S, G (J S) = sSup (G '' S) := by
      intro S
      apply le_antisymm
      · rw [hGle]
        apply W209_138682.hull_min f _ (W209_138682.compat_le f g hg _)
        rintro p ⟨_, ⟨T, hT, rfl⟩, hp⟩
        show g p.1 p.2 ≤ _
        exact (le_sSup ⟨p, hp, rfl⟩ : g p.1 p.2 ≤ G T).trans (le_sSup ⟨T, hT, rfl⟩)
      · apply sSup_le
        rintro _ ⟨T, hT, rfl⟩
        exact hGmono _ _ ((hJ S (J S)).1 subset_rfl T hT)
    refine ⟨G, ⟨hGJ, hGe⟩, ?_⟩
    rintro G' ⟨hG'J, hG'e⟩
    funext S
    rw [← hgen S, hG'J, hGJ, ← Set.image_comp, ← Set.image_comp]
    congr 1
    apply Set.image_congr
    intro p _
    simp [hG'e, hGe]
