import Mathlib

/-! Automorphisms of a free topological product — https://mathoverflow.net/questions/267237 -/
namespace OMA.S_mo_267237

theorem main :
    ∀ (G A B P : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
      [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
      [T2Space G] [T2Space A] [T2Space B] [T2Space P] [LocallyCompactSpace G]
      [LocallyCompactSpace A] [LocallyCompactSpace B]
      (i : A →* P) (j : B →* P),
      Continuous i → Continuous j →
      (∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H],
        ∀ (f : A →* H) (h : B →* H), Continuous f → Continuous h →
          ∃! k : P →* H, Continuous k ∧ k.comp i = f ∧ k.comp j = h) →
      ∀ (a : G → A → A) (b : G → B → B) (p : G → P → P)
        (ha : ∀ g, Continuous (a g)) (hb : ∀ g, Continuous (b g))
        (hp : ∀ g, Continuous (p g)),
        Continuous (fun g => (⟨a g, ha g⟩ : C(A,A))) →
        Continuous (fun g => (⟨b g, hb g⟩ : C(B,B))) →
        (∀ g, ∃ k : P →* P, ⇑k = p g) →
        (∀ g x, p g (i x) = i (a g x)) →
        (∀ g x, p g (j x) = j (b g x)) →
        Continuous (fun g => (⟨p g, hp g⟩ : C(P,P))) := by sorry

end OMA.S_mo_267237
