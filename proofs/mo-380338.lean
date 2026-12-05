import OMAStatements.S_mo_380338
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_380338
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem twice {S : C → Prop} (z : ∀ X, IsZero X → S X) : topClass (topClass S) = S := by
  classical
  funext X
  apply propext
  unfold topClass
  specialize z X
  tauto

private theorem recover {T F A B : C → Prop} (p : Pair T F)
    (t : ∀ X, T X → A X) (f : ∀ X, F X → B X)
    (d : ∀ X, A X → B X → IsZero X) : T = qClass A ∧ F = sClass B := by
  constructor
  · funext X
    apply propext
    constructor
    · intro h Y g e
      exact t Y (p.1 X h Y g e)
    · intro h
      obtain ⟨s, rfl, hs, ht, hf⟩ := p.2.2.2 X
      haveI := hs.epi_g
      have hz := d _ (h _ s.g hs.epi_g) (f _ hf)
      have he : Epi s.f := (Preadditive.epi_iff_cancel_zero _).2 (by
        intro Z k hk
        obtain ⟨l, hl⟩ := hs.exact.desc' k hk
        rw [← hl, hz.eq_of_src l 0, comp_zero])
      exact p.1 _ ht _ s.f he
  · funext X
    apply propext
    constructor
    · intro h Y g e
      exact f Y (p.2.1 X h Y g e)
    · intro h
      obtain ⟨s, rfl, hs, ht, hf⟩ := p.2.2.2 X
      haveI := hs.mono_f
      have hz := d _ (t _ ht) (h _ s.f hs.mono_f)
      have hm : Mono s.g := (Preadditive.mono_iff_cancel_zero _).2 (by
        intro Z k hk
        obtain ⟨l, hl⟩ := hs.exact.lift' k hk
        rw [← hl, hz.eq_of_tgt l 0, zero_comp])
      exact p.2.1 _ hf _ s.g hm

private theorem logicStep {A B D : Prop} (p : A → D → B) (n : ¬ A → ¬ D → ¬ B) (h : ¬ (B ↔ A)) : B ↔ D := by tauto

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_380338.main := by
  classical
  intro C _ _ a T F U V p q
  constructor
  · rintro ⟨S, h, rfl, rfl, rfl, rfl⟩
    rw [twice h.1]
    let b : ShortComplex C → Bool := fun s => decide (S s.X₂ ↔ S s.X₁)
    have edge : ∀ {X Y}, Link b X Y → (S X ↔ S Y) := by
      intro X Y e
      rcases e with ⟨⟨i⟩⟩ | ⟨s, hs, rfl, rfl⟩
      · exact ⟨h.2.1 i, h.2.1 i.symm⟩
      · simp only [b, decide_eq_true_eq]
        split_ifs with a
        · exact a
        · exact logicStep (h.2.2 s hs).1 (h.2.2 s hs).2 a
    refine ⟨b, ?_⟩
    intro X Y hx hy path
    have walk {M N : C} (w : Relation.EqvGen (Link b) M N) : S M ↔ S N := by
      induction w with
      | rel _ _ r => exact edge r
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    have sx : S X := by
      rcases hx with z | t | v
      · exact h.1 _ z
      · exact t _ (𝟙 X) inferInstance
      · exact v _ (𝟙 X) inferInstance
    have sy : topClass S Y := by
      rcases hy.2 with f | u
      · exact f _ (𝟙 Y) inferInstance
      · exact u _ (𝟙 Y) inferInstance
    exact sy.elim hy.1 (fun n => n ((walk path).mp sx))
  · rintro ⟨b, sep⟩
    let S : C → Prop := fun Y => ∃ X, (IsZero X ∨ T X ∨ V X) ∧ Relation.EqvGen (Link b) X Y
    have pos X (h : IsZero X ∨ T X ∨ V X) : S X := ⟨X, h, .refl X⟩
    have neg X (h : F X ∨ U X) : topClass S X := by
      by_cases z : IsZero X
      · exact Or.inl z
      · exact Or.inr (fun ⟨Y, hy, w⟩ => sep Y X hy ⟨z,h⟩ w)
    have along {X Y} (l : Link b X Y) : S X ↔ S Y := by
      have e := Relation.EqvGen.rel X Y l
      exact ⟨fun ⟨Z,h,w⟩ => ⟨Z,h,.trans _ _ _ w e⟩, fun ⟨Z,h,w⟩ => ⟨Z,h,.trans _ _ _ w (.symm _ _ e)⟩⟩
    have z := fun X (hz : IsZero X) => pos X (Or.inl hz)
    have d X (aa : S X) (c : topClass S X) : IsZero X := Or.resolve_right c (not_not_intro aa)
    obtain ⟨t,f⟩ := recover (A := S) (B := topClass S) p (fun X h => pos X (.inr (.inl h))) (fun X h => neg X (.inl h)) d
    obtain ⟨u,v⟩ := recover (A := topClass S) (B := S) q (fun X h => neg X (.inr h)) (fun X h => pos X (.inr (.inr h))) (fun X aa c => d X c aa)
    refine ⟨S, ⟨z, fun i => (along (Or.inl ⟨i⟩)).mp, ?_⟩, t,f,u, by rwa [twice z]⟩
    intro s hs
    have e := along (X := s.X₂) (Y := if b s then s.X₁ else s.X₃) (Or.inr ⟨s,hs,rfl,rfl⟩)
    split_ifs at e
    · exact ⟨fun h _ => e.mpr h, fun h _ m => h (e.mp m)⟩
    · exact ⟨fun _ h => e.mpr h, fun _ h m => h (e.mp m)⟩
