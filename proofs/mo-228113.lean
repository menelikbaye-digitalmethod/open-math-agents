import OMAStatements.S_mo_228113

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_228113

private theorem holds_translation {X S : Type} [Semigroup S] (r : X → X → Prop) (t e : S)
    (f : X → S) (hinj : Function.Injective f)
    (ht : ∀ s, s * t = e ↔ ∃ x, f x = s)
    (hr : ∀ x y, f x * f y = e ↔ r x y) {n} (p : F MemAt n) (v : Fin n → X) :
    Holds (si t e) (tr p) (f ∘ v) ↔ Holds (mi r) p v := by
  induction p with
  | a a =>
    cases a with
    | eq i j => exact hinj.eq_iff
    | mem i j => exact hr _ _
  | bot => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha v) (hb v)
  | all p ih =>
    change (∀ s, s * t = e → Holds (si t e) (tr p) (Fin.cons s (f ∘ v))) ↔
      ∀ x, Holds (mi r) p (Fin.cons x v)
    have hcons (x : X) : f ∘ Fin.cons x v = Fin.cons (f x) (f ∘ v) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    constructor
    · intro h x
      apply (ih (Fin.cons x v)).mp
      rw [hcons]
      exact h _ ((ht _).mpr ⟨x, rfl⟩)
    · intro h s hs
      obtain ⟨x, rfl⟩ := (ht s).mp hs
      rw [← hcons]
      exact (ih _).mpr (h x)

private inductive Code (X : Type) where
  | vertex : X → Code X
  | test | yes | zero

private noncomputable def mul {X : Type} (r : X → X → Prop) :
    Code X → Code X → Code X := by
  classical
  exact fun a b => match a, b with
    | .vertex x, .vertex y => if r x y then .yes else .zero
    | .vertex _, .test => .yes
    | _, _ => .zero

private theorem empty_env {X S : Type} (f : X → S) :
    f ∘ (Fin.elim0 : Fin 0 → X) = Fin.elim0 := funext (fun i => i.elim0)

theorem OMA.solution : type_of% @OMA.S_mo_228113.main := by
  classical
  intro T
  constructor
  · rintro ⟨X, hX, r, hT⟩
    letI : Semigroup (Code X) := {
      mul := mul r
      mul_assoc := by
        intro a b c
        change mul r (mul r a b) c = mul r a (mul r b c)
        cases a <;> cases b <;> cases c <;> simp [mul] <;> split_ifs <;> rfl }
    refine ⟨Code X, inferInstance, .test, .yes, ⟨.vertex hX.some, rfl⟩, ?_⟩
    intro p hp
    have ht (s : Code X) : s * .test = .yes ↔ ∃ x, Code.vertex x = s := by
      change mul r s .test = .yes ↔ _
      cases s <;> simp [mul]
    have hr (x y : X) : Code.vertex x * Code.vertex y = .yes ↔ r x y := by
      change (if r x y then Code.yes else Code.zero) = (Code.yes : Code X) ↔ _
      by_cases h : r x y <;> simp [h]
    have h := (holds_translation r .test .yes Code.vertex (fun _ _ h => Code.vertex.inj h)
      ht hr p Fin.elim0).mpr (hT p hp)
    rwa [empty_env] at h
  · rintro ⟨S, inst, t, e, ⟨s, hs⟩, hT⟩
    let X := {x : S // x * t = e}
    let r := fun x y : X => x.val * y.val = e
    refine ⟨X, ⟨⟨s, hs⟩⟩, r, ?_⟩
    intro p hp
    apply (holds_translation r t e Subtype.val Subtype.val_injective
      (fun s => ⟨fun hs => ⟨⟨s, hs⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.property⟩)
      (fun _ _ => Iff.rfl) p Fin.elim0).mp
    rw [empty_env]
    exact hT p hp

