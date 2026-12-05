import Mathlib

/-! # Morphisms in cube category = compositions in simplex category?
https://mathoverflow.net/questions/469151

Use the wide subcategory of injective simplex maps: pre- or postcomposition
with arbitrary simplex maps does not preserve injections.
-/
namespace OMA.S_mo_469151

abbrev Inj (m n : ℕ) := Fin (m+1) ↪o Fin (n+1)
abbrev Pairs (m n : ℕ) := Σ c : {c : ℕ // m ≤ c ∧ c ≤ n}, Inj c.val n × Inj m c.val

/-- The coend relation slides an intermediate injection across the two slots. -/
inductive Slide (m n : ℕ) : Pairs m n → Pairs m n → Prop
  | move (c d : {c : ℕ // m ≤ c ∧ c ≤ n})
      (f : Inj m c.val) (u : Inj c.val d.val) (g : Inj d.val n) :
      Slide m n ⟨c, u.trans g, f⟩ ⟨d, g, f.trans u⟩

abbrev Coend (m n : ℕ) := Quot (Slide m n)
def composite {m n : ℕ} (p : Pairs m n) : Inj m n := p.2.2.trans p.2.1

/-- A coordinate face fixes each coordinate to a bit or leaves it free. -/
abbrev Faces (m n : ℕ) := {f : Fin n → Option Bool // (Finset.univ.filter (fun i => f i = none)).card = m}
theorem main :
    (∃ E : ∀ m n, Coend m n ≃ Inj m n,
      (∀ m n (p : Pairs m n), E m n (Quot.mk _ p) = composite p) ∧
      ∃ (id : ∀ m, Coend m m)
        (comp : ∀ {l m n}, Coend l m → Coend m n → Coend l n),
        (∀ m, E m m (id m) = RelEmbedding.refl (· ≤ ·)) ∧
        (∀ l m n (f : Coend l m) (g : Coend m n),
          E l n (comp f g) = (E l m f).trans (E m n g)) ∧
        (∀ m n (f : Coend m n), comp (id m) f = f ∧ comp f (id n) = f) ∧
        (∀ k l m n (f : Coend k l) (g : Coend l m) (h : Coend m n),
          comp (comp f g) h = comp f (comp g h))) ∧
    (¬ ∀ m n, m ≤ n → Nonempty (Pairs m n ≃ Faces m n)) ∧
    (¬ ∀ m n, m ≤ n → Nonempty (Coend m n ≃ Faces m n)) := by sorry
end OMA.S_mo_469151
