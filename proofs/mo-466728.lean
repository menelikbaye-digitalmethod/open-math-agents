import OMAStatements.S_mo_466728

/-!
# Proof of MathOverflow 466728 (finite approximability with finitely many automorphisms)

The claim is a consequence of Hrushovski's theorem on extending partial isomorphisms of finite
graphs (Combinatorica 12, 1992), as HJRW notes in the comments on the question. This file proves
it directly by the valuation-graph construction.

Number the elements of `F` by `A = Fin F.card`, with the graph `adj` induced by `G`.

* The finite graph `G₀` has vertices `(a, f)` with `a : A` and `f : A → Bool`; `(a, f)` and
  `(b, g)` are adjacent iff `a ≠ b` and `f b ≠ g a` (`valGraph`).
* `a` is sent to `(a, u a)` with `u a b = true` iff `a < b` and `adj a b`. Then for `a ≠ b`,
  `u a b ≠ u b a ↔ adj a b`, so this is an induced copy of the graph on `F` (`adj_embed`).
* For an automorphism `φ` of `G`, let `D` be the set of `a` with `φ a` in `F` again, and extend
  the injective map `a ↦ φ a` on `D` to a permutation `σ` of `A`. For a symmetric
  `δ : A → A → Bool`, the map `(a, f) ↦ (σ a, c ↦ xor (f (σ⁻¹ c)) (δ a (σ⁻¹ c)))` is an
  automorphism of `G₀` (`valIso`): the two copies of `δ` cancel in the adjacency condition.
* The choice `δ a b = xor (u (σ a) (σ b)) (u a b)` for `a ∈ D` (mirrored for `b ∈ D`, `false`
  otherwise, `corr`) is symmetric because `σ` preserves adjacency on `D` (`corr_symm`), and it
  makes the automorphism send `(a, u a)` to `(σ a, u (σ a))` for `a ∈ D` (`exists_iso`).
-/

namespace MO466728

/-- The valuation graph on `A × (A → Bool)`: `(a, f)` and `(b, g)` are adjacent iff `a ≠ b` and
`f b ≠ g a`. -/
def valGraph (A : Type) : SimpleGraph (A × (A → Bool)) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 y.1 ≠ y.2 x.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem bool_cancel : ∀ x d : Bool, xor (xor x d) d = x := by decide

theorem bool_cancel' : ∀ x y : Bool, xor x (xor y x) = y := by decide

theorem bool_ne_xor : ∀ x y d : Bool, (xor x d ≠ xor y d) ↔ x ≠ y := by decide

theorem bool_swap : ∀ p q r s : Bool, ((p ≠ q) ↔ (r ≠ s)) → xor p r = xor q s := by decide

/-- The automorphism of the valuation graph given by a permutation `σ` of `A` and a symmetric
correction `δ`. -/
def valIso {A : Type} (σ : Equiv.Perm A) (δ : A → A → Bool) (hδ : ∀ a b, δ a b = δ b a) :
    valGraph A ≃g valGraph A where
  toFun x := (σ x.1, fun c => xor (x.2 (σ.symm c)) (δ x.1 (σ.symm c)))
  invFun y := (σ.symm y.1, fun b => xor (y.2 (σ b)) (δ (σ.symm y.1) b))
  left_inv := by
    rintro ⟨a, f⟩
    refine Prod.ext (σ.symm_apply_apply a) (funext fun b => ?_)
    show xor (xor (f (σ.symm (σ b))) (δ a (σ.symm (σ b)))) (δ (σ.symm (σ a)) b) = f b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact bool_cancel _ _
  right_inv := by
    rintro ⟨c, h⟩
    refine Prod.ext (σ.apply_symm_apply c) (funext fun c' => ?_)
    show xor (xor (h (σ (σ.symm c'))) (δ (σ.symm c) (σ.symm c'))) (δ (σ.symm c) (σ.symm c')) = h c'
    rw [Equiv.apply_symm_apply]
    exact bool_cancel _ _
  map_rel_iff' := by
    rintro ⟨a, f⟩ ⟨b, g⟩
    show (σ a ≠ σ b ∧ xor (f (σ.symm (σ b))) (δ a (σ.symm (σ b)))
        ≠ xor (g (σ.symm (σ a))) (δ b (σ.symm (σ a)))) ↔ (a ≠ b ∧ f b ≠ g a)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hδ b a, bool_ne_xor, σ.injective.ne_iff]

open Classical in
/-- The symmetric correction attached to a permutation `σ` and a set `D`. -/
noncomputable def corr {A : Type} (u : A → A → Bool) (σ : Equiv.Perm A) (D : Set A) (a b : A) :
    Bool :=
  if a ∈ D then xor (u (σ a) (σ b)) (u a b)
  else if b ∈ D then xor (u (σ b) (σ a)) (u b a) else false

theorem corr_symm {A : Type} (adj : A → A → Prop) (u : A → A → Bool)
    (hu : ∀ a b, a ≠ b → (u a b ≠ u b a ↔ adj a b)) (σ : Equiv.Perm A) (D : Set A)
    (hσ : ∀ a ∈ D, ∀ b ∈ D, (adj (σ a) (σ b) ↔ adj a b)) (a b : A) :
    corr u σ D a b = corr u σ D b a := by
  unfold corr
  by_cases ha : a ∈ D <;> by_cases hb : b ∈ D <;> simp only [ha, hb, if_true, if_false]
  by_cases hab : a = b
  · subst hab; rfl
  · exact bool_swap _ _ _ _
      ((hu _ _ (σ.injective.ne hab)).trans ((hσ a ha b hb).trans (hu a b hab).symm))

/-- The copy `a ↦ (a, u a)` of the graph `adj` inside the valuation graph is induced. -/
theorem adj_embed {A : Type} (adj : A → A → Prop) (hirr : ∀ a, ¬ adj a a) (u : A → A → Bool)
    (hu : ∀ a b, a ≠ b → (u a b ≠ u b a ↔ adj a b)) (a b : A) :
    (valGraph A).Adj (a, u a) (b, u b) ↔ adj a b := by
  constructor
  · rintro ⟨hab, h⟩
    exact (hu a b hab).1 h
  · intro h
    have hab : a ≠ b := by
      rintro rfl
      exact hirr a h
    exact ⟨hab, (hu a b hab).2 h⟩

/-- A permutation `σ` of `A` that preserves `adj` on `D` is induced on `D` by an automorphism of
the valuation graph. -/
theorem exists_iso {A : Type} (adj : A → A → Prop) (u : A → A → Bool)
    (hu : ∀ a b, a ≠ b → (u a b ≠ u b a ↔ adj a b)) (σ : Equiv.Perm A) (D : Set A)
    (hσ : ∀ a ∈ D, ∀ b ∈ D, (adj (σ a) (σ b) ↔ adj a b)) :
    ∃ ψ : valGraph A ≃g valGraph A, ∀ a ∈ D, ψ (a, u a) = (σ a, u (σ a)) := by
  refine ⟨valIso σ (corr u σ D) (corr_symm adj u hu σ D hσ), fun a ha => ?_⟩
  refine Prod.ext rfl (funext fun c => ?_)
  show xor (u a (σ.symm c)) (corr u σ D a (σ.symm c)) = u (σ a) c
  unfold corr
  rw [if_pos ha, Equiv.apply_symm_apply]
  exact bool_cancel' _ _

end MO466728

theorem OMA.solution : type_of% @OMA.S_mo_466728.main := by
  intro V _ G F n φ
  classical
  -- number the elements of `F`
  let e : F ≃ Fin F.card := F.equivFin
  -- the graph induced on `F`, and its valuations
  let adj : Fin F.card → Fin F.card → Prop := fun x y => G.Adj (e.symm x : V) (e.symm y : V)
  let u : Fin F.card → Fin F.card → Bool := fun x y => decide (x < y ∧ adj x y)
  have hirr : ∀ x, ¬ adj x x := fun x => G.irrefl
  have hu : ∀ x y, x ≠ y → (u x y ≠ u y x ↔ adj x y) := by
    intro x y hxy
    have hsymm : adj y x ↔ adj x y := G.adj_comm _ _
    rcases lt_or_gt_of_ne hxy with h | h
    · simp [u, h, not_lt_of_gt h]
    · simp [u, h, not_lt_of_gt h, hsymm]
  -- extend each partial map `v ↦ φ i v` (where defined inside `F`) to a permutation
  have hσ : ∀ i : Fin n, ∃ σ : Equiv.Perm (Fin F.card),
      ∀ (v : F) (h : φ i v ∈ F), σ (e v) = e ⟨φ i v, h⟩ := by
    intro i
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun a : {v : F // φ i v ∈ F} => e a.1)
      (fun a : {v : F // φ i v ∈ F} => e ⟨φ i a.1, a.2⟩)
      (fun a b h => Subtype.ext (e.injective h))
      (fun a b h => by
        have h1 := e.injective h
        have h2 : φ i a.1 = φ i b.1 := congrArg Subtype.val h1
        exact Subtype.ext (Subtype.ext ((φ i).injective h2)))
    exact ⟨σ, fun v h => hσ ⟨v, h⟩⟩
  choose σ hσ using hσ
  -- the automorphisms of the valuation graph
  have hψ : ∀ i : Fin n,
      ∃ ψ : MO466728.valGraph (Fin F.card) ≃g MO466728.valGraph (Fin F.card),
        ∀ a ∈ {x : Fin F.card | φ i (e.symm x) ∈ F}, ψ (a, u a) = (σ i a, u (σ i a)) := by
    intro i
    refine MO466728.exists_iso adj u hu (σ i) _ ?_
    intro a ha b hb
    have h1 := hσ i (e.symm a) ha
    have h2 := hσ i (e.symm b) hb
    rw [Equiv.apply_symm_apply] at h1 h2
    show G.Adj (e.symm (σ i a) : V) (e.symm (σ i b) : V) ↔ G.Adj (e.symm a : V) (e.symm b : V)
    rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (φ i).map_rel_iff
  choose ψ hψ using hψ
  refine ⟨Fin F.card × (Fin F.card → Bool), inferInstance, MO466728.valGraph (Fin F.card),
    ⟨fun v => (e v, u (e v)), fun v w h => e.injective (congrArg Prod.fst h)⟩, ψ, ?_, ?_⟩
  · intro v₁ v₂
    show G.Adj v₁ v₂ ↔ (MO466728.valGraph (Fin F.card)).Adj (e v₁, u (e v₁)) (e v₂, u (e v₂))
    rw [MO466728.adj_embed adj hirr u hu]
    show G.Adj v₁ v₂ ↔ G.Adj (e.symm (e v₁) : V) (e.symm (e v₂) : V)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · intro i v h
    show ψ i (e v, u (e v)) = (e ⟨φ i v, h⟩, u (e ⟨φ i v, h⟩))
    have hv : e v ∈ {x : Fin F.card | φ i (e.symm x) ∈ F} := by
      show φ i (e.symm (e v)) ∈ F
      rw [Equiv.symm_apply_apply]
      exact h
    rw [hψ i (e v) hv, hσ i v h]
