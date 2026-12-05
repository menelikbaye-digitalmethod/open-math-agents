import OMAStatements.S_mo_449623

/-!
Proof (the disjoint-sum argument from the thread). For each pair of words `(v, w)` pick a space
on which `v A ⊆ w A` fails for some `A`, if there is one, and let `X` be the disjoint sum of the
chosen spaces. Each summand is open and closed, so restricting to it commutes with closure and
complement, and a failure in a summand gives a failure in `X`.
-/

namespace OMA.P449623

open OMA.S_mo_449623

universe u

instance : Nonempty TopCat.{u} := ⟨TopCat.of PEmpty⟩

/-- The chosen counterexample space for the pair `p`, if there is one. -/
noncomputable def T (p : List Bool × List Bool) : TopCat.{u} :=
  Classical.epsilon fun Y : TopCat.{u} => ¬ @IncludedOn Y _ p.1 p.2

abbrev X : Type u := Σ p : List Bool × List Bool, T.{u} p

theorem preimage_word (p : List Bool × List Bool) (w : List Bool) (A : Set X.{u}) :
    Sigma.mk p ⁻¹' wordAction w A = wordAction w (Sigma.mk p ⁻¹' A) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      simp only [wordAction]
      rw [isOpenMap_sigmaMk.preimage_closure_eq_closure_preimage continuous_sigmaMk, ih]
    | true =>
      simp only [wordAction]
      rw [Set.preimage_compl, ih]

end OMA.P449623

open OMA.S_mo_449623 OMA.P449623 in
theorem OMA.solution : type_of% @OMA.S_mo_449623.main := by
  refine ⟨X, inferInstance, fun v w => ⟨fun h => h _ _, fun hX => ?_⟩⟩
  intro Y s
  by_contra hY
  have hex : ∃ Z : TopCat, ¬ @IncludedOn Z _ (v, w).1 (v, w).2 :=
    ⟨@TopCat.of Y s, hY⟩
  have hT := Classical.epsilon_spec hex
  change ¬ @IncludedOn (T (v, w)) _ v w at hT
  apply hT
  intro A x hx
  let f := @Sigma.mk (List Bool × List Bool) (fun p => (T p : Type _)) (v, w)
  have key := hX (f '' A)
  have hinj : f ⁻¹' (f '' A) = A := Set.preimage_image_eq A sigma_mk_injective
  have h1 : (⟨(v, w), x⟩ : X) ∈ wordAction v (f '' A) := by
    change x ∈ f ⁻¹' wordAction v (f '' A)
    rw [preimage_word, hinj]
    exact hx
  have h2 := key h1
  change x ∈ f ⁻¹' wordAction w (f '' A) at h2
  rw [preimage_word, hinj] at h2
  exact h2
