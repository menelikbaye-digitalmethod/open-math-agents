import OMAStatements.S_mo_40994
import Mathlib

/-- On a finite poset, an antitone bijection reflects the order as well. -/
theorem OMA.reflect40994 {P : Type} [PartialOrder P] [Finite P] (a : P → P)
    (ha : Function.Bijective a) (hanti : Antitone a) (x y : P) (h : a y ≤ a x) : x ≤ y := by
  classical
  have : Fintype P := Fintype.ofFinite P
  let C : Finset (P × P) := Finset.univ.filter fun p => p.1 ≤ p.2
  let φ : P × P → P × P := fun p => (a p.2, a p.1)
  have hsub : C.image φ ⊆ C := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hanti hp
  have hinj : Set.InjOn φ ↑C := by
    intro p _ q _ hpq
    simp only [φ, Prod.mk.injEq] at hpq
    exact Prod.ext (ha.1 hpq.2) (ha.1 hpq.1)
  have heq : C.image φ = C :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  have hmem : (a y, a x) ∈ C.image φ := by
    rw [heq]
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hmem
  simp only [φ, Prod.mk.injEq] at hpe
  have h1 : p.2 = y := ha.1 hpe.1
  have h2 : p.1 = x := ha.1 hpe.2
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [← h1, ← h2]
  exact hp

theorem OMA.solution : type_of% @OMA.S_mo_40994.main := by
  intro P _ _ a ha hanti
  have hlow : ∀ I : LowerSet P, IsLowerSet (a '' (I : Set P))ᶜ := by
    intro I z y hyz hz hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨w, rfl⟩ := ha.2 z
    apply hz
    exact ⟨w, I.lower (OMA.reflect40994 a ha hanti w x hyz) hx, rfl⟩
  let f : LowerSet P → LowerSet P := fun I => ⟨(a '' (I : Set P))ᶜ, hlow I⟩
  refine ⟨f, fun I => rfl, ⟨?_, ?_⟩, ?_⟩
  · intro I J hIJ
    have h : (a '' (I : Set P))ᶜ = (a '' (J : Set P))ᶜ := congrArg (fun L : LowerSet P => (L : Set P)) hIJ
    have h' : a '' (I : Set P) = a '' (J : Set P) := compl_injective h
    exact SetLike.coe_injective (Set.image_injective.mpr ha.1 h')
  · intro L
    have hI : IsLowerSet (a ⁻¹' (L : Set P)ᶜ) := by
      intro x' x hxx' hx hx'
      exact hx (L.lower (hanti hxx') hx')
    refine ⟨⟨a ⁻¹' (L : Set P)ᶜ, hI⟩, ?_⟩
    apply SetLike.coe_injective
    show (a '' (a ⁻¹' (L : Set P)ᶜ))ᶜ = (L : Set P)
    rw [Set.image_preimage_eq _ ha.2, compl_compl]
  · intro I J hIJ
    show (a '' (J : Set P))ᶜ ⊆ (a '' (I : Set P))ᶜ
    exact Set.compl_subset_compl.mpr (Set.image_mono hIJ)
