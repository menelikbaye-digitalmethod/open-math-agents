import OMAStatements.S_mo_208927
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.Filter.Ultrafilter.Basic

private lemma exists_mem_hyperfilter {G : Type} [Finite G] (x : ℕ → G) :
    ∃ g : G, ∀ᶠ i in Filter.hyperfilter ℕ, x i = g := by
  have h : ∀ᶠ i in Filter.hyperfilter ℕ, ∃ g : G, x i = g :=
    Filter.Eventually.of_forall fun i => ⟨x i, rfl⟩
  exact Ultrafilter.eventually_exists_iff.mp h

private lemma eq_of_eventually_eq_hyperfilter {G : Type} {x : ℕ → G} {g₁ g₂ : G}
    (h₁ : ∀ᶠ i in Filter.hyperfilter ℕ, x i = g₁)
    (h₂ : ∀ᶠ i in Filter.hyperfilter ℕ, x i = g₂) : g₁ = g₂ := by
  have h : ∀ᶠ i in (Filter.hyperfilter ℕ : Filter ℕ), g₁ = g₂ := by
    filter_upwards [h₁, h₂] with i hi₁ hi₂
    exact hi₁.symm.trans hi₂
  exact h.exists.choose_spec

private noncomputable def ultralimHom (G : Type) [Group G] [Finite G] : (ℕ → G) →* G where
  toFun x := Classical.choose (exists_mem_hyperfilter x)
  map_one' := by
    apply eq_of_eventually_eq_hyperfilter (Classical.choose_spec (exists_mem_hyperfilter (1 : ℕ → G)))
    exact Filter.Eventually.of_forall fun _ => rfl
  map_mul' x y := by
    apply eq_of_eventually_eq_hyperfilter (Classical.choose_spec (exists_mem_hyperfilter (x * y)))
    have hx := Classical.choose_spec (exists_mem_hyperfilter x)
    have hy := Classical.choose_spec (exists_mem_hyperfilter y)
    filter_upwards [hx, hy] with i hxi hyi
    simp [hxi, hyi]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208927.main) := by
  intro hmain
  have hcard : 5 ≤ Nat.card (Fin 5) := by simp
  have hperf : commutator (alternatingGroup (Fin 5)) = ⊤ :=
    commutator_alternatingGroup_eq_top hcard
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup hcard
  have ⟨g, hg⟩ : ∃ g : alternatingGroup (Fin 5), g ≠ 1 := exists_ne 1
  let φ := ultralimHom (alternatingGroup (Fin 5))
  obtain ⟨s, hs⟩ := hmain (alternatingGroup (Fin 5)) hperf φ.ker (Subgroup.finiteIndex_ker φ)
  let x : ℕ → alternatingGroup (Fin 5) := fun i => if i ∈ s then 1 else g
  have hx_s : ∀ i ∈ s, x i = 1 := fun i hi => if_pos hi
  have hx_ker : x ∈ φ.ker := hs x hx_s
  have hx_ev : ∀ᶠ i in Filter.hyperfilter ℕ, x i = g := by
    have hcompl : (s : Set ℕ)ᶜ ∈ Filter.hyperfilter ℕ :=
      s.finite_toSet.compl_mem_hyperfilter
    filter_upwards [hcompl] with i hi
    exact if_neg hi
  have hφx : φ x = g :=
    eq_of_eventually_eq_hyperfilter (Classical.choose_spec (exists_mem_hyperfilter x)) hx_ev
  rw [MonoidHom.mem_ker, hφx] at hx_ker
  exact hg hx_ker
