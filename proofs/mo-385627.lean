import OMAStatements.S_mo_385627
import Mathlib
open TopologicalSpace OMA.S_mo_385627
namespace Counter385627
abbrev L := Closeds ℝ
def F : PSh ℝ L := ⟨fun U => (OrderDual.ofDual U).compl, fun _ _ h => Set.compl_subset_compl.mpr h⟩
def G : PSh ℝ L := ⊤
lemma hF : Sheaf F := by
  intro S
  apply le_antisymm
  · apply le_iInf
    intro U
    exact F.monotone (show U.val ≤ sSup S from le_sSup U.property)
  · intro x hx hmem
    change x ∈ (sSup S : Opens ℝ) at hmem
    obtain ⟨U,hU,hxU⟩ := Opens.mem_sSup.mp hmem
    exact (show x ∈ F (OrderDual.toDual U) from (iInf_le (fun V : S => F (OrderDual.toDual V.val)) ⟨U,hU⟩) hx) hxU
lemma hG : Sheaf G := by intro S; simp [G]
lemma stalkF (x : ℝ) : stalks F x = ⊤ := by
  apply top_unique
  let K := stalks F x
  have hs : ({x}ᶜ : Set ℝ) ⊆ (K : Set ℝ) := by
    intro y hy
    let U : Opens ℝ := ⟨{y}ᶜ, isClosed_singleton.isOpen_compl⟩
    have hx : x ∈ U := by simpa [U, ne_comm] using hy
    apply (le_iSup (fun V : {V : Opens ℝ // x ∈ V} => F (OrderDual.toDual V.val)) ⟨U,hx⟩ : _ ≤ K)
    change y ∈ (({y} : Set ℝ)ᶜ)ᶜ
    simp
  have hc := closure_minimal hs K.isClosed
  rw [closure_compl, interior_singleton, Set.compl_empty] at hc
  exact hc
lemma stalkG (x : ℝ) : stalks G x = ⊤ := by
  apply top_unique
  exact le_iSup (fun V : {V : Opens ℝ // x ∈ V} => G (OrderDual.toDual V.val)) ⟨⊤, trivial⟩
end Counter385627
open Counter385627
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385627.main) := by
  intro H
  obtain ⟨R,h⟩ := H ℝ L
  have eqs : stalks F = stalks G := funext fun x => (stalkF x).trans (stalkG x).symm
  have hle := (h F).2.2 F hF le_rfl
  rw [eqs] at hle
  have bad := ((h G).2.1.trans hle) (OrderDual.toDual (⊤ : Opens ℝ))
  exact (bad (show (0:ℝ) ∈ G (OrderDual.toDual (⊤ : Opens ℝ)) from trivial)) trivial
