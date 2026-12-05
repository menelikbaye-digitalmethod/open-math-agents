import OMAStatements.S_mo_219608
import Mathlib

open OMA.S_mo_219608

namespace OMA.P_mo_219608

variable {K : Type} [Field K] [DecidableEq K] {ℓ : ℕ}

def e (i : Fin ℓ) : Fin ℓ → K := Pi.single i 1

def V : Finset (Fin ℓ → K) := insert (fun _ => 1) (Finset.univ.image (e (K := K)))

theorem e_inj : Function.Injective (e (K := K) (ℓ := ℓ)) := by
  intro i j h
  have := congrFun h i
  simp only [e, Pi.single_eq_same] at this
  by_contra hij
  rw [Pi.single_eq_of_ne hij] at this
  exact one_ne_zero this

theorem ones_notMem (h2 : 2 ≤ ℓ) : (fun _ => (1 : K)) ∉ Finset.univ.image (e (K := K) (ℓ := ℓ)) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro i h
  have hj : ∃ j : Fin ℓ, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at hi; simp at hi⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by rw [← h'] at hi; simp at hi⟩
  obtain ⟨j, hj⟩ := hj
  have := congrFun h j
  simp only [e, Pi.single_eq_of_ne hj] at this
  exact zero_ne_one this

theorem card_V (h2 : 2 ≤ ℓ) : (V (K := K) (ℓ := ℓ)).card = ℓ + 1 := by
  unfold V
  rw [Finset.card_insert_of_notMem (ones_notMem h2), Finset.card_image_of_injective _ e_inj,
    Finset.card_univ, Fintype.card_fin]

theorem ek_eq (k : Fin ℓ) :
    e k = (fun _ => (1 : K)) - ∑ i ∈ Finset.univ.erase k, e (K := K) i := by
  funext j
  simp only [Pi.sub_apply, Finset.sum_apply, e, Pi.single_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [Finset.sum_eq_zero (fun i hi => if_neg (fun h => (Finset.ne_of_mem_erase hi) h.symm))]
    simp
  · rw [Finset.sum_ite_eq (Finset.univ.erase k) j (fun _ => (1 : K)), if_pos
      (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ _⟩), if_neg hjk]
    simp

theorem span_top (h2 : 2 ≤ ℓ) (S : Finset (Fin ℓ → K)) (hS : S ⊆ V) (hc : S.card = ℓ) :
    ⊤ ≤ Submodule.span K (Set.range (fun v : S => (v : Fin ℓ → K))) := by
  have hR : Set.range (fun v : S => (v : Fin ℓ → K)) = (S : Set (Fin ℓ → K)) := by
    ext x; simp
  rw [hR]
  have hek : ∀ k : Fin ℓ, e k ∈ Submodule.span K (S : Set (Fin ℓ → K)) := by
    intro k
    by_cases hk : e k ∈ S
    · exact Submodule.subset_span hk
    · have hsub : S ⊆ (V (K := K)).erase (e k) := fun x hx =>
        Finset.mem_erase.2 ⟨fun h => hk (h ▸ hx), hS hx⟩
      have hcard : ((V (K := K)).erase (e k)).card ≤ S.card := by
        rw [Finset.card_erase_of_mem, card_V h2, hc]
        · omega
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hmem : ∀ x ∈ (V (K := K)).erase (e k), x ∈ Submodule.span K (S : Set (Fin ℓ → K)) :=
        fun x hx => Submodule.subset_span (by rw [heq]; exact hx)
      rw [ek_eq k]
      apply Submodule.sub_mem
      · apply hmem
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_insert_self _ _⟩
        intro h
        apply ones_notMem (K := K) h2
        rw [h]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      · apply Submodule.sum_mem
        intro i hi
        apply hmem
        refine Finset.mem_erase.2 ⟨fun h => Finset.ne_of_mem_erase hi (e_inj h), ?_⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hspan : Submodule.span K (Set.range (e (K := K) (ℓ := ℓ))) = ⊤ := by
    have := (Pi.basisFun K (Fin ℓ)).span_eq
    convert this using 2
    ext x; simp [e]
  rw [← hspan]
  apply Submodule.span_le.2
  rintro _ ⟨k, rfl⟩
  exact hek k

end OMA.P_mo_219608

open OMA.P_mo_219608 in
theorem OMA.solution : type_of% @OMA.S_mo_219608.main := by
  intro σ ℓ _ h2
  classical
  refine ⟨V, by rw [card_V h2]; omega, fun S hS hc => ?_⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (span_top h2 S hS hc)
  rw [Module.finrank_fin_fun, Fintype.card_coe, hc]
