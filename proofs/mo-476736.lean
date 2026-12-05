import OMAStatements.S_mo_476736
import Mathlib

/-!
k = n: the only n-dimensional subspace is V; n vectors spanning V are linearly independent, hence
distinct, so a spanning set has at least n elements, and the standard basis has exactly n.
k = 1: the 1-dimensional subspaces are the points of the projective space P(V). A 1-spanning set
contains, for each point x, a vector spanning x, and distinct points need distinct vectors, so
it has at least |P(V)| elements; the set of chosen representatives of all points is 1-spanning
with |P(V)| elements. Finally |P(V)| = (|V| - 1)/(|K| - 1) = (p^n - 1)/(p - 1).
-/

namespace OMA.Q476736

open OMA.S_mo_476736

theorem part_n (n p : ℕ) [Fact p.Prime] : C n p n = n := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨Finset.univ.image (fun i : Fin n => (Pi.single i 1 : Fin n → ZMod p)), ?_, ?_⟩
    · intro W hW
      have hW' : W = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [hW, Module.finrank_fin_fun]
      refine ⟨fun i => Pi.single i 1, fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      rw [hW']
      rw [show (fun i : Fin n => (Pi.single i 1 : Fin n → ZMod p)) =
          ⇑(Pi.basisFun (ZMod p) (Fin n)) by funext i; simp]
      exact (Pi.basisFun (ZMod p) (Fin n)).span_eq
    · rw [Finset.card_image_of_injective]
      · simp
      · intro i j h
        by_contra hne
        have := congrFun h i
        simp [Pi.single_apply, hne] at this
  · apply le_csInf
    · refine ⟨_, Finset.univ, ?_, rfl⟩
      intro W hW
      have hW' : W = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [hW, Module.finrank_fin_fun]
      refine ⟨fun i => Pi.single i 1, fun i => Finset.mem_univ _, ?_⟩
      rw [hW']
      rw [show (fun i : Fin n => (Pi.single i 1 : Fin n → ZMod p)) =
          ⇑(Pi.basisFun (ZMod p) (Fin n)) by funext i; simp]
      exact (Pi.basisFun (ZMod p) (Fin n)).span_eq
    · rintro c ⟨S, hS, rfl⟩
      obtain ⟨v, hvS, hv⟩ := hS ⊤ (by rw [finrank_top, Module.finrank_fin_fun])
      have hli : LinearIndependent (ZMod p) v :=
        linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hv])
          (by rw [Fintype.card_fin, Module.finrank_fin_fun])
      have hinj := hli.injective
      calc n = (Finset.univ.image v).card := by
              rw [Finset.card_image_of_injective _ hinj]; simp
        _ ≤ S.card := by
              apply Finset.card_le_card
              intro x hx
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact hvS i

theorem part_1 (n p : ℕ) [Fact p.Prime] :
    C n p 1 = Nat.card (Projectivization (ZMod p) (Fin n → ZMod p)) := by
  classical
  have : Fintype (Projectivization (ZMod p) (Fin n → ZMod p)) := Fintype.ofFinite _
  have span_rep : ∀ x : Projectivization (ZMod p) (Fin n → ZMod p),
      Submodule.span (ZMod p) (Set.range (fun _ : Fin 1 => x.rep)) = x.submodule := by
    intro x
    rw [Projectivization.submodule_eq, Set.range_const]
  have hS1 : KSpanning n p 1
      (Finset.univ.image (fun x : Projectivization (ZMod p) (Fin n → ZMod p) => x.rep)) := by
    intro W hW
    refine ⟨fun _ => (Projectivization.mk'' W hW).rep,
      fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [span_rep, Projectivization.submodule_mk'']
  have hc1 : (Finset.univ.image (fun x : Projectivization (ZMod p) (Fin n → ZMod p) => x.rep)).card =
      Nat.card (Projectivization (ZMod p) (Fin n → ZMod p)) := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Nat.card_eq_fintype_card]
    intro x y h
    apply Projectivization.submodule_injective
    have h' : x.rep = y.rep := h
    rw [Projectivization.submodule_eq, Projectivization.submodule_eq, h']
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, hS1, hc1⟩
  · apply le_csInf
    · exact ⟨_, _, hS1, rfl⟩
    · rintro c ⟨S, hS, rfl⟩
      have hex : ∀ x : Projectivization (ZMod p) (Fin n → ZMod p), ∃ w ∈ S,
          Submodule.span (ZMod p) {w} = x.submodule := by
        intro x
        obtain ⟨v, hvS, hv⟩ := hS x.submodule (Projectivization.finrank_submodule x)
        refine ⟨v 0, hvS 0, ?_⟩
        rw [← hv]
        congr 1
        ext y
        simp [Fin.forall_fin_one, eq_comm]
      choose φ hφS hφ using hex
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      apply Finset.card_le_card_of_injOn φ
      · intro x _
        exact hφS x
      · intro x _ y _ h
        apply Projectivization.submodule_injective
        rw [← hφ x, ← hφ y, h]

end OMA.Q476736

theorem OMA.solution : type_of% @OMA.S_mo_476736.main := by
  intro n p hp hn
  have := Fact.mk hp
  refine ⟨?_, OMA.Q476736.part_n n p⟩
  rw [OMA.Q476736.part_1, Projectivization.card'']
  simp [Nat.card_fun, Nat.card_zmod]
