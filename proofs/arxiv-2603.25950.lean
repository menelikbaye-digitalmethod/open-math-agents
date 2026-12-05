import OMAStatements.S_arxiv_2603_25950
import Mathlib

-- Lemma 3.3, Propositions 6.1 and 6.2 of arXiv:2603.25950.
-- Star span: a star vector is the unit vector at its centre plus the unit vectors at the
-- children, which are larger ordinals; downward induction in the finite window gives every unit
-- vector. Fixed point: the p-group fixed point congruence. Dyadic quotient: the fibres of
-- v -> pi (v + q0) are the cosets of a subgroup W, so the number of classes is the index of W.

namespace OMA.Proof_arxiv_2603_25950

open OMA.S_arxiv_2603_25950

theorem star_span (ρ : Ordinal.{0} → Ordinal.{0}) (K : Finset Ordinal.{0})
    (h : ∀ ξ ∈ K, ξ ≠ 0 → ρ ξ < ξ ∧ ρ ξ ∈ K) :
    Submodule.span (ZMod 2) (Set.range (starVec ρ K)) = ⊤ := by
  classical
  have key : ∀ ξ : K, starVec ρ K ξ = Pi.single ξ 1 +
      ∑ η ∈ Finset.univ.filter (fun η : K => (η : Ordinal.{0}) ≠ 0 ∧ ρ η = ξ),
        Pi.single η 1 := by
    intro ξ
    funext ζ
    have hnot : ζ = ξ → ¬ ((ζ : Ordinal.{0}) ≠ 0 ∧ ρ ζ = ξ) := by
      rintro rfl ⟨h0, h1⟩
      have := (h ζ.1 ζ.2 h0).1
      rw [h1] at this
      exact lt_irrefl _ this
    simp only [starVec, Pi.add_apply, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : ζ = ξ
    · have := hnot h1
      simp [h1] at this ⊢
      intro h0 h2
      exact absurd h2 (this h0)
    · by_cases h2 : ((ζ : Ordinal.{0}) ≠ 0 ∧ ρ ζ = ξ)
      · simp [h1, h2]
      · simp [h1, h2]
  have single_mem : ∀ ξ : K,
      (Pi.single ξ 1 : K → ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range (starVec ρ K)) := by
    intro ξ
    induction ξ using WellFoundedGT.induction with
    | ind ξ ih =>
      have hs : starVec ρ K ξ ∈ Submodule.span (ZMod 2) (Set.range (starVec ρ K)) :=
        Submodule.subset_span ⟨ξ, rfl⟩
      have hsum : (∑ η ∈ Finset.univ.filter (fun η : K => (η : Ordinal.{0}) ≠ 0 ∧ ρ η = ξ),
          (Pi.single η 1 : K → ZMod 2)) ∈
          Submodule.span (ZMod 2) (Set.range (starVec ρ K)) := by
        refine Submodule.sum_mem _ ?_
        intro η hη
        rw [Finset.mem_filter] at hη
        refine ih η ?_
        have := (h η.1 η.2 hη.2.1).1
        rw [hη.2.2] at this
        exact this
      have := Submodule.sub_mem _ hs hsum
      rw [key ξ, add_sub_cancel_right] at this
      exact this
  rw [Submodule.eq_top_iff']
  intro f
  have hf : f = ∑ i, f i • (Pi.single i 1 : K → ZMod 2) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (single_mem i))

theorem fixed_pt (G : Type*) [Group G] [Finite G] (S : Type*) [MulAction G S] [Finite S]
    (hG : IsPGroup 2 G) (hS : Odd (Nat.card S)) : ∃ s : S, ∀ g : G, g • s = s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnd : ¬ 2 ∣ Nat.card S := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hS
  obtain ⟨s, hs⟩ := hG.nonempty_fixed_point_of_prime_not_dvd_card S hnd
  exact ⟨s, fun g => hs g⟩

theorem dyadic (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (Q : Type*) [AddTorsor V Q] (X : Type*) (π : Q → X)
    (hsurj : Function.Surjective π)
    (hinv : ∀ (q q' : Q) (v : V), π q = π q' → π (v +ᵥ q) = π (v +ᵥ q')) :
    ∃ k : ℕ, Nat.card X = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨q0⟩ := (inferInstance : Nonempty Q)
  let W : AddSubgroup V :=
    { carrier := {v | π (v +ᵥ q0) = π q0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change π (a +ᵥ q0) = π q0 at ha; change π (b +ᵥ q0) = π q0 at hb; change π ((a + b) +ᵥ q0) = π q0
        have := hinv _ _ a hb
        rw [vadd_vadd] at this
        rw [this, ha]
      neg_mem' := by
        intro a ha
        change π (a +ᵥ q0) = π q0 at ha; change π (-a +ᵥ q0) = π q0
        have := hinv _ _ (-a) ha
        rw [vadd_vadd, neg_add_cancel, zero_vadd] at this
        exact this.symm }
  have hrel : ∀ a b : V, π (a +ᵥ q0) = π (b +ᵥ q0) ↔ -a + b ∈ W := by
    intro a b
    constructor
    · intro hab
      have := hinv _ _ (-a) hab
      rw [vadd_vadd, vadd_vadd, neg_add_cancel, zero_vadd] at this
      exact this.symm
    · intro hab
      have : π ((-a + b) +ᵥ q0) = π q0 := hab
      have := hinv _ _ a this
      rw [vadd_vadd, add_neg_cancel_left] at this
      exact this.symm
  let F : V ⧸ W → X := fun x => Quotient.liftOn' x (fun v => π (v +ᵥ q0))
    (fun a b hab => (hrel a b).2 (QuotientAddGroup.leftRel_apply.1 hab))
  have hbij : Function.Bijective F := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn' with
      | h a =>
        induction y using Quotient.inductionOn' with
        | h b =>
          intro hab
          exact Quotient.sound' (QuotientAddGroup.leftRel_apply.2 ((hrel a b).1 hab))
    · intro x
      obtain ⟨q, rfl⟩ := hsurj x
      refine ⟨Quotient.mk'' (q -ᵥ q0), ?_⟩
      show π ((q -ᵥ q0) +ᵥ q0) = π q
      rw [vsub_vadd]
  have hcard : Nat.card X = W.index := by
    rw [AddSubgroup.index, Nat.card_congr (Equiv.ofBijective F hbij)]
  have hdvd : W.index ∣ Nat.card V := W.index_dvd_card
  have hV : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)]
    simp
  rw [hV] at hdvd
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  exact ⟨m, hcard.trans hm⟩

end OMA.Proof_arxiv_2603_25950

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_25950.main :=
  ⟨OMA.Proof_arxiv_2603_25950.star_span, OMA.Proof_arxiv_2603_25950.fixed_pt,
    OMA.Proof_arxiv_2603_25950.dyadic⟩
