import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R2.H1: hypothesis H1 of reduction
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R2
-- Credit: @cristian-frunze
--
-- Statement: if all but at most L endpoints h < 2N+1 carry at most L backward three-term progressions
-- (h-3d, h-2d, h-d) of A in each parity class of the 3-adic valuation of d, then
-- card A ^ 3 <= 64 (1 + 8L) N r_3(N)^2.
--
-- Proof. The reduction file proves this bound from the one-colour alteration estimate
-- card A ^ 3 <= 64 r_3(N)^2 (card A + card E), E any set containing the three-term progressions of A
-- (its theorem cubic_of_fiber_bound, which takes that estimate as a hypothesis). This file supplies the estimate:
-- sample subsets of size 3 r_3(N), delete one point from every progression inside the sample, and count. The
-- sampling theorem and the passage to r_3 are copied from a merged reduction file, as said in the comment below;
-- nothing else is new here.

namespace E142Alt

-- The first three theorems (choose_three_factor, triple_alteration, card_no_triple) are copied from the merged
-- reduction file reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.lean (namespace Cross142),
-- written by connoranderson. The fourth, alteration_one, is the one-colour case of the theorem alteration of the
-- same file, with the colour classes removed from its proof.

theorem choose_three_factor (b : ℕ) :
    6 * b.choose 3 = b * (b - 1) * (b - 2) := by
  simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using (Nat.descFactorial_eq_factorial_mul_choose b 3).symm

/-- A triple system with independence bound A and E indexed edges has b³ ≤ 64 A² (b+E).
The local hypothesis describes the deletion of one vertex from each retained edge. -/
theorem triple_alteration {α ι : Type*} [DecidableEq α]
    (B : Finset α) (G : Finset ι) (edge : ι → Finset α) (A : ℕ)
    (hsub : ∀ e ∈ G, edge e ⊆ B) (hcard : ∀ e ∈ G, (edge e).card = 3)
    (hremove : ∀ S ⊆ B, S.card ≤ A + (G.filter (fun e => edge e ⊆ S)).card) :
    B.card ^ 3 ≤ 64 * A ^ 2 * (B.card + G.card) := by
  classical
  by_cases hsmall : B.card ≤ 4 * A
  · have h := Nat.mul_le_mul_left B.card (Nat.pow_le_pow_left hsmall 2)
    nlinarith
  have ha : 0 < A := by
    by_contra! h
    have hz : A = 0 := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have hempty : G.filter (fun e => edge e ⊆ {v}) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heg, hs⟩ := Finset.mem_filter.mp he
      have hle := Finset.card_le_card hs
      simp [hcard e heg] at hle
    have hbad := hremove {v} (Finset.singleton_subset_iff.mpr hv)
    rw [hempty, hz] at hbad
    simp at hbad
  let t := 3 * A
  have ht : 3 ≤ t := by dsimp [t]; omega
  have htb : t ≤ B.card := by dsimp [t]; omega
  have hdouble :
      ∑ S ∈ B.powersetCard t, (G.filter (fun e => edge e ⊆ S)).card =
      ∑ e ∈ G, ((B.powersetCard t).filter (fun S => edge e ⊆ S)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hmass : 2 * A * B.card.choose t ≤ G.card * (B.card - 3).choose (t - 3) := by
    calc
      _ = ∑ _S ∈ B.powersetCard t, 2 * A := by simp [Nat.mul_comm]
      _ ≤ ∑ S ∈ B.powersetCard t, (G.filter (fun e => edge e ⊆ S)).card := by
        apply Finset.sum_le_sum
        intro S hS
        obtain ⟨hs, hsize⟩ := Finset.mem_powersetCard.mp hS
        have hu := hremove S hs
        dsimp [t] at hsize
        omega
      _ = _ := by
        rw [hdouble]
        apply Finset.sum_const_nat
        intro e he
        rw [Finset.card_filter_powersetCard_subset _ _ _ (hsub e he) (by simpa [hcard e he] using ht)]
        rw [hcard e he]
  have htriple : 2 * A * B.card.choose 3 ≤ G.card * t.choose 3 := by
    refine Nat.le_of_mul_le_mul_right (c := (B.card - 3).choose (t-3)) ?_
      (Nat.choose_pos (by omega))
    calc
      _ = 2*A*(B.card.choose t * t.choose 3) := by rw [Nat.choose_mul ht]; ring
      _ ≤ _ := by
        have hi := Nat.mul_le_mul_right (t.choose 3) hmass
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hi
  have hfall : 2*A*(B.card*(B.card-1)*(B.card-2)) ≤ G.card*t^3 := by
    calc
      _ = 6*(2*A*B.card.choose 3) := by rw [←choose_three_factor]; ring
      _ ≤ 6*(G.card*t.choose 3) := Nat.mul_le_mul_left _ htriple
      _ = G.card*(t*(t-1)*(t-2)) := by rw [←choose_three_factor]; ring
      _ ≤ G.card*t^3 := by
        apply Nat.mul_le_mul_left
        rw [pow_succ, pow_two]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
  have hscale : B.card^3 ≤ 4*(B.card*(B.card-1)*(B.card-2)) := by
    have h1 : B.card ≤ 2*(B.card-1) := by omega
    have h2 : B.card ≤ 2*(B.card-2) := by omega
    have hh := Nat.mul_le_mul_left B.card (Nat.mul_le_mul h1 h2)
    nlinarith
  have hbound : B.card^3 ≤ 54*A^2*G.card := by
    refine Nat.le_of_mul_le_mul_left (c := 2*A) ?_ (by omega)
    calc
      _ ≤ 2*A*(4*(B.card*(B.card-1)*(B.card-2))) := Nat.mul_le_mul_left _ hscale
      _ = 4*(2*A*(B.card*(B.card-1)*(B.card-2))) := by ring
      _ ≤ 4*(G.card*t^3) := Nat.mul_le_mul_left _ hfall
      _ = _ := by dsimp [t]; ring
  nlinarith


/-- The short passage through the defining supremum follows the native r₃ bridge
in the proof of Erdos142.erdos_142.variants.lower.R3.H1. -/
theorem card_no_triple {N : ℕ} (X : Finset ℕ) (hX : X ⊆ Finset.Icc 1 N)
    (hfree : ∀ a d : ℕ, 0 < d → a ∈ X → a+d ∈ X → a+2*d ∉ X) :
    X.card ≤ Erdos142.r 3 N := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro x ⟨s, hs, -, rfl⟩
    exact Finset.card_le_card hs
  refine ⟨X, hX, ?_, rfl⟩
  rintro s hs ⟨a, d, hsize, heq⟩
  exfalso
  have hin (j : ℕ) (hj : j < 3) : a + j*d ∈ s := by
    rw [heq]
    exact ⟨j, by exact_mod_cast hj, by simp [smul_eq_mul]⟩
  by_cases hd : d = 0
  · subst d
    have hone : s = {a} := by
      apply Set.Subset.antisymm
      · rw [heq]
        rintro z ⟨i, -, rfl⟩
        simp
      · simpa using hin 0 (by omega)
    rw [hone] at hsize
    norm_num at hsize
  apply hfree a d (by omega)
  · simpa using hs (hin 0 (by omega))
  · simpa using hs (hin 1 (by omega))
  · exact hs (hin 2 (by omega))

/-- One-colour alteration: if E contains every three-term progression of B then
card B ^ 3 is at most 64 r_3(N)^2 (card B + card E). -/
theorem alteration_one {N : ℕ} (B : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hB : B ⊆ Finset.Icc 1 N)
    (hcover : ∀ a d : ℕ, 0 < d → a ∈ B → a+d ∈ B → a+2*d ∈ B → (a,d) ∈ E) :
    B.card ^ 3 ≤ 64 * (Erdos142.r 3 N) ^ 2 * (B.card + E.card) := by
  classical
  let edge (e : ℕ × ℕ) : Finset ℕ := {e.1, e.1+e.2, e.1+2*e.2}
  let G := E.filter fun e => 0 < e.2 ∧ edge e ⊆ B
  have hsub (e) (he : e ∈ G) : edge e ⊆ B := (Finset.mem_filter.mp he).2.2
  have hcard (e) (he : e ∈ G) : (edge e).card = 3 := by
    have hd : 0 < e.2 := (Finset.mem_filter.mp he).2.1
    have h1 : e.1 ≠ e.1+e.2 := by omega
    have h2 : e.1 ≠ e.1+2*e.2 := by omega
    have h3 : e.1+e.2 ≠ e.1+2*e.2 := by omega
    dsimp [edge]
    rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert, Finset.mem_singleton] using not_or_intro h1 h2),
      Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using h3)]
    simp
  have hremove (S : Finset ℕ) (hS : S ⊆ B) :
      S.card ≤ Erdos142.r 3 N + (G.filter (fun e => edge e ⊆ S)).card := by
    let bad := G.filter fun e => edge e ⊆ S
    let T := S \ bad.image Prod.fst
    have hTS : T ⊆ S := Finset.sdiff_subset
    have hT : T.card ≤ Erdos142.r 3 N := by
      apply card_no_triple _ (hTS.trans (hS.trans hB))
      intro a d hd haT hbT hcT
      have hex : (a,d) ∈ E := hcover a d hd (hS (hTS haT)) (hS (hTS hbT)) (hS (hTS hcT))
      have hsEdge : edge (a,d) ⊆ S := by
        simpa only [edge, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          (And.intro (hTS haT) (And.intro (hTS hbT) (hTS hcT)))
      have hbad : (a,d) ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hex, hd, hsEdge.trans hS⟩, hsEdge⟩
      exact (Finset.mem_sdiff.mp haT).2 (Finset.mem_image.mpr ⟨(a,d), hbad, rfl⟩)
    exact (Finset.card_le_card_sdiff_add_card (s := S) (t := bad.image Prod.fst)).trans
      (Nat.add_le_add hT Finset.card_image_le)
  exact (triple_alteration B G edge _ hsub hcard hremove).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset _ _)) _))

end E142Alt

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R2.H1 := by
  intro N L A T hT pos hA cap
  exact OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R2.cubic_of_fiber_bound
    (fun N A E hA hcov => E142Alt.alteration_one A E hA hcov) A T hT pos hA cap
