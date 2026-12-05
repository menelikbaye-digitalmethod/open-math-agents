import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Max

/-!
# PZ2.64: no three disjoint blocks

The proof combines Fisher’s inequality, maximum point degrees, and the
unique ordered-point-pair count. The final arithmetic uses explicit positive
polynomial identities and concavity of a quadratic.
-/

namespace PZ64
open Finset

/-- The usual incidence-vector form of Fisher's inequality. -/
def FisherBound : Prop :=
  ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty) →
    K.card ≤ n

/-- Transport Fisher's inequality to an arbitrary specified finite support. -/
theorem fisher_on_support (fisher : FisherBound)
    {V : Type*} [DecidableEq V] (S : Finset V) (K : Finset (Finset V))
    (support : ∀ A ∈ K, A ⊆ S)
    (size : ∀ A ∈ K, 2 ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (meet : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty) :
    K.card ≤ S.card := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let phi : Finset V → Finset (Fin S.card) :=
    fun A => univ.filter (fun i => (e.symm i).val ∈ A)
  have card_phi (A : Finset V) (hA : A ⊆ S) : (phi A).card = A.card := by
    refine card_bij (fun i _ => (e.symm i).val) ?_ ?_ ?_
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i hi j hj he
      exact e.symm.injective (Subtype.ext he)
    · intro v hv
      refine ⟨e ⟨v, hA hv⟩, ?_, ?_⟩ <;> simp [phi, hv]
  have inter_phi (A B : Finset V) : phi (A ∩ B) = phi A ∩ phi B := by
    ext i
    simp [phi]
  have inj_phi : Set.InjOn phi (K : Set (Finset V)) := by
    intro A hA B hB he
    ext v
    constructor
    · intro hv
      have hi : e ⟨v, support A hA hv⟩ ∈ phi A := by simp [phi, hv]
      rw [he] at hi
      simpa [phi] using hi
    · intro hv
      have hi : e ⟨v, support B hB hv⟩ ∈ phi B := by simp [phi, hv]
      rw [← he] at hi
      simpa [phi] using hi
  have bound := fisher S.card (K.image phi) (by
      intro X hX
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      rw [card_phi A (support A hA)]
      exact size A hA) (by
      intro X hX Y hY hXY
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
      have hAB : A ≠ B := fun h => hXY (congrArg phi h)
      rw [← inter_phi, card_phi _ (inter_subset_left.trans (support A hA))]
      exact linear A hA B hB hAB) (by
      intro X hX Y hY hXY
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
      have hAB : A ≠ B := fun h => hXY (congrArg phi h)
      rw [← inter_phi, ← card_pos, card_phi _ (inter_subset_left.trans (support A hA))]
      exact card_pos.mpr (meet A hA B hB hAB))
  rwa [card_image_of_injOn inj_phi] at bound

end PZ64

namespace PZ64

open Finset
open scoped BigOperators

/-- Two common points determine a member of a linear family. -/
theorem block_eq_of_two_points {n : ℕ} {K : Finset (Finset (Fin n))}
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A B : Finset (Fin n)} (hA : A ∈ K) (hB : B ∈ K)
    {x y : Fin n} (hxy : x ≠ y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hxB : x ∈ B) (hyB : y ∈ B) : A = B := by
  by_contra hab
  have hsub : ({x, y} : Finset (Fin n)) ⊆ A ∩ B := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨hxA, hxB⟩
    · exact mem_inter.mpr ⟨hyA, hyB⟩
  have hcard := card_le_card hsub
  rw [card_pair hxy] at hcard
  have := linear A hA B hB hab
  omega

/-- A star meets a set avoiding its centre in at most one block per point. -/
theorem star_meeting_card_le {n : ℕ} {K : Finset (Finset (Fin n))}
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (x : Fin n) (B : Finset (Fin n)) (hxB : x ∉ B)
    (F : Finset (Finset (Fin n))) (hFK : F ⊆ K)
    (hxF : ∀ A ∈ F, x ∈ A) (hmeet : ∀ A ∈ F, (A ∩ B).Nonempty) :
    F.card ≤ B.card := by
  classical
  let f : Finset (Fin n) → Fin n := fun A =>
    if h : (A ∩ B).Nonempty then h.choose else x
  have hf (A : Finset (Fin n)) (hA : A ∈ F) : f A ∈ A ∩ B := by
    simp only [f, dif_pos (hmeet A hA)]
    exact (hmeet A hA).choose_spec
  apply card_le_card_of_injOn f
  · intro A hA
    exact (mem_inter.mp (hf A hA)).2
  · intro A hA C hC heq
    have ha := hf A hA
    have hc := hf C hC
    have hxy : x ≠ f A := fun h => hxB (h ▸ (mem_inter.mp ha).2)
    exact block_eq_of_two_points linear (hFK hA) (hFK hC) hxy
      (hxF A hA) (mem_inter.mp ha).1 (hxF C hC)
      (heq.symm ▸ (mem_inter.mp hc).1)

/-- If there is no disjoint triple, all blocks disjoint from a fixed nonempty block meet. -/
theorem disjoint_from_intersect {n : ℕ} {K : Finset (Finset (Fin n))}
    (tri : ¬ ∃ F ⊆ K, F.card = 3 ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
    {T A B : Finset (Fin n)} (hT : T ∈ K) (hTne : T.Nonempty)
    (hA : A ∈ K) (hB : B ∈ K) (hTA : Disjoint T A)
    (hTB : Disjoint T B) (hAB : A ≠ B) : (A ∩ B).Nonempty := by
  classical
  by_contra hnot
  have hdAB : Disjoint A B := disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp hnot)
  have hTAne : T ≠ A := by
    intro heq
    rw [← heq] at hTA
    obtain ⟨x, hx⟩ := hTne
    exact disjoint_left.mp hTA hx hx
  have hTBne : T ≠ B := by
    intro heq
    rw [← heq] at hTB
    obtain ⟨x, hx⟩ := hTne
    exact disjoint_left.mp hTB hx hx
  apply tri
  refine ⟨{T, A, B}, ?_, ?_, ?_⟩
  · intro C hC
    simp only [mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [hTAne, hTBne]), card_pair hAB]
  · intro C hC D hD hCD
    simp only [mem_insert, mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl
    · exact (hCD rfl).elim
    · exact hTA
    · exact hTB
    · exact hTA.symm
    · exact (hCD rfl).elim
    · exact hdAB
    · exact hTB.symm
    · exact hdAB.symm
    · exact (hCD rfl).elim


/-- The noncentral portions of a linear star are pairwise disjoint. -/
theorem star_sum_card_sub_le {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (x : Fin n) :
    ∑ A ∈ K.filter (fun A => x ∈ A), (A.card - 1) ≤ n - 1 := by
  classical
  let S := K.filter (fun A => x ∈ A)
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hab
    apply disjoint_left.mpr
    intro y hyA hyB
    obtain ⟨hyx, hyA⟩ := mem_erase.mp hyA
    obtain ⟨_, hyB⟩ := mem_erase.mp hyB
    obtain ⟨hAK, hxA⟩ := mem_filter.mp hA
    obtain ⟨hBK, hxB⟩ := mem_filter.mp hB
    exact hab (block_eq_of_two_points linear hAK hBK hyx.symm hxA hyA hxB hyB)
  have hsub : S.biUnion (fun A => A.erase x) ⊆ univ.erase x := by
    intro y hy
    obtain ⟨A, _, hyA⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hyA).1, mem_univ y⟩
  calc
    ∑ A ∈ S, (A.card - 1) = ∑ A ∈ S, (A.erase x).card := by
      apply sum_congr rfl
      intro A hA
      exact (card_erase_of_mem (mem_filter.mp hA).2).symm
    _ = (S.biUnion (fun A => A.erase x)).card := (card_biUnion hpw).symm
    _ ≤ (univ.erase x).card := card_le_card hsub
    _ = n - 1 := by simp

/-- Minimum block size bounds the degree of every point. -/
theorem star_card_mul_le {n r : ℕ} (K : Finset (Finset (Fin n)))
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (x : Fin n) :
    (K.filter (fun A => x ∈ A)).card * (r - 1) ≤ n - 1 := by
  classical
  calc
    (K.filter (fun A => x ∈ A)).card * (r - 1) =
        ∑ _A ∈ K.filter (fun A => x ∈ A), (r - 1) := by simp
    _ ≤ ∑ A ∈ K.filter (fun A => x ∈ A), (A.card - 1) := by
      apply sum_le_sum
      intro A hA
      exact Nat.sub_le_sub_right (size A (mem_filter.mp hA).1) 1
    _ ≤ n - 1 := star_sum_card_sub_le K linear x

/-- Blocks shorter than half a large star, and avoiding its centre, must meet each other. -/
theorem short_off_point_intersect {n k : ℕ} {K : Finset (Finset (Fin n))}
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ F ⊆ K, F.card = 3 ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
    (x : Fin n) (F : Finset (Finset (Fin n))) (hFK : F ⊆ K)
    (hxF : ∀ A ∈ F, x ∉ A) (hshort : ∀ A ∈ F, A.card ≤ k)
    (hlarge : 2 * k < (K.filter (fun A => x ∈ A)).card) :
    ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty := by
  classical
  intro A hA B hB hab
  by_contra hnot
  let S := K.filter (fun C => x ∈ C)
  let HA := S.filter (fun C => (C ∩ A).Nonempty)
  let HB := S.filter (fun C => (C ∩ B).Nonempty)
  have hcover : S ⊆ HA ∪ HB := by
    intro C hC
    by_contra hbad
    have hca : ¬ (C ∩ A).Nonempty := fun h =>
      hbad (mem_union_left _ (mem_filter.mpr ⟨hC, h⟩))
    have hcb : ¬ (C ∩ B).Nonempty := fun h =>
      hbad (mem_union_right _ (mem_filter.mpr ⟨hC, h⟩))
    have hCne : C.Nonempty := ⟨x, (mem_filter.mp hC).2⟩
    exact hnot (disjoint_from_intersect tri (mem_filter.mp hC).1 hCne
      (hFK hA) (hFK hB)
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hca))
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hcb)) hab)
  have hHA : HA.card ≤ k := by
    apply le_trans (star_meeting_card_le linear x A (hxF A hA) HA
      (fun C hC => (mem_filter.mp (mem_filter.mp hC).1).1)
      (fun C hC => (mem_filter.mp (mem_filter.mp hC).1).2)
      (fun C hC => (mem_filter.mp hC).2))
    exact hshort A hA
  have hHB : HB.card ≤ k := by
    apply le_trans (star_meeting_card_le linear x B (hxF B hB) HB
      (fun C hC => (mem_filter.mp (mem_filter.mp hC).1).1)
      (fun C hC => (mem_filter.mp (mem_filter.mp hC).1).2)
      (fun C hC => (mem_filter.mp hC).2))
    exact hshort B hB
  have hc := (card_le_card hcover).trans (card_union_le HA HB)
  change 2 * k < S.card at hlarge
  omega

/-- In a hypothetical family of size 2n+1, a smallest block forces a large point degree. -/
theorem minimum_block_degree_bound {n : ℕ}
    (fisher : ∀ (S : Finset (Fin n)) (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, A ⊆ S) →
      (∀ A ∈ F, 2 ≤ A.card) →
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) →
      F.card ≤ S.card)
    (r : ℕ) (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) (d : ℕ)
    (hr : 2 ≤ r) (hT : T ∈ K) (hTcard : T.card = r)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ F ⊆ K, F.card = 3 ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
    (hcard : K.card = 2 * n + 1)
    (degree_le : ∀ x : Fin n, (K.filter (fun A => x ∈ A)).card ≤ d) :
    n + 2 * r ≤ r * d := by
  classical
  have hTne : T.Nonempty := card_pos.mp (by omega)
  have hrn : r ≤ n := by
    have := card_le_univ T
    simpa [hTcard] using this
  let D := K.filter (fun A => Disjoint T A)
  have hDsub : D ⊆ K := filter_subset _ _
  have hDsupport : ∀ A ∈ D, A ⊆ univ \ T := by
    intro A hA y hy
    refine mem_sdiff.mpr ⟨mem_univ y, ?_⟩
    intro hyT
    exact disjoint_left.mp (mem_filter.mp hA).2 hyT hy
  have hDcard : D.card ≤ n - r := by
    have hf := fisher (univ \ T) D hDsupport
      (fun A hA => by have := size A (hDsub hA); omega)
      (fun A hA B hB hab => linear A (hDsub hA) B (hDsub hB) hab)
      (fun A hA B hB hab => disjoint_from_intersect tri hT hTne
        (hDsub hA) (hDsub hB) (mem_filter.mp hA).2 (mem_filter.mp hB).2 hab)
    simpa [card_sdiff_of_subset (subset_univ T), hTcard] using hf
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  have hpart : Hit.card + D.card + 1 = K.card := by
    have hD : D = (K.erase T).filter (fun A => ¬ (T ∩ A).Nonempty) := by
      ext A
      simp only [D, mem_filter, mem_erase]
      constructor
      · rintro ⟨hA, hd⟩
        refine ⟨⟨?_, hA⟩, ?_⟩
        · intro heq
          subst A
          obtain ⟨x, hx⟩ := hTne
          exact disjoint_left.mp hd hx hx
        · simpa only [not_nonempty_iff_eq_empty] using
            disjoint_iff_inter_eq_empty.mp hd
      · rintro ⟨⟨_, hA⟩, hne⟩
        exact ⟨hA, disjoint_iff_inter_eq_empty.mpr
          (not_nonempty_iff_eq_empty.mp hne)⟩
    rw [hD]
    have hp := card_filter_add_card_filter_not (s := K.erase T)
      (p := fun A => (T ∩ A).Nonempty)
    change ((K.erase T).filter _).card + _ + 1 = K.card
    rw [hp, card_erase_add_one hT]
  have hHitLower : n + r ≤ Hit.card := by omega
  let Star' (x : Fin n) := (K.erase T).filter (fun A => x ∈ A)
  have hcover : Hit ⊆ T.biUnion Star' := by
    intro A hA
    obtain ⟨hAK, x, hx⟩ := mem_filter.mp hA
    exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1,
      mem_filter.mpr ⟨hAK, (mem_inter.mp hx).2⟩⟩
  have hsmall : ∀ x ∈ T, (Star' x).card + 1 ≤ d := by
    intro x hx
    have hTx : T ∈ K.filter (fun A => x ∈ A) := mem_filter.mpr ⟨hT, hx⟩
    have heq : Star' x = (K.filter (fun A => x ∈ A)).erase T := by
      ext A
      simp [Star', and_assoc]
    rw [heq, card_erase_add_one hTx]
    exact degree_le x
  have hHitPlus : Hit.card + r ≤ r * d := calc
    Hit.card + r ≤ (∑ x ∈ T, (Star' x).card) + r :=
      Nat.add_le_add_right ((card_le_card hcover).trans card_biUnion_le) r
    _ = ∑ x ∈ T, ((Star' x).card + 1) := by
      rw [sum_add_distrib]
      simp [hTcard]
    _ ≤ ∑ _x ∈ T, d := sum_le_sum hsmall
    _ = r * d := by simp [hTcard]
  omega

end PZ64

namespace PZ64

open Finset
open scoped BigOperators

/-- An intersecting linear family of sets of size at most `k` is either a
point-star, or has at most `k * (k - 1) + 1` members. -/
theorem intersecting_card_le_max_degree_size {n : ℕ}
    (K F : Finset (Finset (Fin n))) (d k : ℕ)
    (hFK : F ⊆ K)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (degree : ∀ x : Fin n, (K.filter (fun A => x ∈ A)).card ≤ d)
    (size : ∀ A ∈ F, A.card ≤ k)
    (meet : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) :
    F.card ≤ max d (k * (k - 1) + 1) := by
  classical
  by_cases hF : F.Nonempty
  · by_cases common : ∃ x : Fin n, ∀ A ∈ F, x ∈ A
    · obtain ⟨x, hx⟩ := common
      apply le_trans _ (le_max_left _ _)
      exact (card_le_card (show F ⊆ K.filter (fun A => x ∈ A) from
        fun A hA => mem_filter.mpr ⟨hFK hA, hx A hA⟩)).trans (degree x)
    · have misses (x : Fin n) : ∃ B ∈ F, x ∉ B := by
        by_contra hn
        apply common
        refine ⟨x, ?_⟩
        intro B hB
        by_contra hxB
        exact hn ⟨B, hB, hxB⟩
      let Star (x : Fin n) := F.filter (fun A => x ∈ A)
      have star_le (x : Fin n) : (Star x).card ≤ k := by
        obtain ⟨B, hB, hxB⟩ := misses x
        apply (star_meeting_card_le linear x B hxB (Star x)
          (fun A hA => hFK (mem_filter.mp hA).1)
          (fun A hA => (mem_filter.mp hA).2) ?_).trans (size B hB)
        intro A hA
        apply meet A (mem_filter.mp hA).1 B hB
        intro heq
        exact hxB (heq ▸ (mem_filter.mp hA).2)
      obtain ⟨A, hA⟩ := hF
      let Star' (x : Fin n) := (F.erase A).filter (fun B => x ∈ B)
      have small (x : Fin n) (hx : x ∈ A) : (Star' x).card ≤ k - 1 := by
        have hAx : A ∈ Star x := mem_filter.mpr ⟨hA, hx⟩
        have heq : Star' x = (Star x).erase A := by
          ext B
          simp [Star', Star, and_assoc]
        rw [heq]
        have := card_erase_add_one hAx
        have := star_le x
        omega
      have cover : F.erase A ⊆ A.biUnion Star' := by
        intro B hB
        have hBA := mem_erase.mp hB
        obtain ⟨x, hx⟩ := meet A hA B hBA.2 (Ne.symm hBA.1)
        exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1,
          mem_filter.mpr ⟨hB, (mem_inter.mp hx).2⟩⟩
      have erase_le : (F.erase A).card ≤ k * (k - 1) := calc
        (F.erase A).card ≤ (A.biUnion Star').card := card_le_card cover
        _ ≤ ∑ x ∈ A, (Star' x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ A, (k - 1) := Finset.sum_le_sum small
        _ = A.card * (k - 1) := by simp
        _ ≤ k * (k - 1) := Nat.mul_le_mul_right _ (size A hA)
      have hc := card_erase_add_one hA
      apply le_trans _ (le_max_right _ _)
      omega
  · have hzero : F = ∅ := not_nonempty_iff_eq_empty.mp hF
    simp [hzero]

/-- The two complementary bounds for short blocks avoiding a point of high degree. -/
theorem short_off_point_card_bounds {n : ℕ}
    (fisher : ∀ (S : Finset (Fin n)) (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, A ⊆ S) →
      (∀ A ∈ F, 2 ≤ A.card) →
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) →
      F.card ≤ S.card)
    (K F : Finset (Finset (Fin n))) (d k : ℕ) (x : Fin n)
    (hFK : F ⊆ K)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ T ⊆ K, T.card = 3 ∧
      ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    (degree : ∀ y : Fin n, (K.filter (fun A => y ∈ A)).card ≤ d)
    (size : ∀ A ∈ F, 2 ≤ A.card)
    (avoid : ∀ A ∈ F, x ∉ A)
    (small : ∀ A ∈ F, A.card ≤ k)
    (big : 2 * k < (K.filter (fun A => x ∈ A)).card) :
    F.card ≤ n - 1 ∧ F.card ≤ max d (k * (k - 1) + 1) := by
  classical
  have meet := short_off_point_intersect linear tri x F hFK avoid small big
  constructor
  · have hf := fisher (univ.erase x) F (by
        intro A hA y hy
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        intro heq
        exact avoid A hA (heq ▸ hy))
      size (fun A hA B hB hne => linear A (hFK hA) B (hFK hB) hne) meet
    simpa using hf
  · exact intersecting_card_le_max_degree_size K F d k hFK linear degree small meet

/-- Ordered pairs of distinct points in different blocks of a linear family
are disjoint, giving the basic global pair budget. -/
theorem pair_budget {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∑ A ∈ K, A.card * (A.card - 1) ≤ n * (n - 1) := by
  classical
  have disj : (K : Set (Finset (Fin n))).PairwiseDisjoint Finset.offDiag := by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro xy hxyA hxyB
    obtain ⟨hxA, hyA, hxy⟩ := mem_offDiag.mp hxyA
    obtain ⟨hxB, hyB, _⟩ := mem_offDiag.mp hxyB
    exact hne (block_eq_of_two_points linear hA hB hxy hxA hyA hxB hyB)
  have sub : K.biUnion Finset.offDiag ⊆ (univ : Finset (Fin n)).offDiag := by
    intro xy hxy
    obtain ⟨A, _, hA⟩ := mem_biUnion.mp hxy
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp hA).2.2⟩
  have hc := card_le_card sub
  rw [card_biUnion disj] at hc
  simpa only [offDiag_card, card_univ, Fintype.card_fin,
    Nat.mul_sub_left_distrib, mul_one] using hc

theorem cast_pair_count (a : ℕ) :
    ((a * (a - 1) : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr ha)]
    simp

/-- The pair budget in integers, without truncated subtraction. -/
theorem pair_budget_int {n : ℕ} (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ∑ A ∈ K, (A.card : ℤ) * ((A.card : ℤ) - 1) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
  have hc : ((∑ A ∈ K, A.card * (A.card - 1) : ℕ) : ℤ) ≤
      ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast pair_budget K linear
  simpa only [Nat.cast_sum, cast_pair_count] using hc

/-- Charge the baseline pair cost to every block and the higher cost to
members of a specified subfamily. -/
theorem two_level_pair_budget {n : ℕ} (K H : Finset (Finset (Fin n)))
    (r h : ℕ) (hr : 1 ≤ r) (hrh : r ≤ h) (hHK : H ⊆ K)
    (size : ∀ A ∈ K, r ≤ A.card)
    (large : ∀ A ∈ H, h ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (K.card : ℤ) * (r : ℤ) * ((r : ℤ) - 1) +
      (H.card : ℤ) * ((h : ℤ) * ((h : ℤ) - 1) - (r : ℤ) * ((r : ℤ) - 1)) ≤
        (n : ℤ) * ((n : ℤ) - 1) := by
  classical
  let R : ℤ := (r : ℤ) * ((r : ℤ) - 1)
  let E : ℤ := (h : ℤ) * ((h : ℤ) - 1) - R
  have mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
      (a : ℤ) * ((a : ℤ) - 1) ≤ (b : ℤ) * ((b : ℤ) - 1) := by
    have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
    nlinarith [mul_nonneg (sub_nonneg.mpr hab')
      (show (0 : ℤ) ≤ (b : ℤ) + a - 1 by omega)]
  have pointwise (A : Finset (Fin n)) (hA : A ∈ K) :
      R + (if A ∈ H then E else 0) ≤ (A.card : ℤ) * ((A.card : ℤ) - 1) := by
    by_cases hAH : A ∈ H
    · simp only [if_pos hAH]
      have hh : 1 ≤ h := hr.trans hrh
      have := mono hh (large A hAH)
      dsimp [R, E]
      linarith
    · simp only [if_neg hAH, add_zero]
      exact mono hr (size A hA)
  have hsum := Finset.sum_le_sum pointwise
  have filter_eq : K.filter (fun A => A ∈ H) = H := by
    ext A
    simp only [mem_filter]
    exact ⟨fun hx => hx.2, fun hx => ⟨hHK hx, hx⟩⟩
  have count : ∑ A ∈ K, (if A ∈ H then E else 0) = (H.card : ℤ) * E := by
    rw [← Finset.sum_filter, filter_eq]
    simp
  rw [Finset.sum_add_distrib, count] at hsum
  have hsum' : (K.card : ℤ) * R + (H.card : ℤ) * E ≤
      ∑ A ∈ K, (A.card : ℤ) * ((A.card : ℤ) - 1) := by simpa using hsum
  have result := hsum'.trans (pair_budget_int K linear)
  dsimp [R, E] at result
  simpa only [mul_assoc] using result

end PZ64

namespace PZ2Arithmetic

def fisherGap (r d h n : ℤ) : ℤ :=
  (2*n+1)*r*(r-1) + (n+2-d)*(h*(h-1)-r*(r-1)) - n*(n-1)

def shortGap (r d h b n : ℤ) : ℤ :=
  (2*n+1)*r*(r-1) + (2*n+1-d-b)*(h*(h-1)-r*(r-1)) - n*(n-1)

private theorem quadratic_between (a b l u n : ℤ)
    (hln : l ≤ n) (hnu : n ≤ u)
    (hl : 0 < a + b*l - l*l) (hu : 0 < a + b*u - u*u) :
    0 < a + b*n - n*n := by
  by_cases hb : n+l ≤ b
  · have hp := mul_nonneg (sub_nonneg.mpr hln) (sub_nonneg.mpr hb)
    nlinarith only [hl, hp]
  · have ht : 0 ≤ n+u-b := by omega
    have hp := mul_nonneg (sub_nonneg.mpr hnu) ht
    nlinarith only [hu, hp]

private theorem fisherGap_between (r d h l u n : ℤ)
    (hln : l ≤ n) (hnu : n ≤ u)
    (hl : 0 < fisherGap r d h l) (hu : 0 < fisherGap r d h u) :
    0 < fisherGap r d h n := by
  let z := h*(h-1)-r*(r-1)
  let a := r*(r-1)+(2-d)*z
  let b := 2*r*(r-1)+z+1
  have ident (x : ℤ) : fisherGap r d h x = a+b*x-x*x := by
    dsimp [fisherGap, a, b, z]
    ring
  rw [ident] at hl hu ⊢
  exact quadratic_between a b l u n hln hnu hl hu

private theorem shortGap_between (r d h b l u n : ℤ)
    (hln : l ≤ n) (hnu : n ≤ u)
    (hl : 0 < shortGap r d h b l) (hu : 0 < shortGap r d h b u) :
    0 < shortGap r d h b n := by
  let z := h*(h-1)-r*(r-1)
  let a := r*(r-1)+(1-d-b)*z
  let c := 2*r*(r-1)+2*z+1
  have ident (x : ℤ) : shortGap r d h b x = a+c*x-x*x := by
    dsimp [shortGap, a, c, z]
    ring
  rw [ident] at hl hu ⊢
  exact quadratic_between a c l u n hln hnu hl hu

private theorem large_even (r a : ℤ) (hr : 3 ≤ r) (ha : 3 ≤ a) :
    0 < fisherGap r (2*r+1+2*a) (r+a+1) (r*((2*r+1+2*a)-2)-(2*a)) ∧
    0 < fisherGap r (2*r+1+2*a) (r+a+1) (r*((2*r+1+2*a)-2)) := by
  have hR : 0 ≤ r-3 := by omega
  have hA : 0 ≤ a-3 := by omega
  constructor
  ·
    have hp : (0 : ℤ) < 2*(a-3)^3*(r-3) + 2*(a-3)^3 + 2*(a-3)^2*(r-3)^2 + 29*(a-3)^2*(r-3) + 26*(a-3)^2 + 16*(a-3)*(r-3)^2 + 137*(a-3)*(r-3) + 116*(a-3) + 2*(r-3)^3 + 46*(r-3)^2 + 246*(r-3) + 204 := by positivity
    convert hp using 1
    dsimp [fisherGap]
    ring
  ·
    have hp : (0 : ℤ) < 2*(a-3)^3*(r-3) + 4*(a-3)^3 + 2*(a-3)^2*(r-3)^2 + 25*(a-3)^2*(r-3) + 38*(a-3)^2 + 12*(a-3)*(r-3)^2 + 93*(a-3)*(r-3) + 112*(a-3) + 2*(r-3)^3 + 34*(r-3)^2 + 150*(r-3) + 138 := by positivity
    convert hp using 1
    dsimp [fisherGap]
    ring

private theorem large_odd (r a : ℤ) (hr : 3 ≤ r) (ha : 3 ≤ a) :
    0 < fisherGap r (2*r+2+2*a) (r+a+1) (r*((2*r+2+2*a)-2)-(2*a+1)) ∧
    0 < fisherGap r (2*r+2+2*a) (r+a+1) (r*((2*r+2+2*a)-2)) := by
  have hR : 0 ≤ r-3 := by omega
  have hA : 0 ≤ a-3 := by omega
  constructor
  ·
    have hp : (0 : ℤ) < 2*(a-3)^3*(r-3) + 2*(a-3)^3 + 2*(a-3)^2*(r-3)^2 + 30*(a-3)^2*(r-3) + 27*(a-3)^2 + 14*(a-3)*(r-3)^2 + 136*(a-3)*(r-3) + 113*(a-3) + 25*(r-3)^2 + 197*(r-3) + 154 := by positivity
    convert hp using 1
    dsimp [fisherGap]
    ring
  ·
    have hp : (0 : ℤ) < 2*(a-3)^3*(r-3) + 4*(a-3)^3 + 2*(a-3)^2*(r-3)^2 + 26*(a-3)^2*(r-3) + 40*(a-3)^2 + 10*(a-3)*(r-3)^2 + 86*(a-3)*(r-3) + 102*(a-3) + 11*(r-3)^2 + 71*(r-3) + 42 := by positivity
    convert hp using 1
    dsimp [fisherGap]
    ring

private theorem small_0 (r : ℤ) (hr : 3 ≤ r) :
    0 < shortGap r (2*r+1) (r+1) (2*r+1) (r*((2*r+1)-2)-0) ∧
    0 < shortGap r (2*r+1) (r+1) (2*r+1) (r*((2*r+1)-2)) ∧
    0 < shortGap r (2*r+1) (r+1) (((r+1)-1)*((r+1)-2)+1) (r*((2*r+1)-2)-0) ∧
    0 < shortGap r (2*r+1) (r+1) (((r+1)-1)*((r+1)-2)+1) (r*((2*r+1)-2)) := by
  have hR : 0 ≤ r-3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have hp : (0 : ℤ) < 6*(r-3)^3 + 46*(r-3)^2 + 110*(r-3) + 78 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 6*(r-3)^3 + 46*(r-3)^2 + 110*(r-3) + 78 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 4*(r-3)^3 + 34*(r-3)^2 + 92*(r-3) + 78 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 4*(r-3)^3 + 34*(r-3)^2 + 92*(r-3) + 78 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring

private theorem small_1 (r : ℤ) (hr : 3 ≤ r) :
    0 < shortGap r (2*r+2) (r+1) (2*r+2) (r*((2*r+2)-2)-1) ∧
    0 < shortGap r (2*r+2) (r+1) (2*r+2) (r*((2*r+2)-2)) ∧
    0 < shortGap r (2*r+2) (r+1) (((r+1)-1)*((r+1)-2)+1) (r*((2*r+2)-2)-1) ∧
    0 < shortGap r (2*r+2) (r+1) (((r+1)-1)*((r+1)-2)+1) (r*((2*r+2)-2)) := by
  have hR : 0 ≤ r-3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have hp : (0 : ℤ) < 4*(r-3)^3 + 33*(r-3)^2 + 81*(r-3) + 52 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 4*(r-3)^3 + 31*(r-3)^2 + 71*(r-3) + 42 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 2*(r-3)^3 + 21*(r-3)^2 + 65*(r-3) + 58 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 2*(r-3)^3 + 19*(r-3)^2 + 55*(r-3) + 48 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring

private theorem small_2 (r : ℤ) (hr : 3 ≤ r) :
    0 < shortGap r (2*r+3) (r+2) (2*r+3) (r*((2*r+3)-2)-2) ∧
    0 < shortGap r (2*r+3) (r+2) (2*r+3) (r*((2*r+3)-2)) ∧
    0 < shortGap r (2*r+3) (r+2) (((r+2)-1)*((r+2)-2)+1) (r*((2*r+3)-2)-2) ∧
    0 < shortGap r (2*r+3) (r+2) (((r+2)-1)*((r+2)-2)+1) (r*((2*r+3)-2)) := by
  have hR : 0 ≤ r-3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have hp : (0 : ℤ) < 10*(r-3)^3 + 94*(r-3)^2 + 262*(r-3) + 186 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 10*(r-3)^3 + 90*(r-3)^2 + 246*(r-3) + 188 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 6*(r-3)^3 + 60*(r-3)^2 + 176*(r-3) + 130 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 6*(r-3)^3 + 56*(r-3)^2 + 160*(r-3) + 132 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring

private theorem small_3 (r : ℤ) (hr : 3 ≤ r) :
    0 < shortGap r (2*r+4) (r+2) (2*r+4) (r*((2*r+4)-2)-3) ∧
    0 < shortGap r (2*r+4) (r+2) (2*r+4) (r*((2*r+4)-2)) ∧
    0 < shortGap r (2*r+4) (r+2) (((r+2)-1)*((r+2)-2)+1) (r*((2*r+4)-2)-3) ∧
    0 < shortGap r (2*r+4) (r+2) (((r+2)-1)*((r+2)-2)+1) (r*((2*r+4)-2)) := by
  have hR : 0 ≤ r-3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have hp : (0 : ℤ) < 8*(r-3)^3 + 81*(r-3)^2 + 237*(r-3) + 160 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 8*(r-3)^3 + 75*(r-3)^2 + 207*(r-3) + 148 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 4*(r-3)^3 + 47*(r-3)^2 + 155*(r-3) + 118 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 4*(r-3)^3 + 41*(r-3)^2 + 125*(r-3) + 106 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring

private theorem small_4 (r : ℤ) (hr : 3 ≤ r) :
    0 < shortGap r (2*r+5) (r+3) (2*r+5) (r*((2*r+5)-2)-4) ∧
    0 < shortGap r (2*r+5) (r+3) (2*r+5) (r*((2*r+5)-2)) ∧
    0 < shortGap r (2*r+5) (r+3) (((r+3)-1)*((r+3)-2)+1) (r*((2*r+5)-2)-4) ∧
    0 < shortGap r (2*r+5) (r+3) (((r+3)-1)*((r+3)-2)+1) (r*((2*r+5)-2)) := by
  have hR : 0 ≤ r-3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have hp : (0 : ℤ) < 14*(r-3)^3 + 158*(r-3)^2 + 514*(r-3) + 376 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 14*(r-3)^3 + 150*(r-3)^2 + 482*(r-3) + 420 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 8*(r-3)^3 + 92*(r-3)^2 + 286*(r-3) + 136 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 8*(r-3)^3 + 84*(r-3)^2 + 254*(r-3) + 180 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring

private theorem small_5 (r : ℤ) (hr : 3 ≤ r) :
    0 < shortGap r (2*r+6) (r+3) (2*r+6) (r*((2*r+6)-2)-5) ∧
    0 < shortGap r (2*r+6) (r+3) (2*r+6) (r*((2*r+6)-2)) ∧
    0 < shortGap r (2*r+6) (r+3) (((r+3)-1)*((r+3)-2)+1) (r*((2*r+6)-2)-5) ∧
    0 < shortGap r (2*r+6) (r+3) (((r+3)-1)*((r+3)-2)+1) (r*((2*r+6)-2)) := by
  have hR : 0 ≤ r-3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have hp : (0 : ℤ) < 12*(r-3)^3 + 145*(r-3)^2 + 497*(r-3) + 354 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 12*(r-3)^3 + 135*(r-3)^2 + 447*(r-3) + 384 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 6*(r-3)^3 + 79*(r-3)^2 + 275*(r-3) + 138 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring
  ·
    have hp : (0 : ℤ) < 6*(r-3)^3 + 69*(r-3)^2 + 225*(r-3) + 168 := by positivity
    convert hp using 1
    dsimp [shortGap]
    ring


/-- The pair budget is incompatible with the two degree bounds. -/
theorem contradiction_int (r d n h : ℤ)
    (hr : 3 ≤ r)
    (hlo : d*(r-1)+1 ≤ n) (hhi : n ≤ r*(d-2))
    (hhlo : 2*h-1 ≤ d) (hhhi : d ≤ 2*h)
    (hF : (2*n+1)*r*(r-1)+(n+2-d)*(h*(h-1)-r*(r-1)) ≤ n*(n-1))
    (hS : (2*n+1)*r*(r-1)+
      (2*n+1-d-max d ((h-1)*(h-2)+1))*(h*(h-1)-r*(r-1)) ≤ n*(n-1)) : False := by
  have hF' : fisherGap r d h n ≤ 0 := by dsimp [fisherGap]; omega
  have hS' : shortGap r d h (max d ((h-1)*(h-2)+1)) n ≤ 0 := by
    dsimp [shortGap]; omega
  have hdmin : 2*r+1 ≤ d := by nlinarith only [hlo, hhi]
  let u : ℤ := d-2*r-1
  have huEq : u = d-2*r-1 := rfl
  have hu0 : 0 ≤ u := by omega
  have hlower : r*(d-2)-u ≤ n := by dsimp [u]; nlinarith only [hlo]
  by_cases hu6 : 6 ≤ u
  · let a : ℤ := h-r-1
    have haEq : a = h-r-1 := rfl
    have ha : 3 ≤ a := by omega
    have hha : h = r+a+1 := by omega
    have hcases : d = 2*r+1+2*a ∨ d = 2*r+2+2*a := by omega
    have endpoints : 0 < fisherGap r d h (r*(d-2)-u) ∧
        0 < fisherGap r d h (r*(d-2)) := by
      rcases hcases with hd | hd
      · have hua : u = 2*a := by omega
        rw [hd, hha, hua]
        exact large_even r a hr ha
      · have hua : u = 2*a+1 := by omega
        rw [hd, hha, hua]
        exact large_odd r a hr ha
    exact (not_lt_of_ge hF')
      (fisherGap_between r d h _ _ n hlower hhi endpoints.1 endpoints.2)
  · have hu5 : u ≤ 5 := by omega
    have endpoints :
        (0 < shortGap r d h d (r*(d-2)-u)) ∧
        (0 < shortGap r d h d (r*(d-2))) ∧
        (0 < shortGap r d h ((h-1)*(h-2)+1) (r*(d-2)-u)) ∧
        (0 < shortGap r d h ((h-1)*(h-2)+1) (r*(d-2))) := by
      interval_cases u
      · have hd : d = 2*r+1 := by omega
        have hh : h = r+1 := by omega
        rw [hd, hh]
        exact small_0 r hr
      · have hd : d = 2*r+2 := by omega
        have hh : h = r+1 := by omega
        rw [hd, hh]
        exact small_1 r hr
      · have hd : d = 2*r+3 := by omega
        have hh : h = r+2 := by omega
        rw [hd, hh]
        exact small_2 r hr
      · have hd : d = 2*r+4 := by omega
        have hh : h = r+2 := by omega
        rw [hd, hh]
        exact small_3 r hr
      · have hd : d = 2*r+5 := by omega
        have hh : h = r+3 := by omega
        rw [hd, hh]
        exact small_4 r hr
      · have hd : d = 2*r+6 := by omega
        have hh : h = r+3 := by omega
        rw [hd, hh]
        exact small_5 r hr
    by_cases hb : d ≤ (h-1)*(h-2)+1
    · rw [max_eq_right hb] at hS'
      exact (not_lt_of_ge hS')
        (shortGap_between r d h _ _ _ n hlower hhi endpoints.2.2.1 endpoints.2.2.2)
    · rw [max_eq_left (le_of_not_ge hb)] at hS'
      exact (not_lt_of_ge hS')
        (shortGap_between r d h _ _ _ n hlower hhi endpoints.1 endpoints.2.1)

/-- Natural-number interface for the two integer pair-counting estimates. -/
theorem contradiction (r d n h : ℕ)
    (hr : 3 ≤ r)
    (hlo : 1+d*(r-1) ≤ n) (hhi : n+2*r ≤ r*d)
    (hhlo : d ≤ 2*h) (hhhi : 2*h ≤ d+1)
    (hF : (2*(n:ℤ)+1)*(r:ℤ)*((r:ℤ)-1)+
      ((n:ℤ)+2-(d:ℤ))*((h:ℤ)*((h:ℤ)-1)-(r:ℤ)*((r:ℤ)-1)) ≤
        (n:ℤ)*((n:ℤ)-1))
    (hS : (2*(n:ℤ)+1)*(r:ℤ)*((r:ℤ)-1)+
      (2*(n:ℤ)+1-(d:ℤ)-max (d:ℤ) (((h:ℤ)-1)*((h:ℤ)-2)+1))*
        ((h:ℤ)*((h:ℤ)-1)-(r:ℤ)*((r:ℤ)-1)) ≤ (n:ℤ)*((n:ℤ)-1)) : False := by
  have hr1 : 1 ≤ r := by omega
  have hlo' : ((1+d*(r-1):ℕ):ℤ) ≤ (n:ℤ) := by exact_mod_cast hlo
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one] at hlo'
  have hhi' : (n:ℤ)+2*(r:ℤ) ≤ (r:ℤ)*(d:ℤ) := by exact_mod_cast hhi
  have hhlo' : (d:ℤ) ≤ 2*(h:ℤ) := by exact_mod_cast hhlo
  have hhhi' : 2*(h:ℤ) ≤ (d:ℤ)+1 := by exact_mod_cast hhhi
  apply contradiction_int (r:ℤ) (d:ℤ) (n:ℤ) (h:ℤ)
  · exact_mod_cast hr
  · omega
  · nlinarith only [hhi']
  · omega
  · exact hhlo'
  · exact hF
  · exact hS

end PZ2Arithmetic

namespace PZ64
open Finset

/-- The integer inequalities forced by a hypothetical extremal family. -/
structure CounterexampleParameters (r n : ℕ) where
  d : ℕ
  h : ℕ
  low : 1 + d * (r - 1) ≤ n
  high : n + 2 * r ≤ r * d
  half_le : d ≤ 2 * h
  le_half : 2 * h ≤ d + 1
  fisher_budget :
    (2 * (n : ℤ) + 1) * (r : ℤ) * ((r : ℤ) - 1) +
      ((n : ℤ) + 2 - (d : ℤ)) *
        ((h : ℤ) * ((h : ℤ) - 1) - (r : ℤ) * ((r : ℤ) - 1)) ≤
      (n : ℤ) * ((n : ℤ) - 1)
  short_budget :
    (2 * (n : ℤ) + 1) * (r : ℤ) * ((r : ℤ) - 1) +
      (2 * (n : ℤ) + 1 - (d : ℤ) -
        max (d : ℤ) (((h : ℤ) - 1) * ((h : ℤ) - 2) + 1)) *
        ((h : ℤ) * ((h : ℤ) - 1) - (r : ℤ) * ((r : ℤ) - 1)) ≤
      (n : ℤ) * ((n : ℤ) - 1)

/-- A family of `2*n+1` blocks with no disjoint triple forces incompatible
integer budgets. The incompatibility is proved separately. -/
theorem counterexample_parameters (fisher : FisherBound) {n r : ℕ}
    (K : Finset (Finset (Fin n))) (hr : 3 ≤ r)
    (T : Finset (Fin n)) (hT : T ∈ K) (hTcard : T.card = r)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ F ⊆ K, F.card = 3 ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
    (hcard : K.card = 2 * n + 1) :
    Nonempty (CounterexampleParameters r n) := by
  classical
  have hTne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨v, _hv⟩ := hTne
  obtain ⟨x, _hx, hmax⟩ := exists_max_image (univ : Finset (Fin n))
    (fun y => (K.filter (fun A => y ∈ A)).card) ⟨v, mem_univ v⟩
  let d := (K.filter (fun A => x ∈ A)).card
  have degree : ∀ y : Fin n, (K.filter (fun A => y ∈ A)).card ≤ d :=
    fun y => hmax y (mem_univ y)
  have hnpos : 0 < n := by have := x.isLt; omega
  have hlo : 1 + d * (r - 1) ≤ n := by
    have hb := star_card_mul_le K size linear x
    change d * (r - 1) ≤ n - 1 at hb
    omega
  have hhi : n + 2 * r ≤ r * d :=
    minimum_block_degree_bound (fisher_on_support fisher) r K T d (by omega)
      hT hTcard size linear tri hcard degree
  have hm : d * (r - 1) + d = r * d := by
    calc
      d * (r - 1) + d = d * ((r - 1) + 1) := by ring
      _ = r * d := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r), mul_comm]
  have hd : 2 * r + 1 ≤ d := by omega
  let h := (d + 1) / 2
  let k := h - 1
  have hh1 : d ≤ 2 * h := by dsimp [h]; omega
  have hh2 : 2 * h ≤ d + 1 := by dsimp [h]; omega
  have hrh : r + 1 ≤ h := by omega
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hbig : 2 * k < d := by dsimp [k]; omega
  let Off := K.filter (fun A => x ∉ A)
  let F := Off.filter (fun A => A.card < h)
  let H := Off.filter (fun A => h ≤ A.card)
  have off_sub : Off ⊆ K := filter_subset _ _
  have f_sub : F ⊆ K := (filter_subset _ _).trans off_sub
  have h_sub : H ⊆ K := (filter_subset _ _).trans off_sub
  have f_small : ∀ A ∈ F, A.card ≤ k := by
    intro A hA
    have := (mem_filter.mp hA).2
    dsimp [k]
    omega
  have f_avoid : ∀ A ∈ F, x ∉ A := by
    intro A hA
    exact (mem_filter.mp (mem_filter.mp hA).1).2
  have f_size : ∀ A ∈ F, 2 ≤ A.card := by
    intro A hA
    have := size A (f_sub hA)
    omega
  have fb := short_off_point_card_bounds (fisher_on_support fisher) K F d k x
    f_sub linear tri degree f_size f_avoid f_small hbig
  have h_partition : F.card + H.card = Off.card := by
    have he : H = Off.filter (fun A => ¬ A.card < h) := by
      ext A
      simp [H]
    rw [he]
    exact card_filter_add_card_filter_not (s := Off) (p := fun A => A.card < h)
  have off_partition : d + Off.card = K.card :=
    card_filter_add_card_filter_not (s := K) (p := fun A => x ∈ A)
  have total : d + F.card + H.card = 2 * n + 1 := by omega
  have total_int : (H.card : ℤ) = 2 * (n : ℤ) + 1 - d - (F.card : ℤ) := by
    have he : (d : ℤ) + (F.card : ℤ) + (H.card : ℤ) = 2 * (n : ℤ) + 1 := by
      exact_mod_cast total
    omega
  have pair := two_level_pair_budget K H r h (by omega) (by omega) h_sub size
    (fun A hA => (mem_filter.mp hA).2) linear
  rw [hcard, total_int] at pair
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at pair
  let E : ℤ := (h : ℤ) * ((h : ℤ) - 1) - (r : ℤ) * ((r : ℤ) - 1)
  have hE : 0 ≤ E := by
    have hhr : (r : ℤ) ≤ h := by exact_mod_cast (show r ≤ h by omega)
    have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have hp := mul_nonneg (sub_nonneg.mpr hhr)
      (show (0 : ℤ) ≤ (h : ℤ) + r - 1 by omega)
    dsimp [E]
    nlinarith only [hp]
  have f_fisher : (F.card : ℤ) ≤ (n : ℤ) - 1 := by
    have hh : F.card + 1 ≤ n := by omega
    have hh' : (F.card : ℤ) + 1 ≤ n := by exact_mod_cast hh
    omega
  have k_cast : (k : ℤ) = (h : ℤ) - 1 := by dsimp [k]; omega
  have small_cast : ((k * (k - 1) + 1 : ℕ) : ℤ) =
      ((h : ℤ) - 1) * ((h : ℤ) - 2) + 1 := by
    rw [Nat.cast_add, cast_pair_count, Nat.cast_one, k_cast]
    ring
  have f_small_bound : (F.card : ℤ) ≤
      max (d : ℤ) (((h : ℤ) - 1) * ((h : ℤ) - 2) + 1) := by
    have hf : (F.card : ℤ) ≤ (max d (k * (k - 1) + 1) : ℕ) := by
      exact_mod_cast fb.2
    rwa [Nat.cast_max, small_cast] at hf
  refine ⟨⟨d, h, hlo, hhi, hh1, hh2, ?_, ?_⟩⟩
  · calc
      _ ≤ (2 * (n : ℤ) + 1) * (r : ℤ) * ((r : ℤ) - 1) +
          (2 * (n : ℤ) + 1 - d - (F.card : ℤ)) * E := by
        have hc : (n : ℤ) + 2 - d ≤ 2 * (n : ℤ) + 1 - d - (F.card : ℤ) := by omega
        have hm := mul_le_mul_of_nonneg_right hc hE
        dsimp [E] at hm ⊢
        linarith only [hm]
      _ ≤ _ := pair
  · calc
      _ ≤ (2 * (n : ℤ) + 1) * (r : ℤ) * ((r : ℤ) - 1) +
          (2 * (n : ℤ) + 1 - d - (F.card : ℤ)) * E := by
        have hc : 2 * (n : ℤ) + 1 - d -
            max (d : ℤ) (((h : ℤ) - 1) * ((h : ℤ) - 2) + 1) ≤
            2 * (n : ℤ) + 1 - d - (F.card : ℤ) := by omega
        have hm := mul_le_mul_of_nonneg_right hc hE
        dsimp [E] at hm ⊢
        linarith only [hm]
      _ ≤ _ := pair

end PZ64

namespace PZ64

/-- A linear family of blocks of size at least three, with no three disjoint
members, cannot have exactly twice the ground-set size plus one members. -/
theorem no_three_card_ne_two_mul_add_one (fisher : FisherBound) {n r : ℕ}
    (K : Finset (Finset (Fin n))) (hr : 3 ≤ r)
    (T : Finset (Fin n)) (hT : T ∈ K) (hTcard : T.card = r)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (tri : ¬ ∃ F ⊆ K, F.card = 3 ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) :
    K.card ≠ 2 * n + 1 := by
  intro hcard
  obtain ⟨p⟩ := counterexample_parameters fisher K hr T hT hTcard size linear tri hcard
  exact PZ2Arithmetic.contradiction r p.d n p.h hr p.low p.high p.half_le p.le_half
    p.fisher_budget p.short_budget

end PZ64

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro n r K hr _ _ witness size linear _ _ _ _ tri
  obtain ⟨T, hT, hTcard⟩ := witness
  have fisher : PZ64.FisherBound := by
    intro m F hsize hlinear hmeet
    exact E19FiveFisher.fisher_bound F hsize hlinear hmeet
  exact PZ64.no_three_card_ne_two_mul_add_one fisher K hr T hT hTcard size linear tri
