import OMAStatements.S_arxiv_2610_17100
import Mathlib

/-!
Let `1` be the all-ones input. Then `M_A(1) = |O(A)| mod 2`. Flipping coordinate `i` keeps exactly
the translates avoiding `i`, so `M_A` changes iff `N_i = #{B ∈ O(A) : i ∈ B}` is odd.

Double counting gives `#{t : i ∈ A + t} = |A|`. Each translate `B = A + t₀` is hit by exactly
`|Stab(A)|` values of `t`, so `|Stab(A)| · N_i = |A|`, which is odd. Hence every coordinate is
sensitive at `1`, and `s(M_A) = n`.

The rest is generic:
* singletons give `n` disjoint sensitive blocks, and at most `n` disjoint nonempty blocks fit;
* any certificate at `1` must contain every sensitive coordinate, and `univ` is always a
  certificate.
-/

namespace OMA.P2610_17100

open OMA.S_arxiv_2610_17100 Finset

variable {n : ℕ} [NeZero n]

/-- The all-ones input. -/
def one : Fin n → Bool := fun _ => true

lemma card_hit (A : Finset (Fin n)) (i : Fin n) :
    #(univ.filter fun t : Fin n => i ∈ A.image (· + t)) = A.card := by
  have h : ∀ t : Fin n, i ∈ A.image (· + t) ↔ i - t ∈ A := by
    intro t
    simp only [mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro h
      exact ⟨i - t, h, sub_add_cancel i t⟩
  simp_rw [h]
  apply card_nbij' (fun t => i - t) (fun a => i - a)
  · intro t ht
    exact (mem_filter.mp ht).2
  · intro a ha
    rw [mem_coe] at ha
    simp [ha]
  · intro t _
    simp
  · intro a _
    simp

lemma image_add (A : Finset (Fin n)) (u v : Fin n) :
    (A.image (· + u)).image (· + v) = A.image (· + (u + v)) := by
  rw [image_image]
  congr 1
  funext a
  simp [add_assoc]

lemma key_iff (A : Finset (Fin n)) (t t0 : Fin n) :
    A.image (· + t) = A.image (· + t0) ↔ A.image (· + (t - t0)) = A := by
  rw [show A.image (· + t) = (A.image (· + (t - t0))).image (· + t0) by
    rw [image_add, sub_add_cancel]]
  exact (image_injective (add_left_injective t0)).eq_iff

lemma fiber_card (A : Finset (Fin n)) (t0 : Fin n) :
    #(univ.filter fun t : Fin n => A.image (· + t) = A.image (· + t0)) =
      #(univ.filter fun u : Fin n => A.image (· + u) = A) := by
  apply card_nbij' (fun t => t - t0) (fun u => u + t0)
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
    exact (key_iff A t t0).mp ht
  · intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    rw [key_iff A (u + t0) t0, add_sub_cancel_right]
    exact hu
  · intro t _
    simp
  · intro u _
    simp

lemma odd_hits (A : Finset (Fin n)) (hA : Odd A.card) (i : Fin n) :
    Odd #((orbit A).filter fun B => i ∈ B) := by
  have h1 := card_hit A i
  have h2 : #(univ.filter fun t : Fin n => i ∈ A.image (· + t)) =
      #((orbit A).filter fun B => i ∈ B) * #(univ.filter fun u : Fin n => A.image (· + u) = A) := by
    rw [card_eq_sum_card_fiberwise (f := fun t => A.image (· + t))
      (t := (orbit A).filter fun B => i ∈ B)]
    · apply sum_const_nat
      intro B hB
      rw [mem_filter] at hB
      obtain ⟨t0, -, rfl⟩ := mem_image.mp hB.1
      rw [← fiber_card A t0, filter_filter]
      congr 1
      apply filter_congr
      intro t _
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [h]
        exact hB.2
    · intro t ht
      exact mem_filter.mpr ⟨mem_image.mpr ⟨t, mem_univ _, rfl⟩, (mem_filter.mp ht).2⟩
  rw [h1] at h2
  rw [h2] at hA
  exact (Nat.odd_mul.mp hA).1

lemma sens (A : Finset (Fin n)) (hA : Odd A.card) (i : Fin n) :
    mrs A (flipBlock one {i}) ≠ mrs A one := by
  have e1 : (orbit A).filter (fun B => ∀ j ∈ B, one j = true) = orbit A :=
    filter_true_of_mem fun B _ j _ => rfl
  have e2 : (orbit A).filter (fun B => ∀ j ∈ B, flipBlock one {i} j = true) =
      (orbit A).filter (fun B => ¬ i ∈ B) := by
    apply filter_congr
    intro B _
    simp only [flipBlock, one, mem_singleton]
    constructor
    · intro h hi
      have := h i hi
      simp at this
    · intro h j hj
      have : j ≠ i := fun e => h (e ▸ hj)
      simp [this]
  unfold mrs
  rw [e1, e2]
  have h3 := card_filter_add_card_filter_not (s := orbit A) (p := fun B => i ∈ B)
  have h4 := odd_hits A hA i
  intro h
  rw [decide_eq_decide, ← h3] at h
  have h5 : Odd (#((orbit A).filter fun B => i ∈ B) + #((orbit A).filter fun B => ¬ i ∈ B)) ↔
      Even #((orbit A).filter fun B => ¬ i ∈ B) := by
    rw [Nat.odd_add]
    exact ⟨fun h => h.mp h4, fun h => ⟨fun _ => h, fun _ => h4⟩⟩
  rcases Nat.even_or_odd #((orbit A).filter fun B => ¬ i ∈ B) with hb | hb
  · exact (Nat.not_even_iff_odd.mpr (h.mpr (h5.mpr hb))) hb
  · exact (Nat.not_even_iff_odd.mpr hb) (h5.mp (h.mp hb))

theorem main' (A : Finset (Fin n)) (hA : Odd A.card) :
    sensitivity (mrs A) = n ∧ blockSensitivity (mrs A) = n ∧
      certificateComplexity (mrs A) = n := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · apply Finset.sup_le
      intro x _
      exact (card_filter_le _ _).trans (by simp)
    · apply Finset.le_sup_of_le (mem_univ one)
      rw [filter_true_of_mem fun i _ => sens A hA i]
      simp
  · apply IsGreatest.csSup_eq
    refine ⟨⟨one, fun i => {i}, fun i => singleton_nonempty i,
      fun i j hij => disjoint_singleton.mpr hij, fun i => sens A hA i⟩, ?_⟩
    rintro k ⟨x, B, hne, hdisj, -⟩
    have hinj : Function.Injective fun i => (hne i).choose := by
      intro i j hij
      simp only at hij
      by_contra h
      have hi := (hne i).choose_spec
      rw [hij] at hi
      exact disjoint_left.mp (hdisj i j h) hi (hne j).choose_spec
    simpa using Fintype.card_le_of_injective _ hinj
  · apply le_antisymm
    · apply Finset.sup_le
      intro x _
      apply Nat.sInf_le
      exact ⟨univ, by simp, fun y hy => by rw [show y = x from funext fun i => hy i (mem_univ i)]⟩
    · apply Finset.le_sup_of_le (mem_univ one)
      unfold certAt
      apply le_csInf
      · exact ⟨n, univ, by simp,
          fun y hy => by rw [show y = one from funext fun i => hy i (mem_univ i)]⟩
      rintro k ⟨S, rfl, hS⟩
      have : S = univ := by
        apply eq_univ_of_forall
        intro i
        by_contra hi
        apply sens A hA i
        apply hS
        intro j hj
        have : j ≠ i := fun e => hi (e ▸ hj)
        simp [flipBlock, this]
      rw [this]
      simp

end OMA.P2610_17100

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_17100.main := by
  intro n A hA
  rcases n with _ | m
  · exfalso
    rw [Finset.eq_empty_of_isEmpty A] at hA
    simp at hA
  · exact OMA.P2610_17100.main' A hA
