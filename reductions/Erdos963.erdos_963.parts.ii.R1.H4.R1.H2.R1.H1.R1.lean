import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1

-- Credit: @jleguina

-- Reduction Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.R1.H1.R1 of step Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.R1.H1.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step bounds a set of positive integers without a dissociated 8-subset by 2 ^ 7. This is
-- the argument of Erdos963.erdos_963.parts.ii.R1.H4.R1.H1.R1 one dimension up, written for a
-- general dimension in pas_step. Halving every element while all are even changes nothing, so
-- some element is odd. If at least 65 elements are odd, flipping the signs of those congruent to
-- 3 mod 4 gives at least 65 integers congruent to 1 mod 4 with no dissociated 8-subset, against
-- H1. Otherwise at least 64 elements are even; their halves are positive integers, so they
-- contain a dissociated 7-subset (H2), and any odd element extends its double to a dissociated
-- 8-subset, since a relation through the odd element would have an odd side.

namespace OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1

open Finset

/-- Integers congruent to 1 mod 4 without a dissociated 8-subset number at most 64. -/
def H1 : Prop :=
  ∀ W : Finset ℤ, (∀ w ∈ W, w % 4 = 1) →
    (∀ D ⊆ W, D.card = 8 → ¬ AddDissociated (D : Set ℤ)) → W.card ≤ 64

/-- Dimension six: a set of positive integers without a dissociated 7-subset has fewer than
`2 ^ 6` elements. -/
def H2 : Prop :=
  ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
    (∀ D ⊆ P, D.card = 7 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ 6

/-- A subset of an image is the image of a subset. -/
theorem pas_sub_image {D T : Finset ℤ} {f : ℤ → ℤ} (h : T ⊆ D.image f) :
    ∃ T' ⊆ D, T = T'.image f := by
  classical
  refine ⟨D.filter (fun x => f x ∈ T), filter_subset _ _, ?_⟩
  ext y
  simp only [mem_image, mem_filter]
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (h hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩
    exact hx

/-- Dissociation passes to the image under a map that multiplies each element by `c` or by `-c`
and is injective on the set: a relation of the image, with the negated elements moved to the
other side, is a relation of the set. -/
theorem pas_diss_image {D : Finset ℤ} {f : ℤ → ℤ} {c : ℤ} (hc : c ≠ 0)
    (hf : ∀ x ∈ D, f x = c * x ∨ f x = -(c * x)) (hinj : Set.InjOn f D)
    (hD : AddDissociated (D : Set ℤ)) : AddDissociated ((D.image f : Finset ℤ) : Set ℤ) := by
  classical
  by_contra hn
  obtain ⟨t, u, ht, hu, hd, hne, hs⟩ := not_addDissociated_iff_exists_disjoint.mp hn
  obtain ⟨t0, ht0, rfl⟩ := pas_sub_image (coe_subset.mp ht)
  obtain ⟨u0, hu0, rfl⟩ := pas_sub_image (coe_subset.mp hu)
  have it : Set.InjOn f t0 := hinj.mono (coe_subset.mpr ht0)
  have iu : Set.InjOn f u0 := hinj.mono (coe_subset.mpr hu0)
  -- the sum over the image of a subset, split by the sign
  have split : ∀ s ⊆ D, Set.InjOn f s → ∑ y ∈ s.image f, y =
      c * ∑ x ∈ s.filter (fun x => f x = c * x), x -
        c * ∑ x ∈ s.filter (fun x => ¬ f x = c * x), x := by
    intro s hs hi
    rw [sum_image hi, ← sum_filter_add_sum_filter_not s (fun x => f x = c * x), mul_sum, mul_sum,
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun x hx => (mem_filter.mp hx).2
    · refine sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      rcases hf x (hs hx1) with h | h
      · exact absurd h hx2
      · exact h
  rw [split t0 ht0 it, split u0 hu0 iu] at hs
  have hs' : ∑ x ∈ t0.filter (fun x => f x = c * x), x +
      ∑ x ∈ u0.filter (fun x => ¬ f x = c * x), x =
      ∑ x ∈ u0.filter (fun x => f x = c * x), x +
      ∑ x ∈ t0.filter (fun x => ¬ f x = c * x), x := by
    have h2 := mul_left_cancel₀ hc (show c * (∑ x ∈ t0.filter (fun x => f x = c * x), x -
        ∑ x ∈ t0.filter (fun x => ¬ f x = c * x), x) =
      c * (∑ x ∈ u0.filter (fun x => f x = c * x), x -
        ∑ x ∈ u0.filter (fun x => ¬ f x = c * x), x) by rw [mul_sub, mul_sub]; exact hs)
    linarith
  have hd0 : Disjoint t0 u0 := by
    rw [disjoint_left]
    intro x hxt hxu
    exact disjoint_left.mp hd (mem_image_of_mem f hxt) (mem_image_of_mem f hxu)
  have dTU : Disjoint (t0.filter (fun x => f x = c * x) ∪ u0.filter (fun x => ¬ f x = c * x))
      (u0.filter (fun x => f x = c * x) ∪ t0.filter (fun x => ¬ f x = c * x)) := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_union, mem_filter] at hx hx'
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact disjoint_left.mp hd0 h1 h3
    · exact h4 h2
    · exact h2 h4
    · exact disjoint_left.mp hd0 h3 h1
  have d1 : Disjoint (t0.filter (fun x => f x = c * x)) (u0.filter (fun x => ¬ f x = c * x)) :=
    disjoint_filter_filter hd0
  have d2 : Disjoint (u0.filter (fun x => f x = c * x)) (t0.filter (fun x => ¬ f x = c * x)) :=
    disjoint_filter_filter hd0.symm
  refine (not_addDissociated_iff_exists_disjoint.mpr ⟨_, _, ?_, ?_, dTU, ?_, ?_⟩) hD
  · exact coe_subset.mpr (union_subset ((filter_subset _ _).trans ht0)
      ((filter_subset _ _).trans hu0))
  · exact coe_subset.mpr (union_subset ((filter_subset _ _).trans hu0)
      ((filter_subset _ _).trans ht0))
  · intro hTU
    apply hne
    have hT : t0.filter (fun x => f x = c * x) ∪ u0.filter (fun x => ¬ f x = c * x) = ∅ :=
      disjoint_self.mp (hTU ▸ dTU)
    have hU : u0.filter (fun x => f x = c * x) ∪ t0.filter (fun x => ¬ f x = c * x) = ∅ := by
      rw [← hTU]; exact hT
    rw [union_eq_empty] at hT hU
    have et : t0 = ∅ := by
      rw [← filter_union_filter_not_eq (fun x => f x = c * x) t0, hT.1, hU.2, union_empty]
    have eu : u0 = ∅ := by
      rw [← filter_union_filter_not_eq (fun x => f x = c * x) u0, hU.1, hT.2, union_empty]
    rw [et, eu]
  · rw [sum_union d1, sum_union d2]
    exact hs'

/-- An odd element extends a dissociated set of even integers: a relation through it would have
an odd side and an even side. -/
theorem pas_insert_odd {D : Finset ℤ} {o : ℤ} (hev : ∀ x ∈ D, Even x) (ho : Odd o)
    (hD : AddDissociated (D : Set ℤ)) : AddDissociated ((insert o D : Finset ℤ) : Set ℤ) := by
  classical
  have hoD : o ∉ D := fun h => (Int.not_even_iff_odd.mpr ho) (hev o h)
  by_contra hn
  obtain ⟨t, u, ht, hu, hd, hne, hs⟩ := not_addDissociated_iff_exists_disjoint.mp hn
  have ht' : t ⊆ insert o D := coe_subset.mp ht
  have hu' : u ⊆ insert o D := coe_subset.mp hu
  have evsum : ∀ s ⊆ insert o D, o ∉ s → Even (∑ x ∈ s, x) := by
    intro s hs hos
    refine even_sum _ fun x hx => hev x ?_
    rcases mem_insert.mp (hs hx) with rfl | h
    · exact absurd hx hos
    · exact h
  have oddsum : ∀ s ⊆ insert o D, o ∈ s → Odd (∑ x ∈ s, x) := by
    intro s hs hos
    rw [← add_sum_erase s _ hos]
    exact ho.add_even (evsum _ ((erase_subset _ _).trans hs) (notMem_erase o s))
  by_cases hot : o ∈ t
  · have hou : o ∉ u := fun h => disjoint_left.mp hd hot h
    exact (Int.not_even_iff_odd.mpr (oddsum t ht' hot)) (hs ▸ evsum u hu' hou)
  · by_cases hou : o ∈ u
    · exact (Int.not_even_iff_odd.mpr (oddsum u hu' hou)) (hs ▸ evsum t ht' hot)
    · have htD : t ⊆ D := fun x hx => (mem_insert.mp (ht' hx)).resolve_left
        (fun h => hot (h ▸ hx))
      have huD : u ⊆ D := fun x hx => (mem_insert.mp (hu' hx)).resolve_left
        (fun h => hou (h ▸ hx))
      exact (not_addDissociated_iff_exists_disjoint.mpr
        ⟨t, u, coe_subset.mpr htD, coe_subset.mpr huD, hd, hne, hs⟩) hD

/-- Halving a set of even integers: the halves have the same card and the same dissociated
subsets, doubled. -/
theorem pas_halves {P : Finset ℤ} (hev : ∀ x ∈ P, x % 2 = 0) :
    (P.image (fun x => x / 2)).card = P.card ∧
      ∀ D ⊆ P.image (fun x => x / 2), AddDissociated (D : Set ℤ) →
        D.image (fun y => 2 * y) ⊆ P ∧ (D.image (fun y => 2 * y)).card = D.card ∧
          AddDissociated ((D.image (fun y => 2 * y) : Finset ℤ) : Set ℤ) := by
  have hhalf : ∀ x ∈ P, 2 * (x / 2) = x := fun x hx => by have := hev x hx; omega
  have hinj : Set.InjOn (fun x : ℤ => x / 2) P := fun x hx y hy hxy => by
    have h1 := hhalf x hx; have h2 := hhalf y hy
    simp only at hxy
    rw [← h1, ← h2, hxy]
  have dinj : ∀ D : Finset ℤ, Set.InjOn (fun y : ℤ => 2 * y) D := fun D x _ y _ hxy => by
    simp only at hxy
    omega
  refine ⟨card_image_of_injOn hinj, fun D hDP hDd => ⟨?_, card_image_of_injOn (dinj D), ?_⟩⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hDP hy)
    rw [hhalf x hx]
    exact hx
  · exact pas_diss_image (c := 2) (by norm_num) (fun x _ => Or.inl rfl) (dinj D) hDd

/-- One dimension up: if integers congruent to 1 mod 4 without a dissociated `(d + 2)`-subset
number at most `2 ^ d`, and positive integers without a dissociated `(d + 1)`-subset number fewer
than `2 ^ d`, then positive integers without a dissociated `(d + 2)`-subset number fewer than
`2 ^ (d + 1)`. -/
theorem pas_step (d : ℕ)
    (hw : ∀ W : Finset ℤ, (∀ w ∈ W, w % 4 = 1) →
      (∀ D ⊆ W, D.card = d + 2 → ¬ AddDissociated (D : Set ℤ)) → W.card ≤ 2 ^ d)
    (hd : ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
      (∀ D ⊆ P, D.card = d + 1 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ d) :
    ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) →
      (∀ D ⊆ P, D.card = d + 2 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ (d + 1) := by
  suffices key : ∀ n : ℕ, ∀ P : Finset ℤ, (∀ x ∈ P, 0 < x) → ∑ x ∈ P, x ≤ n →
      (∀ D ⊆ P, D.card = d + 2 → ¬ AddDissociated (D : Set ℤ)) → P.card < 2 ^ (d + 1) by
    intro P hP hD
    exact key (∑ x ∈ P, x).toNat P hP (Int.self_le_toNat _) hD
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hP hn hD
  classical
  by_cases hev : ∀ x ∈ P, x % 2 = 0
  · -- every element even: halve them
    rcases P.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · simp
    obtain ⟨hcard, hdiss⟩ := pas_halves hev
    have hhalf : ∀ x ∈ P, 2 * (x / 2) = x := fun x hx => by have := hev x hx; omega
    have hinj : Set.InjOn (fun x : ℤ => x / 2) P := fun x hx y hy hxy => by
      have h1 := hhalf x hx; have h2 := hhalf y hy
      simp only at hxy
      rw [← h1, ← h2, hxy]
    have hQpos : ∀ y ∈ P.image (fun x => x / 2), 0 < y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := hP x hx; have := hhalf x hx; omega
    have hQsum : 2 * ∑ y ∈ P.image (fun x => x / 2), y = ∑ x ∈ P, x := by
      rw [sum_image hinj, mul_sum]
      exact sum_congr rfl fun x hx => hhalf x hx
    have hpos : 0 < ∑ x ∈ P, x := sum_pos (fun x hx => hP x hx) ⟨x0, hx0⟩
    have hQD : ∀ D ⊆ P.image (fun x => x / 2), D.card = d + 2 →
        ¬ AddDissociated (D : Set ℤ) := by
      intro D hDQ hDc hDd
      obtain ⟨h1, h2, h3⟩ := hdiss D hDQ hDd
      exact hD _ h1 (by rw [h2, hDc]) h3
    rw [← hcard]
    refine ih _ ?_ _ hQpos (Int.self_le_toNat _) hQD
    have h0 : 0 ≤ ∑ y ∈ P.image (fun x => x / 2), y := by omega
    omega
  · -- some element is odd
    push Not at hev
    obtain ⟨o, ho, hodd⟩ := hev
    by_contra hbig
    have hge : 2 ^ (d + 1) ≤ P.card := Nat.le_of_not_lt hbig
    set O := P.filter (fun x => x % 2 = 1) with hOdef
    set E := P.filter (fun x => ¬ x % 2 = 1) with hEdef
    have hOE : O.card + E.card = P.card := card_filter_add_card_filter_not _
    -- the odd elements, with the signs of those `≡ 3 (mod 4)` flipped
    have hO : O.card ≤ 2 ^ d := by
      have ginj : Set.InjOn (fun x : ℤ => if x % 4 = 1 then x else -x) O := by
        intro x hx y hy hxy
        have px := hP x (mem_filter.mp hx).1
        have py := hP y (mem_filter.mp hy).1
        simp only at hxy
        split_ifs at hxy <;> omega
      have hW := hw (O.image (fun x => if x % 4 = 1 then x else -x)) (by
        intro w hw'
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hw'
        have h2 := (mem_filter.mp hx).2
        split_ifs with h4 <;> omega) (by
        intro D hDW hDc hDd
        obtain ⟨D0, hD0, rfl⟩ := pas_sub_image hDW
        have habs : (D0.image (fun x => if x % 4 = 1 then x else -x)).image (fun y => |y|) =
            D0 := by
          ext x
          simp only [mem_image]
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
            have pz := hP z (mem_filter.mp (hD0 hz)).1
            split_ifs <;> simpa [abs_of_pos pz] using hz
          · intro hx
            have px := hP x (mem_filter.mp (hD0 hx)).1
            refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
            split_ifs <;> simp [abs_of_pos px]
        have ainj : Set.InjOn (fun y : ℤ => |y|)
            (D0.image (fun x => if x % 4 = 1 then x else -x)) := by
          intro y hy y' hy' hyy
          obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
          obtain ⟨z', hz', rfl⟩ := mem_image.mp hy'
          have pz := hP z (mem_filter.mp (hD0 hz)).1
          have pz' := hP z' (mem_filter.mp (hD0 hz')).1
          simp only at hyy ⊢
          split_ifs at hyy ⊢ <;> simp [abs_of_pos pz, abs_of_pos pz', abs_neg] at hyy <;> omega
        have hD0d := pas_diss_image (c := 1) one_ne_zero
          (fun y _ => by rcases abs_choice y with h | h <;> simp [h]) ainj hDd
        rw [habs] at hD0d
        refine hD D0 (hD0.trans (filter_subset _ _)) ?_ hD0d
        rw [← hDc, card_image_of_injOn (ginj.mono (coe_subset.mpr hD0))])
      rwa [card_image_of_injOn ginj] at hW
    -- the even elements, halved, contain a dissociated `(d + 1)`-subset
    have hev : ∀ x ∈ E, x % 2 = 0 := fun x hx => by have := (mem_filter.mp hx).2; omega
    obtain ⟨hcard, hdiss⟩ := pas_halves hev
    have hQpos : ∀ y ∈ E.image (fun x => x / 2), 0 < y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := hP x (mem_filter.mp hx).1; have := hev x hx; omega
    obtain ⟨D, hDQ, hDc, hDd⟩ : ∃ D ⊆ E.image (fun x => x / 2), D.card = d + 1 ∧
        AddDissociated (D : Set ℤ) := by
      by_contra hno
      push Not at hno
      have := hd _ hQpos hno
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
      omega
    obtain ⟨h1, h2, h3⟩ := hdiss D hDQ hDd
    have hoE : o ∉ D.image (fun y => 2 * y) := by
      intro h
      obtain ⟨y, -, hy⟩ := mem_image.mp h
      omega
    refine hD (insert o (D.image (fun y => 2 * y))) (insert_subset ho (h1.trans (filter_subset _ _)))
      (by rw [card_insert_of_notMem hoE, h2, hDc]) (pas_insert_odd ?_ ?_ h3)
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_image.mp hx
      exact even_two_mul y
    · rw [Int.odd_iff]; omega

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1.H1 :=
  fun hw hd => pas_step 6 hw hd

end OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H1_R1
