import OMAStatements.S_oeis_a124529
import Mathlib

/-!
# OEIS A124529: proof of Hanna's conjecture

For a finite set t of natural numbers and a in t, removing a from every block maps the
partitions of t to the partitions of t \ {a}; the partitions over Q are "Q with the new block
{a}" (`new`) and "Q with a put into the block B" (`ins`), one for each block B of Q
(`sum_ext`). Counting blocks with an odd entry (i of them), with an even entry (j), and with
both (r), this gives a recurrence whose solution is S2(o,i)*S2(e,j)*C(i,r)*C(j,r)*r!, where o
and e are the numbers of odd and even elements of t (`count_eq`). Summing over i and j gives
A124418(m,r) = r!*A049020([m/2],r)*A049020([(m+1)/2],r) (`A124418_eq`), which is the
conjecture term by term. Controls: a(0) = 1, a(1) = 2, a(2) = 6, a(3) = 29 (`controls`).
-/

namespace A124529P

open Finset

section ext

variable {t : Finset ℕ} {a : ℕ}

theorem sdiff_sing {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : s \ {a} = s := by
  rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h]

theorem not_mem_part (Q : Finpartition (t \ {a})) {B : Finset ℕ} (hB : B ∈ Q.parts) : a ∉ B := by
  intro h
  have h1 := Q.subset hB h
  simp at h1

theorem not_le_sing {s : Finset ℕ} (P : Finpartition s) {x : Finset ℕ} (hx : x ∈ P.parts)
    (hax : a ∉ x) : ¬ x ≤ {a} := by
  intro hle
  obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hx
  have h1 := hle hy
  rw [mem_singleton] at h1
  rw [h1] at hy
  exact hax hy

theorem insert_sdiff_self {B : Finset ℕ} (h : a ∉ B) : insert a B \ {a} = B := by
  rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert h]

/-- The partition of t obtained from a partition of t \ {a} by adding the block {a}. -/
def new (ha : a ∈ t) (Q : Finpartition (t \ {a})) : Finpartition t :=
  Q.extend (b := {a}) (Finset.singleton_ne_empty a) Finset.sdiff_disjoint
    (Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr ha))

theorem new_parts (ha : a ∈ t) (Q : Finpartition (t \ {a})) :
    (new ha Q).parts = insert {a} Q.parts := rfl

theorem avoid_parts (Q : Finpartition (t \ {a})) {B : Finset ℕ} (hB : B ∈ Q.parts) :
    (Q.avoid B).parts = Q.parts.erase B := by
  ext c
  rw [Finpartition.mem_avoid, mem_erase]
  constructor
  · rintro ⟨d, hd, hdB, rfl⟩
    have hne : d ≠ B := by
      rintro rfl
      exact hdB le_rfl
    have hdisj : Disjoint d B := Q.disjoint hd hB hne
    rw [hdisj.sdiff_eq_left]
    exact ⟨hne, hd⟩
  · rintro ⟨hne, hc⟩
    have hdisj : Disjoint c B := Q.disjoint hc hB hne
    exact ⟨c, hc, fun hle => Q.ne_bot hc (hdisj.eq_bot_of_le hle), hdisj.sdiff_eq_left⟩

/-- The partition of t obtained from a partition of t \ {a} by putting a into the block B. -/
def ins (ha : a ∈ t) (Q : Finpartition (t \ {a})) (B : Finset ℕ) : Finpartition t :=
  if hB : B ∈ Q.parts then
    (Q.avoid B).extend (b := insert a B) (Finset.insert_ne_empty a B)
      (by
        rw [Finset.disjoint_left]
        intro x hx
        simp only [mem_sdiff, mem_singleton, mem_insert] at hx ⊢
        tauto)
      (by
        ext x
        simp only [Finset.sup_eq_union, mem_union, mem_sdiff, mem_singleton, mem_insert]
        constructor
        · rintro (⟨⟨h1, _⟩, _⟩ | rfl | h)
          · exact h1
          · exact ha
          · exact (mem_sdiff.mp (Q.subset hB h)).1
        · intro hx
          by_cases hxa : x = a
          · exact Or.inr (Or.inl hxa)
          · by_cases hxB : x ∈ B
            · exact Or.inr (Or.inr hxB)
            · exact Or.inl ⟨⟨hx, hxa⟩, hxB⟩)
  else new ha Q

theorem ins_parts (ha : a ∈ t) (Q : Finpartition (t \ {a})) {B : Finset ℕ} (hB : B ∈ Q.parts) :
    (ins ha Q B).parts = insert (insert a B) (Q.parts.erase B) := by
  unfold ins
  rw [dif_pos hB, ← avoid_parts Q hB]
  rfl

theorem avoid_new (ha : a ∈ t) (Q : Finpartition (t \ {a})) : (new ha Q).avoid {a} = Q := by
  apply Finpartition.ext
  ext c
  rw [Finpartition.mem_avoid, new_parts]
  constructor
  · rintro ⟨d, hd, hda, rfl⟩
    rcases mem_insert.mp hd with rfl | hd
    · exact absurd le_rfl hda
    · rw [sdiff_sing (not_mem_part Q hd)]
      exact hd
  · intro hc
    exact ⟨c, mem_insert_of_mem hc, not_le_sing Q hc (not_mem_part Q hc),
      sdiff_sing (not_mem_part Q hc)⟩

theorem avoid_ins (ha : a ∈ t) (Q : Finpartition (t \ {a})) {B : Finset ℕ} (hB : B ∈ Q.parts) :
    (ins ha Q B).avoid {a} = Q := by
  apply Finpartition.ext
  ext c
  rw [Finpartition.mem_avoid, ins_parts ha Q hB]
  constructor
  · rintro ⟨d, hd, hda, rfl⟩
    rcases mem_insert.mp hd with rfl | hd
    · rw [insert_sdiff_self (not_mem_part Q hB)]
      exact hB
    · have hd' := (mem_erase.mp hd).2
      rw [sdiff_sing (not_mem_part Q hd')]
      exact hd'
  · intro hc
    by_cases hcB : c = B
    · subst hcB
      refine ⟨insert a c, mem_insert_self _ _, ?_, insert_sdiff_self (not_mem_part Q hc)⟩
      intro hle
      obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hc
      have h1 := hle (mem_insert_of_mem hy)
      rw [mem_singleton] at h1
      rw [h1] at hy
      exact not_mem_part Q hc hy
    · exact ⟨c, mem_insert_of_mem (mem_erase.mpr ⟨hcB, hc⟩),
        not_le_sing Q hc (not_mem_part Q hc), sdiff_sing (not_mem_part Q hc)⟩

/-- Every partition of t is `new` or `ins` of the partition with a removed. -/
theorem cover (ha : a ∈ t) (P : Finpartition t) :
    P = new ha (P.avoid {a}) ∨ ∃ B ∈ (P.avoid {a}).parts, P = ins ha (P.avoid {a}) B := by
  obtain ⟨A, hA, haA⟩ := P.exists_mem ha
  have K : ∀ d ∈ P.parts, a ∈ d → d = A := fun d hd had => P.eq_of_mem_parts hd hA had haA
  by_cases hAa : A = {a}
  · left
    apply Finpartition.ext
    rw [new_parts]
    ext x
    rw [mem_insert, Finpartition.mem_avoid]
    constructor
    · intro hx
      by_cases hax : a ∈ x
      · left
        rw [K x hx hax, hAa]
      · right
        exact ⟨x, hx, not_le_sing P hx hax, sdiff_sing hax⟩
    · rintro (rfl | ⟨d, hd, hda, rfl⟩)
      · rw [← hAa]
        exact hA
      · have had : a ∉ d := by
          intro had
          rw [K d hd had, hAa] at hda
          exact hda le_rfl
        rw [sdiff_sing had]
        exact hd
  · right
    have haA' : insert a (A \ {a}) = A := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase haA]
    have hnle : ¬ A ≤ {a} := by
      intro hle
      exact hAa (Finset.Subset.antisymm hle (singleton_subset_iff.mpr haA))
    have hBmem : A \ {a} ∈ (P.avoid {a}).parts :=
      (Finpartition.mem_avoid _).mpr ⟨A, hA, hnle, rfl⟩
    refine ⟨A \ {a}, hBmem, ?_⟩
    apply Finpartition.ext
    rw [ins_parts ha _ hBmem, haA']
    ext x
    rw [mem_insert, mem_erase, Finpartition.mem_avoid]
    constructor
    · intro hx
      by_cases hax : a ∈ x
      · left
        exact K x hx hax
      · right
        refine ⟨?_, x, hx, not_le_sing P hx hax, sdiff_sing hax⟩
        intro hxe
        obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hx
        have hyA : y ∈ A := by
          rw [hxe] at hy
          exact (mem_sdiff.mp hy).1
        have h1 := P.eq_of_mem_parts hx hA hy hyA
        rw [h1] at hax
        exact hax haA
    · rintro (rfl | ⟨hne, d, hd, hda, rfl⟩)
      · exact hA
      · have had : a ∉ d := by
          intro had
          apply hne
          rw [K d hd had]
        rw [sdiff_sing had]
        exact hd

theorem new_ne_ins (ha : a ∈ t) (Q : Finpartition (t \ {a})) {B : Finset ℕ} (hB : B ∈ Q.parts) :
    new ha Q ≠ ins ha Q B := by
  intro h
  have h1 : {a} ∈ (new ha Q).parts := by
    rw [new_parts]
    exact mem_insert_self _ _
  rw [h, ins_parts ha Q hB, mem_insert, mem_erase] at h1
  rcases h1 with h1 | ⟨_, h1⟩
  · obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hB
    have h2 : y ∈ ({a} : Finset ℕ) := by
      rw [h1]
      exact mem_insert_of_mem hy
    rw [mem_singleton] at h2
    rw [h2] at hy
    exact not_mem_part Q hB hy
  · exact not_mem_part Q h1 (mem_singleton_self a)

theorem ins_inj (ha : a ∈ t) (Q : Finpartition (t \ {a})) {B B' : Finset ℕ} (hB : B ∈ Q.parts)
    (hB' : B' ∈ Q.parts) (h : ins ha Q B = ins ha Q B') : B = B' := by
  have h1 : insert a B ∈ (ins ha Q B).parts := by
    rw [ins_parts ha Q hB]
    exact mem_insert_self _ _
  rw [h, ins_parts ha Q hB', mem_insert, mem_erase] at h1
  rcases h1 with h1 | ⟨_, h1⟩
  · have h2 : insert a B \ {a} = insert a B' \ {a} := by rw [h1]
    rwa [insert_sdiff_self (not_mem_part Q hB), insert_sdiff_self (not_mem_part Q hB')] at h2
  · exact absurd (mem_insert_self a B) (not_mem_part Q h1)

/-- Summing over the partitions of t, by the partition of t \ {a} they restrict to. -/
theorem sum_ext (ha : a ∈ t) (Φ : Finpartition t → ℕ) :
    ∑ P : Finpartition t, Φ P
      = ∑ Q : Finpartition (t \ {a}), (Φ (new ha Q) + ∑ B ∈ Q.parts, Φ (ins ha Q B)) := by
  classical
  rw [← Finset.sum_fiberwise (s := univ) (g := fun P : Finpartition t => P.avoid {a}) (f := Φ)]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hfib : (univ.filter fun P : Finpartition t => P.avoid {a} = Q)
      = insert (new ha Q) (Q.parts.image (ins ha Q)) := by
    ext P
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
    constructor
    · rintro rfl
      rcases cover ha P with h | ⟨B, hB, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨B, hB, h.symm⟩
    · rintro (rfl | ⟨B, hB, rfl⟩)
      · exact avoid_new ha Q
      · exact avoid_ins ha Q hB
  rw [hfib, sum_insert, sum_image]
  · intro B hB B' hB' h
    exact ins_inj ha Q hB hB' h
  · simp only [mem_image, not_exists, not_and]
    intro B hB h
    exact new_ne_ins ha Q hB h.symm

end ext

end A124529P

namespace A124529P

open Finset

/-- The number of blocks with property `h`. -/
def cf (h : Finset ℕ → Prop) [DecidablePred h] {t : Finset ℕ} (P : Finpartition t) : ℕ :=
  (P.parts.filter h).card

/-- The block `B` has an element with property `p`. -/
abbrev hP (p : ℕ → Prop) : Finset ℕ → Prop := fun B => ∃ x ∈ B, p x

/-- The block `B` has an element with property `p` and one with property `q`. -/
abbrev hM (p q : ℕ → Prop) : Finset ℕ → Prop := fun B => (∃ x ∈ B, p x) ∧ (∃ x ∈ B, q x)

theorem card_filter_insert (h : Finset ℕ → Prop) [DecidablePred h] (S : Finset (Finset ℕ))
    (X : Finset ℕ) (hX : X ∉ S) :
    ((insert X S).filter h).card = (S.filter h).card + (if h X then 1 else 0) := by
  by_cases hh : h X
  · rw [filter_insert, if_pos hh, if_pos hh, card_insert_of_notMem]
    intro hm
    exact hX (mem_filter.mp hm).1
  · rw [filter_insert, if_neg hh, if_neg hh, add_zero]

theorem card_filter_swap (h : Finset ℕ → Prop) [DecidablePred h] (S : Finset (Finset ℕ))
    (B X : Finset ℕ) (hB : B ∈ S) (hX : X ∉ S) :
    ((insert X (S.erase B)).filter h).card + (if h B then 1 else 0)
      = (S.filter h).card + (if h X then 1 else 0) := by
  have h1 := card_filter_insert h (S.erase B) X (fun hm => hX (mem_of_mem_erase hm))
  have h2 := card_filter_insert h (S.erase B) B (by simp)
  rw [insert_erase hB] at h2
  rw [h1, h2]
  ring

theorem cf_new (h : Finset ℕ → Prop) [DecidablePred h] {t : Finset ℕ} {a : ℕ} (ha : a ∈ t)
    (Q : Finpartition (t \ {a})) :
    cf h (new ha Q) = cf h Q + (if h {a} then 1 else 0) := by
  unfold cf
  rw [new_parts]
  exact card_filter_insert h _ _ (fun hm => not_mem_part Q hm (mem_singleton_self a))

theorem cf_ins (h : Finset ℕ → Prop) [DecidablePred h] {t : Finset ℕ} {a : ℕ} (ha : a ∈ t)
    (Q : Finpartition (t \ {a})) {B : Finset ℕ} (hB : B ∈ Q.parts) :
    cf h (ins ha Q B) + (if h B then 1 else 0) = cf h Q + (if h (insert a B) then 1 else 0) := by
  unfold cf
  rw [ins_parts ha Q hB]
  exact card_filter_swap h _ B _ hB (fun hm => not_mem_part Q hm (mem_insert_self a B))

/-! Arithmetic of the indicator functions. -/

theorem ind0 (x y z j R : ℕ) :
    (if x + 1 = 0 ∧ y = j ∧ z = R then 1 else 0)
      + x * (if x = 0 ∧ y = j ∧ z = R then 1 else 0)
      + (y - z) * (if x + 1 = 0 ∧ y = j ∧ z + 1 = R then 1 else 0) = 0 := by
  have e1 : (if x + 1 = 0 ∧ y = j ∧ z = R then 1 else 0) = 0 := if_neg (by omega)
  have e3 : (if x + 1 = 0 ∧ y = j ∧ z + 1 = R then 1 else 0) = 0 := if_neg (by omega)
  have m1 : x * (if x = 0 ∧ y = j ∧ z = R then 1 else 0) = 0 := by
    by_cases h : x = 0 ∧ y = j ∧ z = R
    · rw [if_pos h, h.1, zero_mul]
    · rw [if_neg h, mul_zero]
  rw [e1, e3, m1, mul_zero]
  simp

theorem ind1 (x y z i j : ℕ) :
    (if x + 1 = i + 1 ∧ y = j ∧ z = 0 then 1 else 0)
      + x * (if x = i + 1 ∧ y = j ∧ z = 0 then 1 else 0)
      + (y - z) * (if x + 1 = i + 1 ∧ y = j ∧ z + 1 = 0 then 1 else 0)
      = (if x = i ∧ y = j ∧ z = 0 then 1 else 0)
        + (i + 1) * (if x = i + 1 ∧ y = j ∧ z = 0 then 1 else 0) := by
  have e1 : (if x + 1 = i + 1 ∧ y = j ∧ z = 0 then 1 else 0)
      = (if x = i ∧ y = j ∧ z = 0 then 1 else 0) := if_congr (by omega) rfl rfl
  have e3 : (if x + 1 = i + 1 ∧ y = j ∧ z + 1 = 0 then 1 else 0) = 0 := if_neg (by omega)
  have m1 : x * (if x = i + 1 ∧ y = j ∧ z = 0 then 1 else 0)
      = (i + 1) * (if x = i + 1 ∧ y = j ∧ z = 0 then 1 else 0) := by
    by_cases h : x = i + 1 ∧ y = j ∧ z = 0
    · rw [if_pos h, h.1]
    · rw [if_neg h, mul_zero, mul_zero]
  rw [e1, e3, m1, mul_zero, add_zero]

theorem ind2 (x y z i j r : ℕ) :
    (if x + 1 = i + 1 ∧ y = j ∧ z = r + 1 then 1 else 0)
      + x * (if x = i + 1 ∧ y = j ∧ z = r + 1 then 1 else 0)
      + (y - z) * (if x + 1 = i + 1 ∧ y = j ∧ z + 1 = r + 1 then 1 else 0)
      = (if x = i ∧ y = j ∧ z = r + 1 then 1 else 0)
        + (i + 1) * (if x = i + 1 ∧ y = j ∧ z = r + 1 then 1 else 0)
        + (j - r) * (if x = i ∧ y = j ∧ z = r then 1 else 0) := by
  have e1 : (if x + 1 = i + 1 ∧ y = j ∧ z = r + 1 then 1 else 0)
      = (if x = i ∧ y = j ∧ z = r + 1 then 1 else 0) := if_congr (by omega) rfl rfl
  have e3 : (if x + 1 = i + 1 ∧ y = j ∧ z + 1 = r + 1 then 1 else 0)
      = (if x = i ∧ y = j ∧ z = r then 1 else 0) := if_congr (by omega) rfl rfl
  have m1 : x * (if x = i + 1 ∧ y = j ∧ z = r + 1 then 1 else 0)
      = (i + 1) * (if x = i + 1 ∧ y = j ∧ z = r + 1 then 1 else 0) := by
    by_cases h : x = i + 1 ∧ y = j ∧ z = r + 1
    · rw [if_pos h, h.1]
    · rw [if_neg h, mul_zero, mul_zero]
  have m2 : (y - z) * (if x = i ∧ y = j ∧ z = r then 1 else 0)
      = (j - r) * (if x = i ∧ y = j ∧ z = r then 1 else 0) := by
    by_cases h : x = i ∧ y = j ∧ z = r
    · rw [if_pos h, h.2.1, h.2.2]
    · rw [if_neg h, mul_zero, mul_zero]
  rw [e1, e3, m1, m2]

theorem sum_ind2 (N x y : ℕ) (hx : x < N) (hy : y < N) (c : Prop) [Decidable c] :
    ∑ i ∈ range N, ∑ j ∈ range N, (if x = i ∧ y = j ∧ c then 1 else 0)
      = if c then 1 else 0 := by
  have h1 : ∀ i ∈ range N, i ≠ x →
      ∑ j ∈ range N, (if x = i ∧ y = j ∧ c then 1 else 0) = 0 := by
    intro i _ hi
    exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hi h.1.symm)
  rw [Finset.sum_eq_single x h1 (fun h => absurd (mem_range.mpr hx) h)]
  rw [Finset.sum_eq_single y (fun j _ hj => if_neg (fun h => hj h.2.1.symm))
    (fun h => absurd (mem_range.mpr hy) h)]
  simp

/-! The closed form. -/

/-- S2(o,i)*S2(e,j)*C(i,r)*C(j,r)*r!. -/
def Fc (o e i j r : ℕ) : ℕ :=
  Nat.stirlingSecond o i * Nat.stirlingSecond e j * Nat.choose i r * Nat.choose j r * r.factorial

theorem Fc_swap (o e i j r : ℕ) : Fc o e i j r = Fc e o j i r := by
  unfold Fc
  ring

theorem Fc_F0 (o e j r : ℕ) : Fc (o + 1) e 0 j r = 0 := by
  unfold Fc
  rw [Nat.stirlingSecond_succ_zero]
  simp

theorem Fc_F1 (o e i j : ℕ) :
    Fc (o + 1) e (i + 1) j 0 = Fc o e i j 0 + (i + 1) * Fc o e (i + 1) j 0 := by
  unfold Fc
  rw [Nat.stirlingSecond_succ_succ]
  simp only [Nat.choose_zero_right, Nat.factorial_zero]
  ring

theorem Fc_F2 (o e i j r : ℕ) :
    Fc (o + 1) e (i + 1) j (r + 1)
      = Fc o e i j (r + 1) + (i + 1) * Fc o e (i + 1) j (r + 1) + (j - r) * Fc o e i j r := by
  unfold Fc
  rw [Nat.stirlingSecond_succ_succ, Nat.choose_succ_succ' i r, Nat.factorial_succ]
  have key := Nat.choose_succ_right_eq j r
  have key2 : ((j.choose (r + 1) : ℕ) : ℤ) * ((r : ℤ) + 1)
      = ((j.choose r : ℕ) : ℤ) * ((j - r : ℕ) : ℤ) := by exact_mod_cast key
  apply Nat.cast_injective (R := ℤ)
  push_cast
  linear_combination ((Nat.stirlingSecond o i : ℤ) * (Nat.stirlingSecond e j : ℤ)
    * (i.choose r : ℤ) * (r.factorial : ℤ)) * key2

theorem Fc_zero (i j r : ℕ) : Fc 0 0 i j r = if i = 0 ∧ j = 0 ∧ r = 0 then 1 else 0 := by
  unfold Fc
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [Nat.stirlingSecond_zero]
      · rw [Nat.choose_eq_zero_of_lt hr]
        simp [hr.ne']
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Nat.stirlingSecond_zero_succ]
      simp
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [Nat.stirlingSecond_zero_succ]
    simp

section count

variable (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]

/-- The number of partitions of t with i blocks having a p-element, j blocks having a q-element
and r blocks having both. -/
def Nc (t : Finset ℕ) (i j r : ℕ) : ℕ :=
  ∑ P : Finpartition t,
    if cf (hP p) P = i ∧ cf (hP q) P = j ∧ cf (hM p q) P = r then 1 else 0

theorem Nc_swap (t : Finset ℕ) (i j r : ℕ) : Nc p q t i j r = Nc q p t j i r := by
  unfold Nc
  refine Finset.sum_congr rfl fun P _ => ?_
  have e : cf (hM p q) P = cf (hM q p) P :=
    congrArg Finset.card (Finset.filter_congr fun B _ => and_comm)
  rw [e]
  exact if_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩ rfl rfl

/-- Blocks without a p-element have a q-element; they are the blocks with a q-element that are
not mixed. -/
theorem card_noP (hpq : ∀ x, p x ∨ q x) {s : Finset ℕ} (Q : Finpartition s) :
    (Q.parts.filter fun B => ¬ hP p B).card + cf (hM p q) Q = cf (hP q) Q := by
  have h1 : ((Q.parts.filter (hP q)).filter (hP p)).card
      + ((Q.parts.filter (hP q)).filter (fun B => ¬ hP p B)).card
      = (Q.parts.filter (hP q)).card := by
    simp only [Finset.card_eq_sum_ones]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  rw [filter_filter, filter_filter] at h1
  have e1 : Q.parts.filter (fun B => hP q B ∧ hP p B) = Q.parts.filter (hM p q) :=
    Finset.filter_congr fun B _ => and_comm
  have e2 : Q.parts.filter (fun B => hP q B ∧ ¬ hP p B) = Q.parts.filter (fun B => ¬ hP p B) := by
    refine Finset.filter_congr fun B hB => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
    rcases hpq x with hpx | hqx
    · exact absurd ⟨x, hx, hpx⟩ h
    · exact ⟨x, hx, hqx⟩
  rw [e1, e2] at h1
  unfold cf
  omega

/-- The block counts after putting `a` (with `p a`, not `q a`) into the block `B`. -/
theorem ins_stats {t : Finset ℕ} {a : ℕ} (ha : a ∈ t) (hpa : p a) (hqa : ¬ q a)
    (hpq : ∀ x, p x ∨ q x) (Q : Finpartition (t \ {a})) {B : Finset ℕ} (hB : B ∈ Q.parts) :
    (hP p B → cf (hP p) (ins ha Q B) = cf (hP p) Q ∧ cf (hP q) (ins ha Q B) = cf (hP q) Q ∧
        cf (hM p q) (ins ha Q B) = cf (hM p q) Q) ∧
      (¬ hP p B → cf (hP p) (ins ha Q B) = cf (hP p) Q + 1 ∧
        cf (hP q) (ins ha Q B) = cf (hP q) Q ∧ cf (hM p q) (ins ha Q B) = cf (hM p q) Q + 1) := by
  have e1 := cf_ins (hP p) ha Q hB
  have e2 := cf_ins (hP q) ha Q hB
  have e3 := cf_ins (hM p q) ha Q hB
  have A1 : hP p (insert a B) := ⟨a, mem_insert_self a B, hpa⟩
  have A2 : hP q (insert a B) ↔ hP q B := by
    constructor
    · rintro ⟨x, hx, hqx⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact absurd hqx hqa
      · exact ⟨x, hx, hqx⟩
    · rintro ⟨x, hx, hqx⟩
      exact ⟨x, mem_insert_of_mem hx, hqx⟩
  have A3 : hM p q (insert a B) ↔ hP q B := ⟨fun h => A2.mp h.2, fun h => ⟨A1, A2.mpr h⟩⟩
  rw [if_pos A1] at e1
  have e2' : cf (hP q) (ins ha Q B) = cf (hP q) Q := by
    by_cases hq : hP q B
    · rw [if_pos hq, if_pos (A2.mpr hq)] at e2
      omega
    · rw [if_neg hq, if_neg (fun h => hq (A2.mp h))] at e2
      omega
  constructor
  · intro hB1
    rw [if_pos hB1] at e1
    refine ⟨by omega, e2', ?_⟩
    by_cases hq : hP q B
    · rw [if_pos (show hM p q B from ⟨hB1, hq⟩), if_pos (A3.mpr hq)] at e3
      omega
    · rw [if_neg (show ¬ hM p q B from fun h => hq h.2), if_neg (fun h => hq (A3.mp h))] at e3
      omega
  · intro hB1
    rw [if_neg hB1] at e1
    have hq : hP q B := by
      obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
      rcases hpq x with hpx | hqx
      · exact absurd ⟨x, hx, hpx⟩ hB1
      · exact ⟨x, hx, hqx⟩
    rw [if_neg (show ¬ hM p q B from fun h => hB1 h.1), if_pos (A3.mpr hq)] at e3
    exact ⟨by omega, e2', by omega⟩

/-- Adding an element `a` with `p a`: the sum of a function of the three block counts. -/
theorem transfer {t : Finset ℕ} {a : ℕ} (ha : a ∈ t) (hpa : p a) (hqa : ¬ q a)
    (hpq : ∀ x, p x ∨ q x) (f : ℕ → ℕ → ℕ → ℕ) :
    ∑ P : Finpartition t, f (cf (hP p) P) (cf (hP q) P) (cf (hM p q) P)
      = ∑ Q : Finpartition (t \ {a}),
          (f (cf (hP p) Q + 1) (cf (hP q) Q) (cf (hM p q) Q)
            + cf (hP p) Q * f (cf (hP p) Q) (cf (hP q) Q) (cf (hM p q) Q)
            + (cf (hP q) Q - cf (hM p q) Q)
              * f (cf (hP p) Q + 1) (cf (hP q) Q) (cf (hM p q) Q + 1)) := by
  rw [sum_ext ha]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hnew1 : cf (hP p) (new ha Q) = cf (hP p) Q + 1 := by
    rw [cf_new, if_pos]
    exact ⟨a, mem_singleton_self a, hpa⟩
  have hsing : ¬ hP q {a} := by
    rintro ⟨x, hx, hqx⟩
    rw [mem_singleton] at hx
    rw [hx] at hqx
    exact hqa hqx
  have hnew2 : cf (hP q) (new ha Q) = cf (hP q) Q := by
    rw [cf_new, if_neg hsing, add_zero]
  have hnew3 : cf (hM p q) (new ha Q) = cf (hM p q) Q := by
    rw [cf_new, if_neg (fun h => hsing h.2), add_zero]
  rw [hnew1, hnew2, hnew3, ← Finset.sum_filter_add_sum_filter_not Q.parts (hP p)]
  have s1 : ∑ B ∈ Q.parts.filter (hP p),
      f (cf (hP p) (ins ha Q B)) (cf (hP q) (ins ha Q B)) (cf (hM p q) (ins ha Q B))
      = cf (hP p) Q * f (cf (hP p) Q) (cf (hP q) Q) (cf (hM p q) Q) := by
    rw [Finset.sum_const_nat (m := f (cf (hP p) Q) (cf (hP q) Q) (cf (hM p q) Q))]
    · rfl
    · intro B hB
      obtain ⟨hB, hB1⟩ := mem_filter.mp hB
      obtain ⟨h1, h2, h3⟩ := (ins_stats p q ha hpa hqa hpq Q hB).1 hB1
      rw [h1, h2, h3]
  have s2 : ∑ B ∈ Q.parts.filter (fun B => ¬ hP p B),
      f (cf (hP p) (ins ha Q B)) (cf (hP q) (ins ha Q B)) (cf (hM p q) (ins ha Q B))
      = (cf (hP q) Q - cf (hM p q) Q)
        * f (cf (hP p) Q + 1) (cf (hP q) Q) (cf (hM p q) Q + 1) := by
    rw [Finset.sum_const_nat (m := f (cf (hP p) Q + 1) (cf (hP q) Q) (cf (hM p q) Q + 1))]
    · have h4 := card_noP p q hpq Q
      rw [show (Q.parts.filter fun B => ¬ hP p B).card = cf (hP q) Q - cf (hM p q) Q by omega]
    · intro B hB
      obtain ⟨hB, hB1⟩ := mem_filter.mp hB
      obtain ⟨h1, h2, h3⟩ := (ins_stats p q ha hpa hqa hpq Q hB).2 hB1
      rw [h1, h2, h3]
  rw [s1, s2]
  ring

theorem Nc_step {t : Finset ℕ} {a : ℕ} (ha : a ∈ t) (hpa : p a) (hqa : ¬ q a)
    (hpq : ∀ x, p x ∨ q x) (I j R : ℕ) :
    Nc p q t I j R = ∑ Q : Finpartition (t \ {a}),
      ((if cf (hP p) Q + 1 = I ∧ cf (hP q) Q = j ∧ cf (hM p q) Q = R then 1 else 0)
        + cf (hP p) Q * (if cf (hP p) Q = I ∧ cf (hP q) Q = j ∧ cf (hM p q) Q = R then 1 else 0)
        + (cf (hP q) Q - cf (hM p q) Q)
          * (if cf (hP p) Q + 1 = I ∧ cf (hP q) Q = j ∧ cf (hM p q) Q + 1 = R then 1 else 0)) :=
  transfer p q ha hpa hqa hpq (fun x y z => if x = I ∧ y = j ∧ z = R then 1 else 0)

theorem Nc_R0 {t : Finset ℕ} {a : ℕ} (ha : a ∈ t) (hpa : p a) (hqa : ¬ q a)
    (hpq : ∀ x, p x ∨ q x) (j R : ℕ) : Nc p q t 0 j R = 0 := by
  rw [Nc_step p q ha hpa hqa hpq]
  exact Finset.sum_eq_zero fun Q _ => ind0 _ _ _ j R

theorem Nc_R1 {t : Finset ℕ} {a : ℕ} (ha : a ∈ t) (hpa : p a) (hqa : ¬ q a)
    (hpq : ∀ x, p x ∨ q x) (i j : ℕ) :
    Nc p q t (i + 1) j 0 = Nc p q (t \ {a}) i j 0 + (i + 1) * Nc p q (t \ {a}) (i + 1) j 0 := by
  rw [Nc_step p q ha hpa hqa hpq]
  unfold Nc
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Q _ => ind1 _ _ _ i j

theorem Nc_R2 {t : Finset ℕ} {a : ℕ} (ha : a ∈ t) (hpa : p a) (hqa : ¬ q a)
    (hpq : ∀ x, p x ∨ q x) (i j r : ℕ) :
    Nc p q t (i + 1) j (r + 1) = Nc p q (t \ {a}) i j (r + 1)
      + (i + 1) * Nc p q (t \ {a}) (i + 1) j (r + 1) + (j - r) * Nc p q (t \ {a}) i j r := by
  rw [Nc_step p q ha hpa hqa hpq]
  unfold Nc
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Q _ => ind2 _ _ _ i j r

theorem Nc_empty (i j r : ℕ) :
    Nc p q ∅ i j r = if i = 0 ∧ j = 0 ∧ r = 0 then 1 else 0 := by
  have hparts : ∀ P : Finpartition (∅ : Finset ℕ), P.parts = ∅ := fun P =>
    Finpartition.parts_eq_empty_iff.mpr rfl
  have hcard : Fintype.card (Finpartition (∅ : Finset ℕ)) = 1 := by
    haveI : Unique (Finpartition (∅ : Finset ℕ)) :=
      (inferInstance : Unique (Finpartition (⊥ : Finset ℕ)))
    exact Fintype.card_unique
  have hterm : ∀ P : Finpartition (∅ : Finset ℕ),
      (if cf (hP p) P = i ∧ cf (hP q) P = j ∧ cf (hM p q) P = r then 1 else 0)
        = (if i = 0 ∧ j = 0 ∧ r = 0 then 1 else 0) := by
    intro P
    have e1 : cf (hP p) P = 0 := by simp [cf, hparts P]
    have e2 : cf (hP q) P = 0 := by simp [cf, hparts P]
    have e3 : cf (hM p q) P = 0 := by simp [cf, hparts P]
    rw [e1, e2, e3]
    exact if_congr (by omega) rfl rfl
  unfold Nc
  rw [Finset.sum_congr rfl (fun P _ => hterm P), Finset.sum_const, Finset.card_univ, hcard,
    one_smul]

theorem step (hpq : ∀ x, p x ∨ q x) (hnpq : ∀ x, ¬ (p x ∧ q x)) {t : Finset ℕ} {a : ℕ}
    (ha : a ∈ t) (hpa : p a)
    (IH : ∀ i j r, Nc p q (t \ {a}) i j r
      = Fc ((t \ {a}).filter p).card ((t \ {a}).filter q).card i j r) (i j r : ℕ) :
    Nc p q t i j r = Fc (t.filter p).card (t.filter q).card i j r := by
  have hqa : ¬ q a := fun h => hnpq a ⟨hpa, h⟩
  have ho : (t.filter p).card = ((t \ {a}).filter p).card + 1 := by
    have e : t.filter p = insert a ((t \ {a}).filter p) := by
      ext x
      simp only [mem_filter, mem_insert, mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hx : x = a
        · exact Or.inl hx
        · exact Or.inr ⟨⟨h1, hx⟩, h2⟩
      · rintro (rfl | ⟨⟨h1, _⟩, h2⟩)
        · exact ⟨ha, hpa⟩
        · exact ⟨h1, h2⟩
    rw [e, card_insert_of_notMem]
    simp
  have he : (t.filter q).card = ((t \ {a}).filter q).card := by
    have e : t.filter q = (t \ {a}).filter q := by
      ext x
      simp only [mem_filter, mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        rintro rfl
        exact hqa h2
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [e]
  rw [ho, he]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nc_R0 p q ha hpa hqa hpq, Fc_F0]
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Nc_R1 p q ha hpa hqa hpq, IH, IH, Fc_F1]
    · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Nc_R2 p q ha hpa hqa hpq, IH, IH, IH, Fc_F2]

end count

/-- The number of partitions of t with i blocks having a p-element, j blocks having a
q-element and r blocks having both, when every number has exactly one of p, q. -/
theorem count_eq : ∀ (n : ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q],
    (∀ x, p x ∨ q x) → (∀ x, ¬ (p x ∧ q x)) → ∀ t : Finset ℕ, t.card = n → ∀ i j r,
      Nc p q t i j r = Fc (t.filter p).card (t.filter q).card i j r := by
  intro n
  induction n with
  | zero =>
    intro p q _ _ hpq hnpq t ht i j r
    obtain rfl := Finset.card_eq_zero.mp ht
    rw [Nc_empty]
    simp only [Finset.filter_empty, Finset.card_empty]
    rw [Fc_zero]
  | succ n ih =>
    intro p q _ _ hpq hnpq t ht i j r
    obtain ⟨a, ha⟩ : t.Nonempty := Finset.card_pos.mp (by omega)
    have hs : (t \ {a}).card = n := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ha]
      omega
    by_cases hpa : p a
    · exact step p q hpq hnpq ha hpa (ih p q hpq hnpq (t \ {a}) hs) i j r
    · have hqa : q a := (hpq a).resolve_left hpa
      rw [Nc_swap, step q p (fun x => (hpq x).symm) (fun x h => hnpq x ⟨h.2, h.1⟩) ha hqa
        (ih q p (fun x => (hpq x).symm) (fun x h => hnpq x ⟨h.2, h.1⟩) (t \ {a}) hs) j i r,
        Fc_swap]

theorem par_count (m : ℕ) :
    ((Finset.Icc 1 m).filter Odd).card = (m + 1) / 2 ∧
      ((Finset.Icc 1 m).filter Even).card = m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, filter_insert, filter_insert]
    by_cases hodd : Odd (m + 1)
    · have hev : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hodd
      rw [if_pos hodd, if_neg hev, card_insert_of_notMem (by simp), ih.1, ih.2]
      have h2 := Nat.odd_iff.mp hodd
      constructor <;> omega
    · have hev : Even (m + 1) := Nat.not_odd_iff_even.mp hodd
      rw [if_neg hodd, if_pos hev, card_insert_of_notMem (by simp), ih.1, ih.2]
      have h2 := Nat.even_iff.mp hev
      constructor <;> omega

theorem sum_A049020 (m n k : ℕ) (hn : n ≤ m) :
    ∑ i ∈ range (m + 1), Nat.stirlingSecond n i * Nat.choose i k
      = OMA.S_oeis_a124529.A049020 n k := by
  unfold OMA.S_oeis_a124529.A049020
  symm
  have hsub : range (n + 1) ⊆ range (m + 1) := by
    intro x hx
    rw [mem_range] at hx ⊢
    omega
  apply Finset.sum_subset hsub
  intro i _ hni
  have hlt : n < i := by
    simp only [mem_range, not_lt] at hni
    omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, zero_mul]

/-- A124418(m,k) = k! * A124526(m,k): Hanna's conjecture in the entry A124418. -/
theorem A124418_eq (m k : ℕ) :
    OMA.S_oeis_a124529.A124418 m k = k.factorial * OMA.S_oeis_a124529.A124526 m k := by
  unfold OMA.S_oeis_a124529.A124418 OMA.S_oeis_a124529.A124526
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hb : ∀ (P : Finpartition (Finset.Icc 1 m)) (h : Finset ℕ → Prop) [DecidablePred h],
      cf h P < m + 1 := by
    intro P h _
    have h1 := Finset.card_filter_le P.parts h
    have h2 := P.card_parts_le_card
    rw [Nat.card_Icc] at h2
    unfold cf
    omega
  have e1 : ∀ P : Finpartition (Finset.Icc 1 m),
      (if (P.parts.filter fun B => (∃ x ∈ B, Odd x) ∧ (∃ x ∈ B, Even x)).card = k then 1 else 0)
        = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
            (if cf (hP Odd) P = i ∧ cf (hP Even) P = j ∧ cf (hM Odd Even) P = k then 1 else 0) :=
    fun P => (sum_ind2 (m + 1) _ _ (hb P _) (hb P _) _).symm
  rw [Finset.sum_congr rfl (fun P _ => e1 P), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
  have e2 : ∀ i j, (∑ P : Finpartition (Finset.Icc 1 m),
      if cf (hP Odd) P = i ∧ cf (hP Even) P = j ∧ cf (hM Odd Even) P = k then 1 else 0)
        = Fc ((m + 1) / 2) (m / 2) i j k := by
    intro i j
    have h3 := count_eq (Finset.Icc 1 m).card Odd Even (fun x => (Nat.even_or_odd x).symm)
      (fun x h => Nat.not_even_iff_odd.mpr h.1 h.2) (Finset.Icc 1 m) rfl i j k
    rw [(par_count m).1, (par_count m).2] at h3
    exact h3
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => e2 i j))]
  rw [mul_comm (OMA.S_oeis_a124529.A049020 (m / 2) k), ← sum_A049020 m ((m + 1) / 2) k (by omega),
    ← sum_A049020 m (m / 2) k (by omega), Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Fc
  ring

/-- Controls: the entry's first listed terms. -/
theorem controls : OMA.S_oeis_a124529.a 0 = 1 ∧ OMA.S_oeis_a124529.a 1 = 2 ∧
    OMA.S_oeis_a124529.a 2 = 6 ∧ OMA.S_oeis_a124529.a 3 = 29 := by
  decide

end A124529P

theorem OMA.solution : type_of% @OMA.S_oeis_a124529.main := by
  intro n
  unfold OMA.S_oeis_a124529.a
  exact Finset.sum_congr rfl (fun k _ => (A124529P.A124418_eq (n + k) k).symm)
