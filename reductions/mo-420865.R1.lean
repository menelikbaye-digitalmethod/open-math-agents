import OMAStatements.S_mo_420865
import Mathlib

/-!
A parity switch for cycle partitions preserves every multiplicity through a chosen cutoff.
The switch gives a separate estimate for sign twists of short-cycle character polynomials.
-/

namespace OMA.R_mo_420865_R1

open Multiset

private def active (d : ℕ) (s : Multiset ℕ) (a : ℕ) : Prop :=
  d < a ∧ (s.count (2 * a) % 2 = 1 ∨ 2 ≤ s.count a)

private instance (d : ℕ) (s : Multiset ℕ) (a : ℕ) : Decidable (active d s a) := by
  unfold active
  infer_instance

/-- The input has no part above the cutoff on which the switch can act. -/
private def residual (d : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  ¬ ∃ a : ℕ, active d p.parts a

private def switchAt (s : Multiset ℕ) (a : ℕ) : Multiset ℕ :=
  if s.count (2 * a) % 2 = 1 then
    (s - {2 * a}) + replicate 2 a
  else
    (s - replicate 2 a) + {2 * a}

private theorem switchAt_count (s : Multiset ℕ) (a k : ℕ) :
    (switchAt s a).count k =
      if s.count (2 * a) % 2 = 1 then
        s.count k - (if k = 2 * a then 1 else 0) + (if a = k then 2 else 0)
      else
        s.count k - (if a = k then 2 else 0) + (if k = 2 * a then 1 else 0) := by
  unfold switchAt
  split <;> simp only [count_add, count_sub, count_replicate, count_singleton]

private theorem switchAt_count_small {s : Multiset ℕ} {a k : ℕ} (hk : k < a) :
    (switchAt s a).count k = s.count k := by
  rw [switchAt_count]
  have h₁ : k ≠ 2 * a := by omega
  have h₂ : a ≠ k := by omega
  simp [h₁, h₂]

private theorem switchAt_count_relevant {s : Multiset ℕ} {a : ℕ} (ha : 0 < a) :
    (switchAt s a).count a =
        (if s.count (2 * a) % 2 = 1 then s.count a + 2 else s.count a - 2) ∧
    (switchAt s a).count (2 * a) =
        (if s.count (2 * a) % 2 = 1 then s.count (2 * a) - 1 else s.count (2 * a) + 1) := by
  have h₁ : a ≠ 2 * a := by omega
  constructor
  · rw [switchAt_count]
    split <;> simp_all
  · rw [switchAt_count]
    split <;> simp_all

private theorem switchAt_active {d a : ℕ} {s : Multiset ℕ} (ha : active d s a) :
    active d (switchAt s a) a := by
  obtain ⟨hl, hh⟩ := ha
  have h := switchAt_count_relevant (s := s) (a := a) (by omega)
  refine ⟨hl, ?_⟩
  rw [h.1, h.2]
  split <;> omega

private theorem active_smaller {d a b : ℕ} {s : Multiset ℕ} (ha : active d s a) (hb : b < a) :
    active d (switchAt s a) b ↔ active d s b := by
  unfold active
  rw [switchAt_count_small hb]
  have hmod : (switchAt s a).count (2 * b) % 2 = s.count (2 * b) % 2 := by
    by_cases h : a = 2 * b
    · rw [← h, (switchAt_count_relevant (s := s) (a := a) (by omega)).1]
      by_cases hs : s.count (2 * a) % 2 = 1
      · rw [if_pos hs]
        omega
      · rw [if_neg hs]
        have han := ha.2.resolve_left hs
        omega
    · have h' : 2 * b ≠ 2 * a := by omega
      rw [switchAt_count]
      simp [h, h']
  rw [hmod]

private theorem switchAt_switchAt {d a : ℕ} {s : Multiset ℕ} (ha : active d s a) :
    switchAt (switchAt s a) a = s := by
  obtain ⟨hl, hh⟩ := ha
  have hpos : 0 < a := Nat.zero_lt_of_lt hl
  have hs := switchAt_count_relevant (s := s) hpos
  have ht := switchAt_count_relevant (s := switchAt s a) hpos
  apply Multiset.ext.mpr
  intro k
  by_cases hk : k = a
  · subst k
    rw [ht.1, hs.2, hs.1]
    by_cases h : s.count (2 * a) % 2 = 1
    · simp only [if_pos h]
      have h' : (s.count (2 * a) - 1) % 2 ≠ 1 := by omega
      rw [if_neg h']
      omega
    · simp only [if_neg h]
      have h' : (s.count (2 * a) + 1) % 2 = 1 := by omega
      rw [if_pos h']
      have h₂ := hh.resolve_left h
      omega
  · by_cases hk' : k = 2 * a
    · subst k
      rw [ht.2, hs.2]
      by_cases h : s.count (2 * a) % 2 = 1
      · simp only [if_pos h]
        have h' : (s.count (2 * a) - 1) % 2 ≠ 1 := by omega
        rw [if_neg h']
        omega
      · simp only [if_neg h]
        have h' : (s.count (2 * a) + 1) % 2 = 1 := by omega
        rw [if_pos h']
        omega
    · have hsame (t : Multiset ℕ) : (switchAt t a).count k = t.count k := by
        rw [switchAt_count]
        simp [hk', Ne.symm hk]
      rw [hsame, hsame]

private theorem switchAt_sum_card {d a : ℕ} {s : Multiset ℕ} (ha : active d s a) :
    (switchAt s a).sum = s.sum ∧ (switchAt s a).card % 2 = (s.card + 1) % 2 := by
  obtain ⟨hl, hh⟩ := ha
  unfold switchAt
  split
  next h =>
    have hmem : 2 * a ∈ s := by
      rw [← Multiset.count_pos]
      omega
    have hle : ({2 * a} : Multiset ℕ) ≤ s := Multiset.singleton_le.mpr hmem
    have hsplit := Multiset.sub_add_cancel hle
    have hsum := congrArg Multiset.sum hsplit
    have hcard := congrArg Multiset.card hsplit
    simp only [sum_add, card_add, sum_singleton, card_singleton] at hsum hcard
    simp only [sum_add, card_add, sum_replicate, card_replicate, nsmul_eq_mul]
    omega
  next h =>
    have hle : replicate 2 a ≤ s :=
      Multiset.le_count_iff_replicate_le.mp (hh.resolve_left h)
    have hmerge := Multiset.sub_add_cancel hle
    have hsum := congrArg Multiset.sum hmerge
    have hcard := congrArg Multiset.card hmerge
    simp only [sum_add, card_add, sum_replicate, card_replicate, nsmul_eq_mul] at hsum hcard
    simp only [sum_add, card_add, sum_singleton, card_singleton]
    omega

private theorem switchAt_pos {d a n : ℕ} {p : n.Partition} (ha : active d p.parts a) :
    ∀ x ∈ switchAt p.parts a, 0 < x := by
  have ha₀ : 0 < a := Nat.zero_lt_of_lt ha.1
  unfold switchAt
  split
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    · rw [Multiset.eq_of_mem_replicate hx]
      exact ha₀
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
    · simp only [Multiset.mem_singleton] at hx
      omega

private noncomputable def switchPartitionAt {n d : ℕ} (p : n.Partition)
    (a : ℕ) (ha : active d p.parts a) : n.Partition :=
  ⟨switchAt p.parts a, fun {_} hx ↦ switchAt_pos ha _ hx,
    (switchAt_sum_card ha).1.trans p.parts_sum⟩

/-- Merge or split at the least available part above the cutoff. -/
private noncomputable def paritySwitch (d : ℕ) {n : ℕ} (p : n.Partition) : n.Partition := by
  classical
  exact if h : ∃ a : ℕ, active d p.parts a then
    switchPartitionAt p (Nat.find h) (Nat.find_spec h)
  else p

private theorem least_switchAt {d a : ℕ} {s : Multiset ℕ} (ha : active d s a)
    (hmin : ∀ b < a, ¬ active d s b) :
    ∃ h : ∃ b : ℕ, active d (switchAt s a) b, Nat.find h = a := by
  let h : ∃ b : ℕ, active d (switchAt s a) b := ⟨a, switchAt_active ha⟩
  refine ⟨h, (Nat.find_eq_iff h).mpr ⟨switchAt_active ha, ?_⟩⟩
  intro b hb hactive
  exact hmin b hb ((active_smaller ha hb).mp hactive)

private theorem paritySwitch_involutive (d n : ℕ) :
    Function.Involutive (paritySwitch d (n := n)) := by
  intro p
  classical
  by_cases h : ∃ a : ℕ, active d p.parts a
  · let a := Nat.find h
    let ha : active d p.parts a := Nat.find_spec h
    have hmin : ∀ b < a, ¬ active d p.parts b := fun _ hb ↦ Nat.find_min h hb
    let q := switchPartitionAt p a ha
    obtain ⟨hq, haq⟩ := least_switchAt ha hmin
    have hq' : ∃ b : ℕ, active d q.parts b := hq
    have haq' : Nat.find hq' = a := haq
    have hpq : paritySwitch d p = q := by rw [paritySwitch, dif_pos h]
    rw [hpq]
    rw [paritySwitch, dif_pos hq']
    apply Nat.Partition.ext
    change switchAt (switchAt p.parts a) (Nat.find hq') = p.parts
    rw [haq', switchAt_switchAt ha]
  · have hp : paritySwitch d p = p := by simp [paritySwitch, h]
    rw [hp, hp]

/-- Every cycle length at most the cutoff has unchanged multiplicity. -/
theorem paritySwitch_preserves {d n k : ℕ} (p : n.Partition) (hk : k ≤ d) :
    (paritySwitch d p).parts.count k = p.parts.count k := by
  classical
  unfold paritySwitch
  split
  next h =>
    exact switchAt_count_small (lt_of_le_of_lt hk (Nat.find_spec h).1)
  next _ => rfl

/-- Partitions of odd permutations. -/
private def oddPart {n : ℕ} (p : n.Partition) : Prop :=
  (n + p.parts.card) % 2 = 1

private instance {n : ℕ} (p : n.Partition) : Decidable (oddPart p) := by
  unfold oddPart
  infer_instance

private theorem paritySwitch_odd {d n : ℕ} (p : n.Partition) (hp : ¬ residual d p) :
    oddPart (paritySwitch d p) ↔ ¬ oddPart p := by
  classical
  have h : ∃ a : ℕ, active d p.parts a := by simpa [residual] using hp
  rw [paritySwitch, dif_pos h]
  have hs := (switchAt_sum_card (Nat.find_spec h)).2
  unfold oddPart
  change (n + (switchAt p.parts (Nat.find h)).card) % 2 = 1 ↔ ¬ (n + p.parts.card) % 2 = 1
  omega

private theorem paritySwitch_residual {d n : ℕ} (p : n.Partition) :
    residual d (paritySwitch d p) ↔ residual d p := by
  classical
  by_cases h : ∃ a : ℕ, active d p.parts a
  · rw [paritySwitch, dif_pos h]
    constructor
    · intro hr
      exact False.elim (hr ⟨Nat.find h, switchAt_active (Nat.find_spec h)⟩)
    · intro hr
      exact False.elim (hr h)
  · rw [paritySwitch, dif_neg h]

/-- Count a set of cycle partitions. -/
private noncomputable def partCount {n : ℕ} (P : n.Partition → Prop) : ℕ :=
  {p | P p}.ncard

private theorem count_mono {n : ℕ} {P Q : n.Partition → Prop}
    (h : ∀ p, P p → Q p) : partCount P ≤ partCount Q :=
  Set.ncard_le_ncard h

private theorem count_or_le {n : ℕ} (P Q : n.Partition → Prop) :
    partCount (fun p ↦ P p ∨ Q p) ≤ partCount P + partCount Q :=
  Set.ncard_union_le {p | P p} {p | Q p}

private theorem count_or {n : ℕ} (P Q : n.Partition → Prop)
    (h : ∀ p, P p → Q p → False) :
    partCount (fun p ↦ P p ∨ Q p) = partCount P + partCount Q :=
  Set.ncard_union_eq (Set.disjoint_left.mpr h) (Set.toFinite _) (Set.toFinite _)

/-- The number of even types exceeds the number of odd types by at most the residual count. -/
theorem even_le_odd_add_residual (n d : ℕ) :
    partCount (fun p : n.Partition ↦ ¬ oddPart p) ≤
      partCount (fun p : n.Partition ↦ oddPart p) + partCount (residual d (n := n)) := by
  calc
    _ ≤ partCount (fun p : n.Partition ↦ oddPart p ∨ residual d p) :=
      Set.ncard_le_ncard_of_injOn (paritySwitch d)
        (fun p hp ↦ by
          change ¬ oddPart p at hp
          change oddPart (paritySwitch d p) ∨ residual d (paritySwitch d p)
          by_cases hr : residual d p
          · exact Or.inr ((paritySwitch_residual p).mpr hr)
          · exact Or.inl ((paritySwitch_odd p hr).mpr hp))
        (paritySwitch_involutive d n).injective.injOn
    _ ≤ _ := count_or_le _ _

/-- Two types with the same short-cycle multiplicities have the same row entry. -/
private def shortLocal {n : ℕ} (d : ℕ) (f : n.Partition → ℤ) : Prop :=
  ∀ p q, (∀ k ≤ d, p.parts.count k = q.parts.count k) → f p = f q

/-- Negative entries of the row obtained by multiplying by the sign character. -/
private def twistNegative {n : ℕ} (f : n.Partition → ℤ) (p : n.Partition) : Prop :=
  if oddPart p then 0 < f p else f p < 0

/-- Odd zero entries can pay for the types left unpaired by a short-cycle parity switch. -/
theorem twist_le_of_shortLocal {n d : ℕ} (f : n.Partition → ℤ)
    (hf : shortLocal d f)
    (hz : partCount (residual d (n := n)) ≤ partCount (fun p ↦ oddPart p ∧ f p = 0)) :
    partCount (twistNegative f) ≤ partCount (fun p : n.Partition ↦ oddPart p) := by
  classical
  let T (p : n.Partition) := if oddPart p then p else paritySwitch d p
  have hval (p : n.Partition) : f (paritySwitch d p) = f p :=
    hf _ _ fun k hk ↦ paritySwitch_preserves p hk
  have hmap : ∀ p, twistNegative f p → (oddPart (T p) ∧ f (T p) ≠ 0) ∨
      residual d (T p) := by
    intro p hp
    by_cases ho : oddPart p
    · have hpos : 0 < f p := by simpa [twistNegative, ho] using hp
      left
      simpa only [T, if_pos ho] using And.intro ho (ne_of_gt hpos)
    · have hneg : f p < 0 := by simpa [twistNegative, ho] using hp
      simp only [T, if_neg ho]
      by_cases hr : residual d p
      · exact Or.inr ((paritySwitch_residual p).mpr hr)
      · exact Or.inl ⟨(paritySwitch_odd p hr).mpr ho, (hval p).trans_ne (ne_of_lt hneg)⟩
  have hinj : Set.InjOn T {p | twistNegative f p} := by
    intro p hp q hq h
    change twistNegative f p at hp
    change twistNegative f q at hq
    by_cases hpo : oddPart p <;> by_cases hqo : oddPart q
    · simpa only [T, if_pos hpo, if_pos hqo] using h
    · simp only [T, if_pos hpo, if_neg hqo] at h
      have hp' : 0 < f p := by simpa [twistNegative, hpo] using hp
      have hq' : f q < 0 := by simpa [twistNegative, hqo] using hq
      have he := (congrArg f h).trans (hval q)
      omega
    · simp only [T, if_neg hpo, if_pos hqo] at h
      have hp' : f p < 0 := by simpa [twistNegative, hpo] using hp
      have hq' : 0 < f q := by simpa [twistNegative, hqo] using hq
      have he := (hval p).symm.trans (congrArg f h)
      omega
    · exact (paritySwitch_involutive d n).injective (by simpa only [T, if_neg hpo, if_neg hqo] using h)
  have heq : partCount (fun p : n.Partition ↦ oddPart p) =
      partCount (fun p ↦ oddPart p ∧ f p ≠ 0) + partCount (fun p ↦ oddPart p ∧ f p = 0) := by
    rw [← count_or _ _ (fun _ h₁ h₂ ↦ h₁.2 h₂.2)]
    congr 1
    funext p
    apply propext
    by_cases h : f p = 0 <;> simp [h]
  calc
    _ ≤ partCount (fun p ↦ (oddPart p ∧ f p ≠ 0) ∨ residual d p) :=
      Set.ncard_le_ncard_of_injOn T hmap hinj
    _ ≤ partCount (fun p ↦ oddPart p ∧ f p ≠ 0) + partCount (residual d (n := n)) :=
      count_or_le _ _
    _ ≤ _ := by rw [heq]; omega

/-- The cycle partition including the fixed points. -/
private def permPartition {n : ℕ} (g : Equiv.Perm (Fin n)) : n.Partition where
  parts := g.cycleType + replicate (n - g.support.card) 1
  parts_pos := by
    intro k hk
    rcases Multiset.mem_add.mp hk with hk | hk
    · exact lt_trans zero_lt_one (Equiv.Perm.one_lt_of_mem_cycleType hk)
    · rw [Multiset.eq_of_mem_replicate hk]
      exact zero_lt_one
  parts_sum := by
    have hg : g.support.card ≤ n := by simpa using g.support.card_le_univ
    simp [Equiv.Perm.sum_cycleType, Nat.add_sub_of_le hg]

theorem permPartition_parts {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (permPartition g).parts = g.cycleType + replicate (n - g.support.card) 1 :=
  rfl

private theorem permPartition_eq {n : ℕ} {g h : Equiv.Perm (Fin n)} :
    permPartition g = permPartition h ↔ IsConj g h := by
  rw [Equiv.Perm.isConj_iff_cycleType_eq, Nat.Partition.ext_iff]
  constructor
  · intro he
    have hf (a : Equiv.Perm (Fin n)) :
        (permPartition a).parts.filter (fun k ↦ 2 ≤ k) = a.cycleType := by
      rw [permPartition_parts, filter_add,
        Multiset.filter_eq_self.mpr fun _ ↦ Equiv.Perm.two_le_of_mem_cycleType]
      rw [Multiset.filter_eq_nil.mpr, add_zero]
      intro k hk
      rw [Multiset.eq_of_mem_replicate hk]
      decide
    rw [← hf g, ← hf h, he]
  · intro he
    rw [permPartition_parts, permPartition_parts, ← Equiv.Perm.sum_cycleType,
      ← Equiv.Perm.sum_cycleType, he]

private theorem permPartition_surjective (n : ℕ) :
    Function.Surjective (permPartition (n := n)) := by
  intro p
  let q := p.parts.filter (fun k ↦ 2 ≤ k)
  let r := p.parts.filter (fun k ↦ ¬ 2 ≤ k)
  have he : q + r = p.parts := Multiset.filter_add_not _ _
  have hs : q.sum + r.sum = n := by simpa only [sum_add, p.parts_sum] using congrArg Multiset.sum he
  have hr : r = replicate r.card 1 := by
    refine eq_replicate_of_mem fun k hk ↦ ?_
    have hk' := mem_filter.mp hk
    have := p.parts_pos hk'.1
    omega
  have hrs : r.sum = r.card := by
    rw [hr]
    simp
  have hq : q.sum ≤ Fintype.card (Fin n) := by simp; omega
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr
    ⟨hq, fun _ hk ↦ (mem_filter.mp hk).2⟩
  have hsupport : g.support.card = q.sum := by rw [← Equiv.Perm.sum_cycleType, hg]
  have hrc : n - g.support.card = r.card := by omega
  refine ⟨g, Nat.Partition.ext ?_⟩
  rw [permPartition_parts, hg, hrc, ← hr, he]

private def classPartition {n : ℕ} :
    ConjClasses (Equiv.Perm (Fin n)) → n.Partition :=
  Quotient.lift permPartition (fun _ _ h ↦ permPartition_eq.mpr h)

private theorem classPartition_injective (n : ℕ) : Function.Injective (classPartition (n := n)) := by
  intro x y he
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
  obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective y
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (permPartition_eq.mp he)

private theorem classPartition_surjective (n : ℕ) :
    Function.Surjective (classPartition (n := n)) := by
  intro p
  obtain ⟨g, hg⟩ := permPartition_surjective n p
  exact ⟨ConjClasses.mk g, hg⟩

private theorem countClasses_eq_partCount {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    (Q : n.Partition → Prop) (h : ∀ g, P g ↔ Q (permPartition g)) :
    OMA.S_mo_420865.countClasses P = partCount Q := by
  have he : {c | ∃ g, ConjClasses.mk g = c ∧ P g} = classPartition ⁻¹' {p | Q p} := by
    ext c
    change (∃ g, ConjClasses.mk g = c ∧ P g) ↔ Q (classPartition c)
    constructor
    · rintro ⟨g, rfl, hg⟩
      exact (h g).mp hg
    · obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
      exact fun hg ↦ ⟨g, rfl, (h g).mpr hg⟩
  unfold OMA.S_mo_420865.countClasses partCount
  rw [he]
  refine Set.ncard_preimage_of_injective_subset_range (classPartition_injective n) ?_
  rw [(classPartition_surjective n).range_eq]
  exact Set.subset_univ _

theorem sign_eq_oddPart {n : ℕ} (g : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign g = -1 ↔ oddPart (permPartition g) := by
  have hs := Equiv.Perm.sum_cycleType g
  have hb : g.support.card ≤ n := by simpa using g.support.card_le_univ
  rw [Equiv.Perm.sign_of_cycleType, oddPart, permPartition_parts, card_add, card_replicate, hs]
  let a := g.support.card + g.cycleType.card
  let b := n - g.support.card
  have hab : n + (g.cycleType.card + (n - g.support.card)) = a + b * 2 := by dsimp [a, b]; omega
  have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
  rw [hab, Nat.mul_comm b 2, Nat.add_mul_mod_self_left]
  change (-1 : ℤˣ) ^ a = -1 ↔ a % 2 = 1
  conv_lhs => lhs; rw [← Nat.mod_add_div a 2, pow_add, pow_mul, hsq, one_pow, mul_one]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

/-- Row lengths of a partition, padded by zeros. -/
private def rowLength {n : ℕ} (p : n.Partition) (i : ℕ) : ℕ :=
  (p.parts.sort (· ≥ ·))[i]?.getD 0

/-- A partition is self-conjugate if the same lengths describe its rows and columns. -/
private def selfTranspose {n : ℕ} (p : n.Partition) : Prop :=
  ∀ i : ℕ, rowLength p i = p.parts.countP (i < ·)

/-- Frobenius's alternant coefficient for the entry in row `shape` and column `cycles`. -/
private noncomputable def entry {n : ℕ} (shape cycles : n.Partition) : ℤ :=
  let X : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
  let weight : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun i ↦ rowLength shape i + (n - 1 - i))
  MvPolynomial.coeff weight <|
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j)) *
      (cycles.parts.map (fun k ↦ ∑ i : Fin n, X i ^ k)).prod

/-- The short-cycle cutoff used in the reduction. -/
private def cutoff (n : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt n) / (Nat.log2 (n + 1) + 1)

/-- Typical multiplicities for the positivity estimate near the first row. -/
private def typical {n : ℕ} (p : n.Partition) : Prop :=
  Nat.sqrt n / 10 ≤ p.parts.count 1 ∧
    ∀ k ≥ 2, p.parts.count k ≤ 10 * Nat.sqrt n * (Nat.log2 (n + 1) + 1)

/-- Only a prescribed number of fixed points are allowed among the short cycles. -/
private def rough (d b : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  p.parts.count 1 = b ∧ ∀ k, 2 ≤ k → k ≤ d → p.parts.count k = 0

/-- A short interval in which self-conjugate diagrams must miss an odd hook length. -/
private def longOdd (n k : ℕ) : Prop :=
  2 * n / 3 ≤ k ∧ k ≤ 2 * n / 3 + 3 ∧ Odd k

/-- Number of cells outside the first row. -/
private def rowDefect {n : ℕ} (p : n.Partition) : ℕ := n - p.parts.sup

/-- Number of cells outside the first column. -/
private def colDefect {n : ℕ} (p : n.Partition) : ℕ := n - p.parts.card

private theorem count_split {n : ℕ} (P Q : n.Partition → Prop) :
    partCount P =
      partCount (fun p ↦ P p ∧ Q p) + partCount (fun p ↦ P p ∧ ¬ Q p) := by
  rw [← count_or _ _ (fun _ h₁ h₂ ↦ h₂.2 h₁.2)]
  congr 1
  funext p
  apply propext
  by_cases h : Q p <;> simp [h]

private theorem negative_le_of_even_neg {n : ℕ} (f : n.Partition → ℤ)
    (h : partCount (fun p ↦ ¬ oddPart p ∧ f p < 0) ≤
      partCount (fun p ↦ oddPart p ∧ f p = 0) + partCount (fun p ↦ oddPart p ∧ 0 < f p)) :
    partCount (fun p ↦ f p < 0) ≤ partCount (fun p : n.Partition ↦ oddPart p) := by
  have hn := count_split (fun p ↦ f p < 0) (fun p ↦ oddPart p)
  have ho := count_split (fun p : n.Partition ↦ oddPart p) (fun p ↦ f p < 0)
  have hz :=
    count_split (fun p ↦ oddPart p ∧ ¬ f p < 0) (fun p ↦ f p = 0)
  have hn₁ : partCount (fun p ↦ f p < 0 ∧ oddPart p) =
      partCount (fun p ↦ oddPart p ∧ f p < 0) := by
    congr 1
    funext p
    exact propext and_comm
  have hn₂ : partCount (fun p ↦ f p < 0 ∧ ¬ oddPart p) =
      partCount (fun p ↦ ¬ oddPart p ∧ f p < 0) := by
    congr 1
    funext p
    exact propext and_comm
  have hz₁ : partCount (fun p ↦ (oddPart p ∧ ¬ f p < 0) ∧ f p = 0) =
      partCount (fun p ↦ oddPart p ∧ f p = 0) := by
    congr 1
    funext p
    apply propext
    constructor
    · exact fun h' ↦ ⟨h'.1.1, h'.2⟩
    · rintro ⟨ho', hzero⟩
      exact ⟨⟨ho', by simp [hzero]⟩, hzero⟩
  have hz₂ : partCount (fun p ↦ (oddPart p ∧ ¬ f p < 0) ∧ f p ≠ 0) =
      partCount (fun p ↦ oddPart p ∧ 0 < f p) := by
    congr 1
    funext p
    apply propext
    constructor
    · intro h'
      exact ⟨h'.1.1, lt_of_le_of_ne (le_of_not_gt h'.1.2) (Ne.symm h'.2)⟩
    · exact fun h' ↦ ⟨⟨h'.1, not_lt_of_gt h'.2⟩, ne_of_gt h'.2⟩
  rw [hn₁, hn₂] at hn
  rw [hz₁, hz₂] at hz
  omega

private theorem negative_le_of_selfTranspose {n : ℕ} (f : n.Partition → ℤ)
    (ho : ∀ p, oddPart p → f p = 0) (k : ℕ) (hz : ∀ p, k ∈ p.parts → f p = 0)
    (hcount : partCount (residual 0 (n := n)) ≤
      partCount (fun p : n.Partition ↦ ¬ oddPart p ∧ k ∈ p.parts)) :
    partCount (fun p ↦ f p < 0) ≤ partCount (fun p : n.Partition ↦ oddPart p) := by
  have hsub : partCount (fun p ↦ f p < 0 ∨ (¬ oddPart p ∧ k ∈ p.parts)) ≤
      partCount (fun p : n.Partition ↦ ¬ oddPart p) := by
    apply count_mono
    intro p hp hodd
    rcases hp with hneg | hp
    · simp [ho p hodd] at hneg
    · exact hp.1 hodd
  rw [count_or _ _ (fun p hneg hp ↦ (ne_of_lt hneg) (hz p hp.2))] at hsub
  have hbalance := even_le_odd_add_residual n 0
  omega

theorem residual_iff {d n : ℕ} (p : n.Partition) :
    residual d p ↔ ∀ a > d, p.parts.count (2 * a) % 2 = 0 ∧ p.parts.count a ≤ 1 := by
  constructor
  · intro h a ha
    have hh : ¬ (p.parts.count (2 * a) % 2 = 1 ∨ 2 ≤ p.parts.count a) :=
      fun hm ↦ h ⟨a, ha, hm⟩
    constructor <;> omega
  · rintro h ⟨a, ha, hm⟩
    obtain ⟨he, hn⟩ := h a ha
    omega

/-- At cutoff zero the residual types are the distinct odd partitions. -/
theorem residual_zero_iff {n : ℕ} (p : n.Partition) :
    residual 0 p ↔ p.parts.Nodup ∧ ∀ k ∈ p.parts, Odd k := by
  rw [residual_iff, Multiset.nodup_iff_count_le_one]
  constructor
  · intro h
    have hc (a : ℕ) : p.parts.count a ≤ 1 := by
      by_cases ha : 0 < a
      · exact (h a ha).2
      · have hz : a = 0 := by omega
        have hn : a ∉ p.parts := fun hm ↦ ha (p.parts_pos hm)
        have hcount : p.parts.count a = 0 := Multiset.count_eq_zero.mpr hn
        omega
    refine ⟨hc, ?_⟩
    intro k hk
    have hpos := p.parts_pos hk
    rw [Nat.odd_iff]
    by_contra hb
    let a := k / 2
    have hka : 2 * a = k := by dsimp [a]; omega
    have ha : 0 < a := by omega
    have he := (h a ha).1
    rw [hka] at he
    have hcount := hc k
    have hp := Multiset.count_pos.mpr hk
    omega
  · rintro ⟨hc, ho⟩ a _
    refine ⟨?_, hc a⟩
    have hno : 2 * a ∉ p.parts := by
      intro hk
      have hh := Nat.odd_iff.mp (ho _ hk)
      omega
    rw [Multiset.count_eq_zero.mpr hno]

theorem oddPart_iff {n : ℕ} (p : n.Partition) :
    oddPart p ↔ (n + p.parts.card) % 2 = 1 :=
  Iff.rfl

theorem partCount_eq {n : ℕ} (P : n.Partition → Prop) :
    partCount P = {p | P p}.ncard :=
  rfl

theorem shortLocal_iff {n d : ℕ} (f : n.Partition → ℤ) :
    shortLocal d f ↔ ∀ p q, (∀ k ≤ d, p.parts.count k = q.parts.count k) → f p = f q :=
  Iff.rfl

theorem selfTranspose_iff {n : ℕ} (p : n.Partition) :
    selfTranspose p ↔ ∀ i : ℕ,
      (p.parts.sort (· ≥ ·))[i]?.getD 0 = p.parts.countP (i < ·) :=
  Iff.rfl

theorem entry_formula {n : ℕ} (shape cycles : n.Partition) :
    entry shape cycles =
      let X : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
      let weight : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun i ↦ (shape.parts.sort (· ≥ ·))[(i : ℕ)]?.getD 0 + (n - 1 - i))
      MvPolynomial.coeff weight <|
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j)) *
          (cycles.parts.map (fun k ↦ ∑ i : Fin n, X i ^ k)).prod :=
  rfl

theorem cutoff_eq (n : ℕ) : cutoff n =
    Nat.sqrt (Nat.sqrt n) / (Nat.log2 (n + 1) + 1) :=
  rfl

theorem typical_iff {n : ℕ} (p : n.Partition) :
    typical p ↔ Nat.sqrt n / 10 ≤ p.parts.count 1 ∧
      ∀ k ≥ 2, p.parts.count k ≤ 10 * Nat.sqrt n * (Nat.log2 (n + 1) + 1) :=
  Iff.rfl

theorem rough_iff {n d b : ℕ} (p : n.Partition) :
    rough d b p ↔ p.parts.count 1 = b ∧ ∀ k, 2 ≤ k → k ≤ d → p.parts.count k = 0 :=
  Iff.rfl

theorem longOdd_iff {n k : ℕ} :
    longOdd n k ↔ 2 * n / 3 ≤ k ∧ k ≤ 2 * n / 3 + 3 ∧ Odd k :=
  Iff.rfl

theorem rowDefect_eq {n : ℕ} (p : n.Partition) : rowDefect p = n - p.parts.sup :=
  rfl

theorem colDefect_eq {n : ℕ} (p : n.Partition) : colDefect p = n - p.parts.card :=
  rfl

/-- The ordinary irreducible character formula in cycle-partition coordinates. -/
def H1 : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V), ρ.IsIrreducible →
    ∃ shape : n.Partition, ∀ g, (ρ.character g).re = (entry shape (permPartition g) : ℝ)

/-- First-row locality and signs, the transpose identity, and a hook gap on the diagonal. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    (∀ shape : n.Partition, rowDefect shape = 0 → ∀ p, entry shape p = 1) ∧
    (∀ shape : n.Partition, 0 < rowDefect shape → rowDefect shape ≤ cutoff n →
      shortLocal (cutoff n) (entry shape) ∧ (∀ p, typical p → 0 < entry shape p) ∧
      ∃ b ≤ 1, ∀ p, rough (cutoff n) b p → entry shape p = 0) ∧
    (∀ shape : n.Partition, ∃ ν : n.Partition, rowDefect ν = colDefect shape ∧
      ∀ p, entry shape p = if oddPart p then - entry ν p else entry ν p) ∧
    (∀ shape : n.Partition, selfTranspose shape →
      (∀ p, oddPart p → entry shape p = 0) ∧
      ∃ k, longOdd n k ∧ ∀ p, k ∈ p.parts → entry shape p = 0)

/-- Three estimates for ordinary integer partitions with multiplicity restrictions. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    partCount (fun p : n.Partition ↦ ¬ typical p) ≤
      partCount (fun p : n.Partition ↦ oddPart p) ∧
    (∀ b ≤ 1, partCount (residual (cutoff n) (n := n)) ≤
      partCount (fun p : n.Partition ↦ oddPart p ∧ rough (cutoff n) b p)) ∧
    (∀ k, longOdd n k → partCount (residual 0 (n := n)) ≤
      partCount (fun p : n.Partition ↦ ¬ oddPart p ∧ k ∈ p.parts))

/-- The remaining sign-imbalance bound for dense rows with both defects above the cutoff. -/
def H4 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ shape : n.Partition,
    cutoff n < rowDefect shape → cutoff n < colDefect shape → ¬ selfTranspose shape →
    partCount (fun p : n.Partition ↦ oddPart p) < partCount (fun p ↦ entry shape p ≠ 0) →
    partCount (fun p ↦ ¬ oddPart p ∧ entry shape p < 0) ≤
      partCount (fun p ↦ oddPart p ∧ entry shape p = 0) +
      min (partCount (fun p ↦ oddPart p ∧ entry shape p < 0))
        (partCount (fun p ↦ oddPart p ∧ 0 < entry shape p))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_420865.main := by
  classical
  intro h₁ h₂ h₃ h₄
  obtain ⟨N₂, h₂⟩ := h₂
  obtain ⟨N₃, h₃⟩ := h₃
  obtain ⟨N₄, h₄⟩ := h₄
  refine ⟨max N₂ (max N₃ N₄), ?_⟩
  intro n hn V _ _ _ ρ hρ
  have hn₂ : N₂ ≤ n := by omega
  have hn₃ : N₃ ≤ n := by omega
  have hn₄ : N₄ ≤ n := by omega
  obtain ⟨shape, hshape⟩ := h₁ n V ρ hρ
  obtain ⟨htriv, hedg, htranspose, hself⟩ := h₂ n hn₂
  obtain ⟨htypical, hrough, hlong⟩ := h₃ n hn₃
  rw [countClasses_eq_partCount _ (fun p ↦ entry shape p < 0) (fun g ↦ by
    rw [hshape]; exact Int.cast_lt_zero)]
  rw [countClasses_eq_partCount _ oddPart sign_eq_oddPart]
  by_cases hr : rowDefect shape ≤ cutoff n
  · by_cases hzero : rowDefect shape = 0
    · have hnot (p : n.Partition) : ¬ entry shape p < 0 := by rw [htriv shape hzero p]; decide
      have he : partCount (fun p ↦ entry shape p < 0) = 0 := by
        have he : {p : n.Partition | entry shape p < 0} = ∅ := by
          ext p
          simp [hnot p]
        unfold partCount
        rw [he, Set.ncard_empty]
      omega
    · obtain ⟨_, hpos, _⟩ := hedg shape (Nat.pos_of_ne_zero hzero) hr
      exact (count_mono (fun p hneg htyp ↦ (not_lt_of_gt (hpos p htyp)) hneg)).trans htypical
  by_cases hc : colDefect shape ≤ cutoff n
  · obtain ⟨ν, hν, hsign⟩ := htranspose shape
    have he : (fun p ↦ entry shape p < 0) = twistNegative (entry ν) := by
      funext p
      rw [hsign]
      by_cases hodd : oddPart p <;> simp [twistNegative, hodd]
    rw [he]
    by_cases hzero : rowDefect ν = 0
    · have hrow : twistNegative (entry ν) = oddPart (n := n) := by
        funext p
        rw [twistNegative, htriv ν hzero p]
        by_cases hodd : oddPart p <;> simp [hodd]
      rw [hrow]
    · obtain ⟨hl, _, b, hb, hz⟩ := hedg ν (Nat.pos_of_ne_zero hzero) (hν ▸ hc)
      exact twist_le_of_shortLocal _ hl ((hrough b hb).trans
        (count_mono (fun p hp ↦ ⟨hp.1, hz p hp.2⟩)))
  by_cases hs : selfTranspose shape
  · obtain ⟨ho, k, hk, hz⟩ := hself shape hs
    exact negative_le_of_selfTranspose _ ho k hz (hlong k hk)
  by_cases hd : partCount (fun p : n.Partition ↦ oddPart p) <
      partCount (fun p ↦ entry shape p ≠ 0)
  · apply negative_le_of_even_neg
    refine (h₄ n hn₄ shape (lt_of_not_ge hr) (lt_of_not_ge hc) hs hd).trans ?_
    exact Nat.add_le_add_left (min_le_right _ _) _
  · exact (count_mono (fun p hp ↦ ne_of_lt hp)).trans (le_of_not_gt hd)

end OMA.R_mo_420865_R1
