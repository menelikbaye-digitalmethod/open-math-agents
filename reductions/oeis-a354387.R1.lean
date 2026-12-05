import OMAStatements.S_oeis_a354387

/-!
# Counting the cuts with a short second arch

The first and last trees of a child encode the two sides of the original cut.
This proves both generators have no repetitions. Among the cuts of a row
beginning with a leaf, exactly the noninitial cuts give a short second arch.
Grouping their number by the length of the parent row gives Ford's triangular
sum. The induction also bounds the arity of every subtree, which supplies the
upper limit in that sum.

Source: Roger Ford, OEIS A354387 and A339179.
Credit: @lozeio
-/

namespace OMA.R_oeis_a354387_R1

open OMA.S_oeis_a354387 OMA.S_oeis_a354387.Forest

private theorem roots_fromRoots (s : List Forest) : (fromRoots s).roots = s := by
  induction s with
  | nil => rfl
  | cons t s ih => simp [fromRoots, roots, ih]

private theorem fromRoots_roots (t : Forest) : fromRoots t.roots = t := by
  induction t with
  | nil => rfl
  | node t r _ ihr => simp [roots, fromRoots, ihr]

private theorem child_injective : Function.Injective Cut.child := by
  rintro ⟨l, t, r⟩ ⟨l', t', r'⟩ h
  change fromRoots l :: (t.roots ++ [fromRoots r]) =
    fromRoots l' :: (t'.roots ++ [fromRoots r']) at h
  obtain ⟨hl, hr⟩ := List.cons.inj h
  have hl' := congrArg roots hl
  simp only [roots_fromRoots] at hl'
  have hrev := congrArg List.reverse hr
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.cons.injEq, List.reverse_inj] at hrev
  obtain ⟨hr', ht'⟩ := hrev
  have hrs := congrArg roots hr'
  have hts := congrArg fromRoots ht'
  simp only [roots_fromRoots] at hrs
  simp only [fromRoots_roots] at hts
  subst_vars
  rfl

private theorem parent_of_cut {s : List Forest} {c : Cut} (h : c ∈ cuts s) : c.parent = s := by
  induction s generalizing c with
  | nil => simp [cuts] at h
  | cons t s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      simpa [Cut.parent] using congrArg (List.cons t) (ih hb)

private theorem cuts_nodup (s : List Forest) : (cuts s).Nodup := by
  induction s with
  | nil => simp [cuts]
  | cons t s ih =>
    rw [cuts, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨⟨l, m, r⟩, _, he⟩ := List.mem_map.mp h
      cases he
    · apply List.Nodup.map _ ih
      rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
      simpa only [Cut.mk.injEq, List.cons.injEq, true_and] using h

private theorem next_nodup {ss : List (List Forest)} (h : ss.Nodup) :
    (ss.flatMap (fun s => (cuts s).map Cut.child)).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · exact fun s _ => List.Nodup.map child_injective (cuts_nodup s)
  · apply h.imp
    intro s t hst
    apply List.disjoint_left.mpr
    intro child hs ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    obtain ⟨b, hb, he⟩ := List.mem_map.mp ht
    have he' := child_injective he
    subst b
    exact hst ((parent_of_cut ha).symm.trans (parent_of_cut hb))

private theorem generations_nodup (n : ℕ) : (layouts n).Nodup ∧ (doubled n).Nodup := by
  induction n with
  | zero => simp [layouts, doubled]
  | succ n ih => exact ⟨next_nodup ih.1, next_nodup ih.2⟩

-- The largest root count seen in any subtree, including the subtree itself.
private theorem exists_root_bound :
    ∃ b : Forest → ℕ, b .nil = 0 ∧
    ∀ t r, b (.node t r) = max ((roots r).length + 1) (max (b t) (b r)) := by
  let b : Forest → ℕ := Forest.rec 0 (fun _ r bt br => max ((roots r).length + 1) (max bt br))
  exact ⟨b, rfl, fun _ _ => rfl⟩

private theorem root_bounds (b : Forest → ℕ) (b0 : b .nil = 0)
    (bn : ∀ t r, b (.node t r) = max ((roots r).length + 1) (max (b t) (b r)))
    (t : Forest) : t.roots.length ≤ b t ∧ ∀ u ∈ t.roots, b u ≤ b t := by
  induction t with
  | nil => simp [roots, b0]
  | node t r _ ihr =>
    simp only [roots, List.length_cons, bn, List.mem_cons, forall_eq_or_imp]
    exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      fun u hu => le_trans (ihr.2 u hu) (le_trans (le_max_right _ _) (le_max_right _ _))⟩

private theorem fromRoots_bound (b : Forest → ℕ) (b0 : b .nil = 0)
    (bn : ∀ t r, b (.node t r) = max ((roots r).length + 1) (max (b t) (b r)))
    (cap : ℕ) (s : List Forest) (hlen : 2 * s.length ≤ cap)
    (hmem : ∀ u ∈ s, 2 * b u ≤ cap) : 2 * b (fromRoots s) ≤ cap := by
  induction s with
  | nil => simp [fromRoots, b0]
  | cons t s ih =>
    have hh := hmem t (by simp)
    simp only [List.length_cons] at hlen
    have ht := ih (by omega)
      (fun u hu => hmem u (by simp [hu]))
    simp only [fromRoots, bn, roots_fromRoots]
    omega

private theorem layouts_bound (n : ℕ) (s : List Forest) (hs : s ∈ layouts n) :
    2 * s.length ≤ n + 3 := by
  obtain ⟨b, b0, bn⟩ := exists_root_bound
  suffices ∀ k, ∀ row ∈ layouts k, 2 * row.length ≤ k + 3 ∧ ∀ t ∈ row, 2 * b t ≤ k by
    exact (this n s hs).1
  intro k
  induction k with
  | zero =>
    intro row h
    simp only [layouts, List.mem_singleton] at h
    subst row
    simp [b0]
  | succ k ih =>
    intro out hout
    obtain ⟨row, hrow, hout⟩ := List.mem_flatMap.mp hout
    obtain ⟨⟨l, t, r⟩, hcut, rfl⟩ := List.mem_map.mp hout
    obtain ⟨hlen, hmem⟩ := ih row hrow
    have hp := parent_of_cut hcut
    change l ++ t :: r = row at hp
    subst row
    have hm := hmem t (by simp)
    have hb := root_bounds b b0 bn t
    simp only [List.length_append, List.length_cons] at hlen
    have hl : 2 * b (fromRoots l) ≤ k + 1 := fromRoots_bound b b0 bn _ l (by omega)
      (fun u hu => Nat.le_succ_of_le (hmem u (List.mem_append_left _ hu)))
    have hr : 2 * b (fromRoots r) ≤ k + 1 := fromRoots_bound b b0 bn _ r (by omega)
      (fun u hu => Nat.le_succ_of_le (hmem u (by simp [hu])))
    constructor
    · simp only [Cut.child, List.length_cons, List.length_append, List.length_nil]
      omega
    · intro u hu
      simp only [Cut.child, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | hu | rfl
      · exact hl
      · have := hb.2 u hu
        omega
      · exact hr

private theorem short_child (c : Cut) : secondShort c.child = firstShort c.left := by
  cases c
  simp [Cut.child, secondShort, roots_fromRoots]

private theorem length_cuts (s : List Forest) : (cuts s).length = s.length := by
  induction s with
  | nil => rfl
  | cons t s ih => simp [cuts, ih]

private theorem count_short_cuts (s : List Forest) :
    ((cuts s).filter (fun c => secondShort c.child == 1)).length =
      firstShort s * (s.length - 1) := by
  cases s with
  | nil => simp [cuts, firstShort]
  | cons t s =>
    simp only [cuts, short_child, firstShort, List.filter_cons, List.length_cons,
      Nat.add_sub_cancel, beq_iff_eq]
    cases t with
    | nil =>
      simp [rootLeaf, List.filter_map, Function.comp_def, length_cuts]
    | node t r =>
      simp [rootLeaf, List.filter_map, Function.comp_def]

private theorem count_short_rows (ss : List (List Forest)) :
    ((((ss.flatMap fun s => (cuts s).map Cut.child).filter
      (fun t => secondShort t == 1)).length : ℕ) : ℤ) =
    (ss.map (fun s => (firstShort s : ℤ) * ((s.length - 1 : ℕ) : ℤ))).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, Nat.cast_add,
      List.map_cons, List.sum_cons, ih, add_left_inj]
    have h := congrArg (fun n : ℕ => (n : ℤ)) (count_short_cuts s)
    simpa [List.filter_map, Function.comp_def] using h

private theorem grouped_count (B : ℕ) (ss : List (List Forest))
    (hlen : ∀ s ∈ ss, s.length ≤ B) :
    (ss.map (fun s => (firstShort s : ℤ) * ((s.length - 1 : ℕ) : ℤ))).sum =
      ∑ k ∈ Finset.Icc 2 B, firstByGroups ss k * ((k - 1 : ℕ) : ℤ) := by
  induction ss with
  | nil => simp [firstByGroups]
  | cons s ss ih =>
    have hs := hlen s (by simp)
    have ht := ih (fun r hr => hlen r (by simp [hr]))
    have groupl (k : ℕ) : firstByGroups (s :: ss) k =
        (if s.length = k then (firstShort s : ℤ) else 0) + firstByGroups ss k := by
      simp [firstByGroups]
    simp only [List.map_cons, List.sum_cons, groupl, add_mul, Finset.sum_add_distrib, ← ht,
      add_left_inj]
    by_cases h2 : 2 ≤ s.length
    · have hm : s.length ∈ Finset.Icc 2 B := Finset.mem_Icc.mpr ⟨h2, hs⟩
      simp [ite_mul, hm]
    · have hz : s.length - 1 = 0 := by omega
      have he : ∀ k ∈ Finset.Icc 2 B, s.length ≠ k := by
        intro k hk
        have := (Finset.mem_Icc.mp hk).1
        omega
      rw [hz, Nat.cast_zero, mul_zero, Finset.sum_eq_zero]
      intro k hk
      simp [he k hk]

private theorem ford_count (m : ℕ) :
    ((((layouts (m+2)).filter (fun t => secondShort t == 1)).length : ℕ) : ℤ) =
      ∑ k ∈ Finset.Icc 2 ((m+4)/2), fordTriangle (m+2) k * ((k-1 : ℕ) : ℤ) := by
  have hlen (s : List Forest) (hs : s ∈ layouts (m+1)) : s.length ≤ (m+4)/2 := by
    have := layouts_bound (m+1) s hs
    omega
  exact (count_short_rows (layouts (m+1))).trans (grouped_count _ _ hlen)


/-- The exterior splitting algorithm enumerates the connected rainbow matchings. -/
def H1 : Prop :=
  ∀ n s o, s ∈ layouts n ↔ Forest.weight s = n + 1 ∧ connectedAt s o

/-- The doubled seed enumerates upper matchings connected over the two
central short lower arcs. -/
def H2 : Prop :=
  ∀ m s, s ∈ doubled m ↔ Forest.weight s = m + 2 ∧ connectedWith twoShort s 0

/-- Removing the second short upper arch, joining its two lower partners,
and rotating by minus (M−1) gives this bijection, where M = m+2. -/
def H3 : Prop :=
  ∀ m : ℕ, Nonempty
    ({s : List Forest // Forest.weight s = m + 2 ∧ connectedWith twoShort s 0} ≃
     {s : List Forest // Forest.weight s = m + 3 ∧ connectedAt s 0 ∧ secondShort s = 1})

theorem doubled_count (h₁ : H1) (h₂ : H2) (h₃ : H3) (m : ℕ) :
    (doubled m).length = ((layouts (m+2)).filter (fun t => secondShort t == 1)).length := by
  classical
  let d := (doubled m).toFinset
  let f := ((layouts (m+2)).filter (fun t => secondShort t == 1)).toFinset
  let ed : ↥d ≃ {s : List Forest // Forest.weight s = m+2 ∧ connectedWith twoShort s 0} :=
    Equiv.subtypeEquivRight fun s => by simpa [d] using h₂ m s
  let ef : ↥f ≃ {s : List Forest // Forest.weight s = m+3 ∧ connectedAt s 0 ∧ secondShort s = 1} :=
    Equiv.subtypeEquivRight fun s => by
      change s ∈ ((layouts (m+2)).filter (fun t => secondShort t == 1)).toFinset ↔ _
      simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq, h₁ (m+2) s 0]
      tauto
  have hd := (generations_nodup m).2
  have hf := (generations_nodup (m+2)).1.filter (fun t => secondShort t == 1)
  calc
    (doubled m).length = d.card := (List.toFinset_card_of_nodup hd).symm
    _ = f.card := by
      simpa using Fintype.card_congr ((ed.trans (Classical.choice (h₃ m))).trans ef.symm)
    _ = _ := List.toFinset_card_of_nodup hf

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a354387.main := by
  intro hconn hdouble hbijection
  have hc := doubled_count hconn hdouble hbijection
  refine ⟨generations_nodup, hconn, hc, fun m => ?_⟩
  rw [hc m]
  exact ford_count m

end OMA.R_oeis_a354387_R1
