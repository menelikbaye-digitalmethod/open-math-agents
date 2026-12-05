import OMAStatements.S_oeis_a275972

/-!
# Strict knapsack partitions: reduction by cardinality

The contribution of all partitions having at most three parts already satisfies
the full adjacent parity pattern, including strictness at positive even totals.
Increasing the largest part maps a positive even total to the next odd total;
a triple in this odd total cannot have its largest part equal the sum of the
other two. The extra two-part partition with consecutive parts supplies
strictness. For the preceding odd total, decreasing the largest part works
unless the two largest parts of a triple are consecutive. In the exceptional
case a triple (x,y,y+1) has x=2a-1, a≥2, and is mapped to (a,y,y+a-1).
It occupies an otherwise unused target because its ordinary preimage
(a,y,y+a) would have equal subset sums. This proves injectivity.
The remaining hypotheses only concern cardinalities at least four.
-/

namespace OMA.R_oeis_a275972_R1

set_option maxHeartbeats 4000000 in
/-- The complete contribution of strict partitions of size at most three obeys the conjectured adjacent inequalities. -/
theorem small_main : ∀ n : ℕ,
    (((Finset.Icc 1 (n)).powerset.filter (fun s =>
    s.sum id = (n) ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card ≤ 3)).card <
    (((Finset.Icc 1 (n+1)).powerset.filter (fun s =>
    s.sum id = (n+1) ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card ≤ 3)).card ↔ Even n ∧ 0 < n := by
  let Good (s : Finset ℕ) : Prop :=
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B

  letI : DecidablePred Good := fun s => by
    dsimp [Good]
    infer_instance

  let parts (n : ℕ) : Finset (Finset ℕ) :=
    ((Finset.Icc 1 n).powerset.filter fun s => s.sum id = n ∧ Good s)

  let small (n : ℕ) : Finset (Finset ℕ) := (parts n).filter fun s => s.card ≤ 3

  let smallCount (n : ℕ) : ℕ := (small n).card

  let smallLists (n : ℕ) : Finset (List ℕ) := (small n).image (fun s => s.sort)

  have smallLists_card (n : ℕ) : (smallLists n).card = smallCount n := by
    simp only [smallLists, smallCount]
    apply Finset.card_image_of_injOn
    intro a _ b _ hab
    simpa using congrArg List.toFinset hab

  have mem_small {n : ℕ} {s : Finset ℕ} :
      s ∈ small n ↔ s ⊆ Finset.Icc 1 n ∧ s.sum id = n ∧ Good s ∧ s.card ≤ 3 := by
    simp only [small, parts, Finset.mem_filter, Finset.mem_powerset]
    tauto

  have good_singleton {x : ℕ} (hx : 0 < x) : Good {x} := by
    intro A hA B hB h
    rw [Finset.mem_powerset, Finset.subset_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp_all

  have good_pair {x y : ℕ} (hx : 0 < x) (hxy : x < y) : Good {x,y} := by
    intro A hA B hB h
    have hne : x ≠ y := by omega
    have ass : ∀ T ∈ ({x,y} : Finset ℕ).powerset,
        T = ∅ ∨ T = {x} ∨ T = {y} ∨ T = {x,y} := by
      intro T hT
      simp only [Finset.powerset_insert, Finset.mem_union, Finset.mem_image] at hT
      aesop
    rcases ass A hA with rfl | rfl | rfl | rfl <;>
      rcases ass B hB with rfl | rfl | rfl | rfl <;>
      simp [Finset.sum_insert, hne] at h ⊢ <;> try omega

  have good_triple {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
      (hbad : x+y ≠ z) : Good {x,y,z} := by
    intro A hA B hB h
    have hxy' : x ≠ y := by omega
    have hxz' : x ≠ z := by omega
    have hyz' : y ≠ z := by omega
    have ass : ∀ T ∈ ({x,y,z} : Finset ℕ).powerset,
        T = ∅ ∨ T = {x} ∨ T = {y} ∨ T = {z} ∨
        T = {x,y} ∨ T = {x,z} ∨ T = {y,z} ∨ T = {x,y,z} := by
      intro T hT
      simp only [Finset.powerset_insert, Finset.mem_union, Finset.mem_image] at hT
      aesop
    rcases ass A hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ass B hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Finset.sum_insert, hxy', hxz', hyz'] at h ⊢ <;> try omega

  have triple_not_sum {x y z : ℕ} (hxy : x < y) (_hyz : y < z)
      (h : Good {x,y,z}) : x+y ≠ z := by
    intro he
    have hm : ({x,y} : Finset ℕ) ∈ ({x,y,z} : Finset ℕ).powerset := by
      rw [Finset.mem_powerset]
      simp
    have hm' : ({z} : Finset ℕ) ∈ ({x,y,z} : Finset ℕ).powerset := by
      rw [Finset.mem_powerset]
      simp
    have he' : ({x,y} : Finset ℕ).sum id = ({z} : Finset ℕ).sum id := by
      simpa [Finset.sum_insert, show x ≠ y by omega] using he
    have hc := congrArg Finset.card (h _ hm _ hm' he')
    simp [show x ≠ y by omega] at hc

  have sort_pair {x y : ℕ} (hxy : x < y) :
      ({x,y} : Finset ℕ).sort = [x,y] := by
    rw [Finset.sort_insert (r := (· ≤ ·))]
    · simp
    · simp; omega
    · simp; omega

  have sort_triple {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
      ({x,y,z} : Finset ℕ).sort = [x,y,z] := by
    rw [Finset.sort_insert (r := (· ≤ ·))]
    · rw [sort_pair hyz]
    · simp; omega
    · simp; omega

  have mem_list_single {x n : ℕ} (hx : 0 < x) (he : x = n) :
      [x] ∈ smallLists n := by
    apply Finset.mem_image.mpr
    refine ⟨{x}, ?_, by simp⟩
    apply mem_small.mpr
    refine ⟨?_, ?_, good_singleton hx, by simp⟩
    · simp; omega
    · simpa using he

  have mem_list_pair {x y n : ℕ} (hx : 0 < x) (hxy : x < y)
      (he : x+y = n) : [x,y] ∈ smallLists n := by
    apply Finset.mem_image.mpr
    refine ⟨{x,y}, ?_, sort_pair hxy⟩
    apply mem_small.mpr
    refine ⟨?_, ?_, good_pair hx hxy, ?_⟩
    · simp [Finset.insert_subset_iff]; omega
    · simpa [Finset.sum_insert, show x ≠ y by omega] using he
    · simp [show x ≠ y by omega]

  have mem_list_triple {x y z n : ℕ} (hx : 0 < x) (hxy : x < y)
      (hyz : y < z) (he : x+y+z = n) (hbad : x+y ≠ z) :
      [x,y,z] ∈ smallLists n := by
    apply Finset.mem_image.mpr
    refine ⟨{x,y,z}, ?_, sort_triple hxy hyz⟩
    have hxy' : x ≠ y := by omega
    have hxz' : x ≠ z := by omega
    have hyz' : y ≠ z := by omega
    apply mem_small.mpr
    refine ⟨?_, ?_, good_triple hx hxy hyz hbad, ?_⟩
    · simp [Finset.insert_subset_iff]; omega
    · simp [Finset.sum_insert, hxy', hxz', hyz']; omega
    · simp [hxy', hxz', hyz']

  have smallLists_cases {l : List ℕ} {n : ℕ} (hn : 0<n)
      (hl : l ∈ smallLists n) :
      (∃ x, 0<x ∧ x=n ∧ l=[x]) ∨
      (∃ x y, 0<x ∧ x<y ∧ x+y=n ∧ l=[x,y]) ∨
      (∃ x y z, 0<x ∧ x<y ∧ y<z ∧ x+y+z=n ∧ x+y≠z ∧ l=[x,y,z]) := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hsub,hsum,hgood,hcard⟩ := mem_small.mp hs
    have hlen := Finset.length_sort (r := (· ≤ ·)) (s := s)
    have hset := Finset.sort_toFinset (r := (· ≤ ·)) s
    have horder := (Finset.sortedLT_sort s).pairwise
    generalize hl' : s.sort = l at hlen hset horder ⊢
    rcases l with _ | ⟨x,l⟩
    · simp at hset
      rw [← hset] at hsum
      simp at hsum
      omega
    rcases l with _ | ⟨y,l⟩
    · simp at hset
      rw [← hset] at hsub hsum
      simp at hsub hsum
      exact Or.inl ⟨x, by omega, hsum, rfl⟩
    rcases l with _ | ⟨z,l⟩
    · simp at hset horder
      rw [← hset] at hsub hsum
      simp [Finset.insert_subset_iff] at hsub
      have hxy : x<y := by tauto
      have hxy' : x≠y := by omega
      simp [Finset.sum_insert,hxy'] at hsum
      exact Or.inr (Or.inl ⟨x,y,by omega,hxy,hsum,rfl⟩)
    rcases l with _ | ⟨w,l⟩
    · simp at hset horder
      rw [← hset] at hsub hsum hgood
      simp [Finset.insert_subset_iff] at hsub
      have hxy : x<y := by tauto
      have hyz : y<z := by tauto
      have hxy' : x≠y := by omega
      have hxz' : x≠z := by omega
      have hyz' : y≠z := by omega
      simp [Finset.sum_insert,hxy',hxz',hyz'] at hsum
      exact Or.inr (Or.inr ⟨x,y,z,by omega,hxy,hyz,by omega,triple_not_sum hxy hyz hgood,rfl⟩)
    · simp at hlen
      omega

  let up : List ℕ → List ℕ := fun
    | [x] => [x+1]
    | [x,y] => [x,y+1]
    | [x,y,z] => [x,y,z+1]
    | l => l

  let down : List ℕ → List ℕ := fun
    | [x] => [x-1]
    | [x,y] => [x,y-1]
    | [x,y,z] => if z = y+1 then [(x+1)/2,y,y+(x+1)/2-1] else [x,y,z-1]
    | l => l

  have up_maps {n : ℕ} (hn : 0<n) (he : Even n) :
      Set.MapsTo up (smallLists n : Set (List ℕ)) (smallLists (n+1) : Set (List ℕ)) := by
    intro l hl
    have hl' : l ∈ smallLists n := hl
    rcases smallLists_cases hn hl' with ⟨x,hx,hs,rfl⟩ | ⟨x,y,hx,hxy,hs,rfl⟩ |
      ⟨x,y,z,hx,hxy,hyz,hs,hbad,rfl⟩
    · exact mem_list_single (by omega) (by omega)
    · exact mem_list_pair hx (by omega) (by omega)
    · rcases he with ⟨m,hm⟩
      exact mem_list_triple hx hxy (by omega) (by omega) (by omega)

  have up_inj {n : ℕ} (hn : 0<n) :
      Set.InjOn up (smallLists n : Set (List ℕ)) := by
    intro p hp q hq he
    have hp' : p ∈ smallLists n := hp
    have hq' : q ∈ smallLists n := hq
    rcases smallLists_cases hn hp' with ⟨x,hx,hs,rfl⟩ | ⟨x,y,hx,hxy,hs,rfl⟩ |
      ⟨x,y,z,hx,hxy,hyz,hs,hbad,rfl⟩ <;>
    rcases smallLists_cases hn hq' with ⟨a,ha,ht,rfl⟩ | ⟨a,b,ha,hab,ht,rfl⟩ |
      ⟨a,b,c,ha,hab,hbc,ht,hbad',rfl⟩ <;> simp [up] at he ⊢ <;> omega

  have down_maps {n : ℕ} (hn : 1<n) (he : Even n) :
      Set.MapsTo down (smallLists n : Set (List ℕ)) (smallLists (n-1) : Set (List ℕ)) := by
    intro l hl
    have hl' : l ∈ smallLists n := hl
    rcases he with ⟨m,hm⟩
    rcases smallLists_cases (by omega) hl' with ⟨x,hx,hs,rfl⟩ | ⟨x,y,hx,hxy,hs,rfl⟩ |
      ⟨x,y,z,hx,hxy,hyz,hs,hbad,rfl⟩
    · exact mem_list_single (by omega) (by omega)
    · exact mem_list_pair hx (by omega) (by omega)
    · by_cases hh : z=y+1
      · have hx3 : 3 ≤ x := by omega
        simp only [down,if_pos hh]
        exact mem_list_triple (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [down,if_neg hh]
        exact mem_list_triple hx hxy (by omega) (by omega) (by omega)

  have down_inj {n : ℕ} (hn : 1<n) (he : Even n) :
      Set.InjOn down (smallLists n : Set (List ℕ)) := by
    intro p hp q hq heq
    have hp' : p ∈ smallLists n := hp
    have hq' : q ∈ smallLists n := hq
    rcases he with ⟨m,hm⟩
    rcases smallLists_cases (by omega) hp' with ⟨x,hx,hs,rfl⟩ | ⟨x,y,hx,hxy,hs,rfl⟩ |
      ⟨x,y,z,hx,hxy,hyz,hs,hbad,rfl⟩ <;>
    rcases smallLists_cases (by omega) hq' with ⟨a,ha,ht,rfl⟩ | ⟨a,b,ha,hab,ht,rfl⟩ |
      ⟨a,b,c,ha,hab,hbc,ht,hbad',rfl⟩ <;> simp [down] at heq ⊢
    all_goals try omega
    all_goals split at heq <;> try simp at heq
    all_goals split at heq <;> try simp at heq <;> omega

  have small_lt_next_of_even {n : ℕ} (hn : 0<n) (he : Even n) :
      smallCount n < smallCount (n+1) := by
    rw [← smallLists_card, ← smallLists_card]
    have hm := up_maps hn he
    have hi := up_inj hn
    rw [← Finset.card_image_of_injOn hi]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.image_subset_iff.mpr hm, ?_⟩
    intro heq
    rcases he with ⟨m,hm'⟩
    have hw : [m,m+1] ∈ smallLists (n+1) :=
      mem_list_pair (by omega) (by omega) (by omega)
    rw [← heq] at hw
    obtain ⟨l,hl,hlu⟩ := Finset.mem_image.mp hw
    rcases smallLists_cases hn hl with ⟨x,hx,hs,rfl⟩ | ⟨x,y,hx,hxy,hs,rfl⟩ |
      ⟨x,y,z,hx,hxy,hyz,hs,hbad,rfl⟩ <;> simp [up] at hlu
    omega

  have small_prev_ge_of_even {n : ℕ} (hn : 1<n) (he : Even n) :
      smallCount n ≤ smallCount (n-1) := by
    rw [← smallLists_card, ← smallLists_card]
    exact Finset.card_le_card_of_injOn down (down_maps hn he) (down_inj hn he)

  have smallMain : ∀ n : ℕ, smallCount n < smallCount (n+1) ↔ Even n ∧ 0<n := by
    intro n
    rcases n with _ | n
    · decide +kernel
    constructor
    · intro h
      refine ⟨?_,by omega⟩
      by_contra hn
      have he : Even (n+1+1) := by
        rw [Nat.even_iff] at hn ⊢
        omega
      have hc := small_prev_ge_of_even (n := n+1+1) (by omega) he
      simp at hc
      omega
    · rintro ⟨he,hn⟩
      exact small_lt_next_of_even hn he


  intro n
  simpa [smallCount, small, parts, Good] using smallMain n

/-- The exact four-part contribution satisfies both adjacent comparisons.
This infinite family has a separate complete Lean proof. -/
def H1 : Prop :=
  let b4 := fun n : ℕ =>
    (((Finset.Icc 1 n).powerset.filter (fun s =>
      s.sum id = n ∧
      ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter
        (fun s => s.card = 4)).card
  ∀ n : ℕ, 0 < n → Even n → b4 n ≤ b4 (n-1) ∧ b4 n ≤ b4 (n+1)
/-- Strict partitions with at least five parts do not decrease from a positive even total to the next odd total. -/
def H2 : Prop := ∀ n : ℕ, Even n → 0 < n →
  (((Finset.Icc 1 (n)).powerset.filter (fun s =>
    s.sum id = (n) ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => 4 < s.card)).card ≤
  (((Finset.Icc 1 (n+1)).powerset.filter (fun s =>
    s.sum id = (n+1) ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => 4 < s.card)).card

/-- Strict partitions with at least five parts do not increase from an odd total to the next even total. -/
def H3 : Prop := ∀ n : ℕ, Odd n →
  (((Finset.Icc 1 (n+1)).powerset.filter (fun s =>
    s.sum id = (n+1) ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => 4 < s.card)).card ≤
  (((Finset.Icc 1 (n)).powerset.filter (fun s =>
    s.sum id = (n) ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => 4 < s.card)).card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275972.main := by
  intro h1 h2 h3
  let parts (n : ℕ) := ((Finset.Icc 1 (n)).powerset.filter (fun s =>
    s.sum id = (n) ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B))
  let smallCount (n : ℕ) := ((parts n).filter fun s => s.card ≤ 3).card
  let largeCount (n : ℕ) := ((parts n).filter fun s => 3 < s.card).card
  let fourCount (n : ℕ) := ((parts n).filter fun s => s.card = 4).card
  let remainingCount (n : ℕ) := ((parts n).filter fun s => 4 < s.card).card
  have hsplitLarge (n : ℕ) : largeCount n = fourCount n + remainingCount n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (parts n).filter (fun s => 3 < s.card)) (fun s => s.card = 4)
    have hA : ((parts n).filter (fun s => 3 < s.card)).filter (fun s => s.card = 4) =
        (parts n).filter (fun s => s.card = 4) := by
      ext s
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
    have hB : ((parts n).filter (fun s => 3 < s.card)).filter (fun s => ¬ s.card = 4) =
        (parts n).filter (fun s => 4 < s.card) := by
      ext s
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
    rw [hA, hB] at h
    exact h.symm
  have hsplit (n : ℕ) : OMA.S_oeis_a275972.a n = smallCount n + largeCount n := by
    have h := Finset.card_filter_add_card_filter_not (s := parts n) (fun s => s.card ≤ 3)
    simpa [smallCount, largeCount, Nat.not_le, parts, OMA.S_oeis_a275972.a] using h.symm
  have hs (n : ℕ) : smallCount n < smallCount (n+1) ↔ Even n ∧ 0<n := by
    simpa [smallCount, parts] using small_main n
  have h1' (n : ℕ) (he : Even n) (hn : 0<n) : largeCount n ≤ largeCount (n+1) := by
    have hfour : fourCount n ≤ fourCount (n+1) := by
      simpa [fourCount, parts] using (h1 n hn he).2
    have hrest : remainingCount n ≤ remainingCount (n+1) := by
      simpa [remainingCount, parts] using h2 n he hn
    rw [hsplitLarge, hsplitLarge]
    exact Nat.add_le_add hfour hrest
  have h2' (n : ℕ) (ho : Odd n) : largeCount (n+1) ≤ largeCount n := by
    have he : Even (n+1) := by
      rw [Nat.even_iff]
      obtain ⟨k,hk⟩ := ho
      omega
    have hfour : fourCount (n+1) ≤ fourCount n := by
      simpa [fourCount, parts] using (h1 (n+1) (by omega) he).1
    have hrest : remainingCount (n+1) ≤ remainingCount n := by
      simpa [remainingCount, parts] using h3 n ho
    rw [hsplitLarge, hsplitLarge]
    exact Nat.add_le_add hfour hrest
  intro n
  rcases n with _ | n
  · decide +kernel
  constructor
  · intro hlt
    refine ⟨?_, by omega⟩
    rcases Nat.even_or_odd (n+1) with he | ho
    · exact he
    · have he' : ¬ Even (n+1) := by
        rw [Nat.even_iff]
        obtain ⟨k,hk⟩ := ho
        omega
      have hc : smallCount (n+1+1) ≤ smallCount (n+1) := by
        by_contra hbad
        have hlt' : smallCount (n+1) < smallCount (n+1+1) := by omega
        exact he' ((hs (n+1)).mp hlt').1
      have hl := h2' (n+1) ho
      rw [hsplit, hsplit] at hlt
      exfalso
      omega
  · rintro ⟨he, hn⟩
    rw [hsplit,hsplit]
    exact Nat.add_lt_add_of_lt_of_le ((hs (n+1)).mpr ⟨he,hn⟩) (h1' (n+1) he hn)

end OMA.R_oeis_a275972_R1
