import OMAStatements.S_mo_142344

namespace OMA.S_mo_142344
open Finset SimpleGraph

private def edges (b : Bool) : List (ℕ × ℕ) :=
  if b then
    [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,7),
      (2,3),(2,4),(2,6),(2,7),(3,7),(4,7),(5,6),(5,7),(6,7)]
  else
    [(0,1),(0,2),(0,3),(0,4),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,5),
      (2,7),(3,4),(3,5),(3,6),(3,7),(4,7),(5,6),(5,7),(6,7)]

private def e (b : Bool) (i j : Fin 8) : Bool :=
  (edges b).contains (min i.val j.val, max i.val j.val)

private theorem e_sym (b : Bool) (i j : Fin 8) : e b i j = e b j i := by
  simp only [e, min_comm i.val j.val, max_comm i.val j.val]
private theorem e_irrefl : ∀ (b : Bool) (i : Fin 8), e b i i = false := by decide

private abbrev V (m : ℕ) := Option (Fin m × Fin 8)
private def adj (b : Bool) (m : ℕ) : V m → V m → Bool
  | none, none => false
  | none, some _ => true
  | some _, none => true
  | some (i,x), some (j,y) => (i == j) && e b x y

private def graph (b : Bool) (m : ℕ) : SimpleGraph (V m) where
  Adj u v := adj b m u v = true
  symm := ⟨by
    rintro ( _ | ⟨i,x⟩) ( _ | ⟨j,y⟩) h <;> try simpa [adj] using h
    simpa [adj, e_sym b x y, eq_comm (a := i) (b := j)] using h⟩
  loopless := ⟨by rintro (_ | ⟨i,x⟩) <;> simp [adj, e_irrefl]⟩

private instance (b : Bool) (m : ℕ) : DecidableRel (graph b m).Adj :=
  fun u v => inferInstanceAs (Decidable (adj b m u v = true))

private theorem connected (b : Bool) (m : ℕ) : (graph b m).Connected := by
  apply Connected.of_isUniversal (v := none)
  rintro (_ | w) hw
  · exact (hw rfl).elim
  · rfl

private def sig (b : Bool) (x y : Fin 8) : ℕ :=
  if x = y then 0 else if e b x y then 1 else 2

private theorem dist12 (b : Bool) (m : ℕ) (x y : Fin m × Fin 8) :
    (graph b m).dist (some x) (some y) =
      if x.1 = y.1 then sig b x.2 y.2 else 2 := by
  rcases x with ⟨i,x⟩; rcases y with ⟨j,y⟩
  have hu : (graph b m).Adj (some (i,x)) none := rfl
  have hv : (graph b m).Adj none (some (j,y)) := rfl
  have hle : (graph b m).dist (some (i,x)) (some (j,y)) ≤ 2 :=
    dist_le (Walk.cons hu (.cons hv .nil))
  by_cases h : i = j
  · subst j
    by_cases hy : x = y
    · subst y; simp [sig]
    · cases he : e b x y
      · have ha : ¬ (graph b m).Adj (some (i,x)) (some (i,y)) := by
          change ¬ adj b m _ _ = true; simp [adj, he]
        have hn : (some (i,x) : V m) ≠ some (i,y) := by simp [hy]
        have := (connected b m).one_lt_dist_of_ne_of_not_adj hn ha
        simpa [sig, hy, he] using (show (graph b m).dist (some (i,x)) (some (i,y)) = 2 by omega)
      · have ha : (graph b m).Adj (some (i,x)) (some (i,y)) := by
          change adj b m _ _ = true; simp [adj, he]
        simpa [sig, hy, he] using dist_eq_one_iff_adj.mpr ha
  · have ha : ¬ (graph b m).Adj (some (i,x)) (some (j,y)) := by
      change ¬ adj b m _ _ = true; simp [adj, h]
    have hn : (some (i,x) : V m) ≠ some (j,y) := by simp [h]
    have := (connected b m).one_lt_dist_of_ne_of_not_adj hn ha
    simpa [h] using (show (graph b m).dist (some (i,x)) (some (j,y)) = 2 by omega)

private def smallSet : Finset (Fin 8) := {1,4,5}

set_option maxHeartbeats 2500000 in
private theorem lowTriple (a b c : Fin 8) (hab : a < b) (hbc : b < c) :
    ∃ x y : Fin 8, x ≠ y ∧ ∀ s ∈ ({a,b,c} : Finset (Fin 8)), sig false x s = sig false y s := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> (try contradiction) <;> decide

private theorem lowLocal (S : Finset (Fin 8)) (_hS : S ∈ (univ : Finset (Fin 8)).powerset)
    (h : S.card ≤ 3) : ∃ x y : Fin 8, x ≠ y ∧ ∀ s ∈ S, sig false x s = sig false y s := by
  obtain ⟨T, hST, _, hT⟩ := exists_subsuperset_card_eq (subset_univ S) h (show 3 ≤ (univ : Finset (Fin 8)).card by decide)
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hT
  suffices H : ∃ a' b' c' : Fin 8, a' < b' ∧ b' < c' ∧
      ({a,b,c} : Finset (Fin 8)) = {a',b',c'} by
    obtain ⟨a',b',c',ha,hb,he⟩ := H
    obtain ⟨x,y,hxy,hs⟩ := lowTriple a' b' c' ha hb
    exact ⟨x,y,hxy,fun w hw => hs w (he ▸ hST hw)⟩
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hac with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hbc with h₃ | h₃
  · exact ⟨a,b,c,h₁,h₃,rfl⟩
  · exact ⟨a,c,b,h₂,h₃,by ext; simp [or_left_comm, or_comm]⟩
  · omega
  · exact ⟨c,a,b,h₂,h₁,by ext; simp [or_left_comm, or_comm]⟩
  · exact ⟨b,a,c,h₁,h₂,by ext; simp [or_left_comm, or_comm]⟩
  · omega
  · exact ⟨b,c,a,h₃,h₂,by ext; simp [or_left_comm, or_comm]⟩
  · exact ⟨c,b,a,h₃,h₁,by ext; simp [or_left_comm, or_comm]⟩
private theorem highLocal : ∀ x y : Fin 8, x ≠ y →
    ∃ s ∈ smallSet, sig true x s ≠ sig true y s := by decide
private theorem dominates : ∀ x : Fin 8, ∃ s ∈ smallSet, sig true x s ≠ 2 := by decide
private theorem cardSmall : smallSet.card = 3 := by decide

private def emb {m : ℕ} (i : Fin m) : Fin 8 ↪ V m :=
  ⟨fun x => some (i,x), by intro x y h; simpa using h⟩

private theorem lower {m : ℕ} {S : Finset (V m)} (hS : Resolves (graph false m) S) :
    4*m ≤ S.card := by
  classical
  let F (i : Fin m) := (univ : Finset (Fin 8)).filter fun x => some (i,x) ∈ S
  have hF (i : Fin m) : 4 ≤ (F i).card := by
    by_contra h
    obtain ⟨x,y,hxy,he⟩ := lowLocal (F i) (mem_powerset.mpr (subset_univ _)) (by omega)
    obtain ⟨s,hs,hd⟩ := hS (some (i,x)) (some (i,y)) (by simp [hxy])
    cases s with
    | none =>
      exact hd ((dist_eq_one_iff_adj.mpr (show (graph false m).Adj (some (i,x)) none by rfl)).trans
        (dist_eq_one_iff_adj.mpr (show (graph false m).Adj (some (i,y)) none by rfl)).symm)
    | some w =>
      rcases w with ⟨j,s⟩
      rw [dist12, dist12] at hd
      by_cases hij : i = j
      · subst j; exact hd (by simpa using he s (mem_filter.mpr ⟨mem_univ _, hs⟩))
      · exact hd (by simp [hij])
  let fs (i : Fin m) := (F i).map (emb i)
  have hh : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fs := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨u, _, rfl⟩ := mem_map.mp hi
    obtain ⟨v, _, hv⟩ := mem_map.mp hj
    change some (j,v) = some (i,u) at hv
    exact hij (congrArg Prod.fst (Option.some.inj hv)).symm
  have hsub : univ.biUnion fs ⊆ S := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hv).2
  have hn : ∑ i : Fin m, 4 ≤ ∑ i : Fin m, (fs i).card :=
    sum_le_sum (fun i _ => by simpa [fs] using hF i)
  have hh' := card_le_card hsub
  rw [card_biUnion hh] at hh'
  simpa [Nat.mul_comm] using hn.trans hh'

private theorem upper (m : ℕ) : ∃ T, Resolves (graph true m) T ∧ T.card = 3*m+1 := by
  classical
  let U := univ.biUnion (fun i : Fin m => smallSet.map (emb i))
  have hnone : none ∉ U := by simp [U, emb]
  have hmem (i : Fin m) (s : Fin 8) (hs : s ∈ smallSet) : some (i,s) ∈ U :=
    mem_biUnion.mpr ⟨i, mem_univ _, mem_map.mpr ⟨s, hs, rfl⟩⟩
  refine ⟨insert none U, ?_, ?_⟩
  · rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩) hxy
    · exact (hxy rfl).elim
    · refine ⟨none, mem_insert_self _ _, ?_⟩
      simp [dist_eq_one_iff_adj.mpr (show (graph true m).Adj (some (j,y)) none by rfl)]
    · refine ⟨none, mem_insert_self _ _, ?_⟩
      simp [dist_eq_one_iff_adj.mpr (show (graph true m).Adj (some (i,x)) none by rfl)]
    · by_cases hij : i = j
      · subst j
        obtain ⟨s, hs, hd⟩ := highLocal x y (by simpa using hxy)
        exact ⟨some (i,s), mem_insert_of_mem (hmem i s hs), by simpa only [dist12, if_pos rfl]⟩
      · obtain ⟨s, hs, hd⟩ := dominates x
        exact ⟨some (i,s), mem_insert_of_mem (hmem i s hs), by simpa [dist12, Ne.symm hij] using hd⟩
  · have hh : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i => smallSet.map (emb i)) := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro x hi hj
      obtain ⟨u, _, rfl⟩ := mem_map.mp hi
      obtain ⟨v, _, hv⟩ := mem_map.mp hj
      change some (j,v) = some (i,u) at hv
      exact hij (congrArg Prod.fst (Option.some.inj hv)).symm
    rw [card_insert_of_notMem hnone, show U.card = _ from card_biUnion hh]
    simp [cardSmall, Nat.mul_comm]

private def qi (i j : Fin 8) : ℤ :=
  (if i.val < 4 ∧ j.val < 4 then 1 else 0) +
    if i = j then (if i.val < 4 then -2 else 2) else 0
private def ai (b : Bool) (i j : Fin 8) : ℤ := if e b i j then 1 else 0
private def q (i j : Fin 8) : ℚ := (qi i j : ℚ) / 2
private def a (b : Bool) (i j : Fin 8) : ℚ := ai b i j

private theorem localQi : ∀ i j : Fin 8,
    ∑ x : Fin 8, qi i x * qi x j = if i = j then 4 else 0 := by decide
private theorem leftQi : ∀ j : Fin 8, ∑ x : Fin 8, qi x j = 2 := by decide
private theorem rightQi : ∀ i : Fin 8, ∑ x : Fin 8, qi i x = 2 := by decide
private theorem intertwinesi : ∀ i j : Fin 8,
    ∑ x : Fin 8, qi i x * ai false x j = ∑ x : Fin 8, ai true i x * qi x j := by decide

private theorem localQ (i j : Fin 8) :
    ∑ x : Fin 8, q i x * q x j = if i = j then 1 else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (localQi i j)
  simp only [Int.cast_sum, Int.cast_mul] at h
  simp only [q, div_mul_div_comm, ← Finset.sum_div, h]
  split <;> norm_num at *
private theorem leftQ (j : Fin 8) : ∑ x : Fin 8, q x j = 1 := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (leftQi j)
  simpa [q, ← Finset.sum_div, show (∑ x : Fin 8, (qi x j : ℚ)) = 2 by exact_mod_cast leftQi j]
private theorem rightQ (i : Fin 8) : ∑ x : Fin 8, q i x = 1 := by
  simpa [q, ← Finset.sum_div, show (∑ x : Fin 8, (qi i x : ℚ)) = 2 by exact_mod_cast rightQi i]
private theorem intertwines (i j : Fin 8) :
    ∑ x : Fin 8, q i x * a false x j = ∑ x : Fin 8, a true i x * q x j := by
  have h (x : Fin 8) : q i x * a false x j = ((qi i x : ℚ) * (ai false x j : ℚ)) / 2 := by
    unfold q a
    ring
  have h' (x : Fin 8) : a true i x * q x j = ((ai true i x : ℚ) * (qi x j : ℚ)) / 2 := by
    unfold q a
    ring
  simp_rw [h, h']
  rw [← Finset.sum_div, ← Finset.sum_div]
  have ht : (∑ x : Fin 8, (qi i x : ℚ) * (ai false x j : ℚ)) =
      ∑ x : Fin 8, (ai true i x : ℚ) * (qi x j : ℚ) := by exact_mod_cast intertwinesi i j
  rw [ht]

private def Q (m : ℕ) : Matrix (V m) (V m) ℚ
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some (i,x), some (j,y) => if i = j then q x y else 0

private abbrev A (b : Bool) (m : ℕ) : Matrix (V m) (V m) ℚ := (graph b m).adjMatrix ℚ
private theorem Ann (b : Bool) (m : ℕ) : A b m none none = 0 := rfl
private theorem Ans (b : Bool) (m : ℕ) (j : Fin m × Fin 8) : A b m none (some j) = 1 := rfl
private theorem Asn (b : Bool) (m : ℕ) (i : Fin m × Fin 8) : A b m (some i) none = 1 := rfl
private theorem Ass (b : Bool) (m : ℕ) (i j : Fin m) (x y : Fin 8) :
    A b m (some (i,x)) (some (j,y)) = if i = j then a b x y else 0 := by
  change (if adj b m (some (i,x)) (some (j,y)) = true then (1 : ℚ) else 0) = _
  by_cases h : i = j <;> simp [adj, h, a, ai]

private theorem rowSum {m : ℕ} (i j : Fin m) (f g : Fin 8 → ℚ) :
    (∑ z : Fin m, ∑ y : Fin 8,
      (if i = z then f y else 0) * (if z = j then g y else 0)) =
      if i = j then ∑ y : Fin 8, f y * g y else 0 := by
  classical
  calc
    _ = ∑ z : Fin m, if z = i then (if i = j then ∑ y : Fin 8, f y * g y else 0) else 0 := by
      apply sum_congr rfl
      intro z _
      by_cases hz : z = i
      · subst z; by_cases hij : i = j <;> simp [hij]
      · simp [hz, Ne.symm hz]
    _ = _ := by simp

private theorem Qsq (m : ℕ) : Q m * Q m = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type, Matrix.one_apply]
  rcases u with (_ | ⟨i,x⟩) <;> rcases v with (_ | ⟨j,y⟩)
  · simp [Q]
  · simp [Q]
  · simp [Q]
  · simp only [Q, zero_mul, zero_add]
    rw [rowSum, localQ]
    by_cases h : i = j <;> simp [h]

private theorem QA (m : ℕ) : Q m * A false m = A true m * Q m := by
  ext u v
  simp only [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_prod_type]
  rcases u with (_ | ⟨i,x⟩) <;> rcases v with (_ | ⟨j,y⟩)
  · simp [Q, Ann, Ans, Asn]
  · simp only [Q, Ann, Ans, Asn, one_mul, zero_mul, zero_add, sum_const_zero, add_zero]
    have h (z : Fin m) : (∑ w : Fin 8, if z = j then q w y else 0) = if z = j then 1 else 0 := by
      by_cases hz : z = j <;> simp [hz, leftQ]
    simp_rw [h]
    simp
  · simp only [Q, Ann, Ans, Asn, mul_one, mul_zero, zero_add, sum_const_zero, add_zero]
    have h (z : Fin m) : (∑ w : Fin 8, if i = z then q x w else 0) = if i = z then 1 else 0 := by
      by_cases hz : i = z <;> simp [hz, rightQ]
    simp_rw [h]
    simp
  · simp only [Q, Ass, Asn, Ans, zero_mul, mul_zero, zero_add, rowSum, intertwines]

private theorem cospectral (m : ℕ) : (A false m).charpoly = (A true m).charpoly := by
  have h₁ : Q m * (Q m * A false m) = A false m := by rw [← mul_assoc, Qsq, one_mul]
  have h₂ : (Q m * A false m) * Q m = A true m := by rw [QA, mul_assoc, Qsq, mul_one]
  rw [← h₁, ← h₂]
  exact Matrix.charpoly_mul_comm _ _

end OMA.S_mo_142344

open OMA.S_mo_142344 in
theorem OMA.solution : type_of% @OMA.S_mo_142344.main := by
  intro k
  exact ⟨graph false (k+1), graph true (k+1), inferInstance, inferInstance,
    connected false _, connected true _, cospectral _, fun _ h => lower h, upper _⟩
