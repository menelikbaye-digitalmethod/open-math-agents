import OMAStatements.S_oeis_a144406

/-!
A composition admitted by the bound n+1 but excluded by n contains a unique
part n+1 when its sum is n+1+j with j ≤ n. Replace that part by a marked 1.
The resulting composition of j+1, with its marked index, recovers the original.

Sources: https://oeis.org/A144406 and https://oeis.org/A045623
-/

namespace A144406

open OMA.S_oeis_a144406
open scoped BigOperators

private theorem mem_bounded {n k : ℕ} {l : List ℕ} :
    l ∈ boundedComps n k ↔ l.sum = k ∧ ∀ a ∈ l, 1 ≤ a ∧ a ≤ n := by
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases k with
    | zero =>
      rw [boundedComps]
      constructor
      · intro hl
        obtain rfl := Finset.mem_singleton.mp hl
        simp
      · rintro ⟨hs, hp⟩
        apply Finset.mem_singleton.mpr
        cases l with
        | nil => rfl
        | cons a l =>
          have ha := (hp a (by simp)).1
          simp only [List.sum_cons] at hs
          omega
    | succ k =>
      rw [boundedComps]
      constructor
      · intro h
        obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hp₁, hpmin⟩ := Finset.mem_Icc.mp hp
        obtain ⟨hp₂, hp₃⟩ := le_min_iff.mp hpmin
        rw [dif_pos hp₁] at h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
        have hlt : k + 1 - p < k + 1 := by omega
        obtain ⟨hs, hr⟩ := (ih _ hlt).mp hl
        refine ⟨by simp only [List.sum_cons]; omega, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨hp₁, hp₂⟩
        · exact hr a ha
      · rintro ⟨hs, hparts⟩
        cases l with
        | nil => simp at hs
        | cons p l =>
          obtain ⟨hp₁, hp₂⟩ := hparts p (by simp)
          simp only [List.sum_cons] at hs
          have hp₃ : p ≤ k + 1 := by omega
          have hlt : k + 1 - p < k + 1 := by omega
          refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp₁, le_min hp₂ hp₃⟩, ?_⟩
          rw [dif_pos hp₁]
          refine Finset.mem_image.mpr ⟨l, (ih _ hlt).mpr ⟨by omega, ?_⟩, rfl⟩
          exact fun a ha => hparts a (List.mem_cons_of_mem _ ha)

private theorem bounded_mono {a b k : ℕ} (h : a ≤ b) :
    boundedComps a k ⊆ boundedComps b k := by
  intro l hl
  obtain ⟨hs, hp⟩ := mem_bounded.mp hl
  exact mem_bounded.mpr ⟨hs, fun x hx => ⟨(hp x hx).1, (hp x hx).2.trans h⟩⟩

private theorem rows_agree {n k : ℕ} (hk : k ≤ n) :
    a144406Array (n + 1) k = a144406Array n k := by
  unfold a144406Array
  congr 1
  apply Finset.Subset.antisymm ?_ (bounded_mono (Nat.le_succ n))
  intro l hl
  obtain ⟨hs, hp⟩ := mem_bounded.mp hl
  refine mem_bounded.mpr ⟨hs, fun a ha => ⟨(hp a ha).1, ?_⟩⟩
  exact (List.le_sum_of_mem ha).trans (hs ▸ hk)

private theorem replace_sum {l : List ℕ} {i a : ℕ} (hi : l[i]? = some a) (b : ℕ) :
    (l.set i b).sum + a = l.sum + b := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero =>
      have hx : x = a := by simpa using hi
      simp only [List.set, List.sum_cons]
      omega
    | succ i =>
      have hi' : l[i]? = some a := by simpa using hi
      have hs := ih hi'
      simp only [List.set, List.sum_cons]
      omega

private theorem replace_revert {l : List ℕ} {i a : ℕ} (hi : l[i]? = some a) (b : ℕ) :
    (l.set i b).set i a = l := by
  obtain ⟨hi', ha⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.set_set, ← ha, List.set_getElem_self]

private theorem unique_large {l : List ℕ} {n j i k : ℕ} (hj : j ≤ n)
    (hs : l.sum = n + 1 + j) (hi : l[i]? = some (n + 1)) (hk : l[k]? = some (n + 1)) :
    i = k := by
  by_contra h
  have hl : (l.set i 0)[k]? = some (n + 1) := by simpa [List.getElem?_set_ne h] using hk
  have hbig := List.le_sum_of_mem (List.mem_of_getElem? hl)
  have hsum := replace_sum hi 0
  omega

private def marks (j : ℕ) : Finset (Σ l : List ℕ, Fin l.length) :=
  (boundedComps (j + 1) (j + 1)).sigma fun l =>
    Finset.univ.filter fun i : Fin l.length => l[i] = 1

private theorem mem_marks {j : ℕ} (p : Σ l : List ℕ, Fin l.length) :
    p ∈ marks j ↔ p.1 ∈ boundedComps (j + 1) (j + 1) ∧ p.1[p.2.val]? = some 1 := by
  rcases p with ⟨l, i⟩
  simp [marks]

private theorem card_marks (j : ℕ) : (marks j).card = a045623 j := by
  rw [marks, Finset.card_sigma, a045623]
  refine Finset.sum_congr rfl ?_
  intro l _
  have h := Fin.card_filter_univ_eq_vector_get_eq_count 1 (⟨l, rfl⟩ : List.Vector ℕ l.length)
  exact h

private def newComps (n j : ℕ) : Finset (List ℕ) :=
  boundedComps (n + 1) (n + 1 + j) \ boundedComps n (n + 1 + j)

private theorem marked_eq_new {n j : ℕ} (hj : j ≤ n) :
    (marks j).card = (newComps n j).card := by
  let f : (Σ l : List ℕ, Fin l.length) → List ℕ := fun p => p.1.set p.2.val (n + 1)
  have hf : ∀ p ∈ marks j, f p ∈ newComps n j := by
    rintro ⟨l, i⟩ hp
    obtain ⟨hc, hi⟩ := (mem_marks _).mp hp
    obtain ⟨hs, hparts⟩ := mem_bounded.mp hc
    have hsum := replace_sum hi (n + 1)
    change l.sum = j + 1 at hs
    change (l.set i.val (n + 1)).sum + 1 = l.sum + (n + 1) at hsum
    change l.set i.val (n + 1) ∈ newComps n j
    refine Finset.mem_sdiff.mpr ⟨mem_bounded.mpr ⟨by omega, ?_⟩, ?_⟩
    · intro a ha
      rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · exact ⟨(hparts a ha).1, (hparts a ha).2.trans (by omega)⟩
      · omega
    · intro ho
      have hb := (mem_bounded.mp ho).2 _ (List.mem_set i.isLt (n + 1))
      omega
  refine Finset.card_bij (fun p _ => f p) hf ?_ ?_
  · rintro ⟨l, i⟩ hi ⟨m, k⟩ hk e
    have hi₁ := ((mem_marks _).mp hi).2
    have hk₁ := ((mem_marks _).mp hk).2
    have hs := (mem_bounded.mp (Finset.mem_sdiff.mp (hf _ hi)).1).1
    change l.set i.val (n + 1) = m.set k.val (n + 1) at e
    have hI : (l.set i.val (n + 1))[i.val]? = some (n + 1) :=
      List.getElem?_set_self i.isLt
    have hK : (m.set k.val (n + 1))[k.val]? = some (n + 1) :=
      List.getElem?_set_self k.isLt
    rw [← e] at hK
    have hidx := unique_large hj hs hI hK
    have hl : l = m := by
      calc
        l = (l.set i.val (n + 1)).set i.val 1 := (replace_revert hi₁ _).symm
        _ = (m.set k.val (n + 1)).set k.val 1 := by rw [e, hidx]
        _ = m := replace_revert hk₁ _
    subst m
    obtain rfl : i = k := Fin.ext hidx
    rfl
  · intro l hl
    obtain ⟨hnew, hold⟩ := Finset.mem_sdiff.mp hl
    obtain ⟨hs, hp⟩ := mem_bounded.mp hnew
    have hlarge : n + 1 ∈ l := by
      by_contra hn
      apply hold
      refine mem_bounded.mpr ⟨hs, fun a ha => ⟨(hp a ha).1, ?_⟩⟩
      have hne : a ≠ n + 1 := fun h => hn (h ▸ ha)
      have := (hp a ha).2
      omega
    let i := l.idxOf (n + 1)
    have hi : i < l.length := List.idxOf_lt_length_iff.mpr hlarge
    let m := l.set i 1
    let k : Fin m.length := ⟨i, by simpa [m] using hi⟩
    have hi' : l[i]? = some (n + 1) := List.getElem?_idxOf hlarge
    have hs' : m.sum = j + 1 := by
      have hm := replace_sum hi' 1
      change m.sum + (n + 1) = l.sum + 1 at hm
      omega
    refine ⟨⟨m, k⟩, (mem_marks _).mpr ⟨mem_bounded.mpr ⟨hs', ?_⟩, ?_⟩, ?_⟩
    · intro a ha
      refine ⟨?_, (List.le_sum_of_mem ha).trans_eq hs'⟩
      rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · exact (hp a ha).1
      · omega
    · exact List.getElem?_set_self hi
    · exact replace_revert hi' 1

private theorem stable_difference {j n : ℕ} (hj : j ≤ n) :
    a144406Array (n + 1) (n + 1 + j) - a144406Array n (n + 1 + j) = a045623 j := by
  unfold a144406Array
  rw [← Finset.card_sdiff_of_subset (bounded_mono (Nat.le_succ n))]
  exact (marked_eq_new hj).symm.trans (card_marks j)

end A144406

open OMA.S_oeis_a144406 in
theorem OMA.solution : type_of% @OMA.S_oeis_a144406.main := by
  refine ⟨fun _ _ _ hk => A144406.rows_agree hk, fun _ _ _ hj => A144406.stable_difference hj, ?_⟩
  intro j
  have he : (fun n => ((a144406Array (n + 1) (n + 1 + j) : ℤ) -
      (a144406Array n (n + 1 + j) : ℤ)).natAbs) =ᶠ[Filter.atTop] (fun _ => a045623 j) := by
    filter_upwards [Filter.eventually_ge_atTop j] with n hn
    have hle : a144406Array n (n + 1 + j) ≤ a144406Array (n + 1) (n + 1 + j) :=
      Finset.card_le_card (A144406.bounded_mono (Nat.le_succ n))
    rw [← Int.ofNat_sub hle, Int.natAbs_natCast, A144406.stable_difference hn]
  exact (Filter.tendsto_congr' he).mpr tendsto_const_nhds
