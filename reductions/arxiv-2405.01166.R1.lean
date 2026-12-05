import OMAStatements.S_arxiv_2405_01166

open OMA.S_arxiv_2405_01166
namespace OMA.R_arxiv_2405_01166_R1

/-- The explicit specialization of Chen, He and Wang's composition expansion
    to theta graphs with two paths of length three. A stored part u has size u+2. -/
def H1 : Prop :=
  let front (s : List ℕ) : ℕ := s.headD 0
  let neighbor (s : List ℕ) : ℕ := (s.drop 1).headD (front s)
  let gain (x z : ℕ) : ℚ :=
    if x = 0 then 2 * (z : ℚ) + 3 else 5 * (x : ℚ) - 1
  let loss (x z : ℕ) : ℚ :=
    if x = 0 then (if z = 0 then 2 else 4)
    else if x = 1 then 4 else if x = 2 then 6 else 10
  let ratio (x : ℕ) : ℚ := ((x : ℚ) + 2) / ((x : ℚ) + 1)
  let singleGain (x : ℕ) : ℚ := 4 * (x : ℚ) + 2
  let orderings (s : List ℕ) : Finset (List ℕ) := s.permutations.toFinset
  let pref (s : List ℕ) : ℚ := gain (front s) (neighbor s)
  let suffixCost (s : List ℕ) : ℚ := loss (front s) (neighbor s)
  let ordinary (s : List ℕ) : ℚ := ratio (front s) * (pref s - suffixCost s.reverse)
  let withOne (s : List ℕ) : ℚ := singleGain (front s) - suffixCost s.reverse
  let coefficient {n : ℕ} (l : Nat.Partition n) : ℚ :=
    let m := l.parts.count 1
    let s := ((l.parts.filter (fun i => 2 ≤ i)).toList).map (fun i => i - 2)
    let p : ℕ := (s.map (fun i => i + 1)).prod
    if m = 0 then (p : ℚ) * ∑ w ∈ orderings s, ordinary w
    else if m = 1 then (p : ℚ) * ∑ w ∈ orderings s, withOne w
    else 0
  ∀ a : ℕ, 3 ≤ a →
    chromSymm (theta a 3 3) (a + 3 + 3 - 1) =
      ∑ l : Nat.Partition (a + 3 + 3 - 1), coefficient l • eProd (a + 3 + 3 - 1) l

/-- The shortest path has length three and the next path is longer. -/
def H2 : Prop := ∀ a b : ℕ, 4 ≤ b → b ≤ a → EPositive (theta a b 3)

/-- All path lengths outside the shortest-path-three case. -/
def H3 : Prop := ∀ a b c : ℕ, b ≤ a → c ≤ b → 2 ≤ b → 1 ≤ c →
  c ≠ 3 → EPositive (theta a b c)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2405_01166.main := by
  classical
  intro formula otherThree other a b c hba hcb hb hc
  by_cases h : c = 3
  · subst c
    by_cases h' : b = 3
    · subst b
      let front (s : List ℕ) : ℕ := s.headD 0
      let neighbor (s : List ℕ) : ℕ := (s.drop 1).headD (front s)
      let gain (x z : ℕ) : ℚ :=
        if x = 0 then 2 * (z : ℚ) + 3 else 5 * (x : ℚ) - 1
      let loss (x z : ℕ) : ℚ :=
        if x = 0 then (if z = 0 then 2 else 4)
        else if x = 1 then 4 else if x = 2 then 6 else 10
      let ratio (x : ℕ) : ℚ := ((x : ℚ) + 2) / ((x : ℚ) + 1)
      have categories (x : ℕ) : x = 0 ∨ x = 1 ∨ x = 2 ∨ ∃ k, x = k + 3 := by
        by_cases h : x < 3
        · omega
        · exact Or.inr (Or.inr (Or.inr ⟨x-3, by omega⟩))
      have endpoint_pair (x z y w : ℕ) :
          0 ≤ ratio x * (gain x z - loss y w) + ratio y * (gain y w - loss x z) := by
        unfold ratio
        have hx : (0 : ℚ) < x + 1 := by positivity
        have hy : (0 : ℚ) < y + 1 := by positivity
        apply (le_of_mul_le_mul_right (a := (x : ℚ) + 1) _ hx)
        apply (le_of_mul_le_mul_right (a := (y : ℚ) + 1) _ hy)
        field_simp [ne_of_gt hx, ne_of_gt hy]
        rcases categories x with rfl | rfl | rfl | ⟨i,rfl⟩ <;>
          rcases categories y with rfl | rfl | rfl | ⟨j,rfl⟩ <;>
          rcases z with _ | z <;> rcases w with _ | w <;>
          simp [gain, loss, Nat.add_eq_zero_iff, Nat.cast_add, Nat.cast_succ] <;>
          ring_nf <;> first | positivity | norm_num | linarith
      let singleGain (x : ℕ) : ℚ := 4 * (x : ℚ) + 2
      have single_pair (x z : ℕ) :
          0 ≤ (singleGain x - loss x z) + (singleGain z - loss z x) := by
        rcases categories x with rfl | rfl | rfl | ⟨i,rfl⟩ <;>
          rcases categories z with rfl | rfl | rfl | ⟨j,rfl⟩ <;>
          simp [singleGain, loss, Nat.add_eq_zero_iff, Nat.cast_add] <;> ring_nf <;> first | positivity | norm_num | linarith
      let exchanged : List ℕ → List ℕ
        | a :: b :: t => b :: a :: t
        | s => s
      have exchange_perm (s : List ℕ) : (exchanged s).Perm s := by
        cases s with
        | nil => exact .refl _
        | cons x xs => cases xs with
          | nil => exact .refl _
          | cons y ys => exact .swap _ _ _
      have exchange_twice (s : List ℕ) : exchanged (exchanged s) = s := by
        cases s with
        | nil => rfl
        | cons x xs => cases xs <;> rfl
      have exchange_ends (s : List ℕ) :
          front (exchanged s) = neighbor s ∧ neighbor (exchanged s) = front s := by
        cases s with
        | nil => exact ⟨rfl,rfl⟩
        | cons x xs => cases xs <;> exact ⟨rfl,rfl⟩
      let orderings (s : List ℕ) : Finset (List ℕ) := s.permutations.toFinset
      have reorder (s : List ℕ) (f : List ℕ → ℚ) (h : List ℕ → List ℕ)
          (perm : ∀ w, (h w).Perm w) (inv : ∀ w, h (h w) = w) :
          (∑ w ∈ orderings s, f (h w)) = ∑ w ∈ orderings s, f w := by
        have mem : ∀ w ∈ orderings s, h w ∈ orderings s := by
          intro w hw
          simp only [orderings, List.mem_toFinset, List.mem_permutations] at hw ⊢
          exact (perm w).trans hw
        exact Finset.sum_nbij' h h mem mem (fun w _ => inv w) (fun w _ => inv w) (fun _ _ => rfl)
      let pref (s : List ℕ) : ℚ := gain (front s) (neighbor s)
      let suffixCost (s : List ℕ) : ℚ := loss (front s) (neighbor s)
      let ordinary (s : List ℕ) : ℚ := ratio (front s) * (pref s - suffixCost s.reverse)
      let withOne (s : List ℕ) : ℚ := singleGain (front s) - suffixCost s.reverse
      have ordinary_sum_nonneg (s : List ℕ) : 0 ≤ ∑ w ∈ orderings s, ordinary w := by
        have hr := reorder s ordinary List.reverse List.reverse_perm List.reverse_reverse
        have hp : 0 ≤ ∑ w ∈ orderings s, (ordinary w + ordinary w.reverse) := by
          apply Finset.sum_nonneg
          intro w _
          simpa only [ordinary, pref, suffixCost, List.reverse_reverse] using
            endpoint_pair (front w) (neighbor w) (front w.reverse) (neighbor w.reverse)
        rw [Finset.sum_add_distrib, hr] at hp
        linarith
      have singleton_sum_nonneg (s : List ℕ) : 0 ≤ ∑ w ∈ orderings s, withOne w := by
        let f := fun w => singleGain (front w) - suffixCost w
        have h1 := reorder s suffixCost List.reverse List.reverse_perm List.reverse_reverse
        have h2 := reorder s f exchanged exchange_perm exchange_twice
        have hp : 0 ≤ ∑ w ∈ orderings s, (f w + f (exchanged w)) := by
          apply Finset.sum_nonneg
          intro w _
          simpa only [f, suffixCost, (exchange_ends w).1, (exchange_ends w).2] using
            single_pair (front w) (neighbor w)
        rw [Finset.sum_add_distrib, h2] at hp
        simp only [withOne, Finset.sum_sub_distrib, h1]
        simp only [f, Finset.sum_sub_distrib] at hp
        linarith
      let coefficient {n : ℕ} (l : Nat.Partition n) : ℚ :=
        let m := l.parts.count 1
        let s := ((l.parts.filter (fun i => 2 ≤ i)).toList).map (fun i => i - 2)
        let p : ℕ := (s.map (fun i => i + 1)).prod
        if m = 0 then (p : ℚ) * ∑ w ∈ orderings s, ordinary w
        else if m = 1 then (p : ℚ) * ∑ w ∈ orderings s, withOne w
        else 0
      have coefficient_nonneg {n : ℕ} (l : Nat.Partition n) : 0 ≤ coefficient l := by
        unfold coefficient
        dsimp only
        split_ifs
        · exact mul_nonneg (by positivity) (ordinary_sum_nonneg _)
        · exact mul_nonneg (by positivity) (singleton_sum_nonneg _)
        · exact le_rfl
      exact ⟨coefficient, coefficient_nonneg, formula a hba⟩
    · exact otherThree a b (by omega) hba
  · exact other a b c hba hcb hb hc h

end OMA.R_arxiv_2405_01166_R1
