import OMAStatements.S_oeis_a395008

/-!
Reduction for the record locations of the minimum spread of three squares.
The finite hypothesis certifies every input through 445. The tail hypothesis
states that the records above 445 are precisely the scaled earlier records.
-/

namespace OMA.R_oeis_a395008_R1

open OMA.S_oeis_a395008 Finset

def H1 : Prop :=
  ∀ k ≤ 445, k ∈ recordsThrough k ↔
    k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ)

def H2 : Prop :=
  ∀ k, 445 < k → (k ∈ recordsThrough k ↔
    ∃ m, 112 ≤ m ∧ m ∈ recordsThrough m ∧ k = 4 * m)

section

private theorem count_congr_below {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    {n : ℕ} (h : ∀ k < n, p k ↔ q k) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (h k)

private theorem first_entry (h : H1) {i k : ℕ} (hk : k ≤ 445)
    (hmem : k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ))
    (hc : Nat.count (fun j =>
      j ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ)) k = i) :
    a (i + 1) = k := by
  have heq := count_congr_below (n := k) (fun j hj => h j (by omega))
  simpa [a, heq, hc] using
    Nat.nth_count (p := fun j => j ∈ recordsThrough j) ((h k hk).mpr hmem)

private theorem count_scaled {p : ℕ → Prop} [DecidablePred p]
    (h : ∀ k, 445 < k → (p k ↔ ∃ j, 112 ≤ j ∧ p j ∧ k = 4 * j))
    (m : ℕ) (hm : 112 ≤ m) :
    Nat.count p (4 * m) + Nat.count p 112 = Nat.count p m + Nat.count p 446 := by
  let mid := (range m).filter fun j => 112 ≤ j ∧ p j
  let f := fun j : ℕ => 4 * j
  have split_scaled : (range (4 * m)).filter p = (range 446).filter p ∪ mid.image f := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mem_image, mid, f, and_assoc]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases small : k < 446
      · exact Or.inl ⟨small, hp⟩
      · obtain ⟨j, hj, hjp, rfl⟩ := (h k (by omega)).mp hp
        exact Or.inr ⟨j, by omega, hj, hjp, rfl⟩
    · rintro (⟨hlt, hp⟩ | ⟨j, hjlt, hj, hjp, rfl⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, (h (4 * j) (by omega)).mpr ⟨j, hj, hjp, rfl⟩⟩
  have split_unscaled : (range m).filter p = (range 112).filter p ∪ mid := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mid, and_assoc]
    by_cases hk : p k <;> simp [hk] <;> omega
  have hd1 : Disjoint ((range 446).filter p) (mid.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range] at hk₁
    simp only [mem_image, mem_filter, mem_range, mid, f] at hk₂
    obtain ⟨j, ⟨_, hj, _⟩, rfl⟩ := hk₂
    omega
  have hd2 : Disjoint ((range 112).filter p) mid := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range, mid] at hk₁ hk₂
    omega
  have scaledCount : Nat.count p (4 * m) = Nat.count p 446 + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_scaled,
      card_union_of_disjoint hd1]
    rw [card_image_of_injective mid (show Function.Injective f from fun x y hxy => by
      dsimp [f] at hxy
      omega)]
  have baseCount : Nat.count p m = Nat.count p 112 + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_unscaled,
      card_union_of_disjoint hd2]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395008.main := by
  intro h₁ h₂
  have hinit : (List.range 12).map (fun i => a (i + 1)) =
      [1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] := by
    change [a (0 + 1), a (1 + 1), a (2 + 1), a (3 + 1), a (4 + 1), a (5 + 1),
      a (6 + 1), a (7 + 1), a (8 + 1), a (9 + 1), a (10 + 1), a (11 + 1)] = _
    simp only [List.cons.injEq, and_true]
    repeat' apply And.intro
    all_goals apply first_entry h₁ <;> decide +kernel
  refine ⟨hinit, ?_⟩
  let p : ℕ → Prop := fun k => k ∈ recordsThrough k
  letI : DecidablePred p := fun k => inferInstanceAs (Decidable (k ∈ recordsThrough k))
  have h112 : Nat.count p 112 = 7 := by
    rw [count_congr_below (q := fun k =>
      k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ))
      (fun k hk => h₁ k (by omega))]
    decide +kernel
  have h446 : Nat.count p 446 = 12 := by
    rw [count_congr_below (q := fun k =>
      k ∈ (#[1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445] : Array ℕ))
      (fun k hk => h₁ k (by omega))]
    decide +kernel
  have hinf : (Set.ofPred p).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    induction k with
    | zero =>
      exact ⟨445, (h₁ 445 (by decide)).mpr (by decide +kernel), by decide⟩
    | succ k ih =>
      obtain ⟨m, hm, hkm⟩ := ih
      by_cases hlarge : 112 ≤ m
      · exact ⟨4 * m, (h₂ _ (by omega)).mpr ⟨m, hlarge, hm, rfl⟩, by omega⟩
      · exact ⟨445, (h₁ 445 (by decide)).mpr (by decide +kernel), by omega⟩
  intro n hn
  let m := Nat.nth p (n - 6)
  have hm : p m := Nat.nth_mem_of_infinite hinf _
  have hcm : Nat.count p m = n - 6 := Nat.count_nth_of_infinite hinf _
  have hmlarge : 112 ≤ m := by
    by_contra! hsmall
    have hstrict := Nat.count_strict_mono hm hsmall
    rw [hcm, h112] at hstrict
    omega
  have hm4 : p (4 * m) := (h₂ _ (by omega)).mpr ⟨m, hmlarge, hm, rfl⟩
  have hcount := count_scaled (p := p) h₂ m hmlarge
  rw [hcm, h112, h446] at hcount
  have hindex : Nat.count p (4 * m) = n - 1 := by omega
  have hi := Nat.nth_count hm4
  rw [hindex] at hi
  change Nat.nth p (n - 1) = 4 * Nat.nth p (n - 5 - 1)
  rw [show n - 5 - 1 = n - 6 by omega]
  exact hi

end

end OMA.R_oeis_a395008_R1
