import FormalConjectures.Wikipedia.ScholzConjecture
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Pairwise

-- Credit: @eskrishnaram-ai

/-! The Scholz conjecture reduces to the halving steps where the usual binary
construction uses more exponent additions than an optimal chain. -/

namespace OMA.R_ScholzConjecture_scholz_conjecture_R2

/-- A finite set of positive numbers closed under the required additions can be sorted
into a chain with one fewer steps than entries. -/
private theorem additionChainLength_le_card_sub_one {S : Finset ℕ} {n : ℕ}
    (hpos : ∀ x ∈ S, 0 < x) (hone : 1 ∈ S) (hn : n ∈ S)
    (htop : ∀ x ∈ S, x ≤ n)
    (hstep : ∀ x ∈ S, x ≠ 1 → ∃ a ∈ S, ∃ b ∈ S, x = a + b) :
    additionChainLength n ≤ S.card - 1 := by
  let c := S.sort
  have memc {x : ℕ} : x ∈ c ↔ x ∈ S := Finset.mem_sort _
  have hone' : 1 ∈ c := memc.mpr hone
  have hne : c ≠ [] := List.ne_nil_of_mem hone'
  have hp : c.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hle : c.Pairwise (· ≤ ·) := hp.imp le_of_lt
  have hhead : c.head? = some 1 := by
    rw [List.head?_eq_some_head hne]
    congr 1
    exact le_antisymm (hle.rel_head hone') (hpos _ (memc.mp (List.head_mem hne)))
  have hlast : c.getLast? = some n := by
    rw [List.getLast?_eq_some_getLast hne]
    congr 1
    exact le_antisymm (htop _ (memc.mp (List.getLast_mem hne))) (hle.rel_getLast (memc.mpr hn))
  refine additionChainLength_le c ⟨hhead, hp, ?_⟩ hlast ?_
  · intro x hx hx1
    obtain ⟨a, ha, b, hb, e⟩ := hstep x (memc.mp hx) hx1
    exact ⟨a, memc.mpr ha, b, memc.mpr hb, e⟩
  · change S.sort.length = S.card - 1 + 1
    rw [Finset.length_sort]
    have := Finset.card_pos.mpr ⟨1, hone⟩
    omega


private theorem consecutiveChain (n : ℕ) (hn : 0 < n) :
    IsAdditionChain ((List.range n).map Nat.succ) := by
  have hm (a : ℕ) : a ∈ (List.range n).map Nat.succ ↔ 1 ≤ a ∧ a ≤ n := by
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · rintro ⟨ha, han⟩
      exact ⟨a - 1, by omega, by omega⟩
  refine ⟨?_, List.pairwise_map.mpr (List.pairwise_lt_range.imp Nat.succ_lt_succ), ?_⟩
  · cases n with
    | zero => omega
    | succ n => simp [List.range_succ_eq_map]
  · intro x hx hx1
    have := (hm x).mp hx
    exact ⟨1, (hm _).mpr (by omega), x - 1, (hm _).mpr (by omega), by omega⟩

private theorem consecutiveChain_last (n : ℕ) (hn : 0 < n) :
    ((List.range n).map Nat.succ).getLast? = some n := by
  cases n with
  | zero => omega
  | succ k => simp [List.range_succ]

private theorem mersenne_pos {a : ℕ} (ha : 0 < a) : 0 < (2 ^ a - 1 : ℕ) := by
  have h : 2 ^ 1 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide) ha
  simp only [pow_one] at h
  omega

private theorem mersenne_add (a b : ℕ) :
    (2 ^ a - 1) * 2 ^ b + (2 ^ b - 1) = (2 ^ (a + b) - 1 : ℕ) := by
  have h : 1 ≤ (2 : ℕ) ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ (2 : ℕ) ^ b := Nat.one_le_two_pow
  have hm : (2 : ℕ) ^ b ≤ 2 ^ a * 2 ^ b := Nat.le_mul_of_pos_left _ h
  rw [pow_add, Nat.sub_mul, one_mul]
  omega

private theorem optimalChain {x : ℕ} (hx : 0 < x) :
    ∃ c : List ℕ, IsAdditionChain c ∧ c.getLast? = some x ∧
      c.length = additionChainLength x + 1 := by
  have hlen : ((List.range x).map Nat.succ).length = x - 1 + 1 := by
    simp only [List.length_map, List.length_range]
    omega
  have hne := additionChainSteps_nonempty _ (consecutiveChain x hx)
    (consecutiveChain_last x hx) hlen
  exact Nat.sInf_mem hne

private theorem length_le_extend {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (D : Finset ℕ) (hy : y ∈ D) (htop : ∀ u ∈ D, 0 < u ∧ u ≤ y)
    (hstep : ∀ u ∈ D, u ≠ 1 → ∃ a b : ℕ,
      (a = 1 ∨ a = x ∨ a ∈ D) ∧ (b = 1 ∨ b = x ∨ b ∈ D) ∧ u = a + b) :
    additionChainLength y ≤ additionChainLength x + D.card := by
  obtain ⟨c, hc, hlast, hlen⟩ := optimalChain hx
  have hcne : c ≠ [] := by rintro rfl; simp at hlast
  have hcx : c.getLast hcne = x := by
    rwa [List.getLast?_eq_some_getLast hcne, Option.some.injEq] at hlast
  have h1c : 1 ∈ c := List.mem_of_mem_head? (hc.1 ▸ rfl)
  have hxc : x ∈ c := hcx ▸ List.getLast_mem hcne
  let S := c.toFinset ∪ D
  have addend (a : ℕ) (ha : a = 1 ∨ a = x ∨ a ∈ D) : a ∈ S := by
    rcases ha with rfl | rfl | ha
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h1c)
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hxc)
    · exact Finset.mem_union_right _ ha
  have hScard : S.card ≤ c.length + D.card := by
    simpa only [S, List.toFinset_card_of_nodup (hc.2.1.imp ne_of_lt)] using
      (Finset.card_union_le c.toFinset D)
  have hbound := additionChainLength_le_card_sub_one (S := S) (n := y)
    (fun u hu => (Finset.mem_union.mp hu).elim
        (fun h => hc.one_le_of_mem (List.mem_toFinset.mp h)) (fun h => (htop _ h).1))
    (addend 1 (Or.inl rfl)) (Finset.mem_union_right _ hy)
    (fun u hu => (Finset.mem_union.mp hu).elim
        (fun h => by
          have hh := (hc.2.1.imp le_of_lt).rel_getLast (List.mem_toFinset.mp h)
          exact (hcx ▸ hh).trans hxy)
        (fun h => (htop _ h).2)) (by
      intro u hu hu1
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨a, ha, b, hb, e⟩ := hc.2.2 _ (List.mem_toFinset.mp hu) hu1
        exact ⟨a, Finset.mem_union_left _ (List.mem_toFinset.mpr ha),
          b, Finset.mem_union_left _ (List.mem_toFinset.mpr hb), e⟩
      · obtain ⟨a, b, ha, hb, e⟩ := hstep u hu hu1
        exact ⟨a, addend a ha, b, addend b hb, e⟩)
  omega

private theorem mersenne_even (m : ℕ) (hm : 0 < m) :
    additionChainLength (2 ^ (2 * m) - 1) ≤ additionChainLength (2 ^ m - 1) + m + 1 := by
  let x := (2 ^ m - 1 : ℕ)
  let y := (2 ^ (2 * m) - 1 : ℕ)
  change additionChainLength y ≤ additionChainLength x + m + 1
  let f (i : ℕ) := x * 2 ^ (i + 1)
  let D := insert y ((Finset.range m).image f)
  have hx : 0 < x := mersenne_pos hm
  have hf (i : ℕ) (hi : i < m) : f i ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have htop : x * 2 ^ m + x = y := by
    dsimp only [x, y]
    rw [two_mul, mersenne_add]
  have hxy : x ≤ y := by omega
  have hd : D.card ≤ m + 1 := by
    calc
      D.card ≤ ((Finset.range m).image f).card + 1 := Finset.card_insert_le _ _
      _ ≤ m + 1 := by
        have hb := Finset.card_image_le (s := Finset.range m) (f := f)
        rw [Finset.card_range] at hb
        omega
  have h := length_le_extend hx hxy D (Finset.mem_insert_self _ _) (by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨lt_of_lt_of_le hx hxy, le_rfl⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have hi' : i + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have hb := Nat.mul_le_mul_left x (Nat.pow_le_pow_right (by decide : 0 < 2) hi')
      exact ⟨Nat.mul_pos hx (Nat.two_pow_pos _), hb.trans (by omega)⟩) (by
    intro u hu _
    rcases Finset.mem_insert.mp hu with rfl | hu
    · have hlast : f (m - 1) ∈ D := hf (m - 1) (by omega)
      refine ⟨f (m - 1), x, Or.inr (Or.inr hlast), Or.inr (Or.inl rfl), ?_⟩
      simpa [f, Nat.sub_add_cancel (Nat.one_le_of_lt hm)] using htop.symm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      cases i with
      | zero => exact ⟨x, x, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), by
          simp [f, Nat.mul_two]⟩
      | succ i =>
        have hfi : f i ∈ D := hf i (Nat.lt_of_succ_lt (Finset.mem_range.mp hi))
        exact ⟨f i, f i, Or.inr (Or.inr hfi), Or.inr (Or.inr hfi), by
          simp only [f, pow_succ _ (i + 1), Nat.mul_two, Nat.mul_add]⟩)
  omega

private theorem length_double_succ (x : ℕ) (hx : 0 < x) :
    additionChainLength (2 * x + 1) ≤ additionChainLength x + 2 := by
  let D : Finset ℕ := {2 * x, 2 * x + 1}
  have hd : D.card ≤ 2 := by
    refine (Finset.card_insert_le _ _).trans ?_
    simp
  have h := length_le_extend hx (show x ≤ 2 * x + 1 by omega) D (by simp [D]) (by
    intro u hu
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega) (by
    intro u hu _
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨x, x, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), by omega⟩
    · exact ⟨2 * x, 1, Or.inr (Or.inr (by simp [D])), Or.inl rfl, rfl⟩)
  omega

private theorem mersenne_odd (m : ℕ) (hm : 0 < m) :
    additionChainLength (2 ^ (2 * m + 1) - 1) ≤ additionChainLength (2 ^ m - 1) + m + 3 := by
  have h : (2 ^ (2 * m + 1) - 1 : ℕ) = 2 * (2 ^ (2 * m) - 1) + 1 := by
    have hh := mersenne_add (2 * m) 1
    change (2 ^ (2 * m) - 1) * (2 : ℕ) ^ 1 + 1 = _ at hh
    omega
  rw [h]
  have he := mersenne_even m hm
  have ho := length_double_succ ((2 ^ (2 * m) - 1)) (mersenne_pos (by omega))
  omega

-- The even halving step where the shortest chain for the exponent saved an addition.
def H1 : Prop := ∀ m : ℕ, 0 < m →
  additionChainLength (2 ^ m - 1) ≤ m - 1 + additionChainLength m →
  additionChainLength (2 * m) ≤ additionChainLength m →
  additionChainLength (2 ^ (2 * m) - 1) ≤ 2 * m - 1 + additionChainLength (2 * m)

-- The odd halving step where the shortest chain saved at least one addition.
def H2 : Prop := ∀ m : ℕ, 0 < m →
  additionChainLength (2 ^ m - 1) ≤ m - 1 + additionChainLength m →
  additionChainLength (2 * m + 1) ≤ additionChainLength m + 1 →
  additionChainLength (2 ^ (2 * m + 1) - 1) ≤
    2 * m + 1 - 1 + additionChainLength (2 * m + 1)

theorem main : H1 → H2 → type_of% @ScholzConjecture.scholz_conjecture := by
  intro even odd n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      simp
    · let m := n / 2
      have hm : 0 < m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hi := ih m hmn hm
      have heq : n = 2 * m ∨ n = 2 * m + 1 := by dsimp [m]; omega
      rcases heq with heq | heq
      · rw [heq]
        by_cases h : additionChainLength (2 * m) ≤ additionChainLength m
        · exact even m hm hi h
        · have hh := mersenne_even m hm
          omega
      · rw [heq]
        by_cases h : additionChainLength (2 * m + 1) ≤ additionChainLength m + 1
        · exact odd m hm hi h
        · have hh := mersenne_odd m hm
          omega

end OMA.R_ScholzConjecture_scholz_conjecture_R2
