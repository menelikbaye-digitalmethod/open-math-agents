import OMAStatements.S_oeis_a296615

/-! Quantitative occupation of octal blocks suffices for surjectivity of the cube-XOR path. -/

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a296615_R1

open OMA.S_oeis_a296615
open Finset

/-- The list recursion produces distinct positive terms and respects every available move. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n} ∧
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∉ Set.range a →
    (∃ j : ℕ, a n ^^^ m = j ^ 3) → a (n + 1) ≤ m

open Classical in
/-- Along arbitrarily large octal blocks, fewer than the number of cube masks are missed. -/
def H2 : Prop :=
  ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧
    ((Ico (8 ^ r) (8 ^ (r + 1))).filter fun x => x ∉ Set.range a).card < 2 ^ r

private theorem cubeBlock (m r : ℕ) (hm : m < 8 ^ r) :
    let candidates := (Ico (2 ^ r) (2 ^ (r + 1))).image fun j => m ^^^ j ^ 3
    candidates.card = 2 ^ r ∧ candidates ⊆ Ico (8 ^ r) (8 ^ (r + 1)) := by
  dsimp only
  have hCube (k : ℕ) : ((2 : ℕ) ^ k) ^ 3 = 8 ^ k := by
    rw [← pow_mul, mul_comm k 3, pow_mul]
    norm_num
  have hPower (k : ℕ) : (8 : ℕ) ^ k = 2 ^ (3 * k) := by rw [pow_mul]; norm_num
  have hInj : Function.Injective (fun j : ℕ => m ^^^ j ^ 3) := by
    intro j k hjk
    have h := congrArg (fun x : ℕ => m ^^^ x) hjk
    simp only [Nat.xor_xor_cancel_left] at h
    exact Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) h
  constructor
  · rw [card_image_of_injective _ hInj, Nat.card_Ico, pow_succ]
    omega
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  obtain ⟨hjlo, hjhi⟩ := mem_Ico.mp hj
  have hLow : 8 ^ r ≤ j ^ 3 := (hCube r) ▸ Nat.pow_le_pow_left hjlo 3
  have hHigh : j ^ 3 < 8 ^ (r + 1) := (hCube (r + 1)) ▸ Nat.pow_lt_pow_left hjhi (by decide)
  have hmHigh : m < 8 ^ (r + 1) := hm.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  refine mem_Ico.mpr ⟨?_, ?_⟩
  · by_contra! h
    rw [hPower] at hm h
    have ht := Nat.xor_lt_two_pow hm h
    rw [Nat.xor_xor_cancel_left, ← hPower] at ht
    omega
  · rw [hPower] at hmHigh hHigh ⊢
    exact Nat.xor_lt_two_pow hmHigh hHigh

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a296615.main := by
  classical
  rintro ⟨hMap, hInj, hGreedy⟩ hBlocks
  refine ⟨hMap, hInj, ?_⟩
  intro m hm
  by_contra hMissing
  change 1 ≤ m at hm
  have hmRange : m ∉ Set.range a := by
    rintro ⟨n, hn⟩
    by_cases h : n = 0
    · subst n
      simp [a] at hn
      omega
    · exact hMissing ⟨n, Nat.one_le_iff_ne_zero.mpr h, hn⟩
  let predecessors := {n : ℕ | 1 ≤ n ∧ a (n + 1) ≤ m}
  have hFinite : predecessors.Finite := by
    refine Set.Finite.of_injOn (f := fun n : ℕ => a (n + 1)) (t := Set.Iic m)
      (fun _ hn => hn.2) ?_ (Set.finite_Iic m)
    intro j hj k hk heq
    have h := hInj (show 1 ≤ j + 1 by omega) (show 1 ≤ k + 1 by omega) heq
    omega
  obtain ⟨upper, hUpper⟩ := (hFinite.image a).bddAbove
  obtain ⟨r, hr, hSparse⟩ := hBlocks (max upper m + 1)
  have hExp (k : ℕ) : k ≤ (8 : ℕ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < (8 : ℕ) ^ k := by positivity
      rw [pow_succ]
      omega
  have hExpR := hExp r
  have hUpperBlock : upper < (8 : ℕ) ^ r := by
    have := le_max_left upper m
    omega
  have hmBlock : m < (8 : ℕ) ^ r := by
    have := le_max_right upper m
    omega
  let candidates := (Ico (2 ^ r) (2 ^ (r + 1))).image fun j => m ^^^ j ^ 3
  obtain ⟨hCard, hLocation⟩ := cubeBlock m r hmBlock
  have hSub : candidates ⊆ ((Ico (8 ^ r) (8 ^ (r + 1))).filter fun x => x ∉ Set.range a) := by
    intro x hx
    have hlower := (mem_Ico.mp (hLocation hx)).1
    refine mem_filter.mpr ⟨hLocation hx, ?_⟩
    rintro ⟨n, rfl⟩
    have hn : 1 ≤ n := by
      by_contra! hn
      have hzero : n = 0 := by omega
      subst n
      simp [a] at hlower
    obtain ⟨j, _, hj⟩ := mem_image.mp hx
    have hj' : a n ^^^ m = j ^ 3 := by
      rw [← hj, Nat.xor_comm m (j ^ 3), Nat.xor_xor_cancel_right]
    have hPred : n ∈ predecessors := ⟨hn, hGreedy n m hn hm hmRange ⟨j, hj'⟩⟩
    have hBound := hUpper (show a n ∈ a '' predecessors from ⟨n, hPred, rfl⟩)
    exact (not_le_of_gt (hUpperBlock.trans_le hlower)) hBound
  have hc := card_le_card hSub
  change candidates.card = 2 ^ r at hCard
  omega

end OMA.R_oeis_a296615_R1
