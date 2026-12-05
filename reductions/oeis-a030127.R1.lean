import OMAStatements.S_oeis_a030127

namespace OMA.R_oeis_a030127_R1

open Finset

def H1 : Prop := ∀ half : ℕ, 4 ≤ half →
  let order := 2 * half
  ∀ block : ℕ → ℤ, (∀ i < order, block i = 1) →
    (∀ i, order ≤ i → i < 2 * order → block i =
      ∑ j ∈ Icc 1 half, block (i-j) * block (i-order+j)) →
    let first := ∑ j ∈ Icc 1 half, block (2*order-j) * block (order+j)
    let tail := ∑ j ∈ Icc 2 half, block (2*order+1-j) * block (order+1+j)
    ¬ ((half : ℤ) ∣ first ∧ (2*(half : ℤ)-1) ∣ tail-2*first)

def H2 : Prop := ∀ half : ℕ, 4 ≤ half →
  let order := 2 * half + 1
  ∀ block : ℕ → ℤ, (∀ i < order, block i = 1) →
    (∀ i, order ≤ i → i < 2 * order → block i =
      ∑ j ∈ Icc 1 half, block (i-j) * block (i-order+j)) →
    let first := ∑ j ∈ Icc 1 half, block (2*order-j) * block (order+j)
    let tail := ∑ j ∈ Icc 2 half, block (2*order+1-j) * block (order+1+j)
    ¬ ((half : ℤ) ∣ first ∧ (2*(half : ℤ)-1) ∣ tail-2*first)

section Remainders

private theorem split_left {M : Type*} [AddCommMonoid M] {lo hi : ℕ}
    (bound : lo ≤ hi) (term : ℕ → M) :
    (∑ j ∈ Icc lo hi, term j) = term lo + ∑ j ∈ Icc (lo+1) hi, term j := by
  have split : Icc lo hi = insert lo (Icc (lo+1) hi) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  rw [split, sum_insert (by simp)]

private theorem initial_three {order half : ℕ} (hh : 4 ≤ half) (ho : 2*half ≤ order)
    (block : ℕ → ℤ) (initial : ∀ i < order, block i = 1)
    (rule : ∀ i, order ≤ i → i < 2*order → block i =
      ∑ j ∈ Icc 1 half, block (i-j) * block (i-order+j)) :
    block order = half ∧ block (order+1) = 2*(half : ℤ)-1 ∧
      block (order+2) = 4*(half : ℤ)-3 := by
  have row (shift : ℕ) (bound : shift ≤ 2) : block (order+shift) =
      ∑ j ∈ Icc 1 half, block (order+shift-j) := by
    rw [rule _ (by omega) (by omega)]
    apply sum_congr rfl
    intro j hj
    obtain ⟨_, upper⟩ := mem_Icc.mp hj
    rw [initial (order+shift-order+j) (by omega), mul_one]
  have ones (shift lo : ℕ) (hlo : shift < lo) :
      (∑ j ∈ Icc lo half, block (order+shift-j)) = ((half+1-lo : ℕ) : ℤ) := by
    calc
      _ = ∑ j ∈ Icc lo half, (1 : ℤ) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨lower, _⟩ := mem_Icc.mp hj
        exact initial _ (by omega)
      _ = _ := by simp [Nat.card_Icc]
  have atZero : block order = half := by
    simpa using (row 0 (by omega)).trans (ones 0 1 (by omega))
  have atOne : block (order+1) = 2*(half : ℤ)-1 := by
    rw [row 1 (by omega), split_left (by omega : 1 ≤ half), ones 1 2 (by omega)]
    rw [show order+1-1 = order by omega, atZero]
    omega
  refine ⟨atZero, atOne, ?_⟩
  rw [row 2 (by omega), split_left (by omega : 1 ≤ half), split_left (by omega : 2 ≤ half),
    ones 2 3 (by omega), show order+2-1 = order+1 by omega, show order+2-2 = order by omega,
    atOne, atZero]
  omega

private theorem integral_prefix {order half : ℕ} (small : half < order) (seq : ℕ → ℚ)
    (initial : ∀ i < order, seq i = 1)
    (rule : ∀ i, order ≤ i → seq i =
      (∑ j ∈ Icc 1 half, seq (i-j) * seq (i-order+j)) / seq (i-order)) :
    ∀ i < 2*order, ((seq i).num : ℚ) = seq i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro bound
    by_cases low : i < order
    · rw [initial i low]
      norm_num
    · let total : ℤ := ∑ j ∈ Icc 1 half, (seq (i-j)).num * (seq (i-order+j)).num
      have castTotal : (total : ℚ) = seq i := by
        rw [rule i (by omega), initial _ (by omega), div_one]
        dsimp [total]
        push_cast
        apply sum_congr rfl
        intro j hj
        obtain ⟨lower, upper⟩ := mem_Icc.mp hj
        rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      rw [← castTotal]
      simp

private theorem finish (order half : ℕ) (hh : 4 ≤ half) (ho : 2*half ≤ order)
    (obstruct : ∀ block : ℕ → ℤ, (∀ i < order, block i = 1) →
      (∀ i, order ≤ i → i < 2 * order → block i =
        ∑ j ∈ Icc 1 half, block (i-j) * block (i-order+j)) →
      let first := ∑ j ∈ Icc 1 half, block (2*order-j) * block (order+j)
      let tail := ∑ j ∈ Icc 2 half, block (2*order+1-j) * block (order+1+j)
      ¬ ((half : ℤ) ∣ first ∧ (2*(half : ℤ)-1) ∣ tail-2*first))
    (seq : ℕ → ℚ) (initial : ∀ i < order, seq i = 1)
    (rule : ∀ i, order ≤ i → seq i =
      (∑ j ∈ Icc 1 half, seq (i-j) * seq (i-order+j)) / seq (i-order)) :
    ∃ m : ℕ, (¬ ∃ z : ℤ, seq m = z) ∧ (∀ i < m, ∃ z : ℤ, seq i = z) ∧
      (Even m → m = 2*order) ∧ (Odd m → m = 2*order+1) := by
  let block := fun i => (seq i).num
  have castB : ∀ i < 2*order, (block i : ℚ) = seq i := integral_prefix (by omega) seq initial rule
  have bInit (i : ℕ) (hi : i < order) : block i = 1 := by
    dsimp [block]
    rw [initial i hi]
    rfl
  have bRule (i : ℕ) (lower : order ≤ i) (upper : i < 2*order) : block i =
      ∑ j ∈ Icc 1 half, block (i-j) * block (i-order+j) := by
    apply Rat.intCast_injective
    push_cast
    rw [castB i upper, rule i lower, initial _ (by omega), div_one]
    apply sum_congr rfl
    intro j hj
    obtain ⟨lo, hi⟩ := mem_Icc.mp hj
    rw [castB _ (by omega), castB _ (by omega)]
  obtain ⟨val0, val1, val2⟩ := initial_three hh ho block bInit bRule
  let first : ℤ := ∑ j ∈ Icc 1 half, block (2*order-j) * block (order+j)
  let tail : ℤ := ∑ j ∈ Icc 2 half, block (2*order+1-j) * block (order+1+j)
  have firstCast : (first : ℚ) = ∑ j ∈ Icc 1 half, seq (2*order-j) * seq (order+j) := by
    dsimp [first]
    push_cast
    apply sum_congr rfl
    intro j hj
    obtain ⟨lo, hi⟩ := mem_Icc.mp hj
    rw [castB _ (by omega), castB _ (by omega)]
  have tailCast : (tail : ℚ) = ∑ j ∈ Icc 2 half, seq (2*order+1-j) * seq (order+1+j) := by
    dsimp [tail]
    push_cast
    apply sum_congr rfl
    intro j hj
    obtain ⟨lo, hi⟩ := mem_Icc.mp hj
    rw [castB _ (by omega), castB _ (by omega)]
  by_cases integral : ∃ u : ℤ, seq (2*order) = u
  · obtain ⟨u, hu⟩ := integral
    refine ⟨2*order+1, ?_, ?_, ?_, fun _ => rfl⟩
    · rintro ⟨v, hv⟩
      have eq0 := rule (2*order) (by omega)
      rw [show 2*order-order = order by omega, ← firstCast, ← castB order (by omega), val0, hu] at eq0
      have zeroInt : first = (half : ℤ)*u := by
        apply Rat.intCast_injective
        push_cast
        linear_combination -((eq_div_iff (by exact_mod_cast (by omega : half ≠ 0))).mp eq0)
      have eq1 := rule (2*order+1) (by omega)
      rw [show 2*order+1-order = order+1 by omega, split_left (by omega : 1 ≤ half), ← tailCast,
        show 2*order+1-1 = 2*order by omega, hu, hv, ← castB (order+2) (by omega), val2,
        ← castB (order+1) (by omega), val1] at eq1
      push_cast at eq1
      have oneInt : u*(4*(half : ℤ)-3)+tail = v*(2*(half : ℤ)-1) := by
        apply Rat.intCast_injective
        push_cast
        have pos : (4 : ℚ) ≤ half := by exact_mod_cast hh
        have nonzero : 2*(half : ℚ)-1 ≠ 0 := by linarith
        exact ((eq_div_iff nonzero).mp eq1).symm
      apply obstruct block bInit bRule
      refine ⟨⟨u, zeroInt⟩, ⟨v-3*u, ?_⟩⟩
      change tail-2*first = (2*(half : ℤ)-1)*(v-3*u)
      linear_combination oneInt - 2*zeroInt
    · intro i hi
      by_cases atLast : i = 2*order
      · exact ⟨u, atLast ▸ hu⟩
      · exact ⟨block i, (castB i (by omega)).symm⟩
    · rintro ⟨w, hw⟩
      omega
  · refine ⟨2*order, integral, fun i hi => ⟨block i, (castB i hi).symm⟩, fun _ => rfl, ?_⟩
    rintro ⟨w, hw⟩
    omega

end Remainders

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030127.main := by
  intro evenOrders oddOrders order lower seq initial rule
  obtain ⟨half, evenCase | oddCase⟩ : ∃ half, order = 2*half ∨ order = 2*half+1 :=
    ⟨order/2, by omega⟩
  · subst order
    exact finish (2*half) half (by omega) (by omega) (evenOrders half (by omega)) seq initial
      (by simpa only [show 2*half/2 = half by omega] using rule)
  · subst order
    exact finish (2*half+1) half (by omega) (by omega) (oddOrders half (by omega)) seq initial
      (by simpa only [show (2*half+1)/2 = half by omega] using rule)

end OMA.R_oeis_a030127_R1
