import OMAStatements.S_oeis_a144812
import Mathlib

/-!
# Complementary blocks for simultaneous digit balance

Credit: @mariebks. A144812 asks about integers whose mean digit is precisely
half the largest digit in every base through 8, and about a witness through
10. Existence through base 10 was already recorded in OEIS A364714
(https://oeis.org/A364714). The witness used here additionally belongs to
the complementary-block family analyzed below.

Let B = 64^k and B/2 ≤ x < B. In bases 2, 4 and 8, the number
(B−1)(x+1) has the digits of x in its upper half and their complements in
its lower half. The proof gives exact balance for these three bases at
every positive scale. H2 asks for the four remaining base conditions at
unboundedly many scales inside this family. This is a sufficient criterion
for the original infinitude assertion.
-/

namespace OMA.R_oeis_a144812_R1
open OMA.S_oeis_a144812

private def Balanced (b n : ℕ) : Prop :=
  2 * (Nat.digits b n).sum = (b-1) * (Nat.digits b n).length

private def complement (b : ℕ) (ds : List ℕ) := ds.map (fun a => b-1-a)

private lemma complement_sum {b : ℕ} {ds : List ℕ} (h : ∀ j ∈ ds, j < b) :
    (complement b ds).sum + ds.sum = (b-1)*ds.length := by
  induction ds with
  | nil => simp [complement]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ihval := ih (fun j hj => h j (by simp [hj]))
    simp only [complement, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    change (b-1-x + (complement b xs).sum) + (x + xs.sum) = _
    omega

private lemma complement_value {b : ℕ} {ds : List ℕ}
    (h : ∀ j ∈ ds, j < b) :
    Nat.ofDigits b (complement b ds) + Nat.ofDigits b ds + 1 = b ^ ds.length := by
  induction ds with
  | nil => simp [complement]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hpair : b-1-x+x+1 = b := by omega
    have ihval := ih (fun j hj => h j (by simp [hj]))
    change (b-1-x + b*Nat.ofDigits b (complement b xs)) +
      (x + b*Nat.ofDigits b xs) + 1 = b ^ (xs.length+1)
    rw [pow_succ, ← ihval]
    nlinarith

/-- In base b, the two equal-width blocks are the digitwise complement of x
followed by x (least significant block first). -/
theorem block_balanced {b d x : ℕ} (hb : 1 < b) (hx : 0 < x)
    (hd : (Nat.digits b x).length = d) : Balanced b ((b^d-1)*(x+1)) := by
  let ds := Nat.digits b x
  have hd' : ds.length = d := hd
  have hds : ∀ j ∈ ds, j < b := fun _ hj => Nat.digits_lt_base hb hj
  have hne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  have hval : Nat.ofDigits b ds = x := Nat.ofDigits_digits _ _
  have hn := complement_value hds
  rw [hval, hd'] at hn
  have hprod : Nat.ofDigits b (complement b ds ++ ds) = (b^d-1)*(x+1) := by
    rw [Nat.ofDigits_append, hval]
    simp only [complement, List.length_map, hd']
    have hp : 0 < b^d := by positivity
    zify [show 1 ≤ b^d by omega] at hn ⊢
    unfold complement at hn
    nlinarith
  rw [Balanced, ← hprod, Nat.digits_ofDigits b hb]
  · rw [List.sum_append, complement_sum hds, List.length_append]
    simp [complement, Nat.mul_add, two_mul]
  · intro j hj
    rcases List.mem_append.mp hj with hc | hdg
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      omega
    · exact hds j hdg
  · intro h
    rw [List.getLast_append_of_right_ne_nil _ _ hne]
    exact Nat.getLast_digit_ne_zero b hx.ne'

private lemma window_width {b d x : ℕ} (hb : 2 ≤ b) (hd : 0 < d)
    (lower : b^d ≤ 2*x) (upper : x < b^d) : (Nat.digits b x).length = d := by
  have hi := (Nat.digits_length_le_iff (by omega : 1 < b) x).2 upper
  by_contra h
  have hshort : (Nat.digits b x).length ≤ d-1 := by omega
  have hu := (Nat.digits_length_le_iff (by omega : 1 < b) x).1 hshort
  have e : b^d = b^(d-1)*b := calc
    b^d = b^((d-1)+1) := by congr 1; omega
    _ = b^(d-1)*b := pow_succ _ _
  have hm := Nat.mul_le_mul_left (b^(d-1)) hb
  omega

private def blockNumber (k x : ℕ) := (64^k-1)*(x+1)

theorem binary_bases {k x : ℕ} (hk : 0 < k) (lo : 64^k ≤ 2*x) (hi : x < 64^k) :
    Balanced 2 (blockNumber k x) ∧ Balanced 4 (blockNumber k x) ∧ Balanced 8 (blockNumber k x) := by
  have hp : 0 < 64^k := by positivity
  have hx : 0 < x := by omega
  have a : 2^(6*k) = 64^k := by rw [pow_mul]; rfl
  have b : 4^(3*k) = 64^k := by rw [pow_mul]; rfl
  have c : 8^(2*k) = 64^k := by rw [pow_mul]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold blockNumber
    rw [← a]
    exact block_balanced (by decide) hx (window_width (by decide) (by omega) (a.trans_le lo) (hi.trans_eq a.symm))
  · unfold blockNumber
    rw [← b]
    exact block_balanced (by decide) hx (window_width (by decide) (by omega) (b.trans_le lo) (hi.trans_eq b.symm))
  · unfold blockNumber
    rw [← c]
    exact block_balanced (by decide) hx (window_width (by decide) (by omega) (c.trans_le lo) (hi.trans_eq c.symm))


theorem index_le_block (k x : ℕ) : k ≤ blockNumber k x := by
  have hk : k < 64^k := Nat.lt_pow_self (by decide)
  exact le_trans (show k ≤ 64^k-1 by omega) (Nat.le_mul_of_pos_right _ (by omega))

/-- At every positive scale there are numbers balanced in all three
power-of-two bases, without assumptions about the other bases. -/
theorem infinite_binary_bases :
    Set.Infinite {n : ℕ | Balanced 2 n ∧ Balanced 4 n ∧ Balanced 8 n} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let k := N+1
  have hk : 0 < k := by dsimp [k]; omega
  have hp : 2 ≤ 64^k := by
    exact le_trans (by decide : 2 ≤ 64) (le_self_pow (by decide : 1 ≤ (64:ℕ)) hk.ne')
  refine ⟨blockNumber k (64^k-1), binary_bases hk (by omega) (by omega), ?_⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self N) (index_le_block _ _)

/-- The four tests left over after the binary block identities. -/
private def eligible (k x : ℕ) : Prop :=
  64^k ≤ 2*x ∧ x < 64^k ∧
    Balanced 3 (blockNumber k x) ∧ Balanced 5 (blockNumber k x) ∧
    Balanced 6 (blockNumber k x) ∧ Balanced 7 (blockNumber k x)

set_option maxRecDepth 8192 in
/-- Three independently checkable examples at distinct larger scales. -/
theorem checked_examples :
    eligible 6 65923489849 ∧ eligible 11 73287105617174958769 ∧
    eligible 13 153880151345938542380529 := by
  unfold eligible Balanced blockNumber
  decide +kernel

/-- A 60-bit complementary-block witness through base ten. -/
def H1 : Prop := IdealThrough 10 ((64^5 - 1) * 735525100)

/-- There are arbitrarily large scales at which all four remaining digit
sums are central. This restricted-family assertion is open. -/
def H2 : Prop := ∀ K : ℕ, ∃ k x : ℕ, K < k ∧ 64^k ≤ 2*x ∧ x < 64^k ∧
  (let n := (64^k-1)*(x+1)
   let test := fun b : ℕ => 2 * (Nat.digits b n).sum = (b-1) * (Nat.digits b n).length
   test 3 ∧ test 5 ∧ test 6 ∧ test 7)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144812.main := by
  intro witness unbounded _
  refine ⟨Set.infinite_of_forall_exists_gt ?_, ⟨_, witness⟩⟩
  intro N
  change ∀ K : ℕ, ∃ k x : ℕ, K < k ∧ eligible k x at unbounded
  obtain ⟨k,x,hk,hlo,hhi,h3,h5,h6,h7⟩ := unbounded N
  obtain ⟨h2,h4,h8⟩ := binary_bases (by omega : 0 < k) hlo hhi
  have hn := index_le_block k x
  refine ⟨blockNumber k x, ⟨by omega, ?_⟩, by omega⟩
  intro b hb hb'
  interval_cases b <;> assumption

end OMA.R_oeis_a144812_R1
