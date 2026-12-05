import OMAReductions.R_oeis_a039824_R1_H1_R1

/-!
# Falling coefficients of Stephan's product

For three consecutive factors beginning at i, the even part contains a full
stride-two interval centered at 2i+2. Extend each of the three shortest odd
windows by a disjoint edge of the product box. The remaining terms preserve
reflection about the same center. The first missing even degree shows that
2i+2 is the best center for the block. Iteration forces every maximum above
floor((n²+n+9)/3).

The falling side now needs two local statements on the remaining band:
a strict fall propagates, and an adjacent tie is below some coefficient.
The earlier two-factor reflection bound on the opposite end and positional
certificates for 7 through 64 are reproduced from the companion rising-side
submission so this reduction depends only on the merged parent.

Source: https://oeis.org/A039824
-/

namespace OMA.R_oeis_a039824_R1_H1_R1_H2_R1

open Finset Polynomial OMA.S_oeis_a039824

section Windows

variable {W : (ℤ → ℕ) → ℕ → ℤ → ℕ}
variable (hw : ∀ p d k, W p d k = ∑ j ∈ range (d+1), p (k-2*(j:ℤ)))
include hw

lemma window_right (p : ℤ → ℕ) (d : ℕ) (k : ℤ) :
    W p (d+1) k = W p d k + p (k-2*(d+1:ℕ)) := by
  simp [hw, sum_range_succ]

lemma window_left (p : ℤ → ℕ) (d : ℕ) (k : ℤ) :
    W p (d+1) k = W p d (k-2) + p k := by
  rw [hw, hw, sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, mul_zero, sub_zero, Nat.cast_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  ring

/-- Pair entries leaving and entering two translates of a stride-two interval.
  The second conclusion records which individual strict comparisons survive. -/
theorem window_comparison (p : ℤ → ℕ) (C : ℤ)
    (h : ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C → p a ≤ p b)
    (d : ℕ) (a b : ℤ) (hab : a ≤ b) (hp : a%2=b%2) (hc : a+b ≤ 2*(C+d)) :
    W p d a ≤ W p d b ∧
    (∀ j : ℕ, j ≤ d → a+2*j < b → p (a-2*d+2*j) < p (b-2*j) → W p d a < W p d b) := by
  induction d generalizing a b with
  | zero =>
    simp only [hw, zero_add, sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨h a b hab hp (by omega), by intro j hj _ hjp; simpa [show j = 0 by omega] using hjp⟩
  | succ d ih =>
    by_cases he : a = b
    · subst b
      exact ⟨le_rfl, by intro j hj hlt; omega⟩
    have hab' : a ≤ b-2 := by omega
    have hind := ih a (b-2) hab' (by omega) (by omega)
    have hedge := h (a-2*(d+1:ℕ)) b (by omega) (by omega) (by omega)
    rw [window_right hw p d a, window_left hw p d b]
    refine ⟨Nat.add_le_add hind.1 hedge, ?_⟩
    intro j hj hjb heq
    cases j with
    | zero =>
      exact Nat.add_lt_add_of_le_of_lt hind.1 (by simpa using heq)
    | succ j =>
      have e := hind.2 j (by omega) (by omega) (by
        convert heq using 1 <;> congr 1 <;> push_cast <;> ring)
      exact Nat.add_lt_add_of_lt_of_le e hedge

end Windows

section PairComparison

variable {W : (ℤ → ℕ) → ℕ → ℤ → ℕ}
variable (hw : ∀ p d k, W p d k = ∑ j ∈ range (d+1), p (k-2*(j:ℤ)))
variable {Good : (ℤ → ℕ) → ℤ → Prop}
variable (hg : ∀ p C, Good p C ↔ ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C →
  p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b))

include hw in
lemma window_weak (p : ℤ → ℕ) (C : ℤ)
    (h : ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C → p a ≤ p b) (d : ℕ) :
    ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*(C+d) → W p d a ≤ W p d b :=
  fun a b h₁ h₂ h₃ => (window_comparison hw p C h d a b h₁ h₂ h₃).1

include hw hg in
/-- The long even interval supplies a strict contribution. Shorter intervals may
    have either parity of starting point and only need to contribute weakly. -/
theorem paired_comparison (p q : ℤ → ℕ) (C s u v z : ℤ) (i : ℕ) (hi : 2 ≤ i)
    (hgood : Good p C) (_hC : 2 ≤ C) (hCs : s < C) (hs : s ≤ 2*i)
    (hu : s ≤ u+(i:ℤ)-1) (hv : s ≤ v+i) (hz : s ≤ z+2*i-3)
    (hq : ∀ k, q k = W p (2*i) k + W p (i-1) (k-u) + W p i (k-v) +
      W (W p (i-2)) (i-1) (k-z)) : Good q (C+s) := by
  apply (hg _ _).2
  have h := (hg _ _).1 hgood
  have weak (a b : ℤ) (h₁ : a ≤ b) (h₂ : a%2=b%2) (h₃ : a+b ≤ 2*C) := (h a b h₁ h₂ h₃).1
  intro a b hab hp hc
  have main := window_comparison hw p C weak (2*i) a b hab hp (by omega)
  have x := window_weak hw p C weak (i-1) (a-u) (b-u) (by omega) (by omega) (by omega)
  have y := window_weak hw p C weak i (a-v) (b-v) (by omega) (by omega) (by omega)
  have t := window_weak hw (W p (i-2)) (C+(i-2:ℕ)) (window_weak hw p C weak (i-2))
    (i-1) (a-z) (b-z) (by omega) (by omega) (by omega)
  rw [hq a, hq b]
  constructor
  · omega
  intro hlt hlo hhi
  let j := ((max 0 (b-2*C)+1)/2).toNat
  have je : (j:ℤ) = (max 0 (b-2*C)+1)/2 := Int.toNat_of_nonneg (by omega)
  have hj : j ≤ 2*i := by omega
  have hjb : a+2*j < b := by omega
  have hpair := h (a-2*(2*i:ℕ)+2*j) (b-2*j) (by omega) (by omega) (by omega)
  have sharp := main.2 j hj hjb (hpair.2 (by omega) (by omega) (by omega))
  omega

include hw in
lemma window_reflect (p : ℤ → ℕ) (d : ℕ) (N k : ℤ) :
    W p d (N-k) = W (fun j => p (N-j)) d (k+2*d) := by
  rw [hw, hw, ← sum_range_reflect (fun j : ℕ => p (N-(k+2*d-2*j))) (d+1)]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  congr 1
  omega

end PairComparison

section Factors

variable {G F : ℕ → ℕ[X]}
variable (gg : ∀ n, G n = ∑ j ∈ range n, X^(2*j))
variable (ff : ∀ n, F n = 1 + ∑ j ∈ range n, X^(2*j+1))

include gg in
lemma geom_right (n : ℕ) : G (n+1) = G n + X^(2*n) := by
  simp [gg, sum_range_succ]

include gg in
lemma geom_left (n : ℕ) : G (n+1) = 1 + X^2 * G n := by
  rw [gg, gg, sum_range_succ', mul_sum, add_comm]
  simp only [mul_zero, pow_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← pow_add]
  congr 1
  omega

include gg in
lemma geom_double (n : ℕ) : G (2*n) = G n * (1+X^(2*n)) := by
  rw [show 2*n = n+n by omega, gg, sum_range_add, ← gg, mul_add, mul_one]
  congr 1
  rw [gg, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← pow_add]
  congr 1
  omega

include gg ff in
lemma factor_geom (n : ℕ) : F n = 1+X*G n := by
  rw [ff, gg, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ, mul_comm]

include gg ff in
/-- The even part of a pair of factors consists of a full interval and a
    translated rectangle. The two remaining intervals give its odd part. -/
theorem pair_intervals (i : ℕ) (hi : 2 ≤ i) :
    F i * F (i+1) = G (2*i+1) + X*G i + X*G (i+1) + X^4*G (i-1)*G i := by
  have shape : G (i+1) = (1+X^(2*i)) + X^2*G (i-1) := by
    rw [geom_right gg i]
    have e := geom_left gg (i-1)
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at e
    rw [e]
    ring
  rw [factor_geom gg ff i, factor_geom gg ff (i+1), geom_left gg (2*i), geom_double gg i]
  rw [shape]
  ring

end Factors

section Coefficients

variable {V : ℕ[X] → ℤ → ℕ}
variable (vv : ∀ p k, V p k = if k < 0 then 0 else p.coeff k.toNat)
variable {W : (ℤ → ℕ) → ℕ → ℤ → ℕ}
variable (hw : ∀ p d k, W p d k = ∑ j ∈ range (d+1), p (k-2*(j:ℤ)))
variable {G F : ℕ → ℕ[X]}
variable (gg : ∀ n, G n = ∑ j ∈ range n, X^(2*j))
variable (ff : ∀ n, F n = 1 + ∑ j ∈ range n, X^(2*j+1))

include vv in
lemma extended_add (p q : ℕ[X]) (k : ℤ) : V (p+q) k = V p k + V q k := by
  by_cases h : k < 0 <;> simp [vv, h]

include vv in
lemma extended_shift (p : ℕ[X]) (d : ℕ) (k : ℤ) : V (p*X^d) k = V p (k-d) := by
  rw [vv, vv, coeff_mul_X_pow']
  split_ifs <;> first | rfl | omega | (congr 1; omega)

include vv hw gg in
lemma geom_window (p : ℕ[X]) (d : ℕ) : V (p*G (d+1)) = W (V p) d := by
  funext k
  induction d with
  | zero => simp [gg, hw]
  | succ d ih =>
    rw [geom_right gg (d+1), mul_add, extended_add vv, ih, extended_shift vv, window_right hw]
    push_cast
    rfl

include vv hw gg ff in
lemma pair_coefficient (p : ℕ[X]) (i : ℕ) (hi : 2 ≤ i) (k : ℤ) :
    V (p*(F i*F (i+1))) k = W (V p) (2*i) k + W (V p) (i-1) (k-1) +
      W (V p) i (k-1) + W (W (V p) (i-2)) (i-1) (k-4) := by
  have e : p*(F i*F (i+1)) = p*G (2*i+1) + (p*G i)*X^1 +
      (p*G (i+1))*X^1 + (p*G (i-1)*G i)*X^4 := by
    rw [pair_intervals gg ff i hi]
    ring
  have first (t : ℕ[X]) : V (t*G i) = W (V t) (i-1) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ i by omega)] using geom_window vv hw gg t (i-1)
  have second : V (p*G (i-1)) = W (V p) (i-2) := by
    simpa [show i-2+1 = i-1 by omega] using geom_window vv hw gg p (i-2)
  rw [e, extended_add vv, extended_add vv, extended_add vv, extended_shift vv,
    extended_shift vv, extended_shift vv, geom_window vv hw gg, first, geom_window vv hw gg,
    first, second]
  norm_num

include hw in
lemma mirrored_window (p : ℤ → ℕ) (d : ℕ) (M k : ℤ) :
    W p d (M+2*d-k) = W (fun j => p (M-j)) d k := by
  convert window_reflect hw p d M (k-2*d) using 1 <;> congr 1 <;> ring

include hw in
lemma pair_reflection (p q : ℤ → ℕ) (i : ℕ) (hi : 2 ≤ i) (M : ℤ)
    (hq : ∀ k, q k = W p (2*i) k + W p (i-1) (k-1) + W p i (k-1) +
      W (W p (i-2)) (i-1) (k-4)) (k : ℤ) :
    let r := fun j => p (M-j)
    q (M+4*i-k) = W r (2*i) k + W r (i-1) (k-(2*i+1)) +
      W r i (k-(2*i-1)) + W (W r (i-2)) (i-1) (k-2) := by
  dsimp only
  rw [hq]
  have e : (fun j => W p (i-2) (M+2*(i-2:ℕ)-j)) = W (fun j => p (M-j)) (i-2) :=
    funext (mirrored_window hw p (i-2) M)
  rw [show M+4*i-k = M+2*(2*i:ℕ)-k by omega, mirrored_window hw]
  rw [show M+2*(2*i:ℕ)-k-1 = M+2*(i-1:ℕ)-(k-(2*i+1)) by omega, mirrored_window hw]
  rw [show M+2*(i-1:ℕ)-(k-(2*i+1)) = M+2*i-(k-(2*i-1)) by omega, mirrored_window hw]
  rw [show M+2*(2*i:ℕ)-k-4 = (M+2*(i-2:ℕ))+2*(i-1:ℕ)-(k-2) by omega,
    mirrored_window hw, e]

end Coefficients

section Seeds

lemma horner_coefficient (l : List ℕ) (k : ℕ) :
    (l.foldr (fun (c : ℕ) (q : ℕ[X]) => (c : ℕ[X])+X*q) 0).coeff k = l[k]?.getD 0 := by
  induction l generalizing k with
  | nil => simp
  | cons c l ih =>
    cases k with
    | zero => simp [coeff_natCast_ite]
    | succ k => simp [coeff_natCast_ite, coeff_X_mul, ih]

variable {Good : (ℤ → ℕ) → ℤ → Prop}
variable (hg : ∀ p C, Good p C ↔ ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C →
  p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b))

include hg in
lemma finite_comparison (p : ℤ → ℕ) (c : ℕ) (f : Fin (2*c+1) → ℕ)
    (hneg : ∀ k, k < 0 → p k = 0) (ht : ∀ i : Fin (2*c+1), p i.val = f i)
    (hpos : ∀ j : Fin (2*c+1), 2 ≤ j.val → 0 < f j)
    (test : ∀ i j : Fin (2*c+1), i.val < j.val → i.val%2 = j.val%2 →
      i.val+j.val ≤ 2*c → f i ≤ f j ∧ (2 ≤ j.val → f i < f j)) : Good p c := by
  apply (hg _ _).2
  intro a b hab hp hC
  by_cases eq : a = b
  · subst b
    exact ⟨le_rfl, by omega⟩
  by_cases hb : b < 0
  · simp [hneg b hb, hneg a (by omega), show ¬ (2:ℤ) ≤ b by omega]
  by_cases high : 2*(c:ℤ) < b
  · simp [hneg a (by omega), show ¬ b ≤ 2*c by omega]
  let j : Fin (2*c+1) := ⟨b.toNat, by omega⟩
  have bj : (j.val:ℤ) = b := Int.toNat_of_nonneg (by omega)
  have ej : p b = f j := bj ▸ ht j
  by_cases ha : a < 0
  · rw [hneg a ha, ej]
    exact ⟨Nat.zero_le _, fun _ h _ => hpos j (by omega)⟩
  let i : Fin (2*c+1) := ⟨a.toNat, by omega⟩
  have ai : (i.val:ℤ) = a := Int.toNat_of_nonneg (by omega)
  have ei : p a = f i := ai ▸ ht i
  have htst := test i j (by omega) (by omega) (by omega)
  rw [ei, ej]
  exact ⟨htst.1, fun _ h _ => htst.2 (by omega)⟩

variable {V : ℕ[X] → ℤ → ℕ}
variable (vv : ∀ p k, V p k = if k < 0 then 0 else p.coeff k.toNat)

include vv hg in
lemma seed_forward (p : ℕ[X]) (l : List ℕ) (c : ℕ)
    (h : p = l.foldr (fun (a : ℕ) (q : ℕ[X]) => (a:ℕ[X])+X*q) 0)
    (pos : ∀ j : Fin (2*c+1), 2 ≤ j.val → 0 < l[j.val]?.getD 0)
    (test : ∀ i j : Fin (2*c+1), i.val < j.val → i.val%2 = j.val%2 → i.val+j.val ≤ 2*c →
      l[i.val]?.getD 0 ≤ l[j.val]?.getD 0 ∧ (2 ≤ j.val → l[i.val]?.getD 0 < l[j.val]?.getD 0)) :
    Good (V p) c := by
  apply finite_comparison hg (V p) c (fun i => l[i.val]?.getD 0) _ _ pos test
  · intro k hk
    simp [vv, hk]
  · intro i
    rw [vv, if_neg (by omega), h, horner_coefficient]
    rfl

include vv hg in
lemma seed_backward (p : ℕ[X]) (l : List ℕ) (D c : ℕ) (len : l.length = D+1)
    (hc : 2*c ≤ D) (h : p = l.foldr (fun (a : ℕ) (q : ℕ[X]) => (a:ℕ[X])+X*q) 0)
    (pos : ∀ j : Fin (2*c+1), 2 ≤ j.val → 0 < l[D-j.val]?.getD 0)
    (test : ∀ i j : Fin (2*c+1), i.val < j.val → i.val%2 = j.val%2 → i.val+j.val ≤ 2*c →
      l[D-i.val]?.getD 0 ≤ l[D-j.val]?.getD 0 ∧
      (2 ≤ j.val → l[D-i.val]?.getD 0 < l[D-j.val]?.getD 0)) :
    Good (fun k => V p (D-k)) c := by
  apply finite_comparison hg _ c (fun i => l[D-i.val]?.getD 0) _ _ pos test
  · intro k hk
    rw [vv, if_neg (by omega), h, horner_coefficient, List.getElem?_eq_none (by omega)]
    rfl
  · intro i
    have := i.isLt
    rw [vv, if_neg (by omega), h, horner_coefficient]
    congr 2
    omega

end Seeds

section InitialProducts

variable {V : ℕ[X] → ℤ → ℕ}
variable (vv : ∀ p k, V p k = if k < 0 then 0 else p.coeff k.toNat)
variable {Good : (ℤ → ℕ) → ℤ → Prop}
variable (hg : ∀ p C, Good p C ↔ ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C →
  p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b))
variable {F B : ℕ → ℕ[X]}
variable (ff : ∀ n, F n = 1 + ∑ j ∈ range n, X^(2*j+1))
variable (b1 : B 1 = 1) (bs : ∀ n, 1 ≤ n → B (n+1) = B n * F (n+1))

/-- The remaining product after removing the factor `1+X`. -/
lemma tail_product_exists (F : ℕ → ℕ[X]) : ∃ B : ℕ → ℕ[X], B 1 = 1 ∧
    ∀ n, 1 ≤ n → B (n+1) = B n * F (n+1) := by
  refine ⟨fun n => ∏ i ∈ Icc 2 n, F i, by simp, ?_⟩
  intro n hn
  exact prod_Icc_succ_top (by omega) F

include ff b1 bs in
lemma restore_first_factor (n : ℕ) (hn : 1 ≤ n) : P n = (1+X)*B n := by
  induction n, hn using Nat.le_induction with
  | base => simp [P, b1]
  | succ n hn ih => rw [OMA.R_oeis_a039824_R1.product_step ff, bs n hn, ih, mul_assoc]

include vv hg ff b1 bs in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
lemma seed_7 : Good (V (B 7)) 21 ∧ Good (fun k => V (B 7) (48-k)) 23 := by
  let l : List ℕ := [1, 6, 15, 26, 45, 71, 101, 144, 191, 248, 315, 382,
    465, 540, 627, 706, 781, 858, 908, 974, 991, 1036, 1021, 1031,
    997, 959, 925, 831, 815, 669, 681, 497, 538, 338, 399, 208,
    275, 114, 174, 54, 99, 21, 49, 6, 20, 1, 6, 0,
    1]
  have h : B 7 = l.foldr (fun (c : ℕ) (p : ℕ[X]) => (c:ℕ[X])+X*p) 0 := by
    rw [bs 6 (by decide), bs 5 (by decide), bs 4 (by decide), bs 3 (by decide), bs 2 (by decide), bs 1 (by decide), b1]
    norm_num [ff, sum_range_succ, l, List.foldr]
    ring
  exact ⟨seed_forward hg vv (B 7) l 21 h (by decide) (by decide),
    seed_backward hg vv (B 7) l 48 23 (by decide) (by decide) h (by decide) (by decide)⟩

include vv hg ff b1 bs in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
lemma seed_8 : Good (V (B 8)) 28 ∧ Good (fun k => V (B 8) (63-k)) 31 := by
  let l : List ℕ := [1, 7, 21, 42, 77, 132, 204, 306, 438, 601, 810, 1050,
    1342, 1673, 2044, 2466, 2904, 3398, 3883, 4407, 4914, 5415, 5909, 6330,
    6772, 7064, 7411, 7546, 7750, 7734, 7745, 7616, 7393, 7214, 6734, 6575,
    5844, 5765, 4821, 4858, 3769, 3927, 2781, 3036, 1927, 2236, 1245, 1560,
    743, 1023, 404, 624, 196, 349, 82, 175, 28, 76, 7, 27,
    1, 7, 0, 1]
  have h : B 8 = l.foldr (fun (c : ℕ) (p : ℕ[X]) => (c:ℕ[X])+X*p) 0 := by
    rw [bs 7 (by decide), bs 6 (by decide), bs 5 (by decide), bs 4 (by decide), bs 3 (by decide), bs 2 (by decide), bs 1 (by decide), b1]
    norm_num [ff, sum_range_succ, l, List.foldr]
    ring
  exact ⟨seed_forward hg vv (B 8) l 28 h (by decide) (by decide),
    seed_backward hg vv (B 8) l 63 31 (by decide) (by decide) h (by decide) (by decide)⟩

end InitialProducts

section Induction

variable {W : (ℤ → ℕ) → ℕ → ℤ → ℕ}
variable (hw : ∀ p d k, W p d k = ∑ j ∈ range (d+1), p (k-2*(j:ℤ)))
variable {Good : (ℤ → ℕ) → ℤ → Prop}
variable (hg : ∀ p C, Good p C ↔ ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C →
  p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b))
variable {V : ℕ[X] → ℤ → ℕ}
variable (vv : ∀ p k, V p k = if k < 0 then 0 else p.coeff k.toNat)
variable {G F B : ℕ → ℕ[X]}
variable (gg : ∀ n, G n = ∑ j ∈ range n, X^(2*j))
variable (ff : ∀ n, F n = 1 + ∑ j ∈ range n, X^(2*j+1))
variable (b1 : B 1 = 1) (bs : ∀ n, 1 ≤ n → B (n+1) = B n * F (n+1))

include hg in
lemma smaller_center (p : ℤ → ℕ) {a b : ℤ} (h : Good p b) (hle : a ≤ b) : Good p a := by
  apply (hg _ _).2
  intro u v huv hp hc
  have e := (hg _ _).1 h u v huv hp (by omega)
  exact ⟨e.1, fun h₁ h₂ h₃ => e.2 h₁ h₂ (by omega)⟩

include hw hg vv gg ff bs in
lemma advance_centers (n : ℕ) (hn : 1 ≤ n) (C D : ℤ) (hC : n+1 < C) (hD : 2*n+1 < D)
    (front : Good (V (B n)) C) (back : Good (fun k => V (B n) ((n:ℤ)^2-1-k)) D) :
    Good (V (B (n+2))) (C+(n+1)) ∧
    Good (fun k => V (B (n+2)) (((n+2:ℕ):ℤ)^2-1-k)) (D+(2*n+1)) := by
  let i := n+1
  have hi : 2 ≤ i := by dsimp [i]; omega
  have prod : B (n+2) = B n * (F i*F (i+1)) := by
    rw [bs (n+1) (by omega), bs n hn, mul_assoc]
  have spec (k : ℤ) := (congrArg (fun p => V p k) prod).trans (pair_coefficient vv hw gg ff (B n) i hi k)
  constructor
  · change Good (V (B (n+2))) (C+(i:ℤ))
    apply paired_comparison hw hg _ _ C i 1 1 4 i hi front <;> first | exact spec | (try dsimp [i] at *; omega)
  · let M := (n:ℤ)^2-1
    have refl := pair_reflection hw _ _ i hi M spec
    have deg : ((n+2:ℕ):ℤ)^2-1 = M+4*i := by dsimp [M,i]; ring
    rw [deg]
    apply paired_comparison hw hg _ _ D (2*n+1) (2*i+1) (2*i-1) 2 i hi back <;>
      first | exact refl | (try dsimp [i] at *; omega)

include hw hg vv gg ff b1 bs in
/-- The lower and upper estimates use the same pair of factors viewed from
    opposite ends. The second center is within a linear term of half the degree. -/
theorem quadratic_centers (n : ℕ) (hn : 7 ≤ n) :
    Good (V (B n)) (((n^2+35)/4:ℕ):ℤ) ∧
    Good (fun k => V (B n) ((n:ℤ)^2-1-k)) (((n^2-n+4)/2:ℕ):ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases seven : n = 7
    · subst n
      exact seed_7 vv hg ff b1 bs
    by_cases eight : n = 8
    · subst n
      have e := seed_8 vv hg ff b1 bs
      exact ⟨smaller_center hg _ e.1 (by decide), smaller_center hg _ e.2 (by decide)⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    have hm : 7 ≤ m := by omega
    have ih' := ih m (by omega) hm
    have big : 7*m ≤ m^2 := by simpa [sq] using Nat.mul_le_mul_right m hm
    have e := advance_centers hw hg vv gg ff bs m (by omega) _ _ (by omega) (by omega) ih'.1 ih'.2
    have f : (m+2)^2+35 = m^2+35+4*(m+1) := by ring
    have g : (m+2)^2-m.succ.succ+4 = m^2-m+4+2*(2*m+1) := by
      rw [show (m+2)^2 = m^2+4*m+4 by ring]
      omega
    have f' : ((m+2)^2+35)/4 = (m^2+35)/4+(m+1) := by omega
    have g' : ((m+2)^2-(m+2)+4)/2 = (m^2-m+4)/2+(2*m+1) := by omega
    rw [f', g']
    push_cast
    exact e

end Induction

/-- Record the two reflected inequalities on the product with its first factor
    removed. Coefficients at negative degrees are extended by zero. -/
theorem tail_comparisons (n : ℕ) (hn : 7 ≤ n) : ∃ p : ℤ → ℕ,
    (∀ k : ℕ, (P n).coeff k = p k+p ((k:ℤ)-1)) ∧
    (let c : ℤ := ((n^2+35)/4:ℕ)
     ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*c →
       p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*c → p a < p b)) ∧
    (let c : ℤ := ((n^2-n+4)/2:ℕ)
     let r := fun k : ℤ => p (((n^2:ℕ):ℤ)-1-k)
     ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*c →
       r a ≤ r b ∧ (a < b → 2 ≤ b → b ≤ 2*c → r a < r b)) := by
  let F (i : ℕ) : ℕ[X] := 1 + ∑ j ∈ range i, X^(2*j+1)
  let G (i : ℕ) : ℕ[X] := ∑ j ∈ range i, X^(2*j)
  let W (p : ℤ → ℕ) (d : ℕ) (k : ℤ) := ∑ j ∈ range (d+1), p (k-2*(j:ℤ))
  let V (p : ℕ[X]) (k : ℤ) := if k < 0 then 0 else p.coeff k.toNat
  let Good (p : ℤ → ℕ) (C : ℤ) : Prop := ∀ a b : ℤ, a ≤ b → a%2=b%2 → a+b ≤ 2*C →
    p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b)
  obtain ⟨B, b1, bs⟩ := tail_product_exists F
  have t := quadratic_centers (W:=W) (Good:=Good) (V:=V) (G:=G) (F:=F)
    (fun _ _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) b1 bs n hn
  refine ⟨V (B n), ?_, t.1, ?_⟩
  · intro k
    have e : P n = B n + B n*X^1 := by
      rw [restore_first_factor (F:=F) (fun _ => rfl) b1 bs n (by omega)]
      ring
    calc
      (P n).coeff k = V (P n) k := by simp [V]
      _ = V (B n) k+V (B n) ((k:ℤ)-1) := by
        rw [e, extended_add (V:=V) (fun _ _ => rfl), extended_shift (V:=V) (fun _ _ => rfl)]
        rfl
  · simpa only [Nat.cast_pow] using t.2

/-- Interleaving adjacent entries turns a reflected comparison on each
    parity into an ordinary strict comparison. -/
lemma interleaved_reflection (p : ℤ → ℕ) (C a b : ℤ)
    (h : ∀ u v : ℤ, u ≤ v → u%2=v%2 → u+v ≤ 2*C →
      p u ≤ p v ∧ (u < v → 2 ≤ v → v ≤ 2*C → p u < p v))
    (ha : 0 ≤ a) (hab : a < b) (hb : 2 ≤ b) (hc : a+b ≤ 2*C) :
    p a+p (a-1) < p b+p (b-1) := by
  by_cases par : a%2=b%2
  · have x := h a b (by omega) par (by omega)
    have y := h (a-1) (b-1) (by omega) (by omega) (by omega)
    have sharp := x.2 hab hb (by omega)
    omega
  · have x := h a (b-1) (by omega) (by omega) (by omega)
    have y := h (a-1) b (by omega) (by omega) (by omega)
    have sharp := y.2 (by omega) hb (by omega)
    omega

/-- Comparisons can cross the rising cutoff whenever the midpoint of their
    degrees remains in the controlled range. -/
theorem front_reflection (n i j : ℕ) (hn : 7 ≤ n) (hij : i < j)
    (hc : i+j ≤ 2*((n^2+35)/4)) : (P n).coeff i < (P n).coeff j := by
  by_cases small : j ≤ 1
  · exact OMA.R_oeis_a039824_R1_H1_R1.front_increasing n i j hij (by omega)
  obtain ⟨p, coeff, front, _⟩ := tail_comparisons n hn
  dsimp only at front
  rw [coeff i, coeff j]
  exact interleaved_reflection p _ i j front (by omega) (by omega) (by omega) (by omega)

/-- The same midpoint comparison holds at the leading end. -/
theorem back_reflection (n i j : ℕ) (hn : 7 ≤ n) (hi : 1 ≤ i) (ij : i < j)
    (hj : j ≤ n^2) (hc : i+j ≤ 2*((n^2-n+4)/2)) :
    (P n).coeff (n^2-i) < (P n).coeff (n^2-j) := by
  obtain ⟨p, coeff, _, back⟩ := tail_comparisons n hn
  let r (k : ℤ) := p (((n^2:ℕ):ℤ)-1-k)
  have co (k : ℕ) (hk : k ≤ n^2) : (P n).coeff (n^2-k) = r k+r ((k:ℤ)-1) := by
    rw [coeff]
    change _ = p (((n^2:ℕ):ℤ)-1-k) + p (((n^2:ℕ):ℤ)-1-((k:ℤ)-1))
    rw [show (((n^2:ℕ):ℤ)-1-(k:ℤ)) = ((n^2-k:ℕ):ℤ)-1 by omega,
      show (((n^2:ℕ):ℤ)-1-((k:ℤ)-1)) = ((n^2-k:ℕ):ℤ) by omega, add_comm]
  rw [co i (by omega), co j hj]
  exact interleaved_reflection r _ i j back (by omega) (by omega) (by omega) (by omega)

/-- Strict increase includes the step leaving the front center. -/
theorem front_step (n k : ℕ) (hn : 7 ≤ n) (hk : k ≤ (n^2+35)/4) :
    (P n).coeff k < (P n).coeff (k+1) := by
  by_cases h : k = 0
  · exact OMA.R_oeis_a039824_R1_H1_R1.front_increasing n k (k+1) (by omega) (by omega)
  obtain ⟨p, coeff, front, _⟩ := tail_comparisons n hn
  dsimp only at front
  have t := front ((k:ℤ)-1) ((k:ℤ)+1) (by omega) (by omega) (by omega)
  have ts := t.2 (by omega) (by omega) (by omega)
  rw [coeff k, coeff (k+1)]
  push_cast
  rw [add_sub_cancel_right]
  omega

/-- Read from the top degree downwards, the coefficients strictly increase from
    index 1 through the reverse center plus one. -/
theorem backward_step (n t : ℕ) (hn : 7 ≤ n) (ht : 1 ≤ t) (hc : t ≤ (n^2-n+4)/2)
    (hd : t+1 ≤ n^2) : (P n).coeff (n^2-t) < (P n).coeff (n^2-(t+1)) := by
  obtain ⟨p, coeff, _, back⟩ := tail_comparisons n hn
  dsimp only at back
  have e := back ((t:ℤ)-1) ((t:ℤ)+1) (by omega) (by omega) (by omega)
  have es := e.2 (by omega) (by omega) (by omega)
  rw [coeff, coeff]
  have a : ((n^2-t:ℕ):ℤ) = ((n^2:ℕ):ℤ)-1-((t:ℤ)-1) := by omega
  have b : ((n^2-(t+1):ℕ):ℤ)-1 = ((n^2:ℕ):ℤ)-1-((t:ℤ)+1) := by omega
  have c : ((n^2-t:ℕ):ℤ)-1 = ((n^2-(t+1):ℕ):ℤ) := by omega
  rw [b, ← c, a]
  omega

/-- Every maximizing degree lies in an explicit interval; no uniqueness
    assumption is needed. -/
theorem peak_location (n m : ℕ) (hn : 7 ≤ n) (hm : m ≤ n^2-5)
    (peak : ∀ k : ℕ, k ≤ n^2-5 → (P n).coeff k ≤ (P n).coeff m) :
    (n^2+35)/4 < m ∧ m < n^2-(n^2-n+4)/2 := by
  have big : 49 ≤ n^2 := by nlinarith
  constructor
  · by_contra! e
    have s := front_step n m hn e
    have := peak (m+1) (by omega)
    omega
  · by_contra! e
    have h := backward_step n (n^2-m) hn (by omega) (by omega) (by omega)
    have x : n^2-(n^2-m) = m := by omega
    have y := peak (n^2-(n^2-m+1)) (by omega)
    rw [x] at h
    omega

section FiniteRows

/-- Remove a lower endpoint of the interval and increase the lower bound for
    the remaining values. Successful termination certifies injectivity. -/
lemma peel_sound (a : ℕ → ℕ) (T : ℕ → ℕ → ℕ → Bool)
    (base : ∀ l v, T 0 l v = decide (v ≤ a l))
    (step : ∀ d l v, T (d+1) l v = if a l < a (l+d+1) then
        decide (v ≤ a l) && T d (l+1) (a l+1)
      else decide (v ≤ a (l+d+1)) && T d l (a (l+d+1)+1))
    (d l v : ℕ) (ok : T d l v = true) :
    (∀ k ∈ Set.Icc l (l+d), v ≤ a k) ∧ Set.InjOn a (Set.Icc l (l+d)) := by
  induction d generalizing l v with
  | zero =>
    rw [base, decide_eq_true_eq] at ok
    simpa using ok
  | succ d ih =>
    rw [step] at ok
    split at ok <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    · obtain ⟨lower, inj⟩ := ih (l+1) (a l+1) ok.2
      have rem (k : ℕ) (h : k ∈ Set.Icc l (l+(d+1))) (hne : k ≠ l) : k ∈ Set.Icc (l+1) (l+1+d) :=
        ⟨by have := h.1; omega, by have := h.2; omega⟩
      constructor
      · intro k hk
        by_cases he : k=l
        · simpa [he] using ok.1
        · exact ok.1.trans ((Nat.le_succ _).trans (lower k (rem k hk he)))
      · intro i hi j hj he
        by_cases ei : i=l
        · by_contra hne
          have := lower j (rem j hj (by omega))
          subst i
          omega
        by_cases ej : j=l
        · have := lower i (rem i hi ei)
          subst j
          omega
        exact inj (rem i hi ei) (rem j hj ej) he
    · obtain ⟨lower, inj⟩ := ih l (a (l+d+1)+1) ok.2
      have rem (k : ℕ) (h : k ∈ Set.Icc l (l+(d+1))) (hne : k ≠ l+d+1) : k ∈ Set.Icc l (l+d) :=
        ⟨h.1, by have := h.2; omega⟩
      constructor
      · intro k hk
        by_cases he : k=l+d+1
        · simpa [he] using ok.1
        · exact ok.1.trans ((Nat.le_succ _).trans (lower k (rem k hk he)))
      · intro i hi j hj he
        by_cases ei : i=l+d+1
        · by_contra hne
          have := lower j (rem j hj (by omega))
          rw [ei] at he
          omega
        by_cases ej : j=l+d+1
        · have := lower i (rem i hi ei)
          rw [ej] at he
          omega
        exact inj (rem i hi ei) (rem j hj ej) he

end FiniteRows

/-- With a base exceeding every coefficient, evaluation encodes the coefficient
    vector without carries. Dividing once by the base evaluates `divX`. -/
theorem coefficient_digit (b : ℕ) (hb : 0 < b) (k : ℕ) (p : ℕ[X])
    (bound : ∀ j, p.coeff j < b) : (p.eval b / b^k) % b = p.coeff k := by
  induction k generalizing p with
  | zero =>
    have e := congrArg (fun q : ℕ[X] => q.eval b) (divX_mul_X_add p)
    simp only [eval_add, eval_mul, eval_X, eval_C] at e
    rw [pow_zero, Nat.div_one, ← e, Nat.mul_comm (p.divX.eval b) b, Nat.mul_add_mod, Nat.mod_eq_of_lt (bound 0)]
  | succ k ih =>
    have e := congrArg (fun q : ℕ[X] => q.eval b) (divX_mul_X_add p)
    simp only [eval_add, eval_mul, eval_X, eval_C] at e
    have hd : p.eval b / b = p.divX.eval b := by
      rw [← e, Nat.mul_comm (p.divX.eval b) b, add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (bound 0), zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hd, ih _ (fun j => by rw [coeff_divX]; exact bound _), coeff_divX]

lemma coefficient_le_mass (p : ℕ[X]) (k : ℕ) : p.coeff k ≤ p.eval 1 := by
  by_cases h : k ≤ p.natDegree
  · rw [eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact single_le_sum (fun j _ => Nat.zero_le (p.coeff j)) (mem_range.mpr (by omega))
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]

lemma total_mass (n : ℕ) : (P n).eval 1 = (n+1).factorial := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [OMA.R_oeis_a039824_R1.product_step
      (factor := fun i => 1 + ∑ j ∈ range i, (X:ℕ[X])^(2*j+1)) (fun _ => rfl), eval_mul, ih,
      Nat.factorial_succ (n+1)]
    simp [eval_add, eval_finsetSum, mul_comm, Nat.add_comm]

theorem product_at_base (b n : ℕ) (hb : 2 ≤ b) : (P n).eval b =
    ∏ i ∈ range n, (1+b*((b^(2*(i+1))-1)/(b^2-1))) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [OMA.R_oeis_a039824_R1.product_step
      (factor := fun i => 1 + ∑ j ∈ range i, (X:ℕ[X])^(2*j+1)) (fun _ => rfl), eval_mul, ih, prod_range_succ]
    simp only [eval_add, eval_one, eval_finsetSum, eval_pow, eval_X]
    congr 2
    calc
      (∑ j ∈ range (n+1), b^(2*j+1)) = b*(∑ j ∈ range (n+1), (b^2)^j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [pow_succ, pow_mul, mul_comm]
      _ = _ := by rw [Nat.geomSum_eq (show 2 ≤ b^2 by nlinarith), ← pow_mul]

/-- Extract any coefficient of the original product directly from a binary
    shift of its value at `2^w`. -/
theorem packed_coefficient (n w k : ℕ) (hbase : 2 ≤ 2^w) (hwidth : (n+1).factorial < 2^w) :
    let b : ℕ := 2^w
    let z := ∏ i ∈ range n, (1+b*((b^(2*(i+1))-1)/(b^2-1)))
    (z >>> (w*k)) % b = (P n).coeff k := by
  dsimp only
  rw [← product_at_base _ _ hbase, Nat.shiftRight_eq_div_pow, pow_mul]
  exact coefficient_digit _ (by omega) k _ (fun j =>
    (coefficient_le_mass (P n) j).trans_lt ((total_mass n).symm ▸ hwidth))

/-- First isolate a small block of binary digits. This bounds the size of
    intermediate integers when checking a whole row of coefficients. -/
theorem block_digit (z w s k : ℕ) (hs : 0 < s) :
    let block := (z >>> (w*s*(k/s))) % 2^(w*s)
    (block >>> (w*(k%s))) % 2^w = (z >>> (w*k)) % 2^w := by
  dsimp only
  simp only [Nat.shiftRight_eq_div_pow]
  have hr := Nat.mod_lt k hs
  have power : (2:ℕ)^(w*s) = 2^(w*(k%s)) * 2^(w*(s-k%s)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hr.le]
  have dvd : (2:ℕ)^w ∣ 2^(w*(s-k%s)) :=
    pow_dvd_pow _ (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left w (show 1 ≤ s-k%s by omega))
  rw [power, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd, Nat.div_div_eq_div_mul, ← pow_add]
  rw [show w*s*(k/s)+w*(k%s) = w*k by
    calc w*s*(k/s)+w*(k%s) = w*((k%s)+s*(k/s)) := by ring
         _ = w*k := by rw [Nat.mod_add_div]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 24000 in
/-- Check the full distinct-value conjecture, including comparisons across
    the maximum, for each input in the indicated finite range. -/
theorem exact_small_values (n : ℕ) (hn : 7 ≤ n) (hmax : n ≤ 64) : a n = n^2-3 := by
  let b : ℕ := 2^320
  let z (n : ℕ) := ∏ i ∈ range n, (1+b*((b^(2*(i+1))-1)/(b^2-1)))
  let val (n k : ℕ) :=
    let block := ((z n) >>> ((320*16)*(k/16))) % (2^(320*16))
    (block >>> (320*(k%16))) % b
  let T (c : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (fun l v => decide (v ≤ c l))
    (fun d rest l v => if c l < c (l+d+1) then decide (v ≤ c l) && rest (l+1) (c l+1)
      else decide (v ≤ c (l+d+1)) && rest l (c (l+d+1)+1))
  have ok : T (val n) (n^2-5) 0 0 = true := by
    by_cases lim0 : n ≤ 28
    · have batch : ∀ t : Fin 22, let m := 7+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 22 := ⟨n-7, by omega⟩
      have h : 7+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    by_cases lim1 : n ≤ 40
    · have batch : ∀ t : Fin 12, let m := 29+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 12 := ⟨n-29, by omega⟩
      have h : 29+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    by_cases lim2 : n ≤ 48
    · have batch : ∀ t : Fin 8, let m := 41+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 8 := ⟨n-41, by omega⟩
      have h : 41+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    by_cases lim3 : n ≤ 52
    · have batch : ∀ t : Fin 4, let m := 49+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 4 := ⟨n-49, by omega⟩
      have h : 49+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    by_cases lim4 : n ≤ 56
    · have batch : ∀ t : Fin 4, let m := 53+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 4 := ⟨n-53, by omega⟩
      have h : 53+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    by_cases lim5 : n ≤ 60
    · have batch : ∀ t : Fin 4, let m := 57+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
      let t : Fin 4 := ⟨n-57, by omega⟩
      have h : 57+t.val = n := by dsimp [t]; omega
      simpa only [h] using batch t
    have batch : ∀ t : Fin 4, let m := 61+t.val; T (val m) (m^2-5) 0 0 = true := by decide +kernel
    let t : Fin 4 := ⟨n-61, by omega⟩
    have h : 61+t.val = n := by dsimp [t]; omega
    simpa only [h] using batch t
  have sound := (peel_sound (val n) (T (val n)) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (n^2-5) 0 0 ok).2
  have digits (k : ℕ) : val n k = (P n).coeff k := by
    have bound : (65:ℕ).factorial < 2^320 := by decide +kernel
    have hw : (n+1).factorial < 2^320 := (Nat.factorial_le (Nat.succ_le_succ hmax)).trans_lt bound
    exact (block_digit (z n) 320 16 k (by decide)).trans (packed_coefficient n 320 k (by decide +kernel) hw)
  apply (OMA.R_oeis_a039824_R1.core_iff n hn).2
  simpa only [Nat.zero_add, funext digits] using sound

section TripleAlgebra
variable {G F : ℕ → ℕ[X]}
variable (gg : ∀ n, G n = ∑ j ∈ range n, X^(2*j))
variable (ff : ∀ n, F n = 1 + ∑ j ∈ range n, X^(2*j+1))

include gg in
lemma join_windows (a b : ℕ) : G (a+b) = G a + X^(2*a)*G b := by
  rw [gg, sum_range_add, ← gg, gg b, mul_sum]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [← pow_add]
  congr 1
  omega

include gg in
/-- Extend all three short odd windows by parallel edges of the same box.
    Two of their starting points are consecutive in the second boundary row. -/
lemma odd_edges (i : ℕ) (hi : 3 ≤ i) :
    ∃ R : ℕ[X], X*G i + X*G (i+1) + X*G (i+2) + X^3*(G i*G (i+1)*G (i+2)) =
      X*(G (2*i+2)+G (2*i+3)+G (2*i+4)) +
      X^3*(G (i-1)*G i*G (i+2)) + X^(2*i+3)*R := by
  let u : ℕ[X] := X^(2*(i-1))
  let v : ℕ[X] := X^(2*i)
  let w : ℕ[X] := X^(2*(i+1))
  have uv : X^2*u = v := by
    dsimp [u,v]; rw [←pow_add]; congr 1; omega
  have vw : X^2*v = w := by
    dsimp [v,w]; rw [←pow_add]; congr 1; omega
  have wx : X^2*w = X^(2*(i+2)) := by
    dsimp [w]; rw [←pow_add]; congr 1; omega
  have vy : v*X^3 = X^(2*i+3) := by dsimp [v]; rw [←pow_add]
  have ar : G i = G (i-1)+u := by simpa [u,show i-1+1=i by omega] using geom_right gg (i-1)
  have br : G (i+1) = G i+v := geom_right gg i
  have b0 : G (i+1) = 1+X^2*G i := geom_left gg i
  have a0 : G (i-1) = 1 + X^2 + X^4*G (i-3) := by
    have e := geom_left gg (i-2)
    have h := geom_left gg (i-3)
    rw [show i-2+1=i-1 by omega] at e
    rw [show i-3+1=i-2 by omega] at h
    rw [e,h]; ring
  have edges : G i * G (i+1) = G (i-1)*G i + u + v + w + u*X^2*G i + v*X^4*G (i-3) := by
    calc
      _ = G (i-1)*G i + u*G (i+1) + v*G (i-1) := by rw [br,ar]; ring
      _ = _ := by rw [b0,a0,←vw]; ring
  have ac := join_windows gg i (i+2)
  have bc := join_windows gg (i+1) (i+2)
  have cc := join_windows gg (i+2) (i+2)
  rw [show i+(i+2)=2*i+2 by omega] at ac
  rw [show i+1+(i+2)=2*i+3 by omega] at bc
  rw [show i+2+(i+2)=2*i+4 by omega] at cc
  refine ⟨(G i + X^4*G (i-3))*G (i+2),?_⟩
  rw [edges,ac,bc,cc]
  change _ = X*((G i+v*G (i+2))+(G (i+1)+w*G (i+2))+(G (i+2)+X^(2*(i+2))*G (i+2))) +
    X^3*(G (i-1)*G i*G (i+2)) + X^(2*i+3)*_
  rw [←vy,←wx,←vw,←uv]
  ring

include gg ff in
lemma even_pair (i : ℕ) (hi : 2 ≤ i) :
    1 + X^2*(G i*G (i+1)) = G (2*i+1) + X^4*(G (i-1)*G i) := by
  have h := pair_intervals gg ff i hi
  rw [factor_geom gg ff i,factor_geom gg ff (i+1)] at h
  have eq : (1+X^2*(G i*G (i+1))) + (X*G i+X*G (i+1)) =
      (G (2*i+1)+X^4*(G (i-1)*G i)) + (X*G i+X*G (i+1)) := by
    calc
      _ = (1+X*G i)*(1+X*G (i+1)) := by ring
      _ = _ := h
      _ = _ := by ring
  ext k
  simpa only [coeff_add,add_left_inj] using congrArg (fun p : ℕ[X] => p.coeff k) eq

include gg ff in
theorem optimal_triple (i : ℕ) (hi : 3 ≤ i) :
    ∃ R : ℕ[X], F i*F (i+1)*F (i+2) = G (2*i+3) +
      X^2*(G 2*G i*G (i+1)) + X^2*(G i*G (i+2)) +
      X*(G (2*i+2)+G (2*i+3)+G (2*i+4)) +
      X^3*(G (i-1)*G i*G (i+2)) + X^(2*i+3)*R := by
  obtain ⟨R,hR⟩ := odd_edges gg i hi
  have ev := even_pair gg ff (i+1) (by omega)
  rw [show 2*(i+1)+1=2*i+3 by omega,show i+1-1=i by omega] at ev
  have g2 : G 2 = 1+X^2 := by simp [gg,sum_range_succ]
  refine ⟨R,?_⟩
  rw [factor_geom gg ff i,factor_geom gg ff (i+1),factor_geom gg ff (i+2),g2]
  calc
    _ = (1+X^2*(G (i+1)*G (i+2))) + X^2*(G i*G (i+1)) + X^2*(G i*G (i+2)) +
          (X*G i+X*G (i+1)+X*G (i+2)+X^3*(G i*G (i+1)*G (i+2))) := by ring
    _ = _ := by rw [ev,hR]; ring

end TripleAlgebra

/-- A three-factor block advances strict parity reflection by 2i+2. -/
lemma triple_step_for (B : ℕ[X]) (i : ℕ) (hi : 3 ≤ i) (c : ℤ) (hc : (2*i+2:ℕ)<c)
    {V : ℕ[X] → ℤ → ℕ} {Good : (ℤ → ℕ) → ℤ → Prop} {F : ℕ → ℕ[X]}
    (vv : ∀ p k, V p k = if k<0 then 0 else p.coeff k.toNat)
    (good : ∀ p C, Good p C ↔ ∀ a b : ℤ, a≤b → a%2=b%2 → a+b≤2*C →
      p a≤p b ∧ (a<b → 2≤b → b≤2*C → p a<p b))
    (ff : ∀ j, F j=1+∑ t ∈ range j, X^(2*t+1)) (base : Good (V B) c) :
    Good (V (B*(F i*F (i+1)*F (i+2)))) (c+(2*i+2:ℕ)) := by
  let signedCoeff (p : ℕ[X]) (k : ℤ) : ℕ := if k < 0 then 0 else p.coeff k.toNat
  let strideWindow (p : ℤ → ℕ) (d : ℕ) (k : ℤ) := ∑ j ∈ range (d+1), p (k-2*(j:ℤ))
  let evenInterval (l : ℕ) : ℕ[X] := ∑ j ∈ range l, X^(2*j)
  let oneOddFactor (i : ℕ) : ℕ[X] := 1 + ∑ j ∈ range i, X^(2*j+1)

  let weakReflection (p : ℤ → ℕ) (C : ℤ) : Prop :=
    ∀ a b : ℤ, a ≤ b → a%2=b%2 → a+b ≤ 2*C → p a ≤ p b

  let strictReflection (p : ℤ → ℕ) (C : ℤ) : Prop :=
    ∀ a b : ℤ, a ≤ b → a%2=b%2 → a+b ≤ 2*C →
      p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b)

  let advances (Q : ℕ[X]) (s : ℤ) : Prop := ∀ (p : ℕ[X]) (c : ℤ),
    weakReflection (signedCoeff p) c → weakReflection (signedCoeff (p*Q)) (c+s)
  have ve : V=signedCoeff := funext fun p => funext fun k => vv p k
  have fe : F=oneOddFactor := funext ff
  have ge : Good=strictReflection := funext fun p => funext fun C => propext (good p C)
  rw [ve,ge] at base
  rw [ve,fe,ge]

  have advances_smaller {Q : ℕ[X]} {s t : ℤ} (h : advances Q s) (ht : t ≤ s) : advances Q t := by
    intro p c hp a b hab he hc
    exact h p c hp a b hab he (by omega)

  have advances_add {Q R : ℕ[X]} {s : ℤ} (hq : advances Q s) (hr : advances R s) : advances (Q+R) s := by
    intro p c hp a b hab he hc
    rw [mul_add,extended_add (V:=signedCoeff) (fun _ _ => rfl),extended_add (V:=signedCoeff) (fun _ _ => rfl)]
    exact Nat.add_le_add (hq p c hp a b hab he hc) (hr p c hp a b hab he hc)

  have advances_mul {Q R : ℕ[X]} {s t : ℤ} (hq : advances Q s) (hr : advances R t) : advances (Q*R) (s+t) := by
    intro p c hp
    rw [←mul_assoc,←add_assoc]
    exact hr (p*Q) (c+s) (hq p c hp)

  have advances_shift (n : ℕ) : advances (X^n) n := by
    intro p c hp a b hab he hc
    rw [extended_shift (V:=signedCoeff) (fun _ _ => rfl),extended_shift (V:=signedCoeff) (fun _ _ => rfl)]
    exact hp _ _ (by omega) (by omega) (by omega)

  have advances_const (t : ℕ) : advances (Polynomial.C t) 0 := by
    intro p c hp a b hab he hc
    have eval (k : ℤ) : signedCoeff (p * Polynomial.C t) k = signedCoeff p k * t := by
      by_cases hk : k < 0 <;> simp [signedCoeff,hk]
    rw [eval,eval]
    exact Nat.mul_le_mul_right t (hp a b hab he (by omega))

  have advances_nonnegative (Q : ℕ[X]) : advances Q 0 := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => exact advances_add hp hq
    | monomial n t =>
      rw [←C_mul_X_pow_eq_monomial]
      exact advances_smaller (advances_mul (advances_const t) (advances_shift n)) (by omega)

  have advances_interval (l : ℕ) (hl : 0 < l) : advances (evenInterval l) (l-1:ℕ) := by
    obtain ⟨d,rfl⟩ : ∃ d, l=d+1 := ⟨l-1,by omega⟩
    intro p c hp
    rw [geom_window (V:=signedCoeff) (W:=strideWindow) (G:=evenInterval)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)]
    exact window_weak (W:=strideWindow) (fun _ _ _ => rfl) _ c hp d

  have strict_interval (p : ℕ[X]) (c : ℤ) (s : ℕ) (sc : (s:ℤ) < c)
      (hp : strictReflection (signedCoeff p) c) :
      strictReflection (signedCoeff (p*evenInterval (s+1))) (c+s) := by
    have weak : weakReflection (signedCoeff p) c := fun a b u v w => (hp a b u v w).1
    rw [geom_window (V:=signedCoeff) (W:=strideWindow) (G:=evenInterval)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)]
    intro a b hab he hc
    have comp := window_comparison (W:=strideWindow) (fun _ _ _ => rfl) (signedCoeff p) c weak s a b hab he hc
    refine ⟨comp.1,?_⟩
    intro lt low high
    let j := ((max 0 (b-2*c)+1)/2).toNat
    have hj : (j:ℤ) = (max 0 (b-2*c)+1)/2 := Int.toNat_of_nonneg (by omega)
    apply comp.2 j (by omega) (by omega)
    exact (hp _ _ (by omega) (by omega) (by omega)).2 (by omega) (by omega) (by omega)

  have strict_with_remainder (s : ℕ) (p R : ℕ[X]) (c : ℤ) (sc : (s:ℤ)<c)
      (hp : strictReflection (signedCoeff p) c) (hr : advances R s) :
      strictReflection (signedCoeff (p*(evenInterval (s+1)+R))) (c+s) := by
    have base := strict_interval p c s sc hp
    have rest := hr p c (fun a b u v w => (hp a b u v w).1)
    intro a b u v w
    rw [mul_add,extended_add (V:=signedCoeff) (fun _ _ => rfl),extended_add (V:=signedCoeff) (fun _ _ => rfl)]
    obtain ⟨weak,strict⟩ := base a b u v w
    have cmp := rest a b u v w
    exact ⟨Nat.add_le_add weak cmp,fun h₁ h₂ h₃ => Nat.add_lt_add_of_lt_of_le (strict h₁ h₂ h₃) cmp⟩

  have advance_three (p : ℕ[X]) (i : ℕ) (hi : 3 ≤ i) (c : ℤ) (hc : (2*i+2:ℕ) < c)
      (hp : strictReflection (signedCoeff p) c) :
      strictReflection (signedCoeff (p*(oneOddFactor i*oneOddFactor (i+1)*oneOddFactor (i+2))))
        (c+(2*i+2:ℕ)) := by
    obtain ⟨R,prod⟩ := optimal_triple (G:=evenInterval) (F:=oneOddFactor)
      (fun _ => rfl) (fun _ => rfl) i hi
    let s : ℤ := (2*i+2:ℕ)
    have two := advances_interval 2 (by decide)
    have a := advances_interval i (by omega)
    have b := advances_interval (i+1) (by omega)
    have d := advances_interval (i+2) (by omega)
    have am := advances_interval (i-1) (by omega)
    have x : advances X 1 := by simpa using advances_shift 1
    have rect₁ : advances (X^2*(evenInterval 2*evenInterval i*evenInterval (i+1))) s :=
      advances_smaller (advances_mul (advances_shift 2) (advances_mul (advances_mul two a) b)) (by dsimp [s]; omega)
    have rect₂ : advances (X^2*(evenInterval i*evenInterval (i+2))) s :=
      advances_smaller (advances_mul (advances_shift 2) (advances_mul a d)) (by dsimp [s]; omega)
    have win (j : ℕ) (hj : 2*i+2 ≤ j) : advances (evenInterval j) (s-1) :=
      advances_smaller (advances_interval j (by omega)) (by dsimp [s]; omega)
    have odd : advances (X*(evenInterval (2*i+2)+evenInterval (2*i+3)+evenInterval (2*i+4))) s := by
      have h := advances_mul x (advances_add
        (advances_add (win (2*i+2) (by omega)) (win (2*i+3) (by omega))) (win (2*i+4) (by omega)))
      rw [show 1+(s-1)=s by omega] at h
      exact h
    have inner : advances (X^3*(evenInterval (i-1)*evenInterval i*evenInterval (i+2))) s :=
      advances_smaller (advances_mul (advances_shift 3) (advances_mul (advances_mul am a) d)) (by dsimp [s]; omega)
    have far : advances (X^(2*i+3)*R) s :=
      advances_smaller (advances_mul (advances_shift (2*i+3)) (advances_nonnegative R)) (by dsimp [s]; omega)
    have rem := advances_add (advances_add (advances_add (advances_add rect₁ rect₂) odd) inner) far
    rw [prod]
    convert strict_with_remainder (2*i+2) p _ c hc hp rem using 3
    ring
  exact advance_three B i hi c hc base

/-- Every nonzero even contribution in a triple uses either zero or two of the odd monomials. -/
lemma factor_support {F : ℕ → ℕ[X]} (ff : ∀ n, F n=1+∑ t ∈ range n, X^(2*t+1))
    {n j : ℕ} (h : (F n).coeff j ≠ 0) : j=0 ∨ j%2=1 ∧ j<2*n := by
  by_cases hj : j=0
  · exact Or.inl hj
  right
  have ne : (∑ t ∈ range n, ((X:ℕ[X])^(2*t+1)).coeff j) ≠ 0 := by
    simpa [ff,finsetSum_coeff,coeff_one,hj] using h
  obtain ⟨t,ht,nonzero⟩ := exists_ne_zero_of_sum_ne_zero ne
  rw [coeff_X_pow] at nonzero
  have eq : j=2*t+1 := by split at nonzero <;> simp_all
  have := mem_range.mp ht
  omega

lemma split_nonzero_coeff {p q : ℕ[X]} {k : ℕ} (h : (p*q).coeff k ≠ 0) :
    ∃ a b, a+b=k ∧ p.coeff a≠0 ∧ q.coeff b≠0 := by
  rw [coeff_mul] at h
  obtain ⟨⟨a,b⟩,hab,nonzero⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨a,b,mem_antidiagonal.mp hab,left_ne_zero_of_mul nonzero,right_ne_zero_of_mul nonzero⟩

lemma triple_even_top {F : ℕ → ℕ[X]} (ff : ∀ n, F n=1+∑ t ∈ range n, X^(2*t+1))
    (i j : ℕ) (par : j%2=0) (large : 4*i+4<j) : (F i*F (i+1)*F (i+2)).coeff j = 0 := by
  by_contra ne
  obtain ⟨d,c,hdc,hp,hc⟩ := split_nonzero_coeff ne
  obtain ⟨a,b,hab,ha,hb⟩ := split_nonzero_coeff hp
  rcases factor_support ff ha with h|⟨a₁,a₂⟩ <;>
    rcases factor_support ff hb with h'|⟨b₁,b₂⟩ <;>
    rcases factor_support ff hc with h''|⟨c₁,c₂⟩ <;> omega

/-- At degree zero the three-factor product has coefficient one; its reflection
    around the next center has a zero coefficient. Thus the block bound is sharp. -/
theorem triple_center_bound {F : ℕ → ℕ[X]} (ff : ∀ n, F n=1+∑ t ∈ range n, X^(2*t+1))
    (i s : ℕ) (h : ∀ a b : ℕ, a≤b → a%2=b%2 → a+b≤2*s →
      (F i*F (i+1)*F (i+2)).coeff a ≤ (F i*F (i+1)*F (i+2)).coeff b) : s≤2*i+2 := by
  by_contra! large
  have h0 (j : ℕ) : (F j).coeff 0=1 := by simp [ff,coeff_X_pow]
  have bad := h 0 (4*i+6) (by omega) (by omega) (by omega)
  rw [triple_even_top ff i (4*i+6) (by omega) (by omega)] at bad
  simp [mul_coeff_zero,h0] at bad

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 18000 in
theorem triple_tail (n : ℕ) (hn : 7 ≤ n) : ∃ p : ℤ → ℕ,
    (∀ k : ℕ, (P n).coeff k = p k + p ((k:ℤ)-1)) ∧
    (let c : ℤ := ((n^2+n+9)/3:ℕ)
     ∀ a b : ℤ, a≤b → a%2=b%2 → a+b≤2*c → p a≤p b ∧ (a<b → 2≤b → b≤2*c → p a<p b)) := by
  let signedCoeff (p : ℕ[X]) (k : ℤ) : ℕ := if k < 0 then 0 else p.coeff k.toNat
  let oneOddFactor (i : ℕ) : ℕ[X] := 1 + ∑ j ∈ range i, X^(2*j+1)
  let strictReflection (p : ℤ → ℕ) (C : ℤ) : Prop :=
    ∀ a b : ℤ, a ≤ b → a%2=b%2 → a+b ≤ 2*C →
      p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b)
  obtain ⟨B,b1,bs⟩ := tail_product_exists oneOddFactor

  have triple_seed_nine : strictReflection (signedCoeff (B 9)) 33 := by
    let l : List ℕ := [1, 8, 28, 64, 126, 231, 385, 609, 925, 1342, 1898, 2601,
      3480, 4566, 5855, 7403, 9181, 11239, 13558, 16130, 18989, 22031, 25357, 28778,
      32418, 36080, 39815, 43535, 47099, 50663, 53778, 56948, 59369, 61895, 63458, 65086,
      65745, 66237, 66080, 65237, 64471, 62166, 61080, 57284, 56198, 51000, 50206, 43819,
      43530, 36280, 36598, 28892, 29800, 22079, 23460, 16143, 17816, 11251, 13013, 7440,
      9107, 4640, 6077, 2707, 3842, 1461, 2282, 718, 1259, 314, 635, 118,
      286, 36, 111, 8, 35, 1, 8, 0, 1]
    have eq : B 9 = l.foldr (fun (c : ℕ) (p : ℕ[X]) => (c:ℕ[X])+X*p) 0 := by
      rw [bs 8 (by decide), bs 7 (by decide), bs 6 (by decide), bs 5 (by decide), bs 4 (by decide), bs 3 (by decide), bs 2 (by decide), bs 1 (by decide), b1]
      norm_num [oneOddFactor,sum_range_succ,l,List.foldr]
      ring
    exact seed_forward (Good:=strictReflection) (V:=signedCoeff)
      (fun _ _ => Iff.rfl) (fun _ _ => rfl) (B 9) l 33 eq (by decide) (by decide)

  have triple_centers (n : ℕ) (hn : 7 ≤ n) :
      strictReflection (signedCoeff (B n)) (((n^2+n+9)/3:ℕ):ℤ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h7 : n=7
      · subst n
        exact (seed_7 (V:=signedCoeff) (Good:=strictReflection) (F:=oneOddFactor)
          (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ => rfl) b1 bs).1
      by_cases h8 : n=8
      · subst n
        have s := (seed_8 (V:=signedCoeff) (Good:=strictReflection) (F:=oneOddFactor)
          (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ => rfl) b1 bs).1
        exact smaller_center (Good:=strictReflection) (fun _ _ => Iff.rfl) _ s (by decide)
      by_cases h9 : n=9
      · subst n; exact triple_seed_nine
      obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
      have hm : 7 ≤ m := by omega
      have big : 7*m ≤ m^2 := by simpa [sq] using Nat.mul_le_mul_right m hm
      have v := triple_step_for (B m) (m+1) (by omega) (((m^2+m+9)/3:ℕ):ℤ)
        (by omega) (V:=signedCoeff) (Good:=strictReflection) (F:=oneOddFactor)
        (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ => rfl) (ih m (by omega) hm)
      have prod : B (m+3) = B m*(oneOddFactor (m+1)*oneOddFactor (m+2)*oneOddFactor (m+3)) := by
        rw [bs (m+2) (by omega),bs (m+1) (by omega),bs m (by omega)]
        ring
      have degree : (m+3)^2+(m+3)+9 = m^2+m+9+3*(2*(m+1)+2) := by ring
      rw [prod,degree,show (m^2+m+9+3*(2*(m+1)+2))/3 = (m^2+m+9)/3+(2*(m+1)+2) by omega,
        Nat.cast_add]
      exact v
  refine ⟨signedCoeff (B n),?_,triple_centers n hn⟩
  intro k
  have e : P n = B n+B n*X^1 := by
    rw [restore_first_factor (F:=oneOddFactor) (fun _ => rfl) b1 bs n (by omega)]
    ring
  calc
    _ = signedCoeff (P n) k := by simp [signedCoeff]
    _ = _ := by rw [e,extended_add (V:=signedCoeff) (fun _ _ => rfl),
          extended_shift (V:=signedCoeff) (fun _ _ => rfl)]; rfl

theorem rise_through_third (n k : ℕ) (hn : 7 ≤ n) (hk : k ≤ (n^2+n+9)/3) :
    (P n).coeff k < (P n).coeff (k+1) := by
  by_cases h : k=0
  · exact OMA.R_oeis_a039824_R1_H1_R1.front_increasing n k (k+1) (by omega) (by omega)
  obtain ⟨p,co,front⟩ := triple_tail n hn
  have t := front ((k:ℤ)-1) ((k:ℤ)+1) (by omega) (by omega) (by omega)
  have strict := t.2 (by omega) (by omega) (by omega)
  rw [co k,co (k+1)]
  push_cast
  rw [add_sub_cancel_right]
  omega

/-- Every maximum, including the first one when several tie, lies above the triple cutoff. -/
theorem peak_above_third (n m : ℕ) (hn : 7 ≤ n) (hm : m ≤ n^2-5)
    (peak : ∀ k, k ≤ n^2-5 → (P n).coeff k ≤ (P n).coeff m) : (n^2+n+9)/3 < m := by
  by_contra! small
  have rise := rise_through_third n m hn small
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n hn
  have := peak (m+1) (by omega)
  omega

/-- A strict fall inside the remaining band persists for one more step. -/
def H1 : Prop :=
  ∀ n k : ℕ, 65 ≤ n → (n^2+n+9)/3 < k → k+2 < n^2-(n^2-n+4)/2 →
    (P n).coeff (k+1) < (P n).coeff k → (P n).coeff (k+2) < (P n).coeff (k+1)

/-- An adjacent tie inside the band lies below another coefficient. -/
def H2 : Prop :=
  ∀ n k : ℕ, 65 ≤ n → (n^2+n+9)/3 < k → k+1 < n^2-(n^2-n+4)/2 →
    (P n).coeff k = (P n).coeff (k+1) →
    ∃ t : ℕ, t ≤ n^2-5 ∧ (P n).coeff k < (P n).coeff t

/-- The parent itself forces the exclusion of adjacent maximal ties. -/
lemma central_ties_necessary (original : OMA.R_oeis_a039824_R1_H1_R1.H2) : H2 := by
  intro n k hn _ high tie
  by_contra! maximal
  have degree : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n (show 7 ≤ n by omega)
  have gap : n ≤ (n^2-n+4)/2 := by omega
  exact original n k k (k+1) (by omega) (by omega) maximal le_rfl (by omega) (by omega) (by omega) tie

/-- Weak log-concavity propagates a strict drop for positive coefficients. -/
lemma strict_drop_of_log_concavity
    (h : ∀ n k : ℕ, 65 ≤ n → (n^2+n+9)/3 < k → k+2 < n^2-(n^2-n+4)/2 →
      (P n).coeff k * (P n).coeff (k+2) ≤ ((P n).coeff (k+1))^2) : H1 := by
  intro n k hn lo hi drop
  have pos := OMA.R_oeis_a039824_R1.interior_lower
    (factor := fun i => 1 + ∑ j ∈ range i, (X:ℕ[X])^(2*j+1)) (fun _ => rfl)
    n (by omega) (k+1) (by omega) (by omega)
  have bound := h n k hn lo hi
  rw [sq] at bound
  by_contra! rise
  have lower := Nat.mul_le_mul_left ((P n).coeff k) rise
  have strict := Nat.mul_lt_mul_of_pos_right drop (show 0 < (P n).coeff (k+1) by omega)
  omega

lemma strictly_after_peak (h₁ : H1) (h₂ : H2) (n m : ℕ) (hn : 65 ≤ n) (hm : m ≤ n^2-5)
    (peak : ∀ k, k ≤ n^2-5 → (P n).coeff k ≤ (P n).coeff m) :
    ∀ k, m ≤ k → k+1 ≤ n^2-5 → (P n).coeff (k+1) < (P n).coeff k := by
  have lo := peak_above_third n m (by omega) hm peak
  have upper := (peak_location n m (by omega) hm peak).2
  let U := n^2-(n^2-n+4)/2
  have tail (k : ℕ) (hu : U ≤ k+1) (hk : k+1 ≤ n^2-5) :
      (P n).coeff (k+1) < (P n).coeff k := by
    have degree : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n (show 7 ≤ n by omega)
    have cmp := backward_step n (n^2-(k+1)) (by omega) (by omega) (by dsimp [U] at hu; omega) (by omega)
    rwa [show n^2-(n^2-(k+1))=k+1 by omega,show n^2-(n^2-(k+1)+1)=k by omega] at cmp
  intro k mk
  induction k, mk using Nat.le_induction with
  | base =>
    intro hk
    by_cases near : U ≤ m+1
    · exact tail m near hk
    have le := peak (m+1) hk
    apply lt_of_le_of_ne le
    intro tie
    obtain ⟨t,ht,gt⟩ := h₂ n m hn lo (by change m+1<U; omega) tie.symm
    exact (not_lt_of_ge (peak t ht)) gt
  | succ k mk ih =>
    intro hk
    by_cases near : U ≤ k+2
    · exact tail (k+1) near hk
    exact h₁ n k hn (by omega) (by change k+2<U; omega) (ih (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a039824_R1_H1_R1.H2 := by
  intro h₁ h₂ n m i j hn hm peak mi ij last _
  by_cases small : n ≤ 64
  · have distinct := (OMA.R_oeis_a039824_R1.core_iff n hn).1 (exact_small_values n (by omega) small)
    intro equal
    have eq : i=j := distinct ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ equal
    omega
  · have steps := strictly_after_peak h₁ h₂ n m (by omega) hm peak
    suffices h : (P n).coeff j < (P n).coeff i from h.ne'
    induction j, ij using Nat.le_induction with
    | base => exact steps i mi last
    | succ j hj ih => exact (steps j (by omega) last).trans (ih (by omega))

end OMA.R_oeis_a039824_R1_H1_R1_H2_R1
