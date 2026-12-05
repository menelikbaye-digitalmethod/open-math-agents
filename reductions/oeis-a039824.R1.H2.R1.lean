import OMAReductions.R_oeis_a039824_R1

/-!
# Opposite coefficients of Stephan's product

Let c(k) be the coefficient of degree k and D=n². Taking the reciprocal of
each factor produces two positive difference recurrences. After the common
factor 1+X is removed, the parity reflection estimates for their coefficients
give c(k-(n-1)) < c(D-k) < c(k) on the outer range, with the left inequality
for k ≥ n-1. Consequently an outer collision has D-(n-1) < i+j < D.
The surviving outer problem uses just a degree and a shift from 1 to n-2.
For each fixed offset k ≥ 5 the reflected coefficient eventually lies strictly
between the two consecutive forward coefficients at degrees ⌊k/2⌋ and
⌊k/2⌋+1. Even jointly over any bounded set of offsets, only finitely many
rows can fail this test. The other child covers comparisons outside the
proven reflection range.
Both children satisfy numerical tests depending only on the two end
distances. Uniform binomial lower bounds on whole intervals, in the product
and its reciprocal, imply that for every fixed K there are only finitely
many rows with an opposite-side collision whose left degree or right-end
distance is at most K. In every row n ≥ 7, a collision can only occur
with left degree at least 13 and right-end distance at least 25. A finite
difference certificate at n=65 proves these exclusions for every later row.

The three-factor estimates and finite certificates reproduce the relevant
algebra from the companion coefficient reductions. They make this file
independent of any unmerged sibling. Source: https://oeis.org/A039824
-/

namespace OMA.R_oeis_a039824_R1_H2_R1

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

include hw in
lemma window_weak (p : ℤ → ℕ) (C : ℤ)
    (h : ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C → p a ≤ p b) (d : ℕ) :
    ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*(C+d) → W p d a ≤ W p d b :=
  fun a b h₁ h₂ h₃ => (window_comparison hw p C h d a b h₁ h₂ h₃).1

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

section ReflectedCenter

variable {Good : (ℤ → ℕ) → ℤ → Prop}
variable (hg : ∀ p C, Good p C ↔ ∀ a b : ℤ, a ≤ b → a%2 = b%2 → a+b ≤ 2*C →
  p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b))

include hg in
lemma smaller_center (p : ℤ → ℕ) {a b : ℤ} (h : Good p b) (hle : a ≤ b) : Good p a := by
  apply (hg _ _).2
  intro u v huv hp hc
  have e := (hg _ _).1 h u v huv hp (by omega)
  exact ⟨e.1, fun h₁ h₂ h₃ => e.2 h₁ h₂ (by omega)⟩

end ReflectedCenter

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

section ReciprocalFactors
variable {F G : ℕ → ℕ[X]}
variable (ff : ∀ n, F n = 1 + ∑ t ∈ range n, X^(2*t+1))
variable (gg : ∀ n, G n = ∑ t ∈ range n, X^(2*t))

include gg in
lemma interval_coeff (i k : ℕ) :
    (G i).coeff k = (if k % 2 = 0 ∧ k / 2 < i then 1 else 0) := by
  induction i with
  | zero => simp [gg]
  | succ i ih =>
    rw [geom_right gg i,coeff_add,coeff_X_pow,ih]
    split_ifs <;> omega

include ff gg in
lemma reciprocal_factor (i : ℕ) : (F (i+1)).reverse = G (i+1)+X^(2*i+1) := by
  ext k
  rw [coeff_reverse,(OMA.R_oeis_a039824_R1.factor_data ff (i+1)).2,coeff_add,interval_coeff gg,coeff_X_pow,
    show 2*(i+1)-1=2*i+1 by omega,OMA.R_oeis_a039824_R1.factor_coeff ff]
  by_cases bounds : k ≤ 2*i+1
  · rw [revAt_le bounds]; split_ifs <;> omega
  · rw [revAt_eq_self_of_lt (by omega)]; split_ifs <;> omega

include ff gg in
lemma two_factor_gaps (i : ℕ) :
    F (i+1) + X*(X*G i) = (F (i+1)).reverse + X*G i ∧
    (F (i+1)).reverse + X*(1+X^(2*i+1)) = X*F (i+1) + (1+X^(2*i+1)) := by
  rw [reciprocal_factor ff gg, factor_geom gg ff]
  have left := geom_left gg i
  have right := geom_right gg i
  have pow : (X:ℕ[X])^(2*i+1)=X^(2*i)*X := pow_succ _ _
  constructor
  · calc
      _ = 1 + X*(G i+X^(2*i)) + X*(X*G i) := by rw [right]
      _ = (1+X^2*G i)+X^(2*i+1)+X*G i := by rw [pow]; ring
      _ = _ := by rw [←left]
  · calc
      _ = (1+X^2*G i)+X^(2*i+1)+X*(1+X^(2*i+1)) := by rw [left]
      _ = X*(1+X*(G i+X^(2*i)))+(1+X^(2*i+1)) := by rw [pow]; ring
      _ = _ := by rw [←right]

end ReciprocalFactors

/-- Multiply two identities of the form U-V=(1-x)A over a semiring. -/
lemma multiply_gaps {S : Type*} [CommSemiring S] (x U V A F J T : S)
    (h : U+x*A=V+A) (f : F+x*T=J+T) :
    U*F+x*(A*J+U*T) = V*J+(A*J+U*T) := by
  calc
    _ = U*(F+x*T)+(x*A)*J := by ring
    _ = (U+x*A)*J+U*T := by rw [f]; ring
    _ = _ := by rw [h]; ring

section ProductGaps
variable {F G B A D : ℕ → ℕ[X]}
variable (ff : ∀ n, F n = 1 + ∑ t ∈ range n, X^(2*t+1))
variable (gg : ∀ n, G n = ∑ t ∈ range n, X^(2*t))
variable (b1 : B 1=1) (bs : ∀ n, 1 ≤ n → B (n+1)=B n*F (n+1))
variable (a1 : A 1=0) (astep : ∀ n, 1 ≤ n → A (n+1)=A n*(F (n+1)).reverse+B n*(X*G n))
variable (d1 : D 1=0) (dstep : ∀ n, 1 ≤ n →
    D (n+1)=D n*(F (n+1)).reverse+X^(n-1)*B n*(1+X^(2*n+1)))

include ff gg b1 bs a1 astep d1 dstep in
theorem telescope_tail (n : ℕ) (hn : 1 ≤ n) :
    B n+X*A n = (B n).reverse + A n ∧
    (B n).reverse+X*D n = X^(n-1)*B n+D n := by
  induction n,hn using Nat.le_induction with
  | base => simp [b1,a1,d1,Polynomial.reverse,reflect_one]
  | succ n hn ih =>
    have h := two_factor_gaps ff gg n
    rw [bs n hn,reverse_mul_of_domain,astep n hn,dstep n hn]
    constructor
    · exact multiply_gaps _ _ _ _ _ _ _ ih.1 h.1
    · have chain := multiply_gaps _ _ _ _ _ _ _ h.2 ih.2
      have power : X^n=(X:ℕ[X])^(n-1)*X := by
        rw [←pow_succ, Nat.sub_add_cancel hn]
      simp only [Nat.add_sub_cancel] at *
      calc
        _ = (F (n+1)).reverse*(B n).reverse +
          X*((1+X^(2*n+1))*(X^(n-1)*B n)+(F (n+1)).reverse*D n) := by ring
        _ = _ := chain
        _ = _ := by rw [power]; ring

variable (F G B) in
lemma positive_gaps_exist : ∃ (A D : ℕ → ℕ[X]), A 1=0 ∧
    (∀ n, 1 ≤ n → A (n+1)=A n*(F (n+1)).reverse+B n*(X*G n)) ∧
    D 1=0 ∧ (∀ n, 1 ≤ n → D (n+1)=D n*(F (n+1)).reverse+X^(n-1)*B n*(1+X^(2*n+1))) := by
  let A : ℕ → ℕ[X] := Nat.rec 0 (fun n p => if n=0 then 0 else p*(F (n+1)).reverse+B n*(X*G n))
  let D : ℕ → ℕ[X] := Nat.rec 0 (fun n p => if n=0 then 0 else p*(F (n+1)).reverse+X^(n-1)*B n*(1+X^(2*n+1)))
  refine ⟨A,D,rfl,?_,rfl,?_⟩
  · intro n hn; simp [A,show n ≠ 0 by omega]
  · intro n hn; simp [D,show n ≠ 0 by omega]

end ProductGaps

/-- The same reflection estimates propagate through an original triple and
    through each of the two reciprocal difference recurrences. -/
lemma reflection_updates {V : ℕ[X] → ℤ → ℕ} {Good : (ℤ → ℕ) → ℤ → Prop} {F G : ℕ → ℕ[X]}
    (vv : ∀ p k, V p k = if k < 0 then 0 else p.coeff k.toNat)
    (good : ∀ p C, Good p C ↔ ∀ a b : ℤ, a ≤ b → a%2=b%2 → a+b ≤ 2*C →
      p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b))
    (ff : ∀ j, F j=1+∑ t ∈ range j,X^(2*t+1)) (gg : ∀ j,G j=∑ t ∈ range j,X^(2*t)) :
    (∀ (p : ℕ[X]) (i : ℕ), 3 ≤ i → ∀ c : ℤ, (2*i+2:ℕ) < c → Good (V p) c →
      Good (V (p*(F i*F (i+1)*F (i+2)))) (c+(2*i+2:ℕ))) ∧
    (∀ (p a d : ℕ[X]) (n : ℕ), 7 ≤ n → ∀ c s : ℤ, (n:ℤ) < c → s ≤ c+(n-1:ℕ) →
      Good (V p) c → Good (V a) c → Good (V d) c →
      Good (V (a*(F (n+1)).reverse+p*(X*G n))) s ∧
      Good (V (d*(F (n+1)).reverse+X^(n-1)*p*(1+X^(2*n+1)))) s) := by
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
  have ie : G=evenInterval := funext gg
  have ge : Good=strictReflection := funext fun p => funext fun C => propext (good p C)
  rw [ve,fe,ie,ge]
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

  have strict_with_weak_sum (p q : ℕ[X]) {c : ℤ} (hp : strictReflection (signedCoeff p) c)
      (hq : weakReflection (signedCoeff q) c) : strictReflection (signedCoeff (p+q)) c := by
    intro a b hab he mid
    rw [extended_add (V:=signedCoeff) (fun _ _ => rfl),extended_add (V:=signedCoeff) (fun _ _ => rfl)]
    obtain ⟨le,lt⟩ := hp a b hab he mid
    have rest := hq a b hab he mid
    exact ⟨Nat.add_le_add le rest,fun u v w => Nat.add_lt_add_of_lt_of_le (lt u v w) rest⟩
  refine ⟨advance_three,?_⟩
  intro P A D n hn c d small diff orig ha hd
  have weak : weakReflection (signedCoeff P) c := fun a b u v w => (orig a b u v w).1
  have rev (p : ℕ[X]) (hp : strictReflection (signedCoeff p) c) :
      strictReflection (signedCoeff (p*(oneOddFactor (n+1)).reverse)) d := by
    rw [reciprocal_factor (F:=oneOddFactor) (G:=evenInterval) (fun _ => rfl) (fun _ => rfl) n]
    have part := strict_with_remainder n p (X^(2*n+1)) c small hp
      (advances_smaller (advances_shift (2*n+1)) (by omega))
    exact smaller_center (Good:=strictReflection) (fun _ _ => Iff.rfl) _ part (by omega)
  have x : advances X 1 := by simpa using advances_shift 1
  have gapA := advances_mul x (advances_interval n (by omega))
  have gapD := advances_mul (advances_shift (n-1)) (advances_nonnegative (1+X^(2*n+1)))
  constructor
  · apply strict_with_weak_sum _ _ (rev _ ha)
    intro a b u v w
    exact gapA P c weak a b u v (by omega)
  · rw [show X^(n-1)*P*(1+X^(2*n+1)) = P*(X^(n-1)*(1+X^(2*n+1))) by ring]
    apply strict_with_weak_sum _ _ (rev _ hd)
    intro a b u v w
    exact gapD P c weak a b u v (by omega)

lemma restore_gaps (n : ℕ) (B A D : ℕ[X]) (p : P n=(1+X)*B)
    (ab : B+X*A=B.reverse+A) (db : B.reverse+X*D=X^(n-1)*B+D) :
    P n+X*((1+X)*A) = (P n).reverse+(1+X)*A ∧
    (P n).reverse+X*((1+X)*D) = X^(n-1)*P n+(1+X)*D := by
  let oneOddFactor (i : ℕ) : ℕ[X] := 1+∑ j ∈ range i,X^(2*j+1)
  let evenInterval (i : ℕ) : ℕ[X] := ∑ j ∈ range i,X^(2*j)
  have first : (1+X:ℕ[X]).reverse=1+X := by
    simpa [oneOddFactor,evenInterval] using
      reciprocal_factor (F:=oneOddFactor) (G:=evenInterval) (fun _ => rfl) (fun _ => rfl) 0
  rw [p,reverse_mul_of_domain,first]
  constructor
  · calc
      _ = (1+X)*(B+X*A) := by ring
      _ = _ := by rw [ab]; ring
  · calc
      _ = (1+X)*(B.reverse+X*D) := by ring
      _ = _ := by rw [db]; ring

lemma gap_prefix {p q t : ℕ[X]} (h : p+X*t=q+t) (k : ℕ) :
    ∑ j ∈ range (k+1), p.coeff j = (∑ j ∈ range (k+1), q.coeff j)+t.coeff k := by
  induction k with
  | zero =>
    have e := congrArg (fun s : ℕ[X] => s.coeff 0) h
    simpa [coeff_add] using e
  | succ k ih =>
    have e := congrArg (fun s : ℕ[X] => s.coeff (k+1)) h
    simp only [coeff_add,coeff_X_mul] at e
    rw [sum_range_succ (fun j => p.coeff j) (k+1),sum_range_succ (fun j => q.coeff j) (k+1),ih]
    omega

lemma weak_interleaving (p : ℤ → ℕ) (C : ℤ) (a b : ℕ)
    (weak : ∀ u v : ℤ, u ≤ v → u%2=v%2 → u+v ≤ 2*C → p u ≤ p v)
    (ab : a ≤ b) (mid : (a:ℤ)+b ≤ 2*C+1) :
    p a+p ((a:ℤ)-1) ≤ p b+p ((b:ℤ)-1) := by
  by_cases parity : (a:ℤ)%2=(b:ℤ)%2
  · have x := weak a b (by omega) parity (by omega)
    have y := weak ((a:ℤ)-1) ((b:ℤ)-1) (by omega) (by omega) (by omega)
    omega
  · have x := weak a ((b:ℤ)-1) (by omega) (by omega) (by omega)
    have y := weak ((a:ℤ)-1) b (by omega) (by omega) (by omega)
    omega

/-- The natural-coefficient witnesses also give exact prefix-sum identities at every degree. -/
theorem reciprocal_prefix (n k : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ range (k+1), (P n).reverse.coeff j) ≤ ∑ j ∈ range (k+1), (P n).coeff j ∧
    (∑ j ∈ range (k+1), (X^(n-1)*P n).coeff j) ≤ ∑ j ∈ range (k+1), (P n).reverse.coeff j := by
  let oneOddFactor (i : ℕ) : ℕ[X] := 1+∑ j ∈ range i,X^(2*j+1)
  let evenInterval (i : ℕ) : ℕ[X] := ∑ j ∈ range i,X^(2*j)
  obtain ⟨B,b1,bs⟩ := tail_product_exists oneOddFactor
  obtain ⟨A,D,a1,as',d1,ds⟩ := positive_gaps_exist oneOddFactor evenInterval B
  have tail := telescope_tail (F:=oneOddFactor) (G:=evenInterval) (fun _ => rfl) (fun _ => rfl)
    b1 bs a1 as' d1 ds n hn
  have pair := restore_gaps n (B n) (A n) (D n)
    (restore_first_factor (F:=oneOddFactor) (fun _ => rfl) b1 bs n hn) tail.1 tail.2
  exact ⟨by rw [gap_prefix pair.1 k]; omega,by rw [gap_prefix pair.2 k]; omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem boundary_data (n : ℕ) (hn : 7 ≤ n) : ∃ B A D : ℕ[X],
    P n=(1+X)*B ∧
    P n+X*((1+X)*A)=(P n).reverse+(1+X)*A ∧
    (P n).reverse+X*((1+X)*D)=X^(n-1)*P n+(1+X)*D ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ (n^2+n+9)/3+1 →
      B.coeff (k-2) < B.coeff k ∧ A.coeff (k-2) < A.coeff k ∧ D.coeff (k-2) < D.coeff k) ∧
    (∀ a b : ℕ, a ≤ b → a+b ≤ 2*((n^2+n+9)/3)+1 → (P n).coeff a ≤ (P n).coeff b) := by
  let signedCoeff (p : ℕ[X]) (k : ℤ) : ℕ := if k < 0 then 0 else p.coeff k.toNat
  let oneOddFactor (i : ℕ) : ℕ[X] := 1 + ∑ j ∈ range i, X^(2*j+1)
  let strictReflection (p : ℤ → ℕ) (C : ℤ) : Prop :=
    ∀ a b : ℤ, a ≤ b → a%2=b%2 → a+b ≤ 2*C →
      p a ≤ p b ∧ (a < b → 2 ≤ b → b ≤ 2*C → p a < p b)
  let evenInterval (i : ℕ) : ℕ[X] := ∑ j ∈ range i,X^(2*j)
  obtain ⟨B,b1,bs⟩ := tail_product_exists oneOddFactor

  obtain ⟨A,D,a1,as',d1,ds⟩ := positive_gaps_exist oneOddFactor evenInterval B
  obtain ⟨tripleRule,gapRule⟩ := reflection_updates (F:=oneOddFactor) (G:=evenInterval)
    (V:=signedCoeff) (Good:=strictReflection) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
    (fun _ => rfl) (fun _ => rfl)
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
      have v := tripleRule (B m) (m+1) (by omega) (((m^2+m+9)/3:ℕ):ℤ)
        (by omega) (ih m (by omega) hm)
      have prod : B (m+3) = B m*(oneOddFactor (m+1)*oneOddFactor (m+2)*oneOddFactor (m+3)) := by
        rw [bs (m+2) (by omega),bs (m+1) (by omega),bs m (by omega)]
        ring
      have degree : (m+3)^2+(m+3)+9 = m^2+m+9+3*(2*(m+1)+2) := by ring
      rw [prod,degree,show (m^2+m+9+3*(2*(m+1)+2))/3 = (m^2+m+9)/3+(2*(m+1)+2) by omega,
        Nat.cast_add]
      exact v

  have bridge_seed :
      strictReflection (signedCoeff (A 7)) 21 ∧ strictReflection (signedCoeff (D 7)) 21 := by
    let rowA : List ℕ := [ 0, 6, 15, 40, 65, 130, 182, 305, 397, 591, 732, 1000,
      1190, 1522, 1750, 2118, 2361, 2722, 2949, 3254, 3430, 3635, 3731, 3803,
      3803, 3731, 3635, 3430, 3254, 2949, 2722, 2361, 2118, 1750, 1522, 1190,
      1000, 732, 591, 397, 305, 182, 130, 65, 40, 15, 6, 0,
      0 ]
    let rowD : List ℕ := [ 1, 1, 7, 8, 28, 34, 82, 97, 181, 209, 338, 381,
      555, 619, 827, 917, 1140, 1255, 1471, 1600, 1788, 1913, 2057, 2158,
      2247, 2304, 2334, 2334, 2304, 2247, 2158, 2057, 1913, 1788, 1600, 1471,
      1255, 1140, 917, 827, 619, 555, 381, 338, 209, 181, 97, 82,
      34, 28, 8, 7, 1, 1 ]
    have reverse (n : ℕ) := reciprocal_factor (F:=oneOddFactor) (G:=evenInterval) (fun _ => rfl) (fun _ => rfl) n
    have hA : A 7 = rowA.foldr (fun (c : ℕ) (p : ℕ[X]) => (c:ℕ[X])+X*p) 0 := by
      rw [as' 6 (by decide), as' 5 (by decide), as' 4 (by decide), as' 3 (by decide), as' 2 (by decide), as' 1 (by decide), a1]
      simp only [reverse 1, reverse 2, reverse 3, reverse 4, reverse 5, reverse 6]
      rw [bs 5 (by decide), bs 4 (by decide), bs 3 (by decide), bs 2 (by decide), bs 1 (by decide), b1]
      norm_num [oneOddFactor,evenInterval,sum_range_succ,rowA,List.foldr]
      ring
    have hD : D 7 = rowD.foldr (fun (c : ℕ) (p : ℕ[X]) => (c:ℕ[X])+X*p) 0 := by
      rw [ds 6 (by decide), ds 5 (by decide), ds 4 (by decide), ds 3 (by decide), ds 2 (by decide), ds 1 (by decide), d1]
      simp only [reverse 1, reverse 2, reverse 3, reverse 4, reverse 5, reverse 6]
      rw [bs 5 (by decide), bs 4 (by decide), bs 3 (by decide), bs 2 (by decide), bs 1 (by decide), b1]
      norm_num [oneOddFactor,evenInterval,sum_range_succ,rowD,List.foldr]
      ring
    exact ⟨seed_forward (Good:=strictReflection) (V:=signedCoeff) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        _ _ 21 hA (by decide) (by decide),
      seed_forward (Good:=strictReflection) (V:=signedCoeff) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        _ _ 21 hD (by decide) (by decide)⟩

  have bridge_centers (n : ℕ) (hn : 7 ≤ n) :
      strictReflection (signedCoeff (A n)) (((n^2+n+9)/3:ℕ):ℤ) ∧
      strictReflection (signedCoeff (D n)) (((n^2+n+9)/3:ℕ):ℤ) := by
    induction n,hn using Nat.le_induction with
    | base => exact bridge_seed
    | succ n hn ih =>
      let c : ℤ := ((n^2+n+9)/3:ℕ)
      let d : ℤ := (((n+1)^2+(n+1)+9)/3:ℕ)
      have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n hn
      have smallN : n < (n^2+n+9)/3 := by omega
      have small : (n:ℤ)<c := Int.ofNat_lt.mpr smallN
      have diffN : ((n+1)^2+(n+1)+9)/3 ≤ (n^2+n+9)/3+(n-1) := by
        rw [show (n+1)^2+(n+1)+9 = n^2+n+9+(2*n+2) by ring]
        omega
      have diff : d ≤ c+(n-1:ℕ) := by
        change (↑(((n+1)^2+(n+1)+9)/3:ℕ):ℤ) ≤ ↑((n^2+n+9)/3:ℕ)+↑(n-1:ℕ)
        rw [←Nat.cast_add]
        exact Int.ofNat_le.mpr diffN
      rw [as' n (by omega),ds n (by omega)]
      exact gapRule (B n) (A n) (D n) n hn c d small diff (triple_centers n hn) ih.1 ih.2
  have b := triple_centers n hn
  obtain ⟨a,d⟩ := bridge_centers n hn
  have prod := restore_first_factor (F:=oneOddFactor) (fun _ => rfl) b1 bs n (by omega)
  have t := telescope_tail (F:=oneOddFactor) (G:=evenInterval) (fun _ => rfl) (fun _ => rfl)
    b1 bs a1 as' d1 ds n (by omega)
  obtain ⟨left,right⟩ := restore_gaps n _ _ _ prod t.1 t.2
  refine ⟨B n,A n,D n,prod,left,right,?_,?_⟩
  · intro k low high
    have stride (Q : ℕ[X]) (h : strictReflection (signedCoeff Q) (((n^2+n+9)/3:ℕ):ℤ)) :
        Q.coeff (k-2) < Q.coeff k := by
      have gt := (h (↑(k-2:ℕ)) (↑k) (by omega) (by omega) (by omega)).2 (by omega) (by omega) (by omega)
      have se (j : ℕ) : signedCoeff Q (↑j) = Q.coeff j := by simp [signedCoeff]
      rwa [se,se] at gt
    exact ⟨stride _ b,stride _ a,stride _ d⟩
  · intro u v uv mid
    have co (k : ℕ) : (P n).coeff k = signedCoeff (B n) (↑k)+signedCoeff (B n) ((k:ℤ)-1) := by
      have e : P n=B n+B n*X^1 := by rw [prod]; ring
      calc
        _ = signedCoeff (P n) (↑k) := by simp [signedCoeff]
        _ = _ := by rw [e,extended_add (V:=signedCoeff) (fun _ _ => rfl),
          extended_shift (V:=signedCoeff) (fun _ _ => rfl)]; rfl
    rw [co u,co v]
    exact weak_interleaving _ _ _ _ (fun _ _ x y z => (b _ _ x y z).1) uv (by omega)

lemma strict_from_gap {p q t : ℕ[X]} (h : p+X*((1+X)*t)=q+(1+X)*t)
    (k : ℕ) (low : 2 ≤ k) (gt : t.coeff (k-2) < t.coeff k) : q.coeff k < p.coeff k := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  have e := congrArg (fun f : ℕ[X] => f.coeff (j+2)) h
  simp only [add_mul,one_mul,coeff_add,coeff_X_mul] at e
  rw [show j+2-2=j by omega] at gt
  omega

/-- The mirrored coefficient lies strictly between two forward coefficients. -/
theorem mirror_sandwich (n k : ℕ) (hn : 7 ≤ n) (low : 2 ≤ k) (high : k ≤ (n^2+n+9)/3+1) :
    (P n).coeff (n^2-k) < (P n).coeff k ∧
    (n-1 ≤ k → (P n).coeff (k-(n-1)) < (P n).coeff (n^2-k)) := by
  obtain ⟨B,A,D,_,a,d,stride,_⟩ := boundary_data n hn
  have both := stride k low high
  have up := strict_from_gap a k low both.2.1
  have dn := strict_from_gap d k low both.2.2
  let F (j : ℕ) : ℕ[X] := 1+∑ t ∈ range j,X^(2*t+1)
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n hn
  rw [coeff_reverse,(OMA.R_oeis_a039824_R1.product_data (factor:=F) (fun _ => rfl) n).2,
    revAt_le (by omega)] at up dn
  exact ⟨up,fun hk => by simpa [coeff_X_pow_mul',hk] using dn⟩

theorem forward_midpoint (n a b : ℕ) (hn : 7 ≤ n) (ab : a ≤ b) (mid : a+b ≤ 2*((n^2+n+9)/3)+1) :
    (P n).coeff a ≤ (P n).coeff b := by
  obtain ⟨_,_,_,_,_,_,_,compare⟩ := boundary_data n hn
  exact compare a b ab mid

lemma peak_above_third (n m : ℕ) (hn : 7 ≤ n) (hm : m ≤ n^2-5)
    (peak : ∀ k, k ≤ n^2-5 → (P n).coeff k ≤ (P n).coeff m) : (n^2+n+9)/3 < m := by
  by_contra! small
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n hn
  have top := peak (m+1) (by omega)
  by_cases mz : m=0
  · subst m
    let F (j : ℕ) : ℕ[X] := 1+∑ t ∈ range j,X^(2*t+1)
    have one := (OMA.R_oeis_a039824_R1.low (factor:=F) (fun _ => rfl) n).1
    have zero := OMA.R_oeis_a039824_R1.product_zero (factor:=F) (fun _ => rfl) n
    change (P n).coeff 1 ≤ (P n).coeff 0 at top
    rw [one,zero] at top
    omega
  · obtain ⟨B,_,_,prod,_,_,stride,_⟩ := boundary_data n hn
    obtain ⟨k,rfl⟩ : ∃ k,m=k+1 := ⟨m-1,by omega⟩
    have up := (stride (k+2) (by omega) (by omega)).1
    rw [show k+2-2=k by omega] at up
    rw [prod,add_mul,one_mul] at top
    simp only [coeff_add,coeff_X_mul] at top
    change B.coeff (k+2)+B.coeff (k+1) ≤ B.coeff (k+1)+B.coeff k at top
    omega

/-- The strip is independent of any chosen maximum. -/
theorem outer_collision_strip (n i j : ℕ) (hn : 7 ≤ n) (last : j ≤ n^2-5)
    (edge : n^2-j ≤ (n^2+n+9)/3+1) (mid : i+(n^2-j) ≤ 2*((n^2+n+9)/3)+1)
    (collision : (P n).coeff i=(P n).coeff j) : n^2-(n-1) < i+j ∧ i+j < n^2 := by
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n hn
  let k := n^2-j
  have front := mirror_sandwich n k hn (by dsimp [k]; omega) edge
  have endEq : n^2-k=j := by dsimp [k]; omega
  rw [endEq] at front
  have upper : i < k := by
    by_contra! not_lt
    have cmp := forward_midpoint n k i hn not_lt (by dsimp [k]; omega)
    omega
  have lower : k < i+(n-1) := by
    by_contra! not_lt
    have hk : n-1 ≤ k := by omega
    have cmp := forward_midpoint n i (k-(n-1)) hn (by omega) (by dsimp [k] at *; omega)
    have back := front.2 hk
    omega
  dsimp [k] at upper lower
  omega

/-- Every candidate in the strip has all global maxima strictly between the compared degrees. -/
lemma strip_straddles_peaks (n k h m : ℕ) (hn : 7 ≤ n) (low : 5 ≤ k) (edge : k ≤ (n^2+n+9)/3+1)
    (positive : 0 < h) (valid : h ≤ k) (hm : m ≤ n^2-5)
    (peak : ∀ t, t ≤ n^2-5 → (P n).coeff t ≤ (P n).coeff m) : k-h < m ∧ m < n^2-k := by
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n hn
  constructor
  · have p := peak_above_third n m hn hm peak
    omega
  · by_contra! after
    have mirror := (mirror_sandwich n (n^2-m) hn (by omega) (by omega)).1
    rw [show n^2-(n^2-m)=m by omega] at mirror
    have largest := peak (n^2-m) (by omega)
    omega

open Finset Polynomial OMA.S_oeis_a039824 Filter

lemma parity_sum (f : ℕ → ℕ) (t e : ℕ) (he : e ≤ 1) :
    (∑ s ∈ range (2*t+e+1), if s%2=e then f s else 0) =
      ∑ j ∈ range (t+1), f (2*j+e) := by
  induction t with
  | zero => interval_cases e <;> simp [sum_range_succ]
  | succ t ih =>
    let a := 2*t+e+1
    have a0 : a%2 ≠ e := by dsimp [a]; omega
    have a1 : (a+1)%2 = e := by dsimp [a]; omega
    rw [show 2*(t+1)+e+1=a+1+1 by dsimp [a]; omega,
      sum_range_succ _ (a+1),sum_range_succ _ a, if_neg a0,if_pos a1,
      sum_range_succ (fun j => f (2*j+e)) (t+1)]
    change (∑ s ∈ range (2*t+e+1), if s%2=e then f s else 0)+0+f (a+1) = _
    rw [ih,add_zero,show a+1=2*(t+1)+e by dsimp [a]; omega]

section Stable
variable {F : ℕ → ℕ[X]} (ff : ∀ n, F n = 1+∑ t ∈ range n,X^(2*t+1))
include ff

lemma front_step_stable (n t : ℕ) (hn : t ≤ n) :
    (P (n+1)).coeff t = (P n).coeff t +
      ∑ s ∈ range t, if s%2 ≠ t%2 then (P n).coeff s else 0 := by
  rw [OMA.R_oeis_a039824_R1.product_step ff, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  rw [Nat.sub_self,OMA.R_oeis_a039824_R1.factor_zero ff,mul_one,add_comm]
  congr 1
  apply sum_congr rfl
  intro s hs
  have h := mem_range.mp hs
  rw [OMA.R_oeis_a039824_R1.factor_coeff ff]
  split_ifs <;> first | omega | simp_all

lemma back_step_stable (n t e : ℕ) (he : e ≤ 1) (hn : 2*t+e ≤ n) :
    (P (n+1)).reverse.coeff (2*t+e) = (P n).reverse.coeff (2*t+e) +
      ∑ s ∈ range t, (P n).reverse.coeff (2*s+e) := by
  rw [OMA.R_oeis_a039824_R1.reverse_product ff,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have term (s : ℕ) (hs : s ∈ range (2*t+e+1)) :
      (P n).reverse.coeff s * (F (n+1)).reverse.coeff (2*t+e-s) =
        if s%2=e then (P n).reverse.coeff s else 0 := by
    have h := mem_range.mp hs
    rw [coeff_reverse (F (n+1)),(OMA.R_oeis_a039824_R1.factor_data ff _).2,revAt_le (by omega),
      OMA.R_oeis_a039824_R1.factor_coeff ff]
    split_ifs <;> omega
  rw [sum_congr rfl term,parity_sum _ t e he,sum_range_succ,add_comm]

end Stable

open Finset Filter

/-- An eventual gain of one at each step eventually exceeds any initial deficit. -/
lemma eventually_strict_of_gain (f g : ℕ → ℕ)
    (gain : ∀ᶠ n in atTop, f (n+1)+g n+1 ≤ f n+g (n+1)) :
    ∀ᶠ n in atTop, f n < g n := by
  obtain ⟨a,step⟩ := eventually_atTop.mp gain
  have many (k : ℕ) : f (a+k)+g a+k ≤ f a+g (a+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have nxt := step (a+k) (by omega)
      simp only [← Nat.add_assoc a k 1]
      omega
  filter_upwards [eventually_ge_atTop (a+f a+1)] with n hn
  have h := many (n-a)
  rw [show a+(n-a)=n by omega] at h
  omega

section Bounds
variable {C R : ℕ → ℕ → ℕ}
variable (front : ∀ t, ∀ᶠ n in atTop, C t (n+1) = C t n +
  ∑ s ∈ range t, if s%2 ≠ t%2 then C s n else 0)
variable (back : ∀ t, ∀ᶠ n in atTop, R t (n+1) = R t n + ∑ s ∈ range t,R s n)
variable (rzero : ∀ᶠ n in atTop, R 0 n=1)

include back rzero in
lemma reverse_grows (t M : ℕ) (ht : 0 < t) : ∀ᶠ n in atTop, M < R t n := by
  apply eventually_strict_of_gain (fun _ => M) (R t)
  filter_upwards [back t,rzero] with n step one
  have h := single_le_sum (fun (s : ℕ) (_ : s ∈ range t) => Nat.zero_le (R s n))
    (show 0 ∈ range t from mem_range.mpr ht)
  rw [one] at h
  omega

include front back rzero in
lemma lower_eventually (small : ∀ t, t < 3 → ∀ᶠ n in atTop, C t n ≤ R t n+1) (t : ℕ) :
    (∀ᶠ n in atTop, C t n ≤ R t n+1) ∧
    (3 ≤ t → ∀ᶠ n in atTop, C t n < R t n) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases low : t < 3
    · exact ⟨small t low,fun h => by omega⟩
    let j := t-2
    have hj : j ∈ range t := mem_range.mpr (by dsimp [j]; omega)
    have parity : j%2=t%2 := by dsimp [j]; omega
    have allSmall : ∀ᶠ n in atTop, ∀ s ∈ range t, C s n ≤ R s n+1 :=
      (eventually_all_finset _).mpr fun s hs => (ih s (mem_range.mp hs)).1
    have lt : ∀ᶠ n in atTop, C t n < R t n := by
      apply eventually_strict_of_gain
      filter_upwards [front t,back t,allSmall,
        reverse_grows back rzero j t (by dsimp [j]; omega)] with n cf rb bounds room
      let w (s : ℕ) := if s%2 ≠ t%2 then C s n else 0
      have wj : w j=0 := by simp [w,parity]
      let u := (range t).erase j
      have each (s : ℕ) (hs : s ∈ u) : w s ≤ R s n+1 := by
        have b := bounds s (mem_of_mem_erase hs)
        dsimp [w]; split <;> omega
      have est : (∑ s ∈ u,w s) ≤ (∑ s ∈ u,R s n)+u.card := by
        simpa [sum_add_distrib] using sum_le_sum each
      have size : u.card ≤ t := (card_le_card (erase_subset j (range t))).trans_eq (card_range t)
      have a := sum_erase_add (range t) w hj
      have b := sum_erase_add (range t) (fun s => R s n) hj
      rw [wj,add_zero] at a
      change (∑ s ∈ u,w s) = ∑ s ∈ range t,w s at a
      change (∑ s ∈ u,R s n)+R j n = ∑ s ∈ range t,R s n at b
      change C t (n+1) = C t n + ∑ s ∈ range t,w s at cf
      omega
    exact ⟨lt.mono (fun _ h => by omega),fun _ => lt⟩

include front back rzero in
lemma upper_eventually (cone : ∀ᶠ n in atTop, C 1 n=n) (t M : ℕ) :
    ∀ᶠ n in atTop, M*(∑ s ∈ range (t+1),R s n) < C (t+1) n := by
  induction t generalizing M with
  | zero =>
    filter_upwards [cone,rzero,eventually_ge_atTop (M+1)] with n hc hr hn
    simpa [hr,hc] using (show M < n by omega)
  | succ t ih =>
    let S (u n : ℕ) := ∑ s ∈ range (u+1),R s n
    have updates : ∀ᶠ n in atTop, ∀ s ∈ range (t+2),
        R s (n+1) = R s n + ∑ j ∈ range s,R j n :=
      (eventually_all_finset _).mpr fun s _ => back s
    apply eventually_strict_of_gain
    filter_upwards [front (t+2),updates,ih (M*(t+2))] with n cf recs lower
    have ss : S (t+1) (n+1) ≤ S (t+1) n + (t+2)*S t n := by
      have term (s : ℕ) (hs : s ∈ range (t+2)) : R s (n+1) ≤ R s n+S t n := by
        rw [recs s hs]
        have hst := mem_range.mp hs
        exact Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg
          (range_mono (show s ≤ t+1 by omega)) (fun _ _ _ => Nat.zero_le _)) _
      have st := sum_le_sum term
      simpa [S,sum_add_distrib] using st
    let w (s : ℕ) := if s%2 ≠ (t+2)%2 then C s n else 0
    have select := single_le_sum (fun (s : ℕ) (_ : s ∈ range (t+2)) => Nat.zero_le (w s))
      (show t+1 ∈ range (t+2) from mem_range.mpr (by omega))
    have p : (t+1)%2 ≠ (t+2)%2 := by omega
    have val : w (t+1)=C (t+1) n := if_pos p
    rw [val] at select
    change C (t+2) (n+1) = C (t+2) n+∑ s ∈ range (t+2),w s at cf
    have sm := Nat.mul_le_mul_left M ss
    rw [Nat.mul_add,← Nat.mul_assoc] at sm
    change M*(t+2)*S t n < C (t+1) n at lower
    change M*S (t+1) (n+1)+C (t+2) n+1 ≤ M*S (t+1) n+C (t+2) (n+1)
    omega

end Bounds

open Finset Polynomial OMA.S_oeis_a039824 Filter

/-- Every fixed coefficient at least five places from the high end eventually
lies strictly between two specified consecutive low-end coefficients. -/
theorem fixed_edge_sandwich (k : ℕ) (hk : 5 ≤ k) : ∀ᶠ n : ℕ in atTop,
    (P n).coeff (k/2) < (P n).coeff (n^2-k) ∧
    (P n).coeff (n^2-k) < (P n).coeff (k/2+1) := by
  let t := k/2
  let e := k%2
  have he : e ≤ 1 := by dsimp [e]; omega
  have split : 2*t+e=k := by dsimp [t,e]; omega
  let C (s n : ℕ) := (P n).coeff s
  let R (s n : ℕ) := (P n).reverse.coeff (2*s+e)
  let F (i : ℕ) : ℕ[X] := 1+∑ s ∈ range i,X^(2*s+1)
  have cs (s : ℕ) : ∀ᶠ n in atTop, C s (n+1) = C s n +
      ∑ j ∈ range s, if j%2 ≠ s%2 then C j n else 0 := by
    filter_upwards [eventually_ge_atTop s] with n hn
    exact front_step_stable (F:=F) (fun _ => rfl) n s hn
  have rs (s : ℕ) : ∀ᶠ n in atTop, R s (n+1) = R s n+∑ j ∈ range s,R j n := by
    filter_upwards [eventually_ge_atTop (2*s+e)] with n hn
    exact back_step_stable (F:=F) (fun _ => rfl) n s e he hn
  have frontLow (n : ℕ) : C 0 n=1 ∧ C 1 n=n ∧ C 2 n=n.choose 2 :=
    ⟨OMA.R_oeis_a039824_R1.product_zero (factor:=F) (fun _ => rfl) n,
      OMA.R_oeis_a039824_R1.low (factor:=F) (fun _ => rfl) n⟩
  have backLow (n : ℕ) (hn : 2 ≤ n) : R 0 n=1 ∧
      R 1 n=(if e=0 then n-1 else n) ∧ (e=0 → R 2 n=n.choose 2) := by
    obtain ⟨z,o,two,three,four⟩ := OMA.R_oeis_a039824_R1.reverse_low (factor:=F) (fun _ => rfl) n hn
    by_cases gen : e=0
    · simp [R,gen,z,two,four]
    · have gen' : e=1 := by omega
      simp [R,gen',o,three]
  have rz : ∀ᶠ n in atTop, R 0 n=1 := (eventually_ge_atTop 2).mono fun n h => (backLow n h).1
  have oddTwo (odd : e=1) : ∀ᶠ n in atTop, C 2 n < R 2 n := by
    apply eventually_strict_of_gain
    filter_upwards [cs 2,rs 2,eventually_ge_atTop 2] with n cf rb hn
    have h := backLow n hn
    have c1 := (frontLow n).2.1
    simp [sum_range_succ] at cf rb
    simp [odd] at h
    omega
  have seeds (s : ℕ) (hs : s < 3) : ∀ᶠ n in atTop, C s n ≤ R s n+1 := by
    interval_cases s
    · filter_upwards [rz] with n h
      have c := (frontLow n).1
      omega
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h := (backLow n hn).2.1
      have c := (frontLow n).2.1
      split at h <;> omega
    · by_cases even : e=0
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have h := (backLow n hn).2.2 even
        have c := (frontLow n).2.2
        omega
      · exact (oddTwo (by omega)).mono fun _ h => by omega
  have lower : ∀ᶠ n in atTop, C t n < R t n := by
    by_cases large : 3 ≤ t
    · exact (lower_eventually cs rs rz seeds t).2 large
    · have two : t=2 := by omega
      rw [two]
      exact oddTwo (by omega)
  have cone : ∀ᶠ n in atTop, C 1 n=n := Eventually.of_forall fun n => (frontLow n).2.1
  have upper := upper_eventually cs rs rz cone t 1
  filter_upwards [lower,upper,eventually_ge_atTop (k+7)] with n lo hi hn
  have term := single_le_sum (fun (s : ℕ) (_ : s ∈ range (t+1)) => Nat.zero_le (R s n))
    (show t ∈ range (t+1) from mem_range.mpr (by omega))
  have less : R t n < C (t+1) n := by omega
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n (show 7 ≤ n by omega)
  have val : R t n=(P n).coeff (n^2-k) := by
    dsimp [R]; rw [split,coeff_reverse,(OMA.R_oeis_a039824_R1.product_data (factor:=F)
      (fun _ => rfl) n).2,revAt_le (by omega)]
  rw [val] at lo less
  exact ⟨lo,less⟩

/-- A strict bracket by adjacent low-end coefficients excludes every integral
degree in the outer comparison range. -/
theorem bracket_excludes (n k i : ℕ) (hn : 7 ≤ n)
    (edge : k ≤ (n^2+n+9)/3+1) (idx : i ≤ k)
    (bracket : (P n).coeff (k/2) < (P n).coeff (n^2-k) ∧
      (P n).coeff (n^2-k) < (P n).coeff (k/2+1)) :
    (P n).coeff i ≠ (P n).coeff (n^2-k) := by
  by_cases lo : i ≤ k/2
  · have h := forward_midpoint n i (k/2) hn lo (by omega)
    omega
  · have h := forward_midpoint n (k/2+1) i hn (by omega) (by omega)
    omega

/-- Even jointly over an arbitrary bounded set of offsets, only finitely many
rows can fail the adjacent-coefficient test in the second child. -/
theorem finite_exceptional_rows (K : ℕ) : Set.Finite {n : ℕ | ∃ k, 5 ≤ k ∧ k ≤ K ∧
    ¬ ((P n).coeff (k/2) < (P n).coeff (n^2-k) ∧
      (P n).coeff (n^2-k) < (P n).coeff (k/2+1))} := by
  have allEdges : ∀ᶠ n : ℕ in Filter.atTop, ∀ k ∈ range (K+1), 5 ≤ k →
      (P n).coeff (k/2) < (P n).coeff (n^2-k) ∧
      (P n).coeff (n^2-k) < (P n).coeff (k/2+1) := by
    apply (Filter.eventually_all_finset _).mpr
    intro k _
    by_cases hk : 5 ≤ k
    · exact (fixed_edge_sandwich k hk).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => (hk h).elim
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp allEdges
  apply (Set.finite_Iio N).subset
  rintro n ⟨k,low,high,fail⟩
  change n < N
  by_contra! large
  exact fail (hN n large k (mem_range.mpr (by omega)) low)

open Finset Polynomial OMA.S_oeis_a039824 Filter

lemma convolution_term (p q : ℕ[X]) (a b : ℕ) :
    p.coeff a*q.coeff b ≤ (p*q).coeff (a+b) := by
  rw [coeff_mul]
  exact single_le_sum (fun (z : ℕ × ℕ) (_ : z ∈ antidiagonal (a+b)) =>
    Nat.zero_le (p.coeff z.1*q.coeff z.2)) (show (a,b) ∈ antidiagonal (a+b) by simp)

lemma power_sum_bound (n k : ℕ) : (∑ s ∈ range (k+1),n^s) ≤ (n+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ (n+1),pow_succ n]
    have h := Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) k)
    nlinarith

lemma simplex_sum (n k : ℕ) : (∑ s ∈ range (k+1),(n+s).choose s) = (n+k+1).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,show n+(k+1)+1=(n+k+1)+1 by omega,Nat.choose_succ_succ]
    rw [← Nat.add_assoc n k 1]

lemma simplex_le_power (n k : ℕ) : (n+k).choose k ≤ (n+1)^k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega,← simplex_sum]
    exact (sum_le_sum (fun s _ => ih s)).trans (power_sum_bound (n+1) k)

/-- The number of ways to write k as a sum of n+1 nonnegative integers
bounds the kth coefficient of any product of n+1 zero-one polynomials. -/
lemma weak_composition_bound {Q F : ℕ → ℕ[X]} (base : ∀ k,(Q 1).coeff k ≤ 1)
    (step : ∀ n, Q (n+1)=Q n*F n) (unit : ∀ n k, (F n).coeff k ≤ 1)
    (n k : ℕ) : (Q (n+1)).coeff k ≤ (n+k).choose k := by
  induction n generalizing k with
  | zero => simpa using base k
  | succ n ih =>
    rw [step (n+1),coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show n+1+k=n+k+1 by omega,← simplex_sum]
    apply sum_le_sum
    intro s _
    simpa using Nat.mul_le_mul (ih s) (unit (n+1) (k-s))

lemma count_dominates_power (k n : ℕ) (lin : 4*(k+2) ≤ n)
    (large : 4^(k+1)*(k+1).factorial < n) : n^k < (n/2).choose (k+1) := by
  let s := k+1
  let a := n/2
  have scale : n ≤ 4*(a+1-s) := by dsimp [a,s]; omega
  have powBound := Nat.pow_le_pow_left scale s
  rw [Nat.mul_pow] at powBound
  have factorial := Nat.pow_sub_le_descFactorial a s
  rw [Nat.descFactorial_eq_factorial_mul_choose] at factorial
  have bound := powBound.trans (Nat.mul_le_mul_left _ factorial)
  rw [← Nat.mul_assoc] at bound
  change n^(k+1) ≤ (4^(k+1)*(k+1).factorial)*a.choose (k+1) at bound
  rw [pow_succ] at bound
  have pos : 0 < n^k := Nat.pow_pos (by omega)
  by_contra! bad
  change a.choose (k+1) ≤ n^k at bad
  have cmp := Nat.mul_le_mul_left (4^(k+1)*(k+1).factorial) bad
  have strict := Nat.mul_lt_mul_of_pos_left large pos
  rw [Nat.mul_comm (n^k) (4^(k+1)*(k+1).factorial)] at strict
  exact (not_lt_of_ge (bound.trans cmp)) strict

section Counts
variable {F : ℕ → ℕ[X]} (ff : ∀ n, F n = 1+∑ s ∈ range n,X^(2*s+1))
include ff

lemma ends_simplex_bound (n k : ℕ) (hn : 1 ≤ n) :
    (P n).coeff k ≤ (n-1+k).choose k ∧ (P n).reverse.coeff k ≤ (n-1+k).choose k := by
  have unit (i j : ℕ) : (F i).coeff j ≤ 1 := by
    rw [OMA.R_oeis_a039824_R1.factor_coeff ff]; split_ifs <;> omega
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have first : P 1=F 1 := by simp [P,ff]
  constructor
  · exact weak_composition_bound (F:=fun i => F (i+1)) (fun j => first ▸ unit 1 j)
      (OMA.R_oeis_a039824_R1.product_step ff) (fun _ _ => unit _ _) m k
  · apply weak_composition_bound (Q:=fun i => (P i).reverse) (F:=fun i => (F (i+1)).reverse)
    · intro j; rw [first,coeff_reverse]; exact unit _ _
    · exact OMA.R_oeis_a039824_R1.reverse_product ff
    · intro i j; rw [coeff_reverse]; exact unit _ _

lemma binomial_front (n k : ℕ) : n.choose k ≤ (P n).coeff k := by
  induction n generalizing k with
  | zero => cases k <;> simp [P]
  | succ n ih =>
    cases k with
    | zero => simp [OMA.R_oeis_a039824_R1.product_zero ff]
    | succ k =>
      have term := OMA.R_oeis_a039824_R1.two_terms (P n) (F (n+1)) k 1 (k+1) 0
        (by omega) (by omega)
      have one : (F (n+1)).coeff 1=1 := by simp [OMA.R_oeis_a039824_R1.factor_coeff ff]
      rw [one,OMA.R_oeis_a039824_R1.factor_zero ff] at term
      simp only [mul_one] at term
      rw [OMA.R_oeis_a039824_R1.product_step ff,Nat.choose_succ_succ]
      have a := ih k
      have b := ih (k+1)
      exact (Nat.add_le_add a b).trans term

lemma binomial_back (n s e : ℕ) (he : e ≤ 1) :
    n.choose s ≤ (P (n+1)).reverse.coeff (2*s+e) := by
  have first : P 1=1+X := by simp [P]
  have both (i : ℕ) : (F (i+2)).reverse.coeff 0=1 ∧ (F (i+2)).reverse.coeff 2=1 := by
    constructor <;> rw [coeff_reverse,(OMA.R_oeis_a039824_R1.factor_data ff _).2,revAt_le (by omega),
      OMA.R_oeis_a039824_R1.factor_coeff ff] <;> split_ifs <;> omega
  induction n generalizing s with
  | zero =>
    cases s with
    | zero =>
      interval_cases e <;>
        rw [coeff_reverse,(OMA.R_oeis_a039824_R1.product_data ff 1).2,revAt_le (by decide)] <;>
        norm_num [first,coeff_add,coeff_one,coeff_X]
    | succ s => simp
  | succ n ih =>
    rw [OMA.R_oeis_a039824_R1.reverse_product ff]
    cases s with
    | zero =>
      have lo := ih 0
      have term := convolution_term (P (n+1)).reverse (F (n+2)).reverse e 0
      simpa [(both n).1] using (show 1 ≤ ((P (n+1)).reverse*(F (n+2)).reverse).coeff (e+0) by
        simp only [Nat.choose_zero_right,Nat.mul_zero,zero_add] at lo
        rw [(both n).1,mul_one] at term
        exact lo.trans term)
    | succ s =>
      have t := OMA.R_oeis_a039824_R1.two_terms (P (n+1)).reverse (F (n+2)).reverse
        (2*s+e) 2 (2*(s+1)+e) 0 (by omega) (by omega)
      rw [(both n).1,(both n).2,mul_one,mul_one,show 2*s+e+2=2*(s+1)+e by omega] at t
      rw [Nat.choose_succ_succ]
      have a := ih s
      have b := ih (s+1)
      exact (Nat.add_le_add a b).trans t

end Counts

open Finset Polynomial OMA.S_oeis_a039824 Filter

/-- If every gap in the support of the new factor has length at most one,
a lower bound on two or more consecutive degrees propagates over its full width. -/
lemma extend_coefficient_interval (p q : ℕ[X]) (a b D M : ℕ) (width : a < b)
    (block : ∀ i, a ≤ i → i ≤ b → M ≤ p.coeff i)
    (zero : q.coeff 0=1)
    (cover : ∀ v, 0 < v → v ≤ D → ∃ u, v ≤ u ∧ u ≤ v+1 ∧ q.coeff u=1)
    (i : ℕ) (left : a ≤ i) (right : i ≤ b+D) : M ≤ (p*q).coeff i := by
  by_cases hi : i ≤ b
  · have h := convolution_term p q i 0
    simpa [zero] using (block i left hi).trans (by simpa [zero] using h :
      p.coeff i ≤ (p*q).coeff i)
  · obtain ⟨u,vlo,vhi,unit⟩ := cover (i-b) (by omega) (by omega)
    have inside := block (i-u) (by omega) (by omega)
    have h := convolution_term p q (i-u) u
    rw [unit,mul_one,show i-u+u=i by omega] at h
    exact inside.trans h

lemma propagate_block {Q F : ℕ → ℕ[X]} (step : ∀ n,Q (n+1)=Q n*F n)
    (zero : ∀ n,(F n).coeff 0=1)
    (cover : ∀ n v, 0 < v → v ≤ 2*n+1 → ∃ u, v ≤ u ∧ u ≤ v+1 ∧ (F n).coeff u=1)
    (a s M : ℕ) (seed : M ≤ (Q a).coeff s ∧ M ≤ (Q a).coeff (s+1))
    (n : ℕ) (hn : a ≤ n) : ∀ i, s ≤ i → i+a^2 ≤ n^2+s+1 → M ≤ (Q n).coeff i := by
  induction n,hn using Nat.le_induction with
  | base =>
    intro i lo hi
    rcases (show i=s ∨ i=s+1 by omega) with rfl | rfl
    · exact seed.1
    · exact seed.2
  | succ n hn ih =>
    intro i lo hi
    let b := n^2+s+1-a^2
    have sq : a^2 ≤ n^2 := Nat.pow_le_pow_left hn 2
    have wide : s < b := by dsimp [b]; omega
    rw [step]
    apply extend_coefficient_interval _ _ s b (2*n+1) M wide
      (fun j l r => ih j l (by dsimp [b] at r; omega)) (zero n) (cover n) i lo
    rw [show (n+1)^2=n^2+(2*n+1) by ring] at hi
    dsimp [b]
    omega

section FactorSupport
variable {F : ℕ → ℕ[X]} (ff : ∀ n, F n=1+∑ u ∈ range n,X^(2*u+1))
include ff

lemma factor_no_long_gaps (n v : ℕ) (pos : 0 < v) (high : v ≤ 2*n+1) :
    (∃ u, v ≤ u ∧ u ≤ v+1 ∧ (F (n+1)).coeff u=1) ∧
    (∃ u, v ≤ u ∧ u ≤ v+1 ∧ (F (n+1)).reverse.coeff u=1) := by
  have odd (i : ℕ) (hi : 0 < i) (end' : i ≤ 2*n+1) (parity : i%2=1) :
      (F (n+1)).coeff i=1 := by
    rw [OMA.R_oeis_a039824_R1.factor_coeff ff]; split_ifs <;> omega
  constructor
  · by_cases same : v%2=1
    · exact ⟨v,by omega,by omega,odd _ pos high same⟩
    · exact ⟨v+1,by omega,by omega,odd _ (by omega) (by omega) (by omega)⟩
  · by_cases top : v=2*n+1
    · refine ⟨v,by omega,by omega,?_⟩
      rw [coeff_reverse,(OMA.R_oeis_a039824_R1.factor_data ff _).2,revAt_le (by omega),
        show 2*(n+1)-1-v=0 by omega,OMA.R_oeis_a039824_R1.factor_zero ff]
    · obtain ⟨u,l,h,ev,within⟩ : ∃ u, v ≤ u ∧ u ≤ v+1 ∧ u%2=0 ∧ u ≤ 2*n := by
        by_cases even : v%2=0
        · exact ⟨v,by omega,by omega,even,by omega⟩
        · exact ⟨v+1,by omega,by omega,by omega,by omega⟩
      refine ⟨u,l,h,?_⟩
      rw [coeff_reverse,(OMA.R_oeis_a039824_R1.factor_data ff _).2,revAt_le (by omega)]
      exact odd _ (by omega) (by omega) (by omega)

/-- Quantitative floors for an entire interval of the product and its reciprocal. -/
theorem bulk_binomial_bounds (n a s i : ℕ) (hn : a+1 ≤ n) :
    (s ≤ i → i+(a+1)^2 ≤ n^2+s+1 → a.choose s ≤ (P n).coeff i) ∧
    (2*s ≤ i → i+(a+1)^2 ≤ n^2+2*s+1 → a.choose s ≤ (P n).reverse.coeff i) := by
  constructor
  · have seed : a.choose s ≤ (P (a+1)).coeff s ∧ a.choose s ≤ (P (a+1)).coeff (s+1) := by
      refine ⟨(Nat.choose_le_succ a s).trans (binomial_front ff _ _),?_⟩
      apply le_trans _ (binomial_front ff (a+1) (s+1))
      rw [Nat.choose_succ_succ]; omega
    apply propagate_block (F:=fun v => F (v+1)) (OMA.R_oeis_a039824_R1.product_step ff)
      (fun v => OMA.R_oeis_a039824_R1.factor_zero ff (v+1)) (fun v j h b => (factor_no_long_gaps ff v j h b).1)
      _ _ _ seed n hn i
  · have base (v : ℕ) : (F (v+1)).reverse.coeff 0=1 := by
      rw [coeff_reverse,(OMA.R_oeis_a039824_R1.factor_data ff _).2,revAt_le (by omega),
        Nat.sub_zero,OMA.R_oeis_a039824_R1.factor_coeff ff]
      split_ifs <;> omega
    have seed : a.choose s ≤ (P (a+1)).reverse.coeff (2*s) ∧
        a.choose s ≤ (P (a+1)).reverse.coeff (2*s+1) :=
      ⟨by simpa using binomial_back ff a s 0 (by decide),binomial_back ff a s 1 (by decide)⟩
    apply propagate_block (Q:=fun v => (P v).reverse) (F:=fun v => (F (v+1)).reverse)
      (OMA.R_oeis_a039824_R1.reverse_product ff) base (fun v j h b => (factor_no_long_gaps ff v j h b).2)
      _ _ _ seed n hn i

end FactorSupport

open Finset Polynomial OMA.S_oeis_a039824 Filter

lemma half_square (n : ℕ) : (n/2+1)^2 ≤ (n^2+n+9)/3 := by
  let a := n/2
  have lim : 2*a ≤ n := by dsimp [a]; omega
  have bound := Nat.pow_le_pow_left lim 2
  have small : 4*a ≤ a^2+4 := by
    zify
    nlinarith [sq_nonneg ((a:ℤ)-2)]
  have num : 3*(a+1)^2 ≤ n^2+n+9 := by nlinarith
  change (a+1)^2 ≤ (n^2+n+9)/3
  omega

/-- Across any maximum, a collision imposes numerical restrictions on both
end distances. These tests use only n and the degrees. -/
theorem numerical_necessity (n i m j : ℕ) (hn : 7 ≤ n) (im : i < m) (mj : m < j)
    (last : j ≤ n^2-5) (peak : ∀ z,z ≤ n^2-5 → (P n).coeff z ≤ (P n).coeff m)
    (collision : (P n).coeff i=(P n).coeff j) :
    (∀ s, s ≤ i → (n/2).choose s ≤ (n-1+(n^2-j)).choose (n^2-j)) ∧
    (∀ s, 2*s ≤ n^2-j → (n/2).choose s ≤ (n-1+i).choose i) := by
  let F (v : ℕ) : ℕ[X] := 1+∑ s ∈ range v,X^(2*s+1)
  let c := (n^2+n+9)/3
  have top := strip_straddles_peaks n (c+1) 1 m hn (by dsimp [c]; omega) (by rfl)
    (by decide) (by omega) (by omega) peak
  have room : (n/2+1)^2 ≤ c := half_square n
  have fits : n/2+1 ≤ n := by omega
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n hn
  have rev : (P n).reverse.coeff (n^2-j)=(P n).coeff j := by
    rw [coeff_reverse,(OMA.R_oeis_a039824_R1.product_data (factor:=F) (fun _ => rfl) n).2,
      revAt_le (by omega),show n^2-(n^2-j)=j by omega]
  constructor
  · intro s hs
    have floor := (bulk_binomial_bounds (F:=F) (fun _ => rfl) n (n/2) s i fits).1 hs (by omega)
    have ceil := (ends_simplex_bound (F:=F) (fun _ => rfl) n (n^2-j) (by omega)).2
    rw [rev,← collision] at ceil
    exact floor.trans ceil
  · intro s hs
    have floor := (bulk_binomial_bounds (F:=F) (fun _ => rfl) n (n/2) s (n^2-j) fits).2 hs (by omega)
    rw [rev,← collision] at floor
    exact floor.trans (ends_simplex_bound (F:=F) (fun _ => rfl) n i (by omega)).1

/-- With either end distance bounded, eventually no opposite-side collision
occurs anywhere across any global maximum in the registered interval. -/
theorem bounded_end_comparisons (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ i m j : ℕ,
    i < m → m < j → j ≤ n^2-5 →
    (∀ v,v ≤ n^2-5 → (P n).coeff v ≤ (P n).coeff m) →
    (i ≤ K ∨ n^2-j ≤ K) → (P n).coeff i ≠ (P n).coeff j := by
  have together : ∀ᶠ n : ℕ in atTop, ∀ k ∈ range (2*(K+1)+1), 5 ≤ k →
      (P n).coeff (k/2) < (P n).coeff (n^2-k) ∧
      (P n).coeff (n^2-k) < (P n).coeff (k/2+1) := by
    apply (eventually_all_finset _).mpr
    intro k _
    by_cases hk : 5 ≤ k
    · exact (fixed_edge_sandwich k hk).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [together,eventually_ge_atTop (4*(K+2)+4^(K+1)*(K+1).factorial+7)] with n cert large
  intro i m j im mj last peak near collision
  let k := n^2-j
  have fits : 7 ≤ n := by omega
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n fits
  have constraints := numerical_necessity n i m j fits im mj last peak collision
  have count := count_dominates_power K n (by omega) (by omega)
  have co (d : ℕ) : (n-1+d).choose d ≤ n^d := by
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using simplex_le_power (n-1) d
  by_cases front : K+1 ≤ i
  · have bound : k ≤ K := by dsimp [k]; omega
    have low := constraints.1 (K+1) front
    have high := Nat.pow_le_pow_right (show 0 < n by omega) bound
    exact (not_le_of_gt count) (low.trans ((co k).trans high))
  by_cases back : 2*(K+1) ≤ k
  · have low := constraints.2 (K+1) back
    have high := Nat.pow_le_pow_right (show 0 < n by omega) (show i ≤ K by omega)
    exact (not_le_of_gt count) (low.trans ((co i).trans high))
  have validate := cert k (mem_range.mpr (by omega)) (by dsimp [k]; omega)
  rw [show n^2-k=j by dsimp [k]; omega] at validate
  by_cases lo : i ≤ k/2
  · have h := forward_midpoint n i (k/2) fits lo (by omega)
    omega
  · have h := forward_midpoint n (k/2+1) i fits (by omega) (by omega)
    omega

open Finset

lemma pascal_sum_step (d J : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range (J+1),(d+1).choose j*f j)+d.choose J*f (J+1) =
      (∑ j ∈ range (J+1),d.choose j*f j)+(∑ j ∈ range (J+1),d.choose j*f (j+1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ _ (J+1),sum_range_succ (fun j => d.choose j*f j) (J+1),
      sum_range_succ (fun j => d.choose j*f (j+1)) (J+1),Nat.choose_succ_succ,Nat.add_mul]
    simp only [Nat.succ_eq_add_one]
    omega

/-- A finite difference table at one row determines every later row
when each first difference sums smaller levels of the preceding row. -/
lemma binomial_evolution (I : ℕ → Finset ℕ) (actual coeff : ℕ → ℕ → ℕ) (S J : ℕ)
    (inside : ∀ s, s ≤ S → ∀ i ∈ I s, i ≤ S)
    (seed : ∀ s, s ≤ S → actual 0 s=coeff s 0)
    (update : ∀ d s, s ≤ S → actual (d+1) s=actual d s+∑ i ∈ I s,actual d i)
    (diff : ∀ j s, s ≤ S → coeff s (j+1)=∑ i ∈ I s,coeff i j)
    (last : ∀ s, s ≤ S → coeff s (J+1)=0)
    (d s : ℕ) (hs : s ≤ S) : actual d s=∑ j ∈ range (J+1),d.choose j*coeff s j := by
  induction d generalizing s with
  | zero =>
    rw [seed s hs,Finset.sum_eq_single 0]
    · simp
    · intro j _ h
      cases j with
      | zero => contradiction
      | succ j => simp
    · simp
  | succ d ih =>
    have pas := pascal_sum_step d J (coeff s)
    rw [last s hs,mul_zero,add_zero] at pas
    rw [update _ _ hs,ih s hs,pas]
    congr 1
    calc
      (∑ i ∈ I s,actual d i) = ∑ i ∈ I s,∑ j ∈ range (J+1),d.choose j*coeff i j := by
        apply sum_congr rfl
        exact fun i hi => ih i (inside s hs i hi)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [diff j s hs, mul_sum]

lemma comparison_from_table (d J : ℕ) (f g : ℕ → ℕ)
    (row : ∀ j, j ≤ J → f j ≤ g j) (strict : f 0 < g 0) :
    (∑ j ∈ range (J+1),d.choose j*f j) < ∑ j ∈ range (J+1),d.choose j*g j := by
  apply sum_lt_sum
  · intro j hj
    exact Nat.mul_le_mul_left _ (row j (by simpa using hj))
  · exact ⟨0,by simp,by simpa using strict⟩

lemma read_natural_row (f : ℕ → ℕ) (S s : ℕ) (hs : s ≤ S) :
    (((List.range (S+1)).map f)[s]?).getD 0 = f s := by
  have within : s < ((List.range (S+1)).map f).length := by simpa using hs
  simp [List.getElem?_eq_getElem within]

open Finset Polynomial OMA.S_oeis_a039824

/-- A reciprocal factor is an even interval and a single upper monomial.
The interval advances a parity-reflection center by n at each multiplication. -/
theorem reverse_midpoint (n a b : ℕ) (hn : 1 ≤ n) (ab : a ≤ b)
    (mid : a+b ≤ 2*n.choose 2+1) :
    (P n).reverse.coeff a ≤ (P n).reverse.coeff b := by
  let F (i : ℕ) : ℕ[X] := 1+∑ t ∈ range i,X^(2*t+1)
  let G (i : ℕ) : ℕ[X] := ∑ t ∈ range i,X^(2*t)
  let V (p : ℕ[X]) (k : ℤ) : ℕ := if k < 0 then 0 else p.coeff k.toNat
  let W (p : ℤ → ℕ) (d : ℕ) (k : ℤ) := ∑ j ∈ range (d+1),p (k-2*(j:ℤ))
  let Good (p : ℤ → ℕ) (c : ℤ) := ∀ u v : ℤ, u ≤ v → u%2=v%2 → u+v ≤ 2*c → p u ≤ p v
  obtain ⟨B,b1,bs⟩ := tail_product_exists F
  have tail (l : ℕ) (hl : 1 ≤ l) : Good (V (B l).reverse) (l.choose 2) := by
    induction l,hl using Nat.le_induction with
    | base =>
      intro u v uv _ cent
      rw [b1]
      have ed : (1:ℕ[X]).reverse=1 := by simp [Polynomial.reverse,reflect_one]
      rw [ed]
      norm_num at cent
      by_cases h : u < 0
      · simp [V,h]
      · have h0 : u=0 := by omega
        have h1 : v=0 := by omega
        simp [h0,h1]
    | succ l hl ih =>
      have split (k : ℤ) : V (B (l+1)).reverse k =
          W (V (B l).reverse) l k + V (B l).reverse (k-↑(2*l+1:ℕ)) := by
        rw [bs l hl,reverse_mul_of_domain,reciprocal_factor (F:=F) (G:=G) (fun _ => rfl) (fun _ => rfl),
          mul_add,extended_add (V:=V) (fun _ _ => rfl),extended_shift (V:=V) (fun _ _ => rfl),
          geom_window (V:=V) (W:=W) (G:=G) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)]
      intro u v uv par cent
      have plus : (l+1).choose 2=l.choose 2+l := by rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
      rw [plus,Nat.cast_add] at cent
      rw [split,split]
      have win := window_weak (W:=W) (fun _ _ _ => rfl) (V (B l).reverse) (l.choose 2)
        ih l u v uv par cent
      exact Nat.add_le_add win (ih _ _ (by omega) (by push_cast; omega) (by push_cast; omega))
  have basic : (1+X:ℕ[X]).reverse=1+X := by
    simpa [F,G] using reciprocal_factor (F:=F) (G:=G) (fun _ => rfl) (fun _ => rfl) 0
  have prod := restore_first_factor (F:=F) (fun _ => rfl) b1 bs n hn
  have reveal (k : ℕ) : (P n).reverse.coeff k=V (B n).reverse k+V (B n).reverse ((k:ℤ)-1) := by
    have eq : (P n).reverse=(B n).reverse+(B n).reverse*X^1 := by
      rw [prod,reverse_mul_of_domain,basic]; ring
    calc
      _ = V (P n).reverse k := by simp [V]
      _ = _ := by rw [eq,extended_add (V:=V) (fun _ _ => rfl),extended_shift (V:=V) (fun _ _ => rfl)]; rfl
  rw [reveal,reveal]
  exact weak_interleaving _ _ _ _ (tail n hn) ab (by omega)

open Finset Polynomial OMA.S_oeis_a039824

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
/-- At row 65 the two coefficient comparisons hold in every column of
their finite-difference tables. The binomial expansion then gives them
at every later row, including strictness in column zero. -/
theorem edge_brackets_through_twenty_four (n k : ℕ) (hn : 65 ≤ n) (low : 5 ≤ k) (hi : k ≤ 24) :
    (P n).coeff (k/2) < (P n).reverse.coeff k ∧
    (P n).reverse.coeff k < (P n).coeff (k/2+1) := by
  let forwardSeed : List ℕ := [1, 65, 2080, 43744, 681136, 8388975, 85271424, 737108702, 5541920345,
    36885612260, 220465768068, 1197513529015, 5970957590141, 27565933009905]
  let reverseSeed : List ℕ := [1, 1, 64, 65, 2080, 2143, 45759, 47775, 766416, 810094, 10422045,
    11142639, 119831521, 129485135, 1198002062, 1307367921, 10628566184, 11706018022, 84990869810,
    94411820029, 620095565361, 694349138503, 4168832443320, 4702867946859, 26035279205941,
    29574685990495, 152071994849319, 173865057645282]
  let FC (s : ℕ) := forwardSeed[s]?.getD 0
  let RC (e s : ℕ) := reverseSeed[2*s+e]?.getD 0
  let b : ℕ := 2^320
  let z := ∏ i ∈ range 65,(1+b*((b^(2*(i+1))-1)/(b^2-1)))
  let val (s : ℕ) := (z >>> (320*s)) % b
  have packed (s : ℕ) : val s=(P 65).coeff s :=
    packed_coefficient 65 320 s (by decide +kernel) (by decide +kernel)
  have check : (∀ s : Fin 14, val s=FC s) ∧
      (∀ s : Fin 28, val (65^2-s.val)=reverseSeed[s.val]?.getD 0) := by decide +kernel
  let F (l : ℕ) : ℕ[X] := 1+∑ t ∈ range l,X^(2*t+1)
  have baseC (s : ℕ) (hs : s ≤ 13) : (P 65).coeff s=FC s :=
    (packed s).symm.trans (check.1 ⟨s,by omega⟩)
  have baseR (e s : ℕ) (he : e ≤ 1) (hs : s ≤ 13) : (P 65).reverse.coeff (2*s+e)=RC e s := by
    rw [coeff_reverse,(OMA.R_oeis_a039824_R1.product_data (factor:=F) (fun _ => rfl) 65).2,
      revAt_le (by norm_num; omega)]
    exact (packed _).symm.trans (check.2 ⟨2*s+e,by omega⟩)

  let A (s : ℕ) := (range s).filter (fun j => j%2 ≠ s%2)
  let B (s : ℕ) := range s
  let rows (I : ℕ → Finset ℕ) (f : ℕ → ℕ) : ℕ → List ℕ :=
    Nat.rec ((List.range 14).map f) (fun _ old => (List.range 14).map (fun s =>
      ∑ j ∈ I s,old[j]?.getD 0))
  let D (I : ℕ → Finset ℕ) (f : ℕ → ℕ) (s j : ℕ) := ((rows I f j)[s]?).getD 0
  have seed (I f) (s : ℕ) (hs : s ≤ 13) : D I f s 0=f s := read_natural_row f 13 s hs
  have step (I f) (j s : ℕ) (hs : s ≤ 13) :
      D I f s (j+1)=∑ u ∈ I s,D I f u j :=
    read_natural_row (fun t => ∑ u ∈ I t,D I f u j) 13 s hs
  have zero (I f) (inside : ∀ s,I s ⊆ range s) (j s : ℕ) (small : s ≤ 13) (lt : s < j) :
      D I f s j=0 := by
    induction j generalizing s with
    | zero => omega
    | succ j ih =>
      rw [step _ _ _ _ small]
      apply sum_eq_zero
      intro u hu
      have h := mem_range.mp (inside s hu)
      exact ih _ (by omega) (by omega)
  have ia (s : ℕ) : A s ⊆ range s := filter_subset _ _
  have ib (s : ℕ) : B s ⊆ range s := Subset.rfl
  have formC (d s : ℕ) (hs : s ≤ 13) :
      (P (65+d)).coeff s=∑ j ∈ range 14,d.choose j*D A FC s j := by
    apply binomial_evolution A (fun m v => (P (65+m)).coeff v) (D A FC) 13 13
    · intro v hv u hu; have h := mem_range.mp (ia v hu); omega
    · exact fun v hv => (baseC v hv).trans (seed A FC v hv).symm
    · intro m v hv
      change (P (65+m+1)).coeff v = _
      rw [front_step_stable (F:=F) (fun _ => rfl) (65+m) v (by omega)]
      simp [A,sum_filter]
    · exact step A FC
    · exact fun v hv => zero A FC ia 14 v hv (by omega)
    · exact hs
  have formR (e : ℕ) (he : e ≤ 1) (d s : ℕ) (hs : s ≤ 13) :
      (P (65+d)).reverse.coeff (2*s+e)=∑ j ∈ range 14,d.choose j*D B (RC e) s j := by
    apply binomial_evolution B (fun m v => (P (65+m)).reverse.coeff (2*v+e)) (D B (RC e)) 13 13
    · intro v hv u hu; have h := mem_range.mp (ib v hu); omega
    · exact fun v hv => (baseR e v he hv).trans (seed B (RC e) v hv).symm
    · exact fun m v hv => back_step_stable (F:=F) (fun _ => rfl) (65+m) v e he (by omega)
    · exact step B (RC e)
    · exact fun v hv => zero B (RC e) ib 14 v hv (by omega)
    · exact hs
  have certificate : ∀ u : Fin 20, let l := u.val+5; let t := l/2; let e := l%2
      (D A FC t 0 < D B (RC e) t 0 ∧ D B (RC e) t 0 < D A FC (t+1) 0) ∧
      ∀ j : Fin 14, D A FC t j ≤ D B (RC e) t j ∧ D B (RC e) t j ≤ D A FC (t+1) j := by
    decide +kernel
  let t := k/2
  let e := k%2
  let u : Fin 20 := ⟨k-5,by omega⟩
  have cert := certificate u
  dsimp only at cert
  rw [show u.val+5=k by dsimp [u]; omega] at cert
  have lt := comparison_from_table (n-65) 13 (D A FC t) (D B (RC e) t)
    (fun j hj => (cert.2 ⟨j,by omega⟩).1) cert.1.1
  have gt := comparison_from_table (n-65) 13 (D B (RC e) t) (D A FC (t+1))
    (fun j hj => (cert.2 ⟨j,by omega⟩).2) cert.1.2
  have c := formC (n-65) t (by dsimp [t]; omega)
  have c' := formC (n-65) (t+1) (by dsimp [t]; omega)
  have r := formR e (by dsimp [e]; omega) (n-65) t (by dsimp [t]; omega)
  rw [show 65+(n-65)=n by omega] at c c' r
  rw [show 2*t+e=k by dsimp [t,e]; omega] at r
  rw [← c,← r] at lt
  rw [← c',← r] at gt
  exact ⟨lt,gt⟩

open Finset Polynomial OMA.S_oeis_a039824

/-- Uniformly in the number of factors, the first thirteen forward
degrees and the first twenty admissible reflected degrees cannot occur
in a collision across a maximum. -/
theorem certified_end_comparisons (n i m j : ℕ) (hn : 7 ≤ n) (im : i < m) (mj : m < j)
    (last : j ≤ n^2-5) (peak : ∀ v,v ≤ n^2-5 → (P n).coeff v ≤ (P n).coeff m)
    (near : i ≤ 12 ∨ n^2-j ≤ 24) : (P n).coeff i ≠ (P n).coeff j := by
  by_cases small : n ≤ 64
  · have distinct := (OMA.R_oeis_a039824_R1.core_iff n (by omega)).1 (exact_small_values n hn small)
    intro eq
    have equal : i=j := distinct ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ eq
    omega
  let k := n^2-j
  let c := (n^2+n+9)/3
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n hn
  have region := strip_straddles_peaks n (c+1) 1 m hn (by dsimp [c]; omega) (by rfl)
    (by decide) (by omega) (by omega) peak
  let F (v : ℕ) : ℕ[X] := 1+∑ s ∈ range v,X^(2*s+1)
  have actual : (P n).reverse.coeff k=(P n).coeff j := by
    rw [coeff_reverse,(OMA.R_oeis_a039824_R1.product_data (factor:=F) (fun _ => rfl) n).2,
      revAt_le (by dsimp [k]; omega),show n^2-k=j by dsimp [k]; omega]
  by_cases edge : k ≤ 24
  · have bracket := edge_brackets_through_twenty_four n k (by omega) (by dsimp [k]; omega) edge
    rw [actual] at bracket
    by_cases lo : i ≤ k/2
    · have h := forward_midpoint n i (k/2) hn lo (by omega)
      omega
    · have h := forward_midpoint n (k/2+1) i hn (by omega) (by dsimp [c] at region; omega)
      omega
  · have low : i ≤ 12 := by dsimp [k] at edge; omega
    have front := forward_midpoint n i 12 hn low (by omega)
    have bracket := (edge_brackets_through_twenty_four n 24 (by omega) (by decide) (by decide)).1
    change (P n).coeff 12 < (P n).reverse.coeff 24 at bracket
    have back := reverse_midpoint n 24 k (by omega) (by omega) (by
      rw [Nat.choose_two_right,show n*(n-1)=n^2-n by simp [Nat.mul_sub,sq]]
      dsimp [k,c] at *
      omega)
    rw [actual] at back
    exact ne_of_lt (front.trans_lt (bracket.trans_le back))

/-- Comparisons whose reflected right index or joint midpoint lies beyond the proven range. -/
def H1 : Prop :=
  ∀ n i m j : ℕ, 65 ≤ n → 13 ≤ i → 25 ≤ n^2-j → i < m → m < j → j ≤ n^2-5 →
    (∀ t, t ≤ n^2-5 → (P n).coeff t ≤ (P n).coeff m) →
    ((n^2+n+9)/3+1 < n^2-j ∨ 2*((n^2+n+9)/3)+1 < i+(n^2-j)) →
    (∀ s, s ≤ i → (n/2).choose s ≤ (n-1+(n^2-j)).choose (n^2-j)) →
    (∀ s, 2*s ≤ n^2-j → (n/2).choose s ≤ (n-1+i).choose i) →
    (P n).coeff i ≠ (P n).coeff j

/-- For each fixed offset only finitely many rows remain, with shifts 1 through n-2. -/
def H2 : Prop :=
  ∀ n k h : ℕ, 65 ≤ n → 25 ≤ k → 13 ≤ k-h → k ≤ (n^2+n+9)/3+1 → 0 < h → h < n-1 → h < k →
    (∀ s, 2*s ≤ k → (n/2).choose s ≤ (n-1+(k-h)).choose (k-h)) →
    ¬ ((P n).coeff (k/2) < (P n).coeff (n^2-k) ∧
      (P n).coeff (n^2-k) < (P n).coeff (k/2+1)) →
    (P n).coeff (k-h) ≠ (P n).coeff (n^2-k)

/-- Both children are necessary. In the strip the peak need not be provided. -/
theorem converse (parent : OMA.R_oeis_a039824_R1.H2) : H1 ∧ H2 := by
  constructor
  · exact fun n i m j hn _ _ a b c peak _ _ _ => parent n i m j (by omega) a b c peak
  · intro n k h hn low _ edge pos _ valid _ _
    have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n (show 7 ≤ n by omega)
    obtain ⟨m,hm,maximum⟩ := exists_max_image (Finset.Icc 0 (n^2-5)) (P n).coeff
      ⟨0,by simp⟩
    have hmem := Finset.mem_Icc.mp hm
    have peak (t : ℕ) (ht : t ≤ n^2-5) := maximum t (Finset.mem_Icc.mpr ⟨Nat.zero_le _,ht⟩)
    have spans := strip_straddles_peaks n k h m (by omega) (by omega) edge pos valid.le hmem.2 peak
    exact parent n (k-h) m (n^2-k) (by omega) spans.1 spans.2 (by omega) peak

theorem main : H1 → H2 → OMA.R_oeis_a039824_R1.H2 := by
  intro h₁ h₂ n i m j hn im mj last peak
  by_cases tiny : n ≤ 64
  · have distinct := (OMA.R_oeis_a039824_R1.core_iff n hn).1 (exact_small_values n (by omega) tiny)
    intro eq
    have same : i=j := distinct ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ eq
    omega
  by_cases near : i ≤ 12 ∨ n^2-j ≤ 24
  · exact certified_end_comparisons n i m j (by omega) im mj last peak near
  by_cases outside : (n^2+n+9)/3+1 < n^2-j ∨ 2*((n^2+n+9)/3)+1 < i+(n^2-j)
  · intro collision
    have tests := numerical_necessity n i m j (by omega) im mj last peak collision
    exact h₁ n i m j (by omega) (by omega) (by omega) im mj last peak outside tests.1 tests.2 collision
  intro eq
  obtain ⟨lower,upper⟩ := outer_collision_strip n i j (by omega) last (by omega) (by omega) eq
  have big : 7*n ≤ n^2 := by simpa [sq] using Nat.mul_le_mul_right n (show 7 ≤ n by omega)
  by_cases zero : i=0
  · subst i
    let F (v : ℕ) : ℕ[X] := 1+∑ t ∈ range v,X^(2*t+1)
    have init := OMA.R_oeis_a039824_R1.product_zero (factor:=F) (fun _ => rfl) n
    have high := OMA.R_oeis_a039824_R1.interior_lower (factor:=F) (fun _ => rfl)
      n (by omega) j (by omega) (by omega)
    omega
  let k := n^2-j
  let h := k-i
  apply h₂ n k h (by omega) (by dsimp [k]; omega) (by dsimp [h,k]; omega) (by dsimp [k]; omega)
    (by dsimp [h,k]; omega) (by dsimp [h,k]; omega) (by dsimp [h,k]; omega)
  · intro s hs
    rw [show k-h=i by dsimp [k,h]; omega]
    exact (numerical_necessity n i m j (by omega) im mj last peak eq).2 s hs
  · intro bracket
    exact bracket_excludes n k i (by omega)
      (by dsimp [k]; omega) (by dsimp [k]; omega) bracket (by dsimp [k]; rwa [show n^2-(n^2-j)=j by omega])
  · rwa [show k-h=i by dsimp [h,k]; omega,show n^2-k=j by dsimp [k]; omega]

end OMA.R_oeis_a039824_R1_H2_R1
