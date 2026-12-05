import OMAStatements.S_mo_491575

namespace MO491575

open OMA.S_mo_491575 (dot S L)

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> rfl

private lemma fun_zmod2_add_self {n : ℕ} (z : Fin n → ZMod 2) : z + z = 0 := by
  ext i
  exact zmod2_add_self (z i)

private lemma add_add_eq_zero_iff {n : ℕ} (x y z : Fin n → ZMod 2) :
    x + y + z = 0 ↔ x + y = z := by
  constructor
  · intro h
    calc
      x + y = x + y + (z + z) := by rw [fun_zmod2_add_self, add_zero]
      _ = (x + y + z) + z := by rw [← add_assoc]
      _ = z := by rw [h, zero_add]
  · intro h
    rw [h, fun_zmod2_add_self]

private lemma zmod2_val_add_one_sum (u : ZMod 2) :
    (-1 : ℤ) ^ u.val + (-1 : ℤ) ^ (u + 1).val = 0 := by
  fin_cases u <;> decide

private lemma dot_update_add_one {n : ℕ} (ε w : Fin n → ZMod 2) (i : Fin n) (hwi : w i = 1) :
    dot (Function.update ε i (ε i + 1)) w = dot ε w + 1 := by
  unfold dot
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase Finset.univ (fun j => ε j * w j) (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, Function.update ε i (ε i + 1) j * w j =
        ∑ j ∈ Finset.univ.erase i, ε j * w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self, hwi, mul_one, mul_one]
  ring

private lemma sum_neg_one_pow_dot {n : ℕ} (w : Fin n → ZMod 2) :
    (∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε w).val) =
      if w = 0 then (2 ^ n : ℤ) else 0 := by
  split_ifs with hw
  · subst hw
    have h0 : ∀ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε 0).val = 1 := fun ε => by
      have hdot : dot ε 0 = 0 := by simp [dot]
      rw [hdot]
      rfl
    simp [h0, ZMod.card, Fintype.card_fin]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hwi : w i = 1 := by
      have h01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      rcases h01 (w i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    let σ : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
      { toFun := fun ε => Function.update ε i (ε i + 1)
        invFun := fun ε => Function.update ε i (ε i + 1)
        left_inv := fun ε => by
          ext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self]
            have hz := zmod2_add_self 1
            rw [add_assoc, hz, add_zero]
          · simp [Function.update_of_ne hj]
        right_inv := fun ε => by
          ext j
          by_cases hj : j = i
          · subst hj
            simp only [Function.update_self]
            have hz := zmod2_add_self 1
            rw [add_assoc, hz, add_zero]
          · simp [Function.update_of_ne hj] }
    have hsum :
        ∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε w).val =
          ∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot (σ ε) w).val :=
      (Equiv.sum_comp σ fun ε => (-1 : ℤ) ^ (dot ε w).val).symm
    have hadd :
        2 * ∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε w).val =
          ∑ ε : Fin n → ZMod 2,
            ((-1 : ℤ) ^ (dot ε w).val + (-1 : ℤ) ^ (dot (σ ε) w).val) := by
      rw [two_mul, Finset.sum_add_distrib]
      congr 1
    have hzero :
        ∀ ε : Fin n → ZMod 2,
          (-1 : ℤ) ^ (dot ε w).val + (-1 : ℤ) ^ (dot (σ ε) w).val = 0 := fun ε => by
      change (-1 : ℤ) ^ (dot ε w).val +
        (-1 : ℤ) ^ (dot (Function.update ε i (ε i + 1)) w).val = 0
      rw [dot_update_add_one ε w i hwi]
      exact zmod2_val_add_one_sum (dot ε w)
    rw [Finset.sum_eq_zero fun ε _ => hzero ε] at hadd
    omega

private def T {n : ℕ} (X Y Z : Finset (Fin n → ZMod 2)) : ℕ :=
  ((X ×ˢ Y).filter fun p => p.1 + p.2 ∈ Z).card

private lemma S_eq_pow_mul_T {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    S A = (2 ^ n : ℤ) * (T A A A : ℤ) := by
  unfold S T
  have hswap :
      (∑ ε : Fin n → ZMod 2, ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
          (-1 : ℤ) ^ (dot ε (x + y + z)).val) =
        ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, ∑ ε : Fin n → ZMod 2,
          (-1 : ℤ) ^ (dot ε (x + y + z)).val := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
  rw [hswap]
  have hinner :
      ∀ x y : Fin n → ZMod 2,
        (∑ z ∈ A, ∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε (x + y + z)).val) =
          if x + y ∈ A then (2 ^ n : ℤ) else 0 := fun x y => by
    have h1 :
        (∑ z ∈ A, ∑ ε : Fin n → ZMod 2, (-1 : ℤ) ^ (dot ε (x + y + z)).val) =
          ∑ z ∈ A, if x + y = z then (2 ^ n : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [sum_neg_one_pow_dot, add_add_eq_zero_iff]
    rw [h1]
    simp only [eq_comm, Finset.sum_ite_eq']
  simp_rw [hinner]
  rw [← Finset.sum_product']
  have hcard :
      ∑ p ∈ A ×ˢ A, (if p.1 + p.2 ∈ A then (2 ^ n : ℤ) else 0) =
        (2 ^ n : ℤ) * (((A ×ˢ A).filter fun p => p.1 + p.2 ∈ A).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact hcard

private lemma T_eq_sum_indicator {n : ℕ} (X Y Z : Finset (Fin n → ZMod 2)) :
    (T X Y Z : ℤ) =
      ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        (if x ∈ X then (1 : ℤ) else 0) * (if y ∈ Y then 1 else 0) *
          (if x + y ∈ Z then 1 else 0) := by
  unfold T
  have hprod :
      ((X ×ˢ Y).filter fun p => p.1 + p.2 ∈ Z).card =
        ∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
          if p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 + p.2 ∈ Z then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have hsub :
        (Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 + p.2 ∈ Z) =
          (X ×ˢ Y).filter fun p => p.1 + p.2 ∈ Z := by
      ext p
      simp [and_assoc]
    rw [hsub, Finset.sum_filter]
  rw [hprod]
  push_cast
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ Y <;> by_cases hz : x + y ∈ Z <;> simp [hx, hy, hz]

private lemma T_compl_cube {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    let B := Finset.univ \ A
    (T A A A : ℤ) =
      (2 ^ n : ℤ) ^ 2 - 3 * (B.card : ℤ) * (2 ^ n : ℤ) + 3 * (B.card : ℤ) ^ 2 -
        (T B B B : ℤ) := by
  intro B
  let G := Fin n → ZMod 2
  have hcardG : (Fintype.card G : ℤ) = (2 ^ n : ℤ) := by
    simp [G, ZMod.card, Fintype.card_fin]
  let f : G → ℤ := fun x => if x ∈ B then 1 else 0
  have hindA : ∀ x : G, (if x ∈ A then (1 : ℤ) else 0) = 1 - f x := fun x => by
    have hmem : x ∈ A ↔ x ∉ B := by simp [B]
    by_cases hx : x ∈ B
    · have hna : x ∉ A := fun ha => (hmem.mp ha) hx
      simp [f, hx, hna]
    · have ha : x ∈ A := hmem.mpr hx
      simp [f, hx, ha]
  have hTA := T_eq_sum_indicator A A A
  simp_rw [hindA] at hTA
  have hexp :
      ∀ x y : G,
        (1 - f x) * (1 - f y) * (1 - f (x + y)) =
          1 - f x - f y - f (x + y) + f x * f y + f x * f (x + y) + f y * f (x + y) -
            f x * f y * f (x + y) := fun x y => by ring
  simp_rw [hexp] at hTA
  have hfsum : (∑ x : G, f x) = (B.card : ℤ) := by
    simp [f]
  have h1 : (∑ _x : G, ∑ _y : G, (1 : ℤ)) = (2 ^ n : ℤ) ^ 2 := by
    simp [Finset.sum_const, hcardG, sq]
  have h2 : (∑ x : G, ∑ _y : G, f x) = (B.card : ℤ) * (2 ^ n : ℤ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardG, ← Finset.mul_sum, hfsum]
    ring
  have h3 : (∑ _x : G, ∑ y : G, f y) = (2 ^ n : ℤ) * (B.card : ℤ) := by
    simp [Finset.sum_const, hfsum, hcardG]
  have h4 : (∑ x : G, ∑ y : G, f (x + y)) = (2 ^ n : ℤ) * (B.card : ℤ) := by
    have hin : ∀ x : G, (∑ y : G, f (x + y)) = (B.card : ℤ) := fun x =>
      (Equiv.sum_comp (Equiv.addLeft x) f).trans hfsum
    simp [hin, Finset.sum_const, hcardG]
  have h5 : (∑ x : G, ∑ y : G, f x * f y) = (B.card : ℤ) ^ 2 := by
    simp_rw [← Finset.mul_sum, hfsum, ← Finset.sum_mul, hfsum, sq]
  have h6 : (∑ x : G, ∑ y : G, f x * f (x + y)) = (B.card : ℤ) ^ 2 := by
    have hin : ∀ x : G, (∑ y : G, f x * f (x + y)) = f x * (B.card : ℤ) := fun x => by
      rw [← Finset.mul_sum]
      exact congrArg (f x * ·) ((Equiv.sum_comp (Equiv.addLeft x) f).trans hfsum)
    simp_rw [hin, ← Finset.sum_mul, hfsum, sq]
  have h7 : (∑ x : G, ∑ y : G, f y * f (x + y)) = (B.card : ℤ) ^ 2 := by
    rw [Finset.sum_comm]
    have hin : ∀ y : G, (∑ x : G, f y * f (x + y)) = f y * (B.card : ℤ) := fun y => by
      rw [← Finset.mul_sum]
      exact congrArg (f y * ·) ((Equiv.sum_comp (Equiv.addRight y) f).trans hfsum)
    simp_rw [hin, ← Finset.sum_mul, hfsum, sq]
  have h8 : (∑ x : G, ∑ y : G, f x * f y * f (x + y)) = (T B B B : ℤ) :=
    (T_eq_sum_indicator B B B).symm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hTA
  rw [h1, h2, h3, h4, h5, h6, h7, h8] at hTA
  linarith

private lemma xor_two_pow_eq_add {k x : ℕ} (hx : x < 2 ^ k) : x ^^^ 2 ^ k = x + 2 ^ k := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : (x ^^^ 2 ^ k) / 2 ^ k = 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hx, Nat.div_self hpos]
    rfl
  have hmod : (x ^^^ 2 ^ k) % 2 ^ k = x := by
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt hx, Nat.mod_self, Nat.xor_zero]
  have hdm := Nat.div_add_mod (x ^^^ 2 ^ k) (2 ^ k)
  rw [hdiv, hmod, mul_one] at hdm
  omega

private lemma xor_two_pow_sub_one {k x : ℕ} (hx : x < 2 ^ k) :
    (2 ^ k - 1) ^^^ x = 2 ^ k - 1 - x := by
  induction k generalizing x with
  | zero =>
    simp at hx
    subst hx
    simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hxdiv : x / 2 < 2 ^ k := by omega
    have h1 : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by omega
    have h2 : (2 ^ (k + 1) - 1) % 2 = 1 := by
      have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hdiv : ((2 ^ (k + 1) - 1) ^^^ x) / 2 = 2 ^ k - 1 - x / 2 := by
      have hx1 := @Nat.xor_div_two_pow (2 ^ (k + 1) - 1) x 1
      simp only [pow_one] at hx1
      rw [hx1, h1]
      exact ih hxdiv
    have hmod : ((2 ^ (k + 1) - 1) ^^^ x) % 2 = 1 - x % 2 := by
      have hx1 := @Nat.xor_mod_two_pow (2 ^ (k + 1) - 1) x 1
      simp only [pow_one] at hx1
      rw [hx1, h2]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> decide
    have hdm := Nat.div_add_mod ((2 ^ (k + 1) - 1) ^^^ x) 2
    have hdx := Nat.div_add_mod x 2
    rw [hdiv, hmod] at hdm
    have hle : x / 2 ≤ 2 ^ k - 1 := by omega
    omega

private lemma xor_reflect_cancel {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    (2 ^ k - 1 - x) ^^^ (2 ^ k - 1 - y) = x ^^^ y := by
  rw [← xor_two_pow_sub_one hx, ← xor_two_pow_sub_one hy]
  rw [Nat.xor_assoc, ← Nat.xor_assoc x (2 ^ k - 1) y, Nat.xor_comm x (2 ^ k - 1)]
  rw [Nat.xor_assoc, ← Nat.xor_assoc (2 ^ k - 1) (2 ^ k - 1) _, Nat.xor_self, Nat.zero_xor]

private def tp (a b c : ℕ) : ℕ :=
  ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, if x ^^^ y < c then 1 else 0

private lemma tp_zero_left (b c : ℕ) : tp 0 b c = 0 := by simp [tp]
private lemma tp_zero_mid (a c : ℕ) : tp a 0 c = 0 := by simp [tp]
private lemma tp_zero_right (a b : ℕ) : tp a b 0 = 0 := by simp [tp]

private lemma tp_comm_12 (a b c : ℕ) : tp a b c = tp b a c := by
  unfold tp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.xor_comm]

private lemma xor_eq_iff (x y z : ℕ) : x ^^^ y = z ↔ y = x ^^^ z := by
  constructor
  · intro h
    subst h
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · intro h
    subst h
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private lemma tp_eq_sum_right (a b c : ℕ) :
    tp a b c = ∑ z ∈ Finset.range c, ((Finset.range a).filter fun x => x ^^^ z < b).card := by
  unfold tp
  have h1 :
      ∀ x y : ℕ,
        (if x ^^^ y < c then (1 : ℕ) else 0) =
          ∑ z ∈ Finset.range c, if x ^^^ y = z then 1 else 0 := fun x y => by
    symm
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  simp_rw [h1]
  have h2 :
      (∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, ∑ z ∈ Finset.range c,
          if x ^^^ y = z then 1 else 0) =
        ∑ z ∈ Finset.range c, ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b,
          if x ^^^ y = z then 1 else 0 := by
    rw [Finset.sum_comm]
    calc
      ∑ y ∈ Finset.range b, ∑ x ∈ Finset.range a, ∑ z ∈ Finset.range c,
          (if x ^^^ y = z then 1 else 0)
        = ∑ y ∈ Finset.range b, ∑ z ∈ Finset.range c, ∑ x ∈ Finset.range a,
            (if x ^^^ y = z then 1 else 0) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ z ∈ Finset.range c, ∑ y ∈ Finset.range b, ∑ x ∈ Finset.range a,
            (if x ^^^ y = z then 1 else 0) := Finset.sum_comm
      _ = ∑ z ∈ Finset.range c, ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b,
            (if x ^^^ y = z then 1 else 0) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
  rw [h2]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h3 :
      ∀ x : ℕ,
        (∑ y ∈ Finset.range b, if x ^^^ y = z then 1 else 0) =
          if x ^^^ z < b then 1 else 0 := fun x => by
    have heq :
        (∑ y ∈ Finset.range b, if x ^^^ y = z then 1 else 0) =
          ∑ y ∈ Finset.range b, if y = x ^^^ z then 1 else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [xor_eq_iff]
    rw [heq, Finset.sum_ite_eq']
    simp [Finset.mem_range]
  simp_rw [h3, Finset.card_filter]

private lemma tp_comm_23 (a b c : ℕ) : tp a b c = tp a c b := by
  rw [tp_eq_sum_right]
  unfold tp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.card_filter]

private lemma tp_mono {a a' b b' c c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    tp a b c ≤ tp a' b' c' := by
  unfold tp
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono ha)).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono hb)).trans ?_
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · omega
  · exact le_rfl

private lemma tp_le_mul_left (a b c : ℕ) : tp a b c ≤ a * b := by
  unfold tp
  calc
    ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, (if x ^^^ y < c then 1 else 0)
      ≤ ∑ _x ∈ Finset.range a, ∑ _y ∈ Finset.range b, 1 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs <;> omega
    _ = a * b := by simp [Finset.sum_const]

private lemma tp_le_mul_right (a b c : ℕ) : tp a b c ≤ b * c := by
  rw [tp_comm_12, tp_comm_23]
  exact tp_le_mul_left b c a

private lemma tp_eq_mul_of_le_pow {k a b c : ℕ} (ha : a ≤ 2 ^ k) (hb : b ≤ 2 ^ k)
    (hc : 2 ^ k ≤ c) : tp a b c = a * b := by
  unfold tp
  have h1 :
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, (if x ^^^ y < c then 1 else 0) =
        ∑ _x ∈ Finset.range a, ∑ _y ∈ Finset.range b, 1 := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hlt : x ^^^ y < 2 ^ k :=
      Nat.xor_lt_two_pow (lt_of_lt_of_le (Finset.mem_range.mp hx) ha)
        (lt_of_lt_of_le (Finset.mem_range.mp hy) hb)
    simp [lt_of_lt_of_le hlt hc]
  rw [h1]
  simp [Finset.sum_const]

private lemma tp_eq_mul_right_of_pow_le {k a b c : ℕ} (ha : 2 ^ k ≤ a) (hb : b ≤ 2 ^ k)
    (hc : c ≤ 2 ^ k) : tp a b c = b * c := by
  rw [tp_comm_12, tp_comm_23]
  exact tp_eq_mul_of_le_pow hb hc ha

private lemma tp_split_pow {k a b c : ℕ} (ha : a ≤ 2 * 2 ^ k) (hb : b ≤ 2 * 2 ^ k)
    (_hc : c ≤ 2 * 2 ^ k) :
    tp a b c =
      tp (min a (2 ^ k)) (min b (2 ^ k)) (min c (2 ^ k)) +
        tp (min a (2 ^ k)) (b - 2 ^ k) (c - 2 ^ k) +
        tp (a - 2 ^ k) (min b (2 ^ k)) (c - 2 ^ k) +
        tp (a - 2 ^ k) (b - 2 ^ k) (min c (2 ^ k)) := by
  set N := 2 ^ k
  have ha_eq : a = min a N + (a - N) := by omega
  have hb_eq : b = min b N + (b - N) := by omega
  have haL : min a N ≤ N := min_le_right a N
  have hbL : min b N ≤ N := min_le_right b N
  have haR : a - N ≤ N := by omega
  have hbR : b - N ≤ N := by omega
  unfold tp
  conv_lhs => rw [ha_eq, Finset.sum_range_add]
  have hL :
      ∑ x ∈ Finset.range (min a N), ∑ y ∈ Finset.range b, (if x ^^^ y < c then 1 else 0) =
        (∑ x ∈ Finset.range (min a N), ∑ y ∈ Finset.range (min b N),
          if x ^^^ y < min c N then 1 else 0) +
        ∑ x ∈ Finset.range (min a N), ∑ y ∈ Finset.range (b - N),
          if x ^^^ y < c - N then 1 else 0 := by
    conv_lhs =>
      arg 2; ext x; rw [hb_eq, Finset.sum_range_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      have hxN : x < N := lt_of_lt_of_le (Finset.mem_range.mp hx) haL
      have hyN : y < N := lt_of_lt_of_le (Finset.mem_range.mp hy) hbL
      have hxy : x ^^^ y < N := Nat.xor_lt_two_pow hxN hyN
      split_ifs <;> omega
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      have hxN : x < N := lt_of_lt_of_le (Finset.mem_range.mp hx) haL
      have hy_lt : y < b - N := Finset.mem_range.mp hy
      have hyN : y < N := lt_of_lt_of_le hy_lt hbR
      have hxyN : x ^^^ y < N := Nat.xor_lt_two_pow hxN hyN
      have hy' : min b N + y = y ^^^ N := by
        have hmin : min b N = N := by omega
        rw [hmin, add_comm, xor_two_pow_eq_add hyN]
      rw [hy', ← Nat.xor_assoc, xor_two_pow_eq_add hxyN]
      split_ifs <;> omega
  have hR :
      ∑ x ∈ Finset.range (a - N), ∑ y ∈ Finset.range b,
          (if (min a N + x) ^^^ y < c then 1 else 0) =
        (∑ x ∈ Finset.range (a - N), ∑ y ∈ Finset.range (min b N),
          if x ^^^ y < c - N then 1 else 0) +
        ∑ x ∈ Finset.range (a - N), ∑ y ∈ Finset.range (b - N),
          if x ^^^ y < min c N then 1 else 0 := by
    conv_lhs =>
      arg 2; ext x; rw [hb_eq, Finset.sum_range_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      have hx_lt : x < a - N := Finset.mem_range.mp hx
      have hxN : x < N := lt_of_lt_of_le hx_lt haR
      have hyN : y < N := lt_of_lt_of_le (Finset.mem_range.mp hy) hbL
      have hxyN : x ^^^ y < N := Nat.xor_lt_two_pow hxN hyN
      have hx' : min a N + x = x ^^^ N := by
        have hmin : min a N = N := by omega
        rw [hmin, add_comm, xor_two_pow_eq_add hxN]
      rw [hx', Nat.xor_assoc, Nat.xor_comm N y, ← Nat.xor_assoc, xor_two_pow_eq_add hxyN]
      split_ifs <;> omega
    · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      have hx_lt : x < a - N := Finset.mem_range.mp hx
      have hy_lt : y < b - N := Finset.mem_range.mp hy
      have hxN : x < N := lt_of_lt_of_le hx_lt haR
      have hyN : y < N := lt_of_lt_of_le hy_lt hbR
      have hx' : min a N + x = x ^^^ N := by
        have hmin : min a N = N := by omega
        rw [hmin, add_comm, xor_two_pow_eq_add hxN]
      have hy' : min b N + y = y ^^^ N := by
        have hmin : min b N = N := by omega
        rw [hmin, add_comm, xor_two_pow_eq_add hyN]
      rw [hx', hy', Nat.xor_assoc, ← Nat.xor_assoc N y N, Nat.xor_comm N y,
        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hxyN : x ^^^ y < N := Nat.xor_lt_two_pow hxN hyN
      split_ifs <;> omega
  rw [hL, hR]
  ring

private lemma tp_add_pow_add_pow_of_le {k r s c : ℕ} (hr : r ≤ 2 ^ k) (hs : s ≤ 2 ^ k)
    (hc : c ≤ 2 ^ k) :
    tp (2 ^ k + r) (2 ^ k + s) c = 2 ^ k * c + tp r s c := by
  have h := tp_split_pow (k := k) (a := 2 ^ k + r) (b := 2 ^ k + s) (c := c)
    (by omega) (by omega) (by omega)
  have hm1 : min (2 ^ k + r) (2 ^ k) = 2 ^ k := by omega
  have hm2 : min (2 ^ k + s) (2 ^ k) = 2 ^ k := by omega
  have hm3 : min c (2 ^ k) = c := by omega
  have hs1 : 2 ^ k + r - 2 ^ k = r := by omega
  have hs2 : 2 ^ k + s - 2 ^ k = s := by omega
  have hs3 : c - 2 ^ k = 0 := by omega
  rw [hm1, hm2, hm3, hs1, hs2, hs3, tp_zero_right, tp_zero_right,
    tp_eq_mul_right_of_pow_le le_rfl le_rfl hc] at h
  omega

private lemma tp_add_pow_three {k r s t : ℕ} (hr : r ≤ 2 ^ k) (hs : s ≤ 2 ^ k)
    (ht : t ≤ 2 ^ k) :
    tp (2 ^ k + r) (2 ^ k + s) (2 ^ k + t) =
      2 ^ k * 2 ^ k + r * s + s * t + r * t := by
  have h := tp_split_pow (k := k) (a := 2 ^ k + r) (b := 2 ^ k + s) (c := 2 ^ k + t)
    (by omega) (by omega) (by omega)
  have hm1 : min (2 ^ k + r) (2 ^ k) = 2 ^ k := by omega
  have hm2 : min (2 ^ k + s) (2 ^ k) = 2 ^ k := by omega
  have hm3 : min (2 ^ k + t) (2 ^ k) = 2 ^ k := by omega
  have hs1 : 2 ^ k + r - 2 ^ k = r := by omega
  have hs2 : 2 ^ k + s - 2 ^ k = s := by omega
  have hs3 : 2 ^ k + t - 2 ^ k = t := by omega
  rw [hm1, hm2, hm3, hs1, hs2, hs3,
    tp_eq_mul_of_le_pow le_rfl le_rfl le_rfl,
    tp_eq_mul_right_of_pow_le le_rfl hs ht,
    tp_comm_12 r (2 ^ k) t, tp_eq_mul_right_of_pow_le le_rfl hr ht,
    tp_eq_mul_of_le_pow hr hs le_rfl] at h
  omega

private lemma sum_range_xor_eq {k x : ℕ} (hx : x < 2 ^ k) {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ y ∈ Finset.range (2 ^ k), f (x ^^^ y) = ∑ z ∈ Finset.range (2 ^ k), f z := by
  refine Finset.sum_bij (fun y _ => x ^^^ y) ?_ ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_range.mpr (Nat.xor_lt_two_pow hx (Finset.mem_range.mp hy))
  · intro y1 _ y2 _ h
    have := congrArg (fun t => x ^^^ t) h
    simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
  · intro z hz
    refine ⟨x ^^^ z, Finset.mem_range.mpr (Nat.xor_lt_two_pow hx (Finset.mem_range.mp hz)), ?_⟩
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · intro y _
    rfl

private lemma sum_range_split_reflect {N u : ℕ} (hu : u ≤ N) (f : ℕ → ℕ) :
    ∑ y ∈ Finset.range N, f y =
      ∑ y ∈ Finset.range (N - u), f y + ∑ y' ∈ Finset.range u, f (N - 1 - y') := by
  have hN : N = N - u + u := by omega
  conv_lhs => rw [hN, Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => f (N - u + i)) u]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < u := Finset.mem_range.mp hi
  congr 1
  omega

private lemma tp_sub_mid {k a u c : ℕ} (ha : a ≤ 2 ^ k) (hu : u ≤ 2 ^ k) (hc : c ≤ 2 ^ k) :
    (tp a (2 ^ k - u) c : ℤ) = (a : ℤ) * c - (u : ℤ) * c + tp (2 ^ k - a) u c := by
  set N := 2 ^ k
  have htot : tp a N c = a * c := by
    rw [tp_comm_23]
    exact tp_eq_mul_of_le_pow ha hc le_rfl
  have hsplit :
      tp a N c = tp a (N - u) c +
        ∑ x ∈ Finset.range a, ∑ y' ∈ Finset.range u,
          if x ^^^ (N - 1 - y') < c then 1 else 0 := by
    unfold tp
    conv_lhs =>
      arg 2; ext x; rw [sum_range_split_reflect hu]
    rw [Finset.sum_add_distrib]
  have h2 :
      u * c =
        tp (N - a) u c +
          ∑ x ∈ Finset.range a, ∑ y' ∈ Finset.range u,
            if x ^^^ (N - 1 - y') < c then 1 else 0 := by
    have hinner :
        ∀ y' ∈ Finset.range u,
          ∑ x ∈ Finset.range N, (if x ^^^ (N - 1 - y') < c then 1 else 0) = c := fun y' hy' => by
      have hyN : N - 1 - y' < N := by
        have hyu := Finset.mem_range.mp hy'
        omega
      rw [Finset.sum_congr rfl (fun x _ => by rw [Nat.xor_comm])]
      rw [sum_range_xor_eq hyN (fun z => if z < c then (1 : ℕ) else 0)]
      have hcN : 2 ^ k = c + (2 ^ k - c) := by omega
      conv_lhs => rw [hcN, Finset.sum_range_add]
      have h1 : ∑ z ∈ Finset.range c, (if z < c then 1 else 0) = c := by
        have : ∑ z ∈ Finset.range c, (if z < c then 1 else 0) = ∑ _z ∈ Finset.range c, 1 :=
          Finset.sum_congr rfl fun z hz => by simp [Finset.mem_range.mp hz]
        rw [this]
        simp
      have h2' : ∑ z ∈ Finset.range (2 ^ k - c), (if c + z < c then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        simp
      rw [h1, h2', add_zero]
    have hsum_uc :
        ∑ y' ∈ Finset.range u, ∑ x ∈ Finset.range N,
          (if x ^^^ (N - 1 - y') < c then 1 else 0) = u * c := by
      rw [Finset.sum_congr rfl hinner]
      simp [Finset.sum_const]
    have hrefl :
        ∀ y' ∈ Finset.range u,
          ∑ x ∈ Finset.range N, (if x ^^^ (N - 1 - y') < c then 1 else 0) =
            (∑ x ∈ Finset.range a, if x ^^^ (N - 1 - y') < c then 1 else 0) +
            ∑ x' ∈ Finset.range (N - a),
              if (N - 1 - x') ^^^ (N - 1 - y') < c then 1 else 0 := fun y' _ => by
      have := sum_range_split_reflect (N := N) (u := N - a) (by omega)
        (fun x => if x ^^^ (N - 1 - y') < c then 1 else 0)
      have hNa : N - (N - a) = a := by omega
      rwa [hNa] at this
    rw [← hsum_uc, Finset.sum_congr rfl hrefl, Finset.sum_add_distrib]
    have hswap1 :
        ∑ y' ∈ Finset.range u, ∑ x ∈ Finset.range a,
          (if x ^^^ (N - 1 - y') < c then 1 else 0) =
          ∑ x ∈ Finset.range a, ∑ y' ∈ Finset.range u,
            if x ^^^ (N - 1 - y') < c then 1 else 0 := Finset.sum_comm
    have hswap2 :
        ∑ y' ∈ Finset.range u, ∑ x' ∈ Finset.range (N - a),
          (if (N - 1 - x') ^^^ (N - 1 - y') < c then 1 else 0) =
          tp (N - a) u c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' hx' => Finset.sum_congr rfl fun y' hy' => ?_
      have hxN : x' < N := lt_of_lt_of_le (Finset.mem_range.mp hx') (Nat.sub_le N a)
      have hyN : y' < N := lt_of_lt_of_le (Finset.mem_range.mp hy') hu
      rw [xor_reflect_cancel hxN hyN]
    rw [hswap1, hswap2, add_comm]
  omega

private lemma tp_sub_sub_left {k t u c : ℕ} (ht : t ≤ 2 ^ k) (hu : u ≤ 2 ^ k)
    (hc : c ≤ 2 ^ k) :
    (tp (2 ^ k - t) (2 ^ k - u) c : ℤ) =
      ((2 ^ k : ℤ) - t - u) * c + tp t u c := by
  have h := tp_sub_mid (k := k) (a := 2 ^ k - t) (u := u) (c := c) (Nat.sub_le _ _) hu hc
  have hsub : 2 ^ k - (2 ^ k - t) = t := by omega
  rw [hsub] at h
  have hcast : ((2 ^ k - t : ℕ) : ℤ) = (2 ^ k : ℤ) - t := Int.ofNat_sub ht
  rw [hcast] at h
  linarith

private lemma tp_sub_three_le {k t u v : ℕ} (ht : t ≤ 2 ^ k) (hu : u ≤ 2 ^ k)
    (hv : v ≤ 2 ^ k) :
    (tp (2 ^ k - t) (2 ^ k - u) (2 ^ k - v) : ℤ) ≤
      (2 ^ k : ℤ) ^ 2 - ((t : ℤ) + u + v) * 2 ^ k + t * u + u * v + t * v := by
  set N := 2 ^ k
  let α : ℕ → ℤ := fun x => if N - t ≤ x then 1 else 0
  let β : ℕ → ℤ := fun y => if N - u ≤ y then 1 else 0
  let γ : ℕ → ℤ := fun z => if N - v ≤ z then 1 else 0
  have htp :
      (tp (N - t) (N - u) (N - v) : ℤ) =
        ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
          (1 - α x) * (1 - β y) * (1 - γ (x ^^^ y)) := by
    have hsplit_x :
        ∀ f : ℕ → ℤ,
          (∑ x ∈ Finset.range N, (1 - α x) * f x) = ∑ x ∈ Finset.range (N - t), f x := by
      intro f
      have hN : N = N - t + t := by omega
      conv_lhs => rw [hN, Finset.sum_range_add]
      have h1 : ∑ x ∈ Finset.range (N - t), (1 - α x) * f x = ∑ x ∈ Finset.range (N - t), f x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' := Finset.mem_range.mp hx
        have hna : ¬ (N - t ≤ x) := by omega
        dsimp only [α]
        rw [if_neg hna, sub_zero, one_mul]
      have h2 : ∑ x ∈ Finset.range t, (1 - α (N - t + x)) * f (N - t + x) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have ha : N - t ≤ N - t + x := by omega
        dsimp only [α]
        rw [if_pos ha, sub_self, zero_mul]
      rw [h1, h2, add_zero]
    have hsplit_y :
        ∀ g : ℕ → ℤ,
          (∑ y ∈ Finset.range N, (1 - β y) * g y) = ∑ y ∈ Finset.range (N - u), g y := by
      intro g
      have hN : N = N - u + u := by omega
      conv_lhs => rw [hN, Finset.sum_range_add]
      have h1 : ∑ y ∈ Finset.range (N - u), (1 - β y) * g y = ∑ y ∈ Finset.range (N - u), g y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy' := Finset.mem_range.mp hy
        have hnb : ¬ (N - u ≤ y) := by omega
        dsimp only [β]
        rw [if_neg hnb, sub_zero, one_mul]
      have h2 : ∑ y ∈ Finset.range u, (1 - β (N - u + y)) * g (N - u + y) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        have hb : N - u ≤ N - u + y := by omega
        dsimp only [β]
        rw [if_pos hb, sub_self, zero_mul]
      rw [h1, h2, add_zero]
    have hrhs :
        (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
            (1 - α x) * (1 - β y) * (1 - γ (x ^^^ y))) =
          ∑ x ∈ Finset.range (N - t), ∑ y ∈ Finset.range (N - u), (1 - γ (x ^^^ y)) := by
      have hre :
          (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
              (1 - α x) * (1 - β y) * (1 - γ (x ^^^ y))) =
            ∑ x ∈ Finset.range N, (1 - α x) *
              ∑ y ∈ Finset.range N, (1 - β y) * (1 - γ (x ^^^ y)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hre]
      have hinner_y :
          ∀ x : ℕ, (∑ y ∈ Finset.range N, (1 - β y) * (1 - γ (x ^^^ y))) =
            ∑ y ∈ Finset.range (N - u), (1 - γ (x ^^^ y)) := fun x => hsplit_y _
      simp_rw [hinner_y]
      exact hsplit_x (fun x => ∑ y ∈ Finset.range (N - u), (1 - γ (x ^^^ y)))
    rw [hrhs]
    unfold tp
    push_cast
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hlt : x ^^^ y < N - v
    · have hng : ¬ (N - v ≤ x ^^^ y) := by omega
      dsimp only [γ]
      rw [if_pos hlt, if_neg hng, sub_zero]
    · have hg : N - v ≤ x ^^^ y := by omega
      dsimp only [γ]
      rw [if_neg hlt, if_pos hg, sub_self]
  have hle :
      ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
          (1 - α x) * (1 - β y) * (1 - γ (x ^^^ y)) ≤
        ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
          (1 - α x - β y - γ (x ^^^ y) + α x * β y + β y * γ (x ^^^ y) + α x * γ (x ^^^ y)) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have h01 : ∀ p : Prop, ∀ [Decidable p], (0 : ℤ) ≤ (if p then 1 else 0) := fun p _ => by
      split_ifs <;> omega
    have hnonneg : 0 ≤ α x * β y * γ (x ^^^ y) :=
      mul_nonneg (mul_nonneg (h01 _) (h01 _)) (h01 _)
    linarith
  have hsum_α : (∑ x ∈ Finset.range N, α x) = (t : ℤ) := by
    have hN : N = N - t + t := by omega
    rw [hN, Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range (N - t), α x = 0 := Finset.sum_eq_zero fun x hx => by
      have := Finset.mem_range.mp hx
      dsimp only [α]
      rw [if_neg (by omega)]
    have h2 : ∑ x ∈ Finset.range t, α (N - t + x) = (t : ℤ) := by
      have : ∑ x ∈ Finset.range t, α (N - t + x) = ∑ _x ∈ Finset.range t, (1 : ℤ) :=
        Finset.sum_congr rfl fun x _ => by dsimp only [α]; rw [if_pos (by omega)]
      rw [this]
      simp
    rw [h1, h2, zero_add]
  have hsum_β : (∑ y ∈ Finset.range N, β y) = (u : ℤ) := by
    have hN : N = N - u + u := by omega
    rw [hN, Finset.sum_range_add]
    have h1 : ∑ y ∈ Finset.range (N - u), β y = 0 := Finset.sum_eq_zero fun y hy => by
      have := Finset.mem_range.mp hy
      dsimp only [β]
      rw [if_neg (by omega)]
    have h2 : ∑ y ∈ Finset.range u, β (N - u + y) = (u : ℤ) := by
      have : ∑ y ∈ Finset.range u, β (N - u + y) = ∑ _y ∈ Finset.range u, (1 : ℤ) :=
        Finset.sum_congr rfl fun y _ => by dsimp only [β]; rw [if_pos (by omega)]
      rw [this]
      simp
    rw [h1, h2, zero_add]
  have hsum_γ : (∑ z ∈ Finset.range N, γ z) = (v : ℤ) := by
    have hN : N = N - v + v := by omega
    rw [hN, Finset.sum_range_add]
    have h1 : ∑ z ∈ Finset.range (N - v), γ z = 0 := Finset.sum_eq_zero fun z hz => by
      have := Finset.mem_range.mp hz
      dsimp only [γ]
      rw [if_neg (by omega)]
    have h2 : ∑ z ∈ Finset.range v, γ (N - v + z) = (v : ℤ) := by
      have : ∑ z ∈ Finset.range v, γ (N - v + z) = ∑ _z ∈ Finset.range v, (1 : ℤ) :=
        Finset.sum_congr rfl fun z _ => by dsimp only [γ]; rw [if_pos (by omega)]
      rw [this]
      simp
    rw [h1, h2, zero_add]
  have h1 : (∑ _x ∈ Finset.range N, ∑ _y ∈ Finset.range N, (1 : ℤ)) = (N : ℤ) ^ 2 := by
    simp [Finset.sum_const, sq]
  have h2 : (∑ x ∈ Finset.range N, ∑ _y ∈ Finset.range N, α x) = (t : ℤ) * N := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, hsum_α]
    ring
  have h3 : (∑ _x ∈ Finset.range N, ∑ y ∈ Finset.range N, β y) = (N : ℤ) * u := by
    simp [Finset.sum_const, hsum_β]
  have h4 : (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, γ (x ^^^ y)) = (N : ℤ) * v := by
    have hin : ∀ x ∈ Finset.range N, ∑ y ∈ Finset.range N, γ (x ^^^ y) = (v : ℤ) := fun x hx => by
      rw [sum_range_xor_eq (Finset.mem_range.mp hx) γ, hsum_γ]
    rw [Finset.sum_congr rfl hin]
    simp [Finset.sum_const]
  have h5 : (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, α x * β y) = (t : ℤ) * u := by
    simp_rw [← Finset.mul_sum, hsum_β, ← Finset.sum_mul, hsum_α]
  have h6 : (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, β y * γ (x ^^^ y)) = (u : ℤ) * v := by
    rw [Finset.sum_comm]
    have hin : ∀ y ∈ Finset.range N, ∑ x ∈ Finset.range N, β y * γ (x ^^^ y) = β y * (v : ℤ) :=
      fun y hy => by
        rw [← Finset.mul_sum, Finset.sum_congr rfl (fun x _ => by rw [Nat.xor_comm]),
          sum_range_xor_eq (Finset.mem_range.mp hy) γ, hsum_γ]
    rw [Finset.sum_congr rfl hin, ← Finset.sum_mul, hsum_β]
  have h7 : (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, α x * γ (x ^^^ y)) = (t : ℤ) * v := by
    have hin : ∀ x ∈ Finset.range N, ∑ y ∈ Finset.range N, α x * γ (x ^^^ y) = α x * (v : ℤ) :=
      fun x hx => by
        rw [← Finset.mul_sum, sum_range_xor_eq (Finset.mem_range.mp hx) γ, hsum_γ]
    rw [Finset.sum_congr rfl hin, ← Finset.sum_mul, hsum_α]
  rw [htp]
  refine hle.trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4, h5, h6, h7]
  dsimp only [N]
  push_cast
  ring

private lemma tp_sub_right_pigeonhole {k x y z0 z1 : ℕ} (hx : x ≤ 2 ^ k) (hy : y ≤ 2 ^ k)
    (hz : z0 + z1 ≤ 2 ^ k) :
    (z1 : ℤ) * ((x : ℤ) + y - 2 ^ k) ≤ (tp x y (z0 + z1) : ℤ) - tp x y z0 := by
  set N := 2 ^ k
  have hdiff :
      tp x y (z0 + z1) =
        tp x y z0 + ∑ i ∈ Finset.range z1, ((Finset.range x).filter fun u => u ^^^ (z0 + i) < y).card := by
    rw [tp_eq_sum_right, tp_eq_sum_right, Finset.sum_range_add]
  have hstep :
      ∀ i ∈ Finset.range z1,
        (x : ℤ) + y - N ≤ (((Finset.range x).filter fun u => u ^^^ (z0 + i) < y).card : ℤ) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hzN : z0 + i < N := by omega
    let S1 := Finset.range x
    let S2 := (Finset.range N).filter fun u => u ^^^ (z0 + i) < y
    have hS1 : S1.card = x := Finset.card_range x
    have hS2 : (S2.card : ℤ) = (y : ℤ) := by
      have hcard2 : (S2.card : ℤ) = ∑ u ∈ Finset.range N, if u ^^^ (z0 + i) < y then (1 : ℤ) else 0 := by
        dsimp only [S2]
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [hcard2, Finset.sum_congr rfl (fun u _ => by rw [Nat.xor_comm])]
      have hxor_eq := sum_range_xor_eq hzN (fun v => if v < y then (1 : ℤ) else 0)
      change (∑ u ∈ Finset.range (2 ^ k), if (z0 + i) ^^^ u < y then (1 : ℤ) else 0) = _
      rw [hxor_eq]
      have hyN : 2 ^ k = y + (2 ^ k - y) := by omega
      conv_lhs => rw [hyN, Finset.sum_range_add]
      have ha1 : ∑ v ∈ Finset.range y, (if v < y then (1 : ℤ) else 0) = (y : ℤ) := by
        have : ∑ v ∈ Finset.range y, (if v < y then (1 : ℤ) else 0) = ∑ _v ∈ Finset.range y, (1 : ℤ) :=
          Finset.sum_congr rfl fun v hv => by simp [Finset.mem_range.mp hv]
        rw [this]
        simp
      have ha2 : ∑ v ∈ Finset.range (2 ^ k - y), (if y + v < y then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun v _ => by simp
      rw [ha1, ha2, add_zero]
    have hU : S1 ∪ S2 ⊆ Finset.range N := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hu1) hx)
      · exact (Finset.mem_filter.mp hu2).1
    have hUcard : (S1 ∪ S2).card ≤ N := (Finset.card_le_card hU).trans_eq (Finset.card_range N)
    have hI : S1 ∩ S2 = (Finset.range x).filter fun u => u ^^^ (z0 + i) < y := by
      ext u
      simp only [S1, S2, Finset.mem_inter, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨hux, ⟨_, huy⟩⟩
        exact ⟨hux, huy⟩
      · rintro ⟨hux, huy⟩
        exact ⟨hux, ⟨lt_of_lt_of_le hux hx, huy⟩⟩
    have hiu := Finset.card_inter_add_card_union S1 S2
    rw [hS1, hI] at hiu
    omega
  rw [hdiff]
  push_cast
  have hsum :
      (z1 : ℤ) * ((x : ℤ) + y - 2 ^ k) ≤
        ∑ i ∈ Finset.range z1, (((Finset.range x).filter fun u => u ^^^ (z0 + i) < y).card : ℤ) := by
    calc
      (z1 : ℤ) * ((x : ℤ) + y - 2 ^ k) = ∑ _i ∈ Finset.range z1, ((x : ℤ) + y - 2 ^ k) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range z1, (((Finset.range x).filter fun u => u ^^^ (z0 + i) < y).card : ℤ) := by
        dsimp only [N] at hstep
        exact Finset.sum_le_sum hstep
  linarith

private lemma bool_compress (px0 px1 py0 py1 pz0 pz1 : Bool) :
    (if px0 && py0 && pz0 then 1 else 0) +
      (if px0 && py1 && pz1 then 1 else 0) +
      (if px1 && py0 && pz1 then 1 else 0) +
      (if px1 && py1 && pz0 then 1 else 0) ≤
    (if (px0 || px1) && (py0 || py1) && (pz0 || pz1) then 1 else 0) +
      (if (px0 || px1) && (py0 && py1) && (pz0 && pz1) then 1 else 0) +
      (if (px0 && px1) && (py0 || py1) && (pz0 && pz1) then 1 else 0) +
      (if (px0 && px1) && (py0 && py1) && (pz0 || pz1) then 1 else 0) := by
  revert px0 px1 py0 py1 pz0 pz1
  decide

private lemma tp_sum_eq_restrict (M a b c : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    tp a b c =
      ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range M,
        if decide (x < a) && decide (y < b) && decide (x ^^^ y < c) then 1 else 0 := by
  unfold tp
  have ha' : M = a + (M - a) := by omega
  have hb' : ∀ x : ℕ,
      (∑ y ∈ Finset.range M, if decide (x < a) && decide (y < b) && decide (x ^^^ y < c) then 1 else 0) =
        if x < a then ∑ y ∈ Finset.range b, (if x ^^^ y < c then 1 else 0) else 0 := fun x => by
    by_cases hxa : x < a
    · have hb_eq : M = b + (M - b) := by omega
      conv_lhs => rw [hb_eq, Finset.sum_range_add]
      have h1 :
          ∑ y ∈ Finset.range b,
            (if decide (x < a) && decide (y < b) && decide (x ^^^ y < c) then 1 else 0) =
            ∑ y ∈ Finset.range b, (if x ^^^ y < c then 1 else 0) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        simp [hxa, Finset.mem_range.mp hy]
      have h2 :
          ∑ y ∈ Finset.range (M - b),
            (if decide (x < a) && decide (b + y < b) && decide (x ^^^ (b + y) < c) then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun y _ => by simp
      rw [h1, h2, add_zero, if_pos hxa]
    · rw [if_neg hxa]
      refine Finset.sum_eq_zero fun y _ => by simp [hxa]
  simp_rw [hb']
  conv_rhs => rw [ha', Finset.sum_range_add]
  have h1 :
      ∑ x ∈ Finset.range a, (if x < a then ∑ y ∈ Finset.range b, (if x ^^^ y < c then 1 else 0) else 0) =
        ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, (if x ^^^ y < c then 1 else 0) :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.mem_range.mp hx]
  have h2 :
      ∑ x ∈ Finset.range (M - a),
        (if a + x < a then ∑ y ∈ Finset.range b, (if (a + x) ^^^ y < c then 1 else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h1, h2, add_zero]

private lemma tp_four_compress (a0 a1 b0 b1 c0 c1 : ℕ) :
    tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
      tp (max a0 a1) (max b0 b1) (max c0 c1) +
        tp (max a0 a1) (min b0 b1) (min c0 c1) +
        tp (min a0 a1) (max b0 b1) (min c0 c1) +
        tp (min a0 a1) (min b0 b1) (max c0 c1) := by
  set M := max (max a0 a1) (max b0 b1)
  have hM : a0 ≤ M ∧ a1 ≤ M ∧ b0 ≤ M ∧ b1 ≤ M ∧
      max a0 a1 ≤ M ∧ min a0 a1 ≤ M ∧ max b0 b1 ≤ M ∧ min b0 b1 ≤ M := by omega
  rw [tp_sum_eq_restrict M a0 b0 c0 hM.1 hM.2.2.1,
      tp_sum_eq_restrict M a0 b1 c1 hM.1 hM.2.2.2.1,
      tp_sum_eq_restrict M a1 b0 c1 hM.2.1 hM.2.2.1,
      tp_sum_eq_restrict M a1 b1 c0 hM.2.1 hM.2.2.2.1,
      tp_sum_eq_restrict M (max a0 a1) (max b0 b1) (max c0 c1) hM.2.2.2.2.1 hM.2.2.2.2.2.2.1,
      tp_sum_eq_restrict M (max a0 a1) (min b0 b1) (min c0 c1) hM.2.2.2.2.1 hM.2.2.2.2.2.2.2,
      tp_sum_eq_restrict M (min a0 a1) (max b0 b1) (min c0 c1) hM.2.2.2.2.2.1 hM.2.2.2.2.2.2.1,
      tp_sum_eq_restrict M (min a0 a1) (min b0 b1) (max c0 c1) hM.2.2.2.2.2.1 hM.2.2.2.2.2.2.2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hmax : ∀ u v w : ℕ, decide (u < max v w) = (decide (u < v) || decide (u < w)) := fun u v w => by
    by_cases h1 : u < v <;> by_cases h2 : u < w <;> simp [h1, h2, lt_sup_iff]
  have hmin : ∀ u v w : ℕ, decide (u < min v w) = (decide (u < v) && decide (u < w)) := fun u v w => by
    by_cases h1 : u < v <;> by_cases h2 : u < w <;> simp [h1, h2, lt_inf_iff]
  rw [hmax x a0 a1, hmin x a0 a1, hmax y b0 b1, hmin y b0 b1, hmax (x ^^^ y) c0 c1, hmin (x ^^^ y) c0 c1]
  exact bool_compress _ _ _ _ _ _

private lemma tp_four_symm_12 {a0 a1 b0 b1 c0 c1 : ℕ} :
    (tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤ tp (a0 + a1) (b0 + b1) (c0 + c1)) ↔
      (tp b0 a0 c0 + tp b0 a1 c1 + tp b1 a0 c1 + tp b1 a1 c0 ≤ tp (b0 + b1) (a0 + a1) (c0 + c1)) := by
  rw [tp_comm_12 b0 a0 c0, tp_comm_12 b0 a1 c1, tp_comm_12 b1 a0 c1, tp_comm_12 b1 a1 c0,
    tp_comm_12 (b0 + b1) (a0 + a1) (c0 + c1)]
  omega

private lemma tp_four_symm_23 {a0 a1 b0 b1 c0 c1 : ℕ} :
    (tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤ tp (a0 + a1) (b0 + b1) (c0 + c1)) ↔
      (tp a0 c0 b0 + tp a0 c1 b1 + tp a1 c0 b1 + tp a1 c1 b0 ≤ tp (a0 + a1) (c0 + c1) (b0 + b1)) := by
  rw [tp_comm_23 a0 c0 b0, tp_comm_23 a0 c1 b1, tp_comm_23 a1 c0 b1, tp_comm_23 a1 c1 b0,
    tp_comm_23 (a0 + a1) (c0 + c1) (b0 + b1)]
  omega

private def TpFourAt (k : ℕ) : Prop :=
  ∀ a0 a1 b0 b1 c0 c1 : ℕ,
    a0 + a1 ≤ 2 ^ k → b0 + b1 ≤ 2 ^ k → c0 + c1 ≤ 2 ^ k →
      tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
        tp (a0 + a1) (b0 + b1) (c0 + c1)

private lemma tp_four_case21 {k a0 a1 b0 b1 c0 c1 : ℕ} (ih : TpFourAt k)
    (ha0 : 2 ^ k < a0) (hb0 : 2 ^ k < b0) (ha : a0 + a1 ≤ 2 * 2 ^ k)
    (hb : b0 + b1 ≤ 2 * 2 ^ k) (hc : c0 + c1 ≤ 2 ^ k) :
    tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
      tp (a0 + a1) (b0 + b1) (c0 + c1) := by
  set N := 2 ^ k
  set r0 := a0 - N
  set s0 := b0 - N
  have ha0_eq : a0 = N + r0 := by omega
  have hb0_eq : b0 = N + s0 := by omega
  have hr0 : r0 ≤ N := by omega
  have hs0 : s0 ≤ N := by omega
  have ha1 : a1 ≤ N := by omega
  have hb1 : b1 ≤ N := by omega
  have hc0 : c0 ≤ N := by omega
  have hc1 : c1 ≤ N := by omega
  have h1 : tp a0 b0 c0 = N * c0 + tp r0 s0 c0 := by
    rw [ha0_eq, hb0_eq]
    exact tp_add_pow_add_pow_of_le hr0 hs0 hc0
  have h2 : tp a0 b1 c1 = b1 * c1 := tp_eq_mul_right_of_pow_le (le_of_lt ha0) hb1 hc1
  have h3 : tp a1 b0 c1 = a1 * c1 := by
    rw [tp_comm_12]
    exact tp_eq_mul_right_of_pow_le (le_of_lt hb0) ha1 hc1
  have hrhs : tp (a0 + a1) (b0 + b1) (c0 + c1) = N * (c0 + c1) + tp (r0 + a1) (s0 + b1) (c0 + c1) := by
    have hsum1 : a0 + a1 = N + (r0 + a1) := by omega
    have hsum2 : b0 + b1 = N + (s0 + b1) := by omega
    rw [hsum1, hsum2]
    exact tp_add_pow_add_pow_of_le (by omega) (by omega) hc
  have hih := ih r0 a1 s0 b1 c0 0 (by omega) (by omega) hc0
  rw [tp_zero_right, tp_zero_right, add_zero] at hih
  have hpig := tp_sub_right_pigeonhole (k := k) (x := r0 + a1) (y := s0 + b1) (z0 := c0) (z1 := c1)
    (by omega) (by omega) hc
  zify
  rw [h1, h2, h3, hrhs]
  dsimp only [N] at *
  push_cast at *
  have hihZ : (tp r0 s0 c0 : ℤ) + tp a1 b1 c0 ≤ tp (r0 + a1) (s0 + b1) c0 := by exact_mod_cast hih
  have hnn : (0 : ℤ) ≤ (c1 : ℤ) * ((r0 : ℤ) + s0) :=
    mul_nonneg (Int.natCast_nonneg c1) (by omega)
  have hexp :
      (2 ^ k : ℤ) * c0 + (b1 : ℤ) * c1 + a1 * c1 + (c1 : ℤ) * (r0 + s0) =
        (2 ^ k : ℤ) * (c0 + c1) + (c1 : ℤ) * ((r0 : ℤ) + a1 + (s0 + b1) - 2 ^ k) := by
    ring
  linarith [hihZ, hpig, hnn, hexp]

private lemma tp_four_case22 {k a0 a1 b0 b1 c0 c1 : ℕ} (ih : TpFourAt k)
    (ha0 : 2 ^ k < a0) (hb0 : b0 ≤ 2 ^ k) (hb1 : b1 ≤ 2 ^ k)
    (hbn : 2 ^ k < b0 + b1) (ha : a0 + a1 ≤ 2 * 2 ^ k) (hc : c0 + c1 ≤ 2 ^ k) :
    tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
      tp (a0 + a1) (b0 + b1) (c0 + c1) := by
  set N := 2 ^ k
  set r0 := a0 - N
  have ha0_eq : a0 = N + r0 := by omega
  have ha1 : a1 ≤ N := by omega
  have hc0 : c0 ≤ N := by omega
  have hc1 : c1 ≤ N := by omega
  set s := b0 + b1 - N
  have hs : s ≤ N := by omega
  have h1 : tp a0 b0 c0 = b0 * c0 := tp_eq_mul_right_of_pow_le (le_of_lt ha0) hb0 hc0
  have h2 : tp a0 b1 c1 = b1 * c1 := tp_eq_mul_right_of_pow_le (le_of_lt ha0) hb1 hc1
  have hrhs : tp (a0 + a1) (b0 + b1) (c0 + c1) = N * (c0 + c1) + tp (r0 + a1) s (c0 + c1) := by
    have hsum1 : a0 + a1 = N + (r0 + a1) := by omega
    have hsum2 : b0 + b1 = N + s := by omega
    rw [hsum1, hsum2]
    exact tp_add_pow_add_pow_of_le (by omega) hs hc
  have hmono : tp a1 s (c0 + c1) ≤ tp (r0 + a1) s (c0 + c1) :=
    tp_mono (by omega) le_rfl le_rfl
  set u0 := N - b0
  set u1 := N - b1
  have hb0_eq : b0 = N - u0 := by omega
  have hb1_eq : b1 = N - u1 := by omega
  have hs_eq : s = N - (u0 + u1) := by omega
  have hu01 : u0 + u1 ≤ N := by omega
  have hsub1 := tp_sub_mid (k := k) (a := a1) (u := u0) (c := c1) ha1 (Nat.sub_le _ _) hc1
  have hsub2 := tp_sub_mid (k := k) (a := a1) (u := u1) (c := c0) ha1 (Nat.sub_le _ _) hc0
  have hsub3 := tp_sub_mid (k := k) (a := a1) (u := u0 + u1) (c := c0 + c1) ha1 hu01 hc
  rw [← hb0_eq] at hsub1
  rw [← hb1_eq] at hsub2
  rw [← hs_eq] at hsub3
  have hih := ih 0 (N - a1) u0 u1 c0 c1 (by omega) hu01 hc
  rw [tp_zero_left, tp_zero_left, zero_add, zero_add, zero_add] at hih
  have hu0Z : (b0 : ℤ) = (N : ℤ) - u0 := by omega
  have hu1Z : (b1 : ℤ) = (N : ℤ) - u1 := by omega
  have hb0c0 : (b0 : ℤ) * c0 = (N : ℤ) * c0 - u0 * c0 := by rw [hu0Z]; ring
  have hb1c1 : (b1 : ℤ) * c1 = (N : ℤ) * c1 - u1 * c1 := by rw [hu1Z]; ring
  zify
  rw [h1, h2, hrhs]
  dsimp only [N] at *
  push_cast at *
  have hmonoZ : (tp a1 s (c0 + c1) : ℤ) ≤ tp (r0 + a1) s (c0 + c1) := by exact_mod_cast hmono
  have hihZ : (tp (2 ^ k - a1) u0 c1 : ℤ) + tp (2 ^ k - a1) u1 c0 ≤
      tp (2 ^ k - a1) (u0 + u1) (c0 + c1) := by
    exact_mod_cast hih
  have hlin :
      ((2 ^ k : ℤ) * c0 - u0 * c0) + ((2 ^ k : ℤ) * c1 - u1 * c1) +
          ((a1 : ℤ) * c1 - u0 * c1) + ((a1 : ℤ) * c0 - u1 * c0) =
        (2 ^ k : ℤ) * (c0 + c1) + ((a1 : ℤ) * (c0 + c1) - ((u0 : ℤ) + u1) * (c0 + c1)) := by
    ring
  linarith [hsub1, hsub2, hsub3, hmonoZ, hihZ, hb0c0, hb1c1, hlin]

private lemma tp_four_case23 {k a0 a1 b0 b1 c0 c1 : ℕ} (ih : TpFourAt k)
    (ha0 : a0 ≤ 2 ^ k) (ha1 : a1 ≤ 2 ^ k) (hb0 : b0 ≤ 2 ^ k) (hb1 : b1 ≤ 2 ^ k)
    (han : 2 ^ k < a0 + a1) (hbn : 2 ^ k < b0 + b1) (hc : c0 + c1 ≤ 2 ^ k) :
    tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
      tp (a0 + a1) (b0 + b1) (c0 + c1) := by
  set N := 2 ^ k
  set r := a0 + a1 - N
  set s := b0 + b1 - N
  set t0 := N - a0
  set t1 := N - a1
  set u0 := N - b0
  set u1 := N - b1
  have ht01 : t0 + t1 ≤ N := by omega
  have hu01 : u0 + u1 ≤ N := by omega
  have hr_eq : N - (t0 + t1) = r := by omega
  have hs_eq : N - (u0 + u1) = s := by omega
  have h1 := tp_sub_sub_left (k := k) (t := t0) (u := u0) (c := c0) (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega)
  have h2 := tp_sub_sub_left (k := k) (t := t0) (u := u1) (c := c1) (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega)
  have h3 := tp_sub_sub_left (k := k) (t := t1) (u := u0) (c := c1) (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega)
  have h4 := tp_sub_sub_left (k := k) (t := t1) (u := u1) (c := c0) (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega)
  have ha0_eq : N - t0 = a0 := by omega
  have ha1_eq : N - t1 = a1 := by omega
  have hb0_eq : N - u0 = b0 := by omega
  have hb1_eq : N - u1 = b1 := by omega
  rw [ha0_eq, hb0_eq] at h1
  rw [ha0_eq, hb1_eq] at h2
  rw [ha1_eq, hb0_eq] at h3
  rw [ha1_eq, hb1_eq] at h4
  have hrhs : tp (a0 + a1) (b0 + b1) (c0 + c1) = N * (c0 + c1) + tp r s (c0 + c1) := by
    have hsum1 : a0 + a1 = N + r := by omega
    have hsum2 : b0 + b1 = N + s := by omega
    rw [hsum1, hsum2]
    exact tp_add_pow_add_pow_of_le (by omega) (by omega) hc
  have hih := ih t0 t1 u0 u1 c0 c1 ht01 hu01 hc
  have h5' := tp_sub_sub_left (k := k) (t := t0 + t1) (u := u0 + u1) (c := c0 + c1) ht01 hu01 hc
  rw [hr_eq, hs_eq] at h5'
  zify
  rw [hrhs]
  dsimp only [N] at *
  push_cast at *
  have hihZ : (tp t0 u0 c0 : ℤ) + tp t0 u1 c1 + tp t1 u0 c1 + tp t1 u1 c0 ≤
      tp (t0 + t1) (u0 + u1) (c0 + c1) := by exact_mod_cast hih
  have hlin :
      ((2 ^ k : ℤ) - t0 - u0) * c0 + ((2 ^ k : ℤ) - t0 - u1) * c1 +
          ((2 ^ k : ℤ) - t1 - u0) * c1 + ((2 ^ k : ℤ) - t1 - u1) * c0 =
        (2 ^ k : ℤ) * (c0 + c1) + ((2 ^ k : ℤ) - ((t0 : ℤ) + t1) - (u0 + u1)) * (c0 + c1) := by
    ring
  linarith [h1, h2, h3, h4, h5', hihZ, hlin]

private lemma tp_four_case33 {k a0 a1 b0 b1 c0 c1 : ℕ}
    (ha0 : 2 ^ k < a0) (hb0 : 2 ^ k < b0) (hc0 : 2 ^ k < c0)
    (ha : a0 + a1 ≤ 2 * 2 ^ k) (hb : b0 + b1 ≤ 2 * 2 ^ k) (hc : c0 + c1 ≤ 2 * 2 ^ k) :
    tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
      tp (a0 + a1) (b0 + b1) (c0 + c1) := by
  set N := 2 ^ k
  set r0 := a0 - N
  set s0 := b0 - N
  set t0 := c0 - N
  have h000 : tp a0 b0 c0 = N * N + r0 * s0 + s0 * t0 + r0 * t0 := by
    have ha0_eq : a0 = N + r0 := by omega
    have hb0_eq : b0 = N + s0 := by omega
    have hc0_eq : c0 = N + t0 := by omega
    rw [ha0_eq, hb0_eq, hc0_eq]
    exact tp_add_pow_three (by omega) (by omega) (by omega)
  have h011 : tp a0 b1 c1 = b1 * c1 :=
    tp_eq_mul_right_of_pow_le (le_of_lt ha0) (by omega) (by omega)
  have h101 : tp a1 b0 c1 = a1 * c1 := by
    rw [tp_comm_12]
    exact tp_eq_mul_right_of_pow_le (le_of_lt hb0) (by omega) (by omega)
  have h110 : tp a1 b1 c0 = a1 * b1 :=
    tp_eq_mul_of_le_pow (by omega) (by omega) (le_of_lt hc0)
  have hrhs : tp (a0 + a1) (b0 + b1) (c0 + c1) =
      N * N + (r0 + a1) * (s0 + b1) + (s0 + b1) * (t0 + c1) + (r0 + a1) * (t0 + c1) := by
    have hsum1 : a0 + a1 = N + (r0 + a1) := by omega
    have hsum2 : b0 + b1 = N + (s0 + b1) := by omega
    have hsum3 : c0 + c1 = N + (t0 + c1) := by omega
    rw [hsum1, hsum2, hsum3]
    exact tp_add_pow_three (by omega) (by omega) (by omega)
  rw [h000, h011, h101, h110, hrhs]
  nlinarith

private lemma tp_four_case32 {k a0 a1 b0 b1 c0 c1 : ℕ} (ih : TpFourAt k)
    (ha0 : 2 ^ k < a0) (hb0 : 2 ^ k < b0) (hc0 : c0 ≤ 2 ^ k) (hc1 : c1 ≤ 2 ^ k)
    (ha : a0 + a1 ≤ 2 * 2 ^ k) (hb : b0 + b1 ≤ 2 * 2 ^ k) (hcn : 2 ^ k < c0 + c1) :
    tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
      tp (a0 + a1) (b0 + b1) (c0 + c1) := by
  set N := 2 ^ k
  set r0 := a0 - N
  set s0 := b0 - N
  set r := r0 + a1
  set s := s0 + b1
  set t := c0 + c1 - N
  have hr : r ≤ N := by omega
  have hs : s ≤ N := by omega
  have ht : t ≤ N := by omega
  have h1 : tp a0 b0 c0 = N * c0 + tp r0 s0 c0 := by
    have ha0_eq : a0 = N + r0 := by omega
    have hb0_eq : b0 = N + s0 := by omega
    rw [ha0_eq, hb0_eq]
    exact tp_add_pow_add_pow_of_le (by omega) (by omega) hc0
  have h2 : tp a0 b1 c1 = b1 * c1 := tp_eq_mul_right_of_pow_le (le_of_lt ha0) (by omega) hc1
  have h3 : tp a1 b0 c1 = a1 * c1 := by
    rw [tp_comm_12]
    exact tp_eq_mul_right_of_pow_le (le_of_lt hb0) (by omega) hc1
  have hrhs : tp (a0 + a1) (b0 + b1) (c0 + c1) = N * N + r * s + s * t + r * t := by
    have hsum1 : a0 + a1 = N + r := by omega
    have hsum2 : b0 + b1 = N + s := by omega
    have hsum3 : c0 + c1 = N + t := by omega
    rw [hsum1, hsum2, hsum3]
    exact tp_add_pow_three hr hs ht
  have hih := ih r0 a1 s0 b1 c0 0 hr hs hc0
  rw [tp_zero_right, tp_zero_right, add_zero] at hih
  have hpig := tp_sub_right_pigeonhole (k := k) (x := r) (y := s) (z0 := c0) (z1 := N - c0)
    hr hs (by omega)
  have hcmul : tp r s (c0 + (N - c0)) = r * s := by
    have hN : c0 + (N - c0) = N := by omega
    rw [hN]
    exact tp_eq_mul_of_le_pow hr hs le_rfl
  rw [hcmul] at hpig
  zify
  rw [h1, h2, h3, hrhs]
  have hN_c0 : ((N - c0 : ℕ) : ℤ) = (N : ℤ) - c0 := Int.ofNat_sub hc0
  rw [hN_c0] at hpig
  dsimp only [N] at *
  push_cast at *
  have hihZ : (tp r0 s0 c0 : ℤ) + tp a1 b1 c0 ≤ tp r s c0 := by exact_mod_cast hih
  have hr_eq : (r : ℤ) = r0 + a1 := by omega
  have hs_eq : (s : ℤ) = s0 + b1 := by omega
  have hct : (2 ^ k : ℤ) - c0 = c1 - t := by omega
  have hnn1 : (0 : ℤ) ≤ ((2 ^ k : ℤ) - c0) * (r0 + s0) :=
    mul_nonneg (by omega) (by omega)
  have hnn2 : (0 : ℤ) ≤ (t : ℤ) * (r0 + s0) :=
    mul_nonneg (Int.natCast_nonneg t) (by omega)
  have halg :
      (2 ^ k : ℤ) * 2 ^ k + r * s + s * t + r * t -
          ((2 ^ k : ℤ) * c0 + a1 * c1 + b1 * c1 +
            (r * s - ((2 ^ k : ℤ) - c0) * (r + s - 2 ^ k))) =
        ((2 ^ k : ℤ) - c0) * (r0 + s0) + t * (r0 + s0) := by
    rw [hr_eq, hs_eq]
    have hc0_eq : (c0 : ℤ) = 2 ^ k - (c1 - t) := by omega
    rw [hc0_eq]
    ring
  linarith [hihZ, hpig, hnn1, hnn2, halg]

private lemma tp_four_case31 {k a0 a1 b0 b1 c0 c1 : ℕ}
    (ha0 : 2 ^ k < a0) (hb0 : b0 ≤ 2 ^ k) (hb1 : b1 ≤ 2 ^ k) (hc0 : c0 ≤ 2 ^ k) (hc1 : c1 ≤ 2 ^ k)
    (ha : a0 + a1 ≤ 2 * 2 ^ k) (hbn : 2 ^ k < b0 + b1) (hcn : 2 ^ k < c0 + c1) :
    tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
      tp (a0 + a1) (b0 + b1) (c0 + c1) := by
  set N := 2 ^ k
  set r0 := a0 - N
  set r := r0 + a1
  set s := b0 + b1 - N
  set t := c0 + c1 - N
  have hr : r ≤ N := by omega
  have hs : s ≤ N := by omega
  have ht : t ≤ N := by omega
  have ha1 : a1 ≤ N := by omega
  have h1 : tp a0 b0 c0 = b0 * c0 := tp_eq_mul_right_of_pow_le (le_of_lt ha0) hb0 hc0
  have h2 : tp a0 b1 c1 = b1 * c1 := tp_eq_mul_right_of_pow_le (le_of_lt ha0) hb1 hc1
  have hrhs : tp (a0 + a1) (b0 + b1) (c0 + c1) = N * N + r * s + s * t + r * t := by
    have hsum1 : a0 + a1 = N + r := by omega
    have hsum2 : b0 + b1 = N + s := by omega
    have hsum3 : c0 + c1 = N + t := by omega
    rw [hsum1, hsum2, hsum3]
    exact tp_add_pow_three hr hs ht
  have hp1 := tp_sub_right_pigeonhole (k := k) (x := b0) (y := c1) (z0 := a1) (z1 := N - a1)
    hb0 hc1 (by omega)
  have hp2 := tp_sub_right_pigeonhole (k := k) (x := b1) (y := c0) (z0 := a1) (z1 := N - a1)
    hb1 hc0 (by omega)
  have hm1 : tp b0 c1 (a1 + (N - a1)) = b0 * c1 := by
    have hN : a1 + (N - a1) = N := by omega
    rw [hN]
    exact tp_eq_mul_of_le_pow hb0 hc1 le_rfl
  have hm2 : tp b1 c0 (a1 + (N - a1)) = b1 * c0 := by
    have hN : a1 + (N - a1) = N := by omega
    rw [hN]
    exact tp_eq_mul_of_le_pow hb1 hc0 le_rfl
  have hsw1 : tp b0 c1 a1 = tp a1 b0 c1 := by rw [tp_comm_23, tp_comm_12]
  have hsw2 : tp b1 c0 a1 = tp a1 b1 c0 := by rw [tp_comm_23, tp_comm_12]
  rw [hm1, hsw1] at hp1
  rw [hm2, hsw2] at hp2
  have hN_a1 : ((N - a1 : ℕ) : ℤ) = (N : ℤ) - a1 := Int.ofNat_sub ha1
  rw [hN_a1] at hp1 hp2
  zify
  rw [h1, h2, hrhs]
  dsimp only [N] at *
  push_cast at *
  have hst : (b0 : ℤ) + b1 = 2 ^ k + s := by omega
  have hct : (c0 : ℤ) + c1 = 2 ^ k + t := by omega
  have hnn : (0 : ℤ) ≤ ((r : ℤ) - a1) * (s + t) :=
    mul_nonneg (by omega) (by omega)
  have halg :
      (2 ^ k : ℤ) * 2 ^ k + r * s + s * t + r * t -
          (b0 * c0 + b1 * c1 + (b0 * c1 - ((2 ^ k : ℤ) - a1) * (b0 + c1 - 2 ^ k)) +
            (b1 * c0 - ((2 ^ k : ℤ) - a1) * (b1 + c0 - 2 ^ k))) =
        ((r : ℤ) - a1) * (s + t) := by
    have hb0_eq : (b0 : ℤ) = 2 ^ k + s - b1 := by omega
    have hc0_eq : (c0 : ℤ) = 2 ^ k + t - c1 := by omega
    rw [hb0_eq, hc0_eq]
    ring
  linarith [hp1, hp2, hnn, halg]

private lemma tp_four_case30 {k a0 a1 b0 b1 c0 c1 : ℕ}
    (ha0 : a0 ≤ 2 ^ k) (ha1 : a1 ≤ 2 ^ k) (hb0 : b0 ≤ 2 ^ k) (hb1 : b1 ≤ 2 ^ k)
    (hc0 : c0 ≤ 2 ^ k) (hc1 : c1 ≤ 2 ^ k)
    (han : 2 ^ k < a0 + a1) (hbn : 2 ^ k < b0 + b1) (hcn : 2 ^ k < c0 + c1) :
    tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
      tp (a0 + a1) (b0 + b1) (c0 + c1) := by
  set N := 2 ^ k
  set t0 := N - a0
  set t1 := N - a1
  set u0 := N - b0
  set u1 := N - b1
  set v0 := N - c0
  set v1 := N - c1
  set r := a0 + a1 - N
  set s := b0 + b1 - N
  set t := c0 + c1 - N
  have hrhs : tp (a0 + a1) (b0 + b1) (c0 + c1) = N * N + r * s + s * t + r * t := by
    have hsum1 : a0 + a1 = N + r := by omega
    have hsum2 : b0 + b1 = N + s := by omega
    have hsum3 : c0 + c1 = N + t := by omega
    rw [hsum1, hsum2, hsum3]
    exact tp_add_pow_three (by omega) (by omega) (by omega)
  have h000 := tp_sub_three_le (k := k) (t := t0) (u := u0) (v := v0)
    (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h011 := tp_sub_three_le (k := k) (t := t0) (u := u1) (v := v1)
    (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h101 := tp_sub_three_le (k := k) (t := t1) (u := u0) (v := v1)
    (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h110 := tp_sub_three_le (k := k) (t := t1) (u := u1) (v := v0)
    (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.sub_le _ _)
  have ha0_eq : N - t0 = a0 := by omega
  have ha1_eq : N - t1 = a1 := by omega
  have hb0_eq : N - u0 = b0 := by omega
  have hb1_eq : N - u1 = b1 := by omega
  have hc0_eq : N - v0 = c0 := by omega
  have hc1_eq : N - v1 = c1 := by omega
  rw [ha0_eq, hb0_eq, hc0_eq] at h000
  rw [ha0_eq, hb1_eq, hc1_eq] at h011
  rw [ha1_eq, hb0_eq, hc1_eq] at h101
  rw [ha1_eq, hb1_eq, hc0_eq] at h110
  have hr_eq : (r : ℤ) = (N : ℤ) - (t0 + t1) := by omega
  have hs_eq : (s : ℤ) = (N : ℤ) - (u0 + u1) := by omega
  have ht_eq : (t : ℤ) = (N : ℤ) - (v0 + v1) := by omega
  zify
  rw [hrhs]
  dsimp only [N] at *
  push_cast at *
  have halg :
      ((2 ^ k : ℤ) ^ 2 - ((t0 : ℤ) + u0 + v0) * 2 ^ k + t0 * u0 + u0 * v0 + t0 * v0) +
          ((2 ^ k : ℤ) ^ 2 - ((t0 : ℤ) + u1 + v1) * 2 ^ k + t0 * u1 + u1 * v1 + t0 * v1) +
          ((2 ^ k : ℤ) ^ 2 - ((t1 : ℤ) + u0 + v1) * 2 ^ k + t1 * u0 + u0 * v1 + t1 * v1) +
          ((2 ^ k : ℤ) ^ 2 - ((t1 : ℤ) + u1 + v0) * 2 ^ k + t1 * u1 + u1 * v0 + t1 * v0) =
        (2 ^ k : ℤ) * 2 ^ k + r * s + s * t + r * t := by
    rw [hr_eq, hs_eq, ht_eq]
    ring
  linarith [h000, h011, h101, h110, halg]

private lemma tp_four_sorted_sum {k a0 a1 b0 b1 c0 c1 : ℕ} (ih : TpFourAt k)
    (ha_ord : a1 ≤ a0) (hb_ord : b1 ≤ b0) (hc_ord : c1 ≤ c0)
    (ha : a0 + a1 ≤ 2 * 2 ^ k) (hb : b0 + b1 ≤ 2 * 2 ^ k) (hc : c0 + c1 ≤ 2 * 2 ^ k)
    (hab : b0 + b1 ≤ a0 + a1) (hbc : c0 + c1 ≤ b0 + b1) :
    tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
      tp (a0 + a1) (b0 + b1) (c0 + c1) := by
  set N := 2 ^ k
  by_cases haN : a0 + a1 ≤ N
  · exact ih a0 a1 b0 b1 c0 c1 haN (hab.trans haN) (hbc.trans (hab.trans haN))
  · have han : N < a0 + a1 := lt_of_not_ge haN
    by_cases hbN : b0 + b1 ≤ N
    · have hcN : c0 + c1 ≤ N := hbc.trans hbN
      have hrhs : tp (a0 + a1) (b0 + b1) (c0 + c1) = (b0 + b1) * (c0 + c1) :=
        tp_eq_mul_right_of_pow_le (le_of_lt han) hbN hcN
      have h00 := tp_le_mul_right a0 b0 c0
      have h01 := tp_le_mul_right a0 b1 c1
      have h10 := tp_le_mul_right a1 b0 c1
      have h11 := tp_le_mul_right a1 b1 c0
      rw [hrhs]
      nlinarith
    · have hbn : N < b0 + b1 := lt_of_not_ge hbN
      by_cases hcN : c0 + c1 ≤ N
      · by_cases ha0 : N < a0 <;> by_cases hb0 : N < b0
        · exact tp_four_case21 ih ha0 hb0 ha hb hcN
        · have hb0' : b0 ≤ N := le_of_not_gt hb0
          exact tp_four_case22 ih ha0 hb0' (hb_ord.trans hb0') hbn ha hcN
        · have ha0' : a0 ≤ N := le_of_not_gt ha0
          rw [tp_four_symm_12]
          exact tp_four_case22 ih hb0 ha0' (ha_ord.trans ha0') han hb hcN
        · have ha0' : a0 ≤ N := le_of_not_gt ha0
          have hb0' : b0 ≤ N := le_of_not_gt hb0
          exact tp_four_case23 ih ha0' (ha_ord.trans ha0') hb0' (hb_ord.trans hb0') han hbn hcN
      · have hcn : N < c0 + c1 := lt_of_not_ge hcN
        by_cases ha0 : N < a0 <;> by_cases hb0 : N < b0 <;> by_cases hc0 : N < c0
        · exact tp_four_case33 ha0 hb0 hc0 ha hb hc
        · exact tp_four_case32 ih ha0 hb0 (le_of_not_gt hc0) (hc_ord.trans (le_of_not_gt hc0)) ha hb hcn
        · rw [tp_four_symm_23]
          exact tp_four_case32 ih ha0 hc0 (le_of_not_gt hb0) (hb_ord.trans (le_of_not_gt hb0)) ha hc hbn
        · exact tp_four_case31 ha0 (le_of_not_gt hb0) (hb_ord.trans (le_of_not_gt hb0))
            (le_of_not_gt hc0) (hc_ord.trans (le_of_not_gt hc0)) ha hbn hcn
        · rw [tp_four_symm_12, tp_four_symm_23]
          exact tp_four_case32 ih hb0 hc0 (le_of_not_gt ha0) (ha_ord.trans (le_of_not_gt ha0)) hb hc han
        · rw [tp_four_symm_12]
          exact tp_four_case31 hb0 (le_of_not_gt ha0) (ha_ord.trans (le_of_not_gt ha0))
            (le_of_not_gt hc0) (hc_ord.trans (le_of_not_gt hc0)) hb han hcn
        · rw [tp_four_symm_23, tp_four_symm_12]
          exact tp_four_case31 hc0 (le_of_not_gt ha0) (ha_ord.trans (le_of_not_gt ha0))
            (le_of_not_gt hb0) (hb_ord.trans (le_of_not_gt hb0)) hc han hbn
        · have ha0' : a0 ≤ N := le_of_not_gt ha0
          have hb0' : b0 ≤ N := le_of_not_gt hb0
          have hc0' : c0 ≤ N := le_of_not_gt hc0
          exact tp_four_case30 ha0' (ha_ord.trans ha0') hb0' (hb_ord.trans hb0')
            hc0' (hc_ord.trans hc0') han hbn hcn

private lemma tp_four_ordered {k a0 a1 b0 b1 c0 c1 : ℕ} (ih : TpFourAt k)
    (ha_ord : a1 ≤ a0) (hb_ord : b1 ≤ b0) (hc_ord : c1 ≤ c0)
    (ha : a0 + a1 ≤ 2 * 2 ^ k) (hb : b0 + b1 ≤ 2 * 2 ^ k) (hc : c0 + c1 ≤ 2 * 2 ^ k) :
    tp a0 b0 c0 + tp a0 b1 c1 + tp a1 b0 c1 + tp a1 b1 c0 ≤
      tp (a0 + a1) (b0 + b1) (c0 + c1) := by
  by_cases hab : b0 + b1 ≤ a0 + a1
  · by_cases hbc : c0 + c1 ≤ b0 + b1
    · exact tp_four_sorted_sum ih ha_ord hb_ord hc_ord ha hb hc hab hbc
    · have hcb : b0 + b1 ≤ c0 + c1 := le_of_not_ge hbc
      by_cases hac : c0 + c1 ≤ a0 + a1
      · rw [tp_four_symm_23]
        exact tp_four_sorted_sum ih ha_ord hc_ord hb_ord ha hc hb hac hcb
      · have hca : a0 + a1 ≤ c0 + c1 := le_of_not_ge hac
        rw [tp_four_symm_23, tp_four_symm_12]
        exact tp_four_sorted_sum ih hc_ord ha_ord hb_ord hc ha hb hca hab
  · have hba : a0 + a1 ≤ b0 + b1 := le_of_not_ge hab
    by_cases hac : c0 + c1 ≤ a0 + a1
    · rw [tp_four_symm_12]
      exact tp_four_sorted_sum ih hb_ord ha_ord hc_ord hb ha hc hba hac
    · have hca : a0 + a1 ≤ c0 + c1 := le_of_not_ge hac
      by_cases hbc : c0 + c1 ≤ b0 + b1
      · rw [tp_four_symm_12, tp_four_symm_23]
        exact tp_four_sorted_sum ih hb_ord hc_ord ha_ord hb hc ha hbc hca
      · have hcb : b0 + b1 ≤ c0 + c1 := le_of_not_ge hbc
        rw [tp_four_symm_12, tp_four_symm_23, tp_four_symm_12]
        exact tp_four_sorted_sum ih hc_ord hb_ord ha_ord hc hb ha hcb hba

private lemma tp_four (k : ℕ) : TpFourAt k := by
  induction k with
  | zero =>
    intro a0 a1 b0 b1 c0 c1 ha hb hc
    simp only [pow_zero] at ha hb hc
    have h1 : a0 ≤ 1 := by omega
    have h2 : a1 ≤ 1 := by omega
    have h3 : b0 ≤ 1 := by omega
    have h4 : b1 ≤ 1 := by omega
    have h5 : c0 ≤ 1 := by omega
    have h6 : c1 ≤ 1 := by omega
    interval_cases a0 <;> interval_cases a1 <;> interval_cases b0 <;>
      interval_cases b1 <;> interval_cases c0 <;> interval_cases c1 <;>
      first | omega | decide
  | succ k ih =>
    intro a0 a1 b0 b1 c0 c1 ha hb hc
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow] at ha hb hc
    refine (tp_four_compress a0 a1 b0 b1 c0 c1).trans ?_
    have ha_sum : max a0 a1 + min a0 a1 = a0 + a1 := max_add_min a0 a1
    have hb_sum : max b0 b1 + min b0 b1 = b0 + b1 := max_add_min b0 b1
    have hc_sum : max c0 c1 + min c0 c1 = c0 + c1 := max_add_min c0 c1
    rw [← ha_sum, ← hb_sum, ← hc_sum]
    exact tp_four_ordered ih min_le_max min_le_max min_le_max
      (by omega) (by omega) (by omega)

private def slice0 {n : ℕ} (X : Finset (Fin (n + 1) → ZMod 2)) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun u => Fin.cons 0 u ∈ X

private def slice1 {n : ℕ} (X : Finset (Fin (n + 1) → ZMod 2)) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun u => Fin.cons 1 u ∈ X

private lemma fin_cons_add {n : ℕ} (a b : ZMod 2) (u v : Fin n → ZMod 2) :
    (Fin.cons a u + Fin.cons b v : Fin (n + 1) → ZMod 2) =
      @Fin.cons n (fun _ => ZMod 2) (a + b) (u + v) := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp

private lemma card_eq_slice0_add_slice1 {n : ℕ} (X : Finset (Fin (n + 1) → ZMod 2)) :
    X.card = (slice0 X).card + (slice1 X).card := by
  let e : (Fin (n + 1) → ZMod 2) ≃ (ZMod 2) × (Fin n → ZMod 2) :=
    { toFun := fun v => (v 0, Fin.tail v)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun v => Fin.cons_self_tail v
      right_inv := fun p => by
        ext <;> simp }
  let emb0 : (Fin n → ZMod 2) ↪ (ZMod 2) × (Fin n → ZMod 2) :=
    ⟨fun u => (0, u), fun u v h => (Prod.mk.inj h).2⟩
  let emb1 : (Fin n → ZMod 2) ↪ (ZMod 2) × (Fin n → ZMod 2) :=
    ⟨fun u => (1, u), fun u v h => (Prod.mk.inj h).2⟩
  have h1 : X.card = (X.map e.toEmbedding).card := (Finset.card_map _).symm
  have hsplit :
      X.map e.toEmbedding = (slice0 X).map emb0 ∪ (slice1 X).map emb1 := by
    ext ⟨b, u⟩
    simp only [Finset.mem_map, Finset.mem_union, emb0, emb1, Function.Embedding.coeFn_mk,
      slice0, slice1, Finset.mem_filter, Finset.mem_univ, true_and]
    have hb : b = 0 ∨ b = 1 := by revert b; decide
    rcases hb with rfl | rfl
    · constructor
      · rintro ⟨v, hv, hve⟩
        have hv0 : v 0 = 0 := congrArg Prod.fst hve
        have hvt : Fin.tail v = u := congrArg Prod.snd hve
        left
        refine ⟨Fin.tail v, ?_, Prod.ext rfl hvt⟩
        have hcons : Fin.cons 0 (Fin.tail v) = v := by
          rw [← hv0]
          exact Fin.cons_self_tail v
        rwa [hcons]
      · rintro (⟨w, hw, hw0⟩ | ⟨w, _, hw1⟩)
        · have hwt : w = u := congrArg Prod.snd hw0
          subst hwt
          exact ⟨Fin.cons 0 w, hw, by simp [e]⟩
        · have hfst : (1 : ZMod 2) = 0 := congrArg Prod.fst hw1
          exact absurd hfst (by decide)
    · constructor
      · rintro ⟨v, hv, hve⟩
        have hv0 : v 0 = 1 := congrArg Prod.fst hve
        have hvt : Fin.tail v = u := congrArg Prod.snd hve
        right
        refine ⟨Fin.tail v, ?_, Prod.ext rfl hvt⟩
        have hcons : Fin.cons 1 (Fin.tail v) = v := by
          rw [← hv0]
          exact Fin.cons_self_tail v
        rwa [hcons]
      · rintro (⟨w, _, hw0⟩ | ⟨w, hw, hw1⟩)
        · have hfst : (0 : ZMod 2) = 1 := congrArg Prod.fst hw0
          exact absurd hfst (by decide)
        · have hwt : w = u := congrArg Prod.snd hw1
          subst hwt
          exact ⟨Fin.cons 1 w, hw, by simp [e]⟩
  have hdisj : Disjoint ((slice0 X).map emb0) ((slice1 X).map emb1) := by
    rw [Finset.disjoint_left]
    rintro ⟨b, u⟩ h0 h1
    simp only [Finset.mem_map] at h0 h1
    rcases h0 with ⟨_, _, hw0⟩
    rcases h1 with ⟨_, _, hw1⟩
    have h01 : (0 : ZMod 2) = 1 :=
      (congrArg Prod.fst hw0).trans (congrArg Prod.fst hw1).symm
    exact absurd h01 (by decide)
  rw [h1, hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma zmod2_sum {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    ∑ a : ZMod 2, g a = g 0 + g 1 := by
  change ∑ a : Fin 2, g a = g 0 + g 1
  exact Fin.sum_univ_two g

private lemma T_succ {n : ℕ} (X Y Z : Finset (Fin (n + 1) → ZMod 2)) :
    T X Y Z =
      T (slice0 X) (slice0 Y) (slice0 Z) +
        T (slice0 X) (slice1 Y) (slice1 Z) +
        T (slice1 X) (slice0 Y) (slice1 Z) +
        T (slice1 X) (slice1 Y) (slice0 Z) := by
  let fX := fun (b : ZMod 2) (u : Fin n → ZMod 2) => if Fin.cons b u ∈ X then (1 : ℤ) else 0
  let fY := fun (b : ZMod 2) (u : Fin n → ZMod 2) => if Fin.cons b u ∈ Y then (1 : ℤ) else 0
  let fZ := fun (b : ZMod 2) (u : Fin n → ZMod 2) => if Fin.cons b u ∈ Z then (1 : ℤ) else 0
  let e : (Fin (n + 1) → ZMod 2) ≃ (ZMod 2) × (Fin n → ZMod 2) :=
    { toFun := fun v => (v 0, Fin.tail v)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun v => Fin.cons_self_tail v
      right_inv := fun p => by ext <;> simp }
  have hsum :
      (T X Y Z : ℤ) =
        ∑ a : ZMod 2, ∑ u : Fin n → ZMod 2, ∑ b : ZMod 2, ∑ w : Fin n → ZMod 2,
          fX a u * fY b w * fZ (a + b) (u + w) := by
    rw [T_eq_sum_indicator]
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ => ?_
    have hcons := fin_cons_add a b u w
    dsimp only [e, fX, fY, fZ]
    change (if Fin.cons a u ∈ X then (1 : ℤ) else 0) * (if Fin.cons b w ∈ Y then 1 else 0) *
        (if Fin.cons a u + Fin.cons b w ∈ Z then 1 else 0) =
      (if Fin.cons a u ∈ X then 1 else 0) * (if Fin.cons b w ∈ Y then 1 else 0) *
        (if Fin.cons (a + b) (u + w) ∈ Z then 1 else 0)
    rw [hcons]
  have hfin :
      (∑ a : ZMod 2, ∑ u : Fin n → ZMod 2, ∑ b : ZMod 2, ∑ w : Fin n → ZMod 2,
          fX a u * fY b w * fZ (a + b) (u + w)) =
        (∑ u : Fin n → ZMod 2, ∑ w : Fin n → ZMod 2, fX 0 u * fY 0 w * fZ (0 + 0) (u + w)) +
        (∑ u : Fin n → ZMod 2, ∑ w : Fin n → ZMod 2, fX 0 u * fY 1 w * fZ (0 + 1) (u + w)) +
        (∑ u : Fin n → ZMod 2, ∑ w : Fin n → ZMod 2, fX 1 u * fY 0 w * fZ (1 + 0) (u + w)) +
        (∑ u : Fin n → ZMod 2, ∑ w : Fin n → ZMod 2, fX 1 u * fY 1 w * fZ (1 + 1) (u + w)) := by
    have hinner : ∀ a : ZMod 2, ∀ u : Fin n → ZMod 2,
        (∑ b : ZMod 2, ∑ w : Fin n → ZMod 2, fX a u * fY b w * fZ (a + b) (u + w)) =
          (∑ w : Fin n → ZMod 2, fX a u * fY 0 w * fZ (a + 0) (u + w)) +
          (∑ w : Fin n → ZMod 2, fX a u * fY 1 w * fZ (a + 1) (u + w)) := fun a u =>
      zmod2_sum _
    simp_rw [hinner]
    rw [zmod2_sum]
    simp only [Finset.sum_add_distrib, add_assoc]
  have h00 : (0 : ZMod 2) + 0 = 0 := rfl
  have h01 : (0 : ZMod 2) + 1 = 1 := rfl
  have h10 : (1 : ZMod 2) + 0 = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hT00 : (T (slice0 X) (slice0 Y) (slice0 Z) : ℤ) =
      ∑ u : Fin n → ZMod 2, ∑ w : Fin n → ZMod 2, fX 0 u * fY 0 w * fZ (0 + 0) (u + w) := by
    rw [T_eq_sum_indicator, h00]
    simp [fX, fY, fZ, slice0]
  have hT01 : (T (slice0 X) (slice1 Y) (slice1 Z) : ℤ) =
      ∑ u : Fin n → ZMod 2, ∑ w : Fin n → ZMod 2, fX 0 u * fY 1 w * fZ (0 + 1) (u + w) := by
    rw [T_eq_sum_indicator, h01]
    simp [fX, fY, fZ, slice0, slice1]
  have hT10 : (T (slice1 X) (slice0 Y) (slice1 Z) : ℤ) =
      ∑ u : Fin n → ZMod 2, ∑ w : Fin n → ZMod 2, fX 1 u * fY 0 w * fZ (1 + 0) (u + w) := by
    rw [T_eq_sum_indicator, h10]
    simp [fX, fY, fZ, slice0, slice1]
  have hT11 : (T (slice1 X) (slice1 Y) (slice0 Z) : ℤ) =
      ∑ u : Fin n → ZMod 2, ∑ w : Fin n → ZMod 2, fX 1 u * fY 1 w * fZ (1 + 1) (u + w) := by
    rw [T_eq_sum_indicator, h11]
    simp [fX, fY, fZ, slice0, slice1]
  zify
  rw [hsum, hfin, hT00, hT01, hT10, hT11]

private lemma T_le_tp (n : ℕ) :
    ∀ X Y Z : Finset (Fin n → ZMod 2), T X Y Z ≤ tp X.card Y.card Z.card := by
  induction n with
  | zero =>
    intro X Y Z
    have hcard : ∀ W : Finset (Fin 0 → ZMod 2), W.card ≤ 1 := fun W => by
      have h := Finset.card_le_univ W
      simpa using h
    have hX := hcard X
    have hY := hcard Y
    have hZ := hcard Z
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hX with hX0 | hX1
    · rw [Finset.card_eq_zero.mp hX0]
      simp [T]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hY with hY0 | hY1
    · rw [Finset.card_eq_zero.mp hY0]
      simp [T]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hZ with hZ0 | hZ1
    · rw [Finset.card_eq_zero.mp hZ0]
      simp [T]
    rw [hX1, hY1, hZ1]
    have hTle : T X Y Z ≤ X.card * Y.card := by
      unfold T
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_product X Y)
    rw [hX1, hY1] at hTle
    exact hTle.trans (by decide : 1 * 1 ≤ tp 1 1 1)
  | succ n ih =>
    intro X Y Z
    rw [T_succ]
    have h00 := ih (slice0 X) (slice0 Y) (slice0 Z)
    have h01 := ih (slice0 X) (slice1 Y) (slice1 Z)
    have h10 := ih (slice1 X) (slice0 Y) (slice1 Z)
    have h11 := ih (slice1 X) (slice1 Y) (slice0 Z)
    have hcard : ∀ W : Finset (Fin (n + 1) → ZMod 2), W.card ≤ 2 ^ (n + 1) := fun W => by
      have h := Finset.card_le_univ W
      simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using h
    have h4 := tp_four (n + 1) (slice0 X).card (slice1 X).card (slice0 Y).card (slice1 Y).card
      (slice0 Z).card (slice1 Z).card
      (by rw [← card_eq_slice0_add_slice1]; exact hcard X)
      (by rw [← card_eq_slice0_add_slice1]; exact hcard Y)
      (by rw [← card_eq_slice0_add_slice1]; exact hcard Z)
    rw [← card_eq_slice0_add_slice1 X, ← card_eq_slice0_add_slice1 Y,
      ← card_eq_slice0_add_slice1 Z] at h4
    omega

end MO491575

theorem OMA.solution : type_of% @OMA.S_mo_491575.main := by
  intro n A hlow hhigh
  let B := Finset.univ \ A
  let b := B.card
  have hAB : A.card + b = 2 ^ n := by
    have hs : A.card + (Finset.univ \ A).card = (Finset.univ : Finset (Fin n → ZMod 2)).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right]
      simp [Finset.union_sdiff_of_subset (Finset.subset_univ A)]
    simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin, B, b] using hs
  have hb_pos : 0 < b := by omega
  have hb_ne : b ≠ 0 := by omega
  let k := Nat.log 2 b
  have hk_le : 2 ^ k ≤ b := Nat.pow_log_le_self 2 hb_ne
  have hk_lt : b < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have htp_b : MO491575.tp b b b = 2 ^ k * 2 ^ k + 3 * (b - 2 ^ k) * (b - 2 ^ k) := by
    have hsub : b = 2 ^ k + (b - 2 ^ k) := by omega
    have hr : b - 2 ^ k ≤ 2 ^ k := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    conv_lhs => rw [hsub]
    have h3 := MO491575.tp_add_pow_three (k := k) (r := b - 2 ^ k) (s := b - 2 ^ k) (t := b - 2 ^ k)
      hr hr hr
    rw [h3]
    ring
  have hT_le : MO491575.T B B B ≤ 2 ^ k * 2 ^ k + 3 * (b - 2 ^ k) * (b - 2 ^ k) :=
    (MO491575.T_le_tp n B B B).trans_eq htp_b
  have hL : OMA.S_mo_491575.L n A.card = 2 * 2 ^ k := by
    unfold OMA.S_mo_491575.L
    have hb_eq : 2 ^ n - A.card = b := by omega
    rw [hb_eq, show 1 + Nat.log 2 b = k + 1 by omega, pow_succ']
  have hT_leZ :
      (MO491575.T B B B : ℤ) ≤
        3 * (b : ℤ) ^ 2 - 3 * (OMA.S_mo_491575.L n A.card : ℤ) * b +
          (OMA.S_mo_491575.L n A.card : ℤ) ^ 2 := by
    have h1 : (MO491575.T B B B : ℤ) ≤
        (2 ^ k : ℤ) * 2 ^ k + 3 * ((b : ℤ) - 2 ^ k) * ((b : ℤ) - 2 ^ k) := by
      have h0 := Int.ofNat_le.mpr hT_le
      push_cast [Int.ofNat_sub hk_le] at h0
      exact h0
    rw [hL]
    push_cast
    linarith [h1]
  have hS := MO491575.S_eq_pow_mul_T A
  have hcompl := MO491575.T_compl_cube A
  change (MO491575.T A A A : ℤ) =
    (2 ^ n : ℤ) ^ 2 - 3 * (b : ℤ) * (2 ^ n : ℤ) + 3 * (b : ℤ) ^ 2 -
      (MO491575.T B B B : ℤ) at hcompl
  have hA_Z : (A.card : ℤ) = (2 ^ n : ℤ) - b := by
    have hAB_Z : (A.card : ℤ) + b = (2 ^ n : ℤ) := by exact_mod_cast hAB
    linarith
  have hinner :
      ((2 ^ n : ℤ) - OMA.S_mo_491575.L n A.card) *
          (3 * (A.card : ℤ) - 2 ^ (n + 1) + OMA.S_mo_491575.L n A.card) ≤
        (MO491575.T A A A : ℤ) := by
    rw [hA_Z, hcompl]
    have hpow2 : (2 ^ (n + 1) : ℤ) = 2 * 2 ^ n := by ring
    rw [hpow2]
    linarith [hT_leZ]
  rw [hS]
  have hpos : (0 : ℤ) ≤ 2 ^ n := by positivity
  calc
    (2 ^ n : ℤ) * ((2 ^ n : ℤ) - OMA.S_mo_491575.L n A.card) *
        (3 * (A.card : ℤ) - 2 ^ (n + 1) + OMA.S_mo_491575.L n A.card)
      = (2 ^ n : ℤ) * (((2 ^ n : ℤ) - OMA.S_mo_491575.L n A.card) *
          (3 * (A.card : ℤ) - 2 ^ (n + 1) + OMA.S_mo_491575.L n A.card)) := by ring
    _ ≤ (2 ^ n : ℤ) * (MO491575.T A A A : ℤ) := mul_le_mul_of_nonneg_left hinner hpos
