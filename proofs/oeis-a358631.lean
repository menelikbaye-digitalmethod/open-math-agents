import OMAStatements.S_oeis_a358631
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
Formalizes Mikhail Kurkov's four row identities for OEIS A358631.
For the binary shift and summation operators, see Peter Taylor's analysis
of A347205 at https://mathoverflow.net/a/470752.
-/

namespace OMA.A358631Row

open OMA.S_oeis_a358631

/-- The two recursive calls in the even branch have size at most n/2. -/
private theorem af_agree (n f g : ℕ) (hf : n < f) (hg : n < g) :
    af f n = af g n := by
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    cases f with
    | zero => omega
    | succ f =>
      cases g with
      | zero => omega
      | succ g =>
        by_cases h0 : n = 0
        · simp [af, h0]
        let y := n / 2
        let z := y - 2 ^ padicValNat 2 y
        have hy : y < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        have hz : z < n := lt_of_le_of_lt (Nat.sub_le _ _) hy
        have h1 : af f y = af g y := ih y hy f g (by omega) (by omega)
        have h2 : af f z = af g z := ih z hz f g (by omega) (by omega)
        simp only [af, if_neg h0]
        change (if n % 2 = 1 then af f y else af f y + af f z) = (if n % 2 = 1 then af g y else af g y + af g z)
        rw [h1, h2]

theorem a_zero : A347205 0 = 1 := rfl

theorem a_odd (n : ℕ) : A347205 (2 * n + 1) = A347205 n := by
  have hpos : 2 * n + 1 ≠ 0 := by omega
  have hodd : (2 * n + 1) % 2 = 1 := by omega
  have hhalf : (2 * n + 1) / 2 = n := by omega
  change af ((2 * n + 1) + 1) (2 * n + 1) = af (n + 1) n
  rw [af, if_neg hpos, if_pos hodd, hhalf]
  exact af_agree _ _ _ (by omega) (by omega)

theorem a_even (n : ℕ) (hn : n ≠ 0) :
    A347205 (2 * n) =
      A347205 n + A347205 (n - 2 ^ padicValNat 2 n) := by
  have hpos : 2 * n ≠ 0 := by omega
  have heven : (2 * n) % 2 ≠ 1 := by omega
  have hhalf : 2 * n / 2 = n := by omega
  let z := n - 2 ^ padicValNat 2 n
  have hz : z ≤ n := Nat.sub_le _ _
  have h1 : af (2 * n) n = af (n + 1) n := af_agree _ _ _ (by omega) (by omega)
  have h2 : af (2 * n) z = af (z + 1) z := af_agree _ _ _ (by omega) (by omega)
  change af (2 * n + 1) (2 * n) = af (n + 1) n + af (z + 1) z
  rw [af, if_neg hpos, if_neg heven, hhalf]
  change af (2 * n) n + af (2 * n) z = _
  rw [h1, h2]

/-- The effect of putting a zero at the low end of a binary word. -/
def U (f : ℕ → ℕ) (m : ℕ) : ℕ := f (m + 1)

/-- The effect of putting a one at the low end of a binary word. -/
def S (f : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ Finset.range (m + 1), f i

def V (n m : ℕ) : ℕ := A347205 (2 ^ m * n)

theorem v_zero : V 0 = fun _ => 1 := by
  funext m
  simp [V, a_zero]

theorem v_even (n : ℕ) : V (2 * n) = U (V n) := by
  funext m
  simp only [V, U, pow_succ, mul_assoc]

private theorem valuation_two_pow_mul_odd (m n : ℕ) :
    padicValNat 2 (2 ^ m * (2 * n + 1)) = m := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : (2 : ℕ) ^ m ≠ 0 := by positivity
  have hn : (2 * n + 1 : ℕ) ≠ 0 := by omega
  have hd : ¬ (2 : ℕ) ∣ 2 * n + 1 := by omega
  rw [padicValNat.mul hp hn, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hd, add_zero]

theorem v_odd (n : ℕ) : V (2 * n + 1) = S (V n) := by
  funext m
  induction m with
  | zero => simp [V, S, a_odd]
  | succ m ih =>
    have hx : (2 : ℕ) ^ m * (2 * n + 1) ≠ 0 := by positivity
    have ha : (2 : ℕ) ^ (m + 1) * (2 * n + 1) = 2 * (2 ^ m * (2 * n + 1)) := by
      rw [pow_succ]
      ring
    have hb : (2 : ℕ) ^ m * (2 * n + 1) - 2 ^ m = 2 ^ (m + 1) * n := by
      rw [pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel, mul_assoc]
    calc
      V (2 * n + 1) (m + 1) =
          A347205 (2 ^ m * (2 * n + 1)) + A347205 (2 ^ (m + 1) * n) := by
        unfold V
        rw [ha, a_even _ hx, valuation_two_pow_mul_odd, hb]
      _ = S (V n) m + V n (m + 1) := by rw [← ih]; rfl
      _ = S (V n) (m + 1) := by simp only [S, Finset.sum_range_succ]

end OMA.A358631Row


namespace OMA.A358631Row

open OMA.S_oeis_a358631

/-- The little-endian binary representation acts on a sequence of arguments. -/
def wordSeq : List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [], f => f
  | b :: w, f => if b = 0 then U (wordSeq w f) else S (wordSeq w f)

theorem wordSeq_append (v w : List ℕ) (f : ℕ → ℕ) :
    wordSeq (v ++ w) f = wordSeq v (wordSeq w f) := by
  induction v with
  | nil => rfl
  | cons b v ih => simp only [List.cons_append, wordSeq, ih]

theorem wordSeq_add (w : List ℕ) (f g : ℕ → ℕ) :
    wordSeq w (fun m => f m + g m) = fun m => wordSeq w f m + wordSeq w g m := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    funext m
    by_cases hb : b = 0
    · simp only [wordSeq, if_pos hb, ih, U]
    · simp only [wordSeq, if_neg hb, ih, S, Finset.sum_add_distrib]

theorem wordSeq_mul (w : List ℕ) (c : ℕ) (f : ℕ → ℕ) :
    wordSeq w (fun m => c * f m) = fun m => c * wordSeq w f m := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    funext m
    by_cases hb : b = 0
    · simp only [wordSeq, if_pos hb, ih, U]
    · simp only [wordSeq, if_neg hb, ih, S, Finset.mul_sum]

theorem S_add (f g : ℕ → ℕ) :
    S (fun m => f m + g m) = fun m => S f m + S g m := by
  funext m
  simp only [S, Finset.sum_add_distrib]

theorem S_mul (c : ℕ) (f : ℕ → ℕ) :
    S (fun m => c * f m) = fun m => c * S f m := by
  funext m
  simp only [S, Finset.mul_sum]

theorem wordSeq_digits (n : ℕ) : wordSeq (Nat.digits 2 n) (fun _ => 1) = V n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, wordSeq, v_zero]
    have hd : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    simp only [wordSeq, ih _ hd]
    by_cases he : n % 2 = 0
    · rw [if_pos he, ← v_even]
      congr 1
      omega
    · rw [if_neg he, ← v_odd]
      congr 1
      omega

theorem wordSeq_zeros (g : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    wordSeq (List.replicate g 0) f m = f (m + g) := by
  induction g generalizing m with
  | zero => rfl
  | succ g ih =>
    simp only [List.replicate_succ, wordSeq, if_true, U, ih]
    congr 1
    omega

theorem wordSeq_ones_const (h m : ℕ) :
    wordSeq (List.replicate h 1) (fun _ => 1) m = (m + h).choose h := by
  induction h generalizing m with
  | zero => simp [wordSeq]
  | succ h ih =>
    simpa only [List.replicate_succ, wordSeq, one_ne_zero, if_false, S, ih,
      Nat.add_assoc, Nat.succ_eq_add_one] using Nat.sum_range_add_choose m h

theorem wordSeq_ones_id (h m : ℕ) :
    wordSeq (List.replicate h 1) id m = (m + h).choose (h + 1) := by
  induction h generalizing m with
  | zero => simp [wordSeq]
  | succ h ih =>
    simp only [List.replicate_succ, wordSeq, one_ne_zero, if_false, S, ih]
    induction m with
    | zero => simp
    | succ m im =>
      rw [Finset.sum_range_succ, im]
      have heq : m + 1 + (h + 1) = (m + 1 + h) + 1 := by omega
      rw [heq, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc] <;> ac_rfl

theorem U_wordSeq_ones_id (h : ℕ) :
    U (wordSeq (List.replicate h 1) id) =
      S (wordSeq (List.replicate h 1) (fun _ => 1)) := by
  funext m
  have h1 := wordSeq_ones_const (h + 1) m
  simp only [List.replicate_succ, wordSeq, one_ne_zero, if_false] at h1
  rw [h1, U, wordSeq_ones_id]
  congr 1
  omega

theorem wordSeq_flip_first_zero (xs : List ℕ) (h : ℕ) :
    wordSeq (xs ++ 0 :: List.replicate h 1) id =
      wordSeq (xs ++ 1 :: List.replicate h 1) (fun _ => 1) := by
  simp only [wordSeq_append, wordSeq, if_true, one_ne_zero, if_false]
  rw [U_wordSeq_ones_id]

theorem ones_id_scaled (h m : ℕ) :
    (h + 2) * S (wordSeq (List.replicate h 1) id) m =
      m * S (wordSeq (List.replicate h 1) (fun _ => 1)) m := by
  have h1 := wordSeq_ones_id (h + 1) m
  have h2 := wordSeq_ones_const (h + 1) m
  simp only [List.replicate_succ, wordSeq, one_ne_zero, if_false] at h1 h2
  rw [h1, h2]
  have hchoose := Nat.choose_succ_right_eq (m + (h + 1)) (h + 1)
  have hsub : m + (h + 1) - (h + 1) = m := by omega
  rw [hsub] at hchoose
  rw [mul_comm (h + 2), mul_comm m]
  exact hchoose

end OMA.A358631Row


namespace OMA.A358631Row

open OMA.S_oeis_a358631

private theorem ofDigits_ones (h : ℕ) : Nat.ofDigits 2 (List.replicate h 1) + 1 = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

private theorem digits_ones (h : ℕ) : Nat.digits 2 (2 ^ h - 1) = List.replicate h 1 := by
  have he : Nat.ofDigits 2 (List.replicate h 1) = 2 ^ h - 1 := by
    have hp := ofDigits_ones h
    omega
  rw [← he]
  apply Nat.digits_ofDigits 2 (by decide)
  · intro a ha
    have : a = 1 := (List.mem_replicate.mp ha).2
    omega
  · intro hn
    simp

/-- Strip the leading one and the zero run immediately after it. -/
theorem highBit_digits {n : ℕ} (hn : n ≠ 0) :
    let L := Nat.log 2 n
    let q := n - 2 ^ L
    q < 2 ^ L ∧ q < n ∧
      b1 n = (Nat.digits 2 q).length ∧
      Nat.digits 2 n =
        Nat.digits 2 q ++ List.replicate (L - b1 n) 0 ++ [1] := by
  dsimp only
  let L := Nat.log 2 n
  let q := n - 2 ^ L
  have hlow : (2 : ℕ) ^ L ≤ n := Nat.pow_log_le_self 2 hn
  have hhi : n < (2 : ℕ) ^ L * 2 := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    simpa only [Nat.succ_eq_add_one, pow_succ, L] using h
  have hq : q < (2 : ℕ) ^ L := by dsimp [q]; omega
  have hqn : q < n := lt_of_lt_of_le hq hlow
  have hlen : (Nat.digits 2 q).length ≤ L :=
    (Nat.digits_length_le_iff (b := 2) (k := L) (by decide) q).2 hq
  have hb1 : b1 n = (Nat.digits 2 q).length := by
    change (if 0 < n ∧ 0 < q then Nat.log 2 q + 1 else 0) = _
    by_cases hz : q = 0
    · simp [hz]
    · have hpos : 0 < n ∧ 0 < q := ⟨Nat.pos_of_ne_zero hn, Nat.pos_of_ne_zero hz⟩
      rw [if_pos hpos]
      exact (Nat.length_digits 2 q (by decide) hz).symm
  refine ⟨hq, hqn, hb1, ?_⟩
  change Nat.digits 2 n = Nat.digits 2 q ++ List.replicate (L - b1 n) 0 ++ [1]
  rw [hb1, ← show Nat.digits 2 1 = [1] by decide]
  rw [Nat.digits_append_zeroes_append_digits (b := 2) (m := 1) (by decide) (by decide)]
  rw [Nat.add_sub_cancel' hlen, mul_one]
  congr 1
  dsimp [q]
  omega

private theorem digit_word_of_split (y d h v : ℕ) (hy : y < 2 ^ d) (hh : 0 < h) (hv : v < 2) :
    Nat.digits 2 (y + 2 ^ d * (v + 2 * (2 ^ h - 1))) =
      Nat.digitsAppend 2 d y ++ v :: List.replicate h 1 := by
  let xs := Nat.digitsAppend 2 d y
  have hxlen : xs.length = d := Nat.length_digitsAppend (b := 2) (by decide) d hy
  have hxof : Nat.ofDigits 2 xs = y := by
    simp [xs, Nat.digitsAppend, Nat.ofDigits_digits]
  have hval : Nat.ofDigits 2 (xs ++ v :: List.replicate h 1) =
      y + 2 ^ d * (v + 2 * (2 ^ h - 1)) := by
    rw [Nat.ofDigits_append, Nat.ofDigits_cons, hxof, hxlen]
    have he : Nat.ofDigits 2 (List.replicate h 1) = 2 ^ h - 1 := by
      have he := ofDigits_ones h
      omega
    rw [he]
  rw [← hval]
  apply Nat.digits_ofDigits 2 (by decide)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact Nat.lt_of_mem_digitsAppend (by decide) d a ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hv
      · have : a = 1 := (List.mem_replicate.mp ha).2
        omega
  · intro hn
    have hs : List.replicate h (1 : ℕ) ≠ [] := by
      intro hs
      have he := congrArg List.length hs
      simp only [List.length_replicate, List.length_nil] at he
      omega
    have htail : v :: List.replicate h 1 ≠ [] := by simp
    rw [List.getLast_append_of_right_ne_nil _ _ htail]
    simp [List.getLast_cons (l := List.replicate h 1), hs]

/-- The transform b2 sets the first zero below the leading one, when there is one. -/
theorem b2_digits (q : ℕ) :
    b2 q < 2 ^ (Nat.digits 2 q).length ∧
    ((b2 q = q ∧ Nat.digits 2 q = List.replicate (wt q) 1) ∨
       ∃ xs h, 0 < h ∧ Nat.digits 2 q = xs ++ 0 :: List.replicate h 1 ∧
           Nat.digits 2 (b2 q) = xs ++ 1 :: List.replicate h 1) := by
  by_cases hq : q = 0
  · simp [hq, b2, wt]
  let L := Nat.log 2 q
  let C := (2 : ℕ) ^ (L + 1) - q - 1
  have hlen : (Nat.digits 2 q).length = L + 1 := Nat.length_digits 2 q (by decide) hq
  have hlo : (2 : ℕ) ^ L ≤ q := Nat.pow_log_le_self 2 hq
  have hhi : q < (2 : ℕ) ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hC : C < (2 : ℕ) ^ L := by
    dsimp [C]
    rw [pow_succ] at hhi ⊢
    omega
  have hb : 3 * (2 : ℕ) ^ L - q - 1 = (2 : ℕ) ^ L + C := by
    dsimp [C]
    rw [pow_succ] at hhi ⊢
    omega
  have hlog : Nat.log 2 ((2 : ℕ) ^ L + C) = L := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]
      omega
  have hb1 : b1 ((2 : ℕ) ^ L + C) = if 0 < C then Nat.log 2 C + 1 else 0 := by
    have hp : 0 < (2 : ℕ) ^ L + C := by positivity
    unfold b1
    rw [hlog]
    simp only [Nat.add_sub_cancel_left, hp, true_and]
  have hb2 : b2 q = q + (if 0 < C then 2 ^ Nat.log 2 C else 0) := by
    unfold b2
    change (if 0 < q then q + (if 0 < b1 (3 * 2 ^ L - q - 1) then
      2 ^ (b1 (3 * 2 ^ L - q - 1) - 1) else 0) else 0) = _
    rw [if_pos (Nat.pos_of_ne_zero hq), hb, hb1]
    split <;> simp_all
  rw [hlen]
  by_cases hzero : C = 0
  · have hb2q : b2 q = q := by simp [hb2, hzero]
    have hones : q = (2 : ℕ) ^ (L + 1) - 1 := by dsimp [C] at hzero; omega
    have hdigs : Nat.digits 2 q = List.replicate (L + 1) 1 :=
      hones ▸ digits_ones (L + 1)
    have hwt : wt q = L + 1 := by simp [wt, hdigs]
    exact ⟨hb2q.symm ▸ hhi, Or.inl ⟨hb2q, hwt.symm ▸ hdigs⟩⟩
  · let d := Nat.log 2 C
    let h := L - d
    let y := (2 : ℕ) ^ (d + 1) - C - 1
    have hd : d < L := (Nat.log_lt_iff_lt_pow (b := 2) (by decide) hzero).2 hC
    have hh : 0 < h := by dsimp [h]; omega
    have hClow : (2 : ℕ) ^ d ≤ C := Nat.pow_log_le_self 2 hzero
    have hChigh : C < (2 : ℕ) ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) C
    have hy : y < (2 : ℕ) ^ d := by dsimp [y]; rw [pow_succ] at hChigh ⊢; omega
    have hdC : b2 q = q + (2 : ℕ) ^ d := by simp [hb2, d, Nat.pos_of_ne_zero hzero]
    have hpow : (2 : ℕ) ^ (L + 1) = 2 ^ d * (2 * 2 ^ h) := by
      calc
        _ = (2 : ℕ) ^ ((d + 1) + h) := by congr 1; dsimp [h]; omega
        _ = _ := by rw [pow_add, pow_succ]; ring
    have hpack : (2 : ℕ) ^ d * (2 * (2 ^ h - 1)) = 2 ^ (L + 1) - 2 ^ (d + 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_sub_left_distrib, ← hpow, pow_succ (2 : ℕ) d]
    have hqform : q = y + (2 : ℕ) ^ d * (0 + 2 * (2 ^ h - 1)) := by
      simp only [zero_add, hpack, y]
      dsimp [C] at hClow hChigh
      have hle : (2 : ℕ) ^ (d + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hq'form : b2 q = y + (2 : ℕ) ^ d * (1 + 2 * (2 ^ h - 1)) := by
      rw [hdC, Nat.mul_add, mul_one]
      simp only [zero_add] at hqform
      omega
    have hbd : b2 q < (2 : ℕ) ^ (L + 1) := by
      rw [hdC]
      dsimp [C] at hClow
      omega
    refine ⟨hbd, Or.inr ⟨Nat.digitsAppend 2 d y, h, hh, ?_, ?_⟩⟩
    · rw [hqform]; exact digit_word_of_split y d h 0 hy hh (by decide)
    · rw [hq'form]; exact digit_word_of_split y d h 1 hy hh (by decide)

end OMA.A358631Row


namespace OMA.A358631Row

open OMA.S_oeis_a358631
open scoped BigOperators

def remainder (n : ℕ) : ℕ := n - 2 ^ Nat.log 2 n

def gap (n : ℕ) : ℕ := Nat.log 2 n - b1 n + 1

def width (n : ℕ) : ℕ := wt n + 2

/-- Reindex the row by the monomial exponent instead of the coefficient index. -/
def rowEval (n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (width n), m ^ i * P n (width n - i)

private theorem bounds {n : ℕ} (hn : n ≠ 0) :
    remainder n < n ∧ b2 (remainder n) < n := by
  obtain ⟨hq, hqn, _, _⟩ := highBit_digits hn
  have hq' := (b2_digits (remainder n)).1
  have hd : (Nat.digits 2 (remainder n)).length ≤ Nat.log 2 n :=
    (Nat.digits_length_le_iff (b := 2) (by decide) (remainder n)).2 hq
  have he := Nat.pow_le_pow_right (n := 2) (by decide) hd
  exact ⟨hqn, hq'.trans_le (he.trans (Nat.pow_log_le_self 2 hn))⟩

theorem wt_remainder {n : ℕ} (hn : n ≠ 0) : wt n = wt (remainder n) + 1 := by
  have h := (highBit_digits hn).2.2.2
  change Nat.digits 2 n = Nat.digits 2 (remainder n) ++ _ ++ [1] at h
  simp [wt, h, List.sum_append]

theorem wt_flip {q : ℕ} (xs : List ℕ) (h : ℕ)
    (hq : Nat.digits 2 q = xs ++ 0 :: List.replicate h 1)
    (hq' : Nat.digits 2 (b2 q) = xs ++ 1 :: List.replicate h 1) :
    wt (b2 q) = wt q + 1 := by
  simp [wt, hq, hq', List.sum_append]
  omega

private theorem pf_agree (n k f g : ℕ) (hf : n < f) (hg : n < g) :
    Pf f n k = Pf g n k := by
  induction n using Nat.strong_induction_on generalizing k f g with
  | h n ih =>
    cases f with
    | zero => omega
    | succ f =>
      cases g with
      | zero => omega
      | succ g =>
        by_cases h0 : n = 0
        · simp [Pf, h0]
        by_cases h1 : k = 1
        · simp [Pf, h1]
        obtain ⟨hleft, hright⟩ := bounds h0
        have hl : Pf f (remainder n) (k - 1) = Pf g (remainder n) (k - 1) :=
          ih _ hleft _ _ _ (by omega) (by omega)
        have hr : Pf f (b2 (remainder n)) k = Pf g (b2 (remainder n)) k :=
          ih _ hright _ _ _ (by omega) (by omega)
        simp only [Pf, h0, h1, or_self, if_false]
        change width (remainder n) * Pf f (remainder n) (k - 1) * gap n +
          Pf f (b2 (remainder n)) k =
          width (remainder n) * Pf g (remainder n) (k - 1) * gap n +
          Pf g (b2 (remainder n)) k
        rw [hl, hr]

private theorem p_one (n : ℕ) : P n 1 = 1 := by
  cases n <;> simp [P, Pf]

theorem p_step {n k : ℕ} (hn : n ≠ 0) (hk : 1 < k) :
    P n k = width (remainder n) * gap n * P (remainder n) (k - 1) +
      P (b2 (remainder n)) k := by
  obtain ⟨hleft, hright⟩ := bounds hn
  have hl := pf_agree (remainder n) (k - 1) n (remainder n + 1) hleft (by omega)
  have hr := pf_agree (b2 (remainder n)) k n (b2 (remainder n) + 1) hright (by omega)
  conv_lhs =>
    unfold P
    rw [Pf]
  rw [if_neg (show ¬ (n = 0 ∨ k = 1) by omega)]
  change width (remainder n) * Pf n (remainder n) (k - 1) * gap n +
      Pf n (b2 (remainder n)) k =
    width (remainder n) * gap n * Pf (remainder n + 1) (remainder n) (k - 1) +
      Pf (b2 (remainder n) + 1) (b2 (remainder n)) k
  rw [hl, hr]
  ac_rfl

theorem p_above {n k : ℕ} (hk : width n < k) : P n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      have hk' : ¬ k < 3 := by
        change wt 0 + 2 < k at hk
        simp [wt] at hk
        omega
      simp [P, Pf, hk']
    have hkn : 1 < k := by unfold width at hk; omega
    obtain ⟨hleft, hright⟩ := bounds hz
    have hw : width n = width (remainder n) + 1 := by rw [width, wt_remainder hz]; unfold width; omega
    rw [p_step hz hkn]
    have hz1 : P (remainder n) (k - 1) = 0 := ih _ hleft (by omega)
    have hz2 : P (b2 (remainder n)) k = 0 := by
      apply ih _ hright
      rcases (b2_digits (remainder n)).2 with hh | ⟨xs, h, -, hd, hd'⟩
      · rw [hh.1]; omega
      · have ht := wt_flip xs h hd hd'
        unfold width at *
        omega
    simp [hz1, hz2]

end OMA.A358631Row

namespace OMA.A358631Row

open OMA.S_oeis_a358631
open scoped BigOperators

def rowEvalR {R : Type*} [CommSemiring R] (n : ℕ) (m : R) : R :=
  ∑ i ∈ Finset.range (width n), m ^ i * (P n (width n - i) : R)

private theorem tail_splitR {R : Type*} [CommSemiring R] (n : ℕ) (m : R) (hn : n ≠ 0) :
    rowEvalR n m =
      (width (remainder n) : R) * (gap n : R) * rowEvalR (remainder n) m +
        (∑ i ∈ Finset.range (width (remainder n)),
          m ^ i * (P (b2 (remainder n)) (width (remainder n) + 1 - i) : R)) +
        m ^ width (remainder n) := by
  let q := remainder n
  have hw : width n = width q + 1 := by unfold width; rw [wt_remainder hn] <;> omega
  have hpk (i : ℕ) (hi : i < width q) :
      P n (width q + 1 - i) =
        width q * gap n * P q (width q - i) + P (b2 q) (width q + 1 - i) := by
    have hd : width q + 1 - i - 1 = width q - i := by omega
    rw [p_step hn (by omega), hd]
  unfold rowEvalR
  rw [hw, Finset.sum_range_succ, Nat.add_sub_cancel_left, p_one, Nat.cast_one, mul_one]
  congr 1
  calc
    _ = ∑ i ∈ Finset.range (width q),
        (((width q : R) * (gap n : R)) * (m ^ i * (P q (width q - i) : R)) +
          m ^ i * (P (b2 q) (width q + 1 - i) : R)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hpk i (Finset.mem_range.mp hi), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mul_add]
          ac_rfl
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem rowFlipR {R : Type*} [CommSemiring R] {n : ℕ} {m : R} (hn : n ≠ 0)
    (hw : wt (b2 (remainder n)) = wt (remainder n) + 1) :
    rowEvalR n m =
      (width (remainder n) : R) * (gap n : R) * rowEvalR (remainder n) m +
        rowEvalR (b2 (remainder n)) m := by
  have ht : width (b2 (remainder n)) = width (remainder n) + 1 := by unfold width; omega
  rw [tail_splitR n m hn]
  conv_rhs => rw [show rowEvalR (b2 (remainder n)) m =
      (∑ i ∈ Finset.range (width (remainder n)),
        m ^ i * (P (b2 (remainder n)) (width (remainder n) + 1 - i) : R)) +
      m ^ width (remainder n) by
        unfold rowEvalR
        rw [ht, Finset.sum_range_succ, Nat.add_sub_cancel_left, p_one, Nat.cast_one, mul_one]]
  ac_rfl

theorem rowFixedR {R : Type*} [CommSemiring R] {n : ℕ} {m : R} (hn : n ≠ 0)
    (hf : b2 (remainder n) = remainder n) :
    rowEvalR n m =
      ((width (remainder n) : R) * (gap n : R) + m) * rowEvalR (remainder n) m := by
  let q := remainder n
  have hshift :
      (∑ i ∈ Finset.range (width q), m ^ i * (P q (width q + 1 - i) : R)) +
          m ^ width q = m * rowEvalR q m := by
    calc
      _ = ∑ i ∈ Finset.range (width q + 1), m ^ i * (P q (width q + 1 - i) : R) := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, p_one, Nat.cast_one, mul_one]
      _ = _ := by
        have hp : P q (width q + 1) = 0 := p_above (Nat.lt_succ_self _)
        rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, hp, Nat.cast_zero, mul_zero, add_zero]
        unfold rowEvalR
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [pow_succ', Nat.add_sub_add_right] <;> ac_rfl
  rw [tail_splitR n m hn, hf, add_assoc, hshift, add_mul]

theorem rowFlip {n m : ℕ} (hn : n ≠ 0)
    (hw : wt (b2 (remainder n)) = wt (remainder n) + 1) :
    rowEval n m =
      width (remainder n) * gap n * rowEval (remainder n) m +
        rowEval (b2 (remainder n)) m := by
  simpa only [rowEval, rowEvalR, Nat.cast_id] using (rowFlipR (m := m) hn hw)

theorem rowFixed {n m : ℕ} (hn : n ≠ 0)
    (hf : b2 (remainder n) = remainder n) :
    rowEval n m =
      (width (remainder n) * gap n + m) * rowEval (remainder n) m := by
  simpa only [rowEval, rowEvalR, Nat.cast_id] using (rowFixedR (m := m) hn hf)

end OMA.A358631Row


namespace OMA.A358631Row

open OMA.S_oeis_a358631
open scoped BigOperators

def F (n m : ℕ) : ℕ := S (V n) m

theorem F_as_A347205 (n m : ℕ) :
    F n m = A347205 (2 ^ m * (2 * n + 1)) := by
  exact congrFun (v_odd n).symm m

theorem F_zero (n : ℕ) : F n 0 = A347205 n := by simp [F, S, V]

private theorem highBit_operator {n : ℕ} (hn : n ≠ 0) :
    V n =
      fun m => gap n * V (remainder n) m + wordSeq (Nat.digits 2 (remainder n)) id m := by
  have hd := (highBit_digits hn).2.2.2
  change Nat.digits 2 n =
    Nat.digits 2 (remainder n) ++ List.replicate (Nat.log 2 n - b1 n) 0 ++ [1] at hd
  rw [← wordSeq_digits n, hd, List.append_assoc, wordSeq_append, wordSeq_append]
  have hseq :
      wordSeq (List.replicate (Nat.log 2 n - b1 n) 0) (wordSeq [1] (fun _ => 1)) =
        fun m => gap n * 1 + id m := by
    funext m
    rw [wordSeq_zeros]
    simp [wordSeq, U, S, gap] <;> omega
  rw [hseq, wordSeq_add, wordSeq_mul, wordSeq_digits]

private theorem F_flip {n : ℕ} (hn : n ≠ 0) (xs : List ℕ) (h : ℕ)
    (hd : Nat.digits 2 (remainder n) = xs ++ 0 :: List.replicate h 1)
    (hd' : Nat.digits 2 (b2 (remainder n)) = xs ++ 1 :: List.replicate h 1) (m : ℕ) :
    F n m = gap n * F (remainder n) m + F (b2 (remainder n)) m := by
  have hseq : wordSeq (Nat.digits 2 (remainder n)) id = V (b2 (remainder n)) := by
    rw [hd, wordSeq_flip_first_zero, ← hd', wordSeq_digits]
  unfold F
  rw [highBit_operator hn, hseq, S_add, S_mul]

private theorem F_fixed {n : ℕ} (hn : n ≠ 0)
    (hd : Nat.digits 2 (remainder n) = List.replicate (wt (remainder n)) 1) (m : ℕ) :
    width (remainder n) * F n m =
      (width (remainder n) * gap n + m) * F (remainder n) m := by
  have hs : width (remainder n) * S (wordSeq (Nat.digits 2 (remainder n)) id) m =
      m * S (V (remainder n)) m := by
    have ht := ones_id_scaled (wt (remainder n)) m
    rw [← hd, wordSeq_digits] at ht
    exact ht
  unfold F
  rw [highBit_operator hn, S_add, S_mul, mul_add, hs, add_mul]
  ring

theorem rowEval_as_F (n m : ℕ) : rowEval n m = (wt n + 1).factorial * F n m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [rowEval, width, wt, P, Pf, F, S, V, a_zero, Finset.sum_range_succ] <;> omega
    let q := remainder n
    have hq : q < n := (highBit_digits hn).2.1
    have hq' : b2 q < n := by
      have hbd := (b2_digits q).1
      have hqd : (Nat.digits 2 q).length ≤ Nat.log 2 n :=
        (Nat.digits_length_le_iff (b := 2) (by decide) q).2 (highBit_digits hn).1
      exact hbd.trans_le ((Nat.pow_le_pow_right (n := 2) (by decide) hqd).trans
        (Nat.pow_log_le_self 2 hn))
    have hnwt : wt n = wt q + 1 := wt_remainder hn
    have hfactor : (wt n + 1).factorial = width q * (wt q + 1).factorial := by
      rw [hnwt, Nat.factorial_succ]
      rfl
    rcases (b2_digits q).2 with ⟨hfixed, hd⟩ | ⟨xs, h, -, hd, hd'⟩
    · rw [rowFixed hn hfixed, ih _ hq, hfactor]
      have hs := F_fixed hn hd m
      change width q * F n m = (width q * gap n + m) * F q m at hs
      calc
        _ = (wt q + 1).factorial * ((width q * gap n + m) * F q m) := by ring
        _ = _ := by rw [← hs]; ring
    · have hw := wt_flip xs h hd hd'
      have he : (wt (b2 q) + 1).factorial = (wt n + 1).factorial := by rw [hw, hnwt]
      rw [rowFlip hn hw, ih _ hq, ih _ hq', F_flip hn xs h hd hd' m, he, hfactor]
      ring

theorem row_reindex {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.Icc 1 (width n), f (i - 1) (T n i)) =
      ∑ j ∈ Finset.range (width n), f j (P n (width n - j)) := by
  apply Finset.sum_bij (fun i _ => i - 1)
  · intro i hi
    have hb := Finset.mem_Icc.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj h
    have hb := Finset.mem_Icc.mp hi
    have hc := Finset.mem_Icc.mp hj
    omega
  · intro j hj
    have hb := Finset.mem_range.mp hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    have hb := Finset.mem_Icc.mp hi
    have hs : wt n + 3 - i = width n - (i - 1) := by
      unfold width
      omega
    simp only [T, hs]

theorem row_identity (m n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (wt n + 2), m ^ (i - 1) * T n i =
      (wt n + 1).factorial * A347205 (2 ^ m * (2 * n + 1)) := by
  change (∑ i ∈ Finset.Icc 1 (width n), m ^ (i - 1) * T n i) = _
  rw [row_reindex n (fun i c => m ^ i * c)]
  change rowEval n m = _
  rw [rowEval_as_F, F_as_A347205]

theorem first_column (n : ℕ) : T n 1 = (wt n + 1).factorial * A347205 n := by
  have h := rowEval_as_F n 0
  rw [F_zero] at h
  have hw : width n = (wt n + 1) + 1 := by rfl
  calc
    T n 1 = rowEval n 0 := by
      unfold rowEval
      rw [hw, Finset.sum_range_succ']
      have hs : (∑ i ∈ Finset.range (wt n + 1), 0 ^ (i + 1) *
          P n ((wt n + 1 + 1) - (i + 1))) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [zero_pow (Nat.succ_ne_zero i)]
      rw [hs]
      simp [T]
    _ = _ := h

/-- A form of the row sum with both variables in the binomial aggregation convenient. -/
theorem row_total (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (wt n + 2), T n i = (wt n + 1).factorial * F n 1 := by
  rw [F_as_A347205]
  simpa only [one_pow, one_mul] using row_identity 1 n

end OMA.A358631Row

namespace OMA.A358631Row

open OMA.S_oeis_a358631
open scoped BigOperators

private theorem row_eval_minus_one (n : ℕ) : rowEvalR n (-1 : ℤ) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num [rowEvalR, width, wt, P, Pf, Finset.sum_range_succ]
    obtain ⟨hq, hq'⟩ := bounds hn
    rcases (b2_digits (remainder n)).2 with hfix | ⟨xs, h, -, hd, hd'⟩
    · rw [rowFixedR hn hfix.1, ih _ hq, mul_zero]
    · rw [rowFlipR hn (wt_flip xs h hd hd'), ih _ hq, ih _ hq', mul_zero, add_zero]

theorem alternating_row (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (wt n + 2), (-1 : ℤ) ^ i * (T n i : ℤ) = 0 := by
  have h := row_eval_minus_one n
  unfold rowEvalR at h
  rw [← row_reindex n (fun i a => (-1 : ℤ) ^ i * (a : ℤ))] at h
  change (∑ i ∈ Finset.Icc 1 (width n), (-1 : ℤ) ^ i * (T n i : ℤ)) = 0
  calc
    _ = -(∑ i ∈ Finset.Icc 1 (width n), (-1 : ℤ) ^ (i - 1) * (T n i : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hp : i - 1 + 1 = i := by have := (Finset.mem_Icc.mp hi).1; omega
      have hpower : (-1 : ℤ) ^ i = - ((-1 : ℤ) ^ (i - 1)) := by
        calc
          _ = (-1 : ℤ) ^ (i - 1 + 1) := by rw [hp]
          _ = _ := by rw [pow_succ]; ring
      rw [hpower, neg_mul]
    _ = _ := by rw [h, neg_zero]

end OMA.A358631Row

namespace OMA.A358631Aggregate

open scoped BigOperators

private def C (n r : ℕ) : ℤ := n.choose r

private theorem pascal (n r : ℕ) : C (n + 1) (r + 1) = C n r + C n (r + 1) := by
  unfold C
  exact_mod_cast Nat.choose_succ_succ' n r

private theorem choose_next (n r : ℕ) :
    ((n : ℤ) + 1) * C n r = ((r : ℤ) + 1) * C (n + 1) (r + 1) := by
  unfold C
  exact_mod_cast (Nat.add_one_mul_choose_eq n r).trans (Nat.mul_comm _ _)

private theorem choose_right (n r : ℕ) :
    ((r : ℤ) + 1) * C n (r + 1) = ((n : ℤ) - r) * C n r := by
  by_cases h : r ≤ n
  · unfold C
    have he := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq n r)
    push_cast [Nat.cast_sub h] at he
    simpa only [mul_comm] using he
  · have hr : n < r := Nat.lt_of_not_ge h
    unfold C
    rw [Nat.choose_eq_zero_of_lt hr, Nat.choose_eq_zero_of_lt (by omega : n < r + 1)]
    simp

private theorem shifted_hockey (n r m : ℕ) :
    (∑ j ∈ Finset.range m, C (n + j) r) = C (n + m) (r + 1) - C n (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, pascal]
      ring

private theorem weighted_hockey (n r m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), ((j : ℤ) + 1) * C (n + j + 1) r) =
      ((r : ℤ) + 1) * (C (n + m + 3) (r + 2) - C (n + 2) (r + 2)) -
      ((n : ℤ) + 1) * (C (n + m + 2) (r + 1) - C (n + 1) (r + 1)) := by
  calc
    _ = ∑ j ∈ Finset.range (m + 1),
        (((r : ℤ) + 1) * C (n + j + 2) (r + 1) - ((n : ℤ) + 1) * C (n + j + 1) r) := by
      apply Finset.sum_congr rfl
      intro j _
      have h := choose_next (n + j + 1) r
      push_cast at h
      linear_combination h
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h₁ := shifted_hockey (n + 2) (r + 1) (m + 1)
      have h₂ := shifted_hockey (n + 1) r (m + 1)
      rw [show (∑ j ∈ Finset.range (m + 1), C (n + j + 2) (r + 1)) =
          C (n + m + 3) (r + 2) - C (n + 2) (r + 2) by
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, show (1 + 1 : ℕ) = 2 by decide,
          show (1 + 2 : ℕ) = 3 by decide] using h₁,
        show (∑ j ∈ Finset.range (m + 1), C (n + j + 1) r) =
          C (n + m + 2) (r + 1) - C (n + 1) (r + 1) by
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, show (1 + 1 : ℕ) = 2 by decide] using h₂]

def B (n r m : ℕ) : ℤ := ((m : ℤ) + 1) * r.factorial * C n r * C (n + m + 1) r

theorem B_zero_row (r m : ℕ) : B 0 r m = if r = 0 then (m : ℤ) + 1 else 0 := by
  cases r <;> simp [B, C]

theorem B_zero_weight (n m : ℕ) : B n 0 m = (m : ℤ) + 1 := by simp [B, C]

theorem B_succ (n r m : ℕ) :
    B (n + 1) (r + 1) m =
      B n (r + 1) (m + 1) - B n (r + 1) 0 +
        ((r : ℤ) + 2) * ∑ j ∈ Finset.range (m + 1), B n r j := by
  have hsum : (∑ j ∈ Finset.range (m + 1), B n r j) =
      ((r.factorial : ℤ) * C n r) *
        ∑ j ∈ Finset.range (m + 1), ((j : ℤ) + 1) * C (n + j + 1) r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold B
    ring
  rw [hsum, weighted_hockey]
  unfold B
  rw [pascal]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.add_zero]
  have hm := choose_next (n + m + 2) (r + 1)
  have hz := choose_next (n + 1) (r + 1)
  have hr := choose_right n r
  push_cast at hm hz
  rw [show n + 1 + m + 1 = n + m + 2 by omega, show n + (m + 1) + 1 = n + m + 2 by omega]
  simp only [pascal n r] at hz ⊢
  linear_combination (((r : ℤ) + 1) * (r.factorial : ℤ) * C n r) * (hm - hz) -
    ((r.factorial : ℤ) * (C (n + m + 2) (r + 1) - (C n r + C n (r + 1)))) * hr

end OMA.A358631Aggregate

namespace OMA.A358631Aggregate

open scoped BigOperators

private def Q (n r : ℕ) : ℚ := n.choose r

private theorem q_pascal (n r : ℕ) : Q (n + 1) (r + 1) = Q n r + Q n (r + 1) := by
  unfold Q
  exact_mod_cast Nat.choose_succ_succ' n r

private theorem q_choose_right (n r : ℕ) :
    ((r : ℚ) + 1) * Q n (r + 1) = ((n : ℚ) - r) * Q n r := by
  by_cases h : r ≤ n
  · unfold Q
    have he := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n r)
    push_cast [Nat.cast_sub h] at he
    simpa only [mul_comm] using he
  · have hr : n < r := Nat.lt_of_not_ge h
    unfold Q
    rw [Nat.choose_eq_zero_of_lt hr, Nat.choose_eq_zero_of_lt (by omega : n < r + 1)]
    simp

private theorem coefficient_step (n j : ℕ) :
    ((n : ℚ) + 2) * Q (n + 4) (j + 2) =
      (2 * (n : ℚ) + 5) * Q (n + 3) (j + 2) - ((n : ℚ) + 3) * Q (n + 2) (j + 2) +
        (j : ℚ) * Q (n + 3) (j + 1) := by
  rw [q_pascal (n + 3) (j + 1), q_pascal (n + 2) (j + 1), q_pascal (n + 2) j]
  have h := q_choose_right (n + 2) j
  push_cast at h
  linear_combination -h

private def term (n j : ℕ) : ℚ := Q (n + 2) (j + 2) / j.factorial

private def shifted (n j : ℕ) : ℚ := (j : ℚ) * Q (n + 3) (j + 1) / j.factorial

private def lr (n : ℕ) : ℚ := ∑ j ∈ Finset.range (n + 1), term n j

private theorem term_zero {n j : ℕ} (h : n < j) : term n j = 0 := by
  simp [term, Q, Nat.choose_eq_zero_of_lt (by omega : n + 2 < j + 2)]

private theorem padded_sum {n N : ℕ} (h : n + 1 ≤ N) :
    (∑ j ∈ Finset.range N, term n j) = lr n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega,
        Finset.sum_range_succ, ih, term_zero (by omega), add_zero]

private theorem shifted_succ (n j : ℕ) : shifted n (j + 1) = term (n + 1) j := by
  unfold shifted term
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have ha : (j : ℚ) + 1 ≠ 0 := by positivity
  have hb : (j.factorial : ℚ) ≠ 0 := by positivity
  field_simp [ha, hb]

private theorem term_step (n j : ℕ) :
    ((n : ℚ) + 2) * term (n + 2) j =
      (2 * (n : ℚ) + 5) * term (n + 1) j - ((n : ℚ) + 3) * term n j +
        shifted n j := by
  simp only [term, shifted, div_eq_mul_inv]
  linear_combination (j.factorial : ℚ)⁻¹ * (coefficient_step n j)

private theorem row_step (n : ℕ) :
    ((n : ℚ) + 2) * lr (n + 2) =
      (2 * (n : ℚ) + 6) * lr (n + 1) - ((n : ℚ) + 3) * lr n := by
  have hs : (∑ j ∈ Finset.range (n + 3), shifted n j) = lr (n + 1) := by
    rw [Finset.sum_range_succ', show shifted n 0 = 0 by simp [shifted], add_zero]
    unfold lr
    apply Finset.sum_congr rfl
    intro j _
    exact shifted_succ n j
  have h := congrArg (fun f : ℕ → ℚ => ∑ j ∈ Finset.range (n + 3), f j) (funext (term_step n))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [padded_sum (by omega : n + 2 + 1 ≤ n + 3),
    padded_sum (by omega : n + 1 + 1 ≤ n + 3),
    padded_sum (by omega : n + 1 ≤ n + 3), hs] at h
  linear_combination h

def D (n : ℕ) : ℚ := n.factorial * lr n

theorem D_zero : D 0 = 1 := by norm_num [D, lr, term, Q, Nat.choose]

theorem D_one : D 1 = 4 := by
  norm_num [D, lr, term, Q, Nat.choose, Finset.sum_range_succ]

theorem D_step (n : ℕ) :
    D (n + 2) = (2 * (n : ℚ) + 6) * D (n + 1) -
      ((n : ℚ) + 1) * ((n : ℚ) + 3) * D n := by
  simp only [D, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linear_combination (((n : ℚ) + 1) * (n.factorial : ℚ)) * (row_step n)

end OMA.A358631Aggregate

namespace OMA.A358631Aggregate

open scoped BigOperators
open OMA.S_oeis_a358631 (wt)
open OMA.A358631Row (S U V v_zero v_even v_odd)

private def F (k m : ℕ) : ℤ := S (V k) m

private theorem f_zero (m : ℕ) : F 0 m = (m : ℤ) + 1 := by
  simp [F, v_zero, S]

private theorem f_even (k m : ℕ) :
    F (2 * k) m = F k (m + 1) - F k 0 := by
  have h : S (V (2 * k)) m + S (V k) 0 = S (V k) (m + 1) := by
    rw [v_even]
    simp only [S, U, Finset.sum_range_one]
    exact (Finset.sum_range_succ' (V k) (m + 1)).symm
  unfold F
  exact eq_sub_of_add_eq (by exact_mod_cast h)

private theorem f_odd (k m : ℕ) :
    F (2 * k + 1) m = ∑ j ∈ Finset.range (m + 1), F k j := by
  simp only [F, v_odd, S, Nat.cast_sum]

private theorem wt_even (k : ℕ) : wt (2 * k) = wt k := by
  by_cases hk : k = 0
  · simp [hk]
  unfold wt
  have hn : 2 * k ≠ 0 := by omega
  rw [Nat.digits_eq_cons_digits_div (by decide) hn]
  simp only [show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega,
    List.sum_cons, zero_add]

private theorem wt_odd (k : ℕ) : wt (2 * k + 1) = wt k + 1 := by
  unfold wt
  have hn : 2 * k + 1 ≠ 0 := by omega
  rw [Nat.digits_eq_cons_digits_div (by decide) hn]
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega,
    List.sum_cons]
  omega

private theorem sum_pair (g : ℕ → ℤ) (N : ℕ) :
    (∑ j ∈ Finset.range (2 * N), g j) =
      ∑ k ∈ Finset.range N, (g (2 * k) + g (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

private def indicatorRow (r m k : ℕ) : ℤ :=
  if wt k = r then ((r+1).factorial : ℤ) * F k m else 0

private def layer (n r m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (2 ^ n), indicatorRow r m k

private theorem indicator_even (r m k : ℕ) :
    indicatorRow r m (2*k) = indicatorRow r (m+1) k - indicatorRow r 0 k := by
  simp only [indicatorRow, wt_even, f_even]
  split_ifs <;> ring

private theorem indicator_odd_zero (m k : ℕ) :
    indicatorRow 0 m (2*k+1) = 0 := by
  simp [indicatorRow, wt_odd]

private theorem indicator_odd (r m k : ℕ) :
    indicatorRow (r+1) m (2*k+1) =
      ((r:ℤ)+2) * ∑ j ∈ Finset.range (m+1), indicatorRow r j k := by
  simp only [indicatorRow, wt_odd, Nat.add_right_cancel_iff, f_odd]
  by_cases hr : wt k = r
  · simp only [hr, if_true, ← Finset.mul_sum, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  · simp [hr]

private theorem layer_zero (r m : ℕ) :
    layer 0 r m = if r = 0 then (m : ℤ) + 1 else 0 := by
  cases r <;> simp [layer, indicatorRow, wt, f_zero]

private theorem layer_next (n r m : ℕ) :
    layer (n+1) (r+1) m =
      layer n (r+1) (m+1) - layer n (r+1) 0 +
        ((r:ℤ)+2) * ∑ j ∈ Finset.range (m+1), layer n r j := by
  simp only [layer, pow_succ, mul_comm (2 ^ n) 2, sum_pair, indicator_even, indicator_odd,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (2 ^ n)) (t := Finset.range (m+1))]

private theorem layer_zero_weight (n m : ℕ) : layer n 0 m = (m : ℤ)+1 := by
  induction n generalizing m with
  | zero => simp [layer_zero]
  | succ n ih =>
      simp only [layer, pow_succ, mul_comm (2 ^ n) 2, sum_pair, indicator_even, indicator_odd_zero,
        add_zero, Finset.sum_sub_distrib]
      change layer n 0 (m+1) - layer n 0 0 = _
      rw [ih, ih]
      push_cast
      ring

private theorem layer_closed (n r m : ℕ) : layer n r m = B n r m := by
  induction n generalizing r m with
  | zero => rw [layer_zero, B_zero_row]
  | succ n ih =>
      cases r with
      | zero => rw [layer_zero_weight, B_zero_weight]
      | succ r =>
          rw [layer_next, B_succ]
          simp only [ih]

end OMA.A358631Aggregate

namespace OMA.A358631Aggregate

open scoped BigOperators
open OMA.S_oeis_a358631 (wt T A052852)

private theorem weight_bound {n k : ℕ} (hk : k < 2 ^ n) : wt k ≤ n := by
  induction n generalizing k with
  | zero =>
      have hk0 : k = 0 := by simpa using hk
      simp [hk0, wt]
  | succ n ih =>
      rw [pow_succ] at hk
      have hn : k / 2 < 2 ^ n := by omega
      have hw := ih hn
      by_cases he : k % 2 = 0
      · rw [show k = 2 * (k / 2) by omega, wt_even]
        omega
      · rw [show k = 2 * (k / 2) + 1 by omega, wt_odd]
        omega

private theorem total_layer (n : ℕ) :
    (∑ k ∈ Finset.range (2 ^ n), ((wt k + 1).factorial : ℤ) * F k 1) =
      ∑ r ∈ Finset.range (n+1), B n r 1 := by
  simp only [← layer_closed, layer]
  rw [Finset.sum_comm (s := Finset.range (n+1)) (t := Finset.range (2 ^ n))]
  apply Finset.sum_congr rfl
  intro k hk
  have h : wt k ∈ Finset.range (n + 1) := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (weight_bound (Finset.mem_range.mp hk)))
  simp only [indicatorRow, Finset.sum_ite_eq, if_pos h]

private theorem D_weighted (n : ℕ) :
    D n = ∑ j ∈ Finset.range (n + 1), (j.factorial : ℚ) * Q n j * Q (n+2) j := by
  unfold D lr
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun j => (n.factorial : ℚ) * term n j) (n+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel, term]
  have hchoose : Q (n+2) (n-j+2) = Q (n+2) j := by
    unfold Q
    rw [Nat.choose_symm_of_eq_add (by omega : n+2=(n-j+2)+j)]
  rw [hchoose]
  have hfac : Q n j * (j.factorial : ℚ) * ((n-j).factorial : ℚ) = (n.factorial : ℚ) := by
    unfold Q
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hden : ((n-j).factorial : ℚ) ≠ 0 := by positivity
  rw [← hfac]
  field_simp [hden]

private theorem official_step (n : ℕ) :
    (A052852 (n+3) : ℚ) = (2 * (n : ℚ) + 6) * (A052852 (n+2) : ℚ) -
      ((n : ℚ)+1) * ((n : ℚ)+3) * (A052852 (n+1) : ℚ) := by
  have h : A052852 (n+3) =
      (2 * ((n+1 : ℕ) : ℤ) + 4) * A052852 (n+2) -
        (((n+1 : ℕ) : ℤ)^2 + 2 * ((n+1 : ℕ) : ℤ)) * A052852 (n+1) := rfl
  have h' := congrArg (fun x : ℤ => (x : ℚ)) h
  push_cast at h'
  linear_combination h'

private theorem D_exact (n : ℕ) : D n = (A052852 (n+1) : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      match n with
      | 0 => simpa [A052852] using D_zero
      | 1 => simpa [A052852] using D_one
      | n+2 =>
          rw [D_step, ih (n+1) (by omega), ih n (by omega), official_step]

private theorem binomial_total (n : ℕ) :
    (∑ r ∈ Finset.range (n+1), B n r 1) = 2 * A052852 (n+1) := by
  have h : (∑ r ∈ Finset.range (n+1), ((B n r 1 : ℤ) : ℚ)) = 2 * D n := by
    rw [D_weighted, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    norm_num [B, C, Q] <;> ring
  rw [D_exact] at h
  exact_mod_cast h

theorem official_aggregate (n : ℕ) :
    (∑ k ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.Icc 1 (wt k + 2), (T k j : ℤ)) =
      2 * A052852 (n + 1) := by
  rw [← binomial_total, ← total_layer]
  apply Finset.sum_congr rfl
  intro k _
  have h := OMA.A358631Row.row_total k
  change _ = ((wt k + 1).factorial : ℤ) * (OMA.A358631Row.F k 1 : ℤ)
  exact_mod_cast h

end OMA.A358631Aggregate

theorem OMA.solution : type_of% @OMA.S_oeis_a358631.main := by
  exact ⟨OMA.A358631Row.first_column, OMA.A358631Row.alternating_row,
    OMA.A358631Aggregate.official_aggregate, OMA.A358631Row.row_identity⟩
