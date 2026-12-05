import OMAStatements.S_oeis_a076157
import Mathlib

namespace OMA.S_oeis_a076157

open BigOperators

/-- Evaluate a finite simple continued fraction with a real tail `r`:
`evalCF [] r = r`, `evalCF (a :: rest) r = a + (evalCF rest r)⁻¹`. -/
private noncomputable def evalCF : List ℕ → ℝ → ℝ
  | [], r => r
  | a :: rest, r => (a : ℝ) + (evalCF rest r)⁻¹

/-- If every entry of `L` is `≥ 1` and `r > 1`, then `evalCF L r > 1`. -/
private lemma one_lt_evalCF (L : List ℕ) (hL : ∀ a ∈ L, 1 ≤ a) {r : ℝ} (hr : 1 < r) :
    1 < evalCF L r := by
  induction L with
  | nil => exact hr
  | cons a rest ih =>
      have ha : 1 ≤ a := hL a (by simp)
      have hrest : 1 < evalCF rest r := ih (fun x hx => hL x (by simp [hx]))
      have hinv : 0 < (evalCF rest r)⁻¹ := inv_pos.mpr (by linarith)
      simp only [evalCF]
      have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith

/-- If every entry of `L` is `≥ 1` and `r > 1`, then for every `i < L.length`,
`cfCoeff (evalCF L r) i = L[i]`. -/
private lemma cfCoeff_evalCF (L : List ℕ) (hL : ∀ a ∈ L, 1 ≤ a) {r : ℝ} (hr : 1 < r)
    (i : ℕ) (hi : i < L.length) :
    cfCoeff (evalCF L r) i = (L[i] : ℤ) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
      have hrest : 1 < evalCF rest r := one_lt_evalCF rest (fun x hx => hL x (by simp [hx])) hr
      have hinv_pos : 0 < (evalCF rest r)⁻¹ := inv_pos.mpr (by linarith)
      have hinv_lt : (evalCF rest r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrest
      have hfloor : ⌊evalCF (a :: rest) r⌋ = (a : ℤ) := by
        rw [evalCF, Int.floor_eq_iff]
        push_cast; constructor <;> linarith
      cases i with
      | zero =>
          simp only [cfCoeff, cfStep, hfloor, List.getElem_cons_zero]
      | succ i =>
          have hstep : ∀ k, cfStep (evalCF (a :: rest) r) (k + 1) = cfStep (evalCF rest r) k := by
            intro k
            induction k with
            | zero =>
                rw [cfStep, cfStep, cfStep, hfloor, evalCF]
                push_cast
                rw [add_sub_cancel_left, inv_inv]
            | succ k ihk =>
                rw [cfStep, ihk, cfStep]
          simp only [cfCoeff, hstep, List.getElem_cons_succ]
          exact ih (fun x hx => hL x (by simp [hx])) i (by simpa using hi)

/-- `2 × 2` integer matrix represented as a 4-tuple `(a, b, c, d)` for `[[a, b], [c, d]]`. -/
private abbrev Mat2 := ℤ × ℤ × ℤ × ℤ

private def mMul (X Y : Mat2) : Mat2 :=
  (X.1 * Y.1 + X.2.1 * Y.2.2.1, X.1 * Y.2.1 + X.2.1 * Y.2.2.2,
   X.2.2.1 * Y.1 + X.2.2.2 * Y.2.2.1, X.2.2.1 * Y.2.1 + X.2.2.2 * Y.2.2.2)

private def mId : Mat2 := (1, 0, 0, 1)

private def mTrans (X : Mat2) : Mat2 := (X.1, X.2.2.1, X.2.1, X.2.2.2)

private def mDet (X : Mat2) : ℤ := X.1 * X.2.2.2 - X.2.1 * X.2.2.1

private def mStep (a : ℕ) : Mat2 := ((a : ℤ), 1, 1, 0)

/-- Continuant matrix of a list `L : List ℕ`. -/
private def mCF : List ℕ → Mat2
  | [] => mId
  | a :: rest => mMul (mStep a) (mCF rest)

private lemma mMul_assoc (X Y Z : Mat2) : mMul (mMul X Y) Z = mMul X (mMul Y Z) := by
  rcases X with ⟨a₁, b₁, c₁, d₁⟩; rcases Y with ⟨a₂, b₂, c₂, d₂⟩; rcases Z with ⟨a₃, b₃, c₃, d₃⟩
  simp only [mMul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mMul_id_left (X : Mat2) : mMul mId X = X := by
  rcases X with ⟨a, b, c, d⟩; simp [mMul, mId]

private lemma mMul_id_right (X : Mat2) : mMul X mId = X := by
  rcases X with ⟨a, b, c, d⟩; simp [mMul, mId]

private lemma mCF_append (L₁ L₂ : List ℕ) : mCF (L₁ ++ L₂) = mMul (mCF L₁) (mCF L₂) := by
  induction L₁ with
  | nil => simp [mCF, mMul_id_left]
  | cons a rest ih => simp [mCF, ih, mMul_assoc]

private lemma mTrans_mMul (X Y : Mat2) : mTrans (mMul X Y) = mMul (mTrans Y) (mTrans X) := by
  rcases X with ⟨a₁, b₁, c₁, d₁⟩; rcases Y with ⟨a₂, b₂, c₂, d₂⟩
  simp only [mTrans, mMul, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mCF_reverse (L : List ℕ) : mCF L.reverse = mTrans (mCF L) := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
      rw [List.reverse_cons, mCF_append, ih]
      conv_rhs => rw [mCF, mTrans_mMul]
      have h1 : mCF [a] = mTrans (mStep a) := by simp [mCF, mStep, mMul, mId, mTrans]
      rw [h1]

private lemma mDet_mMul (X Y : Mat2) : mDet (mMul X Y) = mDet X * mDet Y := by
  rcases X with ⟨a₁, b₁, c₁, d₁⟩; rcases Y with ⟨a₂, b₂, c₂, d₂⟩
  simp only [mDet, mMul]; ring

private lemma mDet_mCF (L : List ℕ) : mDet (mCF L) = (-1 : ℤ) ^ L.length := by
  induction L with
  | nil => simp [mCF, mDet, mId]
  | cons a rest ih =>
      rw [mCF, mDet_mMul, ih, List.length_cons, pow_succ]
      simp only [mDet, mStep]; ring

/-- Nonnegativity of entries of `mCF L`. -/
private lemma mCF_nonneg (L : List ℕ) :
    0 ≤ (mCF L).1 ∧ 0 ≤ (mCF L).2.1 ∧ 0 ≤ (mCF L).2.2.1 ∧ 0 ≤ (mCF L).2.2.2 := by
  induction L with
  | nil => simp [mCF, mId]
  | cons a rest ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      simp only [mCF, mMul, mStep]
      refine ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- Positivity of `q = (mCF L).2.2.1` when `L` is nonempty and all entries are `≥ 1`. -/
private lemma mCF_q_pos (L : List ℕ) (hL : ∀ a ∈ L, 1 ≤ a) (hne : L ≠ []) :
    1 ≤ (mCF L).1 ∧ 1 ≤ (mCF L).2.2.1 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
      have ha : 1 ≤ a := hL a (by simp)
      cases rest with
      | nil =>
          simp only [mCF, mMul, mStep, mId]
          omega
      | cons b rest' =>
          obtain ⟨hp, hq⟩ := ih (fun x hx => hL x (by simp [hx])) (by simp)
          rw [mCF]
          simp only [mMul, mStep]
          have hnn := mCF_nonneg (b :: rest')
          refine ⟨by nlinarith, by omega⟩

/-- Möbius evaluation: `evalCF L r = (p * r + p') / (q * r + q')` for `r > 0` and positive `L`. -/
private lemma evalCF_eq_mobius (L : List ℕ) (hL : ∀ a ∈ L, 1 ≤ a) {r : ℝ} (hr : 0 < r) :
    evalCF L r =
      (((mCF L).1 : ℝ) * r + ((mCF L).2.1 : ℝ)) /
      (((mCF L).2.2.1 : ℝ) * r + ((mCF L).2.2.2 : ℝ)) := by
  induction L with
  | nil =>
      simp only [evalCF, mCF, mId, Int.cast_one, Int.cast_zero, one_mul, add_zero, zero_mul, zero_add, div_one]
  | cons a rest ih =>
      have hrest : evalCF rest r = _ := ih (fun x hx => hL x (by simp [hx]))
      have hnn := mCF_nonneg rest
      have hp_pos : 0 < ((mCF rest).1 : ℝ) * r + ((mCF rest).2.1 : ℝ) := by
        cases rest with
        | nil => simp [mCF, mId]; exact hr
        | cons b rest' =>
            have h1 := (mCF_q_pos (b :: rest') (fun x hx => hL x (by simp [hx])) (by simp)).1
            have h2 : (0 : ℝ) ≤ ((mCF (b :: rest')).2.1 : ℝ) := by exact_mod_cast hnn.2.1
            have h1R : (1 : ℝ) ≤ ((mCF (b :: rest')).1 : ℝ) := by exact_mod_cast h1
            nlinarith
      have hq_pos : 0 < ((mCF rest).2.2.1 : ℝ) * r + ((mCF rest).2.2.2 : ℝ) := by
        cases rest with
        | nil => simp [mCF, mId]
        | cons b rest' =>
            have h1 := (mCF_q_pos (b :: rest') (fun x hx => hL x (by simp [hx])) (by simp)).2
            have h2 : (0 : ℝ) ≤ ((mCF (b :: rest')).2.2.2 : ℝ) := by exact_mod_cast hnn.2.2.2
            have h1R : (1 : ℝ) ≤ ((mCF (b :: rest')).2.2.1 : ℝ) := by exact_mod_cast h1
            nlinarith
      simp only [evalCF, hrest, mCF, mMul, mStep]
      push_cast
      rw [inv_div, add_div' _ _ _ hp_pos.ne']
      congr 1 <;> ring

/-- **Shallit's Folding Matrix Identity**:
If `L = 1 :: mid ++ [last]` where `mid` has odd length and `c ≥ 2`, `last ≥ 2`, then
letting `M(L) = (p, p', q, q')` and `L' = L ++ [c - 1, 1, last - 1] ++ mid.reverse`,
we have `(mCF L').1 = c * p * q + 1`, `(mCF L').2.2.1 = c * q^2`, and `(mCF L').2.2.2 ≤ c * q^2`. -/
private lemma shallit_fold_matrix (mid : List ℕ) (hodd : Odd mid.length)
    (last c : ℕ) (hlast : 2 ≤ last) (hc : 2 ≤ c) :
    let L := 1 :: mid ++ [last]
    let L' := L ++ [c - 1, 1, last - 1] ++ mid.reverse
    (mCF L').1 = (c : ℤ) * (mCF L).1 * (mCF L).2.2.1 + 1 ∧
    (mCF L').2.2.1 = (c : ℤ) * (mCF L).2.2.1 ^ 2 := by
  intro L L'
  have hL : L = [1] ++ mid ++ [last] := rfl
  have hL' : L' = [1] ++ mid ++ ([last] ++ [c - 1, 1, last - 1]) ++ mid.reverse := by
    simp only [L', L, List.cons_append, List.nil_append, List.append_assoc]
  rw [hL', mCF_append, mCF_append, mCF_append, mCF_reverse]
  have hdetV : mDet (mCF mid) = -1 := by
    rw [mDet_mCF, Odd.neg_one_pow hodd]
  have hLmat : mCF L = mMul (mMul (mCF [1]) (mCF mid)) (mCF [last]) := by
    rw [hL, mCF_append, mCF_append]
  rw [hLmat]
  rcases hm : mCF mid with ⟨v1, v2, v3, v4⟩
  rw [hm] at hdetV
  simp only [mDet] at hdetV
  have hlastZ : ((last - 1 : ℕ) : ℤ) = (last : ℤ) - 1 := by omega
  have hcZ : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
  simp only [mCF, mStep, mMul, mId, mTrans, List.cons_append, List.nil_append, hlastZ, hcZ]
  constructor
  · linear_combination -hdetV
  · ring

/-- The recursive sequence of finite continued fractions `Lseq n` (`n ≥ 1`), where `Lseq n`
is the exact continued fraction of `S_{n + 2} = ∑_{k=0}^{n+2} 1 / 2^(k!)`!
- `Lseq 1 = [1, 3, 1, 3, 4]` (length `5 = 3 * 2^1 - 1`, `p/q = 81/64 = S_3`)
- `Lseq (n + 1) = Lseq n ++ [c_n - 1, 1, last - 1] ++ mid.reverse` where `c_n = 2^((n+1)*(n+2)!)`. -/
private def Lmid : ℕ → List ℕ
  | 0 => [3, 1, 3]
  | n + 1 =>
      let last := if n = 0 then 4 else 3
      let c := 2 ^ ((n + 2) * Nat.factorial (n + 3))
      Lmid n ++ [last, c - 1, 1, last - 1] ++ (Lmid n).reverse.dropLast

private def Llast (n : ℕ) : ℕ := if n = 0 then 4 else 3

private def Lseq (n : ℕ) : List ℕ := 1 :: Lmid n ++ [Llast n]

/-- Every `Lmid n` starts with `3`! -/
private lemma Lmid_head (n : ℕ) : ∃ t, Lmid n = 3 :: t := by
  induction n with
  | zero => exact ⟨[1, 3], rfl⟩
  | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t ++ [if n = 0 then 4 else 3, 2 ^ ((n + 2) * Nat.factorial (n + 3)) - 1, 1,
        (if n = 0 then 4 else 3) - 1] ++ (3 :: t).reverse.dropLast, ?_⟩
      simp only [Lmid, ht, List.cons_append]

/-- `(Lmid n).reverse = (Lmid n).reverse.dropLast ++ [3]`. -/
private lemma Lmid_reverse_eq (n : ℕ) :
    (Lmid n).reverse = (Lmid n).reverse.dropLast ++ [3] := by
  obtain ⟨t, ht⟩ := Lmid_head n
  rw [ht, List.reverse_cons, List.dropLast_concat]

/-- Exact recurrence for `Lseq`: `Lseq (n + 1) = Lseq n ++ [c_n - 1, 1, Llast n - 1] ++ (Lmid n).reverse`! -/
private lemma Lseq_succ (n : ℕ) :
    Lseq (n + 1) = Lseq n ++ [2 ^ ((n + 2) * Nat.factorial (n + 3)) - 1, 1, Llast n - 1] ++ (Lmid n).reverse := by
  have hrev := Lmid_reverse_eq n
  simp only [Lseq, Lmid, Llast, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    List.cons_append, List.nil_append, List.append_assoc]
  rw [hrev, List.dropLast_concat]

/-- Length of `Lmid n` is `3 * 2^(n + 1) - 3`, hence odd and `(Lseq n).length = 3 * 2^(n + 1) - 1`. -/
private lemma Lmid_length (n : ℕ) : (Lmid n).length = 3 * 2 ^ (n + 1) - 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hrev := Lmid_reverse_eq n
      have hdl : ((Lmid n).reverse.dropLast).length = (Lmid n).length - 1 := by
        have := congrArg List.length hrev
        simp only [List.length_reverse, List.length_append, List.length_singleton] at this
        omega
      have hge : 3 ≤ 3 * 2 ^ (n + 1) := by
        have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      simp only [Lmid, List.length_append, List.length_cons, List.length_nil, hdl, ih]
      change 3 * 2 ^ (n + 1) - 3 + 4 + (3 * 2 ^ (n + 1) - 3 - 1) = 3 * 2 ^ (n + 2) - 3
      rw [pow_succ 2 (n + 1)]; omega

private lemma Lseq_length (n : ℕ) : (Lseq n).length = 3 * 2 ^ (n + 1) - 1 := by
  simp [Lseq, Lmid_length]
  have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- All entries of `Lseq n` are `≥ 1`. -/
private lemma Lseq_pos (n : ℕ) : ∀ a ∈ Lseq n, 1 ≤ a := by
  induction n with
  | zero =>
      intro a ha
      simp only [Lseq, Lmid, Llast, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
      rcases ha with (rfl | rfl | rfl | rfl) | rfl <;> norm_num
  | succ n ih =>
      rw [Lseq_succ]
      intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at ha
      rcases ha with (ha | rfl | rfl | rfl) | ha
      · exact ih a ha
      · have h1 : 2 ≤ 2 ^ ((n + 2) * Nat.factorial (n + 3)) :=
          Nat.le_self_pow (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _)) 2
        omega
      · norm_num
      · simp only [Llast]; split_ifs <;> norm_num
      · exact ih a (by simp [Lseq, ha])

/-- Partial sum `S_m = ∑_{k=0}^m 1 / 2^(k!)`. -/
private noncomputable def partSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / (2 : ℝ) ^ (Nat.factorial k)

/-- Key invariant: `mCF (Lseq n)` has `(p, q) = (num, 2^((n+3)!))` with `p / q = partSum (n + 3)`! -/
private lemma mCF_Lseq_eq (n : ℕ) :
    (mCF (Lseq n)).2.2.1 = (2 : ℤ) ^ (Nat.factorial (n + 3)) ∧
    ((mCF (Lseq n)).1 : ℝ) / ((mCF (Lseq n)).2.2.1 : ℝ) = partSum (n + 3) := by
  induction n with
  | zero =>
      have hM : mCF (Lseq 0) = (81, 19, 64, 15) := by decide
      rw [hM]
      constructor
      · norm_num
      · simp only [partSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        norm_num [Nat.factorial]
  | succ n ih =>
      obtain ⟨hq, hrat⟩ := ih
      have hodd : Odd (Lmid n).length := by
        rw [Lmid_length]
        refine ⟨3 * 2 ^ n - 2, ?_⟩
        have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ]; omega
      have hlast : 2 ≤ Llast n := by simp [Llast]; split_ifs <;> norm_num
      have hc2 : 2 ≤ 2 ^ ((n + 2) * Nat.factorial (n + 3)) :=
        Nat.le_self_pow (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _)) 2
      have hfold := shallit_fold_matrix (Lmid n) hodd (Llast n) (2 ^ ((n + 2) * Nat.factorial (n + 3))) hlast hc2
      dsimp only at hfold
      rw [← Lseq, ← Lseq_succ] at hfold
      have hexp : (n + 2) * Nat.factorial (n + 3) + 2 * Nat.factorial (n + 3) = Nat.factorial (n + 4) := by
        rw [Nat.factorial_succ (n + 3)]; ring
      have hq' : (mCF (Lseq (n + 1))).2.2.1 = (2 : ℤ) ^ (Nat.factorial (n + 4)) := by
        rw [hfold.2, hq, ← pow_mul, mul_comm (Nat.factorial (n + 3)) 2, Nat.cast_pow, Nat.cast_ofNat,
            ← pow_add, hexp]
      refine ⟨hq', ?_⟩
      rw [hfold.1, hfold.2]
      have hqR : ((mCF (Lseq n)).2.2.1 : ℝ) = (2 : ℝ) ^ (Nat.factorial (n + 3)) := by
        exact_mod_cast hq
      have hq0 : ((mCF (Lseq n)).2.2.1 : ℝ) ≠ 0 := by rw [hqR]; positivity
      have hc0 : (2 : ℝ) ^ ((n + 2) * Nat.factorial (n + 3)) ≠ 0 := by positivity
      have hden_eq : (2 : ℝ) ^ ((n + 2) * Nat.factorial (n + 3)) *
          ((mCF (Lseq n)).2.2.1 : ℝ) ^ 2 = (2 : ℝ) ^ (Nat.factorial (n + 4)) := by
        rw [hqR, ← pow_mul, mul_comm (Nat.factorial (n + 3)) 2, ← pow_add, hexp]
      rw [partSum, Finset.sum_range_succ, ← partSum, ← hrat]
      push_cast
      rw [add_div, mul_assoc ((2 : ℝ) ^ ((n + 2) * Nat.factorial (n + 3))),
          mul_div_mul_left _ _ hc0, sq, mul_div_mul_right _ _ hq0, ← sq, hden_eq]

/-- Summability and tail bound for `liouvilleTwo = ∑' k, 1 / 2^(k!)`. -/
private lemma summable_liouvilleTwo : Summable (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ (Nat.factorial k)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_two)
  rw [one_div, one_div, inv_pow]
  have hle : k ≤ Nat.factorial k := Nat.self_le_factorial k
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (Nat.factorial k) :=
    pow_le_pow_right₀ (by norm_num) hle
  exact inv_anti₀ (by positivity) hpow

/-- For every `m ≥ 3`, `0 < liouvilleTwo - partSum m < 2 / 2^((m + 1)!)`. -/
private lemma liouvilleTwo_tail_bounds (m : ℕ) (hm : 3 ≤ m) :
    0 < liouvilleTwo - partSum m ∧
    liouvilleTwo - partSum m < (2 : ℝ) / (2 : ℝ) ^ (Nat.factorial (m + 1)) := by
  have hsum := summable_liouvilleTwo
  have hsplit : liouvilleTwo - partSum m =
      ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (j + (m + 1))) := by
    have h := hsum.sum_add_tsum_nat_add (m + 1)
    unfold liouvilleTwo partSum
    linarith
  rw [hsplit]
  have hsh : Summable (fun j : ℕ => (1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (j + (m + 1)))) :=
    hsum.comp_injective (add_left_injective (m + 1))
  constructor
  · have h0 : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (0 + (m + 1))) := by positivity
    have hle : (1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (0 + (m + 1))) ≤
        ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (j + (m + 1))) :=
      hsh.le_tsum 0 (fun j _ => by positivity)
    linarith
  · -- Compare termwise with `(1 / 2^((m+1)!)) * (1/2)^j`, which sums to `2 / 2^((m+1)!)`!
    -- Strictly smaller at `j = 1` because `(m + 2)! > (m + 1)! + 1`!
    have hle_term : ∀ j : ℕ,
        (1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (j + (m + 1))) ≤
        ((1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (m + 1))) * ((1 / 2 : ℝ) ^ j) := by
      intro j
      have hfac : Nat.factorial (m + 1) + j ≤ Nat.factorial (j + (m + 1)) := by
        induction j with
        | zero => simp
        | succ j ih =>
            rw [show j + 1 + (m + 1) = (j + (m + 1)) + 1 by omega, Nat.factorial_succ (j + (m + 1))]
            have h1 : 1 ≤ Nat.factorial (j + (m + 1)) := Nat.factorial_pos _
            have h2 : 2 ≤ j + (m + 1) + 1 := by omega
            nlinarith
      rw [one_div_pow, one_div_mul_one_div, ← pow_add, one_div, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hfac)
    have hlt1 : (1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (1 + (m + 1))) <
        ((1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (m + 1))) * ((1 / 2 : ℝ) ^ 1) := by
      have hfac : Nat.factorial (m + 1) + 1 < Nat.factorial (1 + (m + 1)) := by
        rw [show 1 + (m + 1) = (m + 1) + 1 by omega, Nat.factorial_succ (m + 1)]
        have h1 : 1 ≤ Nat.factorial (m + 1) := Nat.factorial_pos _
        nlinarith
      rw [pow_one, one_div_mul_one_div, ← pow_succ, one_div, one_div]
      exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) hfac)
    have hgeom : Summable (fun j : ℕ => ((1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (m + 1))) * ((1 / 2 : ℝ) ^ j)) :=
      summable_geometric_two.mul_left _
    have htsum_lt : ∑' j : ℕ, (1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (j + (m + 1))) <
        ∑' j : ℕ, ((1 : ℝ) / (2 : ℝ) ^ (Nat.factorial (m + 1))) * ((1 / 2 : ℝ) ^ j) :=
      hsh.tsum_lt_tsum (i := 1) hle_term hlt1 hgeom
    rw [tsum_mul_left, tsum_geometric_two, one_div_mul_eq_div] at htsum_lt
    exact htsum_lt

/-- For any nonempty `L` with positive entries, `mCF L = (p, p', q, q')` satisfies `q' ≤ q` and `p' ≤ p`. -/
private lemma mCF_q'_le_q (L : List ℕ) (hL : ∀ a ∈ L, 1 ≤ a) (hne : L ≠ []) :
    (mCF L).2.2.2 ≤ (mCF L).2.2.1 ∧ (mCF L).2.1 ≤ (mCF L).1 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
      have ha : 1 ≤ a := hL a (by simp)
      cases rest with
      | nil =>
          simp only [mCF, mMul, mStep, mId]
          omega
      | cons b rest' =>
          obtain ⟨h1, h2⟩ := ih (fun x hx => hL x (by simp [hx])) (by simp)
          have hnn := mCF_nonneg (b :: rest')
          rw [mCF]
          simp only [mMul, mStep]
          exact ⟨by linarith, by nlinarith⟩

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n →
      cfCoeff liouvilleTwo (3 * 2 ^ n - 1) =
        ((2 ^ ((n + 1) * Nat.factorial (n + 2)) - 1 : ℕ) : ℤ) := by
  intro n hn
  set L := Lseq n
  have hLpos : ∀ a ∈ L, 1 ≤ a := Lseq_pos n
  have hLne : L ≠ [] := by simp [L, Lseq]
  have hLlen : L.length = 3 * 2 ^ (n + 1) - 1 := Lseq_length n
  have hidx_lt : 3 * 2 ^ n - 1 < L.length := by
    rw [hLlen, pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  obtain ⟨hq, hrat⟩ := mCF_Lseq_eq n
  have hdet : mDet (mCF L) = -1 := by
    rw [mDet_mCF, hLlen]
    refine Odd.neg_one_pow ⟨3 * 2 ^ n - 1, ?_⟩
    have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega
  set p : ℝ := ((mCF L).1 : ℝ)
  set p' : ℝ := ((mCF L).2.1 : ℝ)
  set q : ℝ := ((mCF L).2.2.1 : ℝ)
  set q' : ℝ := ((mCF L).2.2.2 : ℝ)
  have hqR : q = (2 : ℝ) ^ (Nat.factorial (n + 3)) := by
    change ((mCF (Lseq n)).2.2.1 : ℝ) = _; exact_mod_cast hq
  have hq_pos : 0 < q := by rw [hqR]; positivity
  have hq'_nn : 0 ≤ q' := by change (0 : ℝ) ≤ ((mCF L).2.2.2 : ℝ); exact_mod_cast (mCF_nonneg L).2.2.2
  have hq'_le : q' ≤ q := by change ((mCF L).2.2.2 : ℝ) ≤ ((mCF L).2.2.1 : ℝ); exact_mod_cast (mCF_q'_le_q L hLpos hLne).1
  have hdetR : p * q' - p' * q = -1 := by
    change ((mCF L).1 : ℝ) * ((mCF L).2.2.2 : ℝ) - ((mCF L).2.1 : ℝ) * ((mCF L).2.2.1 : ℝ) = -1
    exact_mod_cast hdet
  obtain ⟨hdiff_pos, hdiff_lt⟩ := liouvilleTwo_tail_bounds (n + 3) (by omega)
  set δ : ℝ := liouvilleTwo - partSum (n + 3)
  -- Since `p / q = partSum (n + 3)`, `liouvilleTwo = p / q + δ`.
  -- Solve `(p * r + p') / (q * r + q') = p / q + δ`:
  -- `(p * r + p') / (q * r + q') - p / q = (p' * q - p * q') / (q * (q * r + q')) = 1 / (q * (q * r + q'))`!
  -- So `q * r + q' = 1 / (q * δ)`, i.e. `r = (1 / (q * δ) - q') / q`!
  set r : ℝ := (1 / (q * δ) - q') / q
  have h2q2 : (2 : ℝ) * q ^ 2 < (2 : ℝ) ^ (Nat.factorial (n + 4)) / 2 := by
    rw [hqR, ← pow_mul]
    have hlt : 2 * Nat.factorial (n + 3) + 2 < Nat.factorial (n + 4) := by
      rw [Nat.factorial_succ (n + 3)]
      have h1 : 6 ≤ Nat.factorial (n + 3) := by
        have hle : 3 ≤ n + 3 := by omega
        calc 6 = Nat.factorial 3 := by decide
          _ ≤ Nat.factorial (n + 3) := Nat.factorial_le hle
      nlinarith
    have hpow : (2 : ℝ) ^ (2 * Nat.factorial (n + 3) + 2) < (2 : ℝ) ^ (Nat.factorial (n + 4)) :=
      pow_lt_pow_right₀ (by norm_num) hlt
    rw [pow_add, mul_comm 2 (Nat.factorial (n + 3))] at hpow
    norm_num at hpow
    linarith
  have hqd_lt : q * δ < 1 / (2 * q) := by
    have h1 : q * δ < q * ((2 : ℝ) / (2 : ℝ) ^ (Nat.factorial (n + 4))) :=
      mul_lt_mul_of_pos_left hdiff_lt hq_pos
    have h2 : q * ((2 : ℝ) / (2 : ℝ) ^ (Nat.factorial (n + 4))) < 1 / (2 * q) := by
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hr_gt1 : 1 < r := by
    have hqd_pos : 0 < q * δ := mul_pos hq_pos hdiff_pos
    have hinv_gt : 2 * q < 1 / (q * δ) := by
      rw [lt_div_iff₀ hqd_pos]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * q)).mp hqd_lt
      linarith
    rw [show r = (1 / (q * δ) - q') / q from rfl, one_lt_div hq_pos]
    linarith
  have heval : evalCF L r = liouvilleTwo := by
    rw [evalCF_eq_mobius L hLpos (by linarith)]
    have hqr : q * r + q' = 1 / (q * δ) := by
      rw [show r = (1 / (q * δ) - q') / q from rfl, mul_div_cancel₀ _ hq_pos.ne', sub_add_cancel]
    have hqr_ne : q * r + q' ≠ 0 := by
      rw [hqr]; positivity
    have hqd_ne : q * δ ≠ 0 := (mul_pos hq_pos hdiff_pos).ne'
    have hdiff_eq : (p * r + p') / (q * r + q') - p / q = 1 / (q * (q * r + q')) := by
      field_simp [hqr_ne, hq_pos.ne']
      linear_combination -hdetR
    have hrhs : (1 : ℝ) / (q * (q * r + q')) = δ := by
      rw [hqr]; field_simp [hq_pos.ne', hqd_ne]
    have hpart : p / q = partSum (n + 3) := hrat
    linarith
  rw [← heval, cfCoeff_evalCF L hLpos hr_gt1 (3 * 2 ^ n - 1) hidx_lt]
  -- Extract `L[3 * 2^n - 1]` from `Lseq_succ (n - 1)`!
  have hn1 : n = (n - 1) + 1 := by omega
  have hget : L[3 * 2 ^ n - 1] = 2 ^ ((n + 1) * Nat.factorial (n + 2)) - 1 := by
    have hlen_prev : (Lseq (n - 1)).length = 3 * 2 ^ n - 1 := by
      rw [Lseq_length, show n - 1 + 1 = n by omega]
    have hsucc : L = Lseq (n - 1) ++ [2 ^ ((n + 1) * Nat.factorial (n + 2)) - 1, 1, Llast (n - 1) - 1] ++ (Lmid (n - 1)).reverse := by
      have h := Lseq_succ (n - 1)
      rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega, show n - 1 + 3 = n + 2 by omega] at h
      exact h
    simp only [hsucc, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    simp only [hlen_prev, Nat.sub_self, List.cons_append, List.getElem_cons_zero]
  exact_mod_cast hget

end OMA.S_oeis_a076157

theorem OMA.solution : type_of% @OMA.S_oeis_a076157.main :=
  OMA.S_oeis_a076157.main_proof
