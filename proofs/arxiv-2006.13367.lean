import OMAStatements.S_arxiv_2006_13367

/-! A simultaneous proof of Sheila Sundaram's two positivity conjectures for
rank-selected subword order. The chain sum is a Hessenberg determinant.
Subtracting consecutive rows expands it into monomials with nonnegative
Pascal-minor coefficients. A falling-factorial expansion gives the second
character identity. -/

/-!
Sundaram, The reflection representation in the homology of subword order,
Lemma 7.9. A direct positive falling-factorial expansion in the number of
fixed letters, valid before specializing the alphabet size.
-/

open Polynomial Finset

namespace OMA.SundaramFalling

/-- Natural linear combinations of falling factorials of degrees at least two. -/
noncomputable def cone : Submodule ℕ ℤ[X] :=
  Submodule.span ℕ (Set.range (fun k : ℕ => descPochhammer ℤ (k + 2)))

private theorem generator (k : ℕ) : descPochhammer ℤ (k + 2) ∈ cone :=
  Submodule.subset_span ⟨k, rfl⟩

/-- Multiplying by the reflection character preserves this natural cone. -/
theorem mul_reflection {p : ℤ[X]} (hp : p ∈ cone) : (X - 1) * p ∈ cone := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k, rfl⟩ := hp
    have heq : (X - 1) * descPochhammer ℤ (k + 2) =
        descPochhammer ℤ (k + 1 + 2) + (k + 1) • descPochhammer ℤ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, descPochhammer_succ_right ℤ (k + 2), nsmul_eq_mul]
      push_cast
      ring
    rw [heq]
    exact cone.add_mem (generator (k+1)) (cone.smul_mem _ (generator k))
  | zero => simp
  | add p q _ _ hp hq => simpa [mul_add] using cone.add_mem hp hq
  | smul a p _ hp => simpa [nsmul_eq_mul, mul_left_comm] using cone.smul_mem a hp

private theorem quadratic : (X - 1 : ℤ[X])^2 + (X - 1) ∈ cone := by
  convert generator 0 using 1
  norm_num [descPochhammer_succ_right]
  ring

private theorem cubic : (X - 1 : ℤ[X])^3 - (X - 1) ∈ cone := by
  convert generator 1 using 1
  norm_num [descPochhammer_succ_right]
  ring

private theorem odd_shift (m : ℕ) : (X - 1 : ℤ[X]) ^ (2*m+1) - (X - 1) ∈ cone := by
  let y : ℤ[X] := X - 1
  change y ^ (2*m+1) - y ∈ cone
  induction m with
  | zero => simp
  | succ m ih =>
    have h := cone.add_mem (mul_reflection (mul_reflection ih)) cubic
    change y * (y * (y ^ (2*m+1) - y)) + (y^3-y) ∈ cone at h
    rw [show 2*(m+1)+1=(2*m+1)+2 by omega, pow_add]
    convert h using 1
    ring

private theorem even_shift (m : ℕ) : (X - 1 : ℤ[X]) ^ (2*m+2) + (X - 1) ∈ cone := by
  have h := cone.add_mem (mul_reflection (odd_shift m)) quadratic
  rw [show 2*m+2 = (2*m+1)+1 by omega, pow_succ]
  convert h using 1
  ring

/-- One sign-corrected tensor power is a genuine natural combination of falling factorials. -/
theorem corrected_power (j : ℕ) (hj : 1 ≤ j) :
    (X - 1 : ℤ[X])^j + (-1 : ℤ[X])^j * (X - 1) ∈ cone := by
  by_cases he : j % 2 = 0
  · have eqn : j = 2*(j/2-1)+2 := by omega
    nth_rw 1 [eqn]
    have hs : (-1 : ℤ[X])^j = 1 := by
      rw [show j=2*(j/2) by omega, pow_mul]
      norm_num
    simpa [hs] using even_shift (j/2-1)
  · have eqn : j = 2*(j/2)+1 := by omega
    nth_rw 1 [eqn]
    have hs : (-1 : ℤ[X])^j = -1 := by
      rw [eqn, pow_succ, pow_mul]
      norm_num
    simpa [hs, sub_eq_add_neg] using odd_shift (j/2)

/-- Only degrees at most the alphabet size survive, with one common set of natural
multiplicities for all fixed-point counts up to that size, including zero. -/
theorem specialize {p : ℤ[X]} (hp : p ∈ cone) (n : ℕ) :
    ∃ b : ℕ → ℕ, ∀ m ≤ n, p.eval (m : ℤ) =
      ∑ r ∈ Icc 2 n, (b r : ℤ) * (m.descFactorial r : ℤ) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k, rfl⟩ := hp
    refine ⟨fun r => if r = k + 2 then 1 else 0, ?_⟩
    intro m hm
    rw [descPochhammer_eval_eq_descFactorial]
    by_cases hk : k+2 ≤ n
    · simp [Finset.sum_ite_eq', hk]
    · have hz := Nat.descFactorial_eq_zero_iff_lt.mpr (show m < k+2 by omega)
      rw [hz]
      simp [Finset.sum_ite_eq', hk]
  | zero =>
    exact ⟨fun _ => 0, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨c, hc⟩ := hq
    exact ⟨fun r => b r + c r, fun m hm => by
      simp [hb m hm, hc m hm, add_mul, Finset.sum_add_distrib]⟩
  | smul a p _ hp =>
    obtain ⟨b, hb⟩ := hp
    exact ⟨fun r => a * b r, fun m hm => by
      simp [nsmul_eq_mul, hb m hm, Finset.mul_sum, mul_assoc]⟩

/-- The signed correction at a fixed-point-free permutation cancels all terms
of degree zero and one in the falling-factorial basis. -/
theorem transfer (n D : ℕ) (c : ℕ → ℕ) :
    ∃ b : ℕ → ℕ, ∀ m ≤ n,
      (∑ j ∈ Icc 1 D, (c j : ℤ) * ((m : ℤ) - 1)^j) +
      (∑ j ∈ Icc 1 D, (c j : ℤ) * (-1 : ℤ)^j) * ((m : ℤ) - 1) =
      ∑ r ∈ Icc 2 n, (b r : ℤ) * (m.descFactorial r : ℤ) := by
  let Q : ℤ[X] := ∑ j ∈ Icc 1 D, c j • ((X - 1 : ℤ[X])^j + (-1 : ℤ[X])^j * (X - 1))
  have hQ : Q ∈ cone := cone.sum_mem (fun j hj =>
    cone.smul_mem (c j) (corrected_power j (mem_Icc.mp hj).1))
  obtain ⟨b, hb⟩ := specialize hQ n
  refine ⟨b, fun m hm => ?_⟩
  simpa [Q, Polynomial.eval_finsetSum, nsmul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc] using hb m hm

end OMA.SundaramFalling

/-! Total nonnegativity of the Pascal matrix.
Shifting all column indices down by one expands the determinant by Pascal's
identity in each row. The chosen lower indices stay in weakly increasing order.
A repeated index makes the determinant vanish. -/

namespace OMA.SundaramPascal

/-- Columns are the upper binomial indices and rows are the lower indices. -/
def matrix {k : ℕ} (t b : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => (t j).choose (b i)

private theorem shifted {k : ℕ} {t b : Fin k → ℕ} (ht : ∀ j, 0 < t j)
    (good : ∀ a : Fin k → ℕ, (∀ i, a i ≤ b i ∧ b i ≤ a i + 1) →
      0 ≤ (matrix (fun j => t j - 1) a).det) :
    0 ≤ (matrix t b).det := by
  classical
  let g (i : Fin k) (pick : Bool) (j : Fin k) : ℤ :=
    if pick then (if b i = 0 then 0 else ((t j - 1).choose (b i - 1) : ℤ))
    else ((t j - 1).choose (b i) : ℤ)
  have eqrow : matrix t b = fun i => ∑ pick : Bool, g i pick := by
    ext i j
    simp only [matrix, Matrix.of_apply, Fintype.sum_bool, Pi.add_apply, g, if_true]
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (ht j).ne'
    cases h : b i with
    | zero => simp [hc]
    | succ e => simp [hc, Nat.choose_succ_succ]
  let D := (Matrix.detRowAlternating : (Fin k → ℤ) [⋀^Fin k]→ₗ[ℤ] ℤ).toMultilinearMap
  change 0 ≤ D (matrix t b)
  rw [eqrow, D.map_sum]
  apply Finset.sum_nonneg
  intro choice _
  change 0 ≤ Matrix.det (Matrix.of fun i => g i (choice i))
  by_cases bad : ∃ i, choice i = true ∧ b i = 0
  · obtain ⟨i, hi, hz⟩ := bad
    rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp [g, hi, hz])]
  · let a (i : Fin k) := if choice i then b i - 1 else b i
    have ha : ∀ i, a i ≤ b i ∧ b i ≤ a i + 1 := by
      intro i
      dsimp [a]
      split <;> omega
    convert good a ha using 2
    ext i j
    cases h : choice i with
    | false => simp [g, a, matrix, h]
    | true =>
      have hn : b i ≠ 0 := fun z => bad ⟨i, h, z⟩
      simp [g, a, matrix, h, hn]

private theorem zero_column {k : ℕ} {t b : Fin (k+1) → ℕ}
    (hb : StrictMono b) (hz : t 0 = 0)
    (tail : 0 ≤ (matrix (fun j => t j.succ) (fun i => b i.succ)).det) :
    0 ≤ (matrix t b).det := by
  classical
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have vanishes : ∀ i : Fin k, (matrix t b) i.succ 0 = 0 := by
    intro i
    have hp : 0 < b i.succ := lt_of_le_of_lt (Nat.zero_le _) (hb (Fin.succ_pos i))
    simp [matrix, hz, Nat.choose_eq_zero_of_lt hp]
  simp only [vanishes, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  have h0 : 0 ≤ (matrix t b) 0 0 := by
    change 0 ≤ ((t 0).choose (b 0) : ℤ)
    positivity
  exact mul_nonneg h0 tail

private theorem minor_aux (fuel : ℕ) :
    ∀ {k M : ℕ}, M + k ≤ fuel → ∀ (t b : Fin k → ℕ),
      (∀ j, t j ≤ M) → StrictMono t → StrictMono b → 0 ≤ (matrix t b).det := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro k M hf t b hM ht hb
    cases k with
    | zero => simp
    | succ k =>
      by_cases hzero : t 0 = 0
      · apply zero_column hb hzero
        exact ih (M + k) (by omega) (le_refl _) _ _ (fun j => hM j.succ)
          (ht.comp (fun _ _ h => Fin.succ_lt_succ_iff.mpr h))
          (hb.comp (fun _ _ h => Fin.succ_lt_succ_iff.mpr h))
      · have hpos (j : Fin (k+1)) : 0 < t j :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero hzero) (ht.monotone (Fin.zero_le j))
        have hMp : 0 < M := lt_of_lt_of_le (hpos 0) (hM 0)
        apply shifted hpos
        intro a ha
        by_cases inj : Function.Injective a
        · have horder : StrictMono a := by
            intro i j hij
            have hbi := hb hij
            have hai := ha i
            have haj := ha j
            have hne : a i ≠ a j := fun heq => (ne_of_lt hij) (inj heq)
            omega
          apply ih ((M-1)+(k+1)) (by omega) (le_refl _) _ _ _ _ horder
          · intro j
            have := hM j
            omega
          · intro i j hij
            have := ht hij
            have := hpos i
            change t i - 1 < t j - 1
            omega
        · simp only [Function.Injective, not_forall] at inj
          obtain ⟨i, j, heq, hne⟩ := inj
          rw [Matrix.det_zero_of_row_eq hne (by ext l; simp [matrix, heq])]

/-- Every minor of the ordinary Pascal matrix with the rows and columns in
increasing order is nonnegative, including the empty minor. -/
theorem minor_nonneg {k : ℕ} (t b : Fin k → ℕ) (ht : StrictMono t) (hb : StrictMono b) :
    0 ≤ (matrix t b).det := by
  classical
  let M := Finset.univ.sup t
  exact minor_aux (M+k) (M := M) (le_refl _) t b
    (fun j => Finset.le_sup (Finset.mem_univ j)) ht hb

end OMA.SundaramPascal

namespace OMA.SundaramAssemble

open Finset

/-- Collect a finite positive-degree monomial sum by exponent. -/
theorem collect_positive {ι : Type*} (s : Finset ι) (w degree : ι → ℕ)
    (positive : ∀ a ∈ s, 0 < degree a) :
    ∃ (D : ℕ) (c : ℕ → ℕ), ∀ x : ℤ,
      (∑ a ∈ s, (w a : ℤ) * x ^ degree a) =
        ∑ j ∈ Icc 1 D, (c j : ℤ) * x ^ j := by
  classical
  let D := s.sup degree
  let c := fun j => ∑ a ∈ s, if degree a = j then w a else 0
  refine ⟨D, c, fun x => ?_⟩
  calc
    _ = ∑ a ∈ s, ∑ j ∈ Icc 1 D, (if degree a = j then (w a : ℤ) else 0) * x ^ j := by
      apply sum_congr rfl
      intro a ha
      have hm : degree a ∈ Icc 1 D := mem_Icc.mpr ⟨positive a ha, le_sup ha⟩
      simp [ite_mul, hm]
    _ = ∑ j ∈ Icc 1 D, ∑ a ∈ s, (if degree a = j then (w a : ℤ) else 0) * x ^ j := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← sum_mul]
      congr 1
      simp [c]

/-- Nonnegative integer weights suffice; evaluation at zero removes any terms
of degree zero without needing to prove strict positivity of every exponent. -/
theorem from_weights {ι : Type*} (H : ℤ → ℤ) (s : Finset ι) (w : ι → ℤ) (degree : ι → ℕ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hzero : H 0 = 0)
    (value : ∀ x : ℤ, H x = ∑ a ∈ s, w a * x ^ degree a) :
    ∃ (D : ℕ) (c : ℕ → ℕ), ∀ x : ℤ, H x = ∑ j ∈ Icc 1 D, (c j : ℤ) * x ^ j := by
  classical
  let pos := s.filter fun a => 0 < degree a
  obtain ⟨D, c, hc⟩ := collect_positive pos (fun a => (w a).toNat) degree
    (fun a ha => (mem_filter.mp ha).2)
  refine ⟨D, c, fun x => ?_⟩
  rw [← hc x]
  change H x = ∑ a ∈ s.filter (fun a => 0 < degree a), ((w a).toNat : ℤ) * x ^ degree a
  rw [sum_filter]
  calc
    H x = H x - H 0 := by rw [hzero, sub_zero]
    _ = ∑ a ∈ s, (w a * x ^ degree a - w a * 0 ^ degree a) := by
      rw [value x, value 0, sum_sub_distrib]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      by_cases hd : 0 < degree a
      · simp [hd, Nat.ne_of_gt hd, Int.toNat_of_nonneg (hw a ha)]
      · have hd0 : degree a = 0 := Nat.eq_zero_of_not_pos hd
        simp [hd0]

/-- The coefficients depend only on the rank set and alphabet size. For every
permutation the number of its fixed letters is at most the alphabet size. -/
theorem characters (H : ℤ → ℤ) (s n : ℕ)
    (hpos : ∃ (D : ℕ) (c : ℕ → ℕ), ∀ x : ℤ, H x = ∑ j ∈ Icc 1 D, (c j : ℤ) * x ^ j)
    (hsign : H (-1) = (-1 : ℤ) ^ s) :
    ∃ (D : ℕ) (c b : ℕ → ℕ), ∀ σ : Equiv.Perm (Fin n),
      let m := (Finset.univ.filter (fun i : Fin n => σ i = i)).card
      let x := (m : ℤ) - 1
      H x = ∑ j ∈ Finset.Icc 1 D, (c j : ℤ) * x ^ j ∧
      H x + (-1 : ℤ) ^ s * x =
        ∑ r ∈ Finset.Icc 2 n, (b r : ℤ) * (m.descFactorial r : ℤ) := by
  obtain ⟨D, c, hc⟩ := hpos
  obtain ⟨b, hb⟩ := OMA.SundaramFalling.transfer n D c
  refine ⟨D, c, b, fun σ => ?_⟩
  let m := (Finset.univ.filter (fun i : Fin n => σ i = i)).card
  have hm : m ≤ n := by
    simpa [m] using (Finset.card_filter_le (s := Finset.univ) (p := fun i : Fin n => σ i = i))
  refine ⟨hc _, ?_⟩
  change H ((m : ℤ) - 1) + (-1 : ℤ) ^ s * ((m : ℤ) - 1) = _
  rw [← hsign, hc, hc]
  exact hb m hm


/-- Ordered, disjoint row intervals force each choice of bottom indices to
be strictly increasing. Each corresponding Pascal determinant is nonnegative. -/
theorem positive_of_gaps {d : ℕ} (H : ℤ → ℤ) (lo t : Fin d → ℕ)
    (ht : StrictMono t) (sep : ∀ i j, i < j → t i ≤ lo j) (hzero : H 0 = 0)
    (expansion : ∀ x : ℤ, H x =
      ∑ b : ((i : Fin d) → {r : ℕ // r ∈ Ico (lo i) (t i)}),
        (Matrix.of fun i j => ((t j).choose (b i).val : ℤ)).det *
          x ^ ((∑ j, t j) - ∑ i, (b i).val)) :
    ∃ (D : ℕ) (c : ℕ → ℕ), ∀ x : ℤ, H x = ∑ j ∈ Icc 1 D, (c j : ℤ) * x ^ j := by
  classical
  let Choices := (i : Fin d) → {r : ℕ // r ∈ Ico (lo i) (t i)}
  let coef := fun b : Choices => (Matrix.of fun i j => ((t j).choose (b i).val : ℤ)).det
  let deg := fun b : Choices => (∑ j, t j) - ∑ i, (b i).val
  apply from_weights H (univ : Finset Choices) coef deg _ hzero expansion
  intro b _
  have hb : StrictMono fun i => (b i).val := by
    intro i j hij
    exact lt_of_lt_of_le (mem_Ico.mp (b i).property).2
      ((sep i j hij).trans (mem_Ico.mp (b j).property).1)
  exact OMA.SundaramPascal.minor_nonneg t (fun i => (b i).val) ht hb

end OMA.SundaramAssemble

namespace OMA.SundaramEvaluation
open OMA.S_arxiv_2006_13367

private theorem step_neg_one {j : ℕ} (hj : 0 < j) : step (-1) 0 j = 0 := by
  simpa only [step, Nat.zero_le, if_true, Nat.sub_zero, mul_comm] using
    (Int.alternating_sum_range_choose_of_ne (n := j) (Nat.ne_of_gt hj))

theorem at_neg_one (T : Finset ℕ) (hpos : ∀ t ∈ T, 0 < t) :
    homologyCharacter T (-1) = (-1 : ℤ) ^ T.card := by
  unfold homologyCharacter
  rw [Finset.sum_eq_single ∅]
  · simp [chains]
  · intro S hS hne
    have sub := Finset.mem_powerset.mp hS
    cases hs : S.sort (· ≤ ·) with
    | nil => exact (hne (by simpa using congrArg List.toFinset hs)).elim
    | cons j tail =>
      have mem : j ∈ S.sort (· ≤ ·) := by simp [hs]
      have hj := hpos j (sub (by simpa using mem))
      simp [chains, step_neg_one hj]
  · simp

private theorem zero_chains (i : ℕ) (L : List ℕ)
    (hle : ∀ j ∈ L, i ≤ j) (hsort : L.Pairwise (· ≤ ·)) :
    chains 0 i L = 1 := by
  induction L generalizing i with
  | nil => rfl
  | cons j L ih =>
    have hij := hle j (by simp)
    obtain ⟨ord, tail⟩ := List.pairwise_cons.mp hsort
    have hstep : step 0 i j = 1 := by simp [step, hij, Finset.sum_range_succ']
    simp [chains, hstep, ih j ord tail]

theorem at_zero (T : Finset ℕ) (hn : T.Nonempty) :
    homologyCharacter T 0 = 0 := by
  unfold homologyCharacter
  calc
    _ = ∑ S ∈ T.powerset, (-1 : ℤ) ^ T.card * (-1 : ℤ) ^ S.card := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have le := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have sq : (-1 : ℤ) ^ S.card * (-1 : ℤ) ^ S.card = 1 := by
        rw [← mul_pow]
        norm_num
      rw [zero_chains _ _ (fun _ _ => Nat.zero_le _) (S.pairwise_sort _), mul_one]
      calc
        _ = (-1 : ℤ) ^ (T.card - S.card) * ((-1 : ℤ) ^ S.card * (-1 : ℤ) ^ S.card) := by rw [sq, mul_one]
        _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel le]
    _ = 0 := by rw [← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card_of_nonempty hn, mul_zero]

end OMA.SundaramEvaluation

namespace OMA.SundaramHessenberg

variable {α R : Type*}

/-- Entries in the row from v to the listed ranks, followed by its terminal edge. -/
def row (w : α → α → R) (term : α → R) (v : α) :
    (L : List α) → Fin (L.length + 1) → R
  | [] => fun _ => term v
  | j :: L => Fin.cons (w v j) (row w term v L)

@[simp] theorem row_last (w : α → α → R) (term : α → R) (v : α) (L : List α) :
    row w term v L (Fin.last L.length) = term v := by
  induction L with
  | nil => rfl
  | cons a L ih => exact ih

@[simp] theorem row_castSucc (w : α → α → R) (term : α → R) (v : α)
    (L : List α) (j : Fin L.length) : row w term v L j.castSucc = w v (L.get j) := by
  induction L with
  | nil => exact Fin.elim0 j
  | cons a L ih => exact Fin.cases rfl (fun k => ih k) j

/-- Rows are indexed by i :: L, columns by L followed by the terminal column. -/
def matrix (w : α → α → R) (term : α → R) (i : α) (L : List α) :
    Matrix (Fin (L.length + 1)) (Fin (L.length + 1)) R :=
  fun r c => row w term (Fin.cases i L.get r) L c

variable [CommRing R]

theorem det_cons (w : α → α → R) (term : α → R) (i j : α) (L : List α)
    (diag : w j j = 1) (below : ∀ v ∈ L, w v j = 0) :
    (matrix w term i (j :: L)).det =
      w i j * (matrix w term j L).det - (matrix w term i L).det := by
  let A : Matrix (Fin (L.length + 2)) (Fin (L.length + 2)) R := matrix w term i (j :: L)
  have minor0 : A.submatrix Fin.succ Fin.succ = matrix w term j L := by
    ext r c
    refine Fin.cases ?_ (fun r => ?_) r <;> rfl
  have minor1 : A.submatrix (1 : Fin (L.length + 2)).succAbove Fin.succ =
      matrix w term i L := by
    ext r c
    refine Fin.cases ?_ (fun r => ?_) r
    · rw [Matrix.submatrix_apply, Fin.succAbove_of_castSucc_lt _ _ (by simp)]
      rfl
    · have hh : (1 : Fin (L.length + 2)).succAbove r.succ = r.succ.succ := by
        simpa only [Fin.succ_zero_eq_one] using Fin.succAbove_succ_of_lt (0 : Fin (L.length+1)) r.succ (Fin.succ_pos _)
      rw [Matrix.submatrix_apply, hh]
      rfl
  have tail (r : Fin L.length) : A r.succ.succ 0 = 0 := by
    exact below (L.get r) (List.get_mem L r)
  change A.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have a0 : A 0 0 = w i j := rfl
  have a1 : A 1 0 = 1 := by
    simpa only [Fin.succ_zero_eq_one] using (show A (0 : Fin (L.length+1)).succ 0 = 1 from diag)
  simp [tail, a0, a1, minor0, minor1, sub_eq_add_neg]

/-- The determinant evaluates by exactly the signed inclusion/exclusion recurrence
over the least remaining rank. -/
theorem det_eq_signed (w : α → α → R) (term : α → R) (signed : α → List α → R)
    (empty : ∀ i, signed i [] = term i)
    (cons : ∀ i j L, signed i (j :: L) = w i j * signed j L - signed i L)
    (i : α) (L : List α) (diag : ∀ v ∈ L, w v v = 1)
    (below : L.Pairwise (fun u v => w v u = 0)) :
    (matrix w term i L).det = signed i L := by
  induction L generalizing i with
  | nil => simp [matrix, row, empty]
  | cons j L ih =>
    rw [List.pairwise_cons] at below
    have hd (v : α) (hv : v ∈ L) := diag v (List.mem_cons_of_mem j hv)
    rw [det_cons w term i j L (diag j List.mem_cons_self) below.1, cons,
      ih j hd below.2, ih i hd below.2]

end OMA.SundaramHessenberg

namespace OMA.SundaramPowerset

variable {R : Type*} [CommRing R]

def chains (w : ℕ → ℕ → R) (term : ℕ → R) (i : ℕ) : List ℕ → R
  | [] => term i
  | t :: ts => w i t * chains w term t ts

def signed (w : ℕ → ℕ → R) (term : ℕ → R) (i : ℕ) : List ℕ → R
  | [] => term i
  | t :: ts => w i t * signed w term t ts - signed w term i ts

theorem signed_eq_powerset (w : ℕ → ℕ → R) (term : ℕ → R) (i : ℕ) (T : Finset ℕ) :
    signed w term i (T.sort (· ≤ ·)) =
      ∑ S ∈ T.powerset, (-1 : R) ^ (T.card - S.card) * chains w term i (S.sort (· ≤ ·)) := by
  revert i
  induction T using Finset.induction_on_min with
  | empty => simp [signed, chains]
  | insert a T ha ih =>
    intro i
    have haT : a ∉ T := fun h => lt_irrefl a (ha a h)
    have hmin : ∀ b ∈ T, a ≤ b := fun b hb => (ha b hb).le
    rw [Finset.sort_insert (· ≤ ·) hmin haT, signed, Finset.sum_powerset_insert haT,
      ih a, ih i, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have hST := Finset.mem_powerset.mp hS
    have haS : a ∉ S := fun h => haT (hST h)
    have hsize := Finset.card_le_card hST
    rw [Finset.sort_insert (· ≤ ·) (fun b hb => hmin b (hST hb)) haS, chains,
      Finset.card_insert_of_notMem haT, Finset.card_insert_of_notMem haS]
    rw [show T.card + 1 - (S.card + 1) = T.card - S.card by omega,
      show T.card + 1 - S.card = (T.card - S.card) + 1 by omega, pow_succ]
    ring

end OMA.SundaramPowerset

namespace OMA.SundaramHessenberg

open S_arxiv_2006_13367

/-- The signed rank-selected homology character is a single Hessenberg determinant. -/
theorem homology_eq_det (T : Finset ℕ) (x : ℤ) :
    homologyCharacter T x = (matrix (step x) (fun _ => 1) 0 (T.sort (· ≤ ·))).det := by
  let w := step x
  let term := fun _ : ℕ => (1 : ℤ)
  have old (i : ℕ) (L : List ℕ) :
      SundaramPowerset.chains w term i L = chains x i L := by
    induction L generalizing i with
    | nil => rfl
    | cons j L ih =>
      change step x i j * SundaramPowerset.chains w term j L = step x i j * chains x j L
      rw [ih]
  have diagonal (v : ℕ) : step x v v = 1 := by simp [step]
  have order : (T.sort (· ≤ ·)).Pairwise (fun u v => w v u = 0) :=
    T.sortedLT_sort.pairwise.imp (fun {u v} h => by simp [w, step, Nat.not_le.mpr h])
  have h := det_eq_signed w term (SundaramPowerset.signed w term) (fun _ => rfl)
    (fun _ _ _ => rfl) 0 (T.sort (· ≤ ·)) (fun v _ => diagonal v) order
  rw [SundaramPowerset.signed_eq_powerset] at h
  simpa only [homologyCharacter, old] using h.symm

end OMA.SundaramHessenberg

namespace OMA.SundaramWeighted

/-- Weighting the entries of a Pascal minor by their differences gives
one common power of x in every nonzero term of the determinant. -/
theorem det_weighted {d : ℕ} (b t : Fin d → ℕ) {R : Type*} [CommRing R] (x : R) :
    (Matrix.of (fun i j => ((t j).choose (b i) : R) * x ^ (t j - b i))).det =
      (Matrix.of (fun i j => ((t j).choose (b i) : R))).det *
        x ^ ((∑ j, t j) - ∑ i, b i) := by
  classical
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  by_cases good : ∀ i, b (σ i) ≤ t i
  · have total : (∑ i, (t i - b (σ i))) + ∑ i, b i = ∑ i, t i := by
      conv_lhs => rhs; rw [← Equiv.sum_comp σ b]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (good i)
    have degree : (∑ i, (t i - b (σ i))) = (∑ i, t i) - ∑ i, b i := by omega
    rw [degree, mul_assoc]
  · push Not at good
    obtain ⟨j, hj⟩ := good
    have zero : (∏ i, ((t i).choose (b (σ i)) : R)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Nat.choose_eq_zero_of_lt hj])
    simp [zero]

/-- Polynomial form with the ordinary integer Pascal minor as coefficient. -/
theorem det_polynomial {d : ℕ} (b t : Fin d → ℕ) :
    (Matrix.of (fun i j => ((t j).choose (b i) : Polynomial ℤ) *
      Polynomial.X ^ (t j - b i))).det =
      Polynomial.C ((Matrix.of (fun i j => ((t j).choose (b i) : ℤ))).det) *
        Polynomial.X ^ ((∑ j, t j) - ∑ i, b i) := by
  rw [det_weighted, RingHom.map_det]
  congr 2

end OMA.SundaramWeighted

namespace OMA.SundaramCauchyBinet

open Finset Matrix

theorem det_gap {d : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (d+1)) (Fin (d+1)) R) (lastcol : ∀ i, A i (Fin.last d) = 1) :
    A.det = (Matrix.of fun i j : Fin d => A i.castSucc j.castSucc - A i.succ j.castSucc).det := by
  classical
  let D : Matrix (Fin (d+1)) (Fin (d+1)) R := Matrix.of fun i j =>
    (if j = i then 1 else 0) - (if j.val = i.val+1 then 1 else 0)
  have tri : D.IsUpperTriangular := by
    intro i j hij
    have hh : j.val < i.val := hij
    simp [D, show j ≠ i from (show j < i from hij).ne, show j.val ≠ i.val+1 by omega]
  have unit : D.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular tri]
    simp [D]
  have castRow (i : Fin d) (j : Fin (d+1)) :
      (D * A) i.castSucc j = A i.castSucc j - A i.succ j := by
    have entry (k : Fin (d+1)) : D i.castSucc k =
        (if k = i.castSucc then 1 else 0) - (if k = i.succ then 1 else 0) := by
      simp [D, Fin.ext_iff]
    simp [Matrix.mul_apply, entry, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have lastRow (j : Fin (d+1)) : (D * A) (Fin.last d) j = A (Fin.last d) j := by
    have entry (k : Fin (d+1)) : D (Fin.last d) k = (if k = Fin.last d then 1 else 0) := by
      have hh := k.isLt
      simp [D, show k.val ≠ d+1 by omega]
    simp [Matrix.mul_apply, entry, ite_mul]
  have minor : (D * A).submatrix Fin.castSucc Fin.castSucc =
      Matrix.of (fun i j : Fin d => A i.castSucc j.castSucc - A i.succ j.castSucc) := by
    ext i j
    exact castRow i j.castSucc
  calc
    A.det = (D * A).det := by rw [Matrix.det_mul, unit, one_mul]
    _ = _ := by
      rw [Matrix.det_succ_column _ (Fin.last d), Fin.sum_univ_castSucc]
      simp [castRow, lastRow, lastcol, minor, pow_add, ← mul_pow]

theorem det_row_sums {d : ℕ} {R : Type*} [CommRing R] (I : Fin d → Finset ℕ)
    (W : Fin d → ℕ → Fin d → R) :
    (Matrix.of fun i j => ∑ r ∈ I i, W i r j).det =
      ∑ b : ((i : Fin d) → {r : ℕ // r ∈ I i}),
        (Matrix.of fun i j => W i (b i).val j).det := by
  classical
  let f := (Matrix.detRowAlternating (n := Fin d) (R := R)).toMultilinearMap
  let g (i : Fin d) (r : {r : ℕ // r ∈ I i}) : Fin d → R := W i r
  have h := f.map_sum g
  convert h using 1
  · congr 1
    ext i j
    simp [g, Finset.sum_apply]
    exact (Finset.sum_attach (I i) (fun r => W i r j)).symm
  · rfl

theorem gap_expansion {d : ℕ} (lo t : Fin d → ℕ) (x : ℤ) :
    (Matrix.of fun i j => ∑ r ∈ Ico (lo i) (t i), ((t j).choose r : ℤ) * x ^ (t j - r)).det =
    ∑ b : ((i : Fin d) → {r : ℕ // r ∈ Ico (lo i) (t i)}),
      (Matrix.of fun i j => ((t j).choose (b i).val : ℤ)).det *
        x ^ ((∑ j, t j) - ∑ i, (b i).val) := by
  classical
  rw [det_row_sums (fun i => Ico (lo i) (t i)) (fun _ r j => ((t j).choose r : ℤ) * x^(t j-r))]
  exact Finset.sum_congr rfl fun b _ => OMA.SundaramWeighted.det_weighted (fun i => (b i).val) t x

end OMA.SundaramCauchyBinet

namespace OMA.SundaramStepGap

open S_arxiv_2006_13367

private theorem sub_succ (x : ℤ) (i j : ℕ) :
    step x i j - step x (i + 1) j = (j.choose i : ℤ) * x ^ (j-i) := by
  obtain h | rfl | h := lt_trichotomy i j
  · have h₁ : i ≤ j := h.le
    have h₂ : i + 1 ≤ j := h
    simp only [step, if_pos h₁, if_pos h₂]
    have endpt : j - i + 1 = (j - (i + 1) + 1) + 1 := by omega
    conv_lhs => lhs; rw [endpt, Finset.sum_range_succ]
    rw [show j - (i + 1) + 1 = j - i by omega, Nat.choose_symm h₁]
    ring
  · simp [step]
  · have h₁ : ¬ i ≤ j := by omega
    have h₂ : ¬ i + 1 ≤ j := by omega
    simp [step, h₁, h₂, Nat.choose_eq_zero_of_lt h]

/-- The change between two rows of the word-counting matrix is an interval
of the weighted Pascal matrix. Indices above the column give zero binomial
coefficients, so no restriction on the column is needed. -/
theorem sub_eq_sum (x : ℤ) (a b t : ℕ) (h : a ≤ b) :
    step x a t - step x b t =
      ∑ r ∈ Finset.Ico a b, (t.choose r : ℤ) * x ^ (t - r) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [Finset.sum_Ico_succ_top h, ← ih, ← sub_succ x b t]
    ring

end OMA.SundaramStepGap

namespace OMA.SundaramGapIndices

theorem of_strictMono {n : ℕ} (t : Fin n → ℕ) (ht : StrictMono t) :
    (∀ i : Fin n, Fin.cases 0 t i.castSucc ≤ t i) ∧
      (∀ i j : Fin n, i < j → t i ≤ Fin.cases 0 t j.castSucc) := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      change t ⟨i, by omega⟩ ≤ t ⟨i + 1, hi⟩
      exact ht.monotone (Fin.mk_le_mk.mpr (Nat.le_succ i))
  · rintro i ⟨j, hj⟩ hij
    cases j with
    | zero =>
      have h : i.val < 0 := hij
      omega
    | succ j =>
      change t i ≤ t ⟨j, by omega⟩
      exact ht.monotone (show i.val ≤ j from Nat.lt_succ_iff.mp hij)

theorem gaps (T : Finset ℕ) :
    let L := T.sort (· ≤ ·)
    let t := L.get
    let lo := fun i : Fin L.length => Fin.cases 0 t i.castSucc
    StrictMono t ∧ (∀ i, lo i ≤ t i) ∧ (∀ i j, i < j → t i ≤ lo j) := by
  exact ⟨T.sortedLT_sort.strictMono_get, of_strictMono _ T.sortedLT_sort.strictMono_get⟩

end OMA.SundaramGapIndices

namespace OMA.SundaramGapJoin

open S_arxiv_2006_13367 Finset

/-- The lower end of the gap immediately before the ith listed rank. -/
def previous (L : List ℕ) (i : Fin L.length) : ℕ := Fin.cases 0 L.get i.castSucc

theorem homology_eq_gap (T : Finset ℕ) (x : ℤ) :
    let L := T.sort (· ≤ ·)
    homologyCharacter T x =
      (Matrix.of fun i j : Fin L.length =>
        ∑ r ∈ Ico (previous L i) (L.get i), ((L.get j).choose r : ℤ) * x^(L.get j-r)).det := by
  let L := T.sort (· ≤ ·)
  let A := SundaramHessenberg.matrix (step x) (fun _ => (1:ℤ)) 0 L
  have lc (i : Fin (L.length+1)) : A i (Fin.last L.length) = 1 :=
    SundaramHessenberg.row_last _ _ _ _
  change homologyCharacter T x = _
  rw [SundaramHessenberg.homology_eq_det]
  change A.det = _
  rw [SundaramCauchyBinet.det_gap A lc]
  congr 1
  ext i j
  simp only [A, Matrix.of_apply, SundaramHessenberg.matrix, SundaramHessenberg.row_castSucc]
  exact SundaramStepGap.sub_eq_sum x (previous L i) (L.get i) (L.get j)
    ((SundaramGapIndices.gaps T).2.1 i)

theorem expansion (T : Finset ℕ) (x : ℤ) :
    let L := T.sort (· ≤ ·)
    let t := L.get
    let lo := previous L
    homologyCharacter T x =
      ∑ b : ((i : Fin L.length) → {r : ℕ // r ∈ Ico (lo i) (t i)}),
        (Matrix.of fun i j => ((t j).choose (b i).val : ℤ)).det *
          x ^ ((∑ j, t j) - ∑ i, (b i).val) := by
  let L := T.sort (· ≤ ·)
  exact (homology_eq_gap T x).trans (SundaramCauchyBinet.gap_expansion (previous L) L.get x)

end OMA.SundaramGapJoin

/-- The nonnegative Pascal-minor expansion gives positive reflection powers.
Correcting at −1 then places the character in the nonnegative span of the
ordered-tuple permutation characters of lengths two through the alphabet size. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13367.main := by
  intro n _ T hT ranks
  let L := T.sort (· ≤ ·)
  have ordered := OMA.SundaramGapIndices.gaps T
  have positive := OMA.SundaramAssemble.positive_of_gaps (OMA.S_arxiv_2006_13367.homologyCharacter T)
    (OMA.SundaramGapJoin.previous L) L.get ordered.1 ordered.2.2
    (OMA.SundaramEvaluation.at_zero T hT) (OMA.SundaramGapJoin.expansion T)
  exact OMA.SundaramAssemble.characters _ T.card n positive (OMA.SundaramEvaluation.at_neg_one T ranks)
