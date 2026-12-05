import OMAStatements.S_mo_93091

namespace OMA.BorelAffine

open Matrix OMA.S_mo_93091
open scoped BigOperators

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def leading {n : ℕ} (A : Sq (n + 1)) : Sq n :=
  A.submatrix Fin.castSucc Fin.castSucc

def corner {n : ℕ} (A : Sq (n + 1)) : ℝ := A (Fin.last n) (Fin.last n)

theorem leading_upper {n : ℕ} {A : Sq (n + 1)} (hA : PositiveUpper A) :
    PositiveUpper (leading A) :=
  ⟨fun _ _ h => hA.1 _ _ h, fun _ => hA.2 _⟩

theorem leading_one (n : ℕ) : leading (1 : Sq (n + 1)) = 1 := by
  ext i j
  simp [leading, Matrix.one_apply]

theorem leading_mul {n : ℕ} {A B : Sq (n + 1)} (hB : PositiveUpper B) :
    leading (A * B) = leading A * leading B := by
  ext i j
  simp [leading, Matrix.mul_apply, Fin.sum_univ_castSucc,
    hB.1 (Fin.last n) j.castSucc (Fin.castSucc_lt_last j)]

theorem corner_mul {n : ℕ} {A B : Sq (n + 1)} (hA : PositiveUpper A) :
    corner (A * B) = corner A * corner B := by
  simp [corner, Matrix.mul_apply, Fin.sum_univ_castSucc,
    fun i : Fin n => hA.1 (Fin.last n) i.castSucc (Fin.castSucc_lt_last i)]

-- Normalize the last-column action by the final diagonal entry.
-- The extra coordinate records that diagonal entry by translation.
noncomputable def linear {n : ℕ} (A : Sq (n + 1)) : Sq (n + 1) :=
  fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
    (fun x => Fin.lastCases 0 (fun y => leading A x y / corner A) j) i

noncomputable def shift {n : ℕ} (A : Sq (n + 1)) : Fin (n + 1) → ℝ :=
  Fin.lastCases (Real.log (corner A)) (fun i => A i.castSucc (Fin.last n) / corner A)

theorem affine_one (n : ℕ) :
    linear (1 : Sq (n + 1)) = 1 ∧ shift (1 : Sq (n + 1)) = 0 := by
  constructor
  · ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [linear, leading_one, corner, Matrix.one_apply, fun i : Fin n => (Fin.castSucc_lt_last i).ne']
  · funext i
    induction i using Fin.lastCases <;> simp [shift, corner]

theorem div_sum_products {ι : Type*} [Fintype ι] (f g : ι → ℝ) (a b : ℝ) :
    (∑ i, f i * g i) / (a * b) = ∑ i, (f i / a) * (g i / b) := by
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem linear_mul {n : ℕ} {A B : Sq (n + 1)}
    (hA : PositiveUpper A) (hB : PositiveUpper B) :
    linear (A * B) = linear A * linear B := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [linear, Matrix.mul_apply, Fin.sum_univ_castSucc, corner_mul hA,
      leading_mul hB, div_sum_products]

theorem shift_mul {n : ℕ} {A B : Sq (n + 1)}
    (hA : PositiveUpper A) (hB : PositiveUpper B) :
    shift (A * B) = linear A *ᵥ shift B + shift A := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp [linear, shift, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      corner_mul hA, add_comm]
    exact Real.log_mul (show corner A ≠ 0 from (hA.2 _).ne')
      (show corner B ≠ 0 from (hB.2 _).ne')
  | cast i =>
    simp [linear, shift, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      corner_mul hA, Matrix.mul_apply, leading, add_div, div_sum_products]
    have ha : corner A ≠ 0 := (hA.2 (Fin.last n)).ne'
    have hb : corner B ≠ 0 := (hB.2 (Fin.last n)).ne'
    field_simp [ha, hb]
    rfl

theorem linear_upper {n : ℕ} {A : Sq (n + 1)} (hA : PositiveUpper A) :
    PositiveUpper (linear A) := by
  constructor
  · intro i j h
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp_all [linear, leading, hA.1]
  · intro i
    induction i using Fin.lastCases with
    | last => simp [linear]
    | cast i =>
      simpa only [linear, Fin.lastCases_castSucc, leading, corner, Matrix.submatrix_apply] using
        (div_pos (hA.2 i.castSucc) (hA.2 (Fin.last n)))

theorem one_mem (n : ℕ) : PositiveUpper (1 : Sq n) :=
  ⟨fun _ _ h => Matrix.one_apply_ne h.ne', fun i => by simp⟩

theorem last_row {n : ℕ} {G : Sq (n + 1)}
    (hG : PositiveUpper G) (hEnd : G (Fin.last n) (Fin.last n) = 1)
    (j : Fin (n + 1)) : G (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
  by_cases hj : j = Fin.last n
  · subst j
    simpa using hEnd
  · simpa [hj] using hG.1 _ _ (lt_of_le_of_ne (Fin.le_last j) hj)

theorem no_diagonal {n : ℕ} {F U : Sq (n + 1)}
    (hF : PositiveUpper F) (hFend : F (Fin.last n) (Fin.last n) = 1)
    (hUend : U (Fin.last n) (Fin.last n) = 1)
    (hAdm : Admissible (Fin.last n) F) (hne : F ≠ 1) (d : Fin (n + 1) → ℝ) :
    F * U ≠ U * Matrix.diagonal d := by
  intro heq
  rcases hAdm.resolve_left hne with ⟨r, hr, hrows⟩
  have rne : r ≠ Fin.last n := by
    rintro rfl
    exact hr (by simpa using hFend)
  have dlast : d (Fin.last n) = 1 := by
    have h := congrArg (fun M : Sq (n + 1) => M (Fin.last n) (Fin.last n)) heq
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
    simp [last_row hF hFend, hUend, ite_mul] at h
    exact h.symm
  let c := F r (Fin.last n)
  have rowEntry (j : Fin (n + 1)) :
      F r j = (1 : Sq (n + 1)) r j + if j = Fin.last n then c else 0 := by
    by_cases hj : j = Fin.last n
    · subst j
      simp [Matrix.one_apply_ne rne, c]
    · have h : F r j = (1 : Sq (n + 1)) r j := by
        by_contra hn
        rcases hrows r j hn with hh | hh
        · exact (lt_irrefl r) hh
        · exact hj hh.2
      simp [h, hj]
  have h := congrArg (fun M : Sq (n + 1) => M r (Fin.last n)) heq
  rw [Matrix.mul_apply, Matrix.mul_diagonal, dlast, mul_one] at h
  simp only [rowEntry, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul] at h
  simp [Matrix.one_apply, hUend, ite_mul] at h
  exact hr (by simpa [Matrix.one_apply_ne rne, c] using h)

def col {k m : ℕ} (v : Fin k → ℝ) : Matrix (Fin k) (Fin (m + 1)) ℝ :=
  fun i j => if j = Fin.last m then v i else 0

def leftIdx {k m : ℕ} (i : Fin k) : Fin (k + (m + 1)) :=
  finSumFinEquiv (Sum.inl i)

def rightIdx {k m : ℕ} (i : Fin (m + 1)) : Fin (k + (m + 1)) :=
  finSumFinEquiv (Sum.inr i)

theorem left_lt_right {k m : ℕ} (i : Fin k) (j : Fin (m + 1)) :
    leftIdx (m := m) i < rightIdx (k := k) j := by
  change i.val < k + j.val
  omega

@[simp] theorem left_lt_left {k m : ℕ} {i j : Fin k} :
    leftIdx (m := m) i < leftIdx j ↔ i < j := by
  rfl

@[simp] theorem right_lt_right {k m : ℕ} {i j : Fin (m + 1)} :
    rightIdx (k := k) i < rightIdx j ↔ i < j := by
  change k + i.val < k + j.val ↔ i.val < j.val
  omega

theorem right_last {k m : ℕ} :
    rightIdx (k := k) (Fin.last m) = Fin.last (k + m) := by
  apply Fin.ext
  simp [rightIdx]

@[simp] theorem left_eq_left {k m : ℕ} {i j : Fin k} :
    leftIdx (m := m) i = leftIdx j ↔ i = j := by simp [leftIdx]

@[simp] theorem right_eq_right {k m : ℕ} {i j : Fin (m + 1)} :
    rightIdx (k := k) i = rightIdx j ↔ i = j := by simp [rightIdx]

theorem splitIdx {k m : ℕ} (i : Fin (k + (m + 1))) :
    (∃ j, i = leftIdx j) ∨ ∃ j, i = rightIdx j := by
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j => exact Or.inl ⟨j, rfl⟩
  | inr j => exact Or.inr ⟨j, rfl⟩

-- Place the new affine block above the existing action and share its final column.
def pack {k m : ℕ} (L : Sq k) (v : Fin k → ℝ) (G : Sq (m + 1)) :
    Sq (k + (m + 1)) :=
  Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks L (col v) 0 G)

@[simp] theorem pack_ll {k m : ℕ} (L : Sq k) (v : Fin k → ℝ) (G : Sq (m + 1))
    (i j : Fin k) : pack L v G (leftIdx i) (leftIdx j) = L i j := by
  simp [pack, leftIdx, Matrix.reindex_apply]

@[simp] theorem pack_lr {k m : ℕ} (L : Sq k) (v : Fin k → ℝ) (G : Sq (m + 1))
    (i : Fin k) (j : Fin (m + 1)) : pack L v G (leftIdx i) (rightIdx j) = col v i j := by
  simp [pack, leftIdx, rightIdx, Matrix.reindex_apply]

@[simp] theorem pack_rl {k m : ℕ} (L : Sq k) (v : Fin k → ℝ) (G : Sq (m + 1))
    (i : Fin (m + 1)) (j : Fin k) : pack L v G (rightIdx i) (leftIdx j) = 0 := by
  simp [pack, leftIdx, rightIdx, Matrix.reindex_apply]

@[simp] theorem pack_rr {k m : ℕ} (L : Sq k) (v : Fin k → ℝ) (G : Sq (m + 1))
    (i j : Fin (m + 1)) : pack L v G (rightIdx i) (rightIdx j) = G i j := by
  simp [pack, rightIdx, Matrix.reindex_apply]

theorem pack_one (k m : ℕ) : pack (1 : Sq k) 0 (1 : Sq (m + 1)) = 1 := by
  have hcol : col (0 : Fin k → ℝ) = (0 : Matrix (Fin k) (Fin (m + 1)) ℝ) := by
    ext i j
    simp [col]
  rw [pack, hcol, Matrix.fromBlocks_one, map_one]

theorem pack_upper {k m : ℕ} {L : Sq k} {v : Fin k → ℝ} {G : Sq (m + 1)}
    (hL : PositiveUpper L) (hG : PositiveUpper G) : PositiveUpper (pack L v G) := by
  constructor
  · intro i j
    rcases splitIdx i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases splitIdx j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simpa using hL.1 i j
    · exact fun h => (not_lt_of_gt (left_lt_right i j) h).elim
    · simp
    · simpa using hG.1 i j
  · intro i
    rcases splitIdx i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simpa using hL.2 i
    · simpa using hG.2 i

theorem col_mul {k m : ℕ} (v : Fin k → ℝ) {G : Sq (m + 1)}
    (hG : PositiveUpper G) (hEnd : G (Fin.last m) (Fin.last m) = 1) :
    (col v : Matrix (Fin k) (Fin (m + 1)) ℝ) * G = col v := by
  ext i j
  rw [Matrix.mul_apply]
  simp [col, ite_mul, last_row hG hEnd]

theorem mul_col_add {k m : ℕ} (L : Sq k) (u v : Fin k → ℝ) :
    L * (col v : Matrix (Fin k) (Fin (m + 1)) ℝ) + col u = col (L *ᵥ v + u) := by
  ext i j
  by_cases h : j = Fin.last m <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, col, h]

theorem pack_mul {k m : ℕ} (L M : Sq k) (u v : Fin k → ℝ) (G H : Sq (m + 1))
    (hH : PositiveUpper H) (hEnd : H (Fin.last m) (Fin.last m) = 1) :
    pack (L * M) (L *ᵥ v + u) (G * H) = pack L u G * pack M v H := by
  simp only [pack, ← map_mul, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [col_mul u hH hEnd, mul_col_add]

theorem pack_adm_right {k m : ℕ} (L : Sq k) (v : Fin k → ℝ) {G : Sq (m + 1)}
    (hG : Admissible (Fin.last m) G) (hne : G ≠ 1) :
    Admissible (Fin.last (k + m)) (pack (k := k) (m := m) L v G) := by
  rcases hG.resolve_left hne with ⟨r, hr, hrows⟩
  right
  refine ⟨rightIdx (k := k) (m := m) r, ?_, ?_⟩
  · simpa [← right_last (k := k) (m := m), Matrix.one_apply] using hr
  · intro i j hij
    rcases splitIdx (k := k) (m := m) i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (left_lt_right i r)
    rcases splitIdx (k := k) (m := m) j with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (hij (by simp [Matrix.one_apply_ne (left_lt_right j i).ne'])).elim
    · have h := hrows i j (by simpa [Matrix.one_apply] using hij)
      simpa [← right_last (k := k) (m := m)] using h

theorem pack_adm_left {k m : ℕ} {L : Sq k} {v : Fin k → ℝ} {r : Fin k}
    (hr : v r ≠ 0) (hL : ∀ i j, r ≤ i → L i j = (1 : Sq k) i j)
    (hv : ∀ i, r < i → v i = 0) :
    Admissible (Fin.last (k + m)) (pack (k := k) (m := m) L v 1) := by
  right
  refine ⟨leftIdx (k := k) (m := m) r, ?_, ?_⟩
  · rw [← right_last (k := k) (m := m), pack_lr,
      Matrix.one_apply_ne (left_lt_right r (Fin.last m)).ne]
    simpa [col] using hr
  · intro i j hij
    rcases splitIdx (k := k) (m := m) i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · by_cases hi : i < r
      · exact Or.inl (left_lt_left.mpr hi)
      rcases splitIdx (k := k) (m := m) j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (hij (by simpa [Matrix.one_apply] using hL i j (le_of_not_gt hi))).elim
      · have h : j = Fin.last m ∧ v i ≠ 0 := by
          have hne : col v i j ≠ 0 := by
            simpa [Matrix.one_apply_ne (left_lt_right i j).ne] using hij
          have hj : j = Fin.last m := by
            by_contra hn
            exact hne (by simp [col, hn])
          exact ⟨hj, by simpa [col, hj] using hne⟩
        have hir : i = r := le_antisymm (le_of_not_gt (fun hlt => h.2 (hv i hlt))) (le_of_not_gt hi)
        exact Or.inr ⟨congrArg (leftIdx (k := k) (m := m)) hir, (congrArg (rightIdx (k := k) (m := m)) h.1).trans right_last⟩
    · rcases splitIdx (k := k) (m := m) j with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (hij (by simp [Matrix.one_apply_ne (left_lt_right j i).ne'])).elim
      · exact (hij (by simp [Matrix.one_apply])).elim

theorem shift_leading_inj {n : ℕ} {A B : Sq (n + 1)}
    (hA : PositiveUpper A) (hB : PositiveUpper B)
    (hp : leading A = leading B) (hv : shift A = shift B) : A = B := by
  have ha : corner A = corner B := by
    apply Real.log_injOn_pos (hA.2 _) (hB.2 _)
    simpa [shift, corner] using congrFun hv (Fin.last n)
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact ha
  · simp [hA.1, hB.1]
  · rename_i i
    have h := congrFun hv i.castSucc
    simp only [shift, Fin.lastCases_castSucc, ha] at h
    exact (div_left_inj' (ne_of_gt (hB.2 (Fin.last n)))).mp h
  · exact congrFun (congrFun hp _) _

theorem pack_adm_leading_one {n m : ℕ} {A : Sq (n + 1)}
    (hA : PositiveUpper A) (hp : leading A = 1) :
    Admissible (Fin.last ((n + 1) + m)) (pack (k := n + 1) (m := m) (linear A) (shift A) 1) := by
  by_cases ha : corner A = 1
  · have hL : linear A = 1 := by
      ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [linear, hp, ha, Matrix.one_apply, fun i : Fin n => (Fin.castSucc_lt_last i).ne']
    rw [hL]
    by_cases hv : shift A = 0
    · rw [hv, pack_one]
      exact Or.inl rfl
    classical
    let s := Finset.univ.filter fun i => shift A i ≠ 0
    have hs : s.Nonempty := by
      by_contra h
      apply hv
      funext i
      by_contra hi
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hmax := Finset.max'_mem s hs
    apply pack_adm_left (r := s.max' hs) (Finset.mem_filter.mp hmax).2 (by simp)
    intro i hi
    by_contra hn
    exact (not_lt_of_ge (Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))) hi
  · apply pack_adm_left (L := linear A) (v := shift A) (r := Fin.last n)
    · simpa only [shift, Fin.lastCases_last] using
        (Real.log_ne_zero_of_pos_of_ne_one (show 0 < corner A from hA.2 _) ha)
    · intro i j hi
      have hi' : i = Fin.last n := le_antisymm (Fin.le_last i) hi
      subst i
      induction j using Fin.lastCases <;>
        simp [linear, fun i : Fin n => (Fin.castSucc_lt_last i).ne']
    · intro i hi
      exact (not_lt_of_ge (Fin.le_last i) hi).elim

-- Earlier source columns occupy later target rows.
theorem embeds_all (n : ℕ) : EmbedsAdmissibly n {A | PositiveUpper A} := by
  induction n with
  | zero =>
    refine ⟨0, fun _ => 1, ?_, rfl, ?_, ?_⟩
    · intro A _ B _ _
      ext i
      exact Fin.elim0 i
    · intros
      simp
    · intro A _
      refine ⟨one_mem _, by simp, Or.inl rfl, ?_⟩
      intro h
      exfalso
      apply h
      ext i
      exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨m, f, hfInj, hfOne, hfMul, hfGood⟩ := ih
    let F : Sq (n + 1) → Sq ((n + 1) + (m + 1)) :=
      fun A => pack (linear A) (shift A) (f (leading A))
    have hFOne : F 1 = 1 := by
      dsimp only [F]
      rw [leading_one, hfOne, (affine_one n).1, (affine_one n).2, pack_one]
    have hFInj : Set.InjOn F {A | PositiveUpper A} := by
      intro A hA B hB hEq
      apply shift_leading_inj hA hB
      · apply hfInj (leading_upper hA) (leading_upper hB)
        ext i j
        have h := congrArg (fun M : Sq ((n + 1) + (m + 1)) => M (rightIdx i) (rightIdx j)) hEq
        simpa only [F, pack_rr] using h
      · funext i
        have h := congrArg
          (fun M : Sq ((n + 1) + (m + 1)) => M (leftIdx i) (rightIdx (Fin.last m))) hEq
        simpa only [F, pack_lr, col, if_pos rfl, if_true] using h
    refine ⟨(n + 1) + m, F, hFInj, hFOne, ?_, ?_⟩
    · intro A hA B hB
      change PositiveUpper A at hA
      change PositiveUpper B at hB
      have hBGood := hfGood (leading B) (leading_upper hB)
      dsimp only [F]
      rw [leading_mul hB, hfMul _ (leading_upper hA) _ (leading_upper hB),
        linear_mul hA hB, shift_mul hA hB]
      exact pack_mul _ _ _ _ _ _ hBGood.1 hBGood.2.1
    · intro A hA
      have hgood := hfGood (leading A) (leading_upper hA)
      have hupper : PositiveUpper (F A) := pack_upper (linear_upper hA) hgood.1
      have hend : F A (Fin.last ((n + 1) + m)) (Fin.last ((n + 1) + m)) = 1 := by
        rw [← right_last (k := n + 1) (m := m)]
        exact (pack_rr _ _ _ _ _).trans hgood.2.1
      have hadm : Admissible (Fin.last ((n + 1) + m)) (F A) := by
        dsimp only [F]
        by_cases h : f (leading A) = 1
        · have hp : leading A = 1 := hfInj (leading_upper hA) (one_mem n) (h.trans hfOne.symm)
          rw [h]
          exact pack_adm_leading_one hA hp
        · exact pack_adm_right _ _ hgood.2.2.1 h
      refine ⟨hupper, hend, hadm, ?_⟩
      intro hAne U _ hUend d
      exact no_diagonal hupper hend hUend hadm
        (fun h => hAne (hFInj hA (one_mem _) (h.trans hFOne.symm))) d

end OMA.BorelAffine

open OMA.S_mo_93091

theorem OMA.solution : type_of% @OMA.S_mo_93091.main := by
  refine ⟨?_, fun n => OMA.BorelAffine.embeds_all (n + 1)⟩
  intro n
  obtain ⟨m, f, hInj, hOne, hMul, hGood⟩ := OMA.BorelAffine.embeds_all (n + 1)
  exact ⟨m, f, fun _ hA _ hB h => hInj hA.1 hB.1 h, hOne,
    fun A hA B hB => hMul A hA.1 B hB.1, fun A hA => hGood A hA.1⟩
