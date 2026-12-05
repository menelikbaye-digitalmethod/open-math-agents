import OMAStatements.S_arxiv_1801_08751


-- Owned component: ProximitySystemDefs.lean

open scoped BigOperators



namespace OMA.ProximityCounter

def baseStep (m : ℕ) (i : Fin m) : Fin (m+1) → ℤ :=
  Fin.cases ((-1 : ℤ)^i.val)
    (fun j => (if j.val+1 = i.val then 1 else 0) - (if j = i then 1 else 0))

def boundRows (m : ℕ) : Matrix (Fin 2) (Fin (m+1)) ℤ :=
  fun i j => if j = 0 then (if i = 0 then -1 else 1) else 0

def coreMatrix (m : ℕ) : Matrix (Fin (m+2)) (Fin (m+1)) ℤ :=
  (Matrix.fromRows (baseStep m) (boundRows m)).submatrix finSumFinEquiv.symm id

def rowStep (m : ℕ) (i : Fin m) : Fin (m+2) := finSumFinEquiv (.inl i)
def rowLow (m : ℕ) : Fin (m+2) := finSumFinEquiv (.inr (0 : Fin 2))
def rowHigh (m : ℕ) : Fin (m+2) := finSumFinEquiv (.inr (1 : Fin 2))

def matrix (m : ℕ) : Matrix (Fin (m+2)) (Fin (m+1)) ℤ :=
  fun i j => (if i = rowLow m then 2 else 1) * coreMatrix m i j

def rhs (m : ℕ) (i : Fin (m+2)) : ℤ :=
  if i = rowLow m then -1 else if i = rowHigh m then 1 else 0

def pointPrefix (m : ℕ) (x : Fin (m+1) → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if h : i < m+1 then x ⟨i, h⟩ else 0

def objectiveVec (m : ℕ) (C : ℝ) : Fin (m+1) → ℝ :=
  Pi.single 0 (-C) - Pi.single (Fin.last m) 1

def integerSet (m : ℕ) : Set (Fin (m+1)) := {j | j ≠ 0}

lemma pointPrefix_zero (m : ℕ) (x : Fin (m+1) → ℝ) : pointPrefix m x 0 = 0 := by
  simp [pointPrefix]

lemma pointPrefix_succ (m : ℕ) (x : Fin (m+1) → ℝ) (i : Fin m) :
    pointPrefix m x (i.val+1) = x i.succ := by
  have h0 : i.val+1 ≠ 0 := by omega
  have hi : i.val+1 < m+1 := by omega
  simp [pointPrefix, h0, hi]
  congr 1 <;> exact Fin.ext rfl

lemma pointPrefix_castSucc (m : ℕ) (x : Fin (m+1) → ℝ) (i : Fin m) :
    pointPrefix m x i.val = if i.val = 0 then 0 else x i.castSucc := by
  have hi : i.val < m+1 := by omega
  by_cases h0 : i.val = 0
  · simp [pointPrefix, h0]
  · simp [pointPrefix, h0, hi]
    congr 1 <;> exact Fin.ext rfl

lemma pointPrefix_last (m : ℕ) (hm : 0 < m) (x : Fin (m+1) → ℝ) :
    pointPrefix m x m = x (Fin.last m) := by
  simp [pointPrefix, Nat.ne_of_gt hm]
  congr 1 <;> exact Fin.ext rfl

lemma objectiveVec_dot (m : ℕ) (C : ℝ) (x : Fin (m+1) → ℝ) :
    (∑ j, objectiveVec m C j * x j) = -C*x 0-x (Fin.last m) := by
  simp [objectiveVec, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul]

lemma baseStep_dot (m : ℕ) (i : Fin m) (x : Fin (m+1) → ℝ) :
    (∑ j, (baseStep m i j : ℝ) * x j) =
      (-1 : ℝ)^i.val*x 0+pointPrefix m x i.val-pointPrefix m x (i.val+1) := by
  classical
  rw [Fin.sum_univ_succ]
  simp only [baseStep, Fin.cases_zero, Fin.cases_succ, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  have hcur : (∑ j : Fin m, ((if j = i then 1 else 0 : ℤ) : ℝ)*x j.succ) = x i.succ := by
    simp [ite_mul]
  have hprev : (∑ j : Fin m, ((if j.val+1 = i.val then 1 else 0 : ℤ) : ℝ)*x j.succ) =
      pointPrefix m x i.val := by
    rw [pointPrefix_castSucc]
    by_cases hi : i.val = 0
    · have hn : ∀ j : Fin m, ¬j.val+1 = i.val := by intro j; omega
      simp [hi, hn]
    · have hip : 0 < i.val := by omega
      let p : Fin m := ⟨i.val-1, by omega⟩
      have he : ∀ j : Fin m, (j.val+1 = i.val) ↔ j = p := by
        intro j
        constructor
        · intro hj; apply Fin.ext; dsimp [p]; omega
        · intro hj; subst j; dsimp [p]; omega
      simp_rw [he]
      have hp : p.succ = i.castSucc := by
        apply Fin.ext
        change (i.val-1)+1 = i.val
        omega
      simp [hi, ite_mul, hp]
  rw [hcur, hprev, pointPrefix_succ]
  ring

@[simp] lemma matrix_low (m : ℕ) (j : Fin (m+1)) :
    matrix m (rowLow m) j = if j = 0 then -2 else 0 := by
  unfold matrix
  rw [if_pos rfl]
  unfold coreMatrix rowLow
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change 2 * boundRows m 0 j = _
  simp only [boundRows, ite_true]
  split_ifs <;> norm_num

@[simp] lemma matrix_high (m : ℕ) (j : Fin (m+1)) :
    matrix m (rowHigh m) j = if j = 0 then 1 else 0 := by
  have hn : rowHigh m ≠ rowLow m := by
    intro he
    have hv := congr_arg Fin.val he
    simp [rowHigh, rowLow] at hv
  unfold matrix
  rw [if_neg hn, one_mul]
  unfold coreMatrix rowHigh
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change boundRows m 1 j = _
  simp [boundRows]

@[simp] lemma matrix_step (m : ℕ) (i : Fin m) (j : Fin (m+1)) :
    matrix m (rowStep m i) j = baseStep m i j := by
  have hn : rowStep m i ≠ rowLow m := by
    intro he
    have hv := congr_arg Fin.val he
    simp [rowStep, rowLow] at hv
    omega
  unfold matrix
  rw [if_neg hn, one_mul]
  unfold coreMatrix rowStep
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

@[simp] lemma rhs_low (m : ℕ) : rhs m (rowLow m) = -1 := by simp [rhs]
@[simp] lemma rhs_high (m : ℕ) : rhs m (rowHigh m) = 1 := by
  have hn : rowHigh m ≠ rowLow m := by
    intro he
    have hv := congr_arg Fin.val he
    simp [rowHigh, rowLow] at hv
  simp [rhs, hn]
@[simp] lemma rhs_step (m : ℕ) (i : Fin m) : rhs m (rowStep m i) = 0 := by
  have hn : rowStep m i ≠ rowLow m := by
    intro he
    have hv := congr_arg Fin.val he
    simp [rowStep, rowLow] at hv
    omega
  have hn' : rowStep m i ≠ rowHigh m := by
    intro he
    have hv := congr_arg Fin.val he
    simp [rowStep, rowHigh] at hv
    omega
  simp only [rhs, if_neg hn, if_neg hn']

lemma system_iff (m : ℕ) (x : Fin (m+1) → ℝ) :
    (∀ i, (∑ j, (matrix m i j : ℝ)*x j) ≤ (rhs m i : ℝ)) ↔
      1/2 ≤ x 0 ∧ x 0 ≤ 1 ∧ ∀ i : Fin m,
        (-1 : ℝ)^i.val*x 0 ≤ pointPrefix m x (i.val+1)-pointPrefix m x i.val := by
  have hlo : (∑ j, (matrix m (rowLow m) j : ℝ)*x j) = -2*x 0 := by
    simp [ite_mul]
  have hhi : (∑ j, (matrix m (rowHigh m) j : ℝ)*x j) = x 0 := by
    simp [ite_mul]
  have hst : ∀ i : Fin m, (∑ j, (matrix m (rowStep m i) j : ℝ)*x j) =
      (-1 : ℝ)^i.val*x 0+pointPrefix m x i.val-pointPrefix m x (i.val+1) := by
    intro i
    simp only [matrix_step]
    exact baseStep_dot m i x
  constructor
  · intro h
    have h0 := h (rowLow m)
    have h1 := h (rowHigh m)
    rw [hlo, rhs_low] at h0
    rw [hhi, rhs_high] at h1
    norm_num at h0 h1
    refine ⟨by linarith, h1, ?_⟩
    intro i
    have hs := h (rowStep m i)
    rw [hst i, rhs_step] at hs
    norm_num at hs
    linarith
  · rintro ⟨h0, h1, hstep⟩ i
    let q : Fin m ⊕ Fin 2 := finSumFinEquiv.symm i
    have he : finSumFinEquiv q = i := by simp [q]
    rw [← he]
    rcases q with j | j
    · change (∑ a, (matrix m (rowStep m j) a : ℝ)*x a) ≤ (rhs m (rowStep m j) : ℝ)
      rw [hst j, rhs_step]
      norm_num
      linarith [hstep j]
    · fin_cases j
      · change (∑ a, (matrix m (rowLow m) a : ℝ)*x a) ≤ (rhs m (rowLow m) : ℝ)
        rw [hlo, rhs_low]
        norm_num
        linarith
      · change (∑ a, (matrix m (rowHigh m) a : ℝ)*x a) ≤ (rhs m (rowHigh m) : ℝ)
        rw [hhi, rhs_high]
        simpa using h1


end OMA.ProximityCounter

-- Owned component: ProximityTU_attempt003.lean

open scoped BigOperators
open Matrix

namespace OMA.ProximityCounter

def IncColumn {ι : Type*} (v : ι → ℤ) : Prop :=
  (∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1) ∧
  (∀ i j, v i = 1 → v j = 1 → i = j) ∧
  (∀ i j, v i = -1 → v j = -1 → i = j)

lemma IncColumn.comp {ι κ : Type*} {v : ι → ℤ} (h : IncColumn v)
    {f : κ → ι} (hf : Function.Injective f) : IncColumn (v ∘ f) := by
  refine ⟨fun i => h.1 (f i), ?_, ?_⟩
  · intro i j hi hj
    exact hf (h.2.1 _ _ hi hj)
  · intro i j hi hj
    exact hf (h.2.2 _ _ hi hj)

lemma incidence_column_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℤ} (h : IncColumn v) :
    (∃ i s, |s| = (1 : ℤ) ∧ v = Pi.single i s) ∨ ∑ i, v i = 0 := by
  classical
  by_cases hp : ∃ i, v i = 1
  · obtain ⟨p, hp⟩ := hp
    by_cases hn : ∃ i, v i = -1
    · obtain ⟨q, hq⟩ := hn
      have hpq : p ≠ q := by intro he; subst q; omega
      have hv : v = Pi.single p 1 - Pi.single q 1 := by
        funext i
        by_cases hi : i = p
        · subst i
          simp [hp, hpq]
        · by_cases hj : i = q
          · subst i
            simp [hq, Ne.symm hi]
          · have hz : v i = 0 := by
              rcases h.1 i with hz | ho | hm
              · exact hz
              · exact (hi (h.2.1 i p ho hp)).elim
              · exact (hj (h.2.2 i q hm hq)).elim
            simp [hz, hi, hj]
      right
      simp [hv, Finset.sum_sub_distrib]
    · left
      refine ⟨p, 1, by norm_num, ?_⟩
      funext i
      by_cases hi : i = p
      · subst i; simp [hp]
      · have hz : v i = 0 := by
          rcases h.1 i with hz | ho | hm
          · exact hz
          · exact (hi (h.2.1 i p ho hp)).elim
          · exact (hn ⟨i, hm⟩).elim
        simp [hz, hi]
  · by_cases hn : ∃ i, v i = -1
    · obtain ⟨q, hq⟩ := hn
      left
      refine ⟨q, -1, by norm_num, ?_⟩
      funext i
      by_cases hi : i = q
      · subst i; simp [hq]
      · have hz : v i = 0 := by
          rcases h.1 i with hz | ho | hm
          · exact hz
          · exact (hp ⟨i, ho⟩).elim
          · exact (hi (h.2.2 i q hm hq)).elim
        simp [hz, hi]
    · right
      apply Finset.sum_eq_zero
      intro i _
      rcases h.1 i with hz | ho | hm
      · exact hz
      · exact (hp ⟨i, ho⟩).elim
      · exact (hn ⟨i, hm⟩).elim

lemma incidence_det_bound (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ j, IncColumn (fun i => M i j)) : |M.det| ≤ 1 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hs : ∃ j i s, |s| = (1 : ℤ) ∧ (fun r => M r j) = Pi.single i s
    · obtain ⟨j, i, s, hs, hc⟩ := hs
      have hminor : |(M.submatrix i.succAbove j.succAbove).det| ≤ 1 := by
        apply ih
        intro j'
        exact (hM (j.succAbove j')).comp Fin.succAbove_right_injective
      have he := Matrix.det_succ_column M j
      rw [Finset.sum_eq_single i] at he
      · have hi : M i j = s := by simpa using congr_fun hc i
        rw [hi] at he
        rw [he, abs_mul, abs_mul, hs]
        simpa using hminor
      · intro k _ hki
        have hk : M k j = 0 := by simpa [hki] using congr_fun hc k
        simp [hk]
      · simp
    · have hsum : ∀ j, ∑ i, M i j = 0 := by
        intro j
        rcases incidence_column_form (hM j) with ⟨i, s, hs', hc⟩ | hz
        · exact (hs ⟨j, i, s, hs', hc⟩).elim
        · exact hz
      have he := Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det M 0 0
        (by intro j _; exact hsum j)
      have hz : M.det = 0 := by simpa [hsum] using he
      simp [hz]

lemma incidence_totallyUnimodular {m n : Type*} (A : Matrix m n ℤ)
    (hA : ∀ j, IncColumn (fun i => A i j)) : A.IsTotallyUnimodular := by
  intro k f g hf _
  have hb := incidence_det_bound k (A.submatrix f g)
    (fun j => (hA (g j)).comp hf)
  have hd : (A.submatrix f g).det = -1 ∨ (A.submatrix f g).det = 0 ∨
      (A.submatrix f g).det = 1 := by
    have hb' := abs_le.mp hb
    omega
  rcases hd with hd | hd | hd
  · exact ⟨-1, by simpa using hd.symm⟩
  · exact ⟨0, by simpa using hd.symm⟩
  · exact ⟨1, by simpa using hd.symm⟩

def previous {k : ℕ} (v : Fin k → ℤ) (i : Fin k) : ℤ :=
  if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0

def difference {k : ℕ} (v : Fin k → ℤ) (i : Fin k) : ℤ := v i - previous v i

lemma difference_incidence {k : ℕ} {v : Fin k → ℤ}
    (hv : ∀ i, v i = 0 ∨ v i = 1)
    (hc : ∀ i j l, i ≤ j → j ≤ l → v i = 1 → v l = 1 → v j = 1) :
    IncColumn (difference v) := by
  have hpv : ∀ i, previous v i = 0 ∨ previous v i = 1 := by
    intro i
    unfold previous
    split_ifs
    · exact hv _
    · exact Or.inl rfl
  have hpos : ∀ i j, i < j → difference v i = 1 → difference v j = 1 → False := by
    intro i j hij hi hj
    have hvi := hv i
    have hvj := hv j
    have hpi := hpv i
    have hpj := hpv j
    have hi1 : v i = 1 := by dsimp [difference] at hi; omega
    have hj1 : v j = 1 := by dsimp [difference] at hj; omega
    have hj0 : previous v j = 0 := by dsimp [difference] at hj; omega
    have hjp : 0 < j.val := by omega
    let p : Fin k := ⟨j.val - 1, by omega⟩
    have hvp : v p = 0 := by simpa [previous, hjp, p] using hj0
    have hp1 : v p = 1 := hc i p j (by change i.val ≤ j.val-1; omega) (by change j.val-1 ≤ j.val; omega) hi1 hj1
    omega
  have hneg : ∀ i j, i < j → difference v i = -1 → difference v j = -1 → False := by
    intro i j hij hi hj
    have hvi := hv i
    have hvj := hv j
    have hpi := hpv i
    have hpj := hpv j
    have hi0 : v i = 0 := by dsimp [difference] at hi; omega
    have hpi1 : previous v i = 1 := by dsimp [difference] at hi; omega
    have hpj1 : previous v j = 1 := by dsimp [difference] at hj; omega
    have hip : 0 < i.val := by
      by_contra hn
      have hz : previous v i = 0 := by simp [previous, hn]
      omega
    have hjp : 0 < j.val := by omega
    let p : Fin k := ⟨i.val - 1, by omega⟩
    let q : Fin k := ⟨j.val - 1, by omega⟩
    have hvp : v p = 1 := by simpa [previous, hip, p] using hpi1
    have hvq : v q = 1 := by simpa [previous, hjp, q] using hpj1
    have hi1 : v i = 1 := hc p i q (by change i.val-1 ≤ i.val; omega) (by change i.val ≤ j.val-1; omega) hvp hvq
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hvi := hv i
    have hpi := hpv i
    dsimp [difference]
    omega
  · intro i j hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hpos i j hij hi hj
    · exact hpos j i hji hj hi
  · intro i j hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hneg i j hij hi hj
    · exact hneg j i hji hj hi

def lowerShift (k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j => if j.val + 1 = i.val then 1 else 0

def differenceMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℤ := 1 - lowerShift k

lemma differenceMatrix_det (k : ℕ) : (differenceMatrix k).det = 1 := by
  have hl : (differenceMatrix k).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hne : i ≠ j := ne_of_lt hij
    have hn : ¬j.val + 1 = i.val := by omega
    simp [differenceMatrix, lowerShift, Matrix.one_apply, hne, hn]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  simp [differenceMatrix, lowerShift, Matrix.one_apply]

lemma differenceMatrix_mul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) (i j : Fin k) :
    (differenceMatrix k * M) i j = difference (fun l => M l j) i := by
  rw [differenceMatrix, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.sub_apply, difference]
  congr 1
  by_cases hi : 0 < i.val
  · let p : Fin k := ⟨i.val - 1, by omega⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · have hp : p.val + 1 = i.val := by dsimp [p]; omega
      simp [lowerShift, previous, hi, p, hp]
    · intro q _ hq
      have hn : ¬ q.val + 1 = i.val := by
        intro he
        apply hq
        apply Fin.ext
        dsimp [p]
        omega
      simp [lowerShift, hn]
    · simp
  · have hn : ∀ q : Fin k, ¬q.val + 1 = i.val := by intro q; omega
    simp [Matrix.mul_apply, lowerShift, hn, previous, hi]

lemma convex_columns_det_bound {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hc : ∀ j a b c, a ≤ b → b ≤ c → M a j = 1 → M c j = 1 → M b j = 1) :
    |M.det| ≤ 1 := by
  have hi : ∀ j, IncColumn (fun i => (differenceMatrix k * M) i j) := by
    intro j
    simp_rw [differenceMatrix_mul]
    exact difference_incidence (fun i => h01 i j) (fun a b c => hc j a b c)
  have hb := incidence_det_bound k (differenceMatrix k * M) hi
  rwa [Matrix.det_mul, differenceMatrix_det, one_mul] at hb

lemma integer_sign_range {z : ℤ} (h : |z| ≤ 1) : z ∈ Set.range SignType.cast := by
  have hb := abs_le.mp h
  have hd : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hd with hd | hd | hd
  · exact ⟨-1, by simpa using hd.symm⟩
  · exact ⟨0, by simpa using hd.symm⟩
  · exact ⟨1, by simpa using hd.symm⟩

lemma abs_det_le_one_of_TU {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (k : ℕ) (f : Fin k → m) (g : Fin k → n)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    |(A.submatrix f g).det| ≤ 1 := by
  obtain ⟨s, hs⟩ := hA k f g hf hg
  rw [← hs]
  cases s <;> norm_num

lemma convex_columns_totallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hc : ∀ j a b c, a ≤ b → b ≤ c → A a j = 1 → A c j = 1 → A b j = 1) :
    A.IsTotallyUnimodular := by
  classical
  intro k f g hf hg
  let s : Finset (Fin m) := Finset.univ.image f
  have hs : s.card = k := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ hf]
    simp
  let e : Fin k ↪o Fin m := s.orderEmbOfFin hs
  have hemem : ∀ i, ∃ j, f j = e i := by
    intro i
    have he := s.orderEmbOfFin_mem hs i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    exact ⟨j, hj⟩
  choose p hp using hemem
  have hp_inj : Function.Injective p := by
    intro i j hij
    apply e.injective
    rw [← hp i, ← hp j, hij]
  let pe : Equiv.Perm (Fin k) := Equiv.ofBijective p
    ⟨hp_inj, Finite.surjective_of_injective hp_inj⟩
  have hb : |(A.submatrix e g).det| ≤ 1 := by
    apply convex_columns_det_bound
    · intro i j
      exact h01 (e i) (g j)
    · intro j a b c hab hbc ha hc'
      exact hc (g j) (e a) (e b) (e c) (e.monotone hab) (e.monotone hbc) ha hc'
  have heq : A.submatrix e g = (A.submatrix f g).submatrix pe (Equiv.refl _) := by
    ext i j
    change A (e i) (g j) = A (f (p i)) (g j)
    rw [hp i]
  rw [heq, Matrix.abs_det_submatrix_equiv_equiv] at hb
  exact integer_sign_range hb

lemma signed_totallyUnimodular {m n : Type*} (A : Matrix m n ℤ)
    (hA : A.IsTotallyUnimodular) (r : m → ℤ) (c : n → ℤ)
    (hr : ∀ i, |r i| = 1) (hc : ∀ j, |c j| = 1) :
    Matrix.IsTotallyUnimodular (fun i j => r i * A i j * c j : Matrix m n ℤ) := by
  classical
  intro k f g hf hg
  have heq : Matrix.submatrix (fun i j => r i * A i j * c j : Matrix m n ℤ) f g =
      Matrix.diagonal (fun i => r (f i)) * (A.submatrix f g) *
        Matrix.diagonal (fun j => c (g j)) := by
    ext i j
    change r (f i) * A (f i) (g j) * c (g j) =
      (Matrix.diagonal (fun i => r (f i)) * (A.submatrix f g) *
        Matrix.diagonal (fun j => c (g j))) i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
  apply integer_sign_range
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    abs_mul, abs_mul]
  have hrp : |∏ i : Fin k, r (f i)| = 1 := by simp [Finset.abs_prod, hr]
  have hcp : |∏ i : Fin k, c (g i)| = 1 := by simp [Finset.abs_prod, hc]
  rw [hrp, hcp, one_mul, mul_one]
  exact abs_det_le_one_of_TU hA k f g hf hg


def intervalCore (m : ℕ) : Matrix (Fin m) (Fin (m+1)) ℤ :=
  fun i j => if j = 0 then 1 else if j.val = i.val ∨ j.val = i.val+1 then 1 else 0

lemma intervalCore_TU (m : ℕ) : (intervalCore m).IsTotallyUnimodular := by
  apply convex_columns_totallyUnimodular
  · intro i j
    simp only [intervalCore]
    split_ifs <;> simp
  · intro j a b c hab hbc ha hc
    by_cases hj : j = 0
    · simp [intervalCore, hj]
    · simp [intervalCore, hj] at ha hc ⊢
      omega


end OMA.ProximityCounter





-- Owned component: ProximityTUSystem.lean
namespace OMA.ProximityCounter

lemma sign_mul_self (i : ℕ) : (-1 : ℤ)^i*(-1 : ℤ)^i = 1 := by
  rw [← pow_add, show i+i = 2*i by omega, pow_mul]
  norm_num

lemma sign_mul_next (i : ℕ) : (-1 : ℤ)^i*(-1 : ℤ)^(i+1) = -1 := by
  rw [pow_succ, ← mul_assoc, sign_mul_self]
  norm_num

lemma baseStep_eq_signed (m : ℕ) (i : Fin m) (j : Fin (m+1)) :
    baseStep m i j = (-1 : ℤ)^i.val*intervalCore m i j*(-1 : ℤ)^j.val := by
  refine Fin.cases ?_ (fun a => ?_) j
  · simp [baseStep, intervalCore]
  · by_cases ha : a = i
    · subst a
      have hn : ¬i.val+1 = i.val := by omega
      simp [baseStep, intervalCore, hn, sign_mul_next]
    · by_cases hap : a.val+1 = i.val
      · simp only [baseStep, Fin.cases_succ, if_pos hap, if_neg ha, sub_zero,
          intervalCore, Fin.succ_ne_zero, if_false, Fin.val_succ]
        simp [hap, sign_mul_self]
      · have hn : ¬a.val+1 = i.val+1 := by
          intro h
          apply ha
          exact Fin.ext (by omega)
        have hval : a.val ≠ i.val := by intro he; exact ha (Fin.ext he)
        simp [baseStep, intervalCore, ha, hap, hn, hval]

lemma baseStep_TU (m : ℕ) : Matrix.IsTotallyUnimodular (baseStep m) := by
  have h := signed_totallyUnimodular (intervalCore m) (intervalCore_TU m)
    (fun i => (-1 : ℤ)^i.val) (fun j => (-1 : ℤ)^j.val)
    (by intro i; simp) (by intro j; simp)
  have heq : (baseStep m : Matrix (Fin m) (Fin (m+1)) ℤ) =
      (fun i j => (-1 : ℤ)^i.val*intervalCore m i j*(-1 : ℤ)^j.val) := by
    ext i j
    exact baseStep_eq_signed m i j
  rw [heq]
  exact h

lemma coreMatrix_TU (m : ℕ) : (coreMatrix m).IsTotallyUnimodular := by
  have h : (Matrix.fromRows (baseStep m) (boundRows m)).IsTotallyUnimodular := by
    apply (baseStep_TU m).fromRows_unitlike
    intro _ i
    by_cases hi : i = 0
    · refine ⟨0, -1, ?_⟩
      funext j
      simp [boundRows, hi, Pi.single_apply, eq_comm]
    · refine ⟨0, 1, ?_⟩
      funext j
      simp [boundRows, hi, Pi.single_apply, eq_comm]
  exact h.submatrix _ _

lemma matrix_minor_abs_le_two (m k : ℕ) (f : Fin k → Fin (m+2))
    (g : Fin k → Fin (m+1)) (hf : Function.Injective f) (hg : Function.Injective g) :
    |((matrix m).submatrix f g).det| ≤ 2 := by
  classical
  have hcore := abs_det_le_one_of_TU (coreMatrix_TU m) k f g hf hg
  have heq : (matrix m).submatrix f g = Matrix.of
      (fun i j => (if f i = rowLow m then (2 : ℤ) else 1) *
        ((coreMatrix m).submatrix f g) i j) := rfl
  rw [heq, Matrix.det_mul_column, abs_mul]
  by_cases hex : ∃ i, f i = rowLow m
  · obtain ⟨i, hi⟩ := hex
    have hp : (∏ a : Fin k, if f a = rowLow m then (2 : ℤ) else 1) = 2 := by
      rw [Finset.prod_eq_single i]
      · simp [hi]
      · intro j _ hji
        have hn : f j ≠ rowLow m := by
          intro hj
          apply hji
          exact hf (hj.trans hi.symm)
        simp [hn]
      · simp
    rw [hp]
    norm_num
    omega
  · have hn : ∀ i, f i ≠ rowLow m := by simpa using hex
    simp only [hn, if_false, Finset.prod_const_one, abs_one, one_mul]
    omega

lemma matrix_delta (m : ℕ) : OMA.S_arxiv_1801_08751.delta (matrix m) = 2 := by
  classical
  let S : Set ℕ := {d | ∃ (k : ℕ) (rows : Fin k ↪ Fin (m+2))
      (cols : Fin k ↪ Fin (m+1)), ((matrix m).submatrix rows cols).det.natAbs = d}
  have hbound : ∀ d ∈ S, d ≤ 2 := by
    rintro d ⟨k, f, g, rfl⟩
    have hb := matrix_minor_abs_le_two m k f g f.injective g.injective
    have hb' : (((matrix m).submatrix f g).det.natAbs : ℤ) ≤ 2 := by simpa using hb
    exact_mod_cast hb'
  have htwo : 2 ∈ S := by
    let f : Fin 1 ↪ Fin (m+2) := ⟨fun _ => rowLow m, by intro a b _; exact Subsingleton.elim a b⟩
    let g : Fin 1 ↪ Fin (m+1) := ⟨fun _ => 0, by intro a b _; exact Subsingleton.elim a b⟩
    refine ⟨1, f, g, ?_⟩
    rw [Matrix.det_fin_one]
    change (matrix m (rowLow m) 0).natAbs = 2
    simp
  have hne : S.Nonempty := ⟨2, htwo⟩
  have hbdd : BddAbove S := ⟨2, hbound⟩
  change sSup S = 2
  exact le_antisymm (csSup_le hne hbound) (le_csSup hbdd htwo)


end OMA.ProximityCounter

-- Owned component: ProximityOpt_attempt001.lean

open scoped BigOperators

namespace OMA.ProximityCounter

lemma even_sign (r : ℕ) : (-1 : ℝ) ^ (2*r) = 1 := by
  rw [pow_mul]
  norm_num

lemma odd_sign (r : ℕ) : (-1 : ℝ) ^ (2*r+1) = -1 := by
  rw [pow_add, even_sign]
  norm_num

lemma path_last_nonneg (p : ℕ → ℝ) (t : ℝ) (hp0 : p 0 = 0) :
    ∀ r : ℕ, (∀ i, i < 2*r → (-1 : ℝ)^i*t ≤ p (i+1)-p i) →
      0 ≤ p (2*r) := by
  intro r
  induction r with
  | zero => intro _; simpa [hp0]
  | succ r ih =>
    intro hstep
    have hprev := ih (fun i hi => hstep i (by omega))
    have he := hstep (2*r) (by omega)
    have ho := hstep (2*r+1) (by omega)
    rw [even_sign] at he
    rw [odd_sign] at ho
    have hn : 2*(r+1) = (2*r+1)+1 := by omega
    rw [hn]
    linarith

lemma integer_positive_step {a b : ℤ} {t : ℝ} (ht : 0 < t)
    (h : t ≤ (b : ℝ)-(a : ℝ)) : 1 ≤ (b : ℝ)-(a : ℝ) := by
  have hpos : (0 : ℝ) < ((b-a : ℤ) : ℝ) := by push_cast; linarith
  have hz : (0 : ℤ) < b-a := by exact_mod_cast hpos
  have hz' : (1 : ℤ) ≤ b-a := by omega
  exact_mod_cast hz'

lemma integer_negative_step {a b : ℤ} {t : ℝ} (ht : t < 1)
    (h : -t ≤ (b : ℝ)-(a : ℝ)) : 0 ≤ (b : ℝ)-(a : ℝ) := by
  have hpos : (-1 : ℝ) < ((b-a : ℤ) : ℝ) := by push_cast; linarith
  have hz : (-1 : ℤ) < b-a := by exact_mod_cast hpos
  have hz' : (0 : ℤ) ≤ b-a := by omega
  exact_mod_cast hz'

lemma integer_path_last_ge (p : ℕ → ℝ) (t : ℝ) (hp0 : p 0 = 0)
    (hint : ∀ i, ∃ z : ℤ, p i = (z : ℝ)) (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ r : ℕ, (∀ i, i < 2*r → (-1 : ℝ)^i*t ≤ p (i+1)-p i) →
      (r : ℝ) ≤ p (2*r) := by
  intro r
  induction r with
  | zero => intro _; simpa [hp0]
  | succ r ih =>
    intro hstep
    have hprev := ih (fun i hi => hstep i (by omega))
    have he := hstep (2*r) (by omega)
    have ho := hstep (2*r+1) (by omega)
    rw [even_sign, one_mul] at he
    rw [odd_sign, neg_one_mul] at ho
    obtain ⟨a, ha⟩ := hint (2*r)
    obtain ⟨b, hb⟩ := hint (2*r+1)
    obtain ⟨c, hc⟩ := hint ((2*r+1)+1)
    have h1 : 1 ≤ p (2*r+1)-p (2*r) := by
      rw [ha, hb]
      exact integer_positive_step ht0 (by simpa [ha, hb] using he)
    have h2 : 0 ≤ p ((2*r+1)+1)-p (2*r+1) := by
      rw [hb, hc]
      exact integer_negative_step ht1 (by simpa [hb, hc] using ho)
    have hn : 2*(r+1) = (2*r+1)+1 := by omega
    rw [hn]
    push_cast
    linarith

noncomputable def lpPrefix (i : ℕ) : ℝ := (1-(-1 : ℝ)^i)/4

lemma lpPrefix_zero : lpPrefix 0 = 0 := by norm_num [lpPrefix]

lemma lpPrefix_step (i : ℕ) :
    lpPrefix (i+1)-lpPrefix i = (-1 : ℝ)^i*(1/2) := by
  simp only [lpPrefix, pow_add, pow_one]
  ring

lemma lpPrefix_even (r : ℕ) : lpPrefix (2*r) = 0 := by
  simp [lpPrefix, even_sign]

def mixedPrefix (i : ℕ) : ℝ := ((i+1)/2 : ℕ)

lemma mixedPrefix_zero : mixedPrefix 0 = 0 := by norm_num [mixedPrefix]

lemma mixedPrefix_integral (i : ℕ) : ∃ z : ℤ, mixedPrefix i = (z : ℝ) := by
  refine ⟨Int.ofNat ((i+1)/2), ?_⟩
  exact (Int.cast_natCast ((i+1)/2)).symm

lemma mixedPrefix_even (r : ℕ) : mixedPrefix (2*r) = r := by
  unfold mixedPrefix
  congr 1
  omega

lemma mixedPrefix_step (i : ℕ) :
    (-1 : ℝ)^i*(1/2) ≤ mixedPrefix (i+1)-mixedPrefix i := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · have h : (i+1+1)/2 = (i+1)/2+1 := by omega
    simp [mixedPrefix, hi, h]
    all_goals norm_num
  · have h : (i+1+1)/2 = (i+1)/2 := by omega
    simp [mixedPrefix, hi, h]
    all_goals norm_num

lemma mixed_cost_lower (r : ℕ) (p : ℕ → ℝ) (t : ℝ) (hp0 : p 0 = 0)
    (hint : ∀ i, ∃ z : ℤ, p i = (z : ℝ)) (ht0 : 1/2 ≤ t) (ht1 : t ≤ 1)
    (hstep : ∀ i, i < 2*r → (-1 : ℝ)^i*t ≤ p (i+1)-p i) :
    ((2*r+1 : ℕ) : ℝ)/2+r ≤ ((2*r+1 : ℕ) : ℝ)*t+p (2*r) := by
  have hp := path_last_nonneg p t hp0 r hstep
  by_cases he : t = 1
  · subst t
    push_cast
    linarith
  · have hlast := integer_path_last_ge p t hp0 hint (by linarith) (lt_of_le_of_ne ht1 he) r hstep
    have hc : (0 : ℝ) ≤ ((2*r+1 : ℕ) : ℝ) := by positivity
    nlinarith

lemma mixed_optimal_last_ge (r : ℕ) (p : ℕ → ℝ) (t : ℝ) (hp0 : p 0 = 0)
    (hint : ∀ i, ∃ z : ℤ, p i = (z : ℝ)) (ht0 : 1/2 ≤ t) (ht1 : t ≤ 1)
    (hstep : ∀ i, i < 2*r → (-1 : ℝ)^i*t ≤ p (i+1)-p i)
    (hcost : ((2*r+1 : ℕ) : ℝ)*t+p (2*r) ≤ ((2*r+1 : ℕ) : ℝ)/2+r) :
    (r : ℝ) ≤ p (2*r) := by
  have hp := path_last_nonneg p t hp0 r hstep
  have htlt : t < 1 := by
    by_contra hn
    have he : t = 1 := le_antisymm ht1 (not_lt.mp hn)
    rw [he] at hcost
    push_cast at hcost
    linarith
  exact integer_path_last_ge p t hp0 hint (by linarith) htlt r hstep


end OMA.ProximityCounter

-- Owned component: ProximityBridge.lean
namespace OMA.ProximityCounter

open OMA.S_arxiv_1801_08751

def C (r : ℕ) : ℝ := ((2*r+1 : ℕ) : ℝ)

def fromPrefix (m : ℕ) (t : ℝ) (p : ℕ → ℝ) (j : Fin (m+1)) : ℝ :=
  if j = 0 then t else p j.val

@[simp] lemma fromPrefix_zero (m : ℕ) (t : ℝ) (p : ℕ → ℝ) :
    fromPrefix m t p 0 = t := by simp [fromPrefix]

lemma fromPrefix_last (m : ℕ) (hm : 0 < m) (t : ℝ) (p : ℕ → ℝ) :
    fromPrefix m t p (Fin.last m) = p m := by
  have hn : (Fin.last m : Fin (m+1)) ≠ 0 := by
    intro h
    have := congr_arg Fin.val h
    simp at this
    omega
  simp [fromPrefix, hn]

lemma pointPrefix_fromPrefix (m : ℕ) (t : ℝ) (p : ℕ → ℝ) (hp0 : p 0 = 0)
    (i : ℕ) (hi : i ≤ m) : pointPrefix m (fromPrefix m t p) i = p i := by
  by_cases h0 : i = 0
  · subst i; simp [pointPrefix, hp0]
  · have hi' : i < m+1 := by omega
    have hn : (⟨i, hi'⟩ : Fin (m+1)) ≠ 0 := by simpa [Fin.ext_iff] using h0
    simp [pointPrefix, h0, hi', fromPrefix, hn]

noncomputable def lpPoint (r : ℕ) : Fin (2*r+1) → ℝ := fromPrefix (2*r) (1/2) lpPrefix
noncomputable def mixedPoint (r : ℕ) : Fin (2*r+1) → ℝ := fromPrefix (2*r) (1/2) mixedPrefix

@[simp] lemma lpPoint_zero (r : ℕ) : lpPoint r 0 = 1/2 := by simp [lpPoint]
@[simp] lemma mixedPoint_zero (r : ℕ) : mixedPoint r 0 = 1/2 := by simp [mixedPoint]

lemma lpPoint_last (r : ℕ) (hr : 0 < r) : lpPoint r (Fin.last (2*r)) = 0 := by
  rw [lpPoint, fromPrefix_last _ (by omega), lpPrefix_even]

lemma mixedPoint_last (r : ℕ) (hr : 0 < r) : mixedPoint r (Fin.last (2*r)) = r := by
  rw [mixedPoint, fromPrefix_last _ (by omega), mixedPrefix_even]

lemma system_fromPrefix (m : ℕ) (t : ℝ) (p : ℕ → ℝ) (hp0 : p 0 = 0)
    (ht0 : 1/2 ≤ t) (ht1 : t ≤ 1)
    (hstep : ∀ i, i < m → (-1 : ℝ)^i*t ≤ p (i+1)-p i) :
    ∀ i, (∑ j, (matrix m i j : ℝ)*fromPrefix m t p j) ≤ (rhs m i : ℝ) := by
  apply (system_iff m _).mpr
  refine ⟨by simpa using ht0, by simpa using ht1, ?_⟩
  intro i
  rw [fromPrefix_zero, pointPrefix_fromPrefix _ _ _ hp0 _ (by omega),
    pointPrefix_fromPrefix _ _ _ hp0 _ (by omega)]
  exact hstep i.val i.isLt

lemma lpPoint_feasible (r : ℕ) :
    lpPoint r ∈ feasible (matrix (2*r)) (rhs (2*r)) ∅ := by
  constructor
  · exact system_fromPrefix _ _ _ lpPrefix_zero (by norm_num) (by norm_num)
      (fun i _ => (lpPrefix_step i).ge)
  · simp

lemma mixedPoint_feasible (r : ℕ) :
    mixedPoint r ∈ feasible (matrix (2*r)) (rhs (2*r)) (integerSet (2*r)) := by
  constructor
  · exact system_fromPrefix _ _ _ mixedPrefix_zero (by norm_num) (by norm_num)
      (fun i _ => mixedPrefix_step i)
  · intro j hj
    have hj' : j ≠ 0 := hj
    simpa [mixedPoint, fromPrefix, hj'] using mixedPrefix_integral j.val

/-- The counterfamily also admits a point with every coordinate integral. -/
lemma full_integer_feasible (r : ℕ) :
    ∃ x, x ∈ feasible (matrix (2*r)) (rhs (2*r)) Set.univ := by
  let p : ℕ → ℝ := fun i => 2*lpPrefix i
  refine ⟨fromPrefix (2*r) 1 p, ?_⟩
  constructor
  · apply system_fromPrefix _ _ _ (by simp [p, lpPrefix_zero]) (by norm_num) (by norm_num)
    intro i _
    have h := lpPrefix_step i
    dsimp [p]
    linarith
  · intro j _
    by_cases hj : j = 0
    · subst j
      exact ⟨1, by simp⟩
    · rcases neg_one_pow_eq_or ℝ j.val with hs | hs
      · exact ⟨0, by simp [fromPrefix, hj, p, lpPrefix, hs]⟩
      · exact ⟨1, by norm_num [fromPrefix, hj, p, lpPrefix, hs]⟩

lemma prefix_integral (m : ℕ) (x : Fin (m+1) → ℝ)
    (hx : ∀ j ∈ integerSet m, ∃ q : ℤ, x j = (q : ℝ)) :
    ∀ i, ∃ q : ℤ, pointPrefix m x i = (q : ℝ) := by
  intro i
  unfold pointPrefix
  split_ifs with h0 hi
  · exact ⟨0, by norm_num⟩
  · have hj : (⟨i, hi⟩ : Fin (m+1)) ≠ 0 := by simpa [Fin.ext_iff] using h0
    exact hx ⟨i, hi⟩ hj
  · exact ⟨0, by norm_num⟩

lemma lpPoint_optimal (r : ℕ) (hr : 0 < r) :
    IsOptimal (objectiveVec (2*r) (C r))
      (feasible (matrix (2*r)) (rhs (2*r)) ∅) (lpPoint r) := by
  refine ⟨lpPoint_feasible r, ?_⟩
  intro y hy
  have hs := (system_iff (2*r) y).mp hy.1
  have hl := path_last_nonneg (pointPrefix (2*r) y) (y 0)
    (pointPrefix_zero _ _) r (fun i hi => hs.2.2 ⟨i, hi⟩)
  rw [pointPrefix_last _ (by omega)] at hl
  rw [objectiveVec_dot, objectiveVec_dot, lpPoint_zero, lpPoint_last r hr]
  have hc : 0 ≤ C r := by unfold C; positivity
  nlinarith [hs.1]

lemma mixedPoint_optimal (r : ℕ) (hr : 0 < r) :
    IsOptimal (objectiveVec (2*r) (C r))
      (feasible (matrix (2*r)) (rhs (2*r)) (integerSet (2*r))) (mixedPoint r) := by
  refine ⟨mixedPoint_feasible r, ?_⟩
  intro y hy
  have hs := (system_iff (2*r) y).mp hy.1
  have hl := mixed_cost_lower r (pointPrefix (2*r) y) (y 0)
    (pointPrefix_zero _ _) (prefix_integral _ _ hy.2) hs.1 hs.2.1
    (fun i hi => hs.2.2 ⟨i, hi⟩)
  rw [pointPrefix_last _ (by omega)] at hl
  change C r/2+(r : ℝ) ≤ C r*y 0+y (Fin.last (2*r)) at hl
  rw [objectiveVec_dot, objectiveVec_dot, mixedPoint_zero, mixedPoint_last r hr]
  linarith

lemma any_mixed_optimal_last (r : ℕ) (hr : 0 < r) (y : Fin (2*r+1) → ℝ)
    (hy : IsOptimal (objectiveVec (2*r) (C r))
      (feasible (matrix (2*r)) (rhs (2*r)) (integerSet (2*r))) y) :
    (r : ℝ) ≤ y (Fin.last (2*r)) := by
  have hs := (system_iff (2*r) y).mp hy.1.1
  have hcost := hy.2 (mixedPoint r) (mixedPoint_feasible r)
  rw [objectiveVec_dot, objectiveVec_dot, mixedPoint_zero, mixedPoint_last r hr] at hcost
  have hc : C r*y 0+y (Fin.last (2*r)) ≤ C r/2+(r : ℝ) := by linarith
  have hl := mixed_optimal_last_ge r (pointPrefix (2*r) y) (y 0)
    (pointPrefix_zero _ _) (prefix_integral _ _ hy.1.2) hs.1 hs.2.1
    (fun i hi => hs.2.2 ⟨i, hi⟩) (by simpa [C, pointPrefix_last _ (by omega : 0 < 2*r)] using hc)
  simpa [pointPrefix_last _ (by omega : 0 < 2*r)] using hl

lemma distance_lower (r : ℕ) (hr : 0 < r) (y : Fin (2*r+1) → ℝ)
    (hy : IsOptimal (objectiveVec (2*r) (C r))
      (feasible (matrix (2*r)) (rhs (2*r)) (integerSet (2*r))) y) :
    (r : ℝ) ≤ ‖lpPoint r-y‖ := by
  have hl := any_mixed_optimal_last r hr y hy
  have hn := norm_le_pi_norm (lpPoint r-y) (Fin.last (2*r))
  have ha : |y (Fin.last (2*r))| ≤ ‖lpPoint r-y‖ := by
    simpa [Pi.sub_apply, lpPoint_last r hr, Real.norm_eq_abs] using hn
  exact hl.trans ((le_abs_self _).trans ha)

def rootProposition : Prop :=
  ∃ f : {d : ℕ // 0 < d} → ℝ,
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
      (b : Fin m → ℤ) (c : Fin n → ℝ) (I J : Set (Fin n)),
      ∀ h : 0 < delta A,
        (∃ z, IsOptimal c (feasible A b J) z) →
        ∀ w, IsOptimal c (feasible A b I) w →
          ∃ z, IsOptimal c (feasible A b J) z ∧ ‖w-z‖ ≤ f ⟨delta A, h⟩

lemma disproof_from_delta (hdelta : ∀ m, delta (matrix m) = 2) : ¬rootProposition := by
  rintro ⟨f, hf⟩
  obtain ⟨r, hr⟩ := exists_nat_gt (max (f ⟨2, by norm_num⟩) 0)
  have hr0 : 0 < r := by
    have hreal : (0 : ℝ) < r := lt_of_le_of_lt (le_max_right _ _) hr
    exact_mod_cast hreal
  have hrf : f ⟨2, by norm_num⟩ < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr
  have hd : 0 < delta (matrix (2*r)) := by rw [hdelta]; norm_num
  obtain ⟨y, hy, hb⟩ := hf (2*r+2) (2*r+1) (matrix (2*r)) (rhs (2*r))
    (objectiveVec (2*r) (C r)) ∅ (integerSet (2*r)) hd
    ⟨mixedPoint r, mixedPoint_optimal r hr0⟩ (lpPoint r) (lpPoint_optimal r hr0)
  have he : (⟨delta (matrix (2*r)), hd⟩ : {d : ℕ // 0 < d}) = ⟨2, by norm_num⟩ :=
    Subtype.ext (hdelta (2*r))
  rw [he] at hb
  have hl := distance_lower r hr0 y hy
  linarith


end OMA.ProximityCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_08751.main) := by
  change ¬ OMA.ProximityCounter.rootProposition
  exact OMA.ProximityCounter.disproof_from_delta OMA.ProximityCounter.matrix_delta
