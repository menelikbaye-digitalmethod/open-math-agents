import OMAStatements.S_mo_364759
import Mathlib

namespace OMA.P_mo_364759

open Matrix OMA.S_mo_364759

variable {n : ℕ}

lemma realify_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    realify (A * B) = realify A * realify B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, realify]
  fin_cases a <;> fin_cases b <;>
    simp [Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib, sub_eq_add_neg,
      Finset.sum_neg_distrib] <;> ring

lemma realify_one : realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [realify, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : i = j <;> by_cases h' : a = b <;> simp [h, h']

lemma realify_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) :
    realify Aᴴ = (realify A)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [realify, Matrix.transpose_apply, Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> simp

lemma realify_mem_orth {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ unitaryGroup (Fin n) ℂ) :
    realify A ∈ orthogonalGroup (Fin n × Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff, ← realify_conjTranspose, ← realify_mul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.1 hA, realify_one]

lemma diag_mem_U (d : Fin n → ℂ) :
    diagonal d ∈ unitaryGroup (Fin n) ℂ ↔ ∀ i, d i * (starRingEnd ℂ) (d i) = 1 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one, diagonal_eq_diagonal_iff]
  rfl

lemma diag_mem_SU (d : Fin n → ℂ) :
    diagonal d ∈ specialUnitaryGroup (Fin n) ℂ ↔
      (∀ i, d i * (starRingEnd ℂ) (d i) = 1) ∧ ∏ i, d i = 1 := by
  rw [mem_specialUnitaryGroup_iff, diag_mem_U, det_diagonal]

lemma realify_perm (σ : Equiv.Perm (Fin n)) (p q : Fin n × Fin 2) :
    realify (σ.permMatrix ℂ) p q = if σ p.1 = q.1 ∧ p.2 = q.2 then 1 else 0 := by
  simp only [realify, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases h : σ p.1 = q.1 <;> by_cases h' : p.2 = q.2 <;> simp [h, h']

lemma mul_realify_diag0 (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (d : Fin n → ℂ)
    (p : Fin n × Fin 2) (j : Fin n) :
    (G * realify (diagonal d)) p (j, 0) = G p (j, 0) * (d j).re + G p (j, 1) * (d j).im := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [realify, Fin.sum_univ_two]
  · intro l _ hl
    simp [realify, hl]
  · simp

lemma mul_realify_diag1 (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (d : Fin n → ℂ)
    (p : Fin n × Fin 2) (j : Fin n) :
    (G * realify (diagonal d)) p (j, 1) = -(G p (j, 0) * (d j).im) + G p (j, 1) * (d j).re := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [realify, Fin.sum_univ_two]
  · intro l _ hl
    simp [realify, hl]
  · simp

lemma realify_diag_mul0 (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (d : Fin n → ℂ)
    (i : Fin n) (q : Fin n × Fin 2) :
    (realify (diagonal d) * G) (i, 0) q = (d i).re * G (i, 0) q - (d i).im * G (i, 1) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [realify, Fin.sum_univ_two]; ring
  · intro l _ hl
    simp [realify, Ne.symm hl]
  · simp

lemma realify_diag_mul1 (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (d : Fin n → ℂ)
    (i : Fin n) (q : Fin n × Fin 2) :
    (realify (diagonal d) * G) (i, 1) q = (d i).im * G (i, 0) q + (d i).re * G (i, 1) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [realify, Fin.sum_univ_two]
  · intro l _ hl
    simp [realify, Ne.symm hl]
  · simp


/-- The complex linear part of the block `(i, j)` of a real matrix (times 2). -/
def cA (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (i j : Fin n) : ℂ :=
  ⟨G (i, 0) (j, 0) + G (i, 1) (j, 1), G (i, 1) (j, 0) - G (i, 0) (j, 1)⟩

/-- The complex antilinear part of the block `(i, j)` of a real matrix (times 2). -/
def cB (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (i j : Fin n) : ℂ :=
  ⟨G (i, 0) (j, 0) - G (i, 1) (j, 1), G (i, 1) (j, 0) + G (i, 0) (j, 1)⟩

lemma block_eq (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (d d' : Fin n → ℂ)
    (h : G * realify (diagonal d) = realify (diagonal d') * G) (i j : Fin n) :
    cA G i j * d j = d' i * cA G i j ∧
      cB G i j * (starRingEnd ℂ) (d j) = d' i * cB G i j := by
  have e00 := congrFun (congrFun h (i, 0)) (j, 0)
  have e01 := congrFun (congrFun h (i, 0)) (j, 1)
  have e10 := congrFun (congrFun h (i, 1)) (j, 0)
  have e11 := congrFun (congrFun h (i, 1)) (j, 1)
  rw [mul_realify_diag0, realify_diag_mul0] at e00
  rw [mul_realify_diag1, realify_diag_mul0] at e01
  rw [mul_realify_diag0, realify_diag_mul1] at e10
  rw [mul_realify_diag1, realify_diag_mul1] at e11
  constructor
  · apply Complex.ext
    · simp only [cA, Complex.mul_re]; linear_combination e00 + e11
    · simp only [cA, Complex.mul_im]; linear_combination e10 - e01
  · apply Complex.ext
    · simp only [cB, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linear_combination e00 - e11
    · simp only [cB, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linear_combination e10 + e01

lemma entries_zero (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (i j : Fin n)
    (hA : cA G i j = 0) (hB : cB G i j = 0) : ∀ a b, G (i, a) (j, b) = 0 := by
  have h1 := congrArg Complex.re hA
  have h2 := congrArg Complex.im hA
  have h3 := congrArg Complex.re hB
  have h4 := congrArg Complex.im hB
  simp only [cA, cB, Complex.zero_re, Complex.zero_im] at h1 h2 h3 h4
  intro a b
  fin_cases a <;> fin_cases b <;> simp <;> linarith

/-- What the normalizer condition gives for the blocks. -/
def Hyp (A B : Fin n → Fin n → ℂ) : Prop :=
  ∀ d : Fin n → ℂ, (∀ i, d i * (starRingEnd ℂ) (d i) = 1) → ∏ i, d i = 1 →
    ∃ d' : Fin n → ℂ, ∏ i, d' i = 1 ∧
      ∀ i j, (A i j ≠ 0 → d' i = d j) ∧ (B i j ≠ 0 → d' i = (starRingEnd ℂ) (d j))

/-- The test element with value `a` at `j`, `b` at `l`, `c` at `m` and 1 elsewhere. -/
def tri (j l m : Fin n) (a b c : ℂ) : Fin n → ℂ :=
  fun x => if x = j then a else if x = l then b else if x = m then c else 1

lemma tri_prod (j l m : Fin n) (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) (a b c : ℂ) :
    ∏ x, tri j l m a b c x = a * b * c := by
  have : ∀ x, tri j l m a b c x =
      (if x = j then a else 1) * (if x = l then b else 1) * (if x = m then c else 1) := by
    intro x
    unfold tri
    by_cases h1 : x = j
    · subst h1; simp [hjl, hjm]
    · by_cases h2 : x = l
      · subst h2; simp [h1, hlm]
      · simp [h1, h2]
  simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

lemma tri_unit (j l m : Fin n) (a b c : ℂ) (ha : a * (starRingEnd ℂ) a = 1)
    (hb : b * (starRingEnd ℂ) b = 1) (hc : c * (starRingEnd ℂ) c = 1) :
    ∀ x, tri j l m a b c x * (starRingEnd ℂ) (tri j l m a b c x) = 1 := by
  intro x
  unfold tri
  split_ifs <;> simp [*]

lemma third (hn : 3 ≤ n) (j l : Fin n) : ∃ m, m ≠ j ∧ m ≠ l := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [Fin.ext_iff, ne_eq] at h0 h1 h2
  omega

lemma structure_lemma (hn : 3 ≤ n) (A B : Fin n → Fin n → ℂ) (H : Hyp A B)
    (hrow : ∀ i, ∃ j, A i j ≠ 0 ∨ B i j ≠ 0) (hcol : ∀ j, ∃ i, A i j ≠ 0 ∨ B i j ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i j, j ≠ σ i → A i j = 0 ∧ B i j = 0) ∧
      ((∀ i j, B i j = 0) ∨ (∀ i j, A i j = 0)) := by
  have hI : Complex.I * (starRingEnd ℂ) Complex.I = 1 := by simp
  have hm1 : (-1 : ℂ) * (starRingEnd ℂ) (-1) = 1 := by simp
  have hIne : Complex.I ≠ -1 := by
    intro e
    have := congrArg Complex.im e
    simp at this
  have hIne' : -Complex.I ≠ -1 := by
    intro e
    have := congrArg Complex.im e
    simp at this
  have hIne2 : Complex.I ≠ -Complex.I := by
    intro e
    have := congrArg Complex.im e
    norm_num at this
  -- the test element (I, -1, I)
  have test : ∀ j l, j ≠ l → ∃ d' : Fin n → ℂ, ∀ i,
      (A i j ≠ 0 → d' i = Complex.I) ∧ (B i j ≠ 0 → d' i = -Complex.I) ∧
      (A i l ≠ 0 → d' i = -1) ∧ (B i l ≠ 0 → d' i = -1) := by
    intro j l hjl
    obtain ⟨m, hmj, hml⟩ := third hn j l
    obtain ⟨d', -, hd'⟩ := H (tri j l m Complex.I (-1) Complex.I)
      (tri_unit _ _ _ _ _ _ hI hm1 hI)
      (by rw [tri_prod _ _ _ hjl (Ne.symm hmj) (Ne.symm hml)]; simp)
    have dj : tri j l m Complex.I (-1) Complex.I j = Complex.I := by simp [tri]
    have dl : tri j l m Complex.I (-1) Complex.I l = -1 := by simp [tri, Ne.symm hjl]
    refine ⟨d', fun i => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · rw [(hd' i j).1 h, dj]
    · rw [(hd' i j).2 h, dj]; simp
    · rw [(hd' i l).1 h, dl]
    · rw [(hd' i l).2 h, dl]; simp
  have stepa : ∀ i j, A i j ≠ 0 → B i j ≠ 0 → False := by
    intro i j hA hB
    obtain ⟨l, hlj, -⟩ := third hn j j
    obtain ⟨d', hd'⟩ := test j l (Ne.symm hlj)
    have e1 := (hd' i).1 hA
    have e2 := (hd' i).2.1 hB
    rw [e1] at e2
    exact hIne2 e2
  have stepb : ∀ i j l, j ≠ l → (A i j ≠ 0 ∨ B i j ≠ 0) → (A i l ≠ 0 ∨ B i l ≠ 0) → False := by
    intro i j l hjl h1 h2
    obtain ⟨d', hd'⟩ := test j l hjl
    have e2 : d' i = -1 := by
      rcases h2 with h | h
      · exact (hd' i).2.2.1 h
      · exact (hd' i).2.2.2 h
    rcases h1 with h | h
    · have e1 := (hd' i).1 h
      rw [e2] at e1
      exact hIne e1.symm
    · have e1 := (hd' i).2.1 h
      rw [e2] at e1
      exact hIne' e1.symm
  choose τ hτ using hrow
  have off : ∀ i j, j ≠ τ i → A i j = 0 ∧ B i j = 0 := by
    intro i j hj
    by_contra hc
    exact stepb i j (τ i) hj (by tauto) (hτ i)
  have τsurj : Function.Surjective τ := by
    intro j
    obtain ⟨i, hi⟩ := hcol j
    refine ⟨i, ?_⟩
    by_contra hc
    have := off i j (Ne.symm hc)
    tauto
  have τbij : Function.Bijective τ := ⟨Finite.injective_iff_surjective.2 τsurj, τsurj⟩
  refine ⟨Equiv.ofBijective τ τbij, by simpa using off, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨⟨i, j, hB⟩, ⟨i', j', hA⟩⟩ := hc
  have hj : j = τ i := by
    by_contra h
    exact hB (off i j h).2
  have hj' : j' = τ i' := by
    by_contra h
    exact hA (off i' j' h).1
  subst hj hj'
  have hii : i ≠ i' := by
    rintro rfl
    exact stepa _ _ hA hB
  have hjj : τ i ≠ τ i' := fun h => hii (τbij.1 h)
  obtain ⟨j'', h1, h2⟩ := third hn (τ i) (τ i')
  obtain ⟨i'', rfl⟩ := τsurj j''
  have hi1 : i'' ≠ i := fun h => h1 (by rw [h])
  have hi2 : i'' ≠ i' := fun h => h2 (by rw [h])
  obtain ⟨d', hprod, hd'⟩ := H (tri (τ i') (τ i) (τ i'') Complex.I Complex.I (-1))
    (tri_unit _ _ _ _ _ _ hI hI hm1)
    (by rw [tri_prod _ _ _ (Ne.symm hjj) (Ne.symm h2) (Ne.symm h1)]; simp)
  have key : d' = tri i' i i'' Complex.I (-Complex.I) (-1) := by
    funext m
    by_cases m1 : m = i'
    · subst m1
      rw [(hd' m (τ m)).1 hA]
      simp [tri]
    · by_cases m2 : m = i
      · subst m2
        rw [(hd' m (τ m)).2 hB]
        simp [tri, hjj, m1]
      · by_cases m3 : m = i''
        · subst m3
          have e : tri (τ i') (τ i) (τ m) Complex.I Complex.I (-1) (τ m) = -1 := by
            simp [tri, h1, h2]
          rcases hτ m with h | h
          · rw [(hd' m (τ m)).1 h, e]; simp [tri, m1, m2]
          · rw [(hd' m (τ m)).2 h, e]; simp [tri, m1, m2]
        · have e : tri (τ i') (τ i) (τ i'') Complex.I Complex.I (-1) (τ m) = 1 := by
            simp [tri, τbij.1.eq_iff, m1, m2, m3]
          rcases hτ m with h | h
          · rw [(hd' m (τ m)).1 h, e]; simp [tri, m1, m2, m3]
          · rw [(hd' m (τ m)).2 h, e]; simp [tri, m1, m2, m3]
  rw [key, tri_prod _ _ _ (Ne.symm hii) (Ne.symm hi2) (Ne.symm hi1)] at hprod
  norm_num at hprod


lemma perm_mem_U (σ : Equiv.Perm (Fin n)) : σ.permMatrix ℂ ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul]
  simp

/-- The matrix of the complex conjugation. -/
def cmat (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  diagonal fun p => if p.2 = 0 then 1 else -1

lemma cmat_mem (n : ℕ) : cmat n ∈ orthogonalGroup (Fin n × Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff, cmat, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  split_ifs <;> simp

lemma comm_of_conj (g t s : orthogonalGroup (Fin n × Fin 2) ℝ) (h : g * t * g⁻¹ = s) :
    g.1 * t.1 = s.1 * g.1 := by
  have : g * t = s * g := by rw [← h]; group
  exact congrArg Subtype.val this

lemma hyp_of_mem (g : orthogonalGroup (Fin n × Fin 2) ℝ)
    (hg : g ∈ Subgroup.normalizer (torus n)) : Hyp (cA g.1) (cB g.1) := by
  intro d hd hp
  have hSU : diagonal d ∈ specialUnitaryGroup (Fin n) ℂ := (diag_mem_SU d).2 ⟨hd, hp⟩
  obtain ⟨t, ht1⟩ : ∃ t : orthogonalGroup (Fin n × Fin 2) ℝ, t.1 = realify (diagonal d) :=
    ⟨⟨_, realify_mem_orth (mem_specialUnitaryGroup_iff.1 hSU).1⟩, rfl⟩
  have ht : t ∈ torus n := ⟨d, hSU, ht1⟩
  obtain ⟨d', hd', e⟩ := (Subgroup.mem_set_normalizer_iff.1 hg t).1 ht
  have e2 := comm_of_conj g t _ rfl
  rw [e, ht1] at e2
  refine ⟨d', ((diag_mem_SU d').1 hd').2, fun i j => ?_⟩
  obtain ⟨h1, h2⟩ := block_eq g.1 d d' e2 i j
  constructor
  · intro hA
    exact mul_left_cancel₀ hA (by rw [h1]; ring)
  · intro hB
    exact mul_left_cancel₀ hB (by rw [h2]; ring)

lemma row_nonzero (g : orthogonalGroup (Fin n × Fin 2) ℝ) (i : Fin n) :
    ∃ j, cA g.1 i j ≠ 0 ∨ cB g.1 i j ≠ 0 := by
  by_contra h
  push Not at h
  have hz : ∀ q, g.1 (i, 0) q = 0 :=
    fun q => entries_zero g.1 i q.1 (h q.1).1 (h q.1).2 0 q.2
  have := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin n × Fin 2) ℝ).1 g.2) (i, 0)) (i, 0)
  simp [Matrix.mul_apply, hz] at this

lemma col_nonzero (g : orthogonalGroup (Fin n × Fin 2) ℝ) (j : Fin n) :
    ∃ i, cA g.1 i j ≠ 0 ∨ cB g.1 i j ≠ 0 := by
  by_contra h
  push Not at h
  have hz : ∀ p, g.1 p (j, 0) = 0 :=
    fun p => entries_zero g.1 p.1 j (h p.1).1 (h p.1).2 p.2 0
  have := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin n × Fin 2) ℝ).1 g.2) (j, 0)) (j, 0)
  simp [Matrix.mul_apply, hz] at this

lemma decomp (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hG : G ∈ orthogonalGroup (Fin n × Fin 2) ℝ) (σ : Equiv.Perm (Fin n))
    (off : ∀ i j, j ≠ σ i → cA G i j = 0 ∧ cB G i j = 0) (hB : ∀ i j, cB G i j = 0) :
    ∃ e : Fin n → ℂ, diagonal e ∈ unitaryGroup (Fin n) ℂ ∧
      G = realify (diagonal e) * realify (σ.permMatrix ℂ) := by
  have hz : ∀ i j, j ≠ σ i → ∀ a b, G (i, a) (j, b) = 0 :=
    fun i j h => entries_zero G i j (off i j h).1 (off i j h).2
  have hb1 : ∀ i j, G (i, 1) (j, 1) = G (i, 0) (j, 0) := by
    intro i j
    have := congrArg Complex.re (hB i j)
    simp only [cB, Complex.zero_re] at this
    linarith
  have hb2 : ∀ i j, G (i, 0) (j, 1) = -G (i, 1) (j, 0) := by
    intro i j
    have := congrArg Complex.im (hB i j)
    simp only [cB, Complex.zero_im] at this
    linarith
  refine ⟨fun i => ⟨G (i, 0) (σ i, 0), G (i, 1) (σ i, 0)⟩, ?_, ?_⟩
  · rw [diag_mem_U]
    intro i
    have h := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin n × Fin 2) ℝ).1 hG) (i, 0)) (i, 0)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (σ i)] at h
    · simp only [Fin.sum_univ_two, Matrix.transpose_apply, hb2, Matrix.one_apply_eq] at h
      rw [Complex.mul_conj]
      apply Complex.ext
      · simp only [Complex.ofReal_re, Complex.normSq_apply, Complex.one_re]
        linarith
      · simp
    · intro l _ hl
      simp [hz i l hl]
    · simp
  · have h0 : ∀ i j b, G (i, 0) (j, b) =
        (realify (diagonal fun i => (⟨G (i, 0) (σ i, 0), G (i, 1) (σ i, 0)⟩ : ℂ)) *
          realify (σ.permMatrix ℂ)) (i, 0) (j, b) := by
      intro i j b
      rw [realify_diag_mul0, realify_perm, realify_perm]
      by_cases hj : j = σ i
      · subst hj
        fin_cases b <;> simp [hb2]
      · simp [Ne.symm hj, hz i j hj]
    have h1 : ∀ i j b, G (i, 1) (j, b) =
        (realify (diagonal fun i => (⟨G (i, 0) (σ i, 0), G (i, 1) (σ i, 0)⟩ : ℂ)) *
          realify (σ.permMatrix ℂ)) (i, 1) (j, b) := by
      intro i j b
      rw [realify_diag_mul1, realify_perm, realify_perm]
      by_cases hj : j = σ i
      · subst hj
        fin_cases b <;> simp [hb1]
      · simp [Ne.symm hj, hz i j hj]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases a
    · exact h0 i j b
    · exact h1 i j b

lemma cA_mul_cmat (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (i j : Fin n) :
    cA (G * cmat n) i j = cB G i j := by
  apply Complex.ext <;> simp [cA, cB, cmat, Matrix.mul_diagonal, sub_eq_add_neg]

lemma cB_mul_cmat (G : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (i j : Fin n) :
    cB (G * cmat n) i j = cA G i j := by
  apply Complex.ext <;> simp [cA, cB, cmat, Matrix.mul_diagonal, sub_eq_add_neg]

lemma mem_norm_of (g : orthogonalGroup (Fin n × Fin 2) ℝ) (φ ψ : (Fin n → ℂ) → (Fin n → ℂ))
    (hφ : ∀ d, diagonal d ∈ specialUnitaryGroup (Fin n) ℂ →
      diagonal (φ d) ∈ specialUnitaryGroup (Fin n) ℂ)
    (hψ : ∀ d, diagonal d ∈ specialUnitaryGroup (Fin n) ℂ →
      diagonal (ψ d) ∈ specialUnitaryGroup (Fin n) ℂ)
    (hφψ : ∀ d, φ (ψ d) = d)
    (hc : ∀ d, g.1 * realify (diagonal d) = realify (diagonal (φ d)) * g.1) :
    g ∈ Subgroup.normalizer (torus n) := by
  rw [Subgroup.mem_set_normalizer_iff]
  intro t
  constructor
  · rintro ⟨d, hd, e⟩
    refine ⟨φ d, hφ d hd, ?_⟩
    have : g * t * g⁻¹ = ⟨realify (diagonal (φ d)),
        realify_mem_orth (mem_specialUnitaryGroup_iff.1 (hφ d hd)).1⟩ := by
      rw [mul_inv_eq_iff_eq_mul]
      apply Subtype.ext
      change g.1 * t.1 = _ * g.1
      rw [e, hc]
    rw [this]
  · rintro ⟨d, hd, e⟩
    refine ⟨ψ d, hψ d hd, ?_⟩
    have h := hc (ψ d)
    rw [hφψ] at h
    have h2 : g * ⟨realify (diagonal (ψ d)),
        realify_mem_orth (mem_specialUnitaryGroup_iff.1 (hψ d hd)).1⟩ = (g * t * g⁻¹) * g := by
      apply Subtype.ext
      change g.1 * _ = (g * t * g⁻¹).1 * g.1
      rw [e, h]
    have h3 : (⟨realify (diagonal (ψ d)),
        realify_mem_orth (mem_specialUnitaryGroup_iff.1 (hψ d hd)).1⟩ :
        orthogonalGroup (Fin n × Fin 2) ℝ) = t := by
      simpa [mul_assoc] using h2
    rw [← h3]

lemma fullTorus_sub (g : orthogonalGroup (Fin n × Fin 2) ℝ) (hg : g ∈ fullTorus n) :
    g ∈ Subgroup.normalizer (torus n) := by
  obtain ⟨e, -, he⟩ := hg
  refine mem_norm_of g id id (fun d h => h) (fun d h => h) (fun d => rfl) ?_
  intro d
  rw [he, ← realify_mul, ← realify_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [id, mul_comm]

lemma conj_sub (g : orthogonalGroup (Fin n × Fin 2) ℝ) (hg : g ∈ conjugation n) :
    g ∈ Subgroup.normalizer (torus n) := by
  have hg' : g.1 = cmat n := hg
  have hφ : ∀ d : Fin n → ℂ, diagonal d ∈ specialUnitaryGroup (Fin n) ℂ →
      diagonal (fun i => (starRingEnd ℂ) (d i)) ∈ specialUnitaryGroup (Fin n) ℂ := by
    intro d hd
    rw [diag_mem_SU] at hd ⊢
    refine ⟨fun i => ?_, ?_⟩
    · have := hd.1 i
      rw [Complex.conj_conj, mul_comm]
      exact this
    · rw [← map_prod, hd.2, map_one]
  refine mem_norm_of g _ _ hφ hφ (fun d => by simp) ?_
  intro d
  rw [hg']
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [cmat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [realify, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp
  · fin_cases a <;> fin_cases b <;> simp [hij]

lemma perm_sub (g : orthogonalGroup (Fin n × Fin 2) ℝ) (hg : g ∈ permutations n) :
    g ∈ Subgroup.normalizer (torus n) := by
  obtain ⟨σ, hσ⟩ := hg
  have hφ : ∀ (τ : Equiv.Perm (Fin n)) (d : Fin n → ℂ),
      diagonal d ∈ specialUnitaryGroup (Fin n) ℂ →
      diagonal (fun i => d (τ i)) ∈ specialUnitaryGroup (Fin n) ℂ := by
    intro τ d hd
    rw [diag_mem_SU] at hd ⊢
    exact ⟨fun i => hd.1 (τ i), by rw [Equiv.prod_comp τ d]; exact hd.2⟩
  refine mem_norm_of g (fun d i => d (σ i)) (fun d i => d (σ.symm i)) (hφ σ) (hφ σ.symm)
    (fun d => by simp) ?_
  intro d
  rw [hσ, ← realify_mul, ← realify_mul]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases h : σ i = j
  · subst h; simp
  · simp [h]

lemma le_closure (hn : 3 ≤ n) (g : orthogonalGroup (Fin n × Fin 2) ℝ)
    (hg : g ∈ Subgroup.normalizer (torus n)) :
    g ∈ Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) := by
  obtain ⟨σ, off, hcase⟩ := structure_lemma hn _ _ (hyp_of_mem g hg)
    (row_nonzero g) (col_nonzero g)
  have memD : ∀ (e : Fin n → ℂ) (he : diagonal e ∈ unitaryGroup (Fin n) ℂ),
      (⟨realify (diagonal e), realify_mem_orth he⟩ : orthogonalGroup (Fin n × Fin 2) ℝ) ∈
        Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) :=
    fun e he => Subgroup.subset_closure
      (Set.mem_union_left _ (Set.mem_union_left _ ⟨e, he, rfl⟩))
  have memP : (⟨realify (σ.permMatrix ℂ), realify_mem_orth (perm_mem_U σ)⟩ :
      orthogonalGroup (Fin n × Fin 2) ℝ) ∈
        Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) :=
    Subgroup.subset_closure (Set.mem_union_right _ ⟨σ, rfl⟩)
  have memC : (⟨cmat n, cmat_mem n⟩ : orthogonalGroup (Fin n × Fin 2) ℝ) ∈
        Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) :=
    Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_union_right _ rfl))
  rcases hcase with hB | hA
  · obtain ⟨e, he, hG⟩ := decomp g.1 g.2 σ off hB
    have hg2 : g = ⟨realify (diagonal e), realify_mem_orth he⟩ *
        ⟨realify (σ.permMatrix ℂ), realify_mem_orth (perm_mem_U σ)⟩ := Subtype.ext hG
    rw [hg2]
    exact Subgroup.mul_mem _ (memD e he) memP
  · have off' : ∀ i j, j ≠ σ i →
        cA (g.1 * cmat n) i j = 0 ∧ cB (g.1 * cmat n) i j = 0 := by
      intro i j h
      rw [cA_mul_cmat, cB_mul_cmat]
      exact ⟨(off i j h).2, (off i j h).1⟩
    have hB' : ∀ i j, cB (g.1 * cmat n) i j = 0 := by
      intro i j
      rw [cB_mul_cmat]
      exact hA i j
    obtain ⟨e, he, hG⟩ := decomp (g.1 * cmat n) (mul_mem g.2 (cmat_mem n)) σ off' hB'
    have hg2 : g = ⟨realify (diagonal e), realify_mem_orth he⟩ *
        ⟨realify (σ.permMatrix ℂ), realify_mem_orth (perm_mem_U σ)⟩ *
        (⟨cmat n, cmat_mem n⟩ : orthogonalGroup (Fin n × Fin 2) ℝ)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      exact Subtype.ext hG
    rw [hg2]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (memD e he) memP) (Subgroup.inv_mem _ memC)

lemma closure_le_norm :
    Subgroup.closure (fullTorus n ∪ conjugation n ∪ permutations n) ≤
      Subgroup.normalizer (torus n) := by
  rw [Subgroup.closure_le]
  rintro g ((hg | hg) | hg)
  · exact fullTorus_sub g hg
  · exact conj_sub g hg
  · exact perm_sub g hg

end OMA.P_mo_364759

theorem OMA.solution : type_of% @OMA.S_mo_364759.main := by
  intro k hk
  exact le_antisymm (fun g hg => OMA.P_mo_364759.le_closure (by omega) g hg)
    OMA.P_mo_364759.closure_le_norm
