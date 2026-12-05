import OMAStatements.S_mo_514920

open OMA.S_mo_514920 Polynomial Matrix

namespace P_mo_514920

private def bitVal (b : Bool) : ℤ := if b then 1 else 0

private noncomputable def stepMat (c : Bool) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![X - C (bitVal c), -1; 1, 0]

private noncomputable def transMat : List Bool → Matrix (Fin 2) (Fin 2) ℤ[X]
  | [] => 1
  | c :: cs => stepMat c * transMat cs

private theorem transMat_append (u v : List Bool) :
    transMat (u ++ v) = transMat u * transMat v := by
  induction u with
  | nil => simp [transMat]
  | cons c u ih => simp [transMat, ih, mul_assoc]

private theorem det_stepMat (c : Bool) : (stepMat c).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [stepMat]

private theorem det_transMat (b : List Bool) : (transMat b).det = 1 := by
  induction b with
  | nil => simp [transMat]
  | cons c b ih => simp [transMat, Matrix.det_mul, det_stepMat, ih]

private noncomputable def Kmat : Matrix (Fin 2) (Fin 2) ℤ[X] := !![1, 0; 0, -1]

private theorem Kmat_mul_Kmat : Kmat * Kmat = 1 := by
  simp [Kmat, Matrix.one_fin_two]

private theorem Kmat_conj_mul (A B : Matrix (Fin 2) (Fin 2) ℤ[X]) :
    (Kmat * A * Kmat) * (Kmat * B * Kmat) = Kmat * (A * B) * Kmat := by
  calc
    Kmat * A * Kmat * (Kmat * B * Kmat)
        = Kmat * A * (Kmat * Kmat) * B * Kmat := by simp only [mul_assoc]
    _ = Kmat * (A * B) * Kmat := by rw [Kmat_mul_Kmat]; simp only [mul_one, mul_assoc]

private theorem Kmat_conj_invol (A : Matrix (Fin 2) (Fin 2) ℤ[X]) :
    Kmat * (Kmat * A * Kmat) * Kmat = A := by
  calc
    Kmat * (Kmat * A * Kmat) * Kmat
        = (Kmat * Kmat) * A * (Kmat * Kmat) := by simp only [mul_assoc]
    _ = A := by rw [Kmat_mul_Kmat, one_mul, mul_one]

private theorem Kmat_conj_entries (M : Matrix (Fin 2) (Fin 2) ℤ[X]) :
    (Kmat * Mᵀ * Kmat) 0 0 = M 0 0 ∧
    (Kmat * Mᵀ * Kmat) 1 0 = -M 0 1 ∧
    (Kmat * Mᵀ * Kmat) 0 1 = -M 1 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  simp [Kmat]

private theorem stepMat_transpose (c : Bool) :
    (stepMat c)ᵀ = Kmat * stepMat c * Kmat := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [stepMat, Kmat]

private theorem stepMat_eq_conj (c : Bool) :
    stepMat c = Kmat * (stepMat c)ᵀ * Kmat := by
  rw [stepMat_transpose, Kmat_conj_invol]

private theorem transMat_reverse (b : List Bool) :
    transMat b.reverse = Kmat * (transMat b)ᵀ * Kmat := by
  induction b with
  | nil => simp [transMat, Kmat_mul_Kmat]
  | cons c b ih =>
    rw [List.reverse_cons, transMat_append, ih]
    have hc : transMat [c] = Kmat * (stepMat c)ᵀ * Kmat := by
      simpa [transMat] using stepMat_eq_conj c
    rw [hc, Kmat_conj_mul, transMat, Matrix.transpose_mul]

private theorem tridiagMat_charmatrix_submatrix_succ (c : Bool) (cs : List Bool) :
    (tridiagMat (c :: cs)).charmatrix.submatrix Fin.succ Fin.succ =
      (tridiagMat cs).charmatrix := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp [tridiagMat]
  · have h1 : (i.succ : Fin (cs.length + 1)) ≠ j.succ := (Fin.succ_injective _).ne hij
    simp [tridiagMat, hij, h1]

private theorem tridiagMat_charmatrix_submatrix_succ_one (c d : Bool) (rest : List Bool) :
    ((tridiagMat (c :: d :: rest)).charmatrix.submatrix Fin.succ
      ((1 : Fin (rest.length + 2)).succAbove)).submatrix Fin.succ Fin.succ =
      (tridiagMat rest).charmatrix := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply]
  have hs1 : (1 : Fin (rest.length + 2)).succAbove j.succ = j.succ.succ := by
    apply Fin.succAbove_of_le_castSucc
    simp [Fin.le_def]
  rw [hs1]
  by_cases hij : i = j
  · subst hij
    simp [tridiagMat]
  · have h1 : (i.succ.succ : Fin (rest.length + 2)) ≠ j.succ.succ := by
      intro h
      exact hij (Fin.succ_injective _ (Fin.succ_injective _ h))
    simp [tridiagMat, hij, h1]

private theorem charpoly_tridiagMat_cons_cons (c d : Bool) (rest : List Bool) :
    (tridiagMat (c :: d :: rest)).charpoly =
      (X - C (bitVal c)) * (tridiagMat (d :: rest)).charpoly - (tridiagMat rest).charpoly := by
  dsimp only [Matrix.charpoly]
  rw [Matrix.det_succ_row_zero]
  let M := (tridiagMat (c :: d :: rest)).charmatrix
  change ∑ j : Fin (rest.length + 2),
      (-1 : ℤ[X]) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det =
      (X - C (bitVal c)) * (tridiagMat (d :: rest)).charmatrix.det -
        (tridiagMat rest).charmatrix.det
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest_zero : ∑ k : Fin rest.length,
      (-1 : ℤ[X]) ^ ((k.succ.succ : Fin (rest.length + 2)) : ℕ) *
        M 0 k.succ.succ * (M.submatrix Fin.succ k.succ.succ.succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hM0 : M 0 k.succ.succ = 0 := by
      simp only [M, Matrix.charmatrix_apply, Matrix.diagonal_apply, tridiagMat]
      split_ifs <;> simp_all [Fin.ext_iff]
    simp [hM0]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
    Fin.val_succ, zero_add, pow_one, neg_mul]
  have hM00 : M 0 0 = X - C (bitVal c) := by
    dsimp only [M]
    rw [Matrix.charmatrix_apply]
    simp [tridiagMat, bitVal]
    cases c <;> simp
  have hM01 : M 0 ((0 : Fin (rest.length + 1)).succ) = -1 := by
    dsimp only [M]
    rw [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero 0).symm]
    simp [tridiagMat]
  have hdet0 : (M.submatrix Fin.succ Fin.succ).det = (tridiagMat (d :: rest)).charmatrix.det :=
    congrArg Matrix.det (tridiagMat_charmatrix_submatrix_succ c (d :: rest))
  let N := M.submatrix Fin.succ ((0 : Fin (rest.length + 1)).succ.succAbove)
  have hdet1 : N.det = -(tridiagMat rest).charmatrix.det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hcol0 : ∑ k : Fin rest.length,
        (-1 : ℤ[X]) ^ (k.succ : ℕ) * N k.succ 0 * (N.submatrix k.succ.succAbove Fin.succ).det = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hN : N k.succ 0 = 0 := by
        dsimp only [N, M]
        rw [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne]
        · simp [tridiagMat, Fin.succAbove]
        · simp [Fin.ext_iff, Fin.succAbove]
      simp [hN]
    have hN00 : N 0 0 = -1 := by
      dsimp only [N, M]
      rw [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply_ne]
      · simp [tridiagMat, Fin.succAbove]
      · simp [Fin.succAbove]
    have hNsub : (N.submatrix Fin.succ Fin.succ).det = (tridiagMat rest).charmatrix.det :=
      congrArg Matrix.det (tridiagMat_charmatrix_submatrix_succ_one c d rest)
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [hN00, hNsub, hcol0]
    ring
  rw [hM00, hdet0, hM01]
  have hN_eq : M.submatrix Fin.succ ((0 : Fin (rest.length + 1)).succ).succAbove = N := rfl
  simp only [Fin.val_succ] at hrest_zero
  rw [hN_eq, hdet1, hrest_zero]
  ring

private theorem transMat_cons_cons_00 (c d : Bool) (rest : List Bool) :
    transMat (c :: d :: rest) 0 0 =
      (X - C (bitVal c)) * transMat (d :: rest) 0 0 - transMat rest 0 0 := by
  have h1 : transMat (c :: d :: rest) = stepMat c * transMat (d :: rest) := rfl
  have h2 : transMat (d :: rest) 1 0 = transMat rest 0 0 := by
    change (stepMat d * transMat rest) 1 0 = transMat rest 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [stepMat]
  rw [h1, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [stepMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  ring

private theorem charpoly_eq_transMat (b : List Bool) :
    (tridiagMat b).charpoly = transMat b 0 0 := by
  suffices ∀ n : ℕ, ∀ b : List Bool, b.length = n → (tridiagMat b).charpoly = transMat b 0 0 from
    this b.length b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb
    cases b with
    | nil =>
      dsimp only [Matrix.charpoly]
      simp [transMat]
    | cons c cs =>
      cases cs with
      | nil =>
        dsimp only [Matrix.charpoly]
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        simp [Matrix.charmatrix_apply, tridiagMat, transMat, stepMat, bitVal]
      | cons d rest =>
        rw [charpoly_tridiagMat_cons_cons, transMat_cons_cons_00]
        have ih1 := ih (rest.length + 1) (by rw [← hb]; simp) (d :: rest) rfl
        have ih2 := ih rest.length (by rw [← hb]; simp) rest rfl
        rw [ih1, ih2]

private theorem charpoly_reverse (b : List Bool) :
    (tridiagMat b.reverse).charpoly = (tridiagMat b).charpoly := by
  rw [charpoly_eq_transMat, charpoly_eq_transMat, transMat_reverse]
  exact (Kmat_conj_entries (transMat b)).1

private def binIdx {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if b i then 2 ^ (i : ℕ) else 0

private theorem binIdx_lt {n : ℕ} (b : Fin n → Bool) : binIdx b < 2 ^ n := by
  have h : ∀ (m : ℕ) (f : Fin m → Bool), (∑ i : Fin m, if f i then 2 ^ (i : ℕ) else 0) < 2 ^ m := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ihm =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have h1 := ihm (fun i => f i.castSucc)
      simp only [Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
  exact h n b

private theorem binIdx_injective {n : ℕ} : Function.Injective (@binIdx n) := by
  have h : ∀ (m : ℕ) (f g : Fin m → Bool),
      (∑ i : Fin m, if f i then 2 ^ (i : ℕ) else 0) =
      (∑ i : Fin m, if g i then 2 ^ (i : ℕ) else 0) → f = g := by
    intro m
    induction m with
    | zero => intro f g _; ext i; exact Fin.elim0 i
    | succ m ihm =>
      intro f g hfg
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hfg
      have hf : (∑ i : Fin m, if f i.castSucc then 2 ^ (i : ℕ) else 0) < 2 ^ m :=
        binIdx_lt (fun i => f i.castSucc)
      have hg : (∑ i : Fin m, if g i.castSucc then 2 ^ (i : ℕ) else 0) < 2 ^ m :=
        binIdx_lt (fun i => g i.castSucc)
      simp only [Fin.val_castSucc, Fin.val_last] at hfg
      have hlast : f (Fin.last m) = g (Fin.last m) := by
        cases hfl : f (Fin.last m) <;> cases hgl : g (Fin.last m) <;> simp_all; omega
      have hinit : (fun i : Fin m => f i.castSucc) = (fun i : Fin m => g i.castSucc) := by
        apply ihm
        cases hfl : f (Fin.last m) <;> cases hgl : g (Fin.last m) <;> simp_all
      ext i
      exact Fin.lastCases (by simp [hlast]) (fun j => by simpa using congrFun hinit j) i
  exact h n

private noncomputable def revCanon (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b => binIdx b ≤ binIdx (b ∘ Fin.rev)

private noncomputable def palSet (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun b => b ∘ Fin.rev = b

private theorem palSet_subset_revCanon (n : ℕ) : palSet n ⊆ revCanon n := by
  intro b hb
  simp only [palSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  simp [revCanon, hb]

private theorem palSet_card_le (n : ℕ) : (palSet n).card ≤ 2 ^ ((n + 1) / 2) := by
  let half : (Fin n → Bool) → (Fin ((n + 1) / 2) → Bool) :=
    fun b i => b ⟨i.1, by omega⟩
  have hinj : Set.InjOn half (palSet n) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, palSet, Finset.mem_filter] at ha hb
    have ha' := ha.2
    have hb' := hb.2
    ext j
    by_cases hj : (j : ℕ) < (n + 1) / 2
    · exact congrFun hab ⟨j.1, hj⟩
    · have hjr : (j.rev : ℕ) < (n + 1) / 2 := by
        simp [Fin.val_rev]
        omega
      have h1 : a j = a j.rev := by simpa using (congrFun ha' j).symm
      have h2 : b j = b j.rev := by simpa using (congrFun hb' j).symm
      rw [h1, h2]
      exact congrFun hab ⟨j.rev.1, hjr⟩
  calc
    (palSet n).card ≤ ((palSet n).image half).card := (Finset.card_image_of_injOn hinj).ge
    _ ≤ (Finset.univ : Finset (Fin ((n + 1) / 2) → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ ((n + 1) / 2) := by simp

private theorem revCanon_card_formula (n : ℕ) :
    2 * (revCanon n).card = 2 ^ n + (palSet n).card := by
  let revFn : (Fin n → Bool) → (Fin n → Bool) := fun b => b ∘ Fin.rev
  have hrev_inv : ∀ b, revFn (revFn b) = b := by
    intro b; ext i; simp [revFn]
  have hrev_inj : Function.Injective revFn := fun a b h => by
    rw [← hrev_inv a, ← hrev_inv b, h]
  let Q := Finset.univ \ palSet n
  let R1 := revCanon n \ palSet n
  have hR1_sub : R1 ⊆ Q := by
    intro b hb
    simp only [R1, Q, Finset.mem_sdiff, Finset.mem_univ, true_and] at hb ⊢
    exact hb.2
  have himg_sub : R1.image revFn ⊆ Q := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, palSet, Finset.mem_filter]
    intro hfix
    have h2 : revFn a = a := by
      change revFn (revFn a) = revFn a at hfix
      rw [hrev_inv] at hfix
      exact hfix.symm
    simp only [R1, Finset.mem_sdiff, palSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha.2 h2
  have hdisj : Disjoint R1 (R1.image revFn) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rcases Finset.mem_image.mp hb2 with ⟨a, ha, rfl⟩
    simp only [R1, Finset.mem_sdiff, revCanon, palSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 ha
    have hle1 : binIdx (revFn a) ≤ binIdx a := by simpa [revFn, hrev_inv] using hb1.1
    have hle2 : binIdx a ≤ binIdx (revFn a) := ha.1
    have heq : a = revFn a := binIdx_injective (le_antisymm hle2 hle1)
    exact ha.2 heq.symm
  have hunion : R1 ∪ R1.image revFn = Q := by
    apply Finset.Subset.antisymm (Finset.union_subset hR1_sub himg_sub)
    intro b hb
    simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, palSet, Finset.mem_filter] at hb
    by_cases hle : binIdx b ≤ binIdx (revFn b)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, by simpa [palSet] using hb⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨revFn b, ?_, hrev_inv b⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change binIdx (revFn b) ≤ binIdx (revFn (revFn b))
        rw [hrev_inv]
        omega
      · simp only [palSet, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hfix
        apply hb
        change revFn (revFn b) = revFn b at hfix
        rw [hrev_inv] at hfix
        exact hfix.symm
  have hQcard : 2 * R1.card = Q.card := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_image_of_injective _ hrev_inj] at this
    omega
  have hRcard : (revCanon n).card = R1.card + (palSet n).card := by
    have := Finset.card_sdiff_add_card_inter (revCanon n) (palSet n)
    rw [Finset.inter_eq_right.mpr (palSet_subset_revCanon n)] at this
    exact this.symm
  have hQtotal : Q.card + (palSet n).card = 2 ^ n := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n → Bool)) (palSet n)
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at this
    exact this
  omega

private theorem revCanon_card_le (n : ℕ) (hn : 0 < n) :
    (revCanon n).card ≤ 2 ^ (n - 1) + 2 ^ ((n + 1) / 2 - 1) := by
  have h1 := revCanon_card_formula n
  have h2 := palSet_card_le n
  have hpow1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [pow_succ']
  have hhalf_pos : 0 < (n + 1) / 2 := by omega
  have hpow2 : 2 ^ ((n + 1) / 2) = 2 * 2 ^ ((n + 1) / 2 - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hhalf_pos.ne'
    rw [hm]
    simp [pow_succ']
  omega

private theorem image_revCanon_eq (n : ℕ) :
    (Finset.univ : Finset (Fin n → Bool)).image (fun b => (tridiagMat (List.ofFn b)).charpoly) =
      (revCanon n).image (fun b => (tridiagMat (List.ofFn b)).charpoly) := by
  apply Finset.Subset.antisymm
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨b, _, rfl⟩
    by_cases hle : binIdx b ≤ binIdx (b ∘ Fin.rev)
    · exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
    · refine Finset.mem_image.mpr ⟨b ∘ Fin.rev, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcomp : (b ∘ Fin.rev) ∘ Fin.rev = b := by ext i; simp
        rw [hcomp]; omega
      · have hrev : List.ofFn (b ∘ Fin.rev) = (List.ofFn b).reverse := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_ofFn, List.getElem_reverse, Function.comp_apply,
              List.length_ofFn]
            congr 1
            ext
            simp [Fin.val_rev]
            omega
        rw [hrev, charpoly_reverse]
  · exact Finset.image_subset_image (Finset.filter_subset _ _)

private theorem distinctCharpolyCount_upper (n : ℕ) (hn : 0 < n) :
    distinctCharpolyCount n ≤ 2 ^ (n - 1) + 2 ^ ((n + 1) / 2 - 1) := by
  rw [distinctCharpolyCount, image_revCanon_eq]
  exact (Finset.card_image_le).trans (revCanon_card_le n hn)

private noncomputable def Cmat (Q : Matrix (Fin 2) (Fin 2) ℤ[X]) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![Q 0 0, 0; Q 1 0, 1]

private noncomputable def Bmat (p r : ℤ[X]) (c : Bool) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![p * (X - C (bitVal c)) - r, -1; 1, 0]

private noncomputable def Bprod (p r : ℤ[X]) : List Bool → Matrix (Fin 2) (Fin 2) ℤ[X]
  | [] => 1
  | c :: cs => Bmat p r c * Bprod p r cs

private theorem Bprod_append (p r : ℤ[X]) (u v : List Bool) :
    Bprod p r (u ++ v) = Bprod p r u * Bprod p r v := by
  induction u with
  | nil => simp [Bprod]
  | cons c u ih => simp [Bprod, ih, mul_assoc]

private theorem Bmat_transpose (p r : ℤ[X]) (c : Bool) :
    (Bmat p r c)ᵀ = Kmat * Bmat p r c * Kmat := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Bmat, Kmat]

private theorem Bmat_eq_conj (p r : ℤ[X]) (c : Bool) :
    Bmat p r c = Kmat * (Bmat p r c)ᵀ * Kmat := by
  rw [Bmat_transpose, Kmat_conj_invol]

private theorem Bprod_reverse (p r : ℤ[X]) (s : List Bool) :
    Bprod p r s.reverse = Kmat * (Bprod p r s)ᵀ * Kmat := by
  induction s with
  | nil => simp [Bprod, Kmat_mul_Kmat]
  | cons c s ih =>
    rw [List.reverse_cons, Bprod_append, ih]
    have hc : Bprod p r [c] = Kmat * (Bmat p r c)ᵀ * Kmat := by
      simpa [Bprod] using Bmat_eq_conj p r c
    rw [hc, Kmat_conj_mul, Bprod, Matrix.transpose_mul]

private theorem intertwine_step (Q : Matrix (Fin 2) (Fin 2) ℤ[X]) (hdet : Q.det = 1) (c : Bool) :
    Q * stepMat c * Cmat Q = Cmat Q * Bmat (Q 0 0) (Q 1 0 - Q 0 1) c := by
  have hd : Q 0 0 * Q 1 1 = 1 + Q 0 1 * Q 1 0 := by
    have h : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
    linear_combination h
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [stepMat, Cmat, Bmat, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals
    try ring
    try (rw [show Q 1 1 * Q 0 0 = Q 0 0 * Q 1 1 from mul_comm _ _, hd]; ring)

private def interleave (w : List Bool) : List Bool → List Bool
  | [] => w
  | c :: cs => w ++ [c] ++ interleave w cs

private theorem interleave_length (w s : List Bool) :
    (interleave w s).length = (s.length + 1) * w.length + s.length := by
  induction s with
  | nil => simp [interleave]
  | cons c s ih =>
    simp [interleave, ih]
    ring

private theorem interleave_reverse (w s : List Bool) :
    (interleave w s).reverse = interleave w.reverse s.reverse := by
  induction s with
  | nil => simp [interleave]
  | cons c s ih =>
    simp only [interleave, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      ih]
    clear ih
    have happ : ∀ t : List Bool, interleave w.reverse (t ++ [c]) =
        interleave w.reverse t ++ [c] ++ w.reverse := by
      intro t
      induction t with
      | nil => simp [interleave]
      | cons d t iht => simp [interleave, iht, List.append_assoc]
    simpa [List.append_assoc] using (happ s.reverse).symm

private theorem transMat_interleave_col0 (w s : List Bool) :
    (transMat (interleave w s)).mulVec ![1, 0] =
      (Cmat (transMat w)).mulVec
        ((Bprod (transMat w 0 0) (transMat w 1 0 - transMat w 0 1) s).mulVec ![1, 0]) := by
  let Q := transMat w
  have hQdet : Q.det = 1 := det_transMat w
  induction s with
  | nil =>
    ext i
    fin_cases i <;> simp [interleave, Bprod, Cmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | cons c s ih =>
    change (transMat (w ++ [c] ++ interleave w s)).mulVec ![1, 0] = _
    rw [List.append_assoc, transMat_append, transMat_append]
    simp only [transMat, mul_one]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      intertwine_step (transMat w) (det_transMat w) c,
      ← Matrix.mulVec_mulVec]
    simp only [Bprod, Matrix.mulVec_mulVec]

private theorem transMat_interleave_entries (w s : List Bool) :
    let Q := transMat w
    let p := Q 0 0
    let r := Q 1 0 - Q 0 1
    let B := Bprod p r s
    transMat (interleave w s) 0 0 = p * B 0 0 ∧
    transMat (interleave w s) 1 0 - transMat (interleave w s) 0 1 =
      r * B 0 0 + (B 1 0 - B 0 1) := by
  intro Q p r B
  have hv := transMat_interleave_col0 w s
  have hv0 : transMat (interleave w s) 0 0 = p * B 0 0 := by
    have h := congrFun hv 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Cmat, Q, p, B] using h
  have hv1 : transMat (interleave w s) 1 0 = Q 1 0 * B 0 0 + B 1 0 := by
    have h := congrFun hv 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Cmat, Q, B] using h
  have hrev := transMat_interleave_col0 w.reverse s.reverse
  have hQ' := Kmat_conj_entries Q
  rw [← transMat_reverse] at hQ'
  have hQ'00 : transMat w.reverse 0 0 = p := hQ'.1
  have hQ'10 : transMat w.reverse 1 0 = -Q 0 1 := hQ'.2.1
  have hQ'01 : transMat w.reverse 0 1 = -Q 1 0 := hQ'.2.2
  have hr' : transMat w.reverse 1 0 - transMat w.reverse 0 1 = r := by
    rw [hQ'10, hQ'01]; simp [r]; ring
  have hBrev := Kmat_conj_entries B
  rw [← Bprod_reverse] at hBrev
  have hBrev00 : Bprod p r s.reverse 0 0 = B 0 0 := hBrev.1
  have hBrev10 : Bprod p r s.reverse 1 0 = -B 0 1 := hBrev.2.1
  have hMrev0 := Kmat_conj_entries (transMat (interleave w s))
  rw [← transMat_reverse, interleave_reverse] at hMrev0
  have hMrev : transMat (interleave w.reverse s.reverse) 1 0 = -transMat (interleave w s) 0 1 :=
    hMrev0.2.1
  have hv_rev1 := congrFun hrev 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Cmat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
    add_zero, one_mul] at hv_rev1
  dsimp only [Q, p, r, B] at hQ'00 hr' hQ'10 hBrev00 hBrev10
  rw [hQ'00, hr', hQ'10, hBrev00, hBrev10, hMrev] at hv_rev1
  have hv01 : transMat (interleave w s) 0 1 = Q 0 1 * B 0 0 + B 0 1 := by
    calc
      transMat (interleave w s) 0 1
          = -(-transMat (interleave w s) 0 1) := by ring
      _ = -(-Q 0 1 * B 0 0 + -B 0 1) := by rw [hv_rev1]
      _ = Q 0 1 * B 0 0 + B 0 1 := by ring
  refine ⟨hv0, ?_⟩
  rw [hv1, hv01]
  simp [r]
  ring

private theorem block_switch_transMat (w : List Bool) (x y : Bool) :
    transMat (w ++ [x] ++ w ++ [y] ++ w) 0 0 =
      transMat (w ++ [y] ++ w ++ [x] ++ w) 0 0 ∧
    (transMat (w ++ [x] ++ w ++ [y] ++ w) 1 0 - transMat (w ++ [x] ++ w ++ [y] ++ w) 0 1) =
      (transMat (w ++ [y] ++ w ++ [x] ++ w) 1 0 - transMat (w ++ [y] ++ w ++ [x] ++ w) 0 1) := by
  have h1 : w ++ [x] ++ w ++ [y] ++ w = interleave w [x, y] := by
    simp [interleave, List.append_assoc]
  have h2 : w ++ [y] ++ w ++ [x] ++ w = interleave w [y, x] := by
    simp [interleave, List.append_assoc]
  rw [h1, h2]
  have e1 := transMat_interleave_entries w [x, y]
  have e2 := transMat_interleave_entries w [y, x]
  have hB := Kmat_conj_entries (Bprod (transMat w 0 0) (transMat w 1 0 - transMat w 0 1) [x, y])
  have hBrev : Bprod (transMat w 0 0) (transMat w 1 0 - transMat w 0 1) [y, x] =
      Kmat * (Bprod (transMat w 0 0) (transMat w 1 0 - transMat w 0 1) [x, y])ᵀ * Kmat := by
    simpa using Bprod_reverse (transMat w 0 0) (transMat w 1 0 - transMat w 0 1) [x, y]
  rw [← hBrev] at hB
  dsimp only at e1 e2
  rw [e1.1, e2.1, e1.2, e2.2, hB.1, hB.2.1, hB.2.2]
  refine ⟨rfl, ?_⟩
  ring

private theorem block_switch_charpoly (w : List Bool) (x y : Bool) :
    (tridiagMat (w ++ [x] ++ w ++ [y] ++ w)).charpoly =
      (tridiagMat (w ++ [y] ++ w ++ [x] ++ w)).charpoly := by
  rw [charpoly_eq_transMat, charpoly_eq_transMat]
  exact (block_switch_transMat w x y).1

private theorem list_eq_split {a b c d : List Bool} (hl : a.length = c.length)
    (heq : a ++ b = c ++ d) : a = c ∧ b = d := by
  have h1 := congrArg (List.take a.length) heq
  rw [List.take_left, hl, List.take_left] at h1
  refine ⟨h1, ?_⟩
  rw [h1] at heq
  exact List.append_cancel_left heq

private theorem block_switch_ne {w1 w2 : List Bool} {x1 y1 x2 y2 : Bool}
    (hlen : w1.length = w2.length)
    (heq : w1 ++ [x1] ++ w1 ++ [y1] ++ w1 = w2 ++ [x2] ++ w2 ++ [y2] ++ w2) :
    w1 = w2 ∧ x1 = x2 ∧ y1 = y2 := by
  simp only [List.append_assoc] at heq
  obtain ⟨hw, hr1⟩ := list_eq_split hlen heq
  subst hw
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr1
  obtain ⟨hx, hr2⟩ := hr1
  subst hx
  have hr3 := List.append_cancel_left hr2
  exact ⟨rfl, rfl, (List.cons.inj hr3).1⟩

private theorem block_switch_distinct (w : List Bool) (x y : Bool) (hxy : x ≠ y)
    (hpal : w ≠ w.reverse) :
    w ++ [x] ++ w ++ [y] ++ w ≠ w ++ [y] ++ w ++ [x] ++ w ∧
    (w ++ [x] ++ w ++ [y] ++ w).reverse ≠ w ++ [y] ++ w ++ [x] ++ w := by
  constructor
  · intro h
    obtain ⟨_, hx, _⟩ := block_switch_ne rfl h
    exact hxy hx
  · intro h
    have hrev : (w ++ [x] ++ w ++ [y] ++ w).reverse =
        w.reverse ++ [y] ++ w.reverse ++ [x] ++ w.reverse := by
      simp [List.append_assoc]
    rw [hrev] at h
    obtain ⟨hw, _, _⟩ := block_switch_ne (by simp) h
    exact hpal hw.symm

private def fam : ℕ → Finset (List Bool)
  | 0 => {[false, true], [true, false]}
  | j + 1 => (fam j).biUnion fun w =>
      {w ++ [false] ++ w ++ [true] ++ w, w ++ [true] ++ w ++ [false] ++ w}

private theorem fam_props (j : ℕ) :
    (∀ w ∈ fam j, w.length = 3 ^ (j + 1) - 1 ∧ w.reverse ∈ fam j ∧ w ≠ w.reverse) ∧
    (fam j).card = 2 ^ (j + 1) ∧
    ∃ p r : ℤ[X], ∀ w ∈ fam j, transMat w 0 0 = p ∧ transMat w 1 0 - transMat w 0 1 = r := by
  induction j with
  | zero =>
    have h01_ne : ([false, true] : List Bool) ≠ [true, false] := by decide
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> decide
    · simp [fam, h01_ne]
    · refine ⟨transMat [false, true] 0 0, transMat [false, true] 1 0 - transMat [false, true] 0 1, ?_⟩
      intro w hw
      simp only [fam, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · have hrev : ([true, false] : List Bool) = ([false, true] : List Bool).reverse := rfl
        have hk := Kmat_conj_entries (transMat [false, true])
        rw [hrev, transMat_reverse, hk.1, hk.2.1, hk.2.2]
        refine ⟨rfl, ?_⟩
        ring
  | succ j ih =>
    rcases ih with ⟨ih_mem, ih_card, p, r, ih_pr⟩
    have hpow_pos : 1 ≤ 3 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have hlen_step : 3 * (3 ^ (j + 1) - 1) + 2 = 3 ^ (j + 2) - 1 := by
      have : 3 ^ (j + 2) = 3 * 3 ^ (j + 1) := by ring
      omega
    have hmem : ∀ w ∈ fam (j + 1),
        w.length = 3 ^ (j + 2) - 1 ∧ w.reverse ∈ fam (j + 1) ∧ w ≠ w.reverse := by
      intro u hu
      simp only [fam, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with ⟨w, hw, rfl | rfl⟩
      · obtain ⟨hwlen, hwrev, hwnp⟩ := ih_mem w hw
        refine ⟨by simp [List.length_append, hwlen]; omega, ?_, ?_⟩
        · simp only [fam, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨w.reverse, hwrev, Or.inr ?_⟩
          simp [List.append_assoc]
        · intro heq
          have hrev : (w ++ [false] ++ w ++ [true] ++ w).reverse =
              w.reverse ++ [true] ++ w.reverse ++ [false] ++ w.reverse := by
            simp [List.append_assoc]
          rw [hrev] at heq
          obtain ⟨hw', _⟩ := block_switch_ne (by simp) heq
          exact hwnp hw'
      · obtain ⟨hwlen, hwrev, hwnp⟩ := ih_mem w hw
        refine ⟨by simp [List.length_append, hwlen]; omega, ?_, ?_⟩
        · simp only [fam, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨w.reverse, hwrev, Or.inl ?_⟩
          simp [List.append_assoc]
        · intro heq
          have hrev : (w ++ [true] ++ w ++ [false] ++ w).reverse =
              w.reverse ++ [false] ++ w.reverse ++ [true] ++ w.reverse := by
            simp [List.append_assoc]
          rw [hrev] at heq
          obtain ⟨hw', _⟩ := block_switch_ne (by simp) heq
          exact hwnp hw'
    have hcard : (fam (j + 1)).card = 2 ^ (j + 2) := by
      have hdisj : ∀ w1 ∈ fam j, ∀ w2 ∈ fam j, w1 ≠ w2 →
          Disjoint
            ({w1 ++ [false] ++ w1 ++ [true] ++ w1, w1 ++ [true] ++ w1 ++ [false] ++ w1} : Finset (List Bool))
            ({w2 ++ [false] ++ w2 ++ [true] ++ w2, w2 ++ [true] ++ w2 ++ [false] ++ w2} : Finset (List Bool)) := by
        intro w1 hw1 w2 hw2 hne
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have hl : w1.length = w2.length := by rw [(ih_mem w1 hw1).1, (ih_mem w2 hw2).1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact hne (block_switch_ne hl h).1
        · exact hne (block_switch_ne hl h).1
        · exact hne (block_switch_ne hl h).1
        · exact hne (block_switch_ne hl h).1
      rw [fam, Finset.card_biUnion hdisj]
      have hpair : ∀ w ∈ fam j,
          ({w ++ [false] ++ w ++ [true] ++ w, w ++ [true] ++ w ++ [false] ++ w} : Finset (List Bool)).card = 2 := by
        intro w hw
        apply Finset.card_pair
        intro h
        have := (block_switch_ne rfl h).2.1
        contradiction
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, ih_card]
      ring
    refine ⟨hmem, hcard, ?_⟩
    let B0 := Bprod p r [false, true]
    refine ⟨p * B0 0 0, r * B0 0 0 + (B0 1 0 - B0 0 1), ?_⟩
    intro u hu
    simp only [fam, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ⟨w, hw, rfl | rfl⟩
    · have hwpr := ih_pr w hw
      have h1 : w ++ [false] ++ w ++ [true] ++ w = interleave w [false, true] := by
        simp [interleave, List.append_assoc]
      rw [h1]
      have e := transMat_interleave_entries w [false, true]
      dsimp only at e
      rw [hwpr.1, hwpr.2] at e
      exact e
    · have hwpr := ih_pr w hw
      have h1 : w ++ [true] ++ w ++ [false] ++ w = interleave w [true, false] := by
        simp [interleave, List.append_assoc]
      rw [h1]
      have e := transMat_interleave_entries w [true, false]
      dsimp only at e
      rw [hwpr.1, hwpr.2] at e
      have hB := Kmat_conj_entries B0
      have hBrev : Bprod p r [true, false] = Kmat * B0ᵀ * Kmat := by
        simpa [B0] using Bprod_reverse p r [false, true]
      rw [← hBrev] at hB
      rw [e.1, e.2, hB.1, hB.2.1, hB.2.2]
      refine ⟨rfl, ?_⟩
      ring

private theorem gap_bound (k : ℕ) (hk : 1 ≤ k) :
    distinctCharpolyCount (3 * k + 2) + (2 ^ (k - 1) - 2 ^ ((k + 1) / 2 - 1)) ≤
      2 ^ (3 * k + 1) + 2 ^ ((3 * k + 3) / 2 - 1) := by
  let n := 3 * k + 2
  let f : (Fin n → Bool) → ℤ[X] := fun b => (tridiagMat (List.ofFn b)).charpoly
  let revFn : ∀ m, (Fin m → Bool) → (Fin m → Bool) := fun _ b => b ∘ Fin.rev
  let Wnp : Finset (Fin k → Bool) :=
    Finset.univ.filter fun w => binIdx w < binIdx (revFn k w)
  have hWnp_card : 2 ^ (k - 1) - 2 ^ ((k + 1) / 2 - 1) ≤ Wnp.card := by
    have htot := revCanon_card_formula k
    have hpal := palSet_card_le k
    have hsplit : (revCanon k).card = Wnp.card + (palSet k).card := by
      have hsub : palSet k ⊆ revCanon k := palSet_subset_revCanon k
      have hsdiff : revCanon k \ palSet k = Wnp := by
        ext w
        simp only [Finset.mem_sdiff, revCanon, palSet, Wnp, Finset.mem_filter, Finset.mem_univ,
          true_and, revFn]
        constructor
        · rintro ⟨hle, hne⟩
          exact lt_of_le_of_ne hle fun h => hne (binIdx_injective h).symm
        · intro hlt
          refine ⟨hlt.le, fun h => ?_⟩
          rw [h] at hlt
          exact lt_irrefl _ hlt
      rw [← hsdiff]
      exact (Finset.card_sdiff_add_card_inter (revCanon k) (palSet k)).symm.trans (by
        rw [Finset.inter_eq_right.mpr hsub])
    have hpow1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [pow_succ']
    have hhalf_pos : 0 < (k + 1) / 2 := by omega
    have hpow2 : 2 ^ ((k + 1) / 2) = 2 * 2 ^ ((k + 1) / 2 - 1) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hhalf_pos.ne'
      rw [hm]; simp [pow_succ']
    omega
  let toFn (L : List Bool) (hL : L.length = n) : Fin n → Bool := fun i => L[i.1]'(by omega)
  let mkList (w : Fin k → Bool) (x y : Bool) : List Bool :=
    List.ofFn w ++ [x] ++ List.ofFn w ++ [y] ++ List.ofFn w
  have mkLen : ∀ w x y, (mkList w x y).length = n := by
    intro w x y; simp [mkList, n]; omega
  let mkU (w : Fin k → Bool) : Fin n → Bool := toFn (mkList w false true) (mkLen w false true)
  let mkV (w : Fin k → Bool) : Fin n → Bool := toFn (mkList w true false) (mkLen w true false)
  let canon (b : Fin n → Bool) : Fin n → Bool :=
    if binIdx b ≤ binIdx (revFn n b) then b else revFn n b
  have hcanon_mem : ∀ b, canon b ∈ revCanon n := by
    intro b
    simp only [canon]
    split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change binIdx (revFn n b) ≤ binIdx (revFn n (revFn n b))
      have hrr : revFn n (revFn n b) = b := by ext i; simp [revFn]
      rw [hrr]; omega
  have hofFn_toFn : ∀ (L : List Bool) (hL : L.length = n), List.ofFn (toFn L hL) = L := by
    intro L hL
    exact List.ext_getElem (by rw [List.length_ofFn, hL]) fun i _ _ => by rw [List.getElem_ofFn]
  have hofFn_rev : ∀ b : Fin n → Bool, List.ofFn (revFn n b) = (List.ofFn b).reverse := by
    intro b
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_reverse, List.length_ofFn]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_reverse, revFn, Function.comp_apply,
        List.length_ofFn]
      congr 1; ext; simp [Fin.val_rev]; omega
  have hcanon_f : ∀ b, f (canon b) = f b := by
    intro b
    simp only [canon]
    split_ifs
    · rfl
    · dsimp only [f]; rw [hofFn_rev, charpoly_reverse]
  have hcanon_case : ∀ (w : Fin k → Bool) (x y : Bool),
      (List.take k (List.ofFn (canon (toFn (mkList w x y) (mkLen w x y)))) = List.ofFn w ∧
        (canon (toFn (mkList w x y) (mkLen w x y))) ⟨k, by omega⟩ = x) ∨
      (List.take k (List.ofFn (canon (toFn (mkList w x y) (mkLen w x y)))) = (List.ofFn w).reverse ∧
        (canon (toFn (mkList w x y) (mkLen w x y))) ⟨k, by omega⟩ = y) := by
    intro w x y
    simp only [canon]
    split_ifs
    · left
      refine ⟨?_, ?_⟩
      · rw [hofFn_toFn _ (mkLen w x y)]
        simp [mkList, List.append_assoc]
      · simp [toFn, mkList, List.append_assoc]
    · right
      have hrev_mk : (mkList w x y).reverse =
          (List.ofFn w).reverse ++ [y] ++ (List.ofFn w).reverse ++ [x] ++ (List.ofFn w).reverse := by
        simp [mkList, List.append_assoc]
      refine ⟨?_, ?_⟩
      · rw [hofFn_rev, hofFn_toFn _ (mkLen w x y), hrev_mk]
        simp [List.append_assoc]
      · change (toFn (mkList w x y) (mkLen w x y)) (Fin.rev ⟨k, by omega⟩) = y
        have hsplit : mkList w x y = (List.ofFn w ++ [x] ++ List.ofFn w) ++ ([y] ++ List.ofFn w) := by
          simp [mkList, List.append_assoc]
        have hzero : n - (k + 1) - (k + (0 + 1) + k) = 0 := by dsimp only [n]; omega
        simp only [toFn, Fin.val_rev, hsplit]
        rw [List.getElem_append_right (by simp [List.length_append, List.length_ofFn]; dsimp only [n]; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
          List.cons_append, List.nil_append]
        simp [hzero]
  have hofFn_rev_k : ∀ w : Fin k → Bool, List.ofFn (revFn k w) = (List.ofFn w).reverse := by
    intro w
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_reverse, revFn, Function.comp_apply,
        List.length_ofFn]
      congr 1; ext; simp [Fin.val_rev]; omega
  have hW_inj : ∀ w1 ∈ Wnp, ∀ w2 ∈ Wnp,
      (List.ofFn w1 = List.ofFn w2 ∨ List.ofFn w1 = (List.ofFn w2).reverse) ∨
      ((List.ofFn w1).reverse = List.ofFn w2 ∨ (List.ofFn w1).reverse = (List.ofFn w2).reverse) →
      w1 = w2 := by
    intro w1 hw1 w2 hw2 h
    simp only [Wnp, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    have hrr : ∀ w : Fin k → Bool, revFn k (revFn k w) = w := fun w => by ext i; simp [revFn]
    have hrev_inj : Function.Injective (revFn k) := fun a b hab => by
      rw [← hrr a, ← hrr b, hab]
    rcases h with (h | h) | (h | h)
    · exact List.ofFn_injective h
    · rw [← hofFn_rev_k w2] at h
      have heq : w1 = revFn k w2 := List.ofFn_injective h
      subst heq
      rw [hrr] at hw1
      omega
    · rw [← hofFn_rev_k w1] at h
      have heq : revFn k w1 = w2 := List.ofFn_injective h
      subst heq
      rw [hrr] at hw2
      omega
    · rw [← hofFn_rev_k w1, ← hofFn_rev_k w2] at h
      exact hrev_inj (List.ofFn_injective h)
  let U := Wnp.image fun w => canon (mkU w)
  let V := Wnp.image fun w => canon (mkV w)
  have hU_sub : U ⊆ revCanon n := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨w, _, rfl⟩
    exact hcanon_mem _
  have hV_sub : V ⊆ revCanon n := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨w, _, rfl⟩
    exact hcanon_mem _
  have hUV_disj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro b hbU hbV
    rcases Finset.mem_image.mp hbU with ⟨w1, hw1, rfl⟩
    rcases Finset.mem_image.mp hbV with ⟨w2, hw2, hEq⟩
    have hrr : ∀ w : Fin k → Bool, revFn k (revFn k w) = w := fun w => by ext i; simp [revFn]
    simp only [Wnp, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    rcases hcanon_case w1 false true with ⟨ht1, hk1⟩ | ⟨ht1, hk1⟩ <;>
      rcases hcanon_case w2 true false with ⟨ht2, hk2⟩ | ⟨ht2, hk2⟩
    · have hbit := congrArg (fun g => g ⟨k, by omega⟩) hEq
      change canon (mkV w2) ⟨k, _⟩ = canon (mkU w1) ⟨k, _⟩ at hbit
      change canon (mkU w1) ⟨k, _⟩ = false at hk1
      change canon (mkV w2) ⟨k, _⟩ = true at hk2
      rw [hk1, hk2] at hbit
      contradiction
    · have htake : List.ofFn w1 = (List.ofFn w2).reverse := by
        change List.take k (List.ofFn (canon (mkU w1))) = List.ofFn w1 at ht1
        change List.take k (List.ofFn (canon (mkV w2))) = (List.ofFn w2).reverse at ht2
        rw [← ht1, ← ht2, hEq]
      rw [← hofFn_rev_k w2] at htake
      have heq := List.ofFn_injective htake
      subst heq
      rw [hrr] at hw1
      omega
    · have htake : (List.ofFn w1).reverse = List.ofFn w2 := by
        change List.take k (List.ofFn (canon (mkU w1))) = (List.ofFn w1).reverse at ht1
        change List.take k (List.ofFn (canon (mkV w2))) = List.ofFn w2 at ht2
        rw [← ht1, ← ht2, hEq]
      rw [← hofFn_rev_k w1] at htake
      have heq := List.ofFn_injective htake
      subst heq
      rw [hrr] at hw2
      omega
    · have hbit := congrArg (fun g => g ⟨k, by omega⟩) hEq
      change canon (mkV w2) ⟨k, _⟩ = canon (mkU w1) ⟨k, _⟩ at hbit
      change canon (mkU w1) ⟨k, _⟩ = true at hk1
      change canon (mkV w2) ⟨k, _⟩ = false at hk2
      rw [hk1, hk2] at hbit
      contradiction
  have hV_inj : Set.InjOn (fun w => canon (mkV w)) Wnp := by
    intro w1 hw1 w2 hw2 hEq
    have ht := congrArg (fun b => List.take k (List.ofFn b)) hEq
    rcases hcanon_case w1 true false with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases hcanon_case w2 true false with ⟨h2, _⟩ | ⟨h2, _⟩
    · apply hW_inj w1 hw1 w2 hw2
      left; left; change List.take k (List.ofFn (canon (mkV w1))) = _ at h1
      change List.take k (List.ofFn (canon (mkV w2))) = _ at h2
      rw [← h1, ← h2, ht]
    · apply hW_inj w1 hw1 w2 hw2
      left; right; change List.take k (List.ofFn (canon (mkV w1))) = _ at h1
      change List.take k (List.ofFn (canon (mkV w2))) = _ at h2
      rw [← h1, ← h2, ht]
    · apply hW_inj w1 hw1 w2 hw2
      right; left; change List.take k (List.ofFn (canon (mkV w1))) = _ at h1
      change List.take k (List.ofFn (canon (mkV w2))) = _ at h2
      rw [← h1, ← h2, ht]
    · apply hW_inj w1 hw1 w2 hw2
      right; right; change List.take k (List.ofFn (canon (mkV w1))) = _ at h1
      change List.take k (List.ofFn (canon (mkV w2))) = _ at h2
      rw [← h1, ← h2, ht]
  have hV_card : V.card = Wnp.card := Finset.card_image_of_injOn hV_inj
  have himg_sub : (revCanon n).image f ⊆ (revCanon n \ V).image f := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩
    by_cases hbV : b ∈ V
    · rcases Finset.mem_image.mp hbV with ⟨w, hw, rfl⟩
      refine Finset.mem_image.mpr ⟨canon (mkU w), ?_, ?_⟩
      · exact Finset.mem_sdiff.mpr ⟨hU_sub (Finset.mem_image_of_mem _ hw),
          Finset.disjoint_left.mp hUV_disj (Finset.mem_image_of_mem _ hw)⟩
      · rw [hcanon_f, hcanon_f]
        dsimp only [f, mkU, mkV]
        rw [hofFn_toFn _ (mkLen w false true), hofFn_toFn _ (mkLen w true false)]
        exact block_switch_charpoly (List.ofFn w) false true
    · exact Finset.mem_image.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbV⟩, rfl⟩
  have hcount_le : distinctCharpolyCount n ≤ (revCanon n).card - Wnp.card := by
    rw [distinctCharpolyCount, image_revCanon_eq]
    calc
      ((revCanon n).image f).card ≤ ((revCanon n \ V).image f).card := Finset.card_le_card himg_sub
      _ ≤ (revCanon n \ V).card := Finset.card_image_le
      _ = (revCanon n).card - V.card := Finset.card_sdiff_of_subset hV_sub
      _ = (revCanon n).card - Wnp.card := by rw [hV_card]
  have hW_le_R : Wnp.card ≤ (revCanon n).card := by
    rw [← hV_card]
    exact Finset.card_le_card hV_sub
  have hR_le : (revCanon n).card ≤ 2 ^ (3 * k + 1) + 2 ^ ((3 * k + 3) / 2 - 1) := by
    have h := revCanon_card_le n (by omega)
    simpa [n] using h
  dsimp only [n] at hcount_le hW_le_R hR_le
  omega

private theorem A_sq :
    (transMat [false, true]) ^ 2 = ((X : ℤ[X]) ^ 2 - X - 2) • transMat [false, true] - 1 := by
  rw [sq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [transMat, stepMat, bitVal, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private theorem A_pow_span (k : ℕ) :
    ∃ α β : ℤ[X], (transMat [false, true]) ^ k = α • (1 : Matrix (Fin 2) (Fin 2) ℤ[X]) + β • transMat [false, true] := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨α, β, hk⟩
    refine ⟨-β, α + β * (X ^ 2 - X - 2), ?_⟩
    rw [pow_succ, hk, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, ← sq, A_sq]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem even_cospectral_pair (k : ℕ) (hk : 1 ≤ k) :
    ∃ u v : List Bool,
      u.length = 2 * k + 6 ∧ v.length = 2 * k + 6 ∧
      u ≠ v ∧ u.reverse ≠ v ∧
      (tridiagMat u).charpoly = (tridiagMat v).charpoly := by
  let rep01 : List Bool := (List.replicate k [false, true]).flatten
  let u := [false, false] ++ rep01 ++ [true, false, true, true]
  let v := [false, false, true, false] ++ rep01 ++ [true, true]
  have hrep_len : rep01.length = 2 * k := by
    simp [rep01, List.length_flatten, List.map_replicate, List.sum_replicate]
    ring
  have hu_len : u.length = 2 * k + 6 := by simp [u, hrep_len]
  have hv_len : v.length = 2 * k + 6 := by simp [v, hrep_len]
  have hu_ne_v : u ≠ v := by
    intro h
    have h2 := congrArg (fun l => l[2]?) h
    have hrep_head : ∃ tl, rep01 = false :: true :: tl := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact ⟨(List.replicate m [false, true]).flatten, by simp [rep01, List.replicate_succ]⟩
    rcases hrep_head with ⟨tl, htl⟩
    simp [u, v, htl] at h2
  have hurev_ne_v : u.reverse ≠ v := by
    intro h
    have h0 := congrArg (fun l => l[0]?) h
    have hu_last : u.reverse[0]? = some true := by
      have : u = ([false, false] ++ rep01 ++ [true, false, true]) ++ [true] := by
        simp [u, List.append_assoc]
      rw [this]
      simp [List.reverse_append]
    have hv_head : v[0]? = some false := by simp [v]
    rw [hu_last, hv_head] at h0
    contradiction
  have htrans_rep : transMat rep01 = (transMat [false, true]) ^ k := by
    have haux : ∀ m : ℕ, transMat (List.replicate m [false, true]).flatten =
        (transMat [false, true]) ^ m := by
      intro m
      induction m with
      | zero => simp [transMat]
      | succ m ih =>
        simp only [List.replicate_succ, List.flatten_cons, transMat_append, ih, pow_succ']
    exact haux k
  have hchar : (tridiagMat u).charpoly = (tridiagMat v).charpoly := by
    rw [charpoly_eq_transMat, charpoly_eq_transMat]
    have htu : transMat u = transMat [false, false] * (transMat [false, true]) ^ k *
        transMat [true, false] * transMat [true, true] := by
      have hu_eq : u = [false, false] ++ (rep01 ++ ([true, false] ++ [true, true])) := by
        simp [u, List.append_assoc]
      rw [hu_eq, transMat_append, transMat_append, transMat_append, htrans_rep]
      simp [mul_assoc]
    have htv : transMat v = transMat [false, false] * transMat [true, false] *
        (transMat [false, true]) ^ k * transMat [true, true] := by
      have hv_eq : v = ([false, false] ++ [true, false]) ++ (rep01 ++ [true, true]) := by
        simp [v, List.append_assoc]
      rw [hv_eq, transMat_append, transMat_append, transMat_append, htrans_rep]
      simp [mul_assoc]
    rcases A_pow_span k with ⟨α, β, hpow⟩
    rw [htu, htv, hpow]
    have hbase : (transMat [false, false] * transMat [false, true] *
        transMat [true, false] * transMat [true, true]) 0 0 =
        (transMat [false, false] * transMat [true, false] *
        transMat [false, true] * transMat [true, true]) 0 0 := by
      have h00 : transMat [false, false] = !![X ^ 2 - 1, -X; X, -1] := by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
          simp [transMat, stepMat, bitVal]
        all_goals try ring
      have h01 : transMat [false, true] = !![X ^ 2 - X - 1, -X; X - 1, -1] := by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
          simp [transMat, stepMat, bitVal]
        all_goals try ring
      have h10 : transMat [true, false] = !![X ^ 2 - X - 1, 1 - X; X, -1] := by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
          simp [transMat, stepMat, bitVal]
        all_goals try ring
      have h11 : transMat [true, true] = !![(X - 1) ^ 2 - 1, -(X - 1); X - 1, -1] := by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
          simp [transMat, stepMat, bitVal]
        all_goals try ring
      rw [h00, h01, h10, h11]
      simp
      try ring
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hbase]
  exact ⟨u, v, hu_len, hv_len, hu_ne_v, hurev_ne_v, hchar⟩

end P_mo_514920

theorem OMA.solution : type_of% @OMA.S_mo_514920.main := by
  refine ⟨P_mo_514920.charpoly_reverse, P_mo_514920.distinctCharpolyCount_upper, ?_, ?_,
    P_mo_514920.gap_bound, P_mo_514920.even_cospectral_pair⟩
  · intro w x y
    exact ⟨P_mo_514920.block_switch_charpoly w x y, P_mo_514920.block_switch_distinct w x y⟩
  · intro j
    obtain ⟨hmem, hcard, p, _, hp⟩ := P_mo_514920.fam_props j
    exact ⟨P_mo_514920.fam j, hcard, hmem, p, fun w hw => by
      rw [P_mo_514920.charpoly_eq_transMat, (hp w hw).1]⟩
