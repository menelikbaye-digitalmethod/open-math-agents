import OMAStatements.S_mo_116700

open Finset MeasureTheory ProbabilityTheory

open OMA.S_mo_116700

private def flipBits {I : Type*} [DecidableEq I] (J : Finset I) : (I → Bool) ≃ (I → Bool) where
  toFun x := fun i ↦ if i ∈ J then !(x i) else x i
  invFun x := fun i ↦ if i ∈ J then !(x i) else x i
  left_inv x := by ext i; by_cases h : i ∈ J <;> simp [h]
  right_inv x := by ext i; by_cases h : i ∈ J <;> simp [h]

private theorem walsh_flip {I : Type*} [DecidableEq I] (S J : Finset I) (x : I → Bool) :
    walsh S (flipBits J x) = (-1 : ℝ)^((S ∩ J).card) * walsh S x := by
  have fact (i : I) : sign (flipBits J x i) =
      (if i ∈ J then (-1 : ℝ) else 1) * sign (x i) := by
    by_cases h : i ∈ J <;> cases hx : x i <;> simp [flipBits, h, hx, sign]
  simp_rw [walsh, fact, prod_mul_distrib]
  congr 1
  rw [← prod_filter, filter_mem_eq_inter]
  simp

private def vertexSign {n : ℕ} (v i : Fin n) : ℝ := if i = v then -1 else 1

private theorem vertexSign_sq {n : ℕ} (v i : Fin n) : vertexSign v i * vertexSign v i = 1 := by
  by_cases h : i = v <;> simp [vertexSign, h]

private theorem cut_factor {n : ℕ} (v i j : Fin n) :
    (if s(i,j) ∈ cut v then (-1 : ℝ) else 1) = vertexSign v i * vertexSign v j := by
  by_cases hi : i = v <;> by_cases hj : j = v
  · subst i; subst j; simp [cut, vertexSign]
  · subst i; simp [cut, vertexSign, hj, Ne.symm hj]
  · subst j; simp [cut, vertexSign, hi, Ne.symm hi]
  · simp [cut, vertexSign, hi, hj, Ne.symm hi, Ne.symm hj]

private theorem diagonal_preserves {n : ℕ} (v : Fin n) (x : Edges n → ℝ) :
    (realMatrix (fun e ↦ (if e ∈ cut v then -1 else 1) * x e)).charpoly =
      (realMatrix x).charpoly := by
  let D := Matrix.diagonal (vertexSign v)
  have he : realMatrix (fun e ↦ (if e ∈ cut v then -1 else 1) * x e) =
      D * (realMatrix x * D) := by
    ext i j
    simp [realMatrix, D, Matrix.diagonal_mul, Matrix.mul_diagonal, cut_factor, mul_comm, mul_assoc]
  have hD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext fun i ↦ vertexSign_sq v i)).trans Matrix.diagonal_one
  rw [he, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hD, mul_one]

private theorem flip_charpoly {n : ℕ} (v : Fin n) (x : Edges n → Bool) :
    (signsMatrix (flipBits (cut v) x)).charpoly = (signsMatrix x).charpoly := by
  change (realMatrix (fun e ↦ sign (flipBits (cut v) x e))).charpoly =
    (realMatrix (fun e ↦ sign (x e))).charpoly
  have hh : (fun e ↦ sign (flipBits (cut v) x e)) =
      (fun e ↦ (if e ∈ cut v then -1 else 1) * sign (x e)) := by
    funext e
    by_cases h : e ∈ cut v <;> cases hx : x e <;> simp [flipBits, h, hx, sign]
  rw [hh]
  exact diagonal_preserves v (fun e ↦ sign (x e))

private def edgePerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Edges n) where
  toFun := Sym2.map p
  invFun := Sym2.map p.symm
  left_inv e := by induction e using Sym2.ind with | _ i j => simp
  right_inv e := by induction e using Sym2.ind with | _ i j => simp

private theorem coefficient_vanishes {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : (Edges n → Bool) → V)
    (hF : ∀ x y, (signsMatrix x).charpoly = (signsMatrix y).charpoly → F x = F y)
    (S : Finset (Edges n)) (v : Fin n) (ho : Odd (S ∩ cut v).card) :
    walshCoefficient F S = 0 := by
  let Q : V := ∑ x, walsh S x • F x
  have H := (flipBits (cut v)).sum_comp (fun x ↦ walsh S x • F x)
  simp_rw [walsh_flip, ho.neg_one_pow, neg_one_mul, neg_smul,
    fun x ↦ hF _ _ (flip_charpoly v x), Finset.sum_neg_distrib] at H
  change -Q = Q at H
  have hz : (2 : ℝ) • Q = 0 := by
    calc
      _ = Q + Q := two_smul ℝ Q
      _ = -Q + Q := congrArg (· + Q) H.symm
      _ = 0 := neg_add_cancel Q
  have hq : Q = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  change _ • Q = 0
  rw [hq, smul_zero]

private theorem sign_orthogonal {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Finset I) :
    walshCoefficient (fun x ↦ walsh T x) S = if S = T then 1 else 0 := by
  classical
  by_cases h : S = T
  · subst T
    have H (x : I → Bool) : walsh S x * walsh S x = 1 := by
      rw [walsh, ← Finset.prod_mul_distrib]
      exact prod_eq_one fun e _ ↦ by cases x e <;> norm_num [sign]
    have hn : (Fintype.card (I → Bool) : ℝ) ≠ 0 := by positivity
    simp [walshCoefficient, smul_eq_mul, H, hn]
  · have hh : ∃ e, ¬ (e ∈ S ↔ e ∈ T) := by
      by_contra! hh
      exact h (Finset.ext hh)
    obtain ⟨e, he⟩ := hh
    have hsign : (-1 : ℝ)^((S ∩ {e}).card) * (-1)^((T ∩ {e}).card) = -1 := by
      by_cases hs : e ∈ S <;> by_cases ht : e ∈ T
      · exact (he (by simp [hs, ht])).elim
      · rw [inter_singleton_of_mem hs, inter_singleton_of_notMem ht]
        norm_num
      · rw [inter_singleton_of_notMem hs, inter_singleton_of_mem ht]
        norm_num
      · exact (he (by simp [hs, ht])).elim
    have HH := (flipBits {e}).sum_comp (fun x ↦ walsh S x * walsh T x)
    have heq (x : I → Bool) :
        walsh S (flipBits {e} x) * walsh T (flipBits {e} x) = -(walsh S x * walsh T x) := by
      rw [walsh_flip, walsh_flip, mul_mul_mul_comm, hsign, neg_one_mul]
    simp_rw [heq, sum_neg_distrib] at HH
    have hz : ∑ x, walsh S x * walsh T x = 0 := by linarith
    simp [walshCoefficient, smul_eq_mul, h, hz]

private theorem det_walsh_expansion {n : ℕ} (x : Edges n → Bool) :
    (signsMatrix x).det = ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p : ℤ) : ℝ) *
      walsh (oddEdges p) x := by
  rw [Matrix.det_apply']
  apply sum_congr rfl
  intro p hp
  congr 1
  calc
    (∏ j, signsMatrix x (p j) j) = ∏ e, sign (x e) ^ occurrence p e := by
      simp only [signsMatrix, occurrence, ← prod_const]
      exact (prod_fiberwise' univ (fun j ↦ s(p j,j)) (fun e ↦ sign (x e))).symm
    _ = walsh (oddEdges p) x := by
      rw [walsh, oddEdges, prod_filter]
      apply prod_congr rfl
      intro e he
      have h : sign (x e)^2 = 1 := by cases x e <;> norm_num [sign]
      rw [pow_eq_pow_mod _ h]
      by_cases hOdd : occurrence p e % 2 = 1
      · simp [hOdd]
      · have heven : occurrence p e % 2 = 0 := by omega
        simp [hOdd, heven]

private theorem det_walsh_coefficient {n : ℕ} (S : Finset (Edges n)) :
    walshCoefficient (fun x ↦ (signsMatrix x).det) S = determinantCoefficient S := by
  classical
  simp only [walshCoefficient, det_walsh_expansion, smul_eq_mul, mul_sum]
  rw [sum_comm, determinantCoefficient, sum_filter]
  apply sum_congr rfl
  intro p hp
  calc
    _ = ((Equiv.Perm.sign p : ℤ) : ℝ) *
        walshCoefficient (walsh (oddEdges p)) S := by
      simp only [walshCoefficient, smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro x hx
      ring
    _ = _ := by
      rw [sign_orthogonal]
      by_cases hh : S = oddEdges p <;> simp [hh, eq_comm (a := oddEdges p)]

private theorem coefficient_relabel {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : (Edges n → Bool) → V)
    (hF : ∀ x y, (signsMatrix x).charpoly = (signsMatrix y).charpoly → F x = F y)
    (S : Finset (Edges n)) (p : Equiv.Perm (Fin n)) :
    walshCoefficient F (S.image (Sym2.map p)) = walshCoefficient F S := by
  classical
  let e := edgePerm p
  let f : (Edges n → Bool) ≃ (Edges n → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hchar (x : Edges n → Bool) : (signsMatrix (f x)).charpoly = (signsMatrix x).charpoly := by
    have hh : signsMatrix (f x) = Matrix.reindex p p (signsMatrix x) := rfl
    rw [hh, Matrix.charpoly_reindex]
  have hw (x : Edges n → Bool) : walsh (S.image (Sym2.map p)) (f x) = walsh S x := by
    change walsh (S.image e) (f x) = walsh S x
    rw [walsh, walsh, prod_image e.injective.injOn]
    apply prod_congr rfl
    intro i hi
    change sign (x (e.symm (e i))) = sign (x i)
    simp
  simp only [walshCoefficient]
  congr 1
  conv_lhs => rw [← f.sum_comp]
  apply sum_congr rfl
  intro x hx
  rw [hw, hF _ _ (hchar x)]

private theorem occurrence_le_two {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edges n) :
    occurrence p e ≤ 2 := by
  induction e using Sym2.ind with
  | _ i j =>
    have h : univ.filter (fun k ↦ s(p k,k) = s(i,j)) ⊆ {i,j} := by
      intro k hk
      have hk' : k ∈ s(i,j) := (mem_filter.mp hk).2 ▸ Sym2.mem_mk_right (p k) k
      simpa only [Sym2.mem_iff, mem_insert, mem_singleton] using hk'
    exact (card_le_card h).trans ((card_insert_le _ _).trans (by simp))

private theorem det_hermite_expansion {n : ℕ} (x : Edges n → ℝ) :
    (realMatrix x).det = ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p : ℤ) : ℝ) *
      ∏ e, (hermiteValue (occurrence p e) (x e) + if occurrence p e = 2 then 1 else 0) := by
  rw [Matrix.det_apply']
  apply sum_congr rfl
  intro p hp
  congr 1
  calc
    (∏ j, realMatrix x (p j) j) = ∏ e, x e ^ occurrence p e := by
      simp only [realMatrix, occurrence, ← prod_const]
      exact (prod_fiberwise' univ (fun j ↦ s(p j,j)) x).symm
    _ = _ := by
      apply prod_congr rfl
      intro e he
      have h := occurrence_le_two p e
      interval_cases (occurrence p e)
      · simp [hermiteValue]
      · simp [hermiteValue, Polynomial.hermite_one]
      · simp [hermiteValue, Polynomial.hermite_succ 1, Polynomial.hermite_one, pow_two]

private theorem hermite_parity (n : ℕ) (x : ℝ) :
    hermiteValue n (-x) = (-1:ℝ)^n * hermiteValue n x := by
  simp only [hermiteValue, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  by_cases h : Odd (n + k)
  · simp [Polynomial.coeff_hermite_of_odd_add h]
  · have he : n % 2 = k % 2 := by rw [Nat.odd_iff] at h; omega
    rw [show -x = (-1:ℝ) * x by ring, mul_pow, neg_one_pow_eq_pow_mod_two k,
      ← he, ← neg_one_pow_eq_pow_mod_two n]
    ring

private theorem gaussian_parity {n : ℕ} (F : (Edges n → ℝ) → ℝ) (hM : Measurable F)
    (hF : ∀ x y, (realMatrix x).charpoly = (realMatrix y).charpoly → F x = F y)
    (a : Edges n → ℕ) (v : Fin n) (ho : Odd (∑ e ∈ cut v, a e)) :
    gaussianCoefficient F a = 0 := by
  let G := gaussianReal 0 1
  let f : (Edges n → ℝ) → (Edges n → ℝ) :=
    fun x e ↦ (if e ∈ cut v then -1 else 1) * x e
  have hn : MeasurePreserving (fun x : ℝ ↦ -x) G G := by
    refine ⟨by fun_prop, ?_⟩
    simp [G, gaussianReal_map_neg]
  have hm : MeasurePreserving f (Measure.pi (fun _ ↦ G)) (Measure.pi (fun _ ↦ G)) := by
    apply measurePreserving_pi
    intro e
    change MeasurePreserving (fun x : ℝ ↦ (if e ∈ cut v then -1 else 1) * x) G G
    by_cases h : e ∈ cut v
    · rw [show (fun x : ℝ ↦ (if e ∈ cut v then -1 else 1) * x) = fun x ↦ -x by
        funext x; simp [h]]
      exact hn
    · rw [show (fun x : ℝ ↦ (if e ∈ cut v then -1 else 1) * x) = id by
        funext x; simp [h]]
      exact MeasurePreserving.id G
  let H : (Edges n → ℝ) → ℝ := fun x ↦ F x * (∏ e, hermiteValue (a e) (x e))
  have hHM : Measurable H := by
    unfold H hermiteValue
    fun_prop
  have hSign (x : Edges n → ℝ) : H (f x) = - H x := by
    have hpoly (e : Edges n) :
        hermiteValue (a e) (f x e) =
          (if e ∈ cut v then (-1 : ℝ)^(a e) else 1) * hermiteValue (a e) (x e) := by
      by_cases h : e ∈ cut v <;> simp [f, h, hermite_parity]
    have eqF : F (f x) = F x := hF _ _ (diagonal_preserves v x)
    change F (f x) * (∏ e, hermiteValue (a e) (f x e)) = -(F x * ∏ e, hermiteValue (a e) (x e))
    simp_rw [eqF, hpoly, prod_mul_distrib]
    rw [← prod_filter, show univ.filter (· ∈ cut v) = cut v by simp, prod_pow_eq_pow_sum,
      ho.neg_one_pow, neg_one_mul, mul_neg]
  have h := integral_map (μ := Measure.pi (fun _ ↦ G)) hm.measurable.aemeasurable hHM.aestronglyMeasurable
  rw [hm.map_eq] at h
  change (∫ x, H x ∂Measure.pi (fun _ ↦ G)) =
    ∫ x, H (f x) ∂Measure.pi (fun _ ↦ G) at h
  simp_rw [hSign, integral_neg] at h
  change (∫ x, H x ∂Measure.pi (fun _ ↦ G)) = 0
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_116700.main := by
  intro n
  exact ⟨fun V _ _ F hF ↦ ⟨coefficient_vanishes F hF, coefficient_relabel F hF⟩,
    det_walsh_coefficient, det_hermite_expansion, gaussian_parity⟩
