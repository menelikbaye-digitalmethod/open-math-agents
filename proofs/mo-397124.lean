import OMAStatements.S_mo_397124

/-!
# Disproof of MathOverflow 397124 (Question 1)

We construct a finite connected poset on 39 elements whose Frobenius-Cartan matrix `U = C + Cᵀ`
has 20 strictly negative eigenvalues and 19 strictly positive eigenvalues.

The poset consists of a global bottom element `bot`, 19 middle elements `pt i` (`i : ZMod 19`),
and 19 top elements `blk j` (`j : ZMod 19`), with `pt i < blk j` iff `j - i` is a nonzero
quadratic residue modulo 19 (the Paley symmetric `(19, 9, 4)`-design). We exhibit an explicit
20-dimensional subspace on which the quadratic form `w ↦ wᵀ U w` is strictly negative definite,
and deduce via the spectral theorem that `U` has at least 20 negative eigenvalues and hence at
most 19 positive eigenvalues.
-/

namespace OMA_mo_397124_Disproof

open Matrix BigOperators

/-- Nonzero quadratic residues modulo 19: `{1, 4, 5, 6, 7, 9, 11, 16, 17}`. -/
def isQR19 (x : ZMod 19) : Bool :=
  x == 1 || x == 4 || x == 5 || x == 6 || x == 7 || x == 9 || x == 11 || x == 16 || x == 17

/-- Incidence matrix entries of the `(19, 9, 4)` Paley design. -/
def b19 (i j : ZMod 19) : ℝ :=
  if isQR19 (j - i) then 1 else 0

private lemma qr19_card :
    (Finset.univ.filter fun x : ZMod 19 => isQR19 x = true).card = 9 := by
  decide

private lemma qr19_diff (d : ZMod 19) :
    (Finset.univ.filter fun t : ZMod 19 => isQR19 t = true ∧ isQR19 (t - d) = true).card =
      if d = 0 then 9 else 4 := by
  revert d
  decide

private lemma sum_b19_right (i : ZMod 19) : ∑ j : ZMod 19, b19 i j = 9 := by
  have h1 : ∑ j : ZMod 19, b19 i j = ∑ t : ZMod 19, (if isQR19 t = true then (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_
    simp [b19]
  rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    qr19_card]
  norm_num

private lemma sum_b19_left (j : ZMod 19) : ∑ i : ZMod 19, b19 i j = 9 := by
  have h1 : ∑ i : ZMod 19, b19 i j = ∑ t : ZMod 19, (if isQR19 t = true then (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv (Equiv.subLeft j) _ _ fun i => ?_
    simp [b19]
  rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    qr19_card]
  norm_num

private lemma sum_b19_mul (i k : ZMod 19) :
    ∑ j : ZMod 19, b19 i j * b19 k j = if k = i then (9 : ℝ) else 4 := by
  have h1 :
      ∑ j : ZMod 19, b19 i j * b19 k j =
        ∑ t : ZMod 19, (if isQR19 t = true ∧ isQR19 (t - (k - i)) = true then (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_
    have hsub : j - i - (k - i) = j - k := by ring
    simp only [Equiv.subRight_apply, b19, hsub]
    split_ifs <;> simp_all
  rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    qr19_diff (k - i)]
  by_cases hki : k = i
  · subst hki
    simp
  · have hne : k - i ≠ 0 := sub_ne_zero.mpr hki
    simp [hki, hne]

/-- Transpose action `(Bᵀ x)_j = ∑ i, b19 i j * x i`. -/
def bt (x : ZMod 19 → ℝ) (j : ZMod 19) : ℝ :=
  ∑ i : ZMod 19, b19 i j * x i

private lemma sum_bt (x : ZMod 19 → ℝ) :
    ∑ j : ZMod 19, bt x j = 9 * ∑ i : ZMod 19, x i := by
  simp only [bt]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, sum_b19_right]

private lemma sum_b19_bt (x : ZMod 19 → ℝ) (i : ZMod 19) :
    ∑ j : ZMod 19, b19 i j * bt x j = 5 * x i + 4 * ∑ k : ZMod 19, x k := by
  simp only [bt, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 :
      ∀ k : ZMod 19,
        ∑ j : ZMod 19, b19 i j * (b19 k j * x k) =
          (4 + if k = i then (5 : ℝ) else 0) * x k := by
    intro k
    have hmul :
        ∑ j : ZMod 19, b19 i j * (b19 k j * x k) =
          (∑ j : ZMod 19, b19 i j * b19 k j) * x k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hmul, sum_b19_mul]
    split_ifs <;> ring
  simp_rw [h1, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ k : ZMod 19, (if k = i then (5 : ℝ) else 0) * x k = 5 * x i := by
    simp
  rw [h2]
  ring

/-- The 39-element Paley(19) counterexample poset. -/
inductive PaleyPoset : Type
  | bot : PaleyPoset
  | pt : ZMod 19 → PaleyPoset
  | blk : ZMod 19 → PaleyPoset
  deriving DecidableEq

/-- Equivalence between `PaleyPoset` and `Unit ⊕ ZMod 19 ⊕ ZMod 19`. -/
def paleyEquiv : PaleyPoset ≃ Unit ⊕ ZMod 19 ⊕ ZMod 19 where
  toFun
    | .bot => Sum.inl ()
    | .pt i => Sum.inr (Sum.inl i)
    | .blk j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl () => .bot
    | Sum.inr (Sum.inl i) => .pt i
    | Sum.inr (Sum.inr j) => .blk j
  left_inv p := by cases p <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (i | j) <;> rfl

instance : Fintype PaleyPoset := Fintype.ofEquiv _ paleyEquiv.symm

private lemma card_paley : Fintype.card PaleyPoset = 39 := by
  rw [Fintype.card_congr paleyEquiv]
  simp [ZMod.card]

private lemma sum_paley (f : PaleyPoset → ℝ) :
    ∑ p : PaleyPoset, f p =
      f .bot + (∑ i : ZMod 19, f (.pt i)) + (∑ j : ZMod 19, f (.blk j)) := by
  rw [Fintype.sum_equiv paleyEquiv f (fun s => f (paleyEquiv.symm s)) (fun p => by simp)]
  simp [paleyEquiv, Fintype.sum_sum_type, add_assoc]

/-- Partial order on `PaleyPoset`. -/
def paleyLE : PaleyPoset → PaleyPoset → Prop
  | .bot, _ => True
  | .pt i, .pt j => i = j
  | .blk i, .blk j => i = j
  | .pt i, .blk j => isQR19 (j - i) = true
  | _, _ => False

instance : PartialOrder PaleyPoset where
  le := paleyLE
  le_refl p := by cases p <;> simp [paleyLE]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [paleyLE] at hab hbc ⊢ <;> subst_vars <;> trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [paleyLE] at hab hba <;> first | contradiction | (subst_vars; rfl)

private lemma paley_connected : OMA.S_mo_397124.IsConnectedPoset PaleyPoset := fun x y =>
  Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (Or.inr (show PaleyPoset.bot ≤ x from trivial)))
    (Relation.ReflTransGen.single (Or.inl (show PaleyPoset.bot ≤ y from trivial)))

private lemma paley_U_hermitian : (OMA.S_mo_397124.U PaleyPoset).IsHermitian := by
  ext i j
  simp [OMA.S_mo_397124.U, Matrix.conjTranspose_apply, add_comm]

private lemma U_bot_bot : OMA.S_mo_397124.U PaleyPoset .bot .bot = 2 := by
  simp [OMA.S_mo_397124.U, LE.le, paleyLE]
  norm_num

private lemma U_bot_pt (i : ZMod 19) : OMA.S_mo_397124.U PaleyPoset .bot (.pt i) = 1 := by
  simp [OMA.S_mo_397124.U, LE.le, paleyLE]

private lemma U_pt_bot (i : ZMod 19) : OMA.S_mo_397124.U PaleyPoset (.pt i) .bot = 1 := by
  simp [OMA.S_mo_397124.U, LE.le, paleyLE]

private lemma U_bot_blk (j : ZMod 19) : OMA.S_mo_397124.U PaleyPoset .bot (.blk j) = 1 := by
  simp [OMA.S_mo_397124.U, LE.le, paleyLE]

private lemma U_blk_bot (j : ZMod 19) : OMA.S_mo_397124.U PaleyPoset (.blk j) .bot = 1 := by
  simp [OMA.S_mo_397124.U, LE.le, paleyLE]

private lemma U_pt_pt (i k : ZMod 19) :
    OMA.S_mo_397124.U PaleyPoset (.pt i) (.pt k) = if i = k then 2 else 0 := by
  simp only [OMA.S_mo_397124.U, LE.le, paleyLE]
  by_cases h : i = k
  · subst h; simp; norm_num
  · have h' : k ≠ i := Ne.symm h
    simp [h, h']

private lemma U_blk_blk (i k : ZMod 19) :
    OMA.S_mo_397124.U PaleyPoset (.blk i) (.blk k) = if i = k then 2 else 0 := by
  simp only [OMA.S_mo_397124.U, LE.le, paleyLE]
  by_cases h : i = k
  · subst h; simp; norm_num
  · have h' : k ≠ i := Ne.symm h
    simp [h, h']

private lemma U_pt_blk (i j : ZMod 19) :
    OMA.S_mo_397124.U PaleyPoset (.pt i) (.blk j) = b19 i j := by
  simp only [OMA.S_mo_397124.U, LE.le, paleyLE, b19]
  split_ifs <;> simp_all

private lemma U_blk_pt (j i : ZMod 19) :
    OMA.S_mo_397124.U PaleyPoset (.blk j) (.pt i) = b19 i j := by
  by_cases h : isQR19 (j - i) = true <;> simp [OMA.S_mo_397124.U, LE.le, paleyLE, b19, h]

/-- Explicit 20-dimensional parameterization of a strictly negative-definite subspace for `U`. -/
def negMap : ℝ × (ZMod 19 → ℝ) →ₗ[ℝ] (PaleyPoset → ℝ) where
  toFun := fun ⟨s, x⟩ p =>
    match p with
    | .bot => -19 * s
    | .pt i => 76 * x i + 7 * (∑ k : ZMod 19, x k) + s
    | .blk j => -38 * bt x j + 7 * (∑ k : ZMod 19, x k) + s
  map_add' := fun ⟨s1, x1⟩ ⟨s2, x2⟩ => by
    ext p
    cases p with
    | bot => simp; ring
    | pt i => simp [Finset.sum_add_distrib]; ring
    | blk j =>
      simp only [Pi.add_apply, bt, mul_add, Finset.sum_add_distrib]
      ring
  map_smul' := fun r ⟨s, x⟩ => by
    ext p
    cases p with
    | bot => simp; ring
    | pt i => simp [← Finset.mul_sum]; ring
    | blk j =>
      have hbt : bt (r • x) j = r * bt x j := by
        simp only [bt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      simp [hbt, ← Finset.mul_sum]
      ring

private lemma card_zmod19_real : (∑ _ : ZMod 19, (1 : ℝ)) = 19 := by
  simp [ZMod.card]

private lemma U_mulVec_negMap_bot (s : ℝ) (x : ZMod 19 → ℝ) :
    ((OMA.S_mo_397124.U PaleyPoset).mulVec (negMap (s, x))) .bot = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_paley]
  simp only [U_bot_bot, U_bot_pt, U_bot_blk, negMap, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, sum_bt]
  norm_num
  ring

private lemma U_mulVec_negMap_pt (s : ℝ) (x : ZMod 19 → ℝ) (i : ZMod 19) :
    ((OMA.S_mo_397124.U PaleyPoset).mulVec (negMap (s, x))) (.pt i) =
      -8 * s - 38 * x i - 75 * ∑ k : ZMod 19, x k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_paley]
  simp only [U_pt_bot, U_pt_pt, U_pt_blk, negMap, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  have hpt :
      ∑ k : ZMod 19, (if i = k then (2 : ℝ) else 0) * (76 * x k + 7 * ∑ m, x m + s) =
        2 * (76 * x i + 7 * ∑ m, x m + s) := by
    simp
  have hblk :
      ∑ j : ZMod 19, b19 i j * (-38 * bt x j + 7 * ∑ m, x m + s) =
        -38 * (5 * x i + 4 * ∑ m, x m) + 9 * (7 * ∑ m, x m + s) := by
    have hsplit :
        ∀ j : ZMod 19,
          b19 i j * (-38 * bt x j + 7 * ∑ m, x m + s) =
            -38 * (b19 i j * bt x j) + b19 i j * (7 * ∑ m, x m + s) := fun j => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_b19_bt, sum_b19_right]
  rw [hpt, hblk]
  ring

private lemma U_mulVec_negMap_blk (s : ℝ) (x : ZMod 19 → ℝ) (j : ZMod 19) :
    ((OMA.S_mo_397124.U PaleyPoset).mulVec (negMap (s, x))) (.blk j) =
      -8 * s + 77 * ∑ k : ZMod 19, x k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_paley]
  simp only [U_blk_bot, U_blk_pt, U_blk_blk, negMap, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  have hblk :
      ∑ k : ZMod 19, (if j = k then (2 : ℝ) else 0) * (-38 * bt x k + 7 * ∑ m, x m + s) =
        2 * (-38 * bt x j + 7 * ∑ m, x m + s) := by
    simp
  have hpt :
      ∑ i : ZMod 19, b19 i j * (76 * x i + 7 * ∑ m, x m + s) =
        76 * bt x j + 9 * (7 * ∑ m, x m + s) := by
    have hsplit :
        ∀ i : ZMod 19,
          b19 i j * (76 * x i + 7 * ∑ m, x m + s) =
            76 * (b19 i j * x i) + b19 i j * (7 * ∑ m, x m + s) := fun i => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_b19_left]
    rfl
  rw [hpt, hblk]
  ring

private lemma quad_negMap (s : ℝ) (x : ZMod 19 → ℝ) :
    dotProduct (negMap (s, x)) ((OMA.S_mo_397124.U PaleyPoset).mulVec (negMap (s, x))) =
      -304 * s ^ 2 - 32034 * (∑ k : ZMod 19, x k) ^ 2 - 2888 * ∑ i : ZMod 19, (x i) ^ 2 := by
  simp only [dotProduct]
  rw [sum_paley]
  simp_rw [U_mulVec_negMap_bot, U_mulVec_negMap_pt, U_mulVec_negMap_blk]
  simp only [negMap, LinearMap.coe_mk, AddHom.coe_mk, mul_zero, zero_add]
  set S : ℝ := ∑ k : ZMod 19, x k
  have hpt :
      ∑ i : ZMod 19, (76 * x i + 7 * S + s) * (-8 * s - 38 * x i - 75 * S) =
        -152 * s ^ 2 - 3135 * s * S - 15941 * S ^ 2 - 2888 * ∑ i : ZMod 19, (x i) ^ 2 := by
    have hexp :
        ∀ i : ZMod 19,
          (76 * x i + 7 * S + s) * (-8 * s - 38 * x i - 75 * S) =
            -2888 * (x i) ^ 2 + (-646 * s - 5966 * S) * x i +
              (-8 * s ^ 2 - 131 * s * S - 525 * S ^ 2) := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    norm_num
    ring
  have hblk :
      ∑ j : ZMod 19, (-38 * bt x j + 7 * S + s) * (-8 * s + 77 * S) =
        -152 * s ^ 2 + 3135 * s * S - 16093 * S ^ 2 := by
    rw [← Finset.sum_mul]
    have hsum : ∑ j : ZMod 19, (-38 * bt x j + 7 * S + s) = -209 * S + 19 * s := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_bt, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
      norm_num
      ring
    rw [hsum]
    ring
  rw [hpt, hblk]
  ring

private lemma quad_negMap_lt_zero (v : ℝ × (ZMod 19 → ℝ)) (hv : v ≠ 0) :
    dotProduct (negMap v) ((OMA.S_mo_397124.U PaleyPoset).mulVec (negMap v)) < 0 := by
  rcases v with ⟨s, x⟩
  rw [quad_negMap]
  have hS : 0 ≤ (∑ k : ZMod 19, x k) ^ 2 := sq_nonneg _
  have hsum_sq : 0 ≤ ∑ i : ZMod 19, (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  by_cases hs : s = 0
  · subst hs
    have hx : x ≠ 0 := by
      intro hx0
      apply hv
      ext <;> simp [hx0]
    have hex : ∃ i : ZMod 19, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    rcases hex with ⟨i0, hi0⟩
    have hpos : 0 < ∑ i : ZMod 19, (x i) ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i0, Finset.mem_univ i0, sq_pos_of_ne_zero hi0⟩
    nlinarith
  · have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    nlinarith

private lemma dotProduct_U_eq_sum_eigs (w : PaleyPoset → ℝ) :
    dotProduct w ((OMA.S_mo_397124.U PaleyPoset).mulVec w) =
      ∑ i : PaleyPoset, paley_U_hermitian.eigenvalues i *
        (((paley_U_hermitian.eigenvectorUnitary : Matrix PaleyPoset PaleyPoset ℝ)ᵀ.mulVec w) i) ^ 2 := by
  set Q : Matrix PaleyPoset PaleyPoset ℝ :=
    (paley_U_hermitian.eigenvectorUnitary : Matrix PaleyPoset PaleyPoset ℝ)
  have hspec :
      OMA.S_mo_397124.U PaleyPoset =
        Q * Matrix.diagonal paley_U_hermitian.eigenvalues * Qᵀ := by
    have h := paley_U_hermitian.spectral_theorem
    simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  conv_lhs => rw [hspec]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma card_neg_ge_20 :
    20 ≤ (Finset.univ.filter fun i : PaleyPoset => paley_U_hermitian.eigenvalues i < 0).card := by
  let NegIdx := { i : PaleyPoset // paley_U_hermitian.eigenvalues i < 0 }
  let Q : Matrix PaleyPoset PaleyPoset ℝ :=
    (paley_U_hermitian.eigenvectorUnitary : Matrix PaleyPoset PaleyPoset ℝ)
  let proj : ℝ × (ZMod 19 → ℝ) →ₗ[ℝ] (NegIdx → ℝ) :=
    { toFun := fun v i => (Qᵀ.mulVec (negMap v)) i.1
      map_add' := fun u v => by
        ext i
        simp [map_add, Matrix.mulVec_add]
      map_smul' := fun r v => by
        ext i
        simp [map_smul, Matrix.mulVec_smul] }
  have hinj : Function.Injective proj := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hlt : dotProduct (negMap v) ((OMA.S_mo_397124.U PaleyPoset).mulVec (negMap v)) < 0 :=
      quad_negMap_lt_zero v hv0
    have hge : 0 ≤ dotProduct (negMap v) ((OMA.S_mo_397124.U PaleyPoset).mulVec (negMap v)) := by
      rw [dotProduct_U_eq_sum_eigs]
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hi : paley_U_hermitian.eigenvalues i < 0
      · have hci :
            ((paley_U_hermitian.eigenvectorUnitary :
              Matrix PaleyPoset PaleyPoset ℝ)ᵀ.mulVec (negMap v)) i = 0 :=
          congrFun hv ⟨i, hi⟩
        rw [hci]
        simp
      · push Not at hi
        exact mul_nonneg hi (sq_nonneg _)
    linarith
  have hrank : Module.finrank ℝ (ℝ × (ZMod 19 → ℝ)) ≤ Module.finrank ℝ (NegIdx → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hdom : Module.finrank ℝ (ℝ × (ZMod 19 → ℝ)) = 20 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, ZMod.card]
  have hcod :
      Module.finrank ℝ (NegIdx → ℝ) =
        (Finset.univ.filter fun i : PaleyPoset => paley_U_hermitian.eigenvalues i < 0).card := by
    rw [Module.finrank_pi, Fintype.card_subtype]
  omega

end OMA_mo_397124_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397124.main) := by
  intro hmain
  have hle :=
    hmain OMA_mo_397124_Disproof.PaleyPoset OMA_mo_397124_Disproof.paley_connected
      OMA_mo_397124_Disproof.paley_U_hermitian
  have hneg :
      20 ≤
        (Finset.univ.filter fun i : OMA_mo_397124_Disproof.PaleyPoset =>
          OMA_mo_397124_Disproof.paley_U_hermitian.eigenvalues i < 0).card :=
    OMA_mo_397124_Disproof.card_neg_ge_20
  have hdisj :
      Disjoint
        (Finset.univ.filter fun i : OMA_mo_397124_Disproof.PaleyPoset =>
          OMA_mo_397124_Disproof.paley_U_hermitian.eigenvalues i < 0)
        (Finset.univ.filter fun i : OMA_mo_397124_Disproof.PaleyPoset =>
          0 < OMA_mo_397124_Disproof.paley_U_hermitian.eigenvalues i) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith
  have hsum :
      (Finset.univ.filter fun i : OMA_mo_397124_Disproof.PaleyPoset =>
        OMA_mo_397124_Disproof.paley_U_hermitian.eigenvalues i < 0).card +
      (Finset.univ.filter fun i : OMA_mo_397124_Disproof.PaleyPoset =>
        0 < OMA_mo_397124_Disproof.paley_U_hermitian.eigenvalues i).card ≤ 39 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc
      _ ≤ (Finset.univ : Finset OMA_mo_397124_Disproof.PaleyPoset).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = 39 := by rw [Finset.card_univ, OMA_mo_397124_Disproof.card_paley]
  omega
