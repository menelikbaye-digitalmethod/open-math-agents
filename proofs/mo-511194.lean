import OMAStatements.S_mo_511194

-- Problem: mo-511194
-- Credit: @apullin

/- Ishida, No involutions in the missing Moore graph (arXiv:2606.29183),
   uses the projection with numerator 455 I - 65 A + J.
   Here the trace comparison is proved by reducing integer characteristic
   polynomials modulo 2. The fixed graph is a star or regular, as in
   Makhnev and Paduchikh, Automorphisms of Aschbacher Graphs, Lemma 1
   (doi:10.1023/A:1010217919915). -/

open scoped Matrix
open Matrix Polynomial SimpleGraph

namespace Moore511194

/-- A scaled idempotent acts by its scale on its image and by zero on its kernel. -/
private theorem scaledData {K α : Type*} [Field K] [Fintype α] [DecidableEq α]
    (B : Matrix α α K) (k : K) (hk : k ≠ 0) (hB : B * B = k • B) :
    let L := B.toLin'
    B.charpoly = (X - C k) ^ Module.finrank K L.range * X ^ Module.finrank K L.ker ∧
      B.trace = (Module.finrank K L.range : K) * k := by
  dsimp only
  let L := B.toLin'
  let E : Module.End K (α → K) := k⁻¹ • L
  have hL : L * L = k • L := by
    simpa [L, Matrix.toLin'_mul, Module.End.mul_eq_comp] using
      congrArg (fun D : Matrix α α K => D.toLin') hB
  have hE : IsIdempotentElem E := by
    change (k⁻¹ • L) * (k⁻¹ • L) = k⁻¹ • L
    rw [smul_mul_assoc, mul_smul_comm, hL, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hk, mul_one]
  have hLE : L = k • E := by simp [E, smul_smul, hk]
  have hr : E.range = L.range := by
    ext y
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨k⁻¹ • x, by simp [E]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨k • x, by simp [E, smul_smul, hk]⟩
  have hker : E.ker = L.ker := by
    ext x
    simp [E, hk]
  change B.charpoly = (X - C k) ^ Module.finrank K L.range * X ^ Module.finrank K L.ker ∧
    B.trace = (Module.finrank K L.range : K) * k
  rw [← hr, ← hker, ← Matrix.charpoly_toLin', ← Matrix.trace_toLin'_eq]
  change L.charpoly = _ ∧ LinearMap.trace K _ L = _
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem E).2 hE
  let e := E.range.prodEquivOfIsCompl E.ker hp.isCompl
  have hconj : L = e.conj (LinearMap.prodMap (k • LinearMap.id) 0) := by
    calc
      L = k • E := hLE
      _ = k • e.conj (LinearMap.prodMap LinearMap.id 0) :=
        congrArg (k • ·) hp.eq_conj_prodMap
      _ = _ := ?_
    rw [← map_smul]
    congr 1
    rw [← LinearMap.prodMap_smul, smul_zero]
  rw [hconj, LinearEquiv.charpoly_conj, LinearMap.trace_conj', LinearMap.charpoly_prodMap,
    LinearMap.trace_prodMap', LinearMap.charpoly_zero, map_zero, add_zero, map_smul,
    LinearMap.trace_id, smul_eq_mul, mul_comm k]
  rw [← LinearMap.charpoly_toMatrix (k • LinearMap.id)
    (Module.Free.chooseBasis K E.range)]
  simp [Matrix.smul_eq_diagonal_mul, Matrix.charpoly_diagonal, Finset.prod_const,
    Module.finrank_eq_card_chooseBasisIndex]

private theorem castCharData {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℤ) (hB : B * B = (975 : ℤ) • B) :
    ∃ b z : ℕ, B.charpoly = (X - C 975) ^ b * X ^ z ∧ B.trace = 975 * (b : ℤ) := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let D := B.map f
  have hd : D * D = (975 : ℚ) • D := by
    rw [show D * D = (B * B).map f from Matrix.map_mul.symm, hB]
    ext i j
    change f (975 * B i j) = 975 * f (B i j)
    rw [map_mul]
    rfl
  obtain ⟨hchar, htr⟩ := scaledData D 975 (by norm_num) hd
  refine ⟨Module.finrank ℚ D.toLin'.range, Module.finrank ℚ D.toLin'.ker, ?_, ?_⟩
  · apply Polynomial.map_injective f (Int.cast_injective (α := ℚ))
    rw [← Matrix.charpoly_map]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, show f 975 = (975 : ℚ) by norm_num [f]]
    exact hchar
  · apply (Int.cast_injective (α := ℚ))
    change f B.trace = f (975 * _)
    rw [AddMonoidHom.map_trace f, map_mul, show f 975 = (975 : ℚ) by norm_num [f]]
    exact htr.trans (mul_comm _ _)

private theorem multAtOne {K : Type*} [Field K] (b z : ℕ) :
    (((X - 1 : K[X]) ^ b) * X ^ z).rootMultiplicity 1 = b := by
  rw [mul_comm, ← C_1, rootMultiplicity_mul_X_sub_C_pow (pow_ne_zero _ X_ne_zero),
    rootMultiplicity_eq_zero, zero_add]
  simp [IsRoot]

private theorem reducedMult {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℤ) (hB : B * B = (975 : ℤ) • B) :
    B.trace = 975 * (((B.map (Int.castRingHom (ZMod 2))).charpoly.rootMultiplicity 1 : ℕ) : ℤ) := by
  obtain ⟨b, z, hc, ht⟩ := castCharData B hB
  rw [Matrix.charpoly_map, hc]
  have h975 : ((975 : ℤ) : ZMod 2) = 1 := by decide
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Int.coe_castRingHom, h975, Polynomial.C_1, multAtOne]
  exact ht



/-- Index the fixed points and the two endpoints of each swapped pair separately. -/
private noncomputable def invIndex {α : Type*} [LinearOrder α] (t : α → α)
    (ht : Function.Involutive t) :
    {i // t i = i} ⊕ ({i // i < t i} ⊕ {i // i < t i}) ≃ α where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val (fun i => t i))
  invFun i :=
    if h : t i = i then .inl ⟨i, h⟩
    else if h' : i < t i then .inr (.inl ⟨i, h'⟩)
    else .inr (.inr ⟨t i, by simpa only [ht i] using lt_of_le_of_ne (le_of_not_gt h') h⟩)
  left_inv := by
    rintro (i | i | i)
    · simp [i.property]
    · have hi := i.property
      simp [hi, (ne_of_lt hi).symm]
    · have hi := i.property
      simp [ht i, ne_of_lt hi, not_lt_of_ge hi.le]
  right_inv := by
    intro i
    dsimp only
    split_ifs <;> simp [ht i]

/-- The sum and difference coordinates on the pairs give the two scaled idempotents. -/
private theorem scaledBlocks {F S : Type*} [Fintype F] [Fintype S]
    (A : Matrix F F ℤ) (C : Matrix F S ℤ) (D : Matrix S F ℤ) (E K : Matrix S S ℤ)
    (h : let W := fromBlocks A (fromCols C C) (fromRows D D) (fromBlocks E K K E)
         W * W = (975 : ℤ) • W) :
    let P := fromBlocks A (C + C) D (E + K)
    let M := E - K
    P * P = (975 : ℤ) • P ∧ M * M = (975 : ℤ) • M := by
  dsimp only at h ⊢
  let W := fromBlocks A (fromCols C C) (fromRows D D) (fromBlocks E K K E)
  have hcell (i j : F ⊕ (S ⊕ S)) : (W * W) i j = ((975 : ℤ) • W) i j :=
    congrArg (fun N : Matrix _ _ ℤ => N i j) h
  have h00 : A * A + (C * D + C * D) = (975 : ℤ) • A := by
    ext i j
    simpa [W, Matrix.mul_apply, Fintype.sum_sum_type] using hcell (.inl i) (.inl j)
  have h01 : A * C + (C * E + C * K) = (975 : ℤ) • C := by
    ext i j
    simpa [W, Matrix.mul_apply, Fintype.sum_sum_type] using hcell (.inl i) (.inr (.inl j))
  have h10 : D * A + (E * D + K * D) = (975 : ℤ) • D := by
    ext i j
    simpa [W, Matrix.mul_apply, Fintype.sum_sum_type] using hcell (.inr (.inl i)) (.inl j)
  have h11 : D * C + (E * E + K * K) = (975 : ℤ) • E := by
    ext i j
    simpa [W, Matrix.mul_apply, Fintype.sum_sum_type] using hcell (.inr (.inl i)) (.inr (.inl j))
  have h12 : D * C + (E * K + K * E) = (975 : ℤ) • K := by
    ext i j
    simpa [W, Matrix.mul_apply, Fintype.sum_sum_type] using hcell (.inr (.inl i)) (.inr (.inr j))
  constructor
  · rw [fromBlocks_multiply, fromBlocks_smul]
    congr 1
    · simpa only [Matrix.add_mul] using h00
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, smul_add, ← h01]
      abel
    · simpa only [Matrix.add_mul] using h10
    · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_add, ← h11, ← h12]
      abel
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, smul_sub, ← h11, ← h12]
    abel

/-- Modulo 2 the plus block is triangular, with the fixed block and the reduced minus block on the diagonal. -/
private theorem fixedTrace {α : Type*} [Fintype α] [LinearOrder α]
    (t : α → α) (ht : Function.Involutive t)
    (B : Matrix α α ℤ) (hB : B * B = (975 : ℤ) • B)
    (hcomm : ∀ i j, B (t i) (t j) = B i j) :
    let F := {i : α // t i = i}
    let Q : Matrix F F (ZMod 2) := (B.submatrix Subtype.val Subtype.val).map (Int.castRingHom _)
    (∑ i, B i (t i)) = 975 * (Q.charpoly.rootMultiplicity 1 : ℤ) ∧ Q * Q = Q := by
  classical
  dsimp only
  let F := {i : α // t i = i}
  let S := {i : α // i < t i}
  let e := invIndex t ht
  let A : Matrix F F ℤ := B.submatrix Subtype.val Subtype.val
  let C : Matrix F S ℤ := B.submatrix Subtype.val Subtype.val
  let D : Matrix S F ℤ := B.submatrix Subtype.val Subtype.val
  let E : Matrix S S ℤ := B.submatrix Subtype.val Subtype.val
  let K : Matrix S S ℤ := B.submatrix Subtype.val (fun i => t i)
  let W := fromBlocks A (fromCols C C) (fromRows D D) (fromBlocks E K K E)
  have he : B.submatrix e e = W := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j
    · rfl
    · rfl
    · change B i (t j) = B i j
      simpa only [i.property] using hcomm i j
    · rfl
    · rfl
    · rfl
    · change B (t i) j = B i j
      simpa only [j.property] using hcomm i j
    · change B (t i) j = B i (t j)
      simpa only [ht j] using hcomm i (t j)
    · exact hcomm i j
  have hw : W * W = (975 : ℤ) • W := by
    rw [← he, submatrix_mul_equiv B B e e e, hB]
    rfl
  let P := fromBlocks A (C + C) D (E + K)
  let M := E - K
  have ⟨hp, hm⟩ : P * P = (975 : ℤ) • P ∧ M * M = (975 : ℤ) • M :=
    scaledBlocks A C D E K hw
  let f : ℤ →+* ZMod 2 := Int.castRingHom _
  let Q := A.map f
  have hzero (x : ZMod 2) : x + x = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hc : (C + C).map f = 0 := by
    ext i j
    simp [Matrix.map_apply, hzero]
  have hk : (E + K).map f = M.map f := by
    ext i j
    simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, map_add, map_sub]
    have heq : -f (K i j) = f (K i j) := (neg_eq_iff_add_eq_zero).2 (hzero _)
    rw [sub_eq_add_neg, heq]
  have hmap : P.map f = fromBlocks Q 0 (D.map f) (M.map f) := by
    simp only [P, Q, Matrix.fromBlocks_map, hc, hk]
  have hp' : (P.map f) * (P.map f) = P.map f := by
    rw [show (P.map f) * (P.map f) = (P * P).map f from Matrix.map_mul.symm, hp]
    ext i j
    change f (975 * P i j) = f (P i j)
    rw [map_mul, show f 975 = 1 by decide, one_mul]
  have hQ : Q * Q = Q := by
    rw [hmap, fromBlocks_multiply, Matrix.zero_mul, add_zero] at hp'
    exact congrArg toBlocks₁₁ hp'
  change _ ∧ Q * Q = Q
  refine ⟨?_, hQ⟩
  have hsum : (∑ i, B i (t i)) = P.trace - M.trace := by
    calc
      (∑ i, B i (t i)) = ∑ j : F ⊕ (S ⊕ S), B (e j) (t (e j)) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = A.trace + (K.trace + K.trace) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        congr 1
        · apply Finset.sum_congr rfl
          intro i _
          change B i (t i) = B i i
          rw [i.property]
        · congr 1
          apply Finset.sum_congr rfl
          intro i _
          change B (t i) (t (t i)) = B i (t i)
          exact hcomm _ _
      _ = P.trace - M.trace := by
        simp only [P, M, Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
        abel
  have hchar : (P.map f).charpoly = Q.charpoly * (M.map f).charpoly := by
    rw [hmap, Matrix.charpoly_fromBlocks_zero₁₂]
  have hmult := congrArg (Polynomial.rootMultiplicity (1 : ZMod 2)) hchar
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero Q.charpoly_monic.ne_zero
      (M.map f).charpoly_monic.ne_zero)] at hmult
  rw [hsum, reducedMult P hp, reducedMult M hm]
  change 975 * (↑((P.map f).charpoly.rootMultiplicity 1) : ℤ) -
      975 * (↑((M.map f).charpoly.rootMultiplicity 1) : ℤ) = _
  rw [hmult]
  push_cast
  ring

private abbrev Fixed {V : Type*} (t : V → V) := {x : V // t x = x}

section Common

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem noCommon {n k : ℕ} (h : G.IsSRGWith n k 0 1)
    {x y : V} (hxy : G.Adj x y) {z : V} (hx : G.Adj x z) (hy : G.Adj y z) : False := by
  have hE := Fintype.card_eq_zero_iff.mp (h.of_adj x y hxy)
  exact hE.false ⟨z, hx, hy⟩

omit [DecidableEq V] in
private theorem commonUnique {n k : ℕ} (h : G.IsSRGWith n k 0 1)
    {x y : V} (hxy : x ≠ y) (ha : ¬G.Adj x y) :
    ∃! z, G.Adj x z ∧ G.Adj y z := by
  obtain ⟨z, hz⟩ := Fintype.card_eq_one_iff.mp (h.of_not_adj hxy ha)
  exact ⟨z.val, z.property, fun w hw => congrArg Subtype.val (hz ⟨w, hw⟩)⟩

omit [DecidableEq V] in
private theorem commonFixed {n k : ℕ} (h : G.IsSRGWith n k 0 1)
    (t : G ≃g G) {x y : V} (hx : t x = x) (hy : t y = y)
    (hxy : x ≠ y) (ha : ¬G.Adj x y) :
    ∃! z : Fixed t, G.Adj x z ∧ G.Adj y z := by
  obtain ⟨z, hz, hu⟩ := commonUnique h hxy ha
  have hz' : t z = z := by
    apply hu
    exact ⟨hx ▸ t.map_adj_iff.mpr hz.1, hy ▸ t.map_adj_iff.mpr hz.2⟩
  exact ⟨⟨z, hz'⟩, hz, fun w hw => Subtype.ext (hu w hw)⟩

private theorem fixedCountData {n k : ℕ} (h : G.IsSRGWith n k 0 1)
    (t : G ≃g G) :
    let s : Set V := {v | t v = v}
    let U := G.induce s
    (∀ x y, U.Adj x y → Fintype.card (U.commonNeighbors x y) = 0) ∧
      (Pairwise fun x y => ¬U.Adj x y → Fintype.card (U.commonNeighbors x y) = 1) := by
  classical
  dsimp only
  constructor
  · intro x y ha
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun ⟨z, hz⟩ => noCommon h ha hz.1 hz.2⟩
  · intro x y hxy ha
    obtain ⟨z, hz, hu⟩ := commonFixed h t x.property y.property
      (fun he => hxy (Subtype.ext he)) ha
    exact Fintype.card_eq_one_iff.mpr
      ⟨⟨z, hz⟩, fun w => Subtype.ext (hu w.val w.property)⟩

private theorem squareAdd {R : Type*} [CommRing R]
    (h0 : ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = 0)
    (h1 : Pairwise fun x y => ¬G.Adj x y → Fintype.card (G.commonNeighbors x y) = 1) :
    G.adjMatrix R * G.adjMatrix R + G.adjMatrix R =
      diagonal (fun x => (G.degree x : R) - 1) + of (fun _ _ => 1) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [G.adjMatrix_mul_self_apply_self]
  · have hm : (G.adjMatrix R * G.adjMatrix R) i j =
        (Fintype.card (G.commonNeighbors i j) : R) := by
      rw [← pow_two, adjMatrix_pow_apply_eq_card_walk,
        @Fintype.card_congr _ _ (G.fintypeSetWalkLength i j 2) _
          (G.walkLengthTwoEquivCommonNeighbors i j)]
    by_cases ha : G.Adj i j
    · simp [hm, h0 i j ha, ha, hij, Matrix.diagonal_apply_ne]
    · simp [hm, h1 hij ha, ha, hij, Matrix.diagonal_apply_ne]

private theorem sameDegree
    (h0 : ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = 0)
    (h1 : Pairwise fun x y => ¬G.Adj x y → Fintype.card (G.commonNeighbors x y) = 1)
    {x y : V} (hxy : ¬G.Adj x y) : G.degree x = G.degree y := by
  let A := G.adjMatrix ℤ
  let D := diagonal (fun v => (G.degree v : ℤ) - 1)
  let J : Matrix V V ℤ := of (fun _ _ => 1)
  have he : A * A + A = D + J := squareAdd h0 h1
  have hc : A * (D + J) = (D + J) * A := by
    rw [← he, Matrix.mul_add, Matrix.add_mul, mul_assoc]
  have hv := congrArg (fun M : Matrix V V ℤ => M x y) hc
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.add_apply] at hv
  have ha : A x y = 0 := by simp [A, adjMatrix_apply, hxy]
  have hD₁ : (A * D) x y = 0 := by simp [D, ha]
  have hD₂ : (D * A) x y = 0 := by simp [D, ha]
  rw [hD₁, hD₂, zero_add, zero_add] at hv
  exact Nat.cast_injective (R := ℤ) (by simpa [A, J] using hv)

/-- An unequal-degree pair must be adjacent. If neither vertex meets every other vertex, two common neighbors result. -/
private theorem regularOrStar
    (h0 : ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = 0)
    (h1 : Pairwise fun x y => ¬G.Adj x y → Fintype.card (G.commonNeighbors x y) = 1) :
    (∃ d, G.IsRegularOfDegree d) ∨ (∃ c : V, ∀ v, v ≠ c → G.Adj c v) := by
  classical
  have hd : ∀ {x y}, ¬G.Adj x y → G.degree x = G.degree y :=
    fun hn => sameDegree h0 h1 hn
  cases isEmpty_or_nonempty V with
  | inl hi => exact Or.inl ⟨0, fun x => (hi.false x).elim⟩
  | inr hn =>
    obtain ⟨x⟩ := hn
    by_cases hr : ∀ v, G.degree v = G.degree x
    · exact Or.inl ⟨_, hr⟩
    · push Not at hr
      obtain ⟨y, hy⟩ := hr
      have hxy : G.Adj x y := by by_contra h; exact hy (hd h).symm
      right
      by_cases hx : ∀ v, v ≠ x → G.Adj x v
      · exact ⟨x, hx⟩
      · push Not at hx
        obtain ⟨a, hax, hxa⟩ := hx
        have hda := hd hxa
        have hay : G.Adj a y := by
          by_contra h
          exact hy ((hd h).symm.trans hda.symm)
        refine ⟨y, ?_⟩
        intro b hby
        by_contra hyb
        have hdb := hd hyb
        have hxb : G.Adj x b := by
          by_contra h
          exact hy (hdb.trans (hd h).symm)
        have hab : G.Adj a b := by
          by_contra h
          exact hy (hdb.trans ((hd h).symm.trans hda.symm))
        have hcommon := Fintype.card_eq_one_iff.mp (h1 hax.symm hxa)
        obtain ⟨z, hz⟩ := hcommon
        have eq : (⟨y, hxy, hay⟩ : G.commonNeighbors x a) = ⟨b, hxb, hab⟩ :=
          (hz _).trans (hz _).symm
        exact hby (congrArg Subtype.val eq).symm

end Common



section Counting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem sumIndicator {R : Type*} [AddCommMonoidWithOne R]
    (p : V → Prop) [DecidablePred p] :
    (∑ x : V, if p x then (1 : R) else 0) = (Fintype.card (Subtype p) : R) := by
  rw [Finset.sum_boole, Fintype.card_subtype]

omit [DecidableEq V] in
private theorem movedNear {n k : ℕ} (h : G.IsSRGWith n k 0 1)
    (t : G ≃g G) (ht : Function.Involutive t)
    {x : V} (hx : t x ≠ x) :
    ¬G.Adj x (t x) ↔ ∃! c : Fixed t, G.Adj x c := by
  constructor
  · intro ha
    obtain ⟨c, hc, hu⟩ := commonUnique h hx.symm ha
    have htc : t c = c := by
      apply hu
      exact ⟨ht x ▸ t.map_adj_iff.mpr hc.2, t.map_adj_iff.mpr hc.1⟩
    refine ⟨⟨c, htc⟩, hc.1, fun b hb => Subtype.ext (hu b ⟨hb, ?_⟩)⟩
    exact b.property ▸ t.map_adj_iff.mpr hb
  · rintro ⟨c, hc, -⟩ hadj
    exact noCommon h hadj hc (c.property ▸ t.map_adj_iff.mpr hc)

private theorem degreeSplit {n k : ℕ} (h : G.IsSRGWith n k 0 1)
    (t : G ≃g G) (x : Fixed t) :
    (G.induce {v | t v = v}).degree x +
      Fintype.card {y : V // G.Adj x y ∧ t y ≠ y} = k := by
  classical
  let U := G.induce {v | t v = v}
  let e : U.neighborSet x ≃ {y : G.neighborSet x.val // t y.val = y.val} :=
    ⟨fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩,
     fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩,
     fun _ => rfl, fun _ => rfl⟩
  let e' := Equiv.subtypeSubtypeEquivSubtypeInter (fun y => G.Adj x y) (fun y => t y ≠ y)
  change U.degree x + _ = _
  rw [← U.card_neighborSet_eq_degree, Fintype.card_congr e, ← Fintype.card_congr e',
    ← Fintype.card_sum]
  exact (Fintype.card_congr (Equiv.sumCompl (fun y : G.neighborSet x.val => t y.val = y.val))).trans
    ((G.card_neighborSet_eq_degree x.val).trans (h.regular.degree_eq x.val))

/-- A moved vertex is either adjacent to its image or adjacent to exactly one fixed vertex. -/
private theorem displacementCount {n k : ℕ} (h : G.IsSRGWith n k 0 1)
    (t : G ≃g G) (ht : Function.Involutive t) :
    let U := G.induce {v | t v = v}
    let f := Fintype.card (Fixed t)
    let a := Fintype.card {x // G.Adj x (t x)}
    (a : ℤ) = (n : ℤ) - ((k : ℤ) + 1) * f + ∑ x : Fixed t, (U.degree x : ℤ) := by
  classical
  dsimp only
  let U := G.induce {v | t v = v}
  let F := Fixed t
  let P := {x : V // t x ≠ x ∧ ¬G.Adj x (t x)}
  let A := {x : V // G.Adj x (t x)}
  let N (x : F) := {y : V // G.Adj x y ∧ t y ≠ y}
  have hpart : (Fintype.card F : ℤ) + Fintype.card P + Fintype.card A = Fintype.card V := by
    rw [← sumIndicator (R := ℤ) (fun x => t x = x),
      ← sumIndicator (R := ℤ) (fun x => t x ≠ x ∧ ¬G.Adj x (t x)),
      ← sumIndicator (R := ℤ) (fun x => G.Adj x (t x)), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : V, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hfx : t x = x
        · simp [hfx]
        · by_cases ha : G.Adj x (t x) <;> simp [hfx, ha]
      _ = _ := by simp
  let q : (Σ x : F, N x) → P := fun ⟨x, y⟩ =>
    ⟨y, y.property.2, fun hadj =>
      noCommon h hadj y.property.1.symm (by
        have he : t (x : V) = x := x.property
        simpa only [he] using t.map_adj_iff.mpr y.property.1.symm)⟩
  have hcount : Fintype.card P = ∑ x : F, Fintype.card (N x) := by
    have hsurj : Function.Surjective q := by
      intro y
      obtain ⟨x, hx, -⟩ := (movedNear h t ht y.property.1).mp y.property.2
      exact ⟨⟨x, ⟨y, hx.symm, y.property.1⟩⟩, rfl⟩
    have hinj : Function.Injective q := by
      rintro ⟨x, y⟩ ⟨x', y'⟩ he
      have hyy : y.val = y'.val := congrArg Subtype.val he
      have hnear := (movedNear h t ht (q ⟨x, y⟩).property.1).mp (q ⟨x, y⟩).property.2
      have hxx : x = x' := hnear.unique y.property.1.symm (hyy ▸ y'.property.1.symm)
      subst x'
      cases Subtype.ext (p := fun z => G.Adj x z ∧ t z ≠ z) hyy
      rfl
    rw [← Fintype.card_congr (Equiv.ofBijective q ⟨hinj, hsurj⟩), Fintype.card_sigma]
  have hsum : (∑ x : F, (U.degree x : ℤ)) + ∑ x : F, (Fintype.card (N x) : ℤ) =
      (k : ℤ) * Fintype.card F := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : F, (k : ℤ) := by
        apply Finset.sum_congr rfl
        intro x _
        exact_mod_cast degreeSplit h t x
      _ = _ := by simp [mul_comm]
  have hcount' : (Fintype.card P : ℤ) = ∑ x : F, (Fintype.card (N x) : ℤ) := by
    exact_mod_cast hcount
  rw [← hcount'] at hsum
  rw [h.card] at hpart
  change (Fintype.card A : ℤ) = _ - _ * Fintype.card F + _
  linarith

omit [DecidableEq V] in
private theorem regularFixedCard {d : ℕ}
    (h0 : ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = 0)
    (h1 : Pairwise fun x y => ¬G.Adj x y → Fintype.card (G.commonNeighbors x y) = 1)
    (x : V) (hr : G.IsRegularOfDegree d) :
    Fintype.card V = d ^ 2 + 1 := by
  have hd := G.degree_lt_card_verts x
  rw [hr.degree_eq] at hd
  have hp := (IsSRGWith.mk rfl hr h0 h1).param_eq G (by omega)
  cases d with
  | zero => simp at hp; omega
  | succ d =>
    have ht : (d + 1) * d + (d + 1) + 1 = Fintype.card V := by
      simp only [Nat.sub_zero, Nat.succ_sub_one, Nat.mul_one] at hp
      omega
    rw [← ht]
    ring

end Counting


section Projector

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def ones {R : Type*} [One R] (V : Type*) : Matrix V V R :=
  Matrix.of (fun _ _ => 1)

private def numerator (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  (455 : ℤ) • 1 - (65 : ℤ) • G.adjMatrix ℤ + ones V

private theorem numerator_sq (h : G.IsSRGWith 3250 57 0 1) :
    numerator G * numerator G = (975 : ℤ) • numerator G := by
  let A := G.adjMatrix ℤ
  let J : Matrix V V ℤ := ones V
  have hdiag : diagonal (fun v : V => (G.degree v : ℤ) - 1) = (56 : ℤ) • 1 := by
    ext i j
    by_cases e : i = j <;> norm_num [Matrix.one_apply, Matrix.diagonal_apply, e, h.regular.degree_eq]
  have hA := squareAdd (R := ℤ) h.of_adj h.of_not_adj
  change A * A + A = diagonal _ + J at hA
  rw [hdiag] at hA
  have hAA : A * A = (56 : ℤ) • 1 + J - A := eq_sub_of_add_eq hA
  have hAJ : A * J = (57 : ℤ) • J := by
    ext i j
    simp [A, J, ones, h.regular.degree_eq]
  have hJA : J * A = (57 : ℤ) • J := by
    ext i j
    simp [A, J, ones, h.regular.degree_eq]
  have hJJ : J * J = (3250 : ℤ) • J := by
    ext i j
    simp [Matrix.mul_apply, J, ones, h.card]
  change ((455 : ℤ) • 1 - (65 : ℤ) • A + J) * ((455 : ℤ) • 1 - (65 : ℤ) • A + J) =
    (975 : ℤ) • ((455 : ℤ) • 1 - (65 : ℤ) • A + J)
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hAA, hAJ, hJA, hJJ]
  module

omit [Fintype V] in
private theorem numerator_invariant (t : G ≃g G) (i j : V) :
    numerator G (t i) (t j) = numerator G i j := by
  simp only [numerator, ones, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, t.injective.eq_iff, adjMatrix_apply, t.map_adj_iff, Matrix.of_apply]

private theorem numerator_trace (h : G.IsSRGWith 3250 57 0 1) (t : G ≃g G) :
    (∑ x, numerator G x (t x)) =
      455 * (Fintype.card (Fixed t) : ℤ) - 65 * Fintype.card {x // G.Adj x (t x)} + 3250 := by
  classical
  simp only [numerator, ones, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, adjMatrix_apply, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, h.card]
  rw [show (∑ x : V, if x = t x then (1 : ℤ) else 0) =
      ∑ x : V, if t x = x then (1 : ℤ) else 0 by simp [eq_comm],
    sumIndicator, sumIndicator]
  rfl

omit [Fintype V] in
private theorem reduced_numerator (t : G ≃g G) :
    let U : SimpleGraph (Fixed t) := G.induce {v | t v = v}
    ((numerator G).submatrix (Subtype.val : Fixed t → V) (Subtype.val : Fixed t → V)).map
        (Int.castRingHom (ZMod 2)) =
      1 + U.adjMatrix (ZMod 2) + ones (Fixed t) := by
  classical
  dsimp only
  ext i j
  have he : (i : V) = (j : V) ↔ i = j := Subtype.coe_injective.eq_iff
  have ha : (G.induce {v | t v = v}).Adj i j ↔ G.Adj i j := Iff.rfl
  simp only [Matrix.map_apply, Int.coe_castRingHom, Matrix.submatrix_apply, numerator,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    adjMatrix_apply, ones, Matrix.of_apply, he, ha]
  rcases eq_or_ne i j with rfl | e
  · simp only [ite_true, G.irrefl, ite_false]
    decide
  · by_cases a : G.Adj (i : V) (j : V) <;>
      simp only [e, a, ite_true, ite_false] <;> decide

private theorem leafFinset
    (h0 : ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = 0)
    (c : V) (hc : ∀ x, x ≠ c → G.Adj c x) {x : V} (hx : x ≠ c) :
    G.neighborFinset x = {c} := by
  ext y
  simp only [mem_neighborFinset, Finset.mem_singleton]
  refine ⟨?_, fun hy => hy ▸ (hc x hx).symm⟩
  intro ha
  by_contra hy
  exact (Fintype.card_eq_zero_iff.mp (h0 c x (hc x hx))).false ⟨y, hc y hy, ha⟩

private theorem starDegrees
    (h0 : ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = 0)
    (c : V) (hc : ∀ x, x ≠ c → G.Adj c x) :
    G.degree c + 1 = Fintype.card V ∧
      (∑ x : V, (G.degree x : ℤ)) = 2 * (Fintype.card V : ℤ) - 2 := by
  classical
  have hcn : G.neighborFinset c = Finset.univ.erase c := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.ne.symm, hc x⟩
  have hc' : G.degree c + 1 = Fintype.card V := by
    rw [← G.card_neighborFinset_eq_degree, hcn]
    exact Finset.card_erase_add_one (Finset.mem_univ c)
  refine ⟨hc', ?_⟩
  calc
    (∑ x : V, (G.degree x : ℤ)) =
        (∑ x ∈ Finset.univ.erase c, (G.degree x : ℤ)) + G.degree c :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ c)).symm
    _ = (∑ _x ∈ (Finset.univ : Finset V).erase c, (1 : ℤ)) + G.degree c := by
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      have hn := (Finset.mem_erase.mp hy).1
      simp [← G.card_neighborFinset_eq_degree, leafFinset h0 c hc hn]
    _ = _ := by
      have hh := Finset.card_erase_add_one (Finset.mem_univ c : c ∈ (Finset.univ : Finset V))
      simp only [Finset.card_univ] at hh
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      omega

/-- On the kernel, the center coordinate and the coordinate sum determine every leaf coordinate. -/
private theorem starKernel
    (h0 : ∀ x y, G.Adj x y → Fintype.card (G.commonNeighbors x y) = 0)
    (c : V) (hc : ∀ x, x ≠ c → G.Adj c x)
    (Q : Matrix V V (ZMod 2)) (hQ : Q = 1 + G.adjMatrix (ZMod 2) + ones V) :
    Fintype.card V ≤ Module.finrank (ZMod 2) Q.toLin'.range + 2 := by
  classical
  let R := ZMod 2
  let L := Q.toLin'
  let s : (V → R) →ₗ[R] R := ∑ i : V, LinearMap.proj i
  let q : L.ker →ₗ[R] R × R := ((LinearMap.proj c).prod s).comp L.ker.subtype
  have hleaf (v : V → R) (x : V) (hx : x ≠ c) :
      (L v) x = v x + v c + s v := by
    change Q.mulVec v x = _
    rw [hQ, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.add_apply, G.adjMatrix_mulVec_apply, leafFinset h0 c hc hx]
    simp [ones, s, Matrix.mulVec, dotProduct]
  have hinj : Function.Injective q := by
    intro v w h
    have hc' : (v : V → R) c = (w : V → R) c := congrArg Prod.fst h
    have hs' : s v = s w := congrArg Prod.snd h
    apply Subtype.ext
    funext x
    by_cases hx : x = c
    · simpa [hx] using hc'
    · have hv := hleaf v x hx
      have hw := hleaf w x hx
      rw [LinearMap.mem_ker.mp v.property, Pi.zero_apply, hc', hs'] at hv
      rw [LinearMap.mem_ker.mp w.property, Pi.zero_apply] at hw
      exact add_right_cancel (add_right_cancel (hv.symm.trans hw))
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_self] at hk
  have hr := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hr
  change Module.finrank (ZMod 2) L.ker ≤ 1 + 1 at hk
  change Fintype.card V ≤ Module.finrank (ZMod 2) L.range + 2
  omega

end Projector

/-- The finite numerical check uses only the fixed vertex count and the two trace counts. -/
private theorem impossibleRegular (d : ℕ) (a r : ℤ)
    (hd : d ≤ 57) (hf : d ^ 2 + 1 < 3250)
    (ha : 0 ≤ a) (hr : 0 ≤ r)
    (he : a = 3250 - (58 - (d : ℤ)) * ((d : ℤ) ^ 2 + 1))
    (ht : 455 * ((d : ℤ) ^ 2 + 1) - 65 * a + 3250 = 975 * r) : False := by
  subst a
  interval_cases d <;> norm_num at * <;> omega

private theorem noInvolution {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsSRGWith 3250 57 0 1)
    (t : G ≃g G) (ht : Function.Involutive t) (ht' : ∃ x, t x ≠ x) : False := by
  classical
  let F := Fixed t
  let U : SimpleGraph F := G.induce {v | t v = v}
  let a := Fintype.card {x // G.Adj x (t x)}
  let Q : Matrix F F (ZMod 2) :=
    ((numerator G).submatrix Subtype.val Subtype.val).map (Int.castRingHom (ZMod 2))
  let r := Q.charpoly.rootMultiplicity 1
  have ⟨htr, hQ⟩ := fixedTrace t ht (numerator G) (numerator_sq h) (numerator_invariant t)
  change (∑ x, numerator G x (t x)) = 975 * (r : ℤ) at htr
  change Q * Q = Q at hQ
  rw [numerator_trace h t] at htr
  change 455 * (Fintype.card F : ℤ) - 65 * (a : ℤ) + 3250 = 975 * (r : ℤ) at htr
  have hn := displacementCount h t ht
  change (a : ℤ) = 3250 - ((57 : ℤ) + 1) * Fintype.card F +
    ∑ x : F, (U.degree x : ℤ) at hn
  norm_num only at hn
  have ha : 0 ≤ (a : ℤ) := Int.natCast_nonneg a
  have hpos : 0 ≤ (r : ℤ) := Int.natCast_nonneg r
  by_cases hf : Nonempty F
  · obtain ⟨h0, h1⟩ := fixedCountData h t
    change (∀ x y, U.Adj x y → Fintype.card (U.commonNeighbors x y) = 0) at h0
    change Pairwise (fun x y => ¬U.Adj x y → Fintype.card (U.commonNeighbors x y) = 1) at h1
    obtain ⟨d, hd⟩ | ⟨c, hc⟩ := regularOrStar h0 h1
    · obtain ⟨x⟩ := hf
      have hxs := degreeSplit h t x
      change U.degree x + _ = 57 at hxs
      rw [hd.degree_eq] at hxs
      have hd' : d ≤ 57 := by omega
      have hF : Fintype.card F = d ^ 2 + 1 := regularFixedCard h0 h1 x hd
      obtain ⟨v, hv⟩ := ht'
      have hlt : Fintype.card F < 3250 := by
        rw [← h.card]
        exact Fintype.card_subtype_lt hv
      rw [hF] at htr hn hlt
      push_cast at htr hn
      simp only [hd.degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn
      rw [hF] at hn
      push_cast at hn
      have he : (a : ℤ) = 3250 - (58 - (d : ℤ)) * ((d : ℤ) ^ 2 + 1) := hn.trans (by ring)
      exact impossibleRegular d (a : ℤ) (r : ℤ) hd' hlt ha hpos he htr
    · have ⟨hcn, hsum⟩ := starDegrees h0 c hc
      change U.degree c + 1 = Fintype.card F at hcn
      have hcs := degreeSplit h t c
      change U.degree c + _ = 57 at hcs
      have hbound : (Fintype.card F : ℤ) ≤ 58 := by omega
      rw [hsum] at hn
      have hrange := starKernel h0 c hc Q (reduced_numerator t)
      have hchar := (scaledData Q 1 one_ne_zero (by simpa using hQ)).1
      have hr : r = Module.finrank (ZMod 2) Q.toLin'.range := by
        change Q.charpoly.rootMultiplicity 1 = _
        rw [hchar, Polynomial.C_1, multAtOne]
      rw [← hr] at hrange
      have hrange' : (Fintype.card F : ℤ) ≤ (r : ℤ) + 2 := by exact_mod_cast hrange
      linarith
  · let : IsEmpty F := not_nonempty_iff.mp hf
    simp only [Fintype.card_of_isEmpty, Nat.cast_zero, mul_zero, sub_zero,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_sub] at htr hn
    linarith

end Moore511194

theorem OMA.solution : type_of% @OMA.S_mo_511194.main := by
  classical
  intro G _ h H hH
  let : Finite (G ≃g G) :=
    Finite.of_injective (fun t : G ≃g G => t.toEquiv) (fun a b hab => DFunLike.ext _ _ (fun v =>
      congrArg (fun e : Equiv _ _ => e v) hab))
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (hH ▸ (by decide : 2 ∣ 38))
  let s : G ≃g G := t
  have hs : s ^ 2 = 1 := by
    have hpow : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
    exact congrArg Subtype.val hpow
  have hInv : Function.Involutive s := by
    intro x
    simpa [pow_two] using congrArg (fun e : G ≃g G => e x) hs
  have hMov : ∃ x, s x ≠ x := by
    by_contra! hfix
    have hOne : t = 1 := Subtype.ext (DFunLike.ext _ _ hfix)
    simp [hOne] at ht
  exact Moore511194.noInvolution h s hInv hMov
