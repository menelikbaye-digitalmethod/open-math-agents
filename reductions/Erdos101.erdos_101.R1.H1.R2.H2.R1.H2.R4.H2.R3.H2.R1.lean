import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3
import Mathlib

/-!
# Simultaneous interpolation and reconstruction in four ordered strips

Write n for the number of ambient points. If each marked point starts at
least n/k rows, a curve of the prescribed degree d captures more than
1/(8 k³) of the marked points, or every half-sized marked subfamily contains
a determining set P for degree d. In the second case, for each of the three
other strips there is a common endpoint set W_j. The same P serves all three
sets. If h is the dimension of the polynomial space and C = 2 k³ (4 k³)^h,
their sizes satisfy n³ ≤ C |W₁| |W₂| |W₃| and n ≤ C |W_j| separately.

The popularity argument of PR 47317 applies to an arbitrary right-hand
vertex type. Here it is applied to a product of three endpoint sets; the
three coordinates in this product are independent choices. Progress follows
by decreasing the dimension of the invisible polynomial subspace. The
five-point exclusion makes each row a nonvertical affine graph with exactly
one occupied point in every strip. A maximal disjoint family of determining
sets covers at least half of the marked points. On each common-endpoint
rectangle any two strip coordinates identify the cell. Thus the two companion
coordinates are mutually orthogonal Latin rectangles.

H1 is the proved finite three-neighborhood extraction. H2 asks for curve
capture from the resulting robust sets of transversal lines, with no input
quadruple relation. Conversely those lines recover high-degree rows through
at least half the anchors. The final equivalence identifies the remaining
inverse geometry exactly. The preceding pruning step is the sibling PR 82859.
-/

-- Credit: @csjune


namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3_H2_R1

open Finset MvPolynomial EuclideanGeometry
open scoped Classical

section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (R : α → β → Prop) [DecidableRel R]

-- Double counting and popularity from merged PR 47317.
omit [DecidableEq α] [DecidableEq β] in
private theorem transpose (A : Finset α) (W : Finset β) :
    (∑ w ∈ W, (A.filter (fun a => R a w)).card) =
      ∑ a ∈ A, (W.filter (R a)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

omit [DecidableEq β] in
/-- Even after excluding B, some admissible anchor keeps a 1/(2k)
    fraction of W. The bound for B concerns the ambient marked set. -/
theorem select_anchor (T B : Finset α) (W : Finset β) (k : ℕ)
    (hT : T.Nonempty) (hW : W.Nonempty)
    (hrow : ∀ w ∈ W, T.card ≤ k*(T.filter fun a => R a w).card)
    (hbad : 2*k*B.card ≤ T.card) :
    ∃ a ∈ T, a ∉ B ∧ W.card ≤ 2*k*(W.filter (R a)).card := by
  let A := T \ B
  have each (w) (hw : w ∈ W) : T.card ≤ 2*k*(A.filter fun a => R a w).card := by
    have hsub : (T.filter fun a => R a w) ⊆ B ∪ (A.filter fun a => R a w) := by
      intro a ha
      obtain ⟨ht,hr⟩ := mem_filter.mp ha
      by_cases hb : a ∈ B
      · exact mem_union_left _ hb
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,hb⟩,hr⟩)
    have hi := Nat.mul_le_mul_left (2*k) ((card_le_card hsub).trans (card_union_le _ _))
    have orig := hrow w hw
    nlinarith only [hi,orig,hbad]
  obtain ⟨w,hw⟩ := hW
  have hA : A.Nonempty := by
    by_contra! hn
    have small := each w hw
    simp [hn] at small
    exact hT.ne_empty small
  by_contra! no
  have upper (a) (ha : a ∈ A) : 2*k*(W.filter (R a)).card < W.card := by
    obtain ⟨ht,hb⟩ := mem_sdiff.mp ha
    exact no a ht hb
  have contrad : W.card*T.card < W.card*T.card := by
    calc W.card*T.card = ∑ _w ∈ W, T.card := by simp
         _ ≤ ∑ v ∈ W, 2*k*(A.filter fun a => R a v).card := sum_le_sum each
         _ = ∑ a ∈ A, 2*k*(W.filter (R a)).card := by
           rw [← mul_sum, transpose, mul_sum]
         _ < ∑ _a ∈ A, W.card := sum_lt_sum_of_nonempty hA upper
         _ = A.card*W.card := by simp
         _ ≤ T.card*W.card := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
         _ = W.card*T.card := Nat.mul_comm _ _
  exact (Nat.lt_irrefl _) contrad

omit [DecidableEq α] in
/-- Discard unpopular points on the unmarked side, with a numerical lower
    bound on the number that survive. -/
theorem popular_points (T : Finset α) (S : Finset β) (k : ℕ) (hT : T.Nonempty)
    (rows : ∀ a ∈ T, S.card ≤ k*(S.filter (R a)).card) :
    ∃ W ⊆ S, S.card ≤ 2*k*W.card ∧
      ∀ w ∈ W, T.card ≤ 2*k*(T.filter fun a => R a w).card := by
  classical
  let deg (w : β) := (T.filter fun a => R a w).card
  let W := S.filter fun w => T.card ≤ 2*k*deg w
  refine ⟨W,filter_subset _ _,?_,fun w hw => (mem_filter.mp hw).2⟩
  have lower : T.card*S.card ≤ k*∑ w ∈ S, deg w := by
    calc T.card*S.card = ∑ _a ∈ T, S.card := by simp
         _ ≤ ∑ a ∈ T, k*(S.filter (R a)).card := sum_le_sum rows
         _ = _ := by rw [← mul_sum, ← transpose]
  have pointwise (w : β) (hw : w ∈ S) :
      2*k*deg w ≤ T.card + (if w ∈ W then 2*k*T.card else 0) := by
    by_cases hg : w ∈ W
    · rw [if_pos hg]
      exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (Nat.le_add_left _ _)
    · rw [if_neg hg,add_zero]
      have h : ¬ T.card ≤ 2*k*deg w := fun h => hg (mem_filter.mpr ⟨hw,h⟩)
      omega
  have ident : (∑ w ∈ S, if w ∈ W then 2*k*T.card else 0) = W.card*(2*k*T.card) := by
    rw [← Finset.sum_filter]
    have eq : S.filter (fun w => w ∈ W) = W := by ext w; simp [W]
    rw [eq]
    simp
  have upper := sum_le_sum pointwise
  rw [← mul_sum,sum_add_distrib,ident] at upper
  simp only [sum_const, nsmul_eq_mul] at upper
  have prod : S.card*T.card ≤ (2*k*W.card)*T.card := by nlinarith only [upper,lower]
  exact Nat.le_of_mul_le_mul_right prod hT.card_pos

end

section

variable {α β V : Type*} [DecidableEq α] [DecidableEq β]
variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [DecidableEq β] in
/-- Choose evaluation pivots while retaining popular right-hand vertices.
The polynomial space is allowed to shrink at each pivot. -/
theorem pivot_space (R : α → β → Prop) [DecidableRel R]
    (T : Finset α) (k : ℕ) (hk : 0 < k) (E : α → V →ₗ[ℝ] ℝ) (hT : T.Nonempty)
    (sparse : ∀ v : V, v ≠ 0 → 2*k*(T.filter fun a => E a v = 0).card ≤ T.card)
    (K : Submodule ℝ V) (W : Finset β) (hW : W.Nonempty)
    (popular : ∀ w ∈ W, T.card ≤ k*(T.filter fun a => R a w).card) :
    ∃ P ⊆ T, P.card ≤ Module.finrank ℝ K ∧
      (∀ v ∈ K, (∀ a ∈ P, E a v = 0) → v = 0) ∧
      ∃ U ⊆ W, W.card ≤ (2*k)^(Module.finrank ℝ K)*U.card ∧
        ∀ a ∈ P, ∀ w ∈ U, R a w := by
  classical
  by_cases hK : K = ⊥
  · subst K
    exact ⟨∅,empty_subset _,by simp,fun _ hv _ => hv,W,Subset.rfl,by simp,by simp⟩
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨a,ha,avoid,keep⟩ := select_anchor R T (T.filter fun b => E b v = 0) W k
    hT hW popular (sparse v hn)
  have nz : E a v ≠ 0 := fun h => avoid (mem_filter.mpr ⟨ha,h⟩)
  let J := K ⊓ (E a).ker
  have less : J < K := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    have hj : v ∈ J := eq.symm ▸ hv
    exact nz hj.2
  have drop := Submodule.finrank_lt_finrank_of_lt less
  have hkeep : (W.filter (R a)).Nonempty := by
    by_contra! he
    simp [he] at keep
    exact hW.ne_empty keep
  obtain ⟨P,subP,small,determines,U,subU,size,edges⟩ :=
    pivot_space R T k hk E hT sparse J (W.filter (R a)) hkeep
      (fun w hw => popular w (mem_filter.mp hw).1)
  refine ⟨insert a P,insert_subset ha subP,(card_insert_le _ _).trans (by omega),?_,
    U,subU.trans (filter_subset _ _),?_,?_⟩
  · intro u hu zeros
    exact determines u ⟨hu,zeros a (mem_insert_self _ _)⟩
      (fun b hb => zeros b (mem_insert_of_mem hb))
  · calc W.card ≤ 2*k*(W.filter (R a)).card := keep
         _ ≤ 2*k*((2*k)^(Module.finrank ℝ J)*U.card) := Nat.mul_le_mul_left _ size
         _ = (2*k)^(Module.finrank ℝ J+1)*U.card := by rw [pow_succ]; ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) drop)
  · intro b hb w hw
    rcases mem_insert.mp hb with rfl | old
    · exact (mem_filter.mp (subU hw)).2
    · exact edges b old w hw
termination_by Module.finrank ℝ K

/-- An arbitrary incidence relation with dense left fibers admits either a
rich curve or a bounded determining set with a common neighborhood. -/
theorem pivot_curve {γ : Type*} [DecidableEq γ]
    (R : ℝ² → γ → Prop) [DecidableRel R] (T : Finset ℝ²) (Y : Finset γ)
    (k d : ℕ) (hk : 0 < k) (hT : T.Nonempty) (hY : Y.Nonempty)
    (rich : ∀ a ∈ T, Y.card ≤ k*(Y.filter (R a)).card) :
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
       T.card < 4*k*(T.filter fun a => eval (fun i => a i) F = 0).card) ∨
    (∃ P ⊆ T, P.card ≤ Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ∧
      (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
        (∀ a ∈ P, eval (fun i => a i) F = 0) → F = 0) ∧
      ∃ U ⊆ Y, Y.card ≤ (2*k)*(4*k)^(Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d))*U.card ∧
        ∀ a ∈ P, ∀ w ∈ U, R a w) := by
  classical
  by_cases cap : ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      T.card < 4*k*(T.filter fun a => eval (fun i => a i) F = 0).card
  · exact Or.inl cap
  right
  push Not at cap
  let V := restrictTotalDegree (Fin 2) ℝ d
  let E (a : ℝ²) : V →ₗ[ℝ] ℝ := (aeval (fun i => a i)).toLinearMap.comp V.subtype
  have ev (a : ℝ²) (v : V) : E a v = eval (fun i => a i) v.val := by simp [E]
  obtain ⟨W,subW,size,popular⟩ := popular_points R T Y k hT rich
  have hW : W.Nonempty := by
    by_contra! he
    simp [he] at size
    exact hY.ne_empty size
  have four : 2*(2*k) = 4*k := by omega
  have sparse (v : V) (hn : v ≠ 0) : 2*(2*k)*(T.filter fun a => E a v = 0).card ≤ T.card := by
    have nz : v.val ≠ 0 := fun e => hn (Subtype.ext e)
    simpa only [ev,four] using cap v.val nz ((mem_restrictTotalDegree _ _ _).mp v.property)
  obtain ⟨P,subP,small,det,U,subU,total,rel⟩ := pivot_space R T (2*k) (by omega)
    E hT sparse ⊤ W hW popular
  rw [finrank_top] at small total
  refine ⟨P,subP,small,?_,U,subU.trans subW,?_,rel⟩
  · intro F hF vanish
    let v : V := ⟨F,(mem_restrictTotalDegree _ _ _).mpr hF⟩
    exact congrArg Subtype.val (det v Submodule.mem_top (fun a ha => (ev a v).trans (vanish a ha)))
  · rw [four] at total
    exact size.trans ((Nat.mul_le_mul_left _ total).trans_eq (by ring))

end

section

/-- A determining set with the same three simultaneous common neighborhoods.
Each coordinate projection is independently chosen before finding the pivots. -/
theorem three_common (S B : Finset ℝ²) (N : ℝ² → Fin 3 → Finset ℝ²) (k d : ℕ)
    (hk : 0 < k) (hS : S.Nonempty) (hB : B.Nonempty)
    (sub : ∀ p ∈ B, ∀ j, N p j ⊆ S)
    (dense : ∀ p ∈ B, ∀ j, S.card ≤ k*(N p j).card) :
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      B.card < 4*k^3*(B.filter fun a => eval (fun i => a i) F = 0).card) ∨
    (∃ P ⊆ B, P.Nonempty ∧ P.card ≤ Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ∧
      (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
        (∀ a ∈ P, eval (fun i => a i) F = 0) → F = 0) ∧
      ∃ W : Fin 3 → Finset ℝ²,
        (∀ j, W j ⊆ S ∧ ∀ p ∈ P, W j ⊆ N p j) ∧
        let C := (2*k^3)*(4*k^3)^(Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d))
        S.card^3 ≤ C*((W 0).card*(W 1).card*(W 2).card) ∧
        ∀ j, S.card ≤ C*(W j).card) := by
  classical
  let Y := S ×ˢ (S ×ˢ S)
  let R (p : ℝ²) (w : ℝ² × ℝ² × ℝ²) := w.1 ∈ N p 0 ∧ w.2.1 ∈ N p 1 ∧ w.2.2 ∈ N p 2
  have ysize : Y.card = S.card^3 := by simp [Y, card_product]; ring
  have rows (p) (hp : p ∈ B) : Y.card ≤ k^3*(Y.filter (R p)).card := by
    have eq : Y.filter (R p) = (N p 0) ×ˢ ((N p 1) ×ˢ (N p 2)) := by
      ext w
      simp only [Y, R, mem_filter, mem_product]
      constructor
      · exact And.right
      · rintro ⟨h0,h1,h2⟩
        exact ⟨⟨sub p hp 0 h0, sub p hp 1 h1, sub p hp 2 h2⟩,h0,h1,h2⟩
    rw [ysize,eq,card_product,card_product]
    calc S.card^3 = S.card*(S.card*S.card) := by ring
         _ ≤ (k*(N p 0).card)*((k*(N p 1).card)*(k*(N p 2).card)) :=
           Nat.mul_le_mul (dense p hp 0) (Nat.mul_le_mul (dense p hp 1) (dense p hp 2))
         _ = _ := by ring
  rcases pivot_curve R B Y (k^3) d (by positivity) hB (hS.product (hS.product hS)) rows with
    cap | ⟨P,hPB,small,det,U,subU,large,edges⟩
  · exact Or.inl cap
  have hpne : P.Nonempty := by
    by_contra! he
    have z := det 1 (by simp) (by simp [he])
    exact one_ne_zero z
  let W (j : Fin 3) := S.filter fun x => ∀ p ∈ P, x ∈ N p j
  have memW {j x} : x ∈ W j ↔ x ∈ S ∧ ∀ p ∈ P, x ∈ N p j := mem_filter
  have in_box : U ⊆ W 0 ×ˢ (W 1 ×ˢ W 2) := by
    intro w hw
    obtain ⟨h0,h1,h2⟩ := mem_product.mp (subU hw) |>.imp_right mem_product.mp
    exact mem_product.mpr ⟨memW.mpr ⟨h0,fun p hp => (edges p hp w hw).1⟩,
      mem_product.mpr ⟨memW.mpr ⟨h1,fun p hp => (edges p hp w hw).2.1⟩,
        memW.mpr ⟨h2,fun p hp => (edges p hp w hw).2.2⟩⟩⟩
  let C := (2*k^3)*(4*k^3)^(Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d))
  have box : S.card^3 ≤ C*((W 0).card*(W 1).card*(W 2).card) := by
    rw [ysize] at large
    have count := card_le_card in_box
    rw [card_product,card_product] at count
    simpa only [Nat.mul_assoc] using large.trans (Nat.mul_le_mul_left C count)
  refine Or.inr ⟨P,hPB,hpne,small,det,W,fun j => ⟨filter_subset _ _,
    fun p hp x hx => (memW.mp hx).2 p hp⟩,box,?_⟩
  have caps (j : Fin 3) : (W j).card ≤ S.card := card_le_card (filter_subset _ _)
  have cancel (a b c : ℕ) (h : S.card^3 ≤ C*(a*b*c)) (hb : b ≤ S.card) (hc : c ≤ S.card) :
      S.card ≤ C*a := by
    have h' : S.card*S.card^2 ≤ (C*a)*S.card^2 := by
      calc S.card*S.card^2 = S.card^3 := by ring
           _ ≤ C*(a*b*c) := h
           _ = (C*a)*(b*c) := by ring
           _ ≤ (C*a)*(S.card*S.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hc)
           _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h' (pow_pos hS.card_pos 2)
  intro j
  fin_cases j
  · exact cancel _ _ _ box (caps 1) (caps 2)
  · exact cancel _ _ _ (by convert box using 1; ring : S.card^3 ≤ C*((W 1).card*(W 0).card*(W 2).card)) (caps 0) (caps 2)
  · exact cancel _ _ _ (by convert box using 1; ring : S.card^3 ≤ C*((W 2).card*(W 0).card*(W 1).card)) (caps 0) (caps 1)

end

section

/-- The graph of any affine function contains at most four ambient points. -/
theorem graph_cap (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (m b : ℝ) :
    (S.filter fun p => p 1 = m*p 0+b).card ≤ 4 := by
  by_contra! h
  obtain ⟨Z,hZ,size⟩ := exists_subset_card_eq (by omega : 5 ≤ (S.filter fun p => p 1 = m*p 0+b).card)
  apply hS (Z : Set ℝ²) (coe_subset.mpr (hZ.trans (filter_subset _ _))) Z.finite_toSet
    (by simpa using size)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  let o : ℝ² := WithLp.toLp 2 ![0,b]
  let v : ℝ² := WithLp.toLp 2 ![1,m]
  refine ⟨o,v,?_⟩
  intro p hp
  have eq := (mem_filter.mp (hZ hp)).2
  refine ⟨p 0,?_⟩
  ext i
  fin_cases i
  · simp [o,v,vadd_eq_add]
  · simpa [o,v,vadd_eq_add,mul_comm] using eq

/-- The two determinants put all four points on the same nonvertical graph. -/
theorem row_graph (q : Fin 4 → ℝ²) (dx : q 1 0 ≠ q 0 0)
    (det : (q 1 0-q 0 0)*(q 2 1-q 0 1)=(q 2 0-q 0 0)*(q 1 1-q 0 1) ∧
      (q 1 0-q 0 0)*(q 3 1-q 0 1)=(q 3 0-q 0 0)*(q 1 1-q 0 1)) :
    ∃ m b : ℝ, ∀ i, q i 1 = m*q i 0+b := by
  let m := (q 1 1-q 0 1)/(q 1 0-q 0 0)
  refine ⟨m,q 0 1-m*q 0 0,?_⟩
  have nz := sub_ne_zero.mpr dx
  have cross (i : Fin 4) :
      (q 1 0-q 0 0)*(q i 1-q 0 1)=(q i 0-q 0 0)*(q 1 1-q 0 1) := by
    fin_cases i
    · simp
    · rfl
    · exact det.1
    · exact det.2
  intro i
  have step : q i 1-q 0 1 = m*(q i 0-q 0 0) := by
    dsimp [m]
    field_simp [nz]
    nlinarith only [cross i]
  linarith

/-- A row line meets each occupied strip at exactly its appointed point.
Its four vertices exhaust the whole ambient graph. -/
theorem exact_row_graph (S : Finset ℝ²) (Q : Finset (Fin 4 → ℝ²))
    (h5 : NonCollinearFor 5 (S : Set ℝ²))
    (sub : ∀ q ∈ Q, ∀ i, q i ∈ S)
    (sep : ∀ i j : Fin 4, i ≠ j →
      (∀ q ∈ Q, ∀ r ∈ Q, q i 0 < r j 0) ∨ (∀ q ∈ Q, ∀ r ∈ Q, r j 0 < q i 0))
    (q : Fin 4 → ℝ²) (hq : q ∈ Q)
    (det : (q 1 0-q 0 0)*(q 2 1-q 0 1)=(q 2 0-q 0 0)*(q 1 1-q 0 1) ∧
      (q 1 0-q 0 0)*(q 3 1-q 0 1)=(q 3 0-q 0 0)*(q 1 1-q 0 1)) :
    ∃ m b : ℝ, (∀ i, q i 1 = m*q i 0+b) ∧
      (S.filter fun p => p 1 = m*p 0+b) = univ.image q ∧
      ∀ i, ∃! p, p ∈ Q.image (fun r => r i) ∧ p 1 = m*p 0+b := by
  classical
  have separate {i j : Fin 4} (ne : i ≠ j) {s t} (hs : s ∈ Q) (ht : t ∈ Q) :
      s i 0 ≠ t j 0 := by
    rcases sep i j ne with lt | gt
    · exact (lt s hs t ht).ne
    · exact (gt s hs t ht).ne'
  obtain ⟨m,b,hit⟩ := row_graph q (separate (by decide : (1 : Fin 4) ≠ 0) hq hq) det
  have inject : Function.Injective q := by
    intro i j eq
    by_contra ne
    exact separate ne hq hq (congrArg (fun p : ℝ² => p 0) eq)
  have inc : univ.image q ⊆ S.filter (fun p => p 1 = m*p 0+b) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨sub q hq i,hit i⟩
  have four : (univ.image q).card = 4 := by
    rw [card_image_of_injective _ inject]
    rfl
  have cover := (eq_of_subset_of_card_le inc ((graph_cap S h5 m b).trans_eq four.symm)).symm
  refine ⟨m,b,hit,cover,?_⟩
  intro i
  refine ⟨q i,⟨mem_image_of_mem _ hq,hit i⟩,?_⟩
  rintro y ⟨hy,onLine⟩
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
  have inside : r i ∈ univ.image q := cover ▸ mem_filter.mpr ⟨sub r hr i,onLine⟩
  obtain ⟨j,_,eq⟩ := mem_image.mp inside
  have same : j = i := by
    by_contra ne
    exact separate ne hq hr (congrArg (fun p : ℝ² => p 0) eq)
  simpa [same] using eq.symm

/-- Projection to any other strip indexes the rows through a fixed anchor. -/
theorem occupied_fiber_card {α : Type*} [DecidableEq α] (Q : Finset (Fin 4 → α))
    (pair : ∀ q ∈ Q, ∀ r ∈ Q, ∀ i j, i ≠ j → q i = r i → q j = r j → q = r)
    (p : α) (j : Fin 3) :
    ((Q.filter (fun q => q 0 = p)).image (fun q => q j.succ)).card =
      (Q.filter (fun q => q 0 = p)).card := by
  classical
  apply card_image_of_injOn
  intro a ha b hb eq
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  exact pair a ha b hb 0 j.succ (Fin.succ_ne_zero j).symm (ea.trans eb.symm) eq

end

section

/-- Simultaneous interpolation in the three independently indexed endpoint sets. -/
def H1 : Prop := ∀ (S B : Finset ℝ²) (N : ℝ² → Fin 3 → Finset ℝ²) (k d : ℕ)
    (_hk : 0 < k) (_hS : S.Nonempty) (_hB : B.Nonempty)
    (_sub : ∀ p ∈ B, ∀ j, N p j ⊆ S)
    (_dense : ∀ p ∈ B, ∀ j, S.card ≤ k*(N p j).card),
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      B.card < 4*k^3*(B.filter fun a => eval (fun i => a i) F = 0).card) ∨
    (∃ P ⊆ B, P.Nonempty ∧ P.card ≤ Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ∧
      (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
        (∀ a ∈ P, eval (fun i => a i) F = 0) → F = 0) ∧
      ∃ W : Fin 3 → Finset ℝ²,
        (∀ j, W j ⊆ S ∧ ∀ p ∈ P, W j ⊆ N p j) ∧
        let C := (2*k^3)*(4*k^3)^(Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d))
        S.card^3 ≤ C*((W 0).card*(W 1).card*(W 2).card) ∧
        ∀ j, S.card ≤ C*(W j).card)

/-- The inverse geometry of four separated strips with robust marked interpolation sets.
The testing degree is chosen before the configuration. Every half-sized subfamily
of marked points supplies a determining set with three large common endpoint sets. -/
def H2 : Prop := ∀ τ : ℝ, 0 < τ → ∀ k : ℕ, 0 < k →
  ∃ d e : ℕ, 2 ≤ d ∧ ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ,
  let C := (2*k^3)*(4*k^3)^(Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d))
  ∀ (S A : Finset ℝ²) (D : Fin 4 → Finset ℝ²), L ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) → τ*(S.card : ℝ) ≤ A.card →
    D 0 = A → (∀ i, D i ⊆ S) →
    (∀ i j : Fin 4, i ≠ j →
        (∀ x ∈ D i, ∀ y ∈ D j, x 0 < y 0) ∨ (∀ x ∈ D i, ∀ y ∈ D j, y 0 < x 0)) →
    (∀ B ⊆ A, A.card ≤ 2*B.card →
        ∃ P ⊆ B, P.Nonempty ∧ P.card ≤ Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ∧
          (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
            (∀ a ∈ P, eval (fun i => a i) F = 0) → F = 0) ∧
          ∃ W : Fin 3 → Finset ℝ², (∀ j, W j ⊆ D j.succ) ∧
            S.card^3 ≤ C*((W 0).card*(W 1).card*(W 2).card) ∧
            (∀ j, S.card ≤ C*(W j).card) ∧
            ∀ p ∈ P, ∀ j, ∀ x ∈ W j, ∃ m b : ℝ,
              p 1 = m*p 0+b ∧ x 1 = m*x 0+b ∧
              ∀ i, ∃! y, y ∈ D i ∧ y 1 = m*y 0+b) →
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
        c*(S.card : ℝ) ≤ (A.filter fun p => eval (fun i => p i) F = 0).card)

theorem established_interpolation : H1 := three_common

/-- Removing fewer than half the marked points leaves a simultaneous determining
fan, unless a degree-d curve already contains more than the stated quota. -/
theorem compressed_of_rows (extract : H1) (k d : ℕ) (hk : 0 < k)
    (S A : Finset ℝ²) (Q : Finset (Fin 4 → ℝ²)) (hS : S.Nonempty) (hA : A.Nonempty)
    (h5 : NonCollinearFor 5 (S : Set ℝ²))
    (sub : ∀ q ∈ Q, q 0 ∈ A ∧ ∀ i, q i ∈ S)
    (dense : ∀ p ∈ A, S.card ≤ k*(Q.filter (fun q => q 0 = p)).card)
    (det : (∀ q ∈ Q, (q 1 0-q 0 0)*(q 2 1-q 0 1)=(q 2 0-q 0 0)*(q 1 1-q 0 1) ∧
      (q 1 0-q 0 0)*(q 3 1-q 0 1)=(q 3 0-q 0 0)*(q 1 1-q 0 1)))
    (pair : (∀ q ∈ Q, ∀ r ∈ Q, ∀ i j, i ≠ j → q i = r i → q j = r j → q = r))
    (sep : (∀ i j : Fin 4, i ≠ j → (∀ q ∈ Q, ∀ r ∈ Q, q i 0 < r j 0) ∨
      (∀ q ∈ Q, ∀ r ∈ Q, r j 0 < q i 0))) :
    (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      A.card < 8*k^3*(A.filter fun p => eval (fun i => p i) F = 0).card) ∨
    let C := (2*k^3)*(4*k^3)^(Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d))
    ∃ D : Fin 4 → Finset ℝ², D 0 = A ∧ (∀ i, D i ⊆ S) ∧
      (∀ i j : Fin 4, i ≠ j →
        (∀ x ∈ D i, ∀ y ∈ D j, x 0 < y 0) ∨ (∀ x ∈ D i, ∀ y ∈ D j, y 0 < x 0)) ∧
      (∀ B ⊆ A, A.card ≤ 2*B.card →
        ∃ P ⊆ B, P.Nonempty ∧ P.card ≤ Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ∧
          (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
            (∀ a ∈ P, eval (fun i => a i) F = 0) → F = 0) ∧
          ∃ W : Fin 3 → Finset ℝ², (∀ j, W j ⊆ D j.succ) ∧
            S.card^3 ≤ C*((W 0).card*(W 1).card*(W 2).card) ∧
            (∀ j, S.card ≤ C*(W j).card) ∧
            ∀ p ∈ P, ∀ j, ∀ x ∈ W j, ∃ m b : ℝ,
              p 1 = m*p 0+b ∧ x 1 = m*x 0+b ∧
              ∀ i, ∃! y, y ∈ D i ∧ y 1 = m*y 0+b) := by
  classical
  by_cases cap : ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      A.card < 8*k^3*(A.filter fun p => eval (fun i => p i) F = 0).card
  · exact Or.inl cap
  right
  push Not at cap
  let D (i : Fin 4) := Q.image (fun q => q i)
  let N (p : ℝ²) (j : Fin 3) := (Q.filter (fun q => q 0 = p)).image (fun q => q j.succ)
  have Nsub {p j} : N p j ⊆ D j.succ := image_subset_image (filter_subset _ _)
  have Ds (i) : D i ⊆ S := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (sub q hq).2 i
  have D0 : D 0 = A := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (sub q hq).1
    · intro p hp
      have h := dense p hp
      have pos := hS.card_pos
      have nonempty : (Q.filter (fun q => q 0 = p)).Nonempty := by
        apply card_pos.mp
        by_contra! hzero
        rw [Nat.eq_zero_of_le_zero hzero,mul_zero] at h
        omega
      obtain ⟨q,hq⟩ := nonempty
      obtain ⟨hq,hp⟩ := mem_filter.mp hq
      exact mem_image.mpr ⟨q,hq,hp⟩
  refine ⟨D,D0,Ds,?_,?_⟩
  · intro i j hij
    rcases sep i j hij with lt | gt
    · left
      intro x hx y hy
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
      exact lt q hq r hr
    · right
      intro x hx y hy
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
      exact gt q hq r hr
  intro B hBA half
  have hB : B.Nonempty := by
    by_contra! he
    simp [he] at half
    exact hA.ne_empty half
  have ndense (p) (hp : p ∈ B) (j : Fin 3) : S.card ≤ k*(N p j).card := by
    simpa only [N,occupied_fiber_card Q pair] using dense p (hBA hp)
  rcases extract S B N k d hk hS hB (fun _ _ j => Nsub.trans (Ds j.succ)) ndense with
    ⟨F,nz,deg,many⟩ | ⟨P,hPB,ne,small,deter,W,inc,volume,sizes⟩
  · have count := card_le_card (filter_subset_filter (fun p : ℝ² => eval (fun i => p i) F = 0) hBA)
    have big := cap F nz deg
    have upper := Nat.mul_le_mul_left (4*k^3) count
    exfalso
    nlinarith only [half,many,upper,big]
  obtain ⟨p,hp⟩ := ne
  refine ⟨P,hPB,⟨p,hp⟩,small,deter,W,fun j => ((inc j).2 p hp).trans Nsub,volume,sizes,?_⟩
  intro a ha j x hx
  obtain ⟨q,hq,ex⟩ := mem_image.mp ((inc j).2 a ha hx)
  obtain ⟨hq,ea⟩ := mem_filter.mp hq
  obtain ⟨m,b,hit,_,unique⟩ := exact_row_graph S Q h5 (fun q h => (sub q h).2) sep q hq (det q hq)
  exact ⟨m,b,ea ▸ hit 0,ex ▸ hit j.succ,unique⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3.H2 := by
  intro extract geometry δ hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  have kp : (0:ℝ) < k := (one_div_pos.mpr hδ).trans hk
  have hkn : 0 < k := by exact_mod_cast kp
  have inv : 1 ≤ (k:ℝ)*δ := ((div_lt_iff₀ hδ).mp hk).le
  obtain ⟨d,e,_,c,hc,L,endgame⟩ := geometry δ hδ k hkn
  let M : ℝ := 8*(k:ℝ)^3
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨max d e,min (δ/M) c,lt_min (div_pos hδ hM) hc,max L 1,?_⟩
  intro S A Q large _ h5 marked _ sub dense det pair sep
  have sp : 0 < S.card := (le_max_right L 1).trans large
  have ap : (0:ℝ) < A.card := (mul_pos hδ (by exact_mod_cast sp)).trans_le marked
  have rows (p) (hp : p ∈ A) : S.card ≤ k*(Q.filter (fun q => q 0 = p)).card := by
    have low := mul_le_mul_of_nonneg_right inv (by positivity : (0:ℝ) ≤ S.card)
    have hi := mul_le_mul_of_nonneg_left (dense p hp) kp.le
    exact_mod_cast (show (S.card:ℝ) ≤ (k:ℝ)*(Q.filter (fun q => q 0 = p)).card by linarith only [low,hi,mul_assoc (k:ℝ) δ (S.card:ℝ)])
  rcases compressed_of_rows extract k d hkn S A Q (card_pos.mp sp) (card_pos.mp (by exact_mod_cast ap))
      h5 sub rows det pair sep with ⟨F,nz,deg,many⟩ | ⟨D,D0,inc,bands,fans⟩
  · refine ⟨F,nz,deg.trans (le_max_left _ _),?_⟩
    have cap : (A.card:ℝ) ≤ M*((A.filter fun p => eval (fun i => p i) F = 0).card:ℝ) := by
      dsimp [M]
      exact_mod_cast many.le
    calc min (δ/M) c * S.card ≤ (δ/M)*S.card := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
         _ = (δ*S.card)/M := by ring
         _ ≤ _ := (div_le_iff₀ hM).mpr (by simpa [mul_comm] using marked.trans cap)
  · obtain ⟨F,nz,deg,many⟩ := endgame S A D ((le_max_left L 1).trans large) h5 marked D0 inc bands fans
    exact ⟨F,nz,deg.trans (le_max_right _ _),
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans many⟩

end

section

/-- Two distinct abscissas identify the coefficients of an affine graph. -/
theorem graph_coefficients {m b s t x y : ℝ} (ne : x ≠ y)
    (one : m*x+b = s*x+t) (two : m*y+b = s*y+t) : m = s ∧ b = t := by
  have eq : (m-s)*(x-y) = 0 := by nlinarith only [one,two]
  have ms := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ne))
  exact ⟨ms,by linarith only [ms ▸ one]⟩

/-- Two different anchor graphs through a common endpoint meet transversely.
The endpoint is recovered rationally from the two slopes and intercepts. -/
theorem recover_intersection (A : Finset ℝ²) {a a' x : ℝ²} (ha : a ∈ A) (ha' : a' ∈ A)
    (ne : a ≠ a') {m b s t : ℝ} (anchor : a 1 = m*a 0+b) (other : a' 1 = s*a' 0+t)
    (unique : ∃! y, y ∈ A ∧ y 1 = m*y 0+b)
    (left : x 1 = m*x 0+b) (right : x 1 = s*x 0+t) :
    m ≠ s ∧ x 0 = (t-b)/(m-s) ∧ x 1 = (m*t-s*b)/(m-s) := by
  have different : m ≠ s := by
    rintro rfl
    have bt : b = t := by linarith only [left,right]
    exact ne (unique.unique ⟨ha,anchor⟩ ⟨ha',by simpa [bt] using other⟩)
  have den := sub_ne_zero.mpr different
  refine ⟨different,(eq_div_iff den).mpr (by nlinarith only [left,right]),(eq_div_iff den).mpr ?_⟩
  linear_combination s * (-(left)) + m * right

/-- Recover a dense ordered four-row design from robust families of complete
transversal lines. Only one of the three common endpoint sets is needed in
this direction. All quadruples are recovered from the finite strips. -/
theorem recover_design (S A : Finset ℝ²) (D : Fin 4 → Finset ℝ²) (C : ℕ)
    (zero : D 0 = A) (sub : ∀ i, D i ⊆ S)
    (bands : ∀ i j : Fin 4, i ≠ j →
      (∀ x ∈ D i, ∀ y ∈ D j, x 0 < y 0) ∨ (∀ x ∈ D i, ∀ y ∈ D j, y 0 < x 0))
    (covered : ∀ B ⊆ A, A.card ≤ 2*B.card →
      ∃ p ∈ B, ∃ W ⊆ D 1, S.card ≤ C*W.card ∧ ∀ x ∈ W, ∃ m b : ℝ,
        p 1 = m*p 0+b ∧ x 1 = m*x 0+b ∧ ∀ i, ∃! y, y ∈ D i ∧ y 1 = m*y 0+b) :
    ∃ T ⊆ A, A.card ≤ 2*T.card ∧ ∃ Q : Finset (Fin 4 → ℝ²),
      S.card*T.card ≤ C*Q.card ∧
      (∀ p ∈ T, S.card ≤ C*(Q.filter (fun q => q 0 = p)).card) ∧
      (∀ q ∈ Q, q 0 ∈ T ∧ ∀ i, q i ∈ S) ∧
      (∀ q ∈ Q, (q 1 0-q 0 0)*(q 2 1-q 0 1)=(q 2 0-q 0 0)*(q 1 1-q 0 1) ∧
        (q 1 0-q 0 0)*(q 3 1-q 0 1)=(q 3 0-q 0 0)*(q 1 1-q 0 1)) ∧
      (∀ q ∈ Q, ∀ r ∈ Q, ∀ i j, i ≠ j → q i = r i → q j = r j → q = r) ∧
      (∀ i j : Fin 4, i ≠ j → (∀ q ∈ Q, ∀ r ∈ Q, q i 0 < r j 0) ∨
        (∀ q ∈ Q, ∀ r ∈ Q, r j 0 < q i 0)) := by
  classical
  let rows := (Fintype.piFinset D).filter fun q =>
    ∃ m b : ℝ, (∀ i, q i 1 = m*q i 0+b) ∧ ∀ i, ∃! y, y ∈ D i ∧ y 1 = m*y 0+b
  have slots {q} (hq : q ∈ rows) := Fintype.mem_piFinset.mp (mem_filter.mp hq).1
  have graphs {q} (hq : q ∈ rows) := (mem_filter.mp hq).2
  let T := A.filter fun p => S.card ≤ C*(rows.filter (fun q => q 0 = p)).card
  have subT : T ⊆ A := filter_subset _ _
  have half : A.card ≤ 2*T.card := by
    by_contra! small
    have size : A.card ≤ 2*(A \ T).card := by rw [card_sdiff_of_subset subT]; omega
    obtain ⟨p,hp,W,inc,big,all⟩ := covered (A \ T) sdiff_subset size
    obtain ⟨ha,out⟩ := mem_sdiff.mp hp
    have bound : W ⊆ (rows.filter (fun q => q 0 = p)).image (fun q => q 1) := by
      intro x hx
      obtain ⟨m,b,pm,xm,unique⟩ := all x hx
      choose q prop using fun i => (unique i).exists
      have root := (unique 0).unique (prop 0) ⟨zero ▸ ha,pm⟩
      have endpt := (unique 1).unique (prop 1) ⟨inc hx,xm⟩
      have hq : q ∈ rows := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => (prop i).1),
        m,b,fun i => (prop i).2,unique⟩
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,root⟩,endpt⟩
    exact out (mem_filter.mpr ⟨ha,big.trans (Nat.mul_le_mul_left _
      ((card_le_card bound).trans card_image_le))⟩)
  let Q := rows.filter fun q => q 0 ∈ T
  have raw {q} (hq : q ∈ Q) : q ∈ rows := (mem_filter.mp hq).1
  have anchored {q} (hq : q ∈ Q) : q 0 ∈ T := (mem_filter.mp hq).2
  have fibers (p) (hp : p ∈ T) : S.card ≤ C*(Q.filter (fun q => q 0 = p)).card := by
    have eq : Q.filter (fun q => q 0 = p) = rows.filter (fun q => q 0 = p) := by
      ext q
      simp only [Q,mem_filter]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1,h.2 ▸ hp⟩,h.2⟩
    rw [eq]
    exact (mem_filter.mp hp).2
  have size : S.card*T.card ≤ C*Q.card := by
    rw [card_eq_sum_card_fiberwise (f := fun q => q 0) (t := T) (fun q hq => anchored hq),mul_sum]
    simpa [mul_comm] using sum_le_sum fibers
  refine ⟨T,subT,half,Q,size,fibers,fun q hq => ⟨anchored hq,fun i => sub i (slots (raw hq) i)⟩,
    ?_,?_,?_⟩
  · intro q hq
    obtain ⟨m,b,eq,_⟩ := graphs (raw hq)
    rw [eq 0,eq 1,eq 2,eq 3]
    constructor <;> ring
  · intro q hq r hr i j ij hi hj
    obtain ⟨m,b,qg,unique⟩ := graphs (raw hq)
    obtain ⟨s,t,rg,_⟩ := graphs (raw hr)
    have ne : q i 0 ≠ q j 0 := by
      rcases bands i j ij with lt | gt
      · exact (lt _ (slots (raw hq) i) _ (slots (raw hq) j)).ne
      · exact (gt _ (slots (raw hq) i) _ (slots (raw hq) j)).ne'
    have both (l : Fin 4) (h : q l = r l) : m*q l 0+b = s*q l 0+t := by
      rw [←qg l,h,rg l]
    obtain ⟨rfl,rfl⟩ := graph_coefficients ne (both i hi) (both j hj)
    exact funext fun l => (unique l).unique ⟨slots (raw hq) l,qg l⟩ ⟨slots (raw hr) l,rg l⟩
  · intro i j ne
    rcases bands i j ne with lt | gt
    · exact Or.inl (fun q hq r hr => lt _ (slots (raw hq) i) _ (slots (raw hr) j))
    · exact Or.inr (fun q hq r hr => gt _ (slots (raw hq) i) _ (slots (raw hr) j))

end

section

/-- The ordered-strip inverse problem is also necessary: reconstruct rows
through at least half the anchors before applying the original inverse theorem. -/
theorem rows_imply_geometry
    (original : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3.H2) : H2 := by
  classical
  intro τ positive k hk
  let C := (2*k^3)*(4*k^3)^(Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ 2))
  have Cp : (0:ℝ) < C := by
    exact_mod_cast (show 0 < C by dsimp [C]; positivity)
  let γ := min (τ/2) (min (1/(C:ℝ)) (τ/(2*(C:ℝ))))
  have gp : 0 < γ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨e,c,hc,L,solve⟩ := original γ gp
  refine ⟨2,e,by decide,c,hc,L,?_⟩
  dsimp only
  intro S A D large h5 dense zero sub bands fans
  obtain ⟨T,subT,half,Q,area,fibers,marked,dets,pairs,ordered⟩ :=
    recover_design S A D C zero sub bands (by
      intro B hBA big
      obtain ⟨P,hPB,ne,_,_,W,hW,_,sizes,all⟩ := fans B hBA big
      obtain ⟨p,hp⟩ := ne
      exact ⟨p,hPB hp,W 0,hW 0,sizes 0,all p hp 0⟩)
  have half' : (A.card:ℝ) ≤ 2*(T.card:ℝ) := by exact_mod_cast half
  have supply : (τ/2)*S.card ≤ (T.card:ℝ) := by linarith only [dense,half']
  have lowerT : γ*(S.card:ℝ) ≤ T.card :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans supply
  have lowerQ : γ*(S.card:ℝ)^2 ≤ Q.card := by
    have total : (T.card:ℝ)*S.card ≤ (C:ℝ)*Q.card := by
      simpa only [mul_comm (T.card:ℝ)] using (show (S.card:ℝ)*T.card ≤ (C:ℝ)*Q.card by exact_mod_cast area)
    have small : γ ≤ τ/(2*(C:ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_right small (sq_nonneg _)).trans ?_
    apply le_of_mul_le_mul_left _ Cp
    calc (C:ℝ)*(τ/(2*C)*(S.card:ℝ)^2) = ((τ/2)*S.card)*S.card := by field_simp
         _ ≤ (T.card:ℝ)*S.card := mul_le_mul_of_nonneg_right supply (by positivity)
         _ ≤ _ := total
  have lowerFiber (p) (hp : p ∈ T) : γ*S.card ≤ (Q.filter (fun q => q 0 = p)).card := by
    have small : γ ≤ 1/(C:ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    refine (mul_le_mul_of_nonneg_right small (by positivity : (0:ℝ) ≤ S.card)).trans ?_
    apply le_of_mul_le_mul_left _ Cp
    rw [←mul_assoc,mul_one_div_cancel Cp.ne',one_mul]
    exact_mod_cast fibers p hp
  obtain ⟨F,nz,deg,cap⟩ := solve S T Q large (subT.trans (zero ▸ sub 0))
    h5 lowerT lowerQ marked lowerFiber dets pairs ordered
  refine ⟨F,nz,deg,cap.trans ?_⟩
  exact_mod_cast card_le_card (filter_subset_filter (fun p : ℝ² => eval (fun i => p i) F = 0) subT)

theorem geometry_iff_rows :
    H2 ↔ OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3.H2 :=
  ⟨main established_interpolation,rows_imply_geometry⟩

end

section

/-- A fan in every half-sized subset packs into disjoint fans covering at
least half the anchors. In particular there are linearly many bounded-size
determining sets. The predicate can retain arbitrary witnesses for each fan. -/
theorem pack_determining_sets {α : Type*} [DecidableEq α]
    (A : Finset α) (r : ℕ) (good : Finset α → Prop)
    (robust : ∀ B ⊆ A, A.card ≤ 2*B.card →
      ∃ P ⊆ B, P.Nonempty ∧ P.card ≤ r ∧ good P) :
    ∃ M : Finset (Finset α), (M : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ P ∈ M, P ⊆ A ∧ P.Nonempty ∧ P.card ≤ r ∧ good P) ∧
      A.card ≤ 2*(M.biUnion id).card ∧ A.card ≤ 2*r*M.card := by
  classical
  let F := A.powerset.filter fun P => P.Nonempty ∧ P.card ≤ r ∧ good P
  let pool : Finset (Finset (Finset α)) := F.powerset.filter fun (M : Finset (Finset α)) => (M : Set (Finset α)).PairwiseDisjoint id
  have empty : ∅ ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
  obtain ⟨M,hM,maximal⟩ := exists_max_image pool Finset.card ⟨∅,empty⟩
  obtain ⟨ms,dis⟩ := mem_filter.mp hM
  have members (P) (hp : P ∈ M) : P ⊆ A ∧ P.Nonempty ∧ P.card ≤ r ∧ good P := by
    obtain ⟨sub,h⟩ := mem_filter.mp (mem_powerset.mp ms hp)
    exact ⟨mem_powerset.mp sub,h⟩
  let U := M.biUnion id
  have subU : U ⊆ A := by
    intro a ha
    obtain ⟨P,hp,inside⟩ := mem_biUnion.mp ha
    exact (members P hp).1 inside
  have cover : A.card ≤ 2*U.card := by
    by_contra! small
    have half : A.card ≤ 2*(A \ U).card := by rw [card_sdiff_of_subset subU]; omega
    obtain ⟨P,inc,ne,size,goodP⟩ := robust (A \ U) sdiff_subset half
    have hf : P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (inc.trans sdiff_subset),ne,size,goodP⟩
    have fresh : P ∉ M := by
      intro hp
      obtain ⟨a,ha⟩ := ne
      exact (mem_sdiff.mp (inc ha)).2 (mem_biUnion.mpr ⟨P,hp,ha⟩)
    have more : insert P M ∈ pool := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hf (mem_powerset.mp ms)),?_⟩
      rw [coe_insert]
      apply dis.insert
      intro Q hQ _
      exact disjoint_left.mpr fun a ha hab => (mem_sdiff.mp (inc ha)).2 (mem_biUnion.mpr ⟨Q,hQ,hab⟩)
    have bigger := maximal (insert P M) more
    rw [card_insert_of_notMem fresh] at bigger
    omega
  refine ⟨M,dis,members,cover,?_⟩
  have upper : U.card ≤ M.card*r := card_biUnion_le.trans (by
    simpa using (sum_le_sum (fun P hp => (members P hp).2.2.1) : (∑ P ∈ M, P.card) ≤ ∑ _P ∈ M, r))
  exact cover.trans ((Nat.mul_le_mul_left 2 upper).trans_eq (by ring))

end

section

/-- All four entries of a common-endpoint array are determined by any two
columns. The other two columns are mutually orthogonal Latin rectangles:
each is injective along every row and column, and their ordered pairs never
repeat on the whole rectangle. -/
theorem transversal_array (D : Fin 4 → Finset ℝ²) (P W : Finset ℝ²) (i : Fin 4)
    (P0 : P ⊆ D 0) (Wi : W ⊆ D i)
    (separate : ∀ j l : Fin 4, j ≠ l → ∀ a ∈ D j, ∀ b ∈ D l, a 0 ≠ b 0)
    (lines : ∀ p ∈ P, ∀ x ∈ W, ∃ m b : ℝ, p 1 = m*p 0+b ∧ x 1 = m*x 0+b ∧
      ∀ l, ∃! y, y ∈ D l ∧ y 1 = m*y 0+b) :
    ∃ (m b : P → W → ℝ) (u : P → W → (l : Fin 4) → D l),
      (∀ p x l, (u p x l).val 1 = m p x*(u p x l).val 0+b p x) ∧
      (∀ p x, (u p x 0).val = p.val ∧ (u p x i).val = x.val) ∧
      (∀ j l, j ≠ l → Function.Injective (fun z : P × W => (u z.1 z.2 j,u z.1 z.2 l))) ∧
      (∀ j, j ≠ 0 → ∀ p, Function.Injective (fun x => u p x j)) ∧
      (∀ l, l ≠ i → ∀ x, Function.Injective (fun p => u p x l)) ∧
      (∀ p, Function.Injective (m p)) ∧ (∀ x, Function.Injective (fun p => m p x)) := by
  classical
  choose m b anchor hits uniq using fun (p : P) (x : W) => lines p.val p.property x.val x.property
  choose v prop using fun (p : P) (x : W) l => (uniq p x l).exists
  let u (p : P) (x : W) (l : Fin 4) : D l := ⟨v p x l,(prop p x l).1⟩
  have endpoints (p : P) (x : W) : (u p x 0).val = p.val ∧ (u p x i).val = x.val :=
    ⟨(uniq p x 0).unique (prop p x 0) ⟨P0 p.property,anchor p x⟩,
     (uniq p x i).unique (prop p x i) ⟨Wi x.property,hits p x⟩⟩
  have cells {p q : P} {x y : W} (slopes : m p x = m q y) (ints : b p x = b q y) :
      p = q ∧ x = y := by
    have agree (l : Fin 4) : (u p x l).val = (u q y l).val := by
      exact (uniq p x l).unique (prop p x l) ⟨(u q y l).property,by
        simpa only [slopes,ints] using (prop q y l).2⟩
    exact ⟨Subtype.ext (((endpoints p x).1.symm.trans (agree 0)).trans (endpoints q y).1),
      Subtype.ext (((endpoints p x).2.symm.trans (agree i)).trans (endpoints q y).2)⟩
  have two (j l : Fin 4) (ne : j ≠ l) :
      Function.Injective (fun z : P × W => (u z.1 z.2 j,u z.1 z.2 l)) := by
    rintro ⟨p,x⟩ ⟨q,y⟩ h
    have one : u p x j = u q y j := congrArg Prod.fst h
    have other : u p x l = u q y l := congrArg Prod.snd h
    have eval_at (e : Fin 4) (eq : u p x e = u q y e) :
        m p x*(u p x e).val 0+b p x = m q y*(u p x e).val 0+b q y := by
      calc _ = (u p x e).val 1 := (prop p x e).2.symm
           _ = (u q y e).val 1 := by rw [eq]
           _ = m q y*(u q y e).val 0+b q y := (prop q y e).2
           _ = _ := by rw [eq]
    obtain ⟨hs,ht⟩ := graph_coefficients
      (separate j l ne _ (u p x j).property _ (u p x l).property) (eval_at j one) (eval_at l other)
    exact Prod.ext (cells hs ht).1 (cells hs ht).2
  refine ⟨m,b,u,fun p x l => (prop p x l).2,endpoints,two,?_,?_,?_,?_⟩
  · intro j hj p x y eq
    have root : u p x 0 = u p y 0 := Subtype.ext ((endpoints p x).1.trans (endpoints p y).1.symm)
    exact congrArg Prod.snd (two j 0 hj (a₁ := (p,x)) (a₂ := (p,y)) (Prod.ext eq root))
  · intro l hl x p q eq
    have endpt : u p x i = u q x i := Subtype.ext ((endpoints p x).2.trans (endpoints q x).2.symm)
    exact congrArg Prod.fst (two l i hl (a₁ := (p,x)) (a₂ := (q,x)) (Prod.ext eq endpt))
  · intro p x y slopes
    have ints : b p x = b p y := by linarith only [slopes ▸ anchor p x,anchor p y]
    exact (cells slopes ints).2
  · intro x p q slopes
    change m p x = m q x at slopes
    have ints : b p x = b q x := by linarith only [slopes ▸ hits p x,hits q x]
    exact (cells slopes ints).1

end

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R3_H2_R1
