import OMAStatements.S_oeis_a349295

/-!
# A limiting probability for integer tetrahedron edges

Choose six lengths independently and uniformly from 1 through n in the
catalog edge order. The probability that they form a nondegenerate
tetrahedron converges to a real constant c. The absolute error at resolution
n is at most 6/n. This conclusion is independent of the monotonicity
question. With five lengths fixed, feasible sixth lengths form an interval,
by positivity of the doubled Gram matrix and interpolation in squared edge
lengths. A one-dimensional interval count bounds the change in each of six
coordinates on nested grids. A common refinement then compares any two grids.

The probabilities at distinct coprime resolutions of at least two cannot
be equal. It suffices to prove weak upper bounds on the newly admitted
six-tuples. The two hypotheses cover the finite comparison window and the
infinite tail. The doubled Gram characterization, Sylvester test, and exact
counts through four are adapted from @perturbedmuffin's reduction #141357.
-/

/-! The three Gram lemmas below are from @perturbedmuffin, PR #141357. -/
namespace TetrahedronGrid
open Matrix
open scoped Matrix InnerProductSpace MatrixOrder

private theorem affineIndependent_iff_differences (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    AffineIndependent ℝ v ↔ LinearIndependent ℝ (fun i : Fin 3 ↦ v i.succ - v 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
  symm
  refine linearIndependent_equiv' (finSuccAboveEquiv (0 : Fin 4)) ?_
  funext i
  simp [finSuccAboveEquiv_apply]

private theorem distanceGram_posDef_iff (d : Fin 4 → Fin 4 → ℝ)
    (hdiag : ∀ i, d i i = 0) (hsymm : ∀ i j, d i j = d j i)
    (hnonneg : ∀ i j, 0 ≤ d i j) :
    (let G : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j ↦ (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2
     G.PosDef) ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ v ∧ ∀ i j, dist (v i) (v j) = d i j := by
  classical
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j ↦ (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2
  change G.PosDef ↔ _
  constructor
  · intro h
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
    let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ WithLp.toLp 2 (fun i ↦ B i j)
    have hgram : Matrix.gram ℝ w = G := by
      rw [hB]
      ext i j
      simp only [w, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, Matrix.star_eq_conjTranspose,
        Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, star_trivial]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hw : LinearIndependent ℝ w :=
      Matrix.linearIndependent_of_posDef_gram (hgram.symm ▸ h)
    let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := Fin.cons 0 w
    have hv0 : v 0 = 0 := rfl
    have hvs (i : Fin 3) : v i.succ = w i := rfl
    refine ⟨v, (affineIndependent_iff_differences v).2 ?_, ?_⟩
    · simpa only [hv0, hvs, sub_zero] using hw
    have hinner (i j : Fin 3) :
        ⟪w i, w j⟫_ℝ = (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2 :=
      congr_fun (congr_fun hgram i) j
    have hnorm (i : Fin 3) : ‖w i‖ ^ 2 = d 0 i.succ ^ 2 := by
      have hself := hinner i i
      rw [real_inner_self_eq_norm_sq, hdiag, zero_pow (by decide : 2 ≠ 0), sub_zero] at hself
      linarith
    intro i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [hdiag]
    · rw [hv0, hvs, dist_zero_left]
      exact (sq_eq_sq₀ (norm_nonneg _) (hnonneg _ _)).1 (hnorm j)
    · rw [hvs, hv0, dist_zero_right, hsymm i.succ 0]
      exact (sq_eq_sq₀ (norm_nonneg _) (hnonneg _ _)).1 (hnorm i)
    · rw [hvs, hvs, dist_eq_norm]
      apply (sq_eq_sq₀ (norm_nonneg _) (hnonneg _ _)).1
      rw [norm_sub_sq_real, hnorm, hnorm, hinner]
      ring
  · rintro ⟨v, hv, hd⟩
    let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ v i.succ - v 0
    have hw : LinearIndependent ℝ w := (affineIndependent_iff_differences v).1 hv
    have hgram : Matrix.gram ℝ w = G := by
      ext i j
      have hnorm (k : Fin 3) : ‖w k‖ = d 0 k.succ := by
        change ‖v k.succ - v 0‖ = d 0 k.succ
        rw [← dist_eq_norm, dist_comm, hd]
      have hdiff : ‖w i - w j‖ = d i.succ j.succ := by
        change ‖v i.succ - v 0 - (v j.succ - v 0)‖ = d i.succ j.succ
        rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hd]
      have h := norm_sub_sq_real (w i) (w j)
      rw [hnorm, hnorm, hdiff] at h
      simp only [Matrix.gram_apply, G]
      linarith
    rw [← hgram]
    exact Matrix.posDef_gram_of_linearIndependent hw

theorem edge_criterion (l : Fin 6 → ℝ) (hl : ∀ k, 0 ≤ l k) :
    (!![2 * l 0 ^ 2, l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2;
        l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, 2 * l 1 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2;
        l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2, 2 * l 5 ^ 2] :
      Matrix (Fin 3) (Fin 3) ℝ).PosDef ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ v ∧
        dist (v 0) (v 1) = l 0 ∧ dist (v 0) (v 2) = l 1 ∧ dist (v 1) (v 2) = l 2 ∧
        dist (v 2) (v 3) = l 3 ∧ dist (v 1) (v 3) = l 4 ∧ dist (v 0) (v 3) = l 5 := by
  let d : Fin 4 → Fin 4 → ℝ :=
    ![![0, l 0, l 1, l 5], ![l 0, 0, l 2, l 4], ![l 1, l 2, 0, l 3], ![l 5, l 4, l 3, 0]]
  have hdiag : ∀ i, d i i = 0 := by
    intro i
    fin_cases i <;> rfl
  have hsymm : ∀ i j, d i j = d j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hnonneg : ∀ i j, 0 ≤ d i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [d, hl]
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j ↦ (d 0 i.succ ^ 2 + d 0 j.succ ^ 2 - d i.succ j.succ ^ 2) / 2
  have hG : (2 : ℝ) • G =
      !![2 * l 0 ^ 2, l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2;
        l 0 ^ 2 + l 1 ^ 2 - l 2 ^ 2, 2 * l 1 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2;
        l 0 ^ 2 + l 5 ^ 2 - l 4 ^ 2, l 1 ^ 2 + l 5 ^ 2 - l 3 ^ 2, 2 * l 5 ^ 2] := by
    ext i j
    change (2 : ℝ) * G i j = _
    fin_cases i <;> fin_cases j <;> norm_num [G, d] <;> ring
  have hscale : ((2 : ℝ) • G).PosDef ↔ G.PosDef := by
    constructor
    · intro h
      have h' := h.smul (show 0 < (2 : ℝ)⁻¹ by norm_num)
      simpa [smul_smul] using h'
    · intro h
      exact h.smul (by norm_num)
  have hdist : G.PosDef ↔
      ∃ v : Fin 4 → EuclideanSpace ℝ (Fin 3),
        AffineIndependent ℝ v ∧ ∀ i j, dist (v i) (v j) = d i j :=
    distanceGram_posDef_iff d hdiag hsymm hnonneg
  rw [← hG, hscale, hdist]
  constructor
  · rintro ⟨v, hv, hd⟩
    exact ⟨v, hv, hd 0 1, hd 0 2, hd 1 2, hd 2 3, hd 1 3, hd 0 3⟩
  · rintro ⟨v, hv, h01, h02, h12, h23, h13, h03⟩
    refine ⟨v, hv, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      first | assumption | (rw [dist_comm]; assumption) | simp [hdiag]


end TetrahedronGrid

namespace TetrahedronGrid
open Matrix

/-- Scaling all lengths preserves positive definiteness of a Gram test
that is linear in their squares. -/
theorem gram_scale {d r : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (x : Fin d → ℕ) {k : ℕ} (kp : 0 < k) :
    (L (fun j => ((x j*k : ℕ):ℝ)^2)).PosDef ↔ (L (fun j => (x j:ℝ)^2)).PosDef := by
  have sk : 0 < (k:ℝ)^2 := by positivity
  have e : (fun j => ((x j*k : ℕ):ℝ)^2) = ((k:ℝ)^2) • (fun j => (x j:ℝ)^2) := by
    funext j; simp [mul_pow,mul_comm]
  rw [e,map_smul]
  constructor
  · intro h
    have inv := h.smul (inv_pos.mpr sk)
    simpa [smul_smul,sk.ne'] using inv
  · exact fun h => h.smul sk

/-- On each coordinate line, feasible positive lengths form an interval.
The interpolation parameter is chosen in squared length. -/
theorem gram_between {d r : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (v : Fin d → ℕ) (i : Fin d) {l x u : ℕ} (lx : l ≤ x) (xu : x ≤ u)
    (left : (L (fun j => ((Function.update v i l j : ℕ):ℝ)^2)).PosDef)
    (right : (L (fun j => ((Function.update v i u j : ℕ):ℝ)^2)).PosDef) :
    (L (fun j => ((Function.update v i x j : ℕ):ℝ)^2)).PosDef := by
  rcases lx.eq_or_lt with h|ll
  · simpa [←h] using left
  rcases xu.eq_or_lt with h|uu
  · simpa [h] using right
  have a : (l:ℝ)^2 < (x:ℝ)^2 := by exact_mod_cast Nat.pow_lt_pow_left ll (by decide : 2≠0)
  have b : (x:ℝ)^2 < (u:ℝ)^2 := by exact_mod_cast Nat.pow_lt_pow_left uu (by decide : 2≠0)
  let D := (u:ℝ)^2-(l:ℝ)^2
  let t := ((x:ℝ)^2-(l:ℝ)^2)/D
  have dp : 0<D := sub_pos.mpr (a.trans b)
  have tp : 0<t := div_pos (sub_pos.mpr a) dp
  have tp' : t<1 := (div_lt_one dp).mpr (by dsimp [D]; linarith)
  have mix : (fun j => ((Function.update v i x j : ℕ):ℝ)^2) =
      (1-t) • (fun j => ((Function.update v i l j : ℕ):ℝ)^2) +
      t • (fun j => ((Function.update v i u j : ℕ):ℝ)^2) := by
    ext j
    by_cases ji : j=i
    · subst j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.update_self]
      dsimp [t,D]
      field_simp [show (u:ℝ)^2-(l:ℝ)^2 ≠ 0 from dp.ne']
      <;> ring
    · simp only [Function.update_of_ne ji,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
  rw [mix,map_add,map_smul,map_smul]
  exact (left.smul (sub_pos.mpr tp')).add (right.smul tp)

end TetrahedronGrid

namespace TetrahedronGrid
open Finset

/-- On a line of finely spaced indices, replacing each block by its right
endpoint changes the count in an interval by fewer than one block. -/
theorem interval_mesh {n k : ℕ} (_nk : 0 < n) (kk : 0 < k) (s : Finset ℕ)
    (bounds : s ⊆ Icc 1 (n*k))
    (between : ∀ a ∈ s, ∀ b ∈ s, ∀ i, a ≤ i → i ≤ b → i ∈ s) :
    let c := ((Icc 1 n).filter fun i => i*k ∈ s).card
    s.card ≤ k*c+k ∧ k*c ≤ s.card+k := by
  classical
  by_cases nonempty : s.Nonempty
  · let l := s.min' nonempty
    let u := s.max' nonempty
    have hl : l ∈ s := s.min'_mem _
    have hu : u ∈ s := s.max'_mem _
    have lpos := (mem_Icc.mp (bounds hl)).1
    have ub := (mem_Icc.mp (bounds hu)).2
    have lu : l ≤ u := s.min'_le _ hu
    have val (i : ℕ) : i ∈ s ↔ l ≤ i ∧ i ≤ u :=
      ⟨fun hi => ⟨s.min'_le _ hi,s.le_max' _ hi⟩,fun hi => between l hl u hu i hi.1 hi.2⟩
    have sf : s=Icc l u := by ext i; rw [val,mem_Icc]
    have coarse : (Icc 1 n).filter (fun i => i*k ∈ s) = Ioc ((l-1)/k) (u/k) := by
      ext i
      rw [mem_filter,mem_Icc,mem_Ioc,val,Nat.div_lt_iff_lt_mul kk,Nat.le_div_iff_mul_le kk]
      constructor
      · rintro ⟨_,a,b⟩; exact ⟨by omega,b⟩
      · rintro ⟨a,b⟩
        have ip : 0 < i := by cases i with
          | zero => simp at a
          | succ _ => omega
        have small : i ≤ n := (Nat.mul_le_mul_right_iff kk).mp (b.trans ub)
        exact ⟨⟨ip,small⟩,by omega,b⟩
    dsimp only
    rw [coarse,Nat.card_Ioc,sf,Nat.card_Icc]
    have divle := Nat.div_le_div_right (c:=k) (show l-1 ≤ u by omega)
    have ulo := Nat.mod_add_div u k
    have llo := Nat.mod_add_div (l-1) k
    have um := Nat.mod_lt u kk
    have lm := Nat.mod_lt (l-1) kk
    have sub : k*(u/k - (l-1)/k) = k*(u/k) - k*((l-1)/k) := Nat.mul_sub _ _ _
    have ml := Nat.mul_le_mul_left k divle
    rw [sub]
    omega
  · have e := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp [e]

end TetrahedronGrid

namespace TetrahedronGrid
open Finset

/-- Fin-indexed indicator sums agree with counts at the right endpoints 1 through n. -/
theorem endpoint_count (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i : Fin n, if P (i.val+1) then (1:ℕ) else 0) = ((Icc 1 n).filter P).card := by
  classical
  let e : Fin n ≃ ↥(Icc 1 n) := {
    toFun := fun i => ⟨i.val+1,mem_Icc.mpr ⟨by omega,by have := i.isLt; omega⟩⟩
    invFun := fun i => ⟨i.val-1,by have := mem_Icc.mp i.property; omega⟩
    left_inv := by intro i; ext; simp
    right_inv := by intro i; ext; dsimp; have := mem_Icc.mp i.property; omega }
  calc
    _ = ∑ i : ↥(Icc 1 n), if P i.val then 1 else 0 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ i ∈ Icc 1 n, (if P i then 1 else 0) := (Icc 1 n).sum_coe_sort (fun i : ℕ => if P i then 1 else 0)
    _ = _ := by simp [Finset.sum_boole]

/-- The one-coordinate discrepancy for rounding a uniform fine grid up to
the next coarse endpoint is at most one coarse cell. -/
theorem endpoint_discrepancy {n k : ℕ} (np : 0<n) (kp : 0<k) (P : ℕ → Prop) [DecidablePred P]
    (slice : ∀ l u x : ℕ, 1≤l → l≤x → x≤u → u≤n*k → P l → P u → P x) :
    let fine := ∑ i : Fin (n*k), if P (i.val+1) then (1:ℕ) else 0
    let coarse := ∑ i : Fin (n*k), if P ((i.val/k+1)*k) then (1:ℕ) else 0
    fine ≤ coarse+k ∧ coarse ≤ fine+k := by
  classical
  let s := (Icc 1 (n*k)).filter P
  have bound : s ⊆ Icc 1 (n*k) := Finset.filter_subset _ _
  have btwn : ∀ l ∈ s, ∀ u ∈ s, ∀ x, l ≤ x → x ≤ u → x ∈ s := by
    intro l hl u hu x lx xu
    have a := mem_Icc.mp (bound hl)
    have b := mem_Icc.mp (bound hu)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a.1.trans lx,xu.trans b.2⟩,
      slice l u x a.1 lx xu b.2 (mem_filter.mp hl).2 (mem_filter.mp hu).2⟩
  have same : ((Icc 1 n).filter fun i => i*k∈s) = ((Icc 1 n).filter fun i => P (i*k)) := by
    ext i
    simp only [mem_filter,s,mem_Icc]
    constructor
    · rintro ⟨hi,_,h⟩; exact ⟨hi,h⟩
    · rintro ⟨hi,h⟩
      exact ⟨hi,⟨Nat.mul_pos hi.1 kp,Nat.mul_le_mul_right _ hi.2⟩,h⟩
  have counts := interval_mesh np kp s bound btwn
  dsimp only at counts ⊢
  rw [same] at counts
  have rounded : (∑ i : Fin (n*k), if P ((i.val/k+1)*k) then (1:ℕ) else 0) =
      k*((Icc 1 n).filter fun i => P (i*k)).card := by
    calc
      _ = ∑ t : Fin n × Fin k, if P ((t.1.val+1)*k) then 1 else 0 := by
        apply Fintype.sum_equiv finProdFinEquiv.symm
        intro i; rfl
      _ = k * (∑ i : Fin n, if P ((i.val+1)*k) then 1 else 0) := by
        rw [Fintype.sum_prod_type,Finset.mul_sum]
        simp [Nat.mul_comm]
      _ = _ := by rw [endpoint_count n (fun i => P (i*k))]
  rw [rounded,endpoint_count]
  exact counts

end TetrahedronGrid

namespace TetrahedronGrid
open Finset

/-- Sum a one-coordinate estimate over the other five grid coordinates. -/
theorem sum_coordinate {M k : ℕ} (i : Fin 6) (F G : (Fin 6 → Fin M) → ℕ)
    (bound : ∀ t : ({j : Fin 6 // j ≠ i} → Fin M),
      (∑ z : Fin M, F ((Equiv.funSplitAt i (Fin M)).symm (z,t))) ≤
      (∑ z : Fin M, G ((Equiv.funSplitAt i (Fin M)).symm (z,t))) + k) :
    (∑ z, F z) ≤ (∑ z, G z) + M^5*k := by
  classical
  let e := Equiv.funSplitAt i (Fin M)
  have split (H : (Fin 6 → Fin M) → ℕ) :
      (∑ z, H z) = ∑ t : ({j : Fin 6 // j ≠ i} → Fin M), ∑ z : Fin M, H (e.symm (z,t)) := by
    calc _ = ∑ w : Fin M × ({j : Fin 6 // j ≠ i} → Fin M), H (e.symm w) :=
            Fintype.sum_equiv e _ _ (by simp)
         _ = _ := Fintype.sum_prod_type_right _
  have card : Fintype.card {j : Fin 6 // j ≠ i} = 5 := by
    simpa using (Fintype.card_congr (finSuccAboveEquiv i)).symm
  rw [split F,split G]
  calc
    _ ≤ ∑ t : ({j : Fin 6 // j ≠ i} → Fin M), ((∑ z : Fin M, G (e.symm (z,t))) + k) :=
      Finset.sum_le_sum (fun t _ => bound t)
    _ = _ := by simp [Finset.sum_add_distrib,card]

/-- Rounding any single coordinate changes the six-dimensional count
by at most one layer of coarse cells. -/
theorem grid_step {n k : ℕ} (np : 0<n) (kp : 0<k) (P : (Fin 6 → ℕ) → Prop) [DecidablePred P]
    (btwn : ∀ (v : Fin 6 → ℕ) (i : Fin 6) (l u x : ℕ), l ≤ x → x ≤ u →
      P (Function.update v i l) → P (Function.update v i u) → P (Function.update v i x))
    (i : Fin 6) :
    let T := fun (a : ℕ) (z : Fin 6 → Fin (n*k)) (j : Fin 6) =>
      if j.val < a then ((z j).val / k+1)*k else (z j).val+1
    let C := fun a : ℕ => ∑ z : Fin 6 → Fin (n*k), if P (T a z) then (1:ℕ) else 0
    C i.val ≤ C (i.val+1) + (n*k)^5*k ∧ C (i.val+1) ≤ C i.val + (n*k)^5*k := by
  classical
  let M := n*k
  let T := fun (a : ℕ) (z : Fin 6 → Fin M) (j : Fin 6) =>
      if j.val < a then ((z j).val/k+1)*k else (z j).val+1
  let H := fun (a : ℕ) (z : Fin 6 → Fin M) => if P (T a z) then (1:ℕ) else 0
  change (∑ z, H i.val z) ≤ (∑ z, H (i.val+1) z) + M^5*k ∧
    (∑ z, H (i.val+1) z) ≤ (∑ z, H i.val z) + M^5*k
  have fiber (t : {j : Fin 6 // j≠i} → Fin M) :
      let u := fun z : Fin M => (Equiv.funSplitAt i (Fin M)).symm (z,t)
      (∑ z, H i.val (u z)) ≤ (∑ z, H (i.val+1) (u z)) + k ∧
      (∑ z, H (i.val+1) (u z)) ≤ (∑ z, H i.val (u z)) + k := by
    let u := fun z : Fin M => (Equiv.funSplitAt i (Fin M)).symm (z,t)
    let v : Fin 6 → ℕ := fun j => if h : j=i then 0 else
      if j.val < i.val then ((t ⟨j,h⟩).val/k+1)*k else (t ⟨j,h⟩).val+1
    have eq0 (z : Fin M) : T i.val (u z) = Function.update v i (z.val+1) := by
      funext j
      by_cases e : j=i
      · subst j; simp [T,u,Equiv.funSplitAt_symm_apply]
      · simp [T,u,v,Equiv.funSplitAt_symm_apply,e]
    have eq1 (z : Fin M) : T (i.val+1) (u z) = Function.update v i ((z.val/k+1)*k) := by
      funext j
      by_cases e : j=i
      · subst j; simp [T,u,Equiv.funSplitAt_symm_apply]
      · have ne : j.val≠i.val := fun eq => e (Fin.ext eq)
        have lt : (j.val < i.val+1) ↔ j.val < i.val := by omega
        simp [T,u,v,Equiv.funSplitAt_symm_apply,e,lt]
    change (∑ z, H i.val (u z)) ≤ (∑ z, H (i.val+1) (u z))+k ∧
      (∑ z, H (i.val+1) (u z)) ≤ (∑ z, H i.val (u z))+k
    simpa only [H,eq0,eq1] using endpoint_discrepancy np kp (fun x => P (Function.update v i x))
      (fun l u x _ lx xu _ => btwn v i l u x lx xu)
  exact ⟨sum_coordinate i _ _ (fun t => (fiber t).1),sum_coordinate i _ _ (fun t => (fiber t).2)⟩

end TetrahedronGrid

namespace TetrahedronGrid
open Finset

/-- Repeatedly substituting the coarse endpoint in every coordinate yields
exactly k^6 copies of the coarse grid. -/
theorem all_rounded {n k : ℕ} (P : (Fin 6 → ℕ) → Prop) [DecidablePred P]
    (scale : ∀ v : Fin 6 → ℕ, P (fun j => v j*k) ↔ P v) :
    (∑ z : Fin 6 → Fin (n*k), if P (fun j => ((z j).val/k+1)*k) then (1:ℕ) else 0) =
      k^6*(∑ f : Fin 6 → Fin n, if P (fun j => (f j).val+1) then 1 else 0) := by
  classical
  let e : (Fin 6 → Fin (n*k)) ≃ (Fin 6 → Fin n) × (Fin 6 → Fin k) :=
    (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv.symm).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  calc
    _ = ∑ t : (Fin 6 → Fin n) × (Fin 6 → Fin k), if P (fun j => (t.1 j).val+1) then 1 else 0 := by
      apply Fintype.sum_equiv e
      intro z
      change (if P (fun j => ((z j).val/k+1)*k) then (1:ℕ) else 0) =
        (if P (fun j => (z j).val/k+1) then 1 else 0)
      simp only [scale (fun j => (z j).val/k+1)]
    _ = _ := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hit : P (fun j => (f j).val+1) <;> simp [hit]

theorem product_grid_estimate {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (P : (Fin 6 → ℕ) → Prop) [DecidablePred P]
    (btwn : ∀ (v : Fin 6 → ℕ) (i : Fin 6) (l u x : ℕ), l ≤ x → x ≤ u →
      P (Function.update v i l) → P (Function.update v i u) → P (Function.update v i x))
    (scale : ∀ v : Fin 6 → ℕ, P (fun j => v j*k) ↔ P v) :
    let count := fun m : ℕ => ∑ z : Fin 6 → Fin m, if P (fun j => (z j).val+1) then (1:ℕ) else 0
    count (n*k) ≤ k^6*count n + 6*((n*k)^5*k) ∧ k^6*count n ≤ count (n*k)+6*((n*k)^5*k) := by
  classical
  let A := fun d : ℕ => ∑ z : Fin 6 → Fin (n*k),
      if P (fun j : Fin 6 => if j.val<d then ((z j).val/k+1)*k else (z j).val+1) then (1:ℕ) else 0
  let B := (n*k)^5*k
  have step (d : ℕ) (hd : d<6) : A d ≤ A (d+1)+B ∧ A (d+1)≤A d+B :=
    grid_step hn hk P btwn ⟨d,hd⟩
  have iter (d : ℕ) (hd : d≤6) : A 0 ≤ A d + d*B ∧ A d ≤ A 0 + d*B := by
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨c,e⟩ := step d (by omega)
      rw [Nat.succ_mul]; omega
  obtain ⟨a,b⟩ := iter 6 (by decide)
  have six (j : Fin 6) : j.val<6 := j.isLt
  simp only [A,six,if_true,Nat.not_lt_zero,if_false] at a b
  rw [all_rounded P scale] at a b
  exact ⟨a,b⟩

end TetrahedronGrid

namespace TetrahedronGrid
open Filter Topology

/-- A six-dimensional mesh estimate gives a limiting probability and an
explicit bound at every resolution, by comparing grids at a common multiple. -/
theorem limit_of_mesh (C : ℕ → ℕ)
    (bounds : ∀ n k : ℕ, 0 < n → 0 < k →
      C (n*k) ≤ k^6*C n + 6*((n*k)^5*k) ∧ k^6*C n ≤ C (n*k)+6*((n*k)^5*k)) :
    let p := fun n : ℕ => (C n : ℝ)/(n:ℝ)^6
    ∃ c : ℝ, Tendsto p atTop (𝓝 c) ∧ ∀ n : ℕ, 0 < n → |p n - c| ≤ 6/(n:ℝ) := by
  let p := fun n : ℕ => (C n : ℝ)/(n:ℝ)^6
  change ∃ c : ℝ, Tendsto p atTop (𝓝 c) ∧ _
  have mesh (n k : ℕ) (hn : 0 < n) (hk : 0 < k) : |p (n*k)-p n| ≤ 6/(n:ℝ) := by
    obtain ⟨a,b⟩ := bounds n k hn hk
    have nr : 0 < (n:ℝ) := by exact_mod_cast hn
    have kr : 0 < (k:ℝ) := by exact_mod_cast hk
    have ar : (C (n*k):ℝ) ≤ (k:ℝ)^6*(C n:ℝ)+6*(((n*k:ℕ):ℝ)^5*k) := by exact_mod_cast a
    have br : (k:ℝ)^6*(C n:ℝ) ≤ (C (n*k):ℝ)+6*(((n*k:ℕ):ℝ)^5*k) := by exact_mod_cast b
    have eq : p (n*k)-p n = ((C (n*k):ℝ) - (k:ℝ)^6*(C n:ℝ))/((n:ℝ)*(k:ℝ))^6 := by
      dsimp [p]
      push_cast
      field_simp
      <;> ring
    rw [eq,abs_div,abs_of_pos (pow_pos (mul_pos nr kr) 6),div_le_iff₀ (pow_pos (mul_pos nr kr) 6)]
    have simplify : 6/(n:ℝ)*((n:ℝ)*(k:ℝ))^6 = 6*((n:ℝ)*(k:ℝ))^5*k := by field_simp <;> ring
    rw [simplify,abs_le]
    push_cast at ar br
    constructor <;> linarith only [ar,br]
  have pair (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : dist (p n) (p m) ≤ 6/(n:ℝ)+6/(m:ℝ) := by
    calc dist (p n) (p m) ≤ dist (p n) (p (n*m)) + dist (p (n*m)) (p m) := dist_triangle _ _ _
         _ ≤ _ := by
           rw [dist_comm (p n), Real.dist_eq, Real.dist_eq]
           exact add_le_add (mesh n m hn hm) (Nat.mul_comm m n ▸ mesh m n hm hn)
  have cauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (12/ε)
    refine ⟨N+1,?_⟩
    intro m hm n hn
    have m0 : 0 < m := by omega
    have n0 : 0 < n := by omega
    have m1 : 12/ε < (m:ℝ) := hN.trans_le (by exact_mod_cast (show N ≤ m by omega))
    have n1 : 12/ε < (n:ℝ) := hN.trans_le (by exact_mod_cast (show N ≤ n by omega))
    have small (i : ℕ) (pos : 0 < i) (r : 12/ε < (i:ℝ)) : 6/(i:ℝ) < ε/2 := by
      apply (div_lt_iff₀ (by exact_mod_cast pos : (0:ℝ) < i)).mpr
      have := (div_lt_iff₀ he).mp r
      nlinarith
    exact (pair m n m0 n0).trans_lt (by linarith only [small m m0 m1,small n n0 n1])
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨c,hc,?_⟩
  intro n hn
  have mult : Tendsto (fun k : ℕ => n*k) atTop atTop := tendsto_id.const_mul_atTop' hn
  have limit := ((hc.comp mult).sub (tendsto_const_nhds (x:=p n))).abs
  rw [abs_sub_comm]
  exact le_of_tendsto limit (Filter.eventually_atTop.mpr ⟨1,fun k hk => mesh n k hn hk⟩)

end TetrahedronGrid

namespace TetrahedronGrid
open Matrix Finset Filter Topology OMA.S_oeis_a349295

/-- The catalog count admits a homogeneous test with interval fibers,
including all six possible choices of the varying edge. -/
theorem geometric_count :
    ∃ P : (Fin 6 → ℕ) → Prop,
    (∀ (n : ℕ) (z : Fin 6 → Fin n), P (fun j => (z j).val+1) ↔ IsRealizable z) ∧
    (∀ (k : ℕ), 0 < k → ∀ v : Fin 6 → ℕ, P (fun j => v j*k) ↔ P v) ∧
    (∀ (v : Fin 6 → ℕ) (i : Fin 6) (l u x : ℕ), l ≤ x → x ≤ u →
       P (Function.update v i l) → P (Function.update v i u) → P (Function.update v i x)) := by
  let G : (Fin 6 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ := {
    toFun := fun v => !![2*v 0, v 0+v 1-v 2, v 0+v 5-v 4;
      v 0+v 1-v 2, 2*v 1, v 1+v 5-v 3; v 0+v 5-v 4, v 1+v 5-v 3, 2*v 5]
    map_add' := by intro a b; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    map_smul' := by intro t v; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring }
  refine ⟨fun v => (G (fun j => (v j:ℝ)^2)).PosDef,?_,fun k hk v => gram_scale G v hk,?_⟩
  · intro n z
    simpa only [G,LinearMap.coe_mk,AddHom.coe_mk,IsRealizable,Nat.cast_add,Nat.cast_one] using
      edge_criterion (fun j => ((z j).val+1 : ℕ)) (by intro j; positivity)
  · intro v i l u x lx xu
    exact gram_between G v i lx xu

theorem tetrahedron_limit :
    ∃ c : ℝ, Tendsto proportion atTop (𝓝 c) ∧ ∀ n : ℕ, 0 < n → |proportion n-c| ≤ 6/(n:ℝ) := by
  classical
  obtain ⟨P,actual,same,between⟩ := geometric_count
  let C := fun n : ℕ => ∑ z : Fin 6 → Fin n, if P (fun j => (z j).val+1) then (1:ℕ) else 0
  have eqp (n : ℕ) : (C n:ℝ)/(n:ℝ)^6 = proportion n := by
    have eqc : C n = Nat.card {z : Fin 6 → Fin n // IsRealizable z} := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      dsimp only [C]
      simp [actual,Finset.sum_boole]
    rw [eqc]
    rfl
  obtain ⟨c,converges,rate⟩ := limit_of_mesh C (fun n k hn hk =>
    product_grid_estimate hn hk P between (same k hk))
  simp only [eqp] at converges rate
  exact ⟨c,converges,rate⟩

end TetrahedronGrid

/-! Reuses @perturbedmuffin’s arithmetic criterion and certified counts through four, PR #141357. -/
namespace TetrahedronGrid
open Matrix OMA.S_oeis_a349295
open scoped Matrix InnerProductSpace MatrixOrder

private theorem sylvester_three (a b c u v w : ℝ) :
    (!![a, u, v; u, b, w; v, w, c] : Matrix (Fin 3) (Fin 3) ℝ).PosDef ↔
      0 < a ∧ 0 < a * b - u ^ 2 ∧
        0 < a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a, u, v; u, b, w; v, w, c]
  change M.PosDef ↔ _
  have hq (x : Fin 3 → ℝ) :
      star x ⬝ᵥ (M *ᵥ x) =
        a * (x 0)^2 + b * (x 1)^2 + c * (x 2)^2 +
          2 * u * x 0 * x 1 + 2 * v * x 0 * x 2 + 2 * w * x 1 * x 2 := by
    simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  constructor
  · intro hm
    have ha : 0 < a := by
      have hp := hm.dotProduct_mulVec_pos (x := ![1, 0, 0]) (by
        intro he
        have := congrFun he 0
        norm_num at this)
      rw [hq] at hp
      simpa using hp
    have hb : 0 < a * b - u ^ 2 := by
      have hp := hm.dotProduct_mulVec_pos (x := ![-u / a, 1, 0]) (by
        intro he
        have := congrFun he 1
        norm_num at this)
      rw [hq] at hp
      change 0 < a * (-u / a)^2 + b * (1 : ℝ)^2 + c * (0 : ℝ)^2 +
        2*u*(-u/a)*1 + 2*v*(-u/a)*0 + 2*w*1*0 at hp
      have he : (a * (-u / a)^2 + b * (1 : ℝ)^2 + c * (0 : ℝ)^2 +
          2*u*(-u/a)*1 + 2*v*(-u/a)*0 + 2*w*1*0) = (a * b - u^2) / a := by
        field_simp
        ring
      rw [he] at hp
      exact (div_pos_iff_of_pos_right ha).mp hp
    have hc := hm.det_pos
    change 0 < M.det at hc
    rw [Matrix.det_fin_three] at hc
    simp [M] at hc
    exact ⟨ha, hb, by linear_combination hc⟩
  · rintro ⟨ha, hb, hc⟩
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · change Mᴴ = M
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M]
    · intro x hx
      rw [hq]
      let l₁ := x 0 + u / a * x 1 + v / a * x 2
      let l₂ := x 1 + (a * w - u * v) / (a * b - u ^ 2) * x 2
      let d := a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2
      let e := a * b - u ^ 2
      have he : 0 < e := hb
      have hd : 0 < d := hc
      have hr : a * (x 0)^2 + b * (x 1)^2 + c * (x 2)^2 +
          2 * u * x 0 * x 1 + 2 * v * x 0 * x 2 + 2 * w * x 1 * x 2 =
          a * l₁^2 + (e/a) * l₂^2 + (d/e) * (x 2)^2 := by
        dsimp [l₁, l₂, d, e]
        field_simp [ha.ne', hb.ne']
        ring
      rw [hr]
      have h₁ : 0 ≤ a * l₁^2 := by positivity
      have h₂ : 0 ≤ (e/a) * l₂^2 := by positivity
      have h₃ : 0 ≤ (d/e) * (x 2)^2 := by positivity
      by_cases hz : x 2 = 0
      · by_cases hy : x 1 = 0
        · have hx' : x 0 ≠ 0 := by
            intro h
            apply hx
            ext i
            fin_cases i <;> assumption
          have hpos : 0 < a * l₁^2 := by
            simpa [l₁, hz, hy] using mul_pos ha (sq_pos_of_ne_zero hx')
          linarith
        · have hpos : 0 < (e/a) * l₂^2 := by
            simpa [l₂, hz] using mul_pos (div_pos he ha) (sq_pos_of_ne_zero hy)
          linarith
      · have hpos := mul_pos (div_pos hd he) (sq_pos_of_ne_zero hz)
        linarith

theorem arithmeticCriterion {n : ℕ} (length : Fin 6 → Fin n) :
    IsRealizable length ↔
      let a : ℤ := (length 0).val + 1
      let b : ℤ := (length 1).val + 1
      let c : ℤ := (length 2).val + 1
      let d : ℤ := (length 3).val + 1
      let e : ℤ := (length 4).val + 1
      let f : ℤ := (length 5).val + 1
      let r := 2 * a ^ 2
      let s := 2 * b ^ 2
      let t := 2 * f ^ 2
      let u := a ^ 2 + b ^ 2 - c ^ 2
      let v := a ^ 2 + f ^ 2 - e ^ 2
      let w := b ^ 2 + f ^ 2 - d ^ 2
      0 < r * s - u ^ 2 ∧
        0 < r * s * t + 2 * u * v * w - r * w ^ 2 - s * v ^ 2 - t * u ^ 2 := by
  unfold IsRealizable
  rw [← edge_criterion (fun i ↦ ((length i).val : ℝ) + 1) (by intro i; positivity)]
  rw [sylvester_three]
  dsimp only
  constructor
  · rintro ⟨_, hminor, hdet⟩
    exact ⟨by exact_mod_cast hminor, by exact_mod_cast hdet⟩
  · rintro ⟨hminor, hdet⟩
    exact ⟨by positivity, by exact_mod_cast hminor, by exact_mod_cast hdet⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem small_counts :
    let count (n : ℕ) := Nat.card {length : Fin 6 → Fin n //
      let a : ℤ := (length 0).val + 1
      let b : ℤ := (length 1).val + 1
      let c : ℤ := (length 2).val + 1
      let d : ℤ := (length 3).val + 1
      let e : ℤ := (length 4).val + 1
      let f : ℤ := (length 5).val + 1
      let r := 2 * a ^ 2
      let s := 2 * b ^ 2
      let t := 2 * f ^ 2
      let u := a ^ 2 + b ^ 2 - c ^ 2
      let v := a ^ 2 + f ^ 2 - e ^ 2
      let w := b ^ 2 + f ^ 2 - d ^ 2
      0 < r * s - u ^ 2 ∧
        0 < r * s * t + 2 * u * v * w - r * w ^ 2 - s * v ^ 2 - t * u ^ 2}
    count 1 = 1 ∧ count 2 = 15 ∧ count 3 = 124 ∧ count 4 = 603 := by
  dsimp only
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel



end TetrahedronGrid

namespace TetrahedronGrid
open Finset OMA.S_oeis_a349295

theorem nontrivial_count (n : ℕ) (hn : 2 ≤ n) :
    let c := Nat.card {z : Fin 6 → Fin n // IsRealizable z}
    0 < c ∧ c < n^6 := by
  classical
  let S : Finset (Fin 6 → Fin n) := univ.filter IsRealizable
  let regular : Fin 6 → Fin n := fun _ => ⟨0,by omega⟩
  let flat : Fin 6 → Fin n := fun j => if j=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have yes : IsRealizable regular := (arithmeticCriterion _).mpr (by norm_num [regular])
  have no : ¬ IsRealizable flat := by
    rw [arithmeticCriterion]
    norm_num [flat]
  have proper : S ⊂ univ := (ssubset_iff_of_subset (Finset.subset_univ _)).mpr
    ⟨flat,mem_univ _,fun included => no ((mem_filter.mp included).2)⟩
  dsimp only
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact ⟨card_pos.mpr ⟨regular,mem_filter.mpr ⟨mem_univ _,yes⟩⟩,by simpa [S] using card_lt_card proper⟩

/-- Fractions at coprime resolutions of at least two are distinct. -/
theorem coprime_distinct {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (cop : n.Coprime m) :
    proportion n ≠ proportion m := by
  let C := fun a : ℕ => Nat.card {z : Fin 6 → Fin a // IsRealizable z}
  obtain ⟨pos,small⟩ := nontrivial_count n hn
  intro eq
  change (C n:ℝ)/(n:ℝ)^6=(C m:ℝ)/(m:ℝ)^6 at eq
  have cross := (div_eq_div_iff (by positivity) (by positivity)).mp eq
  have crossN : C n*m^6=C m*n^6 := by exact_mod_cast cross
  have dv : n^6 ∣ C n*m^6 := crossN ▸ dvd_mul_left _ _
  have pair := (cop.pow_left 6).pow_right 6
  have nc : n^6 ∣ C n := pair.dvd_of_dvd_mul_right dv
  exact (not_le_of_gt small) (Nat.le_of_dvd pos nc)

end TetrahedronGrid

namespace TetrahedronGrid
open OMA.S_oeis_a349295

theorem first_counts :
    let c := fun n : ℕ => Nat.card {length : Fin 6 → Fin n // IsRealizable length}
    c 1=1 ∧ c 2=15 ∧ c 3=124 ∧ c 4=603 := by
  classical
  let count (n : ℕ) := Nat.card {length : Fin 6 → Fin n //
    let a : ℤ := (length 0).val + 1
    let b : ℤ := (length 1).val + 1
    let c : ℤ := (length 2).val + 1
    let d : ℤ := (length 3).val + 1
    let e : ℤ := (length 4).val + 1
    let f : ℤ := (length 5).val + 1
    let r := 2 * a ^ 2
    let s := 2 * b ^ 2
    let t := 2 * f ^ 2
    let u := a ^ 2 + b ^ 2 - c ^ 2
    let v := a ^ 2 + f ^ 2 - e ^ 2
    let w := b ^ 2 + f ^ 2 - d ^ 2
    0 < r * s - u ^ 2 ∧
      0 < r * s * t + 2 * u * v * w - r * w ^ 2 - s * v ^ 2 - t * u ^ 2}
  have hc (n : ℕ) : Nat.card {length : Fin 6 → Fin n // IsRealizable length} = count n :=
    Nat.card_congr (Equiv.subtypeEquivRight arithmeticCriterion)
  have raw : count 1=1 ∧ count 2=15 ∧ count 3=124 ∧ count 4=603 := small_counts
  simpa only [hc] using raw

end TetrahedronGrid

namespace OMA.R_oeis_a349295_R2
open OMA.S_oeis_a349295

/-- A weak inequality for the number of newly admissible six-tuples on the finite window.
Here C(n+1)-C(n) counts the layer introduced by allowing length n+1. -/
def H1 : Prop := ∀ n : ℕ, 4≤n → n<1000 →
  let C := fun m : ℕ => Nat.card {z : Fin 6 → Fin m // IsRealizable z}
  (C (n+1)-C n)*n^6 ≤ C n*((n+1)^6-n^6)

/-- A weak inequality for the number of newly admissible six-tuples on the infinite tail.
Here C(n+1)-C(n) counts the layer introduced by allowing length n+1. -/
def H2 : Prop := ∀ n : ℕ, 1000≤n →
  let C := fun m : ℕ => Nat.card {z : Fin 6 → Fin m // IsRealizable z}
  (C (n+1)-C n)*n^6 ≤ C n*((n+1)^6-n^6)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349295.main := by
  intro window tail
  classical
  let C := fun m : ℕ => Nat.card {z : Fin 6 → Fin m // IsRealizable z}
  obtain ⟨c,lim,_⟩ := TetrahedronGrid.tetrahedron_limit
  refine ⟨?_,c,lim⟩
  intro n hn
  change (C (n+1):ℝ)/((n+1:ℕ):ℝ)^6 < (C n:ℝ)/(n:ℝ)^6
  by_cases sm : n<4
  · obtain ⟨a,b,c,d⟩ := TetrahedronGrid.first_counts
    change C 1=1 at a
    change C 2=15 at b
    change C 3=124 at c
    change C 4=603 at d
    interval_cases n <;> norm_num [a,b,c,d]
  have test : (C (n+1)-C n)*n^6 ≤ C n*((n+1)^6-n^6) := by
    by_cases low : n<1000
    · exact window n (by omega) low
    · exact tail n (by omega)
  rw [Nat.sub_mul,Nat.mul_sub] at test
  have lower := Nat.mul_le_mul_left (C n) (Nat.pow_le_pow_left (show n≤n+1 by omega) 6)
  have cr : C (n+1)*n^6 ≤ C n*(n+1)^6 := by omega
  have weak : (C (n+1):ℝ)/((n+1:ℕ):ℝ)^6 ≤ (C n:ℝ)/(n:ℝ)^6 := (div_le_div_iff₀ (by positivity : 0<((n+1:ℕ):ℝ)^6)
    (by positivity : 0<(n:ℝ)^6)).mpr (by exact_mod_cast cr)
  refine lt_of_le_of_ne weak ?_
  exact (TetrahedronGrid.coprime_distinct (n:=n) (m:=n+1) (by omega) (by omega) (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))).symm

end OMA.R_oeis_a349295_R2
