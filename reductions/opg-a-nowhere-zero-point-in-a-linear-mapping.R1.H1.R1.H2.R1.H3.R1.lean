import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1

-- Credit: @menelikbaye-digitalmethod
namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1
open Finset Matrix
open scoped BigOperators
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem choose_ratio (a b u v : F) (ha : a ≠ 0) (h : a*u+b*v=1)
    (hq : 4 ≤ Fintype.card F) :
    ∃ c : F, c ≠ 0 ∧ a*c+b ≠ 0 ∧ u ≠ c*v := by
  classical
  let bad : Finset F := {0,-b/a,u/v}
  have hlt : bad.card < (univ : Finset F).card :=
    lt_of_le_of_lt Finset.card_le_three (by rw [card_univ]; omega)
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hex : c ≠ 0 ∧ c ≠ -b/a ∧ c ≠ u/v := by simpa [bad] using hc
  refine ⟨c,hex.1,?_,?_⟩
  · intro hx
    apply hex.2.1
    apply (eq_div_iff ha).mpr
    linear_combination hx
  · intro hx
    by_cases hv : v=0
    · simp [hv] at hx
      simp [hx,hv] at h
    · exact hex.2.2 ((eq_div_iff hv).mpr hx.symm)

/-- Contract an input coordinate when its ratio keeps the deleted output nonzero
and excludes the kernel line of the other outputs. -/
private theorem transfer_at_ratio {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (r i : Fin (n+1)) (j : Fin n) (c : F)
    (hc : c ≠ 0) (separate : B.col r i ≠ c * B.col r (i.succAbove j))
    (keep : ∀ x : Fin (n+1) → F, (∀ l, x l ≠ 0) →
      x i = c*x (i.succAbove j) → A.mulVec x r ≠ 0)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  let embedRatio (i : Fin (n+1)) (j : Fin n) (c : F) :
      (Fin n → F) →ₗ[F] (Fin (n+1) → F) := {
    toFun x := i.insertNth (c*x j) x
    map_add' x y := by
      funext k
      induction k using i.succAboveCases <;> simp [mul_add]
    map_smul' b x := by
      funext k
      induction k using i.succAboveCases <;> simp [mul_left_comm] }
  let deleteIndex (r : Fin (n+1)) :
      (Fin (n+1) → F) →ₗ[F] (Fin n → F) := {
    toFun x k := x (r.succAbove k)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let w := B.col r
  let E := embedRatio i j c
  let L := (deleteIndex r).comp (A.mulVecLin.comp E)
  let M := L.toMatrix'
  have mval (x : Fin n → F) (t : Fin n) : M.mulVec x t = A.mulVec (E x) (r.succAbove t) := by
    exact congrFun (L.toMatrix'_mulVec x) t
  have hinj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y := A.mulVec (E x)
    have ys : y = Pi.single r (y r) := by
      funext t
      refine r.succAboveCases ?_ (fun t => ?_) t
      · simp
      ·
        have ht : M.mulVec x t = 0 := congrFun hx t
        simpa [y,← mval,Pi.single_apply,Fin.succAbove_ne] using ht
    have col : E x = B.mulVec (Pi.single r (y r)) := by
      calc
        _ = B.mulVec y := by dsimp [y]; rw [Matrix.mulVec_mulVec,hBA,Matrix.one_mulVec]
        _ = _ := congrArg B.mulVec ys
    rw [Matrix.mulVec_single] at col
    have atI := congrFun col i
    have atJ := congrFun col (i.succAbove j)
    change i.insertNth (α := fun _ => F) (c*x j) x i = w i * y r at atI
    change i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove j) = w (i.succAbove j) * y r at atJ
    simp only [Fin.insertNth_apply_same] at atI
    simp only [Fin.insertNth_apply_succAbove] at atJ
    have hy : (w i-c*w (i.succAbove j))*y r = 0 := by linear_combination -atI+c*atJ
    have hz := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr separate)
    funext t
    have hv := congrFun col (i.succAbove t)
    change i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove t) = w (i.succAbove t)*y r at hv
    simpa [hz] using hv
  have hdet := M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨x,y,hx,hy,hxy⟩ := smaller M hdet
  have nz (t : Fin (n+1)) : E x t ≠ 0 := by
    induction t using i.succAboveCases <;> simp [E,embedRatio,hc,hx]
  refine ⟨E x,A.mulVec (E x),nz,?_,rfl⟩
  intro t
  refine r.succAboveCases ?_ (fun t => ?_) t
  · exact keep (E x) nz (by simp [E,embedRatio])
  · rw [← mval,hxy]; exact hy t

private theorem cancel_two_of_three {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (r i j k : Fin (n+1))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b d : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hrow : ∀ x, A.mulVec x r = a*x i+b*x j+d*x k)
    (hpair : a*B.col r i+b*B.col r j ≠ 0)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hij.symm
  let c := -b/a
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have hac : a*c = -b := by dsimp [c]; field_simp
  refine transfer_at_ratio A B hAB hBA r i t c hc ?_ ?_ smaller
  · rw [ht]
    intro h
    apply hpair
    rw [h,← mul_assoc,hac]
    ring
  · intro x hx h
    rw [ht] at h
    rw [hrow,h,←mul_assoc,hac,neg_mul,neg_add_cancel,zero_add]
    exact mul_ne_zero hd (hx k)

/-- In odd characteristic, a row supported on three inputs contracts. -/
private theorem transfer_three {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (r i j k : Fin (n+1))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b d : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hrow : ∀ x, A.mulVec x r = a*x i+b*x j+d*x k)
    (hchar : (2 : F) ≠ 0)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  let w := B.col r
  have eqn := hrow w
  have hw : A.mulVec w = Pi.single r 1 := by
    dsimp [w]
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  rw [hw,Pi.single_eq_same] at eqn
  by_cases hab : a*w i+b*w j ≠ 0
  · exact cancel_two_of_three A B hAB hBA r i j k hij hik hjk a b d ha hb hd hrow hab smaller
  by_cases had : a*w i+d*w k ≠ 0
  · exact cancel_two_of_three A B hAB hBA r i k j hik hij hjk.symm a d b ha hd hb
      (fun x => by rw [hrow]; ring) had smaller
  have hbd : b*w j+d*w k ≠ 0 := by
    intro hf
    apply hchar
    push_neg at hab had
    linear_combination 2*eqn+hab+had+hf
  exact cancel_two_of_three A B hAB hBA r j k i hjk hij.symm hik.symm b d a hb hd ha
    (fun x => by rw [hrow]; ring) hbd smaller

/-- A row involving at most two input coordinates lifts a witness from one
dimension lower. The chosen input ratio also preserves invertibility. -/
private theorem sparse_transfer {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (r i : Fin (n+1)) (j : Fin n) (a b : F)
    (ha : a≠0) (hrow : ∀ x, A.mulVec x r = a*x i+b*x (i.succAbove j))
    (hq : 4 ≤ Fintype.card F)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  let w := B.col r
  have hw : A.mulVec w = Pi.single r 1 := by
    dsimp [w]
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  have eqn := hrow w
  rw [hw,Pi.single_eq_same] at eqn
  obtain ⟨c,hc,nonzero,separate⟩ := choose_ratio a b (w i) (w (i.succAbove j)) ha eqn.symm hq
  refine transfer_at_ratio A B hAB hBA r i j c hc separate ?_ smaller
  intro x hx rel
  rw [hrow,rel,← mul_assoc,← add_mul]
  exact mul_ne_zero nonzero (hx _)

private theorem row_three_sum {I : Type*} [Fintype I] [DecidableEq I] (v : I → F)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hk : v k ≠ 0)
    (hs : ¬ (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ v a ≠ 0 ∧ v b ≠ 0 ∧ v c ≠ 0 ∧ v d ≠ 0)) (x : I → F) :
    (∑ l, v l * x l) = v i*x i + v j*x j + v k*x k := by
  classical
  have restricted : ∑ l, v l*x l = ∑ l ∈ ({i,j,k} : Finset I), v l*x l := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ h
    have hne : i ≠ l ∧ j ≠ l ∧ k ≠ l := by simpa [eq_comm] using h
    have hz : v l = 0 := by
      by_contra hn
      exact hs ⟨i,j,k,l,hij,hik,hne.1,hjk,hne.2.1,hne.2.2,hi,hj,hk,hn⟩
    simp [hz]
  rw [restricted]
  simp [hij,hik,hjk,add_assoc]

private theorem row_with_two {n : ℕ} (hn : 0<n) (v : Fin (n+1) → F) (hv : ∃ i, v i ≠ 0)
    (hs : ¬(∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v a ≠ 0 ∧ v b ≠ 0 ∧ v c ≠ 0)) :
    ∃ i : Fin (n+1), ∃ j : Fin n, v i ≠ 0 ∧
      ∀ x : Fin (n+1) → F, (∑ l, v l*x l) = v i*x i + v (i.succAbove j)*x (i.succAbove j) := by
  classical
  obtain ⟨i,hi⟩ := hv
  have pair : ∃ j : Fin n, ∀ l, l ≠ j → v (i.succAbove l)=0 := by
    by_cases second : ∃ j : Fin n, v (i.succAbove j) ≠ 0
    · obtain ⟨j,hj⟩ := second
      refine ⟨j,fun l hl => ?_⟩
      by_contra hz
      exact hs ⟨i,i.succAbove j,i.succAbove l,(Fin.succAbove_ne _ _).symm,
        (Fin.succAbove_ne _ _).symm,fun h => hl (i.succAbove_right_injective h).symm,hi,hj,hz⟩
    · push_neg at second
      exact ⟨⟨0,hn⟩,fun l _ => second l⟩
  obtain ⟨j,hj⟩ := pair
  refine ⟨i,j,hi,fun x => ?_⟩
  rw [Fin.sum_univ_succAbove _ i]
  congr 1
  exact Finset.sum_eq_single j (fun l _ hl => by rw [hj l hl,zero_mul])
    (fun hj => False.elim (hj (mem_univ _)))

/-- The two boundary dimensions for each exceptional prime. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p → (p ≤ 61 ∨ p = 79) → p ≠ 5 →
    ∀ (n : ℕ), (n = p - 1 ∨ n = p) →
      ∀ (A : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det →
      ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- In higher dimensions both matrices may be assumed to have four nonzero entries in every row. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 4 ≤ p → (p ≤ 61 ∨ p = 79) → p ≠ 5 →
    ∀ (n : ℕ), p < n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det →
      (∀ l, (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ A l a ≠ 0 ∧ A l b ≠ 0 ∧ A l c ≠ 0 ∧ A l d ≠ 0)) →
      (∀ l, (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ A⁻¹ l a ≠ 0 ∧ A⁻¹ l b ≠ 0 ∧ A⁻¹ l c ≠ 0 ∧ A⁻¹ l d ≠ 0)) →
      ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 → OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1.H3 := by
  classical
  intro boundary dense p hp hlarge hex hne n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hmin A hd
    by_cases hsmall : n ≤ p
    · exact boundary p hlarge hex hne n (by omega) A hd
    · cases n with
      | zero => omega
      | succ n =>
        let B := A⁻¹
        have hAB : A*B=1 := A.mul_nonsing_inv hd
        have hBA : B*A=1 := A.nonsing_inv_mul hd
        have small (M : Matrix (Fin n) (Fin n) (ZMod p)) (hM : IsUnit M.det) :=
          ih n (Nat.lt_succ_self n) (by omega) M hM
        let Three (v : Fin (n+1) → ZMod p) : Prop := (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v a ≠ 0 ∧ v b ≠ 0 ∧ v c ≠ 0)
        let Four (v : Fin (n+1) → ZMod p) : Prop := (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ v a ≠ 0 ∧ v b ≠ 0 ∧ v c ≠ 0 ∧ v d ≠ 0)
        have sparse (P Q : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p)) (hpq : P*Q=1) (hqp : Q*P=1)
            (r : Fin (n+1)) (h : ¬ Four (P r)) :
            ∃ x y : Fin (n+1) → ZMod p, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ P.mulVec x=y := by
          by_cases ht : Three (P r)
          · obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ := ht
            have nz : (2 : ZMod p) ≠ 0 := by
              intro hz
              exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
                ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz))
            exact transfer_three (F := ZMod p) P Q hpq hqp r i j k hij hik hjk _ _ _ hi hj hk
              (row_three_sum (F := ZMod p) (P r) i j k hij hik hjk hi hj hk h) nz small
          ·
            have hv : ∃ i, P r i ≠ 0 := by
              by_contra! hz
              have bad := congrArg (fun T : Matrix (Fin (n+1)) (Fin (n+1)) (ZMod p) => T r r) hpq
              simpa [Matrix.mul_apply,hz] using bad
            obtain ⟨i,j,hi,hrow⟩ := row_with_two (F := ZMod p) (n := n) (by omega : 0<n) (P r) hv (by exact ht)
            exact sparse_transfer (F := ZMod p) (n := n) P Q hpq hqp r i j _ _ hi hrow (by simpa using hlarge) small
        by_cases hA : ∀ l, Four (A l)
        · by_cases hB : ∀ l, Four (B l)
          · exact dense p hlarge hex hne (n+1) (by omega) A hd hA hB
          · push_neg at hB
            obtain ⟨r,hr⟩ := hB
            obtain ⟨x,y,hx,hy,hxy⟩ := sparse B A hBA hAB r hr
            refine ⟨y,x,hy,hx,?_⟩
            rw [← hxy,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
        · push_neg at hA
          obtain ⟨r,hr⟩ := hA
          exact sparse A B hAB hBA r hr

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1
