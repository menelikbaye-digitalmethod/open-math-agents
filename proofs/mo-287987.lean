import OMAStatements.S_mo_287987

namespace OMA.S_mo_287987
open Finset

private def sampleRow (z : Fin 128 × Fin 128) : Vec 2 := ![(z.1.val : ℤ), (z.2.val : ℤ)]

private noncomputable def law : RowLaw 2 where
  Outcome := Fin 128 × Fin 128
  row := sampleRow
  mass := fun _ => 1 / 16384
  nonneg := by intros; norm_num
  total := by simp [Fintype.card_prod]

private lemma fiber_card {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ℤ) (hf : ∀ i, Function.Injective (fun j => f (i,j))) (a : ℤ) :
    (univ.filter fun z => f z = a).card ≤ Fintype.card α := by
  classical
  calc
    _ ≤ (univ : Finset α).card := by
      apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      rintro ⟨i,j⟩ hx ⟨i',j'⟩ hy (he : i = i')
      subst i'
      have hx' : f (i,j) = a := (mem_filter.mp hx).2
      have hy' : f (i,j') = a := (mem_filter.mp hy).2
      exact Prod.ext rfl (hf i (hx'.trans hy'.symm))
    _ = _ := card_univ

private lemma projection_count (a : ℤ) :
    (univ.filter fun z : Fin 128 × Fin 128 => dot (sampleRow z) ![65,-1] = a).card ≤ 128 := by
  refine (fiber_card (fun z => dot (sampleRow z) ![65,-1]) ?_ a).trans_eq (Fintype.card_fin 128)
  intro i j k h
  simp [dot, sampleRow, Fin.sum_univ_two] at h
  apply Fin.ext
  omega

private lemma no_integer_left (u v : ℤ) (h : u^2+v^2 = 65^2+1) :
    64 < (u+v)^2 + (65*u+66*v)^2 := by
  by_contra! hsmall
  have bound {x m : ℤ} (hm : 0 ≤ m) (hh : x^2 < (m+1)^2) : -m ≤ x ∧ x ≤ m := by
    have hl : |x| < m+1 := (sq_lt_sq₀ (abs_nonneg x) (by omega)).mp (by simpa using hh)
    exact abs_le.mp (by omega)
  have hv : -65 ≤ v ∧ v ≤ 65 := bound (by norm_num) (by nlinarith [sq_nonneg u])
  have he : -8 ≤ 65*u+66*v ∧ 65*u+66*v ≤ 8 := bound (by norm_num) (by nlinarith [sq_nonneg (u+v)])
  have hs : u+v = -1 ∨ u+v = 0 ∨ u+v = 1 := by omega
  have hEven : Even (u^2+v^2) := ⟨2113, by omega⟩
  have hp : Even u ↔ Even v := by simpa [Int.even_add,Int.even_pow] using hEven
  have parity : Even (u+v) := Int.even_add.mpr hp
  rcases hs with e | e | e
  · simp [e] at parity
  · have hh : -8 ≤ v ∧ v ≤ 8 := by omega
    obtain rfl : u = -v := by omega
    nlinarith [mul_nonneg (show 0 ≤ 8-v by omega) (show 0 ≤ v+8 by omega)]
  · simp [e] at parity

private theorem selection (n : ℕ) (s : ℝ) (t : ℤ) (P : Vec (n+1) → Prop)
    (hP : ∀ w, P w → shell s w) :
    ∃ choose : (Fin n → Vec (n+1)) → Vec (n+1),
      ∀ (M : Fin (n+1) → Vec (n+1)) (w : Vec (n+1)), P w → sqLength (applyRows M w) ≤ t^2 →
      let rows := fun j : Fin n => M j.castSucc
      P (choose rows) ∧ sqLength (applyRows rows (choose rows)) ≤ t^2 ∧
      4 * sqLength (choose rows) ≤ 9 * sqLength w := by
  classical
  let admissible (r : Fin n → Vec (n+1)) (y : Vec (n+1)) := P y ∧ sqLength (applyRows r y) ≤ t^2
  let pick (r : Fin n → Vec (n+1)) := if h : ∃ y, admissible r y then h.choose else 0
  refine ⟨pick, ?_⟩
  intro M w hw hMw
  let r := fun j : Fin n => M j.castSucc
  have had : admissible r w := by
    refine ⟨hw, le_trans ?_ hMw⟩
    unfold sqLength
    rw [Fin.sum_univ_castSucc (fun j => (applyRows M w j)^2)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hb : ∃ y, admissible r y := ⟨w, had⟩
  have hy : admissible r (pick r) := by simpa [pick, hb] using hb.choose_spec
  refine ⟨hy.1, hy.2, ?_⟩
  have hu := (hP _ hy.1).2
  have hl := (hP _ hw).1
  have hw0 : 0 ≤ (sqLength w : ℝ) := by exact_mod_cast (Finset.sum_nonneg fun j _ => sq_nonneg (w j) : 0 ≤ sqLength w)
  change 4 * sqLength (pick r) ≤ 9 * sqLength w
  exact_mod_cast (show 4*(sqLength (pick r) : ℝ) ≤ 9*(sqLength w : ℝ) by linarith)

end OMA.S_mo_287987

open OMA.S_mo_287987 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_287987.main := by
  constructor
  · let M : Matrix (Fin 2) (Fin 2) ℤ := !![1,65; 1,66]
    refine ⟨2,1,4,7,fun _ => law,M,![65,-1],by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_,?_,?_⟩
    · intro i z j
      change |((sampleRow z j : ℤ) : ℝ)| ≤ (2:ℝ)^(7:ℝ)
      fin_cases j <;> simp [sampleRow] <;> exact_mod_cast (Nat.le_of_lt (by first | exact z.1.isLt | exact z.2.isLt))
    · intro i
      fin_cases i
      · exact ⟨(1,65), by change (0:ℝ) < 1 / 16384; norm_num, rfl⟩
      · exact ⟨(1,66), by change (0:ℝ) < 1 / 16384; norm_num, rfl⟩
    · norm_num [M, Matrix.det_fin_two, Matrix.of_apply]
    · constructor
      · norm_num [shell, sqLength, Fin.sum_univ_two]
      · intro _ a
        let E := univ.filter fun z : Fin 128 × Fin 128 => dot (sampleRow z) ![65,-1] = a
        have hb : (E.card : ℝ) ≤ 128 := by exact_mod_cast projection_count a
        change (∑ _z ∈ E, (1/16384:ℝ)) * (2:ℝ)^((1:ℝ)+4) ≤ 1
        have numerical (x : ℝ) (hx : x ≤ 128) : x * (1/16384) * (2:ℝ)^((1:ℝ)+4) ≤ 1 := by
          norm_num
          linarith
        rw [sum_const, nsmul_eq_mul]
        exact numerical _ hb
    · norm_num [M, sqLength, Matrix.mulVec, dotProduct, Fin.sum_univ_two,Matrix.of_apply]
    · intro v hv
      simp [sqLength, Fin.sum_univ_two] at hv
      have h := no_integer_left (v 0) (v 1) (by nlinarith)
      simpa [M, sqLength, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm, add_comm, add_left_comm,
        add_assoc, Matrix.of_apply] using h
  · intro n A B X
    exact selection n _ _ _ (fun _ hw => hw.1)
