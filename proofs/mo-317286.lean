import OMAStatements.S_mo_317286
import Mathlib

open OMA.S_mo_317286
open scoped Pointwise

namespace OMA.P_mo_317286

private def positiveWord (xs : List (Fin 10)) : List (Fin 10 × Bool) :=
  xs.map fun x => (x, true)

-- The first nine generators occupy the squares in row order. The last
-- generator commutes with each of them and has order dividing three.
private def baseWords : List (List (Fin 10 × Bool)) :=
  ((List.finRange 9).map (fun i => positiveWord [i.castSucc, i.castSucc]) ++
  [positiveWord [9, 9, 9], positiveWord [0, 1, 2], positiveWord [3, 4, 5],
    positiveWord [0, 3, 6], positiveWord [1, 4, 7], positiveWord [2, 5, 8],
    commWord 6 7]) ++
  (List.finRange 10).map (commWord 9)

private def extraWords (w : List (Fin 10 × Bool)) : List (List (Fin 10 × Bool)) :=
  (w.map Prod.fst).flatMap fun a => (w.map Prod.fst).map (commWord a)

private def relators : List (List (Fin 10 × Bool)) :=
  baseWords ++ baseWords.flatMap extraWords

private theorem base_mem {w : List (Fin 10 × Bool)} (hw : w ∈ baseWords) :
    w ∈ relators :=
  List.mem_append_left _ hw

private theorem comm_mem {w : List (Fin 10 × Bool)} {a b : Fin 10}
    (hw : w ∈ baseWords) (ha : a ∈ w.map Prod.fst) (hb : b ∈ w.map Prod.fst) :
    commWord a b ∈ relators :=
  List.mem_append_right _ <| List.mem_flatMap.mpr
    ⟨w, hw, List.mem_flatMap.mpr ⟨a, ha, List.mem_map_of_mem hb⟩⟩

private theorem locally_commuting : LocallyCommuting relators := by
  intro w hw a b _ ha hb
  rcases List.mem_append.mp hw with hw | hw
  · exact comm_mem hw ha hb
  · obtain ⟨v, hv, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hs : ∀ x ∈ (commWord i j).map Prod.fst, x ∈ v.map Prod.fst := by
      intro x hx
      simp only [commWord, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hi
      · exact hj
    exact comm_mem hv (hs a ha) (hs b hb)

private abbrev G := Presented relators

private abbrev gen (i : Fin 10) : G := PresentedGroup.of i

private theorem eval_relator {w : List (Fin 10 × Bool)} (hw : w ∈ relators) :
    FreeGroup.Lift.aux gen w = 1 := by
  calc
    FreeGroup.Lift.aux gen w = FreeGroup.lift gen (FreeGroup.mk w) := rfl
    _ = PresentedGroup.mk _ (FreeGroup.mk w) :=
      (FreeGroup.lift_unique (PresentedGroup.mk _) (fun _ => rfl)).symm
    _ = 1 := PresentedGroup.one_of_mem ⟨w, hw, rfl⟩

private theorem commute_gen {a b : Fin 10} (h : commWord a b ∈ relators) :
    Commute (gen a) (gen b) := by
  apply commutatorElement_eq_one_iff_commute.mp
  simpa [FreeGroup.Lift.aux, commWord, commutatorElement_def, mul_assoc] using eval_relator h

private theorem gen_involution (i : Fin 9) : (gen i.castSucc)⁻¹ = gen i.castSucc := by
  apply inv_eq_of_mul_eq_one_right
  have h : positiveWord [i.castSucc, i.castSucc] ∈ baseWords :=
    List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_map_of_mem (List.mem_finRange i)
  simpa [positiveWord, FreeGroup.Lift.aux] using eval_relator (base_mem h)

private theorem gen_product {i j k : Fin 9}
    (h : positiveWord [i.castSucc, j.castSucc, k.castSucc] ∈ baseWords) :
    gen k.castSucc = gen i.castSucc * gen j.castSucc := by
  have hrel : (gen i.castSucc * gen j.castSucc) * gen k.castSucc = 1 := by
    simpa [positiveWord, FreeGroup.Lift.aux, mul_assoc] using eval_relator (base_mem h)
  exact (gen_involution k).symm.trans (eq_inv_of_mul_eq_one_left hrel).symm

private theorem z_cube : gen 9 ^ 3 = 1 := by
  simpa [positiveWord, FreeGroup.Lift.aux, pow_succ, mul_assoc] using
    eval_relator (base_mem (w := positiveWord [9, 9, 9]) (by decide))

private theorem z_commutes (i : Fin 10) : Commute (gen 9) (gen i) := by
  apply commute_gen
  exact base_mem (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))

private theorem reflection_conj {H : Type*} [Group H] {a b : H}
    (ha : a⁻¹ = a) (hb : b⁻¹ = b) :
    a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
  have haa : a * a = 1 := (congrArg (· * a) ha.symm).trans (inv_mul_cancel a)
  rw [← mul_assoc a a b, haa, one_mul, mul_inv_rev, hb]

-- The two pairs of involutions commute with each other. Commuting
-- diagonal products force both rotations to have order dividing four.
private theorem fourth_powers {H : Type*} [Group H] {a b d e : H}
    (ha : a⁻¹ = a) (hb : b⁻¹ = b) (hd : d⁻¹ = d) (he : e⁻¹ = e)
    (hab : Commute a b) (had : Commute a d) (hed : Commute e d) (heb : Commute e b)
    (h : Commute (a * d) (b * e)) :
    (a * e) ^ 4 = 1 ∧ (d * b) ^ 4 = 1 := by
  let u := a * e
  let v := d * b
  have huv : u * v = u⁻¹ * v⁻¹ := calc
    (a * e) * (d * b) = (a * d) * (b * e) := by
      simp only [mul_assoc, (hed.mul_right heb).eq]
    _ = (b * e) * (a * d) := h.eq
    _ = (e * b) * (a * d) := congrArg (· * (a * d)) heb.symm.eq
    _ = e * ((b * a) * d) := by simp only [mul_assoc]
    _ = (e * a) * (b * d) := by simp only [hab.symm.eq, mul_assoc]
    _ = (a * e)⁻¹ * (d * b)⁻¹ := by rw [mul_inv_rev, mul_inv_rev, ha, hb, hd, he]
  have hu : u ^ 2 = (v ^ 2)⁻¹ := calc
    u ^ 2 = u * (u * v) * v⁻¹ := by
      rw [pow_two, ← mul_assoc u u v, mul_inv_cancel_right]
    _ = u * (u⁻¹ * v⁻¹) * v⁻¹ := by rw [huv]
    _ = (v ^ 2)⁻¹ := by group
  have hac : Commute a (u ^ 2) := by
    rw [hu]
    exact (((had.mul_right hab).pow_right 2).inv_right)
  have hself : (u ^ 2)⁻¹ = u ^ 2 := calc
    (u ^ 2)⁻¹ = (u⁻¹) ^ 2 := (inv_pow u 2).symm
    _ = (a * u * a⁻¹) ^ 2 := by rw [reflection_conj ha he]
    _ = a * u ^ 2 * a⁻¹ := conj_pow
    _ = u ^ 2 := by rw [hac.eq, mul_inv_cancel_right]
  have hu4 : u ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
    exact eq_inv_iff_mul_eq_one.mp hself.symm
  have hv4 : v ^ 4 = 1 := by
    have hv : v ^ 2 = (u ^ 2)⁻¹ := by rw [hu, inv_inv]
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, hv, ← mul_inv_rev, ← pow_add, hu4, inv_one]
  exact ⟨hu4, hv4⟩

private theorem finite_join {H : Type*} [Group H] (A B : Subgroup H)
    (hA : (A : Set H).Finite) (hB : (B : Set H).Finite)
    (h : A ≤ Subgroup.normalizer B) :
    ((A ⊔ B : Subgroup H) : Set H).Finite := by
  rw [Subgroup.coe_mul_of_left_le_normalizer_right A B h]
  exact hA.mul hB

private theorem finite_pair {H : Type*} [Group H] {a b : H}
    (ha : a⁻¹ = a) (hb : b⁻¹ = b) (hu : (a * b) ^ 4 = 1) :
    (Subgroup.closure ({a, b} : Set H) : Set H).Finite := by
  let A := Subgroup.zpowers a
  let U := Subgroup.zpowers (a * b)
  have ha2 : a ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (· * a) ha.symm).trans (inv_mul_cancel a)
  have hn : A ≤ Subgroup.normalizer U := by
    apply Subgroup.zpowers_le.mpr
    change a ∈ Subgroup.normalizer (Subgroup.zpowers (a * b))
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
    change Subgroup.zpowers (a * (a * b) * a⁻¹) = Subgroup.zpowers (a * b)
    rw [reflection_conj ha hb, Subgroup.zpowers_inv]
  apply (finite_join A U
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ha2⟩).finite_zpowers
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, hu⟩).finite_zpowers hn).subset
  apply (Subgroup.closure_le _).mpr
  have hma : a ∈ A ⊔ U := (show A ≤ A ⊔ U from le_sup_left) (Subgroup.mem_zpowers a)
  have hmu : a * b ∈ A ⊔ U :=
    (show U ≤ A ⊔ U from le_sup_right) (Subgroup.mem_zpowers (a * b))
  have hmb : b ∈ A ⊔ U := by
    simpa using (A ⊔ U).mul_mem ((A ⊔ U).inv_mem hma) hmu
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact hma
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hmb

private theorem finite_group : Finite G := by
  let a := gen 0
  let b := gen 1
  let d := gen 3
  let e := gen 4
  let A := Subgroup.closure ({a, e} : Set G)
  let B := Subgroup.closure ({d, b} : Set G)
  let Z := Subgroup.zpowers (gen 9)
  have hab : Commute a b := commute_gen (a := 0) (b := 1) (by decide)
  have had : Commute a d := commute_gen (a := 0) (b := 3) (by decide)
  have hed : Commute e d := commute_gen (a := 4) (b := 3) (by decide)
  have heb : Commute e b := commute_gen (a := 4) (b := 1) (by decide)
  have h2 : gen 2 = a * b := gen_product (i := 0) (j := 1) (k := 2) (by decide)
  have h5 : gen 5 = d * e := gen_product (i := 3) (j := 4) (k := 5) (by decide)
  have h6 : gen 6 = a * d := gen_product (i := 0) (j := 3) (k := 6) (by decide)
  have h7 : gen 7 = b * e := gen_product (i := 1) (j := 4) (k := 7) (by decide)
  have h8 : gen 8 = gen 2 * gen 5 := gen_product (i := 2) (j := 5) (k := 8) (by decide)
  have h67 : Commute (gen 6) (gen 7) := commute_gen (a := 6) (b := 7) (base_mem (by decide))
  rw [h6, h7] at h67
  obtain ⟨hu, hv⟩ := fourth_powers (gen_involution 0) (gen_involution 1)
    (gen_involution 3) (gen_involution 4) hab had hed heb h67
  have hA : (A : Set G).Finite := finite_pair (gen_involution 0) (gen_involution 4) hu
  have hB : (B : Set G).Finite := finite_pair (gen_involution 3) (gen_involution 1) hv
  have hAB : A ≤ Subgroup.centralizer (B : Set G) := by
    change Subgroup.closure ({a, e} : Set G) ≤
      Subgroup.centralizer (Subgroup.closure ({d, b} : Set G) : Set G)
    rw [Subgroup.centralizer_closure]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact had.symm.eq
    · exact hab.symm.eq
    · exact hed.symm.eq
    · exact heb.symm.eq
  have hZ : (Z : Set G).Finite :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, z_cube⟩).finite_zpowers
  have hZcomm : Z ≤ Subgroup.centralizer (Set.univ : Set G) := by
    apply Subgroup.zpowers_le.mpr
    rw [← Subgroup.coe_top, ← PresentedGroup.closure_range_of, Subgroup.centralizer_closure]
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact (z_commutes i).symm.eq
  let T := Z ⊔ (A ⊔ B)
  have hT : (T : Set G).Finite := finite_join Z (A ⊔ B) hZ
    (finite_join A B hA hB (hAB.trans (Subgroup.centralizer_le_normalizer _)))
    (hZcomm.trans ((Subgroup.centralizer_le (Set.subset_univ _)).trans
      (Subgroup.centralizer_le_normalizer _)))
  have hAT : A ≤ T := le_sup_left.trans le_sup_right
  have hBT : B ≤ T := le_sup_right.trans le_sup_right
  have ha : a ∈ T := hAT (Subgroup.subset_closure (by simp))
  have he : e ∈ T := hAT (Subgroup.subset_closure (by simp))
  have hd : d ∈ T := hBT (Subgroup.subset_closure (by simp))
  have hb : b ∈ T := hBT (Subgroup.subset_closure (by simp))
  have hg : ∀ i : Fin 10, gen i ∈ T := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact h2.symm ▸ T.mul_mem ha hb
    · exact hd
    · exact he
    · exact h5.symm ▸ T.mul_mem hd he
    · exact h6.symm ▸ T.mul_mem ha hd
    · exact h7.symm ▸ T.mul_mem hb he
    · exact h8.symm ▸ T.mul_mem (h2.symm ▸ T.mul_mem ha hb) (h5.symm ▸ T.mul_mem hd he)
    · exact (show Z ≤ T from le_sup_left) (Subgroup.mem_zpowers (gen 9))
  apply Finite.of_finite_univ
  exact hT.subset fun x _ => PresentedGroup.generated_by _ T hg x

-- The finite permutation representation certifies that the presentation
-- retains a noncommuting pair and an element of order three.
private def aPerm : Equiv.Perm (Fin 11) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 * Equiv.swap 6 7

private def bPerm : Equiv.Perm (Fin 11) :=
  Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 6 * Equiv.swap 5 7

private def dPerm : Equiv.Perm (Fin 11) := Equiv.swap 2 6 * Equiv.swap 3 7

private def ePerm : Equiv.Perm (Fin 11) := Equiv.swap 1 5 * Equiv.swap 3 7

private def zPerm : Equiv.Perm (Fin 11) := Equiv.swap 8 9 * Equiv.swap 9 10

private def model (i : Fin 10) : Equiv.Perm (Fin 11) :=
  ![aPerm, bPerm, aPerm * bPerm, dPerm, ePerm, dPerm * ePerm, aPerm * dPerm,
    bPerm * ePerm, (aPerm * bPerm) * (dPerm * ePerm), zPerm] i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem model_relators :
    relators.all (fun w => (List.finRange 11).all (fun i =>
      decide (FreeGroup.Lift.aux model w i = i))) = true := by
  decide

private def witness : G →* Equiv.Perm (Fin 11) :=
  PresentedGroup.toGroup (f := model) fun _ hr => by
    obtain ⟨w, hw, rfl⟩ := hr
    apply Equiv.ext
    intro i
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp model_relators w hw) i
      (List.mem_finRange i))

private theorem nonabelian : gen 0 * gen 4 ≠ gen 4 * gen 0 := by
  intro h
  have hm := congrArg witness h
  simp only [map_mul, gen, witness, PresentedGroup.toGroup.of] at hm
  exact (show (model 0 * model 4) 0 ≠ (model 4 * model 0) 0 by decide)
    (congrArg (fun p : Equiv.Perm (Fin 11) => p 0) hm)

private theorem z_fourth_ne_one : gen 9 ^ 4 ≠ 1 := by
  intro h
  have hm := congrArg witness h
  simp only [map_pow, map_one, gen, witness, PresentedGroup.toGroup.of] at hm
  exact (show (model 9 ^ 4) 8 ≠ (8 : Fin 11) by decide)
    (congrArg (fun p : Equiv.Perm (Fin 11) => p 8) hm)

private theorem f2_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem pauli_fourth {n : ℕ} (x : Pauli n) : x ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  simp only [pow_two]
  change pauliMul (pauliMul x x) (pauliMul x x) = pauliOne n
  have ha : x.a + x.a = 0 := funext fun i => f2_add_self (x.a i)
  have hb : x.b + x.b = 0 := funext fun i => f2_add_self (x.b i)
  simp [pauliMul, pauliOne, ha, hb, f2_add_self, dot]

end OMA.P_mo_317286

open OMA.P_mo_317286

theorem OMA.solution : type_of% @OMA.S_mo_317286.main := by
  refine ⟨10, relators, locally_commuting, finite_group, ⟨gen 0, gen 4, nonabelian⟩, ?_⟩
  intro n _ h
  obtain ⟨iso⟩ := h
  apply z_fourth_ne_one
  apply iso.injective
  simpa only [map_pow, map_one] using pauli_fourth (iso (gen 9))
