import OMAStatements.S_mo_331096

-- Problem: mo-331096 (statement written in this run, statements/mo-331096.lean)
-- Credit: @julianibarz

namespace OMA.ButterflyCounting

open OMA.S_mo_331096
open scoped BigOperators

lemma stage_eq_iff {d : ℕ} (j : Fin d) (s : Controls j) (x y : Word d) :
    stage j s x = y ↔
      ∀ p : Switch j, (fun b => readPair x p (sourceSide (s p) b)) = readPair y p := by
  constructor
  · intro h p
    funext b
    have hp : switchAt j (Function.update p.val j b) = p := by
      apply Subtype.ext
      change Function.update (Function.update p.val j b) j false = p.val
      rw [Function.update_idem]
      exact (congrArg (Function.update p.val j) p.property.symm).trans
        (Function.update_eq_self j p.val)
    simpa only [stage, hp, Function.update_self, readPair] using
      congrFun h (Function.update p.val j b)
  · intro h
    funext v
    have hv : Function.update (switchAt j v).val j (v j) = v := by
      simp [switchAt, Function.update_idem, Function.update_eq_self]
    simpa only [stage, readPair, hv] using congrFun (h (switchAt j v)) (v j)

lemma pairCount_eq_sum (a b : Bool → Bool) :
    pairCount a b =
      ∑ cross : Bool, if (fun side => a (sourceSide cross side)) = b then 1 else 0 := by
  simp [pairCount, sourceSide, add_comm]

lemma transfer_eq_count {d : ℕ} (j : Fin d) (x y : Word d) :
    transfer j x y = count (fun s : Controls j => stage j s x = y) := by
  classical
  unfold transfer count
  simp_rw [pairCount_eq_sum]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : ∀ p : Switch j,
      (fun b => readPair x p (sourceSide (s p) b)) = readPair y p
  · simp [h, (stage_eq_iff j s x y).2 h]
  · rw [if_neg (fun he => h ((stage_eq_iff j s x y).1 he))]
    obtain ⟨p, hp⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)

lemma multiplicity_cons {d : ℕ} (j : Fin d) (js : List (Fin d)) (x y : Word d) :
    multiplicity (j :: js) x y =
      ∑ z : Word d, multiplicity js x z * transfer j z y := by
  classical
  unfold S_mo_331096.multiplicity count
  change (∑ h : Controls j × Settings js,
    if stage j h.1 (run js h.2 x) = y then 1 else 0) = _
  rw [Fintype.sum_prod_type_right]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  change count (fun s : Controls j => stage j s (run js h x) = y) = _
  rw [← transfer_eq_count]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma multiplicity_eq_recurrence {d : ℕ} (js : List (Fin d)) (x y : Word d) :
    multiplicity js x y = recurrence js x y := by
  induction js generalizing y with
  | nil =>
      change (∑ _ : Unit, if x = y then 1 else 0) = (if x = y then 1 else 0)
      simp
  | cons j js ih =>
      rw [multiplicity_cons, recurrence]
      simp_rw [ih]

end OMA.ButterflyCounting

theorem OMA.solution : type_of% @OMA.S_mo_331096.main := by
  intro d w y _
  exact OMA.ButterflyCounting.multiplicity_eq_recurrence
    (OMA.S_mo_331096.directions d) (OMA.S_mo_331096.prefixWord d w) y
