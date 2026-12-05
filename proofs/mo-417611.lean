import OMAStatements.S_mo_417611

open OMA.S_mo_417611

theorem OMA.solution : type_of% @OMA.S_mo_417611.main := by
  classical
  intro d r
  let multiplicity (f : (v : Fin d) → Incident v) (e : Edge d) :=
    Fintype.card {v : Fin d // (f v).val = e}
  have bound (f : (v : Fin d) → Incident v) (e : Edge d) : multiplicity f e ≤ 2 := by
    rw [show multiplicity f e = (Finset.univ.filter fun v => (f v).val = e).card by
      simp [multiplicity, Fintype.card_subtype]]
    apply le_trans (b := ({e.val.1, e.val.2} : Finset (Fin d)).card) _ Finset.card_le_two
    apply Finset.card_le_card
    intro v hv
    have he := (Finset.mem_filter.mp hv).2
    have h := (f v).property
    rw [he] at h
    simpa [eq_comm] using h
  have expand (L : Type) [Fintype L] (w z : L → ℚ) :
      (∑ x : Edge d → L, (∏ e, w (x e)) * ∏ v : Fin d, ∑ e : Incident v, z (x e.val)) =
      ∑ f : (v : Fin d) → Incident v, ∏ e : Edge d, ∑ t : L, w t * z t ^ multiplicity f e := by
    have hx (x : Edge d → L) := Fintype.prod_sum (fun (v : Fin d) (e : Incident v) => z (x e.val))
    simp_rw [hx]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_mul_distrib]
    congr 1
    have h := Fintype.prod_fiberwise' (fun v => (f v).val) (fun e => z (x e))
    simpa only [Finset.prod_const, Finset.card_univ, multiplicity] using h.symm
  have moments (n k : ℕ) (hk : k ≤ 2) :
      (∑ t : Fin n, ((t.val : ℚ) + 1) ^ k) =
        (if k = 0 then (n : ℚ) else if k = 1 then n * (n+1 : ℚ) / 2
          else n * (n+1 : ℚ) * (2*n+1 : ℚ) / 6) := by
    induction n with
    | zero => interval_cases k <;> simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last] at *
      rw [ih]
      interval_cases k <;> push_cast <;> norm_num <;> ring
  have matchMoment (k : ℕ) (hk : k ≤ 2) :
      (∑ t : Fin r, (1 : ℚ) * ((t.val : ℚ) + 1) ^ k) =
        ∑ b : Bool, (if b then weight r else (r : ℚ) - weight r) *
          (if b then node r else 0) ^ k := by
    simp only [one_mul]
    rw [moments r k hk, Fintype.sum_bool]
    have hn : (2 * (r : ℚ) + 1) ≠ 0 := by positivity
    interval_cases k <;> simp [node, weight] <;> field_simp <;> ring
  have h := expand (Fin r) (fun _ => 1) (fun t => (t.val : ℚ) + 1)
  simp only [Finset.prod_const_one, one_mul] at h
  rw [h, expand Bool (fun b => if b then weight r else (r : ℚ) - weight r)
      (fun b => if b then node r else 0)]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.prod_congr rfl
  intro e _
  simpa using matchMoment (multiplicity f e) (bound f e)
