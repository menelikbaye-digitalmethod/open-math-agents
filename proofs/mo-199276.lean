import OMAStatements.S_mo_199276

open OMA.S_mo_199276

private def shift {R : Type} [CommRing R] {n : ℕ} :
    (Fin (n+1) → R) →ₗ[R] (Fin (n+1) → R) where
  toFun v := Fin.cases 0 (fun i => v i.castSucc)
  map_add' v w := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_199276.main := by
  intro R _ n a
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  constructor
  · intro h
    exact ⟨h _, h _⟩
  rintro ⟨hx, hy⟩
  let H := hankel n a
  let S := LinearMap.range H.mulVecLin
  have h0 : Pi.single 0 (1:R) ∈ S := hx
  have hb : (fun i : Fin (n+1) => a i.val) ∈ S := hy
  have hcol (j : Fin (n+1)) : H.col j ∈ S := by
    change _ ∈ LinearMap.range H.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  have hscol (j : Fin (n+1)) : shift (H.col j) ∈ S := by
    let v : Fin (n+1) → R := fun i => a (i.val + j.val)
    have hv : v ∈ S := by
      cases j using Fin.cases with
      | zero => simpa [v] using hb
      | succ j =>
        convert hcol j.castSucc using 1
        funext i
        simp [v,H,Matrix.col,hankel,Nat.add_assoc]
    have heq : shift (H.col j) = v - a j.val • Pi.single 0 1 := by
      funext i
      cases i using Fin.cases with
      | zero => simp [shift, v]
      | succ i => simp [shift, v, H, Matrix.col, hankel, Nat.add_right_comm, Nat.add_comm, Nat.add_assoc]
    rw [heq]
    exact S.sub_mem hv (S.smul_mem _ h0)
  have hs (v : Fin (n+1) → R) (hv : v ∈ S) : shift v ∈ S := by
    change v ∈ LinearMap.range H.mulVecLin at hv
    rw [Matrix.range_mulVecLin] at hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨j,rfl⟩ := hv; exact hscol j
    | zero => simpa using S.zero_mem
    | add x y _ _ hx hy => simpa using S.add_mem hx hy
    | smul c x _ hx => simpa using S.smul_mem c hx
  have hsingle (j : Fin (n+1)) : Pi.single j (1:R) ∈ S := by
    induction j using Fin.induction with
    | zero => exact h0
    | succ j hj =>
      convert hs _ hj using 1
      funext i
      cases i using Fin.cases with
      | zero => simp [shift, Pi.single_apply]
      | succ i => simp [shift, Pi.single_apply]
  intro w
  have hall : (∑ j, w j • Pi.single j (1:R)) ∈ S :=
    S.sum_mem (fun j _ => S.smul_mem _ (hsingle j))
  have heq : (∑ j, w j • Pi.single j (1:R)) = w := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rwa [heq] at hall
