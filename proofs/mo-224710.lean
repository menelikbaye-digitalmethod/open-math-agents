import OMAStatements.S_mo_224710

open OMA.S_mo_224710

theorem OMA.solution : type_of% @OMA.S_mo_224710.main := by
  classical
  intro a b m ha hb hcop _ _ hbound
  let h := min a b
  let D := (Finset.range (min h (m/a) + 1)).sigma
    fun x => Finset.range (min h ((m-a*x)/b) + 1)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun p => a*p.1+b*p.2
  have memD (x y : ℕ) : (⟨x,y⟩ : Σ _ : ℕ, ℕ) ∈ D ↔
      x ≤ h ∧ y ≤ h ∧ a*x+b*y ≤ m := by
    simp only [D, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, le_min_iff,
      Nat.le_div_iff_mul_le ha, Nat.le_div_iff_mul_le hb, Nat.mul_comm x a, Nat.mul_comm y b]
    omega
  have small (x y : ℕ) (hp : (⟨x,y⟩ : Σ _ : ℕ, ℕ) ∈ D) : x < b := by
    have hv := (memD x y).mp hp
    by_contra! hn
    have := Nat.mul_le_mul_left a hn
    omega
  have inj : Set.InjOn f (↑D) := by
    rintro ⟨x,y⟩ hx ⟨z,w⟩ hz he
    change a*x+b*y = a*z+b*w at he
    have hmod : a*x ≡ a*z [MOD b] := by
      change (a*x)%b = (a*z)%b
      simpa [Nat.add_mod] using congrArg (fun s => s%b) he
    have heq : x = z :=
      (Nat.ModEq.cancel_left_of_coprime hcop.symm hmod).eq_of_lt_of_lt (small x y hx) (small z w hz)
    subst z
    have hyw : y = w := Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)
    subst w
    rfl
  have hEq : insert 0 (represented a b m) = D.image f := by
    ext t
    constructor
    · intro ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Finset.mem_image.mpr ⟨⟨0,0⟩,(memD 0 0).mpr (by simp),by simp [f]⟩
      · simp only [represented, Finset.mem_filter, Finset.mem_Icc] at ht
        obtain ⟨⟨_,hm⟩,x,y,hx,hy,rfl⟩ := ht
        exact Finset.mem_image.mpr ⟨⟨x,y⟩,(memD x y).mpr ⟨hx,hy,hm⟩,rfl⟩
    · rintro ht
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hx,hy,hm⟩ := (memD x y).mp hxy
      change a*x+b*y ∈ insert 0 (represented a b m)
      by_cases hzero : a*x+b*y = 0
      · simp [hzero]
      · apply Finset.mem_insert_of_mem
        simp only [represented, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega,hm⟩,x,y,hx,hy,rfl⟩
  have h0 : 0 ∉ represented a b m := by simp [represented]
  calc
    (represented a b m).card + 1 = (insert 0 (represented a b m)).card :=
      (Finset.card_insert_of_notMem h0).symm
    _ = (D.image f).card := congrArg Finset.card hEq
    _ = D.card := Finset.card_image_of_injOn inj
    _ = _ := by simp [D, Finset.card_sigma, h]
