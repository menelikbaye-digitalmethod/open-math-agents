import OMAStatements.S_mo_190974

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_190974 Equiv Equiv.Perm

private theorem faithful : Function.Injective OMA.S_mo_190974.conj := by
  intro s t h
  let u := t⁻¹ * s
  have comm (x : S) : u * x.val = x.val * u := by
    have hx := congrArg (fun f : MulAut S => (f x).val) h
    change s * x.val * s⁻¹ = t * x.val * t⁻¹ at hx
    calc
      u * x.val = t⁻¹ * (s * x.val * s⁻¹) * s := by dsimp [u]; group
      _ = t⁻¹ * (t * x.val * t⁻¹) * s := by rw [hx]
      _ = x.val * u := by dsimp [u]; group
  have fixed : u = 1 := by
    apply Equiv.ext
    intro i
    change u i = i
    by_contra hne
    have sep : ∀ i j : Fin 5, j ≠ i → ∃ k l : Fin 5,
        k ≠ j ∧ l ≠ j ∧ k ≠ l ∧
        (swap j k * swap j l) i = i ∧ (swap j k * swap j l) j ≠ j := by decide
    obtain ⟨k, l, hk, hl, _, hi, hj⟩ := sep i (u i) hne
    let x : S := ⟨swap (u i) k * swap (u i) l, by
      rw [mem_alternatingGroup, map_mul, sign_swap hk.symm, sign_swap hl.symm]
      simp⟩
    have eq := congrArg (fun v : Perm (Fin 5) => v i) (comm x)
    change u ((swap (u i) k * swap (u i) l) i) = (swap (u i) k * swap (u i) l) (u i) at eq
    exact hj (by simpa only [hi] using eq.symm)
  exact (inv_mul_eq_one.mp fixed).symm

private theorem conj_one' : OMA.S_mo_190974.conj 1 = 1 := by
  ext x : 1
  apply Subtype.ext
  change 1 * x.val * (1 : Perm (Fin 5))⁻¹ = x.val
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190974.main) := by
  intro claim
  let s := swap (0 : Fin 5) 1
  have nonid : OMA.S_mo_190974.conj s ≠ 1 := by
    intro h
    have eq := faithful (h.trans conj_one'.symm)
    exact (by decide : swap (0 : Fin 5) 1 0 ≠ 0) (congrArg (fun v : Perm (Fin 5) => v 0) eq)
  have square : OMA.S_mo_190974.conj s ^ 2 = 1 := by
    ext x : 1
    apply Subtype.ext
    change s * (s * x.val * s⁻¹) * s⁻¹ = x.val
    have hs : s * s = 1 := swap_mul_self _ _
    have hinv : s⁻¹ = s := by simp [s]
    rw [hinv]
    calc
      s * (s * x.val * s) * s = (s * s) * x.val * (s * s) := by group
      _ = x.val := by simp [hs]
  rcases claim _ (orderOf_eq_prime square nonid) with ⟨a, ha⟩ | hf | hi
  · have mem := a.property
    rw [← faithful ha, mem_alternatingGroup, sign_swap (by decide : (0 : Fin 5) ≠ 1)] at mem
    exact (by decide : (-1 : ℤˣ) ≠ 1) mem
  · have eq := congrArg (fun v : Perm (Fin 5) => v 0) (faithful hf)
    exact (by decide : swap (0 : Fin 5) 1 0 ≠ swap (2 : Fin 5) 3 0) eq
  · exact nonid hi
