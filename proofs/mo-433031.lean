import OMAStatements.S_mo_433031

open Finset

private theorem pred_mod_of_dvd {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hdiv : p ∣ m) : (m - 1) % p = p - 1 := by
  obtain ⟨k, rfl⟩ := hdiv
  cases k with
  | zero => simp at hm
  | succ k =>
    rw [Nat.mul_succ]
    have he : p * k + p - 1 = p * k + (p - 1) := by omega
    rw [he, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (show p - 1 < p by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_433031.main := by
  classical
  intro n p hn hp hp'
  let m := ∏ i, p i
  have hdiv (i : Fin n) : p i ∣ m := Finset.dvd_prod_of_mem p (mem_univ i)
  have hm : 1 < m := by
    let j : Fin n := ⟨0, hn⟩
    exact (hp' j).one_lt.trans_le
      (Finset.single_le_prod' (fun i _ => (hp' i).one_lt.le) (mem_univ j))
  have hw : 0 < m - 1 ∧ Function.Injective (fun i => (m - 1) % p i) := by
    refine ⟨by omega, ?_⟩
    intro i j hij
    change (m - 1) % p i = (m - 1) % p j at hij
    rw [pred_mod_of_dvd (hp' i).pos (by omega) (hdiv i),
      pred_mod_of_dvd (hp' j).pos (by omega) (hdiv j)] at hij
    exact hp.injective (by have := (hp' i).pos; have := (hp' j).pos; omega)
  have he : ∃ b : ℕ, 0 < b ∧ Function.Injective (fun i => b % p i) := ⟨m - 1, hw⟩
  let a := Nat.find he
  have ha := Nat.find_spec he
  have hamin : ∀ {b : ℕ}, 0 < b ∧ Function.Injective (fun i => b % p i) → a ≤ b :=
    fun h => Nat.find_min' he h
  have hm1 : a ≤ m - 1 := hamin hw
  refine ⟨a, ⟨ha, fun _ hx => hamin hx⟩, ?_, by omega, ?_⟩
  · let f : Fin n → Fin (a + 1) := fun i => ⟨a % p i, Nat.lt_succ_of_le (Nat.mod_le _ _)⟩
    have hf : Function.Injective f := fun _ _ eq => ha.2 (congrArg Fin.val eq)
    simpa using Fintype.card_le_of_injective f hf
  · intro i j hij
    by_contra! hi
    have hj := hi.trans (hp hij)
    exact hij.ne (ha.2 (by
      change a % p i = a % p j
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]))
