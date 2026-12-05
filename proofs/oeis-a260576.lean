import OMAStatements.S_oeis_a260576

open OMA.S_oeis_a260576

theorem OMA.solution : type_of% @OMA.S_oeis_a260576.main := by
  classical
  intro n hn
  let p := Nat.nth IsP
  have hp (i : ℕ) (hi : i ∈ Finset.range n) : IsP (p i) :=
    hn i (Finset.mem_range.mp hi)
  have hc (i : ℕ) (hi : i ∈ Finset.range n) : Nat.count IsP (p i) = i :=
    Nat.count_nth fun hfin => by
      by_contra! he
      exact (hp i hi).1.ne_zero (Nat.nth_eq_zero.mpr (Or.inr ⟨hfin, he⟩))
  let r (i : ℕ) := if h : ∃ m : ℕ, p i = m^2+1 then Nat.find h else 0
  have hr (i : ℕ) (hi : i ∈ Finset.range n) : p i = (r i)^2+1 := by
    simpa only [r, dif_pos (hp i hi).2] using Nat.find_spec (hp i hi).2
  have hcop : (↑(Finset.range n) : Set ℕ).Pairwise (Function.onFun Nat.Coprime p) :=
    fun i hi j hj hij => (Nat.Prime.coprime_iff_not_dvd (hp i hi).1).mpr fun hdiv => hij
      ((hc i hi).symm.trans ((congrArg (Nat.count IsP)
        ((Nat.prime_dvd_prime_iff_eq (hp i hi).1 (hp j hj).1).mp hdiv)).trans (hc j hj)))
  let z := Nat.chineseRemainderOfFinset r p (Finset.range n)
    (fun i hi => (hp i hi).1.ne_zero) hcop
  have hz (i : ℕ) (hi : i ∈ Finset.range n) : p i ∣ z.val^2+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have hm := ((z.property i hi).pow 2).add_right 1
    rw [← hr i hi] at hm
    exact hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have prod_dvd (s : Finset ℕ) (hs : s ⊆ Finset.range n) :
      (∏ i ∈ s, p i) ∣ z.val^2+1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hss : s ⊆ Finset.range n := fun j hj => hs (Finset.mem_insert_of_mem hj)
      exact (Nat.Coprime.prod_right fun j hj => hcop (hs (Finset.mem_insert_self _ _)) (hss hj)
        fun he => hi (he ▸ hj)).mul_dvd_of_dvd_of_dvd (hz i (hs (Finset.mem_insert_self _ _)))
          (ih hss)
  exact Nat.sInf_mem (s := {k : ℕ | b n ∣ k^2+1}) ⟨z.val, prod_dvd _ fun _ h => h⟩
