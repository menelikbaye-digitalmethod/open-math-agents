import OMAStatements.S_oeis_a257275

namespace OMA.R_oeis_a257275_R1
open OMA.S_oeis_a257275 Finset

/-- Finiteness in the odd smooth family, after replacing the ordered prefix by divisibility. -/
def H1 : Prop := Set.Finite {n : ℕ |
    (∀ p : ℕ, p.Prime → p ∣ n → p ∈ ([3,5,7] : List ℕ)) ∧
    ∃ e : ℕ, 0 < e ∧ (Nat.digits 10 n).prod^e ∣ n ∧ n ∣ (Nat.digits 10 n).prod^(e+1)}

/-- Finiteness in the even family, where five cannot divide any term. -/
def H2 : Prop := Set.Finite {n : ℕ |
    (∀ p : ℕ, p.Prime → p ∣ n → p ∈ ([2,3,7] : List ℕ)) ∧
    ∃ e : ℕ, 0 < e ∧ (Nat.digits 10 n).prod^e ∣ n ∧ n ∣ (Nat.digits 10 n).prod^(e+1)}

lemma cycle_prod (l : List ℕ) :
    (∏ i ∈ range l.length, l.getD (i%l.length) 0) = l.prod := by
  rw [← Fin.prod_univ_eq_prod_range]
  calc
    _ = ∏ i : Fin l.length, l.get i := by
      apply prod_congr rfl
      intro i _
      rw [Nat.mod_eq_of_lt i.isLt, List.getD_eq_getElem _ _ i.isLt]
      rfl
    _ = _ := by rw [← Fin.prod_ofFn, List.ofFn_get]

lemma blocks (l : List ℕ) (e : ℕ) :
    (∏ i ∈ range (e*l.length), l.getD (i%l.length) 0) = l.prod^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.succ_mul, prod_range_add, ih, pow_succ]
    congr 1
    simpa using cycle_prod l

lemma structure_of_term {n : ℕ} (h : T n) :
    (¬ 10 ∣ n) ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) ∧
    ∃ e : ℕ, 0 < e ∧ (Nat.digits 10 n).prod^e ∣ n ∧ n ∣ (Nat.digits 10 n).prod^(e+1) := by
  obtain ⟨hn,j,hj,hit⟩ := h
  let l := (Nat.digits 10 n).reverse
  let d := fun i : ℕ => l.getD (i%l.length) 0
  have hl : 0 < l.length := by
    simpa [l, List.length_pos_iff] using (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hn.ne'
  have eqn : n = ∏ i ∈ range j, d i := by simpa [l,d] using hit
  have dm (i : ℕ) : d i ∈ Nat.digits 10 n := by
    have hi := Nat.mod_lt i hl
    have hm : d i ∈ l := by
      dsimp [d]
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem ..
    simpa [l] using hm
  have hlen : l.length ≤ j := by
    by_contra! lt
    have small := prod_le_pow_card (range j) d 9 (fun i _ => by
      have := Nat.digits_lt_base (by decide : 1 < 10) (dm i)
      omega)
    rw [← eqn, card_range] at small
    have powle := Nat.pow_le_pow_right (by decide : 0 < 10) (show j+1 ≤ l.length by omega)
    have upper := Nat.base_pow_length_digits_le 10 n (by decide) hn.ne'
    change 10^(j+1) ≤ 10^((Nat.digits 10 n).reverse.length) at powle
    rw [List.length_reverse, pow_succ] at powle
    have := Nat.pow_lt_pow_left (by decide : 9 < 10) hj.ne'
    omega
  have prefix_dvd {a b : ℕ} (hab : a≤b) :
      (∏ i ∈ range a, d i) ∣ ∏ i ∈ range b, d i :=
    prod_dvd_prod_of_subset _ _ _ (range_mono hab)
  have full : l.prod ∣ n := by
    rw [eqn, ← cycle_prod l]
    exact prefix_dvd hlen
  have nz : 0 ∉ Nat.digits 10 n := by
    intro hz
    have hp : l.prod=0 := List.prod_eq_zero (by simpa [l] using hz)
    rw [hp, zero_dvd_iff] at full
    omega
  refine ⟨?_,?_,?_⟩
  · intro hd
    apply nz
    rw [Nat.digits_def' (by decide : 1<10) hn, Nat.mod_eq_zero_of_dvd hd]
    simp
  · intro p hp hd
    rw [eqn] at hd
    obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff d).mp hd
    have pos : 0 < d i := Nat.pos_of_ne_zero fun e => nz (e ▸ dm i)
    have := Nat.le_of_dvd pos hi
    have := Nat.digits_lt_base (by decide : 1<10) (dm i)
    by_contra! big
    have : p=8 ∨ p=9 := by omega
    rcases this with rfl|rfl <;> norm_num at hp
  · let e := j/l.length
    have lo : e*l.length ≤ j := Nat.div_mul_le_self ..
    have hi : j ≤ (e+1)*l.length := by
      have hmod := Nat.mod_lt j hl
      have hjq := Nat.mod_add_div j l.length
      dsimp [e]
      rw [Nat.succ_mul, Nat.mul_comm (j/l.length)]
      omega
    have hlower := prefix_dvd lo
    have hupper := prefix_dvd hi
    change (∏ i ∈ range (e*l.length), l.getD (i%l.length) 0) ∣ _ at hlower
    change _ ∣ ∏ i ∈ range ((e+1)*l.length), l.getD (i%l.length) 0 at hupper
    rw [blocks, ← eqn] at hlower hupper
    exact ⟨e,Nat.div_pos hlen hl,by simpa [l] using hlower,by simpa [l] using hupper⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257275.main := by
  intro odds evens
  apply (odds.union evens).subset
  intro n hn
  obtain ⟨last,smooth,band⟩ := structure_of_term hn
  by_cases he : 2 ∣ n
  · right
    refine ⟨fun p hp hd => ?_,band⟩
    have h5 : ¬ 5 ∣ n := by omega
    have le := smooth p hp hd
    interval_cases p <;> norm_num at * <;> omega
  · left
    refine ⟨fun p hp hd => ?_,band⟩
    have le := smooth p hp hd
    interval_cases p <;> norm_num at * <;> omega

end OMA.R_oeis_a257275_R1
