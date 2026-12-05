import OMAStatements.S_mo_51132
import Mathlib

/-! Pair the complementary summands using the carry in natural-number division. -/

private lemma paired_floors {p q i : ℕ} (cop : p.Coprime q) (hi : 0 < i) (hlt : i < q) :
    i*p/q + (q-i)*p/q = p-1 := by
  have sum : i*p + (q-i)*p = q*p := by rw [← Nat.add_mul]; congr 1; omega
  have carry : q ≤ i*p % q + ((q-i)*p) % q := by
    by_contra! small
    have h := Nat.add_mod (i*p) ((q-i)*p) q
    rw [sum,Nat.mul_mod_right,Nat.mod_eq_of_lt small] at h
    have hd : q ∣ i := cop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero (by omega))
    exact hlt.not_ge (Nat.le_of_dvd hi hd)
  have divide := Nat.add_div (a:=i*p) (b:=(q-i)*p) (by omega : 0 < q)
  rw [sum,Nat.mul_div_cancel_left _ (by omega),if_pos carry] at divide
  simpa only [Nat.add_sub_cancel] using (congrArg (fun x : ℕ => x-1) divide).symm

theorem OMA.solution : type_of% @OMA.S_mo_51132.main := by
  intro p q hp hq cop
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let f (j : ℕ) := (j+1)*p/(m+1)
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_mul,Nat.zero_div,Nat.add_zero,Nat.succ_sub_one]
  change 2 * ∑ j ∈ Finset.range m, f j = _
  rw [two_mul]
  nth_rw 2 [← Finset.sum_range_reflect f m]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _j ∈ Finset.range m, (p-1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      have e : m-1-j+1 = (m+1)-(j+1) := by omega
      simpa [f,e] using paired_floors cop (i:=j+1) (by omega) (by omega)
    _ = _ := by simp [Nat.mul_comm]
