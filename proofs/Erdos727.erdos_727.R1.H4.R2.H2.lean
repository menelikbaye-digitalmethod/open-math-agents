import OMAReductions.R_Erdos727_erdos_727_R1_H4_R2

-- Step Erdos727.erdos_727.R1.H4.R2.H2: hypothesis H2 of reduction Erdos727.erdos_727.R1.H4.R2
-- H2 := ∀ n i p : ℕ, p.Prime → 0 < i → 2*i < p → p ∣ n+i →   n.centralBinom.factorization p =     (n+i).factorization p + (n+i).centralBinom.factorization p

open Finset

theorem centralBinom_shift_prod (n i : ℕ) :
    (n+i).centralBinom * ∏ j ∈ range i, (n+j+1) =
      n.centralBinom * ∏ j ∈ range i, (2*(2*(n+j)+1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ, prod_range_succ]
    have h := Nat.succ_mul_centralBinom_succ (n+i)
    calc (n+(i+1)).centralBinom * ((∏ j ∈ range i, (n+j+1)) * (n+i+1))
        = ((n+i+1) * (n+i).succ.centralBinom) * ∏ j ∈ range i, (n+j+1) := by
          rw [show n+(i+1) = (n+i).succ by omega]; ring
      _ = (2*(2*(n+i)+1) * (n+i).centralBinom) * ∏ j ∈ range i, (n+j+1) := by
          rw [h]
      _ = 2*(2*(n+i)+1) * ((n+i).centralBinom * ∏ j ∈ range i, (n+j+1)) := by ring
      _ = n.centralBinom * ((∏ j ∈ range i, (2*(2*(n+j)+1))) * (2*(2*(n+i)+1))) := by
          rw [ih]; ring

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R2.H2 := by
  intro n i p hp hi h2i hd
  have key := congrArg (fun x => x.factorization p) (centralBinom_shift_prod n i)
  have hcb (m : ℕ) : m.centralBinom ≠ 0 := (Nat.centralBinom_pos m).ne'
  have hA : (∏ j ∈ range i, (n+j+1)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun j _ => by omega)
  have hB : (∏ j ∈ range i, (2*(2*(n+j)+1))) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun j _ => by omega)
  rw [Nat.factorization_mul (hcb _) hA, Nat.factorization_mul (hcb _) hB] at key
  simp only [Finsupp.add_apply] at key
  rw [Nat.factorization_prod_apply (fun j _ => by omega),
    Nat.factorization_prod_apply (fun j _ => by omega)] at key
  have hzero : ∑ j ∈ range i, (2*(2*(n+j)+1)).factorization p = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj := mem_range.mp hj
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h2 | h2
    · have := Nat.le_of_dvd (by norm_num) h2
      omega
    · have h3 : p ∣ 2*(n+i) - (2*(n+j)+1) := Nat.dvd_sub (dvd_mul_of_dvd_right hd 2) h2
      have := Nat.le_of_dvd (by omega) h3
      omega
  have hsingle : ∑ j ∈ range i, (n+j+1).factorization p = (n+i).factorization p := by
    rw [sum_eq_single (i-1)]
    · rw [show n+(i-1)+1 = n+i by omega]
    · intro j hj hne
      have hj := mem_range.mp hj
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      have h3 : p ∣ (n+i) - (n+j+1) := Nat.dvd_sub hd h
      have := Nat.le_of_dvd (by omega) h3
      omega
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  rw [hzero, hsingle] at key
  omega
