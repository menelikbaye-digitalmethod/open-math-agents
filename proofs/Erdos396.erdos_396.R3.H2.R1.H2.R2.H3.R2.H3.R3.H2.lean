import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2_H3_R3.H2 := by
  intro k n p hp hkn hpk hdiv
  have : Fact p.Prime := ⟨hp⟩
  have two_lt : ∀ t, 0 < t → t < 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero => simp
      | succ t =>
        have ih' : t.succ < 2 ^ t.succ := ih (by omega)
        calc
          t.succ.succ ≤ 2 ^ t.succ := Nat.succ_le_of_lt ih'
          _ < 2 ^ t.succ + 2 ^ t.succ := Nat.lt_add_of_pos_left (Nat.two_pow_pos _)
          _ = 2 * 2 ^ t.succ := by rw [two_mul]
          _ = 2 ^ t.succ.succ := by
            conv_lhs => rw [Nat.mul_comm]
            exact (Nat.pow_succ 2 t.succ).symm
  have heq : ∀ i ∈ range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    have hik : i < k + 1 := mem_range.mp hi
    have hin : i < n := by omega
    have hpos : i + 1 ≠ 0 := by omega
    set e := padicValNat p (i + 1)
    have hdvd : p ^ e ∣ i + 1 := (padicValNat_dvd_iff_le hpos).mpr le_rfl
    have hnot : ¬ p ^ (e + 1) ∣ i + 1 := by
      intro h
      have : e + 1 ≤ e := (padicValNat_dvd_iff_le hpos).mp h
      omega
    have hek : e ≤ k := by
      by_contra hlt
      have he : k + 1 ≤ e := by omega
      have hpow : p ^ (k + 1) ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
      have hbase : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le _
      have hbig : k + 1 < p ^ e :=
        lt_of_lt_of_le (lt_of_lt_of_le (two_lt (k + 1) (by omega)) hbase) hpow
      have hle : p ^ e ≤ i + 1 := Nat.le_of_dvd (by omega) hdvd
      have : i + 1 ≤ k + 1 := by omega
      omega
    have hdbig : p ^ (e + 1) ∣ n + 1 :=
      Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : e + 1 ≤ k + 1)) hdiv
    set t := (i + 1) / p ^ e
    set s := (n + 1) / p ^ e
    have ht : i + 1 = p ^ e * t := (Nat.mul_div_cancel' hdvd).symm
    have hs : n + 1 = p ^ e * s :=
      (Nat.mul_div_cancel' (Nat.dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ e)) hdbig)).symm
    have hnd : ¬ p ∣ t := by
      intro hd
      obtain ⟨c, hc⟩ := hd
      have : p ^ (e + 1) ∣ i + 1 := by
        refine ⟨c, ?_⟩
        calc
          i + 1 = p ^ e * t := ht
          _ = p ^ e * (p * c) := by rw [hc]
          _ = p ^ (e + 1) * c := by rw [← Nat.mul_assoc, Nat.pow_succ]
      exact hnot this
    have hps : p ∣ s := by
      have hmul : p ^ e * p ∣ p ^ e * s := by
        rw [← Nat.pow_succ, ← hs]
        exact hdbig
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) hmul
    have hts : t ≤ s := by
      have : i + 1 ≤ n + 1 := by omega
      exact Nat.div_le_div_right this
    have hdiff : n - i = p ^ e * (s - t) := by
      have hsub : n - i = (n + 1) - (i + 1) := by
        have hin1 : i + 1 ≤ n + 1 := by omega
        calc
          n - i = (n + 1) - 1 - i := by rw [Nat.add_sub_cancel]
          _ = (n + 1) - (1 + i) := by rw [Nat.sub_sub]
          _ = (n + 1) - (i + 1) := by rw [Nat.add_comm 1 i]
      calc
        n - i = (n + 1) - (i + 1) := hsub
        _ = p ^ e * s - p ^ e * t := by rw [hs, ht]
        _ = p ^ e * (s - t) := by rw [← Nat.mul_sub]
    have hst : s - t ≠ 0 := by
      intro hz
      have : n - i = 0 := by simp [hdiff, hz]
      omega
    have hnd2 : ¬ p ∣ s - t := by
      intro hd
      have hd0 : p ∣ s - (s - t) := Nat.dvd_sub hps hd
      rw [Nat.sub_sub_self hts] at hd0
      exact hnd hd0
    calc
      padicValNat p (n - i) = padicValNat p (p ^ e * (s - t)) := by rw [hdiff]
      _ = padicValNat p (p ^ e) + padicValNat p (s - t) :=
        padicValNat.mul (by simp [hp.ne_zero]) hst
      _ = e + 0 := by
        rw [padicValNat.pow, padicValNat_self, Nat.mul_one, padicValNat.eq_zero_of_not_dvd hnd2]
      _ = padicValNat p (i + 1) := by simp [e]
  have hsum : ∑ i ∈ range (k + 1), padicValNat p (n - i) =
      ∑ i ∈ range (k + 1), padicValNat p (i + 1) :=
    sum_congr rfl heq
  have hpos : ∀ i ∈ range (k + 1), i + 1 ≠ 0 := fun _ _ => by omega
  rw [hsum, sum_congr rfl (fun i _ => (Nat.factorization_def (i + 1) hp).symm),
    ← Finsupp.finsetSum_apply, ← Nat.factorization_prod hpos,
    Finset.prod_range_add_one_eq_factorial, Nat.factorization_def _ hp]
  exact padicValNat_factorial_le p (k + 1)
