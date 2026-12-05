import OMAReductions.R_Erdos376_erdos_376_R1

/-- No base-p digit can carry when n is doubled. -/
private theorem coprime_of_digits {p n : ℕ} (hp : p.Prime)
    (small : ∀ k, 2 * (n / p^k % p) < p) : n.centralBinom.Coprime p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have rem (k) : 2 * (n % p^k) < p^k := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Nat.mod_pow_succ, pow_succ]
      have bound := Nat.mul_le_mul_left (p^k) (Nat.succ_le_of_lt (small k))
      nlinarith
  apply Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr ?_)
  intro dvd
  apply (dvd_iff_padicValNat_ne_zero (Nat.centralBinom_pos n).ne').mp dvd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    padicValNat_choose' (b := Nat.log p (n+n)+1) (Nat.lt_succ_self _),
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ carry
  have := rem i
  omega

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, h₃, h₅, h₇⟩ := h (N+1)
  refine ⟨n, ?_, by omega⟩
  change n.centralBinom.Coprime (3*(5*7))
  repeat' apply Nat.Coprime.mul_right
  all_goals apply coprime_of_digits (by decide); intro k
  · have := h₃ k; omega
  · have := h₅ k; omega
  · have := h₇ k; omega
