import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1

-- Problem: Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H3
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H3 := by
  intro n hn hodd
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hbal
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha1 : 1 ≤ padicValNat 2 n := by obtain ⟨k, hk⟩ := hodd; omega
  have hRS_disj : Disjoint R S :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
  let O := n.primeFactors.filter (fun p => p ≠ 2)
  have hO_eq : O = R ∪ S := by
    ext p
    simp only [O, R, S, Finset.mem_filter, Finset.mem_union]
    by_cases h1 : n.factorization p = 1 <;> simp [h1]
  have h2_mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]; omega
  have hpf_eq : n.primeFactors = insert 2 (R ∪ S) := by
    rw [← hO_eq]
    ext p
    simp only [O, Finset.mem_insert, Finset.mem_filter]
    by_cases hp2 : p = 2
    · subst hp2; simp [h2_mem]
    · simp [hp2]
  have h2_not_RS : 2 ∉ R ∪ S := by rw [← hO_eq]; simp [O]
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have hprod_eq := Nat.factorization_prod_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hprod_eq
    exact hprod_eq
  have hS_prod2 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hn_split : n = 2 ^ padicValNat 2 n * ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hself.symm
      _ = 2 ^ n.factorization 2 * ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
        rw [hpf_eq, Finset.prod_insert h2_not_RS, Finset.prod_union hRS_disj, hS_prod2]
      _ = 2 ^ padicValNat 2 n * ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by rw [hfac2]
  have hodd_part : n / 2 ^ padicValNat 2 n = (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
    have h2pos : 0 < 2 ^ padicValNat 2 n := by positivity
    calc n / 2 ^ padicValNat 2 n
        = (2 ^ padicValNat 2 n * ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p))) / 2 ^ padicValNat 2 n :=
          congrArg (· / 2 ^ padicValNat 2 n) hn_split
      _ = (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := Nat.mul_div_cancel_left _ h2pos
  refine ⟨?_, ?_⟩
  · have hdvd_prod : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      rw [hodd_part]
      refine ⟨(∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)), ?_⟩
      linarith
    have hcop2 : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      intro hd
      have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ (2 ^ padicValNat 2 n + 1) - 2 ^ padicValNat 2 n := Nat.dvd_sub hd h2pow
      simp at h1
    exact (hcop2.pow_right _).dvd_of_dvd_mul_left hdvd_prod
  · intro q hq
    have hq_dvd_rhs : q ^ n.factorization q ∣
        2 ^ (padicValNat 2 n + 1) * (∏ r ∈ R, r ^ n.factorization r) * (∏ p ∈ S, p) := by
      have h2 : q ^ n.factorization q ∣ ∏ r ∈ R, r ^ n.factorization r :=
        Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _
    rw [← hbal] at hq_dvd_rhs
    have hsplit : (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) =
        (1 + q ^ n.factorization q) *
        ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) := by
      rw [← Finset.mul_prod_erase R (fun r => 1 + r ^ n.factorization r) hq]
      ring
    rw [hsplit] at hq_dvd_rhs
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      rw [add_comm, Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    exact hcop.dvd_of_dvd_mul_left hq_dvd_rhs
