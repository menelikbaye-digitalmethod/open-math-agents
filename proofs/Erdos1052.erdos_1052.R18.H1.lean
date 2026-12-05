import OMAReductions.R_Erdos1052_erdos_1052_R18

namespace A7E1052R18

lemma pow_mod3_of_two (p e : ℕ) (hp : p % 3 = 2) :
    p ^ e % 3 = if Even e then 1 else 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]
    by_cases he : Even e
    · have : ¬ Even (e + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      simp [he, this]
    · have : Even (e + 1) := by rw [Nat.even_add_one]; exact he
      simp [he, this]

lemma partA (p e : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (_he : 1 ≤ e) :
    (3 ∣ 1 + p ^ e ↔ p % 3 = 2 ∧ Odd e) := by
  have h3 : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 3 hd with h' | h'
    · omega
    · exact hp3 h'.symm
  have h12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h12 with h1 | h2
  · have hpe : p ^ e % 3 = 1 := by simp [Nat.pow_mod, h1]
    constructor
    · intro h; omega
    · rintro ⟨h, _⟩; omega
  · have hpe := pow_mod3_of_two p e h2
    by_cases hev : Even e
    · rw [if_pos hev] at hpe
      constructor
      · intro h; omega
      · rintro ⟨_, h⟩; exact absurd hev (Nat.not_even_iff_odd.mpr h)
    · rw [if_neg hev] at hpe
      constructor
      · intro _; exact ⟨h2, Nat.not_even_iff_odd.mp hev⟩
      · intro _; omega

end A7E1052R18

open A7E1052R18 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R18.H1 := by
  refine ⟨fun p e hp hp3 he => partA p e hp hp3 he, ?_⟩
  intro n hn hprod
  intro D₃
  have hn0 : n ≠ 0 := by omega
  have hsub : D₃ ⊆ n.primeFactors := fun p hp =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have hfac_lhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity)]
    simp
  have hfac_rhs : (2 * n).factorization 3 = n.factorization 3 := by
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply]
    have : (2 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    omega
  have hzero : ∀ p ∈ n.primeFactors, p ∉ D₃ →
      (1 + p ^ n.factorization p).factorization 3 = 0 := by
    intro p hpf hpD
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h3
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have he : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)
    by_cases hp3 : p = 3
    · subst hp3
      have : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 (by omega)
      have h1 : 3 ∣ 1 := (Nat.dvd_add_iff_left this).mpr h3
      omega
    · apply hpD
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp3, hpf⟩,
        (partA p _ hpp hp3 he).mp h3⟩
  have hge1 : ∀ p ∈ D₃, 1 ≤ (1 + p ^ n.factorization p).factorization 3 := by
    intro p hpD
    have hpD' := Finset.mem_filter.mp hpD
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpD'.1).1
    have hpf : p ∈ n.primeFactors := (Finset.mem_erase.mp hpD'.1).2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have he : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)
    have h3 := (partA p _ hpp hp3 he).mpr hpD'.2
    exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3
  have hbal : n.factorization 3 = ∑ p ∈ D₃, (1 + p ^ n.factorization p).factorization 3 := by
    rw [Finset.sum_subset hsub hzero, ← hfac_lhs, hprod, hfac_rhs]
  have hcard : D₃.card ≤ ∑ p ∈ D₃, (1 + p ^ n.factorization p).factorization 3 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hge1
  refine ⟨hbal, hbal ▸ hcard, ?_, ?_⟩
  · constructor
    · intro hnd
      have h0 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
      have : D₃.card = 0 := by omega
      exact Finset.card_eq_zero.mp this
    · intro hD hd
      have h1 : 1 ≤ n.factorization 3 :=
        (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp hd
      rw [hbal, hD, Finset.sum_empty] at h1
      omega
  · constructor
    · intro h1
      have hc : D₃.card ≤ 1 := by omega
      have hne : D₃.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hD
        rw [hbal, hD, Finset.sum_empty] at h1
        omega
      have hc1 : D₃.card = 1 := by
        have := Finset.card_pos.mpr hne
        omega
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hc1
      refine ⟨p₀, hp₀, ?_⟩
      rw [hbal, hp₀, Finset.sum_singleton] at h1
      exact h1
    · rintro ⟨p₀, hp₀, h1⟩
      rw [hbal, hp₀, Finset.sum_singleton]
      exact h1
