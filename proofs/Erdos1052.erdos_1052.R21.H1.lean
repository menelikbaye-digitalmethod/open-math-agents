import OMAReductions.R_Erdos1052_erdos_1052_R21

namespace A7E1052R21

lemma tele (S : Finset ℕ) (e : ℕ → ℕ) : ∀ m : ℕ, Odd m → 3 ≤ m →
    (∀ q ∈ S, Odd q ∧ m ≤ q ∧ 1 ≤ e q) →
    (m - 1) * (∏ q ∈ S, (1 + q ^ e q)) ≤ (m + 2 * S.card - 1) * (∏ q ∈ S, q ^ e q) := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro m _ _ _
    simp
  | insert a s hlt ih =>
    intro m hm hm3 hS
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    obtain ⟨hao, hma, hea⟩ := hS a (Finset.mem_insert_self a s)
    have hIH := ih (a + 2) (by
        obtain ⟨k, hk⟩ := hao
        exact ⟨k + 1, by omega⟩) (by omega) (by
      intro q hq
      obtain ⟨hqo, _, heq⟩ := hS q (Finset.mem_insert_of_mem hq)
      refine ⟨hqo, ?_, heq⟩
      have h1 := hlt q hq
      obtain ⟨k, hk⟩ := hao
      obtain ⟨j, hj⟩ := hqo
      omega)
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has]
    set P := ∏ q ∈ s, (1 + q ^ e q) with hP
    set Q := ∏ q ∈ s, q ^ e q with hQ
    set A := a ^ e a with hA
    set c := s.card with hc
    have hIH' : (a + 1) * P ≤ (a + 2 * c + 1) * Q := by
      have h1 : a + 2 - 1 = a + 1 := by omega
      have h2 : a + 2 + 2 * c - 1 = a + 2 * c + 1 := by omega
      rw [h1, h2] at hIH
      exact hIH
    have hfact1 : (1 + A) * a ≤ (a + 1) * A := by
      have : a ≤ A := Nat.le_self_pow (by omega) a
      nlinarith
    obtain ⟨u, rfl⟩ : ∃ u, m = u + 1 := ⟨m - 1, by omega⟩
    have hfact2 : u * (a + 2 * c + 1) ≤ (u + 2 * c + 2) * a := by
      nlinarith
    have hgoal : u + 1 + 2 * (c + 1) - 1 = u + 2 * c + 2 := by omega
    have hu : u + 1 - 1 = u := by omega
    rw [hgoal, hu]
    have hapos : 0 < a * (a + 1) := Nat.mul_pos (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left _ hapos
    calc a * (a + 1) * (u * ((1 + A) * P))
        = (u * (1 + A) * a) * ((a + 1) * P) := by ring
      _ ≤ (u * (1 + A) * a) * ((a + 2 * c + 1) * Q) := Nat.mul_le_mul_left _ hIH'
      _ = (u * (a + 2 * c + 1)) * ((1 + A) * a) * Q := by ring
      _ ≤ ((u + 2 * c + 2) * a) * ((a + 1) * A) * Q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hfact2 hfact1)
      _ = a * (a + 1) * ((u + 2 * c + 2) * (A * Q)) := by ring

end A7E1052R21

open A7E1052R21 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R21.H1 := by
  refine ⟨fun S e m hm hm3 hS => tele S e m hm hm3 hS, ?_⟩
  intro n hn ha4 hprod hpow
  have hn0 : n ≠ 0 := by omega
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha : 4 ≤ n.factorization 2 := by omega
  have h2n : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hsplit : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
    (Finset.mul_prod_erase _ _ h2mem).symm
  have hpsplit : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
      2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
    (Finset.mul_prod_erase _ _ h2mem).symm
  have hodd_mem : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ p % 2 = 1 ∧
      1 ≤ n.factorization p := by
    intro p hp
    have hp2 := (Finset.mem_erase.mp hp).1
    have hpf := (Finset.mem_erase.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hpf
    refine ⟨hpp, ?_, (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)⟩
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hne : (n.primeFactors.erase 2).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    rw [hE, Finset.prod_empty, mul_one] at hsplit
    have h2a : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  set pm := (n.primeFactors.erase 2).min' hne with hpm
  have hpmE : pm ∈ n.primeFactors.erase 2 := Finset.min'_mem _ hne
  obtain ⟨hpmp, hpmodd, _⟩ := hodd_mem pm hpmE
  have hpm3 : 3 ≤ pm := by
    have := hpmp.two_le
    omega
  have hmin : ∀ q ∈ n.primeFactors.erase 2, pm ≤ q := fun q hq => Finset.min'_le _ q hq
  refine ⟨pm, hpmE, hmin, ?_⟩
  have htel := tele (n.primeFactors.erase 2) n.factorization pm
    (Nat.odd_iff.mpr hpmodd) hpm3 (fun q hq => by
      obtain ⟨_, hqo, heq⟩ := hodd_mem q hq
      exact ⟨Nat.odd_iff.mpr hqo, hmin q hq, heq⟩)
  set X := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) with hX
  set Y := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p with hY
  set s := (n.primeFactors.erase 2).card with hs
  set T := 2 ^ n.factorization 2 with hT
  have hT16 : 16 ≤ T := by
    have : 2 ^ 4 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha
    simpa using this
  have hbal : (1 + T) * X = 2 * T * Y := by
    rw [← hsplit, hprod, ← hpow, hpsplit]
    ring
  have hYpos : 0 < Y := by
    rw [hY]
    exact Finset.prod_pos fun p hp => pow_pos (hodd_mem p hp).1.pos _
  obtain ⟨u, hu⟩ : ∃ u, pm = u + 1 := ⟨pm - 1, by omega⟩
  have h1 : pm - 1 = u := by omega
  have h2 : pm + 2 * s - 1 = u + 2 * s := by omega
  rw [h1, h2] at htel
  have hmul : u * (2 * T) * Y ≤ (u + 2 * s) * (1 + T) * Y := by
    calc u * (2 * T) * Y = u * (2 * T * Y) := by ring
      _ = u * ((1 + T) * X) := by rw [hbal]
      _ = (1 + T) * (u * X) := by ring
      _ ≤ (1 + T) * ((u + 2 * s) * Y) := Nat.mul_le_mul_left _ htel
      _ = (u + 2 * s) * (1 + T) * Y := by ring
  have hkey : u * (2 * T) ≤ (u + 2 * s) * (1 + T) := Nat.le_of_mul_le_mul_right hmul hYpos
  rw [h1]
  by_contra hcon
  push Not at hcon
  have hB : 34 * s + 1 ≤ 15 * u := by omega
  have hBC : (34 * s + 1) * (T - 16) ≤ 15 * u * (T - 16) := Nat.mul_le_mul_right _ hB
  have hsC : 0 ≤ s * (T - 16) := Nat.zero_le _
  obtain ⟨t, ht⟩ : ∃ t, T = t + 16 := ⟨T - 16, by omega⟩
  rw [ht] at hkey hBC
  have ht' : t + 16 - 16 = t := by omega
  rw [ht'] at hBC
  nlinarith
