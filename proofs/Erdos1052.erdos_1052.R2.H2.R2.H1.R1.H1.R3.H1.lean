import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3
import Mathlib

namespace OMA.Helpers

theorem e1052r3_pow_bound (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    m * (1+m)^n + m^n ≤ m^(n+1) + 2^n * m^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1+m) n, pow_succ m (n+1), pow_succ 2 n, pow_succ m n]
    rw [pow_succ m n] at ih
    obtain ⟨C', hC'⟩ : ∃ C', 2^n = C' + 1 := ⟨2^n - 1, by have := @Nat.one_le_two_pow n; omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hC'] at ih ⊢
    generalize (1 + (m'+1))^n = A at ih ⊢
    generalize (m'+1)^n = B at ih ⊢
    nlinarith [Nat.mul_le_mul_left (1 + (m'+1)) ih, Nat.zero_le (C' * m' * B)]

theorem e1052r3_min_bound (X : Finset ℕ) (P Q : ℕ) (hP : 0 < P) (hX : ∀ x ∈ X, 0 < x)
    (heq : P * ∏ x ∈ X, (1+x) = Q * ∏ x ∈ X, x) (m : ℕ) (hmX : m ∈ X)
    (hmin : ∀ x ∈ X, m ≤ x) : m ≤ P * 2^X.card := by
  have hne : X.Nonempty := ⟨m, hmX⟩
  have hm : 1 ≤ m := hX m hmX
  have hprodpos : 0 < ∏ x ∈ X, x := Finset.prod_pos hX
  have hlt : ∏ x ∈ X, x < ∏ x ∈ X, (1+x) :=
    Finset.prod_lt_prod_of_nonempty hX (fun x _ => by omega) hne
  have hPQ : P + 1 ≤ Q := by
    by_contra h
    have hQP : Q ≤ P := by omega
    have h1 : Q * ∏ x ∈ X, x ≤ P * ∏ x ∈ X, x := Nat.mul_le_mul_right _ hQP
    have h2 : P * ∏ x ∈ X, x < P * ∏ x ∈ X, (1+x) := Nat.mul_lt_mul_of_pos_left hlt hP
    omega
  have hkey : m^X.card * ∏ x ∈ X, (1+x) ≤ (1+m)^X.card * ∏ x ∈ X, x := by
    have e1 : m^X.card * ∏ x ∈ X, (1+x) = ∏ x ∈ X, (m*(1+x)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have e2 : (1+m)^X.card * ∏ x ∈ X, x = ∏ x ∈ X, ((1+m)*x) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [e1, e2]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro x hx
    have := hmin x hx
    nlinarith
  have hstep : (P+1) * m^X.card ≤ P * (1+m)^X.card := by
    have h4 : (P+1) * m^X.card * ∏ x ∈ X, x ≤ P * (1+m)^X.card * ∏ x ∈ X, x := by
      calc (P+1) * m^X.card * ∏ x ∈ X, x ≤ Q * m^X.card * ∏ x ∈ X, x :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hPQ)
        _ = m^X.card * (Q * ∏ x ∈ X, x) := by ring
        _ = m^X.card * (P * ∏ x ∈ X, (1+x)) := by rw [heq]
        _ = P * (m^X.card * ∏ x ∈ X, (1+x)) := by ring
        _ ≤ P * ((1+m)^X.card * ∏ x ∈ X, x) := Nat.mul_le_mul_left _ hkey
        _ = P * (1+m)^X.card * ∏ x ∈ X, x := by ring
    exact Nat.le_of_mul_le_mul_right h4 hprodpos
  have hb := e1052r3_pow_bound m hm X.card
  have hmn : 0 < m^X.card := pow_pos hm _
  have h5 : m * m^X.card ≤ P * 2^X.card * m^X.card := by
    rw [pow_succ] at hb
    generalize (1+m)^X.card = A at hb hstep
    generalize m^X.card = B at hb hstep hmn ⊢
    generalize 2^X.card = C at hb ⊢
    nlinarith [Nat.mul_le_mul_left P hb, Nat.mul_le_mul_right m hstep]
  exact Nat.le_of_mul_le_mul_right h5 hmn

theorem e1052r3_bounded (L : ℕ) : ∀ N : ℕ, ∃ M : ℕ, ∀ (X : Finset ℕ) (P Q : ℕ),
    0 < P → P ≤ N → Q ≤ N → X.card ≤ L → (∀ x ∈ X, 0 < x) →
    P * ∏ x ∈ X, (1+x) = Q * ∏ x ∈ X, x → ∀ x ∈ X, x ≤ M := by
  induction L with
  | zero =>
    intro N
    refine ⟨0, ?_⟩
    intro X P Q _ _ _ hc _ _ x hx
    have hXe : X = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    simp [hXe] at hx
  | succ L ih =>
    intro N
    obtain ⟨M', hM'⟩ := ih (N * (1 + N * 2^(L+1)))
    refine ⟨max (N * 2^(L+1)) M', ?_⟩
    intro X P Q hP hPN hQN hc hX heq x hx
    have hne : X.Nonempty := ⟨x, hx⟩
    obtain ⟨m, hmX, hmin⟩ := Finset.exists_min_image X id hne
    have hmb : m ≤ P * 2^X.card :=
      e1052r3_min_bound X P Q hP hX heq m hmX (fun y hy => hmin y hy)
    have hmN : m ≤ N * 2^(L+1) :=
      le_trans hmb (Nat.mul_le_mul hPN (Nat.pow_le_pow_right (by norm_num) hc))
    by_cases hxm : x = m
    · subst hxm
      exact le_trans hmN (le_max_left _ _)
    · have hxe : x ∈ X.erase m := Finset.mem_erase.mpr ⟨hxm, hx⟩
      have hce : (X.erase m).card ≤ L := by
        rw [Finset.card_erase_of_mem hmX]
        omega
      have heq' : (P * (1+m)) * ∏ y ∈ X.erase m, (1+y) = (Q * m) * ∏ y ∈ X.erase m, y := by
        have e1 := Finset.mul_prod_erase X (fun y => 1+y) hmX
        have e2 := Finset.mul_prod_erase X (fun y => y) hmX
        rw [mul_assoc, e1, mul_assoc, e2]
        exact heq
      have hP' : 0 < P * (1+m) := Nat.mul_pos hP (by omega)
      have hP'N : P * (1+m) ≤ N * (1 + N * 2^(L+1)) := Nat.mul_le_mul hPN (by omega)
      have hQ'N : Q * m ≤ N * (1 + N * 2^(L+1)) := by
        have : m ≤ 1 + N * 2^(L+1) := by omega
        exact Nat.mul_le_mul hQN this
      have hX' : ∀ y ∈ X.erase m, 0 < y := fun y hy => hX y (Finset.mem_of_mem_erase hy)
      exact le_trans (hM' (X.erase m) _ _ hP' hP'N hQ'N hce hX' heq' x hxe) (le_max_right _ _)

theorem e1052r3_u_split (c a : ℕ) (hc : Odd c) (ha : a ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) =
      (1+2^a) * ∏ q ∈ c.primeFactors, (1+q^c.factorization q) := by
  have h2c : ¬ 2 ∣ c := by
    rintro ⟨k, rfl⟩
    exact (Nat.not_odd_iff_even.mpr (even_two_mul k)) hc
  have hcop : Nat.Coprime (2^a) c := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hc)
  have hf : (2^a*c).factorization = (2^a).factorization + c.factorization :=
    Nat.factorization_mul_of_coprime hcop
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors,
    Nat.primeFactors_prime_pow ha Nat.prime_two, Finset.prod_singleton]
  congr 1
  · rw [hf, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd h2c, add_zero, add_comm]
  · apply Finset.prod_congr rfl
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqc : q ∣ c := Nat.dvd_of_mem_primeFactors hq
    have hq2 : ¬ q ∣ 2^a := by
      intro h
      have h' : q ∣ 2 := hqp.dvd_of_dvd_pow h
      have : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h'
      exact h2c (this ▸ hqc)
    rw [hf, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq2, zero_add]

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3.H1 := by
  intro c hc _hpow K
  obtain ⟨M, hM⟩ := OMA.Helpers.e1052r3_bounded (K+1)
    ((∏ q ∈ c.primeFactors, (1+q^c.factorization q)) + 2*c)
  refine ⟨M, ?_⟩
  intro a S
  dsimp only
  intro ha _hcard hK _hsub hS heq
  have ha0 : a ≠ 0 := by omega
  rw [OMA.Helpers.e1052r3_u_split c a hc ha0] at heq
  have hvpos : 0 < ∏ q ∈ c.primeFactors, (1+q^c.factorization q) :=
    Finset.prod_pos (fun q _ => by positivity)
  have hnot : 2^a ∉ S := by
    intro h
    exact (hS _ h).2 (Dvd.intro c rfl)
  have hX : ∀ x ∈ insert (2^a) S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]; positivity
    · exact (hS x h).1.pos
  have heqX : (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * ∏ x ∈ insert (2^a) S, (1+x)
      = (2*c) * ∏ x ∈ insert (2^a) S, x := by
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot]
    calc (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * ((1+2^a) * ∏ x ∈ S, (1+x))
        = (1+2^a) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) * ∏ x ∈ S, (1+x) := by ring
      _ = (2*(2^a*c)) * ∏ x ∈ S, x := heq
      _ = (2*c) * (2^a * ∏ x ∈ S, x) := by ring
  have hcardX : (insert (2^a) S).card ≤ K+1 := by
    rw [Finset.card_insert_of_notMem hnot]
    omega
  have h2a : 2^a ≤ M := hM _ _ (2*c) hvpos (by omega) (by omega) hcardX hX heqX (2^a)
    (Finset.mem_insert_self _ _)
  exact le_trans (Nat.lt_two_pow_self).le h2a
-- Re-run after the statement or reduction merged upstream.
