import OMAStatements.S_mo_306841

namespace MO306841Proof

open Finset ArithmeticFunction

def Sym (N : ℕ) : Prop := ∀ i, 0 < i → i < N → (Squarefree i ↔ Squarefree (N - i))

lemma R {N : ℕ} (h : Sym N) (s m : ℕ) (hs : Squarefree s) (hs0 : 0 < s) (hsN : s < N)
    (hm : 2 ≤ m) (hd : m * m ∣ N - s) : False := by
  have h1 := (h (N - s) (by omega) (by omega))
  have h2 : N - (N - s) = s := by omega
  rw [h2] at h1
  have h3 := h1.2 hs
  have := h3 m hd
  rw [Nat.isUnit_iff] at this
  omega

lemma E {N : ℕ} (h : Sym N) (p K D : ℕ) (hp : 2 ≤ p)
    (H : ∀ r ∈ Finset.range (p*p), r ≠ 0 →
      ∃ k ∈ Finset.range K, ∀ d ∈ Finset.Icc 2 D, ¬ d*d ∣ r + p*p*k)
    (hKD : K * (p*p) ≤ (D+1)*(D+1)) (hN : K*(p*p) ≤ N) : p*p ∣ N := by
  by_contra hnd
  have hpp : 0 < p*p := by positivity
  have hr0 : N % (p*p) ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hrlt : N % (p*p) < p*p := Nat.mod_lt _ hpp
  obtain ⟨k, hk, hkd⟩ := H (N % (p*p)) (Finset.mem_range.2 hrlt) hr0
  rw [Finset.mem_range] at hk
  have hdm := Nat.div_add_mod N (p*p)
  generalize hs : N % (p*p) + p*p*k = s at hkd
  have hsK : s < K * (p*p) := by
    have : p*p*(k+1) ≤ p*p*K := Nat.mul_le_mul_left _ hk
    nlinarith
  have hsq : Squarefree s := by
    intro x hx
    rw [Nat.isUnit_iff]
    by_contra hx1
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
      omega
    have hxle : x * x ≤ s := Nat.le_of_dvd (by omega) hx
    have hxD : x ≤ D := by
      by_contra hc
      have : (D+1)*(D+1) ≤ x*x := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact hkd x (Finset.mem_Icc.2 ⟨by omega, hxD⟩) hx
  refine R h s p hsq (by omega) (by omega) hp ?_
  have : N - s = p*p*(N/(p*p) - k) := by
    rw [Nat.mul_sub]
    omega
  rw [this]
  exact dvd_mul_right _ _

lemma sum_inv_sq (s : ℕ) (hs : 2 ≤ s) :
    ∑ q ∈ Finset.Icc 2 s, (1:ℚ)/((q:ℚ)*q) ≤ 3/4 - 1/s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
    have : (1:ℚ)/(((n+1:ℕ):ℚ)*((n+1:ℕ):ℚ)) ≤ 1/n - 1/((n+1:ℕ):ℚ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma card_class (N p q J : ℕ) (hp : p.Prime) (hnd : ¬ p*p ∣ N) (hJ : J * (p*p) ≤ N)
    (hq : 2 ≤ q) :
    ((Finset.Icc 1 J).filter (fun j => q*q ∣ N - j*(p*p))).card ≤ J/(q*q) + 1 := by
  have hqq : 0 < q*q := by positivity
  have key : ∀ a b, a ≤ b → b ≤ J → q*q ∣ N - a*(p*p) → q*q ∣ N - b*(p*p) →
      a/(q*q) = b/(q*q) → a = b := by
    intro a b hab hb ha' hb' hdiv
    have hbN : b*(p*p) ≤ N := le_trans (Nat.mul_le_mul_right _ hb) hJ
    have haN : a*(p*p) ≤ b*(p*p) := Nat.mul_le_mul_right _ hab
    have hsub : (N - a*(p*p)) - (N - b*(p*p)) = (b-a)*(p*p) := by
      rw [Nat.sub_mul]
      omega
    have h1 : q*q ∣ (b-a)*(p*p) := hsub ▸ Nat.dvd_sub ha' hb'
    have hpq : ¬ p ∣ q := by
      intro hpq
      apply hnd
      have h2 : p*p ∣ q*q := Nat.mul_dvd_mul hpq hpq
      have h3 : p*p ∣ N - b*(p*p) := h2.trans hb'
      have h4 : p*p ∣ b*(p*p) := dvd_mul_left _ _
      have := Nat.dvd_add h3 h4
      rwa [Nat.sub_add_cancel hbN] at this
    have hc : Nat.Coprime q p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq).symm
    have hcop : Nat.Coprime (q*q) (p*p) := by
      simpa [sq] using (hc.pow 2 2)
    have h2 : q*q ∣ b - a := hcop.dvd_of_dvd_mul_right h1
    have h3 := Nat.div_add_mod a (q*q)
    have h4 := Nat.div_add_mod b (q*q)
    have h5 : b - a < q*q := by
      have := Nat.mod_lt a hqq
      have := Nat.mod_lt b hqq
      rw [hdiv] at h3
      omega
    have := Nat.eq_zero_of_dvd_of_lt h2 h5
    omega
  rw [← Finset.card_range (J/(q*q)+1)]
  apply Finset.card_le_card_of_injOn (fun j => j/(q*q))
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.1.2)
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha hb
    rcases le_total a b with h | h
    · exact key a b h hb.1.2 ha.2 hb.2 hab
    · exact (key b a h ha.1.2 hb.2 ha.2 hab.symm).symm

lemma K {N : ℕ} (h : Sym N) (p : ℕ) (hp : p.Prime) (hN : 25 * p^4 ≤ N) : p*p ∣ N := by
  by_contra hnd
  have hp2 := hp.two_le
  have hpp : 0 < p*p := by positivity
  have hpp4 : 4 ≤ p*p := by nlinarith
  have hNpos : 0 < N := by
    have : 0 < p^4 := by positivity
    omega
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt N := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = (N-1)/(p*p) := ⟨_, rfl⟩
  have hJN : J * (p*p) ≤ N - 1 := by
    rw [hJ]
    exact Nat.div_mul_le_self _ _
  have h5 : 5*(p*p) ≤ s := by
    rw [hs, Nat.le_sqrt]
    nlinarith
  have hss : s * s ≤ N := by
    rw [hs]
    exact Nat.sqrt_le N
  have hs2 : 2 ≤ s := by omega
  have hJ4 : 4*s ≤ J := by
    rw [hJ, Nat.le_div_iff_mul_le hpp]
    have h1 : s*(5*(p*p)) ≤ s*s := Nat.mul_le_mul_left _ h5
    have h2 : 1 ≤ s*(p*p) := Nat.mul_pos (by omega) hpp
    have h3 : 4*s*(p*p) + 1 ≤ N := by nlinarith
    omega
  have hsub : Finset.Icc 1 J ⊆ (Finset.Icc 2 s).biUnion
      (fun q => (Finset.Icc 1 J).filter (fun j => q*q ∣ N - j*(p*p))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjN : j*(p*p) ≤ N - 1 := le_trans (Nat.mul_le_mul_right _ hj.2) hJN
    have hnsf : ¬ Squarefree (j*(p*p)) := by
      intro hsf
      have := hsf p (dvd_mul_left _ _)
      rw [Nat.isUnit_iff] at this
      omega
    have hjpos : 0 < j*(p*p) := Nat.mul_pos (by omega) hpp
    have h1 := h (j*(p*p)) hjpos (by omega)
    have hnsf2 : ¬ Squarefree (N - j*(p*p)) := fun hh => hnsf (h1.2 hh)
    unfold Squarefree at hnsf2
    push Not at hnsf2
    obtain ⟨q, hq, hqu⟩ := hnsf2
    rw [Nat.isUnit_iff] at hqu
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hq
      omega
    have hqle : q*q ≤ N := le_trans (Nat.le_of_dvd (by omega) hq) (Nat.sub_le _ _)
    have hqs : q ≤ s := by
      rw [hs, Nat.le_sqrt]
      exact hqle
    rw [Finset.mem_biUnion]
    exact ⟨q, Finset.mem_Icc.2 ⟨by omega, hqs⟩,
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hj, hq⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have h2 := hcard.trans Finset.card_biUnion_le
  have h3 : ∑ q ∈ Finset.Icc 2 s,
      ((Finset.Icc 1 J).filter (fun j => q*q ∣ N - j*(p*p))).card ≤
      ∑ q ∈ Finset.Icc 2 s, (J/(q*q) + 1) := by
    apply Finset.sum_le_sum
    intro q hq
    exact card_class N p q J hp hnd (by omega) (Finset.mem_Icc.1 hq).1
  have h23 := h2.trans h3
  have e1 : J + 1 - 1 = J := by omega
  rw [e1] at h23
  have h4 : (J:ℚ) ≤ ∑ q ∈ Finset.Icc 2 s, ((J:ℚ) * (1/((q:ℚ)*q)) + 1) := by
    have h23' : (J:ℚ) ≤ ((∑ q ∈ Finset.Icc 2 s, (J/(q*q) + 1) : ℕ) : ℚ) := by
      exact_mod_cast h23
    refine h23'.trans ?_
    push_cast
    apply Finset.sum_le_sum
    intro q hq
    have : ((J/(q*q) : ℕ):ℚ) ≤ (J:ℚ)/((q*q : ℕ):ℚ) := Nat.cast_div_le
    push_cast at this
    rw [mul_one_div]
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  have h6 := sum_inv_sq s hs2
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h4
  have hJq : (4:ℚ)*s ≤ J := by exact_mod_cast hJ4
  have hsq : (2:ℚ) ≤ s := by exact_mod_cast hs2
  have hc : ((s + 1 - 2 : ℕ):ℚ) = s - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hc] at h4
  have hinv : (0:ℚ) ≤ 1/s := by positivity
  have hJ0 : (0:ℚ) ≤ J := by positivity
  have h7 := mul_le_mul_of_nonneg_left h6 hJ0
  have h8 : (J:ℚ) * (3/4 - 1/s) ≤ 3/4 * J := by nlinarith [mul_nonneg hJ0 hinv]
  linarith

lemma primorial_prime_succ (m : ℕ) (hp : (m+1).Prime) :
    primorial (m+1) = (m+1) * primorial m := by
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert, if_pos hp, Finset.prod_insert (by simp)]

lemma P : ∀ n, 19 ≤ n → 25*(n+1)^4 ≤ primorial n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h38 : n < 38
    · interval_cases n <;> decide +kernel
    · obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
      have ih' := ih (n/2) (by omega) (by omega)
      have h1 : primorial p ≤ primorial n := primorial_mono (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, p = m+1 := ⟨p-1, by omega⟩
      rw [primorial_prime_succ m hp] at h1
      have h3 : primorial (n/2) ≤ primorial m := primorial_mono (by omega)
      have h4 : (n+1)^4 ≤ (2*(n/2+1))^4 := Nat.pow_le_pow_left (by omega) 4
      have h5 : (2*(n/2+1))^4 = 16*(n/2+1)^4 := by ring
      have h6 : 16 * (25*(n/2+1)^4) ≤ (m+1) * primorial m :=
        Nat.mul_le_mul (by omega) (ih'.trans h3)
      omega

theorem main_proof : ∀ L : ℕ, 2 ≤ L →
    ¬ ∀ i < L, ArithmeticFunction.moebius (1 + i) = ArithmeticFunction.moebius (L - i) := by
  intro L hL H
  have hpal : ∀ i, 0 < i → i < L+1 → moebius i = moebius (L+1-i) := by
    intro i h0 h1
    have := H (i-1) (by omega)
    have e1 : 1 + (i-1) = i := by omega
    have e2 : L - (i-1) = L+1-i := by omega
    rwa [e1, e2] at this
  have hsym : Sym (L+1) := by
    intro i h0 h1
    rw [← moebius_ne_zero_iff_squarefree, ← moebius_ne_zero_iff_squarefree, hpal i h0 h1]
  obtain ⟨N, hN⟩ : ∃ N, N = L+1 := ⟨_, rfl⟩
  rw [← hN] at hpal hsym
  have hN3 : 3 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hsign : ∀ q, q.Prime → N = q+1 → False := by
    intro q hq hNq
    have := hpal 1 (by omega) (by omega)
    have e : N - 1 = q := by omega
    rw [e, moebius_apply_one, moebius_apply_prime hq] at this
    norm_num at this
  by_cases h3 : N = 3
  · exact hsign 2 (by norm_num) h3
  by_cases h4 : N = 4
  · exact hsign 3 (by norm_num) h4
  by_cases h8 : N = 8
  · exact hsign 7 (by norm_num) h8
  have d4 : 2*2 ∣ N := E hsym 2 1 1 (by norm_num) (by decide) (by norm_num) (by omega)
  by_cases h18 : N < 18
  · have h12 : N = 12 ∨ N = 16 := by omega
    rcases h12 with h12 | h12
    · rw [h12] at hsym
      exact R hsym 3 3 (Nat.prime_three.squarefree) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [h12] at hsym
      exact R hsym 7 3 ((by norm_num : Nat.Prime 7).squarefree) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d9 : 3*3 ∣ N := E hsym 3 2 4 (by norm_num) (by decide) (by norm_num) (by omega)
  by_cases h75 : N < 75
  · have h36 : N = 36 ∨ N = 72 := by omega
    rcases h36 with h36 | h36
    · rw [h36] at hsym
      exact R hsym 11 5 ((by norm_num : Nat.Prime 11).squarefree) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · rw [h36] at hsym
      exact R hsym 47 5 ((by norm_num : Nat.Prime 47).squarefree) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d25 : 5*5 ∣ N := E hsym 5 3 8 (by norm_num) (by decide +kernel) (by norm_num) (by omega)
  have h900 : 900 ≤ N := by omega
  have b7 : 6 * (7*7) ≤ N := by omega
  have b11 : 6 * (11*11) ≤ N := by omega
  have d49 : 7*7 ∣ N :=
    E hsym 7 6 17 (by norm_num) (by decide +kernel) (by norm_num) b7
  have d121 : 11*11 ∣ N :=
    E hsym 11 6 26 (by norm_num) (by decide +kernel) (by norm_num) b11
  have e36 : 4 * 9 ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 9) d4 d9
  have e900 : 36 * 25 ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 36 25) e36 d25
  have e44100 : 900 * 49 ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 900 49) e900 d49
  have e5336100 : 44100 * 121 ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 44100 121) e44100 d121
  have hbig0 := Nat.le_of_dvd hNpos e5336100
  clear d4 d9 d25 d49 d121 e36 e900 e44100 e5336100
  have hbig : 4862025 ≤ N := by omega
  have asc : ∀ n, 21 ≤ n → 25 * n^4 ≤ N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      have hdvd : primorial n ∣ N := by
        unfold primorial
        apply Finset.prod_primes_dvd
        · intro a ha
          exact (Finset.mem_filter.1 ha).2.prime
        · intro a ha
          have hap := (Finset.mem_filter.1 ha).2
          have han : a ≤ n := by
            have := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
            omega
          have h25 : 25 * a^4 ≤ N :=
            le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left han 4)) ih
          exact (dvd_mul_right a a).trans (K hsym a hap h25)
      have hle := Nat.le_of_dvd (by omega) hdvd
      exact (P n (by omega)).trans hle
  have h1 := asc N (by omega)
  have h2 : N ≤ N^4 := Nat.le_self_pow (by norm_num) N
  omega

end MO306841Proof

theorem OMA.solution : type_of% @OMA.S_mo_306841.main := MO306841Proof.main_proof
