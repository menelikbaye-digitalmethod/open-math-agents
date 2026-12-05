import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

/-!
Leaf-weight obstruction for the exponent-thirteen unitary-perfect branch when
23 divides n and 11 does not divide n. Using a 3-adic weighted leaf-compression
bound with penalty t = 183/182 per factor of 3 in p + 1 and tight parent-tree
bounds on 18 small primes, the upper bound is strictly below 2.
-/

namespace E1052Exp13TwentyThree

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private lemma f3 {n : ℕ} (h : ¬ 3 ∣ n) : n.factorization 3 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h


private lemma path_bound_w (g : ℕ → ℕ) (α β : ℕ → ℚ) :
    ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < α p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, α p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → α (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, α p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hαpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => lt_of_lt_of_le (hαpos p hp) (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hαpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : 0 ≤ α q := (hαpos q hqP).le
    have key : α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, α p
        = α q * ∏ p ∈ P.erase q, α p := (Finset.mul_prod_erase P α hqP).symm
      _ ≤ α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q :=
          Finset.mul_prod_erase (P.filter (fun q => g q ∉ P)) β hqL

private lemma leaf_bound_t {m K K' r : ℕ} {N P : Finset ℕ} {t : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (ht : 1 ≤ t) (hrem : ∑ p ∈ P, (p + 1).factorization 3 ≤ r)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, (1 + 1 / (p : ℚ)) / t ^ ((p + 1).factorization 3) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ ((p + 1).factorization 3))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ ((c + 1).factorization 3) →
      ((1 + 1 / (c : ℚ)) / t ^ ((c + 1).factorization 3)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * t ^ r * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have htpos : (0 : ℚ) < t := lt_of_lt_of_le (by norm_num) ht
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  let α : ℕ → ℚ := fun p => (1 + 1 / (p : ℚ)) / t ^ ((p + 1).factorization 3)
  have hαpos : ∀ p ∈ P, 0 < α p := fun p hp => by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    exact div_pos (by positivity) (pow_pos htpos _)
  have hpath := path_bound_w g α β P.card P rfl hαpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) =
          ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) / t ^ ((g p + 1).factorization 3)
      · rw [hsp]
        have htp : (1 : ℚ) ≤ t ^ ((p + 1).factorization 3) := one_le_pow₀ ht
        have hpBnonneg : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
          have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
          exact div_nonneg (by linarith) (by linarith)
        have hbp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
          (hB p hp).2.trans (div_le_self hpBnonneg htp)
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        have hstep := (mul_le_mul_of_nonneg_left hbp h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
        have hd0 : (0 : ℚ) < t ^ ((g p + 1).factorization 3) := pow_pos htpos _
        show ((1 + 1 / ((g p : ℕ) : ℚ)) / t ^ ((g p + 1).factorization 3)) * β p ≤
          ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) / t ^ ((g p + 1).factorization 3)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hstep hd0.le
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hprod_t : ∏ p ∈ P, (1 + 1 / (p : ℚ)) =
      t ^ (∑ p ∈ P, (p + 1).factorization 3) * ∏ p ∈ P, α p := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have htd : t ^ ((p + 1).factorization 3) ≠ 0 := (pow_pos htpos _).ne'
    dsimp [α]
    field_simp
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  have htp : t ^ (∑ p ∈ P, (p + 1).factorization 3) ≤ t ^ r := pow_le_pow_right₀ ht hrem
  have hαp : (0 : ℚ) ≤ ∏ p ∈ P, α p := Finset.prod_nonneg fun p hp => (hαpos p hp).le
  have htr : (0 : ℚ) ≤ t ^ r := (pow_pos htpos r).le
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
          (t ^ (∑ p ∈ P, (p + 1).factorization 3) * ∏ p ∈ P, α p) := by rw [hprod_t]
    _ ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * (t ^ r * ∏ p ∈ P, α p) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htp hαp) hfac
    _ ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * (t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpath htr) hfac
    _ = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
          ring

private lemma prime_ge_29 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnot : p ∉ ({3, 5, 7, 11, 13, 17, 19, 23, 103, 617, 398581} : Finset ℕ)) :
    29 ≤ p := by
  by_contra hlt
  have hp29 : p < 29 := by omega
  interval_cases p <;>
    first
    | exact absurd hp (by decide)
    | exact absurd (by decide) hnot
    | exact hp2 rfl

private lemma twentythree_unique {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 23)
    (E : (2 ^ a + 1) * 262144 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 150903 * ∏ p ∈ Q, p)
    {q1 q2 : ℕ} (hq1 : q1 ∈ Q) (hq2 : q2 ∈ Q) (hd1 : 23 ∣ q1 + 1) (hd2 : 23 ∣ q2 + 1) :
    q1 = q2 := by
  by_contra hne
  have hsub : ({q1, q2} : Finset ℕ) ⊆ Q := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hq1
    · rw [Finset.mem_singleton.mp hx]; exact hq2
  have hprod_dvd : (q1 + 1) * (q2 + 1) ∣ ∏ p ∈ Q, (p + 1) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
    rwa [Finset.prod_pair hne] at this
  have h23sq : 23 ^ 2 ∣ 2 ^ (a + 1) * 150903 * ∏ p ∈ Q, p := by
    rw [← E]
    exact ((show 23 ^ 2 ∣ (q1 + 1) * (q2 + 1) by rw [sq]; exact mul_dvd_mul hd1 hd2).trans
      hprod_dvd).mul_left _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by decide : 23 ^ 2 ≠ 0) (by positivity)).mpr h23sq 23
  have h23p : Nat.Prime 23 := by decide
  have hpow : (23 ^ 2).factorization 23 = 2 := by rw [Nat.factorization_pow_self h23p]
  have h2 : (2 ^ (a + 1)).factorization 23 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 23 ∣ 2) (h23p.dvd_of_dvd_pow h))
  have hk : Nat.factorization 150903 23 = 1 := by
    have hfac : (150903 : ℕ) = 3 ^ 8 * 23 := by norm_num
    rw [hfac, Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (fun h => (by decide : ¬ 23 ∣ 3) (h23p.dvd_of_dvd_pow h)),
        Nat.Prime.factorization_self h23p]
  have hq0 : ∀ p ∈ Q, p.factorization 23 = 0 := fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ p hp).2
      ((Nat.prime_dvd_prime_iff_eq h23p (hQ p hp).1).mp h).symm)
  rw [hpow, Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      h2, hk, Nat.factorization_prod_apply hnq, Finset.sum_eq_zero hq0] at v
  omega

private lemma parent_quot_exists {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) :
    ∃ j : ℕ, 0 < j ∧ p + 1 = 2 * j * c := by
  have h2p : 2 ∣ p + 1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hcop : Nat.Coprime 2 c := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
    hc2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hc).mp h).symm
  have h2c : 2 * c ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2p hd
  obtain ⟨j, hj⟩ := h2c
  refine ⟨j, ?_, by linarith⟩
  by_contra h0
  have hj0 : j = 0 := by omega
  simp [hj0] at hj

private lemma parent_quot_two_pow {p c j : ℕ}
    (hj0 : 0 < j) (hjc : j < c) (hj23 : j < 23) (heq : p + 1 = 2 * j * c)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ≠ 23 → r ∣ p + 1 → c ≤ r)
    (h3j : ¬ 3 ∣ j) :
    ∃ k : ℕ, j = 2 ^ k := by
  apply two_pow_of_no_odd_prime
  intro r hr hr2 hrj
  have hr3 : r ≠ 3 := fun h => h3j (h ▸ hrj)
  have hrle : r ≤ j := Nat.le_of_dvd hj0 hrj
  have hr23 : r ≠ 23 := by omega
  have hrp : r ∣ p + 1 := by
    rw [heq]
    exact hrj.trans ((dvd_mul_left j 2).trans (dvd_mul_right (2 * j) c))
  have hcr : c ≤ r := hmin r hr hr2 hr3 hr23 hrp
  omega

private lemma three_dvd_of_quot {p c j : ℕ}
    (heq : p + 1 = 2 * j * c) (h3j : 3 ∣ j) : 3 ∣ p + 1 := by
  rw [heq]
  exact h3j.trans ((dvd_mul_left j 2).trans (dvd_mul_right (2 * j) c))

private lemma two_pow_cases_lt_8 {j k : ℕ} (hj : j = 2 ^ k) (hlt : j < 8) :
    j = 1 ∨ j = 2 ∨ j = 4 := by
  have hk : k < 3 := by
    by_contra h
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp [hj]

private lemma two_pow_cases_lt_16 {j k : ℕ} (hj : j = 2 ^ k) (hlt : j < 16) :
    j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 8 := by
  have hk : k < 4 := by
    by_contra h
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp [hj]

private lemma two_pow_cases_lt_23 {j k : ℕ} (hj : j = 2 ^ k) (hlt : j < 23) :
    j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 8 ∨ j = 16 := by
  have hk : k < 5 := by
    by_contra h
    have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp [hj]

private def tVal : ℚ := 183 / 182

private def βFun (p : ℕ) : ℚ :=
  if p = 3 then 1
  else if p = 7 then 1
  else if p = 31 then 26287 / 25000
  else if p = 47 then 5087 / 5000
  else if p = 53 then 12619 / 12500
  else if p = 61 then 50931 / 50000
  else if p = 71 then 50337 / 50000
  else if p = 107 then 24939 / 25000
  else if p = 127 then 50411 / 50000
  else if p = 137 then 100459 / 100000
  else if p = 191 then 49999 / 50000
  else if p = 211 then 25181 / 25000
  else if p = 283 then 100369 / 100000
  else if p = 367 then 25111 / 25000
  else if p = 421 then 12531 / 12500
  else if p = 487 then 100219 / 100000
  else if p = 547 then 100279 / 100000
  else if p = 733 then 100171 / 100000
  else if p = 751 then 100167 / 100000
  else if p = 1093 then 3128 / 3125
  else (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3)

private lemma βFun_le_of_ge {p P0 : ℕ} (hp : 2 ≤ p) (hge : P0 ≤ p) (hP0 : 2 ≤ P0)
    (hB : βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3)) :
    βFun p ≤ ((P0 : ℚ) + 1) / ((P0 : ℚ) - 1) := by
  have ht1 : (1 : ℚ) ≤ tVal := by norm_num [tVal]
  have hpBnonneg : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  exact (hB.trans (div_le_self hpBnonneg (one_le_pow₀ ht1))).trans (B_anti hP0 hge)

private lemma βFun_le_of_ge_div3 {p P0 : ℕ} (hp : 2 ≤ p) (hge : P0 ≤ p) (hP0 : 2 ≤ P0)
    (h3 : 3 ∣ p + 1)
    (hB : βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3)) :
    βFun p ≤ (((P0 : ℚ) + 1) / ((P0 : ℚ) - 1)) / tVal := by
  have ht1 : (1 : ℚ) ≤ tVal := by norm_num [tVal]
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  have hv : 1 ≤ (p + 1).factorization 3 :=
    (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
  have hpBnonneg : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  have h1 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) ≤
      (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal := by
    have hpow : tVal ≤ tVal ^ ((p + 1).factorization 3) := by
      simpa using pow_le_pow_right₀ ht1 hv
    exact div_le_div_of_nonneg_left hpBnonneg htpos hpow
  have h2 : (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ≤ (((P0 : ℚ) + 1) / ((P0 : ℚ) - 1)) / tVal :=
    div_le_div_of_nonneg_right (B_anti hP0 hge) htpos.le
  exact hB.trans (h1.trans h2)

private lemma βFun_bounds {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp7 : p ≠ 7) :
    (1 + 1 / (p : ℚ)) / tVal ^ ((p + 1).factorization 3) ≤ βFun p ∧
    βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) := by
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  by_cases h31 : p = 31
  · subst h31
    rw [f3 (n := 31 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h47 : p = 47
  · subst h47
    have hv : (47 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h53 : p = 53
  · subst h53
    have hv : (53 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h61 : p = 61
  · subst h61
    rw [f3 (n := 61 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h71 : p = 71
  · subst h71
    have hv : (71 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h107 : p = 107
  · subst h107
    have hv : (107 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h127 : p = 127
  · subst h127
    rw [f3 (n := 127 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h137 : p = 137
  · subst h137
    have hv : (137 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h191 : p = 191
  · subst h191
    have hv : (191 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h211 : p = 211
  · subst h211
    rw [f3 (n := 211 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h283 : p = 283
  · subst h283
    rw [f3 (n := 283 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h367 : p = 367
  · subst h367
    rw [f3 (n := 367 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h421 : p = 421
  · subst h421
    rw [f3 (n := 421 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h487 : p = 487
  · subst h487
    rw [f3 (n := 487 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h547 : p = 547
  · subst h547
    rw [f3 (n := 547 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h733 : p = 733
  · subst h733
    rw [f3 (n := 733 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h751 : p = 751
  · subst h751
    rw [f3 (n := 751 + 1) (by decide)]; norm_num [βFun, tVal]
  by_cases h1093 : p = 1093
  · subst h1093
    rw [f3 (n := 1093 + 1) (by decide)]; norm_num [βFun, tVal]
  have hdef : βFun p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) := by
    simp [βFun, hp3, hp7, h31, h47, h53, h61, h71, h107, h127, h137, h191, h211, h283,
      h367, h421, h487, h547, h733, h751, h1093]
  rw [hdef]
  exact ⟨div_le_div_of_nonneg_right (one_add_le_B hp.two_le) (pow_pos htpos _).le, le_rfl⟩

private lemma h4_step {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hpB : βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3))
    (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (hc7 : c ≠ 7)
    (hd : c ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 23} : Finset ℕ) → c' ∣ p + 1 → c ≤ c')
    (hne : βFun c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / tVal ^ ((c + 1).factorization 3)) :
    ((1 + 1 / (c : ℚ)) / tVal ^ ((c + 1).factorization 3)) * βFun p ≤ βFun c := by
  have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ≠ 23 → r ∣ p + 1 → c ≤ r :=
    fun r hr hr2 hr3 hr23 hrd => hmin r hr hr2 (by simp [hr3, hr23]) hrd
  obtain ⟨j, hj0, heq⟩ := parent_quot_exists hp hp2 hc hc2 hd
  by_cases h31 : c = 31
  · subst h31
    rw [f3 (n := 31 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 50931 / 50000 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 185 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hj1 : j = 1
        · have hpeq : p = 61 := by omega
          rw [hpeq]; norm_num [βFun]
        · have hpge : 123 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (31 : ℚ)) * βFun p
        ≤ (1 + 1 / (31 : ℚ)) * (50931 / 50000) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 31 := by norm_num [βFun]
  by_cases h47 : c = 47
  · subst h47
    have hv : (47 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; simp only [pow_one]
    have hbp : βFun p ≤ 100167 / 100000 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 281 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 16
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) (by omega) heq hmin' h3j
          rcases two_pow_cases_lt_16 hk hlt with rfl | rfl | rfl | rfl
          · obtain rfl : p = 93 := by omega
            norm_num at hp
          · obtain rfl : p = 187 := by omega
            norm_num at hp
          · obtain rfl : p = 375 := by omega
            norm_num at hp
          · have hpeq : p = 751 := by omega
            rw [hpeq]; norm_num [βFun]
        · have hpge : 1503 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (47 : ℚ)) / tVal) * βFun p
        ≤ ((1 + 1 / (47 : ℚ)) / tVal) * (100167 / 100000) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 47 := by norm_num [βFun, tVal]
  by_cases h53 : c = 53
  · subst h53
    have hv : (53 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
    rw [hv]
    have hbp : βFun p ≤ 25181 / 25000 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 317 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 4
        · have hcases : j = 1 ∨ j = 2 := by omega
          rcases hcases with rfl | rfl
          · obtain rfl : p = 105 := by omega
            norm_num at hp
          · have hpeq : p = 211 := by omega
            rw [hpeq]; norm_num [βFun]
        · have hpge : 423 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (53 : ℚ)) / tVal ^ 3) * βFun p
        ≤ ((1 + 1 / (53 : ℚ)) / tVal ^ 3) * (25181 / 25000) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 53 := by norm_num [βFun, tVal]
  by_cases h61 : c = 61
  · subst h61
    rw [f3 (n := 61 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 100219 / 100000 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 365 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 8
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) (by omega) heq hmin' h3j
          rcases two_pow_cases_lt_8 hk hlt with rfl | rfl | rfl
          · obtain rfl : p = 121 := by omega
            norm_num at hp
          · obtain rfl : p = 243 := by omega
            norm_num at hp
          · have hpeq : p = 487 := by omega
            rw [hpeq]; norm_num [βFun]
        · have hpge : 975 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (61 : ℚ)) * βFun p
        ≤ (1 + 1 / (61 : ℚ)) * (100219 / 100000) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 61 := by norm_num [βFun]
  by_cases h71 : c = 71
  · subst h71
    have hv : (71 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
    rw [hv]
    have hbp : βFun p ≤ 100369 / 100000 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 425 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 4
        · have hcases : j = 1 ∨ j = 2 := by omega
          rcases hcases with rfl | rfl
          · obtain rfl : p = 141 := by omega
            norm_num at hp
          · have hpeq : p = 283 := by omega
            rw [hpeq]; norm_num [βFun]
        · have hpge : 567 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (71 : ℚ)) / tVal ^ 2) * βFun p
        ≤ ((1 + 1 / (71 : ℚ)) / tVal ^ 2) * (100369 / 100000) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 71 := by norm_num [βFun, tVal]
  by_cases h107 : c = 107
  · subst h107
    have hv : (107 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
    rw [hv]
    have hbp : βFun p ≤ 214 / 213 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 641 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hj1 : j = 1
        · obtain rfl : p = 213 := by omega
          norm_num at hp
        · have hpge : 427 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (107 : ℚ)) / tVal ^ 3) * βFun p
        ≤ ((1 + 1 / (107 : ℚ)) / tVal ^ 3) * (214 / 213) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 107 := by norm_num [βFun, tVal]
  by_cases h127 : c = 127
  · subst h127
    rw [f3 (n := 127 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 2921 / 2920 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 761 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 23
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) hlt heq hmin' h3j
          rcases two_pow_cases_lt_23 hk hlt with rfl | rfl | rfl | rfl | rfl
          · obtain rfl : p = 253 := by omega
            norm_num at hp
          · obtain rfl : p = 507 := by omega
            norm_num at hp
          · obtain rfl : p = 1015 := by omega
            norm_num at hp
          · obtain rfl : p = 2031 := by omega
            norm_num at hp
          · obtain rfl : p = 4063 := by omega
            norm_num at hp
        · have hpge : 5841 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (127 : ℚ)) * βFun p
        ≤ (1 + 1 / (127 : ℚ)) * (2921 / 2920) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 127 := by norm_num [βFun]
  by_cases h137 : c = 137
  · subst h137
    have hv : (137 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; simp only [pow_one]
    have hbp : βFun p ≤ 100279 / 100000 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 821 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 4
        · have hcases : j = 1 ∨ j = 2 := by omega
          rcases hcases with rfl | rfl
          · obtain rfl : p = 273 := by omega
            norm_num at hp
          · have hpeq : p = 547 := by omega
            rw [hpeq]; norm_num [βFun]
        · have hpge : 1095 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (137 : ℚ)) / tVal) * βFun p
        ≤ ((1 + 1 / (137 : ℚ)) / tVal) * (100279 / 100000) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 137 := by norm_num [βFun, tVal]
  by_cases h191 : c = 191
  · subst h191
    have hv : (191 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; simp only [pow_one]
    have hbp : βFun p ≤ 4393 / 4392 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 1145 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 23
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) hlt heq hmin' h3j
          rcases two_pow_cases_lt_23 hk hlt with rfl | rfl | rfl | rfl | rfl
          · obtain rfl : p = 381 := by omega
            norm_num at hp
          · obtain rfl : p = 763 := by omega
            norm_num at hp
          · obtain rfl : p = 1527 := by omega
            norm_num at hp
          · obtain rfl : p = 3055 := by omega
            norm_num at hp
          · obtain rfl : p = 6111 := by omega
            norm_num at hp
        · have hpge : 8785 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (191 : ℚ)) / tVal) * βFun p
        ≤ ((1 + 1 / (191 : ℚ)) / tVal) * (4393 / 4392) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 191 := by norm_num [βFun, tVal]
  by_cases h211 : c = 211
  · subst h211
    rw [f3 (n := 211 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 12531 / 12500 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 1265 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hj1 : j = 1
        · have hpeq : p = 421 := by omega
          rw [hpeq]; norm_num [βFun]
        · have hpge : 843 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (211 : ℚ)) * βFun p
        ≤ (1 + 1 / (211 : ℚ)) * (12531 / 12500) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 211 := by norm_num [βFun]
  by_cases h283 : c = 283
  · subst h283
    rw [f3 (n := 283 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 6509 / 6508 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 1697 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 23
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) hlt heq hmin' h3j
          rcases two_pow_cases_lt_23 hk hlt with rfl | rfl | rfl | rfl | rfl
          · obtain rfl : p = 565 := by omega
            norm_num at hp
          · obtain rfl : p = 1131 := by omega
            norm_num at hp
          · obtain rfl : p = 2263 := by omega
            norm_num at hp
          · obtain rfl : p = 4527 := by omega
            norm_num at hp
          · obtain rfl : p = 9055 := by omega
            norm_num at hp
        · have hpge : 13017 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (283 : ℚ)) * βFun p
        ≤ (1 + 1 / (283 : ℚ)) * (6509 / 6508) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 283 := by norm_num [βFun]
  by_cases h367 : c = 367
  · subst h367
    rw [f3 (n := 367 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 100171 / 100000 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 2201 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hj1 : j = 1
        · have hpeq : p = 733 := by omega
          rw [hpeq]; norm_num [βFun]
        · have hpge : 1467 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (367 : ℚ)) * βFun p
        ≤ (1 + 1 / (367 : ℚ)) * (100171 / 100000) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 367 := by norm_num [βFun]
  by_cases h421 : c = 421
  · subst h421
    rw [f3 (n := 421 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 9683 / 9682 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 2525 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 23
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) hlt heq hmin' h3j
          rcases two_pow_cases_lt_23 hk hlt with rfl | rfl | rfl | rfl | rfl
          · obtain rfl : p = 841 := by omega
            norm_num at hp
          · obtain rfl : p = 1683 := by omega
            norm_num at hp
          · obtain rfl : p = 3367 := by omega
            norm_num at hp
          · obtain rfl : p = 6735 := by omega
            norm_num at hp
          · obtain rfl : p = 13471 := by omega
            norm_num at hp
        · have hpge : 19365 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (421 : ℚ)) * βFun p
        ≤ (1 + 1 / (421 : ℚ)) * (9683 / 9682) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 421 := by norm_num [βFun]
  by_cases h487 : c = 487
  · subst h487
    rw [f3 (n := 487 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 7792 / 7791 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 2921 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 16
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) (by omega) heq hmin' h3j
          rcases two_pow_cases_lt_16 hk hlt with rfl | rfl | rfl | rfl
          · obtain rfl : p = 973 := by omega
            norm_num at hp
          · obtain rfl : p = 1947 := by omega
            norm_num at hp
          · obtain rfl : p = 3895 := by omega
            norm_num at hp
          · obtain rfl : p = 7791 := by omega
            norm_num at hp
        · have hpge : 15583 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (487 : ℚ)) * βFun p
        ≤ (1 + 1 / (487 : ℚ)) * (7792 / 7791) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 487 := by norm_num [βFun]
  by_cases h547 : c = 547
  · subst h547
    rw [f3 (n := 547 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 3128 / 3125 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 3281 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hj1 : j = 1
        · have hpeq : p = 1093 := by omega
          rw [hpeq]; norm_num [βFun]
        · have hpge : 2187 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (547 : ℚ)) * βFun p
        ≤ (1 + 1 / (547 : ℚ)) * (3128 / 3125) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 547 := by norm_num [βFun]
  by_cases h733 : c = 733
  · subst h733
    rw [f3 (n := 733 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 2932 / 2931 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 4397 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 4
        · have hcases : j = 1 ∨ j = 2 := by omega
          rcases hcases with rfl | rfl
          · obtain rfl : p = 1465 := by omega
            norm_num at hp
          · obtain rfl : p = 2931 := by omega
            norm_num at hp
        · have hpge : 5863 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (733 : ℚ)) * βFun p
        ≤ (1 + 1 / (733 : ℚ)) * (2932 / 2931) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 733 := by norm_num [βFun]
  by_cases h751 : c = 751
  · subst h751
    rw [f3 (n := 751 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 3004 / 3003 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 4505 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 4
        · have hcases : j = 1 ∨ j = 2 := by omega
          rcases hcases with rfl | rfl
          · obtain rfl : p = 1501 := by omega
            norm_num at hp
          · obtain rfl : p = 3003 := by omega
            norm_num at hp
        · have hpge : 6007 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (751 : ℚ)) * βFun p
        ≤ (1 + 1 / (751 : ℚ)) * (3004 / 3003) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 751 := by norm_num [βFun]
  by_cases h1093 : c = 1093
  · subst h1093
    rw [f3 (n := 1093 + 1) (by decide)]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 25139 / 25138 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 6557 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 23
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) hlt heq hmin' h3j
          rcases two_pow_cases_lt_23 hk hlt with rfl | rfl | rfl | rfl | rfl
          · obtain rfl : p = 2185 := by omega
            norm_num at hp
          · obtain rfl : p = 4371 := by omega
            norm_num at hp
          · obtain rfl : p = 8743 := by omega
            norm_num at hp
          · obtain rfl : p = 17487 := by omega
            norm_num at hp
          · obtain rfl : p = 34975 := by omega
            norm_num at hp
        · have hpge : 50277 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (1093 : ℚ)) * βFun p
        ≤ (1 + 1 / (1093 : ℚ)) * (25139 / 25138) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 1093 := by norm_num [βFun]
  exact False.elim (hne (by simp [βFun, hc3, hc7, h31, h47, h53, h61, h71, h107, h127, h137, h191,
    h211, h283, h367, h421, h487, h547, h733, h751, h1093]))

private lemma small_three_leaves :
    ∀ q : Fin 365, 3 ∣ q.val + 1 → ¬ 23 ∣ q.val + 1 → 29 ≤ q.val → q.val.Prime →
    (∀ r ∈ (q.val + 1).primeFactors, r = 2 ∨ r = 3) →
    q.val = 47 ∨ q.val = 53 ∨ q.val = 71 ∨ q.val = 107 ∨ q.val = 191 := by
  decide +kernel

private lemma small_23_leaves :
    ∀ q : Fin 450, 23 ∣ q.val + 1 → 29 ≤ q.val → q.val.Prime →
    (∀ r ∈ (q.val + 1).primeFactors, r = 2 ∨ r = 3 ∨ r = 23) →
    q.val = 137 ∨ q.val = 367 := by
  decide +kernel

private lemma three_leaves_prod_bound (T : Finset ℕ)
    (hT : ∀ q ∈ T, q.Prime ∧ 29 ≤ q ∧ 3 ∣ q + 1 ∧ ¬ 23 ∣ q + 1 ∧
      ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3) :
    ∏ q ∈ T, βFun q ≤ βFun 47 * βFun 53 * βFun 71 := by
  classical
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  let S : Finset ℕ := {47, 53, 71}
  have hpos : ∀ q ∈ T, 0 ≤ βFun q := fun q hq => by
    obtain ⟨hp, hge, -, -, -⟩ := hT q hq
    have hlo := (βFun_bounds hp (by omega) (by omega)).1
    have hp0 : (0 : ℚ) < q := by exact_mod_cast hp.pos
    exact (div_nonneg (by positivity) (pow_pos htpos _).le).trans hlo
  have hrest : ∀ q ∈ T.filter (fun q => q ∉ S), βFun q ≤ 1 := by
    intro q hq
    obtain ⟨hqT, hnotS⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hge, h3d, hno23, hsm⟩ := hT q hqT
    by_cases hbig : 365 ≤ q
    · have hB := (βFun_bounds hp (by omega) (by omega)).2
      exact (βFun_le_of_ge_div3 hp.two_le hbig (by decide) h3d hB).trans (by norm_num [tVal])
    · have hcases := small_three_leaves ⟨q, by omega⟩ h3d hno23 hge hp hsm
      change q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 ∨ q = 191 at hcases
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hnotS (by simp [S]))
      · exact False.elim (hnotS (by simp [S]))
      · exact False.elim (hnotS (by simp [S]))
      · norm_num [βFun]
      · norm_num [βFun]
  have hsplit := Finset.prod_filter_mul_prod_filter_not T (fun q => q ∈ S) βFun
  have hsmall : ∏ q ∈ T.filter (fun q => q ∈ S), βFun q ≤ ∏ q ∈ S, βFun q := by
    refine Finset.prod_le_prod_of_subset_of_one_le (f := βFun)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun q hq _ => ?_)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num [βFun]
  have htail : ∏ q ∈ T.filter (fun q => q ∉ S), βFun q ≤ 1 :=
    Finset.prod_le_one (fun q hq => hpos q (Finset.mem_filter.mp hq).1) hrest
  have hsmall0 : 0 ≤ ∏ q ∈ T.filter (fun q => q ∈ S), βFun q :=
    Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1
  have hSval : ∏ q ∈ S, βFun q = βFun 47 * βFun 53 * βFun 71 := by
    simp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  calc ∏ q ∈ T, βFun q
      = (∏ q ∈ T.filter (fun q => q ∈ S), βFun q) * (∏ q ∈ T.filter (fun q => q ∉ S), βFun q) :=
          hsplit.symm
    _ ≤ (∏ q ∈ T.filter (fun q => q ∈ S), βFun q) * 1 :=
          mul_le_mul_of_nonneg_left htail hsmall0
    _ = ∏ q ∈ T.filter (fun q => q ∈ S), βFun q := mul_one _
    _ ≤ ∏ q ∈ S, βFun q := hsmall
    _ = βFun 47 * βFun 53 * βFun 71 := hSval

private lemma twentythree_leaves_prod_bound (L23 : Finset ℕ)
    (huniq : ∀ q1 ∈ L23, ∀ q2 ∈ L23, q1 = q2)
    (hL23 : ∀ q ∈ L23, q.Prime ∧ 29 ≤ q ∧ 23 ∣ q + 1 ∧
      ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3 ∨ r = 23) :
    ∏ q ∈ L23, βFun q ≤ βFun 137 := by
  by_cases hne : L23.Nonempty
  · obtain ⟨q, hq⟩ := hne
    have hsing : L23 = {q} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hq, fun x hx => huniq x hx q hq⟩
    rw [hsing, Finset.prod_singleton]
    obtain ⟨hp, hge, h23d, hsm⟩ := hL23 q hq
    by_cases hbig : 450 ≤ q
    · have hB := (βFun_bounds hp (by omega) (by omega)).2
      exact (βFun_le_of_ge hp.two_le hbig (by decide) hB).trans (by norm_num [βFun])
    · have hcases := small_23_leaves ⟨q, by omega⟩ h23d hge hp hsm
      change q = 137 ∨ q = 367 at hcases
      rcases hcases with rfl | rfl
      · exact le_rfl
      · norm_num [βFun]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
    norm_num [βFun]

end E1052Exp13TwentyThree

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 E1052Exp13TwentyThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro a Q hQ ha hbal hrem _ _ _
  have ht1 : (1 : ℚ) ≤ tVal := by norm_num [tVal]
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  have hge29 : ∀ p ∈ Q, 29 ≤ p := fun p hp =>
    prime_ge_29 (hQ p hp).1 (hQ p hp).2.1 (hQ p hp).2.2
  have E : (2 ^ a + 1) * 262144 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 150903 * ∏ p ∈ Q, p := by
    have h1 : 2 ^ 18 = (262144 : ℕ) := by norm_num
    have h2 : 3 ^ 8 * 23 = (150903 : ℕ) := by norm_num
    simpa [h1, ← h2, mul_assoc] using hbal
  have hB : ∀ p ∈ Q, (1 + 1 / (p : ℚ)) / tVal ^ ((p + 1).factorization 3) ≤ βFun p ∧
      βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) :=
    fun p hp => by
      have h29 := hge29 p hp
      exact βFun_bounds (hQ p hp).1 (by omega) (by omega)
  have bk : ∀ c : ℕ, c.Prime → c ∣ 150903 → c ∈ ({3, 23} : Finset ℕ) := by
    intro c hc hd
    have hfac : (150903 : ℕ) = 3 ^ 8 * 23 := by norm_num
    rw [hfac] at hd
    rcases (Nat.Prime.dvd_mul hc).mp hd with h3 | h23
    · have := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 3)).mp (hc.dvd_of_dvd_pow h3)
      simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 23)).mp h23
      simp [this]
  obtain ⟨L, hL, leaf, main⟩ := leaf_bound_t
    (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) bk (by decide) E ht1 hrem βFun hB
    (fun p hp c hc hd hmin hne => by
      have hc29 := hge29 c hc
      exact h4_step (hQ p hp).1 (hQ p hp).2.1 (hB p hp).2
        (hQ c hc).1 (hQ c hc).2.1 (by omega) (by omega) hd hmin hne)
  let L23 := L.filter (fun q => 23 ∣ q + 1)
  let L' := L.filter (fun q => ¬ 23 ∣ q + 1)
  let T := L'.filter (fun q => 3 ∣ q + 1)
  let M := L'.filter (fun q => ¬ 3 ∣ q + 1)
  have hL23sub : L23 ⊆ Q := (Finset.filter_subset _ _).trans hL
  have hTsub : T ⊆ Q := ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hL
  have hMsub : M ⊆ Q := ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hL
  have hm : ∀ q ∈ M, ∃ i, q + 1 = 2 ^ i := fun q hq => by
    obtain ⟨hqL', hno3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hno23⟩ := Finset.mem_filter.mp hqL'
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hcd
    have hcN := leaf q hqL c hcp hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
    rcases hcN with rfl | rfl
    · exact hno3 hcd
    · exact hno23 hcd
  have mB : ∏ q ∈ M, βFun q ≤ (βFun 3 * βFun 7 * βFun 31 * βFun 127) * (2048 / 2047) :=
    mersenne_bound βFun M (fun q h => (hQ q (hMsub h)).1) hm
      (fun q h => by
        have hq := hMsub h
        have hp0 : (0 : ℚ) < q := by exact_mod_cast (hQ q hq).1.pos
        have hpos : (0 : ℚ) < βFun q :=
          lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q hq).1
        have hp2 : (2 : ℚ) ≤ q := by exact_mod_cast (hQ q hq).1.two_le
        have hle : βFun q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
          (hB q hq).2.trans (div_le_self (div_nonneg (by linarith) (by linarith)) (one_le_pow₀ ht1))
        exact ⟨hpos, hle⟩)
      (by norm_num [βFun])
  have tB : ∏ q ∈ T, βFun q ≤ βFun 47 * βFun 53 * βFun 71 :=
    three_leaves_prod_bound T fun q h => by
      obtain ⟨hqL', h3d⟩ := Finset.mem_filter.mp h
      obtain ⟨hqL, hno23⟩ := Finset.mem_filter.mp hqL'
      have hqQ := hL hqL
      refine ⟨(hQ q hqQ).1, hge29 q hqQ, h3d, hno23, fun r hr => ?_⟩
      by_cases hr2 : r = 2
      · exact Or.inl hr2
      · have hrN := leaf q hqL r (Nat.prime_of_mem_primeFactors hr) hr2
          (Nat.dvd_of_mem_primeFactors hr)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrN
        rcases hrN with rfl | rfl
        · exact Or.inr rfl
        · exact False.elim (hno23 (Nat.dvd_of_mem_primeFactors hr))
  have l23B : ∏ q ∈ L23, βFun q ≤ βFun 137 :=
    twentythree_leaves_prod_bound L23
      (fun q1 hq1 q2 hq2 =>
        twentythree_unique (fun p hp => ⟨(hQ p hp).1, by have := hge29 p hp; omega⟩) E
          (hL23sub hq1) (hL23sub hq2)
          (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hq2).2)
      (fun q h => by
        obtain ⟨hqL, h23d⟩ := Finset.mem_filter.mp h
        have hqQ := hL hqL
        refine ⟨(hQ q hqQ).1, hge29 q hqQ, h23d, fun r hr => ?_⟩
        by_cases hr2 : r = 2
        · exact Or.inl hr2
        · have hrN := leaf q hqL r (Nat.prime_of_mem_primeFactors hr) hr2
            (Nat.dvd_of_mem_primeFactors hr)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hrN
          exact Or.inr hrN)
  have hprod_split : (∏ q ∈ L23, βFun q) * ((∏ q ∈ T, βFun q) * (∏ q ∈ M, βFun q)) =
      ∏ q ∈ L, βFun q := by
    rw [Finset.prod_filter_mul_prod_filter_not L' (fun q => 3 ∣ q + 1) βFun,
        Finset.prod_filter_mul_prod_filter_not L (fun q => 23 ∣ q + 1) βFun]
  rw [← hprod_split] at main
  have mpos : 0 ≤ ∏ q ∈ M, βFun q := Finset.prod_nonneg fun q h => by
    have hq := hMsub h
    have hp0 : (0 : ℚ) < q := by exact_mod_cast (hQ q hq).1.pos
    exact (div_nonneg (by positivity) (pow_pos htpos _).le).trans (hB q hq).1
  have tpos : 0 ≤ ∏ q ∈ T, βFun q := Finset.prod_nonneg fun q h => by
    have hq := hTsub h
    have hp0 : (0 : ℚ) < q := by exact_mod_cast (hQ q hq).1.pos
    exact (div_nonneg (by positivity) (pow_pos htpos _).le).trans (hB q hq).1
  have l23pos : 0 ≤ ∏ q ∈ L23, βFun q := Finset.prod_nonneg fun q h => by
    have hq := hL23sub h
    have hp0 : (0 : ℚ) < q := by exact_mod_cast (hQ q hq).1.pos
    exact (div_nonneg (by positivity) (pow_pos htpos _).le).trans (hB q hq).1
  have powlb : (2 : ℚ) ^ 17 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1 + 1 / (2 : ℚ) ^ a ≤ 131073 / 131072 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have hT0 : 0 ≤ βFun 47 * βFun 53 * βFun 71 := by norm_num [βFun]
  have hL230 : 0 ≤ βFun 137 := by norm_num [βFun]
  have hM0 : 0 ≤ (βFun 3 * βFun 7 * βFun 31 * βFun 127) * (2048 / 2047) := by norm_num [βFun]
  have upper : (1 + 1 / (2 : ℚ) ^ a) * ((262144 : ℚ) / 150903) * tVal ^ 8 *
      ((∏ q ∈ L23, βFun q) * ((∏ q ∈ T, βFun q) * (∏ q ∈ M, βFun q))) < 2 := by
    calc (1 + 1 / (2 : ℚ) ^ a) * ((262144 : ℚ) / 150903) * tVal ^ 8 *
          ((∏ q ∈ L23, βFun q) * ((∏ q ∈ T, βFun q) * (∏ q ∈ M, βFun q)))
        ≤ (131073 / 131072) * ((262144 : ℚ) / 150903) * tVal ^ 8 *
          (βFun 137 * ((βFun 47 * βFun 53 * βFun 71) *
            ((βFun 3 * βFun 7 * βFun 31 * βFun 127) * (2048 / 2047)))) := by gcongr
      _ < 2 := by norm_num [βFun, tVal]
  exact (not_lt_of_ge main) upper
