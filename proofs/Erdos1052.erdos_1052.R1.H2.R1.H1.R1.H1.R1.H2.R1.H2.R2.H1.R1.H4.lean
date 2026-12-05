import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

/-!
Leaf-weight obstruction for the exponent-thirteen unitary-perfect branch when
11 and 47 divide n while 23, 31, and 43 do not divide n. Using a 3-adic weighted
leaf-compression bound with penalty t = 201/200 per factor of 3 in p + 1 and
tight parent-tree bounds on 9 small primes, the upper bound is strictly below 2
for all a >= 21, yielding padicValNat 2 n <= 20.
-/

namespace E1052Exp13ElevenFortySeven

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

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

private lemma prime_ge_53 {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hp47 : p ≠ 47) (hp43 : p ≠ 43) (hp31 : p ≠ 31) (hp23 : p ≠ 23)
    (hp29 : p ≠ 29) (hp37 : p ≠ 37) (hp41 : p ≠ 41)
    (hnot : p ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ)) :
    53 ≤ p := by
  by_contra hlt
  have hp53 : p < 53 := by omega
  interval_cases p <;>
    first
    | exact absurd hp (by decide)
    | exact absurd (by decide) hnot
    | exact hp2 rfl
    | exact hp11 rfl
    | exact hp23 rfl
    | exact hp29 rfl
    | exact hp31 rfl
    | exact hp37 rfl
    | exact hp41 rfl
    | exact hp43 rfl
    | exact hp47 rfl

private lemma three_budget_le_7 {a : ℕ} {U : Finset ℕ}
    (hU : ∀ p ∈ U, p.Prime ∧ p ≠ 3)
    (E : (2 ^ a + 1) * 2097152 * ∏ p ∈ U, (p + 1) = 2 ^ (a + 1) * 1130679 * ∏ p ∈ U, p) :
    (∑ p ∈ U, (p + 1).factorization 3) ≤ 7 := by
  have hd3 : (∏ p ∈ U, (p + 1)) ∣ 2 ^ (a + 1) * 1130679 * ∏ p ∈ U, p :=
    E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ U, p ≠ 0 := fun p hp => (hU p hp).1.ne_zero
  have hnp : (∏ p ∈ U, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hsucc : ∀ p ∈ U, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hsucc) (by positivity)).mpr hd3 3
  have hq3 : ∑ q ∈ U, q.factorization 3 = 0 := sum_eq_zero fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (hU q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hU q hq).1).mp hd).symm)
  have h23 : (2 ^ (a + 1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hk : Nat.factorization 1130679 3 = 7 := by
    have hfac : (1130679 : ℕ) = 3 ^ 7 * 517 := by norm_num
    rw [hfac, Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_three,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 517)]
  rw [Nat.factorization_prod_apply hsucc,
      Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, h23, hk, hq3] at v
  omega

private lemma fortyseven_unique {a : ℕ} {U : Finset ℕ}
    (hU : ∀ q ∈ U, q.Prime ∧ q ≠ 47)
    (E : (2 ^ a + 1) * 2097152 * ∏ p ∈ U, (p + 1) = 2 ^ (a + 1) * 1130679 * ∏ p ∈ U, p)
    {q1 q2 : ℕ} (hq1 : q1 ∈ U) (hq2 : q2 ∈ U) (hd1 : 47 ∣ q1 + 1) (hd2 : 47 ∣ q2 + 1) :
    q1 = q2 := by
  by_contra hne
  have hsub : ({q1, q2} : Finset ℕ) ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hq1
    · rw [Finset.mem_singleton.mp hx]; exact hq2
  have hprod_dvd : (q1 + 1) * (q2 + 1) ∣ ∏ p ∈ U, (p + 1) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
    rwa [Finset.prod_pair hne] at this
  have h47sq : 47 ^ 2 ∣ 2 ^ (a + 1) * 1130679 * ∏ p ∈ U, p := by
    rw [← E]
    exact ((show 47 ^ 2 ∣ (q1 + 1) * (q2 + 1) by rw [sq]; exact mul_dvd_mul hd1 hd2).trans
      hprod_dvd).mul_left _
  have hnq : ∀ p ∈ U, p ≠ 0 := fun p hp => (hU p hp).1.ne_zero
  have hnp : (∏ p ∈ U, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by decide : 47 ^ 2 ≠ 0) (by positivity)).mpr h47sq 47
  have h47p : Nat.Prime 47 := by decide
  have hpow : (47 ^ 2).factorization 47 = 2 := by rw [Nat.factorization_pow_self h47p]
  have h2 : (2 ^ (a + 1)).factorization 47 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬ 47 ∣ 2) (h47p.dvd_of_dvd_pow h))
  have hk : Nat.factorization 1130679 47 = 1 := by
    have hfac : (1130679 : ℕ) = 24057 * 47 := by norm_num
    rw [hfac, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 47 ∣ 24057),
        Nat.Prime.factorization_self h47p]
  have hq0 : ∀ p ∈ U, p.factorization 47 = 0 := fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hU p hp).2
      ((Nat.prime_dvd_prime_iff_eq h47p (hU p hp).1).mp h).symm)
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
    (hj0 : 0 < j) (hjc : j < c) (hj11 : j < 11) (heq : p + 1 = 2 * j * c)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 47 → r ∣ p + 1 → c ≤ r)
    (h3j : ¬ 3 ∣ j) :
    ∃ k : ℕ, j = 2 ^ k := by
  apply two_pow_of_no_odd_prime
  intro r hr hr2 hrj
  have hr3 : r ≠ 3 := fun h => h3j (h ▸ hrj)
  have hrle : r ≤ j := Nat.le_of_dvd hj0 hrj
  have hr11 : r ≠ 11 := by omega
  have hr47 : r ≠ 47 := by omega
  have hrp : r ∣ p + 1 := by
    rw [heq]
    exact hrj.trans ((dvd_mul_left j 2).trans (dvd_mul_right (2 * j) c))
  have hcr : c ≤ r := hmin r hr hr2 hr3 hr11 hr47 hrp
  omega

private lemma three_dvd_of_quot {p c j : ℕ}
    (heq : p + 1 = 2 * j * c) (h3j : 3 ∣ j) : 3 ∣ p + 1 := by
  rw [heq]
  exact h3j.trans ((dvd_mul_left j 2).trans (dvd_mul_right (2 * j) c))

private lemma two_pow_cases_lt_11 {j k : ℕ} (hj : j = 2 ^ k) (hlt : j < 11) :
    j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 8 := by
  have hk : k < 4 := by
    by_contra h
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp [hj]

private def tVal : ℚ := 201 / 200

private def βFun (p : ℕ) : ℚ :=
  if p = 3 then 1
  else if p = 7 then 1
  else if p = 31 then 1
  else if p = 53 then 50557 / 50000
  else if p = 71 then 10079 / 10000
  else if p = 107 then 1
  else if p = 127 then 5043 / 5000
  else if p = 131 then 12581 / 12500
  else if p = 191 then 12509 / 12500
  else if p = 211 then 3148 / 3125
  else if p = 283 then 50193 / 50000
  else if p = 421 then 5013 / 5000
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
    Nat.prime_three.factorization_pos_of_dvd (by omega) h3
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

private lemma βFun_bounds {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hp31 : p ≠ 31) :
    (1 + 1 / (p : ℚ)) / tVal ^ ((p + 1).factorization 3) ≤ βFun p ∧
    βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) := by
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  by_cases h53 : p = 53
  · subst h53
    have hv : (53 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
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
    have hv : (127 + 1 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [hv]; norm_num [βFun, tVal]
  by_cases h131 : p = 131
  · subst h131
    have hv : (131 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h191 : p = 191
  · subst h191
    have hv : (191 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; norm_num [βFun, tVal]
  by_cases h211 : p = 211
  · subst h211
    have hv : (211 + 1 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [hv]; norm_num [βFun, tVal]
  by_cases h283 : p = 283
  · subst h283
    have hv : (283 + 1 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [hv]; norm_num [βFun, tVal]
  by_cases h421 : p = 421
  · subst h421
    have hv : (421 + 1 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [hv]; norm_num [βFun, tVal]
  have hdef : βFun p = (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) := by
    simp [βFun, hp3, hp7, hp31, h53, h71, h107, h127, h131, h191, h211, h283, h421]
  rw [hdef]
  exact ⟨div_le_div_of_nonneg_right (one_add_le_B hp.two_le) (pow_pos htpos _).le, le_rfl⟩

private lemma h4_step {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hpB : βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3))
    (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (hc7 : c ≠ 7) (hc31 : c ≠ 31)
    (hd : c ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 11, 47} : Finset ℕ) → c' ∣ p + 1 → c ≤ c')
    (hne : βFun c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / tVal ^ ((c + 1).factorization 3)) :
    ((1 + 1 / (c : ℚ)) / tVal ^ ((c + 1).factorization 3)) * βFun p ≤ βFun c := by
  have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ≠ 11 → r ≠ 47 → r ∣ p + 1 → c ≤ r :=
    fun r hr hr2 hr3 hr11 hr47 hrd => hmin r hr hr2 (by simp [hr3, hr11, hr47]) hrd
  obtain ⟨j, hj0, heq⟩ := parent_quot_exists hp hp2 hc hc2 hd
  by_cases h53 : c = 53
  · subst h53
    have hv : (53 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
    rw [hv]
    have hbp : βFun p ≤ 3148 / 3125 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 317 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 4
        · have hcases : j = 1 ∨ j = 2 := by omega
          rcases hcases with rfl | rfl
          · have hpeq : p = 105 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 211 := by omega
            rw [hpeq]; norm_num [βFun]
        · have hpge : 423 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (53 : ℚ)) / tVal ^ 3) * βFun p
        ≤ ((1 + 1 / (53 : ℚ)) / tVal ^ 3) * (3148 / 3125) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 53 := by norm_num [βFun, tVal]
  by_cases h71 : c = 71
  · subst h71
    have hv : (71 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
    rw [hv]
    have hbp : βFun p ≤ 50193 / 50000 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 425 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 4
        · have hcases : j = 1 ∨ j = 2 := by omega
          rcases hcases with rfl | rfl
          · have hpeq : p = 141 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 283 := by omega
            rw [hpeq]; norm_num [βFun]
        · have hpge : 567 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (71 : ℚ)) / tVal ^ 2) * βFun p
        ≤ ((1 + 1 / (71 : ℚ)) / tVal ^ 2) * (50193 / 50000) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 71 := by norm_num [βFun, tVal]
  by_cases h107 : c = 107
  · subst h107
    have hv : (107 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
    rw [hv]
    have hbp : βFun p ≤ 428 / 427 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 641 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 4
        · have hcases : j = 1 ∨ j = 2 := by omega
          rcases hcases with rfl | rfl
          · have hpeq : p = 213 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 427 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 855 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (107 : ℚ)) / tVal ^ 3) * βFun p
        ≤ ((1 + 1 / (107 : ℚ)) / tVal ^ 3) * (428 / 427) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 107 := by norm_num [βFun, tVal]
  by_cases h127 : c = 127
  · subst h127
    have hv : (127 + 1 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [hv]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 1397 / 1396 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 761 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 11
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) hlt heq hmin' h3j
          rcases two_pow_cases_lt_11 hk hlt with rfl | rfl | rfl | rfl
          · have hpeq : p = 253 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 507 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 1015 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 2031 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 2793 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (127 : ℚ)) * βFun p
        ≤ (1 + 1 / (127 : ℚ)) * (1397 / 1396) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 127 := by norm_num [βFun]
  by_cases h131 : c = 131
  · subst h131
    have hv : (131 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; simp only [pow_one]
    have hbp : βFun p ≤ 262 / 261 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 785 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 4
        · have hcases : j = 1 ∨ j = 2 := by omega
          rcases hcases with rfl | rfl
          · have hpeq : p = 261 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpge : 523 ≤ p := by omega
            exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
        · have hpge : 1047 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (131 : ℚ)) / tVal) * βFun p
        ≤ ((1 + 1 / (131 : ℚ)) / tVal) * (262 / 261) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 131 := by norm_num [βFun, tVal]
  by_cases h191 : c = 191
  · subst h191
    have hv : (191 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [hv]; simp only [pow_one]
    have hbp : βFun p ≤ 2101 / 2100 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 1145 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 11
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) hlt heq hmin' h3j
          rcases two_pow_cases_lt_11 hk hlt with rfl | rfl | rfl | rfl
          · have hpeq : p = 381 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 763 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 1527 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 3055 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 4201 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc ((1 + 1 / (191 : ℚ)) / tVal) * βFun p
        ≤ ((1 + 1 / (191 : ℚ)) / tVal) * (2101 / 2100) :=
          mul_le_mul_of_nonneg_left hbp (by norm_num [tVal])
      _ ≤ βFun 191 := by norm_num [βFun, tVal]
  by_cases h211 : c = 211
  · subst h211
    have hv : (211 + 1 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [hv]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 5013 / 5000 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 1265 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 4
        · have hcases : j = 1 ∨ j = 2 := by omega
          rcases hcases with rfl | rfl
          · have hpeq : p = 421 := by omega
            rw [hpeq]; norm_num [βFun]
          · have hpeq : p = 843 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 1687 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (211 : ℚ)) * βFun p
        ≤ (1 + 1 / (211 : ℚ)) * (5013 / 5000) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 211 := by norm_num [βFun]
  by_cases h283 : c = 283
  · subst h283
    have hv : (283 + 1 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [hv]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 3113 / 3112 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 1697 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 11
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) hlt heq hmin' h3j
          rcases two_pow_cases_lt_11 hk hlt with rfl | rfl | rfl | rfl
          · have hpeq : p = 565 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 1131 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 2263 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 4527 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 6225 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (283 : ℚ)) * βFun p
        ≤ (1 + 1 / (283 : ℚ)) * (3113 / 3112) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 283 := by norm_num [βFun]
  by_cases h421 : c = 421
  · subst h421
    have hv : (421 + 1 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [hv]; simp only [pow_zero, div_one]
    have hbp : βFun p ≤ 4631 / 4630 := by
      by_cases h3j : 3 ∣ j
      · have hj3 : 3 ≤ j := Nat.le_of_dvd hj0 h3j
        have hpge : 2525 ≤ p := by omega
        exact (βFun_le_of_ge_div3 hp.two_le hpge (by decide) (three_dvd_of_quot heq h3j) hpB).trans
          (by norm_num [tVal])
      · by_cases hlt : j < 11
        · obtain ⟨k, hk⟩ := parent_quot_two_pow hj0 (by omega) hlt heq hmin' h3j
          rcases two_pow_cases_lt_11 hk hlt with rfl | rfl | rfl | rfl
          · have hpeq : p = 841 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 1683 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 3367 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
          · have hpeq : p = 6735 := by omega
            rw [hpeq] at hp; exact False.elim (by norm_num at hp)
        · have hpge : 9261 ≤ p := by omega
          exact (βFun_le_of_ge hp.two_le hpge (by decide) hpB).trans (by norm_num)
    calc (1 + 1 / (421 : ℚ)) * βFun p
        ≤ (1 + 1 / (421 : ℚ)) * (4631 / 4630) := mul_le_mul_of_nonneg_left hbp (by positivity)
      _ ≤ βFun 421 := by norm_num [βFun]
  exact False.elim (hne (by simp [βFun, hc3, hc7, hc31, h53, h71, h107, h127, h131, h191, h211,
    h283, h421]))

private lemma small_three_leaves :
    ∀ q : Fin 401, 3 ∣ q.val + 1 → ¬ 11 ∣ q.val + 1 → ¬ 47 ∣ q.val + 1 → 53 ≤ q.val →
    q.val.Prime → (∀ r ∈ (q.val + 1).primeFactors, r = 2 ∨ r = 3) →
    q.val = 53 ∨ q.val = 71 ∨ q.val = 107 ∨ q.val = 191 ∨ q.val = 383 := by
  decide +kernel

private lemma small_11_leaves :
    ∀ q : Fin 241, 11 ∣ q.val + 1 → 53 ≤ q.val → q.val.Prime →
    (∀ r ∈ (q.val + 1).primeFactors, r = 2 ∨ r = 3 ∨ r = 11 ∨ r = 47) →
    q.val = 131 ∨ q.val = 197 := by
  decide +kernel

private lemma small_47_leaves :
    ∀ q : Fin 751, 47 ∣ q.val + 1 → ¬ 11 ∣ q.val + 1 → 53 ≤ q.val → q.val.Prime →
    (∀ r ∈ (q.val + 1).primeFactors, r = 2 ∨ r = 3 ∨ r = 47) →
    q.val = 281 ∨ q.val = 563 := by
  decide +kernel

private lemma βFun_383_val : βFun 383 = 12800 / 12797 := by
  have hv : (383 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
  simp only [βFun, show ¬ (383 : ℕ) = 3 by decide, show ¬ (383 : ℕ) = 7 by decide,
    show ¬ (383 : ℕ) = 31 by decide, show ¬ (383 : ℕ) = 53 by decide,
    show ¬ (383 : ℕ) = 71 by decide, show ¬ (383 : ℕ) = 107 by decide,
    show ¬ (383 : ℕ) = 127 by decide, show ¬ (383 : ℕ) = 131 by decide,
    show ¬ (383 : ℕ) = 191 by decide, show ¬ (383 : ℕ) = 211 by decide,
    show ¬ (383 : ℕ) = 283 by decide, show ¬ (383 : ℕ) = 421 by decide, ↓reduceIte]
  rw [hv]
  norm_num [tVal]

private lemma three_leaves_prod_bound (T : Finset ℕ)
    (hT : ∀ q ∈ T, q.Prime ∧ 53 ≤ q ∧ 3 ∣ q + 1 ∧ ¬ 11 ∣ q + 1 ∧ ¬ 47 ∣ q + 1 ∧
      ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3) :
    ∏ q ∈ T, βFun q ≤ βFun 53 * βFun 71 * βFun 191 * βFun 383 := by
  classical
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  let S : Finset ℕ := {53, 71, 191, 383}
  have hpos : ∀ q ∈ T, 0 ≤ βFun q := fun q hq => by
    obtain ⟨hp, hge, -, -, -, -⟩ := hT q hq
    have hlo := (βFun_bounds hp (by omega) (by omega) (by omega)).1
    have hp0 : (0 : ℚ) < q := by exact_mod_cast hp.pos
    exact (div_nonneg (by positivity) (pow_pos htpos _).le).trans hlo
  have hrest : ∀ q ∈ T.filter (fun q => q ∉ S), βFun q ≤ 1 := by
    intro q hq
    obtain ⟨hqT, hnotS⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hge, h3d, hno11, hno47, hsm⟩ := hT q hqT
    by_cases hbig : 401 ≤ q
    · have hB := (βFun_bounds hp (by omega) (by omega) (by omega)).2
      exact (βFun_le_of_ge_div3 hp.two_le hbig (by decide) h3d hB).trans (by norm_num [tVal])
    · have hcases := small_three_leaves ⟨q, by omega⟩ h3d hno11 hno47 hge hp hsm
      change q = 53 ∨ q = 71 ∨ q = 107 ∨ q = 191 ∨ q = 383 at hcases
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hnotS (by simp [S]))
      · exact False.elim (hnotS (by simp [S]))
      · norm_num [βFun]
      · exact False.elim (hnotS (by simp [S]))
      · exact False.elim (hnotS (by simp [S]))
  have hsplit := Finset.prod_filter_mul_prod_filter_not T (fun q => q ∈ S) βFun
  have hsmall : ∏ q ∈ T.filter (fun q => q ∈ S), βFun q ≤ ∏ q ∈ S, βFun q := by
    refine Finset.prod_le_prod_of_subset_of_one_le (f := βFun)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun q hq _ => ?_)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · norm_num [βFun]
    · norm_num [βFun]
    · norm_num [βFun]
    · rw [βFun_383_val]; norm_num
  have htail : ∏ q ∈ T.filter (fun q => q ∉ S), βFun q ≤ 1 :=
    Finset.prod_le_one (fun q hq => hpos q (Finset.mem_filter.mp hq).1) hrest
  have hsmall0 : 0 ≤ ∏ q ∈ T.filter (fun q => q ∈ S), βFun q :=
    Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1
  have hSval : ∏ q ∈ S, βFun q = βFun 53 * βFun 71 * βFun 191 * βFun 383 := by
    simp only [S]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  calc ∏ q ∈ T, βFun q
      = (∏ q ∈ T.filter (fun q => q ∈ S), βFun q) * (∏ q ∈ T.filter (fun q => q ∉ S), βFun q) :=
          hsplit.symm
    _ ≤ (∏ q ∈ T.filter (fun q => q ∈ S), βFun q) * 1 :=
          mul_le_mul_of_nonneg_left htail hsmall0
    _ = ∏ q ∈ T.filter (fun q => q ∈ S), βFun q := mul_one _
    _ ≤ ∏ q ∈ S, βFun q := hsmall
    _ = βFun 53 * βFun 71 * βFun 191 * βFun 383 := hSval

private lemma eleven_leaves_prod_bound (L11 : Finset ℕ)
    (huniq : ∀ q1 ∈ L11, ∀ q2 ∈ L11, q1 = q2)
    (hL11 : ∀ q ∈ L11, q.Prime ∧ 53 ≤ q ∧ 11 ∣ q + 1 ∧
      ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3 ∨ r = 11 ∨ r = 47) :
    ∏ q ∈ L11, βFun q ≤ 121 / 120 := by
  by_cases hne : L11.Nonempty
  · obtain ⟨q, hq⟩ := hne
    have hsing : L11 = {q} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hq, fun x hx => huniq x hx q hq⟩
    rw [hsing, Finset.prod_singleton]
    obtain ⟨hp, hge, h11d, hsm⟩ := hL11 q hq
    by_cases hbig : 241 ≤ q
    · have hB := (βFun_bounds hp (by omega) (by omega) (by omega)).2
      exact (βFun_le_of_ge hp.two_le hbig (by decide) hB).trans (by norm_num)
    · have hcases := small_11_leaves ⟨q, by omega⟩ h11d hge hp hsm
      change q = 131 ∨ q = 197 at hcases
      rcases hcases with rfl | rfl
      · norm_num [βFun]
      · have hB := (βFun_bounds hp (by decide) (by decide) (by decide)).2
        have hv : (197 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
        rw [hv] at hB
        exact hB.trans (by norm_num [tVal])
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
    norm_num

private lemma fortyseven_leaves_prod_bound (L47 : Finset ℕ)
    (huniq : ∀ q1 ∈ L47, ∀ q2 ∈ L47, q1 = q2)
    (hL47 : ∀ q ∈ L47, q.Prime ∧ 53 ≤ q ∧ 47 ∣ q + 1 ∧ ¬ 11 ∣ q + 1 ∧
      ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3 ∨ r = 47) :
    ∏ q ∈ L47, βFun q ≤ 376 / 375 := by
  by_cases hne : L47.Nonempty
  · obtain ⟨q, hq⟩ := hne
    have hsing : L47 = {q} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hq, fun x hx => huniq x hx q hq⟩
    rw [hsing, Finset.prod_singleton]
    obtain ⟨hp, hge, h47d, hno11, hsm⟩ := hL47 q hq
    by_cases hbig : 751 ≤ q
    · have hB := (βFun_bounds hp (by omega) (by omega) (by omega)).2
      exact (βFun_le_of_ge hp.two_le hbig (by decide) hB).trans (by norm_num)
    · have hcases := small_47_leaves ⟨q, by omega⟩ h47d hno11 hge hp hsm
      change q = 281 ∨ q = 563 at hcases
      rcases hcases with rfl | rfl
      · have hB := (βFun_bounds hp (by decide) (by decide) (by decide)).2
        have hv : (281 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
        rw [hv] at hB
        exact hB.trans (by norm_num [tVal])
      · have hB := (βFun_bounds hp (by decide) (by decide) (by decide)).2
        have hv : (563 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
        rw [hv] at hB
        exact hB.trans (by norm_num [tVal])
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
    norm_num

end E1052Exp13ElevenFortySeven

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 E1052Exp13ElevenFortySeven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1.H4 := by
  classical
  refine ⟨20, fun a U _ _ hU _ hbal h11u => ?_⟩
  by_contra! hgt
  have ha : 21 ≤ a := by omega
  have ht1 : (1 : ℚ) ≤ tVal := by norm_num [tVal]
  have htpos : (0 : ℚ) < tVal := by norm_num [tVal]
  have E : (2 ^ a + 1) * 2097152 * ∏ p ∈ U, (p + 1) = 2 ^ (a + 1) * 1130679 * ∏ p ∈ U, p := by
    have h1 : 2 ^ 21 = (2097152 : ℕ) := by norm_num
    have h2 : 3 ^ 7 * 11 * 47 = (1130679 : ℕ) := by norm_num
    simpa [h1, h2] using hbal
  have bk : ∀ c : ℕ, c.Prime → c ∣ 1130679 → c ∈ ({3, 11, 47} : Finset ℕ) := by
    intro c hc hd
    have hfac : (1130679 : ℕ) = 3 ^ 7 * (11 * 47) := by norm_num
    rw [hfac] at hd
    rcases (Nat.Prime.dvd_mul hc).mp hd with h3 | h517
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3)
      simp [this]
    · rcases (Nat.Prime.dvd_mul hc).mp h517 with h11 | h47
      · have := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp h11
        simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 47)).mp h47
        simp [this]
  obtain ⟨S1, -, -, -, -, -, -, -⟩ := facts (fun p hp => ⟨(hU p hp).1, (hU p hp).2.1⟩) bk E
  have h29 : 29 ∉ U := fun h =>
    (hU 5 (S1 5 (by decide) (by decide) (by decide) 29 h (by decide))).2.2.2.2.2.2.2 (by decide)
  have h37 : 37 ∉ U := fun h =>
    (hU 19 (S1 19 (by decide) (by decide) (by decide) 37 h (by decide))).2.2.2.2.2.2.2 (by decide)
  have h41 : 41 ∉ U := fun h =>
    (hU 7 (S1 7 (by decide) (by decide) (by decide) 41 h (by decide))).2.2.2.2.2.2.2 (by decide)
  have hge53 : ∀ p ∈ U, 53 ≤ p := fun p hp =>
    prime_ge_53 (hU p hp).1 (hU p hp).2.1 (hU p hp).2.2.1 (hU p hp).2.2.2.1
      (hU p hp).2.2.2.2.1 (hU p hp).2.2.2.2.2.1 (hU p hp).2.2.2.2.2.2.1
      (fun h => h29 (h ▸ hp)) (fun h => h37 (h ▸ hp)) (fun h => h41 (h ▸ hp))
      (hU p hp).2.2.2.2.2.2.2
  have hrem : (∑ p ∈ U, (p + 1).factorization 3) ≤ 7 :=
    three_budget_le_7 (fun p hp => ⟨(hU p hp).1, by have := hge53 p hp; omega⟩) E
  have hB : ∀ p ∈ U, (1 + 1 / (p : ℚ)) / tVal ^ ((p + 1).factorization 3) ≤ βFun p ∧
      βFun p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / tVal ^ ((p + 1).factorization 3) :=
    fun p hp => by
      have h53 := hge53 p hp
      exact βFun_bounds (hU p hp).1 (by omega) (by omega) (by omega)
  obtain ⟨L, hL, leaf, main⟩ := leaf_bound_t
    (fun p hp => ⟨(hU p hp).1, (hU p hp).2.1⟩) bk (by decide) E ht1 hrem βFun hB
    (fun p hp c hc hd hmin hne => by
      have hc53 := hge53 c hc
      exact h4_step (hU p hp).1 (hU p hp).2.1 (hB p hp).2
        (hU c hc).1 (hU c hc).2.1 (by omega) (by omega) (by omega) hd hmin hne)
  let L11 := L.filter (fun q => 11 ∣ q + 1)
  let L1 := L.filter (fun q => ¬ 11 ∣ q + 1)
  let L47 := L1.filter (fun q => 47 ∣ q + 1)
  let L2 := L1.filter (fun q => ¬ 47 ∣ q + 1)
  let T := L2.filter (fun q => 3 ∣ q + 1)
  let M := L2.filter (fun q => ¬ 3 ∣ q + 1)
  have hL11sub : L11 ⊆ U := (Finset.filter_subset _ _).trans hL
  have hL1sub : L1 ⊆ L := Finset.filter_subset _ _
  have hL47sub : L47 ⊆ U := ((Finset.filter_subset _ _).trans hL1sub).trans hL
  have hL2sub : L2 ⊆ L := (Finset.filter_subset _ _).trans hL1sub
  have hTsub : T ⊆ U := ((Finset.filter_subset _ _).trans hL2sub).trans hL
  have hMsub : M ⊆ U := ((Finset.filter_subset _ _).trans hL2sub).trans hL
  have hm : ∀ q ∈ M, ∃ i, q + 1 = 2 ^ i := fun q hq => by
    obtain ⟨hqL2, hno3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL1, hno47⟩ := Finset.mem_filter.mp hqL2
    obtain ⟨hqL, hno11⟩ := Finset.mem_filter.mp hqL1
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hcd
    have hcN := leaf q hqL c hcp hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
    rcases hcN with rfl | rfl | rfl
    · exact hno3 hcd
    · exact hno11 hcd
    · exact hno47 hcd
  have mB : ∏ q ∈ M, βFun q ≤ (βFun 3 * βFun 7 * βFun 31 * βFun 127) * (2048 / 2047) :=
    mersenne_bound βFun M (fun q h => (hU q (hMsub h)).1) hm
      (fun q h => by
        have hq := hMsub h
        have hp0 : (0 : ℚ) < q := by exact_mod_cast (hU q hq).1.pos
        have hpos : (0 : ℚ) < βFun q :=
          lt_of_lt_of_le (div_pos (by positivity) (pow_pos htpos _)) (hB q hq).1
        have hp2 : (2 : ℚ) ≤ q := by exact_mod_cast (hU q hq).1.two_le
        have hle : βFun q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
          (hB q hq).2.trans (div_le_self (div_nonneg (by linarith) (by linarith)) (one_le_pow₀ ht1))
        exact ⟨hpos, hle⟩)
      (by norm_num [βFun])
  have tB : ∏ q ∈ T, βFun q ≤ βFun 53 * βFun 71 * βFun 191 * βFun 383 :=
    three_leaves_prod_bound T fun q h => by
      obtain ⟨hqL2, h3d⟩ := Finset.mem_filter.mp h
      obtain ⟨hqL1, hno47⟩ := Finset.mem_filter.mp hqL2
      obtain ⟨hqL, hno11⟩ := Finset.mem_filter.mp hqL1
      have hqU := hL hqL
      refine ⟨(hU q hqU).1, hge53 q hqU, h3d, hno11, hno47, fun r hr => ?_⟩
      by_cases hr2 : r = 2
      · exact Or.inl hr2
      · have hrN := leaf q hqL r (Nat.prime_of_mem_primeFactors hr) hr2
          (Nat.dvd_of_mem_primeFactors hr)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrN
        rcases hrN with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact False.elim (hno11 (Nat.dvd_of_mem_primeFactors hr))
        · exact False.elim (hno47 (Nat.dvd_of_mem_primeFactors hr))
  obtain ⟨q11, -, hq11u⟩ := h11u
  have l11B : ∏ q ∈ L11, βFun q ≤ 121 / 120 :=
    eleven_leaves_prod_bound L11
      (fun q1 hq1 q2 hq2 =>
        (hq11u q1 ⟨hL11sub hq1, (Finset.mem_filter.mp hq1).2⟩).trans
          (hq11u q2 ⟨hL11sub hq2, (Finset.mem_filter.mp hq2).2⟩).symm)
      (fun q h => by
        obtain ⟨hqL, h11d⟩ := Finset.mem_filter.mp h
        have hqU := hL hqL
        refine ⟨(hU q hqU).1, hge53 q hqU, h11d, fun r hr => ?_⟩
        by_cases hr2 : r = 2
        · exact Or.inl hr2
        · have hrN := leaf q hqL r (Nat.prime_of_mem_primeFactors hr) hr2
            (Nat.dvd_of_mem_primeFactors hr)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hrN
          exact Or.inr hrN)
  have l47B : ∏ q ∈ L47, βFun q ≤ 376 / 375 :=
    fortyseven_leaves_prod_bound L47
      (fun q1 hq1 q2 hq2 =>
        fortyseven_unique (fun p hp => ⟨(hU p hp).1, by have := hge53 p hp; omega⟩) E
          (hL47sub hq1) (hL47sub hq2)
          (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hq2).2)
      (fun q h => by
        obtain ⟨hqL1, h47d⟩ := Finset.mem_filter.mp h
        obtain ⟨hqL, hno11⟩ := Finset.mem_filter.mp hqL1
        have hqU := hL hqL
        refine ⟨(hU q hqU).1, hge53 q hqU, h47d, hno11, fun r hr => ?_⟩
        by_cases hr2 : r = 2
        · exact Or.inl hr2
        · have hrN := leaf q hqL r (Nat.prime_of_mem_primeFactors hr) hr2
            (Nat.dvd_of_mem_primeFactors hr)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hrN
          rcases hrN with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact False.elim (hno11 (Nat.dvd_of_mem_primeFactors hr))
          · exact Or.inr (Or.inr rfl))
  have hprod_split : (∏ q ∈ L11, βFun q) * ((∏ q ∈ L47, βFun q) *
      ((∏ q ∈ T, βFun q) * (∏ q ∈ M, βFun q))) = ∏ q ∈ L, βFun q := by
    rw [Finset.prod_filter_mul_prod_filter_not L2 (fun q => 3 ∣ q + 1) βFun,
        Finset.prod_filter_mul_prod_filter_not L1 (fun q => 47 ∣ q + 1) βFun,
        Finset.prod_filter_mul_prod_filter_not L (fun q => 11 ∣ q + 1) βFun]
  rw [← hprod_split] at main
  have nonneg_sub : ∀ S : Finset ℕ, S ⊆ U → 0 ≤ ∏ q ∈ S, βFun q := fun S hS =>
    Finset.prod_nonneg fun q h => by
      have hq := hS h
      have hp0 : (0 : ℚ) < q := by exact_mod_cast (hU q hq).1.pos
      exact (div_nonneg (by positivity) (pow_pos htpos _).le).trans (hB q hq).1
  have mpos : 0 ≤ ∏ q ∈ M, βFun q := nonneg_sub M hMsub
  have tpos : 0 ≤ ∏ q ∈ T, βFun q := nonneg_sub T hTsub
  have l47pos : 0 ≤ ∏ q ∈ L47, βFun q := nonneg_sub L47 hL47sub
  have l11pos : 0 ≤ ∏ q ∈ L11, βFun q := nonneg_sub L11 hL11sub
  have powlb : (2 : ℚ) ^ 21 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1 + 1 / (2 : ℚ) ^ a ≤ 2097153 / 2097152 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have hT0 : 0 ≤ βFun 53 * βFun 71 * βFun 191 * βFun 383 := by
    rw [βFun_383_val]; norm_num [βFun]
  have hM0 : 0 ≤ (βFun 3 * βFun 7 * βFun 31 * βFun 127) * (2048 / 2047) := by norm_num [βFun]
  have upper : (1 + 1 / (2 : ℚ) ^ a) * ((2097152 : ℚ) / 1130679) * tVal ^ 7 *
      ((∏ q ∈ L11, βFun q) * ((∏ q ∈ L47, βFun q) *
        ((∏ q ∈ T, βFun q) * (∏ q ∈ M, βFun q)))) < 2 := by
    calc (1 + 1 / (2 : ℚ) ^ a) * ((2097152 : ℚ) / 1130679) * tVal ^ 7 *
          ((∏ q ∈ L11, βFun q) * ((∏ q ∈ L47, βFun q) *
            ((∏ q ∈ T, βFun q) * (∏ q ∈ M, βFun q))))
        ≤ (2097153 / 2097152) * ((2097152 : ℚ) / 1130679) * tVal ^ 7 *
          ((121 / 120) * ((376 / 375) *
            ((βFun 53 * βFun 71 * βFun 191 * βFun 383) *
              ((βFun 3 * βFun 7 * βFun 31 * βFun 127) * (2048 / 2047))))) := by gcongr
      _ < 2 := by rw [βFun_383_val]; norm_num [βFun, tVal]
  exact (not_lt_of_ge main) upper
