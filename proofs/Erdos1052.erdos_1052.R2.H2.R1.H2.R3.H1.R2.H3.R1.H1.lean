import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H3_R1
/- References:
S. W. Graham, Unitary perfect numbers with squarefree odd part, 1989, Lemmas 1–2, https://www.fq.math.ca/Scanned/27-4/graham.pdf
Repository reduction Erdos1052.erdos_1052.R2.H2.R1, Graham1052 chain and Mersenne estimates.
Repository reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R2.H1.R2, child selection and product normalization.
-/

namespace OMA.SinglePrimeChain
open Finset
open scoped BigOperators

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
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
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

private theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


private def weight (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ weight p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by linarith) (by linarith)

private theorem mersenne_product (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ ∃ e : ℕ, p + 1 = 2 ^ e) :
    (∏ p ∈ L, weight p) ≤ 64 / 21 := by
  classical
  have hsmall : L.filter (fun p => p < 31) ⊆ ({3, 7} : Finset ℕ) := by
    intro p hp
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, e, he⟩ := hL p hmem
    have hcases := mersenne_small hprime he (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsmall_prod : (∏ p ∈ L.filter (fun p => p < 31), weight p) ≤ 8 / 3 := by
    calc
      _ ≤ ∏ p ∈ ({3, 7} : Finset ℕ), weight p := by
        apply Finset.prod_le_prod_of_subset_of_one_le hsmall
        · intro p hp
          exact weight_nonneg (hL p (Finset.mem_filter.mp hp).1).1.two_le
        · intro p hp _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> norm_num [weight]
      _ = _ := by rw [Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num [weight]
  let T := L.filter (fun p => ¬ p < 31)
  have ht_low (p : ℕ) (hp : p ∈ T) : 31 ≤ p := by
    exact Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have ht_gap (p : ℕ) (hp : p ∈ T) (r : ℕ) (hr : r ∈ T) (hpr : p < r) : 2 * p + 1 ≤ r := by
    obtain ⟨_, e, he⟩ := hL p (Finset.mem_filter.mp hp).1
    obtain ⟨_, f, hf⟩ := hL r (Finset.mem_filter.mp hr).1
    have hef : e < f := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show e + 1 ≤ f by omega)
    rw [pow_succ] at hpow
    omega
  have htail : (∏ p ∈ T, weight p) ≤ 8 / 7 := by
    have h := tail_bound T.card T 31 rfl (by decide) ht_low ht_gap
    exact h.trans (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => p < 31) weight]
  calc
    _ ≤ (8 / 3 : ℚ) * (8 / 7) :=
      mul_le_mul hsmall_prod htail
        (Finset.prod_nonneg fun p hp => weight_nonneg (hL p (Finset.mem_filter.mp hp).1).1.two_le)
        (by norm_num)
    _ = _ := by norm_num

private theorem supplier_count {r : ℕ} (hr : r.Prime) (T : Finset ℕ) :
    (T.filter (fun p => r ∣ p + 1)).card ≤ ∑ p ∈ T, (p + 1).factorization r := by
  let U := T.filter (fun p => r ∣ p + 1)
  have h : U.card ≤ ∑ p ∈ U, (p + 1).factorization r := by
    simpa using Finset.sum_le_sum (s := U) (f := fun _ => 1)
      (g := fun p => (p + 1).factorization r)
      (fun p hp => hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) (Finset.mem_filter.mp hp).2)
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _))

private theorem prime_product_valuation {r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  have hz (p : ℕ) (hp : p ∈ S) (hne : r ≠ p) : p.factorization r = 0 := by
    rw [← pow_one p, (hS p hp).factorization_pow, Finsupp.single_eq_of_ne hne]
  by_cases hr : r ∈ S
  · rw [if_pos hr, ← Finset.add_sum_erase S (fun p => p.factorization r) hr,
      Finset.sum_eq_zero (fun p hp => hz p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp).symm),
      add_zero]
    exact (hS r hr).factorization_self
  · rw [if_neg hr]
    exact Finset.sum_eq_zero fun p hp => hz p hp (fun h => hr (h ▸ hp))

private theorem balance_valuation {N m q j r : ℕ} {S : Finset ℕ}
    (hN : N ≠ 0) (hq : q.Prime) (hr : r ≠ 2) (hS : ∀ p ∈ S, p.Prime)
    (hbal : N * (∏ p ∈ S, (p + 1)) = 2 ^ m * q ^ j * ∏ p ∈ S, p) :
    N.factorization r + (∑ p ∈ S, (p + 1).factorization r) =
      (if r = q then j else 0) + (if r ∈ S then 1 else 0) := by
  have hS0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hP0 : (∏ p ∈ S, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have h2 : (2 : ℕ) ^ m ≠ 0 := (Nat.two_pow_pos _).ne'
  have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have h := congrArg (fun n : ℕ => n.factorization r) hbal
  change (N * ∏ p ∈ S, (p + 1)).factorization r =
    (2 ^ m * q ^ j * ∏ p ∈ S, p).factorization r at h
  rw [Nat.factorization_mul hN hP0, Nat.factorization_mul (mul_ne_zero h2 hqj) hS0,
    Nat.factorization_mul h2 hqj] at h
  simp only [Finsupp.add_apply] at h
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p : ∀ p ∈ S, p + 1 ≠ 0),
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr, zero_add,
    hq.factorization_pow, prime_product_valuation hS] at h
  by_cases he : r = q
  · subst r
    simpa only [if_true, if_pos rfl, Finsupp.single_eq_same] using h
  · simpa only [if_neg he, Finsupp.single_eq_of_ne he] using h

private theorem forest_product {q j : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hclosed : ∀ p ∈ S, ∀ r, r.Prime → r ≠ 2 → r ≠ q → r ∣ p + 1 → r ∈ S)
    (hunique : ∀ r ∈ S, ∀ p ∈ S, ∀ t ∈ S, r ∣ p + 1 → r ∣ t + 1 → p = t)
    (hcount : (S.filter fun p => q ∣ p + 1).card ≤ j) :
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤ (64 / 21) * ((q : ℚ) / ((q : ℚ) - 1)) ^ j := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({q} : Finset ℕ)
  let L := S.filter fun p => g p ∉ S
  let C := L.filter fun p => q ∣ p + 1
  have hchain : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ L, weight p := by
    apply path_bound g weight S.card S rfl (fun p hp => (hS p hp).1.pos)
    · intro p hp hc
      have h := two_mul_le (hS _ hc).1 (hS _ hc).2 (hS p hp).1 (hS p hp).2 (hg p).1
      have := (hS _ hc).1.two_le
      omega
    · intro p hp t ht hc he
      exact hunique _ hc p hp t ht (hg p).1 (he ▸ (hg t).1)
    · exact fun p hp => one_add_le_B (hS p hp).1.two_le
    · intro p hp hc
      exact B_step (hS _ hc).1.two_le
        (two_mul_le (hS _ hc).1 (hS _ hc).2 (hS p hp).1 (hS p hp).2 (hg p).1)
  have hm : (∏ p ∈ L.filter (fun p => ¬ q ∣ p + 1), weight p) ≤ 64 / 21 := by
    apply mersenne_product
    intro p hp
    obtain ⟨hpL, hnq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, hgp⟩ := Finset.mem_filter.mp hpL
    have h1 : g p = 1 := by
      by_contra hn
      obtain ⟨hr, hr2, hrN⟩ := (hg p).2.2.1 hn
      exact hgp (hclosed p hpS _ hr hr2 (by simpa using hrN) (hg p).1)
    refine ⟨(hS p hpS).1, two_pow_of_no_odd_prime ?_⟩
    intro r hr hr2 hd
    have he : r = q := by simpa using (hg p).2.1 h1 r hr hr2 hd
    exact hnq (he ▸ hd)
  have hCcard : C.card ≤ j := by
    apply le_trans (Finset.card_le_card ?_) hcount
    intro p hp
    obtain ⟨hpL, hdiv⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpL).1, hdiv⟩
  have hqQ : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have hbase : (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hCprod : (∏ p ∈ C, weight p) ≤ ((q : ℚ) / ((q : ℚ) - 1)) ^ j := by
    calc
      _ ≤ ∏ _p ∈ C, (q : ℚ) / ((q : ℚ) - 1) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact weight_nonneg (hS p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.two_le
        · intro p hp
          obtain ⟨hpL, hd⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpP, hp2⟩ := hS p (Finset.mem_filter.mp hpL).1
          have hsize := two_mul_le hq hq2 hpP hp2 hd
          have hqNat := hq.two_le
          have hanti := B_anti (a := 2 * q - 1) (by omega) (show 2 * q - 1 ≤ p by omega)
          have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * q)]
            push_cast
            ring
          change weight p ≤ _
          rw [hcast, show 2 * (q : ℚ) - 1 + 1 = 2 * q by ring,
            show 2 * (q : ℚ) - 1 - 1 = 2 * ((q : ℚ) - 1) by ring] at hanti
          exact hanti.trans (by rw [mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)])
      _ = ((q : ℚ) / ((q : ℚ) - 1)) ^ C.card := by rw [Finset.prod_const]
      _ ≤ _ := pow_le_pow_right₀ hbase hCcard
  apply hchain.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => q ∣ p + 1) weight, mul_comm]
  exact mul_le_mul hm hCprod
    (Finset.prod_nonneg fun p hp => weight_nonneg
      (hS p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.two_le) (by norm_num)

private theorem balance_impossible {q a k j : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hk : 2 ≤ k) (ha : k ≤ a)
    (hgap : 2 ^ (k + 1) ≤ (q - 1) ^ j)
    (hqp : ¬ q ∣ 2 ^ a + 1) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ S, p)
    (hclosed : ∀ p ∈ S, ∀ r, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ q ^ j ∨ r ∈ S) :
    False := by
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := (hS p hp).1
  have hclose (p : ℕ) (hp : p ∈ S) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
      (hd : r ∣ p + 1) : r ∈ S := by
    rcases hclosed p hp r hr (by have := hr.two_le; omega) (by simpa [Nat.add_comm] using hd) with h | h
    · exact False.elim (hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)))
    · exact h
  have hunique (r : ℕ) (hr : r ∈ S) (p : ℕ) (hp : p ∈ S) (t : ℕ) (ht : t ∈ S)
      (hpdiv : r ∣ p + 1) (htdiv : r ∣ t + 1) : p = t := by
    obtain ⟨hrP, hr2, hrq⟩ := hS r hr
    have h := balance_valuation (by positivity : 2 ^ a + 1 ≠ 0) hq hr2 hprime hbal
    rw [if_neg hrq, if_pos hr, zero_add] at h
    have hc := supplier_count hrP S
    exact Finset.card_le_one.mp (hc.trans (by omega)) p (Finset.mem_filter.mpr ⟨hp, hpdiv⟩)
      t (Finset.mem_filter.mpr ⟨ht, htdiv⟩)
  have hcount : (S.filter fun p => q ∣ p + 1).card ≤ j := by
    have h := balance_valuation (by positivity : 2 ^ a + 1 ≠ 0) hq hq2 hprime hbal
    rw [Nat.factorization_eq_zero_of_not_dvd hqp, if_pos rfl,
      if_neg (fun h => (hS q h).2.2 rfl), zero_add, add_zero] at h
    exact (supplier_count hq S).trans h.le
  have hupper := forest_product hq hq2 (fun p hp => ⟨hprime p hp, (hS p hp).2.1⟩)
    hclose hunique hcount
  let R : ℚ := (q : ℚ) / ((q : ℚ) - 1)
  have hqQ : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have hq0 : (0 : ℚ) < q := by linarith
  have hd0 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hR : 0 < R ^ j := pow_pos (div_pos hq0 hd0) _
  have hpow : (2 : ℚ) ^ (a + 1 - k) * 2 ^ (k - 1) = 2 ^ a := by
    rw [← pow_add, show a + 1 - k + (k - 1) = a by omega]
  have hpow' : (2 : ℚ) ^ (k + 1) = 4 * 2 ^ (k - 1) := by
    rw [show k + 1 = 2 + (k - 1) by omega, pow_add]
    norm_num
  have hgapQ : (2 : ℚ) ^ (k + 1) ≤ ((q : ℚ) - 1) ^ j := by
    have hqNat := hq.two_le
    have hcast : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have h := (show ((2 ^ (k + 1) : ℕ) : ℚ) ≤ (((q - 1) ^ j : ℕ) : ℚ) by exact_mod_cast hgap)
    simpa only [Nat.cast_pow, Nat.cast_ofNat, hcast] using h
  have hgapScaled : (4 : ℚ) * 2 ^ (k - 1) ≤ ((q : ℚ) - 1) ^ j := by
    rw [← hpow']
    exact hgapQ
  have hratio : 4 * R ^ j ≤ (q : ℚ) ^ j / 2 ^ (k - 1) := by
    dsimp only [R]
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hd0 _) (by positivity)]
    calc
      _ = (q : ℚ) ^ j * (4 * 2 ^ (k - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgapScaled (by positivity)
  have ha4 : (4 : ℚ) ≤ 2 ^ a := by
    rw [← show (2 : ℚ) ^ (2 : ℕ) = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show 2 ≤ a by omega)
  have hbinary : (4 / 5 : ℚ) ≤ (2 : ℚ) ^ a / (2 ^ a + 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcastBal : ((2 : ℚ) ^ a + 1) * (∏ p ∈ S, ((p : ℚ) + 1)) =
      (2 : ℚ) ^ (a + 1 - k) * (q : ℚ) ^ j * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hbal
    push_cast at h
    exact h
  have hprodPos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hprime p hp).pos
  have habund : (∏ p ∈ S, (1 + 1 / (p : ℚ))) =
      ((q : ℚ) ^ j / 2 ^ (k - 1)) * ((2 : ℚ) ^ a / (2 ^ a + 1)) := by
    rw [abundance hprime]
    push_cast
    have hN0 : (0 : ℚ) < (2 : ℚ) ^ a + 1 := by positivity
    have hk0 : (0 : ℚ) < (2 : ℚ) ^ (k - 1) := by positivity
    rw [div_mul_div_comm, div_eq_div_iff hprodPos.ne' (mul_ne_zero hk0.ne' hN0.ne')]
    calc
      _ = ((2 : ℚ) ^ a + 1) * (∏ p ∈ S, ((p : ℚ) + 1)) * 2 ^ (k - 1) := by ring
      _ = _ := by rw [hcastBal, ← hpow]; ring
  have hlower : (16 / 5 : ℚ) * R ^ j ≤ (∏ p ∈ S, (1 + 1 / (p : ℚ))) := by
    rw [habund]
    calc
      _ = (4 * R ^ j) * (4 / 5 : ℚ) := by ring
      _ ≤ _ := mul_le_mul hratio hbinary (by norm_num) (by positivity)
  have h := hlower.trans (show _ ≤ (64 / 21 : ℚ) * R ^ j from hupper)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (by norm_num : (64 / 21 : ℚ) < 16 / 5) hR)) h

end OMA.SinglePrimeChain

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H3_R1.H1 := by
  intro q k j hq hq2 hk _ _ hgap
  refine Set.Finite.subset (Set.finite_empty : (∅ : Set ℕ).Finite) ?_
  intro a ha
  change k ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ _ at ha
  obtain ⟨hak, hqp, _, S, _, _, hS, _, _, hbal, _, hclosed⟩ := ha
  exact (OMA.SinglePrimeChain.balance_impossible hq hq2 hk hak hgap hqp hS
    (by simpa only [Nat.add_comm 1] using hbal) hclosed).elim
