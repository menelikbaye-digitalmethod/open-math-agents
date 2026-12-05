import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R8.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R8.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @sarrazola
--
-- Proof. The balance has the form (2^a + 1) K' prod (p + 1) = 2^(a+1) K prod p with K' = 2^21 and
-- K = 1565001 = 3^4 139^2, so the path bound master_gen (with N = {3, 139}) applies. master_gen and
-- the lemmas it uses (B_step, B_anti, path_bound, tail_bound, mersenne_small, exists_child, S_mem,
-- S_sq, facts, two_pow_of_no_odd_prime, two_pow_mul_pow_of_odd_primes_eq) are copied verbatim from
-- the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1 (credit @adammcarter), since that module
-- is not in the import chain of this reduction. With the refined weight wz (wz_step checks the
-- weight condition through every possible parent), prod (1 + 1/p) is at most the product of the
-- weights of the leaves q, whose q + 1 has odd prime factors in {3, 139} only. The 3-adic and
-- 139-adic valuations of the balance give sum v_3(q + 1) <= 4 and at most two leaves with
-- 139 | q + 1. If 7 is missing, the leaves with 3 | q + 1 weigh at most wz 11 wz 17 wz 47
-- (mu_bound2 with mu = 96/95), the 139-leaves at most wz 277 wz 4447 and the Mersenne leaves at most
-- wz 31 wz 127 8192/8188: the bound 1.8994 < 2 contradicts the balance. If 11 is missing, the same
-- count gives mu wz 17 wz 47 and wz 7 wz 31 wz 127 8192/8188, and the bound is 1.9925 < 2.

namespace OMA.Agent4SevenEleven

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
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

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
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

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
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


theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h


theorem master_gen {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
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
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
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
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpath hfac

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

theorem two_pow_mul_pow_of_odd_primes_eq {M z : ℕ} (hM : M ≠ 0)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ M → c = z) : ∃ k j, M = 2 ^ k * z ^ j := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self M 2
  have hu0 : M / 2 ^ M.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hM).ne'
  have hodd : ¬ 2 ∣ M / 2 ^ M.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hM
  have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := z) hu0 (fun {d} hd hdd =>
    h d hd (fun h2 => hodd (h2 ▸ hdd)) (hdd.trans (Nat.ordCompl_dvd M 2)))
  exact ⟨M.factorization 2, _, by rw [← hu]; exact hmul.symm⟩


def wz (x : ℕ) : ℚ :=
  if x = 7 then 512 / 411 else
  if x = 13 then 448 / 411 else
  if x = 103 then 416 / 411 else
  if x = 617 then 412 / 411 else
  if x = 31 then 3072 / 2921 else
  if x = 61 then 2976 / 2921 else
  if x = 487 then 2928 / 2921 else
  if x = 127 then 96 / 95 else
  if x = 17 then 264 / 245 else
  if x = 67 then 748 / 735 else
  if x = 401 then 737 / 735 else
  if x = 101 then 85 / 84 else
  if x = 47 then 432 / 421 else
  if x = 281 then 423 / 421 else
  if x = 1123 then 843 / 842 else
  if x = 277 then 1668 / 1661 else
  if x = 53 then 36 / 35 else
  if x = 317 then 477 / 475 else
  if x = 71 then 54 / 53 else
  if x = 283 then 213 / 212 else
  ((x : ℚ) + 1) / ((x : ℚ) - 1)

theorem wz_of_not_mem {x : ℕ} (h1 : x ≠ 7) (h2 : x ≠ 13) (h3 : x ≠ 103) (h4 : x ≠ 617) (h5 : x ≠ 31) (h6 : x ≠ 61) (h7 : x ≠ 487) (h8 : x ≠ 127) (h9 : x ≠ 17) (h10 : x ≠ 67) (h11 : x ≠ 401) (h12 : x ≠ 101) (h13 : x ≠ 47) (h14 : x ≠ 281) (h15 : x ≠ 1123) (h16 : x ≠ 277) (h17 : x ≠ 53) (h18 : x ≠ 317) (h19 : x ≠ 71) (h20 : x ≠ 283) :
    wz x = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  unfold wz
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15, if_neg h16, if_neg h17, if_neg h18, if_neg h19, if_neg h20]

theorem mem_of_wz_ne {c : ℕ} (hne : wz c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) :
    c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 617 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 17 ∨ c = 67 ∨ c = 401 ∨ c = 101 ∨ c = 47 ∨ c = 281 ∨ c = 1123 ∨ c = 277 ∨ c = 53 ∨ c = 317 ∨ c = 71 ∨ c = 283 := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hc
  exact hne (wz_of_not_mem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)

theorem wz_le_B {x : ℕ} (hx : 2 ≤ x) : wz x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  by_cases hX : x = 7 ∨ x = 13 ∨ x = 103 ∨ x = 617 ∨ x = 31 ∨ x = 61 ∨ x = 487 ∨ x = 127 ∨ x = 17 ∨ x = 67 ∨ x = 401 ∨ x = 101 ∨ x = 47 ∨ x = 281 ∨ x = 1123 ∨ x = 277 ∨ x = 53 ∨ x = 317 ∨ x = 71 ∨ x = 283
  · rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [wz]
  · simp only [not_or] at hX
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hX
    rw [wz_of_not_mem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20]

theorem one_add_le_wz {x : ℕ} (hx : 2 ≤ x) : 1 + 1 / (x : ℚ) ≤ wz x := by
  by_cases hX : x = 7 ∨ x = 13 ∨ x = 103 ∨ x = 617 ∨ x = 31 ∨ x = 61 ∨ x = 487 ∨ x = 127 ∨ x = 17 ∨ x = 67 ∨ x = 401 ∨ x = 101 ∨ x = 47 ∨ x = 281 ∨ x = 1123 ∨ x = 277 ∨ x = 53 ∨ x = 317 ∨ x = 71 ∨ x = 283
  · rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [wz]
  · simp only [not_or] at hX
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hX
    rw [wz_of_not_mem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20]
    exact one_add_le_B hx

theorem wz_one_le {x : ℕ} (hx : 2 ≤ x) : 1 ≤ wz x := by
  have := one_add_le_wz hx
  have h0 : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
  linarith

theorem wz_big {p c m : ℕ} (hm : 2 ≤ m) (hpm : m ≤ p)
    (h : (1 + 1 / (c : ℚ)) * (((m : ℚ) + 1) / ((m : ℚ) - 1)) ≤ wz c) :
    (1 + 1 / (c : ℚ)) * wz p ≤ wz c := by
  have h1 : wz p ≤ ((m : ℚ) + 1) / ((m : ℚ) - 1) :=
    (wz_le_B (hm.trans hpm)).trans (B_anti hm hpm)
  have h0 : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  exact (mul_le_mul_of_nonneg_left h1 h0).trans h

theorem wz_step {p c : ℕ} (hp : p.Prime) (hcd : c ∣ p + 1)
    (hne : wz c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) : (1 + 1 / (c : ℚ)) * wz p ≤ wz c := by
  obtain ⟨k, hk⟩ := hcd
  rcases mem_of_wz_ne hne with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h
  all_goals
    rcases Nat.lt_or_ge k 22 with hlt | hge
    · obtain rfl : p = c * k - 1 := by omega
      subst h
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [wz]
    · refine wz_big (m := c * 22 - 1) ?_ ?_ ?_
      · subst h; norm_num
      · subst h; omega
      · subst h; norm_num [wz]
theorem top_bound_w (w : ℕ → ℚ) (L3 Top : Finset ℕ) (μ : ℚ) (hμ : 1 ≤ μ)
    (hcard : L3.card ≤ Top.card) (hTop : ∀ t ∈ Top, μ ≤ w t) (hout : ∀ q ∈ L3, q ∉ Top → w q ≤ μ)
    (hpos : ∀ q ∈ L3, 0 ≤ w q) :
    ∏ q ∈ L3, w q ≤ ∏ t ∈ Top, w t := by
  rw [← Finset.prod_inter_mul_prod_sdiff L3 Top w, ← Finset.prod_inter_mul_prod_sdiff Top L3 w,
    Finset.inter_comm L3 Top]
  have h1 : ∏ q ∈ L3 \ Top, w q ≤ μ ^ (L3 \ Top).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hpos q (Finset.mem_sdiff.mp hq).1)
      (fun q hq => hout q (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2)
  have hc : (L3 \ Top).card ≤ (Top \ L3).card := by
    have e1 := Finset.card_sdiff_add_card_inter L3 Top
    have e2 := Finset.card_sdiff_add_card_inter Top L3
    rw [Finset.inter_comm] at e2
    omega
  have h2 : μ ^ (L3 \ Top).card ≤ μ ^ (Top \ L3).card := pow_le_pow_right₀ hμ hc
  have h3 : μ ^ (Top \ L3).card ≤ ∏ t ∈ Top \ L3, w t := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by linarith)
      (fun t ht => hTop t (Finset.mem_sdiff.mp ht).1)
  have h0 : (0 : ℚ) ≤ ∏ q ∈ Top ∩ L3, w q :=
    Finset.prod_nonneg fun q hq => hpos q (Finset.mem_inter.mp hq).2
  exact mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) h0

theorem mu_bound2 (L3 S : Finset ℕ) (w : ℕ → ℚ) (v : ℕ → ℕ) (μ : ℚ) (B : ℕ) (hμ : 1 ≤ μ)
    (hsum : ∑ q ∈ L3, v q ≤ B) (hw0 : ∀ q ∈ L3, 0 ≤ w q)
    (hS : ∀ q ∈ S, μ ^ v q ≤ w q) (hout : ∀ q ∈ L3, q ∉ S → w q ≤ μ ^ v q) :
    ∏ q ∈ L3, w q ≤ μ ^ B * ∏ q ∈ S, (w q / μ ^ v q) := by
  have hμ0 : 0 < μ := by linarith
  have hpow : ∀ q, 0 < μ ^ v q := fun q => pow_pos hμ0 _
  have e : ∀ q, w q = μ ^ v q * (w q / μ ^ v q) := fun q => by
    field_simp [(hpow q).ne']
  have hnn : ∀ q ∈ L3, 0 ≤ w q / μ ^ v q := fun q hq => div_nonneg (hw0 q hq) (hpow q).le
  have hprod : ∏ q ∈ L3, (w q / μ ^ v q) ≤ ∏ q ∈ S, (w q / μ ^ v q) := by
    rw [← Finset.prod_inter_mul_prod_sdiff L3 S]
    have h1 : ∏ q ∈ L3 \ S, (w q / μ ^ v q) ≤ 1 :=
      Finset.prod_le_one (fun q hq => hnn q (Finset.mem_sdiff.mp hq).1)
        (fun q hq => (div_le_one (hpow q)).mpr
          (hout q (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2))
    have h2 : ∏ q ∈ L3 ∩ S, (w q / μ ^ v q) ≤ ∏ q ∈ S, (w q / μ ^ v q) :=
      Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
        (fun q hq => hnn q (Finset.mem_inter.mp hq).1)
        (fun q hq _ => (one_le_div (hpow q)).mpr (hS q hq))
    have h0 : 0 ≤ ∏ q ∈ L3 ∩ S, (w q / μ ^ v q) :=
      Finset.prod_nonneg fun q hq => hnn q (Finset.mem_inter.mp hq).1
    calc (∏ q ∈ L3 ∩ S, (w q / μ ^ v q)) * ∏ q ∈ L3 \ S, (w q / μ ^ v q)
        ≤ (∏ q ∈ L3 ∩ S, (w q / μ ^ v q)) * 1 := mul_le_mul_of_nonneg_left h1 h0
      _ ≤ ∏ q ∈ S, (w q / μ ^ v q) := by rw [mul_one]; exact h2
  calc ∏ q ∈ L3, w q = ∏ q ∈ L3, (μ ^ v q * (w q / μ ^ v q)) :=
        Finset.prod_congr rfl (fun q _ => e q)
    _ = (∏ q ∈ L3, μ ^ v q) * ∏ q ∈ L3, (w q / μ ^ v q) := Finset.prod_mul_distrib
    _ = μ ^ (∑ q ∈ L3, v q) * ∏ q ∈ L3, (w q / μ ^ v q) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ μ ^ B * ∏ q ∈ S, (w q / μ ^ v q) :=
        mul_le_mul (pow_le_pow_right₀ hμ hsum) hprod (Finset.prod_nonneg hnn) (pow_pos hμ0 _).le

theorem fac_eq {ℓ m a b : ℕ} (hℓ : ℓ.Prime) (h : m = ℓ ^ a * b) (hb : ¬ ℓ ∣ b) :
    m.factorization ℓ = a := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (dvd_zero ℓ)
  subst h
  rw [Nat.factorization_mul (pow_ne_zero _ hℓ.ne_zero) hb0, Finsupp.add_apply,
    Nat.Prime.factorization_pow hℓ, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hb, add_zero]

theorem v3_lb {q a : ℕ} {x : ℚ} (h : x ≤ (96 / 95 : ℚ) ^ a) (hd : 3 ^ a ∣ q + 1) :
    x ≤ (96 / 95 : ℚ) ^ ((q + 1).factorization 3) :=
  h.trans (pow_le_pow_right₀ (by norm_num)
    ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp hd))

theorem small_leaf_list {q i j : ℕ} (hpr : q.Prime) (hlt : q < 192) (he : q + 1 = 2 ^ i * 3 ^ j) :
    q ∈ ({2, 3, 5, 7, 11, 17, 23, 31, 47, 53, 71, 107, 127, 191} : Finset ℕ) := by
  have hi : i ≤ 7 := by
    by_contra h
    have t1 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have t2 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have t3 : 2 ^ 8 * 1 ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul t1 t2
    norm_num at t3
    omega
  have hj : j ≤ 4 := by
    by_contra h
    have t1 : 3 ^ 5 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have t2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have t3 : 1 * 3 ^ 5 ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul t2 t1
    norm_num at t3
    omega
  obtain rfl : q = 2 ^ i * 3 ^ j - 1 := by omega
  interval_cases i <;> interval_cases j <;>
    first
    | (norm_num at hlt; done)
    | (norm_num at hpr; done)
    | (simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

/-- The odd primes dividing `1565001 = 3^4 * 139^2`. -/
theorem prime_dvd_K (c : ℕ) (hc : c.Prime) (hd : c ∣ 1565001) : c ∈ ({3, 139} : Finset ℕ) := by
  have e : (1565001 : ℕ) = 3 ^ 4 * 139 ^ 2 := by norm_num
  rw [e] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)
    simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow h)
    simp [this]

theorem budget {a ℓ e : ℕ} {P : Finset ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hP : ∀ p ∈ P, p.Prime)
    (hPℓ : ∀ p ∈ P, p ≠ ℓ) (hK : (1565001 : ℕ).factorization ℓ = e)
    (E : (2 ^ a + 1) * 2 ^ 21 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 1565001 * (∏ p ∈ P, p)) :
    ∑ p ∈ P, (p + 1).factorization ℓ ≤ e := by
  have hne1 : 2 ^ a + 1 ≠ 0 := by positivity
  have hneT : ∀ r ∈ P, r + 1 ≠ 0 := fun r _ => by omega
  have hneT' : ∀ r ∈ P, r ≠ 0 := fun r hr => (hP r hr).ne_zero
  have hP1 : ∏ r ∈ P, (r + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hneT
  have hP2 : ∏ r ∈ P, r ≠ 0 := Finset.prod_ne_zero_iff.mpr hneT'
  have h221 : (2 : ℕ) ^ 21 ≠ 0 := by positivity
  have h2a : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have hv : ((2 ^ a + 1) * 2 ^ 21 * (∏ p ∈ P, (p + 1))).factorization ℓ =
      (2 ^ (a + 1) * 1565001 * (∏ p ∈ P, p)).factorization ℓ := by rw [E]
  rw [Nat.factorization_mul (mul_ne_zero hne1 h221) hP1, Finsupp.add_apply,
    Nat.factorization_mul hne1 h221, Finsupp.add_apply,
    Nat.factorization_mul (mul_ne_zero h2a (by norm_num)) hP2, Finsupp.add_apply,
    Nat.factorization_mul h2a (by norm_num), Finsupp.add_apply,
    Nat.factorization_prod hneT, Nat.factorization_prod hneT', Finset.sum_apply',
    Finset.sum_apply', hK] at hv
  have h2 : ∀ t, ((2 : ℕ) ^ t).factorization ℓ = 0 := fun t => by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by omega)]
  have hz : ∑ r ∈ P, r.factorization ℓ = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hPℓ r hr ((Nat.prime_dvd_prime_iff_eq hℓ (hP r hr)).mp hd).symm
  rw [h2, h2, hz] at hv
  omega

/-- Leaves below 192 have `q + 1 = 2^i 3^j`. -/
theorem leaf_small {q : ℕ} (hq : q.Prime) (hlt : q < 192)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3, 139} : Finset ℕ)) :
    ∃ i j, q + 1 = 2 ^ i * 3 ^ j := by
  refine two_pow_mul_pow_of_odd_primes_eq (by omega) (fun c hc hc2 hcd => ?_)
  have hm := hleaf c hc hc2 hcd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact h
  · exfalso
    subst h
    obtain ⟨t, ht⟩ := hcd
    have ht1 : t = 1 := by
      rcases Nat.lt_or_ge t 2 with h1 | h1
      · interval_cases t <;> omega
      · omega
    subst ht1
    obtain rfl : q = 138 := by omega
    norm_num at hq

/-- Leaves with `3 ∤ q + 1` and `139 ∣ q + 1` other than 277 and 4447 are above 4447. -/
theorem leaf139_big {q : ℕ} (hq : q.Prime) (h3 : ¬ 3 ∣ q + 1) (h139 : 139 ∣ q + 1)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3, 139} : Finset ℕ))
    (hT : q ∉ ({277, 4447} : Finset ℕ)) : 4447 ≤ q := by
  obtain ⟨i, l, he⟩ : ∃ i l, q + 1 = 2 ^ i * 139 ^ l := by
    refine two_pow_mul_pow_of_odd_primes_eq (by omega) (fun c hc hc2 hcd => ?_)
    have hm := hleaf c hc hc2 hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · subst h
      exact absurd hcd h3
    · exact h
  by_contra hlt
  push_neg at hlt
  rcases Nat.lt_or_ge l 2 with hl | hl
  · interval_cases l
    · rw [pow_zero, mul_one] at he
      rw [he] at h139
      have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 139) h139)
      norm_num at this
    · have hi : i ≤ 5 := by
        by_contra h
        have t1 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain rfl : q = 2 ^ i * 139 ^ 1 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      interval_cases i <;> first | (norm_num at hq; done) | (norm_num at hT; done) |
        (norm_num at hlt; done)
  · have t1 : 139 ^ 2 ≤ 139 ^ l := Nat.pow_le_pow_right (by norm_num) hl
    have t2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have t3 : 1 * 139 ^ 2 ≤ 2 ^ i * 139 ^ l := Nat.mul_le_mul t2 t1
    norm_num at t3
    omega

/-- Leaves with `3 ∤ q + 1` and `139 ∤ q + 1` are Mersenne primes. -/
theorem leaf0_form {q : ℕ} (h3 : ¬ 3 ∣ q + 1) (h139 : ¬ 139 ∣ q + 1)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3, 139} : Finset ℕ)) :
    ∃ i, q + 1 = 2 ^ i := by
  apply two_pow_of_no_odd_prime
  intro c hc hc2 hcd
  have hm := hleaf c hc hc2 hcd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact h3 hcd
  · exact h139 hcd


theorem L0_bound (L0 M : Finset ℕ) (hpr : ∀ q ∈ L0, q.Prime) (hpow : ∀ q ∈ L0, ∃ i, q + 1 = 2 ^ i)
    (hM : ∀ q ∈ L0, q < 8191 → q ∈ M) (hM1 : ∀ m ∈ M, 1 ≤ wz m) :
    ∏ q ∈ L0, wz q ≤ (∏ m ∈ M, wz m) * (8192 / 8188) := by
  have hw0 : ∀ q ∈ L0, (0 : ℚ) ≤ wz q := fun q hq => le_trans zero_le_one (wz_one_le (hpr q hq).two_le)
  rw [← Finset.prod_filter_mul_prod_filter_not L0 (fun q => q < 8191)]
  have hsmall : ∏ q ∈ L0.filter (fun q => q < 8191), wz q ≤ ∏ m ∈ M, wz m :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun q hq => hM q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
      (fun q hq => hw0 q (Finset.mem_filter.mp hq).1)
      (fun q hq _ => hM1 q hq)
  have hbig : ∏ q ∈ L0.filter (fun q => ¬ q < 8191), wz q ≤ 8192 / 8188 := by
    have htb := tail_bound (L0.filter (fun q => ¬ q < 8191)).card
      (L0.filter (fun q => ¬ q < 8191)) 8191 rfl (by norm_num)
      (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
      (fun q hq q' hq' hlt => by
        obtain ⟨i, hi⟩ := hpow q (Finset.mem_filter.mp hq).1
        obtain ⟨i', hi'⟩ := hpow q' (Finset.mem_filter.mp hq').1
        have hii : i < i' := by
          by_contra hcon
          have : 2 ^ i' ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (i + 1) ≤ 2 ^ i' := Nat.pow_le_pow_right (by norm_num) hii
        rw [pow_succ] at this
        omega)
    refine le_trans (Finset.prod_le_prod
      (fun q hq => hw0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => wz_le_B (hpr q (Finset.mem_filter.mp hq).1).two_le)) ?_
    refine htb.trans ?_
    norm_num
  exact mul_le_mul hsmall hbig (Finset.prod_nonneg fun q hq => hw0 q (Finset.mem_filter.mp hq).1)
    (Finset.prod_nonneg fun m hm => le_trans zero_le_one (hM1 m hm))

theorem seven_eleven (a : ℕ) (P : Finset ℕ) (ha : 20 ≤ a)
    (hPX : ∀ p ∈ P, p.Prime ∧ p ∉ ({2, 3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ))
    (E : (2 ^ a + 1) * 2 ^ 21 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 1565001 * (∏ p ∈ P, p)) :
    7 ∈ P ∧ 11 ∈ P := by
  have hnX : ∀ p ∈ P, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 23 ∧ p ≠ 139 := fun p hp => by
    have h := (hPX p hp).2
    refine ⟨fun e => h (by simp [e]), fun e => h (by simp [e]), fun e => h (by simp [e]),
      fun e => h (by simp [e]), fun e => h (by simp [e])⟩
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hPX p hp).1, (hnX p hp).1⟩
  obtain ⟨L, hLP, hLleaf, hineq⟩ := master_gen hP prime_dvd_K (by norm_num) E wz
    (fun r hr => ⟨one_add_le_wz (hP r hr).1.two_le, wz_le_B (hP r hr).1.two_le⟩)
    (fun r hr c _ hcd _ hne => wz_step (hP r hr).1 hcd hne)
  have hq2 : ∀ q ∈ L, 2 ≤ q := fun q hq => (hP q (hLP hq)).1.two_le
  have hw0 : ∀ q ∈ L, (0 : ℚ) ≤ wz q := fun q hq => le_trans zero_le_one (wz_one_le (hq2 q hq))
  have hb3 : ∑ q ∈ P, (q + 1).factorization 3 ≤ 4 :=
    budget Nat.prime_three (by norm_num) (fun p hp => (hP p hp).1) (fun p hp => (hnX p hp).2.1)
      (fac_eq Nat.prime_three (a := 4) (b := 19321) (by norm_num) (by norm_num)) E
  have hb139 : ∑ q ∈ P, (q + 1).factorization 139 ≤ 2 :=
    budget (by norm_num) (by norm_num) (fun p hp => (hP p hp).1)
      (fun p hp => (hnX p hp).2.2.2.2)
      (fac_eq (by norm_num) (a := 2) (b := 81) (by norm_num) (by norm_num)) E
  -- leaves with 3 | q + 1
  have hout3 : ∀ S : Finset ℕ, 17 ∈ S → 47 ∈ S → (11 ∈ L → 11 ∈ S) →
      ∀ q ∈ L.filter (fun q => 3 ∣ q + 1), q ∉ S →
        wz q ≤ (96 / 95 : ℚ) ^ ((q + 1).factorization 3) := by
    intro S h17 h47 h11 q hq hqS
    have hqL := (Finset.mem_filter.mp hq).1
    have h3 := (Finset.mem_filter.mp hq).2
    have hv1 : 1 ≤ (q + 1).factorization 3 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).mp h3
    obtain ⟨n2, n3, n5, n23, n139⟩ := hnX q (hLP hqL)
    rcases Nat.lt_or_ge q 192 with hlt | hge
    · obtain ⟨i, j, he⟩ := leaf_small (hP q (hLP hqL)).1 hlt (hLleaf q hqL)
      have hmem := small_leaf_list (hP q (hLP hqL)).1 hlt he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      all_goals first
        | (exact absurd rfl n2)
        | (exact absurd rfl n3)
        | (exact absurd rfl n5)
        | (exact absurd rfl n23)
        | (norm_num at h3; done)
        | (exact absurd (h11 hqL) hqS)
        | (exact absurd h17 hqS)
        | (exact absurd h47 hqS)
        | (refine v3_lb (a := 1) ?_ ?_ <;> norm_num [wz]; done)
        | (refine v3_lb (a := 2) ?_ ?_ <;> norm_num [wz]; done)
        | (refine v3_lb (a := 3) ?_ ?_ <;> norm_num [wz]; done)
    · have hB : wz q ≤ 96 / 95 := by
        calc wz q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := wz_le_B (hq2 q hqL)
          _ ≤ ((192 : ℕ) + 1 : ℚ) / ((192 : ℕ) - 1) := by
            exact_mod_cast B_anti (by norm_num) hge
          _ ≤ 96 / 95 := by norm_num
      exact hB.trans (le_self_pow₀ (by norm_num) (by omega))
  have hsum3 : ∑ q ∈ L.filter (fun q => 3 ∣ q + 1), (q + 1).factorization 3 ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hLP)
      (fun _ _ _ => Nat.zero_le _)).trans hb3
  have hw03 : ∀ q ∈ L.filter (fun q => 3 ∣ q + 1), (0 : ℚ) ≤ wz q :=
    fun q hq => hw0 q (Finset.mem_filter.mp hq).1
  have e11 : (11 + 1).factorization 3 = 1 :=
    fac_eq Nat.prime_three (a := 1) (b := 4) (by norm_num) (by norm_num)
  have e17 : (17 + 1).factorization 3 = 2 :=
    fac_eq Nat.prime_three (a := 2) (b := 2) (by norm_num) (by norm_num)
  have e47 : (47 + 1).factorization 3 = 1 :=
    fac_eq Nat.prime_three (a := 1) (b := 16) (by norm_num) (by norm_num)
  -- leaves with 3 ∤ q + 1 and 139 | q + 1
  have hsub139 : ∀ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1), q ∈ L :=
    fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hL139 : ∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1), wz q ≤
      wz 277 * wz 4447 := by
    have hcard : ((L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1)).card ≤
        ({277, 4447} : Finset ℕ).card := by
      have h2 : ({277, 4447} : Finset ℕ).card = 2 := by decide
      rw [h2]
      have hone : ((L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1)).card ≤
          ∑ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1),
            (q + 1).factorization 139 := by
        rw [Finset.card_eq_sum_ones]
        apply Finset.sum_le_sum
        intro q hq
        exact (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) (by omega)).mp
          (Finset.mem_filter.mp hq).2
      have hle : ∑ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1),
          (q + 1).factorization 139 ≤ ∑ q ∈ P, (q + 1).factorization 139 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => hLP (hsub139 q hq))
          (fun _ _ _ => Nat.zero_le _)
      omega
    have hTop : ∀ t ∈ ({277, 4447} : Finset ℕ), (4448 / 4446 : ℚ) ≤ wz t := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> norm_num [wz]
    have hout : ∀ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1),
        q ∉ ({277, 4447} : Finset ℕ) → wz q ≤ 4448 / 4446 := by
      intro q hq hqT
      have hqL := hsub139 q hq
      have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have h139 := (Finset.mem_filter.mp hq).2
      have hbig := leaf139_big (hP q (hLP hqL)).1 h3 h139 (hLleaf q hqL) hqT
      calc wz q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := wz_le_B (hq2 q hqL)
        _ ≤ ((4447 : ℕ) + 1 : ℚ) / ((4447 : ℕ) - 1) := by
          exact_mod_cast B_anti (by norm_num) hbig
        _ = 4448 / 4446 := by norm_num
    have := top_bound_w wz _ {277, 4447} (4448 / 4446) (by norm_num) hcard hTop hout
      (fun q hq => hw0 q (hsub139 q hq))
    rwa [Finset.prod_pair (by norm_num)] at this
  -- Mersenne leaves
  have hsub0 : ∀ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ 139 ∣ q + 1), q ∈ L :=
    fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hpr0 : ∀ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ 139 ∣ q + 1), q.Prime :=
    fun q hq => (hP q (hLP (hsub0 q hq))).1
  have hpow0 : ∀ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ 139 ∣ q + 1),
      ∃ i, q + 1 = 2 ^ i := fun q hq =>
    leaf0_form (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 (Finset.mem_filter.mp hq).2
      (hLleaf q (hsub0 q hq))
  have hmer : ∀ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ 139 ∣ q + 1),
      q < 8191 → q = 7 ∨ q = 31 ∨ q = 127 := by
    intro q hq hlt
    obtain ⟨i, hi⟩ := hpow0 q hq
    have n3 := (hnX q (hLP (hsub0 q hq))).2.1
    rcases mersenne_small (hpr0 q hq) hi hlt with h | h | h | h
    · exact absurd h n3
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- the split of the leaves
  have hsplit : ∏ q ∈ L, wz q = (∏ q ∈ L.filter (fun q => 3 ∣ q + 1), wz q) *
      ((∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1), wz q) *
        ∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ 139 ∣ q + 1), wz q) := by
    rw [Finset.prod_filter_mul_prod_filter_not, Finset.prod_filter_mul_prod_filter_not]
  have h3_0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), wz q :=
    Finset.prod_nonneg fun q hq => hw0 q (Finset.mem_filter.mp hq).1
  have h139_0 : (0 : ℚ) ≤
      ∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1), wz q :=
    Finset.prod_nonneg fun q hq => hw0 q (hsub139 q hq)
  have h0_0 : (0 : ℚ) ≤
      ∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ 139 ∣ q + 1), wz q :=
    Finset.prod_nonneg fun q hq => hw0 q (hsub0 q hq)
  have hpa : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hc : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / 2 ^ 20 := by
    have : 1 / (2 : ℚ) ^ a ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) hpa
    linarith
  have hx : ((2 ^ 21 : ℕ) : ℚ) / ((1565001 : ℕ) : ℚ) = 2097152 / 1565001 := by norm_num
  rw [hsplit, hx] at hineq
  constructor
  · -- 7 ∈ P
    by_contra h7
    have hA := mu_bound2 (L.filter (fun q => 3 ∣ q + 1)) {11, 17, 47} wz
      (fun q => (q + 1).factorization 3) (96 / 95) 4 (by norm_num) hsum3 hw03
      (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rw [e11]; norm_num [wz]
        · rw [e17]; norm_num [wz]
        · rw [e47]; norm_num [wz])
      (hout3 {11, 17, 47} (by simp) (by simp) (fun _ => by simp))
    have hS : ∏ q ∈ ({11, 17, 47} : Finset ℕ), wz q / (96 / 95 : ℚ) ^ ((q + 1).factorization 3) =
        wz 11 / (96 / 95) ^ 1 * (wz 17 / (96 / 95) ^ 2 * (wz 47 / (96 / 95) ^ 1)) := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), e11, e17, e47]
    rw [hS] at hA
    have hC := L0_bound _ {31, 127} hpr0 hpow0
      (by
        intro q hq hlt
        rcases hmer q hq hlt with h | h | h
        · exact absurd (h ▸ hLP (hsub0 q hq)) h7
        · simp [h]
        · simp [h])
      (by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> norm_num [wz])
    rw [Finset.prod_pair (by norm_num)] at hC
    have h1 : (1 + 1 / (2 : ℚ) ^ a) * (2097152 / 1565001) *
        ((∏ q ∈ L.filter (fun q => 3 ∣ q + 1), wz q) *
          ((∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1), wz q) *
            ∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ 139 ∣ q + 1), wz q)) ≤
        (1 + 1 / 2 ^ 20) * (2097152 / 1565001) *
        (((96 / 95) ^ 4 * (wz 11 / (96 / 95) ^ 1 * (wz 17 / (96 / 95) ^ 2 *
          (wz 47 / (96 / 95) ^ 1)))) * ((wz 277 * wz 4447) * (wz 31 * wz 127 * (8192 / 8188)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc (by norm_num))
        (mul_le_mul hA (mul_le_mul hL139 hC h0_0 (by norm_num [wz]))
          (mul_nonneg h139_0 h0_0) (by norm_num [wz]))
        (mul_nonneg h3_0 (mul_nonneg h139_0 h0_0)) (by norm_num)
    have h2 : (1 + 1 / 2 ^ 20) * (2097152 / 1565001) *
        (((96 / 95) ^ 4 * (wz 11 / (96 / 95) ^ 1 * (wz 17 / (96 / 95) ^ 2 *
          (wz 47 / (96 / 95) ^ 1)))) * ((wz 277 * wz 4447) * (wz 31 * wz 127 * (8192 / 8188)))) <
        (2 : ℚ) := by norm_num [wz]
    linarith
  · -- 11 ∈ P
    by_contra h11
    have hA := mu_bound2 (L.filter (fun q => 3 ∣ q + 1)) {17, 47} wz
      (fun q => (q + 1).factorization 3) (96 / 95) 4 (by norm_num) hsum3 hw03
      (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · rw [e17]; norm_num [wz]
        · rw [e47]; norm_num [wz])
      (hout3 {17, 47} (by simp) (by simp) (fun h => absurd (hLP h) h11))
    have hS : ∏ q ∈ ({17, 47} : Finset ℕ), wz q / (96 / 95 : ℚ) ^ ((q + 1).factorization 3) =
        wz 17 / (96 / 95) ^ 2 * (wz 47 / (96 / 95) ^ 1) := by
      rw [Finset.prod_pair (by decide), e17, e47]
    rw [hS] at hA
    have hC := L0_bound _ {7, 31, 127} hpr0 hpow0
      (by
        intro q hq hlt
        rcases hmer q hq hlt with h | h | h <;> simp [h])
      (by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> norm_num [wz])
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by norm_num)] at hC
    have h1 : (1 + 1 / (2 : ℚ) ^ a) * (2097152 / 1565001) *
        ((∏ q ∈ L.filter (fun q => 3 ∣ q + 1), wz q) *
          ((∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => 139 ∣ q + 1), wz q) *
            ∏ q ∈ (L.filter (fun q => ¬ 3 ∣ q + 1)).filter (fun q => ¬ 139 ∣ q + 1), wz q)) ≤
        (1 + 1 / 2 ^ 20) * (2097152 / 1565001) *
        (((96 / 95) ^ 4 * (wz 17 / (96 / 95) ^ 2 * (wz 47 / (96 / 95) ^ 1))) *
          ((wz 277 * wz 4447) * (wz 7 * (wz 31 * wz 127) * (8192 / 8188)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc (by norm_num))
        (mul_le_mul hA (mul_le_mul hL139 hC h0_0 (by norm_num [wz]))
          (mul_nonneg h139_0 h0_0) (by norm_num [wz]))
        (mul_nonneg h3_0 (mul_nonneg h139_0 h0_0)) (by norm_num)
    have h2 : (1 + 1 / 2 ^ 20) * (2097152 / 1565001) *
        (((96 / 95) ^ 4 * (wz 17 / (96 / 95) ^ 2 * (wz 47 / (96 / 95) ^ 1))) *
          ((wz 277 * wz 4447) * (wz 7 * (wz 31 * wz 127) * (8192 / 8188)))) < (2 : ℚ) := by
      norm_num [wz]
    linarith

end OMA.Agent4SevenEleven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a P ha hPX E
  exact OMA.Agent4SevenEleven.seven_eleven a P ha hPX E
