import OMAStatements.S_mo_295632

/-! Large signed determinant cases for the four-consecutive-prime square problem. -/
-- Credit: @perturbedmuffin

namespace OMA.R_mo_295632_R1

private theorem prime_product_split {p u v M : ℕ} (hp : p.Prime) (h : u * v = p * M) :
    (∃ a, u = p * a ∧ a * v = M) ∨ (∃ b, v = p * b ∧ u * b = M) := by
  have hdvd : p ∣ u * v := ⟨M, h⟩
  rcases hp.dvd_or_dvd hdvd with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Or.inl ⟨a, rfl, Nat.mul_left_cancel hp.pos (by simpa [mul_assoc] using h)⟩
  · exact Or.inr ⟨b, rfl, Nat.mul_left_cancel hp.pos (by simpa [mul_left_comm] using h)⟩

private theorem unit_product_factors {a b : ℕ} (h : a * b = 1) : a = 1 ∧ b = 1 :=
  ⟨Nat.dvd_one.mp ⟨b, h.symm⟩, Nat.dvd_one.mp ⟨a, by simpa [Nat.mul_comm] using h.symm⟩⟩

private theorem four_prime_product_gap_two {p q r s u v : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hdouble : s ≤ 2 * r)
    (hprod : u * v = p * q * r * s) (hgap : u + 2 = v) :
    p * s + 2 = q * r ∨ q * r + 2 = p * s := by
  have h_p := hp.two_le
  have h_q := hq.two_le
  have h_r := hr.two_le
  have hfour : 4 ≤ p * q := Nat.mul_le_mul h_p h_q
  have htriple : s + 2 < p * q * r := by
    have h := Nat.mul_le_mul_right r hfour
    omega
  have hT₁ : p * q * r ≤ p * q * s := by gcongr
  have hT₂ : p * q * r ≤ p * r * s := by gcongr
  have hT₃ : p * q * r ≤ q * r * s := by gcongr
  have hbig : 3 < p * q * r * s := by
    have h := Nat.le_mul_of_pos_right (p * q * r) hs.pos
    omega
  have hcross₁ : p * q + 2 < r * s := by
    have h₁ : (p + 1) * q ≤ r * q := Nat.mul_le_mul_right q (by omega)
    have h₂ : r * q ≤ r * s := Nat.mul_le_mul_left r (by omega)
    rw [Nat.add_mul, one_mul] at h₁
    omega
  have hcross₂ : p * r + 2 < q * s := by
    have h₁ : (p + 1) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
    have h₂ : q * r ≤ q * s := Nat.mul_le_mul_left q (by omega)
    rw [Nat.add_mul, one_mul] at h₁
    omega
  have h : u * v = p * (q * (r * (s * 1))) := by simpa [mul_assoc] using hprod
  clear hprod
  rcases prime_product_split hp h with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩ <;>
    rcases prime_product_split hq ha with ⟨b, rfl, hb⟩ | ⟨b, rfl, hb⟩ <;>
    rcases prime_product_split hr hb with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩ <;>
    rcases prime_product_split hs hc with ⟨d, rfl, hd⟩ | ⟨d, rfl, hd⟩
  all_goals
    obtain ⟨hleft, hright⟩ := unit_product_factors hd
    simp only [hleft, hright, mul_one, ← mul_assoc] at hgap
    first | exact Or.inl hgap | exact Or.inr hgap | omega

private theorem square_iff_four_prime_gap_two {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hdouble : s ≤ 2 * r) :
    (∃ x : ℕ, x ^ 2 = p * q * r * s + 1) ↔ p * s + 2 = q * r ∨ q * r + 2 = p * s := by
  constructor
  · rintro ⟨x, hx⟩
    have hpos : 0 < p * q * r * s := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) hs.pos
    have hx' : 1 ≤ x := by
      by_contra! h
      have hxzero : x = 0 := by omega
      simp [hxzero] at hx
    let u := x - 1
    have hu : x = u + 1 := by dsimp [u]; omega
    have hprod : u * (u + 2) = p * q * r * s := by
      have hc : (u + 1) ^ 2 = u * (u + 2) + 1 := by ring
      rw [hu, hc] at hx
      omega
    exact four_prime_product_gap_two hp hq hr hs hpq hqr hrs hdouble hprod rfl
  · rintro (h | h)
    · refine ⟨p * s + 1, ?_⟩
      calc
        _ = (p * s) * (p * s + 2) + 1 := by ring
        _ = (p * s) * (q * r) + 1 := by rw [h]
        _ = _ := by ring
    · refine ⟨q * r + 1, ?_⟩
      calc
        _ = (q * r) * (q * r + 2) + 1 := by ring
        _ = (q * r) * (p * s) + 1 := by rw [h]
        _ = _ := by ring

private theorem nth_prime_succ_le_double (n : ℕ) :
    Nat.nth Nat.Prime (n + 1) ≤ 2 * Nat.nth Nat.Prime n := by
  obtain ⟨a, ha, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime n) (Nat.prime_nth_prime _).ne_zero
  have hmem : a ∈ Set.range (Nat.nth Nat.Prime) := by
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
    exact ha
  obtain ⟨m, rfl⟩ := hmem
  have hnm := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 hlt
  exact ((Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (show n + 1 ≤ m by omega)).trans hle

private theorem consecutive_prime_square_iff (n : ℕ) :
    (∃ x : ℕ, x ^ 2 = Nat.nth Nat.Prime n * Nat.nth Nat.Prime (n + 1) *
        Nat.nth Nat.Prime (n + 2) * Nat.nth Nat.Prime (n + 3) + 1) ↔
      Nat.nth Nat.Prime n * Nat.nth Nat.Prime (n + 3) + 2 =
        Nat.nth Nat.Prime (n + 1) * Nat.nth Nat.Prime (n + 2) ∨
      Nat.nth Nat.Prime (n + 1) * Nat.nth Nat.Prime (n + 2) + 2 =
        Nat.nth Nat.Prime n * Nat.nth Nat.Prime (n + 3) := by
  have hnth := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  exact square_iff_four_prime_gap_two (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)
    (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) (hnth (by omega)) (hnth (by omega))
    (hnth (by omega)) (nth_prime_succ_le_double (n + 2))

/-- With odd endpoints, equality of the crossed semiprimes up to two forces
an odd, positive difference between the outer half-gaps. -/
theorem half_gap_constraints {p q r s : ℕ} {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hq : q = p + 2*a) (hr : r = q + 2*b) (hs : s = r + 2*c)
    (heq : p*s + 2 = q*r ∨ q*r + 2 = p*s) :
    a < c ∧ Odd (c-a) ∧ Nat.Coprime a c ∧
      (p*(c-a) + 1 = 2*a*(a+b) ∨ p*(c-a) = 2*a*(a+b) + 1) := by
  have hdet : a*r = c*p + 1 ∨ c*p = a*r + 1 := by
    rcases heq with h | h
    · left
      rw [hq, hs] at h
      nlinarith
    · right
      rw [hq, hs] at h
      nlinarith
  have hR : r = p + 2*(a+b) := by omega
  have hL : a < c := by
    by_contra! hca
    have hmul := Nat.mul_le_mul_right p hca
    have hbig : 2 ≤ 2*a*(a+b) := by
      calc
        2 = 2*1*1 := by decide
        _ ≤ 2*a*(a+b) := by gcongr <;> omega
    have hRa : a*r = a*p + 2*a*(a+b) := by rw [hR]; ring
    rcases hdet with hh | hh <;> omega
  have hcd : c = a + (c-a) := by omega
  have heval : p*(c-a) + 1 = 2*a*(a+b) ∨ p*(c-a) = 2*a*(a+b) + 1 := by
    have hRa : a*r = a*p + 2*a*(a+b) := by rw [hR]; ring
    have hcp : c*p = a*p + p*(c-a) := by
      calc
        c*p = (a+(c-a))*p := congrArg (· * p) hcd
        _ = _ := by rw [Nat.add_mul, Nat.mul_comm (c-a) p]
    rcases hdet with hh | hh <;> omega
  refine ⟨hL, ?_, ?_, heval⟩
  · have heven : Even (2*a*(a+b)) := ⟨a*(a+b), by ring⟩
    have hodd : Odd (p*(c-a)) := by
      rcases heval with h | h
      · obtain ⟨t, ht⟩ := heven
        exact ⟨t - 1, by omega⟩
      · exact h ▸ heven.add_odd (by decide : Odd 1)
    exact (Nat.odd_mul.mp hodd).2
  · rw [Nat.coprime_iff_gcd_eq_one]
    have hA := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a c) r
    have hC := dvd_mul_of_dvd_left (Nat.gcd_dvd_right a c) p
    rcases hdet with h | h
    · have hh := Nat.dvd_sub hA hC
      rwa [h, Nat.add_sub_cancel_left, Nat.dvd_one] at hh
    · have hh := Nat.dvd_sub hC hA
      rwa [h, Nat.add_sub_cancel_left, Nat.dvd_one] at hh

/-- With the gap-product constraint, one of the first two gaps is at least the square root of
its own starting point. Equality in the exceptional equal-gap case would make the third point
a perfect square. -/
theorem square_le_gap_or_lt {p g₁ g₂ : ℕ} (he₁ : Even g₁) (he₂ : Even g₂)
    (hprime : (p + g₁ + g₂).Prime) (hbound : 2 * p ≤ g₁ * (g₁ + g₂) + 2) :
    p ≤ g₁ ^ 2 ∨ p + g₁ < g₂ ^ 2 := by
  by_cases hp : p ≤ g₁ ^ 2
  · exact Or.inl hp
  right
  by_cases hle : g₂ ≤ g₁
  · have hdouble : g₁ * (g₁ + g₁) = 2 * g₁ ^ 2 := by ring
    have hprod : g₁ * (g₁ + g₂) ≤ 2 * g₁ ^ 2 :=
      (Nat.mul_le_mul_left g₁ (Nat.add_le_add_left hle g₁)).trans_eq hdouble
    have hp' : p = g₁ ^ 2 + 1 := by omega
    have hprod_eq : g₁ * (g₁ + g₂) = g₁ * (g₁ + g₁) := by
      rw [hdouble]
      omega
    have heq : g₂ = g₁ := by
      by_cases hz : g₁ = 0
      · omega
      have := Nat.mul_left_cancel (Nat.pos_of_ne_zero hz) hprod_eq
      omega
    have hsq : p + g₁ + g₂ = (g₁ + 1) ^ 2 := by rw [hp', heq]; ring
    rw [hsq] at hprime
    exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hprime).elim
  · have hd : g₁ + 2 ≤ g₂ := by
      obtain ⟨a, ha⟩ := he₁
      obtain ⟨b, hb⟩ := he₂
      omega
    have hm := Nat.mul_le_mul_right (2 * g₂ + g₁) hd
    have ht : 2 ≤ g₂ := by omega
    have hs : g₁ * (g₁ + g₂) + 2 * g₁ + 2 < 2 * g₂ ^ 2 := by
      nlinarith only [hm, ht]
    omega

theorem determinant_gap_bounds {p a b c G : ℕ}
    (hac : a < c) (haG : 2 * a ≤ G) (hbG : 2 * b ≤ G)
    (hdet : p * (c - a) + 1 = 2 * a * (a + b) ∨
            p * (c - a) = 2 * a * (a + b) + 1) :
    p * (c - a) ≤ G ^ 2 + 1 ∧ p ≤ 2 * a * G + 1 := by
  have hd : 1 ≤ c - a := by omega
  have hsum : a + b ≤ G := by omega
  have hGp : 2 * a * (a + b) ≤ G ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul haG hsum
  have haGp : 2 * a * (a + b) ≤ 2 * a * G := Nat.mul_le_mul_left _ hsum
  have hpd : p ≤ p * (c - a) := by
    simpa using Nat.mul_le_mul_left p hd
  rcases hdet with h | h <;> omega

theorem determinant_gap_power_bounds {p a b c G C : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hac : a < c) (haG : 2 * a ≤ G) (hbG : 2 * b ≤ G)
    (hdet : p * (c - a) + 1 = 2 * a * (a + b) ∨
            p * (c - a) = 2 * a * (a + b) + 1)
    (hG : G ^ 40 ≤ C * p ^ 21) :
    (c - a) ^ 20 ≤ 2 ^ 20 * C * p ∧
    p ^ 19 ≤ 3 ^ 40 * C * a ^ 40 ∧ p ^ 19 ≤ 3 ^ 40 * C * c ^ 40 := by
  obtain ⟨hΔ, hp₁⟩ := determinant_gap_bounds hac haG hbG hdet
  have hG₀ : 0 < G := by omega
  have hG₂ : 1 ≤ G ^ 2 := Nat.pow_pos hG₀
  have haG₁ : 1 ≤ a * G := Nat.mul_pos ha hG₀
  have hΔ₂ : p * (c - a) ≤ 2 * G ^ 2 := by omega
  have hp₂ : p ≤ 3 * (a * G) := by
    have hh : 2 * a * G = 2 * (a * G) := by ring
    omega
  have hpowΔ : p ^ 20 * (c - a) ^ 20 ≤ p ^ 20 * (2 ^ 20 * C * p) := by
    calc
      p ^ 20 * (c - a) ^ 20 = (p * (c - a)) ^ 20 := by rw [mul_pow]
      _ ≤ (2 * G ^ 2) ^ 20 := pow_le_pow_left' hΔ₂ _
      _ = 2 ^ 20 * G ^ 40 := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ 20 * (C * p ^ 21) := Nat.mul_le_mul_left _ hG
      _ = p ^ 20 * (2 ^ 20 * C * p) := by ring
  have hpowa : p ^ 21 * p ^ 19 ≤ p ^ 21 * (3 ^ 40 * C * a ^ 40) := by
    calc
      p ^ 21 * p ^ 19 = p ^ 40 := by rw [← pow_add]
      _ ≤ (3 * (a * G)) ^ 40 := pow_le_pow_left' hp₂ _
      _ = 3 ^ 40 * a ^ 40 * G ^ 40 := by simp only [mul_pow, mul_assoc]
      _ ≤ 3 ^ 40 * a ^ 40 * (C * p ^ 21) := Nat.mul_le_mul_left _ hG
      _ = p ^ 21 * (3 ^ 40 * C * a ^ 40) := by ring
  have h₁ := Nat.le_of_mul_le_mul_left hpowΔ (Nat.pow_pos hp)
  have h₂ := Nat.le_of_mul_le_mul_left hpowa (Nat.pow_pos hp)
  exact ⟨h₁, h₂, h₂.trans (Nat.mul_le_mul_left _ (pow_le_pow_left' hac.le _))⟩

/-- A matched determinant forces the middle or last full gap to be at least
    the square root of the prime from which that gap starts. -/
theorem middle_or_last_gap_square {p a b c : ℕ} (hac : a < c)
    (hdet : p * (c - a) + 1 = 2 * a * (a + b) ∨
            p * (c - a) = 2 * a * (a + b) + 1) :
    p + 2 * a ≤ (2 * b) ^ 2 ∨ p + 2 * (a + b) ≤ (2 * c) ^ 2 := by
  have hd : 1 ≤ c - a := by omega
  have hpd : p ≤ p * (c - a) := by
    simpa using Nat.mul_le_mul_left p hd
  have hp : p ≤ 2 * a * (a + b) + 1 := by rcases hdet with h | h <;> omega
  by_cases hb : b ≤ a
  · right
    have hab : a + b ≤ 2 * a := by omega
    have hp₄ : p ≤ 4 * a ^ 2 + 1 := calc
      p ≤ 2 * a * (a + b) + 1 := hp
      _ ≤ 2 * a * (2 * a) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) 1
      _ = 4 * a ^ 2 + 1 := by ring
    calc
      p + 2 * (a + b) ≤ (4 * a ^ 2 + 1) + 2 * (2 * a) :=
        Nat.add_le_add hp₄ (Nat.mul_le_mul_left _ hab)
      _ = (2 * a + 1) ^ 2 := by ring
      _ ≤ (2 * c) ^ 2 := pow_le_pow_left' (by omega) _
  · left
    calc
      p + 2 * a ≤ (2 * a * (a + b) + 1) + 2 * a := Nat.add_le_add_right hp _
      _ = 2 * a * (a + b + 1) + 1 := by ring
      _ ≤ 2 * (a + 1) * (a + b + 1) := by
        have hsplit : 2 * (a + 1) * (a + b + 1) = 2 * a * (a + b + 1) + 2 * (a + b + 1) := by ring
        omega
      _ ≤ (2 * b) * (2 * b) := Nat.mul_le_mul (by omega) (by omega)
      _ = (2 * b) ^ 2 := by ring

private noncomputable def pAt (n : ℕ) : ℕ := Nat.nth Nat.Prime n

private theorem pAt_mono : StrictMono pAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem pAt_odd {n : ℕ} (h : 0 < n) : Odd (pAt n) := by
  apply (Nat.prime_nth_prime n).odd_of_ne_two
  have h2 : pAt 0 = 2 := Nat.nth_prime_zero_eq_two
  exact ne_of_gt (h2 ▸ pAt_mono h)

private theorem half_gap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) :
    q = p + 2*((q-p)/2) ∧ 0 < (q-p)/2 := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

private theorem half_gap_signed_identity {p q r s a b c : ℕ}
    (hq : q = p+2*a) (hr : r = q+2*b) (hs : s = r+2*c) (hac : a < c) :
    (p*s + 2 = q*r → p*(c-a)+1 = 2*a*(a+b)) ∧
    (q*r + 2 = p*s → p*(c-a) = 2*a*(a+b)+1) := by
  have hcomp : q*r + 2*(c*p) = p*s + 2*(a*r) := by
    rw [hq, hs]
    ring
  have hr' : r = p + 2*(a+b) := by omega
  have hRa : a*r = a*p + 2*a*(a+b) := by rw [hr']; ring
  have hcd : c = a+(c-a) := by omega
  have hcp : c*p = a*p + p*(c-a) := by
    calc
      c*p = (a+(c-a))*p := congrArg (· * p) hcd
      _ = _ := by rw [Nat.add_mul, Nat.mul_comm (c-a) p]
  constructor <;> intro h <;> omega

private def gapEnvelope (p : ℕ) : ℕ :=
  if p < 1327 then 22
  else if p < 15683 then 36
  else if p < 31397 then 52
  else if p < 4652353 then 148
  else 1724

private theorem no_square_gap_in_covered_range {n : ℕ}
    (hcap : ∀ i : ℕ, pAt (i+1) ≤ 10^20 → pAt (i+1)-pAt i ≤ gapEnvelope (pAt i))
    (hp : 500 < pAt n) (hr : pAt (n+2) ≤ 10^20)
    (hgap : pAt n ≤ (pAt (n+1)-pAt n)^2 ∨
      pAt (n+1) < (pAt (n+2)-pAt (n+1))^2) : False := by
  let p := pAt n
  let q := pAt (n+1)
  let r := pAt (n+2)
  have hpq : p < q := pAt_mono (by omega)
  have hqr : q < r := pAt_mono (by omega)
  have hcap₁ := hcap n (hqr.le.trans hr)
  have hcap₂ := hcap (n+1) (by rwa [show n+1+1 = n+2 by omega])
  change q-p ≤ gapEnvelope p at hcap₁
  change r-q ≤ gapEnvelope q at hcap₂
  have hband (U G : ℕ) (hUp : p ≤ U) (hpG : G^2 < p)
      (hG : ∀ x ≤ U+G, gapEnvelope x ≤ G) : False := by
    have hg₁ : q-p ≤ G := hcap₁.trans (hG p (by omega))
    have hg₂ : r-q ≤ G := hcap₂.trans (hG q (by omega))
    have hsq₁ := Nat.pow_le_pow_left hg₁ 2
    have hsq₂ := Nat.pow_le_pow_left hg₂ 2
    rcases hgap with h | h
    · change p ≤ (q-p)^2 at h
      omega
    · change q < (r-q)^2 at h
      omega
  by_cases h₁ : p ≤ 1300
  · refine hband 1300 22 h₁ (by omega) ?_
    intro x hx
    unfold gapEnvelope
    split_ifs <;> omega
  by_cases h₂ : p ≤ 15000
  · refine hband 15000 36 h₂ (by omega) ?_
    intro x hx
    unfold gapEnvelope
    split_ifs <;> omega
  by_cases h₃ : p ≤ 30000
  · refine hband 30000 52 h₃ (by omega) ?_
    intro x hx
    unfold gapEnvelope
    split_ifs <;> omega
  by_cases h₄ : p ≤ 3000000
  · refine hband 3000000 148 h₄ (by omega) ?_
    intro x hx
    unfold gapEnvelope
    split_ifs <;> omega
  · refine hband p 1724 le_rfl (by omega) ?_
    intro x _
    unfold gapEnvelope
    split_ifs <;> omega

private def narrowGaps (C n : ℕ) : Prop :=
  let p := pAt n
  let q := pAt (n+1)
  let r := pAt (n+2)
  let s := pAt (n+3)
  let a := (q-p)/2
  let c := (s-r)/2
  10^20 < r ∧ a < c ∧ Odd (c-a) ∧ Nat.Coprime a c ∧
    (c-a)^20 ≤ 2^20*C*p ∧ p^19 ≤ 3^40*C*a^40 ∧
    (p ≤ (q-p)^2 ∨ q < (r-q)^2) ∧ (q ≤ (r-q)^2 ∨ r ≤ (s-r)^2)

/-- An explicit envelope for the published finite prime-gap tables. -/
def H1 : Prop :=
  ∀ i : ℕ, pAt (i+1) ≤ 10^20 → pAt (i+1)-pAt i ≤ gapEnvelope (pAt i)

/-- An established prime-gap estimate at exponent 21/40, applied across two gaps.
The implied constant can be enlarged to include the small primes. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, (pAt (n+2)-pAt n)^40 ≤ C*(pAt n)^21

/-- Large candidates with the positive signed determinant and constrained outer gaps. -/
def H3 : Prop :=
  ∀ C : ℕ,
    {n : ℕ | narrowGaps C n ∧
      let p := pAt n
      let a := (pAt (n+1)-p)/2
      let b := (pAt (n+2)-pAt (n+1))/2
      let c := (pAt (n+3)-pAt (n+2))/2
      p*(c-a)+1 = 2*a*(a+b)}.Finite

/-- Large candidates with the negative signed determinant and constrained outer gaps. -/
def H4 : Prop :=
  ∀ C : ℕ,
    {n : ℕ | narrowGaps C n ∧
      let p := pAt n
      let a := (pAt (n+1)-p)/2
      let b := (pAt (n+2)-pAt (n+1))/2
      let c := (pAt (n+3)-pAt (n+2))/2
      p*(c-a) = 2*a*(a+b)+1}.Finite

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_295632.main := by
  rintro htable ⟨C, _, hglobal⟩ hpositive hnegative
  apply ((Set.finite_le_nat 500).union ((hpositive C).union (hnegative C))).subset
  intro n hn
  have hcross := (consecutive_prime_square_iff n).1 hn
  let p := pAt n
  let q := pAt (n+1)
  let r := pAt (n+2)
  let s := pAt (n+3)
  change p*s+2=q*r ∨ q*r+2=p*s at hcross
  by_cases hp₀ : p ≤ 500
  · have hnle : n ≤ p := Nat.le_nth (fun h => (Nat.infinite_setOfPred_prime h).elim)
    exact Or.inl (hnle.trans hp₀)
  have hn₀ : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    simp [p, pAt, hz] at hp₀
  let a := (q-p)/2
  let b := (r-q)/2
  let c := (s-r)/2
  obtain ⟨hq, ha⟩ : q = p+2*a ∧ 0 < a :=
    half_gap (pAt_odd hn₀) (pAt_odd (by omega)) (pAt_mono (by omega))
  obtain ⟨hr, hb⟩ : r = q+2*b ∧ 0 < b :=
    half_gap (pAt_odd (by omega)) (pAt_odd (by omega)) (pAt_mono (by omega))
  obtain ⟨hs, _⟩ : s = r+2*c ∧ 0 < c :=
    half_gap (pAt_odd (by omega)) (pAt_odd (by omega)) (pAt_mono (by omega))
  obtain ⟨hac, hodd, hcop, hdet⟩ := half_gap_constraints ha hb hq hr hs hcross
  have hr' : r = p + 2*(a+b) := by omega
  have hlarge : p ≤ 2*a*(a+b)+1 := by
    have hprod : p ≤ p*(c-a) := Nat.le_mul_of_pos_right _ (by omega)
    rcases hdet with h | h <;> omega
  have he₁ : Even (q-p) := ⟨a, by omega⟩
  have he₂ : Even (r-q) := ⟨b, by omega⟩
  have hrc : (p + (q-p) + (r-q)).Prime := by
    have heq : p + (q-p) + (r-q) = r := by omega
    rw [heq]
    exact Nat.prime_nth_prime _
  have hsize : 2*p ≤ (q-p)*((q-p)+(r-q)) + 2 := by
    rw [show q-p = 2*a by omega, show r-q = 2*b by omega]
    have hident : 2*a*(2*a+2*b) = 2*(2*a*(a+b)) := by ring
    omega
  have hfirst : p ≤ (q-p)^2 ∨ q < (r-q)^2 := by
    have heq : p + (q-p) = q := by omega
    simpa only [heq] using square_le_gap_or_lt he₁ he₂ hrc hsize
  have hrcap : 10^20 < r := by
    by_contra! h'
    exact no_square_gap_in_covered_range htable (by omega : 500 < p) h' hfirst
  have hsecond : q ≤ (r-q)^2 ∨ r ≤ (s-r)^2 := by
    rw [show r-q = 2*b by omega, show s-r = 2*c by omega, hq, hr']
    exact middle_or_last_gap_square hac hdet
  obtain ⟨hd, houter, _⟩ := determinant_gap_power_bounds
    (Nat.prime_nth_prime n).pos ha hac (show 2*a ≤ r-p by omega)
    (show 2*b ≤ r-p by omega) hdet (hglobal n)
  have hnarrow : narrowGaps C n := ⟨hrcap, hac, hodd, hcop, hd, houter, hfirst, hsecond⟩
  have hsign := half_gap_signed_identity hq hr hs hac
  rcases hcross with hh | hh
  · exact Or.inr (Or.inl ⟨hnarrow, hsign.1 hh⟩)
  · exact Or.inr (Or.inr ⟨hnarrow, hsign.2 hh⟩)

end OMA.R_mo_295632_R1
