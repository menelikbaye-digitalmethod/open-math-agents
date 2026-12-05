import OMAStatements.S_oeis_a301776

-- Credit: @wesleyfei1

/-!
Reduce bounded Goldbach representations near twice a prime to additive
coverage by deficits from that prime. The first five deficits force a
prime quartet. A finite sieve modulo 210 then forces more predecessors
in each of the three surviving residue classes.
-/
namespace OMA.R_oeis_a301776_R1

open OMA.S_oeis_a301776

private theorem large_prime_mod_ne_zero {q m : ℕ} (hq : q.Prime)
    (hm : 2 ≤ m) (hgt : m < q) : q % m ≠ 0 := by
  intro hz
  exact (Nat.ne_of_lt hgt) ((Nat.dvd_prime_two_le hq hm).mp (Nat.dvd_of_mod_eq_zero hz))

private theorem deficit_representation {p t : ℕ} (hp : p.Prime)
    (ht : 2 * t + 2 < p) (hg : goldbachUpTo p) :
    ∃ a ≤ t, (p - 2 * a).Prime ∧ (p - 2 * (t - a)).Prime := by
  have he : Even (2 * p - 2 * t) := ⟨p - t, by omega⟩
  obtain ⟨q, r, hq, hr, hqp, hrp, hs⟩ := hg (2 * p - 2 * t) (by omega) (by omega) he
  have hpo := hp.eq_two_or_odd.resolve_left (by omega)
  have hqo := hq.eq_two_or_odd.resolve_left (by omega)
  have hro := hr.eq_two_or_odd.resolve_left (by omega)
  let a := (p - q) / 2
  have ha : 2 * a = p - q := by dsimp [a]; omega
  have hq' : p - 2 * a = q := by omega
  have hr' : p - 2 * (t - a) = r := by omega
  exact ⟨a, by omega, by simpa only [hq'] using hq, by simpa only [hr'] using hr⟩

private theorem quartet {p : ℕ} (hp : p.Prime) (hb : 17 < p) (hg : goldbachUpTo p) :
    (p - 2).Prime ∧ (p - 6).Prime ∧ (p - 8).Prime := by
  obtain ⟨a, ha, hpa, hpb⟩ := deficit_representation hp (t := 1) (by omega) hg
  have hTwo : (p - 2).Prime := by
    interval_cases a
    · simpa using hpb
    · simpa using hpa
  have hmod : p % 3 = 1 := by
    have h1 := large_prime_mod_ne_zero hp (by decide : 2 ≤ 3) (by omega)
    have h2 := large_prime_mod_ne_zero hTwo (by decide : 2 ≤ 3) (by omega)
    omega
  have hbad (d : ℕ) (hd : d % 3 = 2) (hsmall : d ≤ 5) : ¬ (p - 2 * d).Prime := by
    intro h
    exact large_prime_mod_ne_zero h (by decide : 2 ≤ 3) (by omega) (by omega)
  have hSix : (p - 6).Prime := by
    obtain ⟨a, ha, hpa, hpb⟩ := deficit_representation hp (t := 3) (by omega) hg
    interval_cases a
    · simpa using hpb
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpb)).elim
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpa)).elim
    · simpa using hpa
  have hEight : (p - 8).Prime := by
    obtain ⟨a, ha, hpa, hpb⟩ := deficit_representation hp (t := 5) (by omega) hg
    interval_cases a
    · exact (hbad 5 (by decide) (by decide) (by simpa using hpb)).elim
    · simpa using hpb
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpa)).elim
    · exact (hbad 2 (by decide) (by decide) (by simpa using hpb)).elim
    · simpa using hpa
    · exact (hbad 5 (by decide) (by decide) (by simpa using hpa)).elim
  exact ⟨hTwo, hSix, hEight⟩

private theorem quartet_residue {p : ℕ} (hp : p.Prime) (hb : 17 < p)
    (hTwo : (p - 2).Prime) (hSix : (p - 6).Prime) (hEight : (p - 8).Prime) :
    p % 210 = 199 ∨ p % 210 = 109 ∨ p % 210 = 19 := by
  have hp2 := hp.eq_two_or_odd.resolve_left (by omega)
  have h03 := large_prime_mod_ne_zero hp (by decide : 2 ≤ 3) (by omega)
  have h23 := large_prime_mod_ne_zero hTwo (by decide : 2 ≤ 3) (by omega)
  have hp3 : p % 3 = 1 := by omega
  have avoid (c m : ℕ) (hc : c ≤ 8) (hm : 2 ≤ m) (hm' : m ≤ 7)
      (hq : (p - c).Prime) : p % m ≠ c % m := by
    intro h
    exact large_prime_mod_ne_zero hq hm (by omega) (Nat.sub_mod_eq_zero_of_mod_eq h)
  have h05 : p % 5 ≠ 0 := large_prime_mod_ne_zero hp (by decide) (by omega)
  have h25 : p % 5 ≠ 2 := by simpa using avoid 2 5 (by decide) (by decide) (by decide) hTwo
  have h65 : p % 5 ≠ 1 := by simpa using avoid 6 5 (by decide) (by decide) (by decide) hSix
  have h85 : p % 5 ≠ 3 := by simpa using avoid 8 5 (by decide) (by decide) (by decide) hEight
  have hp5 : p % 5 = 4 := by omega
  have h07 : p % 7 ≠ 0 := large_prime_mod_ne_zero hp (by decide) (by omega)
  have h27 : p % 7 ≠ 2 := by simpa using avoid 2 7 (by decide) (by decide) (by decide) hTwo
  have h67 : p % 7 ≠ 6 := by simpa using avoid 6 7 (by decide) (by decide) (by decide) hSix
  have h87 : p % 7 ≠ 1 := by simpa using avoid 8 7 (by decide) (by decide) (by decide) hEight
  have hp7 : p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 := by omega
  clear hp hb hTwo hSix hEight h03 h23 avoid h05 h25 h65 h85 h07 h27 h67 h87
  omega

private theorem prime_coprime_210 {q : ℕ} (hq : q.Prime) (h : 7 < q) : q.Coprime 210 := by
  have notDvd (d : ℕ) (hd : 0 < d) (hle : d ≤ 7) : ¬ q ∣ d :=
    fun he => (not_le_of_gt (lt_of_le_of_lt hle h)) (Nat.le_of_dvd hd he)
  apply hq.coprime_iff_not_dvd.mpr
  rw [show 210 = 2 * 3 * 5 * 7 by decide]
  simp only [hq.dvd_mul, notDvd 2 (by decide) (by decide), notDvd 3 (by decide) (by decide),
    notDvd 5 (by decide) (by decide), notDvd 7 (by decide) (by decide), or_self, not_false_eq_true]

private theorem force_deficit {p r t d : ℕ} (hp : p.Prime) (hg : goldbachUpTo p)
    (hb : 2 * t + 7 < p) (htr : 2 * t ≤ 210) (hr : p % 210 = r)
    (certificate : ∀ a : Fin (t + 1),
      ((r + 210 - 2 * a.val) % 210).Coprime 210 →
      ((r + 210 - 2 * (t - a.val)) % 210).Coprime 210 →
      a.val = d ∨ t - a.val = d) : (p - 2 * d).Prime := by
  have applySieve (a : ℕ) (ha : a ≤ t) (haPrime : (p - 2 * a).Prime) :
      ((r + 210 - 2 * a) % 210).Coprime 210 := by
    have he : (r + 210 - 2 * a) % 210 = (p - 2 * a) % 210 := by omega
    rw [he, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact prime_coprime_210 haPrime (by omega)
  obtain ⟨a, ha, hpa, hpb⟩ := deficit_representation hp (t := t) (by omega) hg
  rcases certificate ⟨a, by omega⟩ (applySieve a ha hpa)
      (applySieve (t - a) (by omega) hpb) with hd | hd
  · simpa only [← hd] using hpa
  · simpa only [← hd] using hpb

private theorem pattern199 {p : ℕ} (hp : p.Prime) (hg : goldbachUpTo p)
    (hb : 53 < p) (hr : p % 210 = 199)
    (hTwo : (p - 2).Prime) (hSix : (p - 6).Prime) (hEight : (p - 8).Prime) :
    ∀ d ∈ ({0, 1, 3, 4, 10, 13} : Finset ℕ), (p - 2 * d).Prime := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hp
  · exact hTwo
  · exact hSix
  · exact hEight
  · exact force_deficit hp hg (t := 11) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 23) (by omega) (by decide) hr (by decide)

private theorem pattern109 {p : ℕ} (hp : p.Prime) (hg : goldbachUpTo p)
    (hb : 53 < p) (hr : p % 210 = 109)
    (hTwo : (p - 2).Prime) (hSix : (p - 6).Prime) (hEight : (p - 8).Prime) :
    ∀ d ∈ ({0, 1, 3, 4, 6, 10, 13, 15} : Finset ℕ), (p - 2 * d).Prime := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hp
  · exact hTwo
  · exact hSix
  · exact hEight
  · exact force_deficit hp hg (t := 9) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 11) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 17) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 15) (by omega) (by decide) hr (by decide)

private theorem pattern19 {p : ℕ} (hp : p.Prime) (hg : goldbachUpTo p)
    (hb : 53 < p) (hr : p % 210 = 19)
    (hTwo : (p - 2).Prime) (hSix : (p - 6).Prime) (hEight : (p - 8).Prime) :
    ∀ d ∈ ({0, 1, 3, 4, 9, 10, 15, 16, 19} : Finset ℕ), (p - 2 * d).Prime := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hp
  · exact hTwo
  · exact hSix
  · exact hEight
  · exact force_deficit hp hg (t := 9) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 11) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 15) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 17) (by omega) (by decide) hr (by decide)
  · exact force_deficit hp hg (t := 23) (by omega) (by decide) hr (by decide)

/-- In residue class 199, eventually some upper-half Goldbach sum is missed
by every pair of allowed deficits, even with the forced prime pattern. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ p > B, p % 210 = 199 →
    (∀ d ∈ ({0, 1, 3, 4, 10, 13} : Finset ℕ), (p - 2 * d).Prime) →
    ∃ t : ℕ, 2 * t + 2 < p ∧ ∀ a ≤ t,
      ¬ ((p - 2 * a).Prime ∧ (p - 2 * (t - a)).Prime)

/-- In residue class 109 the forced prime predecessors include deficits
6, 10, 13 and 15 in addition to the quartet. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p > B, p % 210 = 109 →
    (∀ d ∈ ({0, 1, 3, 4, 6, 10, 13, 15} : Finset ℕ), (p - 2 * d).Prime) →
    ∃ t : ℕ, 2 * t + 2 < p ∧ ∀ a ≤ t,
      ¬ ((p - 2 * a).Prime ∧ (p - 2 * (t - a)).Prime)

/-- In residue class 19 the forced prime predecessors include deficits
9, 10, 15, 16 and 19 in addition to the quartet. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ p > B, p % 210 = 19 →
    (∀ d ∈ ({0, 1, 3, 4, 9, 10, 15, 16, 19} : Finset ℕ), (p - 2 * d).Prime) →
    ∃ t : ℕ, 2 * t + 2 < p ∧ ∀ a ≤ t,
      ¬ ((p - 2 * a).Prime ∧ (p - 2 * (t - a)).Prime)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a301776.main := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  apply (Set.finite_Iic (max 53 (max A (max B C)))).subset
  intro p hp
  obtain ⟨prime, goldbach⟩ := hp
  change p ≤ max 53 (max A (max B C))
  by_contra! hlarge
  have hbase : 53 < p := by omega
  obtain ⟨hTwo, hSix, hEight⟩ := quartet prime (by omega) goldbach
  obtain ⟨t, ht, hgap⟩ : ∃ t : ℕ, 2 * t + 2 < p ∧ ∀ a ≤ t,
      ¬ ((p - 2 * a).Prime ∧ (p - 2 * (t - a)).Prime) := by
    rcases quartet_residue prime (by omega) hTwo hSix hEight with hr | hr | hr
    · exact hA p (by omega) hr (pattern199 prime goldbach hbase hr hTwo hSix hEight)
    · exact hB p (by omega) hr (pattern109 prime goldbach hbase hr hTwo hSix hEight)
    · exact hC p (by omega) hr (pattern19 prime goldbach hbase hr hTwo hSix hEight)
  obtain ⟨a, ha, hap, hbp⟩ := deficit_representation prime ht goldbach
  exact hgap a ha ⟨hap, hbp⟩

end OMA.R_oeis_a301776_R1
