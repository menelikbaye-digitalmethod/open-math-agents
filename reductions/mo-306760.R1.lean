import OMAStatements.S_mo_306760

/-! A nonunitary-perfect number with no squared odd prime factor is four
times an even perfect number. Only the case with a squared odd prime factor
remains. The divisor identity uses the correspondence d ↦ 2d. -/

namespace OMA.R_mo_306760_R1

open Finset OMA.S_mo_306760

private theorem common_two {n d : ℕ} (hd : d ∣ n)
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p * p ∣ n)
    (h : ¬ d.Coprime (n / d)) : 2 ∣ d ∧ 2 ∣ n / d := by
  obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpp := mul_dvd_mul ha hb
  rw [Nat.mul_div_cancel' hd] at hpp
  have he : p = 2 := by
    by_contra hn
    exact hsq p hp hn hpp
  exact he ▸ ⟨ha, hb⟩

private theorem four_dvd {n : ℕ} (hn : 0 < n)
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p * p ∣ n)
    (h : nonunitaryDivisorSum n = n) : 4 ∣ n := by
  by_contra hf
  have he : n.divisors.filter (fun d => ¬ d.Coprime (n / d)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro d hd hc
    have hdv := (Nat.mem_divisors.mp hd).1
    obtain ⟨ha, hb⟩ := common_two hdv hsq hc
    have hab := mul_dvd_mul ha hb
    rw [Nat.mul_div_cancel' hdv] at hab
    exact hf hab
  unfold nonunitaryDivisorSum at h
  rw [he, Finset.sum_empty] at h
  omega

private theorem sum_four_mul (k : ℕ) (hk : 0 < k)
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p * p ∣ 4 * k) :
    nonunitaryDivisorSum (4 * k) = 2 * ∑ d ∈ k.divisors, d := by
  let f : ℕ ↪ ℕ := ⟨fun d => 2 * d, fun a b h => by change 2 * a = 2 * b at h; omega⟩
  have hs : (4 * k).divisors.filter (fun d => ¬ d.Coprime (4 * k / d)) =
      k.divisors.map f := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdm, hc⟩ := Finset.mem_filter.mp hd
      have hdv := (Nat.mem_divisors.mp hdm).1
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := common_two hdv hsq hc
      have hk' : a * b = k := by
        have he := Nat.mul_div_cancel' hdv
        rw [hb] at he
        nth_rewrite 1 [ha] at he
        nlinarith only [he]
      exact Finset.mem_map.mpr ⟨a, Nat.mem_divisors.mpr ⟨⟨b, hk'.symm⟩, hk.ne'⟩, ha.symm⟩
    · intro hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
      obtain ⟨b, hb⟩ := (Nat.mem_divisors.mp ha).1
      have he : 4 * k = f a * (2 * b) := by
        change 4 * k = (2 * a) * (2 * b)
        rw [hb]
        ring
      have hfa : 0 < f a := by
        change 0 < 2 * a
        have := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 hk
        omega
      have hdiv : 4 * k / f a = 2 * b := by
        rw [he, Nat.mul_div_cancel_left _ hfa]
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨2 * b, he⟩, by omega⟩, ?_⟩
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, ⟨a, rfl⟩, hdiv.symm ▸ dvd_mul_right 2 b⟩
  rw [nonunitaryDivisorSum, hs, Finset.sum_map, Finset.mul_sum]
  rfl

private theorem odd_prime_factor {n : ℕ} (hn : Odd n) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ n) : Odd p := by
  exact hp.odd_of_ne_two fun h => hn.not_two_dvd_nat (h ▸ hd)

private theorem even_sigma_of_odd_squarefree {n : ℕ} (hn : Odd n)
    (hs : Squarefree n) (hne : n ≠ 1) : Even (∑ d ∈ n.divisors, d) := by
  obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hne
  have hop := odd_prime_factor hn hp (dvd_mul_right p q)
  have hc := Nat.coprime_of_squarefree_mul hs
  rw [hc.sum_divisors_mul, hp.divisors]
  obtain ⟨a, ha⟩ := hop
  have hd : 2 ∣ p+1 := ⟨a+1, by omega⟩
  apply even_iff_two_dvd.mpr
  have hes : (∑ d ∈ ({1,p} : Finset ℕ), d) = p+1 := by
    rw [Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton]
    omega
  rw [hes]
  exact dvd_mul_of_dvd_left hd _

private theorem odd_squarefree_not_perfect {k : ℕ} (hk : 0 < k) (ho : Odd k)
    (hs : Squarefree k) : ¬ Nat.Perfect k := by
  intro hpfc
  have hsum := (Nat.perfect_iff_sum_divisors_eq_two_mul hk).mp hpfc
  have hk1 : k ≠ 1 := by
    rintro rfl
    norm_num at hsum
  obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hk1
  by_cases hq1 : q = 1
  · subst q
    rw [mul_one, hp.divisors] at hsum
    have hq : (∑ d ∈ ({1,p} : Finset ℕ), d) = p+1 := by
      rw [Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton]
      omega
    rw [hq] at hsum
    exact hp.ne_one (by omega)
  · have hoq : Odd q := (Nat.odd_mul.mp ho).2
    have hsq : Squarefree q := hs.squarefree_of_dvd (dvd_mul_left q p)
    have hσq := even_sigma_of_odd_squarefree hoq hsq hq1
    have hσp := even_sigma_of_odd_squarefree
      (odd_prime_factor ho hp (dvd_mul_right p q)) hp.squarefree hp.ne_one
    have h4 : 4 ∣ (∑ d ∈ (p * q).divisors, d) := by
      rw [(Nat.coprime_of_squarefree_mul hs).sum_divisors_mul]
      exact mul_dvd_mul (even_iff_two_dvd.mp hσp) (even_iff_two_dvd.mp hσq)
    rw [hsum] at h4
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := h4
    omega

theorem squarefree_odd_part {n : ℕ} (hn : 0 < n)
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p * p ∣ n)
    (h : nonunitaryDivisorSum n = n) :
    ∃ k : ℕ, n = 4 * k ∧ Nat.Perfect k ∧ Even k := by
  obtain ⟨k, rfl⟩ := four_dvd hn hsq h
  have hk : 0 < k := by omega
  have hp : Nat.Perfect k := by
    apply (Nat.perfect_iff_sum_divisors_eq_two_mul hk).mpr
    rw [sum_four_mul k hk hsq] at h
    omega
  refine ⟨k, rfl, hp, ?_⟩
  rcases Nat.even_or_odd k with he | ho
  · exact he
  · have hs : Squarefree k := Nat.squarefree_iff_prime_squarefree.mpr fun p hpp hd => by
      by_cases hp2 : p = 2
      · subst p
        exact ho.not_two_dvd_nat ((dvd_mul_right 2 2).trans hd)
      · exact hsq p hpp hp2 (hd.trans (dvd_mul_left k 4))
    exact (odd_squarefree_not_perfect hk ho hs hp).elim

/-- There are no positive odd nonunitary-perfect numbers with a squared prime factor. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ n) →
    nonunitaryDivisorSum n ≠ n

/-- Classify the even nonunitary-perfect numbers with a squared odd prime factor. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ n) →
    nonunitaryDivisorSum n = n →
    ∃ k : ℕ, n = 4 * k ∧ Nat.Perfect k ∧ Even k

theorem main : H1 → H2 → type_of% @OMA.S_mo_306760.main := by
  intro oddCase evenCase n hn h
  by_cases hs : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ n
  · rcases Nat.even_or_odd n with he | ho
    · exact evenCase n hn he hs h
    · exact (oddCase n hn ho hs h).elim
  · exact squarefree_odd_part hn
      (fun p hp hp2 hd => hs ⟨p, hp, hp2, hd⟩) h

end OMA.R_mo_306760_R1
