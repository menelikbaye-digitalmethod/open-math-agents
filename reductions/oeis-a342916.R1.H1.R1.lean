import OMAReductions.R_oeis_a342916_R1

/-!
# Squarefree candidates for the Dedekind psi conjecture

An even squarefree composite cannot satisfy the divisibility, by the argument in
note #501432 by @savioxavier. An odd squarefree composite with at most ten prime
factors would have to satisfy `ψ(n) = 2 * (n + 1)`. In that equation, a prime
divisor of `n` larger than two excludes the residue class minus one modulo
that prime from the support. The exclusions for 3 and 5 make the shifted-prime
product too small for the equation.

Li, Ma and Zhang prove a six-prime lower bound for the related equation
`σ(n) = 2 * (n + 1)` on all odd integers (doi:10.5486/PMD.2013.5125).
-/

namespace OMA.R_oeis_a342916_R1_H1_R1

open OMA.S_oeis_a342916

private lemma psi_squarefree {n : ℕ} (hs : Squarefree n) :
    psi n = ∏ p ∈ n.primeFactors, (p + 1) := by
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  simp

-- uses note #501432
private lemma odd_of_squarefree_dvd {n : ℕ} (hn : 1 < n) (hs : Squarefree n)
    (hm : ¬ IsPrimePow n) (hd : n + 1 ∣ psi n) : Odd n := by
  by_contra ho
  have he : 2 ∣ n := (Nat.not_odd_iff_even.mp ho).two_dvd
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, by omega⟩
  let s := n.primeFactors.erase 2
  have hntr := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp hm
  obtain ⟨q, hq, hqne⟩ := hntr.exists_ne 2
  have hqs : q ∈ s := Finset.mem_erase.mpr ⟨hqne, hq⟩
  have prime (p : ℕ) (hp : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have lower (p : ℕ) (hp : p ∈ s) : 3 ≤ p := by
    have := (prime p hp).two_le
    have := (Finset.mem_erase.mp hp).1
    omega
  have shift (p : ℕ) (hp : p ∈ s) : p + 1 = 2 * ((p + 1) / 2) := by
    have := Nat.odd_iff.mp ((prime p hp).odd_of_ne_two (Finset.mem_erase.mp hp).1)
    omega
  let C := ∏ p ∈ s, (p + 1) / 2
  have hsplit : (∏ p ∈ s, (p + 1)) = 2 ^ s.card * C := by
    calc
      _ = ∏ p ∈ s, 2 * ((p + 1) / 2) := Finset.prod_congr rfl shift
      _ = _ := by simp [C, Finset.prod_mul_distrib]
  have hpsi : psi n = 2 ^ s.card * (3 * C) := by
    rw [psi_squarefree hs, ← Finset.mul_prod_erase _ (fun p : ℕ => p + 1) htwo]
    change 3 * (∏ p ∈ s, (p + 1)) = _
    rw [hsplit, mul_left_comm]
  have hcop : Nat.Coprime (n + 1) 2 := Nat.Coprime.of_dvd_right he (by simp)
  have hdiv : n + 1 ∣ 3 * C :=
    (hcop.pow_right _).dvd_of_dvd_mul_left (hpsi ▸ hd)
  have hC : 0 < C := Finset.prod_pos fun p hp => by have := lower p hp; omega
  have hbase : 3 * ((q + 1) / 2) ≤ 2 * q := by have := lower q hqs; omega
  have hrest : (∏ p ∈ s.erase q, (p + 1) / 2) ≤ ∏ p ∈ s.erase q, p :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => by omega)
  have hbound : 3 * C ≤ n := calc
    3 * C = (3 * ((q + 1) / 2)) * (∏ p ∈ s.erase q, (p + 1) / 2) := by
      dsimp only [C]
      rw [← Finset.mul_prod_erase s (fun p => (p + 1) / 2) hqs, mul_assoc]
    _ ≤ (2 * q) * (∏ p ∈ s.erase q, p) := Nat.mul_le_mul hbase hrest
    _ = 2 * (∏ p ∈ s, p) := by
      rw [mul_assoc, Finset.mul_prod_erase s (fun p => p) hqs]
    _ = n := (Finset.mul_prod_erase _ (fun p => p) htwo).trans (Nat.prod_primeFactors_of_squarefree hs)
  have := Nat.le_of_dvd (Nat.mul_pos (by decide) hC) hdiv
  omega

private lemma rad_lt_shifts {s : Finset ℕ} (hs : s.Nonempty)
    (hp : ∀ p ∈ s, 0 < p) : (∏ p ∈ s, p) < ∏ p ∈ s, (p + 1) := by
  obtain ⟨p, hp'⟩ := hs
  have hpos : 0 < ∏ q ∈ s.erase p, q :=
    Finset.prod_pos fun q hq => hp q (Finset.mem_of_mem_erase hq)
  have hle : (∏ q ∈ s.erase p, q) ≤ ∏ q ∈ s.erase p, (q + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  calc
    _ = p * (∏ q ∈ s.erase p, q) := (Finset.mul_prod_erase s (fun p => p) hp').symm
    _ < (p + 1) * (∏ q ∈ s.erase p, q) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self p) hpos
    _ ≤ (p + 1) * (∏ q ∈ s.erase p, (q + 1)) := Nat.mul_le_mul_left _ hle
    _ = _ := Finset.mul_prod_erase s (fun q => q + 1) hp'

private lemma rad_succ_lt_shifts {s : Finset ℕ} (hs : s.Nontrivial)
    (hp : ∀ p ∈ s, 0 < p) : (∏ p ∈ s, p) + 1 < ∏ p ∈ s, (p + 1) := by
  obtain ⟨p, hp', q, hq, hne⟩ := hs
  have hs' : (s.erase p).Nonempty := ⟨q, Finset.mem_erase.mpr ⟨hne.symm, hq⟩⟩
  have hlt := rad_lt_shifts hs' (fun q hq => hp q (Finset.mem_of_mem_erase hq))
  have hpos : 0 < ∏ q ∈ s.erase p, q :=
    Finset.prod_pos fun q hq => hp q (Finset.mem_of_mem_erase hq)
  have hmul := Nat.mul_le_mul_left (p + 1) hlt
  calc
    _ = p * (∏ q ∈ s.erase p, q) + 1 := by rw [Finset.mul_prod_erase s (fun p => p) hp']
    _ < (p + 1) * ((∏ q ∈ s.erase p, q) + 1) := by
      rw [Nat.mul_succ, Nat.add_mul, one_mul]
      have := hp p hp'
      omega
    _ ≤ (p + 1) * (∏ q ∈ s.erase p, (q + 1)) := hmul
    _ = _ := Finset.mul_prod_erase s (fun q => q + 1) hp'

/-- Normalize the shift ratio at the cutoff. Every normalized factor above the
cutoff is at most one. Below it, multiplying in all admissible primes can only
increase the product. -/
private lemma ratio_bound {s : Finset ℕ} {m b : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hm : 0 < m) (hr : s.card ≤ b) (hs : ∀ p ∈ s, p.Prime ∧ P p) :
    (∏ p ∈ s, ((p : ℚ) + 1) / p) ≤
      (((m : ℚ) + 1) / m) ^ b *
        (∏ p ∈ (Finset.range m).filter (fun p => p.Prime ∧ P p),
          (((p : ℚ) + 1) / p) / (((m : ℚ) + 1) / m)) := by
  let c := ((m : ℚ) + 1) / m
  let f (p : ℕ) := (((p : ℚ) + 1) / p) / c
  let t := (Finset.range m).filter (fun p => p.Prime ∧ P p)
  let u := s.filter (· < m)
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  have hc : 0 < c := div_pos (by positivity) hmQ
  have hc1 : 1 ≤ c := (le_div_iff₀ hmQ).mpr (by linarith)
  have cmp (p : ℕ) (hp : 0 < p) (h : m ≤ p) : f p ≤ 1 := by
    have hpQ : 0 < (p : ℚ) := by exact_mod_cast hp
    apply (div_le_iff₀ hc).2
    rw [one_mul, show c = ((m : ℚ) + 1) / m from rfl, div_le_div_iff₀ hpQ hmQ]
    have hQ : (m : ℚ) ≤ p := by exact_mod_cast h
    linarith
  have cmp' (p : ℕ) (hp : 0 < p) (h : p ≤ m) : 1 ≤ f p := by
    have hpQ : 0 < (p : ℚ) := by exact_mod_cast hp
    apply (le_div_iff₀ hc).2
    rw [one_mul, show c = ((m : ℚ) + 1) / m from rfl, div_le_div_iff₀ hmQ hpQ]
    have hQ : (p : ℚ) ≤ m := by exact_mod_cast h
    linarith
  have f_nonneg (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have hu : u ⊆ t := by
    intro p hp
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hs p hmem⟩
  have hprod : (∏ p ∈ s, f p) ≤ ∏ p ∈ t, f p :=
    (Finset.prod_le_prod_of_subset_of_le_one (Finset.filter_subset _ _)
      (fun p _ => f_nonneg p) (fun p hp hpu =>
        cmp p (hs p hp).1.pos (by
          by_contra! h
          exact hpu (Finset.mem_filter.mpr ⟨hp, h⟩)))).trans
    (Finset.prod_le_prod_of_subset_of_one_le hu (fun p _ => f_nonneg p)
      (fun p hp _ => cmp' p (Finset.mem_filter.mp hp).2.1.pos
        (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le))
  calc
    _ = c ^ s.card * ∏ p ∈ s, f p := by
      rw [← Finset.prod_const c, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun p _ => by dsimp [f]; field_simp [hc.ne'])
    _ ≤ c ^ b * ∏ p ∈ t, f p :=
      mul_le_mul (pow_le_pow_right₀ hc1 hr) hprod
        (Finset.prod_nonneg fun p _ => f_nonneg p) (pow_nonneg hc.le _)

private lemma no_small_support {n : ℕ} (hn : 1 < n) (hns : Squarefree n)
    (hnp : ¬ IsPrimePow n) (ho : Odd n) (hd : n + 1 ∣ psi n)
    (hr : n.primeFactors.card ≤ 10) : False := by
  let s := n.primeFactors
  have hnat : (∏ p ∈ s, p) = n := Nat.prod_primeFactors_of_squarefree hns
  have hshift : (∏ p ∈ s, (p + 1)) = psi n := (psi_squarefree hns).symm
  have hpr (p : ℕ) (hp : p ∈ s) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hodd (p : ℕ) (hp : p ∈ s) : 2 < p := by
    have hne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    have := (hpr p hp).two_le
    omega
  have hnontrivial : s.Nontrivial := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp hnp
  have hlo : n + 1 < psi n := by
    rw [← hshift, ← hnat]
    exact rad_succ_lt_shifts hnontrivial (fun p hp => (hpr p hp).pos)
  have cast_ratio : (∏ p ∈ s, ((p : ℚ) + 1) / p) = (psi n : ℚ) / n := by
    rw [Finset.prod_div_distrib, ← hshift, ← hnat]
    push_cast
    rfl
  have hnQ : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have lt_of_ratio {k : ℕ} (h : (∏ p ∈ s, ((p : ℚ) + 1) / p) < k) :
      psi n < k * n := by
    rw [cast_ratio, div_lt_iff₀ hnQ] at h
    exact_mod_cast h
  have hhi : psi n < 3 * n := lt_of_ratio <|
    (ratio_bound (m := 19) (P := fun p => 2 < p) (by decide) hr
      (fun p hp => ⟨hpr p hp, hodd p hp⟩)).trans_lt (by decide +kernel)
  obtain ⟨k, hk⟩ := hd
  have hk2 : k = 2 := by
    have lower : 1 < k := by
      by_contra! h
      have := Nat.mul_le_mul_left (n + 1) h
      omega
    have upper : k < 3 := by
      by_contra! h
      have := Nat.mul_le_mul_left (n + 1) h
      omega
    omega
  have heq : psi n = 2 * (n + 1) := by rw [hk, hk2, mul_comm]
  have residue {r p : ℕ} (hdiv : r ∣ n) (hr2 : 2 < r) (hp : p ∈ s) :
      p % r ≠ r - 1 := by
    intro hbad
    have hrpos : 0 < r := by omega
    have h₁ : r ∣ p + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      have : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hbad, this, Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.mod_self]
    have h₂ := h₁.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) hp)
    rw [hshift, heq, Nat.dvd_iff_mod_eq_zero, Nat.mul_mod] at h₂
    have h₃ : (n + 1) % r = 1 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h₃, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hr2] at h₂
    exact (by decide : (2 : ℕ) ≠ 0) h₂
  have hlow : psi n < 2 * n := by
    apply lt_of_ratio
    by_cases h3 : 3 ∣ n
    · exact (ratio_bound (m := 61) (P := fun p => 2 < p ∧ p % 3 ≠ 2) (by decide) hr
        (fun p hp => ⟨hpr p hp, hodd p hp, residue h3 (by decide) hp⟩)).trans_lt
        (by decide +kernel)
    · have hne3 (p : ℕ) (hp : p ∈ s) : p ≠ 3 := by
        rintro rfl
        exact h3 (Nat.dvd_of_mem_primeFactors hp)
      have hfive (p : ℕ) (hp : p ∈ s) : 5 ≤ p := by
        have := hodd p hp
        have := hne3 p hp
        have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) (hpr 4 hp)
        omega
      by_cases h5 : 5 ∣ n
      · exact (ratio_bound (m := 37) (P := fun p => 5 ≤ p ∧ p % 5 ≠ 4) (by decide) hr
          (fun p hp => ⟨hpr p hp, hfive p hp, residue h5 (by decide) hp⟩)).trans_lt
          (by decide +kernel)
      · have hseven (p : ℕ) (hp : p ∈ s) : 7 ≤ p := by
          have := hfive p hp
          have hne5 : p ≠ 5 := by rintro rfl; exact h5 (Nat.dvd_of_mem_primeFactors hp)
          have h6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) (hpr 6 hp)
          omega
        exact (ratio_bound (m := 23) (P := fun p => 7 ≤ p) (by decide) hr
          (fun p hp => ⟨hpr p hp, hseven p hp⟩)).trans_lt (by decide +kernel)
  omega

/-- Odd squarefree candidates with at least eleven prime factors including 3. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 11 ≤ n.primeFactors.card → 3 ∣ n → ¬ n + 1 ∣ psi n

/-- Odd squarefree candidates with at least eleven prime factors excluding 3. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → 11 ≤ n.primeFactors.card → ¬ 3 ∣ n → ¬ n + 1 ∣ psi n

theorem main : H1 → H2 → OMA.R_oeis_a342916_R1.H1 := by
  intro h1 h2 n hn hnp hs hd
  have ho := odd_of_squarefree_dvd hn hs hnp hd
  have hr : 11 ≤ n.primeFactors.card := by
    by_contra! h
    exact no_small_support hn hs hnp ho hd (by omega)
  by_cases h3 : 3 ∣ n
  · exact h1 n hs ho hr h3 hd
  · exact h2 n hs ho hr h3 hd

end OMA.R_oeis_a342916_R1_H1_R1
