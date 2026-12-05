import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H1
-- Credit: @tsik2011-dev

/-!
# Dyadic Ratio Ceiling, Forced 3 ∈ S', and Parity Split for Saturated Seeds

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1.H1` cleanly by proving unconditionally:
1. `seed_shift_structure`: the prime shifts in `S'` satisfy Graham's `facts` (`S1`, `S2`), and
   every prime divisor `c ∣ ordCompl[q] (2 ^ a + 1)` lies in `S'` and divides no shift `1 + p`.
2. `forest_bounds`: via `Graham1052.path_bound` + `Graham1052.tail_bound`,
   `∏ p ∈ S', (1 + 1 / p) ≤ 16777216 / 5803245`, and if `3 ∉ S'` then
   `∏ p ∈ S', (1 + 1 / p) ≤ 8388608 / 5803245`.
3. `rat_lower_bound`: `32 * q ^ j ≤ 33 * 2 ^ (k₀ - 1) * ∏ p ∈ S', (1 + 1 / p)`.
4. `qj_lt_three_mul`: unconditionally `q ^ j < 3 * 2 ^ (k₀ - 1)` (eliminating the entire
   upper dyadic regime `3 * 2 ^ (k₀ - 1) ≤ q ^ j`).
5. `three_mem_of_high_band`: whenever `3 * 2 ^ (k₀ - 1) ≤ 2 * q ^ j`, necessarily `3 ∈ S'`
   and `5 ≤ q` (eliminating `q = 3` in the upper half-band).

We then split the narrow surviving dyadic window `2 ^ (k₀ - 1) < q ^ j < 3 * 2 ^ (k₀ - 1)` into:
- `H1`: Low dyadic band `3 ≤ k₀`, `2 ^ (k₀ - 1) < q ^ j`, `2 * q ^ j < 3 * 2 ^ (k₀ - 1)`
  (note `k₀ = 2` is vacuous here).
- `H2`: High dyadic band `5 ≤ q`, `2 ≤ k₀`, `3 * 2 ^ (k₀ - 1) ≤ 2 * q ^ j < 6 * 2 ^ (k₀ - 1)`
  with `3 ∈ S'`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1

private lemma two_dvd_one_add_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ 1 + p := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact (hp2 rfl).elim
  · omega

private lemma not_two_dvd_pow_add_one {a : ℕ} (ha : 1 ≤ a) : ¬ 2 ∣ 2 ^ a + 1 := by
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  omega

private lemma seed_shift_mem {a k₀ q c : ℕ} {S' : Finset ℕ}
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p)
    (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p))) : c ∈ S' := by
  rw [hbal] at hd
  rcases hc.dvd_mul.mp hd with hpow | hprod
  · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hpow))).elim
  · obtain ⟨p, hpS, hcp⟩ := (hc.prime.dvd_finsetProd_iff _).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hS' p hpS).1).mp hcp]

private lemma seed_shift_not_sq {a k₀ q c : ℕ} {S' : Finset ℕ}
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p)
    (hc : c.Prime) (hc2 : c ≠ 2) :
    ¬ c * c ∣ ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) := by
  intro hd
  have hcS : c ∈ S' := seed_shift_mem hS' hbal hc hc2 ((dvd_mul_right c c).trans hd)
  rw [hbal, ← Finset.mul_prod_erase S' (fun p => p) hcS, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (a + 1 - k₀) * ∏ p ∈ S'.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases hc.dvd_mul.mp h1 with hpow | hprod
  · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hpow))
  · obtain ⟨p, hpS, hcp⟩ := (hc.prime.dvd_finsetProd_iff _).mp hprod
    have hpeq := (Nat.prime_dvd_prime_iff_eq hc (hS' p (Finset.mem_of_mem_erase hpS)).1).mp hcp
    exact (Finset.ne_of_mem_erase hpS) hpeq.symm

private lemma seed_shift_structure {a k₀ q : ℕ} {S' : Finset ℕ}
    (ha5 : 5 ≤ a)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S', c ∣ p + 1 → c ∈ S') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ S', ∀ p' ∈ S', c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hc2 p hpS hcd
    have h1 : c ∣ 1 + p := by simpa [Nat.add_comm] using hcd
    exact seed_shift_mem hS' hbal hc hc2 (dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem _ hpS)) _)
  · intro c hc hc2 p hpS p' hpS' hd hd'
    by_contra hne
    apply seed_shift_not_sq hS' hbal hc hc2
    have hsub : ({p, p'} : Finset ℕ) ⊆ S' := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hpS
      · rw [Finset.mem_singleton.mp hx]; exact hpS'
    have h1 : (1 + p) * (1 + p') ∣ ∏ x ∈ S', (1 + x) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
      rwa [Finset.prod_pair hne] at this
    have h2 : c ∣ 1 + p := by simpa [Nat.add_comm] using hd
    have h2' : c ∣ 1 + p' := by simpa [Nat.add_comm] using hd'
    exact dvd_mul_of_dvd_right ((mul_dvd_mul h2 h2').trans h1) _
  · intro c hc hcord
    have hc2 : c ≠ 2 := by
      intro hc2eq
      subst hc2eq
      exact not_two_dvd_pow_add_one (by omega : 1 ≤ a) (hcord.trans (Nat.ordCompl_dvd _ _))
    refine ⟨seed_shift_mem hS' hbal hc hc2 (dvd_mul_of_dvd_left hcord _), ?_⟩
    intro p hpS hcp
    exact seed_shift_not_sq hS' hbal hc hc2
      (mul_dvd_mul hcord (hcp.trans (Finset.dvd_prod_of_mem _ hpS)))

private lemma forest_bound_of_small {a k₀ q : ℕ} {S' : Finset ℕ}
    (ha5 : 5 ≤ a)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) :
    ∃ g : ℕ → ℕ,
      (∀ r ∈ S'.filter (fun r => g r ∉ S'), ∃ k, r + 1 = 2 ^ k) ∧
      ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤
        (∏ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191),
          (((r : ℚ) + 1) / ((r : ℚ) - 1))) * (2048 / 2047) := by
  obtain ⟨hS1, hS2, _⟩ := seed_shift_structure ha5 hS' hbal
  obtain ⟨g, hg⟩ := Graham1052.exists_child
  let β : ℕ → ℚ := fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hpos : ∀ p ∈ S', 0 < p := fun p hp => (hS' p hp).1.pos
  have hB : ∀ p ∈ S', 1 + 1 / (p : ℚ) ≤ β p :=
    fun p hp => Graham1052.one_add_le_B (hS' p hp).1.two_le
  have hβpos : ∀ p ∈ S', 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [hB p hp]
  have hg1 : ∀ p ∈ S', g p ∈ S' → g p ≠ 1 := fun p _ h h1 => by
    have := (hS' _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgS' : ∀ p ∈ S', g p ≠ 1 → g p ∈ S' := fun p hp h =>
    hS1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2 p hp (hg p).1
  have hpath := Graham1052.path_bound g β S'.card S' rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := Graham1052.two_mul_le hc.1 hc.2 (hS' p hp).1 (hS' p hp).2.1 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact hS2 _ hc.1 hc.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    hB
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
      have hBup : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := le_rfl
      exact (mul_le_mul_of_nonneg_left hBup h0).trans
        (Graham1052.B_step hc.1.two_le
          (Graham1052.two_mul_le hc.1 hc.2 (hS' p hp).1 (hS' p hp).2.1 (hg p).1)))
  have hleaf : ∀ r ∈ S'.filter (fun r => g r ∉ S'), ∃ k, r + 1 = 2 ^ k := fun r hr => by
    obtain ⟨hrS, hgr⟩ := Finset.mem_filter.mp hr
    by_cases h : g r = 1
    · exact (hg r).2.1 h
    · exact absurd (hgS' r hrS h) hgr
  have hLP : ∀ r ∈ S'.filter (fun r => g r ∉ S'), r ∈ S' :=
    fun r hr => (Finset.mem_filter.mp hr).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (S'.filter (fun r => g r ∉ S'))
    (fun r => r < 8191) β
  have htail : ∏ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => ¬ r < 8191), β r ≤
      2048 / 2047 := by
    have hmemT : ∀ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => ¬ r < 8191),
        r ∈ S'.filter (fun r => g r ∉ S') ∧ 8191 ≤ r := fun r hr => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
      exact ⟨h1, by omega⟩
    have htb := Graham1052.tail_bound _ _ 8191 rfl (by norm_num) (fun r hr => (hmemT r hr).2)
      (fun r hr r' hr' hlt => by
        obtain ⟨k, hk⟩ := hleaf r (hmemT r hr).1
        obtain ⟨k', hk'⟩ := hleaf r' (hmemT r' hr').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine htb.trans ?_
    norm_num
  have hprodL : ∏ r ∈ S'.filter (fun r => g r ∉ S'), β r ≤
      (∏ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191), β r) * (2048 / 2047) := by
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_left htail
      (Finset.prod_nonneg fun r hr => (hβpos r (hLP r (Finset.mem_filter.mp hr).1)).le)
  exact ⟨g, hleaf, hpath.trans hprodL⟩

private lemma forest_bound_general {a k₀ q : ℕ} {S' : Finset ℕ}
    (ha5 : 5 ≤ a)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) :
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ 16777216 / 5803245 := by
  obtain ⟨g, hleaf, hle⟩ := forest_bound_of_small ha5 hS' hbal
  let β : ℕ → ℚ := fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hsub : (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191) ⊆
      ({3, 7, 31, 127} : Finset ℕ) := by
    intro r hr
    obtain ⟨hrL, hlt⟩ := Finset.mem_filter.mp hr
    obtain ⟨k, hk⟩ := hleaf r hrL
    have hrS := (Finset.mem_filter.mp hrL).1
    have := Graham1052.mersenne_small (hS' r hrS).1 hk hlt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact this
  have h1 : ∀ i ∈ ({3, 7, 31, 127} : Finset ℕ), 1 ≤ β i := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> norm_num [β]
  have hsmall : ∏ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191), β r ≤
      β 3 * β 7 * β 31 * β 127 := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun r hr => by
        have hrS := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hp2 : (2 : ℚ) ≤ r := by exact_mod_cast (hS' r hrS).1.two_le
        exact div_nonneg (by linarith) (by linarith))
      (fun i hi _ => h1 i hi)
    have e : ∏ r ∈ ({3, 7, 31, 127} : Finset ℕ), β r = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmul := mul_le_mul_of_nonneg_right hsmall (by norm_num : (0 : ℚ) ≤ 2048 / 2047)
  refine hle.trans (hmul.trans ?_)
  norm_num [β]

private lemma forest_bound_no_three {a k₀ q : ℕ} {S' : Finset ℕ}
    (ha5 : 5 ≤ a) (h3 : 3 ∉ S')
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) :
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ 8388608 / 5803245 := by
  obtain ⟨g, hleaf, hle⟩ := forest_bound_of_small ha5 hS' hbal
  let β : ℕ → ℚ := fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hsub : (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191) ⊆
      ({7, 31, 127} : Finset ℕ) := by
    intro r hr
    obtain ⟨hrL, hlt⟩ := Finset.mem_filter.mp hr
    obtain ⟨k, hk⟩ := hleaf r hrL
    have hrS := (Finset.mem_filter.mp hrL).1
    have hms := Graham1052.mersenne_small (hS' r hrS).1 hk hlt
    rcases hms with rfl | hrest
    · exact (h3 hrS).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hrest
  have h1 : ∀ i ∈ ({7, 31, 127} : Finset ℕ), 1 ≤ β i := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> norm_num [β]
  have hsmall : ∏ r ∈ (S'.filter (fun r => g r ∉ S')).filter (fun r => r < 8191), β r ≤
      β 7 * β 31 * β 127 := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun r hr => by
        have hrS := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hp2 : (2 : ℚ) ≤ r := by exact_mod_cast (hS' r hrS).1.two_le
        exact div_nonneg (by linarith) (by linarith))
      (fun i hi _ => h1 i hi)
    have e : ∏ r ∈ ({7, 31, 127} : Finset ℕ), β r = β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmul := mul_le_mul_of_nonneg_right hsmall (by norm_num : (0 : ℚ) ≤ 2048 / 2047)
  refine hle.trans (hmul.trans ?_)
  norm_num [β]

private lemma rat_lower_bound {q k₀ j a : ℕ} {S' : Finset ℕ}
    (hk0 : 2 ≤ k₀) (hka : k₀ ≤ a) (ha5 : 5 ≤ a)
    (hv : (2 ^ a + 1).factorization q = j)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) :
    32 * (q ^ j : ℚ) ≤ 33 * (2 ^ (k₀ - 1) : ℚ) * ∏ p ∈ S', (1 + 1 / (p : ℚ)) := by
  have hsplit : q ^ j * ordCompl[q] (2 ^ a + 1) = 2 ^ a + 1 :=
    hv ▸ Nat.ordProj_mul_ordCompl_eq_self (2 ^ a + 1) q
  have hbal_full : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
      2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by
    rw [← hsplit]
    calc
      (q ^ j * ordCompl[q] (2 ^ a + 1)) * ∏ p ∈ S', (1 + p)
          = q ^ j * (ordCompl[q] (2 ^ a + 1) * ∏ p ∈ S', (1 + p)) := by ring
      _ = q ^ j * (2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) := by rw [hbal]
      _ = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by ring
  have hpow : 2 ^ (k₀ - 1) * 2 ^ (a + 1 - k₀) = 2 ^ a := by
    rw [← pow_add]
    congr 1
    omega
  have h2a32 : 32 ≤ 2 ^ a := by
    calc
      32 = 2 ^ 5 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha5
  have hle_mul : 32 * (2 ^ a + 1) ≤ 33 * 2 ^ a := by omega
  have hnat_2a : 32 * q ^ j * (∏ p ∈ S', p) * 2 ^ a ≤
      33 * 2 ^ (k₀ - 1) * (∏ p ∈ S', (1 + p)) * 2 ^ a := by
    calc
      32 * q ^ j * (∏ p ∈ S', p) * 2 ^ a
          = 32 * q ^ j * (∏ p ∈ S', p) * (2 ^ (k₀ - 1) * 2 ^ (a + 1 - k₀)) := by rw [hpow]
      _ = 32 * 2 ^ (k₀ - 1) * (2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) := by ring
      _ = 32 * 2 ^ (k₀ - 1) * ((2 ^ a + 1) * ∏ p ∈ S', (1 + p)) := by rw [← hbal_full]
      _ = (32 * (2 ^ a + 1)) * (2 ^ (k₀ - 1) * ∏ p ∈ S', (1 + p)) := by ring
      _ ≤ (33 * 2 ^ a) * (2 ^ (k₀ - 1) * ∏ p ∈ S', (1 + p)) :=
          Nat.mul_le_mul_right _ hle_mul
      _ = 33 * 2 ^ (k₀ - 1) * (∏ p ∈ S', (1 + p)) * 2 ^ a := by ring
  have hnat : 32 * q ^ j * (∏ p ∈ S', p) ≤ 33 * 2 ^ (k₀ - 1) * (∏ p ∈ S', (1 + p)) :=
    Nat.le_of_mul_le_mul_right hnat_2a (by positivity)
  have hq_nat : (32 * (q ^ j : ℚ)) * (∏ p ∈ S', (p : ℚ)) ≤
      (33 * (2 ^ (k₀ - 1) : ℚ)) * (∏ p ∈ S', (1 + (p : ℚ))) := by
    have h := (Nat.cast_le (α := ℚ)).mpr hnat
    push_cast at h
    exact h
  have hY : (0 : ℚ) < ∏ p ∈ S', (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hS' p hp).1.pos
  have hprod_div : (∏ p ∈ S', (1 + (p : ℚ))) / (∏ p ∈ S', (p : ℚ)) =
      ∏ p ∈ S', (1 + 1 / (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hS' p hp).1.ne_zero
    field_simp
    ring
  rw [← hprod_div, mul_div_assoc', le_div_iff₀ hY]
  exact hq_nat

private lemma qj_lt_three_mul {q k₀ j a : ℕ} {S' : Finset ℕ}
    (hk0 : 2 ≤ k₀) (hka : k₀ ≤ a) (ha5 : 5 ≤ a)
    (hv : (2 ^ a + 1).factorization q = j)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) :
    q ^ j < 3 * 2 ^ (k₀ - 1) := by
  by_contra hge
  have hge' : 3 * 2 ^ (k₀ - 1) ≤ q ^ j := by omega
  have hlow := rat_lower_bound hk0 hka ha5 hv hS' hbal
  have hup := forest_bound_general ha5 hS' hbal
  have hgeQ : 3 * (2 ^ (k₀ - 1) : ℚ) ≤ q ^ j := by exact_mod_cast hge'
  have h2pos : (0 : ℚ) < 2 ^ (k₀ - 1) := by positivity
  have h33pos : (0 : ℚ) ≤ 33 * (2 ^ (k₀ - 1) : ℚ) := by positivity
  have h1 : 96 * (2 ^ (k₀ - 1) : ℚ) ≤ 33 * (2 ^ (k₀ - 1) : ℚ) * (16777216 / 5803245) :=
    (by linarith : 96 * (2 ^ (k₀ - 1) : ℚ) ≤ 32 * (q ^ j : ℚ)).trans
      (hlow.trans (mul_le_mul_of_nonneg_left hup h33pos))
  nlinarith

private lemma three_mem_of_high_band {q k₀ j a : ℕ} {S' : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hk0 : 2 ≤ k₀) (hka : k₀ ≤ a) (ha5 : 5 ≤ a)
    (hv : (2 ^ a + 1).factorization q = j)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p)
    (hbal : ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p)
    (hband : 3 * 2 ^ (k₀ - 1) ≤ 2 * q ^ j) :
    3 ∈ S' ∧ 5 ≤ q := by
  have h3mem : 3 ∈ S' := by
    by_contra h3
    have hlow := rat_lower_bound hk0 hka ha5 hv hS' hbal
    have hup := forest_bound_no_three ha5 h3 hS' hbal
    have hbandQ : 3 * (2 ^ (k₀ - 1) : ℚ) ≤ 2 * (q ^ j : ℚ) := by exact_mod_cast hband
    have h2pos : (0 : ℚ) < 2 ^ (k₀ - 1) := by positivity
    have h33pos : (0 : ℚ) ≤ 33 * (2 ^ (k₀ - 1) : ℚ) := by positivity
    have h1 : 48 * (2 ^ (k₀ - 1) : ℚ) ≤ 33 * (2 ^ (k₀ - 1) : ℚ) * (8388608 / 5803245) :=
      (by linarith : 48 * (2 ^ (k₀ - 1) : ℚ) ≤ 32 * (q ^ j : ℚ)).trans
        (hlow.trans (mul_le_mul_of_nonneg_left hup h33pos))
    nlinarith
  have hq3 : q ≠ 3 := (hS' 3 h3mem).2.2.1.symm
  have hq5 : 5 ≤ q := by
    have hq2le := hq.two_le
    by_contra hlt
    have : q = 4 := by omega
    subst this
    norm_num at hq
  exact ⟨h3mem, hq5⟩

/-- Branch 1 (low dyadic band): `3 ≤ k₀` and `2 ^ (k₀ - 1) < q ^ j < (3/2) * 2 ^ (k₀ - 1)`,
enriched with the odd seed-prime disjointness invariant. -/
def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 3 ≤ k₀ → 1 ≤ j →
    2 ^ (k₀ - 1) < q ^ j → 2 * q ^ j < 3 * 2 ^ (k₀ - 1) →
    {a : ℕ | k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q = j ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

/-- Branch 2 (high dyadic band): `5 ≤ q` and `(3/2) * 2 ^ (k₀ - 1) ≤ q ^ j < 3 * 2 ^ (k₀ - 1)`,
forcing `3 ∈ S'` unconditionally via Graham's Mersenne-forest bound. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → 5 ≤ q → 2 ≤ k₀ → 1 ≤ j →
    3 * 2 ^ (k₀ - 1) ≤ 2 * q ^ j → q ^ j < 3 * 2 ^ (k₀ - 1) →
    {a : ℕ | k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q = j ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 3 ∈ S' ∧ 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 q k₀ j hq hq2 hk0 hj hlt
  by_cases hupper : 3 * 2 ^ (k₀ - 1) ≤ q ^ j
  · have hempty :
        {a : ℕ | k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q = j ∧
          1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
          ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
            (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
            ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
            ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hka, ha5, _, hv, _, _, S', _, _, hS', _, hbal⟩
      have hbad := qj_lt_three_mul hk0 hka ha5 hv hS' hbal
      omega
    rw [hempty]
    exact Set.finite_empty
  · have hlt3 : q ^ j < 3 * 2 ^ (k₀ - 1) := by omega
    by_cases hband : 2 * q ^ j < 3 * 2 ^ (k₀ - 1)
    · have hk3 : 3 ≤ k₀ := by
        by_contra hklt
        have hk2 : k₀ = 2 := by omega
        subst hk2
        omega
      refine (h1 q k₀ j hq hq2 hk3 hj hlt hband).subset ?_
      rintro a ⟨hka, ha5, hqdvd, hv, hord1, hsq, S', hSc1, hSc2, hS', hord_dvd, hbal⟩
      have hdisj := (seed_shift_structure ha5 hS' hbal).2.2
      exact ⟨hka, ha5, hqdvd, hv, hord1, hsq, S', hSc1, hSc2, hS', hdisj, hord_dvd, hbal⟩
    · have hhigh : 3 * 2 ^ (k₀ - 1) ≤ 2 * q ^ j := by omega
      by_cases hq5 : 5 ≤ q
      · refine (h2 q k₀ j hq hq5 hk0 hj hhigh hlt3).subset ?_
        rintro a ⟨hka, ha5, hqdvd, hv, hord1, hsq, S', hSc1, hSc2, hS', hord_dvd, hbal⟩
        have hdisj := (seed_shift_structure ha5 hS' hbal).2.2
        have h3mem := (three_mem_of_high_band hq hq2 hk0 hka ha5 hv hS' hbal hhigh).1
        exact ⟨hka, ha5, hqdvd, hv, hord1, hsq, S', h3mem, hSc1, hSc2, hS', hdisj, hord_dvd, hbal⟩
      · have hempty :
            {a : ℕ | k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q = j ∧
              1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
              ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
                (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
                ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
                ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p} = ∅ := by
          ext a
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hka, ha5, _, hv, _, _, S', _, _, hS', _, hbal⟩
          have h5 := (three_mem_of_high_band hq hq2 hk0 hka ha5 hv hS' hbal hhigh).2
          omega
        rw [hempty]
        exact Set.finite_empty

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1
