import OMAStatements.S_oeis_a187087
import Mathlib

/-!
Part 1 is witnessed by `chowla 14 = 9`, `chowla 46 = 25`, `chowla 40 = 49`, `chowla 158 = 81`,
`chowla 130 = 121`, `chowla 190 = 169`, `chowla 208 = 225`.

Part 2: suppose `chowla n = 289`. Then `n` is neither `1` nor prime. Let `p = minFac n` and
`m = n / p ≥ p`. If `m = p`, then `chowla n = p` and `289` is not prime. Otherwise `p` and `m`
are distinct divisors of `n` strictly between `1` and `n`, so `p + m ≤ 289`. If `m` is prime,
`chowla n = p + m = 289` forces `p = 2`, `m = 287 = 7 * 41`, impossible. If `m` is composite,
`p ≤ minFac m ≤ 16` and `m ≤ 287`, and `p` has no prime below it dividing `m`; the finitely
many such pairs `(p, m)` are checked by kernel `decide`.
-/

namespace OMA.A187087Proof

open OMA.S_oeis_a187087

theorem mem_set {n d : ℕ} (hd : d ∣ n) (h1 : 1 < d) (h2 : d < n) :
    d ∈ (Nat.divisors n).filter (fun d => 1 < d ∧ d < n) :=
  Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, h1, h2⟩

theorem le_chowla {n d : ℕ} (hd : d ∣ n) (h1 : 1 < d) (h2 : d < n) : d ≤ chowla n := by
  unfold chowla
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (mem_set hd h1 h2)

theorem two_le_chowla {n a b : ℕ} (ha : a ∣ n) (ha1 : 1 < a) (ha2 : a < n)
    (hb : b ∣ n) (hb1 : 1 < b) (hb2 : b < n) (hab : a ≠ b) : a + b ≤ chowla n := by
  unfold chowla
  have hs : ({a, b} : Finset ℕ) ⊆ (Nat.divisors n).filter (fun d => 1 < d ∧ d < n) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_set ha ha1 ha2
    · rw [Finset.mem_singleton.mp hx]; exact mem_set hb hb1 hb2
  calc a + b = ∑ x ∈ ({a, b} : Finset ℕ), id x := by rw [Finset.sum_pair hab]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset hs

theorem chowla_le_of_subset {n : ℕ} {T : Finset ℕ}
    (hT : ∀ d, d ∣ n → 1 < d → d < n → d ∈ T) : chowla n ≤ ∑ x ∈ T, id x := by
  unfold chowla
  apply Finset.sum_le_sum_of_subset
  intro d hd
  obtain ⟨hdv, h1, h2⟩ := Finset.mem_filter.mp hd
  exact hT d (Nat.mem_divisors.mp hdv).1 h1 h2

theorem chowla_prime {p : ℕ} (hp : p.Prime) : chowla p = 0 := by
  unfold chowla
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨hdv, h1, h2⟩ := Finset.mem_filter.mp hd
  rcases hp.eq_one_or_self_of_dvd d (Nat.mem_divisors.mp hdv).1 with h | h <;> omega

theorem chowla_sq_le {p : ℕ} (hp : p.Prime) : chowla (p * p) ≤ p := by
  have h := chowla_le_of_subset (n := p * p) (T := {p}) (by
    intro d hd h1 h2
    rw [← pow_two] at hd h2
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    interval_cases i
    · simp at h1
    · simp
    · omega)
  simpa using h

theorem chowla_pq_le {p m : ℕ} (hp : p.Prime) (hm : m.Prime) : chowla (p * m) ≤ p + m := by
  by_cases hpm : p = m
  · subst hpm
    have := chowla_sq_le hp
    omega
  have h := chowla_le_of_subset (n := p * m) (T := {p, m}) (by
    intro d hd h1 h2
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hd
    rcases hp.eq_one_or_self_of_dvd y hy with rfl | rfl <;>
      rcases hm.eq_one_or_self_of_dvd z hz with rfl | rfl
    · simp at h1
    · simp
    · simp
    · omega)
  rwa [Finset.sum_pair hpm] at h

open scoped Pointwise in
set_option maxHeartbeats 0 in
theorem key0 : ∀ m ∈ Finset.range 288, ∀ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), m + p ≤ 289 →
    (∀ q ∈ Finset.range p, 2 ≤ q → ¬ q ∣ m) → (∃ d ∈ Finset.range m, 2 ≤ d ∧ d ∣ m) →
      ((Nat.divisors p * Nat.divisors m).filter (fun d => 1 < d ∧ d < p * m)).sum id ≠ 289 := by
  decide +kernel

open scoped Pointwise in
theorem key : ∀ m ∈ Finset.range 288, ∀ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), m + p ≤ 289 →
    (∀ q ∈ Finset.range p, 2 ≤ q → ¬ q ∣ m) → (∃ d ∈ Finset.range m, 2 ≤ d ∧ d ∣ m) →
      chowla (p * m) ≠ 289 := by
  intro m hm p hp h1 h2 h3
  unfold chowla
  rw [Nat.divisors_mul]
  exact key0 m hm p hp h1 h2 h3

theorem part2' (p m : ℕ) (hp : p.Prime) (hmin : ∀ q, 2 ≤ q → q ∣ p * m → p ≤ q)
    (hpos : 0 < p * m) (h : chowla (p * m) = 289) : False := by
  have hp2 := hp.two_le
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hpos
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one, chowla_prime hp] at h
    omega
  have hm2 : 2 ≤ m := by omega
  have hmn : m ∣ p * m := Dvd.intro_left p rfl
  have hpm : p ≤ m := hmin m hm2 hmn
  have hmlt : m < p * m := by nlinarith
  by_cases hpe : p = m
  · subst hpe
    have h1 := chowla_sq_le hp
    have h2 : p ≤ chowla (p * p) := le_chowla (Dvd.intro p rfl) (by omega) (by nlinarith)
    have h3 : p = 289 := by omega
    rw [h3] at hp
    norm_num at hp
  have hlow : p + m ≤ chowla (p * m) :=
    two_le_chowla (Dvd.intro m rfl) (by omega) (by nlinarith) hmn (by omega) hmlt hpe
  by_cases hmp : m.Prime
  · have hup := chowla_pq_le hp hmp
    have hsum : p + m = 289 := by omega
    rcases hp.eq_two_or_odd with h2 | h2
    · have : m = 287 := by omega
      rw [this] at hmp
      norm_num at hmp
    · rcases hmp.eq_two_or_odd with h3 | h3 <;> omega
  · have hmf : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmp
    have hmfp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpq : p ≤ m.minFac :=
      hmin _ hmfp.two_le (dvd_trans (Nat.minFac_dvd m) hmn)
    have hp17 : p < 17 := by nlinarith
    have hm288 : m < 288 := by omega
    have hq : ∀ q < p, 2 ≤ q → ¬ q ∣ m := by
      intro q hq hq2 hqm
      have := hmin q hq2 (dvd_trans hqm hmn)
      omega
    have hpS : p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
      interval_cases p <;> first | decide | (exfalso; norm_num at hp)
    obtain ⟨d, hdm, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 hm2 hmp
    exact key m (Finset.mem_range.mpr hm288) p hpS (by omega)
      (fun q hq' => hq q (Finset.mem_range.mp hq')) ⟨d, Finset.mem_range.mpr hdlt, hd2, hdm⟩ h

theorem part2 (n : ℕ) (hn : 0 < n) : chowla n ≠ 17 ^ 2 := by
  intro h
  norm_num at h
  have hn1 : n ≠ 1 := by
    rintro rfl
    revert h
    decide +kernel
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hmin : ∀ q, 2 ≤ q → q ∣ n.minFac * m → n.minFac ≤ q := by
    intro q hq hqd
    rw [← hm] at hqd
    exact Nat.minFac_le_of_dvd hq hqd
  rw [hm] at h hn
  exact part2' _ m (Nat.minFac_prime hn1) hmin hn h

end OMA.A187087Proof

open OMA.A187087Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a187087.main := by
  refine ⟨?_, fun n hn => part2 n hn⟩
  intro k hk h1 h17
  interval_cases k
  all_goals first
    | exact absurd hk (by decide)
    | exact ⟨14, by norm_num, by decide +kernel⟩
    | exact ⟨46, by norm_num, by decide +kernel⟩
    | exact ⟨40, by norm_num, by decide +kernel⟩
    | exact ⟨158, by norm_num, by decide +kernel⟩
    | exact ⟨130, by norm_num, by decide +kernel⟩
    | exact ⟨190, by norm_num, by decide +kernel⟩
    | exact ⟨208, by norm_num, by decide +kernel⟩
