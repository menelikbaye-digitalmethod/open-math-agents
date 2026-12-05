import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1
-- Credit: @7fff-zip
-- Splits H1 into the prime generalized-Fermat base-3 branch (H1) and the composite
-- squarefree branch (H2):
--   1. Eliminates 17 concrete scales s in {13, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45,
--      49, 51, 54, 56, 60, 61} via Proth prime factors of 1 + 3^(2^s) and (+1)-chains.
--   2. In the prime GFN-3 branch Nat.Prime ((1 + 3^(2^s)) / 2), proves 6 infinite
--      congruence-class exclusions (d | s impossible for d in {4, 5, 6, 7, 9, 11}),
--      raising the minimum scale from 12 to 17.
--   3. In the composite branch, proves Squarefree (1 + 3^(2^s)) and extracts two
--      distinct Proth prime factors q1 < q2 in P with q_i % 2^(s+1) = 1.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1 hiding H1 H2 main

def H1 : Prop :=
  ∃ B : ℕ, ∀ (s u v : ℕ) (P : Finset ℕ), 17 ≤ s →
    (∀ d ∈ ({4, 5, 6, 7, 9, 11} : Finset ℕ), ¬ d ∣ s) →
    s ∉ ({19, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54, 56, 60, 61} : Finset ℕ) →
    Nat.Prime ((1 + 3 ^ (2 ^ s)) / 2) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p → s ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ (s u v : ℕ) (P : Finset ℕ), 12 ≤ s →
    s ∉ ({13, 15, 19, 21, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54, 56, 60, 61} : Finset ℕ) →
    ¬ Nat.Prime ((1 + 3 ^ (2 ^ s)) / 2) →
    Squarefree (1 + 3 ^ (2 ^ s)) →
    (∃ q₁ ∈ P, ∃ q₂ ∈ P, q₁ < q₂ ∧ q₁ % 2 ^ (s + 1) = 1 ∧ q₂ % 2 ^ (s + 1) = 1 ∧
      2 * q₁ * q₂ ∣ 1 + 3 ^ (2 ^ s)) →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p → s ≤ B

theorem mem_of_dvd_lhs {s u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc3 : 3 < c)
    (hd : c ∣ (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  have hd' := hd.trans hdiv
  rcases (Nat.Prime.dvd_mul hc).mp hd' with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3)
      omega
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem not_sq_dvd_lhs {s u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc3 : 3 < c) :
    ¬ c * c ∣ (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := mem_of_dvd_lhs hP hdiv hc hc3 ((dvd_mul_right c c).trans hd)
  have hd' := hd.trans hdiv
  rw [← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd'
  have h1 : c ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd'
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3)
      omega
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem root_mem {s u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hd : q ∣ 1 + 3 ^ (2 ^ s)) : q ∈ P :=
  mem_of_dvd_lhs hP hdiv hq hq3 (hd.mul_right _)

theorem child_mem {s u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {p r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hp : p ∈ P) (hd : r ∣ p + 1) : r ∈ P :=
  mem_of_dvd_lhs hP hdiv hr hr3 ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hp)).mul_left _)

theorem no_sq_root {s u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hd : q * q ∣ 1 + 3 ^ (2 ^ s)) : False :=
  not_sq_dvd_lhs hP hdiv hq hq3 (hd.mul_right _)

theorem no_sq_child {s u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {p r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hp : p ∈ P) (hd : r * r ∣ p + 1) : False :=
  not_sq_dvd_lhs hP hdiv hr hr3 ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hp)).mul_left _)

theorem no_collide {s u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {x y r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hx : x ∈ P) (hy : y ∈ P)
    (h1 : r ∣ x + 1) (h2 : r ∣ y + 1) (hne : x ≠ y) : False := by
  apply not_sq_dvd_lhs hP hdiv hr hr3
  have hsub : ({x, y} : Finset ℕ) ⊆ P := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [Finset.mem_singleton.mp hz]; exact hy
  have hp : (x + 1) * (y + 1) ∣ ∏ z ∈ P, (z + 1) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun z => z + 1) hsub
    rwa [Finset.prod_pair hne] at this
  exact ((mul_dvd_mul h1 h2).trans hp).mul_left _

theorem gfn_mod_four {s : ℕ} (hs : 1 ≤ s) : (1 + 3 ^ (2 ^ s)) % 4 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [pow_succ 2 k, pow_mul 3 (2 ^ k) 2, Nat.add_mod]
  have h9 : (3 ^ (2 ^ k)) ^ 2 % 4 = 1 := by
    have : 3 ^ (2 ^ k) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
    rw [pow_two, Nat.mul_mod]
    have h4 : 3 ^ (2 ^ k) % 4 = 1 ∨ 3 ^ (2 ^ k) % 4 = 3 := by omega
    rcases h4 with h | h <;> rw [h]
  rw [h9]

theorem gfn_mod_three {s : ℕ} : (1 + 3 ^ (2 ^ s)) % 3 = 1 := by
  have hpos : 0 < 2 ^ s := by positivity
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ s = m + 1 := ⟨2 ^ s - 1, by omega⟩
  rw [hm, pow_succ]
  omega

theorem two_mul_gfn (s : ℕ) : 2 * ((1 + 3 ^ (2 ^ s)) / 2) = 1 + 3 ^ (2 ^ s) := by
  apply Nat.mul_div_cancel'
  have : 3 ^ (2 ^ s) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  omega

theorem gfn_large {s : ℕ} (hs : 12 ≤ s) : 10 ^ 50 < (1 + 3 ^ (2 ^ s)) / 2 := by
  have h1 : 120 ≤ 2 ^ 12 := by norm_num
  have h2 : 2 ^ 12 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have h3 : 3 ^ 120 ≤ 3 ^ (2 ^ s) := Nat.pow_le_pow_right (by norm_num) (h1.trans h2)
  have h4 : 2 * 10 ^ 50 + 2 < 1 + 3 ^ 120 := by norm_num
  omega

theorem nat_sub_one_dvd_pow_sub_one (a k : ℕ) (ha : 1 ≤ a) : a - 1 ∣ a ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha
    have hmul : 1 ≤ a * a ^ k := by nlinarith
    have heq : a ^ (k + 1) - 1 = a * (a ^ k - 1) + (a - 1) := by
      rw [pow_succ']
      zify [ha, hk1, hmul]
      ring
    rw [heq]
    exact dvd_add (ih.mul_left a) (dvd_refl _)

theorem dvd_gfn_add_one_of_dvd {s d m : ℕ} (hs : 1 ≤ s) (hd : d ∣ s) (hm : m ∣ 2 ^ d - 1) :
    1 + 3 ^ m ∣ 2 * ((1 + 3 ^ (2 ^ s)) / 2 + 1) := by
  obtain ⟨k, rfl⟩ := hd
  have hsub1 : 2 ^ d - 1 ∣ (2 ^ d) ^ k - 1 :=
    nat_sub_one_dvd_pow_sub_one (2 ^ d) k (Nat.one_le_pow d 2 (by norm_num))
  rw [← pow_mul] at hsub1
  have hm2 : m ∣ 2 ^ (d * k) - 1 := hm.trans hsub1
  obtain ⟨t, ht⟩ := hm2
  have h2pos : 2 ≤ 2 ^ (d * k) := by
    have : 2 ^ 1 ≤ 2 ^ (d * k) := Nat.pow_le_pow_right (by norm_num) hs
    simpa using this
  have heven : 2 ^ (d * k) % 2 = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, d * k = j + 1 := ⟨d * k - 1, by omega⟩
    rw [hj, pow_succ]
    omega
  have hodd_sub : Odd (2 ^ (d * k) - 1) := Nat.odd_iff.mpr (by omega)
  have ht_odd : Odd t := by
    rw [ht] at hodd_sub
    exact (Nat.odd_mul.mp hodd_sub).2
  have hdvd : 3 ^ m + 1 ∣ (3 ^ m) ^ t + 1 ^ t := ht_odd.nat_add_dvd_pow_add_pow (3 ^ m) 1
  rw [one_pow, ← pow_mul, ← ht, add_comm (3 ^ m) 1, add_comm (3 ^ (2 ^ (d * k) - 1)) 1] at hdvd
  have hmul3 : 3 * (1 + 3 ^ (2 ^ (d * k) - 1)) = 2 * ((1 + 3 ^ (2 ^ (d * k))) / 2 + 1) := by
    have h2g := two_mul_gfn (d * k)
    have hpow : 3 * 3 ^ (2 ^ (d * k) - 1) = 3 ^ (2 ^ (d * k)) := by
      conv_rhs => rw [show 2 ^ (d * k) = (2 ^ (d * k) - 1) + 1 from by omega, pow_succ']
    linarith
  rw [← hmul3]
  exact hdvd.mul_left 3

theorem odd_dvd_gfn_add_one {s d m r : ℕ} (hs : 1 ≤ s) (hd : d ∣ s) (hm : m ∣ 2 ^ d - 1)
    (hrodd : r % 2 = 1) (hr : r ∣ 1 + 3 ^ m) : r ∣ (1 + 3 ^ (2 ^ s)) / 2 + 1 := by
  have h1 := hr.trans (dvd_gfn_add_one_of_dvd hs hd hm)
  have hcop : Nat.Coprime r 2 := (Nat.coprime_two_right).mpr (Nat.odd_iff.mpr hrodd)
  rw [mul_comm] at h1
  exact hcop.dvd_of_dvd_mul_right h1

theorem squarefree_gfn {s u v : ℕ} {P : Finset ℕ} (hs : 1 ≤ s)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) :
    Squarefree (1 + 3 ^ (2 ^ s)) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  by_cases hp3 : 3 < p
  · exact no_sq_root hP hdiv hp hp3 hd
  · have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · have h4 := gfn_mod_four hs
      omega
    · have h3 := gfn_mod_three (s := s)
      omega

theorem proth_mod_of_dvd {s q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 1 + 3 ^ (2 ^ s)) :
    q % 2 ^ (s + 1) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h0 : ((1 + 3 ^ (2 ^ s) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hneg : (3 : ZMod q) ^ (2 ^ s) = -1 := by linear_combination h0
  have hsq : (3 : ZMod q) ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ 2 s, pow_mul, hneg]
    ring
  have hne1 : (3 : ZMod q) ^ (2 ^ s) ≠ 1 := by
    rw [hneg]
    intro heq
    have h20 : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -heq
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
  have hord : orderOf (3 : ZMod q) = 2 ^ (s + 1) :=
    orderOf_eq_prime_pow hne1 hsq
  have h30 : (3 : ZMod q) ≠ 0 := by
    intro h3z
    rw [h3z, zero_pow (by positivity)] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  have hferm : (3 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h30
  have hdvd : 2 ^ (s + 1) ∣ q - 1 := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hferm
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have := hq.two_le; omega
    · exact hpos
  have h2le : 2 ≤ 2 ^ (s + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hqeq : q = 2 ^ (s + 1) * k + 1 := by
    have := hq.two_le
    omega
  rw [hqeq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem two_proth_roots {s u v : ℕ} {P : Finset ℕ} (hs : 12 ≤ s)
    (hnotp : ¬ Nat.Prime ((1 + 3 ^ (2 ^ s)) / 2))
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) :
    ∃ q₁ ∈ P, ∃ q₂ ∈ P, q₁ < q₂ ∧ q₁ % 2 ^ (s + 1) = 1 ∧ q₂ % 2 ^ (s + 1) = 1 ∧
      2 * q₁ * q₂ ∣ 1 + 3 ^ (2 ^ s) := by
  have hsqf := squarefree_gfn (by omega) hP hdiv
  set G := (1 + 3 ^ (2 ^ s)) / 2
  have h2G : 2 * G = 1 + 3 ^ (2 ^ s) := two_mul_gfn s
  have hGlarge : 10 ^ 50 < G := gfn_large hs
  have hG1 : G ≠ 1 := by omega
  set q₁ := G.minFac
  have hq₁p : q₁.Prime := Nat.minFac_prime hG1
  have hq₁d : q₁ ∣ G := Nat.minFac_dvd G
  obtain ⟨M, hGM⟩ := hq₁d
  have hM1 : M ≠ 1 := by
    rintro rfl
    rw [mul_one] at hGM
    exact hnotp (hGM ▸ hq₁p)
  have hM0 : M ≠ 0 := by
    rintro rfl
    omega
  set q₂ := M.minFac
  have hq₂p : q₂.Prime := Nat.minFac_prime hM1
  have hq₂d : q₂ ∣ M := Nat.minFac_dvd M
  obtain ⟨R, hMR⟩ := hq₂d
  have h2q₁q₂ : 2 * q₁ * q₂ ∣ 1 + 3 ^ (2 ^ s) := by
    refine ⟨R, ?_⟩
    rw [← h2G, hGM, hMR]
    ring
  have hq₁_dvd : q₁ ∣ 1 + 3 ^ (2 ^ s) := ⟨2 * M, by rw [← h2G, hGM]; ring⟩
  have hq₂_dvd : q₂ ∣ 1 + 3 ^ (2 ^ s) := ⟨2 * q₁ * R, by rw [← h2G, hGM, hMR]; ring⟩
  have hq₁2 : q₁ ≠ 2 := by
    intro h
    have h4 : 4 ∣ 1 + 3 ^ (2 ^ s) := ⟨M, by rw [← h2G, hGM, h]; ring⟩
    have := gfn_mod_four (s := s) (by omega)
    omega
  have hq₂2 : q₂ ≠ 2 := by
    intro h
    have h4 : 4 ∣ 1 + 3 ^ (2 ^ s) := ⟨q₁ * R, by rw [← h2G, hGM, hMR, h]; ring⟩
    have := gfn_mod_four (s := s) (by omega)
    omega
  have hq₁m : q₁ % 2 ^ (s + 1) = 1 := proth_mod_of_dvd hq₁p hq₁2 hq₁_dvd
  have hq₂m : q₂ % 2 ^ (s + 1) = 1 := proth_mod_of_dvd hq₂p hq₂2 hq₂_dvd
  have hpow : 8 ≤ 2 ^ (s + 1) := by
    have : 2 ^ 3 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hq₁3 : 3 < q₁ := by
    have := hq₁p.two_le
    by_contra hle
    have : q₁ % 2 ^ (s + 1) = q₁ := Nat.mod_eq_of_lt (by omega)
    omega
  have hq₂3 : 3 < q₂ := by
    have := hq₂p.two_le
    by_contra hle
    have : q₂ % 2 ^ (s + 1) = q₂ := Nat.mod_eq_of_lt (by omega)
    omega
  have hq₁P : q₁ ∈ P := root_mem hP hdiv hq₁p hq₁3 hq₁_dvd
  have hq₂P : q₂ ∈ P := root_mem hP hdiv hq₂p hq₂3 hq₂_dvd
  have hle : q₁ ≤ q₂ := Nat.minFac_le_of_dvd hq₂p.two_le ⟨q₁ * R, by rw [hGM, hMR]; ring⟩
  have hne : q₁ ≠ q₂ := by
    intro heq
    exact no_sq_root hP hdiv hq₁p hq₁3 ⟨2 * R, by rw [← h2G, hGM, hMR, ← heq]; ring⟩
  exact ⟨q₁, hq₁P, q₂, hq₂P, lt_of_le_of_ne hle hne, hq₁m, hq₂m, h2q₁q₂⟩

theorem no_root_child {s u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {r x : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hd1 : r ∣ 1 + 3 ^ (2 ^ s))
    (hx : x ∈ P) (hd2 : r ∣ x + 1) : False := by
  apply not_sq_dvd_lhs hP hdiv hr hr3
  exact mul_dvd_mul hd1 (hd2.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hx))

theorem dvd_gfn_of_zmod {p s : ℕ}
    (h : ((1 : ZMod p) + (3 : ZMod p) ^ (2 ^ s)) = 0) :
    p ∣ 1 + 3 ^ (2 ^ s) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

theorem dvd_one_add_three_pow_of_zmod {p m : ℕ}
    (h : ((1 : ZMod p) + (3 : ZMod p) ^ m) = 0) :
    p ∣ 1 + 3 ^ m := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

theorem prime_16373671 : Nat.Prime 16373671 := by
  refine lucas_primality 16373671 (6 : ZMod 16373671) ?_ (fun q hq hd => ?_)
  · rw [show 16373671 - 1 = 16373670 from by norm_num]
    reduce_mod_char
  · have e : 16373671 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 545789 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16373671 - 1) / 2 = 8186835 from by norm_num]
      have h2 : (6 : ZMod 16373671) ^ 8186835 = ((16373670 : ℕ) : ZMod 16373671) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16373671 - 1) / 3 = 5457890 from by norm_num]
      have h2 : (6 : ZMod 16373671) ^ 5457890 = ((8846507 : ℕ) : ZMod 16373671) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16373671 - 1) / 5 = 3274734 from by norm_num]
      have h2 : (6 : ZMod 16373671) ^ 3274734 = ((5380252 : ℕ) : ZMod 16373671) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 545789)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16373671 - 1) / 545789 = 30 from by norm_num]
      have h2 : (6 : ZMod 16373671) ^ 30 = ((10918277 : ℕ) : ZMod 16373671) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_20387503 : Nat.Prime 20387503 := by
  refine lucas_primality 20387503 (3 : ZMod 20387503) ?_ (fun q hq hd => ?_)
  · rw [show 20387503 - 1 = 20387502 from by norm_num]
    reduce_mod_char
  · have e : 20387503 - 1 = [2 ^ 1, 3 ^ 2, 1132639 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20387503 - 1) / 2 = 10193751 from by norm_num]
      have h2 : (3 : ZMod 20387503) ^ 10193751 = ((20387502 : ℕ) : ZMod 20387503) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20387503 - 1) / 3 = 6795834 from by norm_num]
      have h2 : (3 : ZMod 20387503) ^ 6795834 = ((17541722 : ℕ) : ZMod 20387503) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1132639)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20387503 - 1) / 1132639 = 18 from by norm_num]
      have h2 : (3 : ZMod 20387503) ^ 18 = ((57932 : ℕ) : ZMod 20387503) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_25049627 : Nat.Prime 25049627 := by
  refine lucas_primality 25049627 (2 : ZMod 25049627) ?_ (fun q hq hd => ?_)
  · rw [show 25049627 - 1 = 25049626 from by norm_num]
    reduce_mod_char
  · have e : 25049627 - 1 = [2 ^ 1, 7 ^ 1, 379 ^ 1, 4721 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25049627 - 1) / 2 = 12524813 from by norm_num]
      have h2 : (2 : ZMod 25049627) ^ 12524813 = ((25049626 : ℕ) : ZMod 25049627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25049627 - 1) / 7 = 3578518 from by norm_num]
      have h2 : (2 : ZMod 25049627) ^ 3578518 = ((15504002 : ℕ) : ZMod 25049627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 379)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25049627 - 1) / 379 = 66094 from by norm_num]
      have h2 : (2 : ZMod 25049627) ^ 66094 = ((4515421 : ℕ) : ZMod 25049627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4721)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (25049627 - 1) / 4721 = 5306 from by norm_num]
      have h2 : (2 : ZMod 25049627) ^ 5306 = ((25043612 : ℕ) : ZMod 25049627) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_42357779 : Nat.Prime 42357779 := by
  refine lucas_primality 42357779 (2 : ZMod 42357779) ?_ (fun q hq hd => ?_)
  · rw [show 42357779 - 1 = 42357778 from by norm_num]
    reduce_mod_char
  · have e : 42357779 - 1 = [2 ^ 1, 17 ^ 1, 1245817 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42357779 - 1) / 2 = 21178889 from by norm_num]
      have h2 : (2 : ZMod 42357779) ^ 21178889 = ((42357778 : ℕ) : ZMod 42357779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42357779 - 1) / 17 = 2491634 from by norm_num]
      have h2 : (2 : ZMod 42357779) ^ 2491634 = ((4195547 : ℕ) : ZMod 42357779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1245817)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42357779 - 1) / 1245817 = 34 from by norm_num]
      have h2 : (2 : ZMod 42357779) ^ 34 = ((24968689 : ℕ) : ZMod 42357779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_52147471 : Nat.Prime 52147471 := by
  refine lucas_primality 52147471 (6 : ZMod 52147471) ?_ (fun q hq hd => ?_)
  · rw [show 52147471 - 1 = 52147470 from by norm_num]
    reduce_mod_char
  · have e : 52147471 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 127 ^ 1, 13687 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52147471 - 1) / 2 = 26073735 from by norm_num]
      have h2 : (6 : ZMod 52147471) ^ 26073735 = ((52147470 : ℕ) : ZMod 52147471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52147471 - 1) / 3 = 17382490 from by norm_num]
      have h2 : (6 : ZMod 52147471) ^ 17382490 = ((27816263 : ℕ) : ZMod 52147471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52147471 - 1) / 5 = 10429494 from by norm_num]
      have h2 : (6 : ZMod 52147471) ^ 10429494 = ((33100447 : ℕ) : ZMod 52147471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 127)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52147471 - 1) / 127 = 410610 from by norm_num]
      have h2 : (6 : ZMod 52147471) ^ 410610 = ((28260269 : ℕ) : ZMod 52147471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13687)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (52147471 - 1) / 13687 = 3810 from by norm_num]
      have h2 : (6 : ZMod 52147471) ^ 3810 = ((18778844 : ℕ) : ZMod 52147471) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_71225809 : Nat.Prime 71225809 := by
  refine lucas_primality 71225809 (13 : ZMod 71225809) ?_ (fun q hq hd => ?_)
  · rw [show 71225809 - 1 = 71225808 from by norm_num]
    reduce_mod_char
  · have e : 71225809 - 1 = [2 ^ 4, 3 ^ 1, 73 ^ 1, 20327 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (71225809 - 1) / 2 = 35612904 from by norm_num]
      have h2 : (13 : ZMod 71225809) ^ 35612904 = ((71225808 : ℕ) : ZMod 71225809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (71225809 - 1) / 3 = 23741936 from by norm_num]
      have h2 : (13 : ZMod 71225809) ^ 23741936 = ((28877958 : ℕ) : ZMod 71225809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (71225809 - 1) / 73 = 975696 from by norm_num]
      have h2 : (13 : ZMod 71225809) ^ 975696 = ((7832114 : ℕ) : ZMod 71225809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 20327)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (71225809 - 1) / 20327 = 3504 from by norm_num]
      have h2 : (13 : ZMod 71225809) ^ 3504 = ((58729577 : ℕ) : ZMod 71225809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_74480363 : Nat.Prime 74480363 := by
  refine lucas_primality 74480363 (2 : ZMod 74480363) ?_ (fun q hq hd => ?_)
  · rw [show 74480363 - 1 = 74480362 from by norm_num]
    reduce_mod_char
  · have e : 74480363 - 1 = [2 ^ 1, 11 ^ 1, 89 ^ 1, 38039 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74480363 - 1) / 2 = 37240181 from by norm_num]
      have h2 : (2 : ZMod 74480363) ^ 37240181 = ((74480362 : ℕ) : ZMod 74480363) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74480363 - 1) / 11 = 6770942 from by norm_num]
      have h2 : (2 : ZMod 74480363) ^ 6770942 = ((71668089 : ℕ) : ZMod 74480363) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74480363 - 1) / 89 = 836858 from by norm_num]
      have h2 : (2 : ZMod 74480363) ^ 836858 = ((48885906 : ℕ) : ZMod 74480363) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 38039)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74480363 - 1) / 38039 = 1958 from by norm_num]
      have h2 : (2 : ZMod 74480363) ^ 1958 = ((40588691 : ℕ) : ZMod 74480363) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_103813001 : Nat.Prime 103813001 := by
  refine lucas_primality 103813001 (3 : ZMod 103813001) ?_ (fun q hq hd => ?_)
  · rw [show 103813001 - 1 = 103813000 from by norm_num]
    reduce_mod_char
  · have e : 103813001 - 1 = [2 ^ 3, 5 ^ 3, 103813 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (103813001 - 1) / 2 = 51906500 from by norm_num]
      have h2 : (3 : ZMod 103813001) ^ 51906500 = ((103813000 : ℕ) : ZMod 103813001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (103813001 - 1) / 5 = 20762600 from by norm_num]
      have h2 : (3 : ZMod 103813001) ^ 20762600 = ((5789665 : ℕ) : ZMod 103813001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 103813)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (103813001 - 1) / 103813 = 1000 from by norm_num]
      have h2 : (3 : ZMod 103813001) ^ 1000 = ((73335450 : ℕ) : ZMod 103813001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_280434311 : Nat.Prime 280434311 := by
  refine lucas_primality 280434311 (19 : ZMod 280434311) ?_ (fun q hq hd => ?_)
  · rw [show 280434311 - 1 = 280434310 from by norm_num]
    reduce_mod_char
  · have e : 280434311 - 1 = [2 ^ 1, 5 ^ 1, 13 ^ 1, 2157187 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (280434311 - 1) / 2 = 140217155 from by norm_num]
      have h2 : (19 : ZMod 280434311) ^ 140217155 = ((280434310 : ℕ) : ZMod 280434311) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (280434311 - 1) / 5 = 56086862 from by norm_num]
      have h2 : (19 : ZMod 280434311) ^ 56086862 = ((129053715 : ℕ) : ZMod 280434311) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (280434311 - 1) / 13 = 21571870 from by norm_num]
      have h2 : (19 : ZMod 280434311) ^ 21571870 = ((107354680 : ℕ) : ZMod 280434311) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2157187)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (280434311 - 1) / 2157187 = 130 from by norm_num]
      have h2 : (19 : ZMod 280434311) ^ 130 = ((181020773 : ℕ) : ZMod 280434311) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1159646989 : Nat.Prime 1159646989 := by
  refine lucas_primality 1159646989 (2 : ZMod 1159646989) ?_ (fun q hq hd => ?_)
  · rw [show 1159646989 - 1 = 1159646988 from by norm_num]
    reduce_mod_char
  · have e : 1159646989 - 1 = [2 ^ 2, 3 ^ 1, 19 ^ 1, 67 ^ 1, 75913 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1159646989 - 1) / 2 = 579823494 from by norm_num]
      have h2 : (2 : ZMod 1159646989) ^ 579823494 = ((1159646988 : ℕ) : ZMod 1159646989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1159646989 - 1) / 3 = 386548996 from by norm_num]
      have h2 : (2 : ZMod 1159646989) ^ 386548996 = ((236026139 : ℕ) : ZMod 1159646989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1159646989 - 1) / 19 = 61034052 from by norm_num]
      have h2 : (2 : ZMod 1159646989) ^ 61034052 = ((792253443 : ℕ) : ZMod 1159646989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1159646989 - 1) / 67 = 17308164 from by norm_num]
      have h2 : (2 : ZMod 1159646989) ^ 17308164 = ((29610606 : ℕ) : ZMod 1159646989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 75913)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1159646989 - 1) / 75913 = 15276 from by norm_num]
      have h2 : (2 : ZMod 1159646989) ^ 15276 = ((691983328 : ℕ) : ZMod 1159646989) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1838257537 : Nat.Prime 1838257537 := by
  refine lucas_primality 1838257537 (10 : ZMod 1838257537) ?_ (fun q hq hd => ?_)
  · rw [show 1838257537 - 1 = 1838257536 from by norm_num]
    reduce_mod_char
  · have e : 1838257537 - 1 = [2 ^ 7, 3 ^ 1, 701 ^ 1, 6829 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1838257537 - 1) / 2 = 919128768 from by norm_num]
      have h2 : (10 : ZMod 1838257537) ^ 919128768 = ((1838257536 : ℕ) : ZMod 1838257537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1838257537 - 1) / 3 = 612752512 from by norm_num]
      have h2 : (10 : ZMod 1838257537) ^ 612752512 = ((483741642 : ℕ) : ZMod 1838257537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 701)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1838257537 - 1) / 701 = 2622336 from by norm_num]
      have h2 : (10 : ZMod 1838257537) ^ 2622336 = ((548031345 : ℕ) : ZMod 1838257537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6829)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1838257537 - 1) / 6829 = 269184 from by norm_num]
      have h2 : (10 : ZMod 1838257537) ^ 269184 = ((440907416 : ℕ) : ZMod 1838257537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2243474489 : Nat.Prime 2243474489 := by
  refine lucas_primality 2243474489 (3 : ZMod 2243474489) ?_ (fun q hq hd => ?_)
  · rw [show 2243474489 - 1 = 2243474488 from by norm_num]
    reduce_mod_char
  · have e : 2243474489 - 1 = [2 ^ 3, 280434311 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2243474489 - 1) / 2 = 1121737244 from by norm_num]
      have h2 : (3 : ZMod 2243474489) ^ 1121737244 = ((2243474488 : ℕ) : ZMod 2243474489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_280434311).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2243474489 - 1) / 280434311 = 8 from by norm_num]
      have h2 : (3 : ZMod 2243474489) ^ 8 = ((6561 : ℕ) : ZMod 2243474489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3221225473 : Nat.Prime 3221225473 := by
  refine lucas_primality 3221225473 (5 : ZMod 3221225473) ?_ (fun q hq hd => ?_)
  · rw [show 3221225473 - 1 = 3221225472 from by norm_num]
    reduce_mod_char
  · have e : 3221225473 - 1 = [2 ^ 30, 3 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3221225473 - 1) / 2 = 1610612736 from by norm_num]
      have h2 : (5 : ZMod 3221225473) ^ 1610612736 = ((3221225472 : ℕ) : ZMod 3221225473) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3221225473 - 1) / 3 = 1073741824 from by norm_num]
      have h2 : (5 : ZMod 3221225473) ^ 1073741824 = ((1610563584 : ℕ) : ZMod 3221225473) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_11029545223 : Nat.Prime 11029545223 := by
  refine lucas_primality 11029545223 (3 : ZMod 11029545223) ?_ (fun q hq hd => ?_)
  · rw [show 11029545223 - 1 = 11029545222 from by norm_num]
    reduce_mod_char
  · have e : 11029545223 - 1 = [2 ^ 1, 3 ^ 1, 1838257537 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11029545223 - 1) / 2 = 5514772611 from by norm_num]
      have h2 : (3 : ZMod 11029545223) ^ 5514772611 = ((11029545222 : ℕ) : ZMod 11029545223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11029545223 - 1) / 3 = 3676515074 from by norm_num]
      have h2 : (3 : ZMod 11029545223) ^ 3676515074 = ((5726727965 : ℕ) : ZMod 11029545223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1838257537).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11029545223 - 1) / 1838257537 = 6 from by norm_num]
      have h2 : (3 : ZMod 11029545223) ^ 6 = ((729 : ℕ) : ZMod 11029545223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_22434744889 : Nat.Prime 22434744889 := by
  refine lucas_primality 22434744889 (11 : ZMod 22434744889) ?_ (fun q hq hd => ?_)
  · rw [show 22434744889 - 1 = 22434744888 from by norm_num]
    reduce_mod_char
  · have e : 22434744889 - 1 = [2 ^ 3, 3 ^ 2, 31 ^ 2, 324239 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22434744889 - 1) / 2 = 11217372444 from by norm_num]
      have h2 : (11 : ZMod 22434744889) ^ 11217372444 = ((22434744888 : ℕ) : ZMod 22434744889) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22434744889 - 1) / 3 = 7478248296 from by norm_num]
      have h2 : (11 : ZMod 22434744889) ^ 7478248296 = ((22413221528 : ℕ) : ZMod 22434744889) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22434744889 - 1) / 31 = 723701448 from by norm_num]
      have h2 : (11 : ZMod 22434744889) ^ 723701448 = ((59049 : ℕ) : ZMod 22434744889) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 324239)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22434744889 - 1) / 324239 = 69192 from by norm_num]
      have h2 : (11 : ZMod 22434744889) ^ 69192 = ((5253724172 : ℕ) : ZMod 22434744889) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_23486268919 : Nat.Prime 23486268919 := by
  refine lucas_primality 23486268919 (3 : ZMod 23486268919) ?_ (fun q hq hd => ?_)
  · rw [show 23486268919 - 1 = 23486268918 from by norm_num]
    reduce_mod_char
  · have e : 23486268919 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 1, 29 ^ 2, 31 ^ 1, 89 ^ 1, 241 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23486268919 - 1) / 2 = 11743134459 from by norm_num]
      have h2 : (3 : ZMod 23486268919) ^ 11743134459 = ((23486268918 : ℕ) : ZMod 23486268919) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23486268919 - 1) / 3 = 7828756306 from by norm_num]
      have h2 : (3 : ZMod 23486268919) ^ 7828756306 = ((23117431881 : ℕ) : ZMod 23486268919) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23486268919 - 1) / 7 = 3355181274 from by norm_num]
      have h2 : (3 : ZMod 23486268919) ^ 3355181274 = ((11381075415 : ℕ) : ZMod 23486268919) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23486268919 - 1) / 29 = 809871342 from by norm_num]
      have h2 : (3 : ZMod 23486268919) ^ 809871342 = ((2146310676 : ℕ) : ZMod 23486268919) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23486268919 - 1) / 31 = 757621578 from by norm_num]
      have h2 : (3 : ZMod 23486268919) ^ 757621578 = ((1040371910 : ℕ) : ZMod 23486268919) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23486268919 - 1) / 89 = 263890662 from by norm_num]
      have h2 : (3 : ZMod 23486268919) ^ 263890662 = ((22769396602 : ℕ) : ZMod 23486268919) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23486268919 - 1) / 241 = 97453398 from by norm_num]
      have h2 : (3 : ZMod 23486268919) ^ 97453398 = ((3164500757 : ℕ) : ZMod 23486268919) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_23535794707 : Nat.Prime 23535794707 := by
  refine lucas_primality 23535794707 (5 : ZMod 23535794707) ?_ (fun q hq hd => ?_)
  · rw [show 23535794707 - 1 = 23535794706 from by norm_num]
    reduce_mod_char
  · have e : 23535794707 - 1 = [2 ^ 1, 3 ^ 1, 23 ^ 1, 67 ^ 1, 661 ^ 1, 3851 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23535794707 - 1) / 2 = 11767897353 from by norm_num]
      have h2 : (5 : ZMod 23535794707) ^ 11767897353 = ((23535794706 : ℕ) : ZMod 23535794707) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23535794707 - 1) / 3 = 7845264902 from by norm_num]
      have h2 : (5 : ZMod 23535794707) ^ 7845264902 = ((23535528986 : ℕ) : ZMod 23535794707) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23535794707 - 1) / 23 = 1023295422 from by norm_num]
      have h2 : (5 : ZMod 23535794707) ^ 1023295422 = ((7845264902 : ℕ) : ZMod 23535794707) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23535794707 - 1) / 67 = 351280518 from by norm_num]
      have h2 : (5 : ZMod 23535794707) ^ 351280518 = ((3973098276 : ℕ) : ZMod 23535794707) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 661)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23535794707 - 1) / 661 = 35606346 from by norm_num]
      have h2 : (5 : ZMod 23535794707) ^ 35606346 = ((6715382745 : ℕ) : ZMod 23535794707) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3851)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23535794707 - 1) / 3851 = 6111606 from by norm_num]
      have h2 : (5 : ZMod 23535794707) ^ 6111606 = ((22322382873 : ℕ) : ZMod 23535794707) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_77309411329 : Nat.Prime 77309411329 := by
  refine lucas_primality 77309411329 (7 : ZMod 77309411329) ?_ (fun q hq hd => ?_)
  · rw [show 77309411329 - 1 = 77309411328 from by norm_num]
    reduce_mod_char
  · have e : 77309411329 - 1 = [2 ^ 33, 3 ^ 2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (77309411329 - 1) / 2 = 38654705664 from by norm_num]
      have h2 : (7 : ZMod 77309411329) ^ 38654705664 = ((77309411328 : ℕ) : ZMod 77309411329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (77309411329 - 1) / 3 = 25769803776 from by norm_num]
      have h2 : (7 : ZMod 77309411329) ^ 25769803776 = ((67259910245 : ℕ) : ZMod 77309411329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_206158430209 : Nat.Prime 206158430209 := by
  refine lucas_primality 206158430209 (22 : ZMod 206158430209) ?_ (fun q hq hd => ?_)
  · rw [show 206158430209 - 1 = 206158430208 from by norm_num]
    reduce_mod_char
  · have e : 206158430209 - 1 = [2 ^ 36, 3 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206158430209 - 1) / 2 = 103079215104 from by norm_num]
      have h2 : (22 : ZMod 206158430209) ^ 103079215104 = ((206158430208 : ℕ) : ZMod 206158430209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206158430209 - 1) / 3 = 68719476736 from by norm_num]
      have h2 : (22 : ZMod 206158430209) ^ 68719476736 = ((103079608320 : ℕ) : ZMod 206158430209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_794127256057 : Nat.Prime 794127256057 := by
  refine lucas_primality 794127256057 (5 : ZMod 794127256057) ?_ (fun q hq hd => ?_)
  · rw [show 794127256057 - 1 = 794127256056 from by norm_num]
    reduce_mod_char
  · have e : 794127256057 - 1 = [2 ^ 3, 3 ^ 2, 11029545223 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (794127256057 - 1) / 2 = 397063628028 from by norm_num]
      have h2 : (5 : ZMod 794127256057) ^ 397063628028 = ((794127256056 : ℕ) : ZMod 794127256057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (794127256057 - 1) / 3 = 264709085352 from by norm_num]
      have h2 : (5 : ZMod 794127256057) ^ 264709085352 = ((136966305638 : ℕ) : ZMod 794127256057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_11029545223).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (794127256057 - 1) / 11029545223 = 72 from by norm_num]
      have h2 : (5 : ZMod 794127256057) ^ 72 = ((495059190262 : ℕ) : ZMod 794127256057) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1729213969897 : Nat.Prime 1729213969897 := by
  refine lucas_primality 1729213969897 (10 : ZMod 1729213969897) ?_ (fun q hq hd => ?_)
  · rw [show 1729213969897 - 1 = 1729213969896 from by norm_num]
    reduce_mod_char
  · have e : 1729213969897 - 1 = [2 ^ 3, 3 ^ 6, 7 ^ 1, 42357779 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1729213969897 - 1) / 2 = 864606984948 from by norm_num]
      have h2 : (10 : ZMod 1729213969897) ^ 864606984948 = ((1729213969896 : ℕ) : ZMod 1729213969897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1729213969897 - 1) / 3 = 576404656632 from by norm_num]
      have h2 : (10 : ZMod 1729213969897) ^ 576404656632 = ((802581160345 : ℕ) : ZMod 1729213969897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1729213969897 - 1) / 7 = 247030567128 from by norm_num]
      have h2 : (10 : ZMod 1729213969897) ^ 247030567128 = ((491844631193 : ℕ) : ZMod 1729213969897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_42357779).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1729213969897 - 1) / 42357779 = 40824 from by norm_num]
      have h2 : (10 : ZMod 1729213969897) ^ 40824 = ((522829238058 : ℕ) : ZMod 1729213969897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4638564679681 : Nat.Prime 4638564679681 := by
  refine lucas_primality 4638564679681 (17 : ZMod 4638564679681) ?_ (fun q hq hd => ?_)
  · rw [show 4638564679681 - 1 = 4638564679680 from by norm_num]
    reduce_mod_char
  · have e : 4638564679681 - 1 = [2 ^ 35, 3 ^ 3, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4638564679681 - 1) / 2 = 2319282339840 from by norm_num]
      have h2 : (17 : ZMod 4638564679681) ^ 2319282339840 = ((4638564679680 : ℕ) : ZMod 4638564679681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4638564679681 - 1) / 3 = 1546188226560 from by norm_num]
      have h2 : (17 : ZMod 4638564679681) ^ 1546188226560 = ((961454612552 : ℕ) : ZMod 4638564679681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4638564679681 - 1) / 5 = 927712935936 from by norm_num]
      have h2 : (17 : ZMod 4638564679681) ^ 927712935936 = ((3642462517396 : ℕ) : ZMod 4638564679681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_6597069766657 : Nat.Prime 6597069766657 := by
  refine lucas_primality 6597069766657 (5 : ZMod 6597069766657) ?_ (fun q hq hd => ?_)
  · rw [show 6597069766657 - 1 = 6597069766656 from by norm_num]
    reduce_mod_char
  · have e : 6597069766657 - 1 = [2 ^ 41, 3 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6597069766657 - 1) / 2 = 3298534883328 from by norm_num]
      have h2 : (5 : ZMod 6597069766657) ^ 3298534883328 = ((6597069766656 : ℕ) : ZMod 6597069766657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6597069766657 - 1) / 3 = 2199023255552 from by norm_num]
      have h2 : (5 : ZMod 6597069766657) ^ 2199023255552 = ((2000779854491 : ℕ) : ZMod 6597069766657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_42000192859967 : Nat.Prime 42000192859967 := by
  refine lucas_primality 42000192859967 (10 : ZMod 42000192859967) ?_ (fun q hq hd => ?_)
  · rw [show 42000192859967 - 1 = 42000192859966 from by norm_num]
    reduce_mod_char
  · have e : 42000192859967 - 1 = [2 ^ 1, 11 ^ 1, 17 ^ 1, 19 ^ 1, 43 ^ 1, 1123 ^ 1, 122399 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42000192859967 - 1) / 2 = 21000096429983 from by norm_num]
      have h2 : (10 : ZMod 42000192859967) ^ 21000096429983 = ((42000192859966 : ℕ) : ZMod 42000192859967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42000192859967 - 1) / 11 = 3818199350906 from by norm_num]
      have h2 : (10 : ZMod 42000192859967) ^ 3818199350906 = ((27841782064911 : ℕ) : ZMod 42000192859967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42000192859967 - 1) / 17 = 2470599579998 from by norm_num]
      have h2 : (10 : ZMod 42000192859967) ^ 2470599579998 = ((3718067063557 : ℕ) : ZMod 42000192859967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42000192859967 - 1) / 19 = 2210536466314 from by norm_num]
      have h2 : (10 : ZMod 42000192859967) ^ 2210536466314 = ((21131100570075 : ℕ) : ZMod 42000192859967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42000192859967 - 1) / 43 = 976748671162 from by norm_num]
      have h2 : (10 : ZMod 42000192859967) ^ 976748671162 = ((10158863351768 : ℕ) : ZMod 42000192859967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1123)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42000192859967 - 1) / 1123 = 37399993642 from by norm_num]
      have h2 : (10 : ZMod 42000192859967) ^ 37399993642 = ((33709117734005 : ℕ) : ZMod 42000192859967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 122399)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42000192859967 - 1) / 122399 = 343141634 from by norm_num]
      have h2 : (10 : ZMod 42000192859967) ^ 343141634 = ((10808046804827 : ℕ) : ZMod 42000192859967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_46179488366593 : Nat.Prime 46179488366593 := by
  refine lucas_primality 46179488366593 (11 : ZMod 46179488366593) ?_ (fun q hq hd => ?_)
  · rw [show 46179488366593 - 1 = 46179488366592 from by norm_num]
    reduce_mod_char
  · have e : 46179488366593 - 1 = [2 ^ 41, 3 ^ 1, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 2 = 23089744183296 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 23089744183296 = ((46179488366592 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 3 = 15393162788864 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 15393162788864 = ((14020222384135 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 7 = 6597069766656 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 6597069766656 = ((31432408609832 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_50474455662593 : Nat.Prime 50474455662593 := by
  refine lucas_primality 50474455662593 (5 : ZMod 50474455662593) ?_ (fun q hq hd => ?_)
  · rw [show 50474455662593 - 1 = 50474455662592 from by norm_num]
    reduce_mod_char
  · have e : 50474455662593 - 1 = [2 ^ 35, 13 ^ 1, 113 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50474455662593 - 1) / 2 = 25237227831296 from by norm_num]
      have h2 : (5 : ZMod 50474455662593) ^ 25237227831296 = ((50474455662592 : ℕ) : ZMod 50474455662593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50474455662593 - 1) / 13 = 3882650435584 from by norm_num]
      have h2 : (5 : ZMod 50474455662593) ^ 3882650435584 = ((50322658171359 : ℕ) : ZMod 50474455662593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50474455662593 - 1) / 113 = 446676598784 from by norm_num]
      have h2 : (5 : ZMod 50474455662593) ^ 446676598784 = ((3037189018780 : ℕ) : ZMod 50474455662593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_50936852403113 : Nat.Prime 50936852403113 := by
  refine lucas_primality 50936852403113 (3 : ZMod 50936852403113) ?_ (fun q hq hd => ?_)
  · rw [show 50936852403113 - 1 = 50936852403112 from by norm_num]
    reduce_mod_char
  · have e : 50936852403113 - 1 = [2 ^ 3, 13 ^ 1, 3541 ^ 1, 4297 ^ 1, 32189 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50936852403113 - 1) / 2 = 25468426201556 from by norm_num]
      have h2 : (3 : ZMod 50936852403113) ^ 25468426201556 = ((50936852403112 : ℕ) : ZMod 50936852403113) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50936852403113 - 1) / 13 = 3918219415624 from by norm_num]
      have h2 : (3 : ZMod 50936852403113) ^ 3918219415624 = ((47364328026842 : ℕ) : ZMod 50936852403113) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3541)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50936852403113 - 1) / 3541 = 14384877832 from by norm_num]
      have h2 : (3 : ZMod 50936852403113) ^ 14384877832 = ((20582654557272 : ℕ) : ZMod 50936852403113) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4297)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50936852403113 - 1) / 4297 = 11854049896 from by norm_num]
      have h2 : (3 : ZMod 50936852403113) ^ 11854049896 = ((31191327976405 : ℕ) : ZMod 50936852403113) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 32189)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (50936852403113 - 1) / 32189 = 1582430408 from by norm_num]
      have h2 : (3 : ZMod 50936852403113) ^ 1582430408 = ((49166206818275 : ℕ) : ZMod 50936852403113) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_69613356835181 : Nat.Prime 69613356835181 := by
  refine lucas_primality 69613356835181 (2 : ZMod 69613356835181) ?_ (fun q hq hd => ?_)
  · rw [show 69613356835181 - 1 = 69613356835180 from by norm_num]
    reduce_mod_char
  · have e : 69613356835181 - 1 = [2 ^ 2, 5 ^ 1, 71 ^ 1, 151 ^ 1, 449 ^ 1, 723071 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69613356835181 - 1) / 2 = 34806678417590 from by norm_num]
      have h2 : (2 : ZMod 69613356835181) ^ 34806678417590 = ((69613356835180 : ℕ) : ZMod 69613356835181) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69613356835181 - 1) / 5 = 13922671367036 from by norm_num]
      have h2 : (2 : ZMod 69613356835181) ^ 13922671367036 = ((34143901166727 : ℕ) : ZMod 69613356835181) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69613356835181 - 1) / 71 = 980469814580 from by norm_num]
      have h2 : (2 : ZMod 69613356835181) ^ 980469814580 = ((48234103861612 : ℕ) : ZMod 69613356835181) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69613356835181 - 1) / 151 = 461015608180 from by norm_num]
      have h2 : (2 : ZMod 69613356835181) ^ 461015608180 = ((63389464314001 : ℕ) : ZMod 69613356835181) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 449)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69613356835181 - 1) / 449 = 155040883820 from by norm_num]
      have h2 : (2 : ZMod 69613356835181) ^ 155040883820 = ((57701064104941 : ℕ) : ZMod 69613356835181) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 723071)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69613356835181 - 1) / 723071 = 96274580 from by norm_num]
      have h2 : (2 : ZMod 69613356835181) ^ 96274580 = ((68990563315132 : ℕ) : ZMod 69613356835181) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_71223061199629 : Nat.Prime 71223061199629 := by
  refine lucas_primality 71223061199629 (6 : ZMod 71223061199629) ?_ (fun q hq hd => ?_)
  · rw [show 71223061199629 - 1 = 71223061199628 from by norm_num]
    reduce_mod_char
  · have e : 71223061199629 - 1 = [2 ^ 2, 3 ^ 1, 13 ^ 1, 197 ^ 1, 25357 ^ 1, 91397 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (71223061199629 - 1) / 2 = 35611530599814 from by norm_num]
      have h2 : (6 : ZMod 71223061199629) ^ 35611530599814 = ((71223061199628 : ℕ) : ZMod 71223061199629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (71223061199629 - 1) / 3 = 23741020399876 from by norm_num]
      have h2 : (6 : ZMod 71223061199629) ^ 23741020399876 = ((28809771566095 : ℕ) : ZMod 71223061199629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (71223061199629 - 1) / 13 = 5478697015356 from by norm_num]
      have h2 : (6 : ZMod 71223061199629) ^ 5478697015356 = ((97801558303 : ℕ) : ZMod 71223061199629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 197)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (71223061199629 - 1) / 197 = 361538381724 from by norm_num]
      have h2 : (6 : ZMod 71223061199629) ^ 361538381724 = ((40569245213572 : ℕ) : ZMod 71223061199629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 25357)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (71223061199629 - 1) / 25357 = 2808812604 from by norm_num]
      have h2 : (6 : ZMod 71223061199629) ^ 2808812604 = ((20557747845567 : ℕ) : ZMod 71223061199629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 91397)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (71223061199629 - 1) / 91397 = 779271324 from by norm_num]
      have h2 : (6 : ZMod 71223061199629) ^ 779271324 = ((47391659705247 : ℕ) : ZMod 71223061199629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_140382451842571 : Nat.Prime 140382451842571 := by
  refine lucas_primality 140382451842571 (2 : ZMod 140382451842571) ?_ (fun q hq hd => ?_)
  · rw [show 140382451842571 - 1 = 140382451842570 from by norm_num]
    reduce_mod_char
  · have e : 140382451842571 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 7 ^ 1, 31 ^ 1, 439 ^ 1, 16373671 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140382451842571 - 1) / 2 = 70191225921285 from by norm_num]
      have h2 : (2 : ZMod 140382451842571) ^ 70191225921285 = ((140382451842570 : ℕ) : ZMod 140382451842571) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140382451842571 - 1) / 3 = 46794150614190 from by norm_num]
      have h2 : (2 : ZMod 140382451842571) ^ 46794150614190 = ((33113899224020 : ℕ) : ZMod 140382451842571) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140382451842571 - 1) / 5 = 28076490368514 from by norm_num]
      have h2 : (2 : ZMod 140382451842571) ^ 28076490368514 = ((47449396756592 : ℕ) : ZMod 140382451842571) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140382451842571 - 1) / 7 = 20054635977510 from by norm_num]
      have h2 : (2 : ZMod 140382451842571) ^ 20054635977510 = ((8662950195548 : ℕ) : ZMod 140382451842571) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140382451842571 - 1) / 31 = 4528466188470 from by norm_num]
      have h2 : (2 : ZMod 140382451842571) ^ 4528466188470 = ((118106676170854 : ℕ) : ZMod 140382451842571) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 439)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140382451842571 - 1) / 439 = 319777794630 from by norm_num]
      have h2 : (2 : ZMod 140382451842571) ^ 319777794630 = ((111056063493248 : ℕ) : ZMod 140382451842571) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_16373671).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (140382451842571 - 1) / 16373671 = 8573670 from by norm_num]
      have h2 : (2 : ZMod 140382451842571) ^ 8573670 = ((30234461096557 : ℕ) : ZMod 140382451842571) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_273963078909953 : Nat.Prime 273963078909953 := by
  refine lucas_primality 273963078909953 (5 : ZMod 273963078909953) ?_ (fun q hq hd => ?_)
  · rw [show 273963078909953 - 1 = 273963078909952 from by norm_num]
    reduce_mod_char
  · have e : 273963078909953 - 1 = [2 ^ 32, 227 ^ 1, 281 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (273963078909953 - 1) / 2 = 136981539454976 from by norm_num]
      have h2 : (5 : ZMod 273963078909953) ^ 136981539454976 = ((273963078909952 : ℕ) : ZMod 273963078909953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 227)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (273963078909953 - 1) / 227 = 1206885810176 from by norm_num]
      have h2 : (5 : ZMod 273963078909953) ^ 1206885810176 = ((25620055153724 : ℕ) : ZMod 273963078909953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 281)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (273963078909953 - 1) / 281 = 974957576192 from by norm_num]
      have h2 : (5 : ZMod 273963078909953) ^ 974957576192 = ((221567263919076 : ℕ) : ZMod 273963078909953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_284892244798517 : Nat.Prime 284892244798517 := by
  refine lucas_primality 284892244798517 (2 : ZMod 284892244798517) ?_ (fun q hq hd => ?_)
  · rw [show 284892244798517 - 1 = 284892244798516 from by norm_num]
    reduce_mod_char
  · have e : 284892244798517 - 1 = [2 ^ 2, 71223061199629 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (284892244798517 - 1) / 2 = 142446122399258 from by norm_num]
      have h2 : (2 : ZMod 284892244798517) ^ 142446122399258 = ((284892244798516 : ℕ) : ZMod 284892244798517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_71223061199629).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (284892244798517 - 1) / 71223061199629 = 4 from by norm_num]
      have h2 : (2 : ZMod 284892244798517) ^ 4 = ((16 : ℕ) : ZMod 284892244798517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_911220261519361 : Nat.Prime 911220261519361 := by
  refine lucas_primality 911220261519361 (22 : ZMod 911220261519361) ?_ (fun q hq hd => ?_)
  · rw [show 911220261519361 - 1 = 911220261519360 from by norm_num]
    reduce_mod_char
  · have e : 911220261519361 - 1 = [2 ^ 38, 3 ^ 1, 5 ^ 1, 13 ^ 1, 17 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (911220261519361 - 1) / 2 = 455610130759680 from by norm_num]
      have h2 : (22 : ZMod 911220261519361) ^ 455610130759680 = ((911220261519360 : ℕ) : ZMod 911220261519361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (911220261519361 - 1) / 3 = 303740087173120 from by norm_num]
      have h2 : (22 : ZMod 911220261519361) ^ 303740087173120 = ((457014694190538 : ℕ) : ZMod 911220261519361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (911220261519361 - 1) / 5 = 182244052303872 from by norm_num]
      have h2 : (22 : ZMod 911220261519361) ^ 182244052303872 = ((104408787743536 : ℕ) : ZMod 911220261519361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (911220261519361 - 1) / 13 = 70093866270720 from by norm_num]
      have h2 : (22 : ZMod 911220261519361) ^ 70093866270720 = ((200809501113593 : ℕ) : ZMod 911220261519361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (911220261519361 - 1) / 17 = 53601191854080 from by norm_num]
      have h2 : (22 : ZMod 911220261519361) ^ 53601191854080 = ((501615249024660 : ℕ) : ZMod 911220261519361) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2506080846066517 : Nat.Prime 2506080846066517 := by
  refine lucas_primality 2506080846066517 (2 : ZMod 2506080846066517) ?_ (fun q hq hd => ?_)
  · rw [show 2506080846066517 - 1 = 2506080846066516 from by norm_num]
    reduce_mod_char
  · have e : 2506080846066517 - 1 = [2 ^ 2, 3 ^ 2, 69613356835181 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2506080846066517 - 1) / 2 = 1253040423033258 from by norm_num]
      have h2 : (2 : ZMod 2506080846066517) ^ 1253040423033258 = ((2506080846066516 : ℕ) : ZMod 2506080846066517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2506080846066517 - 1) / 3 = 835360282022172 from by norm_num]
      have h2 : (2 : ZMod 2506080846066517) ^ 835360282022172 = ((2326805839993694 : ℕ) : ZMod 2506080846066517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_69613356835181).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2506080846066517 - 1) / 69613356835181 = 36 from by norm_num]
      have h2 : (2 : ZMod 2506080846066517) ^ 36 = ((68719476736 : ℕ) : ZMod 2506080846066517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_7881299347898369 : Nat.Prime 7881299347898369 := by
  refine lucas_primality 7881299347898369 (6 : ZMod 7881299347898369) ?_ (fun q hq hd => ?_)
  · rw [show 7881299347898369 - 1 = 7881299347898368 from by norm_num]
    reduce_mod_char
  · have e : 7881299347898369 - 1 = [2 ^ 50, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7881299347898369 - 1) / 2 = 3940649673949184 from by norm_num]
      have h2 : (6 : ZMod 7881299347898369) ^ 3940649673949184 = ((7881299347898368 : ℕ) : ZMod 7881299347898369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7881299347898369 - 1) / 7 = 1125899906842624 from by norm_num]
      have h2 : (6 : ZMod 7881299347898369) ^ 1125899906842624 = ((296251403418829 : ℕ) : ZMod 7881299347898369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_8468256208273409 : Nat.Prime 8468256208273409 := by
  refine lucas_primality 8468256208273409 (6 : ZMod 8468256208273409) ?_ (fun q hq hd => ?_)
  · rw [show 8468256208273409 - 1 = 8468256208273408 from by norm_num]
    reduce_mod_char
  · have e : 8468256208273409 - 1 = [2 ^ 14, 151 ^ 1, 2297 ^ 1, 1490171 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8468256208273409 - 1) / 2 = 4234128104136704 from by norm_num]
      have h2 : (6 : ZMod 8468256208273409) ^ 4234128104136704 = ((8468256208273408 : ℕ) : ZMod 8468256208273409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8468256208273409 - 1) / 151 = 56081166942208 from by norm_num]
      have h2 : (6 : ZMod 8468256208273409) ^ 56081166942208 = ((6346591368321600 : ℕ) : ZMod 8468256208273409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2297)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8468256208273409 - 1) / 2297 = 3686659211264 from by norm_num]
      have h2 : (6 : ZMod 8468256208273409) ^ 3686659211264 = ((776539073332831 : ℕ) : ZMod 8468256208273409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1490171)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8468256208273409 - 1) / 1490171 = 5682741248 from by norm_num]
      have h2 : (6 : ZMod 8468256208273409) ^ 5682741248 = ((260588642555053 : ℕ) : ZMod 8468256208273409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_15586676835352577 : Nat.Prime 15586676835352577 := by
  refine lucas_primality 15586676835352577 (5 : ZMod 15586676835352577) ?_ (fun q hq hd => ?_)
  · rw [show 15586676835352577 - 1 = 15586676835352576 from by norm_num]
    reduce_mod_char
  · have e : 15586676835352577 - 1 = [2 ^ 45, 443 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15586676835352577 - 1) / 2 = 7793338417676288 from by norm_num]
      have h2 : (5 : ZMod 15586676835352577) ^ 7793338417676288 = ((15586676835352576 : ℕ) : ZMod 15586676835352577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 443)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15586676835352577 - 1) / 443 = 35184372088832 from by norm_num]
      have h2 : (5 : ZMod 15586676835352577) ^ 35184372088832 = ((1344729491849894 : ℕ) : ZMod 15586676835352577) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_16044073672507393 : Nat.Prime 16044073672507393 := by
  refine lucas_primality 16044073672507393 (5 : ZMod 16044073672507393) ?_ (fun q hq hd => ?_)
  · rw [show 16044073672507393 - 1 = 16044073672507392 from by norm_num]
    reduce_mod_char
  · have e : 16044073672507393 - 1 = [2 ^ 48, 3 ^ 1, 19 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16044073672507393 - 1) / 2 = 8022036836253696 from by norm_num]
      have h2 : (5 : ZMod 16044073672507393) ^ 8022036836253696 = ((16044073672507392 : ℕ) : ZMod 16044073672507393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16044073672507393 - 1) / 3 = 5348024557502464 from by norm_num]
      have h2 : (5 : ZMod 16044073672507393) ^ 5348024557502464 = ((6045569204627124 : ℕ) : ZMod 16044073672507393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16044073672507393 - 1) / 19 = 844424930131968 from by norm_num]
      have h2 : (5 : ZMod 16044073672507393) ^ 844424930131968 = ((13638672698430319 : ℕ) : ZMod 16044073672507393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_21894088449491491 : Nat.Prime 21894088449491491 := by
  refine lucas_primality 21894088449491491 (3 : ZMod 21894088449491491) ?_ (fun q hq hd => ?_)
  · rw [show 21894088449491491 - 1 = 21894088449491490 from by norm_num]
    reduce_mod_char
  · have e : 21894088449491491 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 919 ^ 1, 794127256057 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21894088449491491 - 1) / 2 = 10947044224745745 from by norm_num]
      have h2 : (3 : ZMod 21894088449491491) ^ 10947044224745745 = ((21894088449491490 : ℕ) : ZMod 21894088449491491) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21894088449491491 - 1) / 3 = 7298029483163830 from by norm_num]
      have h2 : (3 : ZMod 21894088449491491) ^ 7298029483163830 = ((6235035468127169 : ℕ) : ZMod 21894088449491491) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21894088449491491 - 1) / 5 = 4378817689898298 from by norm_num]
      have h2 : (3 : ZMod 21894088449491491) ^ 4378817689898298 = ((2192644961379871 : ℕ) : ZMod 21894088449491491) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 919)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21894088449491491 - 1) / 919 = 23823817681710 from by norm_num]
      have h2 : (3 : ZMod 21894088449491491) ^ 23823817681710 = ((16396578196728514 : ℕ) : ZMod 21894088449491491) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_794127256057).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (21894088449491491 - 1) / 794127256057 = 27570 from by norm_num]
      have h2 : (3 : ZMod 21894088449491491) ^ 27570 = ((20868238041253003 : ℕ) : ZMod 21894088449491491) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_31164904309050763 : Nat.Prime 31164904309050763 := by
  refine lucas_primality 31164904309050763 (2 : ZMod 31164904309050763) ?_ (fun q hq hd => ?_)
  · rw [show 31164904309050763 - 1 = 31164904309050762 from by norm_num]
    reduce_mod_char
  · have e : 31164904309050763 - 1 = [2 ^ 1, 3 ^ 1, 37 ^ 1, 140382451842571 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31164904309050763 - 1) / 2 = 15582452154525381 from by norm_num]
      have h2 : (2 : ZMod 31164904309050763) ^ 15582452154525381 = ((31164904309050762 : ℕ) : ZMod 31164904309050763) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31164904309050763 - 1) / 3 = 10388301436350254 from by norm_num]
      have h2 : (2 : ZMod 31164904309050763) ^ 10388301436350254 = ((18540904959298890 : ℕ) : ZMod 31164904309050763) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31164904309050763 - 1) / 37 = 842294711055426 from by norm_num]
      have h2 : (2 : ZMod 31164904309050763) ^ 842294711055426 = ((17445882351924681 : ℕ) : ZMod 31164904309050763) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_140382451842571).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (31164904309050763 - 1) / 140382451842571 = 222 from by norm_num]
      have h2 : (2 : ZMod 31164904309050763) ^ 222 = ((9065316958707624 : ℕ) : ZMod 31164904309050763) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_124659617236203053 : Nat.Prime 124659617236203053 := by
  refine lucas_primality 124659617236203053 (2 : ZMod 124659617236203053) ?_ (fun q hq hd => ?_)
  · rw [show 124659617236203053 - 1 = 124659617236203052 from by norm_num]
    reduce_mod_char
  · have e : 124659617236203053 - 1 = [2 ^ 2, 31164904309050763 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (124659617236203053 - 1) / 2 = 62329808618101526 from by norm_num]
      have h2 : (2 : ZMod 124659617236203053) ^ 62329808618101526 = ((124659617236203052 : ℕ) : ZMod 124659617236203053) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_31164904309050763).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (124659617236203053 - 1) / 31164904309050763 = 4 from by norm_num]
      have h2 : (2 : ZMod 124659617236203053) ^ 4 = ((16 : ℕ) : ZMod 124659617236203053) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_180143985094819841 : Nat.Prime 180143985094819841 := by
  refine lucas_primality 180143985094819841 (6 : ZMod 180143985094819841) ?_ (fun q hq hd => ?_)
  · rw [show 180143985094819841 - 1 = 180143985094819840 from by norm_num]
    reduce_mod_char
  · have e : 180143985094819841 - 1 = [2 ^ 55, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (180143985094819841 - 1) / 2 = 90071992547409920 from by norm_num]
      have h2 : (6 : ZMod 180143985094819841) ^ 90071992547409920 = ((180143985094819840 : ℕ) : ZMod 180143985094819841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (180143985094819841 - 1) / 5 = 36028797018963968 from by norm_num]
      have h2 : (6 : ZMod 180143985094819841) ^ 36028797018963968 = ((55393705663794749 : ℕ) : ZMod 180143985094819841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_891712726219358209 : Nat.Prime 891712726219358209 := by
  refine lucas_primality 891712726219358209 (7 : ZMod 891712726219358209) ?_ (fun q hq hd => ?_)
  · rw [show 891712726219358209 - 1 = 891712726219358208 from by norm_num]
    reduce_mod_char
  · have e : 891712726219358209 - 1 = [2 ^ 53, 3 ^ 2, 11 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (891712726219358209 - 1) / 2 = 445856363109679104 from by norm_num]
      have h2 : (7 : ZMod 891712726219358209) ^ 445856363109679104 = ((891712726219358208 : ℕ) : ZMod 891712726219358209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (891712726219358209 - 1) / 3 = 297237575406452736 from by norm_num]
      have h2 : (7 : ZMod 891712726219358209) ^ 297237575406452736 = ((7044002404537550 : ℕ) : ZMod 891712726219358209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (891712726219358209 - 1) / 11 = 81064793292668928 from by norm_num]
      have h2 : (7 : ZMod 891712726219358209) ^ 81064793292668928 = ((688095208788261071 : ℕ) : ZMod 891712726219358209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_83010348331692982273 : Nat.Prime 83010348331692982273 := by
  refine lucas_primality 83010348331692982273 (11 : ZMod 83010348331692982273) ?_ (fun q hq hd => ?_)
  · rw [show 83010348331692982273 - 1 = 83010348331692982272 from by norm_num]
    reduce_mod_char
  · have e : 83010348331692982273 - 1 = [2 ^ 63, 3 ^ 2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83010348331692982273 - 1) / 2 = 41505174165846491136 from by norm_num]
      have h2 : (11 : ZMod 83010348331692982273) ^ 41505174165846491136 = ((83010348331692982272 : ℕ) : ZMod 83010348331692982273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (83010348331692982273 - 1) / 3 = 27670116110564327424 from by norm_num]
      have h2 : (11 : ZMod 83010348331692982273) ^ 27670116110564327424 = ((28718845068603174966 : ℕ) : ZMod 83010348331692982273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_354523362666605445121 : Nat.Prime 354523362666605445121 := by
  refine lucas_primality 354523362666605445121 (11 : ZMod 354523362666605445121) ?_ (fun q hq hd => ?_)
  · rw [show 354523362666605445121 - 1 = 354523362666605445120 from by norm_num]
    reduce_mod_char
  · have e : 354523362666605445121 - 1 = [2 ^ 59, 3 ^ 1, 5 ^ 1, 41 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354523362666605445121 - 1) / 2 = 177261681333302722560 from by norm_num]
      have h2 : (11 : ZMod 354523362666605445121) ^ 177261681333302722560 = ((354523362666605445120 : ℕ) : ZMod 354523362666605445121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354523362666605445121 - 1) / 3 = 118174454222201815040 from by norm_num]
      have h2 : (11 : ZMod 354523362666605445121) ^ 118174454222201815040 = ((96072389125384622364 : ℕ) : ZMod 354523362666605445121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354523362666605445121 - 1) / 5 = 70904672533321089024 from by norm_num]
      have h2 : (11 : ZMod 354523362666605445121) ^ 70904672533321089024 = ((67592014711676914573 : ℕ) : ZMod 354523362666605445121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (354523362666605445121 - 1) / 41 = 8646911284551352320 from by norm_num]
      have h2 : (11 : ZMod 354523362666605445121) ^ 8646911284551352320 = ((253694321306948587105 : ℕ) : ZMod 354523362666605445121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_8785261865104173957121 : Nat.Prime 8785261865104173957121 := by
  refine lucas_primality 8785261865104173957121 (14 : ZMod 8785261865104173957121) ?_ (fun q hq hd => ?_)
  · rw [show 8785261865104173957121 - 1 = 8785261865104173957120 from by norm_num]
    reduce_mod_char
  · have e : 8785261865104173957121 - 1 = [2 ^ 62, 3 ^ 1, 5 ^ 1, 127 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8785261865104173957121 - 1) / 2 = 4392630932552086978560 from by norm_num]
      have h2 : (14 : ZMod 8785261865104173957121) ^ 4392630932552086978560 = ((8785261865104173957120 : ℕ) : ZMod 8785261865104173957121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8785261865104173957121 - 1) / 3 = 2928420621701391319040 from by norm_num]
      have h2 : (14 : ZMod 8785261865104173957121) ^ 2928420621701391319040 = ((4310433926323467038594 : ℕ) : ZMod 8785261865104173957121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8785261865104173957121 - 1) / 5 = 1757052373020834791424 from by norm_num]
      have h2 : (14 : ZMod 8785261865104173957121) ^ 1757052373020834791424 = ((7155985049682727135245 : ℕ) : ZMod 8785261865104173957121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 127)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8785261865104173957121 - 1) / 127 = 69175290276410818560 from by norm_num]
      have h2 : (14 : ZMod 8785261865104173957121) ^ 69175290276410818560 = ((2991476190576510586893 : ℕ) : ZMod 8785261865104173957121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_38488154120055537150068589763279 : Nat.Prime 38488154120055537150068589763279 := by
  refine lucas_primality 38488154120055537150068589763279 (6 : ZMod 38488154120055537150068589763279) ?_ (fun q hq hd => ?_)
  · rw [show 38488154120055537150068589763279 - 1 = 38488154120055537150068589763278 from by norm_num]
    reduce_mod_char
  · have e : 38488154120055537150068589763279 - 1 = [2 ^ 1, 3 ^ 3, 73 ^ 1, 181 ^ 1, 23497 ^ 1, 916061 ^ 1, 2506080846066517 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38488154120055537150068589763279 - 1) / 2 = 19244077060027768575034294881639 from by norm_num]
      have h2 : (6 : ZMod 38488154120055537150068589763279) ^ 19244077060027768575034294881639 = ((38488154120055537150068589763278 : ℕ) : ZMod 38488154120055537150068589763279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38488154120055537150068589763279 - 1) / 3 = 12829384706685179050022863254426 from by norm_num]
      have h2 : (6 : ZMod 38488154120055537150068589763279) ^ 12829384706685179050022863254426 = ((38488154120055312008115644264597 : ℕ) : ZMod 38488154120055537150068589763279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38488154120055537150068589763279 - 1) / 73 = 527234987945966262329706709086 from by norm_num]
      have h2 : (6 : ZMod 38488154120055537150068589763279) ^ 527234987945966262329706709086 = ((717897987691852588770249 : ℕ) : ZMod 38488154120055537150068589763279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 181)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38488154120055537150068589763279 - 1) / 181 = 212641735469920094751760164438 from by norm_num]
      have h2 : (6 : ZMod 38488154120055537150068589763279) ^ 212641735469920094751760164438 = ((8022218054275805435990112634677 : ℕ) : ZMod 38488154120055537150068589763279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23497)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38488154120055537150068589763279 - 1) / 23497 = 1638002899095864882753908574 from by norm_num]
      have h2 : (6 : ZMod 38488154120055537150068589763279) ^ 1638002899095864882753908574 = ((8050896684799819030429218427580 : ℕ) : ZMod 38488154120055537150068589763279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 916061)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38488154120055537150068589763279 - 1) / 916061 = 42014837570921081838511398 from by norm_num]
      have h2 : (6 : ZMod 38488154120055537150068589763279) ^ 42014837570921081838511398 = ((14092890908597429742810725383087 : ℕ) : ZMod 38488154120055537150068589763279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2506080846066517).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (38488154120055537150068589763279 - 1) / 2506080846066517 = 15357906023050134 from by norm_num]
      have h2 : (6 : ZMod 38488154120055537150068589763279) ^ 15357906023050134 = ((16977918718127858211459195356360 : ℕ) : ZMod 38488154120055537150068589763279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_13030796206528578864006320088875125740738871 : Nat.Prime 13030796206528578864006320088875125740738871 := by
  refine lucas_primality 13030796206528578864006320088875125740738871 (17 : ZMod 13030796206528578864006320088875125740738871) ?_ (fun q hq hd => ?_)
  · rw [show 13030796206528578864006320088875125740738871 - 1 = 13030796206528578864006320088875125740738870 from by norm_num]
    reduce_mod_char
  · have e : 13030796206528578864006320088875125740738871 - 1 = [2 ^ 1, 3 ^ 3, 5 ^ 1, 127 ^ 1, 16871 ^ 1, 594959 ^ 1, 1729213969897 ^ 1, 21894088449491491 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13030796206528578864006320088875125740738871 - 1) / 2 = 6515398103264289432003160044437562870369435 from by norm_num]
      have h2 : (17 : ZMod 13030796206528578864006320088875125740738871) ^ 6515398103264289432003160044437562870369435 = ((13030796206528578864006320088875125740738870 : ℕ) : ZMod 13030796206528578864006320088875125740738871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13030796206528578864006320088875125740738871 - 1) / 3 = 4343598735509526288002106696291708580246290 from by norm_num]
      have h2 : (17 : ZMod 13030796206528578864006320088875125740738871) ^ 4343598735509526288002106696291708580246290 = ((13030796206526862022096173832632796816194230 : ℕ) : ZMod 13030796206528578864006320088875125740738871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13030796206528578864006320088875125740738871 - 1) / 5 = 2606159241305715772801264017775025148147774 from by norm_num]
      have h2 : (17 : ZMod 13030796206528578864006320088875125740738871) ^ 2606159241305715772801264017775025148147774 = ((3033543306049778372083362280155942816352421 : ℕ) : ZMod 13030796206528578864006320088875125740738871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 127)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13030796206528578864006320088875125740738871 - 1) / 127 = 102604694539595109165404095187993116068810 from by norm_num]
      have h2 : (17 : ZMod 13030796206528578864006320088875125740738871) ^ 102604694539595109165404095187993116068810 = ((150094635296999121 : ℕ) : ZMod 13030796206528578864006320088875125740738871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 16871)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13030796206528578864006320088875125740738871 - 1) / 16871 = 772378413047749325114475732847793594970 from by norm_num]
      have h2 : (17 : ZMod 13030796206528578864006320088875125740738871) ^ 772378413047749325114475732847793594970 = ((3051247986368442647365835970335965090293596 : ℕ) : ZMod 13030796206528578864006320088875125740738871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 594959)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13030796206528578864006320088875125740738871 - 1) / 594959 = 21902007040028941261509314236569453930 from by norm_num]
      have h2 : (17 : ZMod 13030796206528578864006320088875125740738871) ^ 21902007040028941261509314236569453930 = ((12713057993035632412375603041319010187976697 : ℕ) : ZMod 13030796206528578864006320088875125740738871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1729213969897).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13030796206528578864006320088875125740738871 - 1) / 1729213969897 = 7535675996941404244895896096710 from by norm_num]
      have h2 : (17 : ZMod 13030796206528578864006320088875125740738871) ^ 7535675996941404244895896096710 = ((11678152824961145503589350569591051254310119 : ℕ) : ZMod 13030796206528578864006320088875125740738871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_21894088449491491).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (13030796206528578864006320088875125740738871 - 1) / 21894088449491491 = 595174183048996967610879570 from by norm_num]
      have h2 : (17 : ZMod 13030796206528578864006320088875125740738871) ^ 595174183048996967610879570 = ((1396291833000757853031005146793707385797868 : ℕ) : ZMod 13030796206528578864006320088875125740738871) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem kill_scale_13 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 13)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_8468256208273409 : 8468256208273409 ∈ P := root_mem hP hdiv prime_8468256208273409 (by norm_num)
    (dvd_gfn_of_zmod (p := 8468256208273409) (s := 13) (by rw [show 2 ^ 13 = 8192 from by norm_num]; reduce_mod_char))
  have h_141481 : 141481 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 141481) (by norm_num) h_8468256208273409 (by norm_num)
  have h_59 : 59 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 59) (by norm_num) h_141481 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_8468256208273409 h_59 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_26 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 26)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_3221225473 : 3221225473 ∈ P := root_mem hP hdiv prime_3221225473 (by norm_num)
    (dvd_gfn_of_zmod (p := 3221225473) (s := 26) (by rw [show 2 ^ 26 = 67108864 from by norm_num]; reduce_mod_char))
  have h_20387503 : 20387503 ∈ P := child_mem hP hdiv prime_20387503 (by norm_num) h_3221225473 (by norm_num)
  have h_29633 : 29633 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 29633) (by norm_num) h_20387503 (by norm_num)
  have h_43 : 43 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 43) (by norm_num) h_20387503 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 11) (by norm_num) h_43 h_29633 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_29 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 29)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_77309411329 : 77309411329 ∈ P := root_mem hP hdiv prime_77309411329 (by norm_num)
    (dvd_gfn_of_zmod (p := 77309411329) (s := 29) (by rw [show 2 ^ 29 = 536870912 from by norm_num]; reduce_mod_char))
  have h_29 : 29 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 29) (by norm_num) h_77309411329 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_77309411329 h_29 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_31 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 31)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_4638564679681 : 4638564679681 ∈ P := root_mem hP hdiv prime_4638564679681 (by norm_num)
    (dvd_gfn_of_zmod (p := 4638564679681) (s := 31) (by rw [show 2 ^ 31 = 2147483648 from by norm_num]; reduce_mod_char))
  have h_500723 : 500723 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 500723) (by norm_num) h_4638564679681 (by norm_num)
  have h_273963078909953 : 273963078909953 ∈ P := root_mem hP hdiv prime_273963078909953 (by norm_num)
    (dvd_gfn_of_zmod (p := 273963078909953) (s := 31) (by rw [show 2 ^ 31 = 2147483648 from by norm_num]; reduce_mod_char))
  exact no_collide hP hdiv (by norm_num : Nat.Prime 7) (by norm_num) h_273963078909953 h_500723 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_32 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 32)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_206158430209 : 206158430209 ∈ P := root_mem hP hdiv prime_206158430209 (by norm_num)
    (dvd_gfn_of_zmod (p := 206158430209) (s := 32) (by rw [show 2 ^ 32 = 4294967296 from by norm_num]; reduce_mod_char))
  have h_25049627 : 25049627 ∈ P := child_mem hP hdiv prime_25049627 (by norm_num) h_206158430209 (by norm_num)
  have h_1693 : 1693 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 1693) (by norm_num) h_25049627 (by norm_num)
  exact no_sq_child hP hdiv (by norm_num : Nat.Prime 11) (by norm_num) h_1693 (by norm_num)

theorem kill_scale_34 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 34)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_50474455662593 : 50474455662593 ∈ P := root_mem hP hdiv prime_50474455662593 (by norm_num)
    (dvd_gfn_of_zmod (p := 50474455662593) (s := 34) (by rw [show 2 ^ 34 = 17179869184 from by norm_num]; reduce_mod_char))
  have h_1025513 : 1025513 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 1025513) (by norm_num) h_50474455662593 (by norm_num)
  have h_103837 : 103837 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 103837) (by norm_num) h_50474455662593 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 7) (by norm_num) h_103837 h_1025513 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_36 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 36)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_911220261519361 : 911220261519361 ∈ P := root_mem hP hdiv prime_911220261519361 (by norm_num)
    (dvd_gfn_of_zmod (p := 911220261519361) (s := 36) (by rw [show 2 ^ 36 = 68719476736 from by norm_num]; reduce_mod_char))
  have h_23486268919 : 23486268919 ∈ P := child_mem hP hdiv prime_23486268919 (by norm_num) h_911220261519361 (by norm_num)
  have h_19 : 19 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 19) (by norm_num) h_911220261519361 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_19 h_23486268919 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_38 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 38)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_6597069766657 : 6597069766657 ∈ P := root_mem hP hdiv prime_6597069766657 (by norm_num)
    (dvd_gfn_of_zmod (p := 6597069766657) (s := 38) (by rw [show 2 ^ 38 = 274877906944 from by norm_num]; reduce_mod_char))
  have h_10243 : 10243 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 10243) (by norm_num) h_6597069766657 (by norm_num)
  have h_13 : 13 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 13) (by norm_num) h_10243 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 7) (by norm_num) h_6597069766657 h_13 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_39 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 39)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_46179488366593 : 46179488366593 ∈ P := root_mem hP hdiv prime_46179488366593 (by norm_num)
    (dvd_gfn_of_zmod (p := 46179488366593) (s := 39) (by rw [show 2 ^ 39 = 549755813888 from by norm_num]; reduce_mod_char))
  have h_263 : 263 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 263) (by norm_num) h_46179488366593 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 11) (by norm_num) h_46179488366593 h_263 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_44 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 44)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_15586676835352577 : 15586676835352577 ∈ P := root_mem hP hdiv prime_15586676835352577 (by norm_num)
    (dvd_gfn_of_zmod (p := 15586676835352577) (s := 44) (by rw [show 2 ^ 44 = 17592186044416 from by norm_num]; reduce_mod_char))
  have h_50936852403113 : 50936852403113 ∈ P := child_mem hP hdiv prime_50936852403113 (by norm_num) h_15586676835352577 (by norm_num)
  have h_71225809 : 71225809 ∈ P := child_mem hP hdiv prime_71225809 (by norm_num) h_50936852403113 (by norm_num)
  have h_89 : 89 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 89) (by norm_num) h_71225809 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_71225809 h_89 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_45 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 45)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_16044073672507393 : 16044073672507393 ∈ P := root_mem hP hdiv prime_16044073672507393 (by norm_num)
    (dvd_gfn_of_zmod (p := 16044073672507393) (s := 45) (by rw [show 2 ^ 45 = 35184372088832 from by norm_num]; reduce_mod_char))
  have h_42000192859967 : 42000192859967 ∈ P := child_mem hP hdiv prime_42000192859967 (by norm_num) h_16044073672507393 (by norm_num)
  have h_967 : 967 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 967) (by norm_num) h_42000192859967 (by norm_num)
  exact no_sq_child hP hdiv (by norm_num : Nat.Prime 11) (by norm_num) h_967 (by norm_num)

theorem kill_scale_49 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 49)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_7881299347898369 : 7881299347898369 ∈ P := root_mem hP hdiv prime_7881299347898369 (by norm_num)
    (dvd_gfn_of_zmod (p := 7881299347898369) (s := 49) (by rw [show 2 ^ 49 = 562949953421312 from by norm_num]; reduce_mod_char))
  have h_619 : 619 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 619) (by norm_num) h_7881299347898369 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_7881299347898369 h_619 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_51 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 51)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_891712726219358209 : 891712726219358209 ∈ P := root_mem hP hdiv prime_891712726219358209 (by norm_num)
    (dvd_gfn_of_zmod (p := 891712726219358209) (s := 51) (by rw [show 2 ^ 51 = 2251799813685248 from by norm_num]; reduce_mod_char))
  have h_284892244798517 : 284892244798517 ∈ P := child_mem hP hdiv prime_284892244798517 (by norm_num) h_891712726219358209 (by norm_num)
  have h_2719 : 2719 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 2719) (by norm_num) h_284892244798517 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_891712726219358209 h_2719 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_54 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 54)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_180143985094819841 : 180143985094819841 ∈ P := root_mem hP hdiv prime_180143985094819841 (by norm_num)
    (dvd_gfn_of_zmod (p := 180143985094819841) (s := 54) (by rw [show 2 ^ 54 = 18014398509481984 from by norm_num]; reduce_mod_char))
  have h_103813001 : 103813001 ∈ P := child_mem hP hdiv prime_103813001 (by norm_num) h_180143985094819841 (by norm_num)
  have h_227 : 227 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 227) (by norm_num) h_103813001 (by norm_num)
  have h_19 : 19 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 19) (by norm_num) h_227 (by norm_num)
  have h_10007 : 10007 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 10007) (by norm_num) h_180143985094819841 (by norm_num)
  have h_139 : 139 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 139) (by norm_num) h_10007 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_139 h_19 (by norm_num) (by norm_num) (by norm_num)

theorem kill_scale_56 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 56)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_354523362666605445121 : 354523362666605445121 ∈ P := root_mem hP hdiv prime_354523362666605445121 (by norm_num)
    (dvd_gfn_of_zmod (p := 354523362666605445121) (s := 56) (by rw [show 2 ^ 56 = 72057594037927936 from by norm_num]; reduce_mod_char))
  have h_193 : 193 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 193) (by norm_num) h_354523362666605445121 (by norm_num)
  have h_97 : 97 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 97) (by norm_num) h_193 (by norm_num)
  exact no_sq_child hP hdiv (by norm_num : Nat.Prime 7) (by norm_num) h_97 (by norm_num)

theorem kill_scale_60 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 60)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_8785261865104173957121 : 8785261865104173957121 ∈ P := root_mem hP hdiv prime_8785261865104173957121 (by norm_num)
    (dvd_gfn_of_zmod (p := 8785261865104173957121) (s := 60) (by rw [show 2 ^ 60 = 1152921504606846976 from by norm_num]; reduce_mod_char))
  have h_124659617236203053 : 124659617236203053 ∈ P := child_mem hP hdiv prime_124659617236203053 (by norm_num) h_8785261865104173957121 (by norm_num)
  have h_449 : 449 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 449) (by norm_num) h_124659617236203053 (by norm_num)
  exact no_sq_child hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_449 (by norm_num)

theorem kill_scale_61 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 61)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have h_83010348331692982273 : 83010348331692982273 ∈ P := root_mem hP hdiv prime_83010348331692982273 (by norm_num)
    (dvd_gfn_of_zmod (p := 83010348331692982273) (s := 61) (by rw [show 2 ^ 61 = 2305843009213693952 from by norm_num]; reduce_mod_char))
  have h_16453 : 16453 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 16453) (by norm_num) h_83010348331692982273 (by norm_num)
  have h_19 : 19 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 19) (by norm_num) h_16453 (by norm_num)
  have h_1159646989 : 1159646989 ∈ P := child_mem hP hdiv prime_1159646989 (by norm_num) h_83010348331692982273 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_1159646989 h_19 (by norm_num) (by norm_num) (by norm_num)

theorem kill_gfn_prime_dvd_4 {s u v : ℕ} {P : Finset ℕ} (hs : 12 ≤ s) (hd : 4 ∣ s)
    (hgfn : Nat.Prime ((1 + 3 ^ (2 ^ s)) / 2))
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have hGlarge : 10 ^ 50 < (1 + 3 ^ (2 ^ s)) / 2 := gfn_large hs
  have hGP : (1 + 3 ^ (2 ^ s)) / 2 ∈ P := root_mem hP hdiv hgfn (by omega) ⟨2, by have := two_mul_gfn s; omega⟩
  have hdvd_61 : 61 ∣ (1 + 3 ^ (2 ^ s)) / 2 + 1 :=
    odd_dvd_gfn_add_one (by omega) hd (by norm_num : 15 ∣ 2 ^ 4 - 1) (by norm_num)
      (dvd_one_add_three_pow_of_zmod (p := 61) (m := 15) (by reduce_mod_char))
  have h_61 : 61 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 61) (by norm_num) hGP hdvd_61
  have hdvd_31 : 31 ∣ (1 + 3 ^ (2 ^ s)) / 2 + 1 :=
    odd_dvd_gfn_add_one (by omega) hd (by norm_num : 15 ∣ 2 ^ 4 - 1) (by norm_num)
      (dvd_one_add_three_pow_of_zmod (p := 31) (m := 15) (by reduce_mod_char))
  exact no_collide hP hdiv (by norm_num : Nat.Prime 31) (by norm_num) hGP h_61 hdvd_31 (by norm_num) (by omega)

theorem kill_gfn_prime_dvd_5 {s u v : ℕ} {P : Finset ℕ} (hs : 12 ≤ s) (hd : 5 ∣ s)
    (hgfn : Nat.Prime ((1 + 3 ^ (2 ^ s)) / 2))
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have hGlarge : 10 ^ 50 < (1 + 3 ^ (2 ^ s)) / 2 := gfn_large hs
  have hGP : (1 + 3 ^ (2 ^ s)) / 2 ∈ P := root_mem hP hdiv hgfn (by omega) ⟨2, by have := two_mul_gfn s; omega⟩
  have hdvd_22434744889 : 22434744889 ∣ (1 + 3 ^ (2 ^ s)) / 2 + 1 :=
    odd_dvd_gfn_add_one (by omega) hd (by norm_num : 31 ∣ 2 ^ 5 - 1) (by norm_num)
      (dvd_one_add_three_pow_of_zmod (p := 22434744889) (m := 31) (by reduce_mod_char))
  have h_22434744889 : 22434744889 ∈ P := child_mem hP hdiv prime_22434744889 (by norm_num) hGP hdvd_22434744889
  have h_2243474489 : 2243474489 ∈ P := child_mem hP hdiv prime_2243474489 (by norm_num) h_22434744889 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_22434744889 h_2243474489 (by norm_num) (by norm_num) (by norm_num)

theorem kill_gfn_prime_dvd_6 {s u v : ℕ} {P : Finset ℕ} (hs : 12 ≤ s) (hd : 6 ∣ s)
    (hgfn : Nat.Prime ((1 + 3 ^ (2 ^ s)) / 2))
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have hGlarge : 10 ^ 50 < (1 + 3 ^ (2 ^ s)) / 2 := gfn_large hs
  have hGP : (1 + 3 ^ (2 ^ s)) / 2 ∈ P := root_mem hP hdiv hgfn (by omega) ⟨2, by have := two_mul_gfn s; omega⟩
  have h49 : 7 * 7 ∣ (1 + 3 ^ (2 ^ s)) / 2 + 1 :=
    odd_dvd_gfn_add_one (by omega) hd (by norm_num : 21 ∣ 2 ^ 6 - 1) (by norm_num) (by norm_num)
  exact no_sq_child hP hdiv (by norm_num) (by norm_num) hGP h49

theorem kill_gfn_prime_dvd_7 {s u v : ℕ} {P : Finset ℕ} (hs : 12 ≤ s) (hd : 7 ∣ s)
    (hgfn : Nat.Prime ((1 + 3 ^ (2 ^ s)) / 2))
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have hGlarge : 10 ^ 50 < (1 + 3 ^ (2 ^ s)) / 2 := gfn_large hs
  have hGP : (1 + 3 ^ (2 ^ s)) / 2 ∈ P := root_mem hP hdiv hgfn (by omega) ⟨2, by have := two_mul_gfn s; omega⟩
  have hdvd_13030796206528578864006320088875125740738871 : 13030796206528578864006320088875125740738871 ∣ (1 + 3 ^ (2 ^ s)) / 2 + 1 :=
    odd_dvd_gfn_add_one (by omega) hd (by norm_num : 127 ∣ 2 ^ 7 - 1) (by norm_num)
      (dvd_one_add_three_pow_of_zmod (p := 13030796206528578864006320088875125740738871) (m := 127) (by reduce_mod_char))
  have h_13030796206528578864006320088875125740738871 : 13030796206528578864006320088875125740738871 ∈ P := child_mem hP hdiv prime_13030796206528578864006320088875125740738871 (by norm_num) hGP hdvd_13030796206528578864006320088875125740738871
  have hdvd_52147471 : 52147471 ∣ (1 + 3 ^ (2 ^ s)) / 2 + 1 :=
    odd_dvd_gfn_add_one (by omega) hd (by norm_num : 127 ∣ 2 ^ 7 - 1) (by norm_num)
      (dvd_one_add_three_pow_of_zmod (p := 52147471) (m := 127) (by reduce_mod_char))
  have h_52147471 : 52147471 ∈ P := child_mem hP hdiv prime_52147471 (by norm_num) hGP hdvd_52147471
  exact no_collide hP hdiv (by norm_num : Nat.Prime 13) (by norm_num) h_52147471 h_13030796206528578864006320088875125740738871 (by norm_num) (by norm_num) (by norm_num)

theorem kill_gfn_prime_dvd_9 {s u v : ℕ} {P : Finset ℕ} (hs : 12 ≤ s) (hd : 9 ∣ s)
    (hgfn : Nat.Prime ((1 + 3 ^ (2 ^ s)) / 2))
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have hGlarge : 10 ^ 50 < (1 + 3 ^ (2 ^ s)) / 2 := gfn_large hs
  have hGP : (1 + 3 ^ (2 ^ s)) / 2 ∈ P := root_mem hP hdiv hgfn (by omega) ⟨2, by have := two_mul_gfn s; omega⟩
  have hdvd_38488154120055537150068589763279 : 38488154120055537150068589763279 ∣ (1 + 3 ^ (2 ^ s)) / 2 + 1 :=
    odd_dvd_gfn_add_one (by omega) hd (by norm_num : 73 ∣ 2 ^ 9 - 1) (by norm_num)
      (dvd_one_add_three_pow_of_zmod (p := 38488154120055537150068589763279) (m := 73) (by reduce_mod_char))
  have h_38488154120055537150068589763279 : 38488154120055537150068589763279 ∈ P := child_mem hP hdiv prime_38488154120055537150068589763279 (by norm_num) hGP hdvd_38488154120055537150068589763279
  have hdvd_439 : 439 ∣ (1 + 3 ^ (2 ^ s)) / 2 + 1 :=
    odd_dvd_gfn_add_one (by omega) hd (by norm_num : 73 ∣ 2 ^ 9 - 1) (by norm_num)
      (dvd_one_add_three_pow_of_zmod (p := 439) (m := 73) (by reduce_mod_char))
  have h_439 : 439 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 439) (by norm_num) hGP hdvd_439
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_439 h_38488154120055537150068589763279 (by norm_num) (by norm_num) (by norm_num)

theorem kill_gfn_prime_dvd_11 {s u v : ℕ} {P : Finset ℕ} (hs : 12 ≤ s) (hd : 11 ∣ s)
    (hgfn : Nat.Prime ((1 + 3 ^ (2 ^ s)) / 2))
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have hGlarge : 10 ^ 50 < (1 + 3 ^ (2 ^ s)) / 2 := gfn_large hs
  have hGP : (1 + 3 ^ (2 ^ s)) / 2 ∈ P := root_mem hP hdiv hgfn (by omega) ⟨2, by have := two_mul_gfn s; omega⟩
  have hdvd_23535794707 : 23535794707 ∣ (1 + 3 ^ (2 ^ s)) / 2 + 1 :=
    odd_dvd_gfn_add_one (by omega) hd (by norm_num : 23 ∣ 2 ^ 11 - 1) (by norm_num)
      (dvd_one_add_three_pow_of_zmod (p := 23535794707) (m := 23) (by reduce_mod_char))
  have h_23535794707 : 23535794707 ∈ P := child_mem hP hdiv prime_23535794707 (by norm_num) hGP hdvd_23535794707
  have h_74480363 : 74480363 ∈ P := child_mem hP hdiv prime_74480363 (by norm_num) h_23535794707 (by norm_num)
  have h_98519 : 98519 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 98519) (by norm_num) h_74480363 (by norm_num)
  have h_79 : 79 ∈ P := child_mem hP hdiv (by norm_num : Nat.Prime 79) (by norm_num) h_23535794707 (by norm_num)
  exact no_collide hP hdiv (by norm_num : Nat.Prime 5) (by norm_num) h_79 h_98519 (by norm_num) (by norm_num) (by norm_num)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩
  refine ⟨max B1 B2, fun s u v P hs12 hskip3 hP hdiv => ?_⟩
  have hno_proth : s ∉ ({13, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54, 56, 60, 61} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact kill_scale_13 hP hdiv
    · exact kill_scale_26 hP hdiv
    · exact kill_scale_29 hP hdiv
    · exact kill_scale_31 hP hdiv
    · exact kill_scale_32 hP hdiv
    · exact kill_scale_34 hP hdiv
    · exact kill_scale_36 hP hdiv
    · exact kill_scale_38 hP hdiv
    · exact kill_scale_39 hP hdiv
    · exact kill_scale_44 hP hdiv
    · exact kill_scale_45 hP hdiv
    · exact kill_scale_49 hP hdiv
    · exact kill_scale_51 hP hdiv
    · exact kill_scale_54 hP hdiv
    · exact kill_scale_56 hP hdiv
    · exact kill_scale_60 hP hdiv
    · exact kill_scale_61 hP hdiv
  by_cases hgfn : Nat.Prime ((1 + 3 ^ (2 ^ s)) / 2)
  · have hno_dvd : ∀ d ∈ ({4, 5, 6, 7, 9, 11} : Finset ℕ), ¬ d ∣ s := by
      intro d hd hds
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact kill_gfn_prime_dvd_4 hs12 hds hgfn hP hdiv
      · exact kill_gfn_prime_dvd_5 hs12 hds hgfn hP hdiv
      · exact kill_gfn_prime_dvd_6 hs12 hds hgfn hP hdiv
      · exact kill_gfn_prime_dvd_7 hs12 hds hgfn hP hdiv
      · exact kill_gfn_prime_dvd_9 hs12 hds hgfn hP hdiv
      · exact kill_gfn_prime_dvd_11 hs12 hds hgfn hP hdiv
    have hs17 : 17 ≤ s := by
      by_contra hlt
      have hs_cases : s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 := by omega
      rcases hs_cases with rfl | rfl | rfl | rfl | rfl
      · exact hno_dvd 4 (by decide) (by norm_num)
      · exact hno_proth (by decide)
      · exact hno_dvd 7 (by decide) (by norm_num)
      · exact hskip3 (by decide)
      · exact hno_dvd 4 (by decide) (by norm_num)
    have hskip1 : s ∉ ({19, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54, 56, 60, 61} : Finset ℕ) := by
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm hskip3 hno_proth
      omega
    exact (hB1 s u v P hs17 hno_dvd hskip1 hgfn hP hdiv).trans (le_max_left _ _)
  · have hskip2 : s ∉ ({13, 15, 19, 21, 26, 29, 31, 32, 34, 36, 38, 39, 44, 45, 49, 51, 54, 56, 60, 61} : Finset ℕ) := by
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm hskip3 hno_proth
      omega
    have hsqf : Squarefree (1 + 3 ^ (2 ^ s)) := squarefree_gfn (by omega) hP hdiv
    have htwo := two_proth_roots hs12 hgfn hP hdiv
    exact (hB2 s u v P hs12 hskip2 hgfn hsqf htwo hP hdiv).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
