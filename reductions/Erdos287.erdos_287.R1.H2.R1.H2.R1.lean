import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1

/-!
The occupied layer: the full set is S = R ∪ {q, 3q} with reciprocal sum 1.

A prime p > 3 in S whose triple 3p exceeds every element of S has only p and 2p as
multiples in S. Their reciprocals sum to 2/(2p) or 3/(2p), and the other denominators
are prime to p, so the total cannot be 1. Hence every prime p > 3 in R lies below a
third of some element of S.

The cases then split on the largest denominator. If R stays below 3q, then max S = 3q
and every prime p > 3 in R is below q. Otherwise some d ∈ R exceeds 3q, and every
prime p > 3 in R has 3p ≤ d for some d ∈ R.
-/

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1

open Finset

private theorem prime_obstruction {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (S : Finset ℕ)
    (hmem : p ∈ S) (hb : ∀ d ∈ S, 0 < d ∧ d < 3*p)
    (hsum : ∑ d ∈ S, 1/(d:ℝ) = 1) : False := by
  let B := (S.erase p).erase (2*p)
  have hBS : ∀ d ∈ B, d ∈ S := fun d hd => mem_of_mem_erase (mem_of_mem_erase hd)
  have hBpos : ∀ d ∈ B, 0 < d := fun d hd => (hb d (hBS d hd)).1
  have hBnd : ∀ d ∈ B, ¬ p ∣ d := by
    intro d hd hpd
    obtain ⟨i, rfl⟩ := hpd
    have hbd := hb _ (hBS _ hd)
    have hi : i = 1 ∨ i = 2 := by
      rcases Nat.lt_or_ge i 3 with h | h
      · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with h0 | h0 | h0
        · simp [h0] at hbd
        · exact Or.inl h0
        · exact Or.inr h0
      · have := Nat.mul_le_mul_left p h
        omega
    rcases hi with rfl | rfl
    · exact (mem_erase.mp (mem_of_mem_erase hd)).1 (by ring)
    · exact (mem_erase.mp hd).1 (by ring)
  have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- c/(2p) is the contribution of the multiples p and possibly 2p
  obtain ⟨c, hc, hsplit⟩ : ∃ c : ℕ, (c = 2 ∨ c = 3) ∧
      (c:ℝ)/(2*(p:ℝ)) + ∑ d ∈ B, 1/(d:ℝ) = 1 := by
    have h1 := add_sum_erase S (fun d : ℕ => 1/(d:ℝ)) hmem
    rw [hsum] at h1
    by_cases h2 : 2*p ∈ S
    · refine ⟨3, Or.inr rfl, ?_⟩
      have h2' : 2*p ∈ S.erase p := mem_erase.mpr ⟨by omega, h2⟩
      have h3 : 1/((2*p:ℕ):ℝ) + ∑ d ∈ B, 1/(d:ℝ) = ∑ d ∈ S.erase p, 1/(d:ℝ) :=
        add_sum_erase (S.erase p) (fun d : ℕ => 1/(d:ℝ)) h2'
      have e3 : ((3:ℕ):ℝ)/(2*(p:ℝ)) = 1/(p:ℝ) + 1/((2*p:ℕ):ℝ) := by
        push_cast
        field_simp
        try ring
      rw [e3]
      linarith
    · refine ⟨2, Or.inl rfl, ?_⟩
      have hB : B = S.erase p := erase_eq_of_notMem (fun h => h2 (mem_of_mem_erase h))
      have e2 : ((2:ℕ):ℝ)/(2*(p:ℝ)) = 1/(p:ℝ) := by
        push_cast
        field_simp
        try ring
      rw [e2, hB]
      exact h1
  let L := ∏ d ∈ B, d
  have hLp : ¬ p ∣ L := by
    rw [Prime.dvd_finsetProd_iff hp.prime]
    rintro ⟨d, hd, hpd⟩
    exact hBnd d hd hpd
  have hdvd : ∀ d ∈ B, d ∣ L := fun d hd => dvd_prod_of_mem _ hd
  have hclear : c*L + 2*p*(∑ d ∈ B, L/d) = 2*p*L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have hs : (∑ d ∈ B, ((L/d : ℕ):ℝ)) = (L:ℝ) * ∑ d ∈ B, 1/(d:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      rw [Nat.cast_div (hdvd d hd) (by exact_mod_cast (hBpos d hd).ne')]
      ring
    rw [hs]
    have he : ∑ d ∈ B, 1/(d:ℝ) = 1 - (c:ℝ)/(2*(p:ℝ)) := by linarith
    rw [he]
    field_simp
    ring
  have h1 : p ∣ c*L + 2*p*(∑ d ∈ B, L/d) := by
    rw [hclear]
    exact ⟨2*L, by ring⟩
  have h2 : p ∣ 2*p*(∑ d ∈ B, L/d) := ⟨2*(∑ d ∈ B, L/d), by ring⟩
  have h3 : p ∣ c*L := (Nat.dvd_add_left h2).mp h1
  rcases hp.dvd_mul.mp h3 with h | h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · exact hLp h

/-- R stays below 3q, so max S = 3q and every prime p > 3 in R is below q. -/
def H1 : Prop :=
  ∀ e : ℕ, 0 < e → let q := 2^e
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 3*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R →
    (∀ p ∈ R, p.Prime → 3 < p → p < q) →
    let T := insert q (insert (3*q) R)
    (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x+1 ∈ T) →
    ∑ d ∈ R, 1/(d:ℝ) ≠ 1 - 4/(3*(q:ℝ))

/-- R reaches above 3q, and every prime p > 3 in R has 3p ≤ d for some d ∈ R. -/
def H2 : Prop :=
  ∀ e : ℕ, 0 < e → let q := 2^e
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R →
    (∃ d ∈ R, 3*q < d) →
    (∀ p ∈ R, p.Prime → 3 < p → ∃ d ∈ R, 3*p ≤ d) →
    let T := insert q (insert (3*q) R)
    (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x+1 ∈ T) →
    ∑ d ∈ R, 1/(d:ℝ) ≠ 1 - 4/(3*(q:ℝ))

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1.H2 := by
  intro h1 h2 e he
  dsimp only
  intro R hb hm hp hgap hsum
  have hq2 : 2 ≤ 2^e := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^e := Nat.pow_le_pow_right (by norm_num) he
  have hqR : 2^e ∉ R := fun h => (hb _ h).2.2 (dvd_refl _)
  have h3qR : 3*2^e ∉ R := fun h => (hb _ h).2.2 (dvd_mul_left _ 3)
  have hT : ∑ d ∈ insert (2^e) (insert (3*2^e) R), 1/(d:ℝ) = 1 := by
    rw [sum_insert (by simp only [mem_insert, not_or]; exact ⟨by omega, hqR⟩),
      sum_insert h3qR, hsum]
    have hq0 : ((2:ℝ)^e) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hprime : ∀ p ∈ R, p.Prime → 3 < p →
      ∃ d ∈ insert (2^e) (insert (3*2^e) R), 3*p ≤ d := by
    intro p hpR hpp hp3
    by_contra! hlt
    refine prime_obstruction hpp hp3 _ (mem_insert_of_mem (mem_insert_of_mem hpR)) ?_ hT
    intro d hd
    refine ⟨?_, hlt d hd⟩
    rcases mem_insert.mp hd with rfl | hd
    · omega
    rcases mem_insert.mp hd with rfl | hd
    · omega
    · have := (hb d hd).1
      omega
  by_cases hbig : ∃ d ∈ R, 3*2^e < d
  · refine h2 e he R hb hm hp hbig ?_ hgap hsum
    intro p hpR hpp hp3
    obtain ⟨d, hdT, hpd⟩ := hprime p hpR hpp hp3
    obtain ⟨d0, hd0, hd0b⟩ := hbig
    rcases mem_insert.mp hdT with rfl | hdT
    · exact ⟨d0, hd0, by omega⟩
    rcases mem_insert.mp hdT with rfl | hdT
    · exact ⟨d0, hd0, by omega⟩
    · exact ⟨d, hdT, hpd⟩
  · simp only [not_exists, not_and, not_lt] at hbig
    have hlt : ∀ d ∈ R, d < 3*2^e := fun d hd =>
      lt_of_le_of_ne (hbig d hd) (fun h => h3qR (h ▸ hd))
    refine h1 e he R (fun d hd => ⟨(hb d hd).1, hlt d hd, (hb d hd).2.2⟩) hm hp ?_ hgap hsum
    intro p hpR hpp hp3
    obtain ⟨d, hdT, hpd⟩ := hprime p hpR hpp hp3
    have hdle : d ≤ 3*2^e := by
      rcases mem_insert.mp hdT with rfl | hdT
      · omega
      rcases mem_insert.mp hdT with rfl | hdT
      · omega
      · exact (hlt d hdT).le
    have hne : p ≠ 2^e := fun h => hqR (h ▸ hpR)
    omega

end OMA.R_Erdos287_erdos_287_R1_H2_R1_H2_R1
