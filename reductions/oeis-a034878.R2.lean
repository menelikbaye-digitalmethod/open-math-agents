import OMAStatements.S_oeis_a034878

namespace OMA.R_oeis_a034878_R2

open OMA.S_oeis_a034878

/-- Classify a product of two consecutive composite integers which is a
Jordan–Pólya number. The local obstruction at eight is built into the range. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ¬ k.Prime → ¬ (k - 1).Prime →
    8 ∣ k * (k - 1) → IsJordanPolya (k * (k - 1)) → IsJordanPolya k

/-- Classify longer products ending at k. The interval has no primes,
and its length is strictly less than half its right endpoint. -/
def H2 : Prop :=
  ∀ k d : ℕ, 11 ≤ k → 3 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬ q.Prime) →
    IsJordanPolya (k.descFactorial d) → IsJordanPolya k

-- The construction and the extraction of a prime divisor follow reduction R1.

theorem jp_in_sequence {k : ℕ} (hk : 1 ≤ k) (hk₂ : k ≠ 2)
    (hjp : IsJordanPolya k) : InA034878 k := by
  by_cases hk₁ : k = 1
  · subst k
    exact ⟨[], by simp, by decide⟩
  have hk₃ : 3 ≤ k := by omega
  obtain ⟨l, hl⟩ := hjp
  refine ⟨(k - 1) :: l, ?_, ?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have hd : m.factorial ∣ k := by
        rw [← hl]
        exact List.dvd_prod (List.mem_map.mpr ⟨m, hm, rfl⟩)
      have hle := Nat.le_of_dvd (by omega : 0 < k) hd
      by_contra! hkm
      exact (not_lt_of_ge (Nat.le_trans (Nat.factorial_le hkm) hle))
        (Nat.lt_factorial_self hk₃)
  · simp only [List.map_cons, List.prod_cons, hl]
    rw [Nat.mul_comm, Nat.mul_factorial_pred (by omega : k ≠ 0)]

private theorem split_at_prime {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hd : p ∣ (l.map Nat.factorial).prod) :
    ∃ m ∈ l, p ≤ m ∧ ∃ rest : List ℕ,
      (l.map Nat.factorial).prod = m.factorial * (rest.map Nat.factorial).prod := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with ha | ht
    · exact ⟨a, by simp, hp.dvd_factorial.mp ha, l, rfl⟩
    · obtain ⟨m, hm, hpm, rest, hrest⟩ := ih ht
      refine ⟨m, List.mem_cons_of_mem _ hm, hpm, a :: rest, ?_⟩
      simp only [List.map_cons, List.prod_cons]
      rw [hrest, Nat.mul_left_comm a.factorial]

private theorem prime_excluded {p : ℕ} (hp : p.Prime) : ¬ InA034878 p := by
  rintro ⟨l, hl, hprod⟩
  have hd : p ∣ (l.map Nat.factorial).prod := by
    rw [hprod]
    exact Nat.dvd_factorial hp.pos le_rfl
  obtain ⟨m, hm, hpm, _⟩ := split_at_prime hp l hd
  exact (not_lt_of_ge hpm) (hl m hm)

/-- Cancel a factorial containing the largest prime at most k. Bertrand's
postulate bounds the length of the remaining product of consecutive integers. -/
private lemma extract_interval {k : ℕ} (hk : 2 ≤ k) (hs : InA034878 k) :
    ∃ d : ℕ, 0 < d ∧ 2 * d < k ∧
      (∀ q : ℕ, k - d < q → q ≤ k → ¬ q.Prime) ∧
      IsJordanPolya (k.descFactorial d) := by
  obtain ⟨b, hb, hbhalf, hbupper⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have hbk : b ≤ k := by omega
  let p := Nat.findGreatest Nat.Prime k
  have hp : p.Prime := Nat.findGreatest_spec hbk hb
  have hbp : b ≤ p := Nat.le_findGreatest hbk hb
  obtain ⟨l, hlt, hprod⟩ := hs
  have hd : p ∣ (l.map Nat.factorial).prod := by
    rw [hprod]
    exact Nat.dvd_factorial hp.pos (Nat.findGreatest_le k)
  obtain ⟨m, hm, hpm, rest, hrest⟩ := split_at_prime hp l hd
  have hmk := hlt m hm
  have hsub : k - (k - m) = m := by omega
  refine ⟨k - m, by omega, by omega, ?_, rest, ?_⟩
  · intro q hq hqk hprime
    have hqp : q ≤ p := Nat.le_findGreatest hqk hprime
    omega
  · have hfac := Nat.factorial_mul_descFactorial (show k - m ≤ k by omega)
    rw [hsub] at hfac
    rw [hprod, ← hfac] at hrest
    exact (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) hrest).symm

/-- Without a factor of eight, only 2! and 3! can contribute, and at
most two such nonunit factors can occur. -/
private lemma factorial_product_mod_eight (l : List ℕ) :
    8 ∣ (l.map Nat.factorial).prod ∨
    (l.map Nat.factorial).prod ∈ [1, 2, 4, 6, 12, 36] := by
  induction l with
  | nil => exact Or.inr (by decide)
  | cons m l ih =>
    simp only [List.map_cons, List.prod_cons]
    by_cases hm : 4 ≤ m
    · exact Or.inl (dvd_mul_of_dvd_left
        ((show 8 ∣ (4 : ℕ).factorial by decide).trans (Nat.factorial_dvd_factorial hm)) _)
    rcases ih with hd | ht
    · exact Or.inl (dvd_mul_of_dvd_right hd _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h | h | h | h <;> rw [h] <;> interval_cases m <;> decide

private lemma classify_large (hpair : H1) (hlong : H2) {k : ℕ} (hk : 11 ≤ k)
    (hs : InA034878 k) : IsJordanPolya k := by
  obtain ⟨d, hd, hshort, hgap, hjp⟩ := extract_interval (by omega) hs
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | hthree
  · simpa [Nat.descFactorial] using hjp
  · have hpairjp : IsJordanPolya (k * (k - 1)) := by
      simpa [Nat.descFactorial, Nat.mul_comm] using hjp
    apply hpair k hk (hgap k (by omega) le_rfl) (hgap (k - 1) (by omega) (by omega)) _ hpairjp
    obtain ⟨l, hl⟩ := hpairjp
    have hsmall := factorial_product_mod_eight l
    rw [hl] at hsmall
    rcases hsmall with hdiv | hmem
    · exact hdiv
    · have hbound := Nat.mul_le_mul hk (show 10 ≤ k - 1 by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
  · exact hlong k d hk hthree hshort hgap hjp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a034878.main := by
  intro hpair hlong k hk
  constructor
  · intro hs
    by_cases hkbig : 11 ≤ k
    · exact Or.inl ⟨classify_large hpair hlong hkbig hs, by omega⟩
    have hnp : ¬ k.Prime := fun hp => prime_excluded hp hs
    interval_cases k <;> first
      | exact (hnp (by decide)).elim
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact Or.inl ⟨⟨[], by decide⟩, by decide⟩
      | exact Or.inl ⟨⟨[2, 2], by decide⟩, by decide⟩
      | exact Or.inl ⟨⟨[3], by decide⟩, by decide⟩
      | exact Or.inl ⟨⟨[2, 2, 2], by decide⟩, by decide⟩
  · rintro (⟨hjp, htwo⟩ | rfl | rfl)
    · exact jp_in_sequence hk htwo hjp
    · exact ⟨[7, 3, 3, 2], by decide, by decide⟩
    · exact ⟨[7, 6], by decide, by decide⟩

end OMA.R_oeis_a034878_R2
