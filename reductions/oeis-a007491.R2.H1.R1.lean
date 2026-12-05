import OMAReductions.R_oeis_a007491_R2

/-!
# The first failed short prime interval

The first failure is a prime and starts a strictly longer gap than any earlier
consecutive prime gap with left endpoint at least 10000. The integer form of
Andrica's inequality on such records leaves just one even gap to exclude.
-/

-- Credit: @csjune
-- The integer Andrica formulation also appears in the reduction by @dogaozden.

namespace OMA.R_oeis_a007491_R2_H1_R1

/-- A finite prefix, including all nonsquare starting points. -/
def H1 : Prop := ∀ m : ℕ, 10000 ≤ m → m ≤ 1000000 →
  ∃ p : ℕ, m < p ∧ p ≤ m + 2 * m.sqrt ∧ p.Prime

/-- Integer Andrica inequality, restricted to new record gaps past the prefix. -/
def H2 : Prop := ∀ p q : ℕ, 1000000 < p →
  (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬r.Prime) →
  (∀ a b : ℕ, 10000 ≤ a → a < p →
    (a.Prime ∧ b.Prime ∧ a < b ∧ ∀ r : ℕ, a < r → r < b → ¬r.Prime) → b - a < q - p) →
  (q - p - 1) ^ 2 < 4 * p

/-- Exclude adjacent primes at successive offsets below successive squares. Only pairs
of nonsquare offsets can occur, by the factorization of a difference of squares. -/
def H3 : Prop := ∀ s h : ℕ, 0 < h → h < s →
  ¬IsSquare h → ¬IsSquare (h + 1) → 1000000 < s ^ 2 - h →
  let p := s ^ 2 - h
  let q := (s + 1) ^ 2 - (h + 1)
  ¬(p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬r.Prime)

/-- A prime strictly between `s²-s` and `s²` cannot lie a square distance below `s²`. -/
theorem offset_nonsquare {s h : ℕ} (hs : 2 < s) (hlt : h < s) (hp : (s ^ 2 - h).Prime) :
    ¬IsSquare h := by
  rintro ⟨k, rfl⟩
  have hks : k < s := lt_of_le_of_lt (Nat.le_mul_self k) hlt
  have hne : s - k ≠ 1 := by
    intro he
    have hk : 2 ≤ k := by omega
    have hm := Nat.mul_le_mul_right k hk
    omega
  rw [← sq, Nat.sq_sub_sq] at hp
  exact Nat.not_prime_mul (by omega) hne hp

/-- The gap must be exactly `2 * (sqrt p + 1)` and its endpoints have the stated offsets. -/
theorem boundary_offsets {p q : ℕ}
    (hpair : p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬r.Prime)
    (hp : 2 < p)
    (hwide : p + 2 * p.sqrt < q) (hand : (q - p - 1) ^ 2 < 4 * p) :
    ∃ s h : ℕ, 0 < h ∧ h < s ∧ p = s ^ 2 - h ∧ q = (s + 1) ^ 2 - (h + 1) := by
  obtain ⟨pp, qp, hpq, _⟩ := hpair
  obtain ⟨i, hi⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := qp.odd_of_ne_two (by omega)
  let r := p.sqrt
  have htop : p < (r + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hgap : q = p + 2 * (r + 1) := by
    change p + 2 * r < q at hwide
    by_contra hne
    have hlong : 2 * (r + 1) ≤ q - p - 1 := by omega
    have hsquare := Nat.pow_le_pow_left hlong 2
    nlinarith only [hsquare, htop, hand]
  have hpred : q - p - 1 = 2 * r + 1 := by omega
  rw [hpred] at hand
  let h := (r + 1) ^ 2 - p
  have hpos : 0 < h := Nat.sub_pos_of_lt htop
  have hsum : h + p = (r + 1) ^ 2 := Nat.sub_add_cancel htop.le
  have hbound : h < r + 1 := by nlinarith only [hand, hsum]
  have hright : (r + 1 + 1) ^ 2 = q + (h + 1) := by nlinarith only [hsum, hgap]
  exact ⟨r + 1, h, hpos, hbound, by omega, by omega⟩

/-- Any failure produces an ordered pair of consecutive primes at a strict record gap. -/
theorem first_record (hfin : H1) {m : ℕ} (hm : 10000 ≤ m) (hf : ¬(∃ t : ℕ, m < t ∧ t ≤ m + 2 * m.sqrt ∧ t.Prime)) :
    ∃ p q : ℕ, 1000000 < p ∧
      (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬r.Prime) ∧
      (∀ a b : ℕ, 10000 ≤ a → a < p →
    (a.Prime ∧ b.Prime ∧ a < b ∧ ∀ r : ℕ, a < r → r < b → ¬r.Prime) → b - a < q - p) ∧ p + 2 * p.sqrt < q := by
  classical
  let F := fun n : ℕ => 10000 ≤ n ∧ ¬(∃ t : ℕ, n < t ∧ t ≤ n + 2 * n.sqrt ∧ t.Prime)
  have hex : ∃ n, F n := ⟨m, hm, hf⟩
  let p := Nat.find hex
  have hp : F p := Nat.find_spec hex
  obtain ⟨hstart, hfail⟩ := hp
  have earlier (a : ℕ) (ha : 10000 ≤ a) (hlt : a < p) :
      ∃ t : ℕ, a < t ∧ t ≤ a + 2 * a.sqrt ∧ t.Prime := by
    by_contra hb
    exact Nat.find_min hex hlt ⟨ha, hb⟩
  have hpast : 1000000 < p := by
    by_contra! hle
    exact hfail (hfin p hstart hle)
  have prime_p : p.Prime := by
    obtain ⟨t, hlt, hle, ht⟩ := earlier (p - 1) (by omega) (by omega)
    by_cases he : t = p
    · exact he ▸ ht
    · have hs := Nat.sqrt_le_sqrt (Nat.sub_le p 1)
      exact False.elim (hfail ⟨t, by omega, by omega, ht⟩)
  have hnext : ∃ q, p < q ∧ q.Prime := Nat.exists_infinite_primes (p + 1)
  let q := Nat.find hnext
  obtain ⟨hpq, prime_q⟩ := Nat.find_spec hnext
  have adjacent : (p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬r.Prime) :=
    ⟨prime_p, prime_q, hpq, fun r hr hrq hprime => Nat.find_min hnext hrq ⟨hr, hprime⟩⟩
  have wide : p + 2 * p.sqrt < q := by
    by_contra! hle
    exact hfail ⟨q, hpq, hle, prime_q⟩
  refine ⟨p, q, hpast, adjacent, ?_, wide⟩
  intro a b ha hap hab
  obtain ⟨t, hat, ht, prime_t⟩ := earlier a ha hap
  have hbt : b ≤ t := by
    by_contra! htb
    exact hab.2.2.2 t hat htb prime_t
  have hs := Nat.sqrt_le_sqrt hap.le
  omega

/-- Conversely, the original window forces both proposed bounds, even without a record
assumption. Thus excluding the two gap obstructions introduces no stronger conjecture. -/
theorem necessary (hw : OMA.R_oeis_a007491_R2.H1) : H1 ∧ H2 ∧ H3 := by
  have close {p q : ℕ} (hp : 10000 ≤ p)
      (hpair : p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬r.Prime) :
      q ≤ p + 2 * p.sqrt := by
    obtain ⟨r, hr, hle, hprime⟩ := hw p hp
    by_contra! hwide
    exact hpair.2.2.2 r hr (by omega) hprime
  refine ⟨fun m hm _ => hw m hm, ?_, ?_⟩
  · intro p q hp hpair _
    have hle := close (by omega) hpair
    have hpq := hpair.2.2.1
    have hlt : q - p - 1 < 2 * p.sqrt := by omega
    have hs := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    nlinarith only [hs, Nat.sqrt_le' p]
  · intro s h hh hhs _ _ hp
    dsimp only
    intro hpair
    have hs2 : s ≤ s ^ 2 := by simpa [sq] using Nat.le_mul_self s
    have hsub : s ^ 2 - h + h = s ^ 2 := Nat.sub_add_cancel (by omega)
    have hnext : (s + 1) ^ 2 = s ^ 2 - h + 2 * s + (h + 1) := by nlinarith only [hsub]
    have hs : (s ^ 2 - h).sqrt < s := Nat.sqrt_lt'.2 (by omega)
    have hle := close (p := s ^ 2 - h) (q := (s + 1) ^ 2 - (h + 1)) (by omega) hpair
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007491_R2.H1 := by
  intro hfin hand hoff m hm
  by_contra hf
  obtain ⟨p, q, hp, hpair, hrecord, hwide⟩ := first_record hfin hm hf
  obtain ⟨s, h, hpos, hlt, he₁, he₂⟩ :=
    boundary_offsets hpair (by omega) hwide (hand p q hp hpair hrecord)
  subst p q
  have hs : 2 < s := by
    by_contra! hle
    have hsq := Nat.pow_le_pow_left hle 2
    omega
  exact hoff s h hpos hlt (offset_nonsquare hs hlt hpair.1)
    (offset_nonsquare (s := s + 1) (by omega) (by omega) hpair.2.1) hp hpair

end OMA.R_oeis_a007491_R2_H1_R1
