import OMAStatements.S_oeis_a111677

-- Reduction oeis-a111677.R2
-- Credit: @alex036
-- The earlier reduction oeis-a111677.R1 isolates the forbidden residue class.
-- Here divisibility by 5 settles that case for every suffix length.

namespace OMA.R_oeis_a111677_R2
open OMA.S_oeis_a111677

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- For suffixes of at most three digits, it suffices to try prefixes 1 through 17. -/
private theorem small_prefix (r : ℕ) (h₃ : 3 ≤ r) (hmax : r < 1000) (hc : r.Coprime 10) :
    ∃ k : ℕ, 1 ≤ k ∧ k < r ∧ (concat k r).Prime := by
  let check (r k : ℕ) :=
    let t := concat k r
    decide (1 ≤ k ∧ k < r ∧ 2 ≤ t ∧ t < 135 ^ 2 ∧
      (t = 13 ∨ t = 17 ∨ t = 19 ∨ t.Coprime (Nat.factorial 135)))
  have tab : Nat.allLTTR 1000 (fun r _ => decide (r < 3 ∨ ¬ r.Coprime 10) ||
      Nat.anyLTTR 18 (fun k _ => check r k)) = true := by decide +kernel
  have row := Nat.allLTTR_eq_true.mp tab r hmax
  simp only [Bool.or_eq_true, decide_eq_true_eq] at row
  obtain hn | good := row
  · exact (hn.elim (by omega) (fun h => h hc)).elim
  obtain ⟨k, _, hk⟩ := Nat.anyLTTR_eq_true.mp good
  obtain ⟨hk₁, hkr, hp₂, hsize, ht⟩ := of_decide_eq_true hk
  refine ⟨k, hk₁, hkr, ?_⟩
  rcases ht with h | h | h | h
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  apply Nat.prime_def_le_sqrt.mpr ⟨hp₂, ?_⟩
  intro j hj hs hd
  have hlt := Nat.sqrt_lt'.mpr hsize
  have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < j) (by omega : j ≤ 135))
  rw [show (concat k r).gcd (Nat.factorial 135) = 1 from h] at hdiv
  have := Nat.dvd_one.mp hdiv
  omega

private theorem prefix_of_prime (q r p : ℕ) (hrq : r < q) (hq : q ≤ 10 * r)
    (hp : p.Prime) (hmod : p % q = r) (hrp : p ≠ r) (hbound : 10 * p < q * q) :
    ∃ k : ℕ, 1 ≤ k ∧ k < r ∧ (k * q + r).Prime := by
  have hpos : 0 < q := by omega
  have hdiv : p % q + q * (p / q) = p := Nat.mod_add_div p q
  rw [hmod] at hdiv
  have hpq : q ≤ p := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at hmod
    exact hrp hmod
  have hpr : p < r * q := by
    have hmul := Nat.mul_le_mul_right q hq
    nlinarith
  refine ⟨p / q, (Nat.le_div_iff_mul_le hpos).2 (by simpa), (Nat.div_lt_iff_lt_mul hpos).2 hpr, ?_⟩
  rwa [Nat.mul_comm, Nat.add_comm, hdiv]

private theorem suffix_coprime {n : ℕ} (hn : 2 ≤ n) (hbad : n % 5 ≠ 3) :
    (2 * n - 1).Coprime 10 := by
  change (2 * n - 1).Coprime (2 * 5)
  rw [Nat.coprime_mul_iff_right]
  constructor
  · exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  · exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by omega)).symm

private theorem zero_of_forbidden {n : ℕ} (hn : 2 ≤ n) (hn₅ : n % 5 = 3) : a n = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hk, hp⟩ := Finset.mem_filter.mp hk
  have h₁ := (Finset.mem_Ico.mp hk).1
  have hm : 2 * n - 1 ≠ 0 := by omega
  have hd : 0 < (Nat.digits 10 (2 * n - 1)).length := by
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hm)
  have hdvd : 5 ∣ 10 ^ (Nat.digits 10 (2 * n - 1)).length := by
    exact dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (by omega))
  have hm₅ : 5 ∣ 2 * n - 1 := by omega
  have h₅ : 5 ∣ concat k (2 * n - 1) := dvd_add (dvd_mul_of_dvd_right hdvd _) hm₅
  rcases (Nat.dvd_prime hp).mp h₅ with h | h
  · omega
  · have hten := Nat.le_of_dvd (by positivity : 0 < 10 ^ (Nat.digits 10 (2 * n - 1)).length) hdvd
    change 5 = k * 10 ^ (Nat.digits 10 (2 * n - 1)).length + (2 * n - 1) at h
    have hkq := Nat.mul_le_mul_right (10 ^ (Nat.digits 10 (2 * n - 1)).length) h₁
    simp only [Nat.one_mul] at hkq
    omega

/-- A nonprime reduced decimal residue has a prime representative below q²/10. -/
def H1 : Prop :=
  ∀ d r : ℕ, let q := 10 ^ d
    1000 < q → r < q → q ≤ 10 * r → r.Coprime 10 → ¬ r.Prime →
    ∃ p : ℕ, p.Prime ∧ p % q = r ∧ 10 * p < q * q

/-- A prime decimal residue has two distinct prime representatives below q²/10. -/
def H2 : Prop :=
  ∀ d r : ℕ, let q := 10 ^ d
    1000 < q → r < q → q ≤ 10 * r → r.Coprime 10 → r.Prime →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧
      p₁ % q = r ∧ p₂ % q = r ∧ 10 * p₂ < q * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111677.main := by
  intro h₁ h₂ n hn
  refine ⟨?_, zero_of_forbidden hn⟩
  intro hzero
  by_contra hbad
  let r := 2 * n - 1
  let d := (Nat.digits 10 r).length
  let q : ℕ := 10 ^ d
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hcop : r.Coprime 10 := suffix_coprime hn hbad
  suffices hw : ∃ k : ℕ, 1 ≤ k ∧ k < r ∧ (concat k r).Prime by
    obtain ⟨k, hk, hkr, hp⟩ := hw
    have hm : k ∈ (Finset.Ico 1 r).filter (fun j => (concat j r).Prime) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk, hkr⟩, hp⟩
    exact (Finset.card_pos.mpr ⟨k, hm⟩).ne' hzero
  by_cases hsmall : r < 1000
  · exact small_prefix r hr hsmall hcop
  have hrq : r < q := Nat.lt_base_pow_length_digits (by decide)
  have hq : q ≤ 10 * r := Nat.base_pow_length_digits_le 10 r (by decide) (by omega)
  have hlarge : 1000 < q := by omega
  by_cases hp : r.Prime
  · obtain ⟨p₁, p₂, _, h₂p, hlt, hmod₁, hmod₂, hb⟩ := h₂ d r hlarge hrq hq hcop hp
    have hle : r ≤ p₁ := hmod₁ ▸ Nat.mod_le p₁ q
    exact prefix_of_prime q r p₂ hrq hq h₂p hmod₂ (by omega) hb
  · obtain ⟨p, hpp, hmod, hb⟩ := h₁ d r hlarge hrq hq hcop hp
    exact prefix_of_prime q r p hrq hq hpp hmod (fun h => hp (h ▸ hpp)) hb

end OMA.R_oeis_a111677_R2
