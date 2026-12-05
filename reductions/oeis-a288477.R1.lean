import OMAStatements.S_oeis_a288477
import Mathlib

/-!
Reduction oeis-a288477.R1 of A288477.

Proved here: `M = 247371098958` is Good, by a covering set. Put
`L = 3 · 5 · 7 · 13 · 17 · 97 · 241 · 257 · 673`, which divides `2^48 - 1`, so
`M + 2^k ± 1 ≡ M + 2^(k % 48) ± 1 (mod L)`. For each `r < 48` one of these nine primes divides
`M + 2^r + 1` and one divides `M + 2^r - 1` (one kernel computation). Both numbers exceed
`673`, so they are composite.

Left open: minimality, that no even `m < M` is Good, split by `m mod 4` as H1 and H2.
-/

namespace OMA.R_oeis_a288477_R1

open OMA.S_oeis_a288477

/-- No `m < 247371098958` with `m ≡ 0 (mod 4)` is Good. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 4 = 0 → m < 247371098958 → ¬ Good m

/-- No `m < 247371098958` with `m ≡ 2 (mod 4)` is Good. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 4 = 2 → m < 247371098958 → ¬ Good m

/-- For each `r < 48` a prime `q ∣ L` divides `M + 2^r + 1`, and one divides `M + 2^r - 1`. -/
theorem cover : (List.range 48).all
    (fun r => ([3, 5, 7, 13, 17, 97, 241, 257, 673] : List ℕ).any (fun q =>
        (247371098958 + 2 ^ r + 1) % q == 0 && 93824992236885 % q == 0 && decide (1 < q) &&
          decide (q < 247371098957)) &&
      ([3, 5, 7, 13, 17, 97, 241, 257, 673] : List ℕ).any (fun q =>
        (247371098957 + 2 ^ r) % q == 0 && 93824992236885 % q == 0 && decide (1 < q) &&
          decide (q < 247371098957))) = true := by
  decide +kernel

lemma pow_mod_L (m : ℕ) : 2 ^ m ≡ 2 ^ (m % 48) [MOD 93824992236885] := by
  have h1 : 2 ^ 48 ≡ 1 [MOD 93824992236885] := by decide
  have h := (h1.pow (m / 48)).mul_right (2 ^ (m % 48))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

/-- If a prime `q < c` of the list divides `c + 2^(k % 48)` mod `L`, then `c + 2^k` is
composite. -/
lemma comp_of (c k q : ℕ) (hcq : (c + 2 ^ (k % 48)) % q = 0) (hLq : 93824992236885 % q = 0)
    (hq1 : 1 < q) (hq2 : q < c) : Composite (c + 2 ^ k) := by
  have hX : c + 2 ^ k ≡ c + 2 ^ (k % 48) [MOD 93824992236885] := (pow_mod_L k).add_left _
  have hXq := hX.of_dvd (Nat.dvd_of_mod_eq_zero hLq)
  have hdvd : q ∣ c + 2 ^ k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [hXq]
    exact hcq
  have hpos : 0 < 2 ^ k := by positivity
  refine ⟨by omega, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd q hdvd with h | h <;> omega

theorem good : Good 247371098958 := by
  refine ⟨⟨123685549479, by norm_num⟩, fun k _ => ?_⟩
  have hr : k % 48 < 48 := Nat.mod_lt _ (by norm_num)
  have hc := List.all_eq_true.mp cover (k % 48) (List.mem_range.mpr hr)
  rw [Bool.and_eq_true] at hc
  obtain ⟨ha, hb⟩ := hc
  obtain ⟨q, -, hq⟩ := List.any_eq_true.mp ha
  obtain ⟨q', -, hq'⟩ := List.any_eq_true.mp hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq hq'
  obtain ⟨⟨⟨hcq, hLq⟩, hq1⟩, hq2⟩ := hq
  obtain ⟨⟨⟨hcq', hLq'⟩, hq1'⟩, hq2'⟩ := hq'
  constructor
  · have e : ∀ x, 247371098958 + x + 1 = 247371098959 + x := fun x => by omega
    rw [e]
    rw [e] at hcq
    exact comp_of _ _ q hcq hLq hq1 (by omega)
  · have hpos : 0 < 2 ^ k := by positivity
    have e : 247371098958 + 2 ^ k - 1 = 247371098957 + 2 ^ k := by omega
    rw [e]
    exact comp_of _ _ q' hcq' hLq' hq1' hq2'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288477.main := by
  intro h1 h2
  refine ⟨good, ?_⟩
  rintro m hm
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨j, hj⟩ := hm.1
  rcases (show m % 4 = 0 ∨ m % 4 = 2 by omega) with h | h
  · exact h1 m h hlt hm
  · exact h2 m h hlt hm

end OMA.R_oeis_a288477_R1
