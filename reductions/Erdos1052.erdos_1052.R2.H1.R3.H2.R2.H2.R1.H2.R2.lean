import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1
import Mathlib

/-!
# Erdős 1052: the `E`-supply of an omitted repeated prime is capped by its exponent
(`R2.H1.R3.H2.R2.H2.R1.H2`)

The step bounds `Σ_{r ∈ R \ U} Σ_{q ∈ E} v_r(q + 1)`, where `E` is a set of simple odd primes `q`
of the unitary perfect number `n` and `R \ U` are the omitted repeated odd primes.

For a simple prime `q` the unitary factor `1 + q ^ v_q(n)` is `q + 1`, so `∏_{q ∈ E} (q + 1)` is a
subproduct of `∏_{s ∣ n} (1 + s ^ v_s(n)) = 2 n`. For odd `r` this gives
`Σ_{q ∈ E} v_r(q + 1) ≤ v_r(2 n) = v_r(n)`: the shifts of `E` can supply each omitted prime `r` at
most `v_r(n)` times.

* `H1` (proved here, `h1_holds`): for every unitary perfect `n`, every odd `r` and every set `E` of
  simple odd primes of `n`, `Σ_{q ∈ E} v_r(q + 1) ≤ v_r(n)`.
* `H2` (the open core): the step with this cap available for every `r ∈ R \ U` and the step's `E`.

The cap can be strict. For `n = 146361946186458562560000` (`R = {5}`, `v_5(n) = 4`), only three of
the four factors of `5` come from simple primes (`19 + 1`, `79 + 1`, `109 + 1`); the fourth comes
from `1 + 2^18`.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1_H2_R2

/-- The simple primes in `E` supply an odd prime `r` at most `v_r(n)` times (balance equation). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ r : ℕ, r ≠ 2 →
    ∀ E ⊆ n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1),
      ∑ q ∈ E, (q + 1).factorization r ≤ n.factorization r

/-- The open core: the step, given the cap `Σ_{q ∈ E} v_r(q + 1) ≤ v_r(n)` for `r ∈ R \ U`. -/
def H2 : Prop :=
  ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q + 1 ∧
        (ordCompl[2] (q + 1) = 1 ∨ ordCompl[2] (q + 1) ∈ P))).card ≤ A →
      let E := P.filter (fun q => (∑ r ∈ P, (q + 1).factorization r) ≤ 1 ∧
        ∀ r ∈ U, ¬ r ∣ q + 1)
      (∀ r ∈ R \ U, ∑ q ∈ E, (q + 1).factorization r ≤ n.factorization r) →
      (∑ r ∈ R \ U, ∑ q ∈ E, (q + 1).factorization r) ≤ B

/-- Proof of `H1`: `∏_{q ∈ E} (q + 1)` divides `∏_{s ∣ n} (1 + s ^ v_s(n)) = 2 n`. -/
theorem h1_holds : H1 := by
  intro n hn r hr E hE
  obtain ⟨hpos, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hbal
  have hEpf : E ⊆ n.primeFactors := hE.trans (Finset.filter_subset _ _)
  have hshift : ∏ q ∈ E, (q + 1) = ∏ q ∈ E, (1 + q ^ n.factorization q) := by
    refine Finset.prod_congr rfl (fun q hq => ?_)
    rw [(Finset.mem_filter.mp (hE hq)).2.2, pow_one, Nat.add_comm]
  have hdvd : ∏ q ∈ E, (q + 1) ∣ 2 * n := by
    rw [hshift, ← hbal]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hEpf
  have h0 : ∏ q ∈ E, (q + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have hle := (Nat.factorization_le_iff_dvd h0 (by omega)).mpr hdvd r
  rw [Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
    Nat.factorization_mul (by decide : 2 ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hr, zero_add] at hle
  exact hle

/-- The step follows from `H2`, with the cap supplied by `H1` (the step's `E` lies in `P`). -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 c A
  obtain ⟨B, hB⟩ := h2 c A
  refine ⟨B, fun n hn => ?_⟩
  intro P R hP4 U hUR hc hmin hne hbig hdy E
  exact hB n hn hP4 U hUR hc hmin hne hbig hdy (fun r hr =>
    h1 n hn r (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2.1 E (Finset.filter_subset _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1_H2_R2
