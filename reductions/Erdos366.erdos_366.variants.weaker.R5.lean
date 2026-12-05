import FormalConjectures.ErdosProblems.«366»
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos366.erdos_366.variants.weaker.R5 of Erdős Problem 366 — weaker
-- Credit: @wwise657

/-!
# Genus-2 Hyperelliptic Sixth-Power-Free Reduction with `FLT(3)` and Odd-Square Descent Obstructions

Unlike `R1` (bounded split), `R2` (modulo-3 exponent decomposition `a^3 b^4 c^5`), `R3` (single
genus-1 Mordell curve `w^2 = D z^3 + 1`), and `R4` (real quadratic Pell equation), this reduction
writes `n * (n + 1) = D * z^6` with `D` sixth-power-free (`w = 2 * n + 1`, `w^2 = 4 * D * z^6 + 1`),
mapping every consecutive `3`-full pair simultaneously onto two distinct Mordell curves
(`V^2 = U^3 + 16 * D^2` at `(4 * D * z^2, 4 * D * w)` and `v^2 = u^3 + 4 * D` over `ℚ` at
`(1 / z^2, w / z^3)`) while proving two unconditional global obstructions inside the reduction:

* `H1` (Sixth-power-free product fullness criterion, standalone provable theorem):
  whenever `n * (n + 1) = D * z^6` with `D, z, n > 0` and every prime dividing `D` to multiplicity
  less than `3` also divides `z`, both `n` and `n + 1` are `3`-full.
* `H2` (Genus-2 hyperelliptic system with `FLT(3)` non-cube core and odd-square descent exclusion):
  there exist `D > 1`, `z > 0`, and odd `w > 3` with `w^2 = 4 * D * z^6 + 1`, `8 ∣ D * z^6`,
  `D` sixth-power-free, `∀ c, D ≠ c^3` (proved necessary via Fermat's Last Theorem for exponent `3`),
  small-exponent primes of `D` dividing `z`, and `¬ 32 ∣ D * z^6` whenever `w = 2 * (2 * m + 1)^2 - 1`
  (proved necessary via minimal-witness odd-square descent).

We prove the full converse `hyperelliptic_of_weaker` inside this module, certifying that `H2` is
100% lossless (`Erdos366.erdos_366.variants.weaker ↔ H2`).
-/

open Finset

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R5

/-- Sixth-power-free product criterion for consecutive `3`-full integers: if `n * (n + 1) = D * z^6`
with `D, z, n > 0` and every prime factor `p` of `D` satisfying `¬ p^3 ∣ D` divides `z`, then
both `n` and `n + 1` are `3`-full. -/
def H1 : Prop :=
  ∀ D z n : ℕ, 0 < D → 0 < z → 0 < n →
    n * (n + 1) = D * z ^ 6 →
    (∀ p ∈ D.primeFactors, ¬ p ^ 3 ∣ D → p ∣ z) →
    Nat.Full 3 n ∧ Nat.Full 3 (n + 1)

/-- Genus-2 hyperelliptic sixth-power-free system with `FLT(3)` non-cube core (`∀ c, D ≠ c^3`)
and minimal-witness odd-square `2`-adic descent exclusion. -/
def H2 : Prop :=
  ∃ D z w : ℕ,
    1 < D ∧ 0 < z ∧ 3 < w ∧ Odd w ∧
    w ^ 2 = 4 * D * z ^ 6 + 1 ∧
    8 ∣ D * z ^ 6 ∧
    (∀ c : ℕ, D ≠ c ^ 3) ∧
    (∀ p ∈ D.primeFactors, ¬ p ^ 6 ∣ D) ∧
    (∀ p ∈ D.primeFactors, ¬ p ^ 3 ∣ D → p ∣ z) ∧
    (∀ m : ℕ, 0 < m → w = 2 * (2 * m + 1) ^ 2 - 1 → ¬ 32 ∣ D * z ^ 6)

lemma no_consecutive_cubes (x y : ℕ) (hx : 0 < x) : x ^ 3 + 1 ≠ y ^ 3 := by
  intro h
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0] at h
    norm_num at h
  exact fermatLastTheoremThree (a := x) (b := 1) (c := y) hx.ne' one_ne_zero hy (by simpa using h)

lemma odd_sq_succ_descent_or_not_dvd_32 (m : ℕ) (hm : 0 < m)
    (hfull : (3).Full ((2 * m + 1) ^ 2 - 1)) :
    ¬ (32 ∣ (2 * m + 1) ^ 2 - 1) ∨
      (0 < m ∧ m < (2 * m + 1) ^ 2 - 1 ∧ (3).Full m ∧ (3).Full (m + 1)) := by
  have hn_eq : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega
  by_cases h32 : 32 ∣ (2 * m + 1) ^ 2 - 1
  · right
    have hlt : m < (2 * m + 1) ^ 2 - 1 := by
      rw [hn_eq]
      nlinarith
    have h8 : 8 ∣ m * (m + 1) := by
      rw [hn_eq] at h32
      omega
    have hprod_full : (3).Full (m * (m + 1)) := by
      intro p hp
      obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
      by_cases hp2 : p = 2
      · subst hp2
        simpa using h8
      · have hp_n : p ∈ ((2 * m + 1) ^ 2 - 1).primeFactors := by
          refine hpPrime.mem_primeFactors ?_ (by omega)
          rw [hn_eq]
          exact dvd_mul_of_dvd_right hpDvd 4
        have hp3_n : p ^ 3 ∣ 4 * (m * (m + 1)) := by
          rw [← hn_eq]
          exact hfull p hp_n
        have hcop4 : Nat.Coprime (p ^ 3) 4 := by
          have hc2 : Nat.Coprime p 2 :=
            (Nat.Prime.coprime_iff_not_dvd hpPrime).mpr fun hp2' =>
              hp2 ((Nat.prime_dvd_prime_iff_eq hpPrime Nat.prime_two).mp hp2')
          simpa using hc2.pow 3 2
        exact hcop4.dvd_of_dvd_mul_left hp3_n
    refine ⟨hm, hlt, ?_, ?_⟩
    · intro p hp
      obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hp_prod := hpPrime.mem_primeFactors (dvd_mul_of_dvd_left hpDvd (m + 1)) (by positivity)
      have hcop_p3 : Nat.Coprime (p ^ 3) (m + 1) := by
        refine (Nat.Prime.coprime_iff_not_dvd hpPrime |>.mpr fun hp_m1 => ?_).pow_left 3
        exact hpPrime.not_dvd_one (by simpa using Nat.dvd_sub hp_m1 hpDvd)
      exact hcop_p3.dvd_of_dvd_mul_right (hprod_full p hp_prod)
    · intro p hp
      obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hp_prod := hpPrime.mem_primeFactors (dvd_mul_of_dvd_right hpDvd m) (by positivity)
      have hcop_p3 : Nat.Coprime (p ^ 3) m := by
        refine (Nat.Prime.coprime_iff_not_dvd hpPrime |>.mpr fun hp_m => ?_).pow_left 3
        exact hpPrime.not_dvd_one (by simpa using Nat.dvd_sub hpDvd hp_m)
      exact hcop_p3.dvd_of_dvd_mul_left (hprod_full p hp_prod)
  · exact Or.inl h32

lemma prime_dvd_prod_pow_mem {S : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q ^ f q) : p ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpq | hps
    · have hqP : q.Prime := hS q (Finset.mem_insert_self q s)
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqP).mp (hp.dvd_of_dvd_pow hpq)
      exact heq ▸ Finset.mem_insert_self q s
    · exact Finset.mem_insert_of_mem (ih (fun r hr => hS r (Finset.mem_insert_of_mem hr)) hps)

lemma coprime_prod_erase_pow {S : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hp : p.Prime) :
    Nat.Coprime p (∏ q ∈ S.erase p, q ^ f q) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqP : q.Prime := hS q (Finset.mem_erase.mp hq).2
  exact ((Nat.coprime_primes hp hqP).mpr hne.symm).pow_right (f q)

/-- Simultaneous Mordell-curve embedding: every solution to `w^2 = 4 * D * z^6 + 1` gives an
integral point `(4 * D * z^2, 4 * D * w)` on `V^2 = U^3 + 16 * D^2`. -/
theorem mordell_sq_point {D z w : ℕ} (h : w ^ 2 = 4 * D * z ^ 6 + 1) :
    (4 * D * w) ^ 2 = (4 * D * z ^ 2) ^ 3 + 16 * D ^ 2 := by
  calc
    (4 * D * w) ^ 2 = 16 * D ^ 2 * w ^ 2 := by ring
    _ = 16 * D ^ 2 * (4 * D * z ^ 6 + 1) := by rw [h]
    _ = (4 * D * z ^ 2) ^ 3 + 16 * D ^ 2 := by ring

/-- Converse certifying losslessness: every positive consecutive `3`-full pair induces a minimal
witness solving `H2`. -/
theorem hyperelliptic_of_weaker (h : type_of% @Erdos366.erdos_366.variants.weaker) : H2 := by
  classical
  let n := Nat.find h
  have hn_spec : n > 0 ∧ (3).Full n ∧ (3).Full (n + 1) := Nat.find_spec h
  obtain ⟨hn, hfn, hfn1⟩ := hn_spec
  have hn_min : ∀ m < n, ¬ (m > 0 ∧ (3).Full m ∧ (3).Full (m + 1)) := fun m hm => Nat.find_min h hm
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    rw [hn1] at hfn1
    have h2mem : 2 ∈ (2 : ℕ).primeFactors :=
      Nat.prime_two.mem_primeFactors (dvd_refl 2) (by norm_num)
    have h8dvd2 : 2 ^ 3 ∣ 2 := hfn1 2 h2mem
    norm_num at h8dvd2
  let M := n * (n + 1)
  have hMpos : 0 < M := mul_pos hn (by positivity)
  let P := M.primeFactors
  let e := M.factorization
  have hpP : ∀ q ∈ P, q.Prime := fun q hq => (Nat.mem_primeFactors.mp hq).1
  let D := ∏ q ∈ P, q ^ (e q % 6)
  let z := ∏ q ∈ P, q ^ (e q / 6)
  have hDpos : 0 < D := Finset.prod_pos fun q hq => pow_pos (hpP q hq).pos _
  have hzpos : 0 < z := Finset.prod_pos fun q hq => pow_pos (hpP q hq).pos _
  have hDz6 : D * z ^ 6 = n * (n + 1) := by
    dsimp [D, z]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    change _ = M
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hMpos.ne']
    change _ = ∏ q ∈ P, q ^ e q
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hMfull : (3).Full M := by
    intro p hp
    obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hpPrime.dvd_mul.mp hpDvd with hpn | hpn1
    · exact dvd_mul_of_dvd_left (hfn p (hpPrime.mem_primeFactors hpn hn.ne')) (n + 1)
    · exact dvd_mul_of_dvd_right (hfn1 p (hpPrime.mem_primeFactors hpn1 (by positivity))) n
  have h8 : 8 ∣ D * z ^ 6 := by
    rw [hDz6]
    by_cases h2n : 2 ∣ n
    · have h2mem : 2 ∈ n.primeFactors := Nat.prime_two.mem_primeFactors h2n hn.ne'
      exact dvd_mul_of_dvd_left (by simpa using hfn 2 h2mem) (n + 1)
    · have h2n1 : 2 ∣ n + 1 := by omega
      have h2mem : 2 ∈ (n + 1).primeFactors :=
        Nat.prime_two.mem_primeFactors h2n1 (by positivity)
      exact dvd_mul_of_dvd_right (by simpa using hfn1 2 h2mem) n
  have hnot_cube : ∀ c : ℕ, D ≠ c ^ 3 := by
    intro c hc
    have hprod_cube : n * (n + 1) = (c * z ^ 2) ^ 3 := by
      calc
        n * (n + 1) = D * z ^ 6 := hDz6.symm
        _ = c ^ 3 * z ^ 6 := by rw [hc]
        _ = (c * z ^ 2) ^ 3 := by ring
    have hcop_nn1 : Nat.Coprime n (n + 1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
    have hunit : IsUnit (GCDMonoid.gcd n (n + 1)) := by
      change IsUnit (Nat.gcd n (n + 1))
      simp [hcop_nn1.gcd_eq_one]
    have hunit_symm : IsUnit (GCDMonoid.gcd (n + 1) n) := by
      change IsUnit (Nat.gcd (n + 1) n)
      simp [hcop_nn1.symm.gcd_eq_one]
    obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow hunit hprod_cube
    obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow hunit_symm
      (show (n + 1) * n = (c * z ^ 2) ^ 3 by rw [mul_comm]; exact hprod_cube)
    have hx_pos : 0 < x := by
      by_contra hx0
      have hx0' : x = 0 := by omega
      rw [hx0'] at hx
      norm_num at hx
      omega
    exact no_consecutive_cubes x y hx_pos (by omega)
  have hD1 : 1 < D := by
    have hne0 : D ≠ 0 := hDpos.ne'
    have hne1 : D ≠ 1 := by
      simpa using hnot_cube 1
    omega
  have h6free : ∀ p ∈ D.primeFactors, ¬ p ^ 6 ∣ D := by
    intro p hp hp6
    obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpP_mem : p ∈ P := prime_dvd_prod_pow_mem hpP hpPrime hpDvd
    have hsplit : D = p ^ (e p % 6) * ∏ q ∈ P.erase p, q ^ (e q % 6) :=
      (Finset.mul_prod_erase P (fun q => q ^ (e q % 6)) hpP_mem).symm
    have hcop_rest : Nat.Coprime (p ^ 6) (∏ q ∈ P.erase p, q ^ (e q % 6)) :=
      (coprime_prod_erase_pow hpP hpPrime).pow_left 6
    rw [hsplit] at hp6
    have hp6_pow : p ^ 6 ∣ p ^ (e p % 6) := hcop_rest.dvd_of_dvd_mul_right hp6
    have hle : 6 ≤ e p % 6 := (Nat.pow_dvd_pow_iff_le_right hpPrime.one_lt).mp hp6_pow
    have hlt6 : e p % 6 < 6 := Nat.mod_lt _ (by norm_num)
    omega
  have hrad : ∀ p ∈ D.primeFactors, ¬ p ^ 3 ∣ D → p ∣ z := by
    intro p hp hnot3
    obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpP_mem : p ∈ P := prime_dvd_prod_pow_mem hpP hpPrime hpDvd
    have hlt3 : e p % 6 < 3 := by
      by_contra hge3
      have hle3 : 3 ≤ e p % 6 := by omega
      have hp3_pow : p ^ 3 ∣ p ^ (e p % 6) := pow_dvd_pow p hle3
      exact hnot3 (dvd_trans hp3_pow (Finset.dvd_prod_of_mem (fun q => q ^ (e q % 6)) hpP_mem))
    have hge3_e : 3 ≤ e p :=
      (hpPrime.pow_dvd_iff_le_factorization hMpos.ne').mp (hMfull p hpP_mem)
    have hdiv_pos : 1 ≤ e p / 6 := by omega
    have hp_pow : p ∣ p ^ (e p / 6) := by
      simpa using pow_dvd_pow p hdiv_pos
    exact dvd_trans hp_pow (Finset.dvd_prod_of_mem (fun q => q ^ (e q / 6)) hpP_mem)
  have hodd_sq : ∀ m : ℕ, 0 < m → 2 * n + 1 = 2 * (2 * m + 1) ^ 2 - 1 → ¬ 32 ∣ D * z ^ 6 := by
    intro m hm hw_eq h32
    have hn_eq : n = (2 * m + 1) ^ 2 - 1 := by
      have : 1 ≤ (2 * m + 1) ^ 2 := by nlinarith
      omega
    have hn1_eq : n + 1 = (2 * m + 1) ^ 2 := by
      have : 1 ≤ (2 * m + 1) ^ 2 := by nlinarith
      omega
    have h32_M : 32 ∣ n * (2 * m + 1) ^ 2 := by
      rw [← hn1_eq, ← hDz6]
      exact h32
    have hcop32 : Nat.Coprime 32 ((2 * m + 1) ^ 2) := by
      have hc2 : Nat.Coprime 2 (2 * m + 1) := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      simpa using hc2.pow 5 2
    have h32_n : 32 ∣ (2 * m + 1) ^ 2 - 1 := by
      rw [← hn_eq]
      exact hcop32.dvd_of_dvd_mul_right h32_M
    have hfn_sub : (3).Full ((2 * m + 1) ^ 2 - 1) := hn_eq ▸ hfn
    rcases odd_sq_succ_descent_or_not_dvd_32 m hm hfn_sub with hnot32 | ⟨hm0, hmlt, hfm, hfm1⟩
    · exact hnot32 h32_n
    · rw [← hn_eq] at hmlt
      exact hn_min m hmlt ⟨hm0, hfm, hfm1⟩
  refine ⟨D, z, 2 * n + 1, hD1, hzpos, by omega, ⟨n, rfl⟩, ?_, h8, hnot_cube, h6free, hrad, hodd_sq⟩
  calc
    (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 := by ring
    _ = 4 * (D * z ^ 6) + 1 := by rw [← hDz6]
    _ = 4 * D * z ^ 6 + 1 := by ring

theorem main : H1 → H2 → type_of% @Erdos366.erdos_366.variants.weaker := by
  rintro hCrit ⟨D, z, w, hD1, hz, hw3, ⟨n, rfl⟩, hw_eq, _, _, _, hrad, _⟩
  have hn : 0 < n := by omega
  have hprod : n * (n + 1) = D * z ^ 6 := by
    have hlhs : (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 := by ring
    have hrhs : 4 * D * z ^ 6 + 1 = 4 * (D * z ^ 6) + 1 := by ring
    linarith
  obtain ⟨hfn, hfn1⟩ := hCrit D z n (by omega) hz hn hprod hrad
  exact ⟨n, hn, hfn, hfn1⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R5
