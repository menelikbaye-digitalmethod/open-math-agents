import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree

/-!
A bounded additive marking weight is constant on sufficiently late levels of a fitting tower.
A late block at an even predecessor index therefore has a dyadic successor balance on distinct
primes above the chosen cutoff. Its Mersenne leaves force an upper bound that contradicts the
exact dyadic ratio of the block. The weight equations and tower target come from the parent
reduction by @Pixelstorm44.
-/

namespace OMA.Erdos1052Middle

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (exists_child two_mul_le path_bound one_add_le_B B_step tail_bound)

/-- A zero-charge component has an abundance bound supplied by its Mersenne leaves. -/
theorem zero_charge_path_weight (C : Finset ℕ)
    (hC : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hClosed : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ C)
    (hUnique : ∀ q ∈ C, ∀ p ∈ C, ∀ p' ∈ C, q ∣ p + 1 → q ∣ p' + 1 → p = p')
    (hzero : ∀ p ∈ C, ¬ 3 ∣ p + 1) :
    ∃ L ⊆ C, (∀ q ∈ L, ∃ k : ℕ, q + 1 = 2 ^ k) ∧
      (∏ p ∈ C, (1 + 1 / (p : ℚ))) ≤ ∏ q ∈ L, ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  let β := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hBound := path_bound g β C.card C rfl (fun p hp => (hC p hp).1.pos)
    (fun p hp hc => by
      have h := two_mul_le (hC _ hc).1 (hC _ hc).2.1 (hC p hp).1 (hC p hp).2.1 (hg p).1
      have := (hC _ hc).1.two_le
      omega)
    (fun p hp p' hp' hc he => hUnique _ hc _ hp _ hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => one_add_le_B (hC p hp).1.two_le)
    (fun p hp hc => B_step (hC _ hc).1.two_le
      (two_mul_le (hC _ hc).1 (hC _ hc).2.1 (hC p hp).1 (hC p hp).2.1 (hg p).1))
  let L := C.filter (fun p => g p ∉ C)
  have hLeaves (q : ℕ) (hq : q ∈ L) : ∃ k, q + 1 = 2 ^ k := by
    obtain ⟨hqC, hgq⟩ := mem_filter.mp hq
    have hg1 : g q = 1 := by
      by_contra h
      obtain ⟨hgp, hg2, hg3⟩ := (hg q).2.2.1 h
      exact hgq (hClosed q hqC _ hgp hg2 (by simpa using hg3) (hg q).1)
    refine ⟨(q + 1).factorization 2, Nat.eq_pow_of_factorization_eq_single (by omega) ?_⟩
    ext p
    by_cases hp2 : p = 2
    · subst p
      exact Finsupp.single_eq_same.symm
    · rw [Finsupp.single_eq_of_ne hp2]
      by_cases hp : p.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        have hp3 : p = 3 := by simpa using (hg q).2.1 hg1 p hp hp2 hd
        exact hzero q hqC (hp3 ▸ hd)
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
  exact ⟨L, filter_subset _ _, hLeaves, hBound⟩

/-- The abundance of a component with a dyadic seed quotient has a narrow explicit interval. -/
theorem dyadic_quotient_gap {h s Q A : ℕ} (hh : 3 ≤ h) (hs : 2 * h ≤ s)
    (hQ : (2 ^ h + 1) * Q = 2 ^ (h + s) + 1)
    (hlo : (1 : ℚ) < (2 : ℚ) ^ A / Q) (hhi : (2 : ℚ) ^ A / Q < 2) :
    let X := (2 : ℚ) ^ h
    2 * X / (2 * X - 1) < (2 : ℚ) ^ A / Q ∧ (2 : ℚ) ^ A / Q < (X + 1) / X := by
  let X := (2 : ℕ) ^ h
  let W := (2 : ℕ) ^ s
  have hX : 4 ≤ X := by
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ h by omega)
  have hW : X * X ≤ W := by
    have ht := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
    simpa only [X, W, two_mul, pow_add] using ht
  have hQ' : (X + 1) * Q = X * W + 1 := by simpa only [X, W, pow_add] using hQ
  have hq0n : 0 < Q := by by_contra! hn; simp [show Q = 0 by omega] at hQ'
  have hq0 : (0 : ℚ) < Q := by exact_mod_cast hq0n
  have hQW : Q < W := by
    by_contra! hn
    have hv := Nat.mul_le_mul_left (X + 1) hn
    rw [hQ', Nat.add_mul, one_mul] at hv
    have hw : 4 ≤ W := by nlinarith
    omega
  have hWQ : W < 2 * Q := by
    by_contra! hn
    have hv := Nat.mul_le_mul_left (X + 1) hn
    rw [← Nat.mul_assoc, Nat.mul_comm (X + 1) 2, Nat.mul_assoc, hQ', Nat.add_mul, one_mul] at hv
    have hxw : W ≤ X * W := by simpa only [one_mul] using Nat.mul_le_mul_right W (show 1 ≤ X by omega)
    omega
  have hQA : Q < 2 ^ A := by
    have hr : (Q : ℚ) < (2 : ℚ) ^ A := by simpa using (lt_div_iff₀ hq0).mp hlo
    exact_mod_cast hr
  have hAQ : 2 ^ A < 2 * Q := by exact_mod_cast (div_lt_iff₀ hq0).mp hhi
  have hAs : A = s := by
    rcases lt_trichotomy A s with hlt | heq | hgt
    · have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show A + 1 ≤ s by omega)
      rw [pow_succ] at h
      change 2 ^ A * 2 ≤ W at h
      omega
    · exact heq
    · have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show s + 1 ≤ A by omega)
      rw [pow_succ] at h
      change W * 2 ≤ 2 ^ A at h
      omega
  dsimp only
  rw [hAs, show (2 : ℚ) ^ s = (W : ℚ) by simp [W], show (2 : ℚ) ^ h = (X : ℚ) by simp [X]]
  have hXr : (4 : ℚ) ≤ X := by exact_mod_cast hX
  have hWr : (X : ℚ) * X ≤ W := by exact_mod_cast hW
  have hqr : ((X : ℚ) + 1) * Q = (X : ℚ) * W + 1 := by exact_mod_cast hQ'
  constructor
  · rw [div_lt_div_iff₀ (by linarith) hq0]
    apply (mul_lt_mul_iff_left₀ (show (0 : ℚ) < (X : ℚ) + 1 by linarith)).mp
    calc
      (2 * (X : ℚ) * Q) * (X + 1) = (2 * (X : ℚ)) * ((X + 1) * Q) := by ring
      _ = (2 * (X : ℚ)) * (X * W + 1) := by rw [hqr]
      _ < ((W : ℚ) * (2 * X - 1)) * (X + 1) := by
        have hw2 : (2 : ℚ) * X < W := by
          nlinarith only [hWr, mul_pos (show (0 : ℚ) < X by linarith)
            (show (0 : ℚ) < (X : ℚ) - 2 by linarith)]
        have htw : (0 : ℚ) < ((X : ℚ) - 2) * W := mul_pos (by linarith) (by linarith)
        nlinarith only [hw2, htw]
  · rw [div_lt_div_iff₀ hq0 (by linarith)]
    linarith only [hqr]

/-- One positive Euler factor is bounded above by the whole abundance product. -/
theorem single_factor_le_abundance {C : Finset ℕ} {q : ℕ} (hq : q ∈ C) :
    (1 : ℚ) + 1 / (q : ℚ) ≤ ∏ p ∈ C, (1 + 1 / (p : ℚ)) := by
  have h := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)) (singleton_subset_iff.mpr hq)
    (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  simpa using h

/-- A cyclotomic quotient with a suitable starting exponent cannot arise as the pure
dyadic abundance of a component. At an odd prime-power level one has `h = 8*l^(j-1)`,
which is even and congruent to two modulo three whenever `l` is prime and `l ≠ 3`. -/
theorem no_zero_charge_at_level {C : Finset ℕ} {h s Q A : ℕ}
    (hh : 3 ≤ h) (hEven : Even h) (hmod : h % 3 = 2) (hs : 2 * h ≤ s)
    (hQ : (2 ^ h + 1) * Q = 2 ^ (h + s) + 1)
    (hC : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hClosed : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ C)
    (hUnique : ∀ q ∈ C, ∀ p ∈ C, ∀ p' ∈ C, q ∣ p + 1 → q ∣ p' + 1 → p = p')
    (hzero : ∀ p ∈ C, ¬ 3 ∣ p + 1)
    (hlo : (1 : ℚ) < (2 : ℚ) ^ A / Q) (hhi : (2 : ℚ) ^ A / Q < 2)
    (hE : (∏ p ∈ C, (1 + 1 / (p : ℚ))) = (2 : ℚ) ^ A / Q) : False := by
  obtain ⟨L, hLC, hLeaves, hMass⟩ := zero_charge_path_weight C hC hClosed hUnique hzero
  let X := (2 : ℕ) ^ h
  have hX4 : 4 ≤ X := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ h by omega)
  have hX : (X : ℚ) = 2 ^ h := by simp [X]
  obtain ⟨hgapLo, hgapHi⟩ := dyadic_quotient_gap hh hs hQ hlo hhi
  rw [← hX, ← hE] at hgapLo hgapHi
  have hB (q : ℕ) (hq : q ∈ L) : 8 * X - 1 ≤ q := by
    obtain ⟨k, hk⟩ := hLeaves q hq
    have hqp : q.Prime := (hC q (hLC hq)).1
    have hkm : mersenne k = q := by unfold mersenne; omega
    have hkp : k.Prime := Nat.Prime.of_mersenne (hkm ▸ hqp)
    have hkgt : h < k := by
      by_contra! hle
      have hqX : q < X := by
        have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
        rw [← hk] at hpow
        omega
      have hqr : (q : ℚ) < X := by exact_mod_cast hqX
      have hqpos : (0 : ℚ) < q := by exact_mod_cast hqp.pos
      have hdiv : (1 : ℚ) / X < 1 / (q : ℚ) := one_div_lt_one_div_of_lt hqpos hqr
      have hXpos : (0 : ℚ) < X := by exact_mod_cast (show 0 < X by omega)
      have hy : ((X : ℚ) + 1) / X = 1 + 1 / X := by field_simp
      have hone := single_factor_le_abundance (hLC hq)
      rw [hy] at hgapHi
      linarith only [hdiv, hone, hgapHi]
    have hk1 : k ≠ h + 1 := by
      intro hke
      have hd : 3 ∣ k := by omega
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hkp).mp hd
      omega
    have hk2 : k ≠ h + 2 := by
      have hh2 : h % 2 = 0 := Nat.even_iff.mp hEven
      intro hke
      have hd : 2 ∣ k := by omega
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hkp).mp hd
      omega
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show h + 3 ≤ k by omega)
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide, ← show X = 2 ^ h by rfl, hk.symm] at hp
    omega
  have hdbl (q : ℕ) (hq : q ∈ L) (q' : ℕ) (hq' : q' ∈ L) (hlt : q < q') : 2 * q + 1 ≤ q' := by
    obtain ⟨k, hk⟩ := hLeaves q hq
    obtain ⟨k', hk'⟩ := hLeaves q' hq'
    have hkk : k < k' := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [← hk, ← hk']
      omega
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show k + 1 ≤ k' by omega)
    rw [pow_succ, ← hk, ← hk'] at hp
    omega
  have hTail := tail_bound L.card L (8 * X - 1) rfl (by omega) hB hdbl
  have hCast : ((8 * X - 1 : ℕ) : ℚ) = 8 * (X : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 8 * X)]
    norm_num
  rw [hCast] at hTail
  have htailEq : (((8 : ℚ) * X - 1) + 1) / (8 * X - 1 - 3) = 2 * X / (2 * X - 1) := by
    have hXr : (4 : ℚ) ≤ X := by exact_mod_cast hX4
    have h1 : (8 : ℚ) * X - 1 - 3 ≠ 0 := by linarith
    have h2 : (2 : ℚ) * X - 1 ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2]
    ring
  rw [htailEq] at hTail
  exact hgapLo.not_ge (hMass.trans hTail)


end OMA.Erdos1052Middle

namespace OMA.Erdos1052SuccessorExpansion

open Finset

private theorem indicator_sum_eq_count (p : ℕ) (L : List ℕ) :
    (L.map (fun r => if p = r then 1 else 0)).sum = L.count p := by
  induction L with
  | nil => simp
  | cons r L ih =>
    by_cases h : p = r
    · subst r
      simp [ih, Nat.add_comm]
    · simp [h, Ne.symm h, ih]

variable {W : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ}
variable (hW : ∀ g b c, W g b c 2 = b ∧ W g b c 3 = c ∧
  (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W g b c (x*y) = W g b c x + W g b c y) ∧
  (∀ p : ℕ, p.Prime → 3 < p → W g b c p = g p + W g b c (p+1)))

include hW

/-- Expanding the ordinary prime factors of a positive integer gives an exact
list of visits and the exponents of the two terminal primes. -/
theorem exists_successor_expansion {x : ℕ} (hx : x ≠ 0) :
    ∃ L : List ℕ, ∃ A D : ℕ, (∀ p ∈ L, p.Prime ∧ 3 < p) ∧
      x * (L.map (fun p => p+1)).prod = 2^A * 3^D * L.prod ∧
      ∀ g b c, W g b c x = A*b + D*c + (L.map g).sum := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h1 : x = 1
    · subst x
      refine ⟨[], 0, 0, by simp, by simp, ?_⟩
      intro g b c
      have h := (hW g b c).2.2.1 1 1 (by decide) (by decide)
      simp only [Nat.mul_one] at h
      simp only [Nat.zero_mul, Nat.add_zero, List.map_nil, List.sum_nil]
      omega
    by_cases hp : x.Prime
    · by_cases h2 : x = 2
      · subst x
        refine ⟨[], 1, 0, by simp, by simp, ?_⟩
        intro g b c
        simpa using (hW g b c).1
      by_cases h3 : x = 3
      · subst x
        refine ⟨[], 0, 1, by simp, by simp, ?_⟩
        intro g b c
        simpa using (hW g b c).2.1
      have hbig : 3 < x := by have := hp.two_le; omega
      have hodd := hp.eq_two_or_odd
      let y := (x+1)/2
      have hy : y ≠ 0 := by dsimp [y]; omega
      have hylt : y < x := by dsimp [y]; omega
      have heq : x+1 = 2*y := by dsimp [y]; omega
      obtain ⟨L, A, D, hL, hbal, hmarks⟩ := ih y hylt hy
      refine ⟨x::L, A+1, D, ?_, ?_, ?_⟩
      · intro p h
        rcases List.mem_cons.mp h with rfl | hm
        · exact ⟨hp, hbig⟩
        · exact hL p hm
      · simp only [List.map_cons, List.prod_cons]
        calc
          _ = x * (2 * (y * (L.map fun p => p+1).prod)) := by rw [heq]; ac_rfl
          _ = _ := by rw [hbal, pow_succ]; ac_rfl
      · intro g b c
        rw [(hW g b c).2.2.2 x hp hbig, heq, (hW g b c).2.2.1 2 y (by decide) hy,
          (hW g b c).1, hmarks g b c, Nat.add_mul]
        simp only [one_mul, List.map_cons, List.sum_cons]
        omega
    · obtain ⟨u, v, hlu, hlv, heq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have hne : u*v ≠ 0 := heq ▸ hx
      have hu := left_ne_zero_of_mul hne
      have hv := right_ne_zero_of_mul hne
      obtain ⟨L, A, D, hL, hbal, hmarks⟩ := ih u hlu hu
      obtain ⟨K, B, E, hK, hbal', hmarks'⟩ := ih v hlv hv
      refine ⟨L ++ K, A+B, D+E, ?_, ?_, ?_⟩
      · intro p h
        exact (List.mem_append.mp h).elim (hL p) (hK p)
      · simp only [List.map_append, List.prod_append, pow_add]
        calc
          _ = (u * (L.map fun p => p+1).prod) * (v * (K.map fun p => p+1).prod) := by
            rw [← heq]
            ac_rfl
          _ = _ := by rw [hbal, hbal']; ac_rfl
      · intro g b c
        rw [← heq, (hW g b c).2.2.1 u v hu hv, hmarks g b c, hmarks' g b c]
        simp only [List.map_append, List.sum_append, Nat.add_mul]
        omega

/-- A zero small-prime and ternary mark and singleton marks at most one
give an exact finite dyadic balance supported on distinct large primes. -/
theorem exists_finite_successor_balance {x B : ℕ} (hx : x ≠ 0)
    (hsmall : W (fun p => if p ≤ B then 1 else 0) 0 1 x = 0)
    (hmark : ∀ p : ℕ, W (fun r => if p=r then 1 else 0) 0 0 x ≤ 1) :
    ∃ C : Finset ℕ, ∃ A : ℕ, (∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
      (∀ p ∈ C, B < p) ∧ x * (∏ p ∈ C, (p+1)) = 2^A * (∏ p ∈ C, p) := by
  obtain ⟨L, A, D, hPrime, hbal, hWeight⟩ := exists_successor_expansion hW hx
  have hnodup : L.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro p
    have h := hmark p
    rw [hWeight, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add, indicator_sum_eq_count] at h
    exact h
  rw [hWeight, Nat.mul_zero, Nat.mul_one, Nat.zero_add] at hsmall
  have hD : D = 0 := by omega
  have hZero : ∑ p ∈ L.toFinset, (if p ≤ B then 1 else 0 : ℕ) = 0 := by
    rw [List.sum_toFinset _ hnodup]
    omega
  refine ⟨L.toFinset, A, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hP, hgt⟩ := hPrime p (List.mem_toFinset.mp hp)
    exact ⟨hP, by omega, by omega⟩
  · intro p hp
    by_contra! h
    have hle := Finset.single_le_sum
      (f := fun p : ℕ => if p ≤ B then (1 : ℕ) else 0) (fun _ _ => Nat.zero_le _) hp
    rw [hZero, if_pos h] at hle
    omega
  · rw [List.prod_toFinset (fun p => p+1) hnodup, show (∏ p ∈ L.toFinset, p) = L.prod by
      simpa using (List.prod_toFinset id hnodup)]
    simpa [hD] using hbal


end OMA.Erdos1052SuccessorExpansion

namespace OMA.Erdos1052SuccessorExpansion

open Finset

private theorem not_dvd_two_pow {q A : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :
    ¬ q ∣ (2 : ℕ)^A := by
  intro hd
  exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))

/-- A square factor at an odd prime cannot divide the dyadic balance. -/
private theorem not_square_dvd_of_successor_balance {x A q : ℕ} {C : Finset ℕ}
    (hC : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hBal : x * (∏ p ∈ C, (p+1)) = 2^A * (∏ p ∈ C, p)) (hq : q.Prime) (h2 : q ≠ 2) :
    ¬ q*q ∣ x * ∏ p ∈ C, (p+1) := by
  have hSq : Squarefree (∏ p ∈ C, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hC a ha).1 (hC b hb).1).mpr hab)
    · exact fun p hp => (hC p hp).1.squarefree
  intro hd
  rw [hBal] at hd
  exact not_dvd_two_pow hq h2 (hSq.dvd_of_squarefree_of_mul_dvd_mul_left hd)

/-- An odd prime dividing the root or a successor belongs to the finite support. -/
theorem odd_prime_mem_of_successor_balance {x A q : ℕ} {C : Finset ℕ}
    (hC : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hBal : x * (∏ p ∈ C, (p+1)) = 2^A * (∏ p ∈ C, p))
    (hq : q.Prime) (h2 : q ≠ 2) (hd : q ∣ x * ∏ p ∈ C, (p+1)) : q ∈ C := by
  rw [hBal] at hd
  have hprod := (hq.dvd_mul.mp hd).resolve_left (not_dvd_two_pow hq h2)
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hprod
  exact (Nat.prime_dvd_prime_iff_eq hq (hC p hp).1).mp hqp ▸ hp

/-- The support is closed under ordinary prime successors, has unique parents,
and no successor is divisible by three. -/
theorem successor_graph_of_balance {x A : ℕ} {C : Finset ℕ}
    (hC : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hBal : x * (∏ p ∈ C, (p+1)) = 2^A * (∏ p ∈ C, p)) :
    (∀ p ∈ C, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ C) ∧
    (∀ q ∈ C, ∀ p ∈ C, ∀ r ∈ C, q ∣ p+1 → q ∣ r+1 → p = r) ∧
    (∀ p ∈ C, ¬ 3 ∣ p+1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq h2 _ hdiv
    exact odd_prime_mem_of_successor_balance hC hBal hq h2
      ((hdiv.trans (Finset.dvd_prod_of_mem (fun t => t+1) hp)).mul_left x)
  · intro q hq p hp r hr hqp hqr
    by_contra hpr
    have hrErase := Finset.mem_erase.mpr ⟨Ne.symm hpr, hr⟩
    have hpair : (p+1)*(r+1) ∣ ∏ i ∈ C, (i+1) := by
      rw [← Finset.mul_prod_erase C (fun i => i+1) hp]
      exact mul_dvd_mul dvd_rfl (Finset.dvd_prod_of_mem _ hrErase)
    exact not_square_dvd_of_successor_balance hC hBal (hC q hq).1 (hC q hq).2.1
      (((mul_dvd_mul hqp hqr).trans hpair).mul_left x)
  · intro p hp hdiv
    have hmem := odd_prime_mem_of_successor_balance hC hBal Nat.prime_three
      (by decide) ((hdiv.trans (Finset.dvd_prod_of_mem (fun t => t+1) hp)).mul_left x)
    exact (hC 3 hmem).2.2 rfl


end OMA.Erdos1052SuccessorExpansion

namespace OMA.Erdos1052Tower

open Finset

/-- Odd exponent divisibility gives divisibility of the seeds. -/
private theorem seed_dvd {x d m : ℕ} (hd : d ∣ m) (ho : Odd m) : x ^ d + 1 ∣ x ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hd
  have hk := (Nat.odd_mul.mp ho).2
  simpa only [one_pow, pow_mul] using hk.nat_add_dvd_pow_add_pow (x ^ d) 1

/-- The arithmetic at a quotient from one level of the tower to the next. -/
theorem block_values {q : ℕ} (ho : Odd q) (hq : 1 < q) (j : ℕ) :
    let block := (256 ^ (q ^ (j + 1)) + 1) / (256 ^ (q ^ j) + 1)
    (256 ^ (q ^ j) + 1) * block = 256 ^ (q ^ (j + 1)) + 1 ∧ 1 < block ∧ Odd block := by
  intro Q
  have hd := seed_dvd (x := 256) (pow_dvd_pow q (Nat.le_succ j)) (ho.pow (n := j + 1))
  have he : (256 ^ (q ^ j) + 1) * Q = 256 ^ (q ^ (j + 1)) + 1 := Nat.mul_div_cancel' hd
  have hgt : 1 < Q := by
    by_contra! hle
    have hv := Nat.mul_le_mul_left (256 ^ (q ^ j) + 1) hle
    rw [he, mul_one] at hv
    have hpow := Nat.pow_lt_pow_right (by decide : 1 < 256) (Nat.pow_lt_pow_right hq (by omega : j < j + 1))
    omega
  have hOdd : Odd (256 ^ (q ^ (j + 1)) + 1) :=
    (Even.pow_of_ne_zero (by decide : Even 256) (pow_ne_zero _ (by omega))).add_one
  exact ⟨he, hgt, (Nat.odd_mul.mp (he ▸ hOdd)).2⟩

/-- A bounded sequence of additive marking weights leaves zero weight in every late block. -/
theorem late_blocks_mark_zero (W : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ)
    (hMul : ∀ g b c (x y : ℕ), x ≠ 0 → y ≠ 0 → W g b c (x*y) = W g b c x + W g b c y)
    {q : ℕ} (ho : Odd q) (hq : 1 < q)
    (hFits : ∀ j : ℕ, ∀ (g : ℕ → ℕ) (B c : ℕ), (∀ p, B < p → g p = 0) →
      W g 0 c ((256 ^ (q ^ j) + 1) * (1 + 3 ^ 764)) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p)
    (B : ℕ) : ∃ J : ℕ, ∀ j ≥ J,
      W (fun p => if p ≤ B then 1 else 0) 0 1
        ((256 ^ (q ^ (j + 1)) + 1) / (256 ^ (q ^ j) + 1)) = 0 := by
  classical
  let mark := fun p : ℕ => if p ≤ B then 1 else 0
  let seed := fun j : ℕ => 256 ^ (q ^ j) + 1
  let f := fun j : ℕ => W mark 0 1 (seed j)
  let K := 764 + ∑ p ∈ Finset.range (B + 1), mark p
  have hBound (j : ℕ) : f j ≤ K := by
    have hh := hFits j mark B 1 (by intro p hp; simp [mark, Nat.not_le.mpr hp])
    change W mark 0 1 (seed j * (1 + 3 ^ 764)) ≤ 764 * 1 + ∑ p ∈ range (B+1), mark p at hh
    rw [hMul _ _ _ _ _ (by simp [seed]) (by positivity), mul_one] at hh
    exact le_trans (Nat.le_add_right _ _) hh
  have hInc (j : ℕ) : f j + W mark 0 1 (seed (j+1) / seed j) = f (j+1) := by
    have hb := block_values ho hq j
    change seed j * (seed (j+1) / seed j) = seed (j+1) ∧ 1 < seed (j+1) / seed j ∧ _ at hb
    change W mark 0 1 (seed j) + W mark 0 1 (seed (j+1) / seed j) = W mark 0 1 (seed (j+1))
    rw [← hMul _ _ _ _ _ (by simp [seed]) (by omega : seed (j+1) / seed j ≠ 0), hb.1]
  have hm : Monotone f := monotone_nat_of_le_succ (fun j => by have := hInc j; omega)
  let S := (range (K + 1)).filter (fun t => ∃ j, f j = t)
  have hS (j : ℕ) : f j ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hBound j)), j, rfl⟩
  have hn : S.Nonempty := ⟨f 0, hS 0⟩
  obtain ⟨J, hJ⟩ := (mem_filter.mp (S.max'_mem hn)).2
  refine ⟨J, fun j hj => ?_⟩
  have hi := hInc j
  have ht := S.le_max' _ (hS (j+1))
  have hj' := hm hj
  change W mark 0 1 (seed (j+1) / seed j) = 0
  omega

/-- Every prime marker in every quotient block has weight at most one. -/
theorem block_singleton_weight_le_one (W : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ)
    (hMul : ∀ g b c (x y : ℕ), x ≠ 0 → y ≠ 0 → W g b c (x*y) = W g b c x + W g b c y)
    {q : ℕ} (ho : Odd q) (hq : 1 < q)
    (hFits : ∀ j : ℕ, ∀ (g : ℕ → ℕ) (B c : ℕ), (∀ p, B < p → g p = 0) →
      W g 0 c ((256 ^ (q ^ j) + 1) * (1 + 3 ^ 764)) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p)
    (j p : ℕ) : W (fun r => if p=r then 1 else 0) 0 0
      ((256 ^ (q ^ (j+1)) + 1) / (256 ^ (q ^ j) + 1)) ≤ 1 := by
  let g := fun r : ℕ => if p = r then 1 else 0
  let Q := (256 ^ (q ^ (j+1)) + 1) / (256 ^ (q ^ j) + 1)
  have hQ : Q ≠ 0 := by have h := (block_values ho hq j).2.1; omega
  have hd : Q ∣ (256 ^ (q ^ (j + 1)) + 1) * (1 + 3 ^ 764) := by
    have ht : Q ∣ 256 ^ (q ^ (j+1)) + 1 := (block_values ho hq j).1 ▸ dvd_mul_left _ _
    exact ht.mul_right _
  obtain ⟨t, ht⟩ := hd
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, mul_zero] at ht
    exact (by positivity : 0 < (256 ^ (q ^ (j + 1)) + 1) * (1 + 3 ^ 764)).ne' ht
  have hF := hFits (j+1) g p 0 (by intro r hr; simp [g, Nat.ne_of_lt hr])
  rw [ht, hMul _ _ _ _ _ hQ ht0, mul_zero, zero_add] at hF
  have hSum : (∑ r ∈ range (p+1), g r) = 1 := by simp [g, Finset.sum_ite_eq, Finset.mem_range]
  change W g 0 0 Q ≤ 1
  omega


end OMA.Erdos1052Tower

namespace OMA.Erdos1052Tower

open Finset
open OMA.Erdos1052Middle (no_zero_charge_at_level single_factor_le_abundance zero_charge_path_weight)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (tail_bound)

/-- If such a block has only large distinct support primes, its exact balance
would give an abundance forbidden by the dyadic quotient gap. -/
theorem no_late_dyadic_block_balance {C : Finset ℕ} {h s Q A : ℕ}
    (hQodd : Odd Q) (hQgt : 1 < Q)
    (hC : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hLarge : ∀ p ∈ C, 127 < p)
    (hBalance : Q * ∏ p ∈ C, (p+1) = 2 ^ A * ∏ p ∈ C, p)
    (hh : 3 ≤ h) (hEven : Even h) (hmod : h % 3 = 2) (hs : 2*h ≤ s)
    (hLevel : (2^h+1)*Q = 2^(h+s)+1) : False := by
  obtain ⟨hClosed, hUnique, hNo3⟩ :=
    OMA.Erdos1052SuccessorExpansion.successor_graph_of_balance hC hBalance
  have hCne : C.Nonempty := by
    by_contra! hEmpty
    have hPure : Q = 2^A := by simpa [hEmpty] using hBalance
    cases A with
    | zero => simp at hPure; omega
    | succ B => exact hQodd.not_two_dvd_nat (hPure ▸ dvd_pow_self 2 (Nat.succ_ne_zero _))
  have hProd (p : ℕ) (hp : p ∈ C) : (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by
    have hpos : (0 : ℚ) < p := by exact_mod_cast (hC p hp).1.pos
    field_simp
  have hRat : (∏ p ∈ C, (1 + 1 / (p : ℚ))) = (2 : ℚ)^A / Q := by
    rw [Finset.prod_congr rfl hProd, Finset.prod_div_distrib]
    have hprod : (0 : ℚ) < ∏ p ∈ C, (p : ℚ) := by
      exact Finset.prod_pos (fun p hp => by exact_mod_cast (hC p hp).1.pos)
    have hqpos : (0 : ℚ) < Q := by exact_mod_cast (show 0 < Q by omega)
    rw [div_eq_div_iff hprod.ne' hqpos.ne', mul_comm]
    have hb := congrArg (fun n : ℕ => (n : ℚ)) hBalance
    push_cast at hb ⊢
    exact hb
  have hLow : (1 : ℚ) < (2 : ℚ)^A / Q := by
    rw [← hRat]
    obtain ⟨p, hp⟩ := hCne
    have hpos : (0 : ℚ) < p := by exact_mod_cast (hC p hp).1.pos
    exact (lt_add_of_pos_right (1 : ℚ) (one_div_pos.mpr hpos)).trans_le (single_factor_le_abundance hp)
  have hHigh : (2 : ℚ)^A / Q < 2 := by
    rw [← hRat]
    obtain ⟨L, hLC, hLeaf, hWeight⟩ := zero_charge_path_weight C hC hClosed hUnique hNo3
    have hGrow (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q ∈ L) (hlt : p < q) : 2*p+1 ≤ q := by
      obtain ⟨k, hk⟩ := hLeaf p hp
      obtain ⟨j, hj⟩ := hLeaf q hq
      have hkj : k < j := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        rw [← hk, ← hj]
        omega
      have hPow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show k+1 ≤ j by omega)
      rw [pow_succ, ← hk, ← hj] at hPow
      omega
    have htail := tail_bound L.card L 128 rfl (by decide) (fun p hp => hLarge p (hLC hp)) hGrow
    exact (hWeight.trans htail).trans_lt (by norm_num)
  exact no_zero_charge_at_level hh hEven hmod hs hLevel hC hClosed hUnique hNo3 hLow hHigh hRat


end OMA.Erdos1052Tower

open OMA.Erdos1052Tower (block_values block_singleton_weight_le_one late_blocks_mark_zero no_late_dyadic_block_balance)
open OMA.Erdos1052SuccessorExpansion (exists_finite_successor_balance)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro W hW
  dsimp only
  intro q hq hq127 _ hFits
  exfalso
  have hMul : ∀ g b c (x y : ℕ), x ≠ 0 → y ≠ 0 → W g b c (x*y) = W g b c x + W g b c y :=
    fun g b c => (hW g b c).2.2.1
  have hOdd := hq.odd_of_ne_two (by omega)
  obtain ⟨J, hLate⟩ := late_blocks_mark_zero W hMul hOdd hq.one_lt hFits 127
  let j := 2 * J
  let Q := (256 ^ (q ^ (j + 1)) + 1) / (256 ^ (q ^ j) + 1)
  obtain ⟨hQeq, hQgt, hQodd⟩ := block_values hOdd hq.one_lt j
  have hLateQ : W (fun p => if p ≤ 127 then 1 else 0) 0 1 Q = 0 := hLate j (by dsimp [j]; omega)
  have hMark (p : ℕ) : W (fun r => if p = r then 1 else 0) 0 0 Q ≤ 1 :=
    block_singleton_weight_le_one W hMul hOdd hq.one_lt hFits j p
  have hQ0 : Q ≠ 0 := by change 1 < Q at hQgt; omega
  obtain ⟨C, A, hC, hLarge, hBal⟩ := exists_finite_successor_balance hW hQ0 hLateQ hMark
  let h := 8 * q ^ j
  let s := h * (q-1)
  have hh : 3 ≤ h := by
    have hp : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    dsimp [h]
    omega
  have hEven : Even h := ⟨4 * q ^ j, by dsimp [h]; omega⟩
  have hqres : q % 3 = 1 ∨ q % 3 = 2 := by
    have h3q : ¬ 3 ∣ q := fun hd => (by omega : q ≠ 3)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
    have hz := Nat.dvd_iff_mod_eq_zero.not.mp h3q
    omega
  have hqpow : (q ^ j) % 3 = 1 := by
    have hp : (q^2) % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases hqres with he | he <;> simp [he]
    rw [show j = 2 * J from rfl, pow_mul, Nat.pow_mod, hp, one_pow]
    decide
  have hmod : h % 3 = 2 := by
    dsimp [h]
    rw [Nat.mul_mod, hqpow]
  have hs : 2 * h ≤ s := by
    simpa only [s, Nat.mul_comm 2 h] using Nat.mul_le_mul_left h (show 2 ≤ q - 1 by omega)
  have hPow (d : ℕ) : (2 : ℕ) ^ (8 * d) = 256 ^ d := by rw [pow_mul]; norm_num
  have hExp : 8 * q ^ (j+1) = h+s := by
    calc
      _ = h*q := by simp [h, pow_succ, mul_assoc]
      _ = _ := by
        have hde : q = 1 + (q-1) := by omega
        conv_lhs => rw [hde]
        simp [s, mul_add]
  have hLevel : (2^h+1)*Q = 2^(h+s)+1 := by
    rw [← hExp, hPow (q ^ (j+1))]
    change (2^(8*q^j)+1)*Q = _
    rwa [hPow (q ^ j)]
  exact no_late_dyadic_block_balance hQodd hQgt hC hLarge hBal hh hEven hmod hs hLevel
