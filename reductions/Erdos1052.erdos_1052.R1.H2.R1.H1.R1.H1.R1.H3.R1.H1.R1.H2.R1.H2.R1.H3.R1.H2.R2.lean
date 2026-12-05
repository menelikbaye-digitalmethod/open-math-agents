import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The prime-power layers of the odd cofactor have disjoint prime dependencies.
Each odd-numbered layer uses at least two units of ternary valuation in the
exponent-764 branch, and the three forced sources use three more units. -/

namespace OMA.Erdos1052Middle

open Finset

theorem add_one_pow_dvd {x d m : ℕ} (hdm : d ∣ m) (hm : Odd m) :
    x ^ d + 1 ∣ x ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hdm
  have hk : Odd k := (Nat.odd_mul.mp hm).2
  simpa only [one_pow, pow_mul] using hk.nat_add_dvd_pow_add_pow (x ^ d) 1

end OMA.Erdos1052Middle

namespace OMA.Erdos1052Middle

open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_sq S_abund facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)

/-- The source factors outside two and three have multiplicity at most one. -/
theorem binary_seed_squarefree {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h2 : ¬ 2 ∣ 2 ^ a + 1) (h3 : ¬ 3 ∣ 2 ^ a + 1)
    (hE : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p) : Squarefree (2 ^ a + 1) := by
  have hPr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(hP p hp).1, (hP p hp).2.1⟩
  obtain ⟨_, _, _, _, hSquare, _⟩ := facts hPr (prime_dvd_prime_pow (e := e) Nat.prime_three) hE
  refine Nat.squarefree_iff_prime_squarefree.mpr (fun q hq hsq => ?_)
  have hqd : q ∣ 2 ^ a + 1 := (dvd_mul_right q q).trans hsq
  have hq2 : q ≠ 2 := fun he => h2 (he ▸ hqd)
  have hq3 : q ∉ ({3} : Finset ℕ) := fun h => h3 (Finset.mem_singleton.mp h ▸ hqd)
  exact hSquare q hq hq2 hq3 hsq

end OMA.Erdos1052Middle

namespace OMA.Erdos1052Middle

open Finset

/-- One positive Euler factor is bounded above by the whole abundance product. -/
theorem single_factor_le_abundance {C : Finset ℕ} {q : ℕ} (hq : q ∈ C) :
    (1 : ℚ) + 1 / (q : ℚ) ≤ ∏ p ∈ C, (1 + 1 / (p : ℚ)) := by
  have h := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun p : ℕ => (1 : ℚ) + 1 / (p : ℚ)) (singleton_subset_iff.mpr hq)
    (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  simpa using h

end OMA.Erdos1052Middle

namespace OMA.Erdos1052Middle

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1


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

namespace OMA.Erdos1052Middle

open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_sq S_abund facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)

theorem mem_quotientComponent {P : Finset ℕ} {Q p : ℕ} : p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q ↔
    p ∈ P ∧ ∃ q ∈ Q.primeFactors,
      ReflTransGen (fun r s => r ∈ P ∧ s ∈ P ∧ s ∣ r + 1) q p := by
  classical
  exact @Finset.mem_filter ℕ _ (Classical.decPred _) P p

/-- A seed divisor with no ternary charge contributes an exact dyadic balance within
its own dependency component. -/
theorem quotient_component_dyadic_balance {a e Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hseed2 : ¬ 2 ∣ 2 ^ a + 1) (hseed3 : ¬ 3 ∣ 2 ^ a + 1)
    (hE : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : Q ∣ 2 ^ a + 1) (hQ : Q ≠ 0)
    (hzero : ∀ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, ¬ 3 ∣ p + 1) :
    ∃ A : ℕ, Q * ∏ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, (p + 1) =
      2 ^ A * ∏ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, p := by
  classical
  let C := (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q
  let F := Q * ∏ p ∈ C, (p + 1)
  have hsub : C ⊆ P := fun _ hp => (mem_quotientComponent.mp hp).1
  have hpC (p : ℕ) (hp : p ∈ C) := hP p (hsub hp)
  have hPr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hK := prime_dvd_prime_pow (e := e) Nat.prime_three
  obtain ⟨hChild, hSeed, _, _, _, _⟩ := facts hPr hK hE
  have hR (q : ℕ) (hq : q.Prime) (hdq : q ∣ Q) : q ∈ C := by
    have hqs := hdq.trans hd
    have hq2 : q ≠ 2 := fun he => hseed2 (he ▸ hqs)
    have hq3 : q ∉ ({3} : Finset ℕ) := by
      simpa using (show q ≠ 3 from fun he => hseed3 (he ▸ hqs))
    exact mem_quotientComponent.mpr ⟨hSeed q hq hq2 hq3 hqs,
      q, Nat.mem_primeFactors.mpr ⟨hq, hdq, hQ⟩, .refl⟩
  have hD (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) : q ∣ F ↔ q ∈ C := by
    constructor
    · intro h
      rcases hq.dvd_mul.mp h with hh | hh
      · exact hR q hq hh
      · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hh
        obtain ⟨hpP, r, hr, hpath⟩ := mem_quotientComponent.mp hp
        have hqP := hChild q hq hq2 (by simpa using hq3) p hpP hqp
        exact mem_quotientComponent.mpr ⟨hqP, r, hr, hpath.tail ⟨hpP, hqP, hqp⟩⟩
    · intro hqC
      obtain ⟨_, r, hr, hpath⟩ := mem_quotientComponent.mp hqC
      cases hpath with
      | refl => exact (Nat.dvd_of_mem_primeFactors hr).mul_right _
      | @tail p _ hpath hstep =>
        have hpC' := mem_quotientComponent.mpr ⟨hstep.1, r, hr, hpath⟩
        exact (hstep.2.2.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hpC')).mul_left _
  have hF : F ≠ 0 := mul_ne_zero hQ (prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p)
  have hFP : F ∣ (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) :=
    mul_dvd_mul (hd.mul_right _) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hsub)
  have h3F : ¬ 3 ∣ F := by
    intro hv
    rcases Nat.prime_three.dvd_mul.mp hv with h | h
    · exact hseed3 (h.trans hd)
    · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
      exact hzero p hp hdp
  have hP0 : (∏ p ∈ C, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hpC p hp).1.ne_zero)
  refine ⟨F.factorization 2, Nat.eq_of_factorization_eq hF (mul_ne_zero (by positivity) hP0) ?_⟩
  intro q
  change F.factorization q = (2 ^ F.factorization 2 * ∏ p ∈ C, p).factorization q
  by_cases hq : q.Prime
  · have hProd : (∏ p ∈ C, p).factorization q = if q ∈ C then 1 else 0 := by
      rw [Nat.factorization_prod_apply (fun p hp => (hpC p hp).1.ne_zero)]
      calc
        _ = ∑ p ∈ C, if p = q then 1 else 0 := Finset.sum_congr rfl fun p hp => by
          rw [(hpC p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    rw [Nat.factorization_mul (by positivity) hP0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_apply, hProd]
    by_cases hq2 : q = 2
    · subst q
      have hn : 2 ∉ C := fun hp => (hpC 2 hp).2.1 rfl
      simp [hn]
    by_cases hq3 : q = 3
    · subst q
      have hn : 3 ∉ C := fun hp => (hpC 3 hp).2.2 rfl
      simp [hn, Nat.factorization_eq_zero_of_not_dvd h3F]
    have heq : F.factorization q = if q ∈ C then 1 else 0 := by
      by_cases hm : q ∈ C
      · rw [if_pos hm]
        have hlo := hq.factorization_pos_of_dvd hF ((hD q hq hq2 hq3).mpr hm)
        have hhi : ¬ 2 ≤ F.factorization q := by
          intro htwo
          have hsq := (hq.pow_dvd_iff_le_factorization hF).mpr htwo
          exact S_sq hPr hK hE hq hq2 (by simpa using hq3)
            (by simpa only [pow_two] using hsq.trans hFP)
        omega
      · exact if_neg hm ▸ Nat.factorization_eq_zero_of_not_dvd (hm ∘ (hD q hq hq2 hq3).mp)
    simp [Ne.symm hq2, heq]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- Each eligible quotient in the two-power seed forces a vertex contributing a factor of three. -/
theorem quotient_component_has_charge {a e Q h s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hseed2 : ¬ 2 ∣ 2 ^ a + 1) (hseed3 : ¬ 3 ∣ 2 ^ a + 1)
    (hE : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : Q ∣ 2 ^ a + 1) (hQ : 1 < Q)
    (hh : 3 ≤ h) (hEven : Even h) (hmod : h % 3 = 2) (hs : 2 * h ≤ s)
    (hQeq : (2 ^ h + 1) * Q = 2 ^ (h + s) + 1) :
    ∃ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, 3 ∣ p + 1 := by
  by_contra! hz
  obtain ⟨A, hA⟩ := quotient_component_dyadic_balance hP hseed2 hseed3 hE hd (by omega) hz
  let C := (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q
  have hsub : C ⊆ P := fun _ hp => (mem_quotientComponent.mp hp).1
  have hpC (p : ℕ) (hp : p ∈ C) := hP p (hsub hp)
  have hPr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hK := prime_dvd_prime_pow (e := e) Nat.prime_three
  obtain ⟨hChild, hSeed, hUnique, _, _, _⟩ := facts hPr hK hE
  have hCl : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ C := by
    intro p hp q hq hq2 hq3 hqd
    obtain ⟨hpP, r, hr, hpath⟩ := mem_quotientComponent.mp hp
    have hqP := hChild q hq hq2 (by simpa using hq3) p hpP hqd
    exact mem_quotientComponent.mpr ⟨hqP, r, hr, hpath.tail ⟨hpP, hqP, hqd⟩⟩
  have hProdPos : 0 < ∏ p ∈ C, p := prod_pos (fun p hp => (hpC p hp).1.pos)
  have hProdRat (p : ℕ) (hp : p ∈ C) : (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by
    have h : (0 : ℚ) < p := by exact_mod_cast (hpC p hp).1.pos
    field_simp
  have hR : (∏ p ∈ C, (1 + 1 / (p : ℚ))) =
      ((∏ p ∈ C, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ C, p : ℕ) : ℚ) := by
    rw [Finset.prod_congr rfl hProdRat, Finset.prod_div_distrib]
    push_cast
    rfl
  have hQpos : (0 : ℚ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hPpos : (0 : ℚ) < (∏ p ∈ C, p : ℕ) := by exact_mod_cast hProdPos
  have hExact : (∏ p ∈ C, (1 + 1 / (p : ℚ))) = (2 : ℚ) ^ A / Q := by
    rw [hR, div_eq_div_iff hPpos.ne' hQpos.ne', mul_comm]
    exact_mod_cast hA
  have hlo : (1 : ℚ) < (2 : ℚ) ^ A / Q := by
    rw [← hExact]
    have hq := Nat.minFac_prime (n := Q) (by omega)
    have hdq := Nat.minFac_dvd Q
    have hqs := hdq.trans hd
    have hq2 : Q.minFac ≠ 2 := fun he => hseed2 (he ▸ hqs)
    have hq3 : Q.minFac ∉ ({3} : Finset ℕ) := by
      simpa using (show Q.minFac ≠ 3 from fun he => hseed3 (he ▸ hqs))
    have hmem : Q.minFac ∈ C := mem_quotientComponent.mpr ⟨hSeed _ hq hq2 hq3 hqs,
      _, Nat.mem_primeFactors.mpr ⟨hq, hdq, by omega⟩, .refl⟩
    have hqp : (0 : ℚ) < Q.minFac := by exact_mod_cast hq.pos
    exact (lt_add_of_pos_right (1 : ℚ) (one_div_pos.mpr hqp)).trans_le
      (single_factor_le_abundance hmem)
  have hhi : (2 : ℚ) ^ A / Q < 2 := by
    rw [← hExact, hR, div_lt_iff₀ hPpos]
    exact_mod_cast S_abund hPr (by positivity) (by omega : 3 ^ e ≤ 1 + 3 ^ e) hE hsub
  apply no_zero_charge_at_level hh hEven hmod hs hQeq hpC hCl ?_ hz hlo hhi hExact
  intro q hq p hp p' hp' hd hd'
  exact hUnique q (hpC q hq).1 (hpC q hq).2.1 (by simpa using (hpC q hq).2.2)
    p (hsub hp) p' (hsub hp') hd hd'

/-- Coprime divisors of the seed lead to disjoint sets of descendants, since a seed
root cannot have a parent and every other vertex has at most one parent. -/
theorem quotient_components_disjoint {a e Q R : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hE : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hQ : Q ∣ 2 ^ a + 1) (hR : R ∣ 2 ^ a + 1) (hcop : Q.Coprime R) :
    Disjoint ((fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q) ((fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P R) := by
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(hP p hp).1, (hP p hp).2.1⟩
  obtain ⟨_, _, hUnique, hRoot, _, _⟩ := facts hp
    (prime_dvd_prime_pow (e := e) Nat.prime_three) hE
  let step := fun p q => p ∈ P ∧ q ∈ P ∧ q ∣ p + 1
  have hStart (p q : ℕ) (hq : q ∣ 2 ^ a + 1) (hs : step p q) : False :=
    hRoot q (hP q hs.2.1).1 (hP q hs.2.1).2.1 (by simpa using (hP q hs.2.1).2.2)
      hq p hs.1 hs.2.2
  have hPrev (p r q : ℕ) (hs : step p q) (hr : step r q) : p = r :=
    hUnique q (hP q hs.2.1).1 (hP q hs.2.1).2.1 (by simpa using (hP q hs.2.1).2.2)
      p hs.1 r hr.1 hs.2.2 hr.2.2
  apply Finset.disjoint_left.mpr
  intro q hql hqr
  obtain ⟨hqP, p, hp0, hpl⟩ := mem_quotientComponent.mp hql
  obtain ⟨hqP', r, hr0, hpr⟩ := mem_quotientComponent.mp hqr
  change ReflTransGen step p q at hpl
  change ReflTransGen step r q at hpr
  clear hql hqr hqP hqP'
  induction hpl with
  | refl =>
    cases hpr with
    | refl =>
      have h := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp0) (Nat.dvd_of_mem_primeFactors hr0)
      rw [show Q.gcd R = 1 from hcop] at h
      exact (Nat.prime_of_mem_primeFactors hp0).not_dvd_one h
    | @tail x _ _ htail =>
      exact hStart _ _ ((Nat.dvd_of_mem_primeFactors hp0).trans hQ) htail
  | @tail x q _ htail ih =>
    cases hpr with
    | refl => exact hStart _ _ ((Nat.dvd_of_mem_primeFactors hr0).trans hR) htail
    | @tail y _ hpath htail' =>
      exact ih ((hPrev _ _ _ htail htail').symm ▸ hpath)

end OMA.Erdos1052Middle

namespace OMA.Erdos1052Middle

open Finset

private theorem two_pow_eight_mul (d : ℕ) : (2 : ℕ) ^ (8 * d) = 256 ^ d := by
  rw [pow_mul]
  norm_num

theorem level_eq {l k : ℕ} (hlo : Odd l) :
    (2 ^ (8 * l ^ k) + 1) * (fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) l k = 2 ^ (8 * l ^ (k + 1)) + 1 := by
  dsimp only
  apply Nat.mul_div_cancel'
  simp only [two_pow_eight_mul]
  exact add_one_pow_dvd (pow_dvd_pow l (by omega)) (hlo.pow)

theorem level_gt_one {l k : ℕ} (hlo : Odd l) (hl : 1 < l) : 1 < (fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) l k := by
  have hpow : l ^ k < l ^ (k + 1) := (Nat.pow_lt_pow_iff_right hl).mpr (by omega)
  have hseed : 2 ^ (8 * l ^ k) < 2 ^ (8 * l ^ (k + 1)) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  by_contra! hcon
  have h := Nat.mul_le_mul_left (2 ^ (8 * l ^ k) + 1) hcon
  rw [level_eq hlo, mul_one] at h
  omega

theorem level_seed_dvd {l j m : ℕ} (hm : Odd m) (hd : l ^ j ∣ m) :
    2 ^ (8 * l ^ j) + 1 ∣ 2 ^ (8 * m) + 1 := by
  simp only [two_pow_eight_mul]
  exact add_one_pow_dvd hd hm

theorem level_quotient_dvd {l k m : ℕ} (hlo : Odd l) (hm : Odd m) (hd : l ^ (k + 1) ∣ m) :
    (fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) l k ∣ 2 ^ (8 * m) + 1 := by
  have h : (fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) l k ∣ 2 ^ (8 * l ^ (k + 1)) + 1 :=
    level_eq hlo ▸ dvd_mul_left _ _
  exact h.trans (level_seed_dvd hm hd)

end OMA.Erdos1052Middle

namespace OMA.Erdos1052Middle

open Finset

private theorem pow_neg_eq_one_iff {q d : ℕ} (hodd : Odd d) :
    (-(256 : ZMod q)) ^ d = 1 ↔ q ∣ 2 ^ (8 * d) + 1 := by
  rw [two_pow_eight_mul, ← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, hodd.neg_pow]
  constructor <;> intro h <;> linear_combination -h

/-- A prime dividing a level has an order equal to its exact prime-power index. -/
theorem order_of_level_prime {l k q m : ℕ} (hl : l.Prime) (hlo : Odd l) (hm : Odd m)
    (hd : l ^ (k + 1) ∣ m) (hSquare : Squarefree (2 ^ (8 * m) + 1))
    (hq : q.Prime) (hqQ : q ∣ (fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) l k) :
    orderOf (-(256 : ZMod q)) = l ^ (k + 1) := by
  have hnum : q ∣ 2 ^ (8 * l ^ (k + 1)) + 1 := by rw [← level_eq hlo]; exact hqQ.mul_left _
  have hden : ¬ q ∣ 2 ^ (8 * l ^ k) + 1 := by
    intro hqden
    apply (Nat.squarefree_iff_prime_squarefree.mp hSquare) q hq
    have hdiv := mul_dvd_mul hqden hqQ
    rw [level_eq hlo] at hdiv
    exact hdiv.trans (level_seed_dvd hm hd)
  let z : ZMod q := -(256 : ZMod q)
  have hYes : orderOf z ∣ l ^ (k + 1) :=
    orderOf_dvd_of_pow_eq_one ((pow_neg_eq_one_iff hlo.pow).mpr hnum)
  have hNo : ¬ orderOf z ∣ l ^ k := fun he =>
    hden ((pow_neg_eq_one_iff hlo.pow).mp (orderOf_dvd_iff_pow_eq_one.mp he))
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hl).mp hYes
  have hJ : j = k + 1 := by
    by_contra hne
    apply hNo
    rw [he]
    exact pow_dvd_pow l (by omega)
  exact he.trans (congrArg (l ^ ·) hJ)

/-- Distinct prime-power indices give coprime seed quotients. -/
theorem coprime_levels {l r k j m : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hlo : Odd l) (hro : Odd r) (hm : Odd m)
    (hdL : l ^ (k + 1) ∣ m) (hdR : r ^ (j + 1) ∣ m)
    (hSquare : Squarefree (2 ^ (8 * m) + 1))
    (hne : l ≠ r ∨ k ≠ j) : ((fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) l k).Coprime ((fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) r j) := by
  refine Nat.coprime_of_dvd fun q hq hdQ hdR' => ?_
  have ho1 := order_of_level_prime hl hlo hm hdL hSquare hq hdQ
  have ho2 := order_of_level_prime hr hro hm hdR hSquare hq hdR'
  have hpow := ho1.symm.trans ho2
  have hlr : l = r := (Nat.prime_dvd_prime_iff_eq hl hr).mp <|
    hl.dvd_of_dvd_pow (hpow ▸ (dvd_pow_self l (by omega : k + 1 ≠ 0)))
  subst r
  have hkj : k = j := by
    have h := Nat.pow_right_injective hl.one_lt hpow
    omega
  exact hne.elim (fun h => h rfl) (fun h => h hkj)

end OMA.Erdos1052Middle

namespace OMA.Erdos1052Middle

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (B_anti B_step exists_child mersenne_bound one_add_le_B path_bound two_mul_le)

private theorem nineteen_le_of_five_dvd_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 5 ∣ p + 1) : 19 ≤ p := by
  have hpOdd : p % 2 = 1 := (Nat.odd_iff.mp (hp.odd_of_ne_two hp2))
  by_contra! hlt
  have hpLo := hp.two_le
  have hc : p = 9 := by omega
  subst p
  norm_num at hp

/-- With at most one vertex contributing a factor of `3` and without `7`,
the successor component's abundance product is strictly below `3/2`. -/
theorem single_charged_vertex_abundance_lt_three_halves (C : Finset ℕ)
    (hC : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h7 : 7 ∉ C)
    (hClosed : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ C)
    (hUnique : ∀ q ∈ C, ∀ p ∈ C, ∀ p' ∈ C, q ∣ p + 1 → q ∣ p' + 1 → p = p')
    (hCard : (C.filter (fun p => 3 ∣ p + 1)).card ≤ 1) :
    (∏ p ∈ C, (1 + 1 / (p : ℚ))) < 3 / 2 := by
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  let B := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let β := fun p : ℕ => if p = 3 ∨ p = 7 then (1 : ℚ) else if p = 5 then 4 / 3 else B p
  have hβ (p : ℕ) (hp : p ∈ C) (h5 : p ≠ 5) : β p = B p := by
    simp [β, (hC p hp).2.2, (show p ≠ 7 from fun he => h7 (he ▸ hp)), h5]
  have hβ5 : β 5 = 4 / 3 := by simp [β]
  have hBounds (p : ℕ) (hp : p ∈ C) : 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ B p := by
    by_cases h : p = 5
    · subst p
      rw [hβ5]
      norm_num [B]
    · rw [hβ p hp h]
      exact ⟨one_add_le_B (hC p hp).1.two_le, le_rfl⟩
  have hPos (p : ℕ) (hp : p ∈ C) : 0 < β p :=
    (by positivity : (0 : ℚ) < 1 + 1 / (p : ℚ)).trans_le (hBounds p hp).1
  have hEdge (p : ℕ) (hp : p ∈ C) (hc : g p ∈ C) : (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p) := by
    by_cases h5 : g p = 5
    · rw [h5, hβ5]
      have hp19 := nineteen_le_of_five_dvd_succ (hC p hp).1 (hC p hp).2.1
        (h5 ▸ (hg p).1)
      have hB19 : β p ≤ (10 / 9 : ℚ) := by
        exact (hBounds p hp).2.trans (by
          have h := B_anti (a := 19) (by decide) hp19
          norm_num at h
          exact h)
      calc
        _ ≤ (1 + 1 / (5 : ℚ)) * (10 / 9 : ℚ) := mul_le_mul_of_nonneg_left hB19 (by norm_num)
        _ = 4 / 3 := by norm_num
    · rw [hβ (g p) hc h5]
      calc
        _ ≤ (1 + 1 / ((g p : ℕ) : ℚ)) * B p := mul_le_mul_of_nonneg_left (hBounds p hp).2 (by positivity)
        _ ≤ B (g p) := B_step (hC _ hc).1.two_le
          (two_mul_le (hC _ hc).1 (hC _ hc).2.1 (hC p hp).1 (hC p hp).2.1 (hg p).1)
  let L := C.filter (fun p => g p ∉ C)
  have hPath := path_bound g β C.card C rfl (fun p hp => (hC p hp).1.pos)
    (fun p hp hc => by
      have h := two_mul_le (hC _ hc).1 (hC _ hc).2.1 (hC p hp).1 (hC p hp).2.1 (hg p).1
      have := (hC _ hc).1.two_le
      omega)
    (fun p hp p' hp' hc he => hUnique _ hc _ hp _ hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hBounds p hp).1) hEdge
  let D := L.filter (fun p => 3 ∣ p + 1)
  let M := L.filter (fun p => ¬ 3 ∣ p + 1)
  have hsD : D ⊆ C := (filter_subset _ _).trans (filter_subset _ _)
  have hsM : M ⊆ C := (filter_subset _ _).trans (filter_subset _ _)
  have hDcard : D.card ≤ 1 := (Finset.card_le_card (by
    intro p hp
    exact mem_filter.mpr ⟨hsD hp, (mem_filter.mp hp).2⟩)).trans hCard
  have hDβ : (∏ q ∈ D, β q) ≤ 4 / 3 := by
    rcases Nat.eq_zero_or_pos D.card with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]
      norm_num
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
      have hqC := hsD (hq.symm ▸ Finset.mem_singleton_self q)
      rw [hq, Finset.prod_singleton]
      by_cases he : q = 5
      · subst q
        exact hβ5.le
      · rw [hβ q hqC he]
        have hq7 : 7 ≤ q := by
          have hqPrime := (hC q hqC).1
          have hq2 := hqPrime.two_le
          have hodd := Nat.odd_iff.mp (hqPrime.odd_of_ne_two (hC q hqC).2.1)
          have hn3 := (hC q hqC).2.2
          omega
        have hb := B_anti (a := 7) (by decide) hq7
        norm_num at hb
        exact hb
  have hMersenne (q : ℕ) (hq : q ∈ M) : ∃ k, q + 1 = 2 ^ k := by
    obtain ⟨hqL, hq3⟩ := mem_filter.mp hq
    obtain ⟨hqC, hgq⟩ := mem_filter.mp hqL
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
        exact hq3 (hp3 ▸ hd)
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
  have hMβ : (∏ q ∈ M, β q) ≤ (32 / 30 : ℚ) * (128 / 126) * (2048 / 2047) := by
    have hb := mersenne_bound β M (fun q hq => (hC q (hsM hq)).1) hMersenne
      (fun q hq => ⟨hPos q (hsM hq), (hBounds q (hsM hq)).2⟩) (by norm_num [β, B])
    norm_num [β, B] at hb ⊢
    exact hb
  have hSplit : (∏ q ∈ D, β q) * (∏ q ∈ M, β q) = ∏ q ∈ L, β q :=
    Finset.prod_filter_mul_prod_filter_not L (fun p => 3 ∣ p + 1) β
  have hMnonneg : 0 ≤ ∏ q ∈ M, β q := Finset.prod_nonneg (fun q hq => (hPos q (hsM hq)).le)
  calc
    _ ≤ ∏ q ∈ L, β q := hPath
    _ = (∏ q ∈ D, β q) * (∏ q ∈ M, β q) := hSplit.symm
    _ ≤ (4 / 3 : ℚ) * ((32 / 30) * (128 / 126) * (2048 / 2047)) :=
      mul_le_mul hDβ hMβ hMnonneg (by norm_num)
    _ < 3 / 2 := by norm_num

/-- The same abundance bound stated in terms of the total ternary valuation. -/
theorem one_charge_abundance_lt_three_halves (C : Finset ℕ)
    (hC : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h7 : 7 ∉ C)
    (hClosed : ∀ p ∈ C, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ C)
    (hUnique : ∀ q ∈ C, ∀ p ∈ C, ∀ p' ∈ C, q ∣ p + 1 → q ∣ p' + 1 → p = p')
    (hBudget : (∑ p ∈ C, (p + 1).factorization 3) ≤ 1) :
    (∏ p ∈ C, (1 + 1 / (p : ℚ))) < 3 / 2 := by
  apply single_charged_vertex_abundance_lt_three_halves C hC h7 hClosed hUnique
  let D := C.filter (fun p => 3 ∣ p + 1)
  calc
    D.card = ∑ p ∈ D, 1 := by simp
    _ ≤ ∑ p ∈ D, (p + 1).factorization 3 := by
      apply Finset.sum_le_sum
      intro p hp
      exact (Nat.prime_three.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ C, (p + 1).factorization 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ 1 := hBudget

end OMA.Erdos1052Middle

namespace OMA.Erdos1052Middle

open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_sq S_abund facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)

/-- The same component factorization as `quotient_component_dyadic_balance`,
retaining the full ternary exponent. -/
theorem quotient_component_ternary_balance {a e Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hseed2 : ¬ 2 ∣ 2 ^ a + 1) (hseed3 : ¬ 3 ∣ 2 ^ a + 1)
    (hE : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : Q ∣ 2 ^ a + 1) (hQ : Q ≠ 0) :
    let F := Q * ∏ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, (p + 1)
    F = 2 ^ F.factorization 2 * 3 ^ F.factorization 3 * ∏ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, p := by
  classical
  let C := (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q
  let F := Q * ∏ p ∈ C, (p + 1)
  have hsub : C ⊆ P := fun _ hp => (mem_quotientComponent.mp hp).1
  have hpC (p : ℕ) (hp : p ∈ C) := hP p (hsub hp)
  have hPr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hK := prime_dvd_prime_pow (e := e) Nat.prime_three
  obtain ⟨hChild, hSeed, _, _, _, _⟩ := facts hPr hK hE
  have hR (q : ℕ) (hq : q.Prime) (hdq : q ∣ Q) : q ∈ C := by
    have hqs := hdq.trans hd
    have hq2 : q ≠ 2 := fun he => hseed2 (he ▸ hqs)
    have hq3 : q ∉ ({3} : Finset ℕ) := by
      simpa using (show q ≠ 3 from fun he => hseed3 (he ▸ hqs))
    exact mem_quotientComponent.mpr ⟨hSeed q hq hq2 hq3 hqs,
      q, Nat.mem_primeFactors.mpr ⟨hq, hdq, hQ⟩, .refl⟩
  have hD (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) : q ∣ F ↔ q ∈ C := by
    constructor
    · intro h
      rcases hq.dvd_mul.mp h with hh | hh
      · exact hR q hq hh
      · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hh
        obtain ⟨hpP, r, hr, hpath⟩ := mem_quotientComponent.mp hp
        have hqP := hChild q hq hq2 (by simpa using hq3) p hpP hqp
        exact mem_quotientComponent.mpr ⟨hqP, r, hr, hpath.tail ⟨hpP, hqP, hqp⟩⟩
    · intro hqC
      obtain ⟨_, r, hr, hpath⟩ := mem_quotientComponent.mp hqC
      cases hpath with
      | refl => exact (Nat.dvd_of_mem_primeFactors hr).mul_right _
      | @tail p _ hpath hstep =>
        have hpC' := mem_quotientComponent.mpr ⟨hstep.1, r, hr, hpath⟩
        exact (hstep.2.2.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hpC')).mul_left _
  have hF : F ≠ 0 := mul_ne_zero hQ (prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p)
  have hFP : F ∣ (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) :=
    mul_dvd_mul (hd.mul_right _) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hsub)
  have hP0 : (∏ p ∈ C, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hpC p hp).1.ne_zero)
  refine Nat.eq_of_factorization_eq hF (mul_ne_zero (by positivity) hP0) ?_
  intro q
  change F.factorization q =
    (2 ^ F.factorization 2 * 3 ^ F.factorization 3 * ∏ p ∈ C, p).factorization q
  by_cases hq : q.Prime
  · have hProd : (∏ p ∈ C, p).factorization q = if q ∈ C then 1 else 0 := by
      rw [Nat.factorization_prod_apply (fun p hp => (hpC p hp).1.ne_zero)]
      calc
        _ = ∑ p ∈ C, if p = q then 1 else 0 := Finset.sum_congr rfl fun p hp => by
          rw [(hpC p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    rw [Nat.factorization_mul (by positivity) hP0, Finsupp.add_apply,
      Nat.factorization_mul (a := 2 ^ F.factorization 2) (b := 3 ^ F.factorization 3)
        (by positivity) (by positivity), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply, hProd]
    by_cases hq2 : q = 2
    · subst q
      have hn : 2 ∉ C := fun hp => (hpC 2 hp).2.1 rfl
      simp [hn]
    by_cases hq3 : q = 3
    · subst q
      have hn : 3 ∉ C := fun hp => (hpC 3 hp).2.2 rfl
      simp [hn]
    have heq : F.factorization q = if q ∈ C then 1 else 0 := by
      by_cases hm : q ∈ C
      · rw [if_pos hm]
        have hlo := hq.factorization_pos_of_dvd hF ((hD q hq hq2 hq3).mpr hm)
        have hhi : ¬ 2 ≤ F.factorization q := by
          intro htwo
          have hsq := (hq.pow_dvd_iff_le_factorization hF).mpr htwo
          exact S_sq hPr hK hE hq hq2 (by simpa using hq3)
            (by simpa only [pow_two] using hsq.trans hFP)
        omega
      · exact if_neg hm ▸ Nat.factorization_eq_zero_of_not_dvd (hm ∘ (hD q hq hq2 hq3).mp)
    simp [Ne.symm hq2, Ne.symm hq3, heq]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- A dyadic quotient with one factor of three and abundance between one and
two has dyadic exponent exactly one less than the difference of levels. -/
theorem ternary_quotient_gap {h s Q A : ℕ} (hh : 3 ≤ h) (hs : 2 * h ≤ s)
    (hQ : (2 ^ h + 1) * Q = 2 ^ (h + s) + 1)
    (hlo : (1 : ℚ) < (2 : ℚ) ^ A * 3 / Q)
    (hhi : (2 : ℚ) ^ A * 3 / Q < 2) :
    A + 1 = s ∧ (3 / 2 : ℚ) < (2 : ℚ) ^ A * 3 / Q := by
  let X := (2 : ℚ) ^ h
  let W := (2 : ℚ) ^ s
  have hX : 8 ≤ X := by
    change (8 : ℚ) ≤ (2 : ℚ) ^ h
    calc
      (8 : ℚ) = 2 ^ (3 : ℕ) := by norm_num
      _ ≤ _ := pow_right_mono₀ (by norm_num) hh
  have hW : 1 < W := one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (by omega)
  have hQ' : (X + 1) * Q = X * W + 1 := by
    simpa only [X, W, pow_add, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      using (congrArg (fun n : ℕ => (n : ℚ)) hQ)
  have hq0n : 0 < Q := by
    by_contra! hn
    simp [show Q = 0 by omega] at hQ
  have hq0 : (0 : ℚ) < Q := by exact_mod_cast hq0n
  have hx0 : 0 < X + 1 := by linarith
  have hQW : (Q : ℚ) < W := by
    apply (mul_lt_mul_iff_right₀ hx0).mp
    rw [hQ', add_mul, one_mul]
    linarith only [hW]
  have hthreeW : 3 * W < 4 * (Q : ℚ) := by
    apply (mul_lt_mul_iff_right₀ hx0).mp
    rw [mul_left_comm (X + 1) 4, hQ']
    have haux : 0 ≤ (X - 3) * W := mul_nonneg (by linarith) (by linarith)
    nlinarith only [haux]
  have hQA : (Q : ℚ) < (2 : ℚ) ^ A * 3 := by
    simpa only [one_mul] using (lt_div_iff₀ hq0).mp hlo
  have hAQ : (2 : ℚ) ^ A * 3 < 2 * (Q : ℚ) := (div_lt_iff₀ hq0).mp hhi
  have hEq : A + 1 = s := by
    apply le_antisymm
    · by_contra! h
      have hp : W ≤ (2 : ℚ) ^ A := pow_right_mono₀ (by norm_num) (by omega)
      linarith only [hAQ, hQW, hp, hW]
    · by_contra! h
      have hp : (2 : ℚ) ^ (A + 2) ≤ W :=
        pow_right_mono₀ (by norm_num) (by omega)
      rw [pow_add, show (2 : ℚ) ^ (2 : ℕ) = 4 by norm_num] at hp
      linarith only [hQA, hthreeW, hp]
  refine ⟨hEq, (lt_div_iff₀ hq0).mpr ?_⟩
  have hW2 : W = (2 : ℚ) ^ A * 2 := by dsimp only [W]; rw [← hEq, pow_succ]
  linarith only [hQW, hW2]

private theorem abundance_eq_product_ratios {C : Finset ℕ}
    (hpos : ∀ p ∈ C, 0 < p) :
    (∏ p ∈ C, (1 + 1 / (p : ℚ))) =
      ((∏ p ∈ C, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ C, p : ℕ) : ℚ) := by
  have hEuler (p : ℕ) (hp : p ∈ C) : (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by
    have h : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  rw [Finset.prod_congr rfl hEuler, Finset.prod_div_distrib]
  push_cast
  rfl

/-- For a nontrivial seed divisor the abundance in its full balance component is
strictly between one and two. -/
theorem component_abundance_bounds {a e Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hseed2 : ¬ 2 ∣ 2 ^ a + 1) (hseed3 : ¬ 3 ∣ 2 ^ a + 1)
    (hE : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : Q ∣ 2 ^ a + 1) (hQ : 1 < Q) :
    let w := ∏ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, (1 + 1 / (p : ℚ))
    1 < w ∧ w < 2 := by
  let C := (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q
  let q := Q.minFac
  have hsub : C ⊆ P := fun _ hp => (mem_quotientComponent.mp hp).1
  have hPr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hK := prime_dvd_prime_pow (e := e) Nat.prime_three
  obtain ⟨_, hSeed, _, _, _, _⟩ := facts hPr hK hE
  have hqp : q.Prime := Nat.minFac_prime hQ.ne'
  have hqd : q ∣ Q := Nat.minFac_dvd Q
  have hqs := hqd.trans hd
  have hq2 : q ≠ 2 := fun he => hseed2 (he ▸ hqs)
  have hq3 : q ∉ ({3} : Finset ℕ) := by
    simpa using (show q ≠ 3 from fun he => hseed3 (he ▸ hqs))
  have hqC : q ∈ C := mem_quotientComponent.mpr ⟨hSeed q hqp hq2 hq3 hqs,
    q, Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩, .refl⟩
  have hProdPos : 0 < ∏ p ∈ C, p := prod_pos (fun p hp => (hP p (hsub hp)).1.pos)
  change (1 : ℚ) < (∏ p ∈ C, (1 + 1 / (p : ℚ))) ∧ (∏ p ∈ C, (1 + 1 / (p : ℚ))) < 2
  constructor
  · have hqpos : (0 : ℚ) < q := by exact_mod_cast hqp.pos
    exact (lt_add_of_pos_right (1 : ℚ) (one_div_pos.mpr hqpos)).trans_le
      (single_factor_le_abundance hqC)
  · rw [abundance_eq_product_ratios (fun p hp => (hP p (hsub hp)).1.pos)]
    have hPpos : (0 : ℚ) < (∏ p ∈ C, p : ℕ) := by exact_mod_cast hProdPos
    rw [div_lt_iff₀ hPpos]
    exact_mod_cast S_abund hPr (by positivity) (by omega : 3 ^ e ≤ 1 + 3 ^ e) hE hsub

/-- A level component consuming exactly one factor of three has abundance
strictly greater than three halves. -/
theorem one_charge_abundance_gt_three_halves {a e Q h s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hseed2 : ¬ 2 ∣ 2 ^ a + 1) (hseed3 : ¬ 3 ∣ 2 ^ a + 1)
    (hE : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : Q ∣ 2 ^ a + 1) (hQ : 1 < Q)
    (hh : 3 ≤ h) (hs : 2 * h ≤ s)
    (hQeq : (2 ^ h + 1) * Q = 2 ^ (h + s) + 1)
    (hJ : (Q * ∏ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, (p + 1)).factorization 3 = 1) :
    (3 / 2 : ℚ) < ∏ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, (1 + 1 / (p : ℚ)) := by
  let C := (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q
  let F := Q * ∏ p ∈ C, (p + 1)
  have hsub : C ⊆ P := fun _ hp => (mem_quotientComponent.mp hp).1
  have hProdPos : 0 < ∏ p ∈ C, p := prod_pos (fun p hp => (hP p (hsub hp)).1.pos)
  have hExact : (∏ p ∈ C, (1 + 1 / (p : ℚ))) = (2 : ℚ) ^ F.factorization 2 * 3 / Q := by
    have h := quotient_component_ternary_balance hP hseed2 hseed3 hE hd (by omega)
    change F = 2 ^ F.factorization 2 * 3 ^ F.factorization 3 * ∏ p ∈ C, p at h
    change F.factorization 3 = 1 at hJ
    rw [hJ, pow_one] at h
    rw [abundance_eq_product_ratios (fun p hp => (hP p (hsub hp)).1.pos)]
    have hPpos : (0 : ℚ) < (∏ p ∈ C, p : ℕ) := by exact_mod_cast hProdPos
    have hQpos : (0 : ℚ) < Q := by exact_mod_cast (show 0 < Q by omega)
    rw [div_eq_div_iff hPpos.ne' hQpos.ne', mul_comm _ (Q : ℚ)]
    exact_mod_cast h
  have hBounds := component_abundance_bounds hP hseed2 hseed3 hE hd hQ
  change 1 < (∏ p ∈ C, (1 + 1 / (p : ℚ))) ∧ (∏ p ∈ C, (1 + 1 / (p : ℚ))) < 2 at hBounds
  rw [hExact] at hBounds
  change (3 / 2 : ℚ) < ∏ p ∈ C, (1 + 1 / (p : ℚ))
  rw [hExact]
  exact (ternary_quotient_gap hh hs hQeq hBounds.1 hBounds.2).2

/-- The ternary exponent is the sum of the corresponding exponents of the
successors when the root divisor itself is prime to three. -/
theorem component_ternary_exponent_eq_sum {Q : ℕ} {P : Finset ℕ}
    (hQ : Q ≠ 0) (h3 : ¬ 3 ∣ Q) :
    (Q * ∏ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, (p + 1)).factorization 3 =
      ∑ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, (p + 1).factorization 3 := by
  have hProd : (∏ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, (p + 1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  rw [Nat.factorization_mul hQ hProd, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h3, zero_add,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)]

end OMA.Erdos1052Middle

namespace OMA.Erdos1052Middle

open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)

/-- The zero and one possibilities are excluded by the two exact abundance gaps. -/
theorem quotient_component_cost_at_least_two {a e Q h s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hseed2 : ¬ 2 ∣ 2 ^ a + 1) (hseed3 : ¬ 3 ∣ 2 ^ a + 1)
    (hE : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : Q ∣ 2 ^ a + 1) (hQ : 1 < Q)
    (hh : 3 ≤ h) (hEven : Even h) (hmod : h % 3 = 2) (hs : 2 * h ≤ s)
    (hQeq : (2 ^ h + 1) * Q = 2 ^ (h + s) + 1) (h7 : 7 ∉ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q) :
    2 ≤ ∑ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q, (p + 1).factorization 3 := by
  let C := (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q
  have hsub : C ⊆ P := fun _ hp => (mem_quotientComponent.mp hp).1
  have hpC (p : ℕ) (hp : p ∈ C) := hP p (hsub hp)
  obtain ⟨p, hp, hp3⟩ := quotient_component_has_charge hP hseed2 hseed3 hE hd hQ hh hEven hmod hs hQeq
  have hpositive : 1 ≤ ∑ q ∈ C, (q+1).factorization 3 := by
    have h := (Nat.prime_three.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hp3
    exact h.trans (Finset.single_le_sum (f := fun q => (q+1).factorization 3)
      (fun _ _ => Nat.zero_le _) hp)
  by_contra! hSmall
  change (∑ q ∈ C, (q+1).factorization 3) < 2 at hSmall
  have hOne : (∑ q ∈ C, (q+1).factorization 3) = 1 := by omega
  have hQ3 : ¬ 3 ∣ Q := fun hz => hseed3 (hz.trans hd)
  have hJ := (component_ternary_exponent_eq_sum (P := P) (by omega : Q ≠ 0) hQ3).trans hOne
  have hLarge := one_charge_abundance_gt_three_halves hP hseed2 hseed3 hE hd hQ hh hs hQeq hJ
  have hPr (q : ℕ) (hq : q ∈ P) : q.Prime ∧ q ≠ 2 := ⟨(hP q hq).1, (hP q hq).2.1⟩
  have hK := prime_dvd_prime_pow (e := e) Nat.prime_three
  obtain ⟨hChild, _, hUnique, _, _, _⟩ := facts hPr hK hE
  have hCl : ∀ q ∈ C, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ q + 1 → r ∈ C := by
    intro q hq r hr hr2 hr3 hrd
    obtain ⟨hqP, v, hv, hpath⟩ := mem_quotientComponent.mp hq
    have hrP := hChild r hr hr2 (by simpa using hr3) q hqP hrd
    exact mem_quotientComponent.mpr ⟨hrP, v, hv, hpath.tail ⟨hqP, hrP, hrd⟩⟩
  have hUni : ∀ r ∈ C, ∀ q ∈ C, ∀ q' ∈ C, r ∣ q + 1 → r ∣ q' + 1 → q = q' := by
    intro r hr q hq q' hq' hdR hdR'
    exact hUnique r (hpC r hr).1 (hpC r hr).2.1 (by simpa using (hpC r hr).2.2)
      q (hsub hq) q' (hsub hq') hdR hdR'
  exact hLarge.not_ge (one_charge_abundance_lt_three_halves C hpC h7 hCl hUni hOne.le).le

end OMA.Erdos1052Middle

namespace OMA.Erdos1052Middle

open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)

private theorem base_dvd_middle_seed {m : ℕ} (hm : Odd m) : 257 ∣ 2 ^ (8*m) + 1 := by
  rw [pow_mul]
  change (2^8 + 1 : ℕ) ∣ (2^8)^m + 1
  simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow (x := (2 : ℕ)^8) (y := 1)

/-- The three fixed sources and the Mersenne prime seven lie outside this component. -/
theorem fixed_charge_set_outside_middle_component {m Q : ℕ} {P : Finset ℕ}
    (hm : Odd m) (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hE : (2 ^ (8*m) + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (8*m + 1) * 3 ^ 764 * ∏ p ∈ P, p)
    (hQ : Q ∣ 2 ^ (8*m) + 1) (hBase : Nat.Coprime 257 Q) :
    ({257,11,41} : Finset ℕ) ⊆ P ∧ Disjoint ({257,11,41} : Finset ℕ) ((fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q) ∧
      7 ∉ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q := by
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 :=
    ⟨(hP p h).1, by have := (hP p h).2; omega, by have := (hP p h).2; omega⟩
  have hPr (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(hp p h).1, (hp p h).2.1⟩
  have hK := prime_dvd_prime_pow (e := 764) Nat.prime_three
  obtain ⟨hChild, hSeed, hUnique, hRoot, _, _, hTSeed, hTNo⟩ := facts hPr hK hE
  have h257 : Nat.Prime 257 := by norm_num
  have h257d := base_dvd_middle_seed hm
  have h257P := hSeed 257 h257 (by decide) (by decide) h257d
  have h43P := hChild 43 (by norm_num) (by decide) (by decide) 257 h257P (by decide)
  have h11P := hChild 11 (by norm_num) (by decide) (by decide) 43 h43P (by decide)
  have h41 : Nat.Prime 41 := by norm_num
  have h41d := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.dvd_41_3_764
  have h41P := hTSeed 41 h41 (by decide) (by decide) h41d
  have h7d : 7 ∣ 41+1 := by decide
  have hNo41 : 41 ∉ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q := by
    intro h
    obtain ⟨_, q, hqQ, hpath⟩ := mem_quotientComponent.mp h
    cases hpath with
    | refl =>
      have hd := (Nat.dvd_of_mem_primeFactors hqQ).trans hQ
      exact S_sq hPr hK hE h41 (by decide) (by decide) ((mul_dvd_mul hd h41d).mul_right _)
    | tail _ hEdge => exact hTNo 41 h41 (by decide) (by decide) h41d _ hEdge.1 hEdge.2.2
  have hNo7 : 7 ∉ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P Q := by
    intro h
    obtain ⟨_, q, hqQ, hpath⟩ := mem_quotientComponent.mp h
    cases hpath with
    | refl =>
      have hd := (Nat.dvd_of_mem_primeFactors hqQ).trans hQ
      exact hRoot 7 (by norm_num) (by decide) (by decide) hd 41 h41P h7d
    | tail hPrevious hEdge =>
      have heq := hUnique 7 (by norm_num) (by decide) (by decide) _ hEdge.1 41 h41P hEdge.2.2 h7d
      exact hNo41 (heq ▸ mem_quotientComponent.mpr ⟨hEdge.1, q, hqQ, hPrevious⟩)
  let step := fun p q : ℕ => p ∈ P ∧ q ∈ P ∧ q ∣ p + 1
  have h257R : 257 ∈ (257:ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h257, dvd_rfl, by decide⟩
  have hPath43 : ReflTransGen step 257 43 :=
    ReflTransGen.single ⟨h257P, h43P, by decide⟩
  have h257C : 257 ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P 257 := mem_quotientComponent.mpr ⟨h257P,257,h257R,.refl⟩
  have h11C : 11 ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P 257 :=
    mem_quotientComponent.mpr ⟨h11P,257,h257R,hPath43.tail ⟨h43P,h11P,by decide⟩⟩
  have hDis := Finset.disjoint_left.mp (quotient_components_disjoint hp hE h257d hQ hBase)
  refine ⟨?_, Finset.disjoint_left.mpr ?_, hNo7⟩
  · intro p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact h257P
    · exact h11P
    · exact h41P
  · intro p h hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hDis h257C hC
    · exact hDis h11C hC
    · exact hNo41 hC

/-- Every prime-power quotient layer is separated from the base factor 257. -/
theorem base_coprime_middle_layer {l k b : ℕ} (hlo : Odd l) (hb : Odd b)
    (hd : l ^ (k+1) ∣ b) (hs : Squarefree (2 ^ (8*b) + 1)) :
    Nat.Coprime 257 ((fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) l k) := by
  have h257 : Nat.Prime 257 := by norm_num
  apply h257.coprime_iff_not_dvd.mpr
  intro hQ
  have hlow : 257 ∣ 2 ^ (8 * l ^ k) + 1 := base_dvd_middle_seed hlo.pow
  have hProd := mul_dvd_mul hlow hQ
  rw [level_eq hlo] at hProd
  exact (Nat.squarefree_iff_prime_squarefree.mp hs) 257 h257 (hProd.trans (level_seed_dvd hb hd))

end OMA.Erdos1052Middle

namespace OMA.Erdos1052WeightedBudget

open Finset

/-- Translate the prohibition from `budget_kernel3` to the valuation
sum over any subset of the support. -/
theorem ternary_valuation_sum_le {m e : ℕ} {P S : Finset ℕ}
    (hBudget : ∀ U : Finset ℕ, U ⊆ P →
      ¬ 3^(e+1) ∣ (2^m+1)*∏ p ∈ U, (p+1))
    (hS : S ⊆ P) :
    (2^m+1).factorization 3 + (∑ p ∈ S, (p+1).factorization 3) ≤ e := by
  have hFactors : ∀ p ∈ S, p+1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hProd : (∏ p ∈ S, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hFactors
  have hSeed : 2^m + 1 ≠ 0 := Nat.succ_ne_zero _
  have hValue : ((2^m+1)*∏ p ∈ S, (p+1)).factorization 3 =
      (2^m+1).factorization 3 + (∑ p ∈ S, (p+1).factorization 3) := by
    rw [Nat.factorization_mul hSeed hProd, Finsupp.add_apply, Nat.factorization_prod_apply hFactors]
  by_contra! h
  apply hBudget S hS
  apply (Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero hSeed hProd)).mpr
  rw [hValue]
  omega

/-- The fixed subset and all pairwise disjoint components charge once each
against the same ternary budget. Taking `T = ∅` leaves only the components. -/
theorem ternary_disjoint_component_sum_le {ι : Type*} {m e : ℕ}
    {P T : Finset ℕ} (I : Finset ι) (C : ι → Finset ℕ)
    (hBudget : ∀ U : Finset ℕ, U ⊆ P →
      ¬ 3^(e+1) ∣ (2^m+1)*∏ p ∈ U, (p+1))
    (hT : T ⊆ P) (hSub : ∀ i ∈ I, C i ⊆ P)
    (hDisjoint : (I : Set ι).PairwiseDisjoint C)
    (hTDisjoint : ∀ i ∈ I, Disjoint T (C i)) :
    (2^m+1).factorization 3 + ((∑ p ∈ T, (p+1).factorization 3) +
      (∑ i ∈ I, ∑ p ∈ C i, (p+1).factorization 3)) ≤ e := by
  have hUnion : T ∪ I.biUnion C ⊆ P := by
    apply union_subset hT
    intro p hp
    obtain ⟨i, hi, hpC⟩ := Finset.mem_biUnion.mp hp
    exact hSub i hi hpC
  have hFixedDisjoint : Disjoint T (I.biUnion C) :=
    (Finset.disjoint_biUnion_right T I C).mpr hTDisjoint
  have h := ternary_valuation_sum_le hBudget hUnion
  rw [Finset.sum_union hFixedDisjoint, Finset.sum_biUnion hDisjoint] at h
  exact h

/-- If all components spend at least `c` and the fixed subset spends at least
`b`, these costs alone must fit in the ternary budget. -/
theorem ternary_fixed_add_mul_card_le {ι : Type*} {m e b c : ℕ}
    {P T : Finset ℕ} (I : Finset ι) (C : ι → Finset ℕ)
    (hBudget : ∀ U : Finset ℕ, U ⊆ P →
      ¬ 3^(e+1) ∣ (2^m+1)*∏ p ∈ U, (p+1))
    (hT : T ⊆ P) (hSub : ∀ i ∈ I, C i ⊆ P)
    (hDisjoint : (I : Set ι).PairwiseDisjoint C)
    (hTDisjoint : ∀ i ∈ I, Disjoint T (C i))
    (hFixed : b ≤ ∑ p ∈ T, (p+1).factorization 3)
    (hCost : ∀ i ∈ I, c ≤ ∑ p ∈ C i, (p+1).factorization 3) :
    b+c*I.card ≤ e := by
  have hVal := ternary_disjoint_component_sum_le I C hBudget hT hSub hDisjoint hTDisjoint
  have hCount : c*I.card ≤ ∑ i ∈ I, ∑ p ∈ C i, (p+1).factorization 3 := by
    calc
      c*I.card = ∑ _i ∈ I, c := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hCost
  omega

/-- At exponent 764, charging twice per component with a reserve of three
permits at most 380 components. -/
theorem card_le_380_of_ternary_cost {ι : Type*} {m : ℕ} {P T : Finset ℕ}
    (I : Finset ι) (C : ι → Finset ℕ)
    (hBudget : ∀ U : Finset ℕ, U ⊆ P →
      ¬ 3^(764+1) ∣ (2^m+1)*∏ p ∈ U, (p+1))
    (hT : T ⊆ P) (hSub : ∀ i ∈ I, C i ⊆ P)
    (hDisjoint : (I : Set ι).PairwiseDisjoint C)
    (hTDisjoint : ∀ i ∈ I, Disjoint T (C i))
    (hFixed : 3 ≤ ∑ p ∈ T, (p+1).factorization 3)
    (hCost : ∀ i ∈ I, 2 ≤ ∑ p ∈ C i, (p+1).factorization 3) :
    I.card ≤ 380 := by
  have h := ternary_fixed_add_mul_card_le (e := 764) I C hBudget hT hSub
    hDisjoint hTDisjoint hFixed hCost
  omega

private theorem factorization_three_eq_one {n : ℕ} (hn : n ≠ 0) (h3 : 3 ∣ n)
    (h9 : ¬ 9 ∣ n) : n.factorization 3 = 1 := by
  have hLower := (Nat.prime_three.dvd_iff_one_le_factorization hn).mp h3
  have hUpper : ¬ 2 ≤ n.factorization 3 :=
    fun h => h9 ((Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr h)
  omega

/-- The three fixed primes for the middle branch reserve exactly three factors
of three. -/
theorem fixed_middle_ternary_cost :
    (∑ p ∈ ({257,11,41} : Finset ℕ), (p+1).factorization 3) = 3 := by
  have h257 : (257+1 : ℕ).factorization 3 = 1 :=
    factorization_three_eq_one (by decide) (by decide) (by decide)
  have h11 : (11+1 : ℕ).factorization 3 = 1 :=
    factorization_three_eq_one (by decide) (by decide) (by decide)
  have h41 : (41+1 : ℕ).factorization 3 = 1 :=
    factorization_three_eq_one (by decide) (by decide) (by decide)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h257, h11, h41]
  rfl


end OMA.Erdos1052WeightedBudget

namespace OMA.Erdos1052Middle

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

theorem prime_power_label_cost_at_least_two {m e l k : ℕ} {P : Finset ℕ}
    (hm : Odd m) (hl : l.Prime) (hlo : Odd l) (hl3 : l ≠ 3) (hld : l ^ (2 * k + 1) ∣ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h2 : ¬ 2 ∣ 2 ^ (8 * m) + 1) (h3 : ¬ 3 ∣ 2 ^ (8 * m) + 1)
    (hE : (2 ^ (8 * m) + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (8 * m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h7 : 7 ∉ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P ((fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) l (2 * k))) :
    2 ≤ ∑ p ∈ (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P ((fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) l (2 * k)), (p + 1).factorization 3 := by
  let h := 8 * l ^ (2 * k)
  let s := h * (l - 1)
  have hh : 3 ≤ h := by
    change 3 ≤ 8 * l ^ (2 * k)
    have : 1 ≤ l ^ (2 * k) := Nat.one_le_pow _ _ hl.pos
    omega
  have hEven : Even h := ⟨4 * l ^ (2 * k), by dsimp [h]; omega⟩
  have hmod : h % 3 = 2 := by
    have hlm : l % 3 = 1 ∨ l % 3 = 2 := by
      have hld3 := Nat.dvd_iff_mod_eq_zero.not.mp (fun hd : 3 ∣ l =>
        hl3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hl).mp hd).symm)
      omega
    have hlp : (l ^ 2) % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases hlm with he | he <;> simp [he]
    have hlpow : (l ^ (2 * k)) % 3 = 1 := by
      rw [pow_mul, Nat.pow_mod, hlp, one_pow]
      decide
    change (8 * l ^ (2 * k)) % 3 = 2
    rw [Nat.mul_mod, hlpow]
  have hs : 2 * h ≤ s := by
    have hsub : 2 ≤ l - 1 := by
      have hlo2 := Nat.odd_iff.mp hlo
      have := hl.two_le
      omega
    simpa only [s, Nat.mul_comm 2 h] using Nat.mul_le_mul_left h hsub
  have heq : 8 * l ^ (2 * k + 1) = h + s := by
    calc
      _ = h * l := by simp [h, pow_succ, mul_assoc]
      _ = _ := by
        have hde : l = 1 + (l - 1) := by have := hl.two_le; omega
        conv_lhs => rw [hde]
        simp [s, mul_add]
  have hQeq : (2 ^ h + 1) * (fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) l (2 * k) = 2 ^ (h + s) + 1 := by
    simpa only [← heq] using (level_eq (k := 2 * k) hlo)
  exact quotient_component_cost_at_least_two hP h2 h3 hE (level_quotient_dvd hlo hm hld)
    (level_gt_one hlo hl.one_lt) hh hEven hmod hs hQeq h7

/-- In the middle branch, each odd-numbered layer spends two factors of three.
Three further factors are already spent by the fixed sources. -/
theorem middle_odd_factor_count_le_760 {m : ℕ} {P : Finset ℕ}
    (hm : Odd m) (h3m : ¬ 3 ∣ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hE : (2 ^ (8 * m) + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (8 * m + 1) * 3 ^ 764 * ∏ p ∈ P, p) :
    (∑ l ∈ m.primeFactors, m.factorization l) ≤ 760 := by
  classical
  have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hm; omega
  have hpowers : (2 : ℕ) ^ (8 * m) = 256 ^ m := by rw [pow_mul]; norm_num
  have h2 : ¬ 2 ∣ (2 : ℕ) ^ (8 * m) + 1 := by
    rw [hpowers]
    have hc := (show (256 : ℕ) ≡ 0 [MOD 2] by decide).pow m
    rw [zero_pow hm0] at hc
    have hv : (256 ^ m + 1) % 2 = 1 := hc.add_right 1
    exact fun h => by rw [Nat.mod_eq_zero_of_dvd h] at hv; contradiction
  have h3 : ¬ 3 ∣ (2 : ℕ) ^ (8 * m) + 1 := by
    rw [hpowers]
    have hc := (show (256 : ℕ) ≡ 1 [MOD 3] by decide).pow m
    rw [one_pow] at hc
    have hv : (256 ^ m + 1) % 3 = 2 := hc.add_right 1
    exact fun h => by rw [Nat.mod_eq_zero_of_dvd h] at hv; contradiction
  have hSquare := binary_seed_squarefree hP h2 h3 hE
  have hP3 (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 < p := by
    obtain ⟨hPrime, hne2, hne3⟩ := hP p hp
    exact ⟨hPrime, by have := hPrime.two_le; omega⟩
  let I : Finset (Σ _ : ℕ, ℕ) := m.primeFactors.sigma fun l => range ((m.factorization l + 1) / 2)
  let T : Finset ℕ := {257,11,41}
  let C (i : Σ _ : ℕ, ℕ) := (fun (support : Finset ℕ) (seed : ℕ) =>
  @Finset.filter ℕ (fun p => ∃ q ∈ seed.primeFactors,
    Relation.ReflTransGen (fun r s => r ∈ support ∧ s ∈ support ∧ s ∣ r + 1) q p)
    (Classical.decPred _) support) P ((fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) i.1 (2*i.2))
  have hIndex (x : Σ _ : ℕ, ℕ) (hx : x ∈ I) :
      x.1.Prime ∧ Odd x.1 ∧ x.1 ≠ 3 ∧ x.1 ^ (2 * x.2 + 1) ∣ m := by
    obtain ⟨hmL, hk⟩ := mem_sigma.mp hx
    obtain ⟨hl, hld, _⟩ := Nat.mem_primeFactors.mp hmL
    have hlo := hl.odd_of_ne_two (fun he => hm.not_two_dvd_nat (he ▸ hld))
    have hl3 : x.1 ≠ 3 := fun he => h3m (he ▸ hld)
    have hk' := mem_range.mp hk
    exact ⟨hl, hlo, hl3, (hl.pow_dvd_iff_le_factorization hm0).mpr (by omega)⟩
  have hseed (x : Σ _ : ℕ, ℕ) (hx : x ∈ I) : (fun l k : ℕ => (2 ^ (8 * l ^ (k + 1)) + 1) / (2 ^ (8 * l ^ k) + 1)) x.1 (2*x.2) ∣ 2 ^ (8*m) + 1 :=
    level_quotient_dvd (hIndex x hx).2.1 hm (hIndex x hx).2.2.2
  have hFixed (x : Σ _ : ℕ, ℕ) (hx : x ∈ I) : Disjoint T (C x) ∧ 7 ∉ C x := by
    have hc := base_coprime_middle_layer (hIndex x hx).2.1 hm (hIndex x hx).2.2.2 hSquare
    exact (fixed_charge_set_outside_middle_component hm hP3 hE (hseed x hx) hc).2
  have hT : T ⊆ P := (fixed_charge_set_outside_middle_component (Q := 1) hm hP3 hE
    (one_dvd _) (Nat.coprime_one_right _)).1
  have hSub (x : Σ _ : ℕ, ℕ) (_ : x ∈ I) : C x ⊆ P :=
    fun _ hp => (mem_quotientComponent.mp hp).1
  have hDis : (I : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint C := by
    intro x hx y hy hne
    have hdiff : x.1 ≠ y.1 ∨ 2*x.2 ≠ 2*y.2 := by
      by_contra! he
      exact hne (Sigma.ext he.1 (heq_of_eq (show x.2 = y.2 by omega)))
    have hc := coprime_levels (hIndex x hx).1 (hIndex y hy).1 (hIndex x hx).2.1 (hIndex y hy).2.1
      hm (hIndex x hx).2.2.2 (hIndex y hy).2.2.2 hSquare hdiff
    exact quotient_components_disjoint hP hE (hseed x hx) (hseed y hy) hc
  have hCost (x : Σ _ : ℕ, ℕ) (hx : x ∈ I) : 2 ≤ ∑ p ∈ C x, (p + 1).factorization 3 := by
    obtain ⟨hl, hlo, hl3, hld⟩ := hIndex x hx
    exact prime_power_label_cost_at_least_two hm hl hlo hl3 hld hP h2 h3 hE (hFixed x hx).2
  have hP' (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hP3' : 3 ∉ P := fun h => (hP 3 h).2.2 rfl
  have hCard := OMA.Erdos1052WeightedBudget.card_le_380_of_ternary_cost I C
    (fun U hU hd => budget_kernel3 hP' hP3' hE hU hd) hT hSub hDis (fun x hx => (hFixed x hx).1)
    OMA.Erdos1052WeightedBudget.fixed_middle_ternary_cost.ge hCost
  have hI : I.card = ∑ l ∈ m.primeFactors, (m.factorization l + 1) / 2 := by
    simp [I, Finset.card_sigma]
  rw [hI] at hCard
  calc
    _ ≤ ∑ l ∈ m.primeFactors, 2 * ((m.factorization l + 1) / 2) :=
      Finset.sum_le_sum (by intro l _; omega)
    _ = 2 * (∑ l ∈ m.primeFactors, (m.factorization l + 1) / 2) := by rw [Finset.mul_sum]
    _ ≤ 760 := by omega

end OMA.Erdos1052Middle

namespace OMA.Erdos1052MiddleBudget

/-- The inherited index 24 excludes the prime 3 from the odd cofactor. -/
theorem middle_division {a : ℕ} (ha : a % 16 = 8) (h24 : a % 48 ≠ 24) :
    ∃ b : ℕ, a = 8 * b ∧ Odd b ∧ ¬ 3 ∣ b := by
  let u := a / 16
  let b := 2 * u + 1
  have hab : a = 8 * b := by
    have h := Nat.mod_add_div a 16
    rw [ha] at h
    dsimp [b, u]
    omega
  refine ⟨b, hab, ⟨u, rfl⟩, ?_⟩
  rintro ⟨v, hv⟩
  dsimp [b, u] at hab hv
  omega

end OMA.Erdos1052MiddleBudget

namespace OMA.Erdos1052MiddleBudget

open Finset

/-- Connect the odd-cofactor layer count to the exact unitary-perfect middle branch. -/
theorem middle_unitary_factor_count_le_760 {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 764)
    (ha : padicValNat 2 n % 16 = 8) (h24 : padicValNat 2 n % 48 ≠ 24) :
    let b := padicValNat 2 n / 8
    (∑ p ∈ b.primeFactors, b.factorization p) ≤ 760 := by
  obtain ⟨b, hb, hOdd, hb3⟩ := middle_division ha h24
  have hDiv : padicValNat 2 n / 8 = b := by omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3P : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  have hSimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hp1 := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hp2 : 2 ≤ n.factorization r := by omega
    have hd := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hp2
    exact hr3 ((hS r).mp ⟨hp, hr2, hd⟩)
  obtain ⟨hP, hE⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    hn h3P (by decide) hSimple
  have hP' (p : ℕ) (hp : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))) :
      p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    exact ⟨(hP p hp).1, (hP p hp).2, fun heq =>
      (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr heq)⟩
  rw [Nat.factorization_def n Nat.prime_two, hb, he] at hE
  dsimp only
  rw [hDiv]
  exact OMA.Erdos1052Middle.middle_odd_factor_count_le_760 hOdd hb3 hP' hE

end OMA.Erdos1052MiddleBudget

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2

open Finset

/- The prime-power and distinct-prime cases of the rough middle branch.

The odd cofactor `b = padicValNat 2 n / 8` has at most 760 prime factors
with multiplicity. In the pure prime-power case this makes the heights
a finite set. The remaining case has at least two different prime
divisors, whose interactions are absent from a single tower.
-/

private theorem le_pow_of_primeFactors_le {b Q M : ℕ} (hb : b ≠ 0) (hQ : 0 < Q)
    (hCap : (∑ q ∈ b.primeFactors, b.factorization q) ≤ M)
    (hBound : ∀ q ∈ b.primeFactors, q ≤ Q) : b ≤ Q^M := by
  calc
    b = ∏ q ∈ b.primeFactors, q^b.factorization q := Nat.prod_primeFactors_pow_factorization hb
    _ ≤ ∏ q ∈ b.primeFactors, Q^b.factorization q :=
      Finset.prod_le_prod' fun q hq => Nat.pow_le_pow_left (hBound q hq) _
    _ = Q^(∑ q ∈ b.primeFactors, b.factorization q) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ Q^M := Nat.pow_le_pow_right hQ hCap

/-- Bound the prime in a pure power at each of the finitely many possible heights. -/
def H1 : Prop :=
  ∀ j ∈ Finset.Icc 1 760,
    ∃ Q : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
      n.factorization 3 = 764 →
      padicValNat 2 n % 16 = 8 →
      padicValNat 2 n % 144 ≠ 72 →
      (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
          51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
          94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
          143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
        padicValNat 2 n % (2 * d) ≠ d) →
      (∀ D ∈ ({232, 248, 296, 344, 440, 536, 712, 776, 824, 968} : Finset ℕ), padicValNat 2 n % (2 * D) ≠ D) →
      (∀ q : ℕ, q.Prime → q ≤ 127 → ¬ q ∣ padicValNat 2 n / 8) →
      q.Prime → padicValNat 2 n / 8 = q^j → q ≤ Q

/-- Bound every prime in an odd cofactor with more than one distinct prime
divisor and at most 760 prime factors with multiplicity. -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 16 = 8 →
    padicValNat 2 n % 144 ≠ 72 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ D ∈ ({232, 248, 296, 344, 440, 536, 712, 776, 824, 968} : Finset ℕ), padicValNat 2 n % (2 * D) ≠ D) →
    (∀ q : ℕ, q.Prime → q ≤ 127 → ¬ q ∣ padicValNat 2 n / 8) →
    let b := padicValNat 2 n / 8
    2 ≤ b.primeFactors.card →
    (∑ q ∈ b.primeFactors, b.factorization q) ≤ 760 →
    ∀ q ∈ b.primeFactors, q ≤ Q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  intro hPure hMulti
  obtain ⟨Qmixed, hMixed⟩ := hMulti
  let J := Finset.Icc 1 760
  let B (j : ℕ) : ℕ := if hj : j ∈ J then (hPure j hj).choose else 0
  let Q := max 1 (max (J.sup B) Qmixed)
  have hQ : 0 < Q := lt_of_lt_of_le (by decide : 0 < (1:ℕ)) (le_max_left _ _)
  refine ⟨8*Q^760, ?_⟩
  intro n hn hs he ha ha72 hOld hNew hRough
  let a := padicValNat 2 n
  have h24 : a % 48 ≠ 24 := by
    apply hOld 24
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_self 24 _))))))
  obtain ⟨b, hab, hOdd, _⟩ := OMA.Erdos1052MiddleBudget.middle_division ha h24
  change a = 8*b at hab
  have hDiv : padicValNat 2 n / 8 = b := by change a/8 = b; omega
  have hCap : (∑ q ∈ b.primeFactors, b.factorization q) ≤ 760 := by
    simpa only [hDiv] using
      (OMA.Erdos1052MiddleBudget.middle_unitary_factor_count_le_760 hn hs he ha h24)
  have hb0 : b ≠ 0 := by
    obtain ⟨r, hr⟩ := hOdd
    omega
  change a ≤ _
  rw [hab]
  apply Nat.mul_le_mul_left 8
  by_cases hb1 : b = 1
  · rw [hb1]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hQ.ne')
  by_cases hpow : IsPrimePow b
  · obtain ⟨q, j, hq, hj, heq⟩ := (isPrimePow_nat_iff b).mp hpow
    have hj760 : j ≤ 760 := by
      rwa [← heq, Nat.primeFactors_prime_pow hj.ne' hq, Finset.sum_singleton,
        hq.factorization_pow, Finsupp.single_eq_same] at hCap
    have hjJ : j ∈ J := Finset.mem_Icc.mpr ⟨hj, hj760⟩
    have hqB : q ≤ B j := by
      simpa only [B, dif_pos hjJ] using
        (hPure j hjJ).choose_spec n q hn hs he ha ha72 hOld hNew hRough hq (hDiv.trans heq.symm)
    have hqQ : q ≤ Q := hqB.trans ((Finset.le_sup (f := B) hjJ).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
    apply le_pow_of_primeFactors_le hb0 hQ hCap
    intro r hr
    rw [← heq, Nat.primeFactors_prime_pow hj.ne' hq, Finset.mem_singleton] at hr
    exact hr.symm ▸ hqQ
  · have hcard : 2 ≤ b.primeFactors.card := by
      have hnotOne : b.primeFactors.card ≠ 1 :=
        fun h => hpow (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
      have hnotZero : b.primeFactors.card ≠ 0 := by
        intro hc
        exact (Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hc)).elim hb0 hb1
      omega
    have hMixed' := hMixed n hn hs he ha ha72 hOld hNew hRough
    dsimp only at hMixed'
    rw [hDiv] at hMixed'
    refine le_pow_of_primeFactors_le hb0 hQ hCap (fun q hq => ?_)
    exact (hMixed' hcard hCap q hq).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2
