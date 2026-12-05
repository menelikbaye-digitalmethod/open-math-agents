import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3
import Mathlib

/-!
# A fixed factorial denominator and a power-saving exceptional set

For each window length `L`, allow the sharp correction multiplier `C` from
`sharp_window_multiplier` in the divisibility `(m+L)!² ∣ C (2m)!`.
H2 asks for a set of these
left endpoints with upper growth exponent one. Its natural density may be zero.
H1 is independent: at the finitely many primes of `C`, the endpoints with too
few carries for the rising product obey a power saving. Together these give
arbitrarily large witnesses with multiplier one, so also the required
descending windows. Neither hypothesis asserts the existence of those windows.

The endpoint identity comes from the central-binomial recurrence, as in
@cheniverse's Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R1. Its
product-of-distances bound was proved by @futurum-dev. Pomerance's single-shift
comparison and the whole-product comparison in Plasma AI's L23 concern
density-zero errors; H1 asks for a power saving instead.

Credit: @meteorite6.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2

open Finset
open scoped Classical

/-- At a fixed finite set of primes, too few carries for the square of the
rising product is an exceptional event of size at most `X^(d/(d+1))`. -/
def H1 : Prop := ∀ L C : ℕ, 0 < C → ∃ d N : ℕ, 1 ≤ d ∧ ∀ X ≥ N,
  ((range X).filter (fun m => ∃ p ∈ C.primeFactors,
    m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card ^ (d+1)
    ≤ X ^ d

/-- A fixed denominator is allowed, and positive upper density is not required. -/
def H2 : Prop := ∀ L : ℕ, 6 ≤ L →
  let D := fun i j => Nat.dist (2*(L-i)) (2*j+1)
  let R := fun j => ∏ i ∈ range L, D i j
  let C := 2^L * ((range L).lcm R)^2
  (∀ d : ℕ, 1 ≤ d → ∀ M N : ℕ, ∃ X ≥ N, X ^ d <
    ((Ico M X).filter (fun m => (m+L).factorial ^ 2 ∣ C * (2*m).factorial)).card ^ (d+1))

theorem factorial_test (m L C : ℕ) :
    (m+L).factorial ^ 2 ∣ C * (2*m).factorial ↔
      ((m+L).descFactorial L)^2 ∣ C * m.centralBinom := by
  have fact : m.factorial * (m+L).descFactorial L = (m+L).factorial := by
    rw [Nat.add_descFactorial_eq_ascFactorial, Nat.factorial_mul_ascFactorial]
  have bin : m.factorial ^ 2 * m.centralBinom = (2*m).factorial := by
    rw [Nat.centralBinom, two_mul, ← Nat.add_choose_mul_factorial_mul_factorial m m]
    ring
  rw [← fact, mul_pow, ← bin, mul_left_comm C]
  exact Nat.mul_dvd_mul_iff_left (pow_pos (Nat.factorial_pos _) _)

theorem endpoint_identity (m L : ℕ) :
    (m+L).descFactorial L * (m+L).centralBinom =
      (2^L * ∏ j ∈ range L, (2*(m+j)+1)) * m.centralBinom := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.add_succ, Nat.succ_descFactorial_succ, pow_succ, prod_range_succ]
    calc
      _ = (m+L).descFactorial L * ((m+L+1) * (m+L+1).centralBinom) := by ring
      _ = (2*(2*(m+L)+1)) * ((m+L).descFactorial L * (m+L).centralBinom) := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ = _ := by rw [ih]; ring

theorem square_transfers {m L : ℕ}
    (exactSquare : ((m+L).descFactorial L)^2 ∣ m.centralBinom) :
    (m+L).descFactorial L ∣ (m+L).centralBinom := by
  have pos : 0 < (m+L).descFactorial L := Nat.descFactorial_pos.mpr (by omega)
  apply (Nat.mul_dvd_mul_iff_left pos).mp
  rw [endpoint_identity, ← sq]
  exact dvd_mul_of_dvd_right exactSquare _

/-- Remove the index with largest valuation from the two lists. The valuation
of every term on the opposite side is then controlled by the corresponding
entry in one row (or column) of the symmetric matrix `D`. -/
private theorem gcd_products_dvd_lcm {s : Finset ℕ} (f g : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (hg : ∀ i ∈ s, g i ≠ 0) (hd : ∀ i ∈ s, ∀ j ∈ s, D i j ≠ 0)
    (sym : ∀ i ∈ s, ∀ j ∈ s, D i j = D j i)
    (entry : ∀ i ∈ s, ∀ j ∈ s, (f i).gcd (g j) ∣ D i j) :
    (∏ i ∈ s, f i).gcd (∏ j ∈ s, g j) ∣ s.lcm (fun j => ∏ i ∈ s, D i j) := by
  rcases s.eq_empty_or_nonempty with rfl | nonempty
  · simp
  have fn := Finset.prod_ne_zero_iff.mpr hf
  have gn := Finset.prod_ne_zero_iff.mpr hg
  have rn j (hj : j ∈ s) := Finset.prod_ne_zero_iff.mpr (fun i hi => hd i hi j hj)
  have cn := Finset.lcm_ne_zero_iff.mpr rn
  apply (Nat.factorization_prime_le_iff_dvd (Nat.gcd_ne_zero_left fn) cn).mp
  intro p _
  have base i (hi : i ∈ s) j (hj : j ∈ s) :
      min ((f i).factorization p) ((g j).factorization p) ≤ (D i j).factorization p := by
    have h := (Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left (hf i hi)) (hd i hi j hj)).mpr
      (entry i hi j hj) p
    simpa only [Nat.factorization_gcd (hf i hi) (hg j hj), Finsupp.inf_apply] using h
  have row_bound j (hj : j ∈ s) :
      ∑ i ∈ s, (D i j).factorization p ≤ (s.lcm (fun b => ∏ a ∈ s, D a b)).factorization p := by
    rw [← Nat.factorization_prod_apply (fun i hi => hd i hi j hj)]
    exact (Nat.factorization_le_iff_dvd (rn j hj) cn).mpr (Finset.dvd_lcm hj) p
  obtain ⟨i, hi, imax⟩ := exists_max_image s (fun i => (f i).factorization p) nonempty
  obtain ⟨j, hj, jmax⟩ := exists_max_image s (fun j => (g j).factorization p) nonempty
  rw [Nat.factorization_gcd fn gn, Finsupp.inf_apply, Nat.factorization_prod_apply hf,
    Nat.factorization_prod_apply hg]
  rcases le_total ((f i).factorization p) ((g j).factorization p) with h | h
  · apply (min_le_left ..).trans ((le_trans ?_ (row_bound j hj)))
    exact sum_le_sum fun a ha => by simpa only [min_eq_left ((imax a ha).trans h)] using base a ha j hj
  · apply (min_le_right ..).trans ((le_trans ?_ (row_bound i hi)))
    exact sum_le_sum fun b hb => by
      simpa only [min_eq_right ((jmax b hb).trans h), sym i hi b hb] using base i hi b hb

private theorem lcm_valuation_attained {s : Finset ℕ} {f : ℕ → ℕ} (p : ℕ)
    (nonempty : s.Nonempty) (nz : ∀ j ∈ s, f j ≠ 0) :
    ∃ j ∈ s, (s.lcm f).factorization p = (f j).factorization p := by
  induction s using Finset.induction_on with
  | empty => simp at nonempty
  | @insert i s out ih =>
    by_cases hs : s.Nonempty
    · have old := fun j (hj : j ∈ s) => nz j (mem_insert_of_mem hj)
      obtain ⟨j, hj, eq⟩ := ih hs old
      rw [Finset.lcm_insert]
      change ∃ j ∈ insert i s, ((f i).lcm (s.lcm f)).factorization p = _
      rw [Nat.factorization_lcm (nz i (mem_insert_self ..)) (Finset.lcm_ne_zero_iff.mpr old),
        Finsupp.sup_apply, eq]
      rcases le_total ((f i).factorization p) ((f j).factorization p) with h | h
      · exact ⟨j, mem_insert_of_mem hj, max_eq_right h⟩
      · exact ⟨i, mem_insert_self .., max_eq_left h⟩
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨i, by simp, by simp⟩

private theorem simultaneous_maximum {C : ℕ} (f : ℕ → ℕ) (hc : C ≠ 0)
    (nz : ∀ n, f n ≠ 0) (ub : ∀ n, f n ∣ C)
    (transport : ∀ {d m n}, m ≡ n [MOD d] → d ∣ f m → d ∣ f n)
    (occurs : ∀ p ∈ C.primeFactors, ∃ m, p ^ C.factorization p ∣ f m) :
    ∃ m, ∀ n, n ≡ m [MOD C] → f n = C := by
  let s := C.primeFactors
  let a (p : ℕ) := if hp : p ∈ s then (occurs p hp).choose else 0
  have spec (p : ℕ) (hp : p ∈ s) : p^C.factorization p ∣ f (a p) := by
    simpa only [a, dif_pos hp] using (occurs p hp).choose_spec
  obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset a (fun p => p ^ C.factorization p) s
    (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq ne => ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr ne).pow_left _ |>.pow_right _)
  have full : C ∣ f m := by
    apply (Nat.factorization_prime_le_iff_dvd hc (nz m)).mp
    intro p hp
    by_cases mem : p ∈ s
    · exact (hp.pow_dvd_iff_le_factorization (nz m)).mp (transport (hm p mem).symm (spec p mem))
    · have zero : C.factorization p = 0 := Finsupp.notMem_support_iff.mp mem
      simp [zero]
  exact ⟨m, fun n eq => Nat.dvd_antisymm (ub n) (transport eq.symm full)⟩

private theorem gap_dvd_iff {d m L i j : ℕ} (hi : i < L) (ho : d ∣ 2*(m+j)+1) :
    d ∣ Nat.dist (2*(L-i)) (2*j+1) ↔ d ∣ 2*(m+L-i) := by
  have e : Nat.dist (2*(L-i)) (2*j+1) = Nat.dist (2*(m+L-i)) (2*(m+j)+1) := by
    unfold Nat.dist
    omega
  rw [e]
  by_cases le : 2*(m+j)+1 ≤ 2*(m+L-i)
  · rw [Nat.dist_eq_sub_of_le_right le]
    exact Nat.dvd_sub_iff_left le ho
  · have le' := Nat.le_of_not_ge le
    rw [Nat.dist_eq_sub_of_le le']
    exact Nat.dvd_sub_iff_right le' ho

/-- The least universal multiple of the correction gcd is itself attained.
Every descending-window witness passes the relaxed factorial test with this
explicit multiplier. This direction needs no counting hypothesis. -/
theorem sharp_window_multiplier (L : ℕ) :
    let D := fun i j => Nat.dist (2*(L-i)) (2*j+1)
    let R := fun j => ∏ i ∈ range L, D i j
    let A := (range L).lcm R
    let C := 2^L * A^2
    let P := fun m => (m+L).descFactorial L
    let V := fun m => ∏ j ∈ range L, (2*(m+j)+1)
    let F := fun m => ((P m)^2).gcd (2^L * V m)
    (∀ m, F m ∣ C) ∧ (∃ r, ∀ m, m ≡ r [MOD C] → F m = C) ∧
      (∀ m, P m ∣ (m+L).centralBinom → (m+L).factorial^2 ∣ C*(2*m).factorial) := by
  intro D R A C P V F
  have od (i j : ℕ) : Odd (D i j) := by rw [Nat.odd_iff]; unfold D Nat.dist; omega
  have ro j : Odd (R j) := Nat.coprime_two_right.mp
    (Nat.coprime_prod_left_iff.mpr (fun i _ => (od i j).coprime_two_right))
  have a0 : A ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun j _ => (ro j).pos.ne'
  have ao : Odd A := by
    have dvd : A ∣ ∏ j ∈ range L, R j := Finset.lcm_dvd fun j hj => Finset.dvd_prod_of_mem _ hj
    exact Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_left dvd
      (Nat.coprime_prod_left_iff.mpr fun j _ => (ro j).coprime_two_right))
  have pn m : P m ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  have common (m : ℕ) : (P m).gcd (V m) ∣ A := by
    unfold P
    rw [Nat.descFactorial_eq_prod_range]
    apply gcd_products_dvd_lcm _ _ D
    · intro i hi; have := mem_range.mp hi; omega
    · intro j _; omega
    · exact fun i _ j _ => (od i j).pos.ne'
    · intro i hi j hj; have := mem_range.mp hi; have := mem_range.mp hj; unfold D Nat.dist; omega
    · intro i hi j _
      exact (gap_dvd_iff (mem_range.mp hi) (Nat.gcd_dvd_right ..)).mpr
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) 2)
  have ub (m : ℕ) : F m ∣ C := by
    unfold F C
    apply dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)
    apply Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _)
    rw [sq, Nat.gcd_comm]
    refine dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) ?_
    rw [Nat.gcd_comm (V m), sq]
    exact Nat.mul_dvd_mul (common m) (common m)
  refine ⟨ub, ?_, ?_⟩
  · rcases eq_or_ne L 0 with rfl | hL
    · exact ⟨0, fun n _ => by simp [D, R, A, C, P, V, F]⟩
    apply simultaneous_maximum F (mul_ne_zero (by positivity) (pow_ne_zero _ a0))
      (fun m => Nat.gcd_ne_zero_left (pow_ne_zero _ (pn m))) ub
    · intro d m n he dvd
      have wp : P m ≡ P n [MOD d] := by
        simp only [P, Nat.descFactorial_eq_prod_range]
        apply Nat.ModEq.prod
        intro i hi
        simpa only [Nat.add_sub_assoc (mem_range.mp hi).le] using he.add_right (L-i)
      have op : V m ≡ V n [MOD d] :=
        Nat.ModEq.prod (fun j _ => ((he.add_right j).mul_left 2).add_right 1)
      have transfer {a b : ℕ} (e : a ≡ b [MOD d]) (hd : d ∣ a) : d ∣ b :=
        Nat.modEq_zero_iff_dvd.mp (e.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      exact Nat.dvd_gcd (transfer (wp.pow 2) (dvd.trans (Nat.gcd_dvd_left ..)))
        (transfer (op.mul_left (2^L)) (dvd.trans (Nat.gcd_dvd_right ..)))
    · intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ a0), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases two : p = 2
      · subst p
        simp only [Nat.factorization_eq_zero_of_not_dvd ao.not_two_dvd_nat,
          Nat.prime_two.factorization_self, mul_one, mul_zero, add_zero]
        let m := 2^L-1
        have eq : m+L-(L-1) = 2^L := by have := Nat.two_pow_pos L; unfold m; omega
        have hit : 2^L ∣ P m := by
          rw [show P m = ∏ i ∈ range L, (m+L-i) from Nat.descFactorial_eq_prod_range _ _, ← eq]
          exact Finset.dvd_prod_of_mem _ (mem_range.mpr (show L-1 < L by omega))
        exact ⟨m, Nat.dvd_gcd (hit.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) (dvd_mul_right ..)⟩
      · have nottwo : ¬p ∣ 2 := fun h => two ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
        rw [Nat.factorization_eq_zero_of_not_dvd nottwo, mul_zero, zero_add]
        obtain ⟨j, hj, hv⟩ := lcm_valuation_attained (f := R) p
          (show (range L).Nonempty from ⟨0, mem_range.mpr hL.bot_lt⟩) (fun j _ => (ro j).pos.ne')
        obtain ⟨t, ht⟩ := ((ro j).pow : Odd ((R j)^2))
        let m := t*(2*j+1)
        have big : (R j)^2 ∣ 2*(m+j)+1 := by use 2*j+1; rw [ht]; unfold m; ring
        have win : R j ∣ P m := by
          unfold P
          rw [Nat.descFactorial_eq_prod_range]
          apply Finset.prod_dvd_prod_of_dvd
          intro i hi
          have dr : D i j ∣ R j := Finset.dvd_prod_of_mem _ hi
          have dv := (dr.trans (dvd_pow_self (R j) (by decide : 2 ≠ 0))).trans big
          exact (od i j).coprime_two_right.dvd_of_dvd_mul_left
            ((gap_dvd_iff (mem_range.mp hi) dv).mp (dvd_refl _))
        have both : (R j)^2 ∣ F m := Nat.dvd_gcd (pow_dvd_pow_of_dvd win 2)
          (dvd_mul_of_dvd_right (big.trans (Finset.dvd_prod_of_mem (fun b => 2*(m+b)+1) hj)) _)
        refine ⟨m, dvd_trans ?_ both⟩
        change p ^ (2 * ((range L).lcm R).factorization p) ∣ (R j)^2
        rw [hv, mul_comm 2, pow_mul]
        exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd (R j) p) 2
  · intro m hm
    apply (factorial_test m L C).mpr
    have div : (P m)^2 ∣ (2^L*V m)*m.centralBinom := by
      rw [← endpoint_identity, sq]
      exact Nat.mul_dvd_mul_left _ hm
    have exactFactor : (P m)^2 ∣ F m * m.centralBinom := by
      simpa only [F, ← gcd_eq_nat_gcd, dvd_gcd_mul_iff_dvd_mul] using div
    exact exactFactor.trans (Nat.mul_dvd_mul (ub m) (dvd_refl _))

private theorem cancel_multiplier {P B C : ℕ} (hp : P ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (relaxed : P^2 ∣ C*B)
    (good : ∀ p ∈ C.primeFactors, 2 * P.factorization p ≤ B.factorization p) :
    P^2 ∣ B := by
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hp) hb).mp
  intro p prime
  by_cases hit : p ∣ C
  · simpa only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      using good p (Nat.mem_primeFactors.mpr ⟨prime, hit, hc⟩)
  · have le := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp) (mul_ne_zero hc hb)).mpr relaxed p
    simpa only [Nat.factorization_mul hc hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hit, zero_add] using le

/-- After the power-saving exceptional set is removed, even a set of full
growth exponent and density zero supplies unbounded exact factorial witnesses. -/
theorem unbounded_exact (scarce : H1) (many : H2) (L : ℕ) (hL : 6 ≤ L) (M : ℕ) :
    ∃ m ≥ M, (m+L).factorial^2 ∣ (2*m).factorial := by
  let R := fun j => ∏ i ∈ range L, Nat.dist (2*(L-i)) (2*j+1)
  let C := 2^L * ((range L).lcm R)^2
  have r0 (j : ℕ) : R j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (Nat.dist_pos_of_ne (by omega)).ne')
  have hC : 0 < C := Nat.mul_pos (by positivity)
    (pow_pos (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j _ => r0 j))) 2)
  obtain ⟨d, N, hd, few⟩ := scarce L C hC
  obtain ⟨X, hX, hmany⟩ := many L hL d hd M N
  let A := (Ico M X).filter (fun m => (m+L).factorial^2 ∣ C*(2*m).factorial)
  let E := (range X).filter (fun m => ∃ p ∈ C.primeFactors,
    m.centralBinom.factorization p < 2 * ((m+L).descFactorial L).factorization p)
  have notSub : ¬ A ⊆ E := by
    intro sub
    have bound := Nat.pow_le_pow_left (Finset.card_le_card sub) (d+1)
    exact (not_lt_of_ge (bound.trans (few X hX))) hmany
  obtain ⟨m, hm, out⟩ := Finset.not_subset.mp notSub
  obtain ⟨interval, relaxed⟩ := mem_filter.mp hm
  obtain ⟨lower, upper⟩ := mem_Ico.mp interval
  have good (p : ℕ) (hp : p ∈ C.primeFactors) :
      2 * ((m+L).descFactorial L).factorization p ≤ m.centralBinom.factorization p := by
    by_contra! low
    exact out (mem_filter.mpr ⟨mem_range.mpr upper, p, hp, low⟩)
  have exactSquare := cancel_multiplier (Nat.descFactorial_pos.mpr (show L ≤ m+L by omega)).ne'
    (Nat.centralBinom_ne_zero m) hC.ne' ((factorial_test m L C).mp relaxed) good
  refine ⟨m, lower, ?_⟩
  simpa using (factorial_test m L 1).mpr (by simpa using exactSquare)

private theorem carry_sum_bound (n p : ℕ) (hp : p.Prime) :
    n.centralBinom.factorization p ≤
      ∑ j ∈ Icc 1 (Nat.log p (2*n)), ((2*n)/p^j - 2*(n/p^j)) := by
  have f := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n+n)+1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom, two_mul, f, Finset.Ico_add_one_right_eq_Icc, card_eq_sum_ones]
  let S := Icc 1 (Nat.log p (n+n))
  let carries := S.filter (fun j => p^j ≤ n % p^j + n % p^j)
  let term := fun j => (n+n)/p^j - 2*(n/p^j)
  change (∑ _ ∈ carries, 1) ≤ ∑ j ∈ S, term j
  apply le_trans (b := ∑ j ∈ carries, term j) _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ S))
  apply Finset.sum_le_sum
  intro j hj
  let q := p^j
  have pos : 0 < q := pow_pos hp.pos _
  have c := (Finset.mem_filter.mp hj).2
  change q ≤ n%q + n%q at c
  have balance := Nat.div_add_mod n q
  have bound : (2*(n/q)+1)*q ≤ n+n := by
    calc
      _ = 2*(q*(n/q))+q := by ring
      _ ≤ 2*(q*(n/q))+(n%q+n%q) := Nat.add_le_add_left c _
      _ = n+n := by omega
  have := (Nat.le_div_iff_mul_le pos).mpr bound
  change 1 ≤ (n+n)/q - 2*(n/q)
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3.H4 := by
  intro scarce many _ _ _ _ _ k hk
  let L := k+1
  obtain ⟨m, _, exactFactorial⟩ := unbounded_exact scarce many L (by dsimp [L]; omega) 0
  have square := (factorial_test m L 1).mp (by simpa using exactFactorial)
  have ok := square_transfers (by simpa using square : ((m+L).descFactorial L)^2 ∣ m.centralBinom)
  let n := m+L
  have le : L ≤ n := Nat.le_add_left ..
  have positive := (Nat.descFactorial_pos.mpr le).ne'
  have total (p : ℕ) (hp : p.Prime) :=
    ((Nat.factorization_le_iff_dvd positive (Nat.centralBinom_ne_zero n)).mpr ok p).trans
      (carry_sum_bound n p hp)
  refine ⟨n, le, ?_, ?_⟩
  · intro p hp _
    have h := total p hp
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.choose_pos le).ne', Finsupp.add_apply] using h
  · intro p hp _ i hi
    have hit : n-i ∣ n.descFactorial L := by
      rw [Nat.descFactorial_eq_prod_range]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (show i < L from by dsimp [L]; omega))
    exact ((Nat.factorization_le_iff_dvd (show n-i ≠ 0 by dsimp [L] at le; omega)
      positive).mpr hit p).trans (total p hp)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2
