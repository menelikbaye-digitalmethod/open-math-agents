import OMAStatements.S_oeis_a053033
import Mathlib

-- Reduction oeis-a053033.R1 of A053033: Numbers which are the average of two primes in more ways than any smaller number.
-- Credit: @rothsa
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Masad's Conjecture 1 (infinitely many records of `r`) is proved here unconditionally:
ordered pairs of odd primes `p ≤ q ≤ N` give `∑_{n ≤ N} r n ≥ (π N - 1)² / 2`, and Mathlib's
Chebyshev bounds (`Chebyshev.theta_ge`, `Chebyshev.theta_le_pi_mul_log`) give
`π (M⁴) ≥ M³ log 2 / 4 - 2M² - 1`, so `r` is unbounded and has infinitely many records.
Conjecture 2 (eventual divisibility of all records by each odd prime) is left open,
split into the prime `3` (H1) and the primes `p ≥ 5` (H2).
-/

namespace OMA.R_oeis_a053033_R1
open OMA.S_oeis_a053033

/-- If `r` is unbounded, its record positions form an infinite set. -/
theorem terms_infinite_of_unbounded (h : ∀ K : ℕ, ∃ n, K ≤ r n) :
    {n : ℕ | IsTerm n}.Infinite := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hex : ∃ n, (Finset.range (N + 1)).sup r + 1 ≤ r n := h _
  refine ⟨Nat.find hex, ?_, ?_⟩
  · have hn := Nat.find_spec hex
    refine ⟨?_, fun m _ hmn => ?_⟩
    · by_contra h0
      have h0' : Nat.find hex = 0 := by omega
      have : r (Nat.find hex) ≤ (Finset.range (N + 1)).sup r :=
        Finset.le_sup (Finset.mem_range.mpr (by omega))
      omega
    · have := Nat.find_min hex hmn
      omega
  · by_contra hle
    push_neg at hle
    have hn := Nat.find_spec hex
    have : r (Nat.find hex) ≤ (Finset.range (N + 1)).sup r :=
      Finset.le_sup (Finset.mem_range.mpr (by omega))
    omega

/-- Ordered pairs of odd primes up to `N` give at least half that many representations. -/
theorem card_sq_le_sum (N : ℕ) :
    ((Finset.Icc 3 N).filter Nat.Prime).card * ((Finset.Icc 3 N).filter Nat.Prime).card ≤
      2 * ∑ n ∈ Finset.Icc 1 N, r n := by
  classical
  set A := (Finset.Icc 3 N).filter Nat.Prime with hA
  have memA : ∀ p, p ∈ A ↔ 3 ≤ p ∧ p ≤ N ∧ p.Prime := by
    intro p; simp [hA, and_assoc]
  have oddA : ∀ p ∈ A, ∃ a, p = 2 * a + 1 := by
    intro p hp
    obtain ⟨h3, -, hp⟩ := (memA p).1 hp
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨a, ha⟩
  set P := (A ×ˢ A).filter (fun x => x.1 ≤ x.2) with hP
  set Q := (A ×ˢ A).filter (fun x => x.2 ≤ x.1) with hQ
  have hcover : (A ×ˢ A).card ≤ P.card + Q.card := by
    calc (A ×ˢ A).card ≤ (P ∪ Q).card := by
          apply Finset.card_le_card
          intro x hx
          rcases le_total x.1 x.2 with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      _ ≤ P.card + Q.card := Finset.card_union_le _ _
  have hQP : Q.card = P.card := by
    apply Finset.card_bij (fun x _ => x.swap)
    · intro x hx
      simp only [hQ, hP, Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    · intro x _ y _ h
      simpa using h
    · intro y hy
      refine ⟨y.swap, ?_, by simp⟩
      simp only [hQ, hP, Finset.mem_filter, Finset.mem_product] at hy ⊢
      exact ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩
  have hPsum : P.card ≤ ∑ n ∈ Finset.Icc 1 N, r n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (x.1 + x.2) / 2) (t := Finset.Icc 1 N)]
    · apply Finset.sum_le_sum
      intro n hn
      unfold r
      apply Finset.card_le_card_of_injOn (fun x => x.1)
      · intro x hx
        simp only [Finset.coe_filter, Set.mem_setOf_eq, hP, Finset.mem_filter,
          Finset.mem_product] at hx
        obtain ⟨⟨⟨h1, h2⟩, hle⟩, hx⟩ := hx
        obtain ⟨a, ha⟩ := oddA _ h1
        obtain ⟨b, hb⟩ := oddA _ h2
        have p1 := (memA _).1 h1
        have p2 := (memA _).1 h2
        simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
        refine ⟨⟨by omega, by omega⟩, p1.2.2, ?_⟩
        have : 2 * n - x.1 = x.2 := by omega
        rw [this]; exact p2.2.2
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_setOf_eq, hP, Finset.mem_filter,
          Finset.mem_product] at hx hy
        obtain ⟨⟨⟨hx1, hx2⟩, -⟩, hxn⟩ := hx
        obtain ⟨⟨⟨hy1, hy2⟩, -⟩, hyn⟩ := hy
        obtain ⟨a, ha⟩ := oddA _ hx1
        obtain ⟨b, hb⟩ := oddA _ hx2
        obtain ⟨c, hc⟩ := oddA _ hy1
        obtain ⟨d, hd⟩ := oddA _ hy2
        simp only at hxy
        apply Prod.ext hxy
        omega
    · intro x hx
      have hx' : x ∈ P := hx
      simp only [hP, Finset.mem_filter, Finset.mem_product] at hx'
      obtain ⟨⟨h1, h2⟩, -⟩ := hx'
      have p1 := (memA _).1 h1
      have p2 := (memA _).1 h2
      show (x.1 + x.2) / 2 ∈ Finset.Icc 1 N
      rw [Finset.mem_Icc]
      omega
  have : (A ×ˢ A).card = A.card * A.card := Finset.card_product _ _
  omega

/-- A Chebyshev-type lower bound for `π` at fourth powers, from Mathlib's `θ` bounds. -/
theorem primeCounting_fourth_pow (M : ℕ) (hM : 1 ≤ M) :
    (M : ℝ) ^ 4 * Real.log 2 - 4 * M - 8 * (M : ℝ) ^ 3 ≤ (Nat.primeCounting (M ^ 4) : ℝ) * (4 * M) := by
  have h1 := Chebyshev.theta_ge (M ^ 4)
  have h2 := Chebyshev.theta_le_pi_mul_log (M ^ 4)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hcast : ((M ^ 4 : ℕ) : ℝ) = (M : ℝ) ^ 4 := by push_cast; ring
  rw [hcast] at h1 h2
  have hsqrt : √((M : ℝ) ^ 4) = (M : ℝ) ^ 2 := by
    rw [show (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt] at h1
  have hlog0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMr
  have hlog1 : Real.log (M : ℝ) ≤ M - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogn : Real.log ((M : ℝ) ^ 4) = 4 * Real.log M := by rw [Real.log_pow]; norm_num
  have hlogs : Real.log ((M : ℝ) ^ 4 + 1) ≤ 4 * M := by
    have hle : (M : ℝ) ^ 4 + 1 ≤ ((M : ℝ) + 1) ^ 4 := by nlinarith [hMr]
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at this
    have h3 : Real.log ((M : ℝ) + 1) ≤ M := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < M + 1 by linarith)
      linarith
    push_cast at this
    linarith
  rw [hlogn] at h1 h2
  have hpi0 : (0 : ℝ) ≤ Nat.primeCounting (M ^ 4) := Nat.cast_nonneg _
  have hA : (Nat.primeCounting (M ^ 4) : ℝ) * (4 * Real.log M) ≤
      (Nat.primeCounting (M ^ 4) : ℝ) * (4 * M) := by
    apply mul_le_mul_of_nonneg_left _ hpi0; linarith
  have hB : 2 * (M : ℝ) ^ 2 * (4 * Real.log M) ≤ 8 * (M : ℝ) ^ 3 := by
    have : 2 * (M : ℝ) ^ 2 * (4 * Real.log M) ≤ 2 * (M : ℝ) ^ 2 * (4 * M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    linarith
  linarith

/-- The number of odd primes up to `N` is at least `π N - 1`. -/
theorem primeCounting_le_card (N : ℕ) :
    Nat.primeCounting N ≤ ((Finset.Icc 3 N).filter Nat.Prime).card + 1 := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc (Nat.primesLE N).card ≤ (insert 2 ((Finset.Icc 3 N).filter Nat.Prime)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        have := hp.2.two_le
        by_cases h2 : p = 2
        · exact Or.inl h2
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp.2⟩
    _ ≤ _ := Finset.card_insert_le _ _

/-- `r` is unbounded: the pair count of odd primes up to `N = M⁴` exceeds any fixed
multiple of `N` once `M` is large. -/
theorem r_unbounded : ∀ K : ℕ, ∃ n, K ≤ r n := by
  intro K
  by_contra hcon
  push_neg at hcon
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = 24 * K + 60 := ⟨_, rfl⟩
  have hM : 1 ≤ M := by omega
  set A := ((Finset.Icc 3 (M ^ 4)).filter Nat.Prime).card with hAdef
  have hsum : ∑ n ∈ Finset.Icc 1 (M ^ 4), r n ≤ M ^ 4 * K := by
    calc ∑ n ∈ Finset.Icc 1 (M ^ 4), r n ≤ ∑ _n ∈ Finset.Icc 1 (M ^ 4), K :=
          Finset.sum_le_sum (fun n _ => (hcon n).le)
      _ = M ^ 4 * K := by simp
  have hsq := card_sq_le_sum (M ^ 4)
  rw [← hAdef] at hsq
  have hpiA := primeCounting_le_card (M ^ 4)
  rw [← hAdef] at hpiA
  -- real lower bound on π(M^4)
  have hreal := primeCounting_fourth_pow M hM
  have hpi : 2 * (K + 1) * M ^ 2 + 1 ≤ Nat.primeCounting (M ^ 4) := by
    by_contra hlt
    push_neg at hlt
    have hle : (Nat.primeCounting (M ^ 4) : ℝ) ≤ 2 * (K + 1) * (M : ℝ) ^ 2 := by
      have : Nat.primeCounting (M ^ 4) ≤ 2 * (K + 1) * M ^ 2 := by omega
      exact_mod_cast this
    have hl2 := Real.log_two_gt_d9
    have hMr : (M : ℝ) = 24 * K + 60 := by rw [hMdef]; push_cast; ring
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hM1 : (60 : ℝ) ≤ M := by rw [hMr]; linarith
    have h4 : (Nat.primeCounting (M ^ 4) : ℝ) * (4 * M) ≤ 2 * (K + 1) * (M : ℝ) ^ 2 * (4 * M) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have hM3 : (0 : ℝ) ≤ (M : ℝ) ^ 3 := by positivity
    have key : (M : ℝ) ^ 4 * Real.log 2 ≥ (M : ℝ) ^ 3 * (M * 0.69) := by
      have : (M : ℝ) * 0.69 ≤ M * Real.log 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      nlinarith
    nlinarith [mul_nonneg hM3 hK0]
  have hA2 : 2 * (K + 1) * M ^ 2 ≤ A := by omega
  have := Nat.mul_le_mul hA2 hA2
  have hM4 : 0 < M ^ 4 := by positivity
  nlinarith

/-- Masad's Conjecture 2 at `p = 3`: all sufficiently large record positions are multiples of `3`. -/
def H1 : Prop := ∃ k : ℕ, ∀ m : ℕ, IsTerm m → k ≤ m → 3 ∣ m

/-- Masad's Conjecture 2 for the primes `p ≥ 5`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ k : ℕ, ∀ m : ℕ, IsTerm m → k ≤ m → p ∣ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a053033.main := by
  intro h1 h2
  refine ⟨terms_infinite_of_unbounded r_unbounded, fun p hp hp2 => ?_⟩
  by_cases h3 : p = 3
  · subst h3; exact h1
  · have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    exact h2 p hp (by omega)

end OMA.R_oeis_a053033_R1
