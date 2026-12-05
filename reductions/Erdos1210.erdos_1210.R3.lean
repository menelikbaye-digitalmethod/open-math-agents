import FormalConjectures.ErdosProblems.«1210»

-- Reduction Erdos1210.erdos_1210.R3 of Erdős Problem 1210
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

-- Proved lemma NL1 (Erdos1210.smooth_part_bounded). Proved and kernel-checked by the owner's team
-- (credit: @MBimrose) as next lemma NL1 of the research plan for this problem, in a separate
-- scratch file, then copied here unchanged. The smooth-part injectivity idea (distinct a in a
-- pairwise coprime set get distinct small prime witnesses, so the smooth part costs O(1)) comes
-- from Li, arXiv:2606.17955, Lemma 3.3 (bounded-cost dual certificate) and its linear-sieve
-- bound, and from @dsquirrel's note.

namespace Erdos1210

open Finset

/-- If `p ^ k ≤ m ^ (k-1)` with `2 ≤ k`, `p ≥ 1`, `m ≥ 1`, then `1/m ≤ (p ^ (k/(k-1)))⁻¹`. -/
lemma inv_le_rpow_inv_of_pow_le {k p m : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (h : p ^ k ≤ m ^ (k - 1)) :
    1 / (m : ℝ) ≤ ((p : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))⁻¹ := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hkpos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hR : (p : ℝ) ^ k ≤ (m : ℝ) ^ (k - 1) := by exact_mod_cast h
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
  -- p ^ (k/(k-1)) = (p^k)^(1/(k-1)) ≤ (m^(k-1))^(1/(k-1)) = m
  have key : (p : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) ≤ m := by
    have e1 : (p : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) = ((p : ℝ) ^ k) ^ (1 / ((k : ℝ) - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpR.le]; congr 1; ring
    have e2 : (m : ℝ) = ((m : ℝ) ^ (k - 1)) ^ (1 / ((k : ℝ) - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmR.le, hcast, mul_one_div_cancel hkpos.ne',
        Real.rpow_one]
    rw [e1, e2]
    exact Real.rpow_le_rpow (by positivity) hR (by positivity)
  rw [one_div]
  exact inv_anti₀ (by positivity) key

open Classical in
theorem smooth_part_bounded :
    ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ n (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a < n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
      ∑ a ∈ A.filter (fun a => ∃ p, p.Prime ∧ p ∣ a ∧ p^k ≤ (n-a)^(k-1)),
        1/((n:ℝ)-a) ≤ C := by
  intro k hk
  set s : ℝ := (k : ℝ) / ((k : ℝ) - 1) with hs
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hs1 : 1 < s := by
    rw [hs, one_lt_div (by linarith)]; linarith
  have hsum : Summable (fun m : ℕ => ((m : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs1
  refine ⟨∑' m : ℕ, ((m : ℝ) ^ s)⁻¹, ?_⟩
  intro n A hA hcop
  classical
  set P : ℕ → Prop := fun a => ∃ p, p.Prime ∧ p ∣ a ∧ p^k ≤ (n-a)^(k-1) with hP
  set F := A.filter P
  let g : ℕ → ℕ := fun a => if h : P a then h.choose else 0
  have hg : ∀ a ∈ F, (g a).Prime ∧ g a ∣ a ∧ (g a)^k ≤ (n-a)^(k-1) := by
    intro a ha
    have hPa : P a := (Finset.mem_filter.mp ha).2
    simp only [g, dif_pos hPa]
    exact hPa.choose_spec
  have hinj : Set.InjOn g F := by
    intro a ha b hb hab
    by_contra hne
    have hc := hcop a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
    obtain ⟨hp, hpa, -⟩ := hg a ha
    obtain ⟨-, hpb, -⟩ := hg b hb
    rw [← hab] at hpb
    have hd := Nat.dvd_gcd hpa hpb
    rw [hc.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  calc ∑ a ∈ F, 1 / ((n : ℝ) - a)
      ≤ ∑ a ∈ F, (((g a : ℕ) : ℝ) ^ s)⁻¹ := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨hp, -, hpk⟩ := hg a ha
        have han := (hA a (Finset.mem_filter.mp ha).1).2
        have hcast : ((n - a : ℕ) : ℝ) = (n : ℝ) - a := by
          rw [Nat.cast_sub han.le]
        rw [← hcast]
        exact inv_le_rpow_inv_of_pow_le hk hp.one_lt.le (by omega) hpk
    _ = ∑ p ∈ F.image g, (((p : ℕ) : ℝ) ^ s)⁻¹ := by
        rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    _ ≤ ∑' m : ℕ, ((m : ℝ) ^ s)⁻¹ :=
        hsum.sum_le_tsum _ (fun m _ => by positivity)

end Erdos1210

-- Proved lemma NL2 (Erdos1210.NL2.far_part_bounded). Proved and kernel-checked by the owner's
-- team (credit: @MBimrose) as next lemma NL2 of the research plan for this problem, in a separate
-- scratch file, then copied here unchanged. It uses the same injectivity idea (Li,
-- arXiv:2606.17955, Lemma 3.3; @dsquirrel's note) to get #A at most pi(n) + 1, plus the
-- Chebyshev bound from Mathlib.

open Finset Real

namespace Erdos1210.NL2

/-- A pairwise coprime set of naturals in `[1, n)` has at most `π(n) + 1` elements:
the elements `≥ 2` have pairwise distinct smallest prime factors, all `≤ n`. -/
theorem card_le_primeCounting_add_one (n : ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a < n)
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) :
    A.card ≤ Nat.primeCounting n + 1 := by
  have hsplit : A ⊆ insert 1 (A.filter (fun a => a ≠ 1)) := by
    intro a ha
    by_cases h : a = 1
    · simp [h]
    · simp [ha, h]
  have h1 : (A.filter (fun a => a ≠ 1)).card ≤ (Nat.primesLE n).card := by
    refine card_le_card_of_injOn Nat.minFac ?_ ?_
    · intro a ha
      have ha' : a ∈ A ∧ a ≠ 1 := by simpa using ha
      show a.minFac ∈ (Nat.primesLE n : Set ℕ)
      rw [Finset.mem_coe, Nat.mem_primesLE]
      refine ⟨?_, Nat.minFac_prime ha'.2⟩
      have := hA a ha'.1
      exact (Nat.minFac_le (by omega)).trans this.2.le
    · intro a ha b hb hab
      have ha' : a ∈ A ∧ a ≠ 1 := by simpa using ha
      have hb' : b ∈ A ∧ b ≠ 1 := by simpa using hb
      by_contra hne
      have hc := hcop a ha'.1 b hb'.1 hne
      have hp := Nat.minFac_prime ha'.2
      have hda : a.minFac ∣ a := Nat.minFac_dvd a
      have hdb : a.minFac ∣ b := by rw [hab]; exact Nat.minFac_dvd b
      have h1 : a.minFac ∣ 1 := by
        have := Nat.dvd_gcd hda hdb
        rwa [hc] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  calc A.card ≤ (insert 1 (A.filter (fun a => a ≠ 1))).card := card_le_card hsplit
    _ ≤ (A.filter (fun a => a ≠ 1)).card + 1 := card_insert_le _ _
    _ ≤ (Nat.primesLE n).card + 1 := by omega
    _ = Nat.primeCounting n + 1 := by rw [Nat.primesLE_card_eq_primeCounting]

/-- Chebyshev-type bound: `(π(n) + 1) * log n / n ≤ 2 log 4 + 3` for `n ≥ 2`. -/
theorem primeCounting_add_one_mul_log_div_le (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.primeCounting n : ℝ) + 1) * Real.log n / n ≤ 2 * Real.log 4 + 3 := by
  have hx : (1 : ℝ) < n := by exact_mod_cast hn
  have hpi := Chebyshev.pi_le_log4_mul_div hx
  rw [Nat.floor_natCast] at hpi
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hlogsq : Real.log √(n : ℝ) = Real.log n / 2 := by
    rw [Real.log_sqrt hn0.le]
  have hlog : 0 < Real.log n := Real.log_pos hx
  have hlogsq_le : Real.log √(n : ℝ) ≤ √(n : ℝ) - 1 := Real.log_le_sub_one_of_pos hsq
  have hlog_le : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hn0
  have hsqsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  rw [hlogsq] at hpi hlogsq_le
  rw [div_le_iff₀ hn0]
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  -- π n * log n ≤ 2 log 4 * n + √n * log n ≤ 2 log 4 * n + 2 n
  have hA : (Nat.primeCounting n : ℝ) * Real.log n ≤ 2 * Real.log 4 * n + √(n : ℝ) * Real.log n := by
    have : Real.log 4 * n / (Real.log n / 2) = 2 * Real.log 4 * n / Real.log n := by
      field_simp
    rw [this] at hpi
    have := mul_le_mul_of_nonneg_right hpi hlog.le
    rw [add_mul, div_mul_cancel₀ _ hlog.ne'] at this
    exact this
  have hB : √(n : ℝ) * Real.log n ≤ 2 * n := by
    have : Real.log n ≤ 2 * √(n : ℝ) := by linarith
    nlinarith
  nlinarith

/-- **NL2**: the part of the sum with `n - a ≥ n / log n` is bounded. -/
theorem far_part_bounded :
    ∃ C : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a < n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
      ∑ a ∈ A.filter (fun a : ℕ => (n : ℝ) ≤ ((n : ℝ) - a) * Real.log n),
        1 / ((n : ℝ) - a) ≤ C := by
  refine ⟨2 * Real.log 4 + 3, fun n A hA hcop => ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : A = ∅ := by
      ext a; simp only [Finset.notMem_empty, iff_false]
      intro ha; have := hA a ha; omega
    subst this
    simp only [filter_empty, sum_empty]
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hterm : ∀ a ∈ A.filter (fun a : ℕ => (n : ℝ) ≤ ((n : ℝ) - a) * Real.log n),
      1 / ((n : ℝ) - a) ≤ Real.log n / n := by
    intro a ha
    rw [mem_filter] at ha
    have han : (a : ℝ) < n := by exact_mod_cast (hA a ha.1).2
    have hpos : 0 < (n : ℝ) - a := by linarith
    rw [div_le_div_iff₀ hpos hn0]
    linarith [ha.2]
  have hcard := card_le_primeCounting_add_one n A hA hcop
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  calc ∑ a ∈ A.filter (fun a : ℕ => (n : ℝ) ≤ ((n : ℝ) - a) * Real.log n), 1 / ((n : ℝ) - a)
      ≤ ∑ _a ∈ A.filter (fun a : ℕ => (n : ℝ) ≤ ((n : ℝ) - a) * Real.log n), Real.log n / n :=
        sum_le_sum hterm
    _ = (A.filter (fun a : ℕ => (n : ℝ) ≤ ((n : ℝ) - a) * Real.log n)).card * (Real.log n / n) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.primeCounting n : ℝ) + 1) * (Real.log n / n) := by
        have := (card_filter_le A
          (fun a : ℕ => (n : ℝ) ≤ ((n : ℝ) - a) * Real.log n)).trans hcard
        have h' : ((A.filter (fun a : ℕ => (n : ℝ) ≤ ((n : ℝ) - a) * Real.log n)).card : ℝ)
            ≤ (Nat.primeCounting n : ℝ) + 1 := by exact_mod_cast this
        exact mul_le_mul_of_nonneg_right h' (div_nonneg hlog hn0.le)
    _ = ((Nat.primeCounting n : ℝ) + 1) * Real.log n / n := by ring
    _ ≤ 2 * Real.log 4 + 3 := primeCounting_add_one_mul_log_div_le n hn

end Erdos1210.NL2

namespace OMA.R_Erdos1210_erdos_1210_R3

/-- Short rough range (`m = n - a` with `m ^ 2 ≤ n`, every prime factor `p` of `a` has
`m < p ^ 2`). The full prime-reciprocal main term is kept on the right. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ,
    (∀ a ∈ A, 1 ≤ a ∧ a < n ∧ (n - a) ^ 2 ≤ n ∧
      ∀ p : ℕ, p.Prime → p ∣ a → n - a < p ^ 2) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
    ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ (∑ p ∈ (range n).filter Prime, (1 / (p : ℝ))) + C

/-- Middle rough range (`m = n - a` with `n < m ^ 2` and `m * log n < n`, every prime factor
`p` of `a` has `m < p ^ 2`): only a bounded contribution is claimed. An upper-bound sieve
(Brun-Titchmarsh type) on dyadic windows of `m` is expected to give `O(1)` here (unproved
here). -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ,
    (∀ a ∈ A, 1 ≤ a ∧ a < n ∧ n < (n - a) ^ 2 ∧ ((n : ℝ) - a) * Real.log n < n ∧
      ∀ p : ℕ, p.Prime → p ∣ a → n - a < p ^ 2) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
    ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ C

open Classical in
theorem main : H1 → H2 → type_of% @Erdos1210.erdos_1210 := by
  rintro ⟨C3, h1⟩ ⟨C4, h2⟩
  obtain ⟨C1, hS⟩ := Erdos1210.smooth_part_bounded 2 le_rfl
  obtain ⟨C2, hF⟩ := Erdos1210.NL2.far_part_bounded
  refine ⟨C1 + C2 + C3 + C4, fun n A hA hcop => ?_⟩
  have e1 := hS n A hA hcop
  have e2 := hF n A hA hcop
  have rough : ∀ a, ¬ (∃ p, p.Prime ∧ p ∣ a ∧ p ^ 2 ≤ (n - a) ^ (2 - 1)) →
      ∀ p : ℕ, p.Prime → p ∣ a → n - a < p ^ 2 := by
    intro a ha p hp hpa
    by_contra hc
    exact ha ⟨p, hp, hpa, by simpa using (not_lt.mp hc)⟩
  have e3 := h1 n (A.filter (fun a => ¬ (∃ p, p.Prime ∧ p ∣ a ∧ p ^ 2 ≤ (n - a) ^ (2 - 1)) ∧
      (n - a) ^ 2 ≤ n)) (by
      intro a ha
      rw [mem_filter] at ha
      exact ⟨(hA a ha.1).1, (hA a ha.1).2, ha.2.2, rough a ha.2.1⟩)
    (fun a ha b hb hab => hcop a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
  have e4 := h2 n (A.filter (fun a => ¬ (∃ p, p.Prime ∧ p ∣ a ∧ p ^ 2 ≤ (n - a) ^ (2 - 1)) ∧
      ¬ ((n : ℝ) ≤ ((n : ℝ) - a) * Real.log n) ∧ n < (n - a) ^ 2)) (by
      intro a ha
      rw [mem_filter] at ha
      exact ⟨(hA a ha.1).1, (hA a ha.1).2, ha.2.2.2, lt_of_not_ge ha.2.2.1, rough a ha.2.1⟩)
    (fun a ha b hb hab => hcop a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
  rw [sum_filter] at e1 e2 e3 e4
  have hsum := sum_le_sum (s := A) (f := fun a : ℕ => 1 / ((n : ℝ) - a))
    (g := fun a : ℕ =>
      ((if (∃ p, p.Prime ∧ p ∣ a ∧ p ^ 2 ≤ (n - a) ^ (2 - 1)) then 1 / ((n : ℝ) - a) else 0) +
       (if ((n : ℝ) ≤ ((n : ℝ) - a) * Real.log n) then 1 / ((n : ℝ) - a) else 0)) +
      ((if (¬ (∃ p, p.Prime ∧ p ∣ a ∧ p ^ 2 ≤ (n - a) ^ (2 - 1)) ∧ (n - a) ^ 2 ≤ n)
          then 1 / ((n : ℝ) - a) else 0) +
       (if (¬ (∃ p, p.Prime ∧ p ∣ a ∧ p ^ 2 ≤ (n - a) ^ (2 - 1)) ∧
          ¬ ((n : ℝ) ≤ ((n : ℝ) - a) * Real.log n) ∧ n < (n - a) ^ 2)
          then 1 / ((n : ℝ) - a) else 0))) (by
    intro a ha
    have han : (a : ℝ) < n := by exact_mod_cast (hA a ha).2
    have hpos : 0 ≤ 1 / ((n : ℝ) - a) := by
      have : 0 < (n : ℝ) - a := by linarith
      positivity
    by_cases hs : ∃ p, p.Prime ∧ p ∣ a ∧ p ^ 2 ≤ (n - a) ^ (2 - 1)
    · rw [if_pos hs]
      split_ifs <;> linarith
    by_cases hf : (n : ℝ) ≤ ((n : ℝ) - a) * Real.log n
    · rw [if_pos hf]
      split_ifs <;> linarith
    by_cases hq : (n - a) ^ 2 ≤ n
    · rw [if_pos (And.intro hs hq)]
      split_ifs <;> linarith
    · rw [if_pos (And.intro hs (And.intro hf (lt_of_not_ge hq)))]
      split_ifs <;> linarith)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at hsum
  linarith

end OMA.R_Erdos1210_erdos_1210_R3
