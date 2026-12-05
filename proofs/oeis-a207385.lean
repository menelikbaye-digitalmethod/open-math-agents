import OMAStatements.S_oeis_a207385
import Mathlib

-- The interval counting argument is retained from the merged proof.
-- The logarithmic estimates use direct comparisons of adjacent ratios.
namespace OMA.P_oeis_a207385

open OMA.S_oeis_a207385 Set

private theorem prime_strict : StrictMono primeTerms := by
  intro i j hij
  have hp := Nat.monotone_primeCounting hij.le
  unfold primeTerms
  exact_mod_cast (show i + Nat.primeCounting i < j + Nat.primeCounting j by omega)

private theorem prime_step (n : ℕ) : primeTerms (n + 1) ≤ primeTerms n + 2 := by
  have h : Nat.primeCounting (n + 1) ≤ Nat.primeCounting n + 1 := by
    change Nat.count Nat.Prime (n + 1 + 1) ≤ Nat.count Nat.Prime (n + 1) + 1
    rw [Nat.count_succ]
    split <;> omega
  unfold primeTerms
  exact_mod_cast (show n + 1 + Nat.primeCounting (n + 1) ≤ n + Nat.primeCounting n + 2 by omega)

private theorem prime_span (n : ℕ) : primeTerms n + 2 ≤ primeTerms (n + 2) := by
  have hp := Nat.monotone_primeCounting (show n ≤ n + 2 by omega)
  unfold primeTerms
  exact_mod_cast (show n + Nat.primeCounting n + 2 ≤ n + 2 + Nat.primeCounting (n + 2) by omega)

private noncomputable def ratio (x : ℝ) : ℝ := x / Real.log x

private theorem ratio_derivative {x : ℝ} (hx : 1 < x) :
    HasDerivAt ratio ((Real.log x - 1) / Real.log x ^ 2) x := by
  have h0 : x ≠ 0 := by linarith
  have hd := (hasDerivAt_id x).div (Real.hasDerivAt_log h0) (Real.log_pos hx).ne'
  change HasDerivAt ratio ((1 * Real.log x - x * x⁻¹) / Real.log x ^ 2) x at hd
  rwa [one_mul, mul_inv_cancel₀ h0] at hd

private theorem ratio_increasing : StrictMonoOn ratio (Ici 3) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro x hx
    have : 3 ≤ x := hx
    exact (ratio_derivative (by linarith : 1 < x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have h : (3 : ℝ) < x := hx
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h.le
    have hlog : 1 < Real.log x := by linarith [Real.log_three_gt_d9]
    rw [(ratio_derivative (by linarith : 1 < x)).deriv]
    exact div_pos (by linarith) (pow_pos (by linarith) 2)

private theorem log_mono_after {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) :
    logTerms i < logTerms j := by
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have h := ratio_increasing (show (i : ℝ)+1 ∈ Ici 3 from by change 3 ≤ (i : ℝ)+1; linarith)
    (show (j : ℝ)+1 ∈ Ici 3 from by change 3 ≤ (j : ℝ)+1; linarith)
    (by linarith : (i : ℝ)+1 < (j : ℝ)+1)
  unfold logTerms
  unfold ratio at h
  linarith

private theorem log_strict : StrictMonoOn logTerms (Ici 1) := by
  intro i hi j _ hij
  by_cases h : 2 ≤ i
  · exact log_mono_after h hij
  · have he : i = 1 := by have hi' : 1 ≤ i := hi; omega
    subst i
    have hb : logTerms 1 < logTerms 2 := by
      have h₂ : (2 : ℝ) / Real.log 2 < 3 := by
        apply (div_lt_iff₀ (Real.log_pos (by norm_num))).2
        linarith [Real.log_two_gt_d9]
      have h₃ : (2 : ℝ) < 3 / Real.log 3 := by
        apply (lt_div_iff₀ (Real.log_pos (by norm_num))).2
        linarith [Real.log_three_lt_d9]
      norm_num [logTerms]; linarith
    obtain rfl | hlt := eq_or_lt_of_le (show 2 ≤ j by omega)
    · exact hb
    · exact hb.trans (log_mono_after le_rfl hlt)

private theorem log_step {n : ℕ} (hn : 1 ≤ n) : logTerms (n + 1) ≤ logTerms n + 2 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hlog : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hm : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    (by linarith [Real.log_three_gt_d9] : (1 : ℝ) ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) (by linarith))
  have hb := div_le_div_of_nonneg_left (by linarith : 0 ≤ (n : ℝ)+1) hp hlog
  have hc : (1 : ℝ) / Real.log ((n : ℝ)+2) ≤ 1 := by
    apply (div_le_iff₀ (hp.trans_le hlog)).2
    simpa using hm
  simp only [logTerms, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ)+1+1 = (n : ℝ)+2 by ring]
  have hs : ((n : ℝ)+2) / Real.log ((n : ℝ)+2) =
      ((n : ℝ)+1) / Real.log ((n : ℝ)+2) + 1 / Real.log ((n : ℝ)+2) := by
    rw [← add_div]; congr 1; ring
  linarith

private theorem log_span {n : ℕ} (hn : 1 ≤ n) : logTerms n + 2 ≤ logTerms (n + 2) := by
  by_cases h : n = 1
  · subst n
    have hlog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hl : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have he : (2 : ℝ) / Real.log 2 = 4 / (2 * Real.log 2) := by
      field_simp [hl] <;> ring
    norm_num [logTerms, hlog] <;> linarith
  · have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hm := ratio_increasing
      (show (n : ℝ) + 1 ∈ Ici (3 : ℝ) from by change 3 ≤ (n : ℝ) + 1; linarith)
      (show (n : ℝ) + 3 ∈ Ici (3 : ℝ) from by change 3 ≤ (n : ℝ) + 3; linarith)
      (by linarith : (n : ℝ) + 1 < (n : ℝ) + 3)
    unfold ratio at hm
    push_cast [logTerms]
    have heq : (n : ℝ) + 2 + 1 = (n : ℝ) + 3 := by ring
    rw [heq]
    linarith

/-- If terms two indices apart differ by at least two, an interval of width two
with its lower endpoint excluded contains at most two of the terms. -/
private theorem cross_bound {f : ℕ → ℝ} (hf : StrictMonoOn f (Ici 1))
    (hspan : ∀ n : ℕ, 1 ≤ n → f n + 2 ≤ f (n + 2))
    {a b : ℝ} (hab : b ≤ a + 2) : (Ioc a b ∩ termSet f).encard ≤ 2 := by
  let s : Set ℕ := {j | 1 ≤ j ∧ f j ∈ Ioc a b}
  by_cases hs : s.Nonempty
  · let m := sInf s
    have hm : m ∈ s := Nat.sInf_mem hs
    rcases (show 1 ≤ m ∧ f m ∈ Ioc a b from hm) with ⟨hm₁, hm₂⟩
    have hsub : Ioc a b ∩ termSet f ⊆ ({f m, f (m + 1)} : Set ℝ) := by
      rintro x ⟨hx, i, hi, rfl⟩
      have hmi : m ≤ i := Nat.sInf_le (show i ∈ s from ⟨hi, hx⟩)
      have hui : i ≤ m + 1 := by
        by_contra! h
        have hle := hf.monotoneOn (show m + 2 ∈ Ici 1 from by change 1 ≤ m + 2; omega)
          hi (show m + 2 ≤ i by omega)
        have hmleft : a < f m := hm₂.1
        have hxright : f i ≤ b := hx.2
        linarith [hspan m hm₁]
      have hi' : i = m ∨ i = m + 1 := by omega
      rcases hi' with rfl | rfl <;> simp
    calc
      _ ≤ ({f m, f (m + 1)} : Set ℝ).encard := encard_mono hsub
      _ ≤ ({f (m + 1)} : Set ℝ).encard + 1 := encard_insert_le _ _
      _ = 2 := by rw [encard_singleton]; decide
  · have hempty : Ioc a b ∩ termSet f = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, i, hi, rfl⟩
      exact hs ⟨i, hi, hx⟩
    simp [hempty]

private theorem rank_bound {f g : ℕ → ℝ} (hf : StrictMonoOn f (Ici 1))
    (hg : StrictMonoOn g (Ici 1))
    (hspan : ∀ m : ℕ, 1 ≤ m → g m + 2 ≤ g (m + 2))
    {n : ℕ} (hn : 1 ≤ n) (hstep : f (n + 1) ≤ f n + 2) :
    rankStep f g n ∈ ({1, 2, 3} : Set ℕ∞) := by
  have hnext : n + 1 ∈ Ici (1 : ℕ) := by change 1 ≤ n + 1; omega
  have hmono := hf (show n ∈ Ici 1 from hn) hnext (Nat.lt_succ_self n)
  let x := f (n + 1)
  let cross := Ioc (f n) x ∩ termSet g
  let s := Ioc (f n) x ∩ ranked f g
  have hx : x ∈ s := ⟨⟨hmono, le_rfl⟩, Or.inl ⟨n + 1, hnext, rfl⟩⟩
  have hsub : s ⊆ insert x cross := by
    rintro y ⟨hy, hfmem | hgmem⟩
    · obtain ⟨i, hi, rfl⟩ := hfmem
      have hni : n < i := by
        by_contra! h
        exact (not_lt_of_ge (hf.monotoneOn hi hn h)) hy.1
      have hin : i ≤ n + 1 := by
        by_contra! h
        exact (not_lt_of_ge hy.2) (hf hnext hi h)
      have hieq : i = n + 1 := by omega
      simp [hieq, x]
    · exact mem_insert_of_mem _ ⟨hy, hgmem⟩
  have hlow : (1 : ℕ∞) ≤ s.encard := by
    simpa using encard_mono (singleton_subset_iff.mpr hx)
  have hcross : cross.encard ≤ 2 := cross_bound hg hspan hstep
  have hhigh : s.encard ≤ 3 :=
    (encard_mono hsub).trans ((encard_insert_le cross x).trans (by
      calc
        cross.encard + 1 ≤ 2 + 1 := add_le_add_left hcross 1
        _ = (3 : ℕ∞) := by decide))
  obtain ⟨k, hk, hkle⟩ := (ENat.le_natCast_iff (k := 3)).mp hhigh
  rw [hk] at hlow
  have hkge : 1 ≤ k := by exact_mod_cast hlow
  change s.encard ∈ ({1, 2, 3} : Set ℕ∞)
  rw [hk]
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl <;> simp

end OMA.P_oeis_a207385

open OMA.P_oeis_a207385 in
theorem OMA.solution : type_of% @OMA.S_oeis_a207385.main := by
  intro n hn
  exact ⟨rank_bound (prime_strict.strictMonoOn (Set.Ici 1)) log_strict (fun _ hm => log_span hm)
      hn (prime_step n),
    rank_bound log_strict (prime_strict.strictMonoOn (Set.Ici 1)) (fun m _ => prime_span m) hn (log_step hn)⟩
