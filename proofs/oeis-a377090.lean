import OMAStatements.S_oeis_a377090

namespace A377090PrimeGap
open OMA.S_oeis_a377090

private theorem next_good (l : List ℤ) :
    next l ∉ l ∧ (Int.natAbs (next l - l.getD 0 0)).Prime := by
  let M := l.toFinset.sup Int.natAbs
  let t := l.getD 0 0
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (M + t.natAbs + 1)
  let z : ℤ := t + (p : ℤ)
  have hz : (M : ℤ) < z := by
    dsimp [z]
    have ht : -t ≤ (t.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -t))
    omega
  have hzpos : 0 < z := by omega
  have hu : u (2 * z.natAbs - 1) = z := by
    have hza := Int.natAbs_of_nonneg (le_of_lt hzpos)
    unfold u
    split <;> (push_cast; omega)
  have nonempty : {r : ℕ | u r ∉ l ∧ (Int.natAbs (u r - l.getD 0 0)).Prime}.Nonempty := by
    refine ⟨2 * z.natAbs - 1, ?_⟩
    change u (2 * z.natAbs - 1) ∉ l ∧ (Int.natAbs (u (2 * z.natAbs - 1) - t)).Prime
    rw [hu]
    constructor
    · intro hm
      have hm' : z.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) (List.mem_toFinset.mpr hm)
      have hza := Int.natAbs_of_nonneg (le_of_lt hzpos)
      omega
    · have hh : z - t = (p : ℤ) := by dsimp [z]; omega
      simpa [hh] using hp'
  exact Nat.sInf_mem nonempty

private theorem terms_len (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem a_head (n : ℕ) : a n = (terms n).getD 0 0 := by
  unfold a
  rw [List.getD_reverse _ (by rw [terms_len]; omega), terms_len]
  have h : n + 1 - 1 - n = 0 := by omega
  rw [h]

private theorem a_succ (n : ℕ) : a (n+1) = next (terms n) := by
  rw [a_head, terms]
  rfl

private theorem a_mem (m n : ℕ) (h : m ≤ n) : a m ∈ terms n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    decide
  | succ n ih =>
    rw [terms, List.mem_cons]
    by_cases hm : m ≤ n
    · exact Or.inr (ih hm)
    · have hh : m = n + 1 := by omega
      rw [hh, a_succ]
      exact Or.inl rfl

private theorem a_inj : Function.Injective a := by
  have aux : ∀ {m n : ℕ}, m < n → a m ≠ a n := by
    intro m n h eq
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [a_succ] at eq
    exact (next_good (terms k)).1 (eq ▸ a_mem m k (by omega))
  intro m n he
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact aux h he
  · exact aux h he.symm

private theorem a_prime (n : ℕ) : (Int.natAbs (a (n + 1) - a n)).Prime := by
  rw [a_succ, a_head n]
  exact (next_good (terms n)).2

-- Nontrivial divisors for the 400 consecutive integers starting at 25056082088.
set_option maxRecDepth 2400 in
private def factors : Vector ℕ 400 := ⟨#[
  2, 3, 2, 3769, 2, 7, 2, 3, 2, 19, 2, 29, 2, 3, 2, 13,
  2, 5, 2, 3, 2, 8863, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3,
  2, 7, 2, 1871, 2, 3, 2, 1277, 2, 13, 2, 3, 2, 37, 2, 5,
  2, 3, 2, 11, 2, 110597, 2, 3, 2, 5, 2, 661, 2, 3, 2, 53,
  2, 9043, 2, 3, 2, 29, 2, 373, 2, 3, 2, 7, 2, 5, 2, 3,
  2, 151, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 11,
  2, 3, 2, 16879, 2, 13591, 2, 3, 2, 131, 2, 5, 2, 3, 2, 223,
  2, 691, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 17, 2, 3,
  2, 23, 2, 7, 2, 3, 2, 11831, 2, 5, 2, 3, 2, 3637, 2, 3631,
  2, 3, 2, 5, 2, 41, 2, 3, 2, 43, 2, 25111, 2, 3, 2, 7,
  2, 11, 2, 3, 2, 313, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3,
  2, 5, 2, 61, 2, 3, 2, 11, 2, 29, 2, 3, 2, 13297, 2, 251,
  2, 3, 2, 1201, 2, 5, 2, 3, 2, 7, 2, 311, 2, 3, 2, 5,
  2, 10789, 2, 3, 2, 1009, 2, 7, 2, 3, 2, 167, 2, 23, 2, 3,
  2, 93913, 2, 5, 2, 3, 2, 41, 2, 79, 2, 3, 2, 5, 2, 43,
  2, 3, 2, 7, 2, 8807, 2, 3, 2, 11, 2, 63347, 2, 3, 2, 1487,
  2, 5, 2, 3, 2, 17, 2, 31, 2, 3, 2, 5, 2, 23201, 2, 3,
  2, 2473, 2, 13, 2, 3, 2, 277, 2, 8581, 2, 3, 2, 7, 2, 5,
  2, 3, 2, 647, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 14057,
  2, 67, 2, 3, 2, 80449, 2, 71, 2, 3, 2, 11, 2, 5, 2, 3,
  2, 10529, 2, 163, 2, 3, 2, 5, 2, 17, 2, 3, 2, 78007, 2, 149,
  2, 3, 2, 241, 2, 7, 2, 3, 2, 857, 2, 5, 2, 3, 2, 19,
  2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 601, 2, 3,
  2, 7, 2, 113, 2, 3, 2, 9871, 2, 5, 2, 3, 2, 11, 2, 7,
  2, 3, 2, 5, 2, 19, 2, 3, 2, 137, 2, 41, 2, 3, 2, 2531], rfl⟩

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1500000 in
private theorem gap_check : ∀ i : Fin 400,
    2 ≤ factors[i] ∧ factors[i] < 25056082088 + i.val ∧
      (25056082088 + i.val) % factors[i] = 0 := by
  decide +kernel

private theorem gap (n : ℕ) (h₁ : 25056082088 ≤ n) (h₂ : n ≤ 25056082487) : ¬ n.Prime := by
  let j : Fin 400 := ⟨n - 25056082088, by omega⟩
  have he : 25056082088 + j.val = n := by dsimp [j]; omega
  have hc := gap_check j
  rw [he] at hc
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hc.2.2) hc.1 hc.2.1

private theorem abs_nat_cast (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (by exact_mod_cast hx)]
    simpa only [Int.cast_natCast] using
      congrArg (fun i : ℤ => (i : ℝ)) (Int.natAbs_of_nonneg hx)
  · rw [abs_of_nonpos (by exact_mod_cast le_of_not_ge hx)]
    simpa only [Int.cast_natCast, Int.cast_neg] using
      congrArg (fun i : ℤ => (i : ℝ)) (Int.ofNat_natAbs_of_nonpos (le_of_not_ge hx))

private theorem narrow
    (hb : ∀ n : ℕ, |(|(a n : ℝ)| - (n : ℝ) / 2)| < 2 * Real.log (n + 2))
    (n : ℕ) (hn : n ≤ 25056082387) :
    (n : ℝ) / 2 - 49 < (a n).natAbs ∧ (a n).natAbs < (n : ℝ) / 2 + 49 := by
  have hn' : (n : ℝ) ≤ 25056082387 := by exact_mod_cast hn
  have hlog : Real.log ((n : ℝ) + 2) < Real.log ((2 : ℝ) ^ 35) := by
    apply Real.log_lt_log (by positivity)
    norm_num
    linarith
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have H := hb n
  have HH : 2 * Real.log ((n : ℝ) + 2) < 49 := by linarith [Real.log_two_lt_d9]
  rw [← abs_nat_cast] at H
  have h := abs_lt.mp (lt_trans H HH)
  constructor <;> linarith

private theorem sameSign
    (hb : ∀ n : ℕ, |(|(a n : ℝ)| - (n : ℝ) / 2)| < 2 * Real.log (n + 2))
    (n : ℕ) (h₁ : 25056082187 ≤ n) (h₂ : n < 25056082387) :
    (0 ≤ a n ↔ 0 ≤ a (n+1)) := by
  have h := narrow hb n (by omega)
  have h' := narrow hb (n+1) (by omega)
  have hlo : (25056082187 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h₁
  have hhi : (n : ℝ) < 25056082387 := by exact_mod_cast h₂
  push_cast at h'
  let d := (a (n+1) - a n).natAbs
  have forbid (hd : d = (a n).natAbs + (a (n+1)).natAbs) : False := by
    have hd' : (d : ℝ) = ((a n).natAbs : ℝ) + ((a (n+1)).natAbs : ℝ) := by exact_mod_cast hd
    have L : (25056082088 : ℝ) ≤ (d : ℝ) := by linarith [h.1,h'.1]
    have U : (d : ℝ) ≤ 25056082487 := by linarith [h.2,h'.2]
    exact gap d (by exact_mod_cast L) (by exact_mod_cast U) (a_prime n)
  by_cases a0 : 0 ≤ a n <;> by_cases b0 : 0 ≤ a (n+1)
  · exact iff_of_true a0 b0
  · exfalso
    apply forbid
    have h₀ := Int.natAbs_of_nonneg a0
    have h₁' := Int.ofNat_natAbs_of_nonpos (le_of_not_ge b0)
    have hd := Int.ofNat_natAbs_of_nonpos (a := a (n+1) - a n) (by omega)
    change (a (n+1) - a n).natAbs = _
    omega
  · exfalso
    apply forbid
    have h₀ := Int.ofNat_natAbs_of_nonpos (le_of_not_ge a0)
    have h₁' := Int.natAbs_of_nonneg b0
    have hd := Int.natAbs_of_nonneg (a := a (n+1) - a n) (by omega)
    change (a (n+1) - a n).natAbs = _
    omega
  · exact iff_of_false a0 b0

private theorem contradiction
    (hb : ∀ n : ℕ, |(|(a n : ℝ)| - (n : ℝ) / 2)| < 2 * Real.log (n + 2)) : False := by
  let s : ℕ := 25056082187
  let K : ℕ := 12528041044
  have sign : ∀ r ≤ 200, (0 ≤ a (s + r) ↔ 0 ≤ a s) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have h := sameSign hb (s+r) (by dsimp [s]; omega) (by dsimp [s]; omega)
      exact h.symm.trans (ih (by omega))
  have bounds (i : Fin 201) : K ≤ (a (s+i.val)).natAbs ∧ (a (s+i.val)).natAbs < K+200 := by
    have hi := i.isLt
    have h := narrow hb (s + i.val) (by dsimp [s]; omega)
    have hh : (i.val : ℝ) ≤ 200 := by exact_mod_cast (show i.val ≤ 200 by omega)
    have hl : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
    push_cast at h
    have L : (K : ℝ) ≤ (a (s+i.val)).natAbs := by
      dsimp [K,s] at *
      linarith [h.1]
    have U : ((a (s+i.val)).natAbs : ℝ) < (K : ℝ) + 200 := by
      dsimp [K,s] at *
      linarith [h.2]
    exact ⟨by exact_mod_cast L, by exact_mod_cast U⟩
  let f : Fin 201 → Fin 200 := fun i => ⟨(a (s+i.val)).natAbs - K, by have h := bounds i; omega⟩
  have hf : Function.Injective f := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    have b₁ := (bounds i).1
    have b₂ := (bounds j).1
    have hea := congrArg Fin.val he
    change (a (s+i.val)).natAbs - K = (a (s+j.val)).natAbs - K at hea
    have heq : (a (s+i.val)).natAbs = (a (s+j.val)).natAbs := by omega
    have si := sign i.val (by omega)
    have sj := sign j.val (by omega)
    have hsame : a (s+i.val) = a (s+j.val) := by
      by_cases hs : 0 ≤ a s
      · have e₁ := Int.natAbs_of_nonneg (si.mpr hs)
        have e₂ := Int.natAbs_of_nonneg (sj.mpr hs)
        omega
      · have e₁ := Int.ofNat_natAbs_of_nonpos (le_of_not_ge (hs ∘ si.mp))
        have e₂ := Int.ofNat_natAbs_of_nonpos (le_of_not_ge (hs ∘ sj.mp))
        omega
    have hh := a_inj hsame
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective f hf
  simp at hcard

end A377090PrimeGap

/-- The logarithmic deviation bound fails, regardless of surjectivity. The method
uses the prime-gap pigeonhole mechanism in Section 4 of Qingzhen Hu's report
(https://doi.org/10.5281/zenodo.24641543), with a finite divisor certificate. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377090.main) := by
  intro h
  exact A377090PrimeGap.contradiction h.2
