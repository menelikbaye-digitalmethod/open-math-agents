import OMAStatements.S_oeis_a293559
import Mathlib

open OMA.S_oeis_a293559 Polynomial

private lemma nt {n d a b : ℕ} (hd0 : 0 < d) (hdn : d < n)
    (hab : Nat.Coprime a b) (h : a ^ n * n ^ d = (n + 1) ^ d * b ^ n) : False := by
  have hn0 : 0 < n := by omega
  have hcop : Nat.Coprime (n ^ d) ((n + 1) ^ d) := (by simp : Nat.Coprime n (n + 1)).pow _ _
  have h1 : b ^ n ∣ n ^ d := (hab.pow n n).symm.dvd_of_dvd_mul_left ⟨(n + 1) ^ d, by rw [h]; ring⟩
  have h2 : n ^ d ∣ b ^ n := hcop.dvd_of_dvd_mul_left ⟨a ^ n, by rw [← h]; ring⟩
  have hB : b ^ n = n ^ d := Nat.dvd_antisymm h1 h2
  have hA : a ^ n = (n + 1) ^ d := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < n ^ d) (by rw [hB] at h; linarith)
  have hbn : b < n := lt_of_pow_lt_pow_left₀ n (by omega) (hB ▸ Nat.pow_lt_pow_right (by omega) hdn)
  have hba : b < a := lt_of_pow_lt_pow_left₀ n (by omega) (by rw [hA, hB]; exact Nat.pow_lt_pow_left (by omega) (by omega))
  have hkey : a * n < b * (n + 1) := lt_of_pow_lt_pow_left₀ n (by omega) (by
    rw [mul_pow, mul_pow, hA, hB, show n ^ n = n ^ d * n ^ (n - d) by rw [← pow_add]; congr 1; omega,
        show (n + 1) ^ n = (n + 1) ^ d * (n + 1) ^ (n - d) by rw [← pow_add]; congr 1; omega]
    have : n ^ (n - d) < (n + 1) ^ (n - d) := Nat.pow_lt_pow_left (by omega) (by omega)
    have : 0 < (n + 1) ^ d * n ^ d := by positivity
    nlinarith)
  nlinarith

private lemma irrQ (n : ℕ) (hn : 1 ≤ n) : Irreducible (X ^ n - C (((n : ℚ) + 1) / n)) := by
  set c : ℚ := ((n : ℚ) + 1) / n
  have hmon : (X ^ n - C c).Monic := monic_X_pow_sub_C c (by omega)
  have hdeg : (X ^ n - C c).natDegree = n := natDegree_X_pow_sub_C
  rw [hmon.irreducible_iff_natDegree]
  refine ⟨fun h1 => by rw [h1] at hdeg; simp at hdeg; omega, fun f g hf hg hfg => ?_⟩
  by_contra hne; push Not at hne
  have hsum : f.natDegree + g.natDegree = n := by rw [← hdeg, ← hfg, hf.natDegree_mul hg]
  set d := f.natDegree
  have hd0 : 0 < d := Nat.pos_of_ne_zero hne.1
  have hdn : d < n := by have := Nat.pos_of_ne_zero hne.2; omega
  set F : ℂ[X] := f.map (algebraMap ℚ ℂ)
  have hFm : F.Monic := hf.map _
  have hFd : F.natDegree = d := natDegree_map _
  have hspl : F.Splits := IsAlgClosed.splits F
  have hroot : ∀ z ∈ F.roots, z ^ n = (c : ℂ) := fun z hz => by
    have hz0 : F.eval z = 0 := (mem_roots hFm.ne_zero).mp hz
    have : ((X ^ n - C c).map (algebraMap ℚ ℂ)).eval z = 0 := by
      rw [← hfg, Polynomial.map_mul, eval_mul, hz0, zero_mul]
    simpa [sub_eq_zero] using this
  have hprod : F.roots.prod ^ n = (c : ℂ) ^ d := by
    rw [← Multiset.map_id' F.roots, ← Multiset.prod_map_pow,
        Multiset.map_congr rfl hroot]; simp [← hspl.natDegree_eq_card_roots, hFd]
  set t : ℚ := (-1) ^ d * f.coeff 0
  have htC : (t : ℂ) = F.roots.prod := by
    have h0 : F.coeff 0 = (-1) ^ d * F.roots.prod := by rw [hspl.coeff_zero_eq_prod_roots_of_monic hFm, hFd]
    have hc0 : F.coeff 0 = ((f.coeff 0 : ℚ) : ℂ) := by rw [coeff_map]; rfl
    simp only [t]; push_cast; rw [← hc0, h0, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  have htq : t ^ n = c ^ d := by
    have : ((t ^ n : ℚ) : ℂ) = ((c ^ d : ℚ) : ℂ) := by push_cast; rw [htC, hprod]
    exact_mod_cast this
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have key : t ^ n * (n : ℚ) ^ d = ((n : ℚ) + 1) ^ d := by
    rw [htq, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn0)]
  have hb0 : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  rw [← Rat.num_div_den t, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hb0)] at key
  have keyZ : t.num ^ n * ((n : ℕ) : ℤ) ^ d = (((n + 1 : ℕ)) : ℤ) ^ d * (t.den : ℤ) ^ n := by
    push_cast; exact_mod_cast key
  have keyN : t.num.natAbs ^ n * n ^ d = (n + 1) ^ d * t.den ^ n := by
    simpa [Int.natAbs_mul, Int.natAbs_pow, show ((n : ℤ) + 1).natAbs = n + 1 by omega] using congrArg Int.natAbs keyZ
  exact nt hd0 hdn t.reduced keyN

theorem OMA.solution : type_of% @OMA.S_oeis_a293559.main := by
  intro H n hn
  have hprim : (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)).IsPrimitive := fun r hr => by
    rw [C_dvd_iff_dvd_coeff] at hr
    have h0 := hr 0; have h1 := hr n
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, show n ≠ 0 by omega,
      show (0 : ℕ) ≠ n by omega, ↓reduceIte, mul_zero, mul_one, zero_sub, sub_zero] at h0 h1
    exact isUnit_of_dvd_one (by simpa [show -(-((n : ℤ) + 1)) - n = 1 by ring] using dvd_sub (dvd_neg.mpr h0) h1)
  have hirrP : Irreducible (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)) := by
    rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hm : (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)).map (Int.castRingHom ℚ) =
        C (n : ℚ) * (X ^ n - C (((n : ℚ) + 1) / n)) := by
      simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hn0]; simp
    rw [hm, irreducible_isUnit_mul (isUnit_C.mpr (Ne.isUnit hn0))]
    exact irrQ n hn
  let f : Fin 2 → Polynomial ℤ := ![X, C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)]
  have hirr : ∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff := fun i => by
    fin_cases i
    · simp [f, irreducible_X]
    · refine ⟨hirrP, ?_⟩
      have hlc : (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)).leadingCoeff = (n : ℤ) := by
        rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_C_mul_X_pow]
        rw [degree_C_mul_X_pow n (by omega)]
        exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (show 0 < n by omega))
      change 0 < (C (n : ℤ) * X ^ n - C ((n : ℤ) + 1)).leadingCoeff; rw [hlc]; omega
  have hloc : ∀ q : ℕ, q.Prime → ∃ m : ℤ, ¬ (q : ℤ) ∣ ∏ i, (f i).eval m := fun q hq =>
    ⟨1, by simp [f, Fin.prod_univ_two]; intro h; exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)⟩
  obtain ⟨m, hm⟩ := (H 2 f hirr hloc).nonempty
  have h0 := hm 0; have h1 := hm 1; simp [f] at h0 h1
  refine ⟨m, h0.2, ?_⟩
  have hm1 : 1 ≤ m ^ n := Nat.one_le_pow _ _ h0.2.pos
  have hN : n + 1 < n * m ^ n := by exact_mod_cast h1.1
  have e : (n * (m ^ n - 1) - 1 : ℕ) = ((n : ℤ) * m ^ n - (n + 1)).natAbs := by
    rw [show n * (m ^ n - 1) - 1 = n * m ^ n - (n + 1) by rw [Nat.mul_sub, mul_one]; omega,
        ← Int.natCast_inj, Int.natCast_natAbs, abs_of_pos (by linarith), Nat.cast_sub hN.le]
    push_cast; ring
  rw [e]; exact h1.2
