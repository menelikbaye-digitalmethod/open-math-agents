import OMAStatements.S_oeis_a189888

namespace OMA.Aux_oeis_a189888

open OMA.S_oeis_a189888

private lemma records_infinite (f : ℕ → ℕ) (hf : ∀ n, 1 ≤ n → n < f n) :
    {v | ∃ m : ℕ, 1 ≤ m ∧ f m = v ∧ ∀ k : ℕ, m < k → f m < f k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  let S : Set ℕ := {v | ∃ m, a + 1 ≤ m ∧ f m = v}
  have hSne : S.Nonempty := ⟨f (a + 1), a + 1, le_rfl, rfl⟩
  let v := sInf S
  obtain ⟨m0, hm0_ge, hfm0⟩ := Nat.sInf_mem hSne
  have hm0_lt : m0 < v := by have := hf m0 (by omega); omega
  let T : Finset ℕ := (Finset.range v).filter (fun m => a + 1 ≤ m ∧ f m = v)
  have hm0_mem : m0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm0_lt, hm0_ge, hfm0⟩
  let m := T.max' ⟨m0, hm0_mem⟩
  obtain ⟨hm_range, hm_ge, hfm⟩ := Finset.mem_filter.mp (T.max'_mem ⟨m0, hm0_mem⟩)
  change a + 1 ≤ m at hm_ge
  change f m = v at hfm
  have hm_lt : m < v := Finset.mem_range.mp hm_range
  refine ⟨v, ⟨m, by omega, hfm, fun k hk => ?_⟩, by omega⟩
  have hv_le : v ≤ f k := Nat.sInf_le ⟨k, by omega, rfl⟩
  rw [hfm]
  by_contra hnot
  have hfk_eq : f k = v := by omega
  have hk_lt : k < v := by have := hf k (by omega); omega
  have hk_mem : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, by omega, hfk_eq⟩
  have hk_le : k ≤ m := Finset.le_max' T k hk_mem
  omega

private lemma exists_good (hD : Dickson) (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ (p - 6 * n).Prime ∧ (p + 6 * n).Prime ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ ((p - 6 * k).Prime ∧ (p + 6 * k).Prime) := by
  let s : ℕ → ℕ := fun k => if k = 0 then 6 else Nat.nth Nat.Prime (12 * n + k)
  let a : ℕ → ℕ := fun k => if k = 0 then 1 else s k - 6 * k
  have hs0 : s 0 = 6 := rfl
  have hs_prime : ∀ k, k ≠ 0 → (s k).Prime := by
    intro k hk; simp only [s, hk, ↓reduceIte]; exact Nat.prime_nth_prime _
  have hs_big : ∀ k, k ≠ 0 → 12 * n + k + 2 ≤ s k := by
    intro k hk; simp only [s, hk, ↓reduceIte]; exact Nat.add_two_le_nth_prime _
  have hs_ne : ∀ i ∈ Finset.range n, s i ≠ 0 := by
    intro i _
    by_cases hi : i = 0
    · simp [s, hi]
    · exact (hs_prime i hi).ne_zero
  have hpp : (↑(Finset.range n) : Set ℕ).Pairwise (Function.onFun Nat.Coprime s) := by
    intro i _ j _ hij
    change Nat.Coprime (s i) (s j)
    by_cases hi : i = 0
    · have hj : j ≠ 0 := by omega
      have hpj := hs_prime j hj
      have hbj := hs_big j hj
      rw [hi, hs0]
      exact ((Nat.Prime.coprime_iff_not_dvd hpj).2 fun h => by
        have := Nat.le_of_dvd (by decide) h; omega).symm
    · by_cases hj : j = 0
      · have hpi := hs_prime i hi
        have hbi := hs_big i hi
        rw [hj, hs0]
        exact (Nat.Prime.coprime_iff_not_dvd hpi).2 fun h => by
          have := Nat.le_of_dvd (by decide) h; omega
      · have hne : s i ≠ s j := by
          simp only [s, hi, hj, ↓reduceIte]
          exact fun h => hij (by
            have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
            omega)
        exact (Nat.coprime_primes (hs_prime i hi) (hs_prime j hj)).2 hne
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset a s (Finset.range n) hs_ne hpp
  let M : ℕ := ∏ i ∈ Finset.range n, s i
  have hMpos : 0 < M := Finset.prod_pos fun i hi => Nat.pos_of_ne_zero (hs_ne i hi)
  have hsM : ∀ i ∈ Finset.range n, s i ∣ M := fun i hi => Finset.dvd_prod_of_mem s hi
  have h6M : 6 ∣ M := hsM 0 (Finset.mem_range.mpr hn)
  have hc0 : (6 : ℤ) ∣ (c : ℤ) - 1 := by
    have hmod : c % 6 = 1 := hc 0 (Finset.mem_range.mpr hn)
    exact ⟨(c / 6 : ℕ), by omega⟩
  have hck : ∀ k, 0 < k → k < n → s k ∣ c + 6 * k := by
    intro k hk0 hkn
    have hmod := hc k (Finset.mem_range.mpr hkn)
    have hk_ne : k ≠ 0 := by omega
    simp only [a, hk_ne, ↓reduceIte] at hmod
    have hbig := hs_big k hk_ne
    have hsk_gt : 6 * k < s k := by omega
    have hd : (s k : ℤ) ∣ (c : ℤ) + 6 * k := by
      have hm := (Nat.modEq_iff_dvd).mp hmod.symm
      rw [Nat.cast_sub hsk_gt.le] at hm
      have e : (c : ℤ) + 6 * k = ((c : ℤ) - ((s k : ℤ) - 6 * k)) + (s k : ℤ) := by ring
      rw [e]
      exact dvd_add hm (dvd_refl _)
    exact Int.natCast_dvd_natCast.1 hd
  let slope : Fin 3 → ℤ := fun _ => (M : ℤ)
  let intercept : Fin 3 → ℤ := ![(c : ℤ) - 6 * n, (c : ℤ), (c : ℤ) + 6 * n]
  have hlocal : ∀ q : ℕ, q.Prime → ∃ x : ℤ, ∀ j : Fin 3, ¬ ((q : ℤ) ∣ slope j * x + intercept j) := by
    intro q hq
    by_cases hqM : q ∣ M
    · refine ⟨0, fun j hj => ?_⟩
      simp only [slope, mul_zero, zero_add] at hj
      have hqp : Prime (q : ℕ) := Nat.Prime.prime hq
      obtain ⟨i, hi, hqi⟩ := (hqp.dvd_finsetProd_iff s).mp hqM
      have hin : i < n := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · rw [hi0, hs0] at hqi
        have hqc : (q : ℤ) ∣ (c : ℤ) - 1 := dvd_trans (Int.natCast_dvd_natCast.2 hqi) hc0
        have hq6n : (q : ℤ) ∣ 6 * (n : ℤ) :=
          dvd_trans (Int.natCast_dvd_natCast.2 hqi) (dvd_mul_right 6 (n : ℤ))
        have hq1 : (q : ℤ) ∣ 1 := by
          fin_cases j <;> simp only [intercept] at hj
          · have : (1 : ℤ) = ((c : ℤ) - 6 * n) - ((c : ℤ) - 1) + 6 * n := by ring
            rw [this]; exact dvd_add (dvd_sub hj hqc) hq6n
          · have : (1 : ℤ) = (c : ℤ) - ((c : ℤ) - 1) := by ring
            rw [this]; exact dvd_sub hj hqc
          · have : (1 : ℤ) = ((c : ℤ) + 6 * n) - ((c : ℤ) - 1) - 6 * n := by ring
            rw [this]; exact dvd_sub (dvd_sub hj hqc) hq6n
        have h2 := hq.two_le
        have := Int.le_of_dvd (by decide) hq1
        omega
      · have hqs : q = s i := (Nat.prime_dvd_prime_iff_eq hq (hs_prime i hi0)).1 hqi
        subst hqs
        have hdvd : (s i : ℤ) ∣ (c : ℤ) + 6 * i := by
          exact_mod_cast hck i (by omega) hin
        have hbig := hs_big i hi0
        fin_cases j <;> simp only [intercept] at hj
        · have hdiff : (s i : ℤ) ∣ 6 * (i : ℤ) + 6 * n := by
            have e : 6 * (i : ℤ) + 6 * n = ((c : ℤ) + 6 * i) - ((c : ℤ) - 6 * n) := by ring
            rw [e]; exact dvd_sub hdvd hj
          have := Int.le_of_dvd (by omega) hdiff
          omega
        · have hdiff : (s i : ℤ) ∣ 6 * (i : ℤ) := by
            have e : 6 * (i : ℤ) = ((c : ℤ) + 6 * i) - (c : ℤ) := by ring
            rw [e]; exact dvd_sub hdvd hj
          have := Int.le_of_dvd (by omega) hdiff
          omega
        · have hdiff : (s i : ℤ) ∣ 6 * (n : ℤ) - 6 * i := by
            have e : 6 * (n : ℤ) - 6 * i = ((c : ℤ) + 6 * n) - ((c : ℤ) + 6 * i) := by ring
            rw [e]; exact dvd_sub hj hdvd
          have := Int.le_of_dvd (by omega) hdiff
          omega
    · by_contra hcon
      push Not at hcon
      choose g hg using fun x : Fin 4 => hcon (x : ℤ)
      obtain ⟨x1, x2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by decide)
      have h1 := hg x1
      have h2 := hg x2
      rw [heq] at h1
      have hsub : (q : ℤ) ∣ (M : ℤ) * ((x1 : ℤ) - (x2 : ℤ)) := by
        have e : (M : ℤ) * ((x1 : ℤ) - (x2 : ℤ)) =
            (slope (g x2) * (x1 : ℤ) + intercept (g x2)) -
            (slope (g x2) * (x2 : ℤ) + intercept (g x2)) := by ring
        rw [e]; exact dvd_sub h1 h2
      rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hsub with hqMint | hqx
      · exact hqM (Int.natCast_dvd_natCast.1 hqMint)
      · have hnz : ((x1 : ℤ) - (x2 : ℤ)).natAbs ≠ 0 := by
          intro hz
          have : (x1 : ℤ) - (x2 : ℤ) = 0 := Int.natAbs_eq_zero.mp hz
          apply hne; ext; omega
        have hqdvd : q ∣ ((x1 : ℤ) - (x2 : ℤ)).natAbs := Int.natCast_dvd.mp hqx
        have hqle : q ≤ ((x1 : ℤ) - (x2 : ℤ)).natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hqdvd
        have habs : ((x1 : ℤ) - (x2 : ℤ)).natAbs ≤ 3 := by omega
        have hq23 : q = 2 ∨ q = 3 := by have := hq.two_le; omega
        have hq6 : q ∣ 6 := by rcases hq23 with rfl | rfl <;> decide
        exact hqM (dvd_trans hq6 h6M)
  have hinf := hD 3 slope intercept (by decide) (fun _ => Int.natCast_pos.mpr hMpos) hlocal
  obtain ⟨x, hx0, hx⟩ := hinf.nonempty
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  simp only [slope, intercept, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have h0ge : 2 ≤ (M : ℤ) * x + ((c : ℤ) - 6 * n) := by
    have := h0.two_le; omega
  let p : ℕ := M * x + c
  have hp_eq : ((M : ℤ) * x + (c : ℤ)).toNat = p := by omega
  have hm_eq : ((M : ℤ) * x + ((c : ℤ) - 6 * n)).toNat = p - 6 * n := by omega
  have ha_eq : ((M : ℤ) * x + ((c : ℤ) + 6 * n)).toNat = p + 6 * n := by omega
  rw [hp_eq] at h1
  rw [hm_eq] at h0
  rw [ha_eq] at h2
  refine ⟨p, h1, h0, h2, ?_⟩
  rintro k hk hkn ⟨_, hpk⟩
  have hdiv : s k ∣ p + 6 * k := by
    have hskM : s k ∣ M := hsM k (Finset.mem_range.mpr hkn)
    have h1d : s k ∣ M * x := dvd_mul_of_dvd_left hskM x
    have h2d : s k ∣ c + 6 * k := hck k hk hkn
    have : p + 6 * k = M * x + (c + 6 * k) := by dsimp [p]; omega
    rw [this]; exact dvd_add h1d h2d
  have hsk_le : s k ≤ M := Nat.le_of_dvd hMpos (hsM k (Finset.mem_range.mpr hkn))
  have hgt : s k < p + 6 * k := by
    have : M ≤ M * x := Nat.le_mul_of_pos_right M hx0
    dsimp [p]; omega
  rcases hpk.eq_one_or_self_of_dvd (s k) hdiv with h_one | h_eq
  · have := (hs_prime k (by omega)).two_le; omega
  · omega

end OMA.Aux_oeis_a189888

open OMA.S_oeis_a189888 in
theorem OMA.solution : type_of% @OMA.S_oeis_a189888.main := by
  intro hD
  refine OMA.Aux_oeis_a189888.records_infinite A139602 fun n hn => ?_
  obtain ⟨p, hp⟩ := OMA.Aux_oeis_a189888.exists_good hD n hn
  have hne : ({p : ℕ | p.Prime ∧ (p - 6 * n).Prime ∧ (p + 6 * n).Prime ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ ((p - 6 * k).Prime ∧ (p + 6 * k).Prime)}).Nonempty := ⟨p, hp⟩
  have hmem := Nat.sInf_mem hne
  have h2 := hmem.2.1.two_le
  unfold A139602
  omega
