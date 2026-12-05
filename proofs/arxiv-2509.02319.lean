import OMAStatements.S_arxiv_2509_02319

namespace OMA.Ver

theorem no_root_two (p : ℕ) (hp : 2 ≤ p) (r : ℚ) (h : r ^ p = 2) : False := by
  have hr : ((r : ℝ)) ^ p = ((2 : ℤ) : ℝ) := by exact_mod_cast h
  have hirr : Irrational (r : ℝ) := by
    apply irrational_nrt_of_notint_nrt p 2 hr _ (by omega)
    rintro ⟨y, hy⟩
    rw [hy] at hr
    have hy2 : y ^ p = 2 := by exact_mod_cast hr
    have hn : y.natAbs ^ p = 2 := by
      have h3 := congrArg Int.natAbs hy2
      simpa [Int.natAbs_pow] using h3
    rcases Nat.lt_or_ge y.natAbs 2 with h1 | h1
    · have h01 : y.natAbs = 0 ∨ y.natAbs = 1 := by omega
      rcases h01 with h0 | h0
      · rw [h0, zero_pow (by omega)] at hn
        omega
      · rw [h0, one_pow] at hn
        omega
    · have h4 : 4 ≤ y.natAbs ^ p :=
        calc 4 = 2 ^ 2 := rfl
          _ ≤ y.natAbs ^ 2 := Nat.pow_le_pow_left h1 2
          _ ≤ y.natAbs ^ p := Nat.pow_le_pow_right (by omega) hp
      omega
  exact (Rat.not_irrational r) hirr

theorem back (d : ℕ) (e : Fin (d + 1) → ℕ)
    (h : ∀ y : Fin (d + 1) → ℚ, (∃ i, y i ≠ 0) →
      ∃ (c : ℚ) (x : Fin (d + 1) → ℚ), c ≠ 0 ∧ ∀ i, x i ^ e i = c * y i) :
    Pairwise (fun i j => Nat.Coprime (e i) (e j)) := by
  intro i j hij
  by_contra hc
  obtain ⟨p, hp, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  obtain ⟨c, x, hc0, hx⟩ :=
    h (fun k => if k = i then 1 else if k = j then 2 else 0) ⟨i, by simp⟩
  have h1 := hx i
  have h2 := hx j
  simp only [if_true] at h1
  rw [if_neg (Ne.symm hij), if_pos rfl] at h2
  rw [ha, pow_mul'] at h1
  rw [hb, pow_mul'] at h2
  have hu : x i ^ a ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at h1
    apply hc0
    linarith
  apply no_root_two p hp.two_le (x j ^ b / x i ^ a)
  rw [div_pow, h1, h2]
  field_simp

def F {d : ℕ} (e : Fin (d + 1) → ℕ) (j : Fin (d + 1)) : ℕ := ∏ k ∈ Finset.univ.erase j, e k

theorem bez (F e : ℕ) (he : 0 < e) (hcop : Nat.Coprime F e) : ∃ t s : ℕ, F * t + 1 = e * s := by
  rcases Nat.lt_or_ge 1 e with h1 | h1
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
    have hdm := Nat.div_add_mod (F * m) e
    rw [hm] at hdm
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, (e' + 1) * q + 1 = F * m := ⟨_, hdm⟩
    refine ⟨m * e', q * e' + 1, ?_⟩
    rw [← mul_assoc, ← hq]
    ring
  · have he1 : e = 1 := by omega
    exact ⟨0, 1, by rw [he1]; rfl⟩

theorem fwd (d : ℕ) (e : Fin (d + 1) → ℕ) (he : ∀ i, 0 < e i)
    (hco : Pairwise (fun i j => Nat.Coprime (e i) (e j))) (y : Fin (d + 1) → ℚ) :
    ∃ (c : ℚ) (x : Fin (d + 1) → ℚ), c ≠ 0 ∧ ∀ i, x i ^ e i = c * y i := by
  have hF : ∀ j, ∃ t s : ℕ, F e j * t + 1 = e j * s := by
    intro j
    apply bez _ _ (he j)
    apply Nat.Coprime.prod_left
    intro k hk
    exact hco (Finset.ne_of_mem_erase hk)
  choose t s hts using hF
  have hy' : ∀ j, (if y j = 0 then (1 : ℚ) else y j) ≠ 0 := by
    intro j
    split_ifs with h0
    · exact one_ne_zero
    · exact h0
  refine ⟨∏ j, (if y j = 0 then (1 : ℚ) else y j) ^ (F e j * t j),
    fun i => if y i = 0 then 0 else y i ^ s i *
      ∏ j ∈ Finset.univ.erase i, (if y j = 0 then (1 : ℚ) else y j) ^ ((F e j / e i) * t j), ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hy' j))
  · intro i
    by_cases hyi : y i = 0
    · simp only [hyi, if_true, mul_zero]
      exact zero_pow (he i).ne'
    · simp only [hyi, if_false]
      rw [mul_pow, ← pow_mul, ← Finset.prod_pow]
      have hprod : ∏ j ∈ Finset.univ.erase i,
          ((if y j = 0 then (1 : ℚ) else y j) ^ ((F e j / e i) * t j)) ^ e i =
          ∏ j ∈ Finset.univ.erase i, (if y j = 0 then (1 : ℚ) else y j) ^ (F e j * t j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hdiv : e i ∣ F e j :=
          Finset.dvd_prod_of_mem e
            (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ i⟩)
        rw [← pow_mul]
        congr 1
        rw [mul_right_comm, Nat.div_mul_cancel hdiv]
      rw [hprod, ← Finset.mul_prod_erase Finset.univ
        (fun j => (if y j = 0 then (1 : ℚ) else y j) ^ (F e j * t j)) (Finset.mem_univ i)]
      simp only [hyi, if_false]
      rw [mul_comm (s i) (e i), ← hts i, pow_succ]
      ring

end OMA.Ver

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02319.main := by
  intro d weight hw
  constructor
  · exact OMA.Ver.back d _
  · intro hco y _
    apply OMA.Ver.fwd d _ _ hco y
    intro i
    have hL : Finset.univ.lcm weight ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨k, -, hk⟩ := h0
      exact (hw k).ne' hk
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) (Finset.dvd_lcm (Finset.mem_univ i))) (hw i)
