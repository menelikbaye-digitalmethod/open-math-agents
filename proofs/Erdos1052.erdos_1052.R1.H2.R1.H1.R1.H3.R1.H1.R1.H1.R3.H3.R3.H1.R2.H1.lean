import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2

private theorem stable_mono_nat (g : ℕ → ℕ) (D : ℕ)
    (hg : Monotone g) (hD : ∀ i, g i ≤ D) :
    ∃ N : ℕ, ∀ i ≥ N, g i = g N := by
  classical
  let P (d : ℕ) : Prop := ∃ i : ℕ, g i + d = D
  have hP : ∃ d, P d := by
    have hzero := hD 0
    exact ⟨D - g 0, 0, by omega⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hP
  refine ⟨N, fun i hi => le_antisymm ?_ (hg hi)⟩
  have hiD := hD i
  have hiP : P (D - g i) := ⟨i, by omega⟩
  have hmin : Nat.find hP ≤ D - g i := Nat.find_min' hP hiP
  omega

private theorem uniform_first_occurrence (M : ℕ) (R : ℕ → ℕ → Prop) :
    ∃ N : ℕ, ∀ p ≤ M, (∃ j, R p j) → ∃ j < N, R p j := by
  classical
  let witness (p : ℕ) : ℕ := if hp : ∃ j, R p j then Nat.find hp else 0
  have bounded : ∀ m : ℕ, ∃ N : ℕ, ∀ p ≤ m, witness p < N := by
    intro m
    induction m with
    | zero =>
        refine ⟨witness 0 + 1, ?_⟩
        intro p hp
        have hp0 : p = 0 := by omega
        subst p
        omega
    | succ m ih =>
        obtain ⟨N, hN⟩ := ih
        refine ⟨max N (witness (m + 1) + 1), ?_⟩
        intro p hp
        by_cases heq : p = m + 1
        · subst p
          exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        · exact lt_of_lt_of_le (hN p (by omega)) (le_max_left _ _)
  obtain ⟨N, hN⟩ := bounded M
  refine ⟨N, ?_⟩
  intro p hp hex
  refine ⟨witness p, hN p hp, ?_⟩
  simpa only [witness, dif_pos hex] using Nat.find_spec hex
private theorem finiteTail_periodic
    (t : ℕ → ℕ) (D base : ℕ) (bounded : ∀ i, t i ≤ D)
    (backward : ∀ i j, base ≤ i → base ≤ j →
      t (i + 1) = t (j + 1) → t i = t j) :
    ∃ N d : ℕ, 0 < d ∧ ∀ j ≥ N, t (j + d) = t j := by
  classical
  suffices h : ∃ d : ℕ, 0 < d ∧ ∀ j ≥ base, t (j + d) = t j by
    obtain ⟨d, hd, per⟩ := h
    exact ⟨base, d, hd, per⟩
  by_contra h
  push Not at h
  have bad (d : Fin (D + 1)) : ∃ j, base ≤ j ∧ t (j + (d.val + 1)) ≠ t j :=
    h (d.val + 1) (by omega)
  let badIndex (d : Fin (D + 1)) : ℕ := Classical.choose (bad d)
  let start := base + ∑ d : Fin (D + 1), badIndex d
  have base_le_start : base ≤ start := by
    dsimp [start]
    omega
  have failure_le_start (d : Fin (D + 1)) : badIndex d ≤ start := by
    have hsum : badIndex d ≤ ∑ e : Fin (D + 1), badIndex e :=
      Finset.single_le_sum (f := badIndex) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ d)
    dsimp [start]
    omega
  let value (i : Fin (D + 2)) : Fin (D + 1) :=
    ⟨t (start + i.val), Nat.lt_succ_of_le (bounded _)⟩
  have repeated : ∃ i j : Fin (D + 2), i.val < j.val ∧ value i = value j := by
    by_contra noRepeat
    push Not at noRepeat
    have injective : Function.Injective value := by
      intro i j eq
      apply Fin.ext
      by_cases hlt : i.val < j.val
      · exact (noRepeat i j hlt eq).elim
      · by_cases hgt : j.val < i.val
        · exact (noRepeat j i hgt eq.symm).elim
        · omega
    have size := Fintype.card_le_of_injective value injective
    simp only [Fintype.card_fin] at size
    omega
  obtain ⟨i, j, hij, same⟩ := repeated
  let d := j.val - i.val
  have hd : 0 < d := by
    dsimp [d]
    omega
  have hdle : d ≤ D + 1 := by
    have hj := j.isLt
    dsimp [d]
    omega
  let index : Fin (D + 1) := ⟨d - 1, by omega⟩
  have index_gap : index.val + 1 = d := by
    dsimp [index]
    omega
  let top := start + i.val
  have start_le_top : start ≤ top := by
    dsimp [top]
    omega
  have top_eq : top + d = start + j.val := by
    dsimp [top, d]
    omega
  have match_top : t (top + d) = t top := by
    rw [top_eq]
    exact (congrArg Fin.val same).symm
  have rewind : ∀ k : ℕ, k ≤ top - base → t (top - k + d) = t (top - k) := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa only [Nat.sub_zero] using match_top
    | succ k ih =>
        intro hk
        have he := ih (by omega)
        apply backward (top - (k + 1) + d) (top - (k + 1)) (by omega) (by omega)
        rw [show top - (k + 1) + d + 1 = top - k + d by omega,
          show top - (k + 1) + 1 = top - k by omega]
        exact he
  have fails := Classical.choose_spec (bad index)
  change base ≤ badIndex index ∧ t (badIndex index + (index.val + 1)) ≠
    t (badIndex index) at fails
  have failure_le_top := (failure_le_start index).trans start_le_top
  have eq := rewind (top - badIndex index) (by have := fails.1; omega)
  rw [show top - (top - badIndex index) = badIndex index by omega] at eq
  exact fails.2 (by simpa only [index_gap] using eq)

private theorem compensatedNat_periodic
    (D M : ℕ) (f m t : ℕ → ℕ) (hf : StrictMono f) (hp : ∀ i, (f i).Prime)
    (hfstep : ∀ i, f (i + 1) + 1 = m i * f i) (hm : ∀ i, m i ≤ M)
    (ht : ∀ i, 0 < t i ∧ t i ≤ D)
    (htstep : ∀ i, m i * t i = D + t (i + 1)) :
    ∃ N d : ℕ, 0 < d ∧ ∀ i ≥ N, m (i + d) = m i := by
  classical
  let g (i : ℕ) := Nat.gcd D (t i)
  have hD : 0 < D := (ht 0).1.trans_le (ht 0).2
  have hgD (i : ℕ) : g i ∣ D := Nat.gcd_dvd_left _ _
  have hgt (i : ℕ) : g i ∣ t i := Nat.gcd_dvd_right _ _
  have hgp (i : ℕ) : 0 < g i := Nat.gcd_pos_of_pos_left _ hD
  have hgstep (i : ℕ) : g i ≤ g (i + 1) := by
    have hadd : g i ∣ D + t (i + 1) := by
      rw [← htstep i]
      exact dvd_mul_of_dvd_right (hgt i) _
    have hdvd : g i ∣ t (i + 1) := (Nat.dvd_add_iff_right (hgD i)).mpr hadd
    exact Nat.le_of_dvd (hgp _) (Nat.dvd_gcd (hgD i) hdvd)
  obtain ⟨a, ha⟩ := stable_mono_nat g D (monotone_nat_of_le_succ hgstep)
    (fun i => Nat.le_of_dvd hD (hgD i))
  let G := g a
  let A := D / G
  let x (i : ℕ) := t (a + i) / G
  let F (i : ℕ) := f (a + i)
  let u (i : ℕ) := m (a + i)
  have hG : 0 < G := hgp a
  have hAx : G * A = D := Nat.mul_div_cancel' (hgD a)
  have hxmul (i : ℕ) : G * x i = t (a + i) := by
    have hdiv : G ∣ t (a + i) := by
      have hdiv := hgt (a + i)
      rwa [ha (a + i) (by omega)] at hdiv
    exact Nat.mul_div_cancel' hdiv
  have hx (i : ℕ) : 0 < x i ∧ x i ≤ D := by
    constructor
    · by_contra! hzero
      have hz : x i = 0 := by omega
      have hmul := hxmul i
      rw [hz, Nat.mul_zero] at hmul
      exact (ne_of_gt (ht (a + i)).1) hmul.symm
    · exact (Nat.div_le_self _ _).trans (ht (a + i)).2
  have hcop (i : ℕ) : A.Coprime (x i) := by
    have heq : G * Nat.gcd A (x i) = G * 1 := by
      rw [← Nat.gcd_mul_left, hAx, hxmul, Nat.mul_one]
      exact ha (a + i) (by omega)
    exact Nat.eq_of_mul_eq_mul_left hG heq
  have hstep (i : ℕ) : u i * x i = A + x (i + 1) := by
    apply Nat.eq_of_mul_eq_mul_left hG
    calc
      G * (u i * x i) = u i * (G * x i) := by ac_rfl
      _ = m (a + i) * t (a + i) := by rw [hxmul]
      _ = D + t (a + (i + 1)) := by
        simpa only [Nat.add_assoc] using htstep (a + i)
      _ = G * (A + x (i + 1)) := by rw [Nat.mul_add, hAx, hxmul]
  let e (i : ℕ) : ℤ := (A : ℤ) * (F i : ℤ) - (x i : ℤ)
  have hestep (i : ℕ) : e (i + 1) = (u i : ℤ) * e i := by
    have h₁ : (F (i + 1) : ℤ) + 1 = (u i : ℤ) * (F i : ℤ) := by
      have h : F (i + 1) + 1 = u i * F i := by
        simpa only [F, u, Nat.add_assoc] using hfstep (a + i)
      exact_mod_cast h
    have h₂ : (u i : ℤ) * (x i : ℤ) = (A : ℤ) + (x (i + 1) : ℤ) := by
      exact_mod_cast hstep i
    dsimp only [e]
    rw [show (F (i + 1) : ℤ) = (u i : ℤ) * (F i : ℤ) - 1 by omega,
      show (x (i + 1) : ℤ) = (u i : ℤ) * (x i : ℤ) - (A : ℤ) by omega]
    ring
  have hpropagate (p j : ℕ) (hj : p ∣ u j) :
      ∀ i, j < i → (p : ℤ) ∣ e i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
        intro hi
        rw [hestep]
        by_cases heq : i = j
        · subst i
          exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hj) _
        · exact dvd_mul_of_dvd_right (ih (by omega)) _
  obtain ⟨b, hb⟩ := uniform_first_occurrence M (fun p j => p ∣ u j)
  let cutoff := max b (M + 1)
  have hcross (i j : ℕ) (hi : cutoff ≤ i) : (x i).Coprime (u j) := by
    by_contra hc
    obtain ⟨p, hprime, hpgcd⟩ := Nat.exists_prime_and_dvd hc
    have hpx := hpgcd.trans (Nat.gcd_dvd_left (x i) (u j))
    have hpu := hpgcd.trans (Nat.gcd_dvd_right (x i) (u j))
    have hupos : 0 < u j := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hsum : 0 < A + x (j + 1) :=
        (hx (j + 1)).1.trans_le (Nat.le_add_left _ _)
      have hs := hstep j
      rw [hz, Nat.zero_mul] at hs
      exact (ne_of_gt hsum) hs.symm
    have hpM : p ≤ M := (Nat.le_of_dvd hupos hpu).trans (hm (a + j))
    obtain ⟨j₀, hj₀, hpj₀⟩ := hb p hpM ⟨j, hpu⟩
    have hbi : b ≤ i := (le_max_left _ _).trans hi
    have hpe : (p : ℤ) ∣ e i := hpropagate p j₀ hpj₀ i (hj₀.trans_le hbi)
    have hpxZ : (p : ℤ) ∣ (x i : ℤ) := Int.natCast_dvd_natCast.mpr hpx
    have hpfZ : (p : ℤ) ∣ (A : ℤ) * (F i : ℤ) := by
      have h := dvd_add hpe hpxZ
      simpa [e] using h
    have hpf : p ∣ A * F i := by exact_mod_cast hpfZ
    rcases hprime.dvd_mul.mp hpf with hpd | hpf
    · have hpg : p ∣ Nat.gcd A (x i) := Nat.dvd_gcd hpd hpx
      have heq : Nat.gcd A (x i) = 1 := hcop i
      rw [heq] at hpg
      exact hprime.ne_one (Nat.dvd_one.mp hpg)
    · have hfi : i ≤ F i := by
        have h := hf.id_le (a + i)
        exact (Nat.le_add_left i a).trans h
      have hlarge : M < F i := ((le_max_right b (M + 1)).trans hi).trans hfi
      rcases (hp (a + i)).eq_one_or_self_of_dvd p hpf with heq | heq
      · exact hprime.ne_one heq
      · have hle : f (a + i) ≤ M := by rwa [← heq]
        exact (not_lt_of_ge hle) hlarge
  have hback (i j : ℕ) (hi : cutoff ≤ i) (hj : cutoff ≤ j)
      (heq : x (i + 1) = x (j + 1)) : x i = x j := by
    have hprod : u i * x i = u j * x j := by rw [hstep, hstep, heq]
    have h₁ : x i ∣ u j * x j := hprod ▸ dvd_mul_left (x i) (u i)
    have h₂ : x j ∣ u i * x i := hprod.symm ▸ dvd_mul_left (x j) (u j)
    exact Nat.dvd_antisymm ((hcross i j hi).dvd_of_dvd_mul_left h₁)
      ((hcross j i hj).dvd_of_dvd_mul_left h₂)
  obtain ⟨N, d, hd, hper⟩ := finiteTail_periodic x D cutoff (fun i => (hx i).2) hback
  refine ⟨a + N, d, hd, ?_⟩
  intro i hi
  have hni : N ≤ i - a := by omega
  have heq₁ := hper (i - a) hni
  have heq₂ := hper (i - a + 1) (by omega)
  have heq : u (i - a + d) = u (i - a) := by
    apply Nat.eq_of_mul_eq_mul_right (hx (i - a)).1
    calc
      u (i - a + d) * x (i - a) = u (i - a + d) * x (i - a + d) := by rw [heq₁]
      _ = A + x (i - a + d + 1) := hstep _
      _ = A + x (i - a + 1) := by
        rw [show i - a + d + 1 = i - a + 1 + d by omega, heq₂]
      _ = u (i - a) * x (i - a) := (hstep _).symm
  simpa only [u, show a + (i - a + d) = i + d by omega,
    show a + (i - a) = i by omega] using heq

-- The compensated prime-ray assumptions alone force eventual periodicity.
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2.H1 := by
  intro _q _B _W f m M strict prime recurrence bounded aperiodic _budget compensation
  obtain ⟨D, t, bounds, steps⟩ := compensation
  have hD : 0 ≤ D := by
    have := bounds 0
    omega
  have htn (i : ℕ) : (t i).toNat > 0 ∧ (t i).toNat ≤ D.toNat := by
    have hi := bounds i
    omega
  have hsteps (i : ℕ) : m i * (t i).toNat = D.toNat + (t (i + 1)).toNat := by
    exact_mod_cast (show ((m i * (t i).toNat : ℕ) : ℤ) =
        ((D.toNat + (t (i + 1)).toNat : ℕ) : ℤ) by
      push_cast
      rw [Int.toNat_of_nonneg (by have := (bounds i).1; omega),
        Int.toNat_of_nonneg hD,
        Int.toNat_of_nonneg (by have := (bounds (i + 1)).1; omega)]
      exact steps i)
  obtain ⟨N, d, hd, period⟩ := compensatedNat_periodic D.toNat M f m
    (fun i => (t i).toNat) strict prime recurrence bounded htn hsteps
  obtain ⟨i, hi, different⟩ := aperiodic N d hd
  exact (different (period i hi)).elim
