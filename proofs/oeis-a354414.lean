import OMAStatements.S_oeis_a354414

namespace LucProof

open OMA.S_oeis_a354414 Nat

/-- `F_j x + F_(j+1) y`. -/
def Lf (j x y : ℕ) : ℕ := fib j * x + fib (j + 1) * y

theorem Lf_up (j x e : ℕ) : Lf j x (x + e) = Lf (j + 1) e x := by
  unfold Lf
  rw [fib_add_two]
  ring

theorem Lf_down (j x y : ℕ) : Lf (j + 1) x y = Lf j y (x + y) := by
  unfold Lf
  rw [fib_add_two]
  ring

theorem Lf_shift (t x' y : ℕ) : Lf t (x' + fib (t + 1)) y = Lf t x' (y + fib t) := by
  unfold Lf
  ring

theorem le_fib_succ : ∀ t : ℕ, t ≤ fib (t + 1) ∧ t + 1 ≤ fib (t + 2) := by
  intro t
  induction t with
  | zero => exact ⟨by norm_num, by norm_num⟩
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    have e : fib (t + 1 + 2) = fib (t + 1) + fib (t + 2) := fib_add_two
    have hp : 0 < fib (t + 1) := fib_pos.2 (by omega)
    omega

theorem luc_formula (x y : ℕ) : ∀ i, luc x y (i + 1) = Lf i x y ∧ luc x y (i + 2) = Lf (i + 1) x y := by
  intro i
  induction i with
  | zero => exact ⟨by simp [luc, Lf], by simp [luc, Lf]⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    change luc x y (i + 1) + luc x y (i + 2) = _
    rw [ih.1, ih.2]
    simp only [Lf, fib_add_two]
    ring

theorem occurs_iff (n N : ℕ) :
    Occurs n N ↔ ∃ j x y, 1 ≤ y ∧ y ≤ x ∧ x ≤ n ∧ N = Lf j x y := by
  constructor
  · rintro ⟨x, y, hy, hyx, hxn, i, hi⟩
    rcases i with _ | i
    · refine ⟨0, x, x, by omega, le_refl _, hxn, ?_⟩
      rw [← hi]
      simp [luc, Lf]
    · exact ⟨i, x, y, hy, hyx, hxn, by rw [← hi, (luc_formula x y i).1]⟩
  · rintro ⟨j, x, y, hy, hyx, hxn, h⟩
    exact ⟨x, y, hy, hyx, hxn, j + 1, by rw [(luc_formula x y j).1, h]⟩

/-- (A) every positive `N` below the bound has a representation. -/
theorem repA (n r N : ℕ) (hP : fib (r + 2) ≤ n) (hQ : n < fib (r + 3)) (hN : 0 < N)
    (hlt : N < fib (r + 2) * (n + 1) + fib (r + 3) * (n + 1 - fib (r + 2))) :
    ∃ j x y, 1 ≤ y ∧ y ≤ x ∧ x ≤ n ∧ N = Lf j x y := by
  classical
  have hR : fib (r + 3) = fib (r + 1) + fib (r + 2) := fib_add_two
  have hRpos : 0 < fib (r + 1) := fib_pos.2 (by omega)
  have hPpos : 0 < fib (r + 2) := fib_pos.2 (by omega)
  have hRP : fib (r + 1) ≤ fib (r + 2) := fib_mono (by omega)
  rcases Nat.lt_or_ge N 2 with h1 | h2
  · refine ⟨0, 1, 1, le_refl _, le_refl _, by omega, ?_⟩
    simp [Lf]
    omega
  · obtain ⟨Sol, hSol⟩ : ∃ Sol : ℕ → Prop,
        Sol = fun t => 1 ≤ t ∧ ∃ x y, 0 < x ∧ 0 < y ∧ N = Lf t x y := ⟨_, rfl⟩
    have hS1 : Sol 1 := by
      rw [hSol]
      refine ⟨le_refl _, N - 1, 1, by omega, by omega, ?_⟩
      simp [Lf]
      omega
    have hbound : ∀ t, Sol t → t ≤ N := by
      intro t ht
      rw [hSol] at ht
      obtain ⟨_, x, y, hx, hy, hxy⟩ := ht
      have h3 := (le_fib_succ t).1
      have h4 : fib (t + 1) * 1 ≤ fib (t + 1) * y := Nat.mul_le_mul_left _ hy
      unfold Lf at hxy
      omega
    have hT : Sol (Nat.findGreatest Sol N) := Nat.findGreatest_spec (hbound 1 hS1) hS1
    have hmax : ∀ t, Sol t → t ≤ Nat.findGreatest Sol N :=
      fun t ht => Nat.le_findGreatest (hbound t ht) ht
    generalize Nat.findGreatest Sol N = T at hT hmax
    have hT' := hT
    rw [hSol] at hT'
    obtain ⟨hT1, hex⟩ := hT'
    have hex' : ∃ x, 0 < x ∧ ∃ y, 0 < y ∧ N = Lf T x y := by
      obtain ⟨x, y, hx, hy, h⟩ := hex
      exact ⟨x, hx, y, hy, h⟩
    have hspec := Nat.find_spec hex'
    have hminx : ∀ m, m < Nat.find hex' → ¬ (0 < m ∧ ∃ y, 0 < y ∧ N = Lf T m y) :=
      fun m hm => Nat.find_min hex' hm
    generalize Nat.find hex' = x at hspec hminx
    obtain ⟨hx, y, hy, hxy⟩ := hspec
    have hyx : y ≤ x := by
      by_contra hc
      obtain ⟨e, he⟩ : ∃ e, y = x + e := ⟨y - x, by omega⟩
      have he0 : 0 < e := by omega
      have hs : Sol (T + 1) := by
        rw [hSol]
        exact ⟨by omega, e, x, he0, hx, by rw [hxy, he, Lf_up]⟩
      have := hmax (T + 1) hs
      omega
    have hFpos : 0 < fib (T + 1) := fib_pos.2 (by omega)
    have hxF : x ≤ fib (T + 1) := by
      by_contra hc
      obtain ⟨x', hx'⟩ : ∃ x', x = x' + fib (T + 1) := ⟨x - fib (T + 1), by omega⟩
      exact hminx x' (by omega) ⟨by omega, y + fib T, by omega, by rw [hxy, hx', Lf_shift]⟩
    rcases Nat.lt_or_ge n x with hbig | hsmall
    · have hTk : T = r + 2 := by
        rcases Nat.lt_trichotomy T (r + 2) with h | h | h
        · have := fib_mono (show T + 1 ≤ r + 2 by omega)
          omega
        · exact h
        · exfalso
          have m1 := fib_mono (show r + 3 ≤ T by omega)
          have m2 := fib_mono (show r + 4 ≤ T + 1 by omega)
          have e4 : fib (r + 4) = fib (r + 2) + fib (r + 3) := fib_add_two
          have i1 : fib (r + 3) * (n + 1) ≤ fib T * x := Nat.mul_le_mul m1 (by omega)
          have i2 : fib (r + 4) * 1 ≤ fib (T + 1) * y := Nat.mul_le_mul m2 hy
          have i3 : fib (r + 2) * (n + 1) + fib (r + 3) * (n + 1 - fib (r + 2))
              ≤ fib (r + 3) * (n + 1) := by
            obtain ⟨d, hd⟩ : ∃ d, n + 1 = fib (r + 2) + d := ⟨n + 1 - fib (r + 2), by omega⟩
            have e5 : n + 1 - fib (r + 2) = d := by omega
            rw [e5, hd]
            have i4 : fib (r + 2) * (fib (r + 2) + d) ≤ fib (r + 2) * fib (r + 3) :=
              Nat.mul_le_mul_left _ (by omega)
            have e6 : fib (r + 3) * (fib (r + 2) + d)
                = fib (r + 2) * fib (r + 3) + fib (r + 3) * d := by ring
            omega
          unfold Lf at hxy
          omega
      rw [hTk] at hxy hxF
      have hxy' : N = fib (r + 2) * x + fib (r + 3) * y := hxy
      have hxF' : x ≤ fib (r + 3) := hxF
      obtain ⟨d, hd⟩ : ∃ d, n + 1 = fib (r + 2) + d := ⟨n + 1 - fib (r + 2), by omega⟩
      have e5 : n + 1 - fib (r + 2) = d := by omega
      rw [e5] at hlt
      have hyd : y < d := by
        by_contra hc
        have j1 : fib (r + 3) * d ≤ fib (r + 3) * y := Nat.mul_le_mul_left _ (by omega)
        have j2 : fib (r + 2) * (n + 1) ≤ fib (r + 2) * x := Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨w, hw⟩ : ∃ w, x = fib (r + 1) + w := ⟨x - fib (r + 1), by omega⟩
      refine ⟨r + 1, y + fib (r + 2), w + y, by omega, by omega, by omega, ?_⟩
      unfold Lf
      show N = fib (r + 1) * (y + fib (r + 2)) + fib (r + 2) * (w + y)
      rw [hxy', hw, hR]
      ring
    · exact ⟨T, x, y, hy, hyx, hsmall, hxy⟩

theorem downs (k' : ℕ) : ∀ e x y : ℕ, 0 < x → 0 < y →
    ∃ X Y, 0 < X ∧ 0 < Y ∧ Lf (k' + e) x y = Lf k' X Y ∧
      (e = 0 → X = x ∧ Y = y) ∧ (0 < e → X < Y) := by
  intro e
  induction e with
  | zero =>
    intro x y hx hy
    exact ⟨x, y, hx, hy, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (lt_irrefl 0)⟩
  | succ e ih =>
    intro x y hx hy
    obtain ⟨X, Y, hX, hY, hL, h0, hpos⟩ := ih y (x + y) hy (by omega)
    refine ⟨X, Y, hX, hY, ?_, fun h => by omega, fun _ => ?_⟩
    · have e1 : Lf (k' + (e + 1)) x y = Lf (k' + e) y (x + y) := Lf_down (k' + e) x y
      rw [e1, hL]
    · rcases Nat.eq_zero_or_pos e with he | he
      · obtain ⟨hXe, hYe⟩ := h0 he
        omega
      · exact hpos he

/-- (B) the bound itself has no representation. -/
theorem noRep (n r : ℕ) (hP : fib (r + 2) ≤ n) (hQ : n < fib (r + 3)) (j x y : ℕ)
    (hy : 1 ≤ y) (hyx : y ≤ x) (hxn : x ≤ n) :
    fib (r + 2) * (n + 1) + fib (r + 3) * (n + 1 - fib (r + 2)) ≠ Lf j x y := by
  intro h
  have hR : fib (r + 3) = fib (r + 1) + fib (r + 2) := fib_add_two
  have hRpos : 0 < fib (r + 1) := fib_pos.2 (by omega)
  have hPpos : 0 < fib (r + 2) := fib_pos.2 (by omega)
  have hQpos : 0 < fib (r + 3) := fib_pos.2 (by omega)
  obtain ⟨d, hd⟩ : ∃ d, n + 1 = fib (r + 2) + d := ⟨n + 1 - fib (r + 2), by omega⟩
  have e5 : n + 1 - fib (r + 2) = d := by omega
  rw [e5] at h
  rcases Nat.lt_trichotomy j (r + 1) with hj | hj | hj
  · -- j ≤ r
    have a1 := Nat.mul_le_mul_left (fib j) hxn
    have a2 := Nat.mul_le_mul_left (fib (j + 1)) (show y ≤ n by omega)
    have a4 := Nat.mul_le_mul_right n (fib_mono (show j + 2 ≤ r + 2 by omega))
    rw [fib_add_two] at a4
    unfold Lf at h
    nlinarith
  · -- j = r + 1
    subst hj
    have h' : fib (r + 2) * (n + 1) + fib (r + 3) * d = fib (r + 1) * x + fib (r + 2) * y := h
    rw [hR] at h'
    obtain ⟨z, hz⟩ : ∃ z, n + 1 + d = y + z := ⟨n + 1 + d - y, by omega⟩
    -- R x = R d + P z
    have hzpos : 0 < z := by omega
    have hPz : 0 < fib (r + 2) * z := Nat.mul_pos hPpos hzpos
    have hxd : d < x := by
      by_contra hc
      have : fib (r + 1) * x ≤ fib (r + 1) * d := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    obtain ⟨w, hw⟩ : ∃ w, x = d + w := ⟨x - d, by omega⟩
    have hRw : fib (r + 2) * z = w * fib (r + 1) := by nlinarith
    have cop : Nat.Coprime (fib (r + 2)) (fib (r + 1)) := (fib_coprime_fib_succ (r + 1)).symm
    have hdvd : fib (r + 2) ∣ w := cop.dvd_of_dvd_mul_right ⟨z, hRw.symm⟩
    have hwpos : 0 < w := by omega
    have := Nat.le_of_dvd hwpos hdvd
    omega
  · -- j ≥ r + 2
    obtain ⟨e, he⟩ : ∃ e, j = (r + 2) + e := ⟨j - (r + 2), by omega⟩
    rw [he] at h
    obtain ⟨X, Y, hX, hY, hL, h0, hpos⟩ := downs (r + 2) e x y (by omega) (by omega)
    rw [hL] at h
    have h' : fib (r + 2) * (n + 1) + fib (r + 3) * d = fib (r + 2) * X + fib (r + 3) * Y := h
    have hXbig : n + 1 ≤ X := by
      by_contra hc
      obtain ⟨s, hs⟩ : ∃ s, n + 1 = X + s := ⟨n + 1 - X, by omega⟩
      have e1 : fib (r + 2) * (X + s) = fib (r + 2) * X + fib (r + 2) * s := by ring
      rw [hs] at h'
      have hspos : 0 < s := by omega
      have hPs : 0 < fib (r + 2) * s := Nat.mul_pos hPpos hspos
      have hYd : d < Y := by
        by_contra hc2
        have : fib (r + 3) * Y ≤ fib (r + 3) * d := Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨v, hv⟩ : ∃ v, Y = d + v := ⟨Y - d, by omega⟩
      have e2 : fib (r + 3) * (d + v) = fib (r + 3) * d + fib (r + 3) * v := by ring
      rw [hv] at h'
      have hQv : fib (r + 3) * v = s * fib (r + 2) := by
        rw [Nat.mul_comm s]
        omega
      have cop : Nat.Coprime (fib (r + 3)) (fib (r + 2)) := (fib_coprime_fib_succ (r + 2)).symm
      have hdvd : fib (r + 3) ∣ s := cop.dvd_of_dvd_mul_right ⟨v, hQv.symm⟩
      have := Nat.le_of_dvd hspos hdvd
      omega
    have hYd : Y ≤ d := by
      by_contra hc
      have j1 : fib (r + 3) * (d + 1) ≤ fib (r + 3) * Y := Nat.mul_le_mul_left _ (by omega)
      have j2 : fib (r + 2) * (n + 1) ≤ fib (r + 2) * X := Nat.mul_le_mul_left _ hXbig
      have j3 : fib (r + 3) * (d + 1) = fib (r + 3) * d + fib (r + 3) := by ring
      omega
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · obtain ⟨hXe, _⟩ := h0 he0
      omega
    · have := hpos he0
      omega

theorem core (n r : ℕ) (hP : fib (r + 2) ≤ n) (hQ : n < fib (r + 3)) :
    a n = fib (r + 2) * (n + 1) + fib (r + 3) * (n + 1 - fib (r + 2)) := by
  have hPpos : 0 < fib (r + 2) := fib_pos.2 (by omega)
  have hmem : fib (r + 2) * (n + 1) + fib (r + 3) * (n + 1 - fib (r + 2)) ∈
      {N : ℕ | 0 < N ∧ ¬ Occurs n N} := by
    refine ⟨?_, ?_⟩
    · have : 0 < fib (r + 2) * (n + 1) := Nat.mul_pos hPpos (by omega)
      omega
    · rw [occurs_iff]
      rintro ⟨j, x, y, hy, hyx, hxn, h⟩
      exact noRep n r hP hQ j x y hy hyx hxn h
  unfold a
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro N ⟨hN, hNo⟩
  by_contra hc
  apply hNo
  rw [occurs_iff]
  exact repA n r N hP hQ hN (by omega)

end LucProof

theorem OMA.solution : type_of% @OMA.S_oeis_a354414.main := by
  intro n k h1 h2
  rcases k with _ | _ | r
  · -- k = 0, n = 0
    have hn : n = 0 := by
      simp at h2
      omega
    subst hn
    have hmem : (1 : ℕ) ∈ {N : ℕ | 0 < N ∧ ¬ OMA.S_oeis_a354414.Occurs 0 N} := by
      refine ⟨by norm_num, ?_⟩
      rintro ⟨x, y, hy, hyx, hx, _⟩
      omega
    have ha : OMA.S_oeis_a354414.a 0 = 1 := by
      unfold OMA.S_oeis_a354414.a
      apply le_antisymm (Nat.sInf_le hmem)
      apply le_csInf ⟨_, hmem⟩
      rintro N ⟨hN, _⟩
      omega
    rw [ha]
    simp
  · -- k = 1 is impossible
    simp at h1 h2
    omega
  · have hc := LucProof.core n r h1 h2
    rw [hc]
    have e1 : Nat.fib (r + 1 + 1 + 2) = Nat.fib (r + 2) + Nat.fib (r + 3) := Nat.fib_add_two
    have e2 : Nat.fib (r + 1 + 1 + 1) = Nat.fib (r + 3) := rfl
    have e3 : Nat.fib (r + 1 + 1) = Nat.fib (r + 2) := rfl
    rw [e1, e2, e3]
    obtain ⟨d, hd⟩ : ∃ d, n + 1 = Nat.fib (r + 2) + d := ⟨n + 1 - Nat.fib (r + 2), by omega⟩
    have e5 : n + 1 - Nat.fib (r + 2) = d := by omega
    rw [e5, hd]
    have e6 : (Nat.fib (r + 2) + d) * (Nat.fib (r + 2) + Nat.fib (r + 3))
        = Nat.fib (r + 2) * (Nat.fib (r + 2) + d) + Nat.fib (r + 3) * d
          + Nat.fib (r + 2) * Nat.fib (r + 3) := by ring
    omega
