import OMAStatements.S_oeis_a235450

namespace OMA.Test235450

def alpha : Zsqrtd 3 := ⟨2,3⟩

def valid (d n : ℕ) : Prop := (d : Zsqrtd 3) ∣ alpha ^ n - 1

lemma valid_gcd (d n m : ℕ) : valid d (Nat.gcd n m) ↔ valid d n ∧ valid d m := by
  let I : Ideal (Zsqrtd 3) := Ideal.span {(d : Zsqrtd 3)}
  have bridge (k : ℕ) : valid d k ↔ (Ideal.Quotient.mk I alpha)^k = 1 := by
    rw [valid, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    simp only [map_pow, map_one]
    rfl
  simp only [bridge, pow_gcd_eq_one]

lemma positive_im (n : ℕ) : 0 < (alpha^(n+1)).im ∧ 0 < (alpha^(n+1)).re := by
  induction n with
  | zero => norm_num [alpha]
  | succ n ih =>
    rw [pow_succ]
    simp only [Zsqrtd.im_mul, Zsqrtd.re_mul, alpha] at *
    norm_num at *
    constructor <;> nlinarith
lemma scalar_dvd (d : ℕ) (z : Zsqrtd 3) :
    (d : Zsqrtd 3) ∣ z ↔ (d : ℤ) ∣ z.re ∧ (d : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨q, rfl⟩
    constructor
    · refine ⟨q.re, ?_⟩
      simp [Zsqrtd.re_mul]
    · refine ⟨q.im, ?_⟩
      simp [Zsqrtd.im_mul]
  · rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
    refine ⟨⟨r,i⟩, ?_⟩
    ext <;> simp_all [Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma valid_iff_gcd (d n : ℕ) :
    valid d n ↔ d ∣ Int.gcd (alpha^n-1).re (alpha^n-1).im := by
  rw [valid, scalar_dvd]
  constructor
  · rintro ⟨h1,h2⟩
    exact Int.dvd_gcd h1 h2
  · intro h
    exact ⟨(Int.natCast_dvd_natCast.mpr h).trans (Int.gcd_dvd_left _ _),
      (Int.natCast_dvd_natCast.mpr h).trans (Int.gcd_dvd_right _ _)⟩

lemma sup_gcd (n : ℕ) (hn : 0 < n) :
    sSup {d : ℕ | valid d n} = Int.gcd (alpha^n-1).re (alpha^n-1).im := by
  let D := Int.gcd (alpha^n-1).re (alpha^n-1).im
  have im_pos : 0 < (alpha^n-1).im := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa using (positive_im k).1
  have Dpos : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro heq
    have h := Int.gcd_dvd_right (alpha^n-1).re (alpha^n-1).im
    change (D : ℤ) ∣ (alpha^n-1).im at h
    rw [heq] at h
    simp only [Nat.cast_zero, zero_dvd_iff] at h
    omega
  have hg : IsGreatest {d : ℕ | valid d n} D := by
    constructor
    · exact (valid_iff_gcd D n).2 (dvd_refl D)
    · intro d hd
      exact Nat.le_of_dvd Dpos ((valid_iff_gcd d n).1 hd)
  exact hg.csSup_eq

lemma sup_dvd (d n : ℕ) (hn : 0 < n) :
    d ∣ sSup {q : ℕ | valid q n} ↔ valid d n := by
  rw [sup_gcd n hn, valid_iff_gcd]

lemma goal235 (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Nat.gcd (sSup {d : ℕ | valid d n}) (sSup {d : ℕ | valid d m}) =
      sSup {d : ℕ | valid d (Nat.gcd n m)} := by
  have hg : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_left _ hn
  apply Nat.dvd_antisymm
  · apply (sup_dvd _ _ hg).2
    apply (valid_gcd _ n m).2
    exact ⟨(sup_dvd _ _ hn).1 (Nat.gcd_dvd_left _ _),
      (sup_dvd _ _ hm).1 (Nat.gcd_dvd_right _ _)⟩
  · apply Nat.dvd_gcd
    · apply (sup_dvd _ _ hn).2
      exact ((valid_gcd _ n m).1 ((sup_dvd _ _ hg).1 (dvd_refl _))).1
    · apply (sup_dvd _ _ hm).2
      exact ((valid_gcd _ n m).1 ((sup_dvd _ _ hg).1 (dvd_refl _))).2

end OMA.Test235450
theorem OMA.solution : type_of% @OMA.S_oeis_a235450.main := by
  intro n m hn hm
  simpa [OMA.S_oeis_a235450.a, OMA.Test235450.valid, OMA.Test235450.alpha] using
    OMA.Test235450.goal235 n m hn hm