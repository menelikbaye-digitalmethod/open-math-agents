import OMAStatements.S_oeis_a230368

namespace OMA.GaussianContent

private theorem scalar_dvd (d : ℕ) (z : GaussianInt) :
    (d : GaussianInt) ∣ z ↔ (d : ℤ) ∣ z.re ∧ (d : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.re, by simp [Zsqrtd.re_mul]⟩, ⟨q.im, by simp [Zsqrtd.im_mul]⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
    refine ⟨⟨r, i⟩, ?_⟩
    ext
    · simpa [Zsqrtd.re_mul] using hr
    · simpa [Zsqrtd.im_mul] using hi

/-- Recognize the greatest real scalar divisor from its divisibility property. -/
private theorem supremum {z : GaussianInt} {m : ℕ} (hm : 0 < m)
    (h : ∀ d : ℕ, (d : GaussianInt) ∣ z ↔ d ∣ m) : sSup {d : ℕ | (d : GaussianInt) ∣ z} = m :=
  IsGreatest.csSup_eq ⟨(h m).2 (dvd_refl m), fun _ hd => Nat.le_of_dvd hm ((h _).1 hd)⟩

private def α : GaussianInt := ⟨1, 1⟩

private theorem power_four (n : ℕ) : α ^ (4*n) = ↑((-4 : ℤ)^n) := by
  have h : α ^ 4 = (-4 : GaussianInt) := by decide
  rw [pow_mul, h]
  norm_cast

private theorem residue (t : ℤ) (r : ℕ) (hr : r < 4) (h0 : r ≠ 0) :
    let z := (t : GaussianInt)*α^r-1
    z.re - z.im = -1 ∨ z.re = -1 ∨ z.re + z.im = -1 := by
  interval_cases r
  all_goals simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one,
    Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
    α, pow_succ, pow_zero]
  all_goals norm_num
  all_goals ring_nf
  all_goals first | omega | simp

end OMA.GaussianContent

open OMA.GaussianContent OMA.S_oeis_a230368 in
theorem OMA.solution : type_of% @OMA.S_oeis_a230368.main := by
  constructor
  · intro n hn
    change sSup {d : ℕ | (d : GaussianInt) ∣ α^(4*n)-1} = _
    rw [power_four]
    apply supremum
    · apply Int.natAbs_pos.mpr
      intro h
      have eq := congrArg Int.natAbs (sub_eq_zero.mp h)
      have gt : 1 < (4 : ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
      simp at eq
      omega
    · intro d
      rw [scalar_dvd]
      change ((d : ℤ) ∣ (-4 : ℤ)^n-1) ∧ ((d : ℤ) ∣ 0) ↔ d ∣ ((-4 : ℤ)^n-1).natAbs
      simp [← Int.natCast_dvd]
  · intro n _ hn
    change sSup {d : ℕ | (d : GaussianInt) ∣ α^n-1} = 1
    apply supremum (by decide)
    intro d
    constructor
    · intro hd
      obtain ⟨hre, him⟩ := (scalar_dvd d _).mp hd
      have h := residue ((-4 : ℤ)^(n/4)) (n%4) (Nat.mod_lt _ (by decide))
        (mt Nat.dvd_of_mod_eq_zero hn)
      dsimp only at h
      rw [← power_four, ← pow_add, Nat.div_add_mod] at h
      have hdiv : (d : ℤ) ∣ (-1 : ℤ) := by
        rcases h with h | h | h
        · exact h ▸ dvd_sub hre him
        · exact h ▸ hre
        · exact h ▸ dvd_add hre him
      simpa using Int.natCast_dvd.mp hdiv
    · intro h
      rw [Nat.dvd_one.mp h, Nat.cast_one]
      exact one_dvd _

