import OMAStatements.S_mo_11349

private theorem firstEven (a b c : ℤ) (h : a^3+2*b^3+4*c^3=0) : 2 ∣ a := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have he := congrArg (fun n : ℤ => (n : ZMod 2)) h
  change ((a^3+2*b^3+4*c^3 : ℤ) : ZMod 2) = ((0:ℤ) : ZMod 2) at he
  push_cast at he
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  rw [h2,h4,zero_mul,zero_mul,add_zero,add_zero] at he
  have hz : (a : ZMod 2) = 0 := by
    by_contra hn
    exact pow_ne_zero 3 hn he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).1 hz

private theorem integerDescent (m : ℕ) :
    ∀ a b c : ℤ, a.natAbs+b.natAbs+c.natAbs=m → a^3+2*b^3+4*c^3=0 →
      a=0 ∧ b=0 ∧ c=0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b c habs h
    by_cases hm : m = 0
    · exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega),
        Int.natAbs_eq_zero.mp (by omega)⟩
    obtain ⟨a',ha⟩ := firstEven a b c h
    have h₁ : b^3+2*c^3+4*a'^3=0 := by
      rw [ha] at h
      nlinarith only [h]
    obtain ⟨b',hb⟩ := firstEven b c a' h₁
    have h₂ : c^3+2*a'^3+4*b'^3=0 := by
      rw [hb] at h₁
      nlinarith only [h₁]
    obtain ⟨c',hc⟩ := firstEven c a' b' h₂
    have h₃ : a'^3+2*b'^3+4*c'^3=0 := by
      rw [ha,hb,hc] at h
      nlinarith only [h]
    have he : 2*(a'.natAbs+b'.natAbs+c'.natAbs)=m := by
      rw [ha,hb,hc,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul] at habs
      norm_num at habs
      omega
    obtain ⟨ha₀,hb₀,hc₀⟩ := ih _ (by omega) a' b' c' rfl h₃
    simp [ha,hb,hc,ha₀,hb₀,hc₀]

private theorem clearRat (x : ℚ) : (x.num:ℚ) = (x.den:ℚ)*x := by
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have h := (div_eq_iff hd).mp (Rat.num_div_den x)
  simpa [mul_comm] using h

theorem OMA.solution : type_of% @OMA.S_mo_11349.main := by
  intro x y z h
  let d : ℤ := (x.den:ℤ)*y.den*z.den
  let a : ℤ := x.num*y.den*z.den
  let b : ℤ := y.num*x.den*z.den
  let c : ℤ := z.num*x.den*y.den
  have ha : (a:ℚ) = (d:ℚ)*x := by
    dsimp [a,d]; push_cast; rw [clearRat x]; ring
  have hb : (b:ℚ) = (d:ℚ)*y := by
    dsimp [b,d]; push_cast; rw [clearRat y]; ring
  have hc : (c:ℚ) = (d:ℚ)*z := by
    dsimp [c,d]; push_cast; rw [clearRat z]; ring
  have hr : (a:ℚ)^3+2*(b:ℚ)^3+4*(c:ℚ)^3=0 := by
    rw [ha,hb,hc]
    linear_combination (d:ℚ)^3*h
  have hi : a^3+2*b^3+4*c^3=0 := by exact_mod_cast hr
  have hd : (d:ℚ) ≠ 0 := by
    dsimp [d]
    push_cast
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast x.den_nz)
      (by exact_mod_cast y.den_nz)) (by exact_mod_cast z.den_nz)
  obtain ⟨h₁,h₂,h₃⟩ := integerDescent _ a b c rfl hi
  rw [h₁,Int.cast_zero] at ha
  rw [h₂,Int.cast_zero] at hb
  rw [h₃,Int.cast_zero] at hc
  exact ⟨(mul_eq_zero.mp ha.symm).resolve_left hd,
    (mul_eq_zero.mp hb.symm).resolve_left hd,(mul_eq_zero.mp hc.symm).resolve_left hd⟩