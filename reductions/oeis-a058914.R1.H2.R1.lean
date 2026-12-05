import OMAReductions.R_oeis_a058914_R1

/-!
# Rational fixed points and the lower-half uniqueness problem

Source: https://oeis.org/A058914
Credit: @William7743

The two functional equations alone determine a reduced dyadic value on every
rational input in the open unit interval. Except at the midpoint, its
denominator strictly exceeds that of the input. Reflection then leaves only
irrational fixed points below the midpoint to consider.
-/

namespace OMA.R_oeis_a058914_R1_H2_R1

open Set

private theorem dyadic_value (f : ℝ → ℝ)
    (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    ∃ k m : ℕ, Odd m ∧ m < 2^k ∧ a+b ≤ 2^k ∧ (a ≠ b → a+b < 2^k) ∧
      f ((a : ℝ)/(a+b)) = m / (2 : ℝ)^k := by
  let C (a b : ℕ) := ∃ k m : ℕ, Odd m ∧ m < 2^k ∧ a+b ≤ 2^k ∧
    (a ≠ b → a+b < 2^k) ∧ f ((a : ℝ)/(a+b)) = m / (2 : ℝ)^k
  have children (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (parent : C u v) :
      C u (u+v) ∧ C (u+v) u := by
    obtain ⟨k,m,hm,hlt,hbound,_,he⟩ := parent
    have hp : 0 < (u : ℝ)+(v : ℝ) := by positivity
    have hx : (u : ℝ)/(u+v) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩
    have hleft := left _ hx
    rw [he] at hleft
    have h₁ : f ((u : ℝ)/(u+(u+v))) = m / (2 : ℝ)^(k+1) := by
      have harg : ((u : ℝ)/(u+v))/((u : ℝ)/(u+v)+1) = (u : ℝ)/(u+(u+v)) := by
        rw [div_add_one hp.ne', div_div_div_cancel_right₀ hp.ne']
      rw [harg] at hleft
      rw [hleft,pow_succ,div_div]
    have hx' : (u : ℝ)/(u+(u+v)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    have hr := refl _ hx'
    rw [h₁] at hr
    have ht : m < 2^(k+1) := by rw [pow_succ]; omega
    have hs : u+(u+v) < 2^(k+1) := by rw [pow_succ]; omega
    constructor
    · exact ⟨k+1,m,hm,ht,hs.le,fun _ => hs,by push_cast; exact h₁⟩
    · refine ⟨k+1,2^(k+1)-m,?_,?_,by omega,fun _ => by omega,?_⟩
      · obtain ⟨t,ht'⟩ := hm
        rw [pow_succ] at ht ⊢
        exact ⟨2^k-t-1,by omega⟩
      · obtain ⟨t,ht'⟩ := hm
        omega
      · rw [show ((u+v : ℕ) : ℝ)/((u+v : ℕ)+u) = 1-(u : ℝ)/(u+(u+v)) by
          push_cast; field_simp; ring, hr, Nat.cast_sub ht.le]
        push_cast
        field_simp
  change C a b
  generalize hn : a+b = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    rcases lt_trichotomy a b with h | h | h
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h.le
      exact (children a v ha (by omega)
        (ih (a+v) (by omega) a v ha (by omega) (Nat.coprime_self_add_right.mp hc) rfl)).1
    · subst b
      have ha1 : a = 1 := by simpa [Nat.Coprime] using hc
      subst a
      have hr := refl (1/2) (by norm_num)
      norm_num at hr
      refine ⟨1,1,by decide,by decide,by decide,by simp,?_⟩
      norm_num
      linarith
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h.le
      exact (children b v hb (by omega)
        (ih (b+v) (by omega) b v hb (by omega) (Nat.coprime_self_add_right.mp hc.symm) rfl)).2

private theorem fixed_irrational (f : ℝ → ℝ)
    (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) (hf : f x = x) : Irrational x := by
  rintro ⟨q,rfl⟩
  have hq : 0 < q := by exact_mod_cast hx.1
  let a := q.num.natAbs
  let b := q.den-a
  have hn : (q.num : ℤ) = (a : ℤ) := (Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le).symm
  have hrat : (q : ℝ) = (a : ℝ)/q.den := by rw [Rat.cast_def, hn]; simp
  have ha : 0 < a := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hp : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hhalf := hx.2
  rw [hrat] at hhalf
  have hlt : 2*a < q.den := by
    have := (div_lt_iff₀ hp).mp hhalf
    exact_mod_cast (show 2*(a : ℝ) < q.den by linarith)
  have hd : a+b = q.den := by dsimp [b]; omega
  have hb : 0 < b := by omega
  have hc : a.Coprime b := Nat.coprime_self_add_right.mp (hd ▸ q.reduced)
  obtain ⟨k,m,hm,_,_,hlt',hval⟩ := dyadic_value f left refl a b ha hb hc
  have hsmall := hlt' (by omega)
  have hden : (a : ℝ)+b = q.den := by exact_mod_cast hd
  rw [hden,← hrat,hf,hrat] at hval
  have hp2 : (0 : ℝ) < 2^k := by positivity
  have he := (div_eq_div_iff hp.ne' hp2.ne').mp hval
  have hh : a*2^k = m*q.den := by exact_mod_cast he
  have hdiv : 2^k ∣ m*q.den := ⟨a,by rw [← hh, Nat.mul_comm]⟩
  have hm2 : (2^k).Coprime m := (Nat.coprime_two_left.mpr hm).pow_left _
  have hle := Nat.le_of_dvd q.pos (hm2.dvd_of_dvd_mul_left hdiv)
  omega

/-- Confinement of nontrivial irrational fixed points in the lower half. -/
def H1 : Prop := ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    (∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2) →
    (∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) →
    ∀ x ∈ Ioo (0 : ℝ) (1/2), Irrational x → f x = x → x ∈ Icc (5/12 : ℝ) (3/7)

/-- At most one irrational fixed point lies in the bracket. -/
def H2 : Prop := ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    (∀ x ∈ Icc (0 : ℝ) 1, f (x/(x+1)) = f x/2) →
    (∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) →
    ∀ x ∈ Icc (5/12 : ℝ) (3/7), Irrational x → f x = x →
    ∀ y ∈ Icc (5/12 : ℝ) (3/7), Irrational y → f y = y → x = y

theorem main : H1 → H2 → OMA.R_oeis_a058914_R1.H2 := by
  intro hloc huniq f hf left refl
  have classify : ∃ u : ℝ, ∀ x ∈ Ioo (0 : ℝ) (1/2), f x = x → x = u := by
    by_cases h : ∃ u ∈ Ioo (0 : ℝ) (1/2), f u = u
    · obtain ⟨u,hu,fu⟩ := h
      have iu := fixed_irrational f left refl hu fu
      refine ⟨u, fun x hx fx => ?_⟩
      have ix := fixed_irrational f left refl hx fx
      exact huniq f hf left refl x (hloc f hf left refl x hx ix fx) ix fx u
        (hloc f hf left refl u hu iu fu) iu fu
    · exact ⟨0, fun x hx fx => (h ⟨x,hx,fx⟩).elim⟩
  obtain ⟨u, hu⟩ := classify
  let cover : Finset ℝ := {0, 1/2, 1, u, 1-u}
  have incl : {x ∈ Icc (0 : ℝ) 1 | f x = x} ⊆ (cover : Set ℝ) := by
    rintro x ⟨hx,fx⟩
    simp only [cover, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_lt_of_le hx.1 with h | h
    · exact Or.inl h.symm
    rcases lt_trichotomy x (1/2) with hmid | hmid | hmid
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hu x ⟨h,hmid⟩ fx))))
    · exact Or.inr (Or.inl hmid)
    rcases eq_or_lt_of_le hx.2 with htop | htop
    · exact Or.inr (Or.inr (Or.inl htop))
    have hr := refl x hx
    rw [fx] at hr
    have he := hu (1-x) ⟨by linarith, by linarith⟩ hr
    exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
  have hcard : cover.card ≤ 5 := by
    dsimp [cover]
    exact le_trans (Finset.card_insert_le _ _) (by
      have h₁ := Finset.card_insert_le (1/2 : ℝ) ({1,u,1-u} : Finset ℝ)
      have h₂ := Finset.card_insert_le (1 : ℝ) ({u,1-u} : Finset ℝ)
      have h₃ := Finset.card_insert_le u ({1-u} : Finset ℝ)
      simp only [Finset.card_singleton] at h₃
      omega)
  apply (Set.encard_le_encard incl).trans
  simpa using hcard

end OMA.R_oeis_a058914_R1_H2_R1
