import OMAStatements.S_oeis_a386827

namespace OMA.R_oeis_a386827_R1

open Finset Polynomial OMA.S_oeis_a386827

/-- A prime in the stated interval passing computable discriminant and
Frobenius tests. The largest extension degree tested is floor((n-1)/3). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n*(n-1) ∧
  let f := P n p
  let m := n-1
  let D := (-1 : ZMod p)^(m*(m-1)/2) * f.resultant f.derivative
  D ≠ 0 ∧ (IsSquare D ↔ Odd m) ∧
    ∀ d : ℕ, 0 < d → 3*d ≤ m → IsCoprime f (X^(p^d)-X)

/-- The two-factor case of the Stickelberger–Swan discriminant parity
theorem. Allowing discriminant zero includes a repeated factor. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2 < p → ∀ g h : (ZMod p)[X],
  g.Monic → h.Monic → Irreducible g → Irreducible h →
  let f := g*h
  let m := f.natDegree
  let D := (-1 : ZMod p)^(m*(m-1)/2) * f.resultant f.derivative
  D = 0 ∨ (IsSquare D ↔ Even m)

lemma leading_term {n p : ℕ} (hn : 1 < n) [Fact p.Prime] :
    (P n p).Monic ∧ (P n p).natDegree = n-1 := by
  have le : (P n p).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le_sub_left (mem_Icc.mp hk).1 n)
  have coeff : (P n p).coeff (n-1) = 1 := by
    rw [P,finsetSum_coeff,Finset.sum_eq_single 1]
    · simp
    · intro k hk ne
      have bounds := mem_Icc.mp hk
      simp [show n-1 ≠ n-k by omega]
    · intro no; exact (no (mem_Icc.mpr ⟨le_rfl,by omega⟩)).elim
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ le coeff,
    natDegree_eq_of_le_of_coeff_ne_zero le (coeff ▸ one_ne_zero)⟩

/-- The residue field of a degree-d irreducible has p^d elements, so its
distinguished root is fixed by the d-fold Frobenius. -/
lemma irreducible_dvd_frobenius {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hg : Irreducible g) : g ∣ X^(p^g.natDegree)-X := by
  classical
  let : Fact (Irreducible g) := ⟨hg⟩
  let e := (AdjoinRoot.powerBasisAux hg.ne_zero).equivFun
  letI : Fintype (AdjoinRoot g) := Fintype.ofEquiv (Fin g.natDegree → ZMod p) e.toEquiv.symm
  have card : Fintype.card (AdjoinRoot g) = p^g.natDegree := (Fintype.card_congr e.toEquiv).trans (by simp)
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub,map_pow,AdjoinRoot.mk_X,← card,FiniteField.pow_card,sub_self]

lemma small_irreducible {F : Type*} [Field F] {f : F[X]} (fm : f.Monic)
    (fd : 0 < f.natDegree) (red : ¬ Irreducible f) :
    ∃ g : F[X], g.Monic ∧ Irreducible g ∧ g ∣ f ∧ 2*g.natDegree ≤ f.natDegree := by
  have ne : f ≠ 1 := fun eq => by simp [eq] at fd
  rw [fm.irreducible_iff_lt_natDegree_lt ne] at red
  push Not at red
  obtain ⟨a,am,deg,dvd⟩ := red
  have lo := (mem_Ioc.mp deg).1
  have hi := (mem_Ioc.mp deg).2
  have nonunit : ¬ IsUnit a := fun unit => by simp [am.eq_one_of_isUnit unit] at lo
  obtain ⟨g,gm,gi,ga⟩ := a.exists_monic_irreducible_factor nonunit
  have gle := natDegree_le_of_dvd ga am.ne_zero
  exact ⟨g,gm,gi,ga.trans dvd,by omega⟩

/-- After all factors through one third of the degree have been excluded,
a reducible monic polynomial has precisely two irreducible factors,
counting multiplicity. -/
lemma two_factors {F : Type*} [Field F] {f : F[X]} (fm : f.Monic)
    (fd : 0 < f.natDegree) (red : ¬ Irreducible f)
    (large : ∀ g : F[X], g.Monic → Irreducible g → g ∣ f → f.natDegree < 3*g.natDegree) :
    ∃ g h : F[X], g.Monic ∧ h.Monic ∧ Irreducible g ∧ Irreducible h ∧ g*h=f := by
  obtain ⟨g,gm,gi,gd,half⟩ := small_irreducible fm fd red
  have gl := large g gm gi gd
  obtain ⟨h,eq⟩ := gd
  have hm := gm.of_mul_monic_left (eq ▸ fm)
  have sum : f.natDegree = g.natDegree + h.natDegree := eq ▸ gm.natDegree_mul hm
  refine ⟨g,h,gm,hm,gi,?_,eq.symm⟩
  by_contra bad
  obtain ⟨a,am,ai,ah,small⟩ := small_irreducible hm (by omega) bad
  have hd : h ∣ f := eq ▸ dvd_mul_left h g
  have al := large a am ai (ah.trans hd)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386827.main := by
  intro supply parity n hn
  obtain ⟨p,prime,lo,hi,nonzero,sign,tests⟩ := supply n hn
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨monic,degree⟩ := leading_term (p:=p) hn
  refine ⟨p,prime,lo,hi,?_⟩
  by_contra bad
  have large (g : (ZMod p)[X]) (gm : g.Monic) (gi : Irreducible g) (gd : g ∣ P n p) :
      (P n p).natDegree < 3*g.natDegree := by
    by_contra! h
    rw [degree] at h
    have cop := tests g.natDegree (gm.natDegree_pos_of_not_isUnit gi.not_isUnit) h
    exact gi.not_isUnit (cop.isUnit_of_dvd' gd (irreducible_dvd_frobenius gi))
  obtain ⟨g,h,gm,hm,gi,hi',eq⟩ := two_factors monic (by omega) bad large
  have th := parity p prime (by omega) g h gm hm gi hi'
  dsimp only at th nonzero sign
  rw [eq] at th
  rw [← degree] at nonzero sign
  have even := th.resolve_left nonzero
  by_cases e : Even (P n p).natDegree
  · exact (Nat.not_even_iff_odd.mpr (sign.mp (even.mpr e))) e
  · exact e (even.mp (sign.mpr (Nat.not_even_iff_odd.mp e)))

end OMA.R_oeis_a386827_R1
