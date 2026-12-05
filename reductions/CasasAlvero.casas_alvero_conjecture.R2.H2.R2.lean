import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Polynomial.Expand

-- Credit: @Katsurado

/-!
Descend a normalized counterexample of degree m*p^e in characteristic p to
degree m over the very same field. Only the normalized good-characteristic
question for m and the valuation specialization from characteristic zero remain.
The latter is the valuation lemma used in the project's prime-power proof.
-/

namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R2

open Polynomial CasasAlvero

/-- Choose a characteristic in which the prime-to-characteristic part of the
degree admits no normalized counterexample. The exponent can be zero. -/
def H1 : Prop := ∀ d : ℕ, 4 ≤ d → ∃ p m e : ℕ, p.Prime ∧ ¬ p ∣ m ∧
  d = m * p ^ e ∧ ((4 ≤ m ∨ (m = 3 ∧ p = 2)) → ∀ {F : Type} [Field F] [CharP F p] (R : F[X]),
    R.Monic → R.natDegree = m → R.IsRoot 0 → R.IsRoot 1 → ¬ HasCasasAlveroPropᵣ R)

/-- Specialize a nontrivial root configuration at a specified prime,
retaining its degree and two distinct roots. -/
def H2 : Prop := ∀ {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
  (P : L[X]), P.Monic → 0 < P.natDegree → HasCasasAlveroPropᵣ P →
  (¬ ∃ a : L, P = (X - C a) ^ P.natDegree) → ∀ p : ℕ, p.Prime →
  ∃ (F : Type) (_ : Field F) (_ : CharP F p) (Q : F[X]),
    Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.IsRoot 0 ∧ Q.IsRoot 1 ∧ HasCasasAlveroPropᵣ Q

theorem off_grid {F : Type} [Field F] {p : ℕ} [CharP F p] (hp : p.Prime)
    (Q : F[X]) (hd : p ∣ Q.natDegree) (hc : HasCasasAlveroPropᵣ Q)
    (j : ℕ) (hj : ¬ p ∣ j) : Q.coeff j = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  suffices aux : ∀ b j : ℕ, b = Q.natDegree - j → ¬ p ∣ j → Q.coeff j = 0 from
    aux _ j rfl hj
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro j hb hj
    rcases lt_trichotomy j Q.natDegree with hlt | heq | hgt
    · have hconst : Q.hasseDeriv j = C (Q.coeff j) := by
        ext t
        rw [hasseDeriv_coeff, coeff_C]
        by_cases ht : t = 0
        · subst t
          simp
        rw [if_neg ht]
        by_cases hdiv : p ∣ t + j
        · have hpos : 0 < j % p := Nat.pos_of_ne_zero fun h => hj (Nat.dvd_of_mod_eq_zero h)
          have hz := CharP.natCast_eq_natCast' F p
            (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := t+j) (k := j))
          have hchoose : (((t+j).choose j : ℕ) : F) = 0 := by
            simpa [Nat.mod_eq_zero_of_dvd hdiv, Nat.choose_eq_zero_of_lt hpos] using hz
          rw [hchoose, zero_mul]
        · rw [ih (Q.natDegree - (t+j)) (by omega) (t+j) rfl hdiv, mul_zero]
      obtain ⟨x, _, hx⟩ := hc j (Finset.mem_range.mpr hlt)
      simpa only [IsRoot.def, hconst, eval_C] using hx
    · exact (hj (heq ▸ hd)).elim
    · exact coeff_eq_zero_of_natDegree_lt hgt

theorem expanded_hasse {F : Type} [Field F] {p : ℕ} [CharP F p] (hp : p.Prime)
    (R : F[X]) (i : ℕ) :
    (expand F p R).hasseDeriv (p*i) = expand F p (R.hasseDeriv i) := by
  let : Fact p.Prime := ⟨hp⟩
  ext n
  by_cases hn : p ∣ n
  · obtain ⟨t, rfl⟩ := hn
    rw [hasseDeriv_coeff, ← Nat.mul_add, coeff_expand_mul' hp.pos, coeff_expand_mul' hp.pos,
      hasseDeriv_coeff]
    rw [CharP.natCast_eq_natCast' F p
      (Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := t+i) (b := i))]
  · have hn' : ¬ p ∣ n + p*i := fun h => hn ((Nat.dvd_add_iff_left (dvd_mul_right p i)).2 h)
    rw [hasseDeriv_coeff, coeff_expand hp.pos, if_neg hn', mul_zero, coeff_expand hp.pos, if_neg hn]

theorem one_step {F : Type} [Field F] {p m : ℕ} [CharP F p] (hp : p.Prime)
    (Q : F[X]) (hm : Q.Monic) (hd : Q.natDegree = m*p)
    (h0 : Q.IsRoot 0) (h1 : Q.IsRoot 1) (hc : HasCasasAlveroPropᵣ Q) :
    ∃ R : F[X], R.Monic ∧ R.natDegree = m ∧ R.IsRoot 0 ∧ R.IsRoot 1 ∧ HasCasasAlveroPropᵣ R := by
  let R := contract p Q
  have he : expand F p R = Q := by
    ext j
    rw [coeff_expand hp.pos]
    split_ifs with hj
    · change (contract p Q).coeff (j / p) = Q.coeff j
      rw [coeff_contract hp.ne_zero, Nat.div_mul_cancel hj]
    · exact (off_grid hp Q (hd ▸ dvd_mul_left p m) hc j hj).symm
  have hrm : (expand F p R).Monic := he.symm ▸ hm
  have hrd : R.natDegree * p = m * p := by rw [← natDegree_expand, he, hd]
  have hrdeg := Nat.eq_of_mul_eq_mul_right hp.pos hrd
  have h0' : (expand F p R).IsRoot 0 := he.symm ▸ h0
  have h1' : (expand F p R).IsRoot 1 := he.symm ▸ h1
  refine ⟨R, (monic_expand_iff hp.pos).mp hrm, hrdeg, ?_, ?_, ?_⟩
  · simpa only [IsRoot.def, expand_eval, zero_pow hp.ne_zero] using h0'
  · simpa only [IsRoot.def, expand_eval, one_pow] using h1'
  · intro i hi
    have hil : i < m := hrdeg ▸ Finset.mem_range.mp hi
    have hiq : p*i < Q.natDegree := by
      rw [hd, Nat.mul_comm m p]
      exact Nat.mul_lt_mul_of_pos_left hil hp.pos
    obtain ⟨x, hx, hxi⟩ := hc (p*i) (Finset.mem_range.mpr hiq)
    change Q.eval x = 0 at hx
    change (Q.hasseDeriv (p*i)).eval x = 0 at hxi
    rw [← he, expand_eval] at hx
    rw [← he, expanded_hasse hp, expand_eval] at hxi
    exact ⟨x^p, hx, hxi⟩

theorem descend {F : Type} [Field F] {p : ℕ} [CharP F p] (hp : p.Prime) (m e : ℕ) :
    ∀ Q : F[X], Q.Monic → Q.natDegree = m*p^e → Q.IsRoot 0 → Q.IsRoot 1 → HasCasasAlveroPropᵣ Q →
      ∃ R : F[X], R.Monic ∧ R.natDegree = m ∧ R.IsRoot 0 ∧ R.IsRoot 1 ∧ HasCasasAlveroPropᵣ R := by
  induction e with
  | zero =>
    intro Q hm hd h0 h1 hc
    exact ⟨Q, hm, by simpa using hd, h0, h1, hc⟩
  | succ e ih =>
    intro Q hm hd h0 h1 hc
    rw [pow_succ, ← Nat.mul_assoc] at hd
    obtain ⟨R, hr, hrd, hr0, hr1, hrc⟩ := one_step hp Q hm hd h0 h1 hc
    exact ih R hr hrd hr0 hr1 hrc

/-- The normalized configuration in degrees at most three is impossible,
apart from a cubic in characteristic two. -/
theorem small_core {F : Type} [Field F] (Q : F[X]) (hm : Q.Monic)
    (hd : Q.natDegree ≤ 3) (ht : Q.natDegree = 3 → (2 : F) ≠ 0)
    (h0 : Q.IsRoot 0) (h1 : Q.IsRoot 1) (hc : HasCasasAlveroPropᵣ Q) : False := by
  have hq0 : Q.coeff 0 = 0 := by simpa only [coeff_zero_eq_eval_zero, IsRoot.def] using h0
  have form := hm.as_sum
  obtain h | h | h | h :
      Q.natDegree = 0 ∨ Q.natDegree = 1 ∨ Q.natDegree = 2 ∨ Q.natDegree = 3 := by omega
  · have he := hm.natDegree_eq_zero.mp h
    simpa [he, IsRoot.def] using h0
  · have he : Q = X := by simpa [h, Finset.sum_range_succ, hq0] using form
    simpa [he, IsRoot.def] using h1
  · let c := Q.coeff 1
    have he : Q = X^2 + C c * X := by
      simpa [h, Finset.sum_range_succ, hq0, c] using form
    have hc1 : 1 + c = 0 := by simpa [IsRoot.def, he] using h1
    have hcneg : c = -1 := by linear_combination hc1
    have hfac : Q = X*(X-1) := by rw [he, hcneg]; simp <;> ring
    obtain ⟨x, hx, hx'⟩ := hc 1 (Finset.mem_range.mpr (by omega))
    have ha : x*(x-1) = 0 := by simpa [IsRoot.def, hfac] using hx
    have hb : (x-1)+x = 0 := by simpa [IsRoot.def, hfac, derivative_mul] using hx'
    rcases mul_eq_zero.mp ha with hz | ho
    · subst x
      simpa using hb
    · have ho' := sub_eq_zero.mp ho
      subst x
      simpa using hb
  · let b := Q.coeff 2
    let c := Q.coeff 1
    let r := -b-1
    have he : Q = X^3 + (C c*X + C b*X^2) := by
      simpa [h, Finset.sum_range_succ, hq0, b, c] using form
    have hc1 : 1 + (c + b) = 0 := by simpa [IsRoot.def, he] using h1
    have hcr : c = r := by dsimp [r]; linear_combination hc1
    have hbr : b = -1-r := by dsimp [r]; ring
    have hfac : Q = X*(X-1)*(X-C r) := by
      have hbC : C b = -1 - C r := calc
        C b = C (-1-r) := congrArg C hbr
        _ = -1 - C r := by simp only [map_sub, map_neg, map_one]
      rw [he, hcr, hbC]
      ring
    have roots (z : F) (hz : Q.IsRoot z) : z=0 ∨ z=1 ∨ z=r := by
      have hh : z*(z-1)*(z-r) = 0 := by simpa [IsRoot.def, hfac] using hz
      simpa only [mul_eq_zero, sub_eq_zero, or_assoc] using hh
    obtain ⟨x, hx, hx'⟩ := hc 1 (Finset.mem_range.mpr (by omega))
    have dh : ((x-1)+x)*(x-r) + x*(x-1) = 0 := by
      simpa [IsRoot.def, hfac, derivative_mul] using hx'
    have hr : r=0 ∨ r=1 := by
      rcases roots x hx with hz | ho | hh
      · subst x
        exact Or.inl (by simpa using dh)
      · subst x
        right
        simp at dh
        linear_combination -dh
      · rw [hh] at dh
        simpa [mul_eq_zero, sub_eq_zero] using dh
    obtain ⟨y, hy, hy'⟩ := hc 2 (Finset.mem_range.mpr (by omega))
    have hlin : Q.hasseDeriv 2 = C (3 : F)*X + C b := by
      ext j
      rw [hasseDeriv_coeff]
      rcases j with _ | j
      · simp [b]
      rcases j with _ | j
      · have htop : Q.coeff 3 = 1 := by rw [← h, coeff_natDegree, hm.leadingCoeff]
        norm_num [htop, coeff_X, coeff_C]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j+2+2)]
        simp
    have hy2 : 3*y + (-1-r) = 0 := by
      simpa only [IsRoot.def, hlin, eval_add, eval_mul, eval_X, eval_C, hbr] using hy'
    have hy01 : y=0 ∨ y=1 := by
      rcases roots y hy with hz | ho | hh
      · exact Or.inl hz
      · exact Or.inr ho
      · simpa only [hh] using hr
    have htwo := ht h
    rcases hr with hr | hr <;> rcases hy01 with hval | hval <;> rw [hr,hval] at hy2 <;>
      first | exact one_ne_zero (by linear_combination hy2 : (1:F)=0)
            | exact one_ne_zero (by linear_combination -hy2 : (1:F)=0)
            | exact htwo (by linear_combination hy2)
            | exact htwo (by linear_combination -hy2)

theorem main : H1 → H2 → OMA.R_CasasAlvero_casas_alvero_conjecture_R2.H2 := by
  intro good specialize K _ _ P hP hd hca
  let L := AlgebraicClosure K
  have hdeg : (P.map (algebraMap K L)).natDegree = P.natDegree := natDegree_map _
  obtain ⟨p, m, e, hp, _, hme, hgood⟩ := good P.natDegree hd
  have hexL : ∃ α : L, P.map (algebraMap K L) = (X - C α) ^ (P.map (algebraMap K L)).natDegree := by
    by_contra hnot
    obtain ⟨F, _, _, Q, hQ, hQd, hQ0, hQ1, hQc⟩ :=
      specialize (P.map (algebraMap K L)) (hP.map _) (by omega)
        (hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hca)) hnot p hp
    obtain ⟨R, hr, hrd, hr0, hr1, hrc⟩ := descend hp m e Q hQ
      (hQd.trans (hdeg.trans hme)) hQ0 hQ1 hQc
    by_cases hs : 4 ≤ m ∨ (m = 3 ∧ p = 2)
    · exact hgood hs R hr hrd hr0 hr1 hrc
    · apply small_core R hr (by omega) ?_ hr0 hr1 hrc
      intro hthree
      have hne : p ≠ 2 := fun he => hs (Or.inr ⟨hrd ▸ hthree, he⟩)
      have hn : ¬ p ∣ 2 := fun hh => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
      exact fun h => hn ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h))
  obtain ⟨α, eq⟩ := hexL
  let a : K := -P.nextCoeff / P.natDegree
  have ha : algebraMap K L a = α := by
    simp_rw [a, div_eq_inv_mul, map_mul, map_neg, ← nextCoeff_map (algebraMap K L).injective,
      congr_arg nextCoeff eq, (monic_X_sub_C α).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul,
      mul_neg _ α, neg_neg, ← mul_assoc, natDegree_map, map_inv₀, map_natCast]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : P.natDegree ≠ 0)), one_mul]
  refine ⟨a, ?_⟩
  apply map_injective _ (algebraMap K L).injective
  simpa [ha, hdeg] using eq

end OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R2
