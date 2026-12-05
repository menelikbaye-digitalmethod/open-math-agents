import OMAReductions.R_oeis_a306238_R1

/-!
# A306238, large least odd factorial quotient

The registered step concerns the range above two times the index of the
factorial. A short bound on the minimum leaves one composite shape,
twice a prime bigger than the factorial index. The latter shape forces a
specific residue modulo four. The two hypotheses below isolate these
independent requirements.

The factorial product argument extends the landed near-range proof by @grp06.
Source problem: https://oeis.org/A306238.
-/

namespace OMA.R_oeis_a306238_R1_H2_R1
open OMA.S_oeis_a306238

/-- The least odd factorial quotient occurs within three times the factorial
index, after the small exceptional indices. -/
def H1 : Prop := ∀ n : ℕ, 13 ≤ n →
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3*n ∧ Odd (n.factorial/j)

/-- A prime in the remaining band with the exceptional remainder cannot
give the first odd quotient at twice that prime. -/
def H2 : Prop := ∀ n p : ℕ, 13 ≤ n → p.Prime → n<p → 2*p≤3*n →
  n.factorial%p%4=2 → ∃ j : ℕ, 1 ≤ j ∧ j<2*p ∧ Odd (n.factorial/j)

open scoped BigOperators

private theorem prod_positive_factors_dvd_factorial (n : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 n) : (∏ i ∈ s, i) ∣ n.factorial := by
  have hfactorial : (∏ i ∈ Finset.Icc 1 n, i) = n.factorial := by
    clear hs
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.prod_empty,
        Nat.factorial_zero]
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih,
        Nat.factorial_succ, Nat.mul_comm]
  rw [← hfactorial]
  exact Finset.prod_dvd_prod_of_subset s (Finset.Icc 1 n) (fun i => i) hs

private theorem twice_product_dvd_factorial {n a b : ℕ}
    (hn : 12 ≤ n) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (han : a ≤ n) (hbn : b ≤ n) (hbound : a*b ≤ 3*n) :
    2*(a*b) ∣ n.factorial := by
  by_cases hab : a = b
  · subst b
    have hdouble : 2*a ≤ n := by
      by_cases hlarge : 6 ≤ a
      · have h := Nat.mul_le_mul_right a hlarge
        omega
      · omega
    have hpair := prod_positive_factors_dvd_factorial n {a, 2*a} (by
      intro x hx
      rw [Finset.mem_Icc]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega)
    have hne : a ≠ 2*a := by omega
    simp only [Finset.prod_insert (show a ∉ ({2*a} : Finset ℕ) by simpa using hne),
      Finset.prod_singleton] at hpair
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hpair
  · obtain ⟨c, hc1, hcn, hca, hcb, heven⟩ :
        ∃ c : ℕ, 1 ≤ c ∧ c ≤ n ∧ c ≠ a ∧ c ≠ b ∧ 2 ∣ c := by
      by_cases htwo : 2 ≠ a ∧ 2 ≠ b
      · exact ⟨2, by decide, by omega, htwo.1, htwo.2, by decide⟩
      by_cases hfour : 4 ≠ a ∧ 4 ≠ b
      · exact ⟨4, by decide, by omega, hfour.1, hfour.2, by decide⟩
      exact ⟨6, by decide, by omega, by omega, by omega, by decide⟩
    have htriple := prod_positive_factors_dvd_factorial n {c, a, b} (by
      intro x hx
      rw [Finset.mem_Icc]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> omega)
    have hcNotMem : c ∉ ({a,b} : Finset ℕ) := by simp [hca,hcb]
    have haNotMem : a ∉ ({b} : Finset ℕ) := by simpa using hab
    simp only [Finset.prod_insert hcNotMem, Finset.prod_insert haNotMem,
      Finset.prod_singleton] at htriple
    exact dvd_trans (by simpa only [Nat.mul_comm] using mul_dvd_mul_left (a*b) heven) htriple

private theorem even_quotient_of_twice_dvd {n k : ℕ}
    (h : 2*k ∣ n.factorial) : Even (n.factorial/k) := by
  have hd : k ∣ n.factorial := dvd_trans (dvd_mul_left k 2) h
  apply even_iff_two_dvd.mpr
  exact (Nat.dvd_div_iff_mul_dvd hd).mpr (by simpa [Nat.mul_comm] using h)

private theorem factors_of_composite {k : ℕ} (hk : 2≤k) (hnp : ¬ k.Prime) :
    ∃ a b : ℕ, 2≤a ∧ 2≤b ∧ a*b=k := by
  obtain ⟨a,b,ha,hb,hmul⟩ := (Nat.not_prime_iff_exists_mul_eq hk).mp hnp
  have ha2 : 2≤a := by
    by_contra! hn
    have hsmall : a=0 ∨ a=1 := by omega
    rcases hsmall with rfl | rfl <;> simp at hmul <;> omega
  have hb2 : 2≤b := by
    by_contra! hn
    have hsmall : b=0 ∨ b=1 := by omega
    rcases hsmall with rfl | rfl <;> simp at hmul <;> omega
  exact ⟨a,b,ha2,hb2,hmul⟩

/-- In this band, an odd factorial quotient at a composite index
can only occur at twice a prime larger than the factorial argument. -/
private theorem three_band_composite_odd_quotient {n k : ℕ}
    (hn : 12≤n) (hl : 2*n<k) (hu : k≤3*n)
    (hq : Odd (n.factorial/k)) (hnp : ¬ k.Prime) :
    ∃ p : ℕ, p.Prime ∧ n<p ∧ k=2*p := by
  rcases Nat.even_or_odd k with ⟨r,hr⟩ | ho
  · have hkr : k=2*r := by omega
    have hrn : n<r := by omega
    by_cases hp : r.Prime
    · exact ⟨r,hp,hrn,hkr⟩
    exfalso
    obtain ⟨a,b,ha,hb,hab⟩ := factors_of_composite (by omega : 2≤r) hp
    have hfactor : ∀ x y : ℕ, 2≤x → 2≤y → x≤y → x*y=r → 2*k ∣ n.factorial := by
      intro x y hx hy hxy hmul
      have hkprod : (2*x)*y=k := by rw [mul_assoc,hmul,← hkr]
      have hxn : 2*x≤n := by
        by_cases hs : x≤3
        · omega
        have h4y : 4≤y := by omega
        have hh := Nat.mul_le_mul_left (2*x) h4y
        rw [hkprod] at hh
        omega
      have hyn : y≤n := by
        have hh := Nat.mul_le_mul_right y (show 4≤2*x by omega)
        rw [hkprod] at hh
        omega
      rw [← hkprod]
      exact twice_product_dvd_factorial hn (by omega) hy hxn hyn (by rwa [hkprod])
    have hd : 2*k ∣ n.factorial := by
      rcases le_total a b with hab' | hba'
      · exact hfactor a b ha hb hab' hab
      · exact hfactor b a hb ha hba' (by simpa [Nat.mul_comm] using hab)
    exact (Nat.not_odd_iff_even.mpr (even_quotient_of_twice_dvd hd)) hq
  · exfalso
    obtain ⟨a,b,ha,hb,hab⟩ := factors_of_composite (by omega : 2≤k) hnp
    have ha3 : 3≤a := by
      by_contra! h
      have ha2 : a=2 := by omega
      subst a
      exact (Nat.not_odd_iff_even.mpr ⟨b,by omega⟩) ho
    have hb3 : 3≤b := by
      by_contra! h
      have hb2 : b=2 := by omega
      subst b
      rw [Nat.mul_comm] at hab
      exact (Nat.not_odd_iff_even.mpr ⟨a,by omega⟩) ho
    have han : a≤n := by
      have hh := Nat.mul_le_mul_left a hb3
      rw [hab, Nat.mul_comm a 3] at hh
      omega
    have hbn : b≤n := by
      have hh := Nat.mul_le_mul_right b ha3
      rw [hab] at hh
      omega
    have hd : 2*k ∣ n.factorial := by
      rw [← hab]
      exact twice_product_dvd_factorial hn ha hb han hbn (by rwa [hab])
    exact (Nat.not_odd_iff_even.mpr (even_quotient_of_twice_dvd hd)) hq

private theorem odd_div_iff_le_mod_double {N k : ℕ} (hk : 0<k) :
    Odd (N/k) ↔ k ≤ N%(k*2) := by
  rw [Nat.odd_iff, ← Nat.mod_mul_right_div_self]
  have hlt : N%(k*2)/k < 2 := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    rw [Nat.mul_comm 2 k]
    exact Nat.mod_lt _ (by positivity)
  constructor
  · intro h
    simpa using (Nat.le_div_iff_mul_le hk).mp (show 1≤N%(k*2)/k by omega)
  · intro h
    have hge : 1≤N%(k*2)/k :=
      (Nat.le_div_iff_mul_le hk).mpr (by simpa using h)
    omega

/-- A twice-prime least odd quotient requires the remainder
modulo four times the prime to lie in a specific interval. -/
private theorem twice_factor_minimum_remainder {N p : ℕ} (hp : 0<p) (hodd : Odd (N/(2*p)))
    (hmin : ∀ j : ℕ, 1≤j → Odd (N/j) → 2*p≤j) :
    2*p ≤ N%(p*4) ∧ N%(p*4)<3*p := by
  have ha := (odd_div_iff_le_mod_double (N:=N) (k:=2*p) (by positivity)).mp hodd
  rw [show (2*p)*2 = p*4 by ring] at ha
  refine ⟨ha,?_⟩
  have hnot : ¬ Odd (N/p) := by
    intro ho
    have hle := hmin p hp ho
    omega
  have he := Nat.not_odd_iff_even.mp hnot
  have heven : (N%(p*4)/p)%2=0 := by
    rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by decide : 2∣4)]
    obtain ⟨v,hv⟩ := he
    omega
  have hlow : 2 ≤ N%(p*4)/p := (Nat.le_div_iff_mul_le hp).mpr ha
  have hhigh : N%(p*4)/p < 4 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_comm 4 p]
    exact Nat.mod_lt _ (by positivity)
  exact (Nat.div_lt_iff_lt_mul hp).mp (show N%(p*4)/p<3 by omega)

/-- For an odd candidate factor, the short remainder condition is
equivalently a condition on the ordinary remainder modulo that factor. -/
private theorem twice_factor_minimum_mod_four {N p : ℕ} (hp : Odd p) (hN : 4 ∣ N)
    (hodd : Odd (N/(2*p)))
    (hmin : ∀ j : ℕ, 1≤j → Odd (N/j) → 2*p≤j) :
    N%p%4=2 := by
  have hpos : 0<p := by obtain ⟨v,hv⟩ := hp; omega
  obtain ⟨hlo,hhi⟩ := twice_factor_minimum_remainder hpos hodd hmin
  let z := N%(p*4)
  change 2*p≤z at hlo
  change z<3*p at hhi
  have hquo : z/p=2 := by
    have h1 := (Nat.le_div_iff_mul_le hpos).mpr hlo
    have h2 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
    omega
  have hmodp : z%p=N%p := Nat.mod_mod_of_dvd _ (dvd_mul_right p 4)
  have hmod4 : z%4=0 := by
    rw [show z=N%(p*4) from rfl, Nat.mod_mod_of_dvd _ (dvd_mul_left 4 p)]
    exact Nat.mod_eq_zero_of_dvd hN
  have hdecomp := Nat.mod_add_div z p
  rw [hmodp,hquo] at hdecomp
  obtain ⟨v,hv⟩ := hp
  omega


private theorem small_band {n k : ℕ} (hn : 1<n) (hn' : n<13)
    (h : IsLeastOddQuotient n k) (hk : 2*n<k) : k.Prime := by
  obtain ⟨hpos, hodd, hleast⟩ := h
  have hn2 : 2≤n := by omega
  interval_cases n using hn2, hn'
  · have hu := hleast 2 (by decide) (by decide)
    omega
  · have hu := hleast 2 (by decide) (by decide)
    omega
  · have hu := hleast 7 (by decide) (by decide)
    omega
  · have hu := hleast 7 (by decide) (by decide)
    omega
  · have hu := hleast 11 (by decide) (by decide)
    omega
  · have hu := hleast 13 (by decide) (by decide)
    omega
  · have hu := hleast 11 (by decide) (by decide)
    omega
  · have hu := hleast 11 (by decide) (by decide)
    omega
  · have hu := hleast 19 (by decide) (by decide)
    omega
  · have hu := hleast 13 (by decide) (by decide)
    omega
  · have hu := hleast 37 (by decide) (by decide)
    interval_cases k <;> first | decide | (exfalso; revert hodd; decide)

theorem main : H1 → H2 → OMA.R_oeis_a306238_R1.H2 := by
  intro hbound hexclude n k hn hk hfar
  by_cases hsmall : n<13
  · exact small_band hn hsmall hk hfar
  have hn' : 13≤n := by omega
  obtain ⟨j,hj,hjbound,hjodd⟩ := hbound n hn'
  have hu : k≤3*n := (hk.2.2 j hj hjodd).trans hjbound
  by_contra hcomposite
  obtain ⟨p,hp,hpn,hkp⟩ := three_band_composite_odd_quotient
    (by omega) hfar hu hk.2.1 hcomposite
  subst k
  have hfo : 4 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
  have hrem : n.factorial%p%4=2 :=
    twice_factor_minimum_mod_four (hp.odd_of_ne_two (by omega)) hfo hk.2.1 hk.2.2
  obtain ⟨j',hj',hlt,hodd⟩ := hexclude n p hn' hp hpn hu hrem
  exact (not_lt_of_ge (hk.2.2 j' hj' hodd)) hlt

end OMA.R_oeis_a306238_R1_H2_R1
