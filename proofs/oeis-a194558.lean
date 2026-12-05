import OMAStatements.S_oeis_a194558

/-!
# Integrality of A194558

Paul D. Hanna conjectured in 2011 that floor(m/2)! clears the denominator of every coefficient. Split off the logarithm of the geometric series. The remaining nth summand has the form H/n, with H integral and divisible by X^(2*n). In its exponential, the kth summand has denominator dividing n^k*k!, which divides (n*k)!. It first contributes in degree 2*n*k. The resulting weighted integrality is preserved by products. Each target coefficient uses only finitely many such factors.

Source: https://oeis.org/A194558
-/

-- Credit: @KoaOkano

namespace A194558Proof

open Finset PowerSeries

abbrev Series := PowerSeries ℚ

def integerVal (q : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = q

theorem iz_zero : integerVal 0 := ⟨0, by simp⟩
theorem iz_one : integerVal 1 := ⟨1, by simp⟩
theorem iz_mul {a b : ℚ} (ha : integerVal a) (hb : integerVal b) : integerVal (a*b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x*y, by push_cast; rfl⟩

theorem iz_sub {a b : ℚ} (ha : integerVal a) (hb : integerVal b) : integerVal (a-b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x-y, by simp⟩

theorem iz_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, integerVal (f i)) : integerVal (∑ i ∈ s, f i) := by
  classical
  let z (i : ι) := if hm : i ∈ s then (h i hm).choose else 0
  refine ⟨∑ i ∈ s, z i, ?_⟩
  push_cast
  apply sum_congr rfl
  intro i hi
  simpa [z, hi] using (h i hi).choose_spec

def integralTo (N : ℕ) (f : Series) : Prop := ∀ k ≤ N, integerVal (coeff k f)

theorem integral_one (N : ℕ) : integralTo N 1 := by
  intro k _
  rw [coeff_one]
  split <;> first | exact iz_one | exact iz_zero

theorem integral_mul {N : ℕ} {f g : Series}
    (hf : integralTo N f) (hg : integralTo N g) : integralTo N (f*g) := by
  intro k hk
  rw [coeff_mul]
  apply iz_sum
  intro p hp
  have hp' := mem_antidiagonal.mp hp
  exact iz_mul (hf _ (by omega)) (hg _ (by omega))

theorem integral_pow {N : ℕ} {f : Series} (hf : integralTo N f) (k : ℕ) :
    integralTo N (f^k) := by
  induction k with
  | zero => simpa using integral_one N
  | succ k ih => simpa [pow_succ] using integral_mul ih hf

theorem xpow_integral (n k : ℕ) : integerVal (coeff k (X^n : Series)) := by
  rw [coeff_X_pow]
  split <;> first | exact iz_one | exact iz_zero

theorem g_integral {g : Series} {n : ℕ} (hg : g=X+X*g^n) (N : ℕ) : integralTo N g := by
  induction N with
  | zero =>
    intro k hk
    have : k=0 := by omega
    subst k
    rw [hg, coeff_zero_eq_constantCoeff_apply]
    simpa using iz_zero
  | succ N ih =>
    intro k hk
    by_cases hs : k≤N
    · exact ih k hs
    have he : k=N+1 := by omega
    rw [he, hg, map_add, coeff_succ_X_mul, coeff_X]
    have h := integral_pow ih n N le_rfl
    rcases h with ⟨z,hz⟩
    split
    · exact ⟨1+z, by simp [hz]⟩
    · exact ⟨z, by simpa using hz⟩

theorem delta_order {g : Series} {n : ℕ} (hg : g=X+X*g^n) :
    (X : Series)^(2*n) ∣ g^n-X^n := by
  have hfac : g=X*(1+g^n) := by calc
    g = X+X*g^n := hg
    _ = _ := by ring
  have hx : (X : Series) ∣ g := ⟨_,hfac⟩
  have hgeom := sub_dvd_pow_sub_pow (1+g^n) (1:Series) n
  simp only [add_sub_cancel_left, one_pow] at hgeom
  have hpow : g^n-X^n = (X : Series)^n*((1+g^n)^n-1) := by
    calc
      g^n-X^n = (X*(1+g^n))^n-X^n := congrArg (fun v : Series => v^n-X^n) hfac
      _ = _ := by rw [mul_pow]; ring
  rw [hpow, two_mul, pow_add]
  exact mul_dvd_mul (dvd_refl _) ((pow_dvd_pow_of_dvd hx n).trans hgeom)

theorem factor_dvd (n k : ℕ) (hn : 0<n) : n^k*k.factorial ∣ (n*k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm : n*k ≤ n*(k+1)-1 := by rw [Nat.mul_succ]; omega
    have hd := ih.trans (Nat.factorial_dvd_factorial hm)
    have eq : n*(k+1)=(n*(k+1)-1)+1 := by rw [Nat.mul_succ]; omega
    calc
      n^(k+1)*(k+1).factorial = (n*(k+1))*(n^k*k.factorial) := by
        rw [pow_succ, Nat.factorial_succ]; ring
      _ ∣ (n*(k+1))*(n*(k+1)-1).factorial := Nat.mul_dvd_mul_left _ hd
      _ = (n*(k+1)).factorial := by conv_rhs => rw [eq, Nat.factorial_succ, ← eq]

end A194558Proof

namespace A194558Exp

open PowerSeries Finset
abbrev PS := PowerSeries ℚ
noncomputable def E (f : PS) : PS := (PowerSeries.exp ℚ).subst f

theorem ecoeff {f : PS} (hf : constantCoeff f=0) (n : ℕ) :
    coeff n (E f) = ∑ k ∈ range (n+1), (1/(k.factorial : ℚ))*coeff n (f^k) := by
  rw [E, coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  simp only [Finset.mem_coe, mem_range]
  by_contra h
  have hx := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) k
  have he := X_pow_dvd_iff.mp hx n (by omega)
  exact hk (by simp [he])

theorem econst {f : PS} (hf : constantCoeff f=0) : constantCoeff (E f)=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ecoeff hf]
  simp

theorem derivE {f : PS} (hf : constantCoeff f=0) :
    derivative ℚ (E f) = E f * derivative ℚ f := by
  unfold E
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp]

theorem ode_zero {f v : PS} (h0 : constantCoeff f=0)
    (hd : derivative ℚ f = f*v) : f=0 := by
  ext k
  simp only [map_zero]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h0
    | succ k =>
      have h := congrArg (coeff k) hd
      rw [coeff_derivative, coeff_mul] at h
      have hz : ∑ p ∈ antidiagonal k, coeff p.1 f * coeff p.2 v = 0 := by
        apply sum_eq_zero
        intro p hp
        have := mem_antidiagonal.mp hp
        rw [ih p.1 (by omega), zero_mul]
      rw [hz] at h
      exact (mul_eq_zero.mp h).resolve_right (by positivity)

theorem ode_eq {f g v : PS} (h0 : constantCoeff f=constantCoeff g)
    (hf : derivative ℚ f = f*v) (hg : derivative ℚ g=g*v) : f=g := by
  apply sub_eq_zero.mp
  apply ode_zero (v:=v)
  · simp [h0]
  · rw [map_sub, hf, hg, sub_mul]

theorem eadd {f g : PS} (hf : constantCoeff f=0) (hg : constantCoeff g=0) :
    E (f+g) = E f * E g := by
  have hs : constantCoeff (f+g)=0 := by simp [hf,hg]
  apply ode_eq (v := derivative ℚ (f+g))
  · simp [econst hf, econst hg, econst hs]
  · exact derivE hs
  · rw [Derivation.leibniz, map_add, derivE hf, derivE hg]
    simp only [smul_eq_mul]
    ring

noncomputable def baseLog : PS := PowerSeries.mk (fun n => if n=0 then 0 else (1:ℚ)/n)
noncomputable def geometric : PS := PowerSeries.mk (fun _ => 1)

theorem base_zero : constantCoeff baseLog=0 := by simp [baseLog]
theorem base_derivative : derivative ℚ baseLog = geometric := by
  ext k
  rw [coeff_derivative]
  simp [baseLog, geometric, show (k:ℚ)+1 ≠ 0 by positivity]
theorem geom_derivative : derivative ℚ geometric = geometric*geometric := by
  ext k
  rw [coeff_derivative, coeff_mul]
  simp [geometric]
theorem ebase : E baseLog = geometric := by
  apply ode_eq (v:=geometric)
  · simp [econst base_zero, geometric]
  · rw [derivE base_zero, base_derivative]
  · exact geom_derivative

theorem econgr {f g : PS} (hf : constantCoeff f=0) (hg : constantCoeff g=0)
    (n : ℕ) (he : ∀ k ≤ n, coeff k f=coeff k g) :
    coeff n (E f) = coeff n (E g) := by
  have hd : (X : PS)^(n+1) ∣ f-g := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [map_sub, he j (by omega), sub_self]
  rw [ecoeff hf, ecoeff hg]
  apply sum_congr rfl
  intro i _
  have hpow := hd.trans (sub_dvd_pow_sub_pow f g i)
  have hz := X_pow_dvd_iff.mp hpow n (by omega)
  rw [map_sub, sub_eq_zero] at hz
  rw [hz]

end A194558Exp

namespace A194558Proof
open PowerSeries Finset A194558Exp

def weighted (f : Series) : Prop := ∀ m, integerVal (((m/2).factorial : ℚ) * coeff m f)

theorem iz_nat (n : ℕ) : integerVal (n:ℚ) := ⟨(n:ℤ), by simp⟩

theorem weighted_mul {f g : Series} (hf : weighted f) (hg : weighted g) : weighted (f*g) := by
  intro m
  rw [coeff_mul, mul_sum]
  apply iz_sum
  intro p hp
  have h := mem_antidiagonal.mp hp
  have hd := (Nat.factorial_mul_factorial_dvd_factorial_add (p.1/2) (p.2/2)).trans
    (Nat.factorial_dvd_factorial (show p.1/2+p.2/2 ≤ m/2 by omega))
  obtain ⟨c, hc⟩ := hd
  have he : ((m/2).factorial:ℚ) = ((p.1/2).factorial:ℚ)*((p.2/2).factorial:ℚ)*(c:ℚ) := by
    exact_mod_cast hc
  rw [he]
  convert iz_mul (iz_nat c) (iz_mul (hf p.1) (hg p.2)) using 1
  ring

noncomputable def delta (g : Series) (n : ℕ) := g^n-X^n
noncomputable def term (g : Series) (n : ℕ) := C (1/(n:ℚ)) * delta g n

theorem delta_integral {g : Series} {n : ℕ} (hg : g=X+X*g^n) (M : ℕ) :
    integralTo M (delta g n) := by
  intro j hj
  rw [delta, map_sub]
  exact iz_sub (integral_pow (g_integral hg M) n j hj) (xpow_integral n j)

theorem term_coeff (g : Series) (n k : ℕ) :
    coeff k (term g n) = (1/(n:ℚ)) * coeff k (delta g n) := by rw [term, coeff_C_mul]

theorem term_zero {g : Series} {n : ℕ} (hn : 0<n) (hg : g=X+X*g^n) :
    constantCoeff (term g n)=0 := by
  have h := X_pow_dvd_iff.mp (delta_order hg) 0 (by omega)
  rw [← coeff_zero_eq_constantCoeff_apply, term_coeff, delta, h, mul_zero]

theorem term_weighted {g : Series} {n : ℕ} (hn : 0<n) (hg : g=X+X*g^n) :
    weighted (E (term g n)) := by
  intro m
  rw [ecoeff (term_zero hn hg), mul_sum]
  apply iz_sum
  intro k _
  have hcoeff : coeff m ((term g n)^k) =
      (1/(n:ℚ))^k * coeff m ((delta g n)^k) := by
    rw [term, mul_pow, ← map_pow, coeff_C_mul]
  rw [hcoeff]
  by_cases hdeg : 2*n*k ≤ m
  · rw [Nat.mul_assoc] at hdeg
    obtain ⟨c, hc⟩ := (factor_dvd n k hn).trans
      (Nat.factorial_dvd_factorial (show n*k ≤ m/2 by omega))
    have he : ((m/2).factorial : ℚ) = ((n:ℚ)^k*(k.factorial:ℚ))*(c:ℚ) := by
      exact_mod_cast hc
    have hnon : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hfact : (k.factorial:ℚ) ≠ 0 := by positivity
    rw [he]
    convert iz_mul (iz_nat c) (integral_pow (delta_integral hg m) k m le_rfl) using 1
    simp only [one_div, inv_pow]
    field_simp [pow_ne_zero _ hnon, hfact]
  · have hd : (X : Series)^(2*n*k) ∣ (delta g n)^k := by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd (delta_order hg) k
    rw [X_pow_dvd_iff.mp hd m (by omega)]
    simpa using iz_zero

end A194558Proof

namespace A194558Proof
open PowerSeries Finset A194558Exp OMA.S_oeis_a194558

noncomputable def partialLog (G : ℕ → Series) (S : Finset ℕ) : Series :=
  baseLog + ∑ n ∈ S, term (G n) n

theorem partial_facts (G : ℕ → Series)
    (hG : ∀ n : ℕ, 1 ≤ n → G n=X+X*G n^n) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n) :
    constantCoeff (partialLog G S) = 0 ∧ weighted (E (partialLog G S)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [partialLog, sum_empty, add_zero, ebase]
    exact ⟨base_zero, fun m => by simpa [geometric] using iz_nat (m/2).factorial⟩
  | @insert b S hb ih =>
    have hb' := hS b (mem_insert_self _ _)
    obtain ⟨hc,hw⟩ := ih (fun n hn => hS n (mem_insert_of_mem hn))
    have ht := term_zero hb' (hG b hb')
    have he : partialLog G (insert b S) = partialLog G S + term (G b) b := by
      simp only [partialLog, sum_insert hb]
      abel
    rw [he, eadd hc ht, map_add, hc, ht, add_zero]
    exact ⟨rfl, weighted_mul hw (term_weighted hb' (hG b hb'))⟩

theorem log_agree (G : ℕ → Series) (hG : ∀ n : ℕ, 1 ≤ n → G n=X+X*G n^n)
    (m j : ℕ) (hj : j ≤ m) :
    coeff j (logA G) = coeff j (partialLog G (Icc 1 m)) := by
  have htail (n : ℕ) (h1 : 1 ≤ n) (hn : j < n) : coeff j (term (G n) n)=0 := by
    rw [term_coeff, delta, X_pow_dvd_iff.mp (delta_order (hG n h1)) j (by omega), mul_zero]
  have cut : (∑ n ∈ Icc 1 m, coeff j (term (G n) n)) =
      ∑ n ∈ Icc 1 j, coeff j (term (G n) n) := by
    symm
    apply sum_subset (Finset.Icc_subset_Icc le_rfl hj)
    intro n hn hnot
    have h1 := (mem_Icc.mp hn).1
    exact htail n h1 (by by_contra! h; exact hnot (mem_Icc.mpr ⟨h1,h⟩))
  have hx : (∑ n ∈ Icc 1 j, (1/(n:ℚ))*coeff j (X^n : Series)) = coeff j baseLog := by
    by_cases h : j=0
    · subst j; simp [baseLog]
    · simp [coeff_X_pow, mul_ite, baseLog, h, show 1 ≤ j by omega]
  rw [logA, coeff_mk, partialLog, map_add, map_sum, cut]
  simp only [term_coeff, delta, map_sub, mul_sub, sum_sub_distrib]
  rw [hx]
  calc
    _ = ∑ n ∈ Icc 1 j, (1/(n:ℚ))*coeff j (G n^n) := by
      apply sum_congr rfl
      intro n _
      ring
    _ = _ := by ring

theorem all_terms (G : ℕ → Series) (hG : ∀ n : ℕ, 1 ≤ n → G n=X+X*G n^n)
    (m : ℕ) : ∃ z : ℤ, a G m=z := by
  have hj (n) (hn : n ∈ Icc 1 m) := (mem_Icc.mp hn).1
  have h := partial_facts G hG (Icc 1 m) hj
  have h0 : constantCoeff (logA G)=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, logA, coeff_mk]
    simp
  have he := econgr h0 h.1 m (log_agree G hG m)
  obtain ⟨z,hz⟩ := h.2 m
  refine ⟨z, ?_⟩
  unfold a A
  change ((m/2).factorial:ℚ)*coeff m (E (logA G)) = (z:ℚ)
  rw [he]
  exact hz.symm

end A194558Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a194558.main := A194558Proof.all_terms
