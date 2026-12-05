import OMAStatements.S_oeis_a120890

open OMA.S_oeis_a120890
open Finset Filter

private theorem many_odd_primes (C : ℝ) :
    ∃ P : Finset Nat.Primes, (∀ p ∈ P, 3 ≤ p.val) ∧ C < ∑ p ∈ P, (1 : ℝ) / p.val := by
  classical
  have h : ∃ P : Finset Nat.Primes, C + 1 < ∑ p ∈ P, (1 : ℝ) / p.val := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le
      (fun p => by positivity) h)
  obtain ⟨P, hP⟩ := h
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  refine ⟨P.erase two, ?_, ?_⟩
  · intro p hp
    obtain ⟨hn, _⟩ := mem_erase.mp hp
    have h2 := p.prop.two_le
    have hne : p.val ≠ 2 := fun he => hn (Subtype.ext he)
    omega
  · by_cases ht : two ∈ P
    · have he := sum_erase_add P (fun p : Nat.Primes => (1 : ℝ) / p.val) ht
      change (∑ p ∈ P.erase two, (1 : ℝ)/p.val) + 1/2 = _ at he
      linarith
    · simpa [erase_eq_of_notMem ht] using lt_trans (by linarith : C < C+1) hP

private def radix (p : Nat.Primes) : ℕ := 2*p.val*p.val

private def options (X : ℕ) (p : Nat.Primes) : Finset (ℕ × ℕ) :=
  (range (X / radix p - 1)).product (range ((p.val - 1)/2))

private theorem lower_card (P : Finset Nat.Primes) (X : ℕ)
    (hp : ∀ p ∈ P, 3 ≤ p.val)
    (hdiv : ∀ p ∈ P, radix p ∣ X) :
    (∑ p ∈ P, (X / radix p - 1) * ((p.val-1)/2)) ≤ (legsThrough true X).card := by
  classical
  let f (a : Σ _ : Nat.Primes, ℕ × ℕ) : ℕ × ℕ :=
    (a.1.val, (2*a.1.val)*(a.2.1+1)+ (2*a.2.2+1))
  have hle : (P.sigma (options X)).card ≤ (legsThrough true X).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨p, t, i⟩ hi
      obtain ⟨hP, ht, hi⟩ := mem_sigma.mp hi |>.imp_right fun h => mem_product.mp h
      simp only [mem_range] at ht hi
      have hprime := hp p hP
      have hrem : 0 < 2*i+1 ∧ 2*i+1 < p.val := by omega
      have hX : radix p * (X / radix p) = X := Nat.mul_div_cancel' (hdiv p hP)
      have hb : 2*p.val*(t+1) + (2*i+1) ≤ 2*p.val*(X / radix p) := by
        have hh := Nat.mul_le_mul_left (2*p.val)
          (show t+1+1 ≤ X / radix p by omega)
        rw [Nat.mul_add] at hh
        omega
      have hmul := Nat.mul_le_mul_left p.val hb
      have he : p.val * (2*p.val*(X / radix p)) = X := by
        calc
          _ = radix p * (X / radix p) := by unfold radix; ring
          _ = X := hX
      rw [he] at hmul
      have hcop : Nat.Coprime p.val (2*p.val*(t+1)+(2*i+1)) := by
        rw [p.prop.coprime_iff_not_dvd]
        have hd : p.val ∣ 2*p.val*(t+1) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        intro h
        have h' := (Nat.dvd_add_iff_right hd).mpr h
        exact (not_le_of_gt hrem.2) (Nat.le_of_dvd hrem.1 h')
      change f ⟨p, t, i⟩ ∈ legsThrough true X
      have hpos : 0 < p.val * (t+1) := by positivity
      have hsmall : p.val < 2*p.val*(t+1)+(2*i+1) := by nlinarith
      have hpX : p.val ≤ X := by nlinarith
      have heX : 2*p.val*(t+1)+(2*i+1) ≤ X := by nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩
      · exact ⟨mem_range.mpr (by dsimp [f]; omega), mem_range.mpr (by dsimp [f]; omega)⟩
      · dsimp [f, leg]
        refine ⟨by omega, hsmall, p.prop.eq_two_or_odd.resolve_left (by omega), ?_, hcop, hmul⟩
        rw [show 2*p.val*(t+1) = 2*(p.val*(t+1)) by ring]
        omega
    · rintro ⟨p, t, i⟩ ha ⟨q, u, j⟩ hb he
      have hpq : p = q := Subtype.ext (congrArg Prod.fst he)
      subst q
      have e : 2*p.val*(t+1)+(2*i+1) = 2*p.val*(u+1)+(2*j+1) := congrArg Prod.snd he
      have ri := (mem_range.mp (mem_product.mp (mem_sigma.mp ha).2).2)
      have rj := (mem_range.mp (mem_product.mp (mem_sigma.mp hb).2).2)
      change i < (p.val-1)/2 at ri
      change j < (p.val-1)/2 at rj
      have hpi : 2*i+1 < 2*p.val := by omega
      have hpj : 2*j+1 < 2*p.val := by omega
      have hrem := congrArg (fun z => z % (2*p.val)) e
      rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt hpi, Nat.mod_eq_of_lt hpj] at hrem
      have hij : i = j := by omega
      subst j
      have hpos : 0 < 2*p.val := Nat.mul_pos (by decide) p.prop.pos
      have htu : t = u := by
        have hn := Nat.eq_of_mul_eq_mul_left hpos (Nat.add_right_cancel e)
        omega
      subst u
      rfl
  simpa [options, card_sigma, card_product] using hle

private theorem term_bound {p : Nat.Primes} {X : ℕ} (hp : 3 ≤ p.val)
    (hdiv : radix p ∣ X) (hquot : 2 ≤ X / radix p) :
    (X : ℝ)/12 * (1/(p.val : ℝ)) ≤
      (((X/radix p-1)*((p.val-1)/2) : ℕ) : ℝ) := by
  have hpar := p.prop.eq_two_or_odd.resolve_left (by omega)
  have hw : p.val ≤ 3*((p.val-1)/2) := by omega
  have hK : X/radix p ≤ 2*(X/radix p-1) := by omega
  have hq := Nat.mul_div_cancel' hdiv
  have hq' : 2*(p.val : ℝ)*(p.val : ℝ)*((X/radix p : ℕ) : ℝ) = (X : ℝ) := by
    unfold radix at hq
    exact_mod_cast hq
  have hw' : (p.val : ℝ)/3 ≤ (((p.val-1)/2 : ℕ) : ℝ) := by
    have hc : (p.val : ℝ) ≤ 3*(((p.val-1)/2 : ℕ) : ℝ) := by exact_mod_cast hw
    linarith
  have hK' : ((X/radix p : ℕ) : ℝ)/2 ≤ ((X/radix p-1 : ℕ) : ℝ) := by
    have hc : ((X/radix p : ℕ) : ℝ) ≤ 2*((X/radix p-1 : ℕ) : ℝ) := by exact_mod_cast hK
    linarith
  push_cast
  calc
    _ = (((X/radix p : ℕ) : ℝ)/2) * ((p.val : ℝ)/3) := by
      rw [← hq']
      have hn : (p.val : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ _ := mul_le_mul hK' hw' (by positivity) (by positivity)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a120890.main) := by
  rintro ⟨h, _⟩
  have hπ := Real.pi_pos
  have he : (1/(2*Real.pi) : ℝ) < 1/Real.pi := by
    apply one_div_lt_one_div_of_lt hπ
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h).1 _ he)
  let C : ℝ := 2*Real.pi+1
  obtain ⟨P, hp, hP⟩ := many_odd_primes (12*C)
  let Q := ∏ p ∈ P, radix p
  let X := 2*(N+1)*Q
  have hQ : 0 < Q := prod_pos (fun p _ => by unfold radix; exact Nat.mul_pos (Nat.mul_pos (by decide) p.prop.pos) p.prop.pos)
  have hX : N < X := by dsimp [X]; nlinarith
  have hXr : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hdvd (p : Nat.Primes) (h : p ∈ P) : radix p ∣ Q := dvd_prod_of_mem _ h
  have hdiv (p : Nat.Primes) (h : p ∈ P) : radix p ∣ X :=
    dvd_mul_of_dvd_right (hdvd p h) _
  have hquot (p : Nat.Primes) (h : p ∈ P) : 2 ≤ X/radix p := by
    rw [Nat.le_div_iff_mul_le (show 0 < radix p by unfold radix; exact Nat.mul_pos (Nat.mul_pos (by decide) p.prop.pos) p.prop.pos)]
    have hb : radix p ≤ Q := Nat.le_of_dvd hQ (hdvd p h)
    dsimp [X]
    nlinarith
  let Y := (legsThrough true X).card
  have hy : C*(X : ℝ) < Y := by
    calc
      _ = (X : ℝ)/12 * (12*C) := by ring
      _ < (X : ℝ)/12 * (∑ p ∈ P, (1 : ℝ)/p.val) := mul_lt_mul_of_pos_left hP (by positivity)
      _ = ∑ p ∈ P, (X : ℝ)/12 * (1/p.val) := mul_sum ..
      _ ≤ ∑ p ∈ P, (((X/radix p-1)*((p.val-1)/2) : ℕ) : ℝ) :=
        sum_le_sum fun p hm => term_bound (hp p hm) (hdiv p hm) (hquot p hm)
      _ ≤ _ := by exact_mod_cast lower_card P X hp hdiv
  have hYX : X < Y := by
    have hc : 1 < C := by dsimp [C]; linarith
    have hh : (X : ℝ) < C*X := by nlinarith
    exact_mod_cast hh.trans hy
  have ht := hN Y (by omega)
  have hnth : nthLeg true Y ≤ X := Nat.sInf_le (by rfl : Y ≤ (legsThrough true X).card)
  have ht' := (lt_div_iff₀ (show 0 < (Y : ℝ) by exact_mod_cast (show 0 < Y by omega))).mp ht
  have hb : (Y : ℝ) < (2*Real.pi)*(nthLeg true Y : ℝ) := by
    have h2π : 0 < 2*Real.pi := by positivity
    have hb' : (Y : ℝ)/(2*Real.pi) < (nthLeg true Y : ℝ) := by
      simpa only [one_div, div_eq_mul_inv, mul_inv_rev, one_mul, mul_assoc, mul_left_comm, mul_comm] using ht'
    simpa only [mul_comm] using (div_lt_iff₀ h2π).mp hb'
  have hnth' : (nthLeg true Y : ℝ) ≤ X := by exact_mod_cast hnth
  have hab := mul_le_mul_of_nonneg_left hnth' (by positivity : 0 ≤ 2*Real.pi)
  dsimp [C] at hy
  nlinarith
