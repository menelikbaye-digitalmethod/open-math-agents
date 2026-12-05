import OMAStatements.S_oeis_a351112

/-! The balanced divisors have summable reciprocals. Grouping by largest prime
factor gives a geometric bound, and summing over multiples gives the mean. -/

namespace OMA.BalancedDivisors
open Finset Filter OMA.S_oeis_a351112
open scoped Topology

noncomputable def ef (p : ℕ) : ℝ := (1 - (p:ℝ)⁻¹)⁻¹
noncomputable def E (N : ℕ) : ℝ := ∏ p ∈ N.primesBelow, ef p

lemma ef_eq {p : ℕ} (hp : 1 < p) : ef p = (p:ℝ)/(p-1:ℝ) := by
  have : (1:ℝ) < p := by exact_mod_cast hp
  unfold ef
  field_simp
lemma ef_ge {p : ℕ} (hp : p.Prime) : 1 ≤ ef p := by
  have hu : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [ef_eq hp.one_lt, le_div_iff₀ (sub_pos.mpr hu)]
  linarith
lemma E_mono : Monotone E := by
  intro a b hab
  apply prod_le_prod_of_subset_of_one_le
  · exact Nat.primesBelow_mono hab
  · intro i hi; exact (ef_ge (Nat.prime_of_mem_primesBelow hi)).trans' zero_le_one
  · intro i hi _; exact ef_ge (Nat.prime_of_mem_primesBelow hi)
lemma E_step (n : ℕ) : E (n+1) = if n.Prime then ef n * E n else E n := by
  simp only [E,Nat.primesBelow_succ]
  split_ifs <;> simp [Nat.mem_primesBelow]
/-- Bounding the squared odd Euler factors by (2k+1)/(2k-1) gives a telescoping product. -/
lemma E_even (k : ℕ) : E (2*k+4)^2 ≤ 4 * (2*(k:ℝ)+3) := by
  induction k with
  | zero =>
    have hb : Nat.primesBelow 4 = {2,3} := by decide
    norm_num [E, hb, ef]
  | succ k ih =>
    have he : ¬(2*k+4).Prime := by
      rw [show 2*k+4=2*(k+2) by omega]
      exact Nat.not_prime_mul (by decide) (by omega)
    have hf : E (2*k+4+1) = E (2*k+4) := by rw [E_step,if_neg he]
    rw [show 2*(k+1)+4=2*k+4+1+1 by omega, E_step,hf]
    split_ifs with hp
    · rw [mul_pow,ef_eq hp.one_lt]
      push_cast
      have hh : 0 < 2*(k:ℝ)+4 := by positivity
      have hu := mul_le_mul_of_nonneg_left ih (sq_nonneg ((2*(k:ℝ)+5)/(2*k+5-1)))
      refine hu.trans ?_
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by apply sq_pos_of_pos; linarith : 0 < (2*(k:ℝ)+5-1)^2)]
      nlinarith [sq_nonneg (k:ℝ)]
    · push_cast
      linarith
lemma smooth_harmonic (N : ℕ) :
    HasSum (fun m : N.smoothNumbers => ((m.val:ℝ))⁻¹) (E N) := by
  let f := fun n : ℕ => (n:ℝ)⁻¹
  have geo {p : ℕ} (hp : p.Prime) : HasSum (fun n : ℕ => f (p^n)) (ef p) := by
    have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    simpa [f,ef,inv_pow] using hasSum_geometric_of_lt_one (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹) (inv_lt_one_of_one_lt₀ hp')
  have h := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=f) (by simp [f]) (by intros; simp [f, mul_comm]) (by
      intro p hp
      simpa [f, Real.norm_eq_abs] using (geo hp).summable) N
  have hE : E N = ∏ p ∈ N.primesBelow, ∑' n : ℕ, f (p^n) :=
    prod_congr rfl fun p hp => (geo (Nat.prime_of_mem_primesBelow hp)).tsum_eq.symm
  rw [hE]
  exact h.2

lemma E_block {y : ℕ} (hy : 0 < y) : E (4*y)^2 ≤ 16 * y := by
  have hn : 2*(2*y-2)+4=4*y := by omega
  have e := E_even (2*y-2)
  rw [hn,Nat.cast_sub (by omega)] at e
  push_cast at e
  linarith
lemma finite_mass {N : ℕ} (s : Finset ℕ) (hs : ∀ d ∈ s, d ∈ N.smoothNumbers) :
    ∑ d ∈ s, (d:ℝ)⁻¹ ≤ E N := by
  classical
  let h := smooth_harmonic N
  rw [← h.tsum_eq, ← s.sum_subtype_of_mem (fun d : ℕ => (d:ℝ)⁻¹) hs]
  exact h.summable.sum_le_tsum _ (fun _ _ => by positivity)
noncomputable def rho (m : ℕ) : ℝ := (ArithmeticFunction.sigma 1 m : ℝ)/m.totient
lemma rho_pos {m : ℕ} (hm : 0 < m) : 0 < rho m := by
  have ht := Nat.totient_pos.mpr hm
  have hs := (ArithmeticFunction.sigma_pos_iff (k:=1)).mpr hm
  unfold rho
  positivity
/-- Both sigma(m)/m and m/phi(m) are bounded by the same finite Euler product. -/
lemma rho_le {m N : ℕ} (hs : m ∈ N.smoothNumbers) : rho m ≤ E N ^ 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero hs.1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hdiv (d : ℕ) (hd : d ∈ m.divisors) : d ∈ N.smoothNumbers :=
    Nat.mem_smoothNumbers_of_dvd hs (Nat.mem_divisors.mp hd).1
  have hσ : (ArithmeticFunction.sigma 1 m : ℝ) / m ≤ E N := by
    rw [ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, Finset.sum_div]
    refine (le_of_eq (sum_congr rfl fun d hd => ?_)).trans (finite_mass _ hdiv)
    have hd' : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    simp only [pow_one, Nat.cast_div (Nat.mem_divisors.mp hd).1 (by positivity : (d:ℝ) ≠ 0)]
    field_simp
  have hφ : (m:ℝ) / m.totient ≤ E N := by
    have he : (m.totient:ℝ) = m * ∏ p ∈ m.primeFactors, (1 - (p:ℝ)⁻¹) := by
      simpa using congrArg (fun z : ℚ => (z:ℝ)) (Nat.totient_eq_mul_prod_factors m)
    rw [he,div_mul_eq_div_div,div_self hm'.ne',one_div, ← Finset.prod_inv_distrib]
    apply prod_le_prod_of_subset_of_one_le (f:=ef) (Nat.primeFactors_subset_of_mem_smoothNumbers hs)
    · intro p hp; exact zero_le_one.trans (ef_ge (Nat.prime_of_mem_primeFactors hp))
    · intro p hp _; exact ef_ge (Nat.prime_of_mem_primesBelow hp)
  unfold rho
  rw [sq]
  calc
    _ = ((ArithmeticFunction.sigma 1 m : ℝ) / m) * ((m:ℝ)/m.totient) := by field_simp
    _ ≤ _ := mul_le_mul hσ hφ (by positivity) ((by positivity : (0:ℝ) ≤ (m:ℝ)/m.totient).trans hφ)

noncomputable def score (m p : ℕ) : ℝ := rho m + 2*rho m / ((p:ℝ)-1)
lemma score_int {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p) (hb : Balanced (m*p)) :
    ∃ k : ℕ, score m p = k := by
  obtain ⟨k,hk⟩ := hb.2
  refine ⟨k,?_⟩
  have hm : 0 < m := Nat.pos_of_mul_pos_right hb.1
  have ht : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hpr : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hsig : ArithmeticFunction.sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ, add_comm] using ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hp
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, hsig,
      Nat.totient_mul hc,Nat.totient_prime hp] at hk
  have he : (ArithmeticFunction.sigma 1 m : ℝ) * (p+1:ℝ) = m.totient * ((p:ℝ)-1) * k := by
    simpa [Nat.cast_sub hp.one_le] using congrArg (fun n : ℕ => (n:ℝ)) hk
  unfold score rho
  field_simp [ht.ne',(sub_pos.mpr hpr).ne']
  linear_combination he
/-- For fixed m the balanced prime extensions yield distinct integer scores in an interval of length 64. -/
lemma prime_choices {m y : ℕ} (hy : 0 < y) (hm : m ∈ (4*y).smoothNumbers)
    (s : Finset ℕ) (hs : ∀ p ∈ s, y ≤ p ∧ p.Prime ∧ m.Coprime p ∧ Balanced (m*p)) :
    s.card ≤ 64 := by
  have hR := (rho_le hm).trans (E_block hy)
  have hpos := rho_pos (Nat.pos_of_ne_zero hm.1)
  have step (p : ℕ) (hp : p ∈ s) : (⌊score m p⌋₊ : ℝ) = score m p := by
    obtain ⟨v,hv⟩ := score_int (hs p hp).2.1 (hs p hp).2.2.1 (hs p hp).2.2.2
    rw [hv,Nat.floor_natCast]
  have hcard : s.card ≤ (Ioc ⌊rho m⌋₊ (⌊rho m⌋₊+64)).card := by
    apply card_le_card_of_injOn (fun p => ⌊score m p⌋₊)
    · intro p hp
      have hu : (y:ℝ) ≤ p := by exact_mod_cast (hs p hp).1
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).2.1.two_le
      have hden : (0:ℝ) < p-1 := by linarith
      have hplus : 0 < 2*rho m/((p:ℝ)-1) := by positivity
      have hmax : 2*rho m/((p:ℝ)-1) ≤ 64 := by
        rw [div_le_iff₀ hden]; linarith
      rw [mem_coe, mem_Ioc]
      constructor
      · exact Nat.cast_lt.mp ((Nat.floor_le hpos.le).trans_lt (by rw [step p hp,score]; linarith))
      · have hlu := Nat.lt_floor_add_one (rho m)
        have hlt : (⌊score m p⌋₊ : ℝ) < (⌊rho m⌋₊:ℝ) + 65 := by rw [step p hp, score]; linarith
        exact Nat.le_of_lt_succ (by exact_mod_cast hlt : ⌊score m p⌋₊ < ⌊rho m⌋₊ + 64 + 1)
    · intro p hp q hq eq
      have hreal := congrArg (fun v : ℕ => (v:ℝ)) eq
      change (⌊score m p⌋₊:ℝ) = (⌊score m q⌋₊:ℝ) at hreal
      rw [step p hp,step q hq,score,score,add_right_inj] at hreal
      have hp' : (1:ℝ) < p := by exact_mod_cast (hs p hp).2.1.one_lt
      have hq' : (1:ℝ) < q := by exact_mod_cast (hs q hq).2.1.one_lt
      rw [div_eq_div_iff (by linarith) (by linarith)] at hreal
      have hden := mul_left_cancel₀ (by positivity : 2*rho m ≠ 0) hreal
      exact_mod_cast (by linarith : (p:ℝ)=q)
  simpa using hcard

lemma cover_mass (s M : Finset ℕ) (P : ℕ → Finset ℕ) (g : ℕ → ℕ → ℕ)
    (h : ∀ n ∈ s, ∃ m ∈ M, ∃ p ∈ P m, g m p = n) :
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ ∑ m ∈ M, ∑ p ∈ P m, (g m p:ℝ)⁻¹ := by
  classical
  let pairs : Finset (Σ _ : ℕ, ℕ) := M.sigma P
  let f := fun z : Σ _ : ℕ, ℕ => g z.1 z.2
  have hin : s ⊆ pairs.image f := by
    intro n hn
    obtain ⟨m,hm,p,hp,he⟩ := h n hn
    exact mem_image.mpr ⟨⟨m,p⟩,mem_sigma.mpr ⟨hm,hp⟩,he⟩
  calc
    _ ≤ ∑ n ∈ pairs.image f, (n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hin (by intros; positivity)
    _ ≤ ∑ z ∈ pairs, (f z:ℝ)⁻¹ := sum_image_le_of_nonneg (by intros; positivity)
    _ = _ := Finset.sum_sigma _ _ _

/-- In one block, charge n to m after removing either p or p², according to the valuation of p. -/
lemma block_mass (s : Finset ℕ) (y : ℕ) (hy : 0 < y) (P : ℕ → ℕ)
    (hs : ∀ n ∈ s, Balanced n ∧ n ∈ (4*y).smoothNumbers ∧
      y ≤ P n ∧ P n < 4*y ∧ (P n).Prime ∧ P n ∣ n) :
    ∑ n ∈ s, (n:ℝ)⁻¹ ≤ 68 * E (4*y) / y := by
  classical
  let M := (range (s.sup id + 1)).filter (fun m => m ∈ (4*y).smoothNumbers)
  let primes := fun m => (Ico y (4*y)).filter (fun p => p.Prime ∧ m.Coprime p ∧ Balanced (m*p))
  let hasSquare := fun n => P n ^ 2 ∣ n
  have inM {n m : ℕ} (hn : n ∈ s) (hd : m ∣ n) : m ∈ M := by
    have hb := (hs n hn).1.1
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hb hd).trans (le_sup (f:=id) hn))),
      Nat.mem_smoothNumbers_of_dvd (hs n hn).2.1 hd⟩
  have mMass : (∑ m ∈ M, (m:ℝ)⁻¹) ≤ E (4*y) := finite_mass M (fun _ h => (mem_filter.mp h).2)
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have singles : ∑ n ∈ s.filter (fun n => ¬hasSquare n), (n:ℝ)⁻¹ ≤ 64 * E (4*y) / y := by
    have cov := cover_mass (s.filter (fun n => ¬hasSquare n)) M primes (· * ·) (by
      intro n hn
      obtain ⟨hn,hn2⟩ := mem_filter.mp hn
      obtain ⟨hb,_,hyb,hub,hprime,hdiv⟩ := hs n hn
      obtain ⟨m,hm⟩ := hdiv
      have hmn : m ∣ n := by rw [hm]; exact dvd_mul_left _ _
      have hc : m.Coprime (P n) := by
        apply Nat.Coprime.symm
        apply hprime.coprime_iff_not_dvd.mpr
        intro hd; apply hn2
        change (P n)^2 ∣ n
        exact (congrArg (fun a => P n ^ 2 ∣ a) hm).mpr (by rw [sq]; exact Nat.mul_dvd_mul_left _ hd)
      have he : m*P n=n := by simpa [mul_comm] using hm.symm
      exact ⟨m,inM hn hmn,P n,mem_filter.mpr ⟨mem_Ico.mpr ⟨hyb,hub⟩, hprime,hc,(congrArg Balanced he).mpr hb⟩,he⟩)
    refine cov.trans ?_
    calc
      _ ≤ ∑ m ∈ M, (64 / (y:ℝ)) * (m:ℝ)⁻¹ := by
        apply sum_le_sum
        intro m hm
        have hcard := prime_choices hy (mem_filter.mp hm).2 (primes m)
          (fun p hp => ⟨(mem_Ico.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
        calc
          _ ≤ ∑ _p ∈ primes m, (m:ℝ)⁻¹ / y := by
            apply sum_le_sum
            intro p hp
            have hpy : (y:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).1
            rw [Nat.cast_mul,mul_inv,div_eq_mul_inv]
            gcongr
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            have hc : ((primes m).card:ℝ) ≤ 64 := by exact_mod_cast hcard
            calc
              _ ≤ 64 * ((m:ℝ)⁻¹ / y) := by gcongr
              _ = _ := by ring
      _ ≤ _ := by rw [←mul_sum]; calc
                                _ ≤ (64/(y:ℝ))*E (4*y) := by gcongr
                                _ = _ := by ring
  have squares : ∑ n ∈ s.filter hasSquare, (n:ℝ)⁻¹ ≤ 4 * E (4*y) / y := by
    have cov := cover_mass (s.filter hasSquare) M (fun _ => Ico y (4*y)) (fun m p => m*p^2) (by
      intro n hn
      obtain ⟨hn, hn2⟩ := mem_filter.mp hn
      obtain ⟨m,hm⟩ := hn2
      have hmn : m ∣ n := by rw [hm]; exact dvd_mul_left _ _
      exact ⟨m,inM hn hmn,P n,mem_Ico.mpr ⟨(hs n hn).2.2.1,(hs n hn).2.2.2.1⟩,
        by simpa [mul_comm] using hm.symm⟩)
    refine cov.trans ?_
    calc
      _ ≤ ∑ m ∈ M, (4 / (y:ℝ)) * (m:ℝ)⁻¹ := by
        apply sum_le_sum
        intro m hm
        calc
          _ ≤ ∑ _p ∈ Ico y (4*y), (m:ℝ)⁻¹ / (y:ℝ)^2 := by
            apply sum_le_sum
            intro p hp
            have hpy : (y:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
            rw [Nat.cast_mul, Nat.cast_pow,mul_inv,div_eq_mul_inv]
            gcongr
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            have hc : ((Ico y (4*y)).card:ℝ) ≤ 4*(y:ℝ) := by
              exact_mod_cast (by rw [Nat.card_Ico]; omega : (Ico y (4*y)).card ≤ 4*y)
            calc
              _ ≤ (4*(y:ℝ)) * ((m:ℝ)⁻¹ / (y:ℝ)^2) := by gcongr
              _ = _ := by field_simp
      _ ≤ _ := by rw [←mul_sum]; calc
                                _ ≤ (4/(y:ℝ))*E (4*y) := by gcongr
                                _ = _ := by ring
  rw [← s.sum_filter_add_sum_filter_not (p:=hasSquare)]
  exact (add_le_add squares singles).trans_eq (by ring)


/-- Group the reciprocal sum by the power-of-four interval containing the largest prime factor. -/
lemma convergence : Summable recip := by
  classical
  let P := fun n : ℕ => n.primeFactors.sup id
  let b := fun n => Nat.log 4 (P n)
  have Hmem {n : ℕ} (hn : 1 < n) : P n ∈ n.primeFactors := by
    simpa [P] using (sup_mem_of_nonempty (f:=id) (Nat.nonempty_primeFactors.mpr hn))
  have block (s : Finset ℕ) (k : ℕ) (h : ∀ n ∈ s, 1 < n ∧ Balanced n ∧ b n = k) :
      ∑ n ∈ s, (n:ℝ)⁻¹ ≤ 272 * ((1/2:ℝ)^k) := by
    let y := 4^k
    have hy : 0 < y := by dsimp [y]; positivity
    have hh := block_mass s y hy P (by
      intro n hn
      obtain ⟨hn,hb,hk⟩ := h n hn
      have hp := Hmem hn
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hsize : P n < 4*y := by
        simpa [y, ← hk, b, pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<4) (P n)
      have hlow : y ≤ P n := by
        simpa [y, ← hk, b] using Nat.pow_log_le_self 4 hpr.ne_zero
      refine ⟨hb,Nat.mem_smoothNumbers'.mpr ?_,hlow,hsize,hpr,Nat.dvd_of_mem_primeFactors hp⟩
      intro q hq hd
      exact lt_of_le_of_lt (le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)) hsize)
    have hz : (y:ℝ) = ((2:ℝ)^k)^2 := by
      dsimp [y]
      rw [Nat.cast_pow,Nat.cast_ofNat, ←pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have he := E_block hy
    rw [hz] at he
    have hn : 0 ≤ (2:ℝ)^k := by positivity
    have hE : E (4*y) ≤ 4*(2:ℝ)^k := by nlinarith [sq_nonneg (E (4*y) - 4*2^k)]
    calc
      _ ≤ _ := hh
      _ ≤ 68*(4*(2:ℝ)^k)/y := by gcongr
      _ = _ := by rw [hz,div_pow]; field_simp; ring
  have geo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).mul_left 272
  apply summable_of_sum_le (c:=1+272*(1-(1/2:ℝ))⁻¹) (fun n => by unfold recip; split <;> positivity)
  intro t
  let s := t.filter (fun n => 1<n ∧ Balanced n)
  have hsplit : (∑ n ∈ t, recip n) ≤ 1 + ∑ n ∈ s, (n:ℝ)⁻¹ := by
    have hrest : ∀ n ∈ t, ¬(1<n ∧ Balanced n) → recip n ≤ (if n=1 then 1 else 0) := by
      intro n _ hn
      by_cases hb : Balanced n
      · have h1 := hb.1
        have : n = 1 := by by_contra hne; exact hn ⟨by omega,hb⟩
        subst n; simp [recip,if_pos hb]
      · simp [recip,if_neg hb]; split <;> norm_num
    rw [← t.sum_filter_add_sum_filter_not (p:=fun n => 1<n ∧ Balanced n)]
    have h1 : (∑ n ∈ t.filter (fun n => ¬ (1<n ∧ Balanced n)), recip n) ≤ 1 := by
      refine (sum_le_sum (fun n hn => hrest n (mem_filter.mp hn).1 (mem_filter.mp hn).2)).trans ?_
      simp only [sum_ite_eq',mem_filter]; split <;> norm_num
    have hs : (∑ n ∈ s, recip n) = ∑ n ∈ s, (n:ℝ)⁻¹ := by
      apply sum_congr rfl
      intro n hn
      rw [recip,if_pos (mem_filter.mp hn).2.2,one_div]
    change (∑ n ∈ s, recip n) + _ ≤ _
    rw [hs]; linarith
  refine hsplit.trans (add_le_add_right ?_ 1)
  rw [← Finset.sum_fiberwise_of_maps_to (t:=s.image b) (g:=b) (fun n hn => mem_image_of_mem b hn)]
  refine (sum_le_sum (fun k _ => block _ k (fun n hn => ?_))).trans ?_
  · exact ⟨(mem_filter.mp (mem_filter.mp hn).1).2.1,(mem_filter.mp (mem_filter.mp hn).1).2.2,
      (mem_filter.mp hn).2⟩
  · rw [← geo.tsum_eq]
    apply geo.summable.sum_le_tsum
    intros; positivity

noncomputable def weight (m d : ℕ) : ℝ := if Balanced d then ((m/d:ℕ):ℝ) / m else 0

theorem sum_eq (m : ℕ) : (∑ k ∈ Icc 1 m, (a k:ℝ)) / m = ∑' d, weight m d := by
  classical
  rw [tsum_eq_sum (s:=Icc 1 m) (fun d hd => by
    by_cases h : Balanced d
    · have hlt : m < d := by have := h.1; simp only [mem_Icc, not_and] at hd; exact lt_of_not_ge (hd this)
      simp [weight,h,Nat.div_eq_of_lt hlt]
    · simp [weight,h])]
  let f := fun (k d : ℕ) => if Balanced d ∧ d ∣ k then (1:ℝ) else 0
  have inner (k : ℕ) (hk : k ∈ Icc 1 m) : (a k:ℝ) = ∑ d ∈ Icc 1 m, f k d := by
    have hpos := (mem_Icc.mp hk).1
    have hsets : k.divisors.filter Balanced = (Icc 1 m).filter (fun d => Balanced d ∧ d ∣ k) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hd,_⟩,hb⟩
        exact ⟨⟨hb.1,(Nat.le_of_dvd hpos hd).trans (mem_Icc.mp hk).2⟩,hb,hd⟩
      · rintro ⟨_,hb,hd⟩
        exact ⟨⟨hd,by omega⟩,hb⟩
    simp [a, hsets, f, ← Finset.sum_filter]
  rw [sum_congr rfl inner, sum_comm, sum_div]
  apply sum_congr rfl
  intro d hd
  by_cases h : Balanced d
  · have hsets : Icc 1 m = Ioc 0 m := by ext; simp; omega
    simp only [f, and_iff_right h, weight, if_pos h, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      hsets, Nat.Ioc_filter_dvd_card_eq_div]
  · simp [f,h,weight]

theorem mean (h : Summable recip) :
    Tendsto (fun m : ℕ => (∑ k ∈ Icc 1 m, (a k:ℝ)) / m) atTop (𝓝 (∑' d, recip d)) := by
  simp_rw [sum_eq]
  apply tendsto_tsum_of_dominated_convergence h
  · intro d
    by_cases hd : Balanced d
    · have conv := (tendsto_nat_floor_mul_div_atTop (show (0:ℝ) ≤ 1 / d by positivity)).comp
          (tendsto_natCast_atTop_atTop (R:=ℝ))
      simpa only [Function.comp_def, weight, recip, if_pos hd, one_div, inv_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast] using conv
    · simpa [weight,recip,hd] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  · filter_upwards [eventually_ge_atTop 1] with m hm d
    by_cases hd : Balanced d
    · have hp : (0:ℝ) < d := by exact_mod_cast hd.1
      have hmp : (0:ℝ) < m := by exact_mod_cast hm
      simp only [weight, recip, if_pos hd, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m/d:ℕ)/ (m:ℝ))]
      rw [div_le_div_iff₀ hmp hp]
      simpa using (show ((m / d:ℕ):ℝ) * d ≤ m by exact_mod_cast Nat.div_mul_le_self m d)
    · simp [weight, recip, hd]

end OMA.BalancedDivisors

theorem OMA.solution : type_of% @OMA.S_oeis_a351112.main :=
  ⟨OMA.BalancedDivisors.convergence, OMA.BalancedDivisors.mean OMA.BalancedDivisors.convergence⟩
