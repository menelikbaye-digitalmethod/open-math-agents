import FormalConjectures.ErdosProblems.«321»

/-! Streamlined proof of the Bleicher–Erdős upper bound for Erdős Problem 321. -/

open Filter Real Finset Erdos321

namespace Erdos321Upper

private def Valid (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧ Set.InjOn (fun S : Finset ℕ => ∑ n ∈ S, (1 : ℚ) / n) A.powerset

private lemma R_eq_sSup (N : ℕ) : R N = sSup {n | ∃ A, Valid N A ∧ #A = n} := by
  unfold R; congr 1; ext n
  exact ⟨fun ⟨A, h1, h2, h3⟩ => ⟨A, ⟨h1, h2⟩, h3⟩, fun ⟨A, ⟨h1, h2⟩, h3⟩ => ⟨A, h1, h2, h3⟩⟩

private lemma bdd_valid (N : ℕ) : BddAbove {n | ∃ A, Valid N A ∧ #A = n} :=
  ⟨N, fun _ ⟨_, ⟨h1, _⟩, h⟩ => h ▸ (by simpa using card_le_card h1)⟩

private lemma exists_valid (N : ℕ) : ∃ A, Valid N A ∧ #A = R N := by
  rw [R_eq_sSup]
  exact Nat.sSup_mem (⟨0, ∅, ⟨by simp, by simp [Set.InjOn]⟩, by simp⟩ : {n | ∃ A, Valid N A ∧ #A = n}.Nonempty)
    (bdd_valid N)

private lemma R_le (N : ℕ) : R N ≤ N := by
  obtain ⟨A, ⟨h1, _⟩, h⟩ := exists_valid N
  exact h ▸ (by simpa using card_le_card h1)

private lemma card_filter_dvd_le {N p : ℕ} (hp : 0 < p) {A : Finset ℕ} (hA : Valid N A) :
    #(A.filter (p ∣ ·)) ≤ R (N / p) := by
  have hcard : #((A.filter (p ∣ ·)).image (· / p)) = #(A.filter (p ∣ ·)) :=
    card_image_of_injOn fun a ha b hb hab => by
      rw [← Nat.mul_div_cancel' (mem_filter.mp ha).2, ← Nat.mul_div_cancel' (mem_filter.mp hb).2, hab]
  rw [← hcard, R_eq_sSup]
  refine le_csSup (bdd_valid (N / p)) ⟨_, ⟨?_, ?_⟩, rfl⟩
  · intro n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    obtain ⟨haA, hpa⟩ := mem_filter.mp ha
    have ha1 := mem_Icc.mp (hA.1 haA)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp, Nat.div_le_div_right ha1.2⟩
  · intro S hS S' hS' h
    have hinj : Function.Injective (· * p) := fun _ _ hab => Nat.eq_of_mul_eq_mul_right hp hab
    have hsub : ∀ T ⊆ (A.filter (p ∣ ·)).image (· / p), T.image (· * p) ⊆ A := fun T hT a ha => by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (hT hn)
      obtain ⟨hbA, hpb⟩ := mem_filter.mp hb
      simpa [Nat.div_mul_cancel hpb] using hbA
    have hsum (T : Finset ℕ) : ∑ a ∈ T.image (· * p), (1 : ℚ) / a = (1 / (p : ℚ)) * ∑ n ∈ T, (1 : ℚ) / n := by
      rw [sum_image (fun _ _ _ _ hab => hinj hab), mul_sum]
      exact sum_congr rfl fun n _ => by push_cast; ring
    have himg : S.image (· * p) = S'.image (· * p) := hA.2
      (mem_coe.mpr (mem_powerset.mpr (hsub S (mem_powerset.mp (mem_coe.mp hS)))))
      (mem_coe.mpr (mem_powerset.mpr (hsub S' (mem_powerset.mp (mem_coe.mp hS')))))
      (by show ∑ a ∈ S.image (· * p), (1 : ℚ) / a = ∑ a ∈ S'.image (· * p), (1 : ℚ) / a
          rw [hsum, hsum]; exact congrArg _ h)
    exact image_injective hinj himg

private lemma core {N : ℕ} (y : ℕ) (hN : 1 ≤ N) :
    (R N : ℝ) * log 2 ≤ log 2 + (Nat.sqrt N + 1) * log N + y * log 4 +
      ∑ p ∈ (Ioc y N).filter Nat.Prime, (R (N / p) : ℝ) * log 2 := by
  classical
  obtain ⟨A, hA, hcard⟩ := exists_valid N
  let A0 := A.filter fun a => ∀ p, p.Prime → p ∣ a → p ≤ y
  have hsub : A ⊆ A0 ∪ ((Ioc y N).filter Nat.Prime).biUnion fun p => A.filter (p ∣ ·) := fun a ha => by
    by_cases h : ∀ p, p.Prime → p ∣ a → p ≤ y
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, h⟩)
    · push Not at h; obtain ⟨p, hp, hpa, hpy⟩ := h
      have ha1 := mem_Icc.mp (hA.1 ha)
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hpy, (Nat.le_of_dvd (by omega) hpa).trans ha1.2⟩, hp⟩, mem_filter.mpr ⟨ha, hpa⟩⟩)
  have h1 : #A ≤ #A0 + ∑ p ∈ (Ioc y N).filter Nat.Prime, R (N / p) := calc
    #A ≤ _ := card_le_card hsub
    _ ≤ #A0 + #(((Ioc y N).filter Nat.Prime).biUnion fun p => A.filter (p ∣ ·)) := card_union_le _ _
    _ ≤ #A0 + ∑ p ∈ (Ioc y N).filter Nat.Prime, #(A.filter (p ∣ ·)) := Nat.add_le_add_left card_biUnion_le _
    _ ≤ #A0 + ∑ p ∈ (Ioc y N).filter Nat.Prime, R (N / p) :=
        Nat.add_le_add_left (sum_le_sum fun p hp => card_filter_dvd_le (mem_filter.mp hp).2.pos hA) _
  let L := ∏ p ∈ Nat.primesLE y, p ^ p.log N
  have hLpos : 0 < L := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  have hA0v : Valid N A0 := ⟨(filter_subset _ _).trans hA.1,
    hA.2.mono (coe_subset.mpr (powerset_mono.mpr (filter_subset _ _)))⟩
  have h2 : 2 ^ #A0 ≤ N * L + 1 := by
    have hdvd : ∀ a ∈ A0, a ∣ L := fun a ha => by
      obtain ⟨haA, hs⟩ := mem_filter.mp ha; have ha1 := mem_Icc.mp (hA.1 haA)
      have hfac : a = ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : a ≠ 0)]
        rw [Nat.prod_factorization_eq_prod_primeFactors]
      calc a = ∏ p ∈ a.primeFactors, p ^ a.factorization p := hfac
        _ ∣ ∏ p ∈ a.primeFactors, p ^ p.log N := prod_dvd_prod_of_dvd _ _ fun p hp =>
            pow_dvd_pow _ (Nat.le_log_of_pow_le (Nat.prime_of_mem_primeFactors hp).one_lt
              ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p)).trans ha1.2))
        _ ∣ L := prod_dvd_prod_of_subset _ _ _ fun p hp => Nat.mem_primesLE.mpr
            ⟨hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),
             Nat.prime_of_mem_primeFactors hp⟩
    have hkey : ∀ T ∈ A0.powerset, ∑ n ∈ T, (1 : ℚ) / n = ((∑ a ∈ T, L / a : ℕ) : ℚ) / L := fun T hT => by
      rw [Nat.cast_sum, sum_div]
      refine sum_congr rfl fun a ha => ?_
      have haA := mem_powerset.mp hT ha; have ha1 := (mem_Icc.mp (hA0v.1 haA)).1
      have ha0 : (a : ℚ) ≠ 0 := by positivity
      have hL0 : (L : ℚ) ≠ 0 := by positivity
      rw [Nat.cast_div (hdvd a haA) ha0]; field_simp
    have hinj : Set.InjOn (fun S : Finset ℕ => ∑ a ∈ S, L / a) A0.powerset := fun S hS S' hS' h =>
      hA0v.2 hS hS' (by show ∑ n ∈ S, (1 : ℚ) / n = ∑ n ∈ S', (1 : ℚ) / n
                        rw [hkey S (mem_coe.mp hS), hkey S' (mem_coe.mp hS')]; exact congrArg (fun k : ℕ => (k : ℚ) / L) h)
    have hmaps : ∀ S ∈ A0.powerset, (∑ a ∈ S, L / a) ∈ range (N * L + 1) := fun S hS =>
      mem_range.mpr <| Nat.lt_succ_of_le <| calc
        ∑ a ∈ S, L / a ≤ ∑ _a ∈ S, L := sum_le_sum fun _ _ => Nat.div_le_self _ _
        _ = #S * L := by simp
        _ ≤ N * L := Nat.mul_le_mul_right L ((card_le_card (mem_powerset.mp hS)).trans (by simpa using card_le_card hA0v.1))
    simpa [card_powerset] using card_le_card_of_injOn _ hmaps hinj
  have hLle : L ≤ N ^ Nat.sqrt N * 4 ^ y := calc
    L ≤ ∏ p ∈ Nat.primesLE y, (if p ≤ Nat.sqrt N then N else 1) * p := prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => by
        have hpp := Nat.prime_of_mem_primesLE hp
        split_ifs with h
        · exact (Nat.pow_log_le_self p (by omega)).trans (Nat.le_mul_of_pos_right N hpp.pos)
        · have : p.log N < 2 := Nat.log_lt_of_lt_pow (by omega) (Nat.sqrt_lt'.mp (by omega))
          calc p ^ p.log N ≤ p ^ 1 := Nat.pow_le_pow_right hpp.pos (by omega)
            _ = 1 * p := by ring
    _ = (∏ p ∈ Nat.primesLE y, if p ≤ Nat.sqrt N then N else 1) * ∏ p ∈ Nat.primesLE y, p := prod_mul_distrib
    _ ≤ N ^ Nat.sqrt N * 4 ^ y := Nat.mul_le_mul (by
        rw [prod_ite, prod_const_one, mul_one, prod_const]
        refine Nat.pow_le_pow_right hN ((card_le_card fun p hp => mem_Icc.mpr
          ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le, (mem_filter.mp hp).2⟩).trans_eq (by simp)))
        (primorial_le_four_pow y)
  have h3 : 2 ^ #A0 ≤ 2 * (N ^ (Nat.sqrt N + 1) * 4 ^ y) := by
    have hpos : 1 ≤ N ^ (Nat.sqrt N + 1) * 4 ^ y := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 2 ^ #A0 ≤ N * L + 1 := h2
      _ ≤ N * (N ^ Nat.sqrt N * 4 ^ y) + 1 := by gcongr
      _ = N ^ (Nat.sqrt N + 1) * 4 ^ y + 1 := by ring
      _ ≤ 2 * (N ^ (Nat.sqrt N + 1) * 4 ^ y) := by omega
  have h4 : (#A0 : ℝ) * log 2 ≤ log 2 + (Nat.sqrt N + 1) * log N + y * log 4 := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h3' : (2 : ℝ) ^ #A0 ≤ 2 * ((N : ℝ) ^ (Nat.sqrt N + 1) * 4 ^ y) := by exact_mod_cast h3
    have := Real.log_le_log (by positivity) h3'
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  have h1' : (R N : ℝ) ≤ #A0 + ∑ p ∈ (Ioc y N).filter Nat.Prime, (R (N / p) : ℝ) := by
    rw [← hcard]; exact_mod_cast h1
  have hlog2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
  calc (R N : ℝ) * log 2 ≤ (#A0 + ∑ p ∈ (Ioc y N).filter Nat.Prime, (R (N / p) : ℝ)) * log 2 := by gcongr
    _ = #A0 * log 2 + ∑ p ∈ (Ioc y N).filter Nat.Prime, (R (N / p) : ℝ) * log 2 := by rw [add_mul, sum_mul]
    _ ≤ _ := by linarith

private lemma log_factorial_ge (n : ℕ) : (n : ℝ) * log n - n ≤ log (n.factorial) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.factorial_succ]; push_cast; rw [Real.log_mul (by positivity) (by positivity)]
    have h1 : log ((n : ℝ) + 1) - log n ≤ 1 / n := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
      linarith
    have h3 : (n : ℝ) * (log ((n : ℝ) + 1) - log n) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1 hn'.le).trans_eq (by field_simp)
    nlinarith [ih]

private lemma lemmaC {N z : ℕ} (hz : 1 ≤ z) :
    ∑ p ∈ (Ioc z N).filter Nat.Prime, ((N / p : ℕ) : ℝ) * log p ≤
      N * log N - N * log z + N + z := by
  classical
  let q := N / z; let r := N % z; let P := ∏ p ∈ (Ioc z N).filter Nat.Prime, p ^ (N / p)
  have hrz : r < z := Nat.mod_lt N hz
  have hN : q * z + r = N := Nat.div_add_mod' N z
  have hPdvd : P ∣ N.factorial := by
    suffices ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → ∏ p ∈ s, p ^ (N / p) ∣ N.factorial from
      this _ fun _ hp => (mem_filter.mp hp).2
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a t hat ih =>
      intro hs; rw [prod_insert hat]; have ha := hs a (mem_insert_self a t)
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.prod_right fun b hb =>
        (Nat.Coprime.pow _ _ ((Nat.coprime_primes ha (hs b (mem_insert_of_mem hb))).mpr (fun h => hat (h ▸ hb))))) ?_
        (ih fun p hp => hs p (mem_insert_of_mem hp))
      rw [ha.pow_dvd_factorial_iff (Nat.lt_succ_self _)]
      rcases lt_or_ge N a with h | h
      · simp [Nat.div_eq_of_lt h]
      · exact (by rw [pow_one] : N / a = N / a ^ 1).trans_le <| single_le_sum (f := fun i => N / a ^ i)
          (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos ha.one_lt h)⟩)
  have hBdvd : z.factorial ^ q * r.factorial ∣ N.factorial := by
    rw [← hN]; clear hN hPdvd P
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * z + r = z + (q * z + r) by ring]
      exact (show z.factorial ^ (q + 1) * r.factorial = z.factorial * (z.factorial ^ q * r.factorial) by ring) ▸
        (Nat.mul_dvd_mul_left _ ih).trans (Nat.factorial_mul_factorial_dvd_factorial_add z (q * z + r))
  have hcop : Nat.Coprime P (z.factorial ^ q * r.factorial) := Nat.Coprime.prod_left fun p hp => by
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp; have hpz := (mem_Ioc.mp hp1).1
    exact (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (hp2.coprime_iff_not_dvd.mpr (by rw [hp2.dvd_factorial]; omega)))
      (hp2.coprime_iff_not_dvd.mpr (by rw [hp2.dvd_factorial]; omega))).pow_left _
  have hle : P * (z.factorial ^ q * r.factorial) ≤ N.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos N) (hcop.mul_dvd_of_dvd_of_dvd hPdvd hBdvd)
  have hPpos : 0 < P := prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (P : ℝ) * ((z.factorial : ℝ) ^ q * (r.factorial : ℝ)))
    (by exact_mod_cast hle : ((P : ℝ) * ((z.factorial : ℝ) ^ q * (r.factorial : ℝ))) ≤ (N.factorial : ℝ))
  have hzf : (0 : ℝ) < z.factorial := by exact_mod_cast Nat.factorial_pos z
  have hrf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hPr : (0 : ℝ) < P := by exact_mod_cast hPpos
  rw [Real.log_mul hPr.ne' (by positivity), Real.log_mul (by positivity) hrf.ne', Real.log_pow] at hlog
  have hlogP : log (P : ℝ) = ∑ p ∈ (Ioc z N).filter Nat.Prime, ((N / p : ℕ) : ℝ) * log p := by
    rw [show (P : ℝ) = ∏ p ∈ (Ioc z N).filter Nat.Prime, (p : ℝ) ^ (N / p) by simp [P],
      Real.log_prod fun p hp => by have := (mem_filter.mp hp).2.pos; positivity]
    exact sum_congr rfl fun p _ => Real.log_pow _ _
  have hNf : log (N.factorial : ℝ) ≤ N * log N := by
    have := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
      (by exact_mod_cast Nat.factorial_le_pow N : (N.factorial : ℝ) ≤ (N : ℝ) ^ N)
    rwa [Real.log_pow] at this
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have hrl : (r : ℝ) * log z - r * log r ≤ z - r := by
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · simp [h0]
    · have hr0 : (0 : ℝ) < r := by exact_mod_cast hpos
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (z : ℝ) / r by positivity)
      rw [Real.log_div hzr.ne' hr0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
      have : (r : ℝ) * ((z : ℝ) / r - 1) = z - r := by field_simp
      linarith
  have hNr : (N : ℝ) = q * z + r := by exact_mod_cast hN.symm
  have hqlog := mul_le_mul_of_nonneg_left (log_factorial_ge z) (Nat.cast_nonneg q)
  have hrlog := log_factorial_ge r
  have e1 : (q : ℝ) * (z * log z - z) = (N - r) * log z - (N - r) := by rw [hNr]; ring
  rw [← hlogP]; linarith

private lemma abel_ineq {ι : Type*} (s : Finset ι) (l : ι → ℕ) (w : ι → ℝ) (h B : ℕ → ℝ) (M : ℕ)
    (hh : Antitone h) (hl : ∀ i ∈ s, 1 ≤ l i)
    (hB : ∀ j ≤ M, ∑ i ∈ s.filter (fun i => l i ≤ j), w i ≤ B j) :
    ∀ m ≤ M, ∑ i ∈ s.filter (fun i => l i ≤ m), w i * h (l i) +
        (B m - ∑ i ∈ s.filter (fun i => l i ≤ m), w i) * h m
      ≤ B 0 * h 0 + ∑ j ∈ range m, (B (j + 1) - B j) * h (j + 1) := by
  classical
  intro m; induction m with
  | zero =>
    intro _; have h0 : s.filter (fun i => l i ≤ 0) = ∅ := filter_eq_empty_iff.mpr fun i hi => by have := hl i hi; omega
    rw [h0]; simp
  | succ m ih =>
    intro hm
    have hsplit (f : ι → ℝ) : ∑ i ∈ s.filter (fun i => l i ≤ m + 1), f i =
        ∑ i ∈ s.filter (fun i => l i ≤ m), f i + ∑ i ∈ s.filter (fun i => l i = m + 1), f i := by
      rw [← sum_union (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
      congr 1; ext i; simp only [mem_filter, mem_union]
      have : l i ≤ m + 1 ↔ l i ≤ m ∨ l i = m + 1 := by omega
      tauto
    have hE : ∑ i ∈ s.filter (fun i => l i = m + 1), w i * h (l i) =
        (∑ i ∈ s.filter (fun i => l i = m + 1), w i) * h (m + 1) := by
      rw [sum_mul]; exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    rw [hsplit, hsplit, hE, sum_range_succ]
    nlinarith [ih (by omega), mul_le_mul_of_nonneg_left (hh (Nat.le_succ m)) (sub_nonneg.mpr (hB m (by omega)))]

private lemma lemmaE {N y : ℕ} (hy : 2 ≤ y) (hm : 4 * (N / y + 1) ≤ N) (h : ℕ → ℝ) (hh : Antitone h)
    (hh0 : ∀ k, 0 ≤ h k) (T : ℕ → ℝ) (hT : ∀ k, 1 ≤ k → k ≤ N / y → T k ≤ k * h k) :
    ∑ p ∈ (Ioc y N).filter Nat.Prime, T (N / p) ≤
      N / log y * (2 * h 0 + ∑ j ∈ range (N / y), h (j + 1) * (log ((j : ℝ) + 2) - log ((j : ℝ) + 1))) := by
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hm
  let m := N / y; let s := (Ioc y N).filter Nat.Prime
  have hylog : 0 < log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hmem (p : ℕ) (hp : p ∈ s) : y < p ∧ p ≤ N ∧ p.Prime :=
    ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1, (mem_Ioc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have hl1 (p : ℕ) (hp : p ∈ s) : 1 ≤ N / p := Nat.div_pos (hmem p hp).2.1 (hmem p hp).2.2.pos
  have hlm (p : ℕ) (hp : p ∈ s) : N / p ≤ m := Nat.div_le_div_left (hmem p hp).1.le (by omega)
  let B (j : ℕ) : ℝ := N / log y * (log ((j : ℝ) + 1) + 2)
  have hB (j : ℕ) (hj : j ≤ m) : ∑ p ∈ s.filter (fun p => N / p ≤ j), ((N / p : ℕ) : ℝ) ≤ B j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have h0 : s.filter (fun p => N / p ≤ 0) = ∅ := filter_eq_empty_iff.mpr fun p hp => by have := hl1 p hp; omega
      rw [h0, sum_empty]; dsimp only [B]; simp; positivity
    · let z := N / (j + 1)
      have hz4 : 4 ≤ z := (Nat.le_div_iff_mul_le (by omega)).mpr (by dsimp only [m] at hj; nlinarith)
      have hzlt : N < (z + 1) * (j + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self z)
      have step1 : ∑ p ∈ s.filter (fun p => N / p ≤ j), ((N / p : ℕ) : ℝ) ≤
          (∑ p ∈ (Ioc z N).filter Nat.Prime, ((N / p : ℕ) : ℝ) * log p) / log y := by
        rw [sum_div]
        calc ∑ p ∈ s.filter (fun p => N / p ≤ j), ((N / p : ℕ) : ℝ)
            ≤ ∑ p ∈ s.filter (fun p => N / p ≤ j), ((N / p : ℕ) : ℝ) * log p / log y :=
              sum_le_sum fun p hp => by
                have h1 := (hmem p (mem_filter.mp hp).1).1
                rw [le_div_iff₀ hylog]
                exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast h1.le)) (Nat.cast_nonneg _)
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => by
                obtain ⟨hp1, hp2⟩ := mem_filter.mp hp; obtain ⟨_, h2, h3⟩ := hmem p hp1
                refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, h2⟩, h3⟩
                exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
                  (((Nat.div_lt_iff_lt_mul h3.pos).mp (by omega : N / p < j + 1)).trans_le (by nlinarith)))
              (fun p _ _ => by have : 0 ≤ log (p : ℝ) := Real.log_natCast_nonneg p; positivity)
      have hzr : (4 : ℝ) ≤ z := by exact_mod_cast hz4
      have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hzN2 : (z : ℝ) ≤ N / 2 := (Nat.cast_div_le (m := N) (n := j + 1)).trans
        (div_le_div_of_nonneg_left hNpos.le (by norm_num) (by push_cast; linarith))
      have hlogN : log (N : ℝ) ≤ log ((z : ℝ) + 1) + log ((j : ℝ) + 1) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log hNpos (by exact_mod_cast hzlt.le)
      have hlogz : log ((z : ℝ) + 1) - log z ≤ 1 / z := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((z : ℝ) + 1) / z by positivity)
        have : ((z : ℝ) + 1) / z - 1 = 1 / z := by field_simp; ring
        linarith
      have hzinv : (1 : ℝ) / z ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hzr
      have hfin : (N : ℝ) * log N - N * log z + N + z ≤ N * (log ((j : ℝ) + 1) + 2) := by
        have : (N : ℝ) * (log N - log z) ≤ N * (log ((j : ℝ) + 1) + 1 / 4) := by gcongr; linarith
        nlinarith
      calc ∑ p ∈ s.filter (fun p => N / p ≤ j), ((N / p : ℕ) : ℝ)
          ≤ (∑ p ∈ (Ioc z N).filter Nat.Prime, ((N / p : ℕ) : ℝ) * log p) / log y := step1
        _ ≤ N * (log ((j : ℝ) + 1) + 2) / log y := by gcongr; exact (lemmaC (by omega)).trans hfin
        _ = B j := by dsimp only [B]; ring
  have habel := abel_ineq s (fun p => N / p) (fun p => ((N / p : ℕ) : ℝ)) h B m hh hl1 hB m le_rfl
  have hfilt : s.filter (fun p => N / p ≤ m) = s := filter_true_of_mem hlm
  rw [hfilt] at habel
  have hnn : 0 ≤ (B m - ∑ p ∈ s, ((N / p : ℕ) : ℝ)) * h m :=
    mul_nonneg (sub_nonneg.mpr (by simpa only [hfilt] using hB m le_rfl)) (hh0 m)
  have hsum1 : ∑ p ∈ s, T (N / p) ≤ ∑ p ∈ s, ((N / p : ℕ) : ℝ) * h (N / p) :=
    sum_le_sum fun p hp => hT (N / p) (hl1 p hp) (hlm p hp)
  have hB0 : B 0 = N / log y * 2 := by simp [B]
  have hBdiff (j : ℕ) : (B (j + 1) - B j) * h (j + 1) =
      N / log y * (h (j + 1) * (log ((j : ℝ) + 2) - log ((j : ℝ) + 1))) := by
    dsimp only [B]; rw [show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]; ring
  calc ∑ p ∈ s, T (N / p) ≤ B 0 * h 0 + ∑ j ∈ range m, (B (j + 1) - B j) * h (j + 1) := by linarith
    _ = _ := by rw [hB0, sum_congr rfl fun j _ => hBdiff j, ← mul_sum]; ring

private lemma exp12 : (150000 : ℝ) ≤ exp 12 := by
  have h := Real.exp_one_gt_d9
  rw [show exp 12 = exp 1 ^ 12 by exact_mod_cast (Real.exp_one_pow 12).symm]
  exact (by norm_num : (150000 : ℝ) ≤ 2.7 ^ 12).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 12)

set_option maxHeartbeats 400000 in
private lemma rec_bound {N : ℕ} {x L2 : ℝ} (hx : x = log N) (hL2 : L2 = log x) (hx1 : 1 ≤ x)
    (hL : 12 ≤ L2) (h : ℕ → ℝ) (hh : Antitone h) (hh0 : ∀ k, 0 ≤ h k) (hh2 : h 0 ≤ log 2)
    (hT : ∀ k : ℕ, 1 ≤ k → (k : ℝ) + 1 ≤ x → (R k : ℝ) * log 2 ≤ k * h k)
    (S : ℝ) (hS : ∀ m : ℕ, (m : ℝ) + 1 ≤ x →
      ∑ j ∈ range m, h (j + 1) * (log ((j : ℝ) + 2) - log ((j : ℝ) + 1)) ≤ S) :
    (R N : ℝ) * log 2 ≤ N / x * (1.4 + (1 + 2 * L2 / x) * (1.39 + S)) := by
  have hxpos : 0 < x := by linarith
  have hxe : x = exp L2 := by rw [hL2, Real.exp_log hxpos]
  have hx150 : 150000 ≤ x := hxe ▸ exp12.trans (Real.exp_le_exp.mpr hL)
  have hN1 : 1 ≤ N := by rcases Nat.eq_zero_or_pos N with rfl | h0; (simp at hx; linarith); exact h0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNe : (N : ℝ) = exp x := by rw [hx, Real.exp_log hNpos]
  have hquad := Real.quadratic_le_exp_of_nonneg hxpos.le
  have hN4 : 4 * x ≤ N := by rw [hNe]; nlinarith
  have hNx : x + 1 ≤ N := hNe ▸ Real.add_one_le_exp x
  have hsq : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hNpos.le
  have hsq300 : 300 * x ^ 2 ≤ √(N : ℝ) := by
    have h1 : x ^ 2 / 32 ≤ exp (x / 4) := by linarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ x / 4 by linarith)]
    have hsqe : √(N : ℝ) = exp (x / 4) * exp (x / 4) := by rw [hNe, ← Real.exp_half, ← Real.exp_add]; congr 1; ring
    rw [hsqe]
    have hx2 : (307200 : ℝ) ≤ x ^ 2 := by nlinarith
    have hx4 : 307200 * x ^ 2 ≤ x ^ 2 * x ^ 2 := by nlinarith [sq_nonneg x]
    exact (by linarith : 300 * x ^ 2 ≤ (x ^ 2 / 32) * (x ^ 2 / 32)).trans (mul_le_mul h1 h1 (by positivity) (by positivity))
  have hs : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hL2x : 2 * L2 ≤ x := by rw [hxe]; nlinarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ L2 by linarith)]
  let y := ⌈(N : ℝ) / (x - 1)⌉₊
  have hx1' : 0 < x - 1 := by linarith
  have hy_ge : (N : ℝ) / (x - 1) ≤ y := Nat.le_ceil _
  have hy_lt : (y : ℝ) < N / (x - 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hy1 : (1 : ℝ) < y := by
    have : 1 < (N : ℝ) / (x - 1) := (lt_div_iff₀ hx1').mpr (by linarith)
    linarith
  have hy2 : 2 ≤ y := by
    have : 1 < y := by exact_mod_cast hy1
    omega
  have hypos : (0 : ℝ) < y := by linarith
  have hm_le : ((N / y : ℕ) : ℝ) ≤ x - 1 := (Nat.cast_div_le (m := N) (n := y)).trans <| by
    rw [div_le_iff₀ hypos]; rw [div_le_iff₀ hx1'] at hy_ge; linarith
  have hm4 : 4 * (N / y + 1) ≤ N := by exact_mod_cast (by linarith : (4 : ℝ) * (((N / y : ℕ) : ℝ) + 1) ≤ N)
  have hcore := core y hN1
  have hE := lemmaE hy2 hm4 h hh hh0 (fun k => (R k : ℝ) * log 2) fun k hk1 hk2 => by
    have : (k : ℝ) ≤ ((N / y : ℕ) : ℝ) := by exact_mod_cast hk2
    exact hT k hk1 (by linarith)
  have hSm := hS (N / y) (by linarith)
  have hSnn : 0 ≤ ∑ j ∈ range (N / y), h (j + 1) * (log ((j : ℝ) + 2) - log ((j : ℝ) + 1)) :=
    sum_nonneg fun j _ => mul_nonneg (hh0 _) (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)))
  have hlogy : x - L2 ≤ log (y : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hy_ge
    rw [Real.log_div hNpos.ne' hx1'.ne', ← hx] at h1
    have h2 : log (x - 1) ≤ L2 := hL2 ▸ Real.log_le_log hx1' (by linarith)
    linarith
  have hxL : 0 < x - L2 := by linarith
  have hlog2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
  have hlog2u := Real.log_two_lt_d9
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hfrac : 1 / (x - L2) ≤ 1 / x * (1 + 2 * L2 / x) := by
    rw [div_le_iff₀ hxL]
    have : 1 / x * (1 + 2 * L2 / x) * (x - L2) = 1 + L2 * (x - 2 * L2) / x ^ 2 := by field_simp; ring
    rw [this]; have : 0 ≤ L2 * (x - 2 * L2) / x ^ 2 := div_nonneg (by nlinarith) (by positivity); linarith
  have hterm : (N : ℝ) / log y * (2 * h 0 + ∑ j ∈ range (N / y),
      h (j + 1) * (log ((j : ℝ) + 2) - log ((j : ℝ) + 1))) ≤ N / x * ((1 + 2 * L2 / x) * (1.39 + S)) := by
    have h00 := hh0 0; have h139 : 0 ≤ 1.39 + S := by linarith
    calc _ ≤ N / (x - L2) * (1.39 + S) := mul_le_mul (div_le_div_of_nonneg_left hNpos.le hxL hlogy)
            (by linarith) (by linarith) (by positivity)
      _ = N * (1 / (x - L2)) * (1.39 + S) := by ring
      _ ≤ N * (1 / x * (1 + 2 * L2 / x)) * (1.39 + S) := by gcongr
      _ = _ := by ring
  have hsmall : log 2 + ((Nat.sqrt N : ℝ) + 1) * x + 2 * log 2 ≤ 0.01 * (N / x) := by
    have hq1 : 1 ≤ √(N : ℝ) := by nlinarith
    have h1 : 3 * √(N : ℝ) * x ≤ 0.01 * (N / x) := by
      rw [show 0.01 * ((N : ℝ) / x) = (0.01 * N) / x by ring, le_div_iff₀ hxpos]
      nlinarith only [mul_le_mul_of_nonneg_left hsq300 (by linarith : 0 ≤ √(N : ℝ)), hsq, hxpos]
    have : ((Nat.sqrt N : ℝ) + 1) * x ≤ (√(N : ℝ) + 1) * x := by gcongr
    nlinarith only [h1, this, hq1, hx150, hlog2u]
  have hy4' : (y : ℝ) * log 4 ≤ 1.39 * (N / x) + 2 * log 2 := by
    have hy1' : (N : ℝ) / (x - 1) ≤ 1.0001 * (N / x) := by
      rw [div_le_iff₀ hx1']
      have : 1.0001 * ((N : ℝ) / x) * (x - 1) = N * (1.0001 * (x - 1) / x) := by ring
      rw [this]; have : 1 ≤ 1.0001 * (x - 1) / x := by rw [le_div_iff₀ hxpos]; linarith
      nlinarith only [this, hNpos]
    have hNx0 : 0 ≤ (N : ℝ) / x := by positivity
    have hmul : (y : ℝ) * (2 * log 2) ≤ ((N : ℝ) / (x - 1) + 1) * (2 * log 2) :=
      mul_le_mul_of_nonneg_right hy_lt.le (by linarith only [hlog2])
    have hmul2 := mul_le_mul_of_nonneg_right hy1' (by linarith only [hlog2] : 0 ≤ 2 * log 2)
    rw [hlog4]; nlinarith only [hmul, hmul2, hlog2, hlog2u, hNx0]
  rw [← hx] at hcore
  have : (N : ℝ) / x * (1.4 + (1 + 2 * L2 / x) * (1.39 + S)) =
      0.01 * (N / x) + 1.39 * (N / x) + N / x * ((1 + 2 * L2 / x) * (1.39 + S)) := by ring
  linarith

private noncomputable def Q (r : ℕ) (u : ℝ) : ℝ := log^[r] u * ∏ i ∈ Icc 3 r, log^[i] u

private lemma Q_succ {r : ℕ} (hr : 2 ≤ r) (u : ℝ) : Q (r + 1) u = log (log (log u)) * Q r (log u) := by
  unfold Q; rw [Function.iterate_succ_apply]
  have h1 : ∏ i ∈ Icc 3 (r + 1), log^[i] u = log^[3] u * ∏ i ∈ Icc 3 r, log^[i] (log u) := by
    rw [← Ico_add_one_right_eq_Icc, prod_eq_prod_Ico_succ_bot (by omega),
      ← Ico_add_one_right_eq_Icc, ← prod_Ico_add' (fun i => log^[i] u) 3 (r + 1) 1]; rfl
  rw [h1]; change log^[r] (log u) * (log (log (log u)) * ∏ i ∈ Icc 3 r, log^[i] (log u)) = _; ring

private lemma iter_log_mono : ∀ (i : ℕ) (a b : ℝ), (∀ j < i, 0 < log^[j] a) → a ≤ b → log^[i] a ≤ log^[i] b := by
  intro i; induction i with
  | zero => intro _ _ _ h; exact h
  | succ i ih =>
    intro a b hpos hab; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Real.log_le_log (hpos i (Nat.lt_succ_self i)) (ih a b (fun j hj => hpos j (by omega)) hab)

private lemma exp_e_ge : (12 : ℝ) ≤ exp (exp 1) := by
  have h := Real.exp_one_gt_d9
  have h1 : exp (2.7 : ℝ) ≤ exp (exp 1) := Real.exp_le_exp.mpr (by linarith)
  have h2 : exp (2.7 : ℝ) = exp 1 * exp 1 * exp 0.7 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 := Real.add_one_le_exp (0.7 : ℝ)
  nlinarith

private lemma case_two {N : ℕ} (hN : ∀ i ≤ 4, 1 ≤ log^[i] (N : ℝ)) :
    (R N : ℝ) * log 2 ≤ N / log N * Q 2 N := by
  have h1 : 1 ≤ log (N : ℝ) := hN 1 (by norm_num)
  have h2 : 1 ≤ log (log (N : ℝ)) := hN 2 (by norm_num)
  have h3 : 1 ≤ log (log (log (N : ℝ))) := hN 3 (by norm_num)
  have h4 : 1 ≤ log (log (log (log (N : ℝ)))) := hN 4 (by norm_num)
  set x := log (N : ℝ) with hx; set L2 := log x with hL2
  have hL : 12 ≤ L2 := by
    have hL3 := (Real.le_log_iff_exp_le (by linarith)).mp h4
    linarith [exp_e_ge, (Real.le_log_iff_exp_le (by linarith)).mp hL3]
  have hlog2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
  have hlog2u := Real.log_two_lt_d9
  have hxe : x = exp L2 := by rw [hL2, Real.exp_log (by linarith)]
  have hrec := rec_bound (N := N) hx hL2 h1 hL (fun _ => log 2) antitone_const
    (fun _ => hlog2.le) le_rfl (fun k _ _ => by
      have : (R k : ℝ) ≤ k := by exact_mod_cast R_le k
      nlinarith)
    (log 2 * L2) fun m hm => by
      have htele : ∑ j ∈ range m, (log ((j : ℝ) + 2) - log ((j : ℝ) + 1)) = log ((m : ℝ) + 1) := by
        simpa [add_assoc, one_add_one_eq_two] using sum_range_sub (fun j : ℕ => log ((j : ℝ) + 1)) m
      rw [← mul_sum, htele]
      exact mul_le_mul_of_nonneg_left (hL2 ▸ Real.log_le_log (by positivity) hm) hlog2.le
  have hx400 : 400 * L2 ^ 2 ≤ x := by
    rw [hxe, show exp L2 = exp 12 * exp (L2 - 12) by rw [← Real.exp_add]; congr 1; ring]
    have hmul := mul_le_mul exp12 (Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ L2 - 12 by linarith))
      (by positivity) (by positivity)
    nlinarith [sq_nonneg (L2 - 12)]
  have hfin : 1.4 + (1 + 2 * L2 / x) * (1.39 + log 2 * L2) ≤ L2 := by
    have h5 : 2 * L2 / x * (1.39 + log 2 * L2) ≤ 0.01 := calc
      _ ≤ 2 * L2 / x * (2 * L2) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ 0.01 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  simpa [Q] using hrec.trans (mul_le_mul_of_nonneg_left hfin (by positivity))

private noncomputable def Psi (v : ℝ) : ℝ := v * log v - v
private noncomputable def G (t : ℝ) : ℝ := Psi (log (log t)) - 1 / (t - 1)

private lemma Psi_convex {v w : ℝ} (hv : 0 < v) (hw : 0 < w) : (w - v) * log v ≤ Psi w - Psi v := by
  unfold Psi
  have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < w / v by positivity)
  rw [Real.log_div hw.ne' hv.ne', inv_div] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hw.le
  have : w * (1 - v / w) = w - v := by field_simp
  nlinarith

private lemma g_ineq {k : ℝ} (hk : 2 ≤ k) (h1 : 1 ≤ log k) (h2 : 1 ≤ log (log k)) :
    log (log (log k)) / log k * (log (k + 1) - log k) ≤ G (k + 1) - G k := by
  set a := log k; set b := log (k + 1); set v := log a
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < a := by linarith
  have hab : a ≤ b := Real.log_le_log hk0 (by linarith)
  have hb0 : 0 < b := by linarith
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < log b := lt_of_lt_of_le hv0 (Real.log_le_log ha0 hab)
  have hba : b - a ≤ 1 / k := by
    rw [show b - a = log ((k + 1) / k) from (Real.log_div (by linarith) hk0.ne').symm]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k + 1) / k by positivity)
    have : (k + 1) / k - 1 = 1 / k := by field_simp; ring
    linarith
  have hdiff : (b - a) / b ≤ log b - v := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < b / a by positivity)
    rw [Real.log_div hb0.ne' ha0.ne', inv_div] at this
    have : 1 - a / b = (b - a) / b := by field_simp
    linarith
  have hlv0 : 0 ≤ log v := Real.log_nonneg h2
  have hlv : log v ≤ a := by
    have := Real.log_le_sub_one_of_pos hv0
    have := Real.log_le_sub_one_of_pos ha0; linarith
  have hP : log v * ((b - a) / b) ≤ Psi (log b) - Psi v := by
    have := Psi_convex hv0 hw0; nlinarith [mul_le_mul_of_nonneg_right hdiff hlv0]
  have hE : log v / a * (b - a) - log v * ((b - a) / b) ≤ 1 / (k - 1) - 1 / k := by
    have e : log v / a * (b - a) - log v * ((b - a) / b) = log v * (b - a) ^ 2 / (a * b) := by field_simp
    have h4 : log v * (b - a) ^ 2 / (a * b) ≤ (b - a) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : log v * (b - a) ^ 2 ≤ (b - a) ^ 2 * a := by nlinarith [sq_nonneg (b - a)]
      have : (b - a) ^ 2 * a ≤ (b - a) ^ 2 * a * b := by nlinarith [show 0 ≤ (b - a) ^ 2 * a by positivity]
      linarith
    have h7 : (b - a) ^ 2 ≤ (1 / k) ^ 2 := pow_le_pow_left₀ (by linarith) hba 2
    have h8 : (1 / k) ^ 2 ≤ 1 / (k - 1) - 1 / k := by
      have hk1 : 0 < k - 1 := by linarith
      have : 1 / (k - 1) - 1 / k = 1 / (k * (k - 1)) := by field_simp; ring
      rw [this, one_div_pow, one_div, one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
    linarith
  unfold G; rw [show k + 1 - 1 = k by ring]; linarith

set_option maxHeartbeats 800000 in
private lemma step {N : ℕ} {x L2 L3 L4 c : ℝ} (hx : x = log N) (hL2 : L2 = log x) (hL3 : L3 = log L2)
    (hL4 : L4 = log L3) (hx1 : 1 ≤ x) (h21 : 1 ≤ L2) (h31 : 1 ≤ L3) (hL : 12 ≤ L4) (hc : 1 ≤ c)
    (hk : ∀ k : ℕ, L2 ≤ k → (k : ℝ) ≤ x → (R k : ℝ) * log 2 ≤ k * (c * log (log (log k)) / log k)) :
    (R N : ℝ) * log 2 ≤ N / x * (c * L3 * L4) := by
  have hlog2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
  have hlog2u := Real.log_two_lt_d9
  have hxe : x = exp L2 := by rw [hL2, Real.exp_log (by linarith)]
  have hL2e : L2 = exp L3 := by rw [hL3, Real.exp_log (by linarith)]
  have hL3e : L3 = exp L4 := by rw [hL4, Real.exp_log (by linarith)]
  have hL3big : 150000 ≤ L3 := hL3e ▸ exp12.trans (Real.exp_le_exp.mpr hL)
  have hL2big : L3 + 1 ≤ L2 := hL2e ▸ Real.add_one_le_exp L3
  have hL4L3 : L4 + 1 ≤ L3 := hL3e ▸ Real.add_one_le_exp L4
  have he3 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  let K := ⌈L2⌉₊
  have hK1 : L2 ≤ K := Nat.le_ceil _
  have hK2 : (K : ℝ) < L2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKpos : 1 ≤ K := by exact_mod_cast (by linarith : (1 : ℝ) ≤ K)
  have hbig (t : ℝ) (ht : L2 ≤ t) : L3 ≤ log t ∧ L4 ≤ log (log t) := by
    have h1 : L3 ≤ log t := hL3 ▸ Real.log_le_log (by linarith) ht
    exact ⟨h1, hL4 ▸ Real.log_le_log (by linarith) h1⟩
  let h (k : ℕ) : ℝ := if k < K then log 2 else min (log 2) (c * log (log (log (k : ℝ))) / log (k : ℝ))
  have hanti : Antitone h := fun a b hab => by
    dsimp only [h]; by_cases hb : b < K
    · rw [if_pos hb, if_pos (by omega)]
    · by_cases ha : a < K
      · rw [if_pos ha, if_neg hb]; exact min_le_left _ _
      · rw [if_neg ha, if_neg hb]; refine min_le_min le_rfl ?_
        have haK : L2 ≤ (a : ℝ) := hK1.trans (by exact_mod_cast not_lt.mp ha)
        obtain ⟨h1, h2⟩ := hbig a haK
        have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
        have htab : log (a : ℝ) ≤ log (b : ℝ) := Real.log_le_log (by linarith) hab'
        have hsab : log (log (a : ℝ)) ≤ log (log (b : ℝ)) := Real.log_le_log (by linarith) htab
        have A1 := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr (by linarith))
          (Set.mem_Ici.mpr (by linarith)) htab
        have A2 := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr (by linarith))
          (Set.mem_Ici.mpr (by linarith)) hsab
        have hpsi : log (log (log (b : ℝ))) / log (b : ℝ) ≤ log (log (log (a : ℝ))) / log (a : ℝ) := by
          have e1 : log (log (log (b : ℝ))) / log (b : ℝ) =
              (log (log (log (b : ℝ))) / log (log (b : ℝ))) * (log (log (b : ℝ)) / log (b : ℝ)) := by
            have : log (log (b : ℝ)) ≠ 0 := by linarith
            field_simp
          have e2 : log (log (log (a : ℝ))) / log (a : ℝ) =
              (log (log (log (a : ℝ))) / log (log (a : ℝ))) * (log (log (a : ℝ)) / log (a : ℝ)) := by
            have : log (log (a : ℝ)) ≠ 0 := by linarith
            field_simp
          rw [e1, e2]; exact mul_le_mul A2 A1 (div_nonneg (by linarith) (by linarith))
            (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
        rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hpsi (by linarith)
  have hnn (k : ℕ) : 0 ≤ h k := by
    dsimp only [h]; split_ifs with hkK
    · exact hlog2.le
    · obtain ⟨h1, h2⟩ := hbig k (hK1.trans (by exact_mod_cast not_lt.mp hkK))
      exact le_min hlog2.le (div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by linarith))
  have hT (k : ℕ) (_ : 1 ≤ k) (hkx : (k : ℝ) + 1 ≤ x) : (R k : ℝ) * log 2 ≤ k * h k := by
    have hRk : (R k : ℝ) * log 2 ≤ k * log 2 := by
      have : (R k : ℝ) ≤ k := by exact_mod_cast R_le k
      nlinarith
    dsimp only [h]; split_ifs with hkK
    · exact hRk
    · rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg k)]
      exact le_min hRk (hk k (hK1.trans (by exact_mod_cast not_lt.mp hkK)) (by linarith))
  have hS (m : ℕ) (hm : (m : ℝ) + 1 ≤ x) :
      ∑ j ∈ range m, h (j + 1) * (log ((j : ℝ) + 2) - log ((j : ℝ) + 1)) ≤
        log 2 * (L3 + 1) + c * (L3 * L4 - L3 + 2) := by
    let D (j : ℕ) : ℝ := if j + 1 ≤ K then log 2 * log ((j : ℝ) + 1)
      else log 2 * log (K : ℝ) + c * (G ((j : ℝ) + 1) - G (K : ℝ))
    have hstep (j : ℕ) : h (j + 1) * (log ((j : ℝ) + 2) - log ((j : ℝ) + 1)) ≤ D (j + 1) - D j := by
      have e4 : (j : ℝ) + 2 = (j : ℝ) + 1 + 1 := by ring
      by_cases hj : j + 2 ≤ K
      · have e1 : D (j + 1) = log 2 * log ((j : ℝ) + 1 + 1) := by dsimp only [D]; rw [if_pos (by omega)]; push_cast; rfl
        have e2 : D j = log 2 * log ((j : ℝ) + 1) := by dsimp only [D]; rw [if_pos (by omega)]
        have e3 : h (j + 1) = log 2 := by dsimp only [h]; rw [if_pos (by omega)]
        rw [e1, e2, e3, e4]; linarith
      · have e1 : D (j + 1) = log 2 * log (K : ℝ) + c * (G ((j : ℝ) + 1 + 1) - G (K : ℝ)) := by
          dsimp only [D]; rw [if_neg (by omega)]; push_cast; rfl
        have e2 : D j = log 2 * log (K : ℝ) + c * (G ((j : ℝ) + 1) - G (K : ℝ)) := by
          dsimp only [D]; by_cases hj' : j + 1 ≤ K
          · have : ((j : ℝ) + 1) = (K : ℝ) := by exact_mod_cast (show j + 1 = K by omega)
            rw [if_pos hj', this]; ring
          · rw [if_neg hj']
        have hkK' : L2 ≤ (j : ℝ) + 1 := hK1.trans (by exact_mod_cast (show K ≤ j + 1 by omega))
        obtain ⟨h1, h2⟩ := hbig ((j : ℝ) + 1) hkK'
        have hg := g_ineq (k := (j : ℝ) + 1) (by linarith) (by linarith) (by linarith)
        have e3 : h (j + 1) ≤ c * log (log (log ((j : ℝ) + 1))) / log ((j : ℝ) + 1) := by
          dsimp only [h]; rw [if_neg (by omega)]; push_cast; exact min_le_right _ _
        have hdl : 0 ≤ log ((j : ℝ) + 2) - log ((j : ℝ) + 1) :=
          sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
        rw [e1, e2]
        calc h (j + 1) * (log ((j : ℝ) + 2) - log ((j : ℝ) + 1))
            ≤ c * log (log (log ((j : ℝ) + 1))) / log ((j : ℝ) + 1) *
                (log ((j : ℝ) + 2) - log ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_right e3 hdl
          _ = c * (log (log (log ((j : ℝ) + 1))) / log ((j : ℝ) + 1) *
                (log ((j : ℝ) + 1 + 1) - log ((j : ℝ) + 1))) := by rw [e4]; ring
          _ ≤ c * (G ((j : ℝ) + 1 + 1) - G ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hg (by linarith)
          _ = _ := by ring
    have htele : ∑ j ∈ range m, h (j + 1) * (log ((j : ℝ) + 2) - log ((j : ℝ) + 1)) ≤ D m - D 0 :=
      (sum_le_sum fun j _ => hstep j).trans_eq (sum_range_sub D m)
    have hD0 : D 0 = 0 := by dsimp only [D]; rw [if_pos (by omega)]; simp
    have hlogK : log (K : ℝ) ≤ L3 + 1 := by
      have h2 := Real.log_le_log (by linarith : (0 : ℝ) < K)
        (by nlinarith [Real.add_one_le_exp (1 : ℝ)] : (K : ℝ) ≤ exp 1 * L2)
      rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp, ← hL3] at h2; linarith
    have hDm : D m ≤ log 2 * (L3 + 1) + c * (L3 * L4 - L3 + 2) := by
      dsimp only [D]; split_ifs with hmK
      · have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hmK : (m : ℝ) + 1 ≤ K)
        nlinarith [mul_le_mul_of_nonneg_left (h1.trans hlogK) hlog2.le,
          mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ L3 * L4 - L3 + 2 by nlinarith)]
      · obtain ⟨h1, h2⟩ := hbig ((m : ℝ) + 1) (hK1.trans (by exact_mod_cast (show K ≤ m + 1 by omega)))
        obtain ⟨h1K, h2K⟩ := hbig (K : ℝ) hK1
        have h3 : log (log ((m : ℝ) + 1)) ≤ L3 := hL3 ▸ Real.log_le_log (by linarith) (hL2 ▸ Real.log_le_log (by positivity) hm)
        have hP1 : Psi (log (log ((m : ℝ) + 1))) ≤ Psi L3 := by
          have := Psi_convex (v := log (log ((m : ℝ) + 1))) (w := L3) (by linarith) (by linarith)
          nlinarith [mul_nonneg (show 0 ≤ L3 - log (log ((m : ℝ) + 1)) by linarith)
            (Real.log_nonneg (show 1 ≤ log (log ((m : ℝ) + 1)) by linarith))]
        have hP2 : 0 ≤ Psi (log (log (K : ℝ))) := by
          unfold Psi; have := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith : exp 1 ≤ log (log (K : ℝ))); nlinarith
        have hG1 : G ((m : ℝ) + 1) ≤ Psi L3 := by
          unfold G; have : 0 ≤ 1 / ((m : ℝ) + 1 - 1) := by simp
          linarith
        have hG2 : -G (K : ℝ) ≤ 1 := by
          unfold G; have : 1 / ((K : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
        have hPsiL3 : Psi L3 = L3 * L4 - L3 := by unfold Psi; rw [← hL4]
        nlinarith [mul_le_mul_of_nonneg_left (show G ((m : ℝ) + 1) - G (K : ℝ) ≤ L3 * L4 - L3 + 1 by linarith)
          (by linarith : 0 ≤ c), mul_le_mul_of_nonneg_left hlogK hlog2.le]
    linarith
  have hrec := rec_bound hx hL2 hx1 (by linarith) h hanti hnn (by dsimp only [h]; rw [if_pos (by omega)]) hT _ hS
  have hx6 : 6 * L2 ^ 3 ≤ x := by
    rw [hxe, show exp L2 = exp (L2 / 4) ^ 4 by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    have h2 : L2 / 4 ≤ exp (L2 / 4) := by linarith [Real.add_one_le_exp (L2 / 4)]
    have h3 := pow_le_pow_left₀ (by linarith) h2 4
    have h4 : 6 * L2 ^ 3 ≤ (L2 / 4) ^ 4 := by
      rw [show (L2 / 4) ^ 4 = L2 ^ 3 * (L2 / 256) by ring]; nlinarith [show 0 ≤ L2 ^ 3 by positivity]
    linarith
  have hfin : 1.4 + (1 + 2 * L2 / x) * (1.39 + (log 2 * (L3 + 1) + c * (L3 * L4 - L3 + 2))) ≤ c * L3 * L4 := by
    have hA : 1.39 + (log 2 * (L3 + 1) + c * (L3 * L4 - L3 + 2)) ≤ c * (3 * L2 ^ 2) := by
      have hLL : L3 * L4 ≤ L2 ^ 2 := by nlinarith
      have h2 : c * (L3 * L4 - L3 + 2) ≤ c * (L2 ^ 2 + 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3a : 1.39 + 0.7 * (L3 + 1) ≤ 2 * L2 ^ 2 - 2 := by nlinarith
      have h3 : 1.39 + 0.7 * (L3 + 1) ≤ c * (2 * L2 ^ 2 - 2) := by
        nlinarith only [h3a, hc, show 0 ≤ 2 * L2 ^ 2 - 2 by nlinarith]
      have : log 2 * (L3 + 1) ≤ 0.7 * (L3 + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    have hB : 2 * L2 / x * (1.39 + (log 2 * (L3 + 1) + c * (L3 * L4 - L3 + 2))) ≤ c := calc
      _ ≤ 2 * L2 / x * (c * (3 * L2 ^ 2)) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = c * (6 * L2 ^ 3 / x) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr hx6) (by linarith)
      _ = c := mul_one c
    have h5 : (c - 1) * 150000 ≤ (c - 1) * L3 := mul_le_mul_of_nonneg_left hL3big (by linarith)
    nlinarith
  exact hrec.trans (mul_le_mul_of_nonneg_left hfin (by positivity))

private lemma main : ∀ r : ℕ, 1 ≤ r → ∀ N : ℕ, (∀ i ≤ 2 * r, 1 ≤ log^[i] (N : ℝ)) →
    (R N : ℝ) * log 2 ≤ N / log N * Q r N := by
  intro r hr; induction r, hr using Nat.le_induction with
  | base =>
    intro N hN; have h1 : 1 ≤ log (N : ℝ) := hN 1 (by norm_num)
    rw [show Q 1 (N : ℝ) = log (N : ℝ) by simp [Q], div_mul_cancel₀ _ (by linarith)]
    have hR : (R N : ℝ) ≤ N := by exact_mod_cast R_le N
    nlinarith [Real.log_two_lt_d9, Real.log_pos (by norm_num : (1 : ℝ) < 2), Nat.cast_nonneg (α := ℝ) (R N)]
  | succ r hr ih =>
    intro N hN
    rcases Nat.eq_or_lt_of_le hr with rfl | hr2
    · exact case_two fun i hi => hN i (by omega)
    · have hN1 : 1 ≤ log (N : ℝ) := hN 1 (by omega)
      have hN2 : 1 ≤ log (log (N : ℝ)) := hN 2 (by omega)
      have hN3 : 1 ≤ log (log (log (N : ℝ))) := hN 3 (by omega)
      have hN4 : 1 ≤ log (log (log (log (N : ℝ)))) := hN 4 (by omega)
      have hN5 : 1 ≤ log (log (log (log (log (N : ℝ))))) := hN 5 (by omega)
      have hN6 : 1 ≤ log (log (log (log (log (log (N : ℝ)))))) := hN 6 (by omega)
      have hL2i (i : ℕ) (hi : i + 2 ≤ 2 * (r + 1)) : 1 ≤ log^[i] (log (log (N : ℝ))) := by
        simpa only [Function.iterate_succ_apply] using hN (i + 2) hi
      rw [Q_succ hr2]
      set x := log (N : ℝ) with hx; set L2 := log x with hL2
      set L3 := log L2 with hL3; set L4 := log L3 with hL4
      have hL4big : 12 ≤ L4 := by
        have h5 := (Real.le_log_iff_exp_le (by linarith)).mp hN6
        linarith [exp_e_ge, (Real.le_log_iff_exp_le (by linarith)).mp h5]
      let c := Q r x / L4
      have hQx : Q r x = c * L4 := by dsimp only [c]; field_simp
      have hQpred {s : ℕ} (hs : 3 ≤ s) (u : ℝ) : Q s u = log (log (log u)) * Q (s - 1) (log u) := by
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        exact Q_succ (by omega) u
      have hcr (hr3 : 3 ≤ r) : c = Q (r - 1) L2 := by
        dsimp only [c]; rw [hQpred hr3 x, ← hL2, ← hL3, ← hL4]; field_simp
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_or_lt_of_le hr2 with rfl | hr3
        · dsimp only [c]; rw [show Q 2 x = L3 by simp [Q, hL2, hL3], le_div_iff₀ (by linarith)]
          linarith [Real.log_le_sub_one_of_pos (show 0 < L3 by linarith)]
        · rw [hcr hr3]; unfold Q
          have hprod : 1 ≤ ∏ i ∈ Icc 3 (r - 1), log^[i] L2 := by
            simpa using prod_le_prod (s := Icc 3 (r - 1)) (f := fun _ => (1 : ℝ))
              (fun _ _ => zero_le_one) fun i hi => hL2i i (by have := (mem_Icc.mp hi).2; omega)
          nlinarith [hL2i (r - 1) (by omega)]
      have hstep := step (N := N) (c := c) hx hL2 hL3 hL4 hN1 hN2 hN3 hL4big hc1 fun k hk1 hk2 => by
        have hkpos : (0 : ℝ) < k := by linarith
        have hki (i : ℕ) (hi : i ≤ 2 * r) : 1 ≤ log^[i] (k : ℝ) :=
          (hL2i i (by omega)).trans (iter_log_mono i L2 k (fun j hj => by linarith [hL2i j (by omega)]) hk1)
        have h1k : 1 ≤ log (k : ℝ) := hki 1 (by omega)
        have hQk : Q r k ≤ c * log (log (log (k : ℝ))) := by
          rcases Nat.eq_or_lt_of_le hr2 with rfl | hr3
          · dsimp only [c]; rw [show Q 2 (k : ℝ) = log (log (k : ℝ)) by simp [Q],
              show Q 2 x = L3 by simp [Q, hL2, hL3]]
            have hv1 : L4 ≤ log (log (k : ℝ)) := hL4 ▸ Real.log_le_log (by linarith) (hL3 ▸ Real.log_le_log (by linarith) hk1)
            have hv2 : log (log (k : ℝ)) ≤ L3 := hL3 ▸ Real.log_le_log (by linarith) (hL2 ▸ Real.log_le_log hkpos hk2)
            have he3 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            have hanti : log L3 / L3 ≤ log (log (log (k : ℝ))) / log (log (k : ℝ)) :=
              Real.log_div_self_antitoneOn (Set.mem_Ici.mpr (by linarith : exp 1 ≤ log (log (k : ℝ))))
                (Set.mem_Ici.mpr (by linarith : exp 1 ≤ L3)) hv2
            rw [← hL4, div_le_div_iff₀ (by linarith) (by linarith)] at hanti
            rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
          · rw [hcr hr3, hQpred hr3, mul_comm]
            have hlllk : 1 ≤ log (log (log (k : ℝ))) := hki 3 (by omega)
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            unfold Q
            have hmono (s : ℕ) (hs : s ≤ r - 1) : log^[s] (log (k : ℝ)) ≤ log^[s] L2 :=
              iter_log_mono s (log (k : ℝ)) L2 (fun j hj => by
                have := hki (j + 1) (by omega); rw [Function.iterate_succ_apply] at this; linarith)
                (hL2 ▸ Real.log_le_log hkpos hk2)
            refine mul_le_mul (hmono (r - 1) le_rfl)
              (prod_le_prod (fun i hi => by
                have := hki (i + 1) (by have := (mem_Icc.mp hi).2; omega); rw [Function.iterate_succ_apply] at this; linarith)
                fun i hi => hmono i (mem_Icc.mp hi).2)
              (prod_nonneg fun i hi => by
                have := hki (i + 1) (by have := (mem_Icc.mp hi).2; omega); rw [Function.iterate_succ_apply] at this; linarith)
              (by linarith [hL2i (r - 1) (by omega)])
        calc (R k : ℝ) * log 2 ≤ k / log k * Q r k := ih k hki
          _ ≤ k / log k * (c * log (log (log (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left hQk (div_nonneg hkpos.le (by linarith))
          _ = k * (c * log (log (log (k : ℝ))) / log k) := by ring
      calc (R N : ℝ) * log 2 ≤ N / x * (c * L3 * L4) := hstep
        _ = N / x * (L3 * Q r x) := by rw [hQx]; ring

end Erdos321Upper

theorem OMA.solution : type_of% @Erdos321.erdos_321.variants.upper := fun N r hr hrN => by
  have h := Erdos321Upper.main r hr N hrN
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (Erdos321.R N : ℝ) ≤ (N / Real.log N * Erdos321Upper.Q r N) / Real.log 2 := (le_div_iff₀ hlog2).mpr h
  calc (Erdos321.R N : ℝ) ≤ (N / Real.log N * Erdos321Upper.Q r N) / Real.log 2 := h1
    _ = 1 / Real.log 2 * Real.log^[r] N * N / Real.log N * ∏ i ∈ Finset.Icc 3 r, Real.log^[i] (N : ℝ) := by
        unfold Erdos321Upper.Q; ring
