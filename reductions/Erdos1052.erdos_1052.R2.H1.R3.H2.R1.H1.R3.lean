import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1

/-! This reduction separates two questions about odd primes of exponent one.
The first asks for a common eventual count bound across fixed initial
intervals. The second asks for small reciprocal mass on (A,m]. If the retained support has size m, the interval in the second
condition ends at m. Chebyshev's upper bound makes the tail above m
uniformly negligible. The repeated prime powers have a summable square
tail, and a bounded number of retained factors has a one-sided rational
gap above 1/2. -/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3

private theorem wt_nonneg (z : ℕ) : 0 ≤ ((z:ℚ)/((z:ℚ)+1)) := by positivity

private theorem wt_le (z : ℕ) : ((z:ℚ)/((z:ℚ)+1)) ≤ 1 := by
  exact (div_le_one (by positivity)).mpr (by linarith)

private theorem wt_lt (z : ℕ) : ((z:ℚ)/((z:ℚ)+1)) < 1 := by
  exact (div_lt_one (by positivity)).mpr (by linarith)

-- U and V are the numerator and denominator of the partial product.
private theorem tail_loss (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hx : ∀ p ∈ s, x ≤ f p) :
    x * (∏ p ∈ s, (f p+1)) ≤ x * (∏ p ∈ s, f p) + s.card * (∏ p ∈ s, (f p+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    have hi := ih (fun z hz => hx z (Finset.mem_insert_of_mem hz))
    have hxy := hx y (Finset.mem_insert_self ..)
    simp only [Finset.prod_insert hy, Finset.card_insert_of_notMem hy]
    nlinarith only [Nat.mul_le_mul_right (f y) hi,
      Nat.mul_le_mul_right (∏ z ∈ s, (f z+1)) (show x ≤ f y+1 by omega),
      Nat.zero_le (s.card * ∏ z ∈ s, (f z+1))]

/-- Products of bounded length lying strictly below a fixed positive rational
have a uniform gap from it, even if the components are unbounded. -/
private theorem separation (k M : ℕ) : ∃ C : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ),
    s.card ≤ k → a ≤ M → b ≤ M →
    let U := ∏ p ∈ s, (f p+1)
    let V := ∏ p ∈ s, f p
    a*U < b*V → U ≤ C*(b*V-a*U) := by
  induction k generalizing M with
  | zero =>
    refine ⟨1, fun s f a b hk _ _ => ?_⟩
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp only [Finset.prod_empty, mul_one, one_mul]
    omega
  | succ k ih =>
    let T := 2*(k+1)*M
    obtain ⟨C,hC⟩ := ih (M*(T+1))
    refine ⟨max 2 ((T+1)*C), fun s f a b hk ha hb => ?_⟩
    dsimp only
    intro h
    by_cases hex : ∃ p ∈ s, f p ≤ T
    · obtain ⟨p,hp,hpT⟩ := hex
      rw [← Finset.mul_prod_erase s (fun i => f i+1) hp,
          ← Finset.mul_prod_erase s f hp] at h ⊢
      have hrem := hC (s.erase p) f (a*(f p+1)) (b*f p)
        (by rw [Finset.card_erase_of_mem hp]; omega)
        (Nat.mul_le_mul ha (by omega)) (Nat.mul_le_mul hb (by omega))
        (by simpa only [mul_assoc] using h)
      have hmul := Nat.mul_le_mul (show f p+1 ≤ T+1 by omega) hrem
      simp only [mul_assoc] at *
      exact hmul.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_max_right ..))
    · let U := ∏ p ∈ s, (f p+1)
      let V := ∏ p ∈ s, f p
      change a*U < b*V at h
      change U ≤ _*(b*V-a*U)
      have hVU : V ≤ U := Finset.prod_le_prod' (fun p _ => Nat.le_succ (f p))
      have hab : a < b := by
        by_contra! hba
        exact (not_lt_of_ge (Nat.mul_le_mul hba hVU)) h
      have hcut := Nat.mul_le_mul_left (2*(k+1)) hb
      have hg := tail_loss s f (2*b*(k+1)) (fun p hp => by
        have hn : ¬ f p ≤ T := fun h => hex ⟨p,hp,h⟩
        dsimp [T] at hn
        nlinarith only [hn,hcut])
      change 2*b*(k+1)*U ≤ 2*b*(k+1)*V+s.card*U at hg
      have hcancel : (k+1)*(2*b*U) ≤ (k+1)*(2*b*V+U) := by
        nlinarith only [hg,Nat.mul_le_mul_right U hk]
      have h2 := Nat.le_of_mul_le_mul_left hcancel (Nat.succ_pos k)
      have h3 := Nat.mul_le_mul_right U (show a+1 ≤ b from hab)
      have hd := Nat.sub_add_cancel (Nat.le_of_lt h)
      apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left 2 ((T+1)*C)))
      nlinarith only [h2,h3,hd]


private lemma product_loss (P : Finset ℕ) (f : ℕ → ℕ) :
    1 - ∏ p ∈ P, ((f p:ℚ)/((f p:ℚ)+1)) ≤ ∑ p ∈ P, (1/((f p:ℚ)+1)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp,Finset.sum_insert hp]
    have U : ∏ q ∈ P, ((f q:ℚ)/((f q:ℚ)+1)) ≤ 1 := Finset.prod_le_one (fun _ _ => wt_nonneg _) (fun _ _ => wt_le _)
    have one : 1-((f p:ℚ)/((f p:ℚ)+1)) = 1/((f p:ℚ)+1) := by
      field_simp
      ring
    nlinarith only [ih,one,mul_nonneg (sub_nonneg.mpr U) (sub_nonneg.mpr (wt_le (f p)))]

private lemma sum_cut (P : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) (xp : 0<x)
    (hx : ∀ p ∈ P, x ≤ f p + 1) :
    ∑ p ∈ P, (1/((f p:ℚ)+1)) ≤ (P.card:ℚ)/x := by
  calc
    _ ≤ ∑ _ ∈ P, (1/(x:ℚ)) := Finset.sum_le_sum fun p hp =>
      one_div_le_one_div_of_le (by exact_mod_cast xp) (by exact_mod_cast hx p hp)
    _ = _ := by simp [div_eq_mul_inv]

/-- Removing one class of primes adds the bounds for the two remaining sums. -/
private lemma split_sum (P A : Finset ℕ) (s : A ⊆ P) (g : ℕ → ℚ) {a b : ℚ}
    (hA : ∑ p ∈ A, g p ≤ a) (hB : ∑ p ∈ P \ A, g p ≤ b) :
    ∑ p ∈ P, g p ≤ a+b := by
  linarith only [Finset.sum_sdiff s (f := g),hA,hB]

private lemma count_cut (P : Finset ℕ) (f : ℕ → ℕ) {k D : ℕ} (dp : 0<D) (kp : 0<k)
    (size : P.card ≤ k) (lo : ∀ p ∈ P, D*k ≤ f p+1) :
    ∑ p ∈ P, 1/((f p:ℚ)+1) ≤ 1/(D:ℚ) := by
  have h := sum_cut P f (D*k) (Nat.mul_pos dp kp) lo
  apply h.trans
  rw [Nat.cast_mul]
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast dp)).mpr
  have v := Nat.mul_le_mul_right D size
  exact_mod_cast (by simpa [mul_comm] using v : P.card*D ≤ 1*(D*k))

/-- Distinct repeated bases beyond D cost at most 1/D, irrespective of their number. -/
private lemma square_sum (P : Finset ℕ) (f : ℕ → ℕ) :
    ∀ D : ℕ, 0 < D → (∀ p ∈ P, D < p ∧ p^2 ≤ f p) →
    ∑ p ∈ P, 1/((f p:ℚ)+1) ≤ 1/(D:ℚ) := by
  induction P using Finset.strongInductionOn
  rename_i P ih
  intro D dp cond
  by_cases ne : P.Nonempty
  · let p := P.min' ne
    have mem : p ∈ P := P.min'_mem ne
    obtain ⟨lo,sq⟩ := cond p mem
    have tail := ih (P.erase p) (Finset.erase_ssubset mem) p (by omega) (by
      intro r hr
      obtain ⟨neq,rm⟩ := Finset.mem_erase.mp hr
      have le := P.min'_le r rm
      exact ⟨lt_of_le_of_ne le (Ne.symm neq),(cond r rm).2⟩)
    rw [← Finset.add_sum_erase P _ mem]
    have s : (p:ℚ)^2 ≤ f p := by exact_mod_cast sq
    have d : (D:ℚ)+1 ≤ p := by exact_mod_cast lo
    have pp : (0:ℚ)<p := by exact_mod_cast dp.trans lo
    have dd : (0:ℚ)<D := by exact_mod_cast dp
    have part : 1/((f p:ℚ)+1) + 1/(p:ℚ) ≤ 1/(D:ℚ) := by
      apply le_trans (b := 1/((p:ℚ)^2+1) + 1/p)
      · exact add_le_add_left (one_div_le_one_div_of_le (by positivity) (add_le_add_left s 1)) _
      · field_simp
        nlinarith only [mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ (p:ℚ)^2+p+1 by positivity),pp.le]
    linarith only [part,tail]
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]



private theorem head_gap (k : ℕ) : ∃ δ : ℚ, 0 < δ ∧
    ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k →
    (1/2 : ℚ) < ∏ p ∈ s, ((f p:ℚ)/((f p:ℚ)+1)) →
    1/2 + δ ≤ ∏ p ∈ s, ((f p:ℚ)/((f p:ℚ)+1)) := by
  obtain ⟨C,hC⟩ := separation k 2
  refine ⟨1/(2*((C:ℚ)+1)),by positivity,?_⟩
  intro s f hk
  let u := ∏ p ∈ s, (f p + 1)
  let v := ∏ p ∈ s, f p
  have up : 0 < u := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have uq : (0:ℚ) < u := by exact_mod_cast up
  have eq : (∏ p ∈ s, ((f p:ℚ)/((f p:ℚ)+1))) = (v:ℚ)/u := by
    simp [u,v,Finset.prod_div_distrib]
  rw [eq]
  intro gt
  have gt' := (lt_div_iff₀ uq).mp gt
  have h : u < 2*v := by exact_mod_cast (show (u:ℚ) < 2*v by linarith)
  have sep := hC s f 1 2 hk (by decide) (by decide) (by simpa [u,v] using h)
  change u ≤ C*(2*v-1*u) at sep
  simp only [one_mul] at sep
  have qsep : (u:ℚ) ≤ (C:ℚ)*(2*(v:ℚ)-u) := by
    have q := (Nat.cast_le (α:=ℚ)).mpr sep
    simpa only [Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_ofNat] using q
  have hCpos : (0:ℚ) < (C:ℚ)+1 := by positivity
  rw [le_div_iff₀ uq]
  field_simp
  nlinarith only [qsep,gt']

/-- Splitting at D*m, the contribution from m < p ≤ D*m is bounded by
π(D*m)/m, and the remaining primes contribute at most 1/D. -/
private theorem prime_density (D : ℕ) (dp : 0 < D) : ∃ M : ℕ, ∀ m ≥ M,
    D * Nat.primeCounting (D*m) ≤ m := by
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε:=1) zero_lt_one)
  obtain ⟨M,hM⟩ := exists_nat_gt (max X (Real.exp ((Real.log 4 + 1)*(D:ℝ)^2)))
  refine ⟨M,fun m hm => ?_⟩
  let t := D*m
  have mt : m ≤ t := by simpa [t] using Nat.mul_le_mul_right m dp
  have mt' : (M:ℝ) ≤ t := by exact_mod_cast hm.trans mt
  have hx : X ≤ (t:ℝ) := (le_max_left ..).trans (hM.le.trans mt')
  have he : Real.exp ((Real.log 4 + 1)*(D:ℝ)^2) < t :=
    (le_max_right ..).trans_lt (hM.trans_le mt')
  have tp : (0:ℝ) < t := (Real.exp_pos _).trans he
  have hl := (Real.lt_log_iff_exp_lt tp).mpr he
  have logpos : 0 < Real.log (t:ℝ) := by
    have : 0 ≤ (Real.log 4 + 1)*(D:ℝ)^2 := by positivity
    linarith
  have count := hX (t:ℝ) hx
  rw [Nat.floor_natCast] at count
  have bound := (le_div_iff₀ logpos).mp count
  have tm : (t:ℝ) = (D:ℝ)*m := by simp [t]
  have dm : (0:ℝ) < D := by exact_mod_cast dp
  have res : (D:ℝ)*(Nat.primeCounting t:ℝ) ≤ m := by
    apply le_of_mul_le_mul_right (a:=Real.log (t:ℝ)) _ logpos
    nlinarith only [mul_le_mul_of_nonneg_left bound dm.le,
      mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg m),tm,
      show (Real.log 4+1)*(D:ℝ)*t = (Real.log 4+1)*(D:ℝ)^2*m by rw [tm]; ring]
  exact_mod_cast res

private theorem far_sum {P : Finset ℕ} {m D : ℕ} (dp : 0<D)
    (sz : P.card ≤ m) (pr : ∀ p ∈ P, p.Prime)
    (hd : D * Nat.primeCounting (D*m) ≤ m) :
    ∑ p ∈ P.filter (m < ·), 1/((p:ℚ)+1) ≤ 1/(D:ℚ)+1/D := by
  let F := P.filter (m < ·)
  let L := F.filter (· ≤ D*m)
  apply split_sum F L (Finset.filter_subset _ _) (fun p => 1/((p:ℚ)+1))
  · let k := Nat.primeCounting (D*m)
    by_cases kz : k=0
    · have sub : L ⊆ Nat.primesLE (D*m) := fun p h => Nat.mem_primesLE.mpr
          ⟨(Finset.mem_filter.mp h).2,pr p (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1⟩
      have z := Finset.card_le_card sub
      rw [Nat.primesLE_card_eq_primeCounting] at z
      change L.card ≤ k at z
      simp [Finset.card_eq_zero.mp (by omega : L.card = 0)]
    · apply count_cut L id dp (Nat.pos_of_ne_zero kz)
      · have sub : L ⊆ Nat.primesLE (D*m) := fun p h => Nat.mem_primesLE.mpr
            ⟨(Finset.mem_filter.mp h).2,pr p (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1⟩
        simpa [k] using Finset.card_le_card sub
      · intro p hp
        exact hd.trans (by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2; dsimp; omega)
  · by_cases mz : m=0
    · have : P=∅ := Finset.card_eq_zero.mp (by omega)
      simp [F,L,this]
    · apply count_cut _ id dp (Nat.pos_of_ne_zero mz)
      · exact (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.filter_subset _ _))).trans sz
      · intro p hp
        obtain ⟨pf,pl⟩ := Finset.mem_sdiff.mp hp
        have : D*m < p := lt_of_not_ge fun le => pl (Finset.mem_filter.mpr ⟨pf,le⟩)
        dsimp; omega

private theorem repeated_sum {n D : ℕ} (dp : 0 < D) (T : Finset ℕ)
    (sub : T ⊆ (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) (cut : ∀ p ∈ T, D*(D+1) < p^n.factorization p) :
    ∑ p ∈ T, 1/(((p^n.factorization p : ℕ):ℚ)+1) ≤ 1/(D:ℚ)+1/D := by
  let f := fun p : ℕ => p ^ n.factorization p
  let L := T.filter (· ≤ D)
  apply split_sum T L (Finset.filter_subset _ _) (fun p => 1/((f p:ℚ)+1))
  · apply count_cut L f dp (Nat.succ_pos D)
    · have ss : L ⊆ Finset.range (D+1) := fun _ h =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2)
      simpa using Finset.card_le_card ss
    · intro p h
      exact (cut p (Finset.mem_filter.mp h).1).le.trans (Nat.le_succ _)
  · apply square_sum _ f D dp
    intro p h
    obtain ⟨pm,pl⟩ := Finset.mem_sdiff.mp h
    obtain ⟨pf,_,ex⟩ := Finset.mem_filter.mp (sub pm)
    obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp pf
    have ep := pr.factorization_pos_of_dvd nz dv
    exact ⟨lt_of_not_ge fun le => pl (Finset.mem_filter.mpr ⟨pm,le⟩),
      Nat.pow_le_pow_right pr.pos (by omega)⟩

private theorem all_weights {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (((p^n.factorization p:ℕ):ℚ)/(((p^n.factorization p:ℕ):ℚ)+1))) = 1/2 := by
  open OMA.R_Erdos1052_erdos_1052_R2 in
    have prod := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
    have num := prod_primeFactors_pow_self hn.2.ne'
    have denom : (∏ p ∈ n.primeFactors, (((p^n.factorization p:ℕ):ℚ)+1)) = 2*(n:ℚ) := by
      exact_mod_cast (by simpa only [Nat.add_comm 1] using prod :
        (∏ p ∈ n.primeFactors, (p^n.factorization p+1)) = 2*n)
    simp only [Finset.prod_div_distrib,denom,← Nat.cast_prod,num]
    have pos : (0:ℚ)<n := by exact_mod_cast hn.2
    field_simp

/-- A uniform count bound in each fixed initial interval. The threshold B
may depend on the endpoint A. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ k : ℕ, ∀ A : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      (P.filter (· ≤ A)).card ≤ k

/-- The reciprocal sum on (A,m] is small beyond a threshold. The cutoff A
and the threshold B may both depend on the requested accuracy. -/
def H2 : Prop :=
  ∀ c D : ℕ, 0 < D → ∃ A B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      ∑ p ∈ P.filter (fun p => A < p ∧ p ≤ m), (1 / ((p : ℚ) + 1)) ≤ 1 / (D : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1.H1 := by
  classical
  intro localCount middle c
  obtain ⟨k,hk⟩ := localCount c
  obtain ⟨δ,δpos,gap⟩ := head_gap (k+c.primeFactors.card+1)
  obtain ⟨D,hD⟩ := exists_nat_gt (5/δ)
  have dp : 0 < D := by
    exact_mod_cast ((by positivity : (0:ℚ)<5/δ).trans hD)
  obtain ⟨M,hM⟩ := prime_density D dp
  obtain ⟨A,B,mid⟩ := middle c D dp
  obtain ⟨C,loc⟩ := hk A
  let K := M+B+C+D*(D+1)
  refine ⟨K,?_⟩
  intro n hn hs
  dsimp only
  intro U hu hc pre ne
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := R \ U
  let kept := n.primeFactors \ T
  let m := kept.card
  change m ≤ K ∨ ∃ p ∈ T, p^n.factorization p ≤ K
  by_contra! bad
  obtain ⟨big,far⟩ := bad
  have restrict (b : ℕ) (hb : b ≤ K) : b < m ∧ ∀ p ∈ T, b < p^n.factorization p :=
    ⟨hb.trans_lt big,fun p hp => hb.trans_lt (far p hp)⟩
  let weight (z : ℕ) : ℚ := (z:ℚ)/((z:ℚ)+1)
  let L := P.filter (A < ·)
  let tail := T ∪ L
  let S := n.primeFactors \ tail
  let f := fun p : ℕ => p ^ n.factorization p
  let g := fun p : ℕ => 1/((f p:ℚ)+1)
  have simpleMem (p : ℕ) (h : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p=1 :=
    Finset.mem_filter.mp h
  have Ps : P ⊆ kept := by
    intro p h
    exact Finset.mem_sdiff.mpr ⟨(simpleMem p h).1,fun ht =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2.2 (simpleMem p h).2.2⟩
  have Ts : T ⊆ n.primeFactors := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have tails : tail ⊆ n.primeFactors := Finset.union_subset Ts fun p h =>
    (simpleMem p (Finset.mem_filter.mp h).1).1
  have ueq : c.primeFactors = U := by
    rw [← hc]
    exact OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart (hu.trans (Finset.filter_subset _ _))
  have cf := restrict C (by dsimp [K]; omega)
  have small := loc n hn hs U hu hc pre ne cf.1 cf.2
  have ss : S ⊆ insert 2 (U ∪ P.filter (· ≤ A)) := by
    intro p h
    obtain ⟨pf,out⟩ := Finset.mem_sdiff.mp h
    by_cases two : p=2
    · exact Finset.mem_insert.mpr (Or.inl two)
    apply Finset.mem_insert_of_mem
    by_cases ex : n.factorization p=1
    · have pm : p ∈ P := Finset.mem_filter.mpr ⟨pf,two,ex⟩
      have le : p ≤ A := le_of_not_gt fun gt => out
        (Finset.mem_union_right T (Finset.mem_filter.mpr ⟨pm,gt⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm,le⟩)
    · apply Finset.mem_union_left
      by_contra pu
      exact out (Finset.mem_union_left L (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨pf,two,ex⟩,pu⟩))
  have sz : S.card ≤ k+c.primeFactors.card+1 := by
    have card := (Finset.card_le_card ss).trans (Finset.card_insert_le ..)
    have unionbd := Finset.card_union_le U (P.filter (· ≤ A))
    change (P.filter (· ≤ A)).card ≤ k at small
    rw [ueq]
    omega
  have wpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < weight (f p) := by
    have fp : 0 < f p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    unfold weight
    positivity
  let h := ∏ p ∈ S, weight (f p)
  let t := ∏ p ∈ tail, weight (f p)
  have bal : h*t = 1/2 := by
    dsimp only [h,t,S]
    rw [Finset.prod_sdiff tails]
    exact all_weights hn
  have hpos : 0 < h := Finset.prod_pos fun p hp => wpos p (Finset.mem_sdiff.mp hp).1
  have hle : h ≤ 1 := Finset.prod_le_one (fun _ _ => wt_nonneg _) (fun _ _ => wt_le _)
  have tlt : t < 1 := by
    have neq : tail.Nonempty := ne.mono (Finset.subset_union_left (s₂:=L))
    simpa [t] using Finset.prod_lt_prod_of_nonempty (fun p hp => wpos p (tails hp))
      (fun p (_ : p ∈ tail) => wt_lt (f p)) neq
  have lower := gap S f sz (show 1/2 < h by
    rw [← bal]; exact (mul_lt_mul_of_pos_left tlt hpos).trans_eq (mul_one h))
  have rs := repeated_sum dp T Finset.sdiff_subset (fun p hp =>
    (show D*(D+1) ≤ K by dsimp [K]; omega).trans_lt (far p hp))
  have dens := hM m (by dsimp [K] at big; omega)
  have fs := far_sum dp (Finset.card_le_card Ps) (fun p hp =>
    Nat.prime_of_mem_primeFactors (simpleMem p hp).1) dens
  let I := P.filter (fun p => A < p ∧ p ≤ m)
  have Is : I ⊆ L := fun p hp => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩
  have fs' : L \ I ⊆ P.filter (m < ·) := by
    intro p hp
    obtain ⟨pl,pi⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨pm,gt⟩ := Finset.mem_filter.mp pl
    exact Finset.mem_filter.mpr ⟨pm,lt_of_not_ge fun le => pi (Finset.mem_filter.mpr ⟨pm,gt,le⟩)⟩
  have bf := restrict B (by dsimp [K]; omega)
  have med := mid n hn hs U hu hc pre ne bf.1 bf.2
  have ls : ∑ p ∈ L, g p ≤ 1/(D:ℚ)+(1/D+1/D) := by
    have eq : ∑ p ∈ L, g p = ∑ p ∈ L, 1/((p:ℚ)+1) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [g,f,(simpleMem p (Finset.mem_filter.mp hp).1).2.2,pow_one]
    rw [eq]
    exact split_sum L I Is _ med ((Finset.sum_le_sum_of_subset_of_nonneg fs' (by intros; positivity)).trans fs)
  have disj : Disjoint T L := Finset.disjoint_left.mpr fun p pt pl =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp pt).1).2.2
      (simpleMem p (Finset.mem_filter.mp pl).1).2.2
  have loss := product_loss tail f
  change 1-t ≤ ∑ p ∈ T ∪ L, g p at loss
  rw [Finset.sum_union disj] at loss
  change ∑ p ∈ T, g p ≤ _ at rs
  change 1/2 + δ ≤ h at lower
  have err : 5/(D:ℚ) < δ := by
    apply (div_lt_iff₀ (by exact_mod_cast dp)).mpr
    linarith only [(div_lt_iff₀ δpos).mp hD]
  have scale : (5:ℚ)/D = 1/D+1/D+1/D+1/D+1/D := by ring
  nlinarith only [bal,lower,loss,rs,ls,err,scale,
    mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr tlt.le)]


end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3
