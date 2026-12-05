import OMAStatements.S_oeis_a070237

/-!
Every exceptional integer greater than one has the form n = s²m with m squarefree,
s ≥ 2, and n/φ(n) ≥ s². Under the normalized weights n^(-σ), the tenth moment
of n/φ(n) bounds the contribution from s ≥ 3 by 133/1000000.

For s = 2, condition on the odd primes up to 73 and bound the remaining factors
by their 200th moment. The finite sum over the small primes contributes at most
224/100000 in the limit as σ decreases to one. The two bounds add to less than
1/421. If a(j)/j tended to 420, eventually a(j) ≤ 421j, contradicting this
upper bound by comparison with the Dirichlet series of the positive integers.
-/

open Finset
open OMA.S_oeis_a070237
namespace CoreBound
noncomputable section

theorem core_square_mul (s m : ℕ) (hs : 0 < s) (hm : Squarefree m) :
    core (s^2*m) = m := by
  classical
  have hm0 : m ≠ 0 := hm.ne_zero
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hk0 : s^2*m ≠ 0 := mul_ne_zero (pow_ne_zero _ hs0) hm0
  unfold core
  have hset : (s^2*m).primeFactors.filter (fun p => Odd (padicValNat p (s^2*m))) = m.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hodd⟩ := Finset.mem_filter.mp hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      letI : Fact p.Prime := ⟨hpp⟩
      by_contra hn
      have hnd : ¬ p ∣ m := by
        intro hd
        exact hn ((Nat.mem_primeFactors).2 ⟨hpp, hd, hm0⟩)
      have hval : padicValNat p m = 0 := padicValNat.eq_zero_of_not_dvd hnd
      rw [padicValNat.mul (pow_ne_zero _ hs0) hm0, padicValNat.pow, hval] at hodd
      rcases hodd with ⟨v,hv⟩
      omega
    · intro hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
      letI : Fact p.Prime := ⟨hpp⟩
      have hval : padicValNat p m = 1 := by
        rw [← Nat.factorization_def m hpp]
        exact Nat.factorization_eq_one_of_squarefree hm hpp hpm
      apply Finset.mem_filter.mpr
      constructor
      · exact (Nat.mem_primeFactors).2 ⟨hpp, dvd_mul_of_dvd_right hpm _, hk0⟩
      · rw [padicValNat.mul (pow_ne_zero _ hs0) hm0, padicValNat.pow, hval]
        exact ⟨padicValNat p s, by omega⟩
  rw [hset, Nat.prod_primeFactors_of_squarefree hm]
theorem not_squarefree_of_member (k : ℕ) (hk : 1 < k) (h : IsA070237 k) : ¬ Squarefree k := by
  intro hsq
  have hcore : core k = k := by simpa using core_square_mul 1 k (by decide) hsq
  have hlt : (0:ℤ) < (core k : ℤ) - (Nat.totient k : ℤ) := by
    rw [hcore]
    have hh : (Nat.totient k : ℤ) < (k : ℤ) := by exact_mod_cast Nat.totient_lt k hk
    omega
  have hsign := Int.sign_eq_one_of_pos hlt
  have hmu := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
  apply h.2
  rw [hsign, hmu]
  norm_num

theorem totient_le_core (k : ℕ) (hk : 1 < k) (h : IsA070237 k) : Nat.totient k ≤ core k := by
  have hsq := not_squarefree_of_member k hk h
  have hmu := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
  by_contra! hlt
  have hi : (core k : ℤ) - (Nat.totient k : ℤ) < 0 := by
    have hh : (core k : ℤ) < (Nat.totient k : ℤ) := by exact_mod_cast hlt
    omega
  have hsign := Int.sign_eq_neg_one_of_neg hi
  apply h.2
  rw [hsign, hmu]
  norm_num

theorem decomposition (k : ℕ) (hk : 1 < k) (h : IsA070237 k) :
    ∃ s m : ℕ, 2 ≤ s ∧ 0 < m ∧ Squarefree m ∧ k = s^2*m ∧ s^2 * Nat.totient k ≤ k := by
  obtain ⟨m,s,hm,hs,heq,hsq⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < k)
  have hnonsq := not_squarefree_of_member k hk h
  have hs2 : 2 ≤ s := by
    by_contra! hslt
    have hs1 : s = 1 := by omega
    subst s
    simp only [one_pow, one_mul] at heq
    exact hnonsq (heq ▸ hsq)
  have hcore : core k = m := by rw [← heq]; exact core_square_mul s m hs hsq
  have hphi : Nat.totient k ≤ m := by simpa [hcore] using totient_le_core k hk h
  refine ⟨s,m,hs2,hm,hsq,heq.symm,?_⟩
  calc
    s^2 * Nat.totient k ≤ s^2 * m := Nat.mul_le_mul_left (s^2) hphi
    _ = k := heq

end
end CoreBound

namespace CoreTotient

noncomputable def factor (p : ℕ) : ℝ := (p : ℝ) / (p - 1 : ℝ)
noncomputable def ratio (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, factor p

lemma factor_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ factor p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold factor
  apply (le_div_iff₀ (by linarith)).2
  linarith

lemma ratio_mul_phi (n : ℕ) : ratio n * n.totient = n := by
  have h : (n.totient : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      n * ∏ p ∈ n.primeFactors, ((p-1 : ℕ) : ℝ) := by
    have hc := congrArg (fun k : ℕ => (k : ℝ)) (Nat.totient_mul_prod_primeFactors n)
    simpa only [Nat.cast_mul, Nat.cast_prod] using hc
  have clear (p : ℕ) (hp : p ∈ n.primeFactors) : ((p-1:ℕ):ℝ) = (p:ℝ)-1 :=
    by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hprod : (∏ p ∈ n.primeFactors, ((p:ℝ)-1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  simp only [ratio, factor, Finset.prod_div_distrib]
  rw [div_mul_eq_mul_div, div_eq_iff hprod]
  convert h using 1
  · ring
  · rw [Finset.prod_congr rfl (fun p hp => clear p hp)]

lemma ratio_mul_le (s m : ℕ) (hs : s ≠ 0) (hm : m ≠ 0) :
    ratio (s^2*m) ≤ ratio s * ratio m := by
  unfold ratio
  rw [Nat.primeFactors_mul (pow_ne_zero _ hs) hm, Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
  rw [← Finset.prod_union_inter]
  apply le_mul_of_one_le_right
  · apply Finset.prod_nonneg
    intro p hp
    rcases Finset.mem_union.mp hp with h | h <;> exact zero_le_one.trans (factor_ge_one (Nat.prime_of_mem_primeFactors h))
  · exact Finset.one_le_prod (fun p hp => factor_ge_one (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1))

lemma ratio_four_mul (m : ℕ) (hm : m ≠ 0) :
    ratio (4*m) = 2 * ∏ p ∈ m.primeFactors.erase 2, factor p := by
  have h : (4:ℕ).primeFactors = {2} := Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two
  unfold ratio
  rw [Nat.primeFactors_mul (by decide : (4:ℕ) ≠ 0) hm, h, Finset.singleton_union]
  rw [← Finset.mul_prod_erase _ factor (Finset.mem_insert_self 2 m.primeFactors), Finset.erase_insert_eq_erase]
  norm_num [factor]

lemma square_part_threshold (s m : ℕ) (hs : 0 < s) (hm : 0 < m)
    (h : s^2 * (s^2*m).totient ≤ s^2*m) :
    (s:ℝ)^2 ≤ ratio (s^2*m) := by
  have hz := Nat.totient_pos.mpr (Nat.mul_pos (pow_pos hs 2) hm)
  have hz' : 0 < ((s^2*m).totient : ℝ) := by exact_mod_cast hz
  apply (le_of_mul_le_mul_right ?_ hz')
  rw [ratio_mul_phi]
  exact_mod_cast h


/-- Markov majorant for an exception with square divisor s². -/
lemma large_weight {s m : ℕ} (hs : 0 < s) (hm : 0 < m)
    (h : (s:ℝ)^2 ≤ ratio (s^2*m)) :
    1 ≤ (1 / ((s:ℝ)^10 * (s.totient : ℝ)^10)) * ratio m ^ 10 := by
  have hφ : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have he := h.trans (ratio_mul_le s m hs.ne' hm.ne')
  have hmul := mul_le_mul_of_nonneg_right he hφ.le
  have hsφ := ratio_mul_phi s
  have h1 : (s:ℝ) * s.totient ≤ ratio m := by
    apply le_of_mul_le_mul_left (a := (s:ℝ)) _ hs'
    calc
      _ = (s:ℝ)^2 * s.totient := by ring
      _ ≤ _ := hmul
      _ = (s:ℝ) * ratio m := by rw [← hsφ]; ring
  have h10 := pow_le_pow_left₀ (show 0 ≤ (s:ℝ) * s.totient by positivity) h1 10
  rw [mul_pow] at h10
  rw [one_div_mul_eq_div]
  exact (one_le_div (by positivity)).2 h10

lemma four_weight {m : ℕ} (hm : 0 < m) (h : (2:ℝ)^2 ≤ ratio (4*m)) :
    2 ≤ ∏ p ∈ m.primeFactors.erase 2, factor p := by
  rw [ratio_four_mul m hm.ne'] at h
  linarith

end CoreTotient

namespace CoreTotient
open Set

set_option maxHeartbeats 600000 in
/-- The sum of the weights of a covered set is bounded by the sum of the individual masses. -/
theorem cover_mass {ι : Type*} {w : ℕ → ℝ} (wpos : ∀ n, 0 ≤ w n) (ws : Summable w)
    (E : Set ℕ) (A : ι → Set ℕ) (cover : ∀ n ∈ E, ∃ i, n ∈ A i)
    (finiteTotal : Summable (fun i => ∑' n, (A i).indicator w n)) :
    (∑' n, E.indicator w n) ≤ ∑' i, ∑' n, (A i).indicator w n := by
  classical
  let F : ι × ℕ → ℝ := fun z => (A z.1).indicator w z.2
  have hpos (z : ι × ℕ) : 0 ≤ F z := Set.indicator_nonneg (fun i _ => wpos i) _
  have hs : Summable F := (summable_prod_of_nonneg hpos).2 ⟨fun i => ws.indicator _, finiteTotal⟩
  have hf : Summable (fun n => ∑' i, F (i,n)) := hs.prod_symm.prod
  calc
    (∑' n, E.indicator w n) ≤ ∑' n, ∑' i, F (i,n) := by
      apply (ws.indicator E).tsum_le_tsum _ hf
      intro n
      by_cases hn : n ∈ E
      · obtain ⟨i, hi⟩ := cover n hn
        rw [Set.indicator_of_mem hn]
        have he : w n = F (i,n) := (Set.indicator_of_mem hi w).symm
        rw [he]
        exact (hs.prod_symm.prod_factor n).le_tsum i (fun j _ => hpos (j,n))
      · rw [Set.indicator_of_notMem hn]
        exact tsum_nonneg fun i => hpos (i,n)
    _ = _ := by
      let G : ι → ℕ → ℝ := fun i n => F (i,n)
      have eqn := (show Summable (Function.uncurry G) from hs).tsum_comm
      exact eqn

/-- Multiplication by a fixed positive integer reindexes any event. -/
theorem multiple_mass (w : ℕ → ℝ) (mul : ∀ a b, w (a*b) = w a * w b)
    {d : ℕ} (hd : d ≠ 0) (E : Set ℕ) :
    (∑' n, ((fun m => d*m) '' E).indicator w n) = w d * ∑' m, E.indicator w m := by
  classical
  let f : ℕ → ℕ := fun m => d*m
  have hf : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h
  have supp : Function.support ((f '' E).indicator w) ⊆ Set.range f := by
    intro n hn
    by_contra h
    exact hn (Set.indicator_of_notMem (fun hi => h ((Set.image_subset_range _ _) hi)) w)
  rw [← hf.tsum_eq supp, ← tsum_mul_left]
  apply tsum_congr
  intro m
  by_cases h : m ∈ E
  · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ h), Set.indicator_of_mem h]; exact mul d m
  · rw [Set.indicator_of_notMem (fun hi => h (hf.mem_set_image.mp hi)), Set.indicator_of_notMem h, mul_zero]

end CoreTotient

open scoped BigOperators
namespace DirichletProb
noncomputable def weight (σ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ (-σ)
noncomputable def mass (σ : ℝ) (A : Set ℕ) : ℝ :=
  ∑' n, A.indicator (weight σ) n
lemma weight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ weight σ n := by
  simp only [weight]
  split_ifs <;> positivity
lemma weight_mul (σ : ℝ) (m n : ℕ) :
    weight σ (m*n) = weight σ m * weight σ n := by
  by_cases hm : m = 0
  · simp [hm, weight]
  by_cases hn : n = 0
  · simp [hn, weight]
  simp only [weight, mul_ne_zero hm hn, hm, hn, ↓reduceIte, Nat.cast_mul]
  exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
lemma weight_summable {σ : ℝ} (hσ : 1 < σ) : Summable (weight σ) := by
  have h := Real.summable_nat_rpow.mpr (show -σ < -1 by linarith)
  apply h.congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [weight, Real.zero_rpow (by linarith : -σ ≠ 0)]
  · simp [weight, hn]
lemma weight_one (σ : ℝ) : weight σ 1 = 1 := by simp [weight]
lemma mass_univ_pos {σ : ℝ} (hσ : 1 < σ) : 0 < mass σ Set.univ := by
  have h := (weight_summable hσ).le_tsum 1 (fun n _ ↦ weight_nonneg σ n)
  simp only [weight_one] at h
  simpa [mass] using lt_of_lt_of_le zero_lt_one h

lemma mass_dvd (σ : ℝ) {d : ℕ} (hd : d ≠ 0) :
    mass σ {n | d ∣ n} = weight σ d * mass σ Set.univ := by
  classical
  have hi : Function.Injective (fun n : ℕ ↦ d*n) := by
    intro a b h
    exact mul_left_cancel₀ hd h
  have hr : Function.support ({n : ℕ | d ∣ n}.indicator (weight σ)) ⊆
      Set.range (fun n : ℕ ↦ d*n) := by
    intro n hn
    have hn' : d ∣ n := by
      by_contra h
      simp [Function.mem_support, h] at hn
    obtain ⟨k, hk⟩ := hn'
    exact ⟨k, by simpa [Nat.mul_comm] using hk.symm⟩
  have h := hi.tsum_eq hr
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, dvd_mul_right, ↓reduceIte] at h
  simp only [mass, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_univ, ↓reduceIte] 
  rw [← h]
  simp_rw [weight_mul, tsum_mul_left]


lemma mass_diff {σ : ℝ} (hσ : 1 < σ) (A B : Set ℕ) (hBA : B ⊆ A) :
    mass σ (A \ B) = mass σ A - mass σ B := by
  classical
  unfold mass
  rw [← Summable.tsum_sub ((weight_summable hσ).indicator A)
    ((weight_summable hσ).indicator B)]
  apply tsum_congr
  intro n
  by_cases hnA : n ∈ A <;> by_cases hnB : n ∈ B
  · simp [hnA, hnB]
  · simp [hnA, hnB]
  · exact (hnA (hBA hnB)).elim
  · simp [hnA, hnB]






def localState (p r n : ℕ) : Prop :=
  if r = 0 then ¬ p ∣ n else if r = 1 then p ∣ n ∧ ¬ p^2 ∣ n else p^2 ∣ n

noncomputable def localFactor (σ : ℝ) (p r : ℕ) : ℝ :=
  if r = 0 then 1 - weight σ p
  else if r = 1 then weight σ p - weight σ (p^2)
  else weight σ (p^2)

def cylinder {ι : Type*} (q r : ι → ℕ) (s : Finset ι) (d : ℕ) : Set ℕ :=
  {n | d ∣ n ∧ ∀ i ∈ s, localState (q i) (r i) n}

lemma cylinder_mass {ι : Type*} [DecidableEq ι] (σ : ℝ) (hσ : 1 < σ)
    (q r : ι → ℕ) : ∀ (s : Finset ι) (d : ℕ), d ≠ 0 →
      (∀ i ∈ s, q i ≠ 0) →
      (∀ i ∈ s, Nat.Coprime d (q i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (q i) (q j)) →
      mass σ (cylinder q r s d) =
        weight σ d * (∏ i ∈ s, localFactor σ (q i) (r i)) * mass σ Set.univ := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    intro d hd _ _ _
    simpa [cylinder] using mass_dvd σ hd
  | @insert a s ha ih =>
    intro d hd hz hc hp
    have hza : q a ≠ 0 := hz a (by simp)
    have hda : Nat.Coprime d (q a) := hc a (by simp)
    have hzs : ∀ i ∈ s, q i ≠ 0 := fun i hi ↦ hz i (by simp [hi])
    have hcs : ∀ i ∈ s, Nat.Coprime d (q i) := fun i hi ↦ hc i (by simp [hi])
    have hps : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (q i) (q j) :=
      fun i hi j hj hij ↦ hp i (by simp [hi]) j (by simp [hj]) hij
    have hqa : ∀ i ∈ s, Nat.Coprime (q a) (q i) := by
      intro i hi
      exact hp a (by simp) i (by simp [hi]) (fun h ↦ ha (h ▸ hi))
    have hcs1 : ∀ i ∈ s, Nat.Coprime (d*q a) (q i) :=
      fun i hi ↦ (hcs i hi).mul_left (hqa i hi)
    have hcs2 : ∀ i ∈ s, Nat.Coprime (d*q a^2) (q i) := by
      intro i hi
      exact (hcs i hi).mul_left ((Nat.coprime_pow_left_iff (by omega) _ _).2 (hqa i hi))
    have hiff1 (n : ℕ) : d*q a ∣ n ↔ d ∣ n ∧ q a ∣ n := by
      constructor
      · intro h
        exact ⟨dvd_trans (dvd_mul_right d (q a)) h, dvd_trans (dvd_mul_left (q a) d) h⟩
      · rintro ⟨h1,h2⟩
        exact hda.mul_dvd_of_dvd_of_dvd h1 h2
    have hiff2 (n : ℕ) : d*q a^2 ∣ n ↔ d ∣ n ∧ q a^2 ∣ n := by
      have hda2 : Nat.Coprime d (q a^2) :=
        (Nat.coprime_pow_right_iff (by omega) _ _).2 hda
      constructor
      · intro h
        exact ⟨dvd_trans (dvd_mul_right d _) h, dvd_trans (dvd_mul_left _ d) h⟩
      · rintro ⟨h1,h2⟩
        exact hda2.mul_dvd_of_dvd_of_dvd h1 h2
    have hpow : ∀ n : ℕ, q a^2 ∣ n → q a ∣ n := by
      intro n hn
      exact dvd_trans (dvd_pow_self (q a) (by omega)) hn
    have hsub1 : cylinder q r s (d*q a) ⊆ cylinder q r s d := by
      intro n hn
      exact ⟨(hiff1 n).mp hn.1 |>.1, hn.2⟩
    have hsub2 : cylinder q r s (d*q a^2) ⊆ cylinder q r s (d*q a) := by
      intro n hn
      exact ⟨(hiff1 n).mpr ⟨((hiff2 n).mp hn.1).1, hpow n ((hiff2 n).mp hn.1).2⟩, hn.2⟩
    by_cases hr0 : r a = 0
    · have heq : cylinder q r (insert a s) d =
          cylinder q r s d \ cylinder q r s (d*q a) := by
        ext n
        simp only [cylinder, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
          Set.mem_sdiff, localState, hr0, ↓reduceIte, hiff1]
        tauto
      rw [heq, mass_diff hσ _ _ hsub1, ih d hd hzs hcs hps,
        ih (d*q a) (mul_ne_zero hd hza) hzs hcs1 hps,
        weight_mul, Finset.prod_insert ha]
      simp only [localFactor, hr0, ↓reduceIte]
      ring
    · by_cases hr1 : r a = 1
      · have heq : cylinder q r (insert a s) d =
            cylinder q r s (d*q a) \ cylinder q r s (d*q a^2) := by
          ext n
          simp only [cylinder, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
            Set.mem_sdiff, localState, hr1, one_ne_zero, ↓reduceIte, hiff1, hiff2]
          have := hpow n
          tauto
        rw [heq, mass_diff hσ _ _ hsub2,
          ih (d*q a) (mul_ne_zero hd hza) hzs hcs1 hps,
          ih (d*q a^2) (mul_ne_zero hd (pow_ne_zero _ hza)) hzs hcs2 hps,
          weight_mul, weight_mul, Finset.prod_insert ha]
        simp only [localFactor, hr1, one_ne_zero, ↓reduceIte]
        ring
      · have heq : cylinder q r (insert a s) d = cylinder q r s (d*q a^2) := by
          ext n
          simp only [cylinder, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
            localState, hr0, hr1, ↓reduceIte, hiff2]
          tauto
        rw [heq, ih (d*q a^2) (mul_ne_zero hd (pow_ne_zero _ hza)) hzs hcs2 hps,
          weight_mul, Finset.prod_insert ha]
        simp only [localFactor, hr0, hr1, ↓reduceIte]
        ring




def state (p n : ℕ) : Fin 3 :=
  if p^2 ∣ n then 2 else if p ∣ n then 1 else 0

lemma localState_iff (p n : ℕ) (t : Fin 3) : localState p t.val n ↔ state p n = t := by
  have hp : p^2 ∣ n → p ∣ n := fun h ↦ dvd_trans (dvd_pow_self p (by omega)) h
  fin_cases t <;> simp [localState, state] <;> split_ifs <;> simp_all

lemma moment_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (hσ : 1 < σ) (q : ι → ℕ) (v : ι → Fin 3 → ℝ)
    (hz : ∀ i, q i ≠ 0) (hp : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j)) :
    (∑' n : ℕ, weight σ n * ∏ i, v i (state (q i) n)) =
      mass σ Set.univ * ∏ i,
        ((1 - weight σ (q i))*v i 0 +
          (weight σ (q i) - weight σ (q i^2))*v i 1 + weight σ (q i^2)*v i 2) := by
  classical
  let E (r : ι → Fin 3) : Set ℕ := cylinder q (fun i ↦ (r i).val) Finset.univ 1
  have hmem (r : ι → Fin 3) (n : ℕ) : n ∈ E r ↔ (fun i ↦ state (q i) n) = r := by
    simp only [E, cylinder, Set.mem_ofPred_eq, one_dvd, true_and, Finset.mem_univ,
      forall_const, localState_iff]
    exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
  have hs (r : ι → Fin 3) : Summable (fun n : ℕ ↦
      if (fun i ↦ state (q i) n) = r then weight σ n * ∏ i, v i (r i) else 0) := by
    have heq : (fun n : ℕ ↦
        if (fun i ↦ state (q i) n) = r then weight σ n * ∏ i, v i (r i) else 0) =
        (fun n ↦ (E r).indicator (weight σ) n * ∏ i, v i (r i)) := by
      funext n
      simp [Set.indicator_apply, hmem]
    rw [heq]
    exact ((weight_summable hσ).indicator (E r)).mul_right _
  have hE (r : ι → Fin 3) : mass σ (E r) =
      (∏ i, localFactor σ (q i) (r i).val) * mass σ Set.univ := by
    simpa [E, weight_one] using cylinder_mass σ hσ q (fun i ↦ (r i).val) Finset.univ 1
      (by decide) (by simpa using hz) (by simp) (by simpa using hp)
  calc
    (∑' n : ℕ, weight σ n * ∏ i, v i (state (q i) n)) =
        ∑' n : ℕ, ∑ r : ι → Fin 3,
          if (fun i ↦ state (q i) n) = r then weight σ n * ∏ i, v i (r i) else 0 := by
            apply tsum_congr
            intro n
            simp
    _ = ∑ r : ι → Fin 3, ∑' n : ℕ,
          if (fun i ↦ state (q i) n) = r then weight σ n * ∏ i, v i (r i) else 0 := by
            exact Summable.tsum_finsetSum (fun r _ ↦ hs r)
    _ = ∑ r : ι → Fin 3, mass σ (E r) * ∏ i, v i (r i) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [mass, ← tsum_mul_right]
          apply tsum_congr
          intro n
          simp [Set.indicator_apply, hmem]
    _ = mass σ Set.univ * ∏ i, ∑ t : Fin 3, localFactor σ (q i) t.val * v i t := by
          rw [Fintype.prod_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          rw [hE, Finset.prod_mul_distrib]
          ring
    _ = mass σ Set.univ * ∏ i,
        ((1 - weight σ (q i))*v i 0 +
          (weight σ (q i) - weight σ (q i^2))*v i 1 + weight σ (q i^2)*v i 2) := by
          congr 1
          apply Finset.prod_congr rfl
          intro i hi
          simp [Fin.sum_univ_three, localFactor]


lemma moment_finset (σ : ℝ) (hσ : 1 < σ) (s : Finset ℕ) (v : ℕ → Fin 3 → ℝ)
    (hs : ∀ p ∈ s, p.Prime) :
    (∑' n : ℕ, weight σ n * ∏ p ∈ s, v p (state p n)) =
      mass σ Set.univ * ∏ p ∈ s,
        ((1 - weight σ p)*v p 0 +
          (weight σ p - weight σ (p^2))*v p 1 + weight σ (p^2)*v p 2) := by
  have h := moment_finite σ hσ (fun p : s ↦ (p : ℕ)) (fun p ↦ v p)
    (fun p ↦ (hs p p.2).ne_zero) (by
      intro p q hpq
      apply (Nat.coprime_primes (hs p p.2) (hs q q.2)).2
      intro heq
      exact hpq (Subtype.ext heq))
  have hprod1 (n : ℕ) : (∏ i : s, v i (state i n)) =
      ∏ p ∈ s, v p (state p n) := Finset.prod_coe_sort s (fun p ↦ v p (state p n))
  have hprod2 : (∏ i : s, ((1 - weight σ i)*v i 0 +
      (weight σ i - weight σ (i^2))*v i 1 + weight σ (i^2)*v i 2)) =
      ∏ p ∈ s, ((1 - weight σ p)*v p 0 +
      (weight σ p - weight σ (p^2))*v p 1 + weight σ (p^2)*v p 2) :=
    Finset.prod_coe_sort s (fun p ↦ (1 - weight σ p)*v p 0 +
      (weight σ p - weight σ (p^2))*v p 1 + weight σ (p^2)*v p 2)
  calc
    _ = ∑' n : ℕ, weight σ n * ∏ i : s, v i (state i n) := by
      apply tsum_congr
      intro n
      rw [hprod1]
    _ = _ := h
    _ = _ := by rw [hprod2]

noncomputable def ratio (p : ℕ) : ℝ := (p : ℝ) / ((p : ℝ) - 1)
noncomputable def obs2 (n : ℕ) : ℝ := if 4 ∣ n then 0 else 1
noncomputable def obsHead (H U : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ H, if p ∈ U then (if p ∣ n ∧ ¬ p^2 ∣ n then 1 else 0)
    else (if p ∣ n then 0 else 1)
noncomputable def obsMid (D : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ D, if p^2 ∣ n then 0 else if p ∣ n then ratio p ^ 200 else 1
noncomputable def obsTail (T : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ T, if p ∣ n then ratio p ^ 200 else 1
noncomputable def headProb (σ : ℝ) (H U : Finset ℕ) : ℝ :=
  ∏ p ∈ H, if p ∈ U then weight σ p - weight σ (p^2) else 1 - weight σ p
noncomputable def midProduct (σ : ℝ) (D : Finset ℕ) : ℝ :=
  ∏ p ∈ D, ((1 - weight σ p) + (weight σ p - weight σ (p^2)) * ratio p ^ 200)
noncomputable def tailProduct (σ : ℝ) (T : Finset ℕ) : ℝ :=
  ∏ p ∈ T, ((1 - weight σ p) + weight σ p * ratio p ^ 200)


noncomputable def principalLocal (H U D : Finset ℕ) (p : ℕ) (t : Fin 3) : ℝ :=
  if p = 2 then (if t = 2 then 0 else 1)
  else if p ∈ H then
    (if p ∈ U then (if t = 1 then 1 else 0) else (if t = 0 then 1 else 0))
  else if p ∈ D then (if t = 2 then 0 else if t = 1 then ratio p ^ 200 else 1)
  else if t = 0 then 1 else ratio p ^ 200

lemma product_partition (H D T : Finset ℕ) (h2H : 2 ∉ H) (h2D : 2 ∉ D)
    (h2T : 2 ∉ T) (hHD : Disjoint H D) (hHT : Disjoint H T) (hDT : Disjoint D T)
    (f : ℕ → ℝ) :
    (∏ p ∈ insert 2 (H ∪ (D ∪ T)), f p) = f 2 * (∏ p ∈ H, f p) *
      (∏ p ∈ D, f p) * (∏ p ∈ T, f p) := by
  have h2 : 2 ∉ H ∪ (D ∪ T) := by simp [h2H, h2D, h2T]
  have hHDT : Disjoint H (D ∪ T) := Finset.disjoint_union_right.mpr ⟨hHD, hHT⟩
  rw [Finset.prod_insert h2, Finset.prod_union hHDT, Finset.prod_union hDT]
  ring

lemma principal_expect (σ : ℝ) (hσ : 1 < σ) (H U D T : Finset ℕ)
    (h2H : 2 ∉ H) (h2D : 2 ∉ D) (h2T : 2 ∉ T)
    (hHD : Disjoint H D) (hHT : Disjoint H T) (hDT : Disjoint D T)
    (hprime : ∀ p ∈ H ∪ D ∪ T, p.Prime) :
    (∑' n : ℕ, weight σ n * obs2 n * obsHead H U n * obsMid D n * obsTail T n) =
      mass σ Set.univ * (1 - weight σ (2^2)) * headProb σ H U *
        midProduct σ D * tailProduct σ T := by
  classical
  let S := insert 2 (H ∪ (D ∪ T))
  let v := principalLocal H U D
  have hpS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_union] at hp
    rcases hp with rfl | hp | hp | hp
    · exact Nat.prime_two
    · exact hprime p (by simp [hp])
    · exact hprime p (by simp [hp])
    · exact hprime p (by simp [hp])
  have hstate2 (n : ℕ) : v 2 (state 2 n) = obs2 n := by
    simp only [v, principalLocal, ↓reduceIte, obs2, state]
    norm_num
    split_ifs <;> simp_all
  have hstateH (p n : ℕ) (hp : p ∈ H) : v p (state p n) =
      (if p ∈ U then (if p ∣ n ∧ ¬ p^2 ∣ n then 1 else 0)
        else (if p ∣ n then 0 else 1)) := by
    have hne : p ≠ 2 := fun h ↦ h2H (h ▸ hp)
    have hp2 : p^2 ∣ n → p ∣ n := fun h ↦ dvd_trans (dvd_pow_self p (by omega)) h
    simp only [v, principalLocal, hne, ↓reduceIte, hp, state]
    split_ifs <;> simp_all
  have hstateD (p n : ℕ) (hp : p ∈ D) : v p (state p n) =
      (if p^2 ∣ n then 0 else if p ∣ n then ratio p ^ 200 else 1) := by
    have hne : p ≠ 2 := fun h ↦ h2D (h ▸ hp)
    have hnH : p ∉ H := fun h ↦ Finset.disjoint_left.mp hHD h hp
    simp only [v, principalLocal, hne, ↓reduceIte, hnH, hp, state]
    split_ifs <;> simp_all
  have hstateT (p n : ℕ) (hp : p ∈ T) : v p (state p n) =
      (if p ∣ n then ratio p ^ 200 else 1) := by
    have hne : p ≠ 2 := fun h ↦ h2T (h ▸ hp)
    have hnH : p ∉ H := fun h ↦ Finset.disjoint_left.mp hHT h hp
    have hnD : p ∉ D := fun h ↦ Finset.disjoint_left.mp hDT h hp
    have hp2 : p^2 ∣ n → p ∣ n := fun h ↦ dvd_trans (dvd_pow_self p (by omega)) h
    simp only [v, principalLocal, hne, ↓reduceIte, hnH, hnD, state]
    split_ifs <;> simp_all
  have hprod (n : ℕ) : (∏ p ∈ S, v p (state p n)) =
      obs2 n * obsHead H U n * obsMid D n * obsTail T n := by
    rw [show S = insert 2 (H ∪ (D ∪ T)) from rfl,
      product_partition H D T h2H h2D h2T hHD hHT hDT]
    have heH : (∏ p ∈ H, v p (state p n)) = obsHead H U n := by
      unfold obsHead
      exact Finset.prod_congr rfl (fun p hp ↦ hstateH p n hp)
    have heD : (∏ p ∈ D, v p (state p n)) = obsMid D n := by
      unfold obsMid
      exact Finset.prod_congr rfl (fun p hp ↦ hstateD p n hp)
    have heT : (∏ p ∈ T, v p (state p n)) = obsTail T n := by
      unfold obsTail
      exact Finset.prod_congr rfl (fun p hp ↦ hstateT p n hp)
    rw [hstate2, heH, heD, heT]
  have h := moment_finset σ hσ S v hpS
  have hfac2 : ((1 - weight σ 2)*v 2 0 +
      (weight σ 2 - weight σ (2^2))*v 2 1 + weight σ (2^2)*v 2 2) =
      1 - weight σ (2^2) := by simp [v, principalLocal]
  have hfacH (p : ℕ) (hp : p ∈ H) :
      ((1 - weight σ p)*v p 0 + (weight σ p - weight σ (p^2))*v p 1 +
        weight σ (p^2)*v p 2) =
      (if p ∈ U then weight σ p - weight σ (p^2) else 1 - weight σ p) := by
    have hne : p ≠ 2 := fun h ↦ h2H (h ▸ hp)
    by_cases hu : p ∈ U <;> simp [v, principalLocal, hne, hp, hu]
  have hfacD (p : ℕ) (hp : p ∈ D) :
      ((1 - weight σ p)*v p 0 + (weight σ p - weight σ (p^2))*v p 1 +
        weight σ (p^2)*v p 2) =
      (1 - weight σ p) + (weight σ p - weight σ (p^2)) * ratio p^200 := by
    have hne : p ≠ 2 := fun h ↦ h2D (h ▸ hp)
    have hnH : p ∉ H := fun h ↦ Finset.disjoint_left.mp hHD h hp
    simp [v, principalLocal, hne, hnH, hp]
  have hfacT (p : ℕ) (hp : p ∈ T) :
      ((1 - weight σ p)*v p 0 + (weight σ p - weight σ (p^2))*v p 1 +
        weight σ (p^2)*v p 2) =
      (1 - weight σ p) + weight σ p * ratio p^200 := by
    have hne : p ≠ 2 := fun h ↦ h2T (h ▸ hp)
    have hnH : p ∉ H := fun h ↦ Finset.disjoint_left.mp hHT h hp
    have hnD : p ∉ D := fun h ↦ Finset.disjoint_left.mp hDT h hp
    simp [v, principalLocal, hne, hnH, hnD]
    ring
  simp_rw [hprod] at h
  rw [show S = insert 2 (H ∪ (D ∪ T)) from rfl,
    product_partition H D T h2H h2D h2T hHD hHT hDT, hfac2] at h
  have heH : (∏ p ∈ H, ((1 - weight σ p)*v p 0 +
      (weight σ p - weight σ (p^2))*v p 1 + weight σ (p^2)*v p 2)) = headProb σ H U := by
    unfold headProb
    exact Finset.prod_congr rfl hfacH
  have heD : (∏ p ∈ D, ((1 - weight σ p)*v p 0 +
      (weight σ p - weight σ (p^2))*v p 1 + weight σ (p^2)*v p 2)) = midProduct σ D := by
    unfold midProduct
    exact Finset.prod_congr rfl hfacD
  have heT : (∏ p ∈ T, ((1 - weight σ p)*v p 0 +
      (weight σ p - weight σ (p^2))*v p 1 + weight σ (p^2)*v p 2)) = tailProduct σ T := by
    unfold tailProduct
    exact Finset.prod_congr rfl hfacT
  rw [heH, heD, heT] at h
  convert h using 1 <;> ring


lemma principal_head_expect (σ : ℝ) (hσ : 1 < σ) (H U : Finset ℕ)
    (h2H : 2 ∉ H) (hprime : ∀ p ∈ H, p.Prime) :
    (∑' n : ℕ, weight σ n * obs2 n * obsHead H U n) =
      mass σ Set.univ * (1 - weight σ (2^2)) * headProb σ H U := by
  have h := principal_expect σ hσ H U ∅ ∅ h2H (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simpa using hprime)
  simpa [obsMid, obsTail, midProduct, tailProduct] using h

end DirichletProb

namespace CoreTotient
noncomputable def trunc (S : Finset ℕ) (K n : ℕ) : ℝ :=
  ∏ p ∈ S, if p ∣ n then (factor p)^K else 1

lemma trunc_eq {N n : ℕ} (hn : 0 < n) (hN : n < N) (K : ℕ) :
    trunc ((Finset.range N).filter Nat.Prime) K n = ratio n ^ K := by
  have eqs : (((Finset.range N).filter Nat.Prime).filter fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,hp⟩,hd⟩
      exact ⟨hp,hd,hn.ne'⟩
    · rintro ⟨hp,hd,_⟩
      exact ⟨⟨(Nat.le_of_dvd hn hd).trans_lt hN,hp⟩,hd⟩
  unfold trunc ratio
  rw [← Finset.prod_filter, eqs, Finset.prod_pow]

lemma trunc_bound (S : Finset ℕ) (primes : ∀ p ∈ S, Nat.Prime p) (K n : ℕ) :
    0 ≤ trunc S K n ∧ trunc S K n ≤ ∏ p ∈ S, factor p ^ K := by
  have h p (hp : p ∈ S) := factor_ge_one (primes p hp)
  constructor
  · apply Finset.prod_nonneg
    intro p hp
    split_ifs <;> first | exact pow_nonneg (zero_le_one.trans (h p hp)) _ | norm_num
  · apply Finset.prod_le_prod
    · intro p hp
      split_ifs <;> first | exact pow_nonneg (zero_le_one.trans (h p hp)) _ | norm_num
    · intro p hp
      split_ifs <;> first | rfl | exact one_le_pow₀ (h p hp)

lemma summable_trunc (S : Finset ℕ) (primes : ∀ p ∈ S, Nat.Prime p) (K : ℕ)
    (w : ℕ → ℝ) (hw : Summable w) (pw : ∀ n, 0 ≤ w n) :
    Summable fun n => w n * trunc S K n := by
  apply (hw.mul_right (∏ p ∈ S, factor p ^ K)).of_nonneg_of_le
  · intro n
    exact mul_nonneg (pw _) (trunc_bound S primes K n).1
  · intro n
    exact mul_le_mul_of_nonneg_left (trunc_bound S primes K n).2 (pw _)

lemma finite_moment_to_full (w : ℕ → ℝ) (hw : Summable w) (pw : ∀ n, 0 ≤ w n) (w0 : w 0 = 0)
    (K : ℕ) (C : ℝ)
    (bound : ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∑' n, w n * trunc S K n ≤ C) :
    Summable (fun n => w n * ratio n ^ K) ∧ (∑' n, w n * ratio n ^ K) ≤ C := by
  have hpos (n : ℕ) : 0 ≤ w n * ratio n ^ K := by
    apply mul_nonneg (pw n)
    apply pow_nonneg
    apply Finset.prod_nonneg
    intro p hp
    exact zero_le_one.trans (factor_ge_one (Nat.prime_of_mem_primeFactors hp))
  have part (N : ℕ) : ∑ n ∈ Finset.range N, w n * ratio n ^ K ≤ C := by
    let S := (Finset.range N).filter Nat.Prime
    have hS (p) (hp : p ∈ S) : Nat.Prime p := (Finset.mem_filter.mp hp).2
    calc _ = ∑ n ∈ Finset.range N, w n * trunc S K n := by
              apply Finset.sum_congr rfl
              intro n hn
              by_cases h : n = 0
              · simp [h, w0]
              · rw [trunc_eq (Nat.pos_of_ne_zero h) (Finset.mem_range.mp hn)]
         _ ≤ ∑' n, w n * trunc S K n :=
              (summable_trunc S hS K w hw pw).sum_le_tsum _ (fun i _ => mul_nonneg (pw i) (trunc_bound S hS K i).1)
         _ ≤ C := bound S hS
  exact ⟨summable_of_sum_range_le hpos part, Real.tsum_le_of_sum_range_le hpos part⟩
end CoreTotient

open Finset Filter Topology
namespace EulerTail
noncomputable section

/-- Uniform geometric bound for binomial growth below the half-radius. -/
theorem pow_le_linear (x : ℝ) (K : ℕ) (hx : 0 ≤ x) (hK : (K:ℝ)*x ≤ 1/2) :
    (1+x)^K ≤ 1+2*(K:ℝ)*x := by
  have hg : ∀ n : ℕ, (1+x)^n * (1-(n:ℝ)*x) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he : (1+x)^(n+1) * (1-((n+1:ℕ):ℝ)*x) =
          (1+x)^n * (1-(n:ℝ)*x) - (1+x)^n*((n:ℝ)+1)*x^2 := by
        rw [pow_succ]; push_cast; ring
      rw [he]
      have hh : 0 ≤ (1+x)^n*((n:ℝ)+1)*x^2 := by positivity
      linarith
  have hprod := hg K
  have hz : 0 ≤ (K:ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx
  have hgap : 0 < 1-(K:ℝ)*x := by linarith
  have hmul := mul_nonneg hz (show 0 ≤ 1-2*(K:ℝ)*x by linarith)
  have hbound : 1 ≤ (1+2*(K:ℝ)*x)*(1-(K:ℝ)*x) := by nlinarith
  nlinarith

theorem prime_factor_bound (p K : ℕ) (hp : 2 ≤ p) (hK : 2*K ≤ p-1) :
    ((p:ℝ)/((p:ℝ)-1))^K ≤ 1+2*(K:ℝ)/((p:ℝ)-1) := by
  have hp' : (0:ℝ) < (p:ℝ)-1 := by
    have hh : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hh : (K:ℝ) * (1/((p:ℝ)-1)) ≤ 1/2 := by
    rw [show (K:ℝ) * (1/((p:ℝ)-1)) = (K:ℝ)/((p:ℝ)-1) by ring]
    apply (div_le_iff₀ hp').2
    have hh' : (2*K:ℝ) ≤ ((p-1:ℕ):ℝ) := by exact_mod_cast hK
    have hp1 : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
    rw [hp1] at hh'
    nlinarith
  have h := pow_le_linear (1/((p:ℝ)-1)) K (by positivity) hh
  have he : (p:ℝ)/((p:ℝ)-1) = 1+1/((p:ℝ)-1) := by field_simp; ring
  rw [he]
  convert h using 1 <;> ring
/-- Integral-test bound for the twelfth-power tail. -/
theorem twelfth_tail :
    (∑' n : ℕ, 1 / (((n+11:ℕ):ℝ)^12)) ≤ 1 / (11 * (10:ℝ)^11) := by
  let f : ℝ → ℝ := fun x => x ^ (-12:ℝ)
  have hanti : AntitoneOn f (Set.Ici (10:ℝ)) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-12:ℝ) ≤ 0)).mono
    intro x hx
    simp only [Set.mem_Ici, Set.mem_Ioi] at *
    linarith
  have hint : MeasureTheory.IntegrableOn f (Set.Ioi (10:ℝ)) := by
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hnn : ∀ t ∈ Set.Ioi (10:ℝ), 0 ≤ f t := by
    intro t ht
    exact Real.rpow_nonneg (by simp only [Set.mem_Ioi] at ht; linarith) _
  have h := AntitoneOn.tsum_comp_add_le_integral 10 hanti hint hnn
  have hi := integral_Ioi_rpow_of_lt (a := (-12:ℝ)) (c := (10:ℝ)) (by norm_num) (by norm_num)
  change (∑' n : ℕ, ((n+11:ℕ):ℝ) ^ (-12:ℝ)) ≤ ∫ x : ℝ in Set.Ioi (10:ℝ), x ^ (-12:ℝ) at h
  rw [hi] at h
  have ht (n : ℕ) : ((n+11:ℕ):ℝ) ^ (-12:ℝ) = 1/((n+11:ℕ):ℝ)^12 := by
    rw [show (-12:ℝ) = -(12:ℝ) by norm_num, Real.rpow_neg (by positivity)]
    simp
  simp_rw [ht] at h
  have he : -(10:ℝ)^((-12:ℝ)+1)/((-12:ℝ)+1) = 1 / (11 * (10:ℝ)^11) := by
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  rw [he] at h
  exact h

private theorem telescoping (L N : ℕ) (hL : 0 < L) :
    ∑ i ∈ range N, 1 / (((L+i+1:ℕ):ℝ) * ((L+i:ℕ):ℝ)) =
      1/(L:ℝ) - 1/((L+N:ℕ):ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    have h1 : (0:ℝ) < (L+N:ℕ) := by exact_mod_cast (show 0 < L+N by omega)
    have h2 : (0:ℝ) < (L+N+1:ℕ) := by exact_mod_cast (show 0 < L+N+1 by omega)
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring

theorem reciprocal_tail (L : ℕ) (hL : 0 < L) (s : Finset ℕ) (hs : ∀ p ∈ s, L < p) :
    ∑ p ∈ s, 1 / ((p:ℝ)*((p:ℝ)-1)) ≤ 1/(L:ℝ) := by
  let M := s.sup id + 1
  have hsub : s ⊆ Ico (L+1) (L+1+M) := by
    intro p hp
    simp only [mem_Ico]
    constructor
    · exact Nat.succ_le_of_lt (hs p hp)
    · have h := Finset.le_sup (f := id) hp
      dsimp [M] at *
      omega
  have hsum : ∑ p ∈ s, 1 / ((p:ℝ)*((p:ℝ)-1)) ≤
      ∑ p ∈ Ico (L+1) (L+1+M), 1 / ((p:ℝ)*((p:ℝ)-1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp hpnot
    have hp' : (1:ℝ) ≤ p := by
      have h := (mem_Ico.mp hp).1
      exact_mod_cast (show 1 ≤ p by omega)
    positivity
  rw [Finset.sum_Ico_eq_sum_range] at hsum
  have htel := telescoping L M hL
  have heq : (∑ i ∈ range (L+1+M-(L+1)),
      1 / (((L+1+i:ℕ):ℝ)*(((L+1+i:ℕ):ℝ)-1))) =
      ∑ i ∈ range M, 1 / (((L+i+1:ℕ):ℝ) * ((L+i:ℕ):ℝ)) := by
    simp only [Nat.add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro i hi
    push_cast
    congr 1 <;> ring
  rw [heq, htel] at hsum
  have hh : 0 ≤ 1/((L+M:ℕ):ℝ) := by positivity
  linarith

/-- A finite Euler tail is controlled by a telescoping reciprocal sum. -/
theorem finite_product (L K : ℕ) (hL : 0 < L) (hKL : 2*K ≤ L)
    (s : Finset ℕ) (hs : ∀ p ∈ s, L < p) :
    (∏ p ∈ s, (1 + (((p:ℝ)/((p:ℝ)-1))^K - 1)/(p:ℝ))) ≤
      Real.exp (2*(K:ℝ)/(L:ℝ)) := by
  let w : ℕ → ℝ := fun p => 2*(K:ℝ) / ((p:ℝ)*((p:ℝ)-1))
  have hwglobal (p : ℕ) : 0 ≤ w p := by
    by_cases hp : 2 ≤ p
    · have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
      have hm : (0:ℝ) ≤ (p:ℝ)-1 := by linarith
      dsimp [w]
      exact div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hm)
    · have : p=0 ∨ p=1 := by omega
      rcases this with rfl|rfl <;> simp [w]
  have hlocal (p : ℕ) (hp : p ∈ s) :
      1 + (((p:ℝ)/((p:ℝ)-1))^K - 1)/(p:ℝ) ≤ 1 + w p := by
    have hp2 : 2 ≤ p := by have := hs p hp; omega
    have hpK : 2*K ≤ p-1 := by have := hs p hp; omega
    have hp' : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hm' : (0:ℝ) < (p:ℝ)-1 := by
      have hh : (2:ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    have hb := prime_factor_bound p K hp2 hpK
    dsimp [w]
    have hb' : ((p:ℝ)/((p:ℝ)-1))^K-1 ≤ 2*(K:ℝ)/((p:ℝ)-1) := by linarith
    have hd := div_le_div_of_nonneg_right hb' hp'.le
    have he : (2*(K:ℝ)/((p:ℝ)-1))/(p:ℝ) = 2*(K:ℝ)/((p:ℝ)*((p:ℝ)-1)) := by field_simp
    rw [he] at hd
    linarith
  have hn (p : ℕ) (hp : p ∈ s) : 0 ≤ 1 + (((p:ℝ)/((p:ℝ)-1))^K - 1)/(p:ℝ) := by
    have hp2 : 2 ≤ p := by have := hs p hp; omega
    have hp' : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hm' : (0:ℝ) < (p:ℝ)-1 := by
      have hh : (2:ℝ) ≤ p := by exact_mod_cast hp2
      linarith
    have hr : 1 ≤ (p:ℝ)/((p:ℝ)-1) := (le_div_iff₀ hm').2 (by linarith)
    have hh : 1 ≤ ((p:ℝ)/((p:ℝ)-1))^K := one_le_pow₀ hr
    positivity
  have hsum : ∑ p ∈ s, w p ≤ 2*(K:ℝ)/(L:ℝ) := by
    have ht := reciprocal_tail L hL s hs
    have hK : 0 ≤ 2*(K:ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_left ht hK
    dsimp [w]
    simpa [Finset.mul_sum, div_eq_mul_inv, mul_assoc] using hh
  calc
    _ ≤ ∏ p ∈ s, (1+w p) := Finset.prod_le_prod hn hlocal
    _ ≤ Real.exp (∑ p ∈ s, w p) := Real.prod_one_add_le_exp_sum s hwglobal
    _ ≤ _ := Real.exp_le_exp.mpr hsum

def u (j : ℕ) : ℝ := 1 / (((j+3:ℕ):ℝ)^12 * (Nat.totient (j+3):ℝ)^10)

theorem u_nonneg (j : ℕ) : 0 ≤ u j := by unfold u; positivity

theorem u_le (j : ℕ) : u j ≤ 1 / (((j+3:ℕ):ℝ)^12) := by
  have ht : (1:ℝ) ≤ (Nat.totient (j+3):ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < j+3))
  have hp : (1:ℝ) ≤ (Nat.totient (j+3):ℝ)^10 := one_le_pow₀ ht
  unfold u
  apply one_div_le_one_div_of_le (by positivity)
  have hq : 0 ≤ (((j+3:ℕ):ℝ)^12) := by positivity
  nlinarith

theorem u_summable : Summable u := by
  have hs : Summable (fun j : ℕ => 1 / (((j+3:ℕ):ℝ)^12)) := by
    have h := (Real.summable_one_div_nat_pow.mpr (show 1 < (12:ℕ) by norm_num) :
      Summable (fun j : ℕ => 1 / ((j:ℝ)^12)))
    simpa using (summable_nat_add_iff 3).2 h
  exact Summable.of_nonneg_of_le u_nonneg u_le hs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem u_total_bound : 70000 * (∑' j : ℕ, u j) < (133:ℝ)/1000000 := by
  have hs : Summable (fun j : ℕ => 1 / (((j+11:ℕ):ℝ)^12)) := by
    have h := (Real.summable_one_div_nat_pow.mpr (show 1 < (12:ℕ) by norm_num) :
      Summable (fun j : ℕ => 1 / ((j:ℝ)^12)))
    simpa using (summable_nat_add_iff 11).2 h
  have hs8 : Summable (fun j : ℕ => u (j+8)) := (summable_nat_add_iff 8).2 u_summable
  have htail : (∑' j : ℕ, u (j+8)) ≤ 1/(11*(10:ℝ)^11) := by
    calc
      _ ≤ ∑' j : ℕ, 1 / (((j+11:ℕ):ℝ)^12) := by
        apply Summable.tsum_le_tsum _ hs8 hs
        intro j
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using u_le (j+8)
      _ ≤ _ := twelfth_tail
  have hsplit := u_summable.sum_add_tsum_nat_add 8
  have hfinite : 70000 * ((∑ j ∈ range 8, u j) + 1/(11*(10:ℝ)^11)) < (133:ℝ)/1000000 := by
    have h3 : Nat.totient 3 = 2 := by decide
    have h4 : Nat.totient 4 = 2 := by decide
    have h5 : Nat.totient 5 = 4 := by decide
    have h6 : Nat.totient 6 = 2 := by decide
    have h7 : Nat.totient 7 = 6 := by decide
    have h8 : Nat.totient 8 = 4 := by decide
    have h9 : Nat.totient 9 = 6 := by decide
    have h10 : Nat.totient 10 = 4 := by decide
    norm_num [u, Finset.sum_range_succ, h3,h4,h5,h6,h7,h8,h9,h10]
  rw [← hsplit]
  nlinarith

end
end EulerTail

namespace CoreTotient
open DirichletProb OMA.S_oeis_a070237

def principal : Set ℕ := {m | 0 < m ∧ Squarefree m ∧ 2 ≤ ∏ p ∈ m.primeFactors.erase 2, factor p}
def large (s : ℕ) : Set ℕ := {m | 0 < m ∧ (s:ℝ)^2 ≤ ratio (s^2*m)}
noncomputable def coeffLarge (i : ℕ) : ℝ :=
  1 / (((i+3 : ℕ) : ℝ)^12 * ((i+3).totient : ℝ)^10)

lemma large_mass_bound {σ : ℝ} (hσ : 1 < σ)
    (momentS : Summable (fun n => weight σ n * ratio n ^ 10))
    (moment : ∑' n, weight σ n * ratio n ^ 10 ≤ 70000 * mass σ Set.univ)
    (j : ℕ) :
    mass σ ((fun m => (j+3)^2*m) '' large (j+3)) ≤
      coeffLarge j * (70000 * mass σ Set.univ) := by
  classical
  let s := j+3
  let c := 1 / ((s:ℝ)^10 * (s.totient:ℝ)^10)
  have hs : 0 < s := by dsimp [s]; omega
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hs
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ratioNonneg (m : ℕ) : 0 ≤ ratio m := Finset.prod_nonneg (fun p hp =>
    zero_le_one.trans (factor_ge_one (Nat.prime_of_mem_primeFactors hp)))
  have event (m : ℕ) : (large s).indicator (weight σ) m ≤ c * (weight σ m * ratio m ^ 10) := by
    by_cases hm : m ∈ large s
    · rw [Set.indicator_of_mem hm]
      obtain ⟨hpos,hbound⟩ := hm
      have v := mul_le_mul_of_nonneg_left (large_weight hs hpos hbound) (weight_nonneg σ m)
      dsimp [c]
      nlinarith only [v]
    · rw [Set.indicator_of_notMem hm]
      exact mul_nonneg hc (mul_nonneg (weight_nonneg σ m) (pow_nonneg (ratioNonneg _) _))
  have major := ((weight_summable hσ).indicator (large s)).tsum_le_tsum event (momentS.mul_left c)
  rw [tsum_mul_left] at major
  have hpow : weight σ (s^2) ≤ 1/(s:ℝ)^2 := by
    simp only [weight, pow_ne_zero _ hs.ne', ↓reduceIte, Nat.cast_pow]
    rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le
    · have h : (1 : ℝ) ≤ s := by exact_mod_cast hs
      exact one_le_pow₀ h
    · linarith
  have zpos := (mass_univ_pos hσ).le
  have hlarge : 0 ≤ mass σ (large s) := tsum_nonneg fun _ => Set.indicator_nonneg (fun n _ => weight_nonneg σ n) _
  change mass σ ((fun m => s^2*m) '' large s) ≤ _
  unfold mass at hlarge ⊢
  rw [multiple_mass (weight σ) (weight_mul σ) (pow_ne_zero _ hs.ne')]
  calc _ ≤ (1/(s:ℝ)^2) * (c * (70000 * mass σ Set.univ)) := by
              exact mul_le_mul hpow (major.trans (mul_le_mul_of_nonneg_left moment hc)) hlarge (by positivity)
       _ = _ := by
          change _ = (1/((s:ℝ)^12*(s.totient:ℝ)^10)) * _
          dsimp [c, mass]
          ring_nf

lemma all_covered (n : ℕ) (h : IsA070237 n) :
    n = 1 ∨ n ∈ ((fun m : ℕ => 4*m) '' principal) ∨
      ∃ i : ℕ, n ∈ ((fun m : ℕ => (i+3)^2*m) '' large (i+3)) := by
  by_cases h1 : n = 1
  · exact Or.inl h1
  right
  have hn := h.1
  obtain ⟨s,m,hs,hm,hsf,he,hb⟩ := CoreBound.decomposition n (by omega) h
  subst n
  have ht := square_part_threshold s m (by omega) hm hb
  by_cases h2 : s = 2
  · subst s
    exact Or.inl ⟨m, ⟨hm,hsf,four_weight hm ht⟩,rfl⟩
  · obtain ⟨i,hi⟩ : ∃ i : ℕ, s = i+3 := ⟨s-3, by omega⟩
    subst s
    exact Or.inr ⟨i,m,⟨hm,ht⟩,rfl⟩


lemma mass_mono {σ : ℝ} (hσ : 1 < σ) {A B : Set ℕ} (h : A ⊆ B) : mass σ A ≤ mass σ B := by
  apply ((weight_summable hσ).indicator A).tsum_le_tsum _ ((weight_summable hσ).indicator B)
  intro n
  by_cases hn : n ∈ A
  · rw [Set.indicator_of_mem hn, Set.indicator_of_mem (h hn)]
  · rw [Set.indicator_of_notMem hn]
    exact Set.indicator_nonneg (fun n _ => weight_nonneg σ n) n

lemma mass_union_le {σ : ℝ} (hσ : 1 < σ) (A B : Set ℕ) : mass σ (A ∪ B) ≤ mass σ A + mass σ B := by
  unfold mass
  rw [← Summable.tsum_add ((weight_summable hσ).indicator A) ((weight_summable hσ).indicator B)]
  apply ((weight_summable hσ).indicator _).tsum_le_tsum _ (((weight_summable hσ).indicator A).add ((weight_summable hσ).indicator B))
  intro n
  by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;> simp [Set.indicator, ha, hb, weight_nonneg]

lemma combine_mass {σ : ℝ} (hσ : 1 < σ)
    (momentS : Summable (fun n => weight σ n * ratio n ^ 10))
    (moment : ∑' n, weight σ n * ratio n ^ 10 ≤ 70000 * mass σ Set.univ)
    (hu : Summable coeffLarge) (hcoeff : 70000 * (∑' j, coeffLarge j) ≤ 133/1000000) :
    mass σ (Set.ofPred IsA070237) ≤ 1 + weight σ 4 * mass σ principal +
      (133/1000000) * mass σ Set.univ := by
  let A (j : ℕ) := (fun m => (j+3)^2*m) '' large (j+3)
  let B := (fun m : ℕ => 4*m) '' principal
  have pos (j : ℕ) : 0 ≤ mass σ (A j) := tsum_nonneg fun n => Set.indicator_nonneg (fun n _ => weight_nonneg σ n) _
  have hm (j : ℕ) : mass σ (A j) ≤ coeffLarge j * (70000 * mass σ Set.univ) :=
    large_mass_bound hσ momentS moment j
  have sm := (hu.mul_right (70000 * mass σ Set.univ)).of_nonneg_of_le pos hm
  have hU : mass σ (⋃ j, A j) ≤ ∑' j, mass σ (A j) :=
    cover_mass (weight_nonneg σ) (weight_summable hσ) _ A (fun _ hn => Set.mem_iUnion.mp hn) sm
  have htotal : mass σ (⋃ j, A j) ≤ (133/1000000) * mass σ Set.univ := by
    calc _ ≤ ∑' j, (coeffLarge j) * (70000 * mass σ Set.univ) :=
              hU.trans (sm.tsum_le_tsum hm (hu.mul_right _))
         _ = (70000 * ∑' j, coeffLarge j) * mass σ Set.univ := by rw [tsum_mul_right]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (mass_univ_pos hσ).le
  have cover : Set.ofPred IsA070237 ⊆ ({1} ∪ B) ∪ ⋃ j, A j := by
    intro n hn
    rcases all_covered n hn with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Set.mem_iUnion.mpr h)
  have base : mass σ ({1} : Set ℕ) = 1 := by
    simp [mass, Set.indicator_singleton, weight_one]
  have p4 : mass σ B = weight σ 4 * mass σ principal :=
    multiple_mass (weight σ) (weight_mul σ) (by decide : (4:ℕ) ≠ 0) principal
  have h := (mass_mono hσ cover).trans (mass_union_le hσ _ _)
  linarith [mass_union_le hσ ({1}:Set ℕ) B]

end CoreTotient

namespace CoreTotient
open Filter Topology

noncomputable def w (s : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-s)
noncomputable def z (s : ℝ) := ∑' n, w s n

theorem z_residue : Tendsto (fun s : ℝ => (s-1) * z s) (𝓝[>] 1) (𝓝 1) := by
  simpa [z, w, Real.rpow_neg, one_div] using tendsto_sub_mul_tsum_nat_rpow

theorem w_summable {s : ℝ} (hs : 1 < s) : Summable (w s) :=
  Real.summable_nat_rpow.mpr (by linarith)

theorem w_le_one {s : ℝ} (hs : 1 < s) (n : ℕ) : w s n ≤ 1 := by
  rcases n with _ | n
  · simp [w, Real.zero_rpow (by linarith : -s ≠ 0)]
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos n) (by linarith)

theorem mass_lower {P : ℕ → Prop} (infinite : (Set.ofPred P).Infinite) (B : ℕ)
    (slope : ∀ n ≥ B, 0 < Nat.nth P n ∧ (Nat.nth P n : ℝ) ≤ 421 * n)
    {s : ℝ} (hs : 1 < s) :
    (421 : ℝ) ^ (-s) * (z s - B) ≤ ∑' n, (Set.ofPred P).indicator (w s) n := by
  classical
  let F := (Set.ofPred P).indicator (w s)
  have pos (n : ℕ) : 0 ≤ w s n := Real.rpow_nonneg (by positivity) _
  have Fpos (n : ℕ) : 0 ≤ F n := Set.indicator_nonneg (fun i _ => pos i) _
  have Fs : Summable F := (w_summable hs).indicator _
  let f := fun i => Nat.nth P (i+B)
  have finj : Function.Injective f := (Nat.nth_injective infinite).comp (add_left_injective B)
  have inject_bound := tsum_comp_le_tsum_of_inj Fs Fpos finj
  have term (i : ℕ) : 421 ^ (-s) * w s (i+B) ≤ (F ∘ f) i := by
    have mem : Nat.nth P (i+B) ∈ Set.ofPred P := Nat.nth_mem_of_infinite infinite (i+B)
    have hb := slope (i+B) (by omega)
    change _ ≤ (Set.ofPred P).indicator (w s) (Nat.nth P (i+B))
    rw [Set.indicator_of_mem mem]
    unfold w
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (421 : ℝ)) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hb.1) hb.2 (by linarith)
  have stail : Summable (fun i => w s (i+B)) := (summable_nat_add_iff B).2 (w_summable hs)
  have hts := (stail.mul_left ((421:ℝ)^(-s))).tsum_le_tsum term (Fs.comp_injective finj)
  rw [tsum_mul_left] at hts
  have hsum := (w_summable hs).sum_add_tsum_nat_add B
  have hhead : ∑ i ∈ Finset.range B, w s i ≤ (B : ℝ) := by
    calc _ ≤ ∑ _i ∈ Finset.range B, (1 : ℝ) := Finset.sum_le_sum fun i _ => w_le_one hs i
         _ = _ := by simp
  have htail : z s - B ≤ ∑' i, w s (i+B) := by unfold z; linarith
  exact ((mul_le_mul_of_nonneg_left htail (by positivity)).trans hts).trans inject_bound

theorem dirichlet_contradiction (P : ℕ → Prop)
    (bound : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      ∑' n, (Set.ofPred P).indicator (w s) n ≤ (2374/1000000 : ℝ) * z s)
    (limit : Tendsto (fun n : ℕ => (Nat.nth P n : ℝ) / n) atTop (𝓝 420)) : False := by
  have lo := limit.eventually_const_lt (by norm_num : (0 : ℝ) < 420)
  have hi := limit.eventually_lt_const (by norm_num : (420 : ℝ) < 421)
  obtain ⟨B,slope⟩ := eventually_atTop.1 (lo.and (hi.and (eventually_gt_atTop 0)))
  have hslope (n : ℕ) (hn : B ≤ n) : 0 < Nat.nth P n ∧ (Nat.nth P n : ℝ) ≤ 421*n := by
    rcases slope n hn with ⟨h1,h2,h3⟩
    have hnpos : (0:ℝ) < n := by exact_mod_cast h3
    have hp : (0 : ℝ) < Nat.nth P n := by simpa using (lt_div_iff₀ hnpos).mp h1
    exact ⟨by exact_mod_cast hp, ((div_lt_iff₀ hnpos).mp h2).le⟩
  have infinite : (Set.ofPred P).Infinite := by
    intro hf
    let n := max B hf.toFinset.card
    have hz : Nat.nth P n = 0 := Nat.nth_of_card_le hf (le_max_right _ _)
    have hh := (hslope n (le_max_left _ _)).1
    omega
  have s_lim : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)).sub_const (1 : ℝ)
  have fac : Tendsto (fun s : ℝ => (421:ℝ)^(-s)) (𝓝[>] 1) (𝓝 ((421:ℝ)^(-(1:ℝ)))) :=
    (by fun_prop (disch := norm_num) : Continuous (fun s : ℝ => (421:ℝ)^(-s))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hupper := z_residue.const_mul (2374/1000000 : ℝ)
  have hle := le_of_tendsto_of_tendsto (fac.mul (z_residue.sub (s_lim.mul_const (B : ℝ))))
    hupper (by
      filter_upwards [bound, (self_mem_nhdsWithin : Set.Ioi (1:ℝ) ∈ 𝓝[>] 1)] with s hb hs
      have hs' : 1 < s := hs
      have hm := mul_le_mul_of_nonneg_left ((mass_lower infinite B hslope hs').trans hb) (by linarith : 0 ≤ s-1)
      nlinarith only [hm])
  norm_num at hle

end CoreTotient

namespace CoreTotient
open DirichletProb OMA.S_oeis_a070237 Filter Topology

lemma weight_eq_w {σ : ℝ} (hσ : 1 < σ) : weight σ = w σ := by
  funext n
  by_cases hn : n = 0
  · simp [weight, w, hn, Real.zero_rpow (by linarith : -σ ≠ 0)]
  · simp [weight, w, hn]

lemma univ_eq_z {σ : ℝ} (hσ : 1 < σ) : mass σ Set.univ = z σ := by
  simp [mass, z, weight_eq_w hσ]

lemma inv_normalizer : Tendsto (fun σ : ℝ => 1 / mass σ Set.univ) (𝓝[>] 1) (𝓝 0) := by
  have s_lim : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)).sub_const 1
  have hl := s_lim.div z_residue (by norm_num : (1:ℝ) ≠ 0)
  have he : (fun σ : ℝ => (σ-1)/((σ-1)*z σ)) =ᶠ[𝓝[>] 1] (fun σ => 1/mass σ Set.univ) := by
    filter_upwards [self_mem_nhdsWithin] with σ h
    have hσ : 1 < σ := h
    rw [univ_eq_z hσ]
    field_simp [show σ-1 ≠ 0 by linarith]
  simpa using hl.congr' he

theorem final_from_moments
    (hfull : ∀ σ : ℝ, 1 < σ → Summable (fun n => weight σ n * ratio n ^ 10) ∧
      ∑' n, weight σ n * ratio n ^ 10 ≤ 70000 * mass σ Set.univ)
    (hu : Summable coeffLarge) (ht : 70000 * (∑' j, coeffLarge j) ≤ 133/1000000)
    (g : ℝ → ℝ) (hg : ContinuousAt g 1) (hp : g 1 ≤ 224/100000)
    (hmain : ∀ σ : ℝ, 1 < σ → weight σ 4 * mass σ principal ≤ g σ * mass σ Set.univ)
    (h : Tendsto (fun n : ℕ => (a n : ℝ)/n) atTop (𝓝 420)) : False := by
  apply dirichlet_contradiction IsA070237 _ h
  have gl := hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have lim := (inv_normalizer.add gl).add_const (133/1000000 : ℝ)
  have strict : (0:ℝ) + g 1 + 133/1000000 < 2374/1000000 := by linarith
  filter_upwards [lim.eventually_lt_const strict, self_mem_nhdsWithin] with σ hx hσ
  have hs : 1 < σ := hσ
  have hm := hfull σ hs
  have hc := combine_mass hs hm.1 hm.2 hu ht
  have ha := hmain σ hs
  have hZ := mass_univ_pos hs
  change 1/mass σ Set.univ + g σ + 133/1000000 < 2374/1000000 at hx
  have hmul := mul_lt_mul_of_pos_right hx hZ
  have hid : (1/mass σ Set.univ) * mass σ Set.univ = 1 := by field_simp
  rw [← univ_eq_z hs, ← weight_eq_w hs]
  change mass σ (Set.ofPred IsA070237) ≤ _
  nlinarith only [hmul, hid, hc, ha]

end CoreTotient

namespace CoreTotient
open Finset

def divisorsIn (H : Finset ℕ) (m : ℕ) : Finset ℕ := H.filter (· ∣ m)

noncomputable def headRatio (U : Finset ℕ) : ℝ := ∏ p ∈ U, factor p

lemma trunc_one (S : Finset ℕ) (n : ℕ) :
    trunc S 1 n = ∏ p ∈ divisorsIn S n, factor p := by
  simp [trunc, divisorsIn, Finset.prod_filter]

lemma trunc_pow (S : Finset ℕ) (n K : ℕ) :
    (trunc S 1 n)^K = trunc S K n := by
  unfold trunc
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  split_ifs <;> simp

lemma odd_factorization (H D T : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hHD : Disjoint H D) (hT : Disjoint (H ∪ D) T)
    (primes : ∀ p ∈ (H ∪ D) ∪ T, p.Prime ∧ p ≠ 2)
    (cover : m.primeFactors.erase 2 ⊆ (H ∪ D) ∪ T) :
    (∏ p ∈ m.primeFactors.erase 2, factor p) =
      headRatio (divisorsIn H m) * trunc D 1 m * trunc T 1 m := by
  have eqS : divisorsIn ((H ∪ D) ∪ T) m = m.primeFactors.erase 2 := by
    ext p
    simp only [divisorsIn, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨h,hd⟩
      exact ⟨(primes _ h).2,(primes _ h).1,hd,hm.ne'⟩
    · rintro ⟨h2,hp,hd,_⟩
      exact ⟨cover (Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩⟩),hd⟩
  rw [← eqS, ← trunc_one]
  change trunc ((H ∪ D) ∪ T) 1 m = _ 
  simp only [trunc, Finset.prod_union hT, Finset.prod_union hHD]
  rw [show headRatio (divisorsIn H m) = trunc H 1 m from (trunc_one H m).symm]
  rfl

lemma principal_markov (H D T : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hHD : Disjoint H D) (hT : Disjoint (H ∪ D) T)
    (primes : ∀ p ∈ (H ∪ D) ∪ T, p.Prime ∧ p ≠ 2)
    (cover : m.primeFactors.erase 2 ⊆ (H ∪ D) ∪ T)
    (h : 2 ≤ ∏ p ∈ m.primeFactors.erase 2, factor p) :
    1 ≤ (headRatio (divisorsIn H m)/2)^200 * trunc D 200 m * trunc T 200 m := by
  rw [odd_factorization H D T m hm hHD hT primes cover] at h
  have bound : 1 ≤ (headRatio (divisorsIn H m)/2) * trunc D 1 m * trunc T 1 m := by linarith
  have hb := one_le_pow₀ (n := 200) bound
  simpa only [mul_pow, trunc_pow] using hb

end CoreTotient

namespace CoreTotient
open Finset

def evensAllowed (m : ℕ) : ℝ := if 4 ∣ m then 0 else 1
noncomputable def headIndicator (H U : Finset ℕ) (m : ℕ) : ℝ :=
  ∏ p ∈ H, if p ∈ U then (if p ∣ m ∧ ¬ p^2 ∣ m then 1 else 0) else (if p ∣ m then 0 else 1)
noncomputable def middleFactor (D : Finset ℕ) (m : ℕ) : ℝ :=
  ∏ p ∈ D, if p^2 ∣ m then 0 else if p ∣ m then factor p ^ 200 else 1
def fiber (H U : Finset ℕ) := {m | 0 < m ∧ Squarefree m ∧
    2 ≤ ∏ p ∈ m.primeFactors.erase 2, factor p ∧ divisorsIn H m = U}
noncomputable def headVal (H U : Finset ℕ) (m : ℕ) := evensAllowed m * headIndicator H U m

lemma headVal_nonneg (H U : Finset ℕ) (m : ℕ) : 0 ≤ headVal H U m := by
  apply mul_nonneg
  · unfold evensAllowed; split_ifs <;> norm_num
  · apply Finset.prod_nonneg
    intro p hp
    split_ifs <;> norm_num

lemma middle_nonneg (D : Finset ℕ) (m : ℕ) : 0 ≤ middleFactor D m := by
  apply Finset.prod_nonneg
  intro p hp
  split_ifs <;> positivity

lemma headVal_eq_one {H U : Finset ℕ} {m : ℕ} (primes : ∀ p ∈ H, p.Prime)
    (hm : m ∈ fiber H U) : headVal H U m = 1 := by
  have sqf := Nat.squarefree_iff_prime_squarefree.mp hm.2.1
  have h4 : ¬ 4 ∣ m := sqf 2 Nat.prime_two
  have heq := hm.2.2.2
  change divisorsIn H m = U at heq
  subst U
  change (if 4 ∣ m then 0 else 1) * _ = _
  rw [if_neg h4, one_mul]
  apply Finset.prod_eq_one
  intro p hp
  have hn : ¬p^2 ∣ m := by simpa [pow_two] using sqf p (primes p hp)
  by_cases hd : p ∣ m <;> simp [divisorsIn, hp, hn, hd]

lemma middle_eq_trunc {D : Finset ℕ} {m : ℕ} (primes : ∀ p ∈ D, p.Prime) (hm : Squarefree m) :
    middleFactor D m = trunc D 200 m := by
  apply Finset.prod_congr rfl
  intro p hp
  rw [if_neg (by simpa [pow_two] using Nat.squarefree_iff_prime_squarefree.mp hm p (primes p hp))]

/-- Two upper estimates for a single pattern of small primes. -/
lemma fiber_estimate (H U D : Finset ℕ) (T : ℕ → Finset ℕ)
    (hHD : Disjoint H D) (hT : ∀ N, Disjoint (H ∪ D) (T N))
    (primes : ∀ N, ∀ p ∈ (H ∪ D) ∪ T N, p.Prime ∧ p ≠ 2)
    (cover : ∀ N m, m < N → m.primeFactors.erase 2 ⊆ (H ∪ D) ∪ T N)
    (w : ℕ → ℝ) (hw : Summable w) (pw : ∀ n, 0 ≤ w n)
    (A B : ℝ)
    (hs0 : Summable fun m => w m * headVal H U m)
    (hb0 : (∑' m, w m * headVal H U m) ≤ A)
    (hs1 : ∀ N, Summable fun m => w m * (headVal H U m * middleFactor D m * trunc (T N) 200 m))
    (hb1 : ∀ N, (∑' m, w m * (headVal H U m * middleFactor D m * trunc (T N) 200 m)) ≤ B) :
    (∑' m, (fiber H U).indicator w m) ≤ min A ((headRatio U / 2)^200 * B) := by
  classical
  have hpH (p) (hp : p ∈ H) := (primes 0 p (mem_union_left _ (mem_union_left _ hp))).1
  have hpD (p) (hp : p ∈ D) := (primes 0 p (mem_union_left _ (mem_union_right _ hp))).1
  have hTr (N m : ℕ) := (trunc_bound (T N) (fun p hp => (primes N p (mem_union_right _ hp)).1) 200 m).1
  have h1pos (N m : ℕ) : 0 ≤ w m * (headVal H U m * middleFactor D m * trunc (T N) 200 m) :=
    mul_nonneg (pw _) (mul_nonneg (mul_nonneg (headVal_nonneg _ _ _) (middle_nonneg _ _)) (hTr N m))
  apply le_min
  · apply le_trans _ hb0
    apply (hw.indicator _).tsum_le_tsum _ hs0
    intro m
    by_cases hm : m ∈ fiber H U
    · rw [Set.indicator_of_mem hm, headVal_eq_one hpH hm, mul_one]
    · rw [Set.indicator_of_notMem hm]; exact mul_nonneg (pw _) (headVal_nonneg _ _ _)
  · let c := (headRatio U / 2)^200
    have hc : 0 ≤ c := by dsimp [c]; positivity
    apply Real.tsum_le_of_sum_range_le (Set.indicator_nonneg fun m _ => pw m)
    intro N
    have major (m : ℕ) (hmN : m ∈ Finset.range N) : (fiber H U).indicator w m ≤
        c * (w m * (headVal H U m * middleFactor D m * trunc (T N) 200 m)) := by
      by_cases hm : m ∈ fiber H U
      · obtain ⟨hpos,hsq,ht,he⟩ := (show m ∈ fiber H U from hm)
        have hb := principal_markov H D (T N) m hpos hHD (hT N) (primes N)
          (cover N m (Finset.mem_range.mp hmN)) ht
        rw [he] at hb
        rw [Set.indicator_of_mem hm, headVal_eq_one hpH hm, one_mul, middle_eq_trunc hpD hsq]
        have hh := mul_le_mul_of_nonneg_left hb (pw m)
        dsimp [c]
        nlinarith only [hh]
      · rw [Set.indicator_of_notMem hm]
        exact mul_nonneg hc (h1pos N m)
    calc _ ≤ ∑ m ∈ Finset.range N, c * (w m * (headVal H U m * middleFactor D m * trunc (T N) 200 m)) :=
                Finset.sum_le_sum major
         _ ≤ ∑' m, c * (w m * (headVal H U m * middleFactor D m * trunc (T N) 200 m)) :=
                ((hs1 N).mul_left c).sum_le_tsum _ (fun m _ => mul_nonneg hc (h1pos N m))
         _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hb1 N) hc

end CoreTotient

namespace CoreTotient
open Finset

lemma headVal_le_one (H U : Finset ℕ) (m : ℕ) : headVal H U m ≤ 1 := by
  have hev : evensAllowed m ≤ 1 := by unfold evensAllowed; split_ifs <;> norm_num
  have hn : 0 ≤ headIndicator H U m := by
    apply Finset.prod_nonneg
    intro p hp
    split_ifs <;> norm_num
  apply (mul_le_mul_of_nonneg_right hev hn).trans
  rw [one_mul]
  apply Finset.prod_le_one
  · intro p hp
    split_ifs <;> norm_num
  · intro p hp
    split_ifs <;> norm_num

lemma mid_le (D : Finset ℕ) (pr : ∀ p ∈ D, Nat.Prime p) (m : ℕ) :
    middleFactor D m ≤ ∏ p ∈ D, factor p ^ 200 := by
  apply Finset.prod_le_prod
  · intro p hp; split_ifs <;> positivity
  · intro p hp
    split_ifs <;> first | exact le_rfl | exact one_le_pow₀ (factor_ge_one (pr p hp)) | positivity

lemma bounded_observables (w : ℕ → ℝ) (ws : Summable w) (pw : ∀ n, 0 ≤ w n)
    (H U D T : Finset ℕ) (pD : ∀ p ∈ D, Nat.Prime p) (pT : ∀ p ∈ T, Nat.Prime p) :
    Summable (fun n => w n * headVal H U n) ∧
      Summable (fun n => w n * (headVal H U n * middleFactor D n * trunc T 200 n)) := by
  constructor
  · apply ws.of_nonneg_of_le (fun n => mul_nonneg (pw _) (headVal_nonneg _ _ _))
    intro n
    simpa using mul_le_mul_of_nonneg_left (headVal_le_one H U n) (pw n)
  · let c := (∏ p ∈ D, factor p^200) * ∏ p ∈ T, factor p^200
    apply (ws.mul_right c).of_nonneg_of_le
    · intro n
      exact mul_nonneg (pw _) (mul_nonneg (mul_nonneg (headVal_nonneg _ _ _) (middle_nonneg _ _)) (trunc_bound T pT 200 n).1)
    · intro n
      apply mul_le_mul_of_nonneg_left _ (pw n)
      have hmid := mul_le_mul (headVal_le_one H U n) (mid_le D pD n) (middle_nonneg D n) zero_le_one
      rw [one_mul] at hmid
      exact mul_le_mul hmid (trunc_bound T pT 200 n).2 (trunc_bound T pT 200 n).1 ((middle_nonneg D n).trans (mid_le D pD n))

end CoreTotient

namespace CoreTotient
open DirichletProb Filter Topology Finset

noncomputable def smallHead : Finset ℕ := (Finset.Icc 3 73).filter Nat.Prime
noncomputable def midSet : Finset ℕ := (Finset.Icc 74 5000).filter Nat.Prime
noncomputable def farSet (N : ℕ) : Finset ℕ := (Finset.range N).filter (fun p => 5000 < p ∧ p.Prime)

lemma head_disj : Disjoint smallHead midSet := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  simp [smallHead,midSet] at hp hq
  omega

lemma far_disj (N : ℕ) : Disjoint (smallHead ∪ midSet) (farSet N) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  simp [smallHead,midSet,farSet] at hp hq
  rcases hp with hp | hp <;> omega

lemma split_primes (N p : ℕ) (hp : p ∈ (smallHead ∪ midSet) ∪ farSet N) : p.Prime ∧ p ≠ 2 := by
  constructor
  · simp [smallHead,midSet,farSet] at hp
    tauto
  · intro he
    subst p
    norm_num [smallHead,midSet,farSet] at hp

lemma split_cover {N m : ℕ} (hm : m < N) :
    m.primeFactors.erase 2 ⊆ (smallHead ∪ midSet) ∪ farSet N := by
  intro p hp
  obtain ⟨h2,hp⟩ := Finset.mem_erase.mp hp
  obtain ⟨hprime,hd,hpos⟩ := Nat.mem_primeFactors.mp hp
  have h3 := hprime.two_le
  have hN := (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hd).trans_lt hm
  simp [smallHead,midSet,farSet,hprime]
  omega

lemma weight_le_inv {σ : ℝ} (hσ : 1 < σ) {p : ℕ} (hp : 0 < p) :
    weight σ p ≤ 1 / (p:ℝ) := by
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  simp only [weight, hp.ne', ↓reduceIte, one_div, ←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h (by linarith)

lemma weight_le_id {σ : ℝ} (hσ : 1 < σ) {p : ℕ} (hp : 0 < p) : weight σ p ≤ 1 :=
  (weight_le_inv hσ hp).trans (by rw [div_le_one (by exact_mod_cast hp)]; exact_mod_cast hp)

lemma tail_product_bound {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    tailProduct σ (farSet N) ≤ 25/23 := by
  have pbig (p : ℕ) (hp : p ∈ farSet N) : 5000 < p := (mem_filter.mp hp).2.1
  have pprime (p : ℕ) (hp : p ∈ farSet N) : p.Prime := (mem_filter.mp hp).2.2
  calc
    _ ≤ ∏ p ∈ farSet N, (1 + (((p:ℝ)/(p-1))^200-1)/(p:ℝ)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have h := weight_le_id hσ (pprime p hp).pos
        have hw := weight_nonneg σ p
        have hpos : 0 ≤ DirichletProb.ratio p ^ 200 := by positivity
        exact add_nonneg (sub_nonneg.mpr h) (mul_nonneg hw hpos)
      · intro p hp
        have h := weight_le_inv hσ (pprime p hp).pos
        have hf : 1 ≤ factor p ^ 200 := one_le_pow₀ (factor_ge_one (pprime p hp))
        have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hf)
        change (1-weight σ p)+weight σ p * factor p^200 ≤ 1+(factor p^200-1)/(p:ℝ)
        rw [div_eq_mul_inv] at *
        nlinarith only [hh]
    _ ≤ Real.exp (2 * (200:ℝ) / 5000) := EulerTail.finite_product 5000 200 (by decide) (by decide) _ pbig
    _ ≤ _ := by
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 2*(200:ℝ)/5000) (by norm_num))).2
      linarith

end CoreTotient

namespace FullMoment
open Finset Filter Topology
open CoreTotient DirichletProb
noncomputable section

lemma weight_prime_le {σ : ℝ} (hσ : 1 < σ) {p : ℕ} (hp : p.Prime) :
    weight σ p ≤ 1/(p:ℝ) := by
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h := Real.rpow_le_rpow_of_exponent_le h1 (show -σ ≤ -1 by linarith)
  simpa [weight, hp.ne_zero, Real.rpow_neg_one, one_div] using h

lemma trunc_moment (σ : ℝ) (hσ : 1 < σ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (K : ℕ) :
    (∑' n : ℕ, weight σ n * trunc S K n) =
      mass σ Set.univ * ∏ p ∈ S, (1 + weight σ p * (factor p ^ K - 1)) := by
  classical
  let q : S → ℕ := fun p => p.val
  let v : S → Fin 3 → ℝ := fun p t => if t=0 then 1 else factor p.val ^ K
  have hz (i : S) : q i ≠ 0 := (hS i.val i.property).ne_zero
  have hp (i j : S) (hij : i ≠ j) : Nat.Coprime (q i) (q j) := by
    apply (Nat.coprime_primes (hS i.val i.property) (hS j.val j.property)).2
    intro h
    apply hij
    exact Subtype.ext h
  have hh := moment_finite σ hσ q v hz hp
  have hprod (n : ℕ) : (∏ i : S, v i (state (q i) n)) = trunc S K n := by
    unfold trunc
    calc
      _ = ∏ i : S, (if i.val ∣ n then factor i.val ^ K else 1) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hd : i.val^2 ∣ n → i.val ∣ n := fun h => dvd_trans (dvd_pow_self i.val (by omega)) h
        simp only [v, q, state]
        split_ifs <;> simp_all
      _ = _ := (Finset.prod_subtype (p := fun p : ℕ => p ∈ S) S (fun _ => Iff.rfl)
        (fun p => if p ∣ n then factor p ^ K else 1)).symm
  have hlocal (i : S) :
      ((1 - weight σ (q i))*v i 0 +
          (weight σ (q i) - weight σ (q i^2))*v i 1 + weight σ (q i^2)*v i 2) =
        1 + weight σ i.val * (factor i.val^K - 1) := by
    dsimp [v,q]
    ring
  simp_rw [hprod] at hh
  simp_rw [hlocal] at hh
  have hp' : (∏ i : S, (1 + weight σ i.val * (factor i.val ^ K - 1))) =
      ∏ p ∈ S, (1 + weight σ p * (factor p ^ K - 1)) :=
    (Finset.prod_subtype (p := fun p : ℕ => p ∈ S) S (fun _ => Iff.rfl)
      (fun p => 1 + weight σ p * (factor p ^ K - 1))).symm
  rw [hp'] at hh
  exact hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma head_rat : (∏ p ∈ (Finset.range 198).filter Nat.Prime,
    (1 + (((p:ℚ)/((p:ℚ)-1))^10-1)/(p:ℚ))) * ((197:ℚ)/187)^2 ≤ 70000 := by
  decide +kernel


lemma head_real : (∏ p ∈ (Finset.range 198).filter Nat.Prime,
    (1 + (factor p ^ 10 - 1)/(p:ℝ))) * ((197:ℝ)/187)^2 ≤ 70000 := by
  have h := (Rat.cast_le.mpr head_rat :
    (((∏ p ∈ (Finset.range 198).filter Nat.Prime,
      (1 + (((p:ℚ)/((p:ℚ)-1))^10-1)/(p:ℚ))) * ((197:ℚ)/187)^2 : ℚ) : ℝ) ≤ 70000)
  push_cast at h
  simpa [factor] using h

lemma exp_tail_bound : Real.exp (20/197) ≤ ((197:ℝ)/187)^2 := by
  have hh := Real.exp_bound_div_one_sub_of_interval (x := (10:ℝ)/197) (by norm_num) (by norm_num)
  have hh' : Real.exp ((10:ℝ)/197) ≤ 197/187 := by norm_num at hh ⊢; linarith
  have he : Real.exp ((20:ℝ)/197) = Real.exp ((10:ℝ)/197)^2 := by
    rw [sq, ← Real.exp_add]; congr 1 <;> ring
  rw [he]
  nlinarith [Real.exp_pos ((10:ℝ)/197), sq_nonneg (Real.exp ((10:ℝ)/197) - 197/187)]


lemma factor_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ factor p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold factor
  apply (le_div_iff₀ (by linarith)).2
  linarith

def upperFactor (p : ℕ) : ℝ := 1 + (factor p ^ 10 - 1)/(p:ℝ)

lemma upper_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ upperFactor p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hf : 1 ≤ factor p ^ 10 := one_le_pow₀ (factor_ge_one hp)
  unfold upperFactor
  have : 0 ≤ (factor p ^ 10 - 1)/(p:ℝ) := div_nonneg (by linarith) hp'.le
  linarith

lemma finite_bound (σ : ℝ) (hσ : 1 < σ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑' n : ℕ, weight σ n * trunc S 10 n) ≤ 70000 * mass σ Set.univ := by
  classical
  let H := S.filter (fun p => p ≤ 197)
  let T := S.filter (fun p => ¬ p ≤ 197)
  have hHead : (∏ p ∈ H, upperFactor p) ≤
      ∏ p ∈ (Finset.range 198).filter Nat.Prime, upperFactor p := by
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      simp only [H, Finset.mem_filter] at hp
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hS p hp.1⟩
    · intro p hp
      exact (upper_ge_one (hS p (Finset.mem_filter.mp hp).1)).trans' (by norm_num)
    · intro p hp _
      exact upper_ge_one (Finset.mem_filter.mp hp).2
  have hTail : (∏ p ∈ T, upperFactor p) ≤ ((197:ℝ)/187)^2 := by
    calc
      _ ≤ Real.exp (2*(10:ℝ)/197) := by
        apply EulerTail.finite_product 197 10 (by norm_num) (by norm_num) T
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        omega
      _ ≤ _ := by convert exp_tail_bound using 1 <;> norm_num
  have hUpper : (∏ p ∈ S, upperFactor p) ≤ 70000 := by
    have hspl := Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ 197) upperFactor
    have hh0 : 0 ≤ ∏ p ∈ H, upperFactor p := Finset.prod_nonneg fun p hp =>
      (upper_ge_one (hS p (Finset.mem_filter.mp hp).1)).trans' (by norm_num)
    have ht0 : 0 ≤ ((197:ℝ)/187)^2 := by positivity
    have hm := mul_le_mul hHead hTail (Finset.prod_nonneg fun p hp =>
      (upper_ge_one (hS p (Finset.mem_filter.mp hp).1)).trans' (by norm_num)) (Finset.prod_nonneg fun p hp =>
      (upper_ge_one (Finset.mem_filter.mp hp).2).trans' (by norm_num))
    have hr := head_real
    change (∏ p ∈ (Finset.range 198).filter Nat.Prime, upperFactor p) * _ ≤ _ at hr
    rw [← hspl]
    exact le_trans hm hr
  have hf : (∏ p ∈ S, (1 + weight σ p * (factor p ^ 10 - 1))) ≤
      ∏ p ∈ S, upperFactor p := by
    apply Finset.prod_le_prod
    · intro p hp
      have hnon : 0 ≤ weight σ p := weight_nonneg σ p
      have hfac : 0 ≤ factor p ^ 10 - 1 := by
        have := one_le_pow₀ (factor_ge_one (hS p hp)) (n := 10); linarith
      positivity
    · intro p hp
      have hfac : 0 ≤ factor p ^ 10 - 1 := by
        have := one_le_pow₀ (factor_ge_one (hS p hp)) (n := 10); linarith
      have h := mul_le_mul_of_nonneg_right (weight_prime_le hσ (hS p hp)) hfac
      unfold upperFactor
      simp only [one_div] at h
      rw [div_eq_mul_inv]
      nlinarith
  rw [trunc_moment σ hσ S hS]
  nlinarith [mass_univ_pos hσ]

 theorem full_moment (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n => weight σ n * CoreTotient.ratio n ^ 10) ∧
      (∑' n, weight σ n * CoreTotient.ratio n ^ 10) ≤ 70000 * mass σ Set.univ := by
  apply finite_moment_to_full (weight σ) (weight_summable hσ) (weight_nonneg σ)
  · simp [weight]
  · exact fun S hS => finite_bound σ hσ S hS
end
end FullMoment

namespace DensityCert

def scale : ℕ := 10^12

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def factor (h p : ℕ) : ℕ := ceilDiv (scale * (p-1)) p +
  ceilDiv (scale * p^(h-2)) ((p-1)^(h-1))

def productUpper (h : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun acc p => ceilDiv (acc * factor h p) scale) scale

def trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]

def trialPrime (n : ℕ) : Bool :=
  trialPrimes.all (fun p => n == p || n % p != 0)

def midPrimes : List ℕ := (List.range 5001).filter fun n => 73 < n && trialPrime n

set_option maxRecDepth 16384 in
theorem moment200_bound : 75 * productUpper 200 midPrimes < 230 * scale := by
  decide

def scaleHead : ℕ := 10^80

def headPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

def headFactor (p : ℕ) : ℕ := ceilDiv (scaleHead * p^200) ((p-1)^200)

def headSum : List ℕ → ℕ → ℕ → ℕ
  | [], weight, power => ceilDiv (weight * min scaleHead (ceilDiv (10*power) 3)) scaleHead
  | p :: ps, weight, power =>
    headSum ps (ceilDiv (weight*(p-1)) p) power +
      headSum ps (ceilDiv (weight*(p-1)) (p*p))
        (min scaleHead (ceilDiv (power * headFactor p) scaleHead))



def tailPrimes : List ℕ := [37,41,43,47,53,59,61,67,71,73]

def tailProb : ℕ := tailPrimes.foldl
  (fun z p => ceilDiv (z * (p*p-1)) (p*p)) scaleHead

def tailMoment : ℕ := tailPrimes.foldl (fun z p => ceilDiv
  (z * (ceilDiv (scaleHead*(p-1)) p + ceilDiv (scaleHead*p^198) ((p-1)^199))) scaleHead) scaleHead

def probBound : ℕ := 99616678949998376187864493479374498590523570402629219042117301886041409520758159

def momentBound : ℕ := 199214161922586591770520834198776808410274377025305378350234614933010336064916195411

theorem tail_prob_bound : tailProb ≤ probBound := by decide

theorem tail_moment_bound : tailMoment ≤ momentBound := by decide

def coarse (weight power : ℕ) : ℕ := min (ceilDiv (weight * probBound) scaleHead)
  (ceilDiv ((ceilDiv (weight * ceilDiv (10 * power) 3) scaleHead) * momentBound) scaleHead)

def selected : List ℕ := [13,131,259,515,67,3,21,101,165,197,277,533,293,549,325,149,581,57]

def headFront : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], mask, _, weight, power =>
    if mask ∈ selected then headSum tailPrimes weight power else coarse weight power
  | p :: ps, mask, bit, weight, power =>
    headFront ps mask (bit*2) (ceilDiv (weight*(p-1)) p) power +
    headFront ps (mask+bit) (bit*2) (ceilDiv (weight*(p-1)) (p*p))
      (min scaleHead (ceilDiv (power * headFactor p) scaleHead))



def prefixState (mask : ℕ) : ℕ × ℕ :=
  (List.range 4).foldl (fun st i =>
    let p := [3,5,7,11][i]!
    if (mask / 2^i) % 2 = 1 then
      (ceilDiv (st.1*(p-1)) (p*p), min scaleHead (ceilDiv (st.2 * headFactor p) scaleHead))
    else (ceilDiv (st.1*(p-1)) p, st.2)) (scaleHead, ceilDiv scaleHead (2^200))

def headBlock (mask : ℕ) : ℕ :=
  let st := prefixState mask
  headFront [13,17,19,23,29,31] mask 16 st.1 st.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
theorem head_bound_blocks :
    3 * 100000 * (headBlock 0 + headBlock 1 + headBlock 2 + headBlock 3 + headBlock 4 + headBlock 5 + headBlock 6 + headBlock 7 + headBlock 8 + headBlock 9 + headBlock 10 + headBlock 11 + headBlock 12 + headBlock 13 + headBlock 14 + headBlock 15) < 224 * 16 * scaleHead := by
  unfold scaleHead
  decide
end DensityCert

namespace Rounding

abbrev ceilDiv := DensityCert.ceilDiv

lemma ceil_div_nat (a b : ℕ) (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv DensityCert.ceilDiv
  have h := Nat.div_add_mod (a+b-1) b
  have hr := Nat.mod_lt (a+b-1) hb
  omega

lemma ceil_div_rat (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / b ≤ (ceilDiv a b : ℚ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℚ) < b)).2
  have h := ceil_div_nat a b hb
  rw [mul_comm]
  exact_mod_cast h

def foldUpper (S : ℕ) (v : ℕ → ℕ) (ps : List ℕ) (acc : ℕ) : ℕ :=
  ps.foldl (fun z p => ceilDiv (z * v p) S) acc

lemma foldUpper_bound (S : ℕ) (hS : 0 < S) (v : ℕ → ℕ) (f : ℕ → ℚ)
    (ps : List ℕ) (hf0 : ∀ p ∈ ps, 0 ≤ f p)
    (hf : ∀ p ∈ ps, f p ≤ (v p : ℚ) / S) (acc : ℕ) :
    ((acc : ℚ) / S) * (ps.map f).prod ≤ (foldUpper S v ps acc : ℚ) / S := by
  induction ps generalizing acc with
  | nil => simp [foldUpper]
  | cons p ps ih =>
    have hp := hf p (by simp)
    have hpos : (0 : ℚ) < S := by exact_mod_cast hS
    have hsuf : 0 ≤ (ps.map f).prod := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hf0 i (by simp [hi])
    have step : (acc : ℚ) * f p ≤ (ceilDiv (acc * v p) S : ℚ) := by
      calc
        (acc : ℚ) * f p ≤ (acc : ℚ) * ((v p : ℚ) / S) :=
          mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
        _ = ((acc * v p : ℕ) : ℚ) / S := by push_cast; ring
        _ ≤ (ceilDiv (acc * v p) S : ℚ) := ceil_div_rat _ _ hS
    have ih' := ih (fun i hi => hf0 i (by simp [hi]))
      (fun i hi => hf i (by simp [hi])) (ceilDiv (acc*v p) S)
    simp only [List.map_cons, List.prod_cons, foldUpper, List.foldl_cons] at *
    have hs := mul_le_mul_of_nonneg_right step hsuf
    field_simp at *
    nlinarith

lemma factor_bound (p h : ℕ) (hp : 2 ≤ p) :
    ((p-1 : ℕ) : ℚ) / p + (p : ℚ)^(h-2) / ((p-1 : ℕ) : ℚ)^(h-1) ≤
      (DensityCert.factor h p : ℚ) / DensityCert.scale := by
  have hscale : 0 < DensityCert.scale := by norm_num [DensityCert.scale]
  have hp0 : 0 < p := by omega
  have hp1 : 0 < p - 1 := by omega
  have h1 := ceil_div_rat (DensityCert.scale * (p-1)) p hp0
  have h2 := ceil_div_rat (DensityCert.scale * p^(h-2)) ((p-1)^(h-1)) (pow_pos hp1 _)
  unfold DensityCert.factor
  push_cast at h1 h2 ⊢
  have hs : (0:ℚ) < DensityCert.scale := by exact_mod_cast hscale
  have hsne : (DensityCert.scale:ℚ) ≠ 0 := ne_of_gt hs
  have hpne : (p:ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hp1ne : ((p-1:ℕ):ℚ) ≠ 0 := by exact_mod_cast (show p-1 ≠ 0 by omega)
  apply (le_div_iff₀ hs).2
  have h1' : (DensityCert.scale:ℚ) * (((p-1:ℕ):ℚ) / p) ≤ (ceilDiv (DensityCert.scale * (p-1)) p : ℚ) := by
    convert h1 using 1
    all_goals ring
  have h2' : (DensityCert.scale:ℚ) * ((p:ℚ)^(h-2) / ((p-1:ℕ):ℚ)^(h-1)) ≤
      (ceilDiv (DensityCert.scale * p^(h-2)) ((p-1)^(h-1)) : ℚ) := by
    convert h2 using 1
    all_goals ring
  linarith

lemma squarefree_product_bound (h : ℕ) (ps : List ℕ) (hp : ∀ p ∈ ps, 2 ≤ p) :
    (ps.map (fun p => ((p-1 : ℕ) : ℚ) / p +
      (p : ℚ)^(h-2) / ((p-1 : ℕ) : ℚ)^(h-1))).prod ≤
      (DensityCert.productUpper h ps : ℚ) / DensityCert.scale := by
  have hscale : 0 < DensityCert.scale := by norm_num [DensityCert.scale]
  have hf0 : ∀ p ∈ ps, 0 ≤ ((p-1 : ℕ) : ℚ) / p +
      (p : ℚ)^(h-2) / ((p-1 : ℕ) : ℚ)^(h-1) := by
    intro p hmem
    positivity
  have hf : ∀ p ∈ ps, ((p-1 : ℕ) : ℚ) / p +
      (p : ℚ)^(h-2) / ((p-1 : ℕ) : ℚ)^(h-1) ≤
      (DensityCert.factor h p : ℚ) / DensityCert.scale := by
    intro p hmem
    exact factor_bound p h (hp p hmem)
  have hbound := foldUpper_bound DensityCert.scale hscale (DensityCert.factor h)
    (fun p => ((p-1 : ℕ) : ℚ) / p +
      (p : ℚ)^(h-2) / ((p-1 : ℕ) : ℚ)^(h-1)) ps hf0 hf DensityCert.scale
  have hscaleq : (DensityCert.scale : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hscale)
  simpa [foldUpper, DensityCert.productUpper, hscaleq] using hbound

lemma round_mul (S W a b : ℕ) (hS : 0 < S) (hb : 0 < b) :
    (W : ℚ) / S * ((a : ℚ) / b) ≤ (ceilDiv (W*a) b : ℚ) / S := by
  have h := ceil_div_rat (W*a) b hb
  have hs : (0:ℚ) < S := by exact_mod_cast hS
  push_cast at h
  calc
    (W : ℚ) / S * ((a : ℚ) / b) = ((W : ℚ) * a / b) / S := by ring
    _ ≤ (ceilDiv (W*a) b : ℚ) / S := div_le_div_of_nonneg_right h hs.le

lemma head_factor_bound (p : ℕ) (hp : 2 ≤ p) :
    ((p : ℚ) / ((p-1 : ℕ) : ℚ))^200 ≤
      (DensityCert.headFactor p : ℚ) / DensityCert.scaleHead := by
  have hS : 0 < DensityCert.scaleHead := by norm_num [DensityCert.scaleHead]
  have hp1 : 0 < p-1 := by omega
  have h := ceil_div_rat (DensityCert.scaleHead * p^200) ((p-1)^200) (pow_pos hp1 _)
  have hs : (0:ℚ) < DensityCert.scaleHead := by exact_mod_cast hS
  unfold DensityCert.headFactor
  apply (le_div_iff₀ hs).2
  push_cast at h
  rw [div_pow]
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

lemma min_scaled (S A : ℕ) (hS : 0 < S) :
    min (1 : ℚ) ((A : ℚ) / S) = ((min S A : ℕ) : ℚ) / S := by
  have hs : (0:ℚ) < S := by exact_mod_cast hS
  by_cases h : S ≤ A
  · have h' : (1:ℚ) ≤ (A:ℚ)/S := (le_div_iff₀ hs).2 (by simpa using (show (S:ℚ) ≤ A by exact_mod_cast h))
    simp [min_eq_left h, min_eq_left h', ne_of_gt hs]
  · have h' : (A:ℚ)/S ≤ 1 := (div_le_one hs).2 (by exact_mod_cast (Nat.le_of_not_ge h))
    simp [min_eq_right (Nat.le_of_not_ge h), min_eq_right h']

def wzero (p : ℕ) : ℚ := ((p-1 : ℕ) : ℚ) / p

def wone (p : ℕ) : ℚ := ((p-1 : ℕ) : ℚ) / (p*p : ℕ)

def pfactor (p : ℕ) : ℚ := ((p:ℚ) / ((p-1 : ℕ):ℚ)) ^ 200

def exactSum : List ℕ → ℚ → ℚ → ℚ
  | [], w, r => w * min 1 ((10/3)*r)
  | p::ps, w, r => exactSum ps (w*wzero p) r +
      exactSum ps (w*wone p) (min 1 (r*pfactor p))

lemma exactSum_bound (ps : List ℕ) (hp : ∀ p ∈ ps, 2 ≤ p)
    (w r : ℚ) (W P : ℕ) (hw0 : 0 ≤ w) (hw : w ≤ (W:ℚ)/DensityCert.scaleHead)
    (hr0 : 0 ≤ r) (hr : r ≤ (P:ℚ)/DensityCert.scaleHead) :
    exactSum ps w r ≤ (DensityCert.headSum ps W P : ℚ) / DensityCert.scaleHead := by
  have hsN : 0 < DensityCert.scaleHead := by norm_num [DensityCert.scaleHead]
  have hs : (0:ℚ) < DensityCert.scaleHead := by exact_mod_cast hsN
  induction ps generalizing w r W P with
  | nil =>
    simp only [exactSum, DensityCert.headSum]
    have hlin : (10/3:ℚ)*r ≤ (ceilDiv (10*P) 3 : ℚ) / DensityCert.scaleHead := by
      have h := round_mul DensityCert.scaleHead P 10 3 hsN (by omega)
      push_cast at h
      rw [show P*10 = 10*P by omega] at h
      nlinarith
    have hmin : min (1:ℚ) ((10/3)*r) ≤
        ((min DensityCert.scaleHead (ceilDiv (10*P) 3) : ℕ):ℚ) / DensityCert.scaleHead := by
      rw [← min_scaled _ _ hsN]
      exact min_le_min_left _ hlin
    have hm0 : 0 ≤ min (1:ℚ) ((10/3)*r) := le_min (by norm_num) (by positivity)
    have hprod := mul_le_mul hw hmin hm0 (by positivity : (0:ℚ) ≤ (W:ℚ)/DensityCert.scaleHead)
    have hround := round_mul DensityCert.scaleHead W (min DensityCert.scaleHead (ceilDiv (10*P) 3)) DensityCert.scaleHead hsN hsN
    exact hprod.trans hround
  | cons p ps ih =>
    have hp' : 2 ≤ p := hp p (by simp)
    have hps : ∀ q ∈ ps, 2 ≤ q := fun q hq => hp q (by simp [hq])
    have hp0 : 0 < p := by omega
    have hp1 : 0 < p-1 := by omega
    have hwz : 0 ≤ wzero p := by unfold wzero; positivity
    have hwo : 0 ≤ wone p := by unfold wone; positivity
    have hpf : 0 ≤ pfactor p := by unfold pfactor; positivity
    have h0 : w * wzero p ≤ (ceilDiv (W*(p-1)) p : ℚ) / DensityCert.scaleHead := by
      calc
        _ ≤ ((W:ℚ)/DensityCert.scaleHead) * wzero p := mul_le_mul_of_nonneg_right hw hwz
        _ ≤ _ := round_mul _ _ _ _ hsN hp0
    have h1 : w * wone p ≤ (ceilDiv (W*(p-1)) (p*p) : ℚ) / DensityCert.scaleHead := by
      calc
        _ ≤ ((W:ℚ)/DensityCert.scaleHead) * wone p := mul_le_mul_of_nonneg_right hw hwo
        _ ≤ _ := round_mul _ _ _ _ hsN (by positivity)
    have hfp := head_factor_bound p hp'
    have hrbound : r * pfactor p ≤
        (ceilDiv (P * DensityCert.headFactor p) DensityCert.scaleHead : ℚ) / DensityCert.scaleHead := by
      calc
        _ ≤ ((P:ℚ)/DensityCert.scaleHead) * ((DensityCert.headFactor p:ℚ)/DensityCert.scaleHead) :=
          mul_le_mul hr hfp hpf (by positivity)
        _ ≤ _ := round_mul _ _ _ _ hsN hsN
    have hrcap : min 1 (r*pfactor p) ≤
        ((min DensityCert.scaleHead (ceilDiv (P * DensityCert.headFactor p) DensityCert.scaleHead):ℕ):ℚ) / DensityCert.scaleHead := by
      rw [← min_scaled _ _ hsN]
      exact min_le_min_left _ hrbound
    have hrpos : 0 ≤ min 1 (r*pfactor p) := le_min (by norm_num) (by positivity)
    have hA := ih hps (w*wzero p) r (ceilDiv (W*(p-1)) p) P (by positivity) h0 hr0 hr
    have hB := ih hps (w*wone p) (min 1 (r*pfactor p)) (ceilDiv (W*(p-1)) (p*p))
      (min DensityCert.scaleHead (ceilDiv (P*DensityCert.headFactor p) DensityCert.scaleHead)) (by positivity) h1 hrpos hrcap
    simp only [exactSum, DensityCert.headSum, Nat.cast_add, add_div]
    exact add_le_add hA hB

lemma exactSum_prob (ps : List ℕ) (w r : ℚ) (hw : 0 ≤ w) :
    exactSum ps w r ≤ w * (ps.map (fun p => wzero p + wone p)).prod := by
  induction ps generalizing w r with
  | nil =>
    simp only [exactSum, List.map_nil, List.prod_nil, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (1:ℚ) ((10/3)*r)) hw]
  | cons p ps ih =>
    have hz : 0 ≤ wzero p := by unfold wzero; positivity
    have ho : 0 ≤ wone p := by unfold wone; positivity
    have h0 := ih (w*wzero p) r (by positivity)
    have h1 := ih (w*wone p) (min 1 (r*pfactor p)) (by positivity)
    simp only [exactSum, List.map_cons, List.prod_cons]
    nlinarith

lemma exactSum_moment (ps : List ℕ) (w r : ℚ) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    exactSum ps w r ≤ w * ((10/3)*r) *
      (ps.map (fun p => wzero p + wone p * pfactor p)).prod := by
  induction ps generalizing w r with
  | nil =>
    simp only [exactSum, List.map_nil, List.prod_nil, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right (1:ℚ) ((10/3)*r)) hw]
  | cons p ps ih =>
    have hz : 0 ≤ wzero p := by unfold wzero; positivity
    have ho : 0 ≤ wone p := by unfold wone; positivity
    have hp : 0 ≤ pfactor p := by unfold pfactor; positivity
    have hr' : 0 ≤ min 1 (r*pfactor p) := le_min (by norm_num) (by positivity)
    have h0 := ih (w*wzero p) r (by positivity) hr
    have h1 := ih (w*wone p) (min 1 (r*pfactor p)) (by positivity) hr'
    have hprod : 0 ≤ (ps.map (fun p => wzero p + wone p * pfactor p)).prod := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      unfold wzero wone pfactor
      positivity
    have hmin := min_le_right (1:ℚ) (r*pfactor p)
    have hmul := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (w*wone p)*(10/3)*
      (ps.map (fun p => wzero p + wone p * pfactor p)).prod by positivity)
    simp only [exactSum, List.map_cons, List.prod_cons]
    nlinarith

def massFactor (p : ℕ) : ℕ := p*p-1

def momentFactor (p : ℕ) : ℕ :=
  ceilDiv (DensityCert.scaleHead*(p-1)) p +
  ceilDiv (DensityCert.scaleHead*p^198) ((p-1)^199)

lemma wsum_eq (p : ℕ) (hp : 2 ≤ p) :
    wzero p + wone p = ((massFactor p : ℕ) : ℚ) / (p*p : ℕ) := by
  have hp1 : 1 ≤ p := by omega
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  unfold wzero wone massFactor
  push_cast [Nat.cast_sub (by nlinarith : 1 ≤ p*p), Nat.cast_sub hp1]
  field_simp
  ring


def foldVariable (v den : ℕ → ℕ) (ps : List ℕ) (acc : ℕ) : ℕ :=
  ps.foldl (fun z p => ceilDiv (z*v p) (den p)) acc

lemma foldVariable_bound (S : ℕ) (hS : 0 < S) (v den : ℕ → ℕ) (f : ℕ → ℚ)
    (ps : List ℕ) (hf0 : ∀ p ∈ ps, 0 ≤ f p) (hden : ∀ p ∈ ps, 0 < den p)
    (hf : ∀ p ∈ ps, f p ≤ (v p : ℚ) / den p) (acc : ℕ) :
    ((acc : ℚ) / S) * (ps.map f).prod ≤ (foldVariable v den ps acc : ℚ) / S := by
  induction ps generalizing acc with
  | nil => simp [foldVariable]
  | cons p ps ih =>
    have hp := hf p (by simp)
    have hsuf : 0 ≤ (ps.map f).prod := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hf0 i (by simp [hi])
    have step : (acc : ℚ) * f p ≤ (ceilDiv (acc * v p) (den p) : ℚ) := by
      calc
        (acc : ℚ) * f p ≤ (acc : ℚ) * ((v p : ℚ) / den p) :=
          mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
        _ = ((acc * v p : ℕ) : ℚ) / den p := by push_cast; ring
        _ ≤ (ceilDiv (acc * v p) (den p) : ℚ) := ceil_div_rat _ _ (hden p (by simp))
    have ih' := ih (fun i hi => hf0 i (by simp [hi])) (fun i hi => hden i (by simp [hi]))
      (fun i hi => hf i (by simp [hi])) (ceilDiv (acc*v p) (den p))
    simp only [List.map_cons, List.prod_cons, foldVariable, List.foldl_cons] at *
    have hs := mul_le_mul_of_nonneg_right step hsuf
    field_simp at *
    nlinarith

lemma tail_prob_real :
    (DensityCert.tailPrimes.map (fun p => wzero p + wone p)).prod ≤
      (DensityCert.probBound : ℚ) / DensityCert.scaleHead := by
  have hp : ∀ p ∈ DensityCert.tailPrimes, 2 ≤ p := by decide
  have hs : 0 < DensityCert.scaleHead := by norm_num [DensityCert.scaleHead]
  have hp0 : ∀ p ∈ DensityCert.tailPrimes, 0 ≤ wzero p + wone p := by
    intro p h
    unfold wzero wone
    positivity
  have hden : ∀ p ∈ DensityCert.tailPrimes, 0 < p*p := by
    intro p h
    have := hp p h
    positivity
  have hpf : ∀ p ∈ DensityCert.tailPrimes,
      wzero p + wone p ≤ ((massFactor p:ℕ):ℚ)/(p*p:ℕ) := by
    intro p h
    exact le_of_eq (wsum_eq p (hp p h))
  have hfold := foldVariable_bound DensityCert.scaleHead hs massFactor (fun p => p*p)
    (fun p => wzero p+wone p) DensityCert.tailPrimes hp0 hden hpf DensityCert.scaleHead
  have hcert : foldVariable massFactor (fun p => p*p) DensityCert.tailPrimes DensityCert.scaleHead ≤ DensityCert.probBound := by
    exact DensityCert.tail_prob_bound
  have hsQ : (DensityCert.scaleHead:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
  have hfold' : (DensityCert.tailPrimes.map (fun p => wzero p+wone p)).prod ≤
      (foldVariable massFactor (fun p => p*p) DensityCert.tailPrimes DensityCert.scaleHead : ℚ)/DensityCert.scaleHead := by
    simpa [hsQ] using hfold
  exact hfold'.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcert) (by positivity))

lemma moment_factor_real (p : ℕ) (hp : 2 ≤ p) :
    wzero p + wone p * pfactor p ≤ (momentFactor p : ℚ) / DensityCert.scaleHead := by
  have hsN : 0 < DensityCert.scaleHead := by norm_num [DensityCert.scaleHead]
  have hp0 : 0 < p := by omega
  have hp1 : 0 < p-1 := by omega
  have h1 := ceil_div_rat (DensityCert.scaleHead * (p-1)) p hp0
  have h2 := ceil_div_rat (DensityCert.scaleHead * p^198) ((p-1)^199) (pow_pos hp1 _)
  have hs : (0:ℚ) < DensityCert.scaleHead := by exact_mod_cast hsN
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hq : ((p-1:ℕ):ℚ) ≠ 0 := by exact_mod_cast (show p-1 ≠ 0 by omega)
  have heq : wone p * pfactor p = (p:ℚ)^198 / ((p-1:ℕ):ℚ)^199 := by
    unfold wone pfactor
    push_cast
    rw [div_pow]
    field_simp
  unfold momentFactor
  apply (le_div_iff₀ hs).2
  rw [heq]
  unfold wzero
  push_cast at h1 h2 ⊢
  have h1' : (DensityCert.scaleHead:ℚ) * (((p-1:ℕ):ℚ) / p) ≤
      (ceilDiv (DensityCert.scaleHead * (p-1)) p : ℚ) := by
    convert h1 using 1
    all_goals ring
  have h2' : (DensityCert.scaleHead:ℚ) * ((p:ℚ)^198 / ((p-1:ℕ):ℚ)^199) ≤
      (ceilDiv (DensityCert.scaleHead * p^198) ((p-1)^199) : ℚ) := by
    convert h2 using 1
    all_goals ring
  nlinarith

lemma tail_moment_real :
    (DensityCert.tailPrimes.map (fun p => wzero p + wone p * pfactor p)).prod ≤
      (DensityCert.momentBound : ℚ) / DensityCert.scaleHead := by
  have hp : ∀ p ∈ DensityCert.tailPrimes, 2 ≤ p := by decide
  have hs : 0 < DensityCert.scaleHead := by norm_num [DensityCert.scaleHead]
  have hp0 : ∀ p ∈ DensityCert.tailPrimes, 0 ≤ wzero p + wone p * pfactor p := by
    intro p h
    unfold wzero wone pfactor
    positivity
  have hpf : ∀ p ∈ DensityCert.tailPrimes,
      wzero p + wone p * pfactor p ≤ (momentFactor p : ℚ)/DensityCert.scaleHead := by
    intro p h
    exact moment_factor_real p (hp p h)
  have hfold := foldUpper_bound DensityCert.scaleHead hs momentFactor (fun p => wzero p+wone p*pfactor p)
    DensityCert.tailPrimes hp0 hpf DensityCert.scaleHead
  have hcert : foldUpper DensityCert.scaleHead momentFactor DensityCert.tailPrimes DensityCert.scaleHead ≤ DensityCert.momentBound := by
    exact DensityCert.tail_moment_bound
  have hsQ : (DensityCert.scaleHead:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
  have hfold' : (DensityCert.tailPrimes.map (fun p => wzero p+wone p*pfactor p)).prod ≤
      (foldUpper DensityCert.scaleHead momentFactor DensityCert.tailPrimes DensityCert.scaleHead : ℚ)/DensityCert.scaleHead := by
    simpa [hsQ] using hfold
  exact hfold'.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcert) (by positivity))

lemma coarse_bound (w r : ℚ) (W P : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ (W:ℚ)/DensityCert.scaleHead) (hr0 : 0 ≤ r)
    (hr : r ≤ (P:ℚ)/DensityCert.scaleHead) :
    exactSum DensityCert.tailPrimes w r ≤ (DensityCert.coarse W P:ℚ)/DensityCert.scaleHead := by
  have hsN : 0 < DensityCert.scaleHead := by norm_num [DensityCert.scaleHead]
  have hs : (0:ℚ) < DensityCert.scaleHead := by exact_mod_cast hsN
  have hmass0 : 0 ≤ (DensityCert.tailPrimes.map (fun p => wzero p + wone p)).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    unfold wzero wone
    positivity
  have hmom0 : 0 ≤ (DensityCert.tailPrimes.map (fun p => wzero p + wone p * pfactor p)).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    unfold wzero wone pfactor
    positivity
  have hprob := exactSum_prob DensityCert.tailPrimes w r hw0
  have hpbound : exactSum DensityCert.tailPrimes w r ≤
      (ceilDiv (W*DensityCert.probBound) DensityCert.scaleHead:ℚ)/DensityCert.scaleHead := by
    calc
      _ ≤ w * (DensityCert.tailPrimes.map (fun p => wzero p+wone p)).prod := hprob
      _ ≤ ((W:ℚ)/DensityCert.scaleHead) * ((DensityCert.probBound:ℚ)/DensityCert.scaleHead) :=
        mul_le_mul hw tail_prob_real hmass0 (by positivity)
      _ ≤ _ := round_mul _ _ _ _ hsN hsN
  have hlin : (10/3:ℚ)*r ≤ (ceilDiv (10*P) 3:ℚ)/DensityCert.scaleHead := by
    have h := round_mul DensityCert.scaleHead P 10 3 hsN (by omega)
    push_cast at h
    rw [show P*10=10*P by omega] at h
    nlinarith
  let E := ceilDiv (W*ceilDiv (10*P) 3) DensityCert.scaleHead
  have he : w * ((10/3)*r) ≤ (E:ℚ)/DensityCert.scaleHead := by
    calc
      _ ≤ ((W:ℚ)/DensityCert.scaleHead) * ((ceilDiv (10*P) 3:ℚ)/DensityCert.scaleHead) :=
        mul_le_mul hw hlin (by positivity) (by positivity)
      _ ≤ _ := round_mul _ _ _ _ hsN hsN
  have hmombound : exactSum DensityCert.tailPrimes w r ≤
      (ceilDiv (E*DensityCert.momentBound) DensityCert.scaleHead:ℚ)/DensityCert.scaleHead := by
    calc
      _ ≤ w * ((10/3)*r) * (DensityCert.tailPrimes.map (fun p => wzero p+wone p*pfactor p)).prod :=
        exactSum_moment _ _ _ hw0 hr0
      _ ≤ ((E:ℚ)/DensityCert.scaleHead) * ((DensityCert.momentBound:ℚ)/DensityCert.scaleHead) :=
        mul_le_mul he tail_moment_real hmom0 (by positivity)
      _ ≤ _ := round_mul _ _ _ _ hsN hsN
  unfold DensityCert.coarse
  rw [Nat.cast_min]
  rw [← min_div_div_right hs.le]
  exact le_min hpbound hmombound

lemma headFront_bound (ps : List ℕ) (hp : ∀ p ∈ ps, 2 ≤ p) (mask bit : ℕ)
    (w r : ℚ) (W P : ℕ) (hw0 : 0 ≤ w) (hw : w ≤ (W:ℚ)/DensityCert.scaleHead)
    (hr0 : 0 ≤ r) (hr : r ≤ (P:ℚ)/DensityCert.scaleHead) :
    exactSum (ps ++ DensityCert.tailPrimes) w r ≤
      (DensityCert.headFront ps mask bit W P : ℚ) / DensityCert.scaleHead := by
  have hsN : 0 < DensityCert.scaleHead := by norm_num [DensityCert.scaleHead]
  induction ps generalizing w r W P mask bit with
  | nil =>
    simp only [List.nil_append, DensityCert.headFront]
    split_ifs
    · have htail : ∀ p ∈ DensityCert.tailPrimes, 2 ≤ p := by decide
      exact exactSum_bound _ htail w r W P hw0 hw hr0 hr
    · exact coarse_bound w r W P hw0 hw hr0 hr
  | cons p ps ih =>
    have hp' : 2 ≤ p := hp p (by simp)
    have hps : ∀ q ∈ ps, 2 ≤ q := fun q hq => hp q (by simp [hq])
    have hp0 : 0 < p := by omega
    have hwz : 0 ≤ wzero p := by unfold wzero; positivity
    have hwo : 0 ≤ wone p := by unfold wone; positivity
    have hpf : 0 ≤ pfactor p := by unfold pfactor; positivity
    have h0 : w * wzero p ≤ (ceilDiv (W*(p-1)) p : ℚ) / DensityCert.scaleHead := by
      calc
        _ ≤ ((W:ℚ)/DensityCert.scaleHead) * wzero p := mul_le_mul_of_nonneg_right hw hwz
        _ ≤ _ := round_mul _ _ _ _ hsN hp0
    have h1 : w * wone p ≤ (ceilDiv (W*(p-1)) (p*p) : ℚ) / DensityCert.scaleHead := by
      calc
        _ ≤ ((W:ℚ)/DensityCert.scaleHead) * wone p := mul_le_mul_of_nonneg_right hw hwo
        _ ≤ _ := round_mul _ _ _ _ hsN (by positivity)
    have hfp := head_factor_bound p hp'
    have hrbound : r * pfactor p ≤
        (ceilDiv (P * DensityCert.headFactor p) DensityCert.scaleHead : ℚ) / DensityCert.scaleHead := by
      calc
        _ ≤ ((P:ℚ)/DensityCert.scaleHead) * ((DensityCert.headFactor p:ℚ)/DensityCert.scaleHead) :=
          mul_le_mul hr hfp hpf (by positivity)
        _ ≤ _ := round_mul _ _ _ _ hsN hsN
    have hrcap : min 1 (r*pfactor p) ≤
        ((min DensityCert.scaleHead (ceilDiv (P * DensityCert.headFactor p) DensityCert.scaleHead):ℕ):ℚ) / DensityCert.scaleHead := by
      rw [← min_scaled _ _ hsN]
      exact min_le_min_left _ hrbound
    have hrpos : 0 ≤ min 1 (r*pfactor p) := le_min (by norm_num) (by positivity)
    have hA := ih hps mask (bit*2) (w*wzero p) r (ceilDiv (W*(p-1)) p) P (by positivity) h0 hr0 hr
    have hB := ih hps (mask+bit) (bit*2) (w*wone p) (min 1 (r*pfactor p))
      (ceilDiv (W*(p-1)) (p*p)) (min DensityCert.scaleHead (ceilDiv (P*DensityCert.headFactor p) DensityCert.scaleHead))
      (by positivity) h1 hrpos hrcap
    simp only [List.cons_append, exactSum, DensityCert.headFront, Nat.cast_add, add_div]
    exact add_le_add hA hB


def realStep (mask : ℕ) (st : ℚ × ℚ) (v : ℕ × ℕ) : ℚ × ℚ :=
  let p := v.1
  let i := v.2
  if (mask / 2^i) % 2 = 1 then
    (st.1*wone p, min 1 (st.2*pfactor p))
  else (st.1*wzero p, st.2)

def natStep (mask : ℕ) (st : ℕ × ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  let p := v.1
  let i := v.2
  if (mask / 2^i) % 2 = 1 then
    (ceilDiv (st.1*(p-1)) (p*p), min DensityCert.scaleHead
      (ceilDiv (st.2 * DensityCert.headFactor p) DensityCert.scaleHead))
  else (ceilDiv (st.1*(p-1)) p, st.2)

def stateOK (x : ℚ × ℚ) (X : ℕ × ℕ) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ (X.1:ℚ)/DensityCert.scaleHead ∧
  0 ≤ x.2 ∧ x.2 ≤ (X.2:ℚ)/DensityCert.scaleHead

lemma state_step (mask p i : ℕ) (hp : 2 ≤ p) (x : ℚ × ℚ) (X : ℕ × ℕ)
    (h : stateOK x X) : stateOK (realStep mask x (p,i)) (natStep mask X (p,i)) := by
  have hs : 0 < DensityCert.scaleHead := by norm_num [DensityCert.scaleHead]
  have hp0 : 0 < p := by omega
  have hwz : 0 ≤ wzero p := by unfold wzero; positivity
  have hwo : 0 ≤ wone p := by unfold wone; positivity
  have hpf : 0 ≤ pfactor p := by unfold pfactor; positivity
  rcases h with ⟨hw0, hw, hr0, hr⟩
  unfold realStep natStep stateOK
  dsimp only
  split_ifs
  · refine ⟨by positivity, ?_, le_min (by norm_num) (by positivity), ?_⟩
    · calc
        _ ≤ ((X.1:ℚ)/DensityCert.scaleHead) * wone p := mul_le_mul_of_nonneg_right hw hwo
        _ ≤ _ := round_mul _ _ _ _ hs (by positivity)
    · rw [← min_scaled _ _ hs]
      apply min_le_min_left
      calc
        _ ≤ ((X.2:ℚ)/DensityCert.scaleHead) * ((DensityCert.headFactor p:ℚ)/DensityCert.scaleHead) :=
          mul_le_mul hr (head_factor_bound p hp) hpf (by positivity)
        _ ≤ _ := round_mul _ _ _ _ hs hs
  · refine ⟨by positivity, ?_, hr0, hr⟩
    calc
      _ ≤ ((X.1:ℚ)/DensityCert.scaleHead) * wzero p := mul_le_mul_of_nonneg_right hw hwz
      _ ≤ _ := round_mul _ _ _ _ hs hp0

lemma fold_state (mask : ℕ) (vs : List (ℕ × ℕ)) (hvs : ∀ v ∈ vs, 2 ≤ v.1)
    (x : ℚ × ℚ) (X : ℕ × ℕ) (h : stateOK x X) :
    stateOK (vs.foldl (realStep mask) x) (vs.foldl (natStep mask) X) := by
  induction vs generalizing x X with
  | nil => simpa using h
  | cons v vs ih =>
    simp only [List.foldl_cons]
    apply ih (fun v hv => hvs v (by simp [hv]))
    exact state_step mask v.1 v.2 (hvs v (by simp)) x X h

lemma init_state : stateOK (1, (1/2:ℚ)^200) (DensityCert.scaleHead, ceilDiv DensityCert.scaleHead (2^200)) := by
  have hsN : 0 < DensityCert.scaleHead := by norm_num [DensityCert.scaleHead]
  have hs : (0:ℚ) < DensityCert.scaleHead := by exact_mod_cast hsN
  have ht := ceil_div_rat DensityCert.scaleHead (2^200) (by positivity)
  unfold stateOK
  dsimp only
  refine ⟨by norm_num, ?_, by positivity, ?_⟩
  · simp [ne_of_gt hs]
  · have hT : ((2^200:ℕ):ℚ) = (2:ℚ)^200 := by push_cast; rfl
    rw [hT] at ht
    rw [div_pow]
    have heq : (1:ℚ)^200 = 1 := by norm_num
    rw [heq]
    apply (le_div_iff₀ hs).2
    nlinarith

def realPrefix (mask : ℕ) : ℚ × ℚ :=
  ([(3,0),(5,1),(7,2),(11,3)] : List (ℕ × ℕ)).foldl (realStep mask) (1, (1/2:ℚ)^200)

theorem prefix_bounds (mask : ℕ) : stateOK (realPrefix mask) (DensityCert.prefixState mask) := by
  have hv : ∀ v ∈ ([(3,0),(5,1),(7,2),(11,3)] : List (ℕ × ℕ)), 2 ≤ v.1 := by decide
  have h := fold_state mask _ hv _ _ init_state
  simpa [realPrefix, DensityCert.prefixState, natStep, List.range_succ] using h

def realBlock (mask : ℕ) : ℚ :=
  let st := realPrefix mask
  exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) st.1 st.2

lemma realBlock_le (mask : ℕ) :
    realBlock mask ≤ (DensityCert.headBlock mask:ℚ)/DensityCert.scaleHead := by
  have hp : ∀ p ∈ ([13,17,19,23,29,31] : List ℕ), 2 ≤ p := by decide
  have h := prefix_bounds mask
  rcases h with ⟨h0,h1,h2,h3⟩
  exact headFront_bound _ hp mask 16 _ _ _ _ h0 h1 h2 h3

theorem real_head_block_bound :
    (3/16:ℚ) * (∑ i ∈ Finset.range 16, realBlock i) < 224/100000 := by
  have hsN : 0 < DensityCert.scaleHead := by norm_num [DensityCert.scaleHead]
  have hs : (0:ℚ) < DensityCert.scaleHead := by exact_mod_cast hsN
  have hsum : (∑ i ∈ Finset.range 16, realBlock i) ≤
      (∑ i ∈ Finset.range 16, (DensityCert.headBlock i:ℚ)) / DensityCert.scaleHead := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun i hi => realBlock_le i)
  have hb := DensityCert.head_bound_blocks
  have hbq : (3*100000:ℚ) *
      ((DensityCert.headBlock 0:ℚ)+(DensityCert.headBlock 1:ℚ)+(DensityCert.headBlock 2:ℚ)+
       (DensityCert.headBlock 3:ℚ)+(DensityCert.headBlock 4:ℚ)+(DensityCert.headBlock 5:ℚ)+
       (DensityCert.headBlock 6:ℚ)+(DensityCert.headBlock 7:ℚ)+(DensityCert.headBlock 8:ℚ)+
       (DensityCert.headBlock 9:ℚ)+(DensityCert.headBlock 10:ℚ)+(DensityCert.headBlock 11:ℚ)+
       (DensityCert.headBlock 12:ℚ)+(DensityCert.headBlock 13:ℚ)+(DensityCert.headBlock 14:ℚ)+
       (DensityCert.headBlock 15:ℚ)) < (224*16:ℚ)*DensityCert.scaleHead := by
    exact_mod_cast hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have hsum' := (le_div_iff₀ hs).mp hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  nlinarith

lemma min_one_mul_clip (r q : ℚ) (hr : 0 ≤ r) (hq : 1 ≤ q) :
    min 1 (min 1 r * q) = min 1 (r*q) := by
  by_cases h : r ≤ 1
  · simp [min_eq_right h]
  · have hr1 : 1 ≤ r := by linarith
    have hq0 : 0 ≤ q := by linarith
    have hprod : 1 ≤ r*q := by nlinarith
    simp [min_eq_left hr1, min_eq_left hq, min_eq_left hprod]

lemma pfactor_ge_one (p : ℕ) (hp : 2 ≤ p) : 1 ≤ pfactor p := by
  have hp1 : (0:ℚ) < ((p-1:ℕ):ℚ) := by exact_mod_cast (show 0 < p-1 by omega)
  have hp2 : ((p-1:ℕ):ℚ) ≤ p := by exact_mod_cast (Nat.sub_le p 1)
  have hbase : 1 ≤ (p:ℚ) / ((p-1:ℕ):ℚ) := (one_le_div hp1).2 hp2
  unfold pfactor
  exact one_le_pow₀ hbase

lemma exactSum_clip (ps : List ℕ) (hp : ∀ p ∈ ps, 2 ≤ p) (w r : ℚ) (hr : 0 ≤ r) :
    exactSum ps w (min 1 r) = exactSum ps w r := by
  induction ps generalizing w r with
  | nil =>
    simp only [exactSum]
    rw [show (10/3:ℚ)*min 1 r = min 1 r * (10/3) by ring,
      show (10/3:ℚ)*r = r*(10/3) by ring]
    rw [min_one_mul_clip r (10/3) hr (by norm_num)]
  | cons p ps ih =>
    have hps : ∀ q ∈ ps, 2 ≤ q := fun q hq => hp q (by simp [hq])
    have hq : 1 ≤ pfactor p := pfactor_ge_one p (hp p (by simp))
    have hq0 : 0 ≤ pfactor p := by linarith
    simp only [exactSum]
    rw [ih hps (w*wzero p) r hr]
    rw [min_one_mul_clip r (pfactor p) hr hq]


set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem head_recursive_decomposition :
    exactSum DensityCert.headPrimes 1 ((1/2:ℚ)^200) =
      ∑ i ∈ Finset.range 16, realBlock i := by
  change ((((exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wzero 3) * wzero 5) * wzero 7) * wzero 11) ((1/2:ℚ)^200) + exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wzero 3) * wzero 5) * wzero 7) * wone 11) (min 1 (((1/2:ℚ)^200) * pfactor 11))) + (exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wzero 3) * wzero 5) * wone 7) * wzero 11) (min 1 (((1/2:ℚ)^200) * pfactor 7)) + exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wzero 3) * wzero 5) * wone 7) * wone 11) (min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 7)) * pfactor 11)))) + ((exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wzero 3) * wone 5) * wzero 7) * wzero 11) (min 1 (((1/2:ℚ)^200) * pfactor 5)) + exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wzero 3) * wone 5) * wzero 7) * wone 11) (min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 5)) * pfactor 11))) + (exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wzero 3) * wone 5) * wone 7) * wzero 11) (min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 5)) * pfactor 7)) + exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wzero 3) * wone 5) * wone 7) * wone 11) (min 1 ((min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 5)) * pfactor 7)) * pfactor 11))))) + (((exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wone 3) * wzero 5) * wzero 7) * wzero 11) (min 1 (((1/2:ℚ)^200) * pfactor 3)) + exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wone 3) * wzero 5) * wzero 7) * wone 11) (min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 3)) * pfactor 11))) + (exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wone 3) * wzero 5) * wone 7) * wzero 11) (min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 3)) * pfactor 7)) + exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wone 3) * wzero 5) * wone 7) * wone 11) (min 1 ((min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 3)) * pfactor 7)) * pfactor 11)))) + ((exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wone 3) * wone 5) * wzero 7) * wzero 11) (min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 3)) * pfactor 5)) + exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wone 3) * wone 5) * wzero 7) * wone 11) (min 1 ((min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 3)) * pfactor 5)) * pfactor 11))) + (exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wone 3) * wone 5) * wone 7) * wzero 11) (min 1 ((min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 3)) * pfactor 5)) * pfactor 7)) + exactSum ([13,17,19,23,29,31] ++ DensityCert.tailPrimes) (((((1) * wone 3) * wone 5) * wone 7) * wone 11) (min 1 ((min 1 ((min 1 ((min 1 (((1/2:ℚ)^200) * pfactor 3)) * pfactor 5)) * pfactor 7)) * pfactor 11)))))) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [realBlock, realPrefix, realStep, List.foldl_cons, List.foldl_nil]
  ring


def rawSum : List ℕ → ℚ → ℚ → ℚ
  | [], w, r => w * min 1 ((10/3)*r)
  | p::ps, w, r => rawSum ps (w*wzero p) r + rawSum ps (w*wone p) (r*pfactor p)

lemma exactSum_eq_raw (ps : List ℕ) (hp : ∀ p ∈ ps, 2 ≤ p) (w r : ℚ) (hr : 0 ≤ r) :
    exactSum ps w r = rawSum ps w r := by
  induction ps generalizing w r with
  | nil => rfl
  | cons p ps ih =>
    have hps : ∀ q ∈ ps, 2 ≤ q := fun q hq => hp q (by simp [hq])
    have hpf : 0 ≤ pfactor p := by unfold pfactor; positivity
    simp only [exactSum, rawSum]
    rw [ih hps (w*wzero p) r hr]
    rw [exactSum_clip ps hps (w*wone p) (r*pfactor p) (by positivity)]
    rw [ih hps (w*wone p) (r*pfactor p) (by positivity)]


theorem real_raw_bound :
    (3/16:ℚ) * rawSum DensityCert.headPrimes 1 ((1/2:ℚ)^200) < 224/100000 := by
  have hp : ∀ p ∈ DensityCert.headPrimes, 2 ≤ p := by decide
  rw [← exactSum_eq_raw _ hp 1 ((1/2:ℚ)^200) (by positivity)]
  rw [head_recursive_decomposition]
  exact real_head_block_bound

def subsetSum (ps : Finset ℕ) (w r : ℚ) : ℚ :=
  ∑ U ∈ ps.powerset,
    w * (∏ p ∈ ps, if p ∈ U then wone p else wzero p) *
      min 1 ((10/3)*r * (∏ p ∈ U, pfactor p))

lemma rawSum_eq_subsetSum (ps : List ℕ) (hnodup : ps.Nodup) (w r : ℚ) :
    rawSum ps w r = subsetSum ps.toFinset w r := by
  classical
  induction ps generalizing w r with
  | nil =>
    simp [rawSum, subsetSum]
  | cons p ps ih =>
    have hnot : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp hnodup).1
    have htail : ps.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [rawSum, List.toFinset_cons]
    rw [ih htail, ih htail]
    unfold subsetSum
    rw [Finset.sum_powerset_insert hnot]
    congr 1
    · apply Finset.sum_congr rfl
      intro U hU
      have hpn : p ∉ U := fun h => hnot (Finset.mem_powerset.mp hU h)
      rw [Finset.prod_insert hnot]
      simp only [hpn, if_false]
      ring
    · apply Finset.sum_congr rfl
      intro U hU
      have hpn : p ∉ U := fun h => hnot (Finset.mem_powerset.mp hU h)
      rw [Finset.prod_insert hnot, Finset.prod_insert hpn]
      simp only [Finset.mem_insert_self, if_true]
      have heq : ∏ q ∈ ps.toFinset, (if q ∈ insert p U then wone q else wzero q) =
          ∏ q ∈ ps.toFinset, (if q ∈ U then wone q else wzero q) := by
        apply Finset.prod_congr rfl
        intro q hq
        have hqp : q ≠ p := fun h => hnot (h ▸ hq)
        simp [hqp]
      rw [heq]
      congr 1 <;> ring_nf

theorem head_subset_bound :
    (3/16:ℚ) * subsetSum DensityCert.headPrimes.toFinset 1 ((1/2:ℚ)^200) < 224/100000 := by
  rw [← rawSum_eq_subsetSum DensityCert.headPrimes (by decide)]
  exact real_raw_bound



end Rounding

namespace DirichletProb
lemma weight_at_one (n : ℕ) (hn : n ≠ 0) : weight 1 n = 1 / (n : ℝ) := by
  simp [weight, hn, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]

lemma headProb_one (H U : Finset ℕ) (hp : ∀ p ∈ H, 2 ≤ p) :
    headProb 1 H U = ∏ p ∈ H, if p ∈ U then (((p-1 : ℕ) : ℝ) / (p : ℝ)^2)
      else (((p-1 : ℕ) : ℝ) / (p : ℝ)) := by
  unfold headProb
  apply Finset.prod_congr rfl
  intro p hpH
  have hn : p ≠ 0 := by have := hp p hpH; omega
  have hnr : (p : ℝ) ≠ 0 := by exact_mod_cast hn
  have hsub : (((p-1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := hp p hpH; omega)]
    norm_num
  rw [weight_at_one p hn, weight_at_one (p^2) (pow_ne_zero _ hn), Nat.cast_pow, hsub]
  split_ifs <;> field_simp

lemma midFactor_one (p : ℕ) (hp : 2 ≤ p) :
    ((1 - weight 1 p) + (weight 1 p - weight 1 (p^2)) * ratio p ^ 200) =
    (((((p-1 : ℕ) : ℚ) / p + (p : ℚ)^198 / ((p-1 : ℕ) : ℚ)^199)) : ℝ) := by
  have hn : p ≠ 0 := by omega
  have hnr : (p : ℝ) ≠ 0 := by exact_mod_cast hn
  have hsub : (((p-1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hne : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp
    linarith
  rw [weight_at_one p hn, weight_at_one (p^2) (pow_ne_zero _ hn), Nat.cast_pow]
  push_cast
  rw [hsub]
  unfold ratio
  field_simp


lemma midProduct_upper (ps : List ℕ) (hn : ps.Nodup) (hp : ∀ p ∈ ps, 2 ≤ p) :
    midProduct 1 ps.toFinset ≤
      ((DensityCert.productUpper 200 ps : ℚ) / DensityCert.scale : ℝ) := by
  let f : ℕ → ℚ := fun p ↦ ((p-1 : ℕ) : ℚ) / p +
    (p : ℚ)^198 / ((p-1 : ℕ) : ℚ)^199
  have hr := Rounding.squarefree_product_bound 200 ps hp
  change (ps.map f).prod ≤ _ at hr
  rw [← List.prod_toFinset f hn] at hr
  have hc : (∏ p ∈ ps.toFinset, (f p : ℝ)) ≤
      ((DensityCert.productUpper 200 ps : ℚ) / DensityCert.scale : ℝ) := by
    exact_mod_cast hr
  calc
    midProduct 1 ps.toFinset = (∏ p ∈ ps.toFinset, (f p : ℝ)) := by
      unfold midProduct
      apply Finset.prod_congr rfl
      intro p h
      simpa [f] using midFactor_one p (hp p (List.mem_toFinset.mp h))
    _ ≤ _ := hc

lemma midProduct_bound (ps : List ℕ) (hn : ps.Nodup) (hp : ∀ p ∈ ps, 2 ≤ p)
    (hcert : 75 * DensityCert.productUpper 200 ps < 230 * DensityCert.scale) :
    midProduct 1 ps.toFinset * (25/23 : ℝ) ≤ 10/3 := by
  have h := midProduct_upper ps hn hp
  have hs : (0 : ℝ) < DensityCert.scale := by norm_num [DensityCert.scale]
  have hcert' : (75 : ℝ) * DensityCert.productUpper 200 ps < 230 * DensityCert.scale := by
    exact_mod_cast hcert
  push_cast at h
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).2
  have h' : midProduct 1 ps.toFinset * DensityCert.scale ≤
      (DensityCert.productUpper 200 ps : ℝ) := (le_div_iff₀ hs).mp h
  nlinarith

lemma midPrimes_bound (hn : DensityCert.midPrimes.Nodup)
    (hp : ∀ p ∈ DensityCert.midPrimes, 2 ≤ p) :
    midProduct 1 DensityCert.midPrimes.toFinset * (25/23 : ℝ) ≤ 10/3 :=
  midProduct_bound _ hn hp DensityCert.moment200_bound


lemma midInterval_bound (hn : DensityCert.midPrimes.Nodup)
    (hcover : DensityCert.midPrimes.toFinset = (Finset.Icc 74 5000).filter Nat.Prime) :
    midProduct 1 ((Finset.Icc 74 5000).filter Nat.Prime) * (25/23 : ℝ) ≤ 10/3 := by
  rw [← hcover]
  apply midPrimes_bound hn
  intro p hp
  have hp' : p ∈ DensityCert.midPrimes.toFinset := List.mem_toFinset.mpr hp
  rw [hcover] at hp'
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp'
  omega

end DirichletProb

namespace CoreTotient
open Finset

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
lemma headList_eq : DensityCert.headPrimes = (List.range 74).filter (fun p => decide (3 ≤ p ∧ p.Prime)) := by
  decide +kernel

lemma head_toFinset : DensityCert.headPrimes.toFinset = smallHead := by
  ext p
  simp only [headList_eq, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq, smallHead, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h74, h3, hp⟩
    exact ⟨⟨h3, by omega⟩, hp⟩
  · rintro ⟨⟨h3,h73⟩, hp⟩
    exact ⟨by omega, h3, hp⟩

end CoreTotient

namespace DensityCert


theorem trial_small_spec : ∀ p : Fin 72, p.val ∈ trialPrimes ↔ p.val.Prime := by decide

lemma trial_membership {p : ℕ} (hp : p ≤ 71) : p ∈ trialPrimes ↔ p.Prime := by
  exact trial_small_spec ⟨p, by omega⟩

lemma trial_prime {n : ℕ} (hn : 73 < n) (hp : n.Prime) : trialPrime n = true := by
  unfold trialPrime
  rw [List.all_eq_true]
  intro p hmem
  have hsmall : p ≤ 71 := by
    simp [trialPrimes] at hmem
    omega
  have hpp : p.Prime := (trial_membership hsmall).mp hmem
  have hne : p ≠ n := by omega
  have hnd : ¬ p ∣ n := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd p hd with h | h
    · exact hpp.ne_one h
    · exact hne h
  have hmod : n % p ≠ 0 := fun h => hnd (Nat.dvd_iff_mod_eq_zero.mpr h)
  simp [hne.symm, hmod]

lemma trial_complete {n : ℕ} (hn : 73 < n) (hN : n ≤ 5000)
    (ht : trialPrime n = true) : n.Prime := by
  by_contra hnp
  have hq : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hqsmall : Nat.minFac n ≤ 71 := by nlinarith
  have hmem : Nat.minFac n ∈ trialPrimes := (trial_membership hqsmall).mpr hq
  have hall := List.all_eq_true.mp ht (Nat.minFac n) hmem
  have hdiv := Nat.minFac_dvd n
  have hne : Nat.minFac n ≠ n := by
    have := Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ n)
    omega
  have hz : n % Nat.minFac n = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
  simp [hne.symm, hz] at hall

theorem trialPrime_iff {n : ℕ} (hn : 73 < n) (hN : n ≤ 5000) :
    trialPrime n = true ↔ n.Prime := ⟨trial_complete hn hN, trial_prime hn⟩

theorem midPrimes_nodup : midPrimes.Nodup := by
  unfold midPrimes
  exact List.Nodup.filter _ List.nodup_range

theorem mem_midPrimes (n : ℕ) : n ∈ midPrimes ↔ 73 < n ∧ n ≤ 5000 ∧ n.Prime := by
  simp only [midPrimes, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, h73, htrial⟩
    refine ⟨h73, by omega, (trialPrime_iff h73 (by omega)).mp htrial⟩
  · rintro ⟨h73, h5000, hp⟩
    exact ⟨by omega, h73, (trialPrime_iff h73 h5000).mpr hp⟩

theorem midPrimes_toFinset : midPrimes.toFinset = (Finset.Icc 74 5000).filter Nat.Prime := by
  ext p
  simp only [List.mem_toFinset, mem_midPrimes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h74,h5000,hp⟩
    exact ⟨⟨by omega,h5000⟩,hp⟩
  · rintro ⟨⟨h74,h5000⟩,hp⟩
    exact ⟨by omega,h5000,hp⟩

end DensityCert

namespace CoreTotient

lemma mid_one : DirichletProb.midProduct 1 midSet * (25/23 : ℝ) ≤ 10/3 := by
  apply DirichletProb.midInterval_bound
  · exact DensityCert.midPrimes_nodup
  · exact DensityCert.midPrimes_toFinset

end CoreTotient

namespace CoreTotient

noncomputable def gfun (σ : ℝ) : ℝ :=
  DirichletProb.weight σ 4 * (1 - DirichletProb.weight σ 4) *
    ∑ U ∈ smallHead.powerset,
      DirichletProb.headProb σ smallHead U *
        min 1 ((headRatio U / 2)^200 * (DirichletProb.midProduct σ midSet * (25/23)))

lemma continuous_weight (n : ℕ) : Continuous (fun σ : ℝ ↦ DirichletProb.weight σ n) := by
  by_cases hn : n = 0
  · simpa [DirichletProb.weight, hn] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
  · simp only [DirichletProb.weight, hn, ↓reduceIte]
    exact (Real.continuous_const_rpow (by exact_mod_cast hn)).comp continuous_neg

lemma continuous_headProb (H U : Finset ℕ) :
    Continuous (fun σ : ℝ ↦ DirichletProb.headProb σ H U) := by
  unfold DirichletProb.headProb
  apply continuous_finsetProd
  intro p hp
  by_cases h : p ∈ U
  · simp only [h, ↓reduceIte]
    exact (continuous_weight p).sub (continuous_weight (p^2))
  · simp only [h, ↓reduceIte]
    exact continuous_const.sub (continuous_weight p)

lemma continuous_midProduct (D : Finset ℕ) :
    Continuous (fun σ : ℝ ↦ DirichletProb.midProduct σ D) := by
  unfold DirichletProb.midProduct
  apply continuous_finsetProd
  intro p hp
  exact (continuous_const.sub (continuous_weight p)).add
    (((continuous_weight p).sub (continuous_weight (p^2))).mul continuous_const)

lemma continuous_gfun : Continuous gfun := by
  unfold gfun
  apply ((continuous_weight 4).mul (continuous_const.sub (continuous_weight 4))).mul
  apply continuous_finsetSum
  intro U hU
  apply (continuous_headProb smallHead U).mul
  exact continuous_const.min (continuous_const.mul ((continuous_midProduct midSet).mul continuous_const))

lemma continuousAt_gfun : ContinuousAt gfun 1 := continuous_gfun.continuousAt

end CoreTotient

namespace CoreTotient
open DirichletProb Finset

lemma wt_sq_diff {σ : ℝ} (hσ : 1 < σ) {p : ℕ} (hp : 0 < p) :
    0 ≤ weight σ p - weight σ (p^2) := by
  rw [pow_two, weight_mul]
  nlinarith only [mul_nonneg (weight_nonneg σ p) (sub_nonneg.mpr (weight_le_id hσ hp))]

lemma head_prob_nonneg {σ : ℝ} (hσ : 1 < σ) (U : Finset ℕ) :
    0 ≤ headProb σ smallHead U := by
  apply Finset.prod_nonneg
  intro p hp
  have prime := (mem_filter.mp (show p ∈ (Icc 3 73).filter Nat.Prime from hp)).2
  split_ifs
  · exact wt_sq_diff hσ prime.pos
  · exact sub_nonneg.mpr (weight_le_id hσ prime.pos)

lemma mid_prod_nonneg {σ : ℝ} (hσ : 1 < σ) : 0 ≤ midProduct σ midSet := by
  apply Finset.prod_nonneg
  intro p hp
  have prime := (mem_filter.mp (show p ∈ (Icc 74 5000).filter Nat.Prime from hp)).2
  exact add_nonneg (sub_nonneg.mpr (weight_le_id hσ prime.pos))
    (mul_nonneg (wt_sq_diff hσ prime.pos) (by positivity))

lemma bound_one_fiber {σ : ℝ} (hσ : 1 < σ) (U : Finset ℕ) :
    mass σ (fiber smallHead U) ≤
      (mass σ Set.univ * (1-weight σ 4)) * (headProb σ smallHead U *
        min 1 ((headRatio U/2)^200 * (midProduct σ midSet * (25/23)))) := by
  classical
  let A := mass σ Set.univ * (1-weight σ 4) * headProb σ smallHead U
  let M := midProduct σ midSet * (25/23)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mass_univ_pos hσ).le
    (sub_nonneg.mpr (weight_le_id hσ (by decide)))) (head_prob_nonneg hσ U)
  have notH : 2 ∉ smallHead := by norm_num [smallHead]
  have notD : 2 ∉ midSet := by norm_num [midSet]
  have notT (N : ℕ) : 2 ∉ farSet N := by norm_num [farSet]
  have pH (p : ℕ) (hp : p ∈ smallHead) : p.Prime := (mem_filter.mp hp).2
  have pD (p : ℕ) (hp : p ∈ midSet) : p.Prime := (mem_filter.mp hp).2
  have pT (N p : ℕ) (hp : p ∈ farSet N) : p.Prime := (mem_filter.mp hp).2.2
  have summ (N : ℕ) := bounded_observables (weight σ) (weight_summable hσ) (weight_nonneg σ)
    smallHead U midSet (farSet N) pD (pT N)
  have noTail : (∑' n, weight σ n * headVal smallHead U n) ≤ A := by
    have h := principal_head_expect σ hσ smallHead U notH pH
    change (∑' n, weight σ n * (obs2 n * obsHead smallHead U n)) ≤ _
    simpa only [A, show (2:ℕ)^2 = 4 by decide, ← mul_assoc] using h.le
  have withTail (N : ℕ) : (∑' n, weight σ n *
        (headVal smallHead U n * middleFactor midSet n * trunc (farSet N) 200 n)) ≤ A*M := by
    have hd := Finset.disjoint_union_left.mp (far_disj N)
    have h := principal_expect σ hσ smallHead U midSet (farSet N) notH notD (notT N)
      head_disj hd.1 hd.2 (fun p hp => (split_primes N p hp).1)
    change (∑' n, weight σ n * ((obs2 n * obsHead smallHead U n) *
      obsMid midSet n * obsTail (farSet N) n)) ≤ A*M
    simp only [← mul_assoc] at *
    rw [h]
    exact (mul_le_mul_of_nonneg_left (tail_product_bound hσ N)
      (mul_nonneg hA (mid_prod_nonneg hσ))).trans_eq (mul_assoc _ _ _)
  have bound := fiber_estimate smallHead U midSet farSet head_disj far_disj split_primes
    (fun _ _ hm => split_cover hm) (weight σ) (weight_summable hσ) (weight_nonneg σ)
    A (A*M) (summ 0).1 noTail (fun N => (summ N).2) withTail
  apply bound.trans_eq
  calc min A ((headRatio U / 2)^200 * (A*M)) =
        min (A*1) (A*((headRatio U/2)^200*M)) := by rw [mul_one]; congr 1; ring
       _ = A * min 1 ((headRatio U/2)^200*M) := (mul_min_of_nonneg _ _ hA).symm
       _ = _ := by dsimp [A,M]; ring

theorem principal_bound {σ : ℝ} (hσ : 1 < σ) :
    weight σ 4 * mass σ principal ≤ gfun σ * mass σ Set.univ := by
  classical
  have cv (n : ℕ) (hn : n ∈ principal) : ∃ U : smallHead.powerset, n ∈ fiber smallHead U := by
    refine ⟨⟨divisorsIn smallHead n, mem_powerset.mpr (filter_subset _ _)⟩, ?_⟩
    exact ⟨hn.1,hn.2.1,hn.2.2,rfl⟩
  have total := cover_mass (weight_nonneg σ) (weight_summable hσ) principal
    (fun U : smallHead.powerset => fiber smallHead U) cv (Summable.of_finite)
  have hr : mass σ principal ≤ ∑ U ∈ smallHead.powerset, mass σ (fiber smallHead U) := by
    change mass σ principal ≤ ∑' U : smallHead.powerset, mass σ (fiber smallHead U) at total
    rw [tsum_fintype] at total
    exact total.trans_eq (Finset.sum_coe_sort smallHead.powerset (fun U => mass σ (fiber smallHead U)))
  apply (mul_le_mul_of_nonneg_left (hr.trans (Finset.sum_le_sum
    (fun U _ => bound_one_fiber hσ U))) (weight_nonneg σ 4)).trans_eq
  rw [← Finset.mul_sum]
  unfold gfun
  ring

end CoreTotient

namespace CoreTotient

lemma headProb_rat (H U : Finset ℕ) (hp : ∀ p ∈ H, 2 ≤ p) :
    DirichletProb.headProb 1 H U =
      ((∏ p ∈ H, if p ∈ U then Rounding.wone p else Rounding.wzero p : ℚ) : ℝ) := by
  rw [DirichletProb.headProb_one H U hp]
  push_cast
  apply Finset.prod_congr rfl
  intro p hmem
  by_cases hu : p ∈ U <;> simp [hu, Rounding.wone, Rounding.wzero, pow_two]

lemma headRatio_rat (U : Finset ℕ) (hp : ∀ p ∈ U, 2 ≤ p) :
    (headRatio U / 2)^200 =
      (((1/2:ℚ)^200 * ∏ p ∈ U, Rounding.pfactor p : ℚ) : ℝ) := by
  have hprod : headRatio U =
      ((∏ p ∈ U, ((p:ℚ) / ((p-1:ℕ):ℚ))) : ℝ) := by
    unfold headRatio
    push_cast
    apply Finset.prod_congr rfl
    intro p hmem
    have hsub : (((p-1:ℕ):ℝ)) = (p:ℝ) - 1 := by
      rw [Nat.cast_sub (by have := hp p hmem; omega)]
      norm_num
    simp [factor, hsub]
  rw [hprod]
  push_cast
  simp only [Rounding.pfactor]
  push_cast
  rw [div_pow, Finset.prod_pow]
  ring

lemma smallHead_ge_two : ∀ p ∈ smallHead, 2 ≤ p := by
  intro p hp
  simp only [smallHead, Finset.mem_filter, Finset.mem_Icc] at hp
  omega

lemma headProb_nonneg (U : Finset ℕ) : 0 ≤ DirichletProb.headProb 1 smallHead U := by
  rw [DirichletProb.headProb_one smallHead U smallHead_ge_two]
  apply Finset.prod_nonneg
  intro p hp
  split_ifs <;> positivity

lemma gfun_upper_rat
    (hmid : DirichletProb.midProduct 1 midSet * (25/23 : ℝ) ≤ 10/3)
    (hhead : (3/16:ℚ) * Rounding.subsetSum smallHead 1 ((1/2:ℚ)^200) < 224/100000) :
    gfun 1 ≤ 224/100000 := by
  have h4 : DirichletProb.weight 1 4 = (1/4:ℝ) := by
    norm_num [DirichletProb.weight_at_one]
  have hreal : (3/16:ℝ) * (Rounding.subsetSum smallHead 1 ((1/2:ℚ)^200) : ℝ) <
      224/100000 := by
    have hc : ((show ℚ from (3/16) * Rounding.subsetSum smallHead 1 ((1/2)^200)) : ℝ) <
        ((show ℚ from 224/100000) : ℝ) := by exact (Rat.cast_lt (K := ℝ)).mpr hhead
    push_cast at hc
    exact hc
  have hsum : (∑ U ∈ smallHead.powerset,
        DirichletProb.headProb 1 smallHead U *
          min 1 ((headRatio U / 2)^200 * (DirichletProb.midProduct 1 midSet * (25/23)))) ≤
      (Rounding.subsetSum smallHead 1 ((1/2:ℚ)^200) : ℝ) := by
    unfold Rounding.subsetSum
    push_cast
    apply Finset.sum_le_sum
    intro U hU
    have hUs : U ⊆ smallHead := Finset.mem_powerset.mp hU
    have hrat := headProb_rat smallHead U smallHead_ge_two
    have hpow := headRatio_rat U (fun p hp ↦ smallHead_ge_two p (hUs hp))
    push_cast at hrat hpow
    rw [← hrat]
    have hc : (10/3:ℝ) * (1/2:ℝ)^200 *
        ∏ i ∈ U, (Rounding.pfactor i : ℝ) = (headRatio U / 2)^200 * (10/3) := by
      rw [hpow]
      ring
    rw [hc]
    simp only [one_mul]
    apply mul_le_mul_of_nonneg_left _ (headProb_nonneg U)
    apply min_le_min_left
    nlinarith [sq_nonneg ((headRatio U / 2)^100)]
  unfold gfun
  rw [h4]
  norm_num at *
  nlinarith

end CoreTotient

namespace CoreTotient

lemma gfun_one_le : gfun 1 ≤ 224/100000 := by
  apply gfun_upper_rat mid_one
  simpa only [head_toFinset] using Rounding.head_subset_bound

end CoreTotient

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a070237.main) := by
  intro h
  exact CoreTotient.final_from_moments FullMoment.full_moment EulerTail.u_summable
    EulerTail.u_total_bound.le CoreTotient.gfun CoreTotient.continuousAt_gfun
    CoreTotient.gfun_one_le (fun _ hσ => CoreTotient.principal_bound hσ) h
