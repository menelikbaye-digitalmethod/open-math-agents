import OMAStatements.S_oeis_a119356

/-! The local exclusions for squarefree square pyramidal numbers live modulo
8 at 2, 27 at 3, and p² at every other prime. The Chinese remainder theorem
gives finite-sieve densities, and the discarded primes contribute at most
the tail of a convergent inverse-square sum, uniformly in the counting range. -/

namespace OMA.A119356Proof

open OMA.S_oeis_a119356
open Filter Topology Finset

def modulus (p : ℕ) := p ^ (2 + (6 : ℕ).factorization p)

lemma six_mul_pyramidal (n : ℕ) :
    6 * pyramidal n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [pyramidal]
  | succ n ih =>
    simp only [pyramidal, sum_range_succ (n := n + 1), Nat.mul_add]
    have h := ih
    unfold pyramidal at h
    rw [h]
    ring

lemma coprime_left_right (n : ℕ) : n.Coprime (2 * n + 1) := by
  simp

lemma coprime_middle_right (n : ℕ) : (n + 1).Coprime (2 * n + 1) := by
  rw [show 2 * n + 1 = n + (n + 1) by ring, Nat.coprime_add_self_right,
    Nat.coprime_comm, Nat.coprime_self_add_right]
  simp

lemma pow_dvd_mul_coprime {p x y k : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.Coprime y) :
    p ^ k ∣ x * y ↔ p ^ k ∣ x ∨ p ^ k ∣ y := by
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hx hy), Nat.factorization_mul hx hy,
    Finsupp.add_apply, hp.pow_dvd_iff_le_factorization hx, hp.pow_dvd_iff_le_factorization hy]
  have hzero : x.factorization p = 0 ∨ y.factorization p = 0 := by
    by_contra! h
    have hg := Nat.dvd_gcd
      ((hp.dvd_iff_one_le_factorization hx).2 (by omega))
      ((hp.dvd_iff_one_le_factorization hy).2 (by omega))
    exact hp.not_dvd_one (hxy.gcd_eq_one ▸ hg)
  rcases hzero with h | h <;> omega

theorem square_dvd_pyramidal {p n : ℕ} (hp : p.Prime) :
    p ^ 2 ∣ pyramidal n ↔ modulus p ∣ n ∨ modulus p ∣ n + 1 ∨ modulus p ∣ 2 * n + 1 := by
  by_cases hn : n = 0
  · subst n
    simp [pyramidal]
  have hn' : n + 1 ≠ 0 := by omega
  have hlast : 2 * n + 1 ≠ 0 := by omega
  have hP : pyramidal n ≠ 0 := by
    have h := six_mul_pyramidal n
    intro he
    rw [he, mul_zero] at h
    exact mul_ne_zero (mul_ne_zero hn hn') hlast h.symm
  have hcop : n.Coprime (n + 1) := by
    simp
  have he : p ^ 2 ∣ pyramidal n ↔ modulus p ∣ 6 * pyramidal n := by
    rw [modulus, hp.pow_dvd_iff_le_factorization hP,
      hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : (6 : ℕ) ≠ 0) hP),
      Nat.factorization_mul (by decide : (6 : ℕ) ≠ 0) hP, Finsupp.add_apply]
    omega
  rw [he, six_mul_pyramidal]
  simp only [modulus]
  rw [pow_dvd_mul_coprime hp (mul_ne_zero hn hn') hlast
      ((coprime_left_right n).mul_left (coprime_middle_right n)),
    pow_dvd_mul_coprime hp hn hn' hcop, or_assoc]

lemma modulus_eq (p : ℕ) :
    modulus p = if p = 2 ∨ p = 3 then p ^ 3 else p ^ 2 := by
  have h : (6 : ℕ).factorization p = (if p = 2 then 1 else 0) + (if p = 3 then 1 else 0) := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0)
      (by decide : (3 : ℕ) ≠ 0), Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two,
      Nat.Prime.factorization Nat.prime_three, Finsupp.single_apply, Finsupp.single_apply]
    simp [eq_comm]
  by_cases htwo : p = 2
  · subst p
    norm_num [modulus,h]
  by_cases hthree : p = 3
  · subst p
    norm_num [modulus,h]
  simp [modulus,h,htwo,hthree]

lemma modulus_ge_three {p : ℕ} (hp : p.Prime) : 3 ≤ modulus p := by
  have h₁ : 4 ≤ p ^ 2 := by
    have h₂ := hp.two_le
    nlinarith
  exact (by decide : 3 ≤ 4).trans (h₁.trans (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ 2 + (6 : ℕ).factorization p)))

def badResidues (p : ℕ) : Finset ℕ :=
  if p = 2 then {0, modulus p - 1}
  else {0, modulus p - 1, (modulus p - 1) / 2}

lemma dvd_iff_equal_of_small {m v : ℕ} (hv : 0 < v) (hsmall : v < 2 * m) :
    m ∣ v ↔ v = m := by
  constructor
  · rintro ⟨q, he⟩
    have hq1 : 1 ≤ q := by
      by_contra! hb
      have : q = 0 := by omega
      subst q
      simp at he
      omega
    have hq2 : q < 2 := by
      by_contra! hb
      have h := Nat.mul_le_mul_left m hb
      omega
    obtain rfl : q = 1 := by omega
    simpa using he
  · rintro rfl
    exact dvd_refl _

lemma bad_residue {p n : ℕ} (hp : p.Prime) :
    p ^ 2 ∣ pyramidal n ↔ n % modulus p ∈ badResidues p := by
  let m := modulus p
  let r := n % m
  have hm : 3 ≤ m := modulus_ge_three hp
  have hr : r < m := Nat.mod_lt _ (by omega)
  have hmod : n ≡ r [MOD m] := (Nat.mod_modEq n m).symm
  have hd₁ : m ∣ n ↔ r = 0 := Nat.dvd_iff_mod_eq_zero
  have move {x y : ℕ} (h : x ≡ y [MOD m]) : m ∣ x ↔ m ∣ y := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  have hd₂ : m ∣ n + 1 ↔ r = m - 1 := by
    rw [move (hmod.add_right 1), dvd_iff_equal_of_small (by omega) (by omega)]
    omega
  have hd₃ : m ∣ 2 * n + 1 ↔ 2 * r + 1 = m := by
    rw [move ((hmod.mul_left 2).add_right 1),
      dvd_iff_equal_of_small (by omega) (by omega)]
  rw [square_dvd_pyramidal hp]
  change (m ∣ n ∨ m ∣ n + 1 ∨ m ∣ 2 * n + 1) ↔ r ∈ badResidues p
  rw [hd₁, hd₂, hd₃, badResidues]
  by_cases htwo : p = 2
  · have hval : m = 8 := by simp [m, modulus_eq, htwo]
    simp only [if_pos htwo, mem_insert, mem_singleton]
    change (r = 0 ∨ r = m - 1 ∨ 2 * r + 1 = m) ↔ r = 0 ∨ r = m - 1
    omega
  · have hodd : Odd m := (hp.odd_of_ne_two htwo).pow
    have hpar := Nat.odd_iff.mp hodd
    simp only [if_neg htwo, mem_insert, mem_singleton]
    change (r = 0 ∨ r = m - 1 ∨ 2 * r + 1 = m) ↔
      r = 0 ∨ r = m - 1 ∨ r = (m - 1) / 2
    omega

lemma bad_card {p : ℕ} (hp : p.Prime) :
    (badResidues p).card = if p = 2 then 2 else 3 := by
  have hm := modulus_ge_three hp
  by_cases htwo : p = 2
  · subst p
    norm_num [badResidues, modulus_eq, Finset.card_insert_of_notMem]
  · have h1 : 0 ≠ modulus p - 1 := by omega
    have h2 : 0 ≠ (modulus p - 1) / 2 := by omega
    have h3 : modulus p - 1 ≠ (modulus p - 1) / 2 := by omega
    simp [badResidues, htwo, h1, h2, h3, Finset.card_insert_of_notMem]

lemma bad_subset_range {p : ℕ} (hp : p.Prime) : badResidues p ⊆ range (modulus p) := by
  have hm := modulus_ge_three hp
  intro r hr
  by_cases htwo : p = 2
  · simp only [badResidues, if_pos htwo, mem_insert, mem_singleton] at hr
    rw [mem_range]
    rcases hr with rfl | rfl <;> omega
  · simp only [badResidues, if_neg htwo, mem_insert, mem_singleton] at hr
    rw [mem_range]
    rcases hr with rfl | rfl | rfl <;> omega

def goodResidues (p : ℕ) : Finset ℕ := range (modulus p) \ badResidues p

theorem good_fraction {p : ℕ} (hp : p.Prime) :
    ((goodResidues p).card : ℝ) / modulus p =
      if p = 2 then 3 / 4 else if p = 3 then 8 / 9 else 1 - 3 / (p : ℝ) ^ 2 := by
  have hs := card_le_card (bad_subset_range hp)
  rw [card_range] at hs
  rw [goodResidues, card_sdiff_of_subset (bad_subset_range hp), card_range,
    Nat.cast_sub hs, bad_card hp, modulus_eq]
  by_cases htwo : p = 2
  · subst p
    norm_num
  by_cases hthree : p = 3
  · subst p
    norm_num [htwo]
  simp [htwo, hthree]
  rw [sub_div]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp [hp0]

set_option maxHeartbeats 1200000 in
theorem euler_limit : ∃ C : ℝ, 0 < C ∧ Tendsto euler atTop (𝓝 C) := by
  let u (p : ℕ) : ℝ := if p.Prime then 3 / (p : ℝ) ^ 2 else 0
  have hs : Summable (fun p : ℕ => (3 : ℝ) / (p : ℝ) ^ 2) := by
    simpa only [div_eq_mul_inv] using
      ((Real.summable_nat_pow_inv (p := 2)).2 (by decide)).mul_left 3
  have hu : Summable u := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hs
    · dsimp [u]
      split <;> positivity
    · dsimp [u]
      split
      · rfl
      · positivity
  have hpos (p : ℕ) : 0 < 1 + -u p := by
    dsimp [u]
    split_ifs with hp
    · have ht : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hsq : (3 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
      rw [← sub_eq_add_neg, sub_pos]
      exact (div_lt_iff₀ (by positivity)).2 (by simpa using hsq)
    · norm_num
  have hlog := Real.summable_log_one_add_of_summable hu.neg
  let x := ∑' p : ℕ, Real.log (1 + -u p)
  refine ⟨Real.exp x, Real.exp_pos x, ?_⟩
  have ht := (Real.hasProd_of_hasSum_log hpos hlog.hasSum).tendsto_prod_nat
  have hshift := ht.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun B => ?_
  simp [euler, u, sub_eq_add_neg, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p.Prime <;> simp [hp]

noncomputable def residuePairEquiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) : Fin (m * n) ≃ Fin m × Fin n := by
  let f (r : Fin (m * n)) : Fin m × Fin n :=
    (⟨r % m, Nat.mod_lt _ hm⟩, ⟨r % n, Nat.mod_lt _ hn⟩)
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have h₁ : (a : ℕ) ≡ b [MOD m] := congrArg (fun p : Fin m × Fin n => (p.1 : ℕ)) h
    have h₂ : (a : ℕ) ≡ b [MOD n] := congrArg (fun p : Fin m × Fin n => (p.2 : ℕ)) h
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨h₁, h₂⟩
    change (a : ℕ) % (m*n) = (b : ℕ) % (m*n) at h
    exact Fin.ext (by simpa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h)
  · rintro ⟨a,b⟩
    let r := Nat.chineseRemainder hc (a : ℕ) (b : ℕ)
    refine ⟨⟨r, Nat.chineseRemainder_lt_mul hc _ _ hm.ne' hn.ne'⟩, ?_⟩
    apply Prod.ext <;> apply Fin.ext
    · exact (show (r : ℕ) % m = (a : ℕ) % m from r.2.1).trans (Nat.mod_eq_of_lt a.isLt)
    · exact (show (r : ℕ) % n = (b : ℕ) % n from r.2.2).trans (Nat.mod_eq_of_lt b.isLt)

noncomputable def filterFinEquiv {m : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    {r : Fin m // P r} ≃ ↥((range m).filter P) where
  toFun r := ⟨r.val, mem_filter.mpr ⟨mem_range.mpr r.val.isLt,r.prop⟩⟩
  invFun r := ⟨⟨r.val, mem_range.mp (mem_filter.mp r.prop).1⟩,(mem_filter.mp r.prop).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_independent_residue_sets {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) {R S : Finset ℕ} (hR : R ⊆ range m) (hS : S ⊆ range n) :
    ((range (m*n)).filter (fun r => r % m ∈ R ∧ r % n ∈ S)).card = R.card * S.card := by
  let e := residuePairEquiv hm hn hc
  have h (x : Fin (m*n)) :
      ((x : ℕ) % m ∈ R ∧ (x : ℕ) % n ∈ S) ↔
        (e x).1.val ∈ R ∧ (e x).2.val ∈ S := Iff.rfl
  have h₁ : (range m).filter (· ∈ R) = R := by
    ext r
    exact ⟨fun hr => (mem_filter.mp hr).2, fun hr => mem_filter.mpr ⟨hR hr,hr⟩⟩
  have h₂ : (range n).filter (· ∈ S) = S := by
    ext r
    exact ⟨fun hr => (mem_filter.mp hr).2, fun hr => mem_filter.mpr ⟨hS hr,hr⟩⟩
  let eqv := ((filterFinEquiv (fun r => r % m ∈ R ∧ r % n ∈ S)).symm.trans
      ((e.subtypeEquiv h).trans Equiv.subtypeProdEquivProd)).trans
      ((filterFinEquiv (· ∈ R)).prodCongr (filterFinEquiv (· ∈ S)))
  simpa [Fintype.card_prod, h₁, h₂] using Fintype.card_congr eqv

def period (s : Finset ℕ) : ℕ := ∏ p ∈ s, modulus p

def sieved (s : Finset ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun r => ∀ p ∈ s, r % modulus p ∈ goodResidues p)

lemma period_pos {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) : 0 < period s :=
  prod_pos fun p hp' => lt_of_lt_of_le (by decide) (modulus_ge_three (hp p hp'))

lemma prime_coprime_period {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ s, q.Prime) (hnot : p ∉ s) : (modulus p).Coprime (period s) := by
  apply Nat.Coprime.prod_right
  intro q hq
  have hneq : p ≠ q := fun hpq => hnot (hpq ▸ hq)
  exact ((hp.coprime_iff_not_dvd.2 fun hd => hneq
    ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).1 hd)).pow_left _).pow_right _

lemma mem_sieved_iff {s : Finset ℕ} {r N : ℕ} :
    r ∈ sieved s N ↔ r < N ∧ ∀ p ∈ s, r % modulus p ∈ goodResidues p := by
  unfold sieved
  rw [mem_filter, mem_range]

theorem count_sieved_period {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) :
    (sieved s (period s)).card = ∏ p ∈ s, (goodResidues p).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sieved, period]
  | insert p s hps ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hm : 0 < modulus p := lt_of_lt_of_le (by decide) (modulus_ge_three hp')
    have hn := period_pos hs
    have hPeriod : period (insert p s) = modulus p * period s := by
      simp [period, prod_insert hps]
    have hSubR : goodResidues p ⊆ range (modulus p) := sdiff_subset
    have hSubS : sieved s (period s) ⊆ range (period s) := filter_subset _ _
    rw [prod_insert hps, hPeriod, ← ih hs, ← count_independent_residue_sets hm hn
        (prime_coprime_period hp' hs hps) hSubR hSubS]
    congr 1
    ext r
    have hmod (q : ℕ) (hq : q ∈ s) : r % period s % modulus q = r % modulus q := by
      exact Nat.mod_mod_of_dvd r (dvd_prod_of_mem modulus hq)
    simp only [mem_sieved_iff, mem_filter, mem_range, forall_mem_insert]
    simp only [Nat.mod_lt r hn, true_and]
    constructor
    · rintro ⟨hr, hp, hs⟩
      exact ⟨hr, hp, fun q hq => by simpa [hmod q hq] using hs q hq⟩
    · rintro ⟨hr, hp, hs⟩
      exact ⟨hr, hp, fun q hq => by simpa [hmod q hq] using hs q hq⟩

def periodicCount (m : ℕ) (R : Finset ℕ) (N : ℕ) : ℕ :=
  ((range N).filter (fun a => a % m ∈ R)).card

lemma periodicCount_mono (m : ℕ) (R : Finset ℕ) : Monotone (periodicCount m R) :=
  fun _ _ h => card_le_card (filter_subset_filter _ (range_mono h))

theorem periodicCount_blocks {m : ℕ} (hm : 0 < m) {R : Finset ℕ}
    (hR : R ⊆ range m) (q : ℕ) :
    periodicCount m R (m * q) = R.card * q := by
  calc
    periodicCount m R (m * q) = (R ×ˢ range q).card := ?_
    _ = R.card * q := by simp
  rw [periodicCount]
  refine card_bij (fun a _ => (a % m, a / m)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨haN,haR⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨haR, mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).2
      (by simpa [Nat.mul_comm] using mem_range.mp haN))⟩
  · intro a ha b hb h
    have hr := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    simpa only [Nat.mod_add_div] using congrArg₂ (fun r q => r + m*q) hr hq
  · rintro ⟨r,i⟩ hri
    obtain ⟨hr,hi⟩ := mem_product.mp hri
    have hrm := mem_range.mp (hR hr)
    have hiq := mem_range.mp hi
    have hmod : (m * i + r) % m = r := by simp [Nat.mod_eq_of_lt hrm]
    have hdiv : (m * i + r) / m = i := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hrm, add_zero]
    refine ⟨m * i + r, mem_filter.mpr ⟨mem_range.mpr ?_, by simpa [hmod] using hr⟩,
      Prod.ext hmod hdiv⟩
    calc m * i + r < m * i + m := Nat.add_lt_add_left hrm _
      _ = m * (i + 1) := by rw [Nat.mul_succ]
      _ ≤ m*q := Nat.mul_le_mul_left _ (by omega)

lemma periodicCount_bounds {m : ℕ} (hm : 0 < m) {R : Finset ℕ}
    (hR : R ⊆ range m) (N : ℕ) :
    R.card * (N / m) ≤ periodicCount m R N ∧
      periodicCount m R N ≤ R.card * (N / m + 1) := by
  have hd := Nat.mod_add_div N m
  have hr := Nat.mod_lt N hm
  have h₁ : m * (N / m) ≤ N := by omega
  have h₂ : N ≤ m * (N / m + 1) := by rw [Nat.mul_succ]; omega
  constructor
  · rw [← periodicCount_blocks hm hR]
    exact periodicCount_mono _ _ h₁
  · rw [← periodicCount_blocks hm hR]
    exact periodicCount_mono _ _ h₂

theorem periodic_density {m : ℕ} (hm : 0 < m) {R : Finset ℕ} (hR : R ⊆ range m) :
    Tendsto (fun N : ℕ => (periodicCount m R N : ℝ) / N) atTop (𝓝 ((R.card : ℝ) / m)) := by
  have hz := tendsto_const_div_atTop_nhds_zero_nat (R.card : ℝ)
  have hconst : Tendsto (fun _ : ℕ => (R.card : ℝ) / m) atTop (𝓝 ((R.card : ℝ) / m)) :=
    tendsto_const_nhds
  have hlo := hconst.sub hz
  have hhi := hconst.add hz
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  all_goals
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hdiv := Nat.mod_add_div N m
    have hrem := Nat.mod_lt N hm
    have h₁ : m * (N / m) ≤ N := by omega
    have h₂ : N ≤ m * (N / m + 1) := by rw [Nat.mul_succ]; omega
    obtain ⟨hlo,hhi⟩ := periodicCount_bounds hm hR N
  · have h : R.card*N ≤ m*(periodicCount m R N + R.card) := by
      calc R.card*N ≤ R.card*(m*(N/m+1)) := Nat.mul_le_mul_left _ h₂
        _ = m*(R.card*(N/m)+R.card) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right hlo _)
    have h' : (R.card : ℝ)*N ≤ m*((periodicCount m R N : ℝ)+R.card) := by exact_mod_cast h
    field_simp [hmr.ne', hNr.ne']
    nlinarith only [h']
  · have h : m * periodicCount m R N ≤ R.card*N + m*R.card := by
      calc m*periodicCount m R N ≤ m*(R.card*(N/m+1)) := Nat.mul_le_mul_left _ hhi
        _ = R.card*(m*(N/m)) + m*R.card := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ h₁) _
    have h' : (m : ℝ)*(periodicCount m R N : ℝ) ≤ (R.card : ℝ)*N + m*R.card := by exact_mod_cast h
    field_simp [hmr.ne', hNr.ne']
    nlinarith only [h']

noncomputable def sieveFrequency (s : Finset ℕ) (N : ℕ) : ℝ := ((sieved s N).card : ℝ) / N

lemma sieve_frequency_tendsto {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) :
    Tendsto (sieveFrequency s) atTop
      (𝓝 (∏ p ∈ s, ((goodResidues p).card : ℝ) / modulus p)) := by
  have hm := period_pos hp
  have hs : sieved s (period s) ⊆ range (period s) := filter_subset _ _
  have ht := periodic_density hm hs
  have hc : ((sieved s (period s)).card : ℝ) / period s =
      ∏ p ∈ s, ((goodResidues p).card : ℝ) / modulus p := by
    rw [count_sieved_period hp, period, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
  rw [hc] at ht
  apply ht.congr
  intro N
  have heq : (range N).filter (fun a => a % period s ∈ sieved s (period s)) = sieved s N := by
    ext r
    simp only [mem_filter, mem_range, mem_sieved_iff, Nat.mod_lt r hm, true_and]
    exact and_congr_right fun _ => forall₂_congr fun p hp => by
      have hpmod : modulus p ∣ period s := dvd_prod_of_mem modulus hp
      rw [Nat.mod_mod_of_dvd r hpmod]
  simp [periodicCount, sieveFrequency, heq]

def primesThrough (B : ℕ) : Finset ℕ := (range (B+1)).filter Nat.Prime

lemma mem_primesThrough {p B : ℕ} : p ∈ primesThrough B ↔ p ≤ B ∧ p.Prime := by
  simp [primesThrough]

lemma truncated_limit (B : ℕ) (hB : 3 ≤ B) :
    Tendsto (sieveFrequency (primesThrough B)) atTop (𝓝 (4 * euler B)) := by
  have hp (p : ℕ) (h : p ∈ primesThrough B) := (mem_primesThrough.mp h).2
  have he : (∏ p ∈ primesThrough B, ((goodResidues p).card : ℝ) / modulus p) =
      4 * euler B := by
    let corr (p : ℕ) : ℝ := if p = 2 then 3 else if p = 3 then 4/3 else 1
    have hcorr : (∏ p ∈ primesThrough B, corr p) = 4 := by
      have hs : ({2,3} : Finset ℕ) ⊆ primesThrough B := by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact mem_primesThrough.mpr ⟨by omega, Nat.prime_two⟩
        · exact mem_primesThrough.mpr ⟨hB, Nat.prime_three⟩
      rw [← Finset.prod_subset hs (fun r _ hr => by
        simp only [mem_insert, mem_singleton, not_or] at hr
        simp [corr,hr.1,hr.2])]
      norm_num [corr, Finset.prod_insert]
    calc
      _ = ∏ p ∈ primesThrough B, corr p * (1 - 3 / (p : ℝ)^2) := by
        apply prod_congr rfl
        intro p h
        rw [good_fraction (hp p h)]
        by_cases h2 : p=2
        · subst p
          norm_num [corr]
        by_cases h3 : p=3
        · subst p
          norm_num [corr,h2]
        simp [corr,h2,h3]
      _ = 4 * euler B := by rw [prod_mul_distrib,hcorr]; rfl
  rw [← he]
  exact sieve_frequency_tendsto hp

lemma good_iff {p n : ℕ} (hp : p.Prime) :
    n % modulus p ∈ goodResidues p ↔ ¬ p ^ 2 ∣ pyramidal n := by
  have hm : 0 < modulus p := lt_of_lt_of_le (by decide) (modulus_ge_three hp)
  simp [goodResidues, Nat.mod_lt n hm, ← bad_residue hp]

noncomputable def squarefreeSet (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun n => Squarefree (pyramidal n))

lemma squarefree_subset_sieved (B N : ℕ) :
    squarefreeSet N ⊆ sieved (primesThrough B) N := by
  intro n hn
  obtain ⟨hN,hf⟩ := mem_filter.mp hn
  refine mem_sieved_iff.mpr ⟨mem_range.mp hN, fun p hp => ?_⟩
  have hprime := (mem_primesThrough.mp hp).2
  rw [good_iff hprime,pow_two]
  exact Nat.squarefree_iff_prime_squarefree.mp hf p hprime

noncomputable def weight (p : ℕ) : ℝ := 9 / (p : ℝ)^2

lemma weight_summable : Summable weight := by
  change Summable (fun p : ℕ => (9 : ℝ) / (p : ℝ)^2)
  simpa only [div_eq_mul_inv] using
    ((Real.summable_nat_pow_inv (p := 2)).2 (by decide)).mul_left 9

noncomputable def tail (B : ℕ) : ℝ := (∑' p, weight p) - ∑ p ∈ range (B+1), weight p

lemma tail_zero : Tendsto tail atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => ∑' p, weight p) atTop (𝓝 (∑' p, weight p)) :=
    tendsto_const_nhds
  have h := hc.sub
    (weight_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at h
  exact h

lemma sum_weight_le_tail {P : Finset ℕ} {B : ℕ} (hP : ∀ p ∈ P, B < p) :
    ∑ p ∈ P, weight p ≤ tail B := by
  apply le_sub_iff_add_le.mpr
  have hd : Disjoint P (range (B+1)) := disjoint_left.mpr
    (fun p hp hb => (not_lt_of_ge (Nat.lt_succ_iff.mp (mem_range.mp hb))) (hP p hp))
  rw [← sum_union hd]
  exact weight_summable.sum_le_tsum _ (fun p _ => by unfold weight; positivity)

noncomputable def exceptions (p N : ℕ) : Finset ℕ := (range N).filter (fun n => p^2 ∣ pyramidal n)

lemma exceptions_bound {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hsize : p^2 ≤ 2*N) :
    ((exceptions p N).card : ℝ) ≤ N * weight p := by
  have hm : 0 < modulus p := lt_of_lt_of_le (by decide) (modulus_ge_three hp)
  have h : (exceptions p N).card = periodicCount (modulus p) (badResidues p) N := by
    congr 1
    ext n
    simp [exceptions,bad_residue hp]
  have hcard := (periodicCount_bounds hm (bad_subset_range hp) N).2
  rw [← h,bad_card hp,if_neg (by omega : p ≠ 2),modulus_eq,
    if_neg (by omega : ¬ (p = 2 ∨ p = 3))] at hcard
  have hdiv : ((N / p^2 : ℕ) : ℝ) * (p : ℝ)^2 ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (p^2)
  have hsize' : (p : ℝ)^2 ≤ 2*N := by exact_mod_cast hsize
  have hcard' : ((exceptions p N).card : ℝ) ≤ 3 * (((N / p^2 : ℕ) : ℝ) + 1) := by exact_mod_cast hcard
  unfold weight
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).2
  have hh := mul_le_mul_of_nonneg_right hcard' (sq_nonneg (p : ℝ))
  nlinarith only [hh,hdiv,hsize']

theorem sieve_gap {B N : ℕ} (hB : 3 ≤ B) (hN : 0 < N) :
    0 ≤ sieveFrequency (primesThrough B) N - frequency N ∧
      sieveFrequency (primesThrough B) N - frequency N ≤ tail B := by
  classical
  let P := (Ioc B (2*N)).filter (fun p => p.Prime ∧ p^2 ≤ 2*N)
  let U := sieved (primesThrough B) N
  let T := squarefreeSet N
  have hsub : T ⊆ U := squarefree_subset_sieved B N
  have hU : U \ T ⊆ P.biUnion (fun p => exceptions p N) := by
    intro n hn
    obtain ⟨hU,hT⟩ := mem_sdiff.mp hn
    obtain ⟨hnN,hgood⟩ := mem_sieved_iff.mp hU
    have hn0 : 0 < n := by
      by_contra! h
      obtain rfl : n = 0 := by omega
      have htwo := hgood 2 (mem_primesThrough.mpr ⟨by omega,Nat.prime_two⟩)
      rw [good_iff Nat.prime_two] at htwo
      exact htwo (by simp [pyramidal])
    have hf : ¬ Squarefree (pyramidal n) := fun h => hT (mem_filter.mpr ⟨mem_range.mpr hnN,h⟩)
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,hpd⟩ := hf
    rw [← pow_two] at hpd
    have hpB : B < p := by
      by_contra! h
      exact (good_iff hp).mp (hgood p (mem_primesThrough.mpr ⟨h,hp⟩)) hpd
    have hmod : modulus p = p ^ 2 := by
      rw [modulus_eq,if_neg (by omega : ¬ (p=2 ∨ p=3))]
    have hsize : p^2 ≤ 2*N := by
      have h := (square_dvd_pyramidal hp).mp hpd
      rw [hmod] at h
      rcases h with h | h | h
      · have := Nat.le_of_dvd hn0 h
        omega
      · have := Nat.le_of_dvd (by omega : 0 < n+1) h
        omega
      · have := Nat.le_of_dvd (by omega : 0 < 2*n+1) h
        omega
    have hp_le : p ≤ 2*N :=
      (by have := hp.two_le; nlinarith : p ≤ p^2).trans hsize
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpB,hp_le⟩,hp,hsize⟩,
      mem_filter.mpr ⟨mem_range.mpr hnN,hpd⟩⟩
  have hcount : (U \ T).card ≤ ∑ p ∈ P, (exceptions p N).card :=
    (card_le_card hU).trans card_biUnion_le
  have lp (p : ℕ) (hp : p ∈ P) := mem_filter.mp hp
  have hq : (((U \ T).card : ℕ) : ℝ) ≤ N * tail B := by
    calc
      _ ≤ ∑ p ∈ P, ((exceptions p N).card : ℝ) := by exact_mod_cast hcount
      _ ≤ ∑ p ∈ P, N * weight p :=
        sum_le_sum fun p hp => exceptions_bound (lp p hp).2.1
          (lt_of_le_of_lt hB (mem_Ioc.mp (lp p hp).1).1) (lp p hp).2.2
      _ = N * ∑ p ∈ P, weight p := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_weight_le_tail fun p hp => (mem_Ioc.mp (lp p hp).1).1) (by positivity)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  change 0 ≤ (U.card : ℝ)/N - (T.card : ℝ)/N ∧
    (U.card : ℝ)/N - (T.card : ℝ)/N ≤ tail B
  rw [← sub_div, ← Nat.cast_sub (card_le_card hsub), ← card_sdiff_of_subset hsub]
  exact ⟨by positivity, (div_le_iff₀ hNr).2 (by simpa [mul_comm] using hq)⟩

theorem square_pyramidal_density :
    ∃ C : ℝ, 0 < C ∧ Tendsto euler atTop (𝓝 C) ∧
      Tendsto frequency atTop (𝓝 (4*C)) := by
  obtain ⟨C,hC,hlim⟩ := euler_limit
  refine ⟨C,hC,hlim,?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B₁,hB₁⟩ := Metric.tendsto_atTop.mp (hlim.const_mul 4) (ε/3) (by positivity)
  obtain ⟨B₂,hB₂⟩ := Metric.tendsto_atTop.mp tail_zero (ε/3) (by positivity)
  let B := max 3 (max B₁ B₂)
  have hB : 3 ≤ B := le_max_left _ _
  have ht : tail B < ε/3 := by
    have ht := hB₂ B ((le_max_right B₁ B₂).trans (le_max_right 3 _))
    exact (le_abs_self (tail B)).trans_lt (by simpa [Real.dist_eq] using ht)
  have he := hB₁ B ((le_max_left B₁ B₂).trans (le_max_right 3 _))
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp (truncated_limit B hB) (ε/3) (by positivity)
  refine ⟨max 1 M, fun N hN => ?_⟩
  have hn : 0 < N := (le_max_left 1 M).trans hN
  have hf := hM N ((le_max_right 1 M).trans hN)
  have hg := sieve_gap hB hn
  have hd : dist (frequency N) (sieveFrequency (primesThrough B) N) ≤ tail B := by
    rw [dist_comm,Real.dist_eq,abs_of_nonneg hg.1]
    exact hg.2
  exact (dist_triangle (frequency N) (sieveFrequency (primesThrough B) N) (4*C)).trans_lt
    (by linarith [dist_triangle (sieveFrequency (primesThrough B) N) (4*euler B) (4*C)])

end OMA.A119356Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a119356.main :=
  OMA.A119356Proof.square_pyramidal_density
