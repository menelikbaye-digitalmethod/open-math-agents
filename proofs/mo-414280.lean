import OMAStatements.S_mo_414280

-- Problem: mo-414280
-- Credit: @apullin
-- The prime moment comparison uses the sieve moment method of Granville and
-- Soundararajan, Sieving and the Erdos–Kac theorem, arXiv:math/0606039.

namespace Mo414280

open Finset

def divisorCount (n : ℕ) : ℕ := n.divisors.card

def failures {α : Type*} (a : ℕ → α) (r : α → α → Prop) (n : ℕ) : Set ℕ :=
  {k | ¬ r (a (n + k)) (a (n + k + 1))}

noncomputable def length {α : Type*} (a : ℕ → α) (r : α → α → Prop) (n : ℕ) : ℕ :=
  1 + sInf (failures a r n)

noncomputable def average {α : Type*} (a : ℕ → α) (r : α → α → Prop) (N : ℕ) : ℝ :=
  (∑ i ∈ range N, (length a r (i + 1) : ℝ)) / N

def follows {α : Type*} (a : ℕ → α) (r : α → α → Prop) (n k : ℕ) : Prop :=
  ∀ j < k, r (a (n + j)) (a (n + j + 1))

theorem average_zero {α : Type*} (a : ℕ → α) (r : α → α → Prop) :
    average a r 0 = 0 := by simp [average]

theorem lt_length_iff {α : Type*} {a : ℕ → α} {r : α → α → Prop} {n k : ℕ}
    (h : (failures a r n).Nonempty) : k < length a r n ↔ follows a r n k := by
  constructor
  · intro hk j hj
    by_contra hjf
    have hj' : j ∈ failures a r n := hjf
    have := csInf_le' hj'
    unfold length at hk
    omega
  · intro hk
    by_contra! hle
    have hjf : sInf (failures a r n) ∈ failures a r n := csInf_mem h
    have hj : sInf (failures a r n) < k := by unfold length at hle; omega
    exact hjf (hk _ hj)

theorem divisorCount_prime {p : ℕ} (hp : p.Prime) : divisorCount p = 2 := by
  simp [divisorCount, Nat.card_divisors hp.ne_zero, hp.primeFactors, hp.factorization_self]

theorem failures_increasing (n : ℕ) : (failures divisorCount (· < ·) n).Nonempty := by
  by_contra h
  have hg (k : ℕ) : divisorCount (n + k) < divisorCount (n + (k + 1)) := by
    by_contra hk
    apply h
    refine ⟨k, ?_⟩
    simpa [failures, Nat.add_assoc] using hk
  have hm := strictMono_nat_of_lt_succ hg
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n + 3)
  have hsmall := hm (show 2 < p - n by omega)
  have hlarge := hm (show 1 < 2 by omega)
  have hbase := hm (show 0 < 1 by omega)
  have he : n + (p - n) = p := by omega
  dsimp at hsmall hlarge hbase
  rw [he, divisorCount_prime hprime] at hsmall
  omega

theorem failures_decreasing (a : ℕ → ℕ) (n : ℕ) : (failures a (· > ·) n).Nonempty := by
  by_contra h
  have hstep (k : ℕ) : a (n + (k + 1)) < a (n + k) := by
    by_contra hk
    apply h
    refine ⟨k, ?_⟩
    simpa [failures, gt_iff_lt, Nat.add_assoc] using hk
  have hbd (k : ℕ) : a (n + k) + k ≤ a n := by
    induction k with
    | zero => simp
    | succ k ih => have := hstep k; omega
  have := hbd (a n + 1)
  omega

theorem prefix_increasing_bound {a : ℕ → ℕ} {n k : ℕ} (h : follows a (· < ·) n k) :
    a n + k ≤ a (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' := ih (fun j hj => h j (by omega))
    have hs := h k (by omega)
    change a (n + k) < a (n + k + 1) at hs
    rw [← Nat.add_assoc n k 1]
    omega

theorem prefix_decreasing_bound {a : ℕ → ℕ} {n k : ℕ} (h : follows a (· > ·) n k) :
    a (n + k) + k ≤ a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' := ih (fun j hj => h j (by omega))
    have hs := h k (by omega)
    change a (n + k + 1) < a (n + k) at hs
    rw [← Nat.add_assoc n k 1]
    omega

theorem divisorCount_le_half_add_one (n : ℕ) : divisorCount n ≤ n / 2 + 1 := by
  have hs : n.divisors ⊆ insert n (Icc 1 (n / 2)) := by
    intro d hd
    by_cases hdn : d = n
    · simp [hdn]
    have hn := (Nat.mem_divisors.mp hd).2
    obtain ⟨q, hq⟩ := (Nat.mem_divisors.mp hd).1
    have hq2 : 2 ≤ q := by
      by_contra! h
      interval_cases q <;> simp_all
    have hd1 : 1 ≤ d := by
      have : d ≠ 0 := by rintro rfl; simp_all
      omega
    have hk : d * 2 ≤ n := hq ▸ Nat.mul_le_mul_left d hq2
    exact mem_insert_of_mem (mem_Icc.mpr ⟨hd1, by omega⟩)
  calc
    divisorCount n ≤ (insert n (Icc 1 (n / 2))).card := card_le_card hs
    _ ≤ (Icc 1 (n / 2)).card + 1 := card_insert_le _ _
    _ = n / 2 + 1 := by simp

theorem length_increasing_le (n : ℕ) : length divisorCount (· < ·) n ≤ n + 3 := by
  by_contra! h
  have hw := prefix_increasing_bound ((lt_length_iff (failures_increasing n)).mp h)
  have hb := divisorCount_le_half_add_one (n + (n + 3))
  omega

theorem length_decreasing_le (a : ℕ → ℕ) (n : ℕ) : length a (· > ·) n ≤ a n + 1 := by
  by_contra! h
  have hw := prefix_decreasing_bound ((lt_length_iff (failures_decreasing a n)).mp h)
  omega

noncomputable def frequency {α : Type*} (a : ℕ → α) (r : α → α → Prop)
    (N k : ℕ) : ℝ := by
  classical
  exact (∑ i ∈ range N, if follows a r (i + 1) k then (1 : ℝ) else 0) / N

theorem min_length_eq_sum {α : Type*} {a : ℕ → α} {r : α → α → Prop} {n : ℕ}
    (h : (failures a r n).Nonempty) (K : ℕ) : by
    classical
    exact ((min K (length a r n) : ℕ) : ℝ) =
      ∑ k ∈ range K, if follows a r n k then (1 : ℝ) else 0 := by
  classical
  simp_rw [← lt_length_iff h, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have he : (range K).filter (· < length a r n) = range (min K (length a r n)) := by
    ext k
    simp
  simp [he]

theorem sum_frequency_eq_truncated_average {α : Type*} {a : ℕ → α} {r : α → α → Prop}
    (h : ∀ n, (failures a r n).Nonempty) (N K : ℕ) :
    ∑ k ∈ range K, frequency a r N k =
      (∑ i ∈ range N, ((min K (length a r (i + 1)) : ℕ) : ℝ)) / N := by
  classical
  simp_rw [min_length_eq_sum (h _)]
  unfold frequency
  rw [← sum_div, sum_comm]

theorem average_eq_sum_frequency {α : Type*} {a : ℕ → α} {r : α → α → Prop}
    (h : ∀ n, (failures a r n).Nonempty) {N K : ℕ}
    (hK : ∀ i < N, length a r (i + 1) ≤ K) :
    average a r N = ∑ k ∈ range K, frequency a r N k := by
  rw [sum_frequency_eq_truncated_average h, average]
  congr 1
  exact sum_congr rfl fun i hi => by rw [min_eq_right (hK i (mem_range.mp hi))]

theorem frequency_nonneg {α : Type*} (a : ℕ → α) (r : α → α → Prop) (N k : ℕ) :
    0 ≤ frequency a r N k := by
  classical
  unfold frequency
  exact div_nonneg (sum_nonneg (fun i _ => by split <;> norm_num)) (by positivity)

theorem frequency_eq_zero {α : Type*} {a : ℕ → α} {r : α → α → Prop}
    (h : ∀ n, (failures a r n).Nonempty) {N K k : ℕ}
    (hK : ∀ i < N, length a r (i + 1) ≤ K) (hk : K ≤ k) : frequency a r N k = 0 := by
  classical
  unfold frequency
  rw [div_eq_zero_iff]
  left
  apply sum_eq_zero
  intro i hi
  rw [if_neg]
  rw [← lt_length_iff (h _)]
  exact not_lt.mpr ((hK i (mem_range.mp hi)).trans hk)

theorem average_eq_tsum_frequency {α : Type*} {a : ℕ → α} {r : α → α → Prop}
    (h : ∀ n, (failures a r n).Nonempty) (N : ℕ) :
    average a r N = ∑' k, frequency a r N k := by
  classical
  let K := (range N).sup fun i => length a r (i + 1)
  have hK (i : ℕ) (hi : i < N) : length a r (i + 1) ≤ K :=
    le_sup (f := fun j => length a r (j + 1)) (mem_range.mpr hi)
  rw [average_eq_sum_frequency h hK, tsum_eq_sum]
  intro k hk
  exact frequency_eq_zero h hK (by simpa using hk)

theorem count_residue (m r N : ℕ) (hr : r < m) :
    Nat.count (fun n => n % m = r) N = N / m + if r < N % m then 1 else 0 := by
  have hsmall (b : ℕ) (hb : b ≤ m) :
      Nat.count (fun n => n % m = r) b = if r < b then 1 else 0 := by
    rw [Nat.count_eq_card_filter_range]
    by_cases h : r < b
    · rw [if_pos h]
      have he : ((range b).filter (fun n => n % m = r)) = {r} := by
        ext j
        simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hj, he⟩
          exact (Nat.mod_eq_of_lt (hj.trans_le hb)).symm.trans he
        · rintro rfl
          exact ⟨h, Nat.mod_eq_of_lt hr⟩
      simp [he]
    · rw [if_neg h]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj, hjr⟩ := mem_filter.mp hj
      have hl := mem_range.mp hj
      rw [Nat.mod_eq_of_lt (hl.trans_le hb)] at hjr
      exact h (hjr ▸ hl)
  have hadd (q i : ℕ) : (q * m + i) % m = i % m := by simp [Nat.add_mod]
  have hfull (q : ℕ) : Nat.count (fun n => n % m = r) (q * m) = q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.count_add, ih]
      simp [hadd, hsmall m le_rfl, hr]
  calc
    Nat.count (fun n => n % m = r) N =
        Nat.count (fun n => n % m = r) (N / m * m + N % m) := by
      rw [mul_comm (N / m) m, Nat.div_add_mod]
    _ = _ := by
      rw [Nat.count_add, hfull]
      simp [hadd, hsmall _ (Nat.mod_lt _ (by omega)).le]

theorem count_residue_error (m r N : ℕ) (hr : r < m) :
    |(Nat.count (fun n => n % m = r) N : ℝ) - (N : ℝ) / m| ≤ 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlt : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N (by omega : 0 < m)
  have hge : (0 : ℝ) ≤ (N % m : ℕ) := by positivity
  have he : (N : ℝ) / m = (↑(N / m) : ℝ) + (↑(N % m) : ℝ) / m := by
    apply (div_eq_iff hm.ne').mpr
    have h : (↑(N / m) : ℝ) * m + (↑(N % m) : ℝ) = N := by
      have hn : N / m * m + N % m = N := by rw [mul_comm (N / m) m, Nat.div_add_mod]
      exact_mod_cast hn
    rw [add_mul, div_mul_cancel₀ _ hm.ne', h]
  have hq0 : (0 : ℝ) ≤ (↑(N % m) : ℝ) / m := div_nonneg hge hm.le
  have hq1 : (↑(N % m) : ℝ) / m ≤ 1 := (div_le_one hm).2 hlt.le
  rw [count_residue m r N hr, he, abs_le]
  split <;> push_cast <;> constructor <;> linarith

theorem modEq_prod_iff {ι : Type*} {s : Finset ι} {m : ι → ℕ} {x y : ℕ}
    (hc : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j))) :
    x ≡ y [MOD ∏ i ∈ s, m i] ↔ ∀ i ∈ s, x ≡ y [MOD m i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert a s ha ih =>
    have hcs : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j)) := by
      intro i hi j hj hij
      exact hc (mem_insert_of_mem hi) (mem_insert_of_mem hj) hij
    have hca : (m a).Coprime (∏ i ∈ s, m i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact hc (mem_insert_self _ _) (mem_insert_of_mem hi) (by
        rintro rfl
        exact ha hi)
    rw [prod_insert ha, ← Nat.modEq_and_modEq_iff_modEq_mul hca, ih hcs]
    simp

theorem exists_residue_congruences {ι : Type*} (s : Finset ι) (m r : ι → ℕ)
    (hm : ∀ i ∈ s, m i ≠ 0)
    (hc : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j))) :
    ∃ b < ∏ i ∈ s, m i, ∀ n, (∀ i ∈ s, n ≡ r i [MOD m i]) ↔ n % (∏ i ∈ s, m i) = b := by
  let d := ∏ i ∈ s, m i
  let b := Nat.chineseRemainderOfFinset r m s hm hc
  have hb : (b : ℕ) < d := Nat.chineseRemainderOfFinset_lt_prod r m hm hc
  refine ⟨b, hb, fun n => ?_⟩
  change _ ↔ n % d = (b : ℕ)
  have hd : (n ≡ (b : ℕ) [MOD d]) ↔ n % d = (b : ℕ) := by
    change (n % d = (b : ℕ) % d) ↔ _
    rw [Nat.mod_eq_of_lt hb]
  rw [← hd, modEq_prod_iff hc]
  exact ⟨fun h i hi => (h i hi).trans (b.prop i hi).symm,
    fun h i hi => (h i hi).trans (b.prop i hi)⟩

theorem count_congruences_error {ι : Type*} (s : Finset ι) (m r : ι → ℕ) (N : ℕ)
    (hm : ∀ i ∈ s, m i ≠ 0)
    (hc : (s : Set ι).Pairwise (fun i j => (m i).Coprime (m j))) : by
    classical
    exact |(Nat.count (fun n => ∀ i ∈ s, n ≡ r i [MOD m i]) N : ℝ) -
      (N : ℝ) / ∏ i ∈ s, (m i : ℝ)| ≤ 1 := by
  classical
  obtain ⟨b, hb, he⟩ := exists_residue_congruences s m r hm hc
  have h : (fun n => ∀ i ∈ s, n ≡ r i [MOD m i]) = (fun n => n % (∏ i ∈ s, m i) = b) := by
    funext n
    exact propext (he n)
  have hcnt : Nat.count (fun n => ∀ i ∈ s, n ≡ r i [MOD m i]) N =
      Nat.count (fun n => n % (∏ i ∈ s, m i) = b) N := by congr 1
  rw [hcnt, ← Nat.cast_prod]
  exact count_residue_error _ b N hb

theorem dvd_add_iff_modEq_sub {p n j : ℕ} (hj : j ≤ p) :
    p ∣ n + j ↔ n ≡ p - j [MOD p] := by
  have hs : (p - j) + j = p := Nat.sub_add_cancel hj
  have hzero : p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  constructor
  · intro hd
    have h' : n + j ≡ p [MOD p] := (Nat.modEq_zero_iff_dvd.mpr hd).trans hzero.symm
    have h'' : n + j ≡ (p - j) + j [MOD p] := hs.symm ▸ h'
    exact Nat.ModEq.add_right_cancel' j h''
  · intro he
    have h' := he.add (Nat.ModEq.refl j)
    rw [hs] at h'
    exact Nat.modEq_zero_iff_dvd.mp (h'.trans hzero)

theorem count_shifted_divisibility_compare (D : Finset (ℕ × ℕ)) (N M : ℕ)
    (hN : 0 < N) (hM : 0 < M)
    (hp : ∀ i ∈ D, i.1.Prime) (hj : ∀ i ∈ D, i.2 < i.1)
    (hm : (∏ p ∈ D.image Prod.fst, p) ∣ M) : by
    classical
    exact |(Nat.count (fun n => ∀ i ∈ D, i.1 ∣ n + i.2) N : ℝ) / N -
      (Nat.count (fun n => ∀ i ∈ D, i.1 ∣ n + i.2) M : ℝ) / M| ≤ 1 / N := by
  classical
  let R := fun n => ∀ i ∈ D, i.1 ∣ n + i.2
  change |(Nat.count R N : ℝ) / N - (Nat.count R M : ℝ) / M| ≤ 1 / (N : ℝ)
  by_cases hi : Set.InjOn Prod.fst (D : Set (ℕ × ℕ))
  · have hc : (D : Set (ℕ × ℕ)).Pairwise (fun i j => i.1.Coprime j.1) := by
      intro i hdi j hdj hij
      exact (Nat.coprime_primes (hp i hdi) (hp j hdj)).mpr (fun he => hij (hi hdi hdj he))
    let d := ∏ i ∈ D, i.1
    have hd : d ∣ M := by
      change (∏ i ∈ D, id i.1) ∣ M
      rwa [← prod_image (f := id) hi]
    obtain ⟨b, hb, he⟩ := exists_residue_congruences D Prod.fst (fun i => i.1 - i.2)
      (fun i hi => (hp i hi).ne_zero) hc
    have hr (n : ℕ) : R n ↔ n % d = b := by
      show R n ↔ n % (∏ i ∈ D, i.1) = b
      rw [← he n]
      exact ⟨fun h i hi => (dvd_add_iff_modEq_sub (hj i hi).le).mp (h i hi),
        fun h i hi => (dvd_add_iff_modEq_sub (hj i hi).le).mpr (h i hi)⟩
    have eq (m : ℕ) : Nat.count R m = Nat.count (fun n => n % d = b) m := by
      have heq : R = (fun n => n % d = b) := funext fun n => propext (hr n)
      congr 1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hm' : (Nat.count R M : ℝ) / M = 1 / (d : ℝ) := by
      rw [eq, count_residue _ _ _ hb, Nat.mod_eq_zero_of_dvd hd, if_neg (by omega), add_zero]
      have h : (↑(M / d) : ℝ) * d = M := by exact_mod_cast Nat.div_mul_cancel hd
      apply (div_eq_div_iff (by positivity) hdpos.ne').mpr
      simpa using h
    rw [hm', eq]
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have heq : (1 : ℝ) / d = ((N : ℝ) / d) / N := by field_simp
    rw [heq, ← sub_div, abs_div, abs_of_pos hNr]
    exact div_le_div_of_nonneg_right (count_residue_error _ _ _ hb) hNr.le
  · have he (n : ℕ) : ¬R n := by
      intro h
      apply hi
      intro i hdi j hdj heq
      have hi' := Nat.modEq_zero_iff_dvd.mpr (h i hdi)
      have hj' := Nat.modEq_zero_iff_dvd.mpr (h j hdj)
      rw [← heq] at hj'
      have hm' := Nat.ModEq.add_left_cancel' n (hi'.trans hj'.symm)
      change i.2 % i.1 = j.2 % i.1 at hm'
      have hjq : j.2 < i.1 := by simpa only [heq] using hj j hdj
      rw [Nat.mod_eq_of_lt (hj _ hdi), Nat.mod_eq_of_lt hjq] at hm'
      exact Prod.ext heq hm'
    have hz (m : ℕ) : Nat.count R m = 0 := Nat.count_of_forall_not fun n _ => he n
    rw [hz, hz]
    simp

open scoped ArithmeticFunction.Omega ArithmeticFunction.omega

noncomputable def intervalMean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ range N, f n) / N

theorem intervalMean_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    intervalMean N (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, intervalMean N (f i) := by
  unfold intervalMean
  rw [← sum_div, sum_comm]

theorem intervalMean_mul_const (N : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    intervalMean N (fun n => f n * c) = intervalMean N f * c := by
  simp only [intervalMean, ← sum_mul]
  ring

def dividesIndicator (p j n : ℕ) : ℝ := if p ∣ n + j then 1 else 0

noncomputable def centeredIndicator (p j n : ℕ) : ℝ := dividesIndicator p j n - (p : ℝ)⁻¹

theorem intervalMean_indicators_compare {ι : Type*} (s : Finset ι) (p j : ι → ℕ)
    (P : Finset ℕ) (N : ℕ) (hN : 0 < N) (hP : ∀ a ∈ P, a.Prime)
    (hp : ∀ i ∈ s, p i ∈ P) (hj : ∀ i ∈ s, j i < p i) :
    |intervalMean N (fun n => ∏ i ∈ s, dividesIndicator (p i) (j i) n) -
      intervalMean (∏ p ∈ P, p) (fun n => ∏ i ∈ s, dividesIndicator (p i) (j i) n)| ≤ 1 / N := by
  classical
  let D := s.image (fun i => (p i, j i))
  let R := fun n => ∀ i ∈ D, i.1 ∣ n + i.2
  let M := ∏ p ∈ P, p
  have hM : 0 < M := prod_pos fun a ha => (hP a ha).pos
  have hp' (i : ℕ × ℕ) (hi : i ∈ D) : i.1 ∈ P := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    exact hp k hk
  have hj' (i : ℕ × ℕ) (hi : i ∈ D) : i.2 < i.1 := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    exact hj k hk
  have hi : D.image Prod.fst ⊆ P := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    exact hp' k hk
  have hdvd : (∏ p ∈ D.image Prod.fst, p) ∣ M := prod_dvd_prod_of_subset _ _ _ hi
  have he (n : ℕ) : (∏ i ∈ s, dividesIndicator (p i) (j i) n) = if R n then 1 else 0 := by
    by_cases hn : R n
    · rw [if_pos hn]
      apply prod_eq_one
      intro i hi
      exact if_pos (hn (p i, j i) (mem_image_of_mem _ hi))
    · rw [if_neg hn]
      obtain ⟨i, hi, hni⟩ : ∃ i ∈ s, ¬p i ∣ n + j i := by
        by_contra! hh
        apply hn
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact hh i hi
      exact prod_eq_zero hi (if_neg hni)
  have heq (L : ℕ) : intervalMean L (fun n => ∏ i ∈ s, dividesIndicator (p i) (j i) n) =
      (Nat.count R L : ℝ) / L := by
    unfold intervalMean
    simp only [he]
    rw [← sum_filter, Nat.count_eq_card_filter_range]
    simp
  rw [heq, heq]
  exact count_shifted_divisibility_compare D N M hN hM (fun i hi => hP _ (hp' i hi)) hj' hdvd

theorem intervalMean_centered_compare {ι : Type*} (s : Finset ι) (p j : ι → ℕ)
    (P : Finset ℕ) (N : ℕ) (hN : 0 < N) (hP : ∀ a ∈ P, a.Prime)
    (hp : ∀ i ∈ s, p i ∈ P) (hj : ∀ i ∈ s, j i < p i) :
    |intervalMean N (fun n => ∏ i ∈ s, centeredIndicator (p i) (j i) n) -
      intervalMean (∏ p ∈ P, p) (fun n => ∏ i ∈ s, centeredIndicator (p i) (j i) n)| ≤
      (2 : ℝ) ^ s.card / N := by
  classical
  let M := ∏ p ∈ P, p
  change |intervalMean N (fun n => ∏ i ∈ s, centeredIndicator (p i) (j i) n) -
    intervalMean M (fun n => ∏ i ∈ s, centeredIndicator (p i) (j i) n)| ≤ _
  let X := fun (t : Finset ι) n => ∏ i ∈ t, dividesIndicator (p i) (j i) n
  let c := fun (t : Finset ι) => ∏ i ∈ s \ t, -(p i : ℝ)⁻¹
  have he (n : ℕ) : (∏ i ∈ s, centeredIndicator (p i) (j i) n) =
      ∑ t ∈ s.powerset, X t n * c t := by
    simp only [centeredIndicator, sub_eq_add_neg, prod_add, X, c]
  simp_rw [he, intervalMean_sum, intervalMean_mul_const, ← sum_sub_distrib, ← sub_mul]
  calc
    |∑ t ∈ s.powerset, (intervalMean N (X t) - intervalMean M (X t)) * c t| ≤
        ∑ t ∈ s.powerset, |(intervalMean N (X t) - intervalMean M (X t)) * c t| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s.powerset, (1 : ℝ) / N := by
      apply sum_le_sum
      intro t ht
      have hsub := mem_powerset.mp ht
      have hc : |c t| ≤ 1 := by
        simp only [c, abs_prod, abs_neg, abs_inv, Nat.abs_cast]
        apply prod_le_one (fun i hi => by positivity)
        intro i hi
        apply inv_le_one_of_one_le₀
        exact_mod_cast (hP _ (hp _ (mem_sdiff.mp hi).1)).one_lt.le
      rw [abs_mul]
      calc
        _ ≤ |intervalMean N (X t) - intervalMean M (X t)| * 1 :=
          mul_le_mul_of_nonneg_left hc (abs_nonneg _)
        _ ≤ 1 / N := by
          rw [mul_one]
          exact intervalMean_indicators_compare t p j P N hN hP
            (fun i hi => hp i (hsub hi)) (fun i hi => hj i (hsub hi))
    _ = (2 : ℝ) ^ s.card / N := by
      simp [sum_const, nsmul_eq_mul, card_powerset, div_eq_mul_inv]

noncomputable def centeredCount (P : Finset ℕ) (j n : ℕ) : ℝ :=
  ∑ p ∈ P, centeredIndicator p j n

theorem intervalMean_mixed_compare {k : ℕ} (j : Fin k → ℕ)
    (P : Finset ℕ) (N : ℕ) (hN : 0 < N) (hP : ∀ p ∈ P, p.Prime)
    (hj : ∀ i p, p ∈ P → j i < p) :
    |intervalMean N (fun n => ∏ i, centeredCount P (j i) n) -
      intervalMean (∏ p ∈ P, p) (fun n => ∏ i, centeredCount P (j i) n)| ≤
      (2 * (P.card : ℝ)) ^ k / N := by
  classical
  let M := ∏ p ∈ P, p
  let Q := Fintype.piFinset (fun _ : Fin k => P)
  let f := fun (g : Fin k → ℕ) n => ∏ i, centeredIndicator (g i) (j i) n
  have he (n : ℕ) : (∏ i, centeredCount P (j i) n) = ∑ g ∈ Q, f g n := by
    simp only [centeredCount, prod_univ_sum, f, Q]
  simp_rw [he, intervalMean_sum, ← sum_sub_distrib]
  calc
    |∑ g ∈ Q, (intervalMean N (f g) - intervalMean M (f g))| ≤
        ∑ g ∈ Q, |intervalMean N (f g) - intervalMean M (f g)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Q, (2 : ℝ) ^ k / N := by
      apply sum_le_sum
      intro g hg
      have hmem := Fintype.mem_piFinset.mp hg
      simpa [f, M] using intervalMean_centered_compare univ g j P N hN hP
        (fun i _ => hmem i) (fun i _ => hj i (g i) (hmem i))
    _ = (2 * (P.card : ℝ)) ^ k / N := by
      simp [Q, nsmul_eq_mul, mul_pow, div_eq_mul_inv,
        mul_assoc, mul_left_comm]

theorem sum_divisor_sums_le (N : ℕ) {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d) :
    (∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, f d) ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, f d / d := by
  have hdiv (n : ℕ) (hn : n ∈ Ioc 0 N) : n.divisors = (Ioc 0 N).filter (· ∣ n) := by
    ext d
    have hpos := (mem_Ioc.mp hn).1
    have hnz := hpos.ne'
    rw [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨h, _⟩
      have hd : d ≠ 0 := by rintro rfl; exact hnz (by simpa using h)
      exact ⟨⟨Nat.pos_of_ne_zero hd, (Nat.le_of_dvd hpos h).trans (mem_Ioc.mp hn).2⟩, h⟩
    · rintro ⟨_, h⟩
      exact ⟨h, hnz⟩
  calc
    (∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, f d) = ∑ n ∈ Ioc 0 N,
        ∑ d ∈ Ioc 0 N, if d ∣ n then f d else 0 := by
      exact sum_congr rfl fun n hn => by rw [hdiv n hn, sum_filter]
    _ = ∑ d ∈ Ioc 0 N, ((N / d : ℕ) : ℝ) * f d := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun d _ =>
        (mul_le_mul_of_nonneg_right Nat.cast_div_le (hf d)).trans_eq (by ring)

theorem large_primeFactors_card_le {n y D : ℕ} (hn : n ≠ 0) (hy : 1 < y) (hbound : n ≤ y ^ D) :
    (n.primeFactors.filter (fun p => y < p)).card ≤ D := by
  let P := n.primeFactors.filter (fun p => y < p)
  have hprod : (∏ p ∈ P, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  apply (Nat.pow_le_pow_iff_right hy).mp
  calc
    y ^ P.card = ∏ _ ∈ P, y := by simp
    _ ≤ ∏ p ∈ P, p := prod_le_prod' fun p hp => (mem_filter.mp hp).2.le
    _ ≤ n := Nat.le_of_dvd hn.bot_lt hprod
    _ ≤ y ^ D := hbound

theorem nat_le_twice_mul_div {N p : ℕ} (hp : 0 < p) (hle : p ≤ N) : N ≤ 2 * ((N / p) * p) := by
  have hq : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hle)
  have hk := Nat.mul_le_mul_right p hq
  rw [one_mul] at hk
  have hr := Nat.mod_lt N hp
  have he := Nat.div_add_mod N p
  rw [mul_comm p (N / p)] at he
  omega

theorem large_prime_reciprocals_le {N y D : ℕ} (hN : 0 < N) (hy : 1 < y) (hyN : N ≤ y ^ D) :
    ∑ p ∈ (Ioc y N).filter Nat.Prime, (1 : ℝ) / p ≤ 2 * D := by
  let P := (Ioc y N).filter Nat.Prime
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have he (n : ℕ) (hn : n ∈ Ioc 0 N) : (P.filter (· ∣ n)).card ≤ D := by
    have hpos := (mem_Ioc.mp hn).1
    have hle := (mem_Ioc.mp hn).2.trans hyN
    refine (card_le_card ?_).trans (large_primeFactors_card_le hpos.ne' hy hle)
    intro p hp
    rcases mem_filter.mp hp with ⟨hP, hd⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hP).2.mem_primeFactors hd hpos.ne',
      (mem_Ioc.mp (mem_filter.mp hP).1).1⟩
  have hcount : (∑ p ∈ P, ((N / p : ℕ) : ℝ)) ≤ N * D := by
    calc
      _ = ∑ p ∈ P, ∑ n ∈ Ioc 0 N, (if p ∣ n then 1 else 0 : ℝ) := by
        apply sum_congr rfl
        intro p _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.Ioc_filter_dvd_card_eq_div]
      _ = ∑ n ∈ Ioc 0 N, ((P.filter (· ∣ n)).card : ℝ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro n _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ _ ∈ Ioc 0 N, (D : ℝ) := sum_le_sum fun n hn => by exact_mod_cast he n hn
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ∑ p ∈ P, (2 / (N : ℝ)) * ((N / p : ℕ) : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hpr : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
      have h := nat_le_twice_mul_div (mem_filter.mp hp).2.pos (mem_Ioc.mp (mem_filter.mp hp).1).2
      have h' : (N : ℝ) ≤ 2 * (((N / p : ℕ) : ℝ) * (p : ℝ)) := by exact_mod_cast h
      apply (div_le_iff₀ hpr).mpr
      have hEq : (2 / (N : ℝ)) * ((N / p : ℕ) : ℝ) * (p : ℝ) =
          (2 * (((N / p : ℕ) : ℝ) * (p : ℝ))) / (N : ℝ) := by ring
      rw [hEq]
      exact (le_div_iff₀ hNr).mpr (by simpa using h')
    _ ≤ (2 / (N : ℝ)) * (N * D) := by rw [← mul_sum]; gcongr
    _ = _ := by field_simp

open Filter Topology

noncomputable def primeMass (N : ℕ) : ℝ :=
  ∑ p ∈ range N, if p.Prime then (1 : ℝ) / p else 0

theorem tendsto_primeMass : Tendsto primeMass atTop atTop := by
  have hnn (p : ℕ) : 0 ≤ (if p.Prime then (1 : ℝ) / p else 0) := by split <;> positivity
  apply Monotone.tendsto_atTop_atTop
  · intro n m hnm
    apply sum_le_sum_of_subset_of_nonneg (range_mono hnm)
    exact fun p _ _ => hnn p
  · intro b
    by_contra! h
    apply not_summable_one_div_on_primes
    have hs := summable_of_sum_range_le (c := b) hnn (fun n => (h n).le)
    convert hs using 1
    ext p
    simp [Set.indicator]

noncomputable def residueProductEquiv (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    Fin (∏ p ∈ P, p) ≃ ((p : P) → Fin p.val) := by
  let m : P → ℕ := Subtype.val
  have hmul : (∏ p : P, m p) = ∏ p ∈ P, p := prod_coe_sort P id
  have hpos (p : P) : 0 < m p := (hp _ p.prop).pos
  have hcop : ((univ : Finset P) : Set P).Pairwise (fun a b => (m a).Coprime (m b)) := by
    intro a _ b _ hab
    exact (Nat.coprime_primes (hp _ a.prop) (hp _ b.prop)).mpr (fun h => hab (Subtype.ext h))
  let xcrt (f : (p : P) → Fin p.val) := Nat.chineseRemainderOfFinset
    (fun p => (f p).val) m univ (fun p _ => (hpos p).ne') hcop
  have hxcrt (f : (p : P) → Fin p.val) : (xcrt f : ℕ) < ∏ p ∈ P, p := by
    rw [← hmul]
    exact Nat.chineseRemainderOfFinset_lt_prod _ _ (fun p _ => (hpos p).ne') hcop
  let zmod (x : Fin (∏ p ∈ P, p)) (p : P) : Fin p.val := ⟨x.val % m p, Nat.mod_lt _ (hpos p)⟩
  refine ⟨zmod, fun f => ⟨xcrt f, hxcrt f⟩, ?_, ?_⟩
  · intro x
    apply Fin.ext
    have h' : (xcrt (zmod x) : ℕ) ≡ x.val [MOD ∏ p : P, m p] := by
      rw [modEq_prod_iff hcop]
      intro p hp
      have hc := (xcrt (zmod x)).prop p hp
      change (xcrt (zmod x) : ℕ) % m p = x.val % m p % m p at hc
      exact hc.trans (Nat.mod_mod _ _)
    have h : (xcrt (zmod x) : ℕ) ≡ x.val [MOD ∏ p ∈ P, p] :=
      h'.of_dvd hmul.symm.dvd
    change (xcrt (zmod x) : ℕ) % _ = x.val % _ at h
    rw [Nat.mod_eq_of_lt (hxcrt (zmod x)), Nat.mod_eq_of_lt x.isLt] at h
    exact h
  · intro f
    funext p
    apply Fin.ext
    have he := (xcrt f).prop p (mem_univ p)
    change (xcrt f : ℕ) % m p = (f p).val % m p at he
    exact he.trans (Nat.mod_eq_of_lt (f p).isLt)

open scoped Asymptotics

theorem centered_poisson_exponent_limit (t : ℝ) :
    Tendsto (fun s : ℝ => (s : ℂ) *
      (Complex.exp (Complex.I * (t / Real.sqrt s : ℝ)) - 1 - Complex.I * (t / Real.sqrt s : ℝ)))
      atTop (𝓝 (- (t : ℂ) ^ 2 / 2)) := by
  let u : ℝ → ℂ := fun s => Complex.I * (t / Real.sqrt s : ℝ)
  have h0 : Tendsto u atTop (𝓝 0) := by
    have hs := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have ht : Tendsto (fun s : ℝ => t / Real.sqrt s) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using hs.const_mul t
    simpa [u] using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_mul Complex.I
  have hE : (fun s : ℝ => Complex.exp (u s) - (1 + u s + u s ^ 2 / 2)) =o[atTop]
      (fun s => u s ^ 2) := by
    change ((fun x : ℂ => Complex.exp x - (1 + x + x ^ 2 / 2)) ∘ u) =o[atTop]
      ((fun x => x ^ 2) ∘ u)
    simpa [sum_range_succ, Nat.factorial] using
      (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto h0
  have hScale : (fun s : ℝ => (s : ℂ) * u s ^ 2) =ᶠ[atTop] (fun _ => -(t : ℂ) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have he : ((t / Real.sqrt s : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 / (s : ℂ) := by
      rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt hs.le]
      push_cast
      rfl
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    simp only [u, mul_pow, Complex.I_sq, he]
    field_simp
  have hscaled0 : Tendsto (fun s : ℝ => (s : ℂ) *
      (Complex.exp (u s) - (1 + u s + u s ^ 2 / 2))) atTop (𝓝 0) := by
    have hh := (Asymptotics.isBigO_refl (fun s : ℝ => (s : ℂ)) atTop).mul_isLittleO hE
    exact hh.tendsto_zero_of_tendsto (tendsto_const_nhds.congr' hScale.symm)
  have hscaled2 : Tendsto (fun s : ℝ => ((s : ℂ) * u s ^ 2) / 2) atTop (𝓝 (-(t : ℂ) ^ 2 / 2)) :=
    (tendsto_const_nhds.congr' hScale.symm).div_const 2
  convert hscaled0.add hscaled2 using 1
  · funext s
    change (s : ℂ) * (Complex.exp (u s) - 1 - u s) = _
    ring
  · simp

theorem divisorCount_pos {n : ℕ} (hn : n ≠ 0) : 0 < divisorCount n :=
  card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩

theorem divisorCount_log_bounds {n : ℕ} (hn : n ≠ 0) :
    (↑(ω n) : ℝ) ≤ Real.logb 2 (divisorCount n) ∧
     Real.logb 2 (divisorCount n) ≤ (↑(Ω n) : ℝ) := by
  have hlow : 2 ^ ω n ≤ divisorCount n := by
    have he : ω n = n.primeFactors.card := by
      simp only [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
    rw [he, divisorCount, Nat.card_divisors hn, ← prod_const]
    apply prod_le_prod'
    intro p hp
    have hnz : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization]
      exact hp)
    omega
  have hhigh : divisorCount n ≤ 2 ^ Ω n := by
    have ht (k : ℕ) : k + 1 ≤ (2 : ℕ) ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    rw [divisorCount, Nat.card_divisors hn, ArithmeticFunction.cardFactors_eq_sum_factorization,
      Finsupp.sum, Nat.support_factorization, ← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun p _ => ht (n.factorization p)
  have hpos : (0 : ℝ) < divisorCount n := by exact_mod_cast divisorCount_pos hn
  constructor
  · have h : (2 : ℝ) ^ ω n ≤ divisorCount n := by exact_mod_cast hlow
    simpa [Real.logb_pow] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 2 ^ ω n) h
  · have h : (divisorCount n : ℝ) ≤ 2 ^ Ω n := by exact_mod_cast hhigh
    simpa [Real.logb_pow] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos h

theorem length_add_eq_sub {α : Type*} {a : ℕ → α} {r : α → α → Prop} {n t : ℕ}
    (hn : (failures a r n).Nonempty) (ht : t < length a r n) :
    length a r (n + t) = length a r n - t := by
  let b := sInf (failures a r n)
  have hfirst : b ∈ failures a r n := csInf_mem hn
  have htb : t ≤ b := by change t < 1 + b at ht; omega
  have he : n + t + (b - t) = n + b := by omega
  have hbase : b - t ∈ failures a r (n + t) := by
    simpa only [failures, Set.mem_ofPred_eq, he] using hfirst
  have hb := csInf_le' hbase
  let c := sInf (failures a r (n + t))
  change c ≤ b - t at hb
  have hc : c ∈ failures a r (n + t) := csInf_mem ⟨_, hbase⟩
  have hct : b - t ≤ c := by
    by_contra! hh
    have hfor := (lt_length_iff hn).mp (show b < length a r n by
      change b < 1 + b
      omega)
    have hr := hfor (t + c) (by omega)
    apply hc
    simpa only [Nat.add_assoc] using hr
  change 1 + c = 1 + b - t
  omega

theorem relates_of_follows {α : Type*} {a : ℕ → α} {r : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) {n k : ℕ} (hk : 0 < k)
    (h : follows a r n k) : r (a n) (a (n + k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k
      simpa using h 0 (by omega)
    · have hl := ih (by omega) (fun j hj => h j (by omega))
      rw [← Nat.add_assoc n k 1]
      exact htrans hl (h k (by omega))

theorem card_cubed_le_weight_sum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {C : ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hinv : ∑ i ∈ s, (w i)⁻¹ ≤ C) :
    (s.card : ℝ) ^ 3 ≤ C ^ 2 * ∑ i ∈ s, w i ^ 2 := by
  have h₁ : (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, (w i)⁻¹ := by
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (f := w) (g := fun i => (w i)⁻¹) (r := fun _ => (1 : ℝ))
      (fun i hi => (hw i hi).le) (fun i hi => inv_nonneg.mpr (hw i hi).le)
      (fun i hi => by simp [(hw i hi).ne'])
  have hs : 0 ≤ ∑ i ∈ s, w i := sum_nonneg fun i hi => (hw i hi).le
  have h₂ : (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, w i) * C :=
    h₁.trans (mul_le_mul_of_nonneg_left hinv hs)
  have h₃ : (∑ i ∈ s, w i) ^ 2 ≤ s.card * ∑ i ∈ s, w i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  by_cases h0 : s.card = 0
  · simp [h0, mul_nonneg (sq_nonneg C) (sum_nonneg (fun _ _ => sq_nonneg _))]
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  apply le_of_mul_le_mul_right _ hpos
  calc
    (s.card : ℝ) ^ 3 * s.card = ((s.card : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, w i) * C) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₂ _
    _ = (∑ i ∈ s, w i) ^ 2 * C ^ 2 := mul_pow ..
    _ ≤ (s.card * ∑ i ∈ s, w i ^ 2) * C ^ 2 := mul_le_mul_of_nonneg_right h₃ (sq_nonneg C)
    _ = (C ^ 2 * ∑ i ∈ s, w i ^ 2) * s.card := by ring

noncomputable def endpoint {α : Type*} (a : ℕ → α) (r : α → α → Prop) (M i : ℕ) : ℕ :=
  min M (i + length a r i)

theorem endpoint_eq_of_between {α : Type*} {a : ℕ → α} {r : α → α → Prop} {M i j : ℕ}
    (h : (failures a r i).Nonempty) (hij : i ≤ j) (hj : j < endpoint a r M i) :
    endpoint a r M j = endpoint a r M i := by
  have hk := lt_of_lt_of_le hj (min_le_right M (i + length a r i))
  have ht : j - i < length a r i := by omega
  have he : i + (j - i) = j := by omega
  have hshift := length_add_eq_sub h ht
  rw [he] at hshift
  unfold endpoint
  congr 1
  omega

theorem sum_sq_truncated_lengths_le {α : Type*} {a : ℕ → α} {r : α → α → Prop}
    (h : ∀ i, (failures a r i).Nonempty)
    (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) (hirefl : ∀ x, ¬ r x x)
    {w : α → ℝ} {C : ℝ} (M : ℕ)
    (hw : ∀ i < M, 0 < w (a i))
    (hC : ∀ s : Finset α, (∑ x ∈ s, (w x)⁻¹) ≤ C) :
    (∑ i ∈ range M, ((endpoint a r M i - i : ℕ) : ℝ) ^ 2) ≤
      C ^ 2 * ∑ i ∈ range M, w (a i) ^ 2 := by
  classical
  let e := endpoint a r M
  let S := range M
  let T := S.image e
  let B := fun j => S.filter (fun i => e i = j)
  have he (i : ℕ) : e i ≤ M := min_le_left _ _
  have hei (i : ℕ) : e i ≤ i + length a r i := min_le_right _ _
  have maps (i : ℕ) (hi : i ∈ S) : e i ∈ T := mem_image_of_mem e hi
  have hstep (j : ℕ) : (∑ i ∈ B j, ((e i - i : ℕ) : ℝ) ^ 2) ≤
      C ^ 2 * ∑ i ∈ B j, w (a i) ^ 2 := by
    have hw' (i : ℕ) (hi : i ∈ B j) : 0 < w (a i) := hw _ (mem_range.mp (mem_filter.mp hi).1)
    have hdiff {i k : ℕ} (hi : i ∈ B j) (hk : k ∈ B j) (hik : i < k) : r (a i) (a k) := by
      have hi' := (mem_filter.mp hi).2
      have hk' := (mem_filter.mp hk).2
      have hkj : k < e k := by
        dsimp [e, endpoint, length]
        have := mem_range.mp (mem_filter.mp hk).1
        omega
      have hklen : k - i < length a r i := by have := hei i; omega
      have hh := relates_of_follows htrans (show 0 < k - i by omega) ((lt_length_iff (h i)).mp hklen)
      rwa [show i + (k - i) = k by omega] at hh
    have hinj : Set.InjOn a (B j : Set ℕ) := by
      intro i hi k hk hEq
      rcases lt_trichotomy i k with hik | rfl | hki
      · exact (hirefl _ (hEq ▸ hdiff hi hk hik)).elim
      · rfl
      · exact (hirefl _ (hEq ▸ hdiff hk hi hki)).elim
    have hsum : (∑ i ∈ B j, (w (a i))⁻¹) ≤ C := by
      rw [← sum_image (f := fun x => (w x)⁻¹) hinj]
      exact hC _
    have hbd (i : ℕ) (hi : i ∈ B j) : e i - i ≤ (B j).card := by
      let emb : ℕ ↪ ℕ := ⟨fun t => i + t, fun _ _ ht => Nat.add_left_cancel ht⟩
      have hsub : (range (e i - i)).map emb ⊆ B j := by
        intro k hk
        obtain ⟨t, ht, rfl⟩ := mem_map.mp hk
        change i + t ∈ B j
        have hlt : i + t < e i := by have := mem_range.mp ht; omega
        exact mem_filter.mpr ⟨mem_range.mpr (hlt.trans_le (he i)),
          (endpoint_eq_of_between (h i) (by omega) hlt).trans (mem_filter.mp hi).2⟩
      simpa only [card_map, card_range] using card_le_card hsub
    calc
      (∑ i ∈ B j, ((e i - i : ℕ) : ℝ) ^ 2) ≤ ∑ _ ∈ B j, ((B j).card : ℝ) ^ 2 :=
        sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbd i hi) _
      _ = ((B j).card : ℝ) ^ 3 := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ C ^ 2 * ∑ i ∈ B j, w (a i) ^ 2 := card_cubed_le_weight_sum _ hw' hsum
  change (∑ i ∈ S, ((e i - i : ℕ) : ℝ) ^ 2) ≤ C ^ 2 * ∑ i ∈ S, w (a i) ^ 2
  calc
    (∑ i ∈ S, ((e i - i : ℕ) : ℝ) ^ 2) = ∑ j ∈ T, ∑ i ∈ B j, ((e i - i : ℕ) : ℝ) ^ 2 :=
      (sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ j ∈ T, C ^ 2 * ∑ i ∈ B j, w (a i) ^ 2 := sum_le_sum fun j _ => hstep j
    _ = C ^ 2 * ∑ i ∈ S, w (a i) ^ 2 := by
      rw [← mul_sum]
      congr 1
      exact sum_fiberwise_of_maps_to maps _

noncomputable def blockMean (f : ℕ → ℝ) (n h : ℕ) : ℝ := intervalMean h (fun i => f (n + i))

theorem blockMean_le_const {f : ℕ → ℝ} {n h : ℕ} {c : ℝ} (hh : 0 < h)
    (hc : ∀ i < h, f (n + i) ≤ c) : blockMean f n h ≤ c := by
  have hs : (0 : ℝ) < h := by exact_mod_cast hh
  unfold blockMean intervalMean
  apply (div_le_iff₀ hs).mpr
  calc
    _ ≤ ∑ _ ∈ range h, c := sum_le_sum fun i hi => hc i (mem_range.mp hi)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem const_le_blockMean {f : ℕ → ℝ} {n h : ℕ} {c : ℝ} (hh : 0 < h)
    (hc : ∀ i < h, c ≤ f (n + i)) : c ≤ blockMean f n h := by
  have hs : (0 : ℝ) < h := by exact_mod_cast hh
  unfold blockMean intervalMean
  apply (le_div_iff₀ hs).mpr
  calc
    _ = ∑ _ ∈ range h, c := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun i hi => hc i (mem_range.mp hi)

theorem middle_sq_blockMean_le {f : ℕ → ℝ} {n h : ℕ} {c b : ℝ} (hh : 0 < h)
    (hmon : MonotoneOn f (Set.Ico n (n + 3 * h)))
    (hl : c - b ≤ blockMean f n h) (hr : blockMean f (n + 2 * h) h ≤ c + b) :
    blockMean (fun i => (f i - c) ^ 2) (n + h) h ≤ b ^ 2 := by
  apply blockMean_le_const hh
  intro i hi
  have hmem : n + h + i ∈ Set.Ico n (n + 3 * h) := by simp only [Set.mem_Ico]; omega
  have hlo : c - b ≤ f (n + h + i) := hl.trans (blockMean_le_const hh (fun j hj =>
    hmon (by simp only [Set.mem_Ico]; omega) hmem (by omega)))
  have hup : f (n + h + i) ≤ c + b := (const_le_blockMean hh (fun j hj =>
    hmon hmem (by simp only [Set.mem_Ico]; omega) (by omega))).trans hr
  calc
    (f (n + h + i) - c) ^ 2 = |f (n + h + i) - c| ^ 2 := (sq_abs _).symm
    _ ≤ b ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) _

theorem sum_nonneg_multiplicative_le {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hfm : ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hloc : ∀ {p}, p.Prime → Summable (fun a : ℕ => f (p ^ a)))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ {p}, p.Prime → (∑' a : ℕ, f (p ^ a)) ≤ 1 + K / (p : ℝ) ^ 2)
    (N : ℕ) : (∑ n ∈ Ioc 0 N, f n) ≤ Real.exp (∑' p : ℕ, K / (p : ℝ) ^ 2) := by
  classical
  let S := Ioc 0 N
  let T := Nat.smoothNumbers (N + 1)
  let e : S ↪ T := ⟨fun n => ⟨n, Nat.mem_smoothNumbers_of_lt (mem_Ioc.mp n.prop).1 (by
    have := (mem_Ioc.mp n.prop).2
    change n.val < N + 1
    omega)⟩, fun _ _ h => Subtype.ext (congrArg (fun x : T => x.val) h)⟩
  have he : (∑ n ∈ S, f n) = ∑ n ∈ S.attach.map e, f n.val := by
    rw [sum_map]
    exact (sum_attach S f).symm
  obtain ⟨_, hsum⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf1 hfm (fun {p} hp => by simpa [Real.norm_eq_abs, abs_of_nonneg, hf0] using hloc hp) (N + 1)
  have hs : Summable (fun p : ℕ => K / (p : ℝ) ^ 2) := by
    simpa only [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left K
  calc
    _ = ∑ n ∈ S.attach.map e, f n.val := he
    _ ≤ ∑' n : T, f n.val := hsum.summable.sum_le_tsum _ (fun n _ => hf0 _)
    _ = ∏ p ∈ (N + 1).primesBelow, ∑' a : ℕ, f (p ^ a) := hsum.tsum_eq
    _ ≤ ∏ p ∈ (N + 1).primesBelow, (1 + K / (p : ℝ) ^ 2) := by
      exact prod_le_prod (fun p _ => tsum_nonneg (fun _ => hf0 _))
        fun p hp => hb (Nat.prime_of_mem_primesBelow hp)
    _ ≤ Real.exp (∑ p ∈ (N + 1).primesBelow, K / (p : ℝ) ^ 2) :=
      Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)
    _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun _ _ => by positivity))

noncomputable def divisorWeight (m : ℕ) : ℝ :=
  ((m.factorization 2 : ℝ) + 1) ^ 2 * (((ordCompl[2] m : ℕ) : ℝ) + 1) ^ 2

noncomputable def weightBound : ℝ := (∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹) ^ 2

theorem divisorWeight_pos (m : ℕ) : 0 < divisorWeight m := by
  unfold divisorWeight
  positivity

theorem sum_inv_divisorWeight_le (S : Finset ℕ) :
    ∑ m ∈ S, (divisorWeight m)⁻¹ ≤ weightBound := by
  let u := fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹
  have hu0 (k : ℕ) : 0 ≤ u k := by dsimp [u]; positivity
  have hu : Summable u := by
    simpa [u, Function.comp_def] using
      (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).comp_injective Nat.succ_injective
  let f : ℕ → ℕ × ℕ := fun m => (m.factorization 2, ordCompl[2] m)
  have recovers (m : ℕ) : (2 : ℕ) ^ (f m).1 * (f m).2 = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hf : Function.Injective f := by
    intro a b h
    rw [← recovers a, ← recovers b, h]
  let A := S.image (Prod.fst ∘ f)
  let B := S.image (Prod.snd ∘ f)
  have hsub : S.image f ⊆ A ×ˢ B := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_image_of_mem _ hk, mem_image_of_mem _ hk⟩
  calc
    _ = ∑ q ∈ S.image f, u q.1 * u q.2 := by
      rw [sum_image hf.injOn]
      apply sum_congr rfl
      intro m _
      let a : ℝ := ((m.factorization 2 : ℝ) + 1) ^ 2
      let b : ℝ := (((ordCompl[2] m : ℕ) : ℝ) + 1) ^ 2
      change (a * b)⁻¹ = a⁻¹ * b⁻¹
      rw [mul_inv_rev, mul_comm b⁻¹]
    _ ≤ ∑ q ∈ A ×ˢ B, u q.1 * u q.2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg (hu0 q.1) (hu0 q.2)
    _ = (∑ a ∈ A, u a) * ∑ b ∈ B, u b := by simp [sum_product, sum_mul_sum]
    _ ≤ weightBound := by
      rw [weightBound, sq]
      exact mul_le_mul (hu.sum_le_tsum _ (fun k _ => hu0 k)) (hu.sum_le_tsum _ (fun k _ => hu0 k))
        (sum_nonneg fun k _ => hu0 k) (tsum_nonneg hu0)

theorem sum_sq_divisorRun_le {r : ℕ → ℕ → Prop} (N : ℕ)
    (hne : ∀ i, (failures divisorCount r i).Nonempty)
    (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) (hirefl : ∀ x, ¬r x x)
    (hlen : ∀ n, length divisorCount r n ≤ n + 3) :
    (∑ i ∈ range N, (length divisorCount r (i + 1) : ℝ) ^ 2) ≤
      weightBound ^ 2 * ∑ i ∈ range (2 * N + 3), divisorWeight (divisorCount i) ^ 2 := by
  let M := 2 * N + 3
  let emb : ℕ ↪ ℕ := ⟨fun i => i + 1, fun _ _ h => Nat.add_right_cancel h⟩
  let f := fun i => ((endpoint divisorCount r M i - i : ℕ) : ℝ) ^ 2
  have hmem : (range N).map emb ⊆ range M := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    have := mem_range.mp hj
    apply mem_range.mpr
    change j + 1 < 2 * N + 3
    omega
  have he (i : ℕ) (hi : i < N) : (endpoint divisorCount r M (i + 1) - (i + 1) : ℕ) =
      length divisorCount r (i + 1) := by
    have h : i + 1 + length divisorCount r (i + 1) ≤ M := by
      have := hlen (i + 1)
      dsimp [M]
      omega
    simp [endpoint, min_eq_right h]
  calc
    _ = ∑ i ∈ (range N).map emb, f i := by
      rw [sum_map]
      apply sum_congr rfl
      intro i hi
      change (length divisorCount r (i + 1) : ℝ) ^ 2 =
        ((endpoint divisorCount r M (i + 1) - (i + 1) : ℕ) : ℝ) ^ 2
      rw [he _ (mem_range.mp hi)]
    _ ≤ ∑ i ∈ range M, f i := sum_le_sum_of_subset_of_nonneg hmem fun _ _ _ => sq_nonneg _
    _ ≤ _ := sum_sq_truncated_lengths_le hne htrans hirefl M (fun i _ => divisorWeight_pos _) sum_inv_divisorWeight_le

theorem norm_prod_sub_prod_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hb : ∀ i ∈ S, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ S, a i) - ∏ i ∈ S, b i‖ ≤ ∑ i ∈ S, ‖a i - b i‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [prod_insert hx, prod_insert hx, sum_insert hx]
    have hh := ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hb i (mem_insert_of_mem hi))
    have hA : ‖∏ i ∈ S, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) fun i hi => ha i (mem_insert_of_mem hi)
    let A := ∏ i ∈ S, a i
    let B := ∏ i ∈ S, b i
    have hAA : ‖A‖ ≤ 1 := hA
    change ‖a x * A - b x * B‖ ≤ ‖a x - b x‖ + ∑ i ∈ S, ‖a i - b i‖
    calc
      _ = ‖(a x - b x) * A + b x * (A - B)‖ := by congr 1; ring
      _ ≤ ‖(a x - b x) * A‖ + ‖b x * (A - B)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hAA (norm_nonneg (a x - b x)))
          ((by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb x (mem_insert_self _ _)) (norm_nonneg (A - B)) :
            ‖b x‖ * ‖A - B‖ ≤ ‖A - B‖).trans hh)

theorem norm_prod_one_add_sub_exp_sum_le {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (h1 : ∀ i ∈ S, ‖1 + a i‖ ≤ 1) (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ‖(∏ i ∈ S, (1 + a i)) - Complex.exp (∑ i ∈ S, a i)‖ ≤ ∑ i ∈ S, ‖a i‖ ^ 2 := by
  rw [Complex.exp_sum]
  have hB (i : ι) (hi : i ∈ S) : ‖Complex.exp (a i)‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
    have h := Complex.re_le_norm (1 + a i)
    rw [Complex.add_re, Complex.one_re] at h
    linarith [h1 i hi]
  apply (norm_prod_sub_prod_le S (fun i => 1 + a i) (fun i => Complex.exp (a i)) h1 hB).trans
  apply sum_le_sum
  intro i hi
  calc
    _ = ‖Complex.exp (a i) - 1 - a i‖ := by rw [norm_sub_rev, sub_sub]
    _ ≤ _ := Complex.norm_exp_sub_one_sub_id_le (ha i hi)

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def mobiusDifference (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

theorem sum_mobiusDifference_divisors (f : ArithmeticFunction ℝ) (n : ℕ) :
    ∑ d ∈ n.divisors, mobiusDifference f d = f n := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, mobiusDifference, mul_assoc,
    ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]

theorem mobiusDifference_prime_pow_succ (f : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mobiusDifference f (p ^ (k + 1)) = f (p ^ (k + 1)) - f (p ^ k) := by
  have h (a : ℕ) : ∑ j ∈ range (a + 1), mobiusDifference f (p ^ j) = f (p ^ a) := by
    rw [← Nat.sum_divisors_prime_pow hp, sum_mobiusDifference_divisors]
  have h' := h (k + 1)
  rw [sum_range_succ, h k] at h'
  linarith

theorem mobiusDifference_nonneg {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ, f (p ^ k) ≤ f (p ^ (k + 1))) (n : ℕ) :
    0 ≤ mobiusDifference f n := by
  have hm : (mobiusDifference f).IsMultiplicative :=
    hf.mul ArithmeticFunction.isMultiplicative_moebius.intCast
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => rw [hm.map_one]; norm_num
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [mobiusDifference_prime_pow_succ _ hp]
    exact sub_nonneg.mpr (h _ hp _)
  | coprime a b _ _ hab ha hb =>
    rw [hm.map_mul_of_coprime hab]
    exact mul_nonneg ha hb

theorem sum_multiplicative_mean_le {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative)
    (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ, f (p ^ k) ≤ f (p ^ (k + 1)))
    (hloc : ∀ p : ℕ, p.Prime → Summable (fun a : ℕ => mobiusDifference f (p ^ a) / (p : ℝ) ^ a))
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ p : ℕ, p.Prime → (∑' a : ℕ, mobiusDifference f (p ^ a) / (p : ℝ) ^ a) ≤
      1 + K / (p : ℝ) ^ 2) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, f n) ≤ (N : ℝ) * Real.exp (∑' p : ℕ, K / (p : ℝ) ^ 2) := by
  let g := mobiusDifference f
  have hnn : ∀ n, 0 ≤ g n := mobiusDifference_nonneg hf h
  have hm : g.IsMultiplicative := hf.mul ArithmeticFunction.isMultiplicative_moebius.intCast
  let w : ℕ → ℝ := fun n => g n / n
  have hw1 : w 1 = 1 := by simp [w, hm.map_one]
  have hwm {m n : ℕ} (hc : Nat.Coprime m n) : w (m * n) = w m * w n := by
    simp only [w, hm.map_mul_of_coprime hc, Nat.cast_mul, mul_div_mul_comm]
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, g d := by simp [g, sum_mobiusDifference_divisors]
    _ ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, w d := sum_divisor_sums_le _ hnn
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_nonneg_multiplicative_le (fun n => div_nonneg (hnn n) (by positivity)) hw1 hwm
        (fun {_} hp => by simpa [w, g] using hloc _ hp) hK
        (fun {_} hp => by simpa [w, g] using hb _ hp) _

theorem cardDistinctFactors_le_cardFactors (n : ℕ) : ω n ≤ Ω n := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply]
  exact (List.dedup_sublist _).length_le

noncomputable def extraFactorWeight (t : ℝ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else t ^ (Ω n - ω n)
  map_zero' := by simp

theorem extraFactorWeight_multiplicative (t : ℝ) : (extraFactorWeight t).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [extraFactorWeight], ?_⟩
  intro a b ha hb hc
  simp only [extraFactorWeight, ArithmeticFunction.coe_mk, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  rw [ArithmeticFunction.cardFactors_mul ha hb, ArithmeticFunction.cardDistinctFactors_mul hc,
    show Ω a + Ω b - (ω a + ω b) = (Ω a - ω a) + (Ω b - ω b) by
      have := cardDistinctFactors_le_cardFactors a
      have := cardDistinctFactors_le_cardFactors b
      omega, pow_add]

theorem extraFactorWeight_prime_pow (t : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    extraFactorWeight t (p ^ a) = t ^ (a - 1) := by
  cases a with
  | zero => exact (extraFactorWeight_multiplicative t).map_one
  | succ a =>
    simp [extraFactorWeight, hp.ne_zero, ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp,
      ArithmeticFunction.cardFactors_apply_prime_pow hp]

theorem sum_extraFactorWeight_le (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (3 / 2 : ℝ) ^ (Ω n - ω n)) ≤
      (N : ℝ) * Real.exp (∑' p : ℕ, 2 / (p : ℝ) ^ 2) := by
  let t : ℝ := 3 / 2
  let f := extraFactorWeight t
  have hmul := extraFactorWeight_multiplicative t
  have hmon (p : ℕ) (hp : p.Prime) (k : ℕ) : f (p ^ k) ≤ f (p ^ (k + 1)) := by
    simp only [f, extraFactorWeight_prime_pow _ hp]
    exact pow_le_pow_right₀ (by norm_num [t]) (by omega)
  have hs (p : ℕ) (hp : p.Prime) :
      Summable (fun a : ℕ => mobiusDifference f (p ^ a) / (p : ℝ) ^ a) ∧
      (∑' a : ℕ, mobiusDifference f (p ^ a) / (p : ℝ) ^ a) ≤ 1 + 2 / (p : ℝ) ^ 2 := by
    let w := fun a : ℕ => mobiusDifference f (p ^ a) / (p : ℝ) ^ a
    let z : ℝ := t / p
    let c : ℝ := (t - 1) / (p : ℝ) ^ 2
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpp : (0 : ℝ) < p := by linarith
    have hz0 : 0 ≤ z := by dsimp [z, t]; positivity
    have hz1 : z ≤ 3 / 4 := (div_le_iff₀ hpp).mpr (by dsimp [t]; linarith)
    have hzz : z < 1 := by linarith
    have hw0 : w 0 = 1 := by simp [w, mobiusDifference, show f 1 = 1 from hmul.map_one]
    have hw1 : w 1 = 0 := by
      change mobiusDifference f (p ^ (0 + 1)) / (p : ℝ) ^ 1 = 0
      have hw : f (p ^ (0 + 1)) = 1 := (extraFactorWeight_prime_pow t hp 1).trans (pow_zero t)
      rw [mobiusDifference_prime_pow_succ _ hp, hw, pow_zero, hmul.map_one]
      simp
    have htail (a : ℕ) : w (a + 2) = c * z ^ a := by
      simp only [w, show a + 2 = a + 1 + 1 by omega, mobiusDifference_prime_pow_succ _ hp,
        f, extraFactorWeight_prime_pow _ hp]
      have he₁ : a + 1 + 1 - 1 = a + 1 := by omega
      have he₂ : a + 1 - 1 = a := by omega
      rw [he₁, he₂]
      change (t ^ (a + 1) - t ^ a) / (p : ℝ) ^ (a + 2) =
        (t - 1) / (p : ℝ) ^ 2 * (t / (p : ℝ)) ^ a
      have had : (t / (p : ℝ)) ^ a = t ^ a / (p : ℝ) ^ a := div_pow ..
      rw [pow_succ t a, pow_add (p : ℝ) a 2, had]
      ring
    have hws : Summable w := by
      apply (summable_nat_add_iff 2).mp
      simpa only [htail] using (summable_geometric_of_lt_one hz0 hzz).mul_left c
    constructor
    · exact hws
    · change ∑' a, w a ≤ _
      rw [← hws.sum_add_tsum_nat_add 2]
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, hw0, hw1, add_zero, htail,
        tsum_mul_left, tsum_geometric_of_lt_one hz0 hzz]
      apply add_le_add_right
      have hc : c = (1 / 2) / (p : ℝ) ^ 2 := by dsimp [c, t]; ring
      have hInv : (1 - z)⁻¹ ≤ 4 := by
        rw [← one_div]
        apply (div_le_iff₀ (by linarith : 0 < 1 - z)).mpr
        linarith
      rw [hc]
      calc
        _ ≤ ((1 / 2) / (p : ℝ) ^ 2) * 4 := mul_le_mul_of_nonneg_left hInv (by positivity)
        _ = 2 / (p : ℝ) ^ 2 := by ring
  calc
    _ = ∑ n ∈ Ioc 0 N, f n := sum_congr rfl fun n hn => by
      simp [f, t, extraFactorWeight, (mem_Ioc.mp hn).1.ne']
    _ ≤ _ := sum_multiplicative_mean_le hmul hmon (fun p hp => (hs p hp).1) (by norm_num)
      (fun p hp => (hs p hp).2) N

theorem sum_logDivisorCorrection_pow_le (d N : ℕ) :
    let t := Real.log (3 / 2 : ℝ)
    (∑ n ∈ Ioc 0 N, (Real.logb 2 (divisorCount n) - (ω n : ℝ)) ^ d) ≤
      (N : ℝ) * ((d.factorial : ℝ) / t ^ d * Real.exp (∑' p : ℕ, 2 / (p : ℝ) ^ 2)) := by
  intro t
  have ht : 0 < t := Real.log_pos (by norm_num)
  let C : ℝ := (d.factorial : ℝ) / t ^ d
  have hC : 0 ≤ C := by positivity
  have hb (n : ℕ) (hn : n ∈ Ioc 0 N) :
      (Real.logb 2 (divisorCount n) - (ω n : ℝ)) ^ d ≤ C * (3 / 2 : ℝ) ^ (Ω n - ω n) := by
    let a := Real.logb 2 (divisorCount n) - (ω n : ℝ)
    let b : ℝ := (Ω n - ω n : ℕ)
    have bounds := divisorCount_log_bounds (mem_Ioc.mp hn).1.ne'
    have ha0 : 0 ≤ a := sub_nonneg.mpr bounds.1
    have hble : a ≤ b := by
      dsimp [a, b]
      rw [Nat.cast_sub (cardDistinctFactors_le_cardFactors n)]
      linarith [bounds.2]
    have hpow : (b * t) ^ d / (d.factorial : ℝ) ≤ Real.exp (b * t) :=
      Real.pow_div_factorial_le_exp (b * t) (by positivity) d
    have he : Real.exp (b * t) = (3 / 2 : ℝ) ^ (Ω n - ω n) := by
      dsimp only [b, t]
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    calc
      _ = a ^ d := rfl
      _ ≤ b ^ d := pow_le_pow_left₀ ha0 hble d
      _ = C * ((b * t) ^ d / (d.factorial : ℝ)) := by
        dsimp only [C]
        rw [mul_pow]
        have hf : (d.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      _ ≤ _ := he ▸ mul_le_mul_of_nonneg_left hpow hC
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, C * (3 / 2 : ℝ) ^ (Ω n - ω n) := sum_le_sum hb
    _ = C * ∑ n ∈ Ioc 0 N, (3 / 2 : ℝ) ^ (Ω n - ω n) := (mul_sum ..).symm
    _ ≤ C * ((N : ℝ) * Real.exp (∑' p : ℕ, 2 / (p : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (sum_extraFactorWeight_le N) hC
    _ = _ := by ring

theorem shift_eq_of_dvd_add {n p j k : ℕ} (hj : j < p) (hk : k < p)
    (hdj : p ∣ n + j) (hdk : p ∣ n + k) : j = k := by
  have h₁ := Nat.modEq_zero_iff_dvd.mpr hdj
  have h₂ := Nat.modEq_zero_iff_dvd.mpr hdk
  have h := Nat.ModEq.add_left_cancel' n (h₁.trans h₂.symm)
  change j % p = k % p at h
  rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at h

theorem sum_exp_one_residue {ι : Type*} [Fintype ι] (p : ℕ) (hp : 0 < p)
    (j : ι → ℕ) (q : ι → ℂ) (hj : ∀ i, j i < p) (hinj : Function.Injective j) :
    (∑ x : Fin p, Complex.exp (∑ i, if p ∣ x.val + j i then q i else 0)) =
      (p : ℂ) + ∑ i, (Complex.exp (q i) - 1) := by
  classical
  let hit := fun (x : Fin p) i => p ∣ x.val + j i
  have he (x : Fin p) : Complex.exp (∑ i, if hit x i then q i else 0) =
      1 + ∑ i, if hit x i then Complex.exp (q i) - 1 else 0 := by
    by_cases h : ∃ i, hit x i
    · obtain ⟨i, hi⟩ := h
      have hne (k : ι) (hk : k ≠ i) : ¬hit x k := fun hh =>
        hk (hinj (shift_eq_of_dvd_add (hj k) (hj i) hh hi))
      have hs (v : ι → ℂ) : (∑ k, if hit x k then v k else 0) = v i := by
        calc
          _ = if hit x i then v i else 0 := sum_eq_single i (fun k _ hk => if_neg (hne k hk)) (by simp)
          _ = _ := if_pos hi
      rw [hs, hs]
      ring
    · have hn (i : ι) := not_exists.mp h i
      simp [hn]
  change (∑ x : Fin p, Complex.exp (∑ i, if hit x i then q i else 0)) = _
  simp_rw [he, sum_add_distrib]
  congr 1
  · simp
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    let b : Fin p := ⟨(p - j i) % p, Nat.mod_lt _ hp⟩
    have h (x : Fin p) : hit x i ↔ x = b := by
      change (p ∣ x.val + j i) ↔ _
      rw [dvd_add_iff_modEq_sub (hj i).le, Fin.ext_iff]
      change x.val % p = (p - j i) % p ↔ x.val = (p - j i) % p
      rw [Nat.mod_eq_of_lt x.isLt]
    simp [h]

theorem sum_exp_residueProduct {ι : Type*} [Fintype ι] (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (j : ι → ℕ) (q : ι → ℂ)
    (hj : ∀ i p, p ∈ P → j i < p) (hinj : Function.Injective j) :
    (∑ x : Fin (∏ p ∈ P, p), Complex.exp (∑ p ∈ P, ∑ i, if p ∣ x.val + j i then q i else 0)) =
      ∏ p ∈ P, ((p : ℂ) + ∑ i, (Complex.exp (q i) - 1)) := by
  classical
  let e := residueProductEquiv P hp
  let F := fun (p : P) (a : Fin p.val) => Complex.exp (∑ i, if p.val ∣ a.val + j i then q i else 0)
  have hr (x : Fin (∏ p ∈ P, p)) (p : P) : (e x p).val = x.val % p.val := rfl
  calc
    _ = ∑ x : ((p : P) → Fin p.val), ∏ p : P, F p (x p) := by
      apply Fintype.sum_equiv e
      intro x
      rw [Complex.exp_sum, ← prod_coe_sort]
      apply prod_congr rfl
      intro p _
      dsimp [F]
      rw [hr]
      have hD (i : ι) : p.val ∣ x.val + j i ↔ p.val ∣ x.val % p.val + j i := by
        have hm : x.val ≡ x.val % p.val [MOD p.val] := (Nat.mod_mod _ _).symm
        have h := hm.add (Nat.ModEq.refl (j i))
        exact ⟨fun hl => Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hl)),
          fun hr => Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr hr))⟩
      simp [hD]
    _ = ∏ p : P, ∑ a : Fin p.val, F p a := (Fintype.prod_sum F).symm
    _ = ∏ p : P, ((p.val : ℂ) + ∑ i, (Complex.exp (q i) - 1)) := by
      apply prod_congr rfl
      intro p _
      exact sum_exp_one_residue p.val (hp _ p.prop).pos j q (fun i => hj i _ p.prop) hinj
    _ = _ := prod_coe_sort P (fun p : ℕ => (p : ℂ) + ∑ i, (Complex.exp (q i) - 1))

noncomputable def primePowerWeight (G : ℕ → ℝ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else ∏ p ∈ n.primeFactors, G (n.factorization p)
  map_zero' := by simp

theorem primePowerWeight_multiplicative (G : ℕ → ℝ) : (primePowerWeight G).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [primePowerWeight], ?_⟩
  intro a b ha hb hc
  have hd := hc.disjoint_primeFactors
  have hzero (n p : ℕ) (hp : p ∉ n.primeFactors) : n.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
  simp only [primePowerWeight, ArithmeticFunction.coe_mk, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  rw [Nat.primeFactors_mul ha hb, prod_union hd]
  congr 1
  · apply prod_congr rfl
    intro p hp
    simp [Nat.factorization_mul ha hb, hzero b p (fun h => disjoint_left.mp hd hp h)]
  · apply prod_congr rfl
    intro p hp
    simp [Nat.factorization_mul ha hb, hzero a p (fun h => disjoint_left.mp hd h hp)]

theorem primePowerWeight_apply_pow (G : ℕ → ℝ) (hG : G 0 = 1) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    primePowerWeight G (p ^ a) = G a := by
  by_cases ha : a = 0
  · subst a
    rw [pow_zero, (primePowerWeight_multiplicative _).map_one, hG]
  · have he : (p ^ a).primeFactors = {p} := (Nat.primeFactors_pow p ha).trans hp.primeFactors
    simp [primePowerWeight, hp.ne_zero, he, hp.factorization_pow]

noncomputable def oddPartMajorant (d : ℕ) : ArithmeticFunction ℝ :=
  primePowerWeight (fun a => if a ≤ 1 then 1 else ((a : ℝ) + 1) ^ d)

theorem oddPartMajorant_local (d : ℕ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    oddPartMajorant d (p ^ a) = if a ≤ 1 then 1 else ((a : ℝ) + 1) ^ d :=
  primePowerWeight_apply_pow _ (by simp) hp a

theorem oddPart_le_majorant {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    (((ordCompl[2] (divisorCount n) : ℕ) : ℝ)) ^ d ≤ oddPartMajorant d n := by
  classical
  have hp (S : Finset ℕ) (f : ℕ → ℕ) :
      ordCompl[2] (∏ p ∈ S, f p) = ∏ p ∈ S, ordCompl[2] (f p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [prod_insert hi, Nat.ordCompl_mul, prod_insert hi, ih]
  rw [divisorCount, Nat.card_divisors hn, hp, Nat.cast_prod, ← prod_pow]
  simp only [oddPartMajorant, primePowerWeight, ArithmeticFunction.coe_mk, if_neg hn]
  apply prod_le_prod (fun i _ => by positivity)
  intro p hmem
  let a := n.factorization p
  change (((ordCompl[2] (a + 1) : ℕ) : ℝ)) ^ d ≤ if a ≤ 1 then 1 else ((a : ℝ) + 1) ^ d
  by_cases ha : a ≤ 1
  · rw [if_pos ha]
    have ha0 : 0 < a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      simpa only [Nat.support_factorization] using hmem))
    have ha1 : a = 1 := by omega
    have he : (ordCompl[2] (1 + 1) : ℕ) = 1 := Nat.ordCompl_self_pow (k := 1) Nat.prime_two
    rw [ha1, he]
    simp
  · rw [if_neg ha]
    apply pow_le_pow_left₀ (by positivity) _ _
    exact_mod_cast Nat.ordCompl_le (a + 1) 2

theorem sum_oddPart_pow_le (d : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ,
      (∑ n ∈ Ioc 0 N, (((ordCompl[2] (divisorCount n) : ℕ) : ℝ)) ^ d) ≤ (N : ℝ) * C := by
  let f := oddPartMajorant d
  have hmul : f.IsMultiplicative := primePowerWeight_multiplicative _
  have hmon (p : ℕ) (hp : p.Prime) (a : ℕ) : f (p ^ a) ≤ f (p ^ (a + 1)) := by
    simp only [f, oddPartMajorant_local _ hp]
    split_ifs with ha hsa
    · rfl
    · exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (a + 1)] : 1 ≤ ((a + 1 : ℕ) : ℝ) + 1)
    · omega
    · exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  let A := fun a : ℕ => ((a : ℝ) + 3) ^ d / (2 : ℝ) ^ a
  have hA : Summable A := by
    have h := summable_pow_mul_geometric_of_norm_lt_one d (r := (2 : ℝ)⁻¹) (by norm_num)
    have hs := (summable_nat_add_iff 3).mpr h
    apply (hs.mul_right (8 : ℝ)).congr
    intro a
    change ((a + 3 : ℕ) : ℝ) ^ d * (2 : ℝ)⁻¹ ^ (a + 3) * 8 = ((a : ℝ) + 3) ^ d / (2 : ℝ) ^ a
    have h8 : (2 : ℝ)⁻¹ ^ 3 * 8 = 1 := by norm_num
    calc
      _ = ((a : ℝ) + 3) ^ d * (2 : ℝ)⁻¹ ^ a * ((2 : ℝ)⁻¹ ^ 3 * 8) := by
        rw [Nat.cast_add, pow_add ((2 : ℝ)⁻¹) a 3]
        push_cast
        ring
      _ = _ := by rw [h8, mul_one, div_eq_mul_inv, inv_pow]
  let K : ℝ := ∑' a : ℕ, A a
  have hK : 0 ≤ K := tsum_nonneg (fun _ => by dsimp [A]; positivity)
  have hloc (p : ℕ) (hp : p.Prime) :
      Summable (fun a : ℕ => mobiusDifference f (p ^ a) / (p : ℝ) ^ a) ∧
      (∑' a : ℕ, mobiusDifference f (p ^ a) / (p : ℝ) ^ a) ≤ 1 + K / (p : ℝ) ^ 2 := by
    let w := fun a : ℕ => mobiusDifference f (p ^ a) / (p : ℝ) ^ a
    have hw0 : w 0 = 1 := by simp [w, mobiusDifference, hmul.map_one]
    have hw1 : w 1 = 0 := by
      change mobiusDifference f (p ^ (0 + 1)) / (p : ℝ) ^ 1 = 0
      rw [mobiusDifference_prime_pow_succ _ hp]
      have hw : f (p ^ (0 + 1)) = 1 := by simpa [f] using oddPartMajorant_local d hp 1
      rw [hw, pow_zero, hmul.map_one, sub_self, zero_div]
    have hwp (a : ℕ) : 0 ≤ w a := div_nonneg (mobiusDifference_nonneg hmul hmon _) (by positivity)
    have hwl (a : ℕ) : w (a + 2) ≤ A a / (p : ℝ) ^ 2 := by
      have fpos : 0 ≤ f (p ^ (a + 1)) := by
        simp only [f, oddPartMajorant_local _ hp]
        split <;> positivity
      have he : f (p ^ (a + 2)) = ((a : ℝ) + 3) ^ d := by
        simp only [f, oddPartMajorant_local _ hp, if_neg (show ¬a + 2 ≤ 1 by omega)]
        push_cast
        ring_nf
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hpp : 0 < (p : ℝ) := by linarith
      change mobiusDifference f (p ^ (a + 1 + 1)) / (p : ℝ) ^ (a + 2) ≤ _
      rw [mobiusDifference_prime_pow_succ _ hp]
      change (f (p ^ (a + 2)) - f (p ^ (a + 1))) / (p : ℝ) ^ (a + 2) ≤ _
      rw [he, pow_add (p : ℝ) a 2]
      calc
        _ ≤ ((a : ℝ) + 3) ^ d / ((p : ℝ) ^ a * (p : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (sub_le_self _ fpos) (by positivity)
        _ ≤ ((a : ℝ) + 3) ^ d / ((2 : ℝ) ^ a * (p : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hpr _) (by positivity)
        _ = _ := by simp only [A, div_div]
    have hSA : Summable (fun a => A a / (p : ℝ) ^ 2) := hA.div_const _
    have hSW : Summable (fun a => w (a + 2)) := hSA.of_nonneg_of_le (fun a => hwp _) hwl
    have hw : Summable w := (summable_nat_add_iff 2).mp hSW
    refine ⟨hw, ?_⟩
    change (∑' a, w a) ≤ _
    rw [← hw.sum_add_tsum_nat_add 2]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, hw0, hw1, add_zero]
    apply add_le_add_right
    exact (hSW.tsum_le_tsum hwl hSA).trans_eq tsum_div_const
  refine ⟨Real.exp (∑' p : ℕ, K / (p : ℝ) ^ 2), fun N => ?_⟩
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, f n := sum_le_sum fun n hn => oddPart_le_majorant (mem_Ioc.mp hn).1.ne' d
    _ ≤ _ := sum_multiplicative_mean_le hmul hmon (fun p hp => (hloc p hp).1) hK
      (fun p hp => (hloc p hp).2) N

open scoped ContDiff in
theorem norm_exp_imag_sub_taylor_le (x : ℝ) (k : ℕ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) -
      ∑ j ∈ range (k + 1), (Complex.I * (x : ℂ)) ^ j / (j.factorial : ℂ)‖ ≤
        |x| ^ (k + 1) / (k.factorial : ℝ) := by
  let c : ℂ := Complex.I * (x : ℂ)
  let g : ℝ → ℂ := fun t => Complex.exp (c * Complex.ofRealCLM t)
  let S := Set.Icc (0 : ℝ) 1
  have hg (m : WithTop ℕ∞) : ContDiff ℝ m g :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hder (m : ℕ) : iteratedDeriv m g = fun t => c ^ m * g t := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have hb := Complex.ofRealCLM.hasDerivAt (x := t)
      have ha : HasDerivAt (fun s : ℝ => c * Complex.ofRealCLM s) c t := by
        simpa using hb.const_mul c
      have hc := (ha.cexp.const_mul (c ^ m)).deriv
      rw [hc]
      simp only [g, pow_succ]
      ring
  have hw (m : ℕ) (y : ℝ) (hy : y ∈ S) : iteratedDerivWithin m g S y = c ^ m * g y := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg m).contDiffAt hy, hder]
  have ht (y : ℝ) (hy : y ∈ S) : ‖iteratedDerivWithin (k + 1) g S y‖ ≤ |x| ^ (k + 1) := by
    rw [hw _ y hy, norm_mul, norm_pow]
    have hn : ‖g y‖ = 1 := by
      change ‖Complex.exp ((Complex.I * (x : ℂ)) * (y : ℂ))‖ = 1
      rw [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
    simp [hn, c]
  have hp : taylorWithinEval g k S 0 1 = ∑ j ∈ range (k + 1), c ^ j / (j.factorial : ℂ) := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro j _
    rw [hw _ _ (by simp [S])]
    simp [g, Complex.real_smul, div_eq_inv_mul]
  have htaylor : ‖g 1 - taylorWithinEval g k S 0 1‖ ≤ |x| ^ (k + 1) * (1 - 0 : ℝ) ^ (k + 1) /
      (k.factorial : ℝ) :=
    taylor_mean_remainder_bound zero_le_one (hg _).contDiffOn (by simp) ht
  rw [hp] at htaylor
  simpa [g, c] using htaylor

end Mo414280

namespace Mo414280

open Finset Filter Topology
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega

noncomputable def reciprocalMass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹

def primesIn (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

def countPrimesIn (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter (· ∣ n)).card

theorem countPrimesIn_cast (P : Finset ℕ) (j n : ℕ) :
    (countPrimesIn P (n + j) : ℝ) = ∑ p ∈ P, dividesIndicator p j n := by
  have h : (∑ _ ∈ P.filter (· ∣ n + j), (1 : ℝ)) = (countPrimesIn P (n + j) : ℝ) := by
    simp [countPrimesIn]
  rw [← h, sum_filter]
  rfl

theorem centeredCount_eq_count_sub (P : Finset ℕ) (j n : ℕ) :
    centeredCount P j n = (countPrimesIn P (n + j) : ℝ) - reciprocalMass P := by
  rw [countPrimesIn_cast, centeredCount, reciprocalMass, ← sum_sub_distrib]
  rfl

theorem primeMass_eq_reciprocalMass (N : ℕ) : primeMass (N + 1) = reciprocalMass (primesIn 0 N) := by
  classical
  rw [primeMass, ← sum_filter, reciprocalMass, primesIn]
  have h : (range (N + 1)).filter Nat.Prime = (Ioc 0 N).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Ioc]
    exact ⟨fun ⟨hp, h⟩ => ⟨⟨h.pos, by omega⟩, h⟩, fun ⟨⟨_, hp⟩, h⟩ => ⟨by omega, h⟩⟩
  simp [h, one_div]

theorem reciprocalMass_primesIn_le {M H : ℕ} (hHM : H ≤ M) :
    reciprocalMass (primesIn 0 M) - reciprocalMass (primesIn H M) = reciprocalMass (primesIn 0 H) := by
  classical
  have hdu : Disjoint (primesIn 0 H) (primesIn H M) := by
    apply disjoint_left.mpr
    simp only [primesIn, mem_filter, mem_Ioc]
    intro p hp hq
    omega
  have hu : primesIn 0 M = primesIn 0 H ∪ primesIn H M := by
    ext p
    simp only [primesIn, mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h, hM⟩, hp⟩
      by_cases hH : p ≤ H
      · exact Or.inl ⟨⟨h, hH⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hM⟩, hp⟩
    · rintro (⟨⟨h, hH⟩, hp⟩ | ⟨⟨hH, hM⟩, hp⟩)
      · exact ⟨⟨h, hH.trans hHM⟩, hp⟩
      · exact ⟨⟨by omega, hM⟩, hp⟩
  rw [reciprocalMass, hu, sum_union hdu]
  simp [reciprocalMass]

theorem reciprocalMass_primes_le_log (H : ℕ) :
    reciprocalMass (primesIn 0 H) ≤ 1 + Real.log H := by
  have h₁ : reciprocalMass (primesIn 0 H) ≤ ∑ p ∈ Ioc 0 H, (p : ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => by positivity)
  refine h₁.trans ?_
  have h₂ : (∑ p ∈ Ioc 0 H, (p : ℝ)⁻¹) = (harmonic H : ℝ) := by
    rw [harmonic]
    push_cast
    apply sum_bij (fun p _ => p - 1)
    · intro p hp
      simp only [mem_Ioc, mem_range] at hp ⊢
      omega
    · intro p hp q hq h
      simp only [mem_Ioc] at hp hq
      omega
    · intro p hp
      exact ⟨p + 1, mem_Ioc.mpr ⟨by omega, by have := mem_range.mp hp; omega⟩, by omega⟩
    · intro p hp
      have h := (mem_Ioc.mp hp).1
      congr 1
      rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, sub_add_cancel]
  rw [h₂]
  exact harmonic_le_one_add_log H

theorem tendsto_nthRoot_nat {d : ℕ} (hd : d ≠ 0) :
    Tendsto (Nat.nthRoot d) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b ^ d)] with N hN
  exact (Nat.le_nthRoot_iff hd).2 hN

theorem upperCutoff_bounds {d N : ℕ} (hd : d ≠ 0) (hN : 5 ≤ N)
    (hy : 2 ≤ Nat.nthRoot d N) :
    2 * N + 3 ≤ (Nat.nthRoot d N) ^ (2 * d + 2) := by
  let y := Nat.nthRoot d N
  have h₁ : N < (y + 1) ^ d := Nat.lt_pow_nthRoot_add_one hd _
  have h₂ : y + 1 ≤ y ^ 2 := by dsimp [y] at *; nlinarith
  have h₃ : N < y ^ (2 * d) := h₁.trans_le (by rw [pow_mul]; exact Nat.pow_le_pow_left h₂ _)
  have h₄ : 4 ≤ y ^ 2 := by
    change 2 ^ 2 ≤ (Nat.nthRoot d N) ^ 2
    exact Nat.pow_le_pow_left hy 2
  calc
    2 * N + 3 ≤ y ^ (2 * d) * 4 := by omega
    _ ≤ y ^ (2 * d) * y ^ 2 := Nat.mul_le_mul_left _ h₄
    _ = _ := (pow_add y _ _).symm

theorem reciprocalMass_nonneg (P : Finset ℕ) : 0 ≤ reciprocalMass P := by
  unfold reciprocalMass
  positivity

theorem reciprocalMass_mono {P Q : Finset ℕ} (h : P ⊆ Q) : reciprocalMass P ≤ reciprocalMass Q :=
  sum_le_sum_of_subset_of_nonneg h fun p _ _ => by positivity

theorem sum_exp_countPrimesIn_le (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ n ∈ Ioc 0 N, Real.exp (t * countPrimesIn P n)) ≤
      N * Real.exp ((Real.exp t - 1) * reciprocalMass P) := by
  classical
  let c := Real.exp t - 1
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have hexp (n : ℕ) : Real.exp (t * countPrimesIn P n) =
      ∑ S ∈ P.powerset, c ^ S.card * (if (∏ p ∈ S, p) ∣ n then 1 else 0) := by
    have hprod (S : Finset ℕ) (hS : S ⊆ P) :
        (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
      constructor
      · exact fun h p hm => (Finset.dvd_prod_of_mem id hm).trans h
      · intro h
        by_cases hn : n = 0
        · simp [hn]
        have hsub : S ⊆ n.primeFactors := fun p hm =>
          (hp p (hS hm)).mem_primeFactors (h p hm) hn
        exact (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd n)
    calc
      _ = ∏ p ∈ P.filter (· ∣ n), Real.exp t := by
        rw [prod_const, ← Real.exp_nat_mul, mul_comm]
        rfl
      _ = ∏ p ∈ P, ((if p ∣ n then c else 0) + 1) := by
        rw [prod_filter]
        apply prod_congr rfl
        intro p hp
        by_cases h : p ∣ n <;> simp [h, c]
      _ = ∑ S ∈ P.powerset, c ^ S.card * (if (∏ p ∈ S, p) ∣ n then 1 else 0) := by
        rw [prod_add]
        apply sum_congr rfl
        intro S hS
        simp only [prod_const_one, mul_one]
        by_cases hd : (∏ p ∈ S, p) ∣ n
        · rw [if_pos hd, mul_one]
          exact prod_eq_pow_card (fun p hm => if_pos ((hprod S (mem_powerset.mp hS)).mp hd p hm))
        · rw [if_neg hd, mul_zero]
          obtain ⟨p, hp', hpn⟩ := by
            simpa only [hprod S (mem_powerset.mp hS), not_forall] using hd
          exact prod_eq_zero hp' (if_neg hpn)
  calc
    _ = ∑ S ∈ P.powerset, c ^ S.card * ((N / (∏ p ∈ S, p) : ℕ) : ℝ) := by
      rw [sum_congr rfl (fun n _ => hexp n), sum_comm]
      apply sum_congr rfl
      intro S hS
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ N * ∏ p ∈ P, (1 + c * (p : ℝ)⁻¹) := by
      rw [show (∏ p ∈ P, (1 + c * (p : ℝ)⁻¹)) =
        ∑ S ∈ P.powerset, c ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) by
        simp only [add_comm (1 : ℝ), prod_add, prod_const_one, mul_one,
          prod_mul_distrib, prod_const, div_eq_mul_inv, ← prod_inv_distrib, Nat.cast_prod], mul_sum]
      exact sum_le_sum fun S _ => (mul_le_mul_of_nonneg_left Nat.cast_div_le (pow_nonneg hc _)).trans_eq (by ring)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change _ ≤ Real.exp (c * reciprocalMass P)
      rw [reciprocalMass, mul_sum]
      exact Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)

theorem sum_countPrimesIn_pow_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N k : ℕ) :
    (∑ n ∈ Ioc 0 N, (countPrimesIn P n : ℝ) ^ k) ≤
      N * ((k.factorial : ℝ) * (1 + reciprocalMass P) ^ k * Real.exp 2) := by
  let s := reciprocalMass P
  let t := (1 + s)⁻¹
  have hs : 0 ≤ s := reciprocalMass_nonneg _
  have h₁ : 0 < 1 + s := by linarith
  have ht : 0 < t := inv_pos.mpr h₁
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let C := (k.factorial : ℝ) * (1 + s) ^ k
  have hC : 0 ≤ C := by positivity
  have hterm (n : ℕ) : (countPrimesIn P n : ℝ) ^ k ≤ C * Real.exp (t * countPrimesIn P n) := by
    have h := Real.pow_div_factorial_le_exp (t * countPrimesIn P n)
      (mul_nonneg ht.le (by positivity)) k
    calc
      _ = C * ((t * countPrimesIn P n) ^ k / (k.factorial : ℝ)) := by
        dsimp [C, t]
        rw [mul_pow, inv_pow]
        have hpos : (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hC
  have ht_s : t * s ≤ 1 := by
    rw [show t * s = s / (1 + s) by simp [t, div_eq_mul_inv, mul_comm]]
    exact (div_le_one h₁).mpr (by linarith)
  have hexp : (Real.exp t - 1) * s ≤ 2 := by
    have hAbs := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg ht.le]; exact ht₁)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le)), abs_of_nonneg ht.le] at hAbs
    nlinarith [mul_le_mul_of_nonneg_right hAbs hs]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, C * Real.exp (t * countPrimesIn P n) := sum_le_sum fun n _ => hterm n
    _ = C * ∑ n ∈ Ioc 0 N, Real.exp (t * countPrimesIn P n) := (mul_sum ..).symm
    _ ≤ C * (N * Real.exp ((Real.exp t - 1) * s)) :=
      mul_le_mul_of_nonneg_left (sum_exp_countPrimesIn_le P hP N ht.le) hC
    _ ≤ C * (N * Real.exp 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)) hC
    _ = _ := by dsimp [C, s]; ring

theorem omega_eq_countPrimesIn {n M : ℕ} (hn : n ≠ 0) (hM : n ≤ M) :
    ω n = countPrimesIn (primesIn 0 M) n := by
  have he : ω n = n.primeFactors.card := by
    simp only [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  rw [he, countPrimesIn]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, primesIn, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨⟨⟨hp.pos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd.1).trans hM⟩, hp⟩, hd.1⟩
  · rintro ⟨⟨_, hp⟩, hd⟩
    exact ⟨hp, hd, hn⟩

theorem sum_omega_pow_le (N k : ℕ) :
    (∑ n ∈ Ioc 0 N, (ω n : ℝ) ^ k) ≤
      N * ((k.factorial : ℝ) * (1 + reciprocalMass (primesIn 0 N)) ^ k * Real.exp 2) := by
  calc
    _ = ∑ n ∈ Ioc 0 N, (countPrimesIn (primesIn 0 N) n : ℝ) ^ k := by
      apply sum_congr rfl
      intro n hn
      rw [omega_eq_countPrimesIn (mem_Ioc.mp hn).1.ne' (mem_Ioc.mp hn).2]
    _ ≤ _ := sum_countPrimesIn_pow_le _ (fun p h => (mem_filter.mp h).2) _ _

theorem sum_range_shift_le {N M j : ℕ} (hj : 0 < j) (hM : N + j ≤ M + 1)
    {f : ℕ → ℝ} (hf : ∀ n ∈ Ioc 0 M, 0 ≤ f n) :
    ∑ n ∈ range N, f (n + j) ≤ ∑ n ∈ Ioc 0 M, f n := by
  let emb : ℕ ↪ ℕ := ⟨fun n => n + j, fun _ _ h => Nat.add_right_cancel h⟩
  have he : (range N).map emb ⊆ Ioc 0 M := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hn
    have hi' := mem_range.mp hi
    exact mem_Ioc.mpr ⟨by change 0 < i + j; omega, by change i + j ≤ M; omega⟩
  calc
    _ = ∑ n ∈ (range N).map emb, f n := by
      rw [sum_map]
      exact sum_congr rfl fun n _ => rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg he fun n hn _ => hf n hn

end Mo414280

namespace Mo414280

open Finset Filter Topology
open scoped BigOperators

theorem intervalMean_eq_expect (N : ℕ) (f : ℕ → ℝ) :
    intervalMean N f = 𝔼 i : Fin N, f i.val := by
  simp [intervalMean, Fintype.expect_eq_sum_div_card, Fin.sum_univ_eq_sum_range]

theorem intervalMean_nonneg {N : ℕ} {f : ℕ → ℝ} (hf : ∀ n < N, 0 ≤ f n) :
    0 ≤ intervalMean N f := by
  unfold intervalMean
  exact div_nonneg (sum_nonneg fun i hi => hf i (mem_range.mp hi)) (by positivity)

theorem intervalMean_mono {N : ℕ} {f g : ℕ → ℝ} (hfg : ∀ n < N, f n ≤ g n) :
    intervalMean N f ≤ intervalMean N g := by
  unfold intervalMean
  exact div_le_div_of_nonneg_right (sum_le_sum fun i hi => hfg i (mem_range.mp hi)) (by positivity)

theorem intervalMean_add (N : ℕ) (f g : ℕ → ℝ) :
    intervalMean N (fun n => f n + g n) = intervalMean N f + intervalMean N g := by
  simp [intervalMean, sum_add_distrib, add_div]

theorem intervalMean_sub (N : ℕ) (f g : ℕ → ℝ) :
    intervalMean N (fun n => f n - g n) = intervalMean N f - intervalMean N g := by
  simp [intervalMean, sum_sub_distrib, sub_div]

theorem intervalMean_const {N : ℕ} (hN : N ≠ 0) (c : ℝ) :
    intervalMean N (fun _ => c) = c := by
  simp [intervalMean, nsmul_eq_mul, mul_comm (N : ℝ) c, Nat.cast_ne_zero.mpr hN]

noncomputable def linearCount {ι : Type*} [Fintype ι] (P : Finset ℕ)
    (j : ι → ℕ) (a : ι → ℝ) (n : ℕ) : ℝ := ∑ i, a i * centeredCount P (j i) n

theorem intervalMean_linearCount_pow_compare {ι : Type*} [Fintype ι]
    (j : ι → ℕ) (a : ι → ℝ) (P : Finset ℕ) (N k : ℕ)
    (hN : 0 < N) (hP : ∀ p ∈ P, p.Prime) (hj : ∀ i p, p ∈ P → j i < p) :
    |intervalMean N (fun n => (linearCount P j a n) ^ k) -
      intervalMean (∏ p ∈ P, p) (fun n => (linearCount P j a n) ^ k)| ≤
      (∑ i, |a i|) ^ k * ((2 * (P.card : ℝ)) ^ k / N) := by
  classical
  let M := ∏ p ∈ P, p
  let f (g : Fin k → ι) (n : ℕ) := ∏ i, centeredCount P (j (g i)) n
  let c (g : Fin k → ι) := ∏ i, a (g i)
  have hpow (g : ι → ℝ) : (∑ i, g i) ^ k = ∑ q : Fin k → ι, ∏ i, g (q i) := by
    simpa using sum_pow' (univ : Finset ι) g k
  have he (n : ℕ) : (linearCount P j a n) ^ k = ∑ g, f g n * c g := by
    rw [linearCount, hpow]
    apply sum_congr rfl
    intro g _
    simp only [f, c, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => mul_comm _ _
  simp_rw [he, intervalMean_sum, intervalMean_mul_const, ← sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ g, |(intervalMean N (f g) - intervalMean M (f g)) * c g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, |c g| * ((2 * (P.card : ℝ)) ^ k / N) := by
      apply sum_le_sum
      intro g _
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (intervalMean_mixed_compare (j ∘ g) P N hN hP (fun i p hp => hj (g i) p hp)) (abs_nonneg _)
    _ = _ := by
      rw [← sum_mul]
      simp only [c, abs_prod, hpow (fun i => |a i|)]

noncomputable def complexMean (N : ℕ) (f : ℕ → ℂ) : ℂ := (∑ n ∈ range N, f n) / N

theorem complexMean_eq_expect (N : ℕ) (f : ℕ → ℂ) :
    complexMean N f = 𝔼 i : Fin N, f i.val := by
  simp [complexMean, Fintype.expect_eq_sum_div_card, Fin.sum_univ_eq_sum_range]

theorem complexMean_mono_norm {N : ℕ} {f : ℕ → ℂ} {g : ℕ → ℝ}
    (h : ∀ n < N, ‖f n‖ ≤ g n) :
    ‖complexMean N f‖ ≤ intervalMean N g := by
  simp only [complexMean, intervalMean, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_sum fun n hn => h n (mem_range.mp hn))) (by positivity)

theorem complexMean_sub (N : ℕ) (f g : ℕ → ℂ) :
    complexMean N (fun n => f n - g n) = complexMean N f - complexMean N g := by
  simp [complexMean, sum_sub_distrib, sub_div]

theorem complexMean_mul_const (N : ℕ) (f : ℕ → ℂ) (c : ℂ) :
    complexMean N (fun n => c * f n) = c * complexMean N f := by
  simp [complexMean, ← mul_sum, mul_div_assoc]

theorem complexMean_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    complexMean N (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, complexMean N (f i) := by
  unfold complexMean
  rw [← sum_div, sum_comm]

theorem ofReal_intervalMean (N : ℕ) (f : ℕ → ℝ) :
    ↑(intervalMean N f) = complexMean N (fun n => (f n : ℂ)) := by
  push_cast [intervalMean, complexMean]
  rfl

theorem complexMean_exp_compare_via_taylor {ι : Type*} [Fintype ι]
    (j : ι → ℕ) (a : ι → ℝ) (P : Finset ℕ) (N m : ℕ) (hm : Even (m + 1))
    (hN : 0 < N) (hP : ∀ p ∈ P, p.Prime) (hj : ∀ i p, p ∈ P → j i < p) :
    let M := ∏ p ∈ P, p
    let X := linearCount P j a
    let f := fun n => Complex.exp (Complex.I * (X n : ℂ))
    ‖complexMean N f - complexMean M f‖ ≤
      (intervalMean N (fun n => X n ^ (m + 1)) + intervalMean M (fun n => X n ^ (m + 1))) /
        (m.factorial : ℝ) +
      ∑ k ∈ range (m + 1), (∑ i, |a i|) ^ k * ((2 * (P.card : ℝ)) ^ k / N) / (k.factorial : ℝ) := by
  intro M X f
  let c (k : ℕ) := Complex.I ^ k / (k.factorial : ℂ)
  let terms (k n : ℕ) := (X n : ℂ) ^ k
  let poly n := ∑ k ∈ range (m + 1), c k * terms k n
  have herr (A : ℕ) :
      ‖complexMean A f - complexMean A poly‖ ≤
      intervalMean A (fun n => X n ^ (m + 1)) / (m.factorial : ℝ) := by
    rw [← complexMean_sub, div_eq_mul_inv, ← intervalMean_mul_const]
    apply complexMean_mono_norm
    intro n _
    have h := norm_exp_imag_sub_taylor_le (X n) m
    have hpow : |X n| ^ (m + 1) = X n ^ (m + 1) := by
      obtain ⟨l, hl⟩ := hm
      rw [hl, ← two_mul, pow_mul, pow_mul, sq_abs]
    have hp : poly n = ∑ k ∈ range (m + 1), (Complex.I * (X n : ℂ)) ^ k / (k.factorial : ℂ) := by
      apply sum_congr rfl
      intro k _
      dsimp [c, terms]
      rw [mul_pow]
      ring
    rw [hpow] at h
    simpa only [f, hp, div_eq_mul_inv] using h
  have hcomp :
      ‖complexMean N poly - complexMean M poly‖ ≤
      ∑ k ∈ range (m + 1), (∑ i, |a i|) ^ k * ((2 * (P.card : ℝ)) ^ k / N) /
        (k.factorial : ℝ) := by
    calc
      _ = ‖∑ k ∈ range (m + 1), c k *
          (complexMean N (terms k) - complexMean M (terms k))‖ := by
        simp only [poly, complexMean_sum, complexMean_mul_const, ← sum_sub_distrib, ← mul_sub]
      _ ≤ ∑ k ∈ range (m + 1), ‖c k * (complexMean N (terms k) - complexMean M (terms k))‖ :=
        norm_sum_le _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro k _
        have hcast (A : ℕ) : complexMean A (terms k) =
            (intervalMean A (fun n => X n ^ k) : ℂ) := by
          rw [ofReal_intervalMean]
          push_cast
          rfl
        simp only [hcast, norm_mul, c, norm_div, norm_pow, Complex.norm_I, one_pow,
          Complex.norm_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [one_div, mul_comm, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          (intervalMean_linearCount_pow_compare j a P N k hN hP hj) (by positivity)
  have h₁ := dist_triangle (complexMean N f) (complexMean N poly) (complexMean M f)
  have h₂ := dist_triangle (complexMean N poly) (complexMean M poly) (complexMean M f)
  simp only [dist_eq_norm] at h₁ h₂
  rw [norm_sub_rev (complexMean M poly) (complexMean M f)] at h₂
  linarith [herr N, herr M, hcomp, add_div (intervalMean N fun n => X n ^ (m + 1))
    (intervalMean M fun n => X n ^ (m + 1)) (m.factorial : ℝ)]

end Mo414280

namespace Mo414280

open Finset Filter Topology
open scoped BigOperators

theorem card_le_of_shifts {ι : Type*} [Fintype ι] {j : ι → ℕ} {p : ℕ}
    (hj : ∀ i, j i < p) (hi : Function.Injective j) : Fintype.card ι ≤ p := by
  simpa using Fintype.card_le_of_injective (fun i => (⟨j i, hj i⟩ : Fin p))
    (fun _ _ h => hi (congrArg Fin.val h))

theorem complexMean_exp_centeredCount {ι : Type*} [Fintype ι]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (j : ι → ℕ) (q : ι → ℂ)
    (hj : ∀ i p, p ∈ P → j i < p) (hi : Function.Injective j) :
    complexMean (∏ p ∈ P, p) (fun n => Complex.exp (∑ i, q i * (centeredCount P (j i) n : ℂ))) =
      Complex.exp (-(reciprocalMass P : ℂ) * ∑ i, q i) *
        ∏ p ∈ P, (1 + (∑ i, (Complex.exp (q i) - 1)) / p) := by
  classical
  let W : ℂ := ∑ i, (Complex.exp (q i) - 1)
  let Z : ℂ := -(reciprocalMass P : ℂ) * ∑ i, q i
  let Y (n : ℕ) : ℂ := ∑ p ∈ P, ∑ i, if p ∣ n + j i then q i else 0
  have he (n : ℕ) : (∑ i, q i * (centeredCount P (j i) n : ℂ)) = Z + Y n := by
    simp only [centeredCount_eq_count_sub, countPrimesIn_cast, Complex.ofReal_sub,
      Complex.ofReal_sum, mul_sub, sum_sub_distrib, ← sum_mul, Y, Z, neg_mul,
      neg_add_eq_sub]
    congr 1
    · simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro i _
      by_cases hd : p ∣ n + j i <;> simp [dividesIndicator, hd]
    · exact mul_comm _ _
  have hsum : (∑ n ∈ range (∏ p ∈ P, p), Complex.exp (Y n)) =
      ∏ p ∈ P, ((p : ℂ) + W) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_exp_residueProduct P hP j q hj hi
  simp_rw [he, Complex.exp_add, complexMean_mul_const]
  congr 1
  dsimp only [complexMean]
  rw [hsum, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  rw [add_div, div_self (by exact_mod_cast (hP p hp).ne_zero)]

theorem intervalMean_exp_linearCount_le {ι : Type*} [Fintype ι]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (j : ι → ℕ) (a : ι → ℝ)
    (hj : ∀ i p, p ∈ P → j i < p) (hi : Function.Injective j) :
    intervalMean (∏ p ∈ P, p) (fun n => Real.exp (linearCount P j a n)) ≤
      Real.exp (reciprocalMass P * ∑ i, (Real.exp (a i) - 1 - a i)) := by
  classical
  let W := ∑ i, (Real.exp (a i) - 1)
  let μ := reciprocalMass P
  have he : intervalMean (∏ p ∈ P, p) (fun n => Real.exp (linearCount P j a n)) =
      Real.exp (-μ * ∑ i, a i) * ∏ p ∈ P, (1 + W / p) := by
    apply Complex.ofReal_injective
    push_cast [W, μ, Complex.ofReal_exp, ofReal_intervalMean, linearCount]
    exact complexMean_exp_centeredCount P hP j (fun i => a i) hj hi
  have hw : -(Fintype.card ι : ℝ) ≤ W := by
    dsimp [W]
    have h : (∑ _i : ι, (-1 : ℝ)) ≤ ∑ i, (Real.exp (a i) - 1) :=
      sum_le_sum fun i _ => by linarith [Real.exp_pos (a i)]
    simpa using h
  have hn (p : ℕ) (hp : p ∈ P) : 0 ≤ 1 + W / (p : ℝ) := by
    have hcard : (Fintype.card ι : ℝ) ≤ p := by
      exact_mod_cast card_le_of_shifts (fun i => hj i p hp) hi
    have hpr : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hdiv := (le_div_iff₀ hpr).2 (show -1 * (p : ℝ) ≤ W by linarith)
    linarith
  calc
    _ = Real.exp (-μ * ∑ i, a i) * ∏ p ∈ P, (1 + W / p) := he
    _ ≤ Real.exp (-μ * ∑ i, a i) * ∏ p ∈ P, Real.exp (W / p) :=
      mul_le_mul_of_nonneg_left (prod_le_prod hn (fun p _ => by
        simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp (W / p))) (by positivity)
    _ = _ := by
      rw [← Real.exp_sum, ← Real.exp_add]
      unfold reciprocalMass
      congr 1
      simp only [μ, W, reciprocalMass, sum_sub_distrib, div_eq_mul_inv, ← mul_sum]
      ring

theorem abs_linearCount_moment_le {ι : Type*} [Fintype ι]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (j : ι → ℕ) (a : ι → ℝ)
    (hj : ∀ i p, p ∈ P → j i < p) (hi : Function.Injective j)
    {t C : ℝ} (ht : 0 < t) (hrange : ∀ i, |t * a i| ≤ 1)
    (hquad : reciprocalMass P * ∑ i, (t * a i) ^ 2 ≤ C) (m : ℕ) :
    intervalMean (∏ p ∈ P, p) (fun n => |linearCount P j a n| ^ m) ≤
      (m.factorial : ℝ) / t ^ m * (2 * Real.exp C) := by
  let M := ∏ p ∈ P, p
  let X := linearCount P j a
  let c := (m.factorial : ℝ) / t ^ m
  have hc : 0 ≤ c := by positivity
  have hterm (x : ℝ) : |x| ^ m ≤ c * (Real.exp (t * x) + Real.exp (-t * x)) := by
    have h := Real.pow_div_factorial_le_exp (t * |x|) (by positivity) m
    have he : |x| ^ m = c * ((t * |x|) ^ m / (m.factorial : ℝ)) := by
      dsimp [c]
      rw [mul_pow]
      field_simp
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hc
    refine h.trans ?_
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-t * x)]
    · rw [abs_of_nonpos hx, mul_neg, neg_mul]; linarith [Real.exp_pos (t * x)]
  have hbound (b : ℝ) (h : b = t ∨ b = -t) :
      intervalMean M (fun n => Real.exp (b * X n)) ≤ Real.exp C := by
    have he (n : ℕ) : b * X n = linearCount P j (fun i => b * a i) n := by
      simp [X, linearCount, mul_sum, mul_assoc]
    simp_rw [he]
    refine (intervalMean_exp_linearCount_le _ hP j _ hj hi).trans (Real.exp_le_exp.mpr ?_)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (reciprocalMass_nonneg P)).trans hquad
    have hsq : (b * a i) ^ 2 = (t * a i) ^ 2 := by
      rcases h with rfl | rfl <;> simp
    have ha : |b * a i| ≤ 1 := by rcases h with rfl | rfl <;> simpa using hrange i
    rw [← hsq]
    exact (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ha)
  calc
    _ ≤ intervalMean M (fun n => (Real.exp (t * X n) + Real.exp (-t * X n)) * c) :=
      intervalMean_mono fun n _ => by rw [mul_comm]; exact hterm (X n)
    _ = (intervalMean M (fun n => Real.exp (t * X n)) +
        intervalMean M (fun n => Real.exp (-t * X n))) * c := by
      rw [intervalMean_mul_const, intervalMean_add]
    _ ≤ _ := by
      rw [mul_comm c, two_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add (hbound t (Or.inl rfl)) (hbound (-t) (Or.inr rfl))) hc

end Mo414280

namespace Mo414280

open Finset Filter Topology
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

noncomputable def logDivCount (n : ℕ) : ℝ := Real.logb 2 (divisorCount n)

noncomputable def fullMass (N : ℕ) : ℝ := reciprocalMass (primesIn 0 (2 * N + 3))

noncomputable def logRemainder (P : Finset ℕ) (n : ℕ) : ℝ := logDivCount n - countPrimesIn P n

theorem tendsto_fullMass : Tendsto fullMass atTop atTop := by
  have he : fullMass = primeMass ∘ (fun n => 2 * n + 3 + 1) :=
    funext fun n => (primeMass_eq_reciprocalMass (2 * n + 3)).symm
  rw [he]
  exact tendsto_primeMass.comp (tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop b] with n hn
    omega)

theorem fullMass_upper (N : ℕ) : fullMass N ≤ 1 + Real.log (2 * N + 3 : ℝ) := by
  simpa [fullMass] using reciprocalMass_primes_le_log (2 * N + 3)

theorem reciprocalMass_gap {H y M D : ℕ} (hy : 1 < y) (hHy : H ≤ y) (hyM : y ≤ M)
    (hM : M ≤ y ^ D) :
    0 ≤ reciprocalMass (primesIn 0 M) - reciprocalMass (primesIn H y) ∧
    reciprocalMass (primesIn 0 M) - reciprocalMass (primesIn H y) ≤
      reciprocalMass (primesIn 0 H) + 2 * D := by
  constructor
  · apply sub_nonneg.mpr
    apply reciprocalMass_mono
    intro p hp
    have hp' : p ∈ Ioc H y ∧ p.Prime := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_Ioc.mp hp'.1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hb.trans hyM⟩, hp'.2⟩
  · have he := reciprocalMass_primesIn_le (M := M) (H := y) hyM
    have he' := reciprocalMass_primesIn_le (M := y) (H := H) hHy
    have hlarge : reciprocalMass (primesIn y M) ≤ 2 * D := by
      simpa [primesIn, reciprocalMass, one_div] using
        large_prime_reciprocals_le (show 0 < M by omega) hy hM
    linarith

theorem countPrimesIn_le_omega {P : Finset ℕ} {n : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hn : n ≠ 0) : countPrimesIn P n ≤ ω n := by
  have he : ω n = n.primeFactors.card := by
    simp only [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  rw [he, countPrimesIn]
  apply card_le_card
  intro p hp
  exact (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hn

theorem omega_le_countPrimesIn_add {n H y D : ℕ} (hn : n ≠ 0)
    (hy : 1 < y) (hny : n ≤ y ^ D) :
    ω n ≤ countPrimesIn (primesIn H y) n + countPrimesIn (primesIn 0 H) n + D := by
  classical
  have hsub : n.primeFactors ⊆ ((primesIn H y).filter (· ∣ n) ∪
      (primesIn 0 H).filter (· ∣ n)) ∪ n.primeFactors.filter (fun p => y < p) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    by_cases hH : p ≤ H
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, hH⟩, hprime⟩, hd⟩))
    · by_cases hY : p ≤ y
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hY⟩, hprime⟩, hd⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, by omega⟩)
  have he : ω n = n.primeFactors.card := by
    simp only [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  rw [he]
  exact (card_le_card hsub).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add (card_union_le _ _) (large_primeFactors_card_le hn hy hny)

theorem logRemainder_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {n : ℕ}
    (hn : n ≠ 0) : 0 ≤ logRemainder P n := by
  unfold logRemainder logDivCount
  exact sub_nonneg.mpr ((by exact_mod_cast countPrimesIn_le_omega hP hn :
    (countPrimesIn P n : ℝ) ≤ ω n).trans (divisorCount_log_bounds hn).1)

theorem logRemainder_le {n H y D : ℕ} (hn : n ≠ 0) (hy : 1 < y) (hny : n ≤ y ^ D) :
    logRemainder (primesIn H y) n ≤
      logDivCount n - (ω n : ℝ) + countPrimesIn (primesIn 0 H) n + D := by
  have h := omega_le_countPrimesIn_add (H := H) hn hy hny
  have h' : (ω n : ℝ) ≤ countPrimesIn (primesIn H y) n + countPrimesIn (primesIn 0 H) n + D := by
    exact_mod_cast h
  unfold logRemainder
  linarith

theorem sum_shift_logRemainder_le {N H y D j : ℕ}
    (hN : 0 < N) (hy : 1 < y) (hM : 2 * N + 3 ≤ y ^ D) (hj : 0 < j) (hj' : j ≤ N + 4) :
    intervalMean N (fun n => logRemainder (primesIn H y) (n + j)) ≤
      5 * ((1 / Real.log (3 / 2 : ℝ)) * Real.exp (∑' p : ℕ, 2 / (p : ℝ) ^ 2) +
        (1 + reciprocalMass (primesIn 0 H)) * Real.exp 2 + D) := by
  let M := 2 * N + 3
  let f := fun n => logRemainder (primesIn H y) n
  let C₁ : ℝ := (1 / Real.log (3 / 2 : ℝ)) * Real.exp (∑' p : ℕ, 2 / (p : ℝ) ^ 2)
  let C₂ : ℝ := (1 + reciprocalMass (primesIn 0 H)) * Real.exp 2
  have hsum : (∑ n ∈ Ioc 0 M, f n) ≤ (M : ℝ) * (C₁ + C₂ + D) := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 M, (logDivCount n - (ω n : ℝ) + countPrimesIn (primesIn 0 H) n + D) := by
        exact sum_le_sum fun n hn => logRemainder_le (mem_Ioc.mp hn).1.ne' hy ((mem_Ioc.mp hn).2.trans hM)
      _ ≤ _ := by
        have h₁ : (∑ n ∈ Ioc 0 M, (logDivCount n - (ω n : ℝ))) ≤ M * C₁ := by
          simpa [logDivCount, C₁] using sum_logDivisorCorrection_pow_le 1 M
        have h₂ : (∑ n ∈ Ioc 0 M, (countPrimesIn (primesIn 0 H) n : ℝ)) ≤ M * C₂ := by
          simpa [C₂] using sum_countPrimesIn_pow_le (primesIn 0 H) (fun _ hp => (mem_filter.mp hp).2) M 1
        simp only [sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_add]
        linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  change intervalMean N (fun n => f (n + j)) ≤ 5 * (C₁ + C₂ + D)
  unfold intervalMean
  apply (div_le_iff₀ hN').mpr
  have hR : 0 ≤ C₁ + C₂ + (D : ℝ) := by
    unfold C₁ C₂
    have : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
    have := reciprocalMass_nonneg (primesIn 0 H)
    positivity
  have hs : N + j ≤ M + 1 := by dsimp [M]; omega
  have hM' : (M : ℝ) ≤ 5 * N := by
    exact_mod_cast (show M ≤ 5 * N by dsimp [M]; omega)
  calc
    _ ≤ ∑ n ∈ Ioc 0 M, f n := sum_range_shift_le hj hs
      (fun _ hn => logRemainder_nonneg (fun p hp => (mem_filter.mp hp).2) (mem_Ioc.mp hn).1.ne')
    _ ≤ (M : ℝ) * (C₁ + C₂ + D) := hsum
    _ ≤ (5 * N) * (C₁ + C₂ + D) := mul_le_mul_of_nonneg_right hM' hR
    _ = _ := by ring

end Mo414280

namespace Mo414280

open Finset
open scoped BigOperators

theorem expect_pi_product {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)]
    (f : ∀ i, α i → ℝ) :
    (𝔼 x : (∀ i, α i), ∏ i, f i (x i)) = ∏ i, 𝔼 a : α i, f i a := by
  classical
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Fintype.card_pi, Nat.cast_prod, prod_div_distrib, Fintype.prod_sum]

theorem expect_pi_product_fibers {ι κ : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [DecidableEq ι]
    (S : Finset κ) (u : κ → ι) (f : κ → ∀ i, α i → ℝ) :
    (𝔼 x : (∀ i, α i), ∏ j ∈ S, f j (u j) (x (u j))) =
      ∏ i, 𝔼 a : α i, ∏ j ∈ S.filter (fun j => u j = i), f j i a := by
  classical
  have he (x : ∀ i, α i) : (∏ j ∈ S, f j (u j) (x (u j))) =
      ∏ i, ∏ j ∈ S.filter (fun j => u j = i), f j i (x i) := by
    rw [← prod_fiberwise S u]
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]
  simp only [he]
  exact expect_pi_product (fun i a => ∏ j ∈ S.filter (fun j => u j = i), f j i a)

theorem expect_sum_pow_eq_sum_fibers {ι : Type*} {α : ι → Type*} [Fintype ι]
    [∀ i, Fintype (α i)] [DecidableEq ι] (f : ∀ i, α i → ℝ) (k : ℕ) :
    (𝔼 x : (∀ i, α i), (∑ i, f i (x i)) ^ k) =
      ∑ u : Fin k → ι, ∏ i, 𝔼 a : α i, f i a ^ (univ.filter (fun j => u j = i)).card := by
  classical
  simp only [Fintype.sum_pow, expect_sum_comm]
  apply sum_congr rfl
  intro u _
  rw [expect_pi_product_fibers univ u (fun _ => f)]
  simp only [prod_const]

theorem expect_sum_pow_mono_moments {ι : Type*} {α β : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (f : ∀ i, α i → ℝ) (g : ∀ i, β i → ℝ) (k : ℕ)
    (h : ∀ i m, m ≤ k → |𝔼 a : α i, f i a ^ m| ≤ 𝔼 b : β i, g i b ^ m) :
    (𝔼 x : (∀ i, α i), (∑ i, f i (x i)) ^ k) ≤
      (𝔼 y : (∀ i, β i), (∑ i, g i (y i)) ^ k) := by
  classical
  rw [expect_sum_pow_eq_sum_fibers f, expect_sum_pow_eq_sum_fibers g]
  apply sum_le_sum
  intro u _
  refine (le_abs_self _).trans ?_
  rw [abs_prod]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro i _
  exact h i _ ((card_filter_le _ _).trans_eq (by simp))

theorem abs_prod_sub_prod_le_weight {ι : Type*} (S : Finset ι)
    (a b w c : ι → ℝ)
    (ha : ∀ i ∈ S, |a i| ≤ w i) (hb : ∀ i ∈ S, |b i| ≤ w i)
    (hc : ∀ i ∈ S, 0 ≤ c i)
    (hd : ∀ i ∈ S, |a i - b i| ≤ c i * w i) :
    |(∏ i ∈ S, a i) - ∏ i ∈ S, b i| ≤ (∑ i ∈ S, c i) * ∏ i ∈ S, w i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi, sum_insert hi]
    let A := ∏ j ∈ T, a j
    let B := ∏ j ∈ T, b j
    let W := ∏ j ∈ T, w j
    let C := ∑ j ∈ T, c j
    have hW : 0 ≤ W := prod_nonneg fun j hj => (abs_nonneg _).trans (ha j (mem_insert_of_mem hj))
    have hC : 0 ≤ C := sum_nonneg fun j hj => hc j (mem_insert_of_mem hj)
    have hA : |A| ≤ W := by
      rw [show |A| = ∏ j ∈ T, |a j| by rw [abs_prod]]
      exact prod_le_prod (fun _ _ => abs_nonneg _) (fun j hj => ha j (mem_insert_of_mem hj))
    have hAB : |A - B| ≤ C * W := ih
      (fun j hj => ha j (mem_insert_of_mem hj)) (fun j hj => hb j (mem_insert_of_mem hj))
      (fun j hj => hc j (mem_insert_of_mem hj)) (fun j hj => hd j (mem_insert_of_mem hj))
    change |a i * A - b i * B| ≤ (c i + C) * (w i * W)
    rw [show a i * A - b i * B = (a i - b i) * A + b i * (A - B) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (c i * w i) * W + w i * (C * W) := by
        have hwi := (abs_nonneg _).trans (ha i (mem_insert_self _ _))
        exact add_le_add (mul_le_mul (hd i (mem_insert_self _ _)) hA (abs_nonneg _)
          (mul_nonneg (hc i (mem_insert_self _ _)) hwi))
          (mul_le_mul (hb i (mem_insert_self _ _)) hAB (abs_nonneg _) hwi)
      _ = _ := by ring

def threePoint (p : ℕ) (a : Fin p) : ℝ := if a.val = 0 then 2 else if a.val < 3 then -1 else 0

theorem expect_threePoint_map {p : ℕ} (hp : 3 ≤ p) (g : ℝ → ℝ) :
    (𝔼 a : Fin p, g (threePoint p a)) = g 0 + (g 2 + 2 * g (-1) - 3 * g 0) / p := by
  classical
  let a₀ : Fin p := ⟨0, by omega⟩
  let a₁ : Fin p := ⟨1, by omega⟩
  let a₂ : Fin p := ⟨2, by omega⟩
  have he (a : Fin p) : g (threePoint p a) = g 0 +
      (if a = a₀ then g 2 - g 0 else 0) +
      (if a = a₁ then g (-1) - g 0 else 0) +
      (if a = a₂ then g (-1) - g 0 else 0) := by
    simp only [threePoint, Fin.ext_iff, a₀, a₁, a₂]
    by_cases h : a.val < 3
    · interval_cases a.val <;> simp
    · have h0 : a.val ≠ 0 := by omega
      have h1 : a.val ≠ 1 := by omega
      have h2 : a.val ≠ 2 := by omega
      simp [h, h0, h1, h2]
  let : Nonempty (Fin p) := ⟨a₀⟩
  simp_rw [he, expect_add_distrib]
  simp only [Fintype.expect_const, Fintype.expect_ite_eq', Fintype.card_fin, NNRat.smul_def,
    NNRat.cast_inv, NNRat.cast_natCast]
  ring

theorem expect_threePoint_first {p : ℕ} (hp : 3 ≤ p) :
    (𝔼 a : Fin p, threePoint p a) = 0 := by
  simpa using expect_threePoint_map hp id

theorem inv_le_expect_threePoint_pow {p m : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m) :
    (p : ℝ)⁻¹ ≤ 𝔼 a : Fin p, (threePoint p a) ^ m := by
  rw [expect_threePoint_map hp (fun x => x ^ m), zero_pow (by omega), mul_zero, sub_zero, zero_add, ← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h₂ : (4 : ℝ) ≤ 2 ^ m := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hm
  have h₁ : (-1 : ℝ) ≤ (-1 : ℝ) ^ m := by
    have h : |(-1 : ℝ) ^ m| = 1 := by simp [abs_pow]
    linarith [neg_abs_le ((-1 : ℝ) ^ m)]
  linarith

theorem expect_exp_threePoint_le {p : ℕ} (hp : 3 ≤ p) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    (𝔼 a : Fin p, Real.exp (t * threePoint p a)) ≤ Real.exp (6 * t ^ 2 / p) := by
  rw [expect_threePoint_map hp (fun x => Real.exp (t * x)), mul_zero, Real.exp_zero]
  have h₂ : |t * 2| ≤ 1 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have h₁ : |t * (-1)| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have hA := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h₂)
  have hB := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h₁)
  refine le_trans (b := 1 + 6 * t ^ 2 / p) ?_ ?_
  · apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  · simpa [add_comm] using Real.add_one_le_exp (6 * t ^ 2 / p)

theorem expect_exp_sum_threePoint_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 3 ≤ p i) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    (𝔼 x : (∀ i, Fin (p i)), Real.exp (t * ∑ i, threePoint (p i) (x i))) ≤
      Real.exp (6 * t ^ 2 * ∑ i, (p i : ℝ)⁻¹) := by
  simp only [mul_sum, Real.exp_sum]
  rw [expect_pi_product (fun i a => Real.exp (t * threePoint (p i) a))]
  exact prod_le_prod (fun i _ => expect_nonneg (fun _ _ => (Real.exp_pos _).le))
    (fun i _ => by simpa only [div_eq_mul_inv] using expect_exp_threePoint_le (hp i) t ht)

theorem expect_abs_pow_le_exp {α : Type*} [Fintype α] (f : α → ℝ)
    {t C : ℝ} (ht : 0 < t) (k : ℕ)
    (hpos : (𝔼 a, Real.exp (t * f a)) ≤ C) (hneg : (𝔼 a, Real.exp (-t * f a)) ≤ C) :
    (𝔼 a, |f a| ^ k) ≤ (k.factorial : ℝ) / t ^ k * (2 * C) := by
  let c := (k.factorial : ℝ) / t ^ k
  have hc : 0 ≤ c := by positivity
  have hterm (x : ℝ) : |x| ^ k ≤ c * (Real.exp (t * x) + Real.exp (-t * x)) := by
    have h := Real.pow_div_factorial_le_exp (t * |x|) (by positivity) k
    have he : |x| ^ k = c * ((t * |x|) ^ k / (k.factorial : ℝ)) := by
      dsimp [c]
      rw [mul_pow]
      field_simp
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hc
    refine h.trans ?_
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-t * x)]
    · rw [abs_of_nonpos hx, mul_neg, neg_mul]
      linarith [Real.exp_pos (t * x)]
  calc
    _ ≤ 𝔼 a, c * (Real.exp (t * f a) + Real.exp (-t * f a)) :=
      expect_le_expect fun a _ => hterm (f a)
    _ = c * ((𝔼 a, Real.exp (t * f a)) + (𝔼 a, Real.exp (-t * f a))) := by
      rw [← mul_expect, expect_add_distrib]
    _ ≤ _ := by
      rw [two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hpos hneg) hc

end Mo414280

namespace Mo414280

open Finset Filter Topology

theorem norm_categorical_factor_le_one {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {p : ℕ} (hp : 0 < p) (hc : Fintype.card ι ≤ p) :
    ‖1 + (∑ i, (Complex.exp (Complex.I * (t i : ℂ)) - 1)) / (p : ℂ)‖ ≤ 1 := by
  let U : ℂ := ∑ i, Complex.exp (Complex.I * (t i : ℂ))
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hle : (Fintype.card ι : ℝ) ≤ p := by exact_mod_cast hc
  have hU : ‖U‖ ≤ Fintype.card ι := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [Complex.norm_exp_I_mul_ofReal]
  rw [show 1 + (∑ i, (Complex.exp (Complex.I * (t i : ℂ)) - 1)) / (p : ℂ) =
      ((p : ℂ) - Fintype.card ι + U) / (p : ℂ) by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    field_simp
    dsimp [U]
    ring, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hpR).mpr
  rw [one_mul]
  have h := (norm_add_le ((p : ℂ) - Fintype.card ι) U).trans (add_le_add_right hU _)
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), sub_add_cancel] using h

theorem norm_sq_prime_sum_bound (P : Finset ℕ) (W : ℂ) :
    ∑ p ∈ P, ‖W / (p : ℂ)‖ ^ 2 ≤ ‖W‖ ^ 2 * ∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹ := by
  calc
    _ = ‖W‖ ^ 2 * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      rw [norm_div, Complex.norm_natCast, div_pow, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum _
      (fun _ _ => by positivity)) (by positivity : 0 ≤ ‖W‖ ^ 2)

theorem tendsto_primeModel_char {ι : Type*} [Fintype ι]
    (j : ι → ℕ) (t : ι → ℝ) (P : ℕ → Finset ℕ) (s : ℕ → ℝ)
    (hs : Tendsto s atTop atTop)
    (hμ : Tendsto (fun n => reciprocalMass (P n) / s n) atTop (𝓝 1))
    (hP : ∀ n p, p ∈ P n → p.Prime)
    (hj : ∀ᶠ n in atTop, ∀ i p, p ∈ P n → j i < p) (hi : Function.Injective j) :
    Tendsto (fun n => complexMean (∏ p ∈ P n, p) (fun k =>
      Complex.exp (Complex.I * (linearCount (P n) j (fun i => t i / Real.sqrt (s n)) k : ℂ))))
      atTop (𝓝 (Complex.exp (- (∑ i, (t i : ℂ) ^ 2) / 2))) := by
  classical
  let u (n : ℕ) (i : ι) : ℂ := Complex.I * ((t i / Real.sqrt (s n) : ℝ) : ℂ)
  let W n := ∑ i, (Complex.exp (u n i) - 1)
  let μ n := reciprocalMass (P n)
  let Z n := -(μ n : ℂ) * ∑ i, u n i
  let A n := Complex.exp (Z n) * ∏ p ∈ P n, (1 + W n / (p : ℂ))
  let B n := Complex.exp ((μ n : ℂ) * ∑ i, (Complex.exp (u n i) - 1 - u n i))
  have he : (fun n => complexMean (∏ p ∈ P n, p) (fun k => Complex.exp
      (Complex.I * (linearCount (P n) j (fun i => t i / Real.sqrt (s n)) k : ℂ)))) =ᶠ[atTop] A := by
    filter_upwards [hj] with n hn
    have he' (k : ℕ) : Complex.I * (linearCount (P n) j (fun i => t i / Real.sqrt (s n)) k : ℂ) =
        ∑ i, u n i * (centeredCount (P n) (j i) k : ℂ) := by
      simp only [linearCount, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum, u, mul_assoc]
    simp only [he', A, Z, μ, W, complexMean_exp_centeredCount _ (hP n) j _ hn hi]
  have hW : Tendsto W atTop (𝓝 0) := by
    have hu (i : ι) : Tendsto (fun n => u n i) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs)).const_mul (t i)
      have h' : Tendsto (fun n => t i / Real.sqrt (s n)) atTop (𝓝 0) := by
        simpa [Function.comp_def, div_eq_mul_inv] using h
      simpa [u] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h').const_mul Complex.I
    simpa [W] using tendsto_finsetSum univ (fun i _ => ((Complex.continuous_exp.continuousAt.tendsto.comp
      (hu i)).sub_const (1 : ℂ)))
  have hWnorm : Tendsto (fun n => ‖W n‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hW
  have hdiff : Tendsto (fun n => ‖A n - B n‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun n => ‖W n‖ ^ 2 * ∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹) ?_ ?_
    · filter_upwards [hj, hWnorm.eventually
        (gt_mem_nhds (by simp : (0 : ℝ) < 1))] with n hn hnW
      have hn' : ‖W n‖ ≤ 1 := hnW.le
      have hexp : B n = Complex.exp (Z n) * Complex.exp (∑ p ∈ P n, W n / (p : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [B, Z, μ, W, reciprocalMass, Complex.ofReal_sum, Complex.ofReal_inv,
          Complex.ofReal_natCast, sum_sub_distrib, div_eq_mul_inv, ← mul_sum]
        ring
      have hZ : ‖Complex.exp (Z n)‖ = 1 := by
        have hU : (∑ i, u n i) = Complex.I * ((∑ i, t i / Real.sqrt (s n) : ℝ) : ℂ) := by
          simp [u, Complex.ofReal_sum, mul_sum]
        have hZi : Z n = Complex.I * ((- μ n * ∑ i, t i / Real.sqrt (s n) : ℝ) : ℂ) := by
          dsimp only [Z]
          rw [hU]
          push_cast
          ring
        rw [hZi, Complex.norm_exp_I_mul_ofReal]
      dsimp only [A]
      rw [hexp, ← mul_sub, norm_mul, hZ, one_mul]
      refine (norm_prod_one_add_sub_exp_sum_le _ _ (fun p hp => ?_) (fun p hp => ?_)).trans
        (norm_sq_prime_sum_bound _ _)
      · exact norm_categorical_factor_le_one (fun i => t i / Real.sqrt (s n))
          (hP n p hp).pos (card_le_of_shifts (fun i => hn i p hp) hi)
      · rw [norm_div, Complex.norm_natCast]
        apply div_le_one_of_le₀ _ (by positivity)
        exact hn'.trans (by exact_mod_cast (hP n p hp).one_lt.le)
    · simpa using (hWnorm.pow 2).mul_const
        (∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹)
  have hB : Tendsto B atTop (𝓝 (Complex.exp (- (∑ i, (t i : ℂ) ^ 2) / 2))) := by
    apply Complex.continuous_exp.continuousAt.tendsto.comp
    have hratio : Tendsto (fun n => ((μ n / s n : ℝ) : ℂ)) atTop (𝓝 1) := by
      simpa [μ, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hμ
    have hsum : Tendsto (fun n => ∑ i, (s n : ℂ) * (Complex.exp (u n i) - 1 - u n i))
        atTop (𝓝 (∑ i, -(t i : ℂ) ^ 2 / 2)) :=
      tendsto_finsetSum _ fun i _ => (centered_poisson_exponent_limit (t i)).comp hs
    have h := hratio.mul hsum
    simp only [one_mul, ← sum_div, sum_neg_distrib] at h
    refine h.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    have hn' : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
    push_cast
    rw [← mul_sum]
    field_simp
  refine (tendsto_iff_norm_sub_tendsto_zero.2 ?_).congr' he.symm
  have hd := tendsto_iff_norm_sub_tendsto_zero.mp hB
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using hdiff.add hd)
  exact Eventually.of_forall fun n => by
    simpa only [dist_eq_norm] using dist_triangle (A n) (B n)
      (Complex.exp (- (∑ i, (t i : ℂ) ^ 2) / 2))

end Mo414280

namespace Mo414280

open Finset Filter Topology

noncomputable def normalizedLogCount (N n : ℕ) : ℝ :=
  (logDivCount n - fullMass N) / Real.sqrt (fullMass N)

theorem norm_exp_imag_sub_exp_imag_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have he : Complex.I * (x : ℂ) = Complex.I * (y : ℂ) + Complex.I * ((x - y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

theorem primesIn_card_le (H y : ℕ) : (primesIn H y).card ≤ y := by
  have hs : primesIn H y ⊆ Ioc 0 y := by
    intro p hp
    have h : p ∈ Ioc H y := (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨by have := (mem_Ioc.mp h).1; omega, (mem_Ioc.mp h).2⟩
  simpa using card_le_card hs

theorem upperCutoff_le {d N : ℕ} (hd : d ≠ 0) : Nat.nthRoot d N ≤ N :=
  (Nat.le_self_pow hd _).trans (Nat.pow_nthRoot_le (Or.inl hd))

theorem tendsto_normalized_moment_error {ι : Type*} [Fintype ι] (t : ι → ℝ)
    (H d k : ℕ) (hd : d ≠ 0) (hk : k ≤ d) :
    Tendsto (fun N : ℕ => (∑ i, |t i / Real.sqrt (fullMass N)|) ^ k *
      ((2 * ((primesIn H (Nat.nthRoot (2 * d) N)).card : ℝ)) ^ k / N))
      atTop (𝓝 0) := by
  let B := ∑ i, |t i|
  have hNinv : Tendsto (fun n : ℕ => ((Real.sqrt n)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    (g := fun n : ℕ => (2 * B) ^ k * (Real.sqrt n)⁻¹) ?_ (by simpa using hNinv.const_mul ((2 * B) ^ k))
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_fullMass).eventually_ge_atTop 1
  have h2d : 2 * d ≠ 0 := by omega
  filter_upwards [eventually_ge_atTop 1, (tendsto_nthRoot_nat h2d).eventually_ge_atTop 1, hs] with N hN hy hsN
  change 1 ≤ Real.sqrt (fullMass N) at hsN
  let y := Nat.nthRoot (2 * d) N
  let P := primesIn H y
  have h₀ : 0 < Real.sqrt (fullMass N) := zero_lt_one.trans_le hsN
  have hcoeff : (∑ i, |t i / Real.sqrt (fullMass N)|) ≤ B := by
    apply sum_le_sum
    intro i _
    rw [abs_div, abs_of_pos h₀]
    exact (div_le_iff₀ h₀).2 (by nlinarith [abs_nonneg (t i)])
  have hy2 : ((P.card : ℝ) ^ k) ^ 2 ≤ N := by
    exact_mod_cast (calc
      (P.card ^ k) ^ 2 = P.card ^ (k * 2) := (pow_mul _ _ _).symm
      _ ≤ y ^ (k * 2) := Nat.pow_le_pow_left (primesIn_card_le _ _) _
      _ ≤ y ^ (2 * d) := Nat.pow_le_pow_right hy (by omega)
      _ ≤ N := Nat.pow_nthRoot_le (Or.inl h2d))
  have hsr : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < N by omega))
  have hmass : ((P.card : ℝ) ^ k / N) ≤ (Real.sqrt N)⁻¹ := by
    calc
      _ ≤ Real.sqrt N / N := div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le hy2) (by positivity)
      _ = _ := by
        apply (div_eq_iff (show (N : ℝ) ≠ 0 by exact_mod_cast (show N ≠ 0 by omega))).mpr
        have he : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt N := by
          calc
            _ = (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]
            _ = _ := by field_simp
        exact he.symm
  change (∑ i, |t i / Real.sqrt (fullMass N)|) ^ k * ((2 * (P.card : ℝ)) ^ k / N) ≤ _
  rw [mul_pow, mul_pow, mul_div_assoc, mul_left_comm]
  rw [mul_assoc ((2 : ℝ) ^ k)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hcoeff k)
    hmass (by positivity) (by positivity)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)

theorem gap_div_tendsto_one (H d : ℕ) (hd : d ≠ 0) :
    Tendsto (fun N : ℕ => reciprocalMass (primesIn H (Nat.nthRoot d N)) / fullMass N)
      atTop (𝓝 1) := by
  let C := reciprocalMass (primesIn 0 H) + 2 * (2 * d + 2 : ℕ)
  have he : ∀ᶠ N : ℕ in atTop, 0 < fullMass N ∧
      0 ≤ fullMass N - reciprocalMass (primesIn H (Nat.nthRoot d N)) ∧
      fullMass N - reciprocalMass (primesIn H (Nat.nthRoot d N)) ≤ C := by
    filter_upwards [tendsto_fullMass.eventually_gt_atTop 0, eventually_ge_atTop 5,
      (tendsto_nthRoot_nat hd).eventually_ge_atTop (max 2 H)] with N hs hN hy
    have hy₂ : 2 ≤ Nat.nthRoot d N := (le_max_left _ _).trans hy
    exact ⟨hs, reciprocalMass_gap (by omega) ((le_max_right _ _).trans hy)
      ((upperCutoff_le hd).trans (by omega)) (upperCutoff_bounds hd hN hy₂)⟩
  have h : Tendsto (fun N => (fullMass N - reciprocalMass (primesIn H (Nat.nthRoot d N))) / fullMass N)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (g := fun n => C / fullMass n) (tendsto_fullMass.const_div_atTop C)
    · exact he.mono fun _ h => div_nonneg h.2.1 h.1.le
    · exact he.mono fun _ h => div_le_div_of_nonneg_right h.2.2 h.1.le
  have h' : Tendsto (fun N => 1 - (fullMass N - reciprocalMass (primesIn H (Nat.nthRoot d N))) / fullMass N)
      atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  refine h'.congr' ?_
  filter_upwards [tendsto_fullMass.eventually_gt_atTop 0] with N hs
  rw [sub_div, div_self hs.ne']
  ring

theorem normalized_char_remainder {ι : Type*} [Fintype ι] (j : ι → ℕ) (t : ι → ℝ)
    (hj : ∀ i, 0 < j i) (H d : ℕ) (hd : d ≠ 0) :
    Tendsto (fun N => ‖complexMean N (fun n =>
        Complex.exp (Complex.I * ((∑ i, t i * normalizedLogCount N (n + j i) : ℝ) : ℂ))) -
      complexMean N (fun n => Complex.exp (Complex.I * (linearCount (primesIn H (Nat.nthRoot d N)) j
        (fun i => t i / Real.sqrt (fullMass N)) n : ℂ)))‖) atTop (𝓝 0) := by
  classical
  let D := 2 * d + 2
  let A := reciprocalMass (primesIn 0 H)
  let C := 5 * ((1 / Real.log (3 / 2 : ℝ)) * Real.exp (∑' p : ℕ, 2 / (p : ℝ) ^ 2) +
    (1 + A) * Real.exp 2 + D) + (A + 2 * D)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (g := fun N => (∑ i, |t i|) * C / Real.sqrt (fullMass N))
    ((Real.tendsto_sqrt_atTop.comp tendsto_fullMass).const_div_atTop _)
  filter_upwards [eventually_ge_atTop (max 5 (univ.sup j)),
    (tendsto_nthRoot_nat hd).eventually_ge_atTop (max 2 H),
    tendsto_fullMass.eventually_gt_atTop 0] with N hN hy hs
  let y := Nat.nthRoot d N
  let P := primesIn H y
  let Q := Real.sqrt (fullMass N)
  let b := fullMass N - reciprocalMass P
  let R (i : ι) (n : ℕ) := logRemainder P (n + j i)
  have hQ : 0 < Q := Real.sqrt_pos.2 hs
  have hy₂ : 2 ≤ y := (le_max_left _ _).trans hy
  have hN₅ : 5 ≤ N := (le_max_left _ _).trans hN
  have hM : 2 * N + 3 ≤ y ^ D := upperCutoff_bounds hd hN₅ hy₂
  have hgap : 0 ≤ b ∧ b ≤ A + 2 * D :=
    reciprocalMass_gap (by omega) ((le_max_right _ _).trans hy)
      ((upperCutoff_le hd).trans (by omega)) hM
  rw [← complexMean_sub]
  calc
    _ ≤ intervalMean N (fun n => ∑ i, (R i n + b) * (|t i| / Q)) := by
      apply complexMean_mono_norm
      intro n hn
      apply (norm_exp_imag_sub_exp_imag_le _ _).trans
      have he : (∑ i, t i * normalizedLogCount N (n + j i)) -
          linearCount P j (fun i => t i / Q) n = ∑ i, (R i n - b) * (t i / Q) := by
        rw [linearCount, ← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [centeredCount_eq_count_sub]
        simp only [normalizedLogCount, R, logRemainder, b, Q]
        ring
      rw [he]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_div, abs_of_pos hQ]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hr : 0 ≤ R i n := logRemainder_nonneg (fun p hp => (mem_filter.mp hp).2) (by have := hj i; omega)
      exact abs_le.mpr ⟨by linarith, by linarith [hgap.1]⟩
    _ = ∑ i, (intervalMean N (R i) + b) * (|t i| / Q) := by
      simp_rw [intervalMean_sum, intervalMean_mul_const, intervalMean_add,
        intervalMean_const (show N ≠ 0 by omega)]
    _ ≤ ∑ i, C * (|t i| / Q) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hjN : j i ≤ N := (le_sup (f := j) (mem_univ i)).trans ((le_max_right _ _).trans hN)
      exact add_le_add (sum_shift_logRemainder_le (by omega) (by omega) hM (hj i) (by omega)) hgap.2
    _ = _ := by
      simp only [← mul_sum, ← sum_div]
      ring

theorem tendsto_char_normalizedLogCount {ι : Type*} [Fintype ι]
    (j : ι → ℕ) (hj : ∀ i, 0 < j i) (hi : Function.Injective j) (t : ι → ℝ) :
    Tendsto (fun N => complexMean N (fun n =>
      Complex.exp (Complex.I * ((∑ i, t i * normalizedLogCount N (n + j i) : ℝ) : ℂ))))
      atTop (𝓝 (Complex.exp (- (∑ i, (t i : ℂ) ^ 2) / 2))) := by
  classical
  let L := Complex.exp (- (∑ i, (t i : ℂ) ^ 2) / 2)
  let F (N : ℕ) := complexMean N (fun n =>
    Complex.exp (Complex.I * ((∑ i, t i * normalizedLogCount N (n + j i) : ℝ) : ℂ)))
  let C := 4 * ∑ i, (t i) ^ 2
  have hgeom : Tendsto (fun d : ℕ => (4 * Real.exp C) * ((d : ℝ) * (1 / 2 : ℝ) ^ d))
      atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
      (4 * Real.exp C)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdTop : Tendsto (fun r : ℕ => 2 * r + 1 + 1) atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop b] with r hr
    omega
  obtain ⟨r, hr⟩ := ((hgeom.comp hdTop).eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  let m := 2 * r + 1
  let d := m + 1
  let H := univ.sup j
  let y N := Nat.nthRoot (2 * d) N
  let P N := primesIn H (y N)
  let M N := ∏ p ∈ P N, p
  let a (N : ℕ) (i : ι) := t i / Real.sqrt (fullMass N)
  let X N := linearCount (P N) j (a N)
  let G (N : ℕ) (b : ℕ) := complexMean b (fun n => Complex.exp (Complex.I * (X N n : ℂ)))
  let E (k N : ℕ) := (∑ i, |a N i|) ^ k * ((2 * ((P N).card : ℝ)) ^ k / N)
  let K := (d.factorial : ℝ) / (2 : ℝ) ^ d * (2 * Real.exp C)
  have hd : d ≠ 0 := Nat.succ_ne_zero _
  have hd₂ : 2 * d ≠ 0 := by omega
  have hmEven : Even (m + 1) := ⟨r + 1, by dsimp [m]; omega⟩
  have hSmall : 2 * K / (m.factorial : ℝ) < ε / 4 := by
    have he : 2 * K / (m.factorial : ℝ) =
        (4 * Real.exp C) * ((d : ℝ) * (1 / 2 : ℝ) ^ d) := by
      have hf : (m.factorial : ℝ) ≠ 0 := by positivity
      have hfact : (d.factorial : ℝ) = (d : ℝ) * (m.factorial : ℝ) := by
        change (m.succ.factorial : ℝ) = _
        rw [Nat.factorial_succ, Nat.cast_mul]
      dsimp only [K]
      rw [hfact, one_div, inv_pow]
      field_simp
      ring
    rw [he]
    exact hr
  have hP (N p : ℕ) (hp : p ∈ P N) : p.Prime := (mem_filter.mp hp).2
  have hjP (N : ℕ) (i : ι) (p : ℕ) (hp : p ∈ P N) : j i < p := by
    have h : p ∈ Ioc H (y N) := (mem_filter.mp hp).1
    exact (le_sup (f := j) (mem_univ i)).trans_lt (mem_Ioc.mp h).1
  have hμ (N : ℕ) : reciprocalMass (P N) ≤ fullMass N := by
    apply reciprocalMass_mono
    intro p hp
    have h : p ∈ Ioc H (y N) := (mem_filter.mp hp).1
    have hyN : y N ≤ N := upperCutoff_le hd₂
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨by have := (mem_Ioc.mp h).1; omega, by have := (mem_Ioc.mp h).2; omega⟩, hP N p hp⟩
  have hModel : Tendsto (fun N => ‖G N (M N) - L‖) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mp
    exact tendsto_primeModel_char j t P fullMass tendsto_fullMass (gap_div_tendsto_one H _ hd₂)
      hP (Eventually.of_forall hjP) hi
  have hRemainder : Tendsto (fun N => ‖F N - G N N‖) atTop (𝓝 0) :=
    normalized_char_remainder j t hj H _ hd₂
  have he (k : ℕ) (hk : k ≤ d) : Tendsto (E k) atTop (𝓝 0) :=
    tendsto_normalized_moment_error t H d k hd hk
  let T N := E d N / (m.factorial : ℝ) + ∑ k ∈ range d, E k N / (k.factorial : ℝ)
  have hT : Tendsto T atTop (𝓝 0) := by
    have hs : Tendsto (fun N => ∑ k ∈ range d, E k N / (k.factorial : ℝ)) atTop (𝓝 0) := by
      have h' : Tendsto (fun N => ∑ k ∈ range d, E k N / (k.factorial : ℝ)) atTop
          (𝓝 (∑ _k ∈ range d, (0 : ℝ))) := tendsto_finsetSum (range d) (fun k hk => by
        simpa only [zero_div] using (he k (mem_range.mp hk).le).div_const (k.factorial : ℝ))
      rw [show (∑ _k ∈ range d, (0 : ℝ)) = 0 from sum_eq_zero (fun _ _ => rfl)] at h'
      exact h'
    simpa [T] using ((he d le_rfl).div_const (m.factorial : ℝ)).add hs
  have hCoeff : ∀ᶠ N : ℕ in atTop, ∀ i, |(2 : ℝ) * a N i| ≤ 1 := by
    apply eventually_all.2
    intro i
    filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_fullMass).eventually_ge_atTop (|2 * t i| + 1)] with N hN
    change |2 * t i| + 1 ≤ Real.sqrt (fullMass N) at hN
    have hN' : 0 < Real.sqrt (fullMass N) := by linarith [abs_nonneg (2 * t i)]
    dsimp only [a]
    rw [← mul_div_assoc, abs_div, abs_of_pos hN']
    exact (div_le_one hN').mpr (by linarith)
  have hMoment : ∀ᶠ N : ℕ in atTop, intervalMean (M N) (fun n => X N n ^ d) ≤ K := by
    filter_upwards [hCoeff, tendsto_fullMass.eventually_gt_atTop 0] with N hCoeffₙ hs
    have hQuad : reciprocalMass (P N) * (∑ i, ((2 : ℝ) * a N i) ^ 2) ≤ C := by
      have hq : (∑ i, ((2 : ℝ) * a N i) ^ 2) = C / fullMass N := by
        simp only [a, ← mul_div_assoc, div_pow, Real.sq_sqrt hs.le, ← sum_div, mul_pow, ← mul_sum, C]
        ring
      rw [hq]
      calc
        _ ≤ fullMass N * (C / fullMass N) := mul_le_mul_of_nonneg_right (hμ N)
          (by dsimp [C]; positivity)
        _ = _ := by field_simp
    refine (intervalMean_mono ?_).trans (abs_linearCount_moment_le (P N) (hP N) j (a N)
      (hjP N) hi (by norm_num : (0 : ℝ) < 2) hCoeffₙ hQuad d)
    intro n hn
    obtain ⟨l, hl⟩ := hmEven
    rw [show d = l + l from hl, ← two_mul, pow_mul, pow_mul, sq_abs]
  have hNF : ∀ᶠ N : ℕ in atTop, ‖G N N - G N (M N)‖ ≤ 2 * K / (m.factorial : ℝ) + T N := by
    filter_upwards [hMoment, eventually_gt_atTop (0 : ℕ)] with N hMN hN
    have h₁ := complexMean_exp_compare_via_taylor j (a N) (P N) N m hmEven hN (hP N) (hjP N)
    have h₂ : intervalMean N (fun n => X N n ^ d) ≤
        intervalMean (M N) (fun n => X N n ^ d) + E d N := by
      have h := intervalMean_linearCount_pow_compare j (a N) (P N) N d hN (hP N) (hjP N)
      linarith [le_abs_self (intervalMean N (fun n => X N n ^ d) -
        intervalMean (M N) (fun n => X N n ^ d))]
    refine h₁.trans ?_
    change (intervalMean N (fun n => X N n ^ d) + intervalMean (M N) (fun n => X N n ^ d)) /
      (m.factorial : ℝ) + (∑ k ∈ range d, E k N / (k.factorial : ℝ)) ≤ _
    dsimp only [T]
    rw [add_div, mul_comm (2 : ℝ), mul_two, add_div]
    have h₃ := div_le_div_of_nonneg_right (h₂.trans (add_le_add_left hMN _))
      (show 0 ≤ (m.factorial : ℝ) by positivity)
    rw [add_div] at h₃
    linarith [div_le_div_of_nonneg_right hMN (show 0 ≤ (m.factorial : ℝ) by positivity)]
  filter_upwards [hRemainder.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    hModel.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    hT.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)), hNF] with N hR hM hTN hGN
  change dist (F N) L < ε
  have h₁ := dist_triangle (F N) (G N N) L
  have h₂ := dist_triangle (G N N) (G N (M N)) L
  simp only [dist_eq_norm] at h₁ h₂ ⊢
  linarith

end Mo414280

namespace Mo414280

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable def empiricalLaw {E : Type*} [MeasurableSpace E] [Zero E]
    (N : ℕ) (f : Fin N → E) : ProbabilityMeasure E := by
  classical
  by_cases hN : 0 < N
  · let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hprob := Measure.isProbabilityMeasure_map (μ := uniformOn (Set.univ : Set (Fin N)))
      (Measurable.of_discrete (f := f)).aemeasurable
    exact ⟨(uniformOn (Set.univ : Set (Fin N))).map f, hprob⟩
  · exact ⟨Measure.dirac 0, inferInstance⟩

theorem empiricalLaw_coe {E : Type*} [MeasurableSpace E] [Zero E]
    {N : ℕ} (hN : 0 < N) (f : Fin N → E) :
    (empiricalLaw N f : Measure E) = (uniformOn (Set.univ : Set (Fin N))).map f := by
  simp [empiricalLaw, hN]

theorem empiricalLaw_measureReal {E : Type*} [MeasurableSpace E] [Zero E]
    {N : ℕ} (hN : 0 < N) (f : ℕ → E) {S : Set E} (hS : MeasurableSet S) : by
    classical
    exact (empiricalLaw N (fun n => f n.val) : Measure E).real S =
      intervalMean N (fun n => if f n ∈ S then 1 else 0) := by
  classical
  let T : Finset (Fin N) := univ.filter (fun n => f n.val ∈ S)
  have he : (T : Set (Fin N)) = (fun n : Fin N => f n.val) ⁻¹' S := by
    ext n
    simp [T]
  rw [measureReal_def, empiricalLaw_coe hN, Measure.map_apply Measurable.of_discrete hS, ← he,
    uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, intervalMean_eq_expect, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin]
  congr 1
  symm
  rw [← sum_filter]
  simp [T]

theorem empiricalLaw_integral {E : Type*} [MeasurableSpace E] [Zero E]
    {N : ℕ} (hN : 0 < N) (f : ℕ → E) (g : E → ℂ) (hg : Measurable g) :
    ∫ x, g x ∂(empiricalLaw N (fun n => f n.val) : Measure E) = complexMean N (g ∘ f) := by
  rw [empiricalLaw_coe hN, integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable,
    uniformOn, ProbabilityTheory.cond, Measure.restrict_univ, integral_smul_measure, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENNReal.toReal_inv,
    ENat.toENNReal_coe, ENNReal.toReal_natCast,
    integral_count, complexMean_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]
  rfl

noncomputable def stdGaussianProb (ι : Type*) [Fintype ι] : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  ⟨stdGaussian (EuclideanSpace ℝ ι), inferInstance⟩

noncomputable def empiricalVectorLaw {ι : Type*} [Fintype ι] (j : ι → ℕ) (N : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  empiricalLaw N (fun n => WithLp.toLp 2 fun i => normalizedVector N (n.val + j i))
where
  normalizedVector N k := (logDivCount k - fullMass N) / Real.sqrt (fullMass N)

theorem tendsto_empiricalVectorLaw_of_char {ι : Type*} [Fintype ι] (j : ι → ℕ)
    (h : ∀ t : ι → ℝ, Tendsto (fun N => complexMean N (fun n =>
      Complex.exp (Complex.I * ((∑ i, t i * empiricalVectorLaw.normalizedVector N (n + j i) : ℝ) : ℂ))))
      atTop (𝓝 (Complex.exp (- (∑ i, (t i : ℂ) ^ 2) / 2)))) :
    Tendsto (empiricalVectorLaw j) atTop (𝓝 (stdGaussianProb ι)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have hgauss : charFun (stdGaussianProb ι : Measure _) t =
      Complex.exp (- (∑ i, (t i : ℂ) ^ 2) / 2) := by
    change charFun (stdGaussian (EuclideanSpace ℝ ι)) t = _
    rw [charFun_stdGaussian, ← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]
    push_cast
    rfl
  rw [hgauss]
  refine (h (fun i => t i)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [empiricalVectorLaw, charFun_apply, empiricalLaw_integral hN
    (fun n => WithLp.toLp 2 fun i => empiricalVectorLaw.normalizedVector N (n + j i))
    (fun x => Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I)) (by fun_prop)]
  apply congrArg (complexMean N)
  funext n
  congr 1
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm] <;> rfl

noncomputable def strictRegion {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : κ → EuclideanSpace ℝ ι →L[ℝ] ℝ) : Set (EuclideanSpace ℝ ι) :=
  ⋂ i, {x | 0 < L i x}

theorem isOpen_strictRegion {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : κ → EuclideanSpace ℝ ι →L[ℝ] ℝ) : IsOpen (strictRegion L) :=
  isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (L i).continuous

theorem gaussian_hyperplane_null {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (hL : L ≠ 0) :
    stdGaussian (EuclideanSpace ℝ ι) {x | L x = 0} = 0 := by
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  have he : {x | L x = 0} = L ⁻¹' ({0} : Set ℝ) := by ext; simp
  change μ _ = 0
  rw [he, ← Measure.map_apply L.continuous.measurable (measurableSet_singleton _),
    IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian]
  have hv : (‖L‖ ^ 2 : ℝ).toNNReal ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr (pow_pos (norm_pos_iff.mpr hL) _))
  let : NullSingletonClass (gaussianReal (∫ x, L x ∂μ) (‖L‖ ^ 2 : ℝ).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  exact measure_singleton 0

theorem gaussian_frontier_strictRegion_null {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L : κ → EuclideanSpace ℝ ι →L[ℝ] ℝ) (hL : ∀ i, L i ≠ 0) :
    stdGaussian (EuclideanSpace ℝ ι) (frontier (strictRegion L)) = 0 := by
  classical
  let T : Set (EuclideanSpace ℝ ι) := ⋂ i, {x | 0 ≤ L i x}
  have hT : IsClosed T := isClosed_iInter fun i => isClosed_le continuous_const (L i).continuous
  have hsub : closure (strictRegion L) ⊆ T := closure_minimal
    (fun x hx => Set.mem_iInter.mpr fun i => by
      change 0 ≤ L i x
      exact (Set.mem_iInter.mp hx i : 0 < L i x).le) hT
  apply measure_mono_null (t := ⋃ i, {x | L i x = 0}) _ (measure_iUnion_null fun i => gaussian_hyperplane_null (L i) (hL i))
  rw [frontier, (isOpen_strictRegion L).interior_eq]
  intro x hx
  have ht := hsub hx.1
  have hn : ¬(∀ i, 0 < L i x) := fun h => hx.2 (Set.mem_iInter.mpr h)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hi' : 0 ≤ L i x := Set.mem_iInter.mp ht i
  exact Set.mem_iUnion.mpr ⟨i, le_antisymm (le_of_not_gt hi) hi'⟩

noncomputable def adjacentForm (k : ℕ) (i : Fin k) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj i.succ - EuclideanSpace.proj i.castSucc

theorem adjacentForm_apply (k : ℕ) (i : Fin k) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    adjacentForm k i x = x i.succ - x i.castSucc := by rfl

theorem adjacentForm_ne_zero (k : ℕ) (i : Fin k) : adjacentForm k i ≠ 0 := by
  classical
  intro h
  let x : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 (fun j => if j = i.succ then 1 else 0)
  have hne : i.castSucc ≠ i.succ := fun h' => by
    have he : i.val = i.val + 1 := congrArg Fin.val h'
    omega
  have hh := DFunLike.congr_fun h x
  rw [adjacentForm_apply] at hh
  simpa [x, hne] using hh

theorem gaussian_strictRegion_neg (k : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))).real (strictRegion (fun i => -adjacentForm k i)) =
      (stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))).real (strictRegion (adjacentForm k)) := by
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let μ := stdGaussian E
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he : strictRegion (fun i => -adjacentForm k i) = f ⁻¹' strictRegion (adjacentForm k) := by
    ext x
    simp [f, strictRegion]
  change μ.real _ = μ.real _
  rw [measureReal_def, measureReal_def, he,
    ← Measure.map_apply f.continuous.measurable (isOpen_strictRegion _).measurableSet, stdGaussian_map]

end Mo414280

namespace Mo414280

open Finset
open scoped BigOperators

theorem dvd_add_mod_iff (p n j : ℕ) : p ∣ n % p + j ↔ p ∣ n + j := by
  have h₀ : n % p ≡ n [MOD p] := Nat.mod_mod n p
  have h := h₀.add (Nat.ModEq.refl j)
  exact ⟨fun h' => Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr h')),
    fun h' => Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr h'))⟩

theorem expect_dividesIndicator {p j : ℕ} (hp : 0 < p) (hj : j < p) :
    (𝔼 x : Fin p, dividesIndicator p j x.val) = (p : ℝ)⁻¹ := by
  let b : Fin p := ⟨(p - j) % p, Nat.mod_lt _ hp⟩
  have he (x : Fin p) : p ∣ x.val + j ↔ x = b := by
    rw [dvd_add_iff_modEq_sub hj.le, Fin.ext_iff]
    change x.val % p = (p - j) % p ↔ x.val = (p - j) % p
    rw [Nat.mod_eq_of_lt x.isLt]
  simp [dividesIndicator, he, NNRat.smul_def]

theorem expect_centeredIndicator {p j : ℕ} (hp : 0 < p) (hj : j < p) :
    (𝔼 x : Fin p, centeredIndicator p j x.val) = 0 := by
  let : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  simp only [centeredIndicator, expect_sub_distrib, Fintype.expect_const, expect_dividesIndicator hp hj, sub_self]

theorem expect_prod_dividesIndicator_ind {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset κ) (v : κ → ι) (j : ι → ℕ) {p : ℕ} (hp : 0 < p) (hj : ∀ i, j i < p) :
    (𝔼 x : (ι → Fin p), ∏ k ∈ S, dividesIndicator p (j (v k)) (x (v k)).val) =
      ((p : ℝ)⁻¹) ^ (S.image v).card := by
  classical
  let : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [expect_pi_product_fibers S v (fun _ i (a : Fin p) => dividesIndicator p (j i) a.val)]
  have he (i : ι) : (𝔼 a : Fin p, ∏ k ∈ S.filter (fun k => v k = i), dividesIndicator p (j i) a.val) =
      if i ∈ S.image v then (p : ℝ)⁻¹ else 1 := by
    by_cases hi : i ∈ S.image v
    · rw [if_pos hi, ← expect_dividesIndicator hp (hj i)]
      apply expect_congr rfl
      intro a _
      obtain ⟨k, hk, he⟩ := mem_image.mp hi
      have hpos : (S.filter (fun k => v k = i)).card ≠ 0 :=
        (card_pos.mpr ⟨k, mem_filter.mpr ⟨hk, he⟩⟩).ne'
      rw [prod_const]
      by_cases ha : p ∣ a.val + j i <;> simp [dividesIndicator, ha, zero_pow hpos]
    · rw [if_neg hi]
      have hz : S.filter (fun k => v k = i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        exact hi (mem_image.mpr ⟨k, (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩)
      simp [hz]
  simp_rw [he, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

theorem expect_prod_dividesIndicator_same {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset κ) (v : κ → ι) (j : ι → ℕ) {p : ℕ} (hp : 0 < p) (hj : ∀ i, j i < p)
    (hi : Function.Injective j) :
    (𝔼 x : Fin p, ∏ k ∈ S, dividesIndicator p (j (v k)) x.val) =
      if (S.image v).card ≤ 1 then ((p : ℝ)⁻¹) ^ (S.image v).card else 0 := by
  classical
  let : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  by_cases h : (S.image v).card ≤ 1
  · rw [if_pos h]
    by_cases hS : S.Nonempty
    · obtain ⟨k, hk⟩ := hS
      have hcard : (S.image v).card = 1 := by
        have := card_pos.mpr (show (S.image v).Nonempty from ⟨v k, mem_image_of_mem _ hk⟩)
        omega
      rw [hcard, pow_one, ← expect_dividesIndicator hp (hj (v k))]
      have hv (l : κ) (hl : l ∈ S) : v l = v k :=
        (card_le_one.mp h) _ (mem_image_of_mem v hl) _ (mem_image_of_mem v hk)
      apply expect_congr rfl
      intro a _
      have hS' : S.card ≠ 0 := (card_pos.mpr ⟨k, hk⟩).ne'
      have he : (∏ l ∈ S, dividesIndicator p (j (v l)) a.val) =
          (∏ _l ∈ S, dividesIndicator p (j (v k)) a.val) :=
        prod_congr rfl fun l hl => by rw [hv l hl]
      rw [he, prod_const]
      by_cases ha : p ∣ a.val + j (v k) <;> simp [dividesIndicator, ha, zero_pow hS']
    · simp [not_nonempty_iff_eq_empty.mp hS]
  · rw [if_neg h]
    apply expect_eq_zero
    intro a _
    by_contra ha
    have hall (k : κ) (hk : k ∈ S) : p ∣ a.val + j (v k) := by
      by_contra hn
      apply ha
      exact prod_eq_zero hk (by simp [dividesIndicator, hn])
    apply h
    apply card_le_one.mpr
    intro i hiS l hlS
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hiS
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hlS
    exact hi (shift_eq_of_dvd_add (hj _) (hj _) (hall _ hk) (hall _ hm))

theorem expect_centered_prod_expand {κ α : Type*} [Fintype α] [DecidableEq κ] (S : Finset κ)
    (f : κ → α → ℝ) (q : ℝ) :
    (𝔼 a : α, ∏ k ∈ S, (f k a - q)) =
      ∑ T ∈ S.powerset, (𝔼 a : α, ∏ k ∈ T, f k a) * (-q) ^ (S \ T).card := by
  classical
  simp_rw [sub_eq_add_neg, prod_add, prod_const, expect_sum_comm, expect_mul]

theorem expect_local_moment_compare {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset κ) (v : κ → ι) (j : ι → ℕ) {p : ℕ} (hp : 0 < p) (hj : ∀ i, j i < p)
    (hi : Function.Injective j) (hS : S.Nonempty) :
    let A := 𝔼 x : Fin p, ∏ k ∈ S, centeredIndicator p (j (v k)) x.val
    let B := 𝔼 x : (ι → Fin p), ∏ k ∈ S, centeredIndicator p 0 (x (v k)).val
    |A| ≤ (2 : ℝ) ^ S.card / p ∧ |B| ≤ (2 : ℝ) ^ S.card / p ∧
      |A - B| ≤ (2 : ℝ) ^ S.card / (p : ℝ) ^ 2 := by
  classical
  intro A B
  let q : ℝ := (p : ℝ)⁻¹
  have hq : 0 ≤ q := by positivity
  have hq' : q ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  let d (T : Finset κ) := (T.image v).card
  let c (T : Finset κ) := (-q) ^ (S \ T).card
  let U (T : Finset κ) := if d T ≤ 1 then q ^ d T else 0
  let V (T : Finset κ) := q ^ d T
  have ha : A = ∑ T ∈ S.powerset, U T * c T := by
    dsimp [A]
    simp_rw [centeredIndicator, expect_centered_prod_expand]
    simp only [U, d, q, c, expect_prod_dividesIndicator_same _ v j hp hj hi]
  have hb : B = ∑ T ∈ S.powerset, V T * c T := by
    dsimp [B]
    simp_rw [centeredIndicator, expect_centered_prod_expand]
    simp only [V, d, q, c, expect_prod_dividesIndicator_ind _ v (fun _ => 0) hp (fun _ => hp)]
  have hc (T : Finset κ) : |c T| ≤ 1 := by
    simp only [c, abs_pow, abs_neg, abs_of_nonneg hq]
    exact pow_le_one₀ hq hq'
  have hU (T : Finset κ) : 0 ≤ U T ∧ U T ≤ V T := by
    by_cases ht : d T ≤ 1 <;> simp [U, V, ht, pow_nonneg hq]
  have hUV (T : Finset κ) : |U T - V T| ≤ q ^ 2 := by
    by_cases ht : d T ≤ 1
    · simp [U, V, ht, pow_nonneg hq]
    · simp only [U, V, if_neg ht, zero_sub, abs_neg, abs_of_nonneg (pow_nonneg hq _)]
      exact pow_le_pow_of_le_one hq hq' (by omega)
  have hVc (T : Finset κ) : |V T * c T| ≤ q := by
    by_cases hT : T.Nonempty
    · obtain ⟨k, hk⟩ := hT
      have hd : 1 ≤ d T := card_pos.mpr ⟨v k, mem_image_of_mem _ hk⟩
      have hV : 0 ≤ V T := pow_nonneg hq _
      rw [abs_mul, abs_of_nonneg hV]
      exact (mul_le_mul_of_nonneg_left (hc T) hV).trans (by
        simp only [mul_one, V]
        simpa only [pow_one] using pow_le_pow_of_le_one hq hq' hd)
    · have hT' := not_nonempty_iff_eq_empty.mp hT
      have hSc : 1 ≤ S.card := card_pos.mpr hS
      simpa [hT', V, d, c, abs_pow, abs_of_nonneg hq] using
        (show q ^ S.card ≤ q from (pow_le_pow_of_le_one hq hq' hSc).trans_eq (pow_one _))
  have hconv : (2 : ℝ) ^ S.card / p = (2 : ℝ) ^ S.card * q := by rfl
  constructor
  · rw [ha, hconv]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ T ∈ S.powerset, q := by
        apply sum_le_sum
        intro T _
        rw [abs_mul, abs_of_nonneg (hU T).1]
        exact (mul_le_mul_of_nonneg_right (hU T).2 (abs_nonneg _)).trans
          (by simpa [abs_mul, abs_of_nonneg (pow_nonneg hq (d T)), V] using hVc T)
      _ = _ := by simp [nsmul_eq_mul]
  constructor
  · rw [hb, hconv]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun T _ => hVc T).trans_eq (by simp [nsmul_eq_mul]))
  · rw [ha, hb, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ T ∈ S.powerset, q ^ 2 := by
        apply sum_le_sum
        intro T _
        rw [← sub_mul, abs_mul]
        exact (mul_le_mul (hUV T) (hc T) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      _ = _ := by simp [q, nsmul_eq_mul, inv_pow, div_eq_mul_inv]

end Mo414280

namespace Mo414280

open Finset
open scoped BigOperators

theorem expect_model_monomial {κ : Type*} [Fintype κ]
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (u : κ → P) (j : κ → ℕ) :
    (𝔼 n : Fin (∏ p ∈ P, p), ∏ i, centeredIndicator (u i).val (j i) n.val) =
      ∏ p : P, 𝔼 x : Fin p.val,
        ∏ i ∈ univ.filter (fun i => u i = p), centeredIndicator p.val (j i) x.val := by
  let e := residueProductEquiv P hP
  calc
    _ = 𝔼 x : ((p : P) → Fin p.val), ∏ i, centeredIndicator (u i).val (j i) (x (u i)).val := by
      apply Fintype.expect_equiv e
      intro n
      apply prod_congr rfl
      intro i _
      change centeredIndicator (u i).val (j i) n.val =
        centeredIndicator (u i).val (j i) (n.val % (u i).val)
      simp [centeredIndicator, dividesIndicator, dvd_add_mod_iff]
    _ = _ := expect_pi_product_fibers univ u (fun i p (x : Fin p.val) => centeredIndicator p.val (j i) x.val)

theorem expect_independent_monomial {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (u : κ → P) (v : κ → ι) :
    (𝔼 n : (ι → Fin (∏ p ∈ P, p)), ∏ i, centeredIndicator (u i).val 0 (n (v i)).val) =
      ∏ p : P, 𝔼 x : (ι → Fin p.val),
        ∏ i ∈ univ.filter (fun i => u i = p), centeredIndicator p.val 0 (x (v i)).val := by
  let e := (Equiv.piCongrRight (fun _ : ι => residueProductEquiv P hP)).trans
    (Equiv.piComm (fun (_ : ι) (p : P) => Fin p.val))
  calc
    _ = 𝔼 x : ((p : P) → ι → Fin p.val), ∏ i, centeredIndicator (u i).val 0 (x (u i) (v i)).val := by
      apply Fintype.expect_equiv e
      intro n
      apply prod_congr rfl
      intro i _
      change centeredIndicator (u i).val 0 (n (v i)).val =
        centeredIndicator (u i).val 0 ((n (v i)).val % (u i).val)
      simp only [centeredIndicator, dividesIndicator, dvd_add_mod_iff]
    _ = _ := expect_pi_product_fibers univ u
      (fun i p (x : ι → Fin p.val) => centeredIndicator p.val 0 (x (v i)).val)

theorem expect_pow_centeredIndicator_ind_single {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (v : κ → ι) {p : ℕ} (hp : 0 < p) (k : κ) :
    (𝔼 x : (ι → Fin p), ∏ l ∈ ({k} : Finset κ), centeredIndicator p 0 (x (v l)).val) = 0 := by
  classical
  let : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [expect_pi_product_fibers {k} v (fun _ i (a : Fin p) => centeredIndicator p 0 a.val)]
  refine prod_eq_zero (mem_univ (v k)) ?_
  simpa [filter_singleton] using expect_centeredIndicator hp hp

theorem abs_model_monomial_sub_independent_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {H : ℝ} (hH : 0 < H)
    (hpH : ∀ p ∈ P, H ≤ (p : ℝ)) (hp₃ : ∀ p ∈ P, 3 ≤ p)
    (j : ι → ℕ) (hj : ∀ i p, p ∈ P → j i < p) (hi : Function.Injective j)
    {k : ℕ} (u : Fin k → P) (v : Fin k → ι) :
    |(𝔼 n : Fin (∏ p ∈ P, p), ∏ i, centeredIndicator (u i).val (j (v i)) n.val) -
      (𝔼 n : (ι → Fin (∏ p ∈ P, p)), ∏ i, centeredIndicator (u i).val 0 (n (v i)).val)| ≤
      ((k : ℝ) / H) * (2 : ℝ) ^ k *
        ∏ p : P, 𝔼 x : Fin p.val, (threePoint p.val x) ^ (univ.filter (fun i => u i = p)).card := by
  classical
  rw [expect_model_monomial hP u, expect_independent_monomial hP u v]
  let S (p : P) := (univ : Finset (Fin k)).filter (fun i => u i = p)
  let A (p : P) := 𝔼 x : Fin p.val, ∏ i ∈ S p, centeredIndicator p.val (j (v i)) x.val
  let B (p : P) := 𝔼 x : (ι → Fin p.val), ∏ i ∈ S p, centeredIndicator p.val 0 (x (v i)).val
  let G (p : P) := 𝔼 x : Fin p.val, (threePoint p.val x) ^ (S p).card
  let w (p : P) := (2 : ℝ) ^ (S p).card * G p
  let c (p : P) := if (S p).Nonempty then H⁻¹ else 0
  have hLoc (p : P) : |A p| ≤ w p ∧ |B p| ≤ w p ∧ |A p - B p| ≤ c p * w p := by
    have hp := (hP p.val p.prop).pos
    let : Nonempty (Fin p.val) := ⟨⟨0, hp⟩⟩
    let : Nonempty (ι → Fin p.val) := ⟨fun _ => ⟨0, hp⟩⟩
    rcases lt_trichotomy (S p).card 1 with hz | h₁ | h₂
    · have he : S p = ∅ := card_eq_zero.mp (by omega)
      simp [A, B, w, c, G, he]
    · obtain ⟨i, hiS⟩ := card_eq_one.mp h₁
      have hA : A p = 0 := by
        simpa [A, hiS] using expect_centeredIndicator hp (hj (v i) p.val p.prop)
      have hB : B p = 0 := by
        simpa only [B, hiS] using expect_pow_centeredIndicator_ind_single v hp i
      have hG : G p = 0 := by simpa [G, h₁] using expect_threePoint_first (hp₃ _ p.prop)
      simp [hA, hB, w, hG]
    · have hS : (S p).Nonempty := card_pos.mp (by omega)
      have h := expect_local_moment_compare (S p) v j hp (fun i => hj i _ p.prop) hi hS
      have hG : (p.val : ℝ)⁻¹ ≤ G p := inv_le_expect_threePoint_pow (hp₃ _ p.prop) h₂
      have hW : (2 : ℝ) ^ (S p).card / (p.val : ℝ) ≤ w p :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      refine ⟨h.1.trans hW, h.2.1.trans hW, h.2.2.trans ?_⟩
      have hI : (p.val : ℝ)⁻¹ ≤ H⁻¹ :=
        inv_anti₀ hH (hpH _ p.prop)
      calc
        _ = ((2 : ℝ) ^ (S p).card / (p.val : ℝ)) * (p.val : ℝ)⁻¹ := by
          simp only [div_eq_mul_inv, pow_two, mul_inv_rev, mul_assoc]
        _ ≤ w p * H⁻¹ := mul_le_mul hW hI (by positivity)
          ((by positivity : 0 ≤ (2 : ℝ) ^ (S p).card / (p.val : ℝ)).trans hW)
        _ = _ := by simp [c, hS, mul_comm]
  have hW₀ : 0 ≤ ∏ p, w p := prod_nonneg fun p _ => (abs_nonneg _).trans (hLoc p).1
  have hC : (∑ p, c p) ≤ (k : ℝ) / H := by
    have hc' : (univ : Finset P).filter (fun p => (S p).Nonempty) = (univ : Finset (Fin k)).image u := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_image, S, Finset.Nonempty]
    simp only [c, ← sum_filter, hc', sum_const, nsmul_eq_mul, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (card_image_le.trans_eq (show (univ : Finset (Fin k)).card = k by simp))
  have hcard : ∑ p : P, (S p).card = k := by
    rw [← card_eq_sum_card_fiberwise (f := u) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
    simp
  calc
    _ ≤ (∑ p, c p) * ∏ p, w p :=
      abs_prod_sub_prod_le_weight univ A B w c (fun p _ => (hLoc p).1) (fun p _ => (hLoc p).2.1)
        (fun p _ => by dsimp [c]; split <;> positivity) (fun p _ => (hLoc p).2.2)
    _ ≤ ((k : ℝ) / H) * ∏ p, w p := mul_le_mul_of_nonneg_right hC hW₀
    _ = _ := by rw [show (∏ p, w p) = (2 : ℝ) ^ k * ∏ p, G p by
                    simp only [w, prod_mul_distrib, prod_pow_eq_pow_sum, hcard], mul_assoc]

theorem abs_centered_model_sub_independent_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {H : ℝ} (hH : 0 < H)
    (hpH : ∀ p ∈ P, H ≤ (p : ℝ)) (hp₃ : ∀ p ∈ P, 3 ≤ p)
    (j : ι → ℕ) (hj : ∀ i p, p ∈ P → j i < p) (hi : Function.Injective j)
    {k : ℕ} (v : Fin k → ι) :
    |intervalMean (∏ p ∈ P, p) (fun n => ∏ i, centeredCount P (j (v i)) n) -
      (𝔼 n : (ι → Fin (∏ p ∈ P, p)), ∏ i, centeredCount P 0 (n (v i)).val)| ≤
      ((k : ℝ) / H) * (2 : ℝ) ^ k *
        (𝔼 x : ((p : P) → Fin p.val), (∑ p : P, threePoint p.val (x p)) ^ k) := by
  classical
  rw [intervalMean_eq_expect]
  have he (j n : ℕ) : centeredCount P j n = ∑ p : P, centeredIndicator p.val j n :=
    (sum_coe_sort P fun p => centeredIndicator p j n).symm
  have he₁ (n : Fin (∏ p ∈ P, p)) : (∏ i, centeredCount P (j (v i)) n.val) =
      ∑ u : Fin k → P, ∏ i, centeredIndicator (u i).val (j (v i)) n.val := by
    simp_rw [he]
    exact Fintype.prod_sum _
  have he₂ (n : ι → Fin (∏ p ∈ P, p)) : (∏ i, centeredCount P 0 (n (v i)).val) =
      ∑ u : Fin k → P, ∏ i, centeredIndicator (u i).val 0 (n (v i)).val := by
    simp_rw [he]
    exact Fintype.prod_sum _
  simp_rw [he₁, he₂, expect_sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [expect_sum_pow_eq_sum_fibers, mul_sum]
  exact sum_le_sum fun u _ => abs_model_monomial_sub_independent_le hP hH hpH hp₃ j hj hi u v

end Mo414280

namespace Mo414280

open Finset Filter Topology MeasureTheory ProbabilityTheory

def direction (up : Bool) : ℕ → ℕ → Prop := if up then (· < ·) else (· > ·)

noncomputable def directionalForm (up : Bool) (k : ℕ) (i : Fin k) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ :=
  if up then adjacentForm k i else -adjacentForm k i

noncomputable def rate (k : ℕ) : ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))).real (strictRegion (adjacentForm k))

theorem rate_nonneg (k : ℕ) : 0 ≤ rate k := ENNReal.toReal_nonneg

theorem logDivCount_lt_iff {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    logDivCount m < logDivCount n ↔ divisorCount m < divisorCount n := by
  have hmono : StrictMonoOn (Real.logb 2) (Set.Ioi 0) :=
    Real.strictMonoOn_logb (by norm_num)
  have hpos (k : ℕ) (hk : k ≠ 0) : (0 : ℝ) < divisorCount k := by
    exact_mod_cast divisorCount_pos hk
  rw [logDivCount, logDivCount, hmono.lt_iff_lt (hpos m hm) (hpos n hn), Nat.cast_lt]

theorem mem_strictRegion_iff_follows (up : Bool) (k N n : ℕ) (hs : 0 < fullMass N) :
    WithLp.toLp 2 (fun i : Fin (k + 1) =>
      normalizedLogCount N (n + (i.val + 1))) ∈ strictRegion (directionalForm up k) ↔
        follows divisorCount (direction up) (n + 1) k := by
  have hs' := Real.sqrt_pos.2 hs
  have hlt (m l : ℕ) (hm : m ≠ 0) (hl : l ≠ 0) :
      normalizedLogCount N m < normalizedLogCount N l ↔ divisorCount m < divisorCount l := by
    rw [normalizedLogCount, normalizedLogCount, div_lt_div_iff_of_pos_right hs',
      sub_lt_sub_iff_right, logDivCount_lt_iff hm hl]
  let x := WithLp.toLp 2 (fun i : Fin (k + 1) => normalizedLogCount N (n + (i.val + 1)))
  have he (i : Fin k) : 0 < directionalForm up k i x ↔
      direction up (divisorCount (n + 1 + i.val)) (divisorCount (n + 1 + i.val + 1)) := by
    cases up
    · simp only [directionalForm, Bool.false_eq_true, if_false, neg_apply,
        Left.neg_pos_iff, adjacentForm_apply, sub_lt_iff_lt_add, zero_add, direction, gt_iff_lt]
      change normalizedLogCount N (n + (i.val + 1 + 1)) < normalizedLogCount N (n + (i.val + 1)) ↔ _
      rw [hlt (n + (i.val + 1 + 1)) (n + (i.val + 1)) (by omega) (by omega)]
      simp only [Nat.add_assoc, Nat.add_comm (1 : ℕ) (i.val)]
    · simp only [directionalForm, if_true, adjacentForm_apply, sub_pos, direction]
      change normalizedLogCount N (n + (i.val + 1)) < normalizedLogCount N (n + (i.val + 1 + 1)) ↔ _
      rw [hlt (n + (i.val + 1)) (n + (i.val + 1 + 1)) (by omega) (by omega)]
      simp only [Nat.add_assoc, Nat.add_comm (1 : ℕ) (i.val)]
  change x ∈ _ ↔ _
  rw [strictRegion, Set.mem_iInter]
  simp only [Set.mem_ofPred_eq, he]
  exact ⟨fun h j hj => h ⟨j, hj⟩, fun h i => h i.val i.isLt⟩

theorem tendsto_frequency_direction (up : Bool) (k : ℕ) :
    Tendsto (fun N => frequency divisorCount (direction up) N k) atTop (𝓝 (rate k)) := by
  classical
  let ι := Fin (k + 1)
  let j (i : ι) := i.val + 1
  let μs := empiricalVectorLaw j
  let μ := stdGaussianProb ι
  let S := strictRegion (directionalForm up k)
  have hμ : Tendsto μs atTop (𝓝 μ) := by
    apply tendsto_empiricalVectorLaw_of_char.{0, 0}
    intro t
    exact tendsto_char_normalizedLogCount j (fun _ => Nat.succ_pos _)
      (fun i l h => Fin.ext (Nat.add_right_cancel h)) t
  have hS : (μ : Measure (EuclideanSpace ℝ ι)) (frontier S) = 0 :=
    gaussian_frontier_strictRegion_null _ fun i => by
      cases up <;> simpa [directionalForm] using adjacentForm_ne_zero k i
  have hP := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hS
  have hx : Tendsto (fun N => (μs N : Measure (EuclideanSpace ℝ ι)).real S) atTop
      (𝓝 ((μ : Measure (EuclideanSpace ℝ ι)).real S)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hP
  have hrate : (μ : Measure _).real S = rate k := by
    cases up
    · exact gaussian_strictRegion_neg k
    · rfl
  rw [hrate] at hx
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), tendsto_fullMass.eventually_gt_atTop 0] with N hN hs
  change (empiricalLaw N (fun n => WithLp.toLp 2 (fun i : Fin (k + 1) =>
    normalizedLogCount N (n.val + (i.val + 1)))) : Measure _).real S = _
  rw [empiricalLaw_measureReal hN (fun n => WithLp.toLp 2 (fun i : Fin (k + 1) =>
    normalizedLogCount N (n + (i.val + 1)))) (S := S) (isOpen_strictRegion _).measurableSet]
  unfold intervalMean frequency
  congr 1
  apply sum_congr rfl
  intro n _
  dsimp only [S]
  rw [mem_strictRegion_iff_follows up k N n hs]

end Mo414280

namespace Mo414280

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

theorem logDivCount_nonneg (n : ℕ) : 0 ≤ logDivCount n := by
  by_cases h : n = 0
  · simp [h, logDivCount, divisorCount]
  · exact (Nat.cast_nonneg _).trans (divisorCount_log_bounds h).1

theorem logRemainder_pow_sum_le (D k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N H y j : ℕ}, 0 < N → 1 < y → 2 * N + 3 ≤ y ^ D →
      0 < j → j ≤ N + 4 →
      intervalMean N (fun n => (logRemainder (primesIn H y) (n + j)) ^ k) ≤
        C * (1 + reciprocalMass (primesIn 0 H)) ^ k := by
  let A := (k.factorial : ℝ) / (Real.log (3 / 2 : ℝ)) ^ k *
    Real.exp (∑' p : ℕ, 2 / (p : ℝ) ^ 2)
  let B := (k.factorial : ℝ) * Real.exp 2
  let C : ℝ := (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) * (A + B) + (D : ℝ) ^ k)
  have hA : 0 ≤ A := by
    have : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp [A]
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨5 * C, by positivity, ?_⟩
  intro N H y j hN hy hM hj hj'
  let M := 2 * N + 3
  let b := 1 + reciprocalMass (primesIn 0 H)
  let f n := (logRemainder (primesIn H y) n) ^ k
  let z n := logDivCount n - (ω n : ℝ)
  let c n := (countPrimesIn (primesIn 0 H) n : ℝ)
  have hb : 1 ≤ b := by have := reciprocalMass_nonneg (primesIn 0 H); dsimp [b]; linarith
  have hb' : 1 ≤ b ^ k := one_le_pow₀ hb
  have hz (n : ℕ) (hn : n ∈ Ioc 0 M) : 0 ≤ z n :=
    sub_nonneg.mpr (divisorCount_log_bounds (mem_Ioc.mp hn).1.ne').1
  have hf (n : ℕ) (hn : n ∈ Ioc 0 M) : 0 ≤ logRemainder (primesIn H y) n :=
    logRemainder_nonneg (fun _ hp => (mem_filter.mp hp).2) (mem_Ioc.mp hn).1.ne'
  have hterm (n : ℕ) (hn : n ∈ Ioc 0 M) :
      f n ≤ (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) * (z n ^ k + c n ^ k) + (D : ℝ) ^ k) := by
    have hc : 0 ≤ c n := by dsimp [c]; positivity
    have he := logRemainder_le (H := H) (mem_Ioc.mp hn).1.ne' hy ((mem_Ioc.mp hn).2.trans hM)
    calc
      _ ≤ (z n + c n + D) ^ k := pow_le_pow_left₀ (hf n hn) he k
      _ ≤ _ := (add_pow_le (add_nonneg (hz n hn) hc) (by positivity : 0 ≤ (D : ℝ)) k).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (add_pow_le (hz n hn) hc k) _) (by positivity))
  have hZ : ∑ n ∈ Ioc 0 M, z n ^ k ≤ M * A := sum_logDivisorCorrection_pow_le k M
  have hC' : ∑ n ∈ Ioc 0 M, c n ^ k ≤ (M : ℝ) * (B * b ^ k) := by
    have he := sum_countPrimesIn_pow_le (primesIn 0 H) (fun _ hp => (mem_filter.mp hp).2) M k
    exact he.trans_eq (by dsimp [B, b]; ring)
  have hsum : ∑ n ∈ Ioc 0 M, f n ≤ (M : ℝ) * (C * b ^ k) := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 M, (2 : ℝ) ^ (k - 1) *
          ((2 : ℝ) ^ (k - 1) * (z n ^ k + c n ^ k) + (D : ℝ) ^ k) :=
        sum_le_sum hterm
      _ = (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) *
          ((∑ n ∈ Ioc 0 M, z n ^ k) + ∑ n ∈ Ioc 0 M, c n ^ k) + M * (D : ℝ) ^ k) := by
        simp only [← mul_sum, sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) *
          (M * A + M * (B * b ^ k)) + M * (D : ℝ) ^ k) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hZ hC') (by positivity)) _) (by positivity)
      _ ≤ (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) *
          (M * (A * b ^ k) + M * (B * b ^ k)) + M * ((D : ℝ) ^ k * b ^ k)) := by
        have h₁ : (M : ℝ) * A ≤ M * (A * b ^ k) := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right hA hb') (by positivity)
        have h₂ : (M : ℝ) * (D : ℝ) ^ k ≤ M * ((D : ℝ) ^ k * b ^ k) := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by positivity) hb') (by positivity)
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left h₁ _) (by positivity)) h₂) (by positivity)
      _ = _ := by dsimp [C]; ring
  unfold intervalMean
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  apply (div_le_iff₀ hNr).mpr
  have hMp : N + j ≤ M + 1 := by dsimp [M]; omega
  have hMN : (M : ℝ) ≤ 5 * N := by exact_mod_cast (show M ≤ 5 * N by dsimp [M]; omega)
  calc
    (∑ n ∈ range N, f (n + j)) ≤ ∑ n ∈ Ioc 0 M, f n :=
      sum_range_shift_le hj hMp (fun n hn => pow_nonneg (hf n hn) _)
    _ ≤ (M : ℝ) * (C * b ^ k) := hsum
    _ ≤ 5 * N * (C * b ^ k) := mul_le_mul_of_nonneg_right hMN
      (mul_nonneg hC (zero_le_one.trans hb'))
    _ = _ := by ring

theorem divisorFactorizationTwo_le_log {n : ℕ} (hn : n ≠ 0) :
    ((divisorCount n).factorization 2 : ℝ) ≤ logDivCount n := by
  have hpos := divisorCount_pos hn
  let v := (divisorCount n).factorization 2
  have hd : (2 : ℕ) ^ v ∣ divisorCount n := by
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos.ne']
  have hv : (2 : ℝ) ^ v ≤ (divisorCount n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hpos hd
  simpa [logDivCount, Real.logb_pow] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 2 ^ v) hv

theorem sum_factorization_add_one_pow_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ,
      ∑ n ∈ Ioc 0 M, (((divisorCount n).factorization 2 : ℝ) + 1) ^ k ≤
        (M : ℝ) * (C * (1 + reciprocalMass (primesIn 0 M)) ^ k) := by
  let A := (k.factorial : ℝ) / (Real.log (3 / 2 : ℝ)) ^ k *
    Real.exp (∑' p : ℕ, 2 / (p : ℝ) ^ 2)
  let B := (k.factorial : ℝ) * Real.exp 2
  let C := (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) * (A + B) + 1)
  have hA : 0 ≤ A := by
    have : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp [A]
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C, by dsimp [C]; positivity, fun M => ?_⟩
  let b := 1 + reciprocalMass (primesIn 0 M)
  have hb : 1 ≤ b ^ k := one_le_pow₀ (by
    have := reciprocalMass_nonneg (primesIn 0 M)
    dsimp [b]
    linarith)
  let z n := logDivCount n - (ω n : ℝ)
  have hZ : ∑ n ∈ Ioc 0 M, z n ^ k ≤ M * A := sum_logDivisorCorrection_pow_le k M
  have hω : ∑ n ∈ Ioc 0 M, (ω n : ℝ) ^ k ≤ (M : ℝ) * (B * b ^ k) :=
    (sum_omega_pow_le M k).trans_eq (by dsimp [B, b]; ring)
  have hM : (M : ℝ) ≤ M * b ^ k := le_mul_of_one_le_right (by positivity) hb
  calc
    _ ≤ ∑ n ∈ Ioc 0 M, (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) * (z n ^ k + (ω n : ℝ) ^ k) + 1) := by
      apply sum_le_sum
      intro n hn
      have hn0 := (mem_Ioc.mp hn).1.ne'
      have hz : 0 ≤ z n := sub_nonneg.mpr (divisorCount_log_bounds hn0).1
      refine (pow_le_pow_left₀ (by positivity) (add_le_add_left (divisorFactorizationTwo_le_log hn0) _) k).trans ?_
      rw [show logDivCount n = z n + (ω n : ℝ) by dsimp [z]; ring]
      exact (add_pow_le (add_nonneg hz (by positivity)) (by norm_num : 0 ≤ (1 : ℝ)) k).trans (by
        rw [one_pow]
        exact mul_le_mul_of_nonneg_left (add_le_add_left (add_pow_le hz (by positivity) k) _) (by positivity))
    _ = (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) *
        ((∑ n ∈ Ioc 0 M, z n ^ k) + ∑ n ∈ Ioc 0 M, (ω n : ℝ) ^ k) + M) := by
      simp only [← mul_sum, sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
    _ ≤ (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (k - 1) *
        (M * (A * b ^ k) + M * (B * b ^ k)) + M * b ^ k) := by
      have hA' := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hA hb) (show 0 ≤ (M : ℝ) by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (hZ.trans hA') hω) (by positivity)) hM) (by positivity)
    _ = _ := by dsimp [C, b]; ring

theorem intervalMean_sq_run_le {r : ℕ → ℕ → Prop}
    (hne : ∀ i, (failures divisorCount r i).Nonempty)
    (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) (hirr : ∀ x, ¬r x x)
    (hlen : ∀ n, length divisorCount r n ≤ n + 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N →
      intervalMean N (fun n => (length divisorCount r (n + 1) : ℝ) ^ 2) ≤
        C * (1 + fullMass N) ^ 4 := by
  obtain ⟨A, hA, hAv⟩ := sum_factorization_add_one_pow_le 8
  obtain ⟨B, hB⟩ := sum_oddPart_pow_le 8
  let D := (2 : ℝ) ^ 7 * (B + 1)
  have hB₀ : 0 ≤ B := by
    have hh := hB 1
    simp only [Nat.cast_one, one_mul] at hh
    exact (sum_nonneg fun _ _ => by positivity).trans hh
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let K := Real.sqrt (A * D)
  let C := weightBound ^ 2 * (divisorWeight (divisorCount 0) ^ 2 + 5 * K)
  refine ⟨C, by dsimp [C, K]; positivity, fun {N} hN => ?_⟩
  let M := 2 * N + 3
  let b := 1 + fullMass N
  let f (n : ℕ) := ((divisorCount n).factorization 2 : ℝ) + 1
  let g (n : ℕ) := ((ordCompl[2] (divisorCount n) : ℕ) : ℝ) + 1
  have hb₁ : 1 ≤ b := by
    dsimp [b, fullMass]
    linarith [reciprocalMass_nonneg (primesIn 0 M)]
  have hb : 0 ≤ b := zero_le_one.trans hb₁
  have hG : ∑ n ∈ Ioc 0 M, g n ^ 8 ≤ (M : ℝ) * D := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 M, (2 : ℝ) ^ 7 * ((((ordCompl[2] (divisorCount n) : ℕ) : ℝ)) ^ 8 + 1) := by
        exact sum_le_sum fun n _ => by simpa [g] using
          (add_pow_le (show 0 ≤ ((ordCompl[2] (divisorCount n) : ℕ) : ℝ) by positivity)
            (show 0 ≤ (1 : ℝ) by positivity) 8)
      _ ≤ _ := by
        simp only [← mul_sum, sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
        dsimp [D]
        rw [show (M : ℝ) * (2 ^ 7 * (B + 1)) = 2 ^ 7 * ((M : ℝ) * B + M) by ring]
        exact mul_le_mul_of_nonneg_left (add_le_add_left (hB M) _) (by positivity)
  have hF : ∑ n ∈ Ioc 0 M, f n ^ 8 ≤ (M : ℝ) * (A * b ^ 8) := hAv M
  have hw : ∑ n ∈ Ioc 0 M, divisorWeight (divisorCount n) ^ 2 ≤ (M : ℝ) * (K * b ^ 4) := by
    apply (sq_le_sq₀ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).mp
    have hCS := sum_mul_sq_le_sq_mul_sq (Ioc 0 M) (fun n => f n ^ 4) (fun n => g n ^ 4)
    have h₁ : ∀ n, divisorWeight (divisorCount n) ^ 2 = f n ^ 4 * g n ^ 4 := by
      intro n
      simp only [divisorWeight, f, g, mul_pow, ← pow_mul]
    have h₂ : (∑ n ∈ Ioc 0 M, divisorWeight (divisorCount n) ^ 2) ^ 2 ≤
        (∑ n ∈ Ioc 0 M, f n ^ 8) * (∑ n ∈ Ioc 0 M, g n ^ 8) := by
      simpa only [h₁, ← pow_mul] using hCS
    refine h₂.trans ((mul_le_mul hF hG (by positivity) (by positivity)).trans_eq ?_)
    simp only [mul_pow, K, Real.sq_sqrt (mul_nonneg hA hD), ← pow_mul]
    ring
  let W := fun n => divisorWeight (divisorCount n) ^ 2
  have hr : (∑ n ∈ range M, W n) ≤ W 0 + (M : ℝ) * (K * b ^ 4) := by
    have hs : range M ⊆ insert 0 (Ioc 0 M) := by
      intro n hn
      have h := mem_range.mp hn
      simp only [mem_insert, mem_Ioc]
      omega
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by dsimp [W]; positivity)).trans ?_
    rw [sum_insert (by simp)]
    exact add_le_add_right hw _
  have hMN : (M : ℝ) ≤ 5 * N := by exact_mod_cast (show M ≤ 5 * N by dsimp [M]; omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hb₄ : 1 ≤ b ^ 4 := one_le_pow₀ hb₁
  unfold intervalMean
  apply (div_le_iff₀ hNr).mpr
  calc
    _ ≤ weightBound ^ 2 * ∑ n ∈ range M, W n := sum_sq_divisorRun_le N hne htrans hirr hlen
    _ ≤ weightBound ^ 2 * (W 0 + M * (K * b ^ 4)) :=
      mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ ≤ weightBound ^ 2 * ((N : ℝ) * (W 0 * b ^ 4) + 5 * N * (K * b ^ 4)) := by
      have h1 : W 0 ≤ (N : ℝ) * (W 0 * b ^ 4) := calc
        _ ≤ W 0 * b ^ 4 := le_mul_of_one_le_right (by dsimp [W]; positivity) hb₄
        _ ≤ _ := le_mul_of_one_le_left (by dsimp [W]; positivity)
          (by exact_mod_cast (show 1 ≤ N by omega))
      exact mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_right hMN
        (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hb _)))) (sq_nonneg _)
    _ = _ := by dsimp [C, W, b]; ring

end Mo414280

namespace Mo414280

open Finset
open scoped BigOperators

theorem expect_sum_threePoint_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 3 ≤ p i) (s : ℝ) (hs : 1 ≤ s)
    (hmass : (∑ i, (p i : ℝ)⁻¹) ≤ s) (k : ℕ) :
    (𝔼 x : (∀ i, Fin (p i)), (∑ i, threePoint (p i) (x i)) ^ k) ≤
      (k.factorial : ℝ) * (2 * Real.sqrt s) ^ k * (2 * Real.exp 6) := by
  let d := 2 * Real.sqrt s
  let t := d⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 0 < t := inv_pos.mpr hd
  have hts : t ^ 2 * s = 1 / 4 := by
    dsimp [t, d]
    rw [inv_pow, mul_pow, Real.sq_sqrt (by linarith)]
    field_simp
    norm_num
  have ht' : t ≤ 1 / 2 := by
    have hs' : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs
    dsimp [t]
    rw [one_div]
    exact (inv_le_inv₀ hd (by norm_num : (0 : ℝ) < 2)).mpr (by dsimp [d]; linarith)
  have hb (b : ℝ) (hb : b = t ∨ b = -t) :
      (𝔼 x : (∀ i, Fin (p i)), Real.exp (b * ∑ i, threePoint (p i) (x i))) ≤ Real.exp 6 := by
    have hab : |b| ≤ 1 / 2 := by rcases hb with rfl | rfl <;> simpa [abs_of_pos ht] using ht'
    refine (expect_exp_sum_threePoint_le p hp b hab).trans (Real.exp_le_exp.mpr ?_)
    have he : b ^ 2 = t ^ 2 := by rcases hb with rfl | rfl <;> simp
    rw [he]
    calc
      _ ≤ 6 * t ^ 2 * s := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = 6 * (t ^ 2 * s) := mul_assoc ..
      _ ≤ _ := by rw [hts]; norm_num
  have hbound := expect_abs_pow_le_exp (fun x : (∀ i, Fin (p i)) => ∑ i, threePoint (p i) (x i))
    ht k (hb t (Or.inl rfl)) (hb (-t) (Or.inr rfl))
  refine (expect_le_expect (fun x _ => ?_)).trans (hbound.trans_eq ?_)
  · rw [← abs_pow]
    exact le_abs_self _
  · simp only [t, inv_pow, div_inv_eq_mul, d]

noncomputable def normalizedCenter (P : Finset ℕ) (s : ℝ) (j n : ℕ) : ℝ :=
  centeredCount P j n / Real.sqrt s

theorem abs_expect_mixed_normalized_compare {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {H s : ℝ} (hH : 0 < H) (hs : 1 ≤ s)
    (hMass : reciprocalMass P ≤ s) (hpH : ∀ p ∈ P, H ≤ (p : ℝ)) (hp₃ : ∀ p ∈ P, 3 ≤ p)
    (j : ι → ℕ) (hj : ∀ i p, p ∈ P → j i < p) (hi : Function.Injective j)
    {k N : ℕ} (hN : 0 < N) (v : Fin k → ι) :
    |(𝔼 n : Fin N, ∏ i, normalizedCenter P s (j (v i)) n.val) -
      (𝔼 n : (ι → Fin (∏ p ∈ P, p)), ∏ i, normalizedCenter P s 0 (n (v i)).val)| ≤
      (2 * (P.card : ℝ)) ^ k / N + (((k : ℝ) * (4 : ℝ) ^ k * k.factorial) * (2 * Real.exp 6)) / H := by
  classical
  let M := ∏ p ∈ P, p
  let A := intervalMean N (fun n => ∏ i, centeredCount P (j (v i)) n)
  let B := intervalMean M (fun n => ∏ i, centeredCount P (j (v i)) n)
  let C := 𝔼 n : (ι → Fin M), ∏ i, centeredCount P 0 (n (v i)).val
  let D := (Real.sqrt s) ^ k
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₁ : 1 ≤ D := one_le_pow₀ (Real.one_le_sqrt.mpr hs)
  have hprod (z : Fin k → ℝ) : (∏ i, z i / Real.sqrt s) = (∏ i, z i) / D := by
    rw [prod_div_distrib, prod_const]
    simp [D]
  have ha : (𝔼 n : Fin N, ∏ i, normalizedCenter P s (j (v i)) n.val) = A / D := by
    dsimp only [A]
    rw [intervalMean_eq_expect, expect_div]
    exact expect_congr rfl fun n _ => hprod _
  have hc : (𝔼 n : (ι → Fin M), ∏ i, normalizedCenter P s 0 (n (v i)).val) = C / D := by
    rw [expect_div]
    exact expect_congr rfl fun n _ => hprod _
  rw [ha, hc, ← sub_div, abs_div, abs_of_pos hD]
  change |A - C| / D ≤ _
  have hAB := intervalMean_mixed_compare (j ∘ v) P N hN hP (fun i p hp => hj (v i) p hp)
  have hBC := abs_centered_model_sub_independent_le hP hH hpH hp₃ j hj hi v
  have hB := expect_sum_threePoint_pow_le (fun p : P => p.val) (fun p => hp₃ _ p.prop) s hs
    (by rw [sum_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹)]; exact hMass) k
  have hBC' : |B - C| / D ≤ (((k : ℝ) * (4 : ℝ) ^ k * k.factorial) * (2 * Real.exp 6)) / H := by
    apply (div_le_iff₀ hD).mpr
    refine hBC.trans ((mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq ?_)
    dsimp only [D]
    rw [mul_pow, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
    ring
  have hAB' : |A - B| / D ≤ (2 * (P.card : ℝ)) ^ k / N :=
    (div_le_self (abs_nonneg _) hD₁).trans hAB
  calc
    _ ≤ (|A - B| + |B - C|) / D := div_le_div_of_nonneg_right (abs_sub_le A B C) hD.le
    _ ≤ _ := by rw [add_div]; exact add_le_add hAB' hBC'

theorem expect_model_center_zero {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (𝔼 n : Fin (∏ p ∈ P, p), centeredCount P 0 n.val) = 0 := by
  simp only [centeredCount, expect_sum_comm]
  apply sum_eq_zero
  intro p hp
  let u : Unit → P := fun _ => ⟨p, hp⟩
  have h := expect_model_monomial hP u (fun _ => 0)
  have hM (q : P) : 0 < q.val := (hP _ q.prop).pos
  have he : (∏ q : P, 𝔼 x : Fin q.val,
      ∏ i ∈ univ.filter (fun i => u i = q), centeredIndicator q.val 0 x.val) = 0 := by
    apply prod_eq_zero (mem_univ (u ()))
    simpa using expect_centeredIndicator (hM (u ())) (hM (u ()))
  simpa [u, h] using h.trans he

theorem expect_centeredIndicator_sq {p : ℕ} (hp : 0 < p) :
    (𝔼 n : Fin p, (centeredIndicator p 0 n.val) ^ 2) =
      (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) := by
  let q : ℝ := (p : ℝ)⁻¹
  let : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have he (n : Fin p) : centeredIndicator p 0 n.val ^ 2 =
      (1 - 2 * q) * dividesIndicator p 0 n.val + q ^ 2 := by
    by_cases hn : p ∣ n.val <;> simp [centeredIndicator, dividesIndicator, q, hn] <;> ring
  simp_rw [he, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_dividesIndicator hp hp]
  dsimp [q]
  ring

theorem expect_model_center_cross {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (p q : P) :
    (𝔼 n : Fin (∏ p ∈ P, p), centeredIndicator p.val 0 n.val * centeredIndicator q.val 0 n.val) =
      if p = q then (p.val : ℝ)⁻¹ * (1 - (p.val : ℝ)⁻¹) else 0 := by
  classical
  let u (i : Fin 2) := if i = 0 then p else q
  have he := expect_model_monomial hP u (fun _ => 0)
  rw [show (fun n : Fin (∏ p ∈ P, p) => ∏ i, centeredIndicator (u i).val 0 n.val) =
    (fun n => centeredIndicator p.val 0 n.val * centeredIndicator q.val 0 n.val) by
      funext n; simp [u, Fin.prod_univ_two]] at he
  rw [he]
  have hpos (r : P) : 0 < r.val := (hP _ r.prop).pos
  by_cases h : p = q
  · subst q
    rw [if_pos rfl]
    have hu (r : P) : univ.filter (fun i => u i = r) = if p = r then univ else ∅ := by
      ext i
      simp [u]
    simp only [hu]
    rw [prod_eq_single p]
    · simpa [Fin.prod_univ_two, pow_two] using expect_centeredIndicator_sq (hpos p)
    · intro r _ hr
      let : Nonempty (Fin r.val) := ⟨⟨0, hpos r⟩⟩
      simp [Ne.symm hr]
    · simp
  · rw [if_neg h]
    apply prod_eq_zero (mem_univ p)
    have hu : univ.filter (fun i => u i = p) = {0} := by
      ext i
      fin_cases i <;> simp [u, Ne.symm h]
    simpa [hu] using expect_centeredIndicator (hpos p) (hpos p)

theorem expect_model_center_sq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (𝔼 n : Fin (∏ p ∈ P, p), (centeredCount P 0 n.val) ^ 2) =
      ∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) := by
  classical
  have he (n : ℕ) : centeredCount P 0 n ^ 2 =
      ∑ p : P, ∑ q : P, centeredIndicator p.val 0 n * centeredIndicator q.val 0 n := by
    rw [centeredCount, pow_two, ← sum_coe_sort P, sum_mul_sum]
  simp_rw [he, expect_sum_comm, expect_model_center_cross hP]
  simp only [sum_ite_eq, mem_univ, if_true]
  exact sum_coe_sort P (fun p => (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹))

end Mo414280

namespace Mo414280

open Finset
open scoped BigOperators

theorem expect_block_pow_compare {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype α] [Fintype β] (U : α → ι → ℝ) (V : β → ι → ℝ)
    (e k : ℕ) {c δ : ℝ} (hc : |c| ≤ 1) (hδ : 0 ≤ δ)
    (h : ∀ {m : ℕ}, m ≤ e * k → ∀ v : Fin m → ι,
      |(𝔼 n : α, ∏ i, U n (v i)) - (𝔼 n : β, ∏ i, V n (v i))| ≤ δ) :
    |(𝔼 n : α, ((𝔼 i, U n i ^ e) - c) ^ k) - (𝔼 n : β, ((𝔼 i, V n i ^ e) - c) ^ k)| ≤
      (2 : ℝ) ^ k * δ := by
  classical
  have hpow (f : ι → ℝ) : ((𝔼 i, f i) - c) ^ k =
      (𝔼 v : (Fin k → ι), ∏ i, (f (v i) - c)) := by
    rw [← Fintype.expect_const (ι := ι) c, ← expect_sub_distrib]
    simpa using expect_pow univ (fun i => f i - c) k
  simp_rw [hpow, expect_comm (univ : Finset α), expect_comm (univ : Finset β), ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  have hh (v : Fin k → ι) :
      |(𝔼 n, ∏ i, (U n (v i) ^ e - c)) - (𝔼 n, ∏ i, (V n (v i) ^ e - c))| ≤ (2 : ℝ) ^ k * δ := by
    rw [expect_centered_prod_expand univ (fun i n => U n (v i) ^ e),
      expect_centered_prod_expand univ (fun i n => V n (v i) ^ e), ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _S ∈ (univ : Finset (Fin k)).powerset, δ := by
        apply sum_le_sum
        intro S hS
        let m := Fintype.card (S × Fin e)
        let w := (Fintype.equivFin (S × Fin e)).symm
        have hbound : m ≤ e * k := by
          have hSc : S.card ≤ k := (card_le_card (subset_univ _)).trans_eq (by simp)
          simp only [m, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm S.card e]
          exact Nat.mul_le_mul_left _ hSc
        have hprod (f : ι → ℝ) : (∏ i ∈ S, f (v i) ^ e) = ∏ i : Fin m, f (v (w i).1.val) := by
          rw [← prod_coe_sort S]
          symm
          calc
            _ = ∏ x : S × Fin e, f (v x.1.val) := Fintype.prod_equiv w _ _ fun _ => rfl
            _ = _ := by
              rw [← univ_product_univ, prod_product]
              simp [prod_const]
        rw [← sub_mul, abs_mul]
        have habs : |(-c) ^ ((univ : Finset (Fin k)) \ S).card| ≤ 1 := by
          rw [abs_pow, abs_neg]
          exact pow_le_one₀ (abs_nonneg _) hc
        have h' := h hbound (fun i => v (w i).1.val)
        exact (mul_le_mul (by simpa only [hprod] using h') habs (abs_nonneg _) hδ).trans_eq (mul_one _)
      _ = _ := by simp [nsmul_eq_mul]
  exact (expect_le_expect fun v _ => hh v).trans_eq (Fintype.expect_const _)

theorem expect_iid_block_pow_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : (𝔼 a, f a) = 0) (m : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ l ≤ 2 * m, |𝔼 a : α, f a ^ l| ≤ B)
    {h : ℕ} (hh : 0 < h) :
    (𝔼 x : (Fin h → α), (𝔼 i, f (x i)) ^ (2 * m)) ≤
      ((2 * m).factorial : ℝ) * (2 * (1 + 3 * B)) ^ (2 * m) * (2 * Real.exp 6) / (h : ℝ) ^ m := by
  let D := 1 + 3 * B
  have hD : 1 ≤ D := by dsimp [D]; linarith
  let g (a : Fin 3) := D * threePoint 3 a
  have hdom (l : ℕ) (hl : l ≤ 2 * m) : |𝔼 a : α, f a ^ l| ≤ 𝔼 b : Fin 3, g b ^ l := by
    rcases l with _ | l
    · simp
    rcases l with _ | l
    · simp only [zero_add, pow_one, hf, abs_zero, g, ← mul_expect, expect_threePoint_first le_rfl, mul_zero, le_refl]
    · simp only [g, mul_pow, ← mul_expect]
      have hle := inv_le_expect_threePoint_pow (by decide : 3 ≤ 3) (by omega : 2 ≤ l + 1 + 1)
      have hdle : D ≤ D ^ (l + 1 + 1) := by
        simpa only [pow_one] using pow_le_pow_right₀ hD (by omega : 1 ≤ l + 1 + 1)
      refine (hb _ hl).trans ?_
      have h₁ : B ≤ D * (3 : ℝ)⁻¹ := by dsimp [D]; norm_num; linarith
      exact h₁.trans (mul_le_mul hdle hle (by positivity) (by positivity))
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hmass : (∑ _ : Fin h, (3 : ℝ)⁻¹) ≤ h := by
    simp [nsmul_eq_mul]
    linarith [mul_nonneg hhR.le (show (0 : ℝ) ≤ 1 - (3 : ℝ)⁻¹ by norm_num)]
  have h₃ := expect_sum_threePoint_pow_le (fun _ : Fin h => 3) (fun _ => by decide) (h : ℝ)
    (by exact_mod_cast (show 1 ≤ h by omega)) (by simpa using hmass) (2 * m)
  have h₄ := expect_sum_pow_mono_moments (fun _ : Fin h => f) (fun _ : Fin h => g) (2 * m) (fun _ => hdom)
  have he (x : Fin h → Fin 3) : (∑ i, g (x i)) ^ (2 * m) =
      (∑ i, threePoint 3 (x i)) ^ (2 * m) * D ^ (2 * m) := by
    simp only [g, ← mul_sum, mul_pow]
    exact mul_comm _ _
  calc
    _ = (𝔼 x : (Fin h → α), (∑ i, f (x i)) ^ (2 * m)) / (h : ℝ) ^ (2 * m) := by
      rw [expect_div]
      exact expect_congr rfl fun _ _ => by rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_pow]
    _ ≤ (𝔼 x : (Fin h → Fin 3), (∑ i, g (x i)) ^ (2 * m)) / (h : ℝ) ^ (2 * m) :=
      div_le_div_of_nonneg_right h₄ (by positivity)
    _ ≤ _ := by
      have hE : (𝔼 x : (Fin h → Fin 3), (∑ i, g (x i)) ^ (2 * m)) =
          (𝔼 x : (Fin h → Fin 3), (∑ i, threePoint 3 (x i)) ^ (2 * m)) * D ^ (2 * m) := by
        rw [expect_mul]
        exact expect_congr rfl fun x _ => he x
      rw [hE]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (by positivity)) (by positivity)).trans_eq ?_
      have hS : (Real.sqrt (h : ℝ)) ^ (2 * m) = (h : ℝ) ^ m := by
        rw [pow_mul, Real.sq_sqrt hhR.le]
      rw [mul_pow (2 : ℝ) (Real.sqrt (h : ℝ)), hS, pow_mul (h : ℝ) 2 m,
        mul_pow (2 : ℝ) (1 + 3 * B)]
      have hn : (h : ℝ) ^ m ≠ 0 := by positivity
      field_simp
      dsimp [D]
      ring

noncomputable def normalizedVariance (P : Finset ℕ) (s : ℝ) : ℝ :=
  (∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) / s

theorem expect_normalizedCenter_powers {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (s : ℝ) (hs : 1 ≤ s) :
    (𝔼 n : Fin (∏ p ∈ P, p), normalizedCenter P s 0 n.val) = 0 ∧
      (𝔼 n : Fin (∏ p ∈ P, p), (normalizedCenter P s 0 n.val) ^ 2) = normalizedVariance P s := by
  constructor
  · simp only [normalizedCenter, ← expect_div, expect_model_center_zero hP, zero_div]
  · simp only [normalizedCenter, div_pow, ← expect_div, expect_model_center_sq hP, Real.sq_sqrt (by linarith : 0 ≤ s),
      normalizedVariance]

theorem normalizedVariance_bounds {P : Finset ℕ} {s : ℝ} (hs : 0 < s)
    (hp : ∀ p ∈ P, 3 ≤ p) (hM : reciprocalMass P ≤ s) (hμ : 3 * s / 4 ≤ reciprocalMass P) :
    1 / 2 ≤ normalizedVariance P s ∧ normalizedVariance P s ≤ 1 := by
  unfold normalizedVariance
  have hf (p : ℕ) (hp' : p ∈ P) : (p : ℝ)⁻¹ ≤ 1 / 3 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hp p hp')
  have hl : (2 / 3 : ℝ) * reciprocalMass P ≤ ∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) := by
    rw [reciprocalMass, mul_sum]
    exact sum_le_sum fun p hp' => by
      rw [mul_comm (2 / 3 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [hf p hp']) (by positivity)
  have hu : (∑ p ∈ P, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)) ≤ reciprocalMass P := by
    apply sum_le_sum
    intro p _
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  constructor
  · apply (le_div_iff₀ hs).mpr
    linarith
  · exact (div_le_one hs).mpr (hu.trans hM)

theorem abs_expect_normalizedCenter_pow_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {s : ℝ} (hs : 1 ≤ s) (hM : reciprocalMass P ≤ s) (k : ℕ) :
    (𝔼 n : Fin (∏ p ∈ P, p), |normalizedCenter P s 0 n.val| ^ k) ≤
      (k.factorial : ℝ) * (2 * Real.exp 1) := by
  let a : Fin 1 → ℝ := fun _ => (Real.sqrt s)⁻¹
  have hh (n : ℕ) : linearCount P (fun _ : Fin 1 => 0) a n = normalizedCenter P s 0 n := by
    simp [linearCount, a, normalizedCenter, div_eq_mul_inv, mul_comm]
  have h₁ : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs
  have h₂ : 0 < s := by linarith
  rw [← intervalMean_eq_expect (∏ p ∈ P, p) (fun n => |normalizedCenter P s 0 n| ^ k)]
  simp_rw [← hh]
  have h := abs_linearCount_moment_le P hP (fun _ : Fin 1 => 0) a
    (fun _ p hp => (hP p hp).pos) (fun _ _ _ => Subsingleton.elim _ _) (by norm_num : (0 : ℝ) < 1)
    (C := 1) (fun i => by simp [a, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s)), inv_le_one_of_one_le₀ h₁])
    (by
      simp only [a, one_mul]
      change reciprocalMass P * (∑ _ : Fin 1, ((Real.sqrt s)⁻¹) ^ 2) ≤ 1
      rw [Fin.sum_univ_one, inv_pow, Real.sq_sqrt h₂.le, ← div_eq_mul_inv]
      exact (div_le_one h₂).mpr hM) k
  simpa using h

theorem uniform_iid_normalized_block_moments :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {P : Finset ℕ} (_ : ∀ p ∈ P, p.Prime) {s : ℝ},
      1 ≤ s → reciprocalMass P ≤ s →
      ∀ {e : ℕ} (he : e = 1 ∨ e = 2) {c : ℝ}, |c| ≤ 1 →
      ∀ l ≤ 16, |𝔼 n : Fin (∏ p ∈ P, p), (normalizedCenter P s 0 n.val ^ e - c) ^ l| ≤ B := by
  let B := (2 : ℝ) ^ 16 * (((Nat.factorial 32 : ℕ) : ℝ) * (2 * Real.exp 1) + 1)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro P hP s hs hMass e he c hc l hl
  let M := ∏ p ∈ P, p
  have hM : 0 < M := prod_pos fun p hp => (hP p hp).pos
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let A (n : Fin M) := normalizedCenter P s 0 n.val
  let K := (2 : ℝ) ^ (l - 1)
  have hB (n : Fin M) : |(A n ^ e - c) ^ l| ≤ K * (|A n| ^ (e * l) + 1) := by
    rw [abs_pow]
    have ha : |A n ^ e - c| ≤ |A n| ^ e + 1 := by
      rw [← abs_pow]
      exact (abs_le.mpr ⟨by linarith [neg_abs_le (A n ^ e), (abs_le.mp hc).2],
        by linarith [le_abs_self (A n ^ e), (abs_le.mp hc).1]⟩)
    calc
      _ ≤ (|A n| ^ e + 1) ^ l := pow_le_pow_left₀ (abs_nonneg _) ha l
      _ ≤ _ := by
        rw [pow_mul]
        simpa [K] using add_pow_le (pow_nonneg (abs_nonneg (A n)) e) (by norm_num : 0 ≤ (1 : ℝ)) l
  have he' : e * l ≤ 32 := by rcases he with rfl | rfl <;> omega
  refine (abs_expect_le _ _).trans ((expect_le_expect fun n _ => hB n).trans ?_)
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const]
  have hA := abs_expect_normalizedCenter_pow_le hP hs hMass (e * l)
  have hfac : (((e * l).factorial : ℕ) : ℝ) ≤ (Nat.factorial 32 : ℕ) := by
    exact_mod_cast Nat.factorial_le he'
  refine (mul_le_mul_of_nonneg_left (add_le_add_left hA _) (by dsimp [K]; positivity)).trans ?_
  dsimp only [B]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · gcongr

end Mo414280

namespace Mo414280

open Finset

theorem intervalMean_const_mul (N : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    intervalMean N (fun n => c * f n) = c * intervalMean N f := by
  simp only [mul_comm c, intervalMean_mul_const]

theorem intervalMean_pow_le {N : ℕ} (hN : 0 < N) {f : ℕ → ℝ}
    (hf : ∀ n < N, 0 ≤ f n) (k : ℕ) :
    (intervalMean N f) ^ k ≤ intervalMean N (fun n => f n ^ k) := by
  rcases k with _ | k
  · simp [intervalMean_const hN.ne']
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold intervalMean
  rw [div_pow]
  have h := pow_sum_le_card_mul_sum_pow (s := range N) (f := f) (fun n hn => hf n (mem_range.mp hn)) k
  rw [card_range] at h
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

theorem blockMean_add (f g : ℕ → ℝ) (n h : ℕ) :
    blockMean (fun i => f i + g i) n h = blockMean f n h + blockMean g n h :=
  intervalMean_add h _ _

theorem blockMean_neg (f : ℕ → ℝ) (n h : ℕ) :
    blockMean (fun i => -f i) n h = -blockMean f n h := by
  simp [blockMean, intervalMean, sum_neg_distrib, neg_div]

theorem middle_sq_blockMean_of_monotone_or_antitone {f : ℕ → ℝ} {n h : ℕ} {b : ℝ}
    (hh : 0 < h)
    (hmon : MonotoneOn f (Set.Ico n (n + 3 * h)) ∨ AntitoneOn f (Set.Ico n (n + 3 * h)))
    (hl : |blockMean f n h| ≤ b) (hr : |blockMean f (n + 2 * h) h| ≤ b) :
    blockMean (fun i => f i ^ 2) (n + h) h ≤ b ^ 2 := by
  rcases hmon with hp | hp
  · simpa only [sub_zero, zero_add, zero_sub] using
      middle_sq_blockMean_le (c := 0) hh hp (by simpa using (abs_le.mp hl).1) (by simpa using (abs_le.mp hr).2)
  · have hn : MonotoneOn (fun i => -f i) (Set.Ico n (n + 3 * h)) :=
      fun _ hp₁ _ hp₂ hle => neg_le_neg (hp hp₁ hp₂ hle)
    have h₁ : 0 - b ≤ blockMean (fun i => -f i) n h := by
      rw [blockMean_neg, zero_sub]
      linarith [(abs_le.mp hl).2]
    have h₂ : blockMean (fun i => -f i) (n + 2 * h) h ≤ 0 + b := by
      rw [blockMean_neg, zero_add]
      linarith [(abs_le.mp hr).1]
    simpa using middle_sq_blockMean_le hh hn h₁ h₂

noncomputable def blockScore (a e : ℕ → ℝ) (n h : ℕ) (v : ℝ) : ℝ :=
  (blockMean a n h) ^ 16 + (blockMean a (n + 2 * h) h) ^ 16 +
    (blockMean (fun i => a i ^ 2) (n + h) h - v) ^ 16 +
    blockMean (fun i => e i ^ 16) n h +
    blockMean (fun i => e i ^ 16) (n + h) h +
    blockMean (fun i => e i ^ 16) (n + 2 * h) h

theorem blockScore_nonneg (a e : ℕ → ℝ) (n h : ℕ) (v : ℝ) : 0 ≤ blockScore a e n h v := by
  unfold blockScore
  have hE (k : ℕ) : 0 ≤ blockMean (fun i => e i ^ 16) k h :=
    intervalMean_nonneg (fun _ _ => by positivity)
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (by positivity)
    (by positivity)) (by positivity)) (hE n)) (hE (n + h))) (hE (n + 2 * h))

theorem blockScore_lower {a e : ℕ → ℝ} {n h : ℕ} {v : ℝ} (hh : 0 < h) (hv : 1 / 2 ≤ v)
    (he : ∀ i ∈ Set.Ico n (n + 3 * h), 0 ≤ e i)
    (hmon : MonotoneOn (fun i => a i + e i) (Set.Ico n (n + 3 * h)) ∨
      AntitoneOn (fun i => a i + e i) (Set.Ico n (n + 3 * h))) :
    (1 / 8 : ℝ) ^ 16 ≤ blockScore a e n h v := by
  by_contra! hsmall
  let d : ℝ := 1 / 8
  let A₀ := blockMean a n h
  let A₂ := blockMean a (n + 2 * h) h
  let V := blockMean (fun i => a i ^ 2) (n + h) h
  let E (j : ℕ) := blockMean (fun i => e i ^ 16) j h
  have hE (j : ℕ) : 0 ≤ E j := intervalMean_nonneg (fun _ _ => by positivity)
  change A₀ ^ 16 + A₂ ^ 16 + (V - v) ^ 16 + E n + E (n + h) + E (n + 2 * h) < d ^ 16 at hsmall
  have h₀ : 0 ≤ A₀ ^ 16 := by positivity
  have h₂ : 0 ≤ A₂ ^ 16 := by positivity
  have h₁ : 0 ≤ (V - v) ^ 16 := by positivity
  have hsmall_abs (x : ℝ) (hx : x ^ 16 < d ^ 16) : |x| ≤ d := by
    by_contra! hh'
    have hd : 0 ≤ d := by norm_num [d]
    have h' := pow_le_pow_left₀ hd hh'.le 16
    have hre : |x| ^ 16 = x ^ 16 := by rw [show 16 = 2 * 8 by decide, pow_mul, pow_mul, sq_abs]
    rw [hre] at h'
    exact (not_le_of_gt hx) h'
  have hA₀ : |A₀| ≤ d := hsmall_abs A₀ (by linarith [hE n, hE (n + h), hE (n + 2 * h)])
  have hA₂ : |A₂| ≤ d := hsmall_abs A₂ (by linarith [hE n, hE (n + h), hE (n + 2 * h)])
  have hV : |V - v| ≤ d := hsmall_abs (V - v) (by linarith [hE n, hE (n + h), hE (n + 2 * h)])
  have hE₀ : E n < d ^ 16 := by linarith [hE n, hE (n + h), hE (n + 2 * h)]
  have hE₁ : E (n + h) < d ^ 16 := by linarith [hE n, hE (n + h), hE (n + 2 * h)]
  have hE₂ : E (n + 2 * h) < d ^ 16 := by linarith [hE n, hE (n + h), hE (n + 2 * h)]
  have he' (j : ℕ) (hj : j = n ∨ j = n + 2 * h) :
      0 ≤ blockMean e j h ∧ blockMean e j h ≤ d := by
    have hn (i : ℕ) (hi : i < h) : 0 ≤ e (j + i) := by
      apply he
      simp only [Set.mem_Ico]
      rcases hj with rfl | rfl <;> omega
    refine ⟨intervalMean_nonneg hn, ?_⟩
    have hf : E j < d ^ 16 := by rcases hj with rfl | rfl <;> assumption
    exact (le_abs_self _).trans (hsmall_abs _ ((intervalMean_pow_le hh hn 16).trans_lt hf))
  have hR : blockMean (fun i => e i ^ 2) (n + h) h ≤ d ^ 2 := by
    by_contra! h'
    have hs := pow_le_pow_left₀ (sq_nonneg d) h'.le 8
    rw [← pow_mul] at hs
    exact hE₁.not_ge (hs.trans ((intervalMean_pow_le hh (fun _ _ => sq_nonneg _) 8).trans_eq (by
      simp only [blockMean, E, pow_mul (e _) 2 8])))
  let f := fun i => a i + e i
  have hb₀ : |blockMean f n h| ≤ 1 / 4 := by
    change |blockMean a n h| ≤ d at hA₀
    rw [blockMean_add]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (he' n (Or.inl rfl)).1]
      exact (add_le_add hA₀ (he' n (Or.inl rfl)).2).trans_eq (by norm_num [d]))
  have hb₂ : |blockMean f (n + 2 * h) h| ≤ 1 / 4 := by
    change |blockMean a (n + 2 * h) h| ≤ d at hA₂
    rw [blockMean_add]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (he' _ (Or.inr rfl)).1]
      exact (add_le_add hA₂ (he' _ (Or.inr rfl)).2).trans_eq (by norm_num [d]))
  have hF := middle_sq_blockMean_of_monotone_or_antitone hh hmon hb₀ hb₂
  change blockMean (fun i => f i ^ 2) (n + h) h ≤ (1 / 4 : ℝ) ^ 2 at hF
  have hD : V ≤ 2 * (blockMean (fun i => f i ^ 2) (n + h) h +
      blockMean (fun i => e i ^ 2) (n + h) h) := by
    rw [← blockMean_add]
    unfold blockMean
    rw [← intervalMean_const_mul]
    apply intervalMean_mono
    intro i _
    dsimp [f]
    nlinarith [sq_nonneg (a (n + h + i) + 2 * e (n + h + i))]
  have hUp : V ≤ 5 / 32 := hD.trans ((mul_le_mul_of_nonneg_left (add_le_add hF hR)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by norm_num [d]))
  have hLo : -(1 / 8 : ℝ) ≤ V - v := (abs_le.mp hV).1
  linarith only [hUp, hLo, hv]

end Mo414280

namespace Mo414280

open Finset Filter Topology
open scoped BigOperators

theorem failures_direction (up : Bool) (n : ℕ) :
    (failures divisorCount (direction up) n).Nonempty := by
  cases up
  · exact failures_decreasing _ _
  · exact failures_increasing _

theorem length_direction_le (up : Bool) (n : ℕ) :
    length divisorCount (direction up) n ≤ n + 3 := by
  cases up
  · change length divisorCount (· > ·) n ≤ _
    have h := length_decreasing_le divisorCount n
    have hb := divisorCount_le_half_add_one n
    omega
  · exact length_increasing_le n

theorem frequency_antitone {α : Type*} (a : ℕ → α) (r : α → α → Prop) (N : ℕ) :
    Antitone (frequency a r N) := by
  classical
  intro k l hkl
  apply intervalMean_mono
  intro n _
  by_cases h : follows a r (n + 1) l
  · have hk : follows a r (n + 1) k := fun j hj => h j (hj.trans_le hkl)
    rw [if_pos h, if_pos hk]
  · rw [if_neg h]
    split <;> norm_num

theorem frequency_le_one {α : Type*} (a : ℕ → α) (r : α → α → Prop) (N k : ℕ) :
    frequency a r N k ≤ 1 := by
  classical
  by_cases hN : N = 0
  · simp [frequency, hN]
  · rw [← intervalMean_const hN (1 : ℝ)]
    apply intervalMean_mono
    intro n _
    split <;> norm_num

noncomputable def truncatedAverage (up : Bool) (W : ℕ → ℕ) (N : ℕ) : ℝ :=
  intervalMean N (fun n => (min (3 * W N) (length divisorCount (direction up) (n + 1)) : ℕ))

noncomputable def truncatedFrequency (up : Bool) (W : ℕ → ℕ) (N k : ℕ) : ℝ :=
  if k < 3 * W N then frequency divisorCount (direction up) N k else 0

theorem truncatedAverage_eq_tsum (up : Bool) (W : ℕ → ℕ) (N : ℕ) :
    truncatedAverage up W N = ∑' k, truncatedFrequency up W N k := by
  rw [tsum_eq_sum (s := range (3 * W N))]
  · unfold truncatedAverage intervalMean
    rw [← sum_frequency_eq_truncated_average (failures_direction up)]
    symm
    exact sum_congr rfl fun k hk => if_pos (mem_range.mp hk)
  · intro k hk
    exact if_neg (fun h => hk (mem_range.mpr h))

theorem inv_h_le_six_div {k : ℕ} (hk : 3 ≤ k) :
    ((k / 3 : ℕ) : ℝ)⁻¹ ≤ 6 * ((k : ℝ) + 1)⁻¹ := by
  have hp : (0 : ℝ) < ((k / 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k / 3 by omega)
  have hk₁ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [← one_div, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ hp hk₁).mpr
  norm_num only [one_mul]
  exact_mod_cast (show k + 1 ≤ 6 * (k / 3) by omega)

theorem tendsto_truncatedAverage (up : Bool) {W : ℕ → ℕ}
    (hW : Tendsto W atTop atTop) {C : ℝ} (hC : 0 ≤ C)
    (hDecay : ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h ≤ W N →
      frequency divisorCount (direction up) N (3 * h - 1) ≤ C * (h : ℝ)⁻¹ ^ 6) :
    Tendsto (truncatedAverage up W) atTop (𝓝 (∑' k, rate k)) := by
  change Tendsto (fun N => truncatedAverage up W N) atTop _
  simp_rw [truncatedAverage_eq_tsum]
  let w (k : ℕ) := ((k : ℝ) + 1)⁻¹ ^ 6
  have hs : Summable w := by
    simpa [w, inv_pow, Function.comp_def] using
      (Real.summable_nat_pow_inv.mpr (show 1 < 6 by decide)).comp_injective Nat.succ_injective
  refine tendsto_tsum_of_dominated_convergence (hs.mul_left ((1 + C) * (6 : ℝ) ^ 6)) ?_ ?_
  · intro k
    apply (tendsto_frequency_direction up k).congr'
    filter_upwards [hW.eventually_ge_atTop (k + 1)] with N hN
    exact (if_pos (show k < 3 * W N by omega)).symm
  · filter_upwards [hDecay] with N hN
    intro k
    by_cases h : k < 3 * W N
    · have hh : 0 ≤ frequency divisorCount (direction up) N k := frequency_nonneg _ _ _ _
      rw [truncatedFrequency, if_pos h, Real.norm_eq_abs, abs_of_nonneg hh]
      have he : (1 + C) * (6 : ℝ) ^ 6 * w k = (1 + C) * (6 * ((k : ℝ) + 1)⁻¹) ^ 6 := by
        dsimp [w]
        rw [mul_pow, mul_assoc]
      rw [he]
      by_cases h' : 3 ≤ k
      · let j := k / 3
        have hj : 0 < j := by dsimp [j]; omega
        have hJ : j ≤ W N := by dsimp [j]; omega
        have hm := frequency_antitone divisorCount (direction up) N (show 3 * j - 1 ≤ k by dsimp [j]; omega)
        exact hm.trans ((hN j hj hJ).trans
          (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (inv_h_le_six_div h') _)
            (by positivity) (by linarith)))
      · have hp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hz : (1 : ℝ) ≤ 6 * ((k : ℝ) + 1)⁻¹ := by
          rw [← div_eq_mul_inv]
          exact (le_div_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast (show k + 1 ≤ 6 by omega))
        exact (frequency_le_one _ _ _ _).trans (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hz))
    · rw [truncatedFrequency, if_neg h, norm_zero]
      dsimp [w]
      positivity

theorem average_sub_truncated_le {up : Bool} {W : ℕ → ℕ} {N : ℕ} (hW : 0 < W N) :
    0 ≤ average divisorCount (direction up) N - truncatedAverage up W N ∧
    average divisorCount (direction up) N - truncatedAverage up W N ≤ Real.sqrt
      (intervalMean N (fun n => (length divisorCount (direction up) (n + 1) : ℝ) ^ 2) *
        frequency divisorCount (direction up) N (3 * W N - 1)) := by
  classical
  let ℓ (n : ℕ) := length divisorCount (direction up) (n + 1)
  let I (n : ℕ) := if 3 * W N ≤ ℓ n then (1 : ℝ) else 0
  have hF (n : ℕ) : I n = if follows divisorCount (direction up) (n + 1) (3 * W N - 1) then 1 else 0 := by
    dsimp [I]
    rw [← lt_length_iff (failures_direction up _)]
    congr 1
    apply propext
    change 3 * W N ≤ ℓ n ↔ 3 * W N - 1 < ℓ n
    omega
  have hR : intervalMean N I = frequency divisorCount (direction up) N (3 * W N - 1) := by
    have hf : I = fun n => if follows divisorCount (direction up) (n + 1) (3 * W N - 1) then 1 else 0 := funext hF
    rw [hf]
    rfl
  have he : average divisorCount (direction up) N - truncatedAverage up W N =
      intervalMean N (fun n => ((ℓ n : ℝ) - (min (3 * W N) (ℓ n) : ℕ))) :=
    (intervalMean_sub N _ _).symm
  rw [he]
  constructor
  · exact intervalMean_nonneg fun n _ => sub_nonneg.mpr (by exact_mod_cast min_le_right _ _)
  have hD : intervalMean N (fun n => (ℓ n : ℝ) - (min (3 * W N) (ℓ n) : ℕ)) ≤
      intervalMean N (fun n => (ℓ n : ℝ) * I n) := by
    apply intervalMean_mono
    intro n _
    by_cases h : 3 * W N ≤ ℓ n
    · dsimp only [I]
      rw [if_pos h, mul_one]
      exact sub_le_self _ (by positivity)
    · simp [I, h, min_eq_right (by omega : ℓ n ≤ 3 * W N)]
  refine hD.trans (Real.le_sqrt_of_sq_le ?_)
  have hC := expect_mul_sq_le_sq_mul_sq (univ : Finset (Fin N))
    (fun n => (ℓ n.val : ℝ)) (fun n => I n.val)
  have hsq (n : ℕ) : I n ^ 2 = I n := by dsimp [I]; split <;> norm_num
  rw [← hR]
  simp only [intervalMean_eq_expect, hsq]
  simpa only [hsq] using hC

theorem tendsto_average_of_runWindow (up : Bool) {W : ℕ → ℕ}
    (hW : Tendsto W atTop atTop)
    (hWs : ∀ᶠ N : ℕ in atTop, 1 + fullMass N ≤ 3 * (W N : ℝ))
    {C : ℝ} (hC : 0 ≤ C) (hDecay : ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h ≤ W N →
      frequency divisorCount (direction up) N (3 * h - 1) ≤ C * (h : ℝ)⁻¹ ^ 6) :
    Tendsto (average divisorCount (direction up)) atTop (𝓝 (∑' k, rate k)) := by
  have hTrans : ∀ ⦃x y z : ℕ⦄, direction up x y → direction up y z → direction up x z := by
    cases up
    · exact fun _ _ _ h h' => h'.trans h
    · exact fun _ _ _ h h' => h.trans h'
  have hIrr (n : ℕ) : ¬ direction up n n := by cases up <;> simp [direction]
  obtain ⟨D, hD, hD'⟩ := intervalMean_sq_run_le (failures_direction up) hTrans hIrr (length_direction_le up)
  have hTr := tendsto_truncatedAverage up hW hC hDecay
  have hInv : Tendsto (fun N => (W N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hW)
  have hEq : Tendsto (fun N => average divisorCount (direction up) N - truncatedAverage up W N)
      atTop (𝓝 0) := by
    let B : ℝ := D * C * 3 ^ 4
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have he := (Real.continuous_sqrt.continuousAt.tendsto).comp ((hInv.pow 2).const_mul B)
    refine squeeze_zero' ?_ ?_ (g := fun N => Real.sqrt (B * ((W N : ℝ)⁻¹) ^ 2)) ?_
    · filter_upwards [hW.eventually_gt_atTop 0] with N hN
      exact (average_sub_truncated_le (up := up) hN).1
    · filter_upwards [hWs, hW.eventually_gt_atTop 0, eventually_gt_atTop 0, hDecay] with N hS hW₀ hN hdec
      have h' := (average_sub_truncated_le (up := up) hW₀).2
      refine h'.trans (Real.sqrt_le_sqrt ?_)
      have wpos : (0 : ℝ) < W N := by exact_mod_cast hW₀
      have hs : 0 ≤ 1 + fullMass N := by have := reciprocalMass_nonneg (primesIn 0 (2 * N + 3)); exact add_nonneg (by norm_num) this
      have hA := (hD' hN).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hS 4) hD)
      have hF := hdec (W N) hW₀ le_rfl
      refine (mul_le_mul hA hF (frequency_nonneg _ _ _ _) (by positivity)).trans_eq ?_
      dsimp [B]
      rw [mul_pow, inv_pow, inv_pow]
      field_simp
    · simpa [Function.comp_def] using he
  simpa only [sub_add_cancel, zero_add] using hEq.add hTr

end Mo414280

namespace Mo414280

open Finset
open scoped BigOperators

noncomputable def mixedError (P : Finset ℕ) (H N : ℕ) : ℝ :=
  (2 + 2 * (P.card : ℝ)) ^ 32 / N +
    ((32 : ℝ) * (4 : ℝ) ^ 32 * ((Nat.factorial 32 : ℕ) : ℝ) * (2 * Real.exp 6)) / H

theorem mixedError_nonneg (P : Finset ℕ) (H N : ℕ) : 0 ≤ mixedError P H N := by
  unfold mixedError
  positivity

theorem normalized_mixed_le_mixedError {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {H : ℕ} {s : ℝ} (hH : 0 < H) (hs : 1 ≤ s)
    (hMass : reciprocalMass P ≤ s) (hpH : ∀ p ∈ P, H ≤ p) (hp₃ : ∀ p ∈ P, 3 ≤ p)
    (j : ι → ℕ) (hj : ∀ i p, p ∈ P → j i < p) (hi : Function.Injective j)
    {k N : ℕ} (hN : 0 < N) (hk : k ≤ 32) (v : Fin k → ι) :
    |(𝔼 n : Fin N, ∏ i, normalizedCenter P s (j (v i)) n.val) -
      (𝔼 n : (ι → Fin (∏ p ∈ P, p)), ∏ i, normalizedCenter P s 0 (n (v i)).val)| ≤
      mixedError P H N := by
  refine (abs_expect_mixed_normalized_compare hP (show 0 < (H : ℝ) by exact_mod_cast hH)
    hs hMass (fun p hp => by exact_mod_cast hpH p hp) hp₃ j hj hi hN v).trans ?_
  unfold mixedError
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity))
    (div_le_div_of_nonneg_right ?_ (by positivity))
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 2 * (P.card : ℝ) ≤ 2 + 2 * P.card) k).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) P.card]) hk)
  · have hfac : (k.factorial : ℝ) ≤ ((Nat.factorial 32 : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le hk
    have hcast : (k : ℝ) ≤ 32 := by exact_mod_cast hk
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk
    gcongr

theorem follows_direction_trans (up : Bool) :
    ∀ ⦃x y z : ℕ⦄, direction up x y → direction up y z → direction up x z := by
  cases up
  · exact fun _ _ _ h h' => h'.trans h
  · exact fun _ _ _ h h' => h.trans h'

theorem normalized_block_order {up : Bool} {n h : ℕ} {s μ : ℝ} (hs : 0 < s)
    (hf : follows divisorCount (direction up) n (3 * h - 1)) (hn : 0 < n) :
    let f := fun i => (logDivCount i - μ) / Real.sqrt s
    MonotoneOn f (Set.Ico n (n + 3 * h)) ∨ AntitoneOn f (Set.Ico n (n + 3 * h)) := by
  intro f
  have hrel {a b : ℕ} (ha : a ∈ Set.Ico n (n + 3 * h)) (hb : b ∈ Set.Ico n (n + 3 * h)) (hab : a < b) :
      direction up (divisorCount a) (divisorCount b) := by
    have h₀ : n ≤ a := ha.1
    have h₁ : b < n + 3 * h := hb.2
    have hstep : follows divisorCount (direction up) a (b - a) := by
      intro j hj
      have hs := hf (a - n + j) (by omega)
      simpa only [show n + (a - n + j) = a + j by omega] using hs
    have ht := relates_of_follows (follows_direction_trans up) (by omega : 0 < b - a) hstep
    rwa [show a + (b - a) = b by omega] at ht
  have hlt {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : divisorCount a < divisorCount b) :
      f a ≤ f b := by
    dsimp [f]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact sub_le_sub_right ((logDivCount_lt_iff ha hb).mpr h).le _
  cases up
  · right
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | he
    · rfl
    · have ha' : n ≤ a := ha.1
      have hb' : n ≤ b := hb.1
      exact hlt (by omega) (by omega) (hrel ha hb he)
  · left
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | he
    · rfl
    · have ha' : n ≤ a := ha.1
      have hb' : n ≤ b := hb.1
      exact hlt (by omega) (by omega) (hrel ha hb he)

theorem uniform_medium_run_bound (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (up : Bool) {N H y h : ℕ} {s : ℝ}, 0 < N → 0 < h → 1 ≤ s →
      1 < y → 2 * N + 3 ≤ y ^ D → 3 ≤ H → 3 * h ≤ H → 3 * h ≤ N + 4 →
      reciprocalMass (primesIn H y) ≤ s → 3 * s / 4 ≤ reciprocalMass (primesIn H y) →
      frequency divisorCount (direction up) N (3 * h - 1) ≤
        C * ((h : ℝ)⁻¹ ^ 8 + mixedError (primesIn H y) H N +
          (1 + reciprocalMass (primesIn 0 H)) ^ 16 / s ^ 8) := by
  classical
  obtain ⟨B, hB, hBmom⟩ := uniform_iid_normalized_block_moments
  obtain ⟨R, hR, hRmom⟩ := logRemainder_pow_sum_le D 16
  let K := ((Nat.factorial 16 : ℕ) : ℝ) * (2 * (1 + 3 * B)) ^ 16 * (2 * Real.exp 6)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := (8 : ℝ) ^ 16 * (3 * K + 3 * (2 : ℝ) ^ 16 + 3 * R)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro up N H y h s hN hh hs hy hyD hH hHh hNh hM hμ
  let P := primesIn H y
  let a := normalizedCenter P s 0
  let e := fun i => logRemainder P i / Real.sqrt s
  let v := normalizedVariance P s
  let δ := mixedError P H N
  let T := (1 + reciprocalMass (primesIn 0 H)) ^ 16 / s ^ 8
  have hδ : 0 ≤ δ := mixedError_nonneg _ _ _
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have hpgt (p : ℕ) (hp : p ∈ P) : H < p :=
    (mem_Ioc.mp (show p ∈ Ioc H y from (mem_filter.mp hp).1)).1
  have hP₃ (p : ℕ) (hp : p ∈ P) : 3 ≤ p := hH.trans (hpgt p hp).le
  have hS : 0 < s := by linarith
  have hv : 1 / 2 ≤ v ∧ v ≤ 1 := normalizedVariance_bounds hS hP₃ hM hμ
  have hNnon : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  let M := ∏ p ∈ P, p
  have hMp : 0 < M := prod_pos fun p hp => (hP p hp).pos
  let : Nonempty (Fin M) := ⟨⟨0, hMp⟩⟩
  have hA (b : ℕ) (hb : b ≤ 2 * h) (k : ℕ) (hk : k = 1 ∨ k = 2) (c : ℝ) (hc : |c| ≤ 1)
      (hz : (𝔼 n : Fin M, (normalizedCenter P s 0 n.val ^ k - c)) = 0) :
      intervalMean N (fun n => (blockMean (fun i => a i ^ k) (n + 1 + b) h - c) ^ 16) ≤
        K * (h : ℝ)⁻¹ ^ 8 + 2 ^ 16 * δ := by
    let j (i : Fin h) := 1 + b + i.val
    have hj (i : Fin h) (p : ℕ) (hp : p ∈ P) : j i < p := by
      have hi := i.isLt
      have hpp := hpgt p hp
      dsimp [j]
      omega
    have hji : Function.Injective j := fun i l h => Fin.ext (Nat.add_left_cancel h)
    let U (n : Fin N) (i : Fin h) := normalizedCenter P s (j i) n.val
    let V (n : Fin h → Fin M) (i : Fin h) := normalizedCenter P s 0 (n i).val
    have hcmp := expect_block_pow_compare U V k 16 hc hδ (fun {m} hm f =>
      normalized_mixed_le_mixedError hP (by omega : 0 < H) hs hM
        (fun p hp => (hpgt p hp).le) hP₃ j hj hji hN
        (hm.trans (by rcases hk with rfl | rfl <;> decide)) f)
    have hmod := expect_iid_block_pow_le (fun n : Fin M => normalizedCenter P s 0 n.val ^ k - c) hz 8 hB
      (hBmom hP hs hM hk hc) hh
    have hEq (n : Fin N) (i : Fin h) : a (n.val + 1 + b + i.val) = U n i := by
      simp [a, U, normalizedCenter, centeredCount, centeredIndicator, dividesIndicator, j, Nat.add_assoc]
    rw [intervalMean_eq_expect]
    have hLeft : (𝔼 n : Fin N, (blockMean (fun i => a i ^ k) (n.val + 1 + b) h - c) ^ 16) =
        𝔼 n : Fin N, ((𝔼 i, U n i ^ k) - c) ^ 16 := by
      apply expect_congr rfl
      intro n _
      simp only [blockMean, intervalMean_eq_expect, hEq]
    have hRight : (𝔼 n : (Fin h → Fin M), (𝔼 i : Fin h, (normalizedCenter P s 0 (n i).val ^ k - c)) ^ (2 * 8)) =
        𝔼 n : (Fin h → Fin M), ((𝔼 i, V n i ^ k) - c) ^ 16 := by
      apply expect_congr rfl
      intro n _
      rw [expect_sub_distrib, Fintype.expect_const]
    have hMod : (𝔼 n : (Fin h → Fin M), ((𝔼 i, V n i ^ k) - c) ^ 16) ≤ K * (h : ℝ)⁻¹ ^ 8 := by
      rw [← hRight]
      simpa only [K, show (2 * 8 : ℕ) = 16 by rfl, div_eq_mul_inv, inv_pow] using hmod
    rw [hLeft]
    linarith [le_abs_self ((𝔼 n : Fin N, ((𝔼 i, U n i ^ k) - c) ^ 16) -
      (𝔼 n : (Fin h → Fin M), ((𝔼 i, V n i ^ k) - c) ^ 16))]
  have hZ := expect_normalizedCenter_powers hP s hs
  have hA₀ := hA 0 (by omega) 1 (Or.inl rfl) 0 (by norm_num) (by simpa using hZ.1)
  have hA₂ := hA (2 * h) le_rfl 1 (Or.inl rfl) 0 (by norm_num) (by simpa using hZ.1)
  have hA₁ := hA h (by omega) 2 (Or.inr rfl) v (by rw [abs_of_nonneg (by linarith [hv.1])]; exact hv.2)
    (by rw [expect_sub_distrib, Fintype.expect_const, hZ.2]; exact sub_self _)
  have he (b : ℕ) (hb : b ≤ 2 * h) :
      intervalMean N (fun n => blockMean (fun i => e i ^ 16) (n + 1 + b) h) ≤ R * T := by
    simp only [intervalMean_eq_expect, blockMean, expect_comm (univ : Finset (Fin N))]
    apply (expect_le_expect (g := fun _ => R * T) fun i _ => ?_).trans_eq (Fintype.expect_const _)
    rw [← intervalMean_eq_expect N (fun n => e (n + 1 + b + (i : Fin h).val) ^ 16)]
    let j := 1 + b + (i : Fin h).val
    have hJ : j ≤ N + 4 := by have hi := (i : Fin h).isLt; dsimp [j]; omega
    have hh' := hRmom (H := H) hN hy hyD (show 0 < j by dsimp [j]; omega) hJ
    have heq : (fun n => (e (n + 1 + b + (i : Fin h).val)) ^ 16) =
        fun n => (logRemainder P (n + j)) ^ 16 * (s ^ 8)⁻¹ := by
      funext n
      have hh₁ : (Real.sqrt s) ^ 16 = s ^ 8 := by
        rw [show 16 = 2 * 8 by decide, pow_mul, Real.sq_sqrt hS.le]
      simp only [e, j, Nat.add_assoc]
      rw [div_pow, hh₁, div_eq_mul_inv]
    rw [heq, intervalMean_mul_const]
    exact (mul_le_mul_of_nonneg_right hh' (by positivity)).trans_eq (by dsimp [T, P]; ring)
  have hScore : intervalMean N (fun n => blockScore a e (n + 1) h v) ≤
      3 * (K * (h : ℝ)⁻¹ ^ 8 + 2 ^ 16 * δ) + 3 * (R * T) := by
    simp only [blockScore, intervalMean_add]
    simp only [pow_one, sub_zero, Nat.add_zero] at hA₀ hA₂
    linarith [he 0 (by omega), he h (by omega), he (2 * h) le_rfl]
  change intervalMean N (fun n => if follows divisorCount (direction up) (n + 1) (3 * h - 1) then 1 else 0) ≤ _
  calc
    _ ≤ intervalMean N (fun n => blockScore a e (n + 1) h v * (8 : ℝ) ^ 16) := by
      apply intervalMean_mono
      intro n _
      split_ifs with hf
      · have hEq : (fun i => a i + e i) = fun i => (logDivCount i - reciprocalMass P) / Real.sqrt s := by
          funext i
          rw [show a i = centeredCount P 0 i / Real.sqrt s from rfl, centeredCount_eq_count_sub, Nat.add_zero]
          dsimp [e, logRemainder]
          ring
        have hr : ∀ i ∈ Set.Ico (n + 1) (n + 1 + 3 * h), 0 ≤ e i := by
          intro i hi
          have hi' : n + 1 ≤ i := hi.1
          exact div_nonneg (logRemainder_nonneg hP (by omega)) (Real.sqrt_nonneg _)
        have hlow := blockScore_lower hh hv.1 hr (by rw [hEq]; exact normalized_block_order hS hf (by omega))
        have h' := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ (8 : ℝ) ^ 16)
        rw [← mul_pow] at h'
        norm_num at h' ⊢
        exact h'
      · exact mul_nonneg (blockScore_nonneg _ _ _ _ _) (by positivity)
    _ ≤ _ := by
      rw [intervalMean_mul_const]
      refine (mul_le_mul_of_nonneg_right hScore (by positivity)).trans ?_
      dsimp only [C, δ, T]
      have hOne : 0 ≤ (h : ℝ)⁻¹ ^ 8 := by positivity
      have hMain : 3 * (K * (h : ℝ)⁻¹ ^ 8 + 2 ^ 16 * δ) + 3 * (R * T) ≤
          (3 * K + 3 * (2 : ℝ) ^ 16 + 3 * R) * ((h : ℝ)⁻¹ ^ 8 + δ + T) := by
        nlinarith [mul_nonneg hK hδ, mul_nonneg hK hT, mul_nonneg hR hOne, mul_nonneg hR hδ,
          mul_nonneg (show 0 ≤ (2 : ℝ) ^ 16 by positivity) hOne,
          mul_nonneg (show 0 ≤ (2 : ℝ) ^ 16 by positivity) hT]
      simpa only [mul_assoc, mul_comm (8 ^ 16 : ℝ)] using
        mul_le_mul_of_nonneg_left hMain (by positivity : 0 ≤ (8 : ℝ) ^ 16)

end Mo414280

namespace Mo414280

open Finset Filter Topology
open scoped Asymptotics

noncomputable def runWindow (N : ℕ) : ℕ := ⌊fullMass N⌋₊

noncomputable def lowerCut (s : ℝ) : ℕ := (⌊s⌋₊ + 1) ^ 8

theorem tendsto_runWindow : Tendsto runWindow atTop atTop :=
  tendsto_nat_floor_atTop.comp tendsto_fullMass

theorem fullMass_nonneg (N : ℕ) : 0 ≤ fullMass N := reciprocalMass_nonneg _

theorem tendsto_fullMass_pow_div_sqrt (k : ℕ) :
    Tendsto (fun N : ℕ => (1 + fullMass N) ^ k / Real.sqrt N) atTop (𝓝 0) := by
  have hl : (fun x : ℝ => (Real.log x) ^ k) =o[atTop] (fun x => Real.sqrt x) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) (k : ℝ) (by norm_num)
  have hc : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ k / Real.sqrt N) atTop (𝓝 0) :=
    hl.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  let L : ℝ := 3 + Real.log 5
  refine squeeze_zero' (Eventually.of_forall fun N => by have := fullMass_nonneg N; positivity)
    (g := fun N : ℕ => L ^ k * (Real.log (N : ℝ) ^ k / Real.sqrt N)) ?_ (by simpa using hc.const_mul (L ^ k))
  filter_upwards [eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1] with N hN hlog
  change 1 ≤ Real.log (N : ℝ) at hlog
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hh : (2 * (N : ℝ) + 3) ≤ 5 * N := by linarith
  have hle := Real.log_le_log (by positivity : 0 < 2 * (N : ℝ) + 3) hh
  rw [Real.log_mul (by norm_num) (by positivity)] at hle
  have h₁ : 1 + fullMass N ≤ L * Real.log N := by
    have h₀ : (0 : ℝ) ≤ 2 + Real.log 5 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)
      positivity
    dsimp [L]
    nlinarith [fullMass_upper N, mul_le_mul_of_nonneg_left hlog h₀]
  rw [← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by have := fullMass_nonneg N; positivity) h₁ k) (by positivity)

theorem linear_log_pow_bound {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) (q k : ℕ) :
    (a + q * Real.log x) ^ k ≤ (k.factorial : ℝ) * (Real.exp a * x ^ q) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hn : 0 ≤ a + q * Real.log x := add_nonneg ha (mul_nonneg (by positivity) (Real.log_nonneg hx))
  have h := Real.pow_div_factorial_le_exp _ hn k
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hx₀] at h
  exact ((div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp h).trans_eq (mul_comm _ _)

theorem lowerCut_log_le {s : ℝ} (hs : 1 ≤ s) :
    1 + reciprocalMass (primesIn 0 (lowerCut s)) ≤ 2 + 8 * Real.log (1 + s) := by
  have hN : 0 ≤ s := by linarith
  have hf : ((⌊s⌋₊ : ℕ) : ℝ) + 1 ≤ 1 + s := by linarith [Nat.floor_le hN]
  have he : Real.log (lowerCut s) = 8 * Real.log (((⌊s⌋₊ : ℕ) : ℝ) + 1) := by
    simp [lowerCut, Real.log_pow]
  have hh := Real.log_le_log (by positivity) hf
  linarith [reciprocalMass_primes_le_log (lowerCut s)]

theorem lowerCut_moment16 {s : ℝ} (hs : 1 ≤ s) :
    (1 + reciprocalMass (primesIn 0 (lowerCut s))) ^ 16 ≤
      ((4 : ℝ) ^ 16 * (Nat.factorial 16 : ℝ) * Real.exp (1 / 2)) * (1 + s) ^ 2 := by
  have h := linear_log_pow_bound (x := 1 + s) (a := 1 / 2) (by linarith) (by norm_num) 2 16
  refine (pow_le_pow_left₀ (by have := reciprocalMass_nonneg (primesIn 0 (lowerCut s)); positivity)
    (lowerCut_log_le hs) 16).trans ?_
  rw [show 2 + 8 * Real.log (1 + s) = 4 * (1 / 2 + 2 * Real.log (1 + s)) by ring, mul_pow]
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ (4 : ℝ) ^ 16 by positivity)).trans_eq (by ring)

theorem lowerCut_moment2 {s : ℝ} (hs : 1 ≤ s) :
    (1 + reciprocalMass (primesIn 0 (lowerCut s))) ^ 2 ≤
      ((8 : ℝ) ^ 2 * (Nat.factorial 2 : ℝ) * Real.exp (1 / 4)) * (1 + s) := by
  have h := linear_log_pow_bound (x := 1 + s) (a := 1 / 4) (by linarith) (by norm_num) 1 2
  refine (pow_le_pow_left₀ (by have := reciprocalMass_nonneg (primesIn 0 (lowerCut s)); positivity)
    (lowerCut_log_le hs) 2).trans ?_
  have h' : (1 / 4 + Real.log (1 + s)) ^ 2 ≤
      (Nat.factorial 2 : ℝ) * (Real.exp (1 / 4) * (1 + s)) := by
    simpa only [Nat.cast_one, one_mul, pow_one] using h
  calc
    _ = (8 : ℝ) ^ 2 * (1 / 4 + Real.log (1 + s)) ^ 2 := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ (8 : ℝ) ^ 2 * ((Nat.factorial 2 : ℝ) * (Real.exp (1 / 4) * (1 + s))) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring

theorem reciprocalMass_gap_le {H y M D : ℕ} (hy : 1 < y) (hyM : y ≤ M)
    (hM : M ≤ y ^ D) :
    0 ≤ reciprocalMass (primesIn 0 M) - reciprocalMass (primesIn H y) ∧
    reciprocalMass (primesIn 0 M) - reciprocalMass (primesIn H y) ≤
      reciprocalMass (primesIn 0 H) + 2 * D := by
  by_cases hHy : H ≤ y
  · exact reciprocalMass_gap hy hHy hyM hM
  · have hzero : primesIn H y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h : p ∈ Ioc H y := (mem_filter.mp hp).1
      have := mem_Ioc.mp h
      omega
    have hg := reciprocalMass_gap (H := 0) hy (Nat.zero_le _) hyM hM
    have hm : reciprocalMass (primesIn 0 y) ≤ reciprocalMass (primesIn 0 H) :=
      reciprocalMass_mono (filter_subset_filter _ (Ioc_subset_Ioc_right (by omega)))
    have hz : reciprocalMass (primesIn 0 0) = 0 := by simp [primesIn, reciprocalMass]
    rw [hz, zero_add] at hg
    rw [hzero]
    have he : reciprocalMass ∅ = 0 := by simp [reciprocalMass]
    rw [he, sub_zero]
    exact ⟨reciprocalMass_nonneg _, by linarith [hg.2]⟩

theorem pow_div_le_inv_sqrt {y N d : ℕ} (hN : 0 < N) (hb : y ^ (2 * d) ≤ N) :
    (y : ℝ) ^ d / N ≤ (Real.sqrt N)⁻¹ := by
  have hsq : ((y : ℝ) ^ d) ^ 2 ≤ N := by
    exact_mod_cast (show (y ^ d) ^ 2 ≤ N by rw [← pow_mul, mul_comm d]; exact hb)
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ := Real.sqrt_pos.2 hp
  have he : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt N := by
    calc
      _ = (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (N : ℝ) ^ 2 := by rw [Real.sq_sqrt hp.le]
      _ = _ := by field_simp
  exact (div_le_iff₀ hp).mpr (he.symm ▸ Real.le_sqrt_of_sq_le hsq)

end Mo414280

namespace Mo414280

open Finset Filter Topology

theorem mixedError_le_cutoff {P : Finset ℕ} {N y H : ℕ} {s : ℝ}
    (hN : 0 < N) (hy : 2 ≤ y) (hCard : P.card ≤ y) (hPow : y ^ (2 * 32) ≤ N)
    (hs : 1 ≤ s) (hH : s ^ 8 ≤ (H : ℝ)) (hInv : (Real.sqrt (N : ℝ))⁻¹ ≤ s⁻¹ ^ 6) :
    mixedError P H N ≤
      ((4 : ℝ) ^ 32 + (32 : ℝ) * (4 : ℝ) ^ 32 * (Nat.factorial 32 : ℝ) * (2 * Real.exp 6)) * s⁻¹ ^ 6 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hCr : (P.card : ℝ) ≤ y := by exact_mod_cast hCard
  have hyr : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hp₀ : 0 ≤ 2 + 2 * (P.card : ℝ) :=
    add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hpy : 2 + 2 * (P.card : ℝ) ≤ 4 * (y : ℝ) := by linarith only [hCr, hyr]
  unfold mixedError
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ (4 * (y : ℝ)) ^ 32 / N :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hp₀ hpy 32) hNr.le
      _ = (4 : ℝ) ^ 32 * ((y : ℝ) ^ 32 / N) := by rw [mul_pow, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_div_le_inv_sqrt hN hPow).trans hInv) (by positivity)
  · rw [div_eq_mul_inv, inv_pow]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos (zero_lt_one.trans_le hs) _) ((pow_le_pow_right₀ hs (by decide : 6 ≤ 8)).trans hH))
      (by positivity)

theorem remainderMoment_div_le {s A x : ℝ} (hs : 1 ≤ s) (hA : 0 ≤ A)
    (h : x ≤ A * (1 + s) ^ 2) : x / s ^ 8 ≤ 4 * A * s⁻¹ ^ 6 := by
  have hsp : 0 < s := zero_lt_one.trans_le hs
  have he := pow_le_pow_left₀ (add_nonneg zero_le_one hsp.le) (by linarith only [hs] : 1 + s ≤ 2 * s) 2
  calc
    _ ≤ (A * (1 + s) ^ 2) / s ^ 8 := div_le_div_of_nonneg_right h (by positivity)
    _ ≤ (A * (2 * s) ^ 2) / s ^ 8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hA) (by positivity)
    _ = _ := by rw [inv_pow]; field_simp; ring

theorem smallMass_le_div {s B x : ℝ} (hs : 1 ≤ s) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (hlarge : 128 * B ≤ s) (hm : (1 + x) ^ 2 ≤ B * (1 + s)) : x ≤ s / 8 := by
  have hsp : 0 ≤ s := zero_le_one.trans hs
  have h₁ := mul_le_mul_of_nonneg_right hlarge hsp
  have h₂ := mul_nonneg hB (sub_nonneg.mpr hs)
  have hSq : B * (1 + s) ≤ (s / 8) ^ 2 := by nlinarith only [h₁, h₂]
  exact (show x ≤ 1 + x by linarith).trans
    ((sq_le_sq₀ (add_nonneg zero_le_one hx) (div_nonneg hsp (by norm_num))).mp (hm.trans hSq))

set_option maxHeartbeats 300000 in
theorem eventual_medium_run_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ up : Bool, ∀ h : ℕ, 0 < h → h ≤ runWindow N →
      frequency divisorCount (direction up) N (3 * h - 1) ≤ C * (h : ℝ)⁻¹ ^ 6 := by
  obtain ⟨C, hC, hC'⟩ := uniform_medium_run_bound 130
  let B := (8 : ℝ) ^ 2 * (Nat.factorial 2 : ℝ) * Real.exp (1 / 4)
  let A := (4 : ℝ) ^ 16 * (Nat.factorial 16 : ℝ) * Real.exp (1 / 2)
  let K := (32 : ℝ) * (4 : ℝ) ^ 32 * (Nat.factorial 32 : ℝ) * (2 * Real.exp 6)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C * (1 + (4 : ℝ) ^ 32 + K + 4 * A), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 9, tendsto_fullMass.eventually_ge_atTop (1 + 128 * B + 2080),
    (tendsto_nthRoot_nat (d := 64) (by decide)).eventually_ge_atTop 2,
    (tendsto_fullMass_pow_div_sqrt 6).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    (tendsto_fullMass_pow_div_sqrt 1).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with N hN hS hy he₆ he₁
  intro up h hh hw
  let s := fullMass N
  let H := lowerCut s
  let y := Nat.nthRoot 64 N
  let P := primesIn H y
  change 1 + 128 * B + 2080 ≤ s at hS
  have hs : 1 ≤ s := by linarith only [hB, hS]
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hH : (s : ℝ) ^ 8 ≤ (H : ℝ) := by
    dsimp [H, lowerCut]
    push_cast
    exact pow_le_pow_left₀ hs₀.le (Nat.lt_floor_add_one s).le _
  have hhw : (h : ℝ) ≤ s := (Nat.cast_le.mpr hw).trans (Nat.floor_le hs₀.le)
  have hHh : 3 * h ≤ H := by
    have hf : h ≤ ⌊s⌋₊ := hw
    have hb : 3 * h ≤ (h + 1) ^ 2 := by
      nlinarith [Nat.mul_le_mul_left h (show 1 ≤ h by omega)]
    exact hb.trans ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 8)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right hf 1) _))
  have hys : 2 * N + 3 ≤ y ^ 130 := upperCutoff_bounds (by decide : (64 : ℕ) ≠ 0) (by omega) hy
  have hyM : y ≤ 2 * N + 3 := (upperCutoff_le (d := 64) (N := N) (by decide)).trans (by omega)
  have hμ := reciprocalMass_gap_le (H := H) (D := 130) (by omega : 1 < y) hyM hys
  have hSmall : reciprocalMass (primesIn 0 H) ≤ s / 8 := by
    exact smallMass_le_div hs hB (reciprocalMass_nonneg _) (by linarith only [hS]) (lowerCut_moment2 hs)
  have hMass' : 3 * s / 4 ≤ reciprocalMass P := by
    have hg : s - reciprocalMass P ≤ reciprocalMass (primesIn 0 H) + (260 : ℝ) := by
      dsimp only [s, P, fullMass]
      simpa only [Nat.cast_ofNat, Nat.cast_mul, show (2 : ℝ) * 130 = 260 by norm_num] using hμ.2
    linarith only [hg, hSmall, hS, hB]
  have hMass : reciprocalMass P ≤ s := by
    dsimp only [P, s, fullMass]
    exact sub_nonneg.mp hμ.1
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQ : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNr
  have hroom : 3 * h ≤ N + 4 := by
    have h₁ : 1 + s ≤ Real.sqrt N := by
      simpa only [pow_one, one_mul] using ((div_lt_iff₀ hQ).mp he₁).le
    have h₉ : (9 : ℝ) ≤ N := by exact_mod_cast hN
    have h₂ : Real.sqrt (N : ℝ) ≤ (N : ℝ) / 3 := by
      apply (sq_le_sq₀ hQ.le (div_nonneg hNr.le (by norm_num))).mp
      rw [Real.sq_sqrt hNr.le]
      nlinarith only [mul_le_mul_of_nonneg_right h₉ hNr.le]
    exact_mod_cast (show (3 : ℝ) * (h : ℝ) ≤ (N : ℝ) + 4 by linarith only [hhw, h₁, h₂])
  have hInv : (Real.sqrt (N : ℝ))⁻¹ ≤ (s : ℝ)⁻¹ ^ 6 := by
    rw [inv_pow]
    have hh' : s ^ 6 ≤ Real.sqrt N := by
      have h' := ((div_lt_iff₀ hQ).mp he₆).le
      exact (pow_le_pow_left₀ hs₀.le (by linarith only : s ≤ 1 + s) 6).trans (by simpa using h')
    exact inv_anti₀ (pow_pos hs₀ _) hh'
  have hPow : y ^ (2 * 32) ≤ N := by
    dsimp only [y]
    exact Nat.pow_nthRoot_le (n := 64) (Or.inl (by decide))
  have hMix : mixedError P H N ≤ ((4 : ℝ) ^ 32 + K) * s⁻¹ ^ 6 :=
    mixedError_le_cutoff (by omega : 0 < N) hy (primesIn_card_le H y) hPow hs hH hInv
  have hRem : (1 + reciprocalMass (primesIn 0 H)) ^ 16 / s ^ 8 ≤ 4 * A * s⁻¹ ^ 6 :=
    remainderMoment_div_le hs hA (lowerCut_moment16 hs)
  have hb := hC' up (N := N) (H := H) (y := y) (h := h) (s := s)
    (by omega : 0 < N) hh hs (by omega : 1 < y) hys (by omega : 3 ≤ H)
    hHh hroom hMass hMass'
  rw [mul_assoc C]
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hR : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hInv' : (s : ℝ)⁻¹ ^ 6 ≤ (h : ℝ)⁻¹ ^ 6 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hs₀.le) (inv_anti₀ (zero_lt_one.trans_le hR) hhw) _
  have hEight : (h : ℝ)⁻¹ ^ 8 ≤ (h : ℝ)⁻¹ ^ 6 :=
    pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hR)) (inv_le_one_of_one_le₀ hR) (by decide)
  calc
    _ ≤ (h : ℝ)⁻¹ ^ 6 + ((4 : ℝ) ^ 32 + K) * (s : ℝ)⁻¹ ^ 6 + 4 * A * (s : ℝ)⁻¹ ^ 6 :=
      add_le_add (add_le_add hEight hMix) hRem
    _ ≤ (h : ℝ)⁻¹ ^ 6 + ((4 : ℝ) ^ 32 + K) * (h : ℝ)⁻¹ ^ 6 + 4 * A * (h : ℝ)⁻¹ ^ 6 :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hInv' (by positivity)))
        (mul_le_mul_of_nonneg_left hInv' (by positivity))
    _ = _ := by ring

end Mo414280

open Filter Topology
open Mo414280

theorem OMA.solution : type_of% @OMA.S_mo_414280.main := by
  change ∃ L : ℝ, Tendsto (average divisorCount (· < ·)) atTop (𝓝 L) ∧
    Tendsto (average divisorCount (· > ·)) atTop (𝓝 L)
  obtain ⟨C, hC, hDecay⟩ := eventual_medium_run_decay
  have hW : ∀ᶠ N : ℕ in atTop, 1 + fullMass N ≤ 3 * (runWindow N : ℝ) := by
    filter_upwards [tendsto_fullMass.eventually_ge_atTop 2, tendsto_runWindow.eventually_ge_atTop 1] with N hs hw
    have ht : fullMass N < (runWindow N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hw' : (1 : ℝ) ≤ runWindow N := by exact_mod_cast hw
    linarith
  exact ⟨∑' k, rate k,
    tendsto_average_of_runWindow true tendsto_runWindow hW hC (hDecay.mono fun _ h => h true),
    tendsto_average_of_runWindow false tendsto_runWindow hW hC (hDecay.mono fun _ h => h false)⟩
