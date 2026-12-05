import OMAStatements.S_oeis_a396847

/-!
The increasing polynomial iterates stabilize coefficient by coefficient. At a
nonnegative input their boundedness is equivalent to convergence of the resulting
series. The bounded-orbit domain consists of the inputs whose iterates stay at most
one, so its supremum belongs to it. If the limit there were below one, a geometric
tail estimate would give a larger input with a bounded orbit.
-/

namespace OMA.A396847
open OMA.S_oeis_a396847 Polynomial Finset Filter
open scoped Topology

noncomputable def value (n : ℕ) (x : ℝ) := (F n).eval₂ (Nat.castRingHom ℝ) x

theorem value_zero (x : ℝ) : value 0 x = x + x^2 := by simp [value, F]

theorem value_succ (n : ℕ) (x : ℝ) :
    value (n+1) x = value n x + (value n x)^(Nat.nth Nat.Prime (n+1)) := by
  simp [value, F, eval₂_add, eval₂_pow]

theorem value_continuous (n : ℕ) : Continuous (value n) := by
  induction n with
  | zero =>
    change Continuous (fun x : ℝ => value 0 x)
    simp only [value_zero]
    fun_prop
  | succ n ih =>
    change Continuous (fun x : ℝ => value (n+1) x)
    simp only [value_succ]
    exact ih.add (ih.pow _)

private theorem X_dvd_F (n : ℕ) : (X : ℕ[X]) ∣ F n := by
  induction n with
  | zero => exact dvd_add (dvd_refl _) (dvd_pow_self _ (by decide : 2 ≠ 0))
  | succ n ih =>
    exact dvd_add ih (ih.trans (dvd_pow_self _ (Nat.prime_nth_prime _).ne_zero))

private theorem coeff_mono (k : ℕ) : Monotone (fun n => (F n).coeff k) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [F, coeff_add]

theorem coeff_stable {k n : ℕ} (hkn : k ≤ n) : (F n).coeff k = a k := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    have hp := Nat.add_two_le_nth_prime (n+1)
    have hX := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_F n) (Nat.nth Nat.Prime (n+1)))
    rw [F, coeff_add, hX k (by omega), add_zero, ih]

private theorem coeff_le_a (n k : ℕ) : (F n).coeff k ≤ a k := by
  rcases le_total n k with h|h
  · exact coeff_mono k h
  · exact (coeff_stable h).le

private theorem partial_le_value (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ range N, (a k : ℝ)*x^k ≤ value N x := by
  let M := max N ((F N).natDegree + 1)
  rw [value, eval₂_eq_sum_range' _ (show (F N).natDegree < M by dsimp [M]; omega)]
  calc
    _ = ∑ k ∈ range N, (((F N).coeff k : ℕ) : ℝ)*x^k := by
      apply sum_congr rfl
      intro k hk
      rw [coeff_stable (mem_range.mp hk).le]
    _ ≤ ∑ k ∈ range M, (((F N).coeff k : ℕ) : ℝ)*x^k := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
      intros
      positivity

private theorem value_le_partial (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    value n x ≤ ∑ k ∈ range ((F n).natDegree+1), (a k : ℝ)*x^k := by
  rw [value, eval₂_eq_sum_range]
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coeff_le_a n k)) (pow_nonneg hx k)

theorem series_iff {x t : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => (a n : ℝ)*x^n) t ↔ Tendsto (fun n => value n x) atTop (𝓝 t) := by
  have pos (n : ℕ) : 0 ≤ (a n : ℝ)*x^n := by positivity
  have forward {v : ℝ} (hs : HasSum (fun n => (a n : ℝ)*x^n) v) :
      Tendsto (fun n => value n x) atTop (𝓝 v) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hs.tendsto_sum_nat) tendsto_const_nhds
    · exact fun n => partial_le_value n hx
    · intro n
      exact (value_le_partial n hx).trans (sum_le_hasSum _ (fun i _ => pos i) hs)
  refine ⟨forward, fun hv => ?_⟩
  have mono : Monotone (fun n => value n x) := by
    apply monotone_nat_of_le_succ
    intro n
    have nn : 0 ≤ value n x := by
      rw [value, eval₂_eq_sum_range]
      exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)
    rw [value_succ]
    exact le_add_of_nonneg_right (pow_nonneg nn _)
  have bound (n : ℕ) : value n x ≤ t :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hv ((eventually_ge_atTop n).mono fun m hm => mono hm)
  obtain ⟨v, hs⟩ := summable_of_sum_range_le pos (fun n => (partial_le_value n hx).trans (bound n))
  exact tendsto_nhds_unique (forward hs) hv ▸ hs

end OMA.A396847

namespace OMA.A396847
open Set Filter Topology

def orbit (e : ℕ → ℕ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => orbit e n x + (orbit e n x)^(e n)

theorem orbit_zero (e : ℕ → ℕ) (x : ℝ) : orbit e 0 x = x := rfl

theorem orbit_succ (e : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    orbit e (n+1) x = orbit e n x + (orbit e n x)^(e n) := rfl

theorem orbit_nonneg {e : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ orbit e n x := by
  induction n with
  | zero => exact hx
  | succ n ih => exact add_nonneg ih (pow_nonneg ih _)

theorem orbit_monotone {e : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Monotone (fun n => orbit e n x) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_add_of_nonneg_right (pow_nonneg (orbit_nonneg hx n) _)

theorem bounded_iff {e : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) :
    BddAbove (range (fun n => orbit e n x)) ↔ ∀ n, orbit e n x ≤ 1 := by
  refine ⟨?_,fun h => ⟨1, by simpa [upperBounds] using h⟩⟩
  rintro ⟨M,hM⟩ n
  by_contra! hn
  have grow (k : ℕ) : orbit e n x + k ≤ orbit e (n+k) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have one : 1 ≤ orbit e (n+k) x :=
        hn.le.trans (orbit_monotone hx (Nat.le_add_right n k))
      have inc : 1 ≤ orbit e (n+k) x ^ (e (n+k)) := one_le_pow₀ one
      rw [Nat.cast_succ]
      change orbit e n x + ((k:ℝ)+1) ≤ orbit e (n+k) x + orbit e (n+k) x ^ e (n+k)
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (M - orbit e n x)
  have hb : orbit e (n+k) x ≤ M := hM (Set.mem_range_self _)
  linarith [grow k]

def domain (e : ℕ → ℕ) : Set ℝ := {x | 0 ≤ x ∧ ∀ n, orbit e n x ≤ 1}

theorem orbit_continuous (e : ℕ → ℕ) (n : ℕ) : Continuous (orbit e n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.add (ih.pow _)

private theorem domain_bounded (e : ℕ → ℕ) : BddAbove (domain e) :=
  ⟨1,fun _ hx => hx.2 0⟩

theorem endpoint_mem (e : ℕ → ℕ) (he : ∀ n, n+1 ≤ e n) : sSup (domain e) ∈ domain e := by
  have closed : IsClosed (domain e) := by
    have seteq : domain e = Ici 0 ∩ ⋂ n, {x : ℝ | orbit e n x ≤ 1} := by
      ext x
      simp [domain]
    rw [seteq]
    exact isClosed_Ici.inter (isClosed_iInter fun n => isClosed_le (orbit_continuous e n) continuous_const)
  have zero (n) : orbit e n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n h => simp [orbit,h,zero_pow (by have := he n; omega : e n ≠ 0)]
  exact closed.csSup_mem ⟨0,le_rfl,fun n => by simp [zero]⟩ (domain_bounded e)

private theorem trap {e : ℕ → ℕ} (he : ∀ n, n+1 ≤ e n) {B x : ℝ}
    (hx : 0 ≤ x) (hB : 0 ≤ B) (h1 : B < 1) {N : ℕ}
    (hN : orbit e N x + B^(N+1)/(1-B) ≤ B) :
    x ∈ domain e := by
  have pos : 0 < 1-B := by linarith
  have tail (k) : orbit e (N+k) x + B^(N+k+1)/(1-B) ≤ B := by
    induction k with
    | zero => simpa using hN
    | succ k ih =>
      have bound : orbit e (N+k) x ≤ B := by
        have hpow := div_nonneg (pow_nonneg hB (N+k+1)) pos.le
        linarith
      have inc : (orbit e (N+k) x)^(e (N+k)) ≤ B^(N+k+1) :=
        (pow_le_pow_left₀ (orbit_nonneg hx _) bound _).trans
          (pow_le_pow_of_le_one hB h1.le (he (N+k)))
      have dif : B^(N+k+1) + B^(N+k+1+1)/(1-B) = B^(N+k+1)/(1-B) := by
        rw [pow_succ B (N+k+1)]
        field_simp
        ring
      change orbit e (N+k) x + (orbit e (N+k) x)^(e (N+k)) + B^(N+k+1+1)/(1-B) ≤ B
      linarith
  refine ⟨hx,fun n => ?_⟩
  have bound (k) : orbit e (N+k) x ≤ 1 := by
    have := div_nonneg (pow_nonneg hB (N+k+1)) pos.le
    linarith [tail k]
  rcases le_total n N with h | h
  · exact (orbit_monotone hx h).trans (by simpa using bound 0)
  · simpa [Nat.add_sub_of_le h] using bound (n-N)

/-- At the largest nonnegative initial condition with a bounded orbit,
the iterates increase to one. -/
theorem endpoint (e : ℕ → ℕ) (he : ∀ n, n+1 ≤ e n) :
    Tendsto (fun n => orbit e n (sSup (domain e))) atTop (𝓝 1) := by
  let r := sSup (domain e)
  have hr : r ∈ domain e := endpoint_mem e he
  have bound := (bounded_iff (e := e) hr.1).mpr hr.2
  let M := ⨆ n, orbit e n r
  have hM : M ≤ 1 := ciSup_le hr.2
  have upper (n : ℕ) : orbit e n r ≤ M := le_ciSup bound n
  have lim : Tendsto (fun n => orbit e n r) atTop (𝓝 M) :=
    tendsto_atTop_ciSup (orbit_monotone hr.1) bound
  suffices M = 1 by simpa only [this] using lim
  by_contra neq
  have lt : M < 1 := lt_of_le_of_ne hM neq
  let B := (M+1)/2
  have mpos : 0 ≤ M := (orbit_nonneg (e := e) hr.1 0).trans (upper 0)
  have mB : M < B := by dsimp [B]; linarith
  have B1 : B < 1 := by dsimp [B]; linarith
  have B0 : 0 ≤ B := mpos.trans mB.le
  have gp := tendsto_pow_atTop_nhds_zero_of_lt_one B0 B1
  have goalpos : 0 < (B-M)*(1-B) := mul_pos (sub_pos.mpr mB) (sub_pos.mpr B1)
  obtain ⟨k,hk⟩ := (gp.eventually_lt_const goalpos).exists
  have hd : B^(k+1)/(1-B) < B-M :=
    (div_lt_iff₀ (sub_pos.mpr B1)).mpr ((pow_le_pow_of_le_one B0 B1.le (Nat.le_succ k)).trans_lt hk)
  have op : IsOpen {x : ℝ | orbit e k x < B - B^(k+1)/(1-B)} :=
    isOpen_lt (orbit_continuous e k) continuous_const
  have mem : r ∈ {x : ℝ | orbit e k x < B - B^(k+1)/(1-B)} := by
    change orbit e k r < _
    linarith [upper k]
  obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp op r mem
  have near : r+δ/2 ∈ Metric.ball r δ := by
    rw [Metric.mem_ball,Real.dist_eq]
    have : r+δ/2-r = δ/2 := by ring
    rw [this,abs_of_pos (by linarith)]
    linarith
  have val := ball near
  change orbit e k (r+δ/2) < _ at val
  have larger := trap he (x := r+δ/2) (by linarith [hr.1]) B0 B1 (N := k) (by linarith)
  have final : r+δ/2 ≤ r := le_csSup (domain_bounded e) larger
  linarith

end OMA.A396847

namespace OMA.A396847
open Filter Set Topology S_oeis_a396847

private theorem large_primes (n : ℕ) : n+1 ≤ Nat.nth Nat.Prime n := by
  exact (Nat.le_succ _).trans (Nat.add_two_le_nth_prime n)

private theorem eval_orbit (n : ℕ) (x : ℝ) :
    value n x = orbit (Nat.nth Nat.Prime) (n+1) x := by
  induction n with
  | zero => simp [value_zero, orbit, Nat.nth_prime_zero_eq_two]
  | succ n ih => rw [value_succ, ih]; rfl

private theorem series_orbit {x t : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => (a n : ℝ)*x^n) t ↔
      Tendsto (fun n => orbit (Nat.nth Nat.Prime) n x) atTop (𝓝 t) := by
  rw [series_iff hx]
  simpa only [eval_orbit] using (tendsto_add_atTop_iff_nat
    (f := fun n => orbit (Nat.nth Nat.Prime) n x) (l := 𝓝 t) 1)

private theorem radius_eq : r = sSup (domain (Nat.nth Nat.Prime)) := by
  unfold r
  congr 1
  ext x
  change (0 ≤ x ∧ Summable (fun n => (a n : ℝ)*x^n)) ↔
    0 ≤ x ∧ ∀ n, orbit (Nat.nth Nat.Prime) n x ≤ 1
  refine and_congr_right fun hx => ?_
  constructor
  · intro hs
    exact (bounded_iff hx).mp ((series_orbit hx).mp hs.hasSum).isBoundedUnder_le.bddAbove_range
  · intro h
    have hb := (bounded_iff hx).mpr h
    exact ((series_orbit hx).mpr (tendsto_atTop_ciSup (orbit_monotone hx) hb)).summable

theorem hanna : HasSum (fun n => (a n : ℝ)*r^n) 1 ∧ Tendsto y atTop (𝓝 1) := by
  have ha := endpoint (Nat.nth Nat.Prime) large_primes
  rw [← radius_eq] at ha
  have hmem := endpoint_mem (Nat.nth Nat.Prime) large_primes
  rw [← radius_eq] at hmem
  refine ⟨(series_orbit hmem.1).mpr ha, ?_⟩
  have eq (n : ℕ) : y n = orbit (Nat.nth Nat.Prime) n r := by
    induction n with
    | zero => rfl
    | succ n ih => rw [y, ih]; rfl
  rw [show y = (fun n => orbit (Nat.nth Nat.Prime) n r) from funext eq]
  exact ha

end OMA.A396847

theorem OMA.solution : type_of% @OMA.S_oeis_a396847.main := OMA.A396847.hanna
