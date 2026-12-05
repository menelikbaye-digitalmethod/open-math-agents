import OMAStatements.S_mo_225929

/-!
# A boundedness criterion for prime floors of all positive powers

Sébastien Palcoux's search (https://mathoverflow.net/a/436991) starts at 2.
At the first exponent with composite floor it jumps to the corresponding root
of the next prime. We encode a root as a pair of natural numbers. A bounded
orbit yields increasingly long prime prefixes and converges to a solution.
Two consecutive composites at a fourth power rule out spurious integral
endpoints when passing to the limit.

Original question: https://mathoverflow.net/questions/225929
Credit: @UlteriorAI.
-/

namespace OMA.R_mo_225929_R1

open Filter Set
open scoped Topology

/-- The state `(p,k)` represents the positive-degree root with degree `k+1`.
At twice that degree the floor is exactly the square of `p`. -/
theorem exists_failed_exponent (p k : ℕ) :
    ∃ j : ℕ, ¬ (Nat.nthRoot (k + 1) (p ^ (j + 1))).Prime := by
  refine ⟨2 * k + 1, ?_⟩
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul,
    Nat.nthRoot_pow (Nat.succ_ne_zero k)]
  exact Nat.Prime.not_prime_pow (by decide)

/-- Searching offsets starts the next-prime search at the given threshold. -/
theorem exists_prime_offset (a : ℕ) : ∃ g : ℕ, (a + g).Prime := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes a
  exact ⟨p - a, by rwa [show a + (p - a) = p by omega]⟩

lemma least_prime_offset_le {a b : ℕ} (hab : a ≤ b) (hb : b.Prime) :
    a + Nat.find (exists_prime_offset a) ≤ b := by
  have hg : (a + (b - a)).Prime := by rwa [show a + (b - a) = b by omega]
  have h := Nat.find_min' (exists_prime_offset a) hg
  omega

/-- A uniform integer bound for the unique greedy orbit. The degree stored in
the second coordinate is offset by one so that it is always positive. -/
def H1 : Prop :=
  ∃ (B : ℕ) (s : ℕ → ℕ × ℕ), s 0 = (2, 0) ∧
    (∀ t, let p := (s t).1
          let k := (s t).2
          let j := Nat.find (exists_failed_exponent p k)
          let a := Nat.nthRoot (k + 1) (p ^ (j + 1))
          s (t + 1) = (a + 1 + Nat.find (exists_prime_offset (a + 1)), j)) ∧
    ∀ t, (s t).1 ≤ B ^ ((s t).2 + 1)

/-- Sequential closure of the power conditions when each exponent eventually
has prime floor. There is no continuity assumption on the floor function. -/
def H2 : Prop :=
  ∀ (x : ℕ → ℝ) (d : ℝ), 2 ≤ d → Tendsto x atTop (𝓝 d) →
    (∀ n : ℕ, 1 ≤ n → ∀ᶠ t in atTop, Nat.Prime ⌊x t ^ n⌋₊) →
    ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊d ^ n⌋₊

lemma prime_in_window {y : ℕ → ℝ} {u : ℝ} (hy : Tendsto y atTop (𝓝 u))
    (hp : ∀ᶠ t in atTop, Nat.Prime ⌊y t⌋₊) {a b : ℕ}
    (ha : (a : ℝ) < u) (hb : u < (b : ℝ) + 1) :
    ∃ q : ℕ, a ≤ q ∧ q ≤ b ∧ q.Prime := by
  obtain ⟨t, ht, hlow, hhigh⟩ :=
    (hp.and ((hy.eventually (eventually_gt_nhds ha)).and
      (hy.eventually (eventually_lt_nhds hb)))).exists
  refine ⟨⌊y t⌋₊, Nat.le_floor hlow.le, ?_, ht⟩
  have h : ⌊y t⌋₊ < b + 1 := (Nat.floor_lt ((Nat.cast_nonneg a).trans hlow.le)).2
    (by exact_mod_cast hhigh)
  omega

lemma composite_before_fourth_power (b : ℕ) (hb : 2 ≤ b) : ¬ (b ^ 4 - 1).Prime := by
  have hs : 4 ≤ b ^ 2 := by nlinarith [Nat.zero_le ((b - 2) ^ 2)]
  have he : b ^ 4 - 1 = (b ^ 2 - 1) * (b ^ 2 + 1) := by
    have hk : 1 ≤ b ^ 2 := by omega
    have hcancel := Nat.sub_add_cancel hk
    have hfac : (b ^ 2 - 1) * (b ^ 2 + 1) + 1 = b ^ 4 := by
      nlinarith only [congrArg (fun z : ℕ => z * (b ^ 2 + 1)) hcancel, hcancel]
    omega
  rw [he]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- At a nonintegral power, a small open interval determines its floor.
At an integral power `b`, the floors near `b^4` are both composite. -/
theorem prime_prefix_limit : H2 := by
  intro x d hd hlim hprime n hn
  let b := ⌊d ^ n⌋₊
  have hdpos : 0 ≤ d := by linarith
  have hlow : (b : ℝ) ≤ d ^ n := Nat.floor_le (pow_nonneg hdpos n)
  rcases hlow.lt_or_eq with hlt | heq
  · obtain ⟨p, hp1, hp2, hp⟩ := prime_in_window (hlim.pow n) (hprime n hn) hlt
      (Nat.lt_floor_add_one (d ^ n))
    have : p = b := by omega
    change b.Prime
    simpa only [this] using hp
  · have hb : 2 ≤ b := by
      have h : (2 : ℝ) ≤ (b : ℝ) := heq.symm ▸
        (hd.trans (le_self_pow₀ (by linarith) (by omega : n ≠ 0)))
      exact_mod_cast h
    have hid : d ^ (n * 4) = ((b ^ 4 : ℕ) : ℝ) := by
      rw [pow_mul, ← heq, Nat.cast_pow]
    have hk : 1 ≤ b ^ 4 := Nat.one_le_pow _ _ (by omega)
    have ha : ((b ^ 4 - 1 : ℕ) : ℝ) < d ^ (n * 4) := by
      rw [hid]
      exact_mod_cast (show b ^ 4 - 1 < b ^ 4 by omega)
    have hc : d ^ (n * 4) < ((b ^ 4 : ℕ) : ℝ) + 1 := by rw [hid]; linarith
    obtain ⟨p, hpl, hpu, hp⟩ := prime_in_window (hlim.pow (n * 4))
      (hprime (n * 4) (by omega)) ha hc
    have hcases : p = b ^ 4 - 1 ∨ p = b ^ 4 := by omega
    rcases hcases with rfl | rfl
    · exact (composite_before_fourth_power b hb hp).elim
    · exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 4) hp).elim

/-- Integer root extraction computes the floor of every power of the current
real root, including when that power is an integer. -/
lemma floor_of_root_power {x : ℝ} {p k : ℕ} (hx : 0 ≤ x) (hroot : x ^ (k + 1) = p)
    (n : ℕ) : Nat.nthRoot (k + 1) (p ^ n) = ⌊x ^ n⌋₊ := by
  have he : (x ^ n) ^ (k + 1) = (p : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hroot]
  apply Nat.nthRoot_eq_of_le_of_lt
  · have hlo := pow_le_pow_left₀ (Nat.cast_nonneg ⌊x ^ n⌋₊)
      (Nat.floor_le (pow_nonneg hx n)) (k + 1)
    rw [he] at hlo
    exact_mod_cast hlo
  · have hhi := (pow_lt_pow_iff_left₀ (pow_nonneg hx n)
      (by positivity : (0 : ℝ) ≤ (⌊x ^ n⌋₊ : ℝ) + 1) (Nat.succ_ne_zero k)).2
        (Nat.lt_floor_add_one (x ^ n))
    rw [he] at hhi
    exact_mod_cast hhi

/-- Under a bound on the represented roots, there are only finitely many
different integer states of any bounded degree. -/
lemma eventually_large_degree {s : ℕ → ℕ × ℕ} (hinj : Function.Injective s)
    {B : ℕ} (hB : 1 ≤ B) (hbound : ∀ t, (s t).1 ≤ B ^ ((s t).2 + 1)) (N : ℕ) :
    ∀ᶠ t in atTop, N ≤ (s (t + 1)).2 := by
  let box : Set (ℕ × ℕ) := Iic (B ^ (N + 1)) ×ˢ Iic N
  have hfinite : box.Finite := (finite_Iic _).prod (finite_Iic _)
  obtain ⟨T, hT⟩ := (hfinite.preimage hinj.injOn).bddAbove
  filter_upwards [eventually_ge_atTop T] with t ht
  by_contra! h
  have hmem : s (t + 1) ∈ box := ⟨(hbound _).trans
    (pow_le_pow_right₀ hB (by omega)), h.le⟩
  have hle : t + 1 ≤ T := hT (show t + 1 ∈ s ⁻¹' box from hmem)
  omega

/-- Each jump increases the root, passes the initial prime exponents, and
stays below every global solution that lay above the old root. -/
lemma jump_properties {p k r j : ℕ} {x y : ℝ}
    (hx : 0 ≤ x) (hxp : x ^ (k + 1) = p)
    (hy : 0 ≤ y) (hyr : y ^ (j + 1) = r)
    (hj : j = Nat.find (exists_failed_exponent p k))
    (hr : let a := Nat.nthRoot (k + 1) (p ^ (j + 1))
          r = a + 1 + Nat.find (exists_prime_offset (a + 1))) :
    x < y ∧ (∀ i < j, Nat.Prime ⌊x ^ (i + 1)⌋₊) ∧
      ∀ d : ℝ, x ≤ d → (∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊d ^ n⌋₊) → y ≤ d := by
  let a := Nat.nthRoot (k + 1) (p ^ (j + 1))
  have haf : a = ⌊x ^ (j + 1)⌋₊ := floor_of_root_power hx hxp _
  have hbad : ¬ a.Prime := by
    dsimp only [a]
    rw [hj]
    exact Nat.find_spec (exists_failed_exponent p k)
  have har : a + 1 ≤ r := by
    rw [hr]
    exact Nat.le_add_right _ _
  refine ⟨(pow_lt_pow_iff_left₀ hx hy (Nat.succ_ne_zero j)).1 ?_, ?_, ?_⟩
  · calc
      x ^ (j + 1) < (a : ℝ) + 1 := by rw [haf]; exact Nat.lt_floor_add_one _
      _ ≤ (r : ℝ) := by exact_mod_cast har
      _ = y ^ (j + 1) := hyr.symm
  · intro i hi
    rw [← floor_of_root_power hx hxp]
    exact not_not.mp (Nat.find_min (exists_failed_exponent p k) (hi.trans_eq hj))
  · intro d hxd hd
    have hle : a ≤ ⌊d ^ (j + 1)⌋₊ := haf.trans_le
      (Nat.floor_mono (pow_le_pow_left₀ hx hxd _))
    have hprime := hd (j + 1) (by omega)
    have hlt : a < ⌊d ^ (j + 1)⌋₊ := hle.lt_of_ne (fun h => hbad (h ▸ hprime))
    have hmin : r ≤ ⌊d ^ (j + 1)⌋₊ := by
      rw [hr]
      exact least_prime_offset_le hlt hprime
    apply (pow_le_pow_iff_left₀ hy (hx.trans hxd) (Nat.succ_ne_zero j)).1
    rw [hyr]
    exact (Nat.cast_le.mpr hmin).trans (Nat.floor_le (pow_nonneg (hx.trans hxd) _))

/-- Any solution bounds the integer orbit. Conversely a bounded orbit
converges to the least solution. -/
theorem orbit_criterion (s : ℕ → ℕ × ℕ) (hstart : s 0 = (2, 0))
    (hstep : ∀ t, let p := (s t).1
                  let k := (s t).2
                  let j := Nat.find (exists_failed_exponent p k)
                  let a := Nat.nthRoot (k + 1) (p ^ (j + 1))
                  s (t + 1) = (a + 1 + Nat.find (exists_prime_offset (a + 1)), j))
    (closed : H2) :
    ((∃ d : ℝ, ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊d ^ n⌋₊) →
      ∃ B : ℕ, ∀ t, (s t).1 ≤ B ^ ((s t).2 + 1)) ∧
    ((∃ B : ℕ, ∀ t, (s t).1 ≤ B ^ ((s t).2 + 1)) →
      ∃ d, IsLeast {z : ℝ | ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊z ^ n⌋₊} d ∧
        Tendsto (fun t => ((s t).1 : ℝ) ^ ((((s t).2 + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 d)) := by
  let value (z : ℕ × ℕ) := (z.1 : ℝ) ^ (((z.2 + 1 : ℕ) : ℝ)⁻¹)
  let x (t : ℕ) := value (s t)
  have hx (t : ℕ) : 0 ≤ x t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow (t : ℕ) : x t ^ ((s t).2 + 1) = ((s t).1 : ℝ) :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (Nat.succ_ne_zero _)
  have hzero : x 0 = 2 := by simp [x, value, hstart]
  have jumps (t : ℕ) : x t < x (t + 1) ∧
      (∀ i < (s (t + 1)).2, Nat.Prime ⌊x t ^ (i + 1)⌋₊) ∧
      ∀ d : ℝ, x t ≤ d → (∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊d ^ n⌋₊) → x (t + 1) ≤ d := by
    have hj := congrArg Prod.snd (hstep t)
    apply jump_properties (hx t) (hpow t) (hx (t + 1)) (hpow (t + 1)) hj
    rw [show (s (t + 1)).2 = Nat.find (exists_failed_exponent (s t).1 (s t).2) from hj]
    exact congrArg Prod.fst (hstep t)
  have strict : StrictMono x := strictMono_nat_of_lt_succ (fun t => (jumps t).1)
  have dominates (d : ℝ) (hd : ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊d ^ n⌋₊) :
      ∀ t, x t ≤ d := by
    intro t
    induction t with
    | zero =>
      rw [hzero]
      have hp : Nat.Prime ⌊d⌋₊ := by simpa using hd 1 (by decide)
      exact_mod_cast (Nat.le_floor_iff' (R := ℝ) (by decide : 2 ≠ 0)).1 hp.two_le
    | succ t ih => exact (jumps t).2.2 d ih hd
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨B, hB⟩ := exists_nat_ge d
    refine ⟨B, fun t => ?_⟩
    have hle := pow_le_pow_left₀ (hx t) ((dominates d hd t).trans hB) ((s t).2 + 1)
    rw [hpow t] at hle
    exact_mod_cast hle
  · rintro ⟨B, hB⟩
    have hBpos : 1 ≤ B := by
      have h := hB 0
      simp [hstart] at h
      omega
    have bdd : BddAbove (range x) := by
      refine ⟨(B : ℝ), ?_⟩
      rintro _ ⟨t, rfl⟩
      apply (pow_le_pow_iff_left₀ (hx t) (Nat.cast_nonneg B) (Nat.succ_ne_zero _)).1
      rw [hpow t]
      exact_mod_cast hB t
    let d := ⨆ t, x t
    have hlim : Tendsto x atTop (𝓝 d) := tendsto_atTop_ciSup strict.monotone bdd
    have hd : 2 ≤ d := hzero ▸ le_ciSup bdd 0
    have hinj : Function.Injective s := fun a b hab => strict.injective (congrArg value hab)
    have hprefix (n : ℕ) (hn : 1 ≤ n) : ∀ᶠ t in atTop, Nat.Prime ⌊x t ^ n⌋₊ := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      filter_upwards [eventually_large_degree hinj hBpos hB (i + 1)] with t ht
      exact (jumps t).2.1 i ht
    refine ⟨d, ⟨closed x d hd hlim hprefix, ?_⟩, hlim⟩
    intro z hz
    exact ciSup_le (dominates z hz)

/-- The boundedness criterion also follows from any solution. -/
theorem bound_of_solution (h : ∃ d : ℝ, ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊d ^ n⌋₊) : H1 := by
  let step (z : ℕ × ℕ) : ℕ × ℕ :=
    let j := Nat.find (exists_failed_exponent z.1 z.2)
    let a := Nat.nthRoot (z.2 + 1) (z.1 ^ (j + 1))
    (a + 1 + Nat.find (exists_prime_offset (a + 1)), j)
  let s (t : ℕ) := step^[t] (2, 0)
  have hiterate (t : ℕ) : s (t + 1) = step (s t) := Function.iterate_succ_apply' _ _ _
  obtain ⟨B, hB⟩ := (orbit_criterion s rfl hiterate prime_prefix_limit).1 h
  exact ⟨B, s, rfl, hiterate, hB⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_225929.main := by
  rintro ⟨B, s, hstart, hstep, hB⟩ closed
  obtain ⟨d, hd⟩ := (orbit_criterion s hstart hstep closed).2 ⟨B, hB⟩
  exact ⟨d, hd.1.1⟩

end OMA.R_mo_225929_R1
