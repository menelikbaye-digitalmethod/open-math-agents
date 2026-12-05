import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1

-- Credit: @jleguina

/-!
# Eight lonely runners on the bounded sieved regime: reduction to a prime sieve

Target: step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3`, the case `k = 7`
(eight runners, speeds `w : Fin 7 → ℕ`) under the sieve conditions of the parent reduction and the
bound `∑_{∅ ≠ S} gcd(w_S) ≤ 28^6`. The eight-runner case of the conjecture is a theorem of
Rosenfeld (arXiv:2509.14111, 2025); this chain proves the bounded regime by a finite sieve.

Method: the prime sieve of Rosenfeld with the setup of Trakulthongchai (arXiv:2511.22427). If no
time is lonely, every prime `p` of a fixed list divides some speed: otherwise the speeds reduce mod
`p` (scaling by a unit, folding signs, sorting) to a tuple `a` with `a 0 = 1`, `a` monotone and
`a 6 ≤ p / 2`, and the hypotheses below give a lonely time `s / (8p)` for every lift `y` of `a`
with one to five even entries and an entry divisible by 8 (the parent's sieve conditions give
these). Some speed is divisible by each of 8, 3, 5 and 7, so the product of the speeds is
divisible by `840` times the product `N` of the 27 primes. AM-GM and
`∑ w ≤ ∑_{∅ ≠ S} gcd(w_S) ≤ 28^6` give `7^7 ∏ w ≤ 28^42`, while `7^7 · 840 · N > 28^42`.
The primes are 31 to 163 except 41; 41 and the primes below 31 do not lift at level `8p`.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1

open Finset

/-- The sieve for the primes 79, 89, 97, 103, 109, 163 on sorted residue tuples. -/
def H1 : Prop :=
  ∀ p ∈ ({79, 89, 97, 103, 109, 163} : Finset ℕ), ∀ a : Fin 7 → ℕ, a 0 = 1 → Monotone a →
    a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

/-- The sieve for the primes 47, 61, 73, 101, 107, 131, 157 on sorted residue tuples. -/
def H2 : Prop :=
  ∀ p ∈ ({47, 61, 73, 101, 107, 131, 157} : Finset ℕ), ∀ a : Fin 7 → ℕ, a 0 = 1 → Monotone a →
    a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

/-- The sieve for the primes 37, 59, 67, 71, 113, 137, 151 on sorted residue tuples. -/
def H3 : Prop :=
  ∀ p ∈ ({37, 59, 67, 71, 113, 137, 151} : Finset ℕ), ∀ a : Fin 7 → ℕ, a 0 = 1 → Monotone a →
    a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

/-- The sieve for the primes 31, 43, 53, 83, 127, 139, 149 on sorted residue tuples. -/
def H4 : Prop :=
  ∀ p ∈ ({31, 43, 53, 83, 127, 139, 149} : Finset ℕ), ∀ a : Fin 7 → ℕ, a 0 = 1 → Monotone a →
    a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ, (∀ i, y i % p = a i) →
    1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
    (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

/-- A point `q + f` with `q` an integer and `1/8 ≤ f ≤ 7/8` is at distance at least `1/8` from
`0` on the unit circle. -/
theorem dist_ge_eighth (y f : ℝ) (q : ℤ) (hy : y = q + f) (h1 : 1 / 8 ≤ f) (h2 : f ≤ 7 / 8) :
    dist (y : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ) := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hy]
  have h8 : ((7 + 1 : ℕ) : ℝ) = 8 := by norm_num
  rw [h8, ge_iff_le]
  generalize round ((q : ℝ) + f) = m
  rcases le_or_gt (m - q) 0 with h | h
  · have h' : ((m : ℝ) - q) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - q := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - q := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

/-- A residue `s x mod 8p` in `[p, 7p]` makes `s / (8p)` a lonely time for the speed `x`. -/
theorem lonely_of_mod (p s x : ℕ) (hp : 0 < p) (h1 : p ≤ s * x % (8 * p))
    (h2 : s * x % (8 * p) ≤ 7 * p) :
    dist ((((s : ℝ) / (8 * p : ℝ)) * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < 8 * p := by positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = s * x / (8 * p) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = s * x % (8 * p) := ⟨_, rfl⟩
  rw [← hr] at h1 h2
  have hdm : ((s : ℝ) * x) = (8 * p : ℝ) * (q : ℝ) + (r : ℝ) := by
    have := (Nat.div_add_mod (s * x) (8 * p)).symm
    rw [← hq, ← hr] at this
    exact_mod_cast this
  have h1' : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
  have h2' : (r : ℝ) ≤ 7 * (p : ℝ) := by exact_mod_cast h2
  refine dist_ge_eighth _ ((r : ℝ) / (8 * p : ℝ)) (q : ℤ) ?_ ?_ ?_
  · rw [Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN]
    linarith
  · rw [div_le_iff₀ hN]
    linarith

/-- AM-GM for seven nonnegative reals. -/
theorem amgm7 (z : Fin 7 → ℝ) (hz : ∀ i, 0 ≤ z i) : ∏ i, z i ≤ ((∑ i, z i) / 7) ^ 7 := by
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) (fun _ => (1 / 7 : ℝ)) z
    (fun _ _ => by norm_num) (by simp) (fun i _ => hz i)
  have hl : (∏ i, z i ^ (1 / 7 : ℝ)) ^ 7 = ∏ i, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i)]
    norm_num
  have hr : ∑ i, (1 / 7 : ℝ) * z i = (∑ i, z i) / 7 := by
    rw [← Finset.mul_sum]
    ring
  rw [← hl, ← hr]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hz i) _)) h 7

/-- AM-GM in natural numbers: `7^7 ∏ w ≤ (∑ w)^7`. -/
theorem amgm7_nat (w : Fin 7 → ℕ) : 7 ^ 7 * ∏ i, w i ≤ (∑ i, w i) ^ 7 := by
  have h := amgm7 (fun i => (w i : ℝ)) (fun i => by positivity)
  have h' : (7 : ℝ) ^ 7 * ∏ i, (w i : ℝ) ≤ (∑ i, (w i : ℝ)) ^ 7 := by
    have h7 : ((∑ i, (w i : ℝ)) / 7) ^ 7 = (∑ i, (w i : ℝ)) ^ 7 / 7 ^ 7 := by ring
    rw [h7, le_div_iff₀ (by norm_num)] at h
    linarith
  exact_mod_cast h'

/-- The sum of the speeds is at most the subset-gcd sum. -/
theorem sum_le_gcd_sum (w : Fin 7 → ℕ) :
    ∑ i, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w := by
  have himg : ∑ i, w i = ∑ S ∈ (Finset.univ : Finset (Fin 7)).image (fun i => ({i} : Finset (Fin 7))),
      S.gcd w := by
    rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.gcd_singleton, normalize_eq]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨i, rfl⟩ := hS
    simp
  · intro _ _ _
    exact Nat.zero_le _

/-- `(N - 1) w ≡ -w (mod p)` when `p ∣ N`. -/
theorem neg_mod (N p w : ℕ) (hp : 0 < p) (hN : p ∣ N) (hN1 : 1 ≤ N) (hw : w % p ≠ 0) :
    (N - 1) * w % p = p - w % p := by
  have hsum : ((N - 1) * w + w) % p = 0 := by
    have : (N - 1) * w + w = N * w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN1]
    rw [this]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hN w)
  have h1 := Nat.mod_lt ((N - 1) * w) hp
  have h2 := Nat.mod_lt w hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk0 | hk0
      · have : k = 0 := by omega
        rw [this, Nat.mul_zero] at hk
        omega
      · omega
    · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2
      omega
  rw [hk1, Nat.mul_one] at hk
  omega

/-- Scaling by a unit mod `8p`, folding signs and sorting reduce any `x` (none divisible by `p`,
one to five even entries, an entry divisible by 8) to a sorted tuple `a`. -/
theorem normalize (p : ℕ) (hP : p.Prime) (hp7 : 7 < p)
    (hS : ∀ a : Fin 7 → ℕ, a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ,
      (∀ i, y i % p = a i) → 1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p)
    (x : Fin 7 → ℕ) (hx : ∀ i, ¬ p ∣ x i)
    (h2lo : 1 ≤ (Finset.univ.filter (fun i => 2 ∣ x i)).card)
    (h2hi : (Finset.univ.filter (fun i => 2 ∣ x i)).card ≤ 5) (h8 : ∃ i, 8 ∣ x i) :
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (8 * p) ∧ s * x i % (8 * p) ≤ 7 * p := by
  have hp0 : 0 < p := by omega
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr (hx 0)).symm hP.one_lt
  have hco : Nat.Coprime p 8 := by
    have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hP Nat.prime_two).mpr (by omega)
    have : Nat.Coprime p (2 ^ 3) := Nat.Coprime.pow_right 3 h2
    simpa using this
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hco v 1
  have hu1' : u % p = v % p := hu1
  have hu8 : u % 8 = 1 := hu2
  have hb0 : u * x 0 % p = 1 := by
    rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]; exact hv
  have hpu : ¬ p ∣ u := fun h => by
    have : u * x 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
    omega
  have hbne : ∀ i, u * x i % p ≠ 0 := fun i h =>
    (Nat.Prime.not_dvd_mul hP hpu (hx i)) (Nat.dvd_of_mod_eq_zero h)
  let f : Fin 7 → ℕ := fun i => if u * x i % p ≤ p / 2 then u * x i % p else p - u * x i % p
  have hf : ∀ i, 1 ≤ f i ∧ f i ≤ p / 2 := by
    intro i
    have h1 := hbne i
    have h2 := Nat.mod_lt (u * x i) hp0
    simp only [f]
    split <;> omega
  have hf0 : f 0 = 1 := by
    simp only [f, hb0]
    split <;> omega
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have hm : ∀ i j : Fin 7, i ≤ j → f (Tuple.sort f i) ≤ f (Tuple.sort f j) := fun i j h => hmono h
  have hg0 : f (Tuple.sort f 0) = 1 := by
    have h1 := hm 0 ((Tuple.sort f).symm 0) (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, hf0] at h1
    have := (hf (Tuple.sort f 0)).1
    omega
  have hS' := hS (fun i => f (Tuple.sort f i)) hg0 hmono (hf _).2
  let e : Fin 7 → ℕ := fun i => if u * x (Tuple.sort f i) % p ≤ p / 2 then 1 else 8 * p - 1
  let y : Fin 7 → ℕ := fun i => e i * (u * x (Tuple.sort f i)) % (8 * p)
  have hy : ∀ i : Fin 7, y i % p = f (Tuple.sort f i) := by
    intro i
    simp only [y, e, f]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 8 rfl)]
    by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
    · rw [if_pos hc, if_pos hc, Nat.one_mul]
    · rw [if_neg hc, if_neg hc]
      exact neg_mod (8 * p) p _ hp0 (Dvd.intro_left 8 rfl) (by omega) (hbne _)
  have hy8 : ∀ i : Fin 7, y i % 8 = (e i % 8) * (x (Tuple.sort f i) % 8) % 8 := by
    intro i
    simp only [y]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro p rfl), Nat.mul_mod, Nat.mul_mod u, hu8, Nat.one_mul,
      Nat.mod_mod]
  have he : ∀ i : Fin 7, e i % 8 = 1 ∨ e i % 8 = 7 := by
    intro i
    simp only [e]
    split
    · left; rfl
    · right; omega
  have h2y : ∀ i : Fin 7, 2 ∣ y i ↔ 2 ∣ x (Tuple.sort f i) := by
    intro i
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      ← Nat.mod_mod_of_dvd (y i) (show 2 ∣ 8 by norm_num),
      ← Nat.mod_mod_of_dvd (x (Tuple.sort f i)) (show 2 ∣ 8 by norm_num), hy8 i]
    have hr := Nat.mod_lt (x (Tuple.sort f i)) (show 0 < 8 by norm_num)
    generalize x (Tuple.sort f i) % 8 = r at hr ⊢
    rcases he i with h | h <;> rw [h] <;> interval_cases r <;> simp
  have h8y : ∀ i : Fin 7, 8 ∣ y i ↔ 8 ∣ x (Tuple.sort f i) := by
    intro i
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hy8 i]
    have hr := Nat.mod_lt (x (Tuple.sort f i)) (show 0 < 8 by norm_num)
    generalize x (Tuple.sort f i) % 8 = r at hr ⊢
    rcases he i with h | h <;> rw [h] <;> interval_cases r <;> simp
  have hcard : (Finset.univ.filter (fun i => 2 ∣ y i)).card =
      (Finset.univ.filter (fun i => 2 ∣ x i)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Tuple.sort f) (fun i => h2y i))
  have h8' : ∃ i, 8 ∣ y i := by
    obtain ⟨j, hj⟩ := h8
    refine ⟨(Tuple.sort f).symm j, (h8y _).mpr ?_⟩
    rwa [Equiv.apply_symm_apply]
  obtain ⟨s, hs⟩ := hS' y hy (by omega) (by omega) h8'
  refine ⟨s * u, fun j => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, Tuple.sort f i = j := ⟨(Tuple.sort f).symm j, Equiv.apply_symm_apply _ _⟩
  have hsi := hs i
  simp only [y, e] at hsi
  have hmul : s * (u * x (Tuple.sort f i)) = s * u * x (Tuple.sort f i) := by ring
  by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
  · rw [if_pos hc, Nat.one_mul, Nat.mul_mod_mod, hmul] at hsi
    exact hsi
  · rw [if_neg hc, Nat.mul_mod_mod] at hsi
    have hre : s * ((8 * p - 1) * (u * x (Tuple.sort f i))) =
        (8 * p - 1) * (s * u * x (Tuple.sort f i)) := by ring
    rw [hre] at hsi
    by_cases hz : s * u * x (Tuple.sort f i) % (8 * p) = 0
    · exfalso
      have : (8 * p - 1) * (s * u * x (Tuple.sort f i)) % (8 * p) = 0 := by
        rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
      omega
    · rw [neg_mod (8 * p) (8 * p) _ (by omega) (dvd_refl _) (by omega) hz] at hsi
      have := Nat.mod_lt (s * u * x (Tuple.sort f i)) (show 0 < 8 * p by omega)
      omega

/-- The 27 primes of the sieve are primes above 7. -/
theorem prime_of_mem (p : ℕ) (hp : p ∈ ({79, 89, 97, 103, 109, 163} : Finset ℕ) ∪
    ({47, 61, 73, 101, 107, 131, 157} : Finset ℕ) ∪ ({37, 59, 67, 71, 113, 137, 151} : Finset ℕ) ∪
    ({31, 43, 53, 83, 127, 139, 149} : Finset ℕ)) : p.Prime ∧ 7 < p := by
  rcases Finset.mem_union.mp hp with h | h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

theorem prod_primes : ∏ p ∈ ({79, 89, 97, 103, 109, 163} : Finset ℕ) ∪
    ({47, 61, 73, 101, 107, 131, 157} : Finset ℕ) ∪ ({37, 59, 67, 71, 113, 137, 151} : Finset ℕ) ∪
    ({31, 43, 53, 83, 127, 139, 149} : Finset ℕ), p =
      21737948620448530756778454289288082435527510209796267 := by
  decide

/-- The final count: `7^7 · 840 · N > 28^42`. -/
theorem bound_false (n S : ℕ) (hn : 0 < n)
    (hdvd : 840 * 21737948620448530756778454289288082435527510209796267 ∣ n)
    (hS : S ≤ 28 ^ 6) (hamgm : 7 ^ 7 * n ≤ S ^ 7) : False := by
  have hle := Nat.le_of_dvd hn hdvd
  have hpow : S ^ 7 ≤ (28 ^ 6) ^ 7 := Nat.pow_le_pow_left hS 7
  have hfinal : 7 ^ 7 * (840 * 21737948620448530756778454289288082435527510209796267) ≤
      (28 ^ 6) ^ 7 :=
    le_trans (Nat.mul_le_mul_left _ hle) (le_trans hamgm hpow)
  norm_num at hfinal

/-- At most five speeds are even: six even speeds would make a 6-subset gcd even. -/
theorem even_le_five (w : Fin 7 → ℕ) (hgcd6 : ∀ i₀ : Fin 7, (Finset.univ.erase i₀).gcd w = 1) :
    (Finset.univ.filter (fun i => 2 ∣ w i)).card ≤ 5 := by
  by_contra hc
  have hodd : (Finset.univ.filter (fun i => ¬ 2 ∣ w i)).card ≤ 1 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => 2 ∣ w i)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 7, ∀ j, j ≠ i₀ → 2 ∣ w j := by
    by_cases hex : ∃ i, ¬ 2 ∣ w i
    · obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨i₀, fun j hj => ?_⟩
      by_contra hjn
      have hsub : ({i₀, j} : Finset (Fin 7)) ⊆ Finset.univ.filter (fun i => ¬ 2 ∣ w i) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;>
          assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hj)] at this
      omega
    · exact ⟨0, fun j _ => by_contra fun h => hex ⟨j, h⟩⟩
  have hdvd : 2 ∣ (Finset.univ.erase i₀).gcd w :=
    Finset.dvd_gcd (fun j hj => hi₀ j (Finset.ne_of_mem_erase hj))
  rw [hgcd6 i₀] at hdvd
  omega

/-- If no time is lonely, every prime of the sieve divides some speed. -/
theorem dvd_of_sieve (w : Fin 7 → ℕ)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 7, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ))
    (h2lo : 1 ≤ (Finset.univ.filter (fun i => 2 ∣ w i)).card)
    (h2hi : (Finset.univ.filter (fun i => 2 ∣ w i)).card ≤ 5) (h8 : ∃ i, 8 ∣ w i)
    (p : ℕ) (hp : p.Prime) (hp7 : 7 < p)
    (hP : ∀ a : Fin 7 → ℕ, a 0 = 1 → Monotone a → a 6 ≤ p / 2 → ∀ y : Fin 7 → ℕ,
      (∀ i, y i % p = a i) → 1 ≤ (Finset.univ.filter (fun i => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i => 2 ∣ y i)).card ≤ 5 → (∃ i, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p) :
    p ∣ ∏ i, w i := by
  by_cases hd : ∃ i, p ∣ w i
  · obtain ⟨i, hi⟩ := hd
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  · obtain ⟨s, hs⟩ := normalize p hp hp7 hP w (fun i hi => hd ⟨i, hi⟩) h2lo h2hi h8
    exact absurd ⟨(s : ℝ) / (8 * p : ℝ), by positivity,
      fun i => lonely_of_mod p s (w i) (by omega) (hs i).1 (hs i).2⟩ hno

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 w hpos _ _ hgcd6 hdiv _ _ _ hsum
  have hS : ∑ i, w i ≤ 28 ^ 6 :=
    le_trans (sum_le_gcd_sum w) (le_of_le_of_eq hsum (by decide))
  by_contra hno
  have h2lo : 1 ≤ (Finset.univ.filter (fun i => 2 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 2 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  have key := dvd_of_sieve w hno h2lo (even_le_five w hgcd6) (hdiv 8 (by norm_num) (by norm_num))
  have hdvd_all : ∀ p ∈ ({79, 89, 97, 103, 109, 163} : Finset ℕ) ∪
      ({47, 61, 73, 101, 107, 131, 157} : Finset ℕ) ∪ ({37, 59, 67, 71, 113, 137, 151} : Finset ℕ) ∪
      ({31, 43, 53, 83, 127, 139, 149} : Finset ℕ), p ∣ ∏ i, w i := by
    intro p hp
    have hpp := prime_of_mem p hp
    rcases Finset.mem_union.mp hp with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact key p hpp.1 hpp.2 (h1 p h)
        · exact key p hpp.1 hpp.2 (h2 p h)
      · exact key p hpp.1 hpp.2 (h3 p h)
    · exact key p hpp.1 hpp.2 (h4 p h)
  have hPdvd := Finset.prod_primes_dvd _ (fun a ha => Nat.prime_iff.mp (prime_of_mem a ha).1)
    hdvd_all
  rw [prod_primes] at hPdvd
  have hsmall : ∀ j, 2 ≤ j → j ≤ 8 → j ∣ ∏ i, w i := by
    intro j hj2 hj8
    obtain ⟨i, hi⟩ := hdiv j hj2 hj8
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h840 : 840 ∣ ∏ i, w i := by
    have h24 : 24 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8 3)
      (hsmall 8 (by norm_num) (by norm_num)) (hsmall 3 (by norm_num) (by norm_num))
    have h120 : 120 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by norm_num : Nat.Coprime 24 5) h24 (hsmall 5 (by norm_num) (by norm_num))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 120 7)
      h120 (hsmall 7 (by norm_num) (by norm_num))
  have hcop : Nat.Coprime 840 21737948620448530756778454289288082435527510209796267 := by
    norm_num
  have hall : 840 * 21737948620448530756778454289288082435527510209796267 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h840 hPdvd
  exact bound_false _ _ (Finset.prod_pos (fun i _ => hpos i)) hall hS (amgm7_nat w)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1
