import OMAStatements.S_oeis_a087705

/-!
For the integer map g(n) = floor(5n/3), the first k residues modulo 3
determine n modulo 3^k. Every block of that length therefore has exactly
2^k starting values avoiding zero for k observations. This is the finite
residue-lifting argument of Lagarias and Sloane, Approximate Squaring, §5,
specialized to this floor map (https://neilsloane.com/doc/apsq.pdf).

A natural orbit from n ≥ 2 grows strictly. Its infinite residue itinerary
cannot have a periodic tail because that would identify two different
orbit values. An orbit avoiding zero must consequently contain the pattern
221 or 112. Without either pattern, a repeated digit forces a constant tail.
If all neighboring digits differ, the residues alternate. The two patterns select
the classes 5 and 10 modulo 27.

The rational-to-integer iteration identity is also used in the earlier
oeis-a087705.R2 reduction. The two remaining hypotheses concern only the
integer dynamics in the indicated classes.
-/

namespace OMA.R_oeis_a087705_R1

open OMA.S_oeis_a087705

/-- Reach a multiple of three from a starting value with itinerary 221. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n % 27 = 5 →
  ∃ j : ℕ, 3 ∣ (fun y : ℕ => 5 * y / 3)^[j] n

/-- Reach a multiple of three from a starting value with itinerary 112. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n % 27 = 10 →
  ∃ j : ℕ, 3 ∣ (fun y : ℕ => 5 * y / 3)^[j] n

section IntegerDynamics

variable {g : ℕ → ℕ} (hg : ∀ n, g n = 5 * n / 3)

include hg

/-- The first k residues determine the starting value modulo 3^k. -/
theorem prefix_congruence (k x y : ℕ)
    (h : ∀ j < k, g^[j] x % 3 = g^[j] y % 3) : x ≡ y [MOD 3 ^ k] := by
  induction k generalizing x y with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    have hfirst : x ≡ y [MOD 3] := by simpa [Nat.ModEq] using h 0 (by omega)
    have htail : g x ≡ g y [MOD 3 ^ k] := ih (g x) (g y) (by
      intro j hj
      simpa only [Function.iterate_succ_apply] using h (j + 1) (by omega))
    have hr : 5 * x % 3 = 5 * y % 3 := hfirst.mul_left 5
    have reconstruct (a : ℕ) : 5 * a % 3 + 3 * g a = 5 * a := by
      rw [hg]; exact Nat.mod_add_div _ _
    have lifted := (htail.mul_left' 3).add_left (5 * x % 3)
    rw [reconstruct x, hr, reconstruct y] at lifted
    apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 5 by decide).pow_left (k+1))
    simpa only [pow_succ'] using lifted

/-- In any consecutive block of length 3^k, every length-k residue word occurs once. -/
theorem residue_words_bijective (k b : ℕ) :
    Function.Bijective (fun (r : Fin (3 ^ k)) (j : Fin k) =>
      (⟨g^[j.val] (b + r.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp⟩
  intro r s hrs
  have h := prefix_congruence hg k (b + r.val) (b + s.val) (by
    intro j hj
    exact congrArg Fin.val (congrFun hrs ⟨j, hj⟩))
  have hc := Nat.ModEq.add_left_cancel' b h
  exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt r.isLt,
    Nat.mod_eq_of_lt s.isLt] using hc)

/-- Exactly 2^k starting values per block avoid a multiple of three for k observations. -/
theorem survivor_count (k b : ℕ) :
    Fintype.card {r : Fin (3 ^ k) // ∀ j : Fin k, g^[j.val] (b + r.val) % 3 ≠ 0} = 2 ^ k := by
  classical
  let word := Equiv.ofBijective _ (residue_words_bijective hg k b)
  let nonzero : {a : Fin 3 // a ≠ 0} ≃ Fin 2 :=
    ⟨fun a => a.val.pred a.property, fun i => ⟨i.succ, Fin.succ_ne_zero _⟩,
      fun a => Subtype.ext (Fin.succ_pred a.val a.property), fun i => Fin.pred_succ i⟩
  let restrict := word.subtypeEquiv (p := fun r => ∀ j : Fin k, g^[j.val] (b+r.val) % 3 ≠ 0)
    (q := fun w => ∀ j, w j ≠ 0) (by
      intro r
      constructor
      · intro h j he
        exact h j (congrArg Fin.val he)
      · intro h j he
        exact h j (Fin.ext he))
  calc
    _ = Fintype.card (Fin k → Fin 2) := Fintype.card_congr
      (restrict.trans (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun _ => nonzero)))
    _ = _ := by simp

/-- A set whose orbits avoid zero forever has natural density zero. -/
theorem avoiding_density_zero (S : Set ℕ)
    (hS : ∀ n ∈ S, ∀ j : ℕ, g^[j] n % 3 ≠ 0) :
    Filter.Tendsto (fun N : ℕ => ((S ∩ Set.Iio N).ncard : ℝ) / N) Filter.atTop (nhds 0) := by
  classical
  have count (N k : ℕ) (hN : N ≤ 3 ^ k) : (S ∩ Set.Iio N).ncard ≤ 2 ^ k := by
    let A := (Finset.range N).filter (· ∈ S)
    have hA : S ∩ Set.Iio N = (A : Set ℕ) := by ext n; simp [A, and_comm]
    rw [hA, Set.ncard_coe_finset, ← Fintype.card_coe]
    let put (a : A) : {r : Fin (3 ^ k) // ∀ j : Fin k, g^[j.val] (0 + r.val) % 3 ≠ 0} :=
      ⟨⟨a.val, (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1).trans_le hN⟩,
        fun j => by simpa only [Nat.zero_add] using hS a.val (Finset.mem_filter.mp a.property).2 j⟩
    exact (Fintype.card_le_of_injective put (fun a b hab =>
      Subtype.ext (congrArg (fun u => u.val.val) hab))).trans_eq (survivor_count hg k 0)
  have logs : Filter.Tendsto (Nat.log 3) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro k
    filter_upwards [Filter.eventually_ge_atTop (3 ^ k)] with N hN
    exact Nat.le_log_of_pow_le (by decide) hN
  have decay : Filter.Tendsto (fun N : ℕ => 2 * ((2 : ℝ) / 3) ^ Nat.log 3 N)
      Filter.atTop (nhds 0) := by
    have powers := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2 : ℝ)/3 by norm_num) (show (2 : ℝ)/3 < 1 by norm_num)
    simpa only [Function.comp_apply, mul_zero] using (powers.comp logs).const_mul (2 : ℝ)
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) _ decay
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  let k := Nat.log 3 N
  have hc := count N (k+1) (Nat.lt_pow_succ_log_self (by decide : 1 < 3) N).le
  have hd : 3 ^ k ≤ N := Nat.pow_log_le_self 3 (by omega)
  calc
    ((S ∩ Set.Iio N).ncard : ℝ) / N ≤ (2 : ℝ)^(k+1) / 3^k :=
      div_le_div₀ (by positivity) (by exact_mod_cast hc) (by positivity) (by exact_mod_cast hd)
    _ = 2 * ((2 : ℝ)/3)^k := by rw [div_pow, pow_succ]; ring

private theorem itinerary_injective (x y : ℕ)
    (h : ∀ j : ℕ, g^[j] x % 3 = g^[j] y % 3) : x = y := by
  have big : max x y < 3 ^ (max x y) := Nat.lt_pow_self (by decide)
  have hc := prefix_congruence hg (max x y) x y (fun j _ => h j)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt ((le_max_left x y).trans_lt big),
    Nat.mod_eq_of_lt ((le_max_right x y).trans_lt big)] using hc

private theorem orbit_increasing (n : ℕ) (hn : 2 ≤ n) :
    StrictMono (fun j : ℕ => g^[j] n) := by
  have ge (j : ℕ) : 2 ≤ g^[j] n := by
    induction j with
    | zero => simpa using hn
    | succ j ih => rw [Function.iterate_succ_apply', hg]; omega
  apply strictMono_nat_of_lt_succ
  intro j
  change g^[j] n < g^[j+1] n
  rw [Function.iterate_succ_apply', hg]
  have := ge j
  omega

/-- No strictly growing natural orbit has an eventually periodic residue itinerary. -/
theorem no_periodic_tail (n : ℕ) (hn : 2 ≤ n) (t p : ℕ) (hp : 0 < p) :
    ¬ ∀ j : ℕ, g^[j+t] n % 3 = g^[j+(t+p)] n % 3 := by
  intro period
  have he := itinerary_injective hg (g^[t] n) (g^[t+p] n) (by
    intro j
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact period j)
  exact ((orbit_increasing hg n hn) (show t < t+p by omega)).ne he

end IntegerDynamics

private theorem switch_class (x : ℕ)
    (h0 : x % 3 ≠ 0) (h1 : x % 3 = 5*x/3 % 3)
    (h2 : 5*x/3 % 3 ≠ 5*(5*x/3)/3 % 3) (h3 : 5*(5*x/3)/3 % 3 ≠ 0) :
    x % 27 = 5 ∨ x % 27 = 10 := by
  have table : ∀ r : Fin 27, r.val % 3 ≠ 0 → r.val % 3 = 5*r.val/3 % 3 →
      5*r.val/3 % 3 ≠ 5*(5*r.val/3)/3 % 3 → 5*(5*r.val/3)/3 % 3 ≠ 0 →
      r.val = 5 ∨ r.val = 10 := by decide
  obtain ⟨q,r,hr,rfl⟩ : ∃ q r, r < 27 ∧ x = 27*q+r :=
    ⟨x/27, x%27, Nat.mod_lt _ (by decide), (Nat.div_add_mod x 27).symm⟩
  have e0 : (27*q+r) % 3 = r % 3 := by omega
  have lift₁ : 5*(27*q+r)/3 = 45*q + 5*r/3 := by
    rw [show 5*(27*q+r) = 3*(45*q)+5*r by ring, Nat.mul_add_div (by decide)]
  have lift₂ : 5*(5*(27*q+r)/3)/3 = 75*q + 5*(5*r/3)/3 := by
    rw [lift₁, show 5*(45*q+5*r/3) = 3*(75*q)+5*(5*r/3) by ring,
      Nat.mul_add_div (by decide)]
  have e1 : 5*(27*q+r)/3 % 3 = 5*r/3 % 3 := by rw [lift₁]; omega
  have e2 : 5*(5*(27*q+r)/3)/3 % 3 = 5*(5*r/3)/3 % 3 := by rw [lift₂]; omega
  rw [e0] at h0 h1
  rw [e1] at h1 h2
  rw [e2] at h2 h3
  simpa [Nat.add_mod, Nat.mod_eq_of_lt hr] using table ⟨r,hr⟩ h0 h1 h2 h3

private theorem hits_multiple (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 2 ≤ n) :
    ∃ j : ℕ, 3 ∣ (fun y : ℕ => 5*y/3)^[j] n := by
  let g := fun y : ℕ => 5*y/3
  let d := fun j : ℕ => g^[j] n % 3
  change ∃ j : ℕ, 3 ∣ g^[j] n
  by_contra h
  push Not at h
  have nonzero (j : ℕ) : d j ≠ 0 := fun hz => h j (Nat.dvd_of_mod_eq_zero hz)
  have small (j : ℕ) : d j < 3 := Nat.mod_lt _ (by decide)
  have same (j : ℕ) (hj : d j = d (j+1)) : d (j+1) = d (j+2) := by
    by_contra hchange
    let x := g^[j] n
    have first : d (j+1) = 5*x/3 % 3 := by simp [d, x, Function.iterate_succ_apply', g]
    have second : d (j+2) = 5*(5*x/3)/3 % 3 := by simp [d, x, Function.iterate_succ_apply', g]
    have hx : 2 ≤ x := hn.trans ((orbit_increasing (g := g) (fun _ => rfl) n hn).monotone
      (Nat.zero_le j))
    have hc := switch_class x (nonzero j) (hj.trans first)
      (by rwa [← first, ← second]) (by rw [← second]; exact nonzero _)
    have reached : ∃ i, 3 ∣ g^[i] x := hc.elim (h₁ x hx) (h₂ x hx)
    obtain ⟨i, hi⟩ := reached
    exact h (i+j) (by simpa only [Function.iterate_add_apply] using hi)
  have no_pair (j : ℕ) : d j ≠ d (j+1) := by
    intro hj
    have tail (i : ℕ) : d (i+j) = d (i+j+1) := by
      induction i with
      | zero => simpa using hj
      | succ i ih =>
        rw [show i.succ + j = (i+j)+1 by omega]
        exact same (i+j) ih
    apply no_periodic_tail (g := g) (fun _ => rfl) n hn j 1 (by decide)
    intro i
    simpa only [Nat.add_assoc] using tail i
  apply no_periodic_tail (g := g) (fun _ => rfl) n hn 0 2 (by decide)
  intro j
  change d (j+0) = d (j+(0+2))
  simp only [Nat.add_zero, Nat.zero_add]
  have bounds (i : ℕ) : 0 < d i ∧ d i < 3 := ⟨Nat.pos_of_ne_zero (nonzero i), small i⟩
  have adj₁ := no_pair j
  have adj₂ : d (j+1) ≠ d (j+2) := no_pair (j+1)
  have first := bounds j
  have middle := bounds (j+1)
  have last := bounds (j+2)
  omega

private theorem rational_iterate (n j : ℕ) :
    f^[j+1] (n : ℚ) = ((5 * (fun y : ℕ => 5*y/3)^[j] n : ℕ) : ℚ) / 3 := by
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, f, Int.floor_natCast]
    push_cast; ring
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [f]
    rw [show ((5 * (fun y : ℕ => 5*y/3)^[j] n : ℕ) : ℚ) / 3 =
          ((5 * (fun y : ℕ => 5*y/3)^[j] n : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
      Rat.floor_natCast_div_natCast, ← Int.natCast_div, Int.cast_natCast]
    push_cast; ring

/-- Exact count for the original rational map, at times 1 through k. -/
theorem rational_survivor_count (k b : ℕ) :
    Fintype.card {r : Fin (3 ^ k) // ∀ j : Fin k,
      (f^[j.val+1] ((b + r.val : ℕ) : ℚ)).den ≠ 1} = 2 ^ k := by
  let g := fun y : ℕ => 5*y/3
  have bridge (n j : ℕ) : (f^[j+1] (n : ℚ)).den = 1 ↔ g^[j] n % 3 = 0 := by
    rw [rational_iterate]
    change (((5 * g^[j] n : ℕ) : ℚ) / (3 : ℕ)).den = 1 ↔ _
    rw [Rat.den_div_natCast_eq_one_iff _ 3 (by decide),
      (by decide : Nat.Prime 3).dvd_mul, ← Nat.dvd_iff_mod_eq_zero]
    simp only [show ¬ 3 ∣ 5 by decide, false_or]
  calc
    _ = Fintype.card {r : Fin (3 ^ k) // ∀ j : Fin k, g^[j.val] (b + r.val) % 3 ≠ 0} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun r =>
        forall_congr' fun j => not_congr (bridge (b+r.val) j.val))
    _ = _ := survivor_count (g := g) (fun _ => rfl) k b

private theorem larger_integer_of_hit (n : ℕ) (hn : 2 ≤ n)
    (hit : ∃ j : ℕ, 3 ∣ (fun y : ℕ => 5*y/3)^[j] n) :
    ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n := by
  obtain ⟨j, a, ha⟩ := hit
  have ge : n ≤ (fun y : ℕ => 5*y/3)^[j] n :=
    (orbit_increasing (fun _ => rfl) n hn).monotone (Nat.zero_le j)
  rw [ha] at ge
  refine ⟨j+1, ?_⟩
  rw [rational_iterate, ha, show ((5 * (3*a) : ℕ) : ℚ) / 3 = (5*a : ℕ) by push_cast; ring]
  exact ⟨Rat.den_natCast _, by exact_mod_cast (show n < 5*a by omega)⟩

/-- The starting integers in the OEIS conjecture that never reach a larger integer
have natural density zero. This statement requires neither remaining hypothesis. -/
theorem exceptional_starts_density_zero :
    Filter.Tendsto (fun N : ℕ =>
      (({n : ℕ | 2 ≤ n ∧ ¬ ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n} ∩
        Set.Iio N).ncard : ℝ) / N) Filter.atTop (nhds 0) := by
  apply avoiding_density_zero (g := fun y : ℕ => 5*y/3) (fun _ => rfl)
  intro n hn j hj
  exact hn.2 (larger_integer_of_hit n hn.1 ⟨j, Nat.dvd_of_mod_eq_zero hj⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087705.main := by
  intro h₁ h₂ n hn
  exact larger_integer_of_hit n hn (hits_multiple h₁ h₂ n hn)

end OMA.R_oeis_a087705_R1
