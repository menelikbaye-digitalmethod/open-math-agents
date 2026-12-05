import OMAStatements.S_oeis_a228489
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Proof of Kimberling's pure periodicity conjecture (OEIS A228489):
for every positive integer `n`, `trace (n * phi)` exists and is purely periodic.

Structure:
1. Irrationality of `sqrt 5` and arithmetic identities for `g = (sqrt 5 - 1) / 2`.
2. Continuity of Kimberling's `trace` along positive rational approximations to any positive
   half-integer-free real orbit under the nearest-integer map `T(alpha) = 1 / |alpha - m(alpha)|`.
3. Exact division-free quadratic state representation `(P, R, Q)` with `R > 0` and
   `R * Q = 5 * n^2 - P^2`, matching `T` on `val = (P + n * sqrt 5) / R` and the Galois conjugate
   map `beta' = eps / (beta - m)` on `conj = (P - n * sqrt 5) / R`.
4. Entry into and forward invariance of the Galois-conjugate region
   `InR = {val > 2 /\ -g < conj <= 1 - g}`, finiteness of `InR` via a bounded `(P, R)` box,
   and strict injectivity of `T` on `InR` using the unit length of `(-g, 1 - g]`.
5. Pure periodicity from index 0: comparing the positive differences `alpha_0 - conj(alpha_0)` and
   `alpha_L - conj(alpha_L)` forces `stepBit alpha_0 = stepBit alpha_L`.
-/

namespace OMA.S_oeis_a228489

section SqrtFive

private theorem sq_ne_five_mul_sq : ∀ y x : ℕ, 0 < y → x ^ 2 ≠ 5 * y ^ 2 := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x hy hsq
    have hmod5 : x % 5 = 0 := by
      have hlt : x % 5 < 5 := Nat.mod_lt x (by decide)
      have hdiv : x = 5 * (x / 5) + x % 5 := (Nat.div_add_mod x 5).symm
      have h5 : x ^ 2 % 5 = 0 := by rw [hsq]; omega
      match hr : x % 5 with
      | 0 => rfl
      | 1 =>
        rw [hr] at hdiv
        have : x ^ 2 % 5 = 1 := by
          rw [hdiv]
          have : (5 * (x / 5) + 1) ^ 2 = 5 * (5 * (x / 5) ^ 2 + 2 * (x / 5)) + 1 := by ring
          rw [this]; omega
        omega
      | 2 =>
        rw [hr] at hdiv
        have : x ^ 2 % 5 = 4 := by
          rw [hdiv]
          have : (5 * (x / 5) + 2) ^ 2 = 5 * (5 * (x / 5) ^ 2 + 4 * (x / 5)) + 4 := by ring
          rw [this]; omega
        omega
      | 3 =>
        rw [hr] at hdiv
        have : x ^ 2 % 5 = 4 := by
          rw [hdiv]
          have : (5 * (x / 5) + 3) ^ 2 = 5 * (5 * (x / 5) ^ 2 + 6 * (x / 5) + 1) + 4 := by ring
          rw [this]; omega
        omega
      | 4 =>
        rw [hr] at hdiv
        have : x ^ 2 % 5 = 1 := by
          rw [hdiv]
          have : (5 * (x / 5) + 4) ^ 2 = 5 * (5 * (x / 5) ^ 2 + 8 * (x / 5) + 3) + 1 := by ring
          rw [this]; omega
        omega
      | _ + 5 => omega
    set k := x / 5
    have hx : x = 5 * k := by omega
    have hyk : y ^ 2 = 5 * k ^ 2 := by
      rw [hx] at hsq
      have : 25 * k ^ 2 = 5 * y ^ 2 := by nlinarith
      omega
    have hk_pos : 0 < k := by nlinarith
    have hk_lt : k < y := by nlinarith
    exact ih k hk_lt y hk_pos hyk

private theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by linarith)

private theorem sqrt5_pos : 0 < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by linarith)

private theorem sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  nlinarith [sqrt5_sq, sqrt5_pos]

private theorem sqrt5_lt_three : Real.sqrt 5 < (3 : ℝ) := by
  nlinarith [sqrt5_sq, sqrt5_pos]

private theorem sqrt5_not_rat (a b : ℤ) (hb : b ≠ 0) : (a : ℝ) ≠ (b : ℝ) * Real.sqrt 5 := by
  intro h
  have hsqR : ((a ^ 2 : ℤ) : ℝ) = ((5 * b ^ 2 : ℤ) : ℝ) := by
    push_cast
    have := congrArg (fun t : ℝ => t ^ 2) h
    rw [mul_pow, sqrt5_sq] at this
    linarith
  have hsqZ : a ^ 2 = 5 * b ^ 2 := Int.cast_injective hsqR
  have hsqN : a.natAbs ^ 2 = 5 * b.natAbs ^ 2 := by
    have h1 : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    have h2 : ((5 * b.natAbs ^ 2 : ℕ) : ℤ) = 5 * b ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]; rfl
    exact Int.ofNat.inj (h1.trans (hsqZ.trans h2.symm))
  exact sq_ne_five_mul_sq b.natAbs a.natAbs (Int.natAbs_pos.mpr hb) hsqN

private noncomputable def g : ℝ := (Real.sqrt 5 - 1) / 2

private theorem g_pos : 0 < g := by
  unfold g; linarith [sqrt5_gt_two]

private theorem g_lt_one : g < 1 := by
  unfold g; linarith [sqrt5_lt_three]

private theorem one_sub_g_lt_g : 1 - g < g := by
  unfold g; linarith [sqrt5_gt_two]

private theorem g_mul_one_add_g : g * (1 + g) = 1 := by
  unfold g; nlinarith [sqrt5_sq]

private theorem one_sub_g_mul_two_add_g : (1 - g) * (2 + g) = 1 := by
  unfold g; nlinarith [sqrt5_sq]

end SqrtFive

section Continuity

private theorem trace_step {x y : ℕ} (hy : 0 < y) (hr : x % y ≠ 0) :
    trace x y = decide (y - x % y < x % y) :: trace y (min (x % y) (y - x % y)) := by
  rw [trace.eq_def]
  simp [hy.ne', hr]

private noncomputable def nearestInt (α : ℝ) : ℤ := ⌊α + 1 / 2⌋

private noncomputable def stepBit (α : ℝ) : Bool :=
  @ite Bool (α < (nearestInt α : ℝ)) (Classical.propDecidable _) true false

private noncomputable def stepSign (α : ℝ) : ℤ :=
  if stepBit α then -1 else 1

private noncomputable def T (α : ℝ) : ℝ :=
  (stepSign α : ℝ) / (α - (nearestInt α : ℝ))

private def HalfIntFree (α : ℝ) : Prop :=
  ∀ k : ℤ, 2 * α ≠ (k : ℝ)

private theorem stepBit_eq_true {α : ℝ} (h : α < (nearestInt α : ℝ)) : stepBit α = true := by
  simp [stepBit, h]

private theorem stepBit_eq_false {α : ℝ} (h : ¬ α < (nearestInt α : ℝ)) : stepBit α = false := by
  simp [stepBit, h]

private theorem stepSign_sq (α : ℝ) : (stepSign α : ℤ) ^ 2 = 1 := by
  unfold stepSign
  cases stepBit α <;> norm_num

private theorem nearestInt_of_lt_half {α : ℝ} {a : ℤ} (h1 : (a : ℝ) < α)
    (h2 : α < (a : ℝ) + 1 / 2) :
    nearestInt α = a ∧ stepBit α = false ∧ stepSign α = 1 ∧ T α = (α - (a : ℝ))⁻¹ := by
  have hm : nearestInt α = a := by
    unfold nearestInt
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hb : stepBit α = false := stepBit_eq_false (by rw [hm]; linarith)
  have hs : stepSign α = 1 := by simp [stepSign, hb]
  refine ⟨hm, hb, hs, ?_⟩
  simp [T, hs, hm, one_div]

private theorem nearestInt_of_gt_half {α : ℝ} {a : ℤ} (h1 : (a : ℝ) + 1 / 2 < α)
    (h2 : α < (a : ℝ) + 1) :
    nearestInt α = a + 1 ∧ stepBit α = true ∧ stepSign α = -1 ∧ T α = ((a : ℝ) + 1 - α)⁻¹ := by
  have hm : nearestInt α = a + 1 := by
    unfold nearestInt
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hb : stepBit α = true := stepBit_eq_true (by rw [hm]; push_cast; linarith)
  have hs : stepSign α = -1 := by simp [stepSign, hb]
  refine ⟨hm, hb, hs, ?_⟩
  rw [T, hs, hm]
  push_cast
  have hne : α - ((a : ℝ) + 1) ≠ 0 := by linarith
  have hne' : (a : ℝ) + 1 - α ≠ 0 := by linarith
  field_simp
  ring

private theorem halfIntFree_cases {α : ℝ} (h : HalfIntFree α) :
    ((⌊α⌋ : ℝ) < α ∧ α < (⌊α⌋ : ℝ) + 1 / 2) ∨
      ((⌊α⌋ : ℝ) + 1 / 2 < α ∧ α < (⌊α⌋ : ℝ) + 1) := by
  have hle : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
  have hlt : α < (⌊α⌋ : ℝ) + 1 := Int.lt_floor_add_one α
  have hne0 : α ≠ (⌊α⌋ : ℝ) := by
    intro heq
    have := h (2 * ⌊α⌋)
    push_cast at this
    exact this (by linarith)
  have hne1 : α ≠ (⌊α⌋ : ℝ) + 1 / 2 := by
    intro heq
    have := h (2 * ⌊α⌋ + 1)
    push_cast at this
    exact this (by linarith)
  rcases lt_or_gt_of_ne hne1 with hlt' | hgt'
  · exact Or.inl ⟨lt_of_le_of_ne hle hne0.symm, hlt'⟩
  · exact Or.inr ⟨hgt', hlt⟩

private theorem stepSign_mul_sub_pos {α : ℝ} (h : HalfIntFree α) :
    0 < (stepSign α : ℝ) * (α - (nearestInt α : ℝ)) := by
  rcases halfIntFree_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨hm, _, hs, _⟩ := nearestInt_of_lt_half h1 h2
    rw [hm, hs]; push_cast; linarith
  · obtain ⟨hm, _, hs, _⟩ := nearestInt_of_gt_half h1 h2
    rw [hm, hs]; push_cast; linarith

private theorem T_gt_two {α : ℝ} (h : HalfIntFree α) : 2 < T α := by
  rcases halfIntFree_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨_, _, _, hT⟩ := nearestInt_of_lt_half h1 h2
    rw [hT]
    have hd : 0 < α - (⌊α⌋ : ℝ) := by linarith
    rw [lt_inv_comm₀ (by linarith) hd]
    linarith
  · obtain ⟨_, _, _, hT⟩ := nearestInt_of_gt_half h1 h2
    rw [hT]
    have hd : 0 < (⌊α⌋ : ℝ) + 1 - α := by linarith
    rw [lt_inv_comm₀ (by linarith) hd]
    linarith

private theorem nat_mod_sub_mul {p q a : ℕ} (h1 : a * q < p) (h2 : p < (a + 1) * q) :
    p % q = p - a * q := by
  have hr : p - a * q < q := by
    have : (a + 1) * q = a * q + q := by ring
    omega
  have hp : p = (p - a * q) + q * a := by
    have : a * q = q * a := Nat.mul_comm a q
    omega
  conv_lhs => rw [hp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private theorem trace_one_step {α : ℝ} (hpos : 0 < α) (hfree : HalfIntFree α)
    {p q : ℕ → ℕ} (hpq : ∀ k, 0 < p k ∧ 0 < q k)
    (hlim : Filter.Tendsto (fun k => (p k : ℝ) / (q k : ℝ)) Filter.atTop (nhds α)) :
    ∃ p' q' : ℕ → ℕ, (∀ k, 0 < p' k ∧ 0 < q' k) ∧
      (∀ᶠ k in Filter.atTop, trace (p k) (q k) = stepBit α :: trace (p' k) (q' k)) ∧
      Filter.Tendsto (fun k => (p' k : ℝ) / (q' k : ℝ)) Filter.atTop (nhds (T α)) := by
  let p' : ℕ → ℕ := fun k => q k
  let q' : ℕ → ℕ := fun k =>
    let m := min (p k % q k) (q k - p k % q k)
    if m = 0 then 1 else m
  have hpq' : ∀ k, 0 < p' k ∧ 0 < q' k := by
    intro k
    refine ⟨(hpq k).2, ?_⟩
    dsimp [q']
    split_ifs with h0
    · exact Nat.zero_lt_one
    · exact Nat.pos_of_ne_zero h0
  refine ⟨p', q', hpq', ?_⟩
  let a : ℕ := ⌊α⌋₊
  have ha_eq : (a : ℤ) = ⌊α⌋ := Int.natCast_floor_eq_floor hpos.le
  have ha_cast : (a : ℝ) = (⌊α⌋ : ℝ) := by exact_mod_cast ha_eq
  rcases halfIntFree_cases hfree with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨_, hb, _, hT⟩ := nearestInt_of_lt_half h1 h2
    rw [← ha_cast] at h1 h2 hT
    have hev : ∀ᶠ k in Filter.atTop,
        (a : ℝ) < (p k : ℝ) / (q k : ℝ) ∧ (p k : ℝ) / (q k : ℝ) < (a : ℝ) + 1 / 2 :=
      hlim.eventually (Ioo_mem_nhds h1 h2)
    have hstep : ∀ᶠ k in Filter.atTop,
        trace (p k) (q k) = stepBit α :: trace (p' k) (q' k) ∧
        (p' k : ℝ) / (q' k : ℝ) = ((p k : ℝ) / (q k : ℝ) - (a : ℝ))⁻¹ := by
      filter_upwards [hev] with k ⟨hk1, hk2⟩
      have hqk_pos : 0 < q k := (hpq k).2
      have hqkR : (0 : ℝ) < (q k : ℝ) := Nat.cast_pos.mpr hqk_pos
      have hlt1R : (a : ℝ) * (q k : ℝ) < (p k : ℝ) := by
        rwa [lt_div_iff₀ hqkR] at hk1
      have hlt2R : 2 * (p k : ℝ) < (2 * (a : ℝ) + 1) * (q k : ℝ) := by
        have := (div_lt_iff₀ hqkR).mp hk2
        linarith
      have hlt1 : a * q k < p k := by exact_mod_cast hlt1R
      have hlt2 : 2 * p k < (2 * a + 1) * q k := by exact_mod_cast hlt2R
      have hlt3 : p k < (a + 1) * q k := by
        have : (2 * a + 1) * q k ≤ 2 * ((a + 1) * q k) := by nlinarith
        omega
      have hmod : p k % q k = p k - a * q k := nat_mod_sub_mul hlt1 hlt3
      have hr_pos : 0 < p k % q k := by omega
      have h2r : 2 * (p k % q k) < q k := by
        have : (2 * a + 1) * q k = 2 * (a * q k) + q k := by ring
        omega
      have hnot : ¬ (q k - p k % q k < p k % q k) := by omega
      have hmin : min (p k % q k) (q k - p k % q k) = p k % q k := min_eq_left (by omega)
      have hq'_eq : q' k = p k % q k := by
        dsimp [q']; rw [hmin, if_neg hr_pos.ne']
      refine ⟨?_, ?_⟩
      · rw [trace_step hqk_pos hr_pos.ne', hmin, hb]
        simp [hnot, p', hq'_eq]
      · rw [hq'_eq, hmod]
        have hrR : ((p k - a * q k : ℕ) : ℝ) = (p k : ℝ) - (a : ℝ) * (q k : ℝ) := by
          rw [Nat.cast_sub hlt1.le, Nat.cast_mul]
        dsimp [p']
        rw [hrR]
        have hsub_ne : (p k : ℝ) - (a : ℝ) * (q k : ℝ) ≠ 0 := by linarith
        have hdiv_ne : (p k : ℝ) / (q k : ℝ) - (a : ℝ) ≠ 0 := by linarith
        field_simp
    refine ⟨hstep.mono (fun _ h => h.1), ?_⟩
    have hlim' : Filter.Tendsto (fun k => ((p k : ℝ) / (q k : ℝ) - (a : ℝ))⁻¹)
        Filter.atTop (nhds ((α - (a : ℝ))⁻¹)) :=
      (hlim.sub_const (a : ℝ)).inv₀ (by linarith)
    rw [hT]
    exact hlim'.congr' (hstep.mono (fun _ h => h.2.symm))
  · obtain ⟨_, hb, _, hT⟩ := nearestInt_of_gt_half h1 h2
    rw [← ha_cast] at h1 h2 hT
    have hev : ∀ᶠ k in Filter.atTop,
        (a : ℝ) + 1 / 2 < (p k : ℝ) / (q k : ℝ) ∧ (p k : ℝ) / (q k : ℝ) < (a : ℝ) + 1 :=
      hlim.eventually (Ioo_mem_nhds h1 h2)
    have hstep : ∀ᶠ k in Filter.atTop,
        trace (p k) (q k) = stepBit α :: trace (p' k) (q' k) ∧
        (p' k : ℝ) / (q' k : ℝ) = ((a : ℝ) + 1 - (p k : ℝ) / (q k : ℝ))⁻¹ := by
      filter_upwards [hev] with k ⟨hk1, hk2⟩
      have hqk_pos : 0 < q k := (hpq k).2
      have hqkR : (0 : ℝ) < (q k : ℝ) := Nat.cast_pos.mpr hqk_pos
      have hlt1R : (2 * (a : ℝ) + 1) * (q k : ℝ) < 2 * (p k : ℝ) := by
        have := (lt_div_iff₀ hqkR).mp hk1
        linarith
      have hlt2R : (p k : ℝ) < ((a : ℝ) + 1) * (q k : ℝ) := by
        rwa [div_lt_iff₀ hqkR] at hk2
      have hlt1 : (2 * a + 1) * q k < 2 * p k := by exact_mod_cast hlt1R
      have hlt2 : p k < (a + 1) * q k := by exact_mod_cast hlt2R
      have hlt0 : a * q k < p k := by
        have : 2 * (a * q k) < (2 * a + 1) * q k := by nlinarith
        omega
      have hmod : p k % q k = p k - a * q k := nat_mod_sub_mul hlt0 hlt2
      have hr_pos : 0 < p k % q k := by omega
      have hlt_qr : q k - p k % q k < p k % q k := by
        have : (2 * a + 1) * q k = 2 * (a * q k) + q k := by ring
        omega
      have hmin : min (p k % q k) (q k - p k % q k) = q k - p k % q k := min_eq_right hlt_qr.le
      have hsub_eq : q k - p k % q k = (a + 1) * q k - p k := by
        have : (a + 1) * q k = a * q k + q k := by ring
        omega
      have hrem_pos : 0 < q k - p k % q k := by omega
      have hq'_eq : q' k = q k - p k % q k := by
        dsimp [q']; rw [hmin, if_neg hrem_pos.ne']
      refine ⟨?_, ?_⟩
      · rw [trace_step hqk_pos hr_pos.ne', hmin, hb]
        simp [hlt_qr, p', hq'_eq]
      · rw [hq'_eq, hsub_eq]
        have hrR : (((a + 1) * q k - p k : ℕ) : ℝ) = ((a : ℝ) + 1) * (q k : ℝ) - (p k : ℝ) := by
          rw [Nat.cast_sub hlt2.le, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        dsimp [p']
        rw [hrR]
        have hsub_ne : ((a : ℝ) + 1) * (q k : ℝ) - (p k : ℝ) ≠ 0 := by linarith
        have hdiv_ne : (a : ℝ) + 1 - (p k : ℝ) / (q k : ℝ) ≠ 0 := by linarith
        field_simp
    refine ⟨hstep.mono (fun _ h => h.1), ?_⟩
    have hlim' : Filter.Tendsto (fun k => ((a : ℝ) + 1 - (p k : ℝ) / (q k : ℝ))⁻¹)
        Filter.atTop (nhds (((a : ℝ) + 1 - α)⁻¹)) :=
      (hlim.const_sub ((a : ℝ) + 1)).inv₀ (by linarith)
    rw [hT]
    exact hlim'.congr' (hstep.mono (fun _ h => h.2.symm))

private theorem hasTrace_of_orbit (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (hfree : ∀ i, HalfIntFree (α i)) (hstep : ∀ i, α (i + 1) = T (α i)) :
    HasTrace (α 0) (fun i => stepBit (α i)) := by
  have hgen : ∀ i j (p q : ℕ → ℕ), (∀ k, 0 < p k ∧ 0 < q k) →
      Filter.Tendsto (fun k => (p k : ℝ) / (q k : ℝ)) Filter.atTop (nhds (α j)) →
      ∀ᶠ k in Filter.atTop, (trace (p k) (q k))[i]? = some (stepBit (α (j + i))) := by
    intro i
    induction i with
    | zero =>
      intro j p q hpq hlim
      obtain ⟨p', q', _, hev, _⟩ := trace_one_step (hpos j) (hfree j) hpq hlim
      filter_upwards [hev] with k hk
      simp [hk]
    | succ i ih =>
      intro j p q hpq hlim
      obtain ⟨p', q', hpq', hev, hlim'⟩ := trace_one_step (hpos j) (hfree j) hpq hlim
      rw [← hstep j] at hlim'
      have hev' := ih (j + 1) p' q' hpq' hlim'
      filter_upwards [hev, hev'] with k hk hk'
      rw [hk]
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hk'
  intro p q hpq hlim i
  simpa using hgen i 0 p q hpq hlim

end Continuity

section QuadraticOrbit

private structure QState (n : ℕ) where
  P : ℤ
  R : ℤ
  Q : ℤ
  hR : 0 < R
  hdiv : R * Q = 5 * (n : ℤ) ^ 2 - P ^ 2

private noncomputable def QState.val {n : ℕ} (s : QState n) : ℝ :=
  ((s.P : ℝ) + (n : ℝ) * Real.sqrt 5) / (s.R : ℝ)

private noncomputable def QState.conj {n : ℕ} (s : QState n) : ℝ :=
  ((s.P : ℝ) - (n : ℝ) * Real.sqrt 5) / (s.R : ℝ)

private theorem QState.halfIntFree {n : ℕ} (hn : 0 < n) (s : QState n) : HalfIntFree s.val := by
  intro k hk
  have hRne : (s.R : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s.hR.ne'
  have h1 : 2 * ((s.P : ℝ) + (n : ℝ) * Real.sqrt 5) = (k : ℝ) * (s.R : ℝ) := by
    unfold QState.val at hk
    have := congrArg (fun t : ℝ => t * (s.R : ℝ)) hk
    field_simp at this
    linarith
  have h2 : ((k * s.R - 2 * s.P : ℤ) : ℝ) = ((2 * (n : ℤ) : ℤ) : ℝ) * Real.sqrt 5 := by
    push_cast
    linarith
  exact sqrt5_not_rat (k * s.R - 2 * s.P) (2 * (n : ℤ)) (by omega) h2

private theorem QState.val_sub_conj {n : ℕ} (s : QState n) :
    s.val - s.conj = 2 * (n : ℝ) * Real.sqrt 5 / (s.R : ℝ) := by
  unfold QState.val QState.conj
  have hRne : (s.R : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s.hR.ne'
  field_simp
  ring

private theorem QState.val_sub_conj_pos {n : ℕ} (hn : 0 < n) (s : QState n) :
    0 < s.val - s.conj := by
  rw [s.val_sub_conj]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRR : (0 : ℝ) < (s.R : ℝ) := Int.cast_pos.mpr s.hR
  have h5 : 0 < Real.sqrt 5 := sqrt5_pos
  positivity

private theorem QState.eq_of_val_eq {n : ℕ} (hn : 0 < n) {s₁ s₂ : QState n}
    (h : s₁.val = s₂.val) : s₁ = s₂ := by
  have hR₁ : (s₁.R : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s₁.hR.ne'
  have hR₂ : (s₂.R : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s₂.hR.ne'
  unfold QState.val at h
  have hcross : ((s₁.P : ℝ) + (n : ℝ) * Real.sqrt 5) * (s₂.R : ℝ) =
      ((s₂.P : ℝ) + (n : ℝ) * Real.sqrt 5) * (s₁.R : ℝ) := by
    field_simp at h
    linarith
  have hlin : ((s₁.P * s₂.R - s₂.P * s₁.R : ℤ) : ℝ) =
      (((n : ℤ) * (s₁.R - s₂.R) : ℤ) : ℝ) * Real.sqrt 5 := by
    push_cast
    linarith
  have hReq : s₁.R = s₂.R := by
    by_contra hne
    have hb : (n : ℤ) * (s₁.R - s₂.R) ≠ 0 := mul_ne_zero (by omega) (sub_ne_zero.mpr hne)
    exact sqrt5_not_rat _ _ hb hlin
  have hPeq : s₁.P = s₂.P := by
    rw [hReq] at hlin
    have h0 : ((s₁.P * s₂.R - s₂.P * s₂.R : ℤ) : ℝ) = 0 := by
      simpa using hlin
    have hZ : s₁.P * s₂.R - s₂.P * s₂.R = 0 := Int.cast_eq_zero.mp h0
    have hRpos := s₂.hR
    nlinarith
  have hQeq : s₁.Q = s₂.Q := by
    have h1 := s₁.hdiv
    have h2 := s₂.hdiv
    rw [hReq, hPeq] at h1
    have hRpos := s₂.hR
    nlinarith
  cases s₁; cases s₂
  simp only at hPeq hReq hQeq
  subst hPeq; subst hReq; subst hQeq
  rfl

private noncomputable def QState.next {n : ℕ} (hn : 0 < n) (s : QState n)
    (hm : s.conj < (nearestInt s.val : ℝ)) : QState n := by
  let m : ℤ := nearestInt s.val
  let ε : ℤ := stepSign s.val
  let P' : ℤ := m * s.R - s.P
  let R' : ℤ := ε * (s.Q + 2 * m * s.P - m ^ 2 * s.R)
  let Q' : ℤ := ε * s.R
  have hε2 : ε ^ 2 = 1 := stepSign_sq s.val
  have hdiv' : R' * Q' = 5 * (n : ℤ) ^ 2 - P' ^ 2 := by
    dsimp [P', R', Q']
    have h := s.hdiv
    calc
      ε * (s.Q + 2 * m * s.P - m ^ 2 * s.R) * (ε * s.R)
          = ε ^ 2 * (s.R * s.Q + 2 * m * s.P * s.R - m ^ 2 * s.R ^ 2) := by ring
      _ = 1 * ((5 * (n : ℤ) ^ 2 - s.P ^ 2) + 2 * m * s.P * s.R - m ^ 2 * s.R ^ 2) := by
            rw [hε2, h]
      _ = 5 * (n : ℤ) ^ 2 - (m * s.R - s.P) ^ 2 := by ring
  have hR' : 0 < R' := by
    have hRposR : (0 : ℝ) < (s.R : ℝ) := Int.cast_pos.mpr s.hR
    have hRne : (s.R : ℝ) ≠ 0 := hRposR.ne'
    have hprodZ : R' * s.R = ε * (5 * (n : ℤ) ^ 2 - P' ^ 2) := by
      dsimp [P', R']
      have h := s.hdiv
      calc
        ε * (s.Q + 2 * m * s.P - m ^ 2 * s.R) * s.R
            = ε * (s.R * s.Q + 2 * m * s.P * s.R - m ^ 2 * s.R ^ 2) := by ring
        _ = ε * (5 * (n : ℤ) ^ 2 - (m * s.R - s.P) ^ 2) := by rw [h]; ring
    have hprodR : (R' : ℝ) * (s.R : ℝ) =
        (s.R : ℝ) ^ 2 * ((ε : ℝ) * (s.val - (m : ℝ))) * ((m : ℝ) - s.conj) := by
      have hcast : (R' : ℝ) * (s.R : ℝ) = (ε : ℝ) * (5 * (n : ℝ) ^ 2 - (P' : ℝ) ^ 2) := by
        exact_mod_cast hprodZ
      rw [hcast]
      dsimp [P']
      unfold QState.val QState.conj
      push_cast
      field_simp
      ring_nf
      rw [sqrt5_sq]
    have hpos1 : 0 < (ε : ℝ) * (s.val - (m : ℝ)) := stepSign_mul_sub_pos (s.halfIntFree hn)
    have hpos2 : 0 < (m : ℝ) - s.conj := sub_pos.mpr hm
    have hprod_pos : 0 < (R' : ℝ) * (s.R : ℝ) := by
      rw [hprodR]
      positivity
    have hR'R : 0 < (R' : ℝ) := by nlinarith
    exact Int.cast_pos.mp hR'R
  exact ⟨P', R', Q', hR', hdiv'⟩

private theorem QState.next_val {n : ℕ} (hn : 0 < n) (s : QState n)
    (hm : s.conj < (nearestInt s.val : ℝ)) :
    (s.next hn hm).val = T s.val := by
  set m : ℤ := nearestInt s.val
  set ε : ℤ := stepSign s.val
  have hε2 : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast stepSign_sq s.val
  have hdivR : (s.R : ℝ) * (s.Q : ℝ) = 5 * (n : ℝ) ^ 2 - (s.P : ℝ) ^ 2 := by
    exact_mod_cast s.hdiv
  have hRne : (s.R : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s.hR.ne'
  have hR'ne : ((s.next hn hm).R : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (s.next hn hm).hR.ne'
  have hsub_ne : s.val - (m : ℝ) ≠ 0 := by
    have := stepSign_mul_sub_pos (s.halfIntFree hn)
    intro h0
    rw [h0, mul_zero] at this
    exact lt_irrefl 0 this
  have hR'ne' : (ε : ℝ) * ((s.Q : ℝ) + 2 * (m : ℝ) * (s.P : ℝ) - (m : ℝ) ^ 2 * (s.R : ℝ)) ≠ 0 := by
    dsimp only [QState.next] at hR'ne
    push_cast at hR'ne
    exact hR'ne
  rw [T]
  change (((m * s.R - s.P : ℤ) : ℝ) + (n : ℝ) * Real.sqrt 5) /
      ((ε * (s.Q + 2 * m * s.P - m ^ 2 * s.R) : ℤ) : ℝ) =
    (ε : ℝ) / (s.val - (m : ℝ))
  push_cast
  rw [div_eq_div_iff hR'ne' hsub_ne]
  apply mul_left_cancel₀ hRne
  have hval_mul : (s.R : ℝ) * (s.val - (m : ℝ)) =
      (s.P : ℝ) + (n : ℝ) * Real.sqrt 5 - (m : ℝ) * (s.R : ℝ) := by
    unfold QState.val
    field_simp
  calc
    (s.R : ℝ) * (((m : ℝ) * (s.R : ℝ) - (s.P : ℝ) + (n : ℝ) * Real.sqrt 5) * (s.val - (m : ℝ)))
        = ((m : ℝ) * (s.R : ℝ) - (s.P : ℝ) + (n : ℝ) * Real.sqrt 5) *
            ((s.R : ℝ) * (s.val - (m : ℝ))) := by ring
    _ = ((m : ℝ) * (s.R : ℝ) - (s.P : ℝ) + (n : ℝ) * Real.sqrt 5) *
          ((s.P : ℝ) + (n : ℝ) * Real.sqrt 5 - (m : ℝ) * (s.R : ℝ)) := by rw [hval_mul]
    _ = (n : ℝ) ^ 2 * Real.sqrt 5 ^ 2 - ((m : ℝ) * (s.R : ℝ) - (s.P : ℝ)) ^ 2 := by ring
    _ = 5 * (n : ℝ) ^ 2 - (s.P : ℝ) ^ 2 +
          2 * (m : ℝ) * (s.P : ℝ) * (s.R : ℝ) - (m : ℝ) ^ 2 * (s.R : ℝ) ^ 2 := by
          rw [sqrt5_sq]; ring
    _ = (s.R : ℝ) * (s.Q : ℝ) +
          2 * (m : ℝ) * (s.P : ℝ) * (s.R : ℝ) - (m : ℝ) ^ 2 * (s.R : ℝ) ^ 2 := by
          rw [hdivR]
    _ = (ε : ℝ) ^ 2 *
          ((s.R : ℝ) * (s.Q : ℝ) + 2 * (m : ℝ) * (s.P : ℝ) * (s.R : ℝ) -
            (m : ℝ) ^ 2 * (s.R : ℝ) ^ 2) := by rw [hε2]; ring
    _ = (s.R : ℝ) *
          ((ε : ℝ) * ((ε : ℝ) * ((s.Q : ℝ) + 2 * (m : ℝ) * (s.P : ℝ) -
            (m : ℝ) ^ 2 * (s.R : ℝ)))) := by ring

private theorem QState.next_conj {n : ℕ} (hn : 0 < n) (s : QState n)
    (hm : s.conj < (nearestInt s.val : ℝ)) :
    (s.next hn hm).conj = (stepSign s.val : ℝ) / (s.conj - (nearestInt s.val : ℝ)) := by
  set m : ℤ := nearestInt s.val
  set ε : ℤ := stepSign s.val
  have hε2 : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast stepSign_sq s.val
  have hdivR : (s.R : ℝ) * (s.Q : ℝ) = 5 * (n : ℝ) ^ 2 - (s.P : ℝ) ^ 2 := by
    exact_mod_cast s.hdiv
  have hRne : (s.R : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s.hR.ne'
  have hR'ne : ((s.next hn hm).R : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (s.next hn hm).hR.ne'
  have hsub_ne : s.conj - (m : ℝ) ≠ 0 := by linarith
  have hR'ne' : (ε : ℝ) * ((s.Q : ℝ) + 2 * (m : ℝ) * (s.P : ℝ) - (m : ℝ) ^ 2 * (s.R : ℝ)) ≠ 0 := by
    dsimp only [QState.next] at hR'ne
    push_cast at hR'ne
    exact hR'ne
  change (((m * s.R - s.P : ℤ) : ℝ) - (n : ℝ) * Real.sqrt 5) /
      ((ε * (s.Q + 2 * m * s.P - m ^ 2 * s.R) : ℤ) : ℝ) =
    (ε : ℝ) / (s.conj - (m : ℝ))
  push_cast
  rw [div_eq_div_iff hR'ne' hsub_ne]
  apply mul_left_cancel₀ hRne
  have hconj_mul : (s.R : ℝ) * (s.conj - (m : ℝ)) =
      (s.P : ℝ) - (n : ℝ) * Real.sqrt 5 - (m : ℝ) * (s.R : ℝ) := by
    unfold QState.conj
    field_simp
  calc
    (s.R : ℝ) * (((m : ℝ) * (s.R : ℝ) - (s.P : ℝ) - (n : ℝ) * Real.sqrt 5) * (s.conj - (m : ℝ)))
        = ((m : ℝ) * (s.R : ℝ) - (s.P : ℝ) - (n : ℝ) * Real.sqrt 5) *
            ((s.R : ℝ) * (s.conj - (m : ℝ))) := by ring
    _ = ((m : ℝ) * (s.R : ℝ) - (s.P : ℝ) - (n : ℝ) * Real.sqrt 5) *
          ((s.P : ℝ) - (n : ℝ) * Real.sqrt 5 - (m : ℝ) * (s.R : ℝ)) := by rw [hconj_mul]
    _ = (n : ℝ) ^ 2 * Real.sqrt 5 ^ 2 - ((m : ℝ) * (s.R : ℝ) - (s.P : ℝ)) ^ 2 := by ring
    _ = 5 * (n : ℝ) ^ 2 - (s.P : ℝ) ^ 2 +
          2 * (m : ℝ) * (s.P : ℝ) * (s.R : ℝ) - (m : ℝ) ^ 2 * (s.R : ℝ) ^ 2 := by
          rw [sqrt5_sq]; ring
    _ = (s.R : ℝ) * (s.Q : ℝ) +
          2 * (m : ℝ) * (s.P : ℝ) * (s.R : ℝ) - (m : ℝ) ^ 2 * (s.R : ℝ) ^ 2 := by
          rw [hdivR]
    _ = (ε : ℝ) ^ 2 *
          ((s.R : ℝ) * (s.Q : ℝ) + 2 * (m : ℝ) * (s.P : ℝ) * (s.R : ℝ) -
            (m : ℝ) ^ 2 * (s.R : ℝ) ^ 2) := by rw [hε2]; ring
    _ = (s.R : ℝ) *
          ((ε : ℝ) * ((ε : ℝ) * ((s.Q : ℝ) + 2 * (m : ℝ) * (s.P : ℝ) -
            (m : ℝ) ^ 2 * (s.R : ℝ)))) := by ring

private def InR {n : ℕ} (s : QState n) : Prop :=
  2 < s.val ∧ -g < s.conj ∧ s.conj ≤ 1 - g

private def initState (n : ℕ) : QState n where
  P := n
  R := 2
  Q := 2 * (n : ℤ) ^ 2
  hR := by omega
  hdiv := by ring

private theorem initState_val (n : ℕ) :
    (initState n).val = (n : ℝ) * ((1 + Real.sqrt 5) / 2) := by
  unfold initState QState.val
  push_cast
  ring

private theorem initState_conj (n : ℕ) :
    (initState n).conj = -(n : ℝ) * g := by
  unfold initState QState.conj g
  push_cast
  ring

private theorem initState_hm {n : ℕ} (hn : 0 < n) :
    (initState n).conj < (nearestInt (initState n).val : ℝ) := by
  have h1 : (initState n).val - 1 / 2 < (nearestInt (initState n).val : ℝ) := by
    unfold nearestInt
    have := Int.lt_floor_add_one ((initState n).val + 1 / 2)
    linarith
  rw [initState_val] at h1 ⊢
  rw [initState_conj]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold g
  nlinarith [sqrt5_gt_two]

private theorem initState_next_inR {n : ℕ} (hn : 0 < n) :
    InR ((initState n).next hn (initState_hm hn)) := by
  set s0 := initState n
  set s1 := s0.next hn (initState_hm hn)
  have hval : 2 < s1.val := by
    rw [QState.next_val]
    exact T_gt_two (s0.halfIntFree hn)
  have hconj_eq : s1.conj = (stepSign s0.val : ℝ) / (s0.conj - (nearestInt s0.val : ℝ)) :=
    QState.next_conj hn s0 (initState_hm hn)
  refine ⟨hval, ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · have hv : s0.val = (1 + Real.sqrt 5) / 2 := by
      rw [initState_val]; ring
    have hc : s0.conj = -g := by
      rw [initState_conj]; ring
    have hgt : (1 : ℝ) + 1 / 2 < s0.val := by
      rw [hv]; linarith [sqrt5_gt_two]
    have hlt : s0.val < (1 : ℝ) + 1 := by
      rw [hv]; linarith [sqrt5_lt_three]
    obtain ⟨hm, _, hs, _⟩ := nearestInt_of_gt_half (a := 1) (by simpa using hgt) (by simpa using hlt)
    have hconj1 : s1.conj = 1 - g := by
      rw [hconj_eq, hm, hs, hc]
      push_cast
      have hne : -g - 2 ≠ 0 := by linarith [g_pos]
      rw [div_eq_iff hne]
      nlinarith [one_sub_g_mul_two_add_g]
    rw [hconj1]
    exact ⟨by linarith [g_pos, g_lt_one, one_sub_g_lt_g], le_rfl⟩
  · have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hm_gt : (nearestInt s0.val : ℝ) - s0.conj > 2 + g := by
      have hfloor : s0.val - 1 / 2 < (nearestInt s0.val : ℝ) := by
        unfold nearestInt
        have := Int.lt_floor_add_one (s0.val + 1 / 2)
        linarith
      have hval0 : s0.val = (n : ℝ) * ((1 + Real.sqrt 5) / 2) := initState_val n
      have hconj0 : s0.conj = -(n : ℝ) * g := initState_conj n
      unfold g at hconj0 ⊢
      nlinarith [sqrt5_gt_two, sqrt5_sq]
    have hdenom_pos : 0 < (nearestInt s0.val : ℝ) - s0.conj := by linarith [g_pos]
    have h2g_pos : 0 < 2 + g := by linarith [g_pos]
    have hinv : 1 / ((nearestInt s0.val : ℝ) - s0.conj) < 1 - g := by
      rw [div_lt_iff₀ hdenom_pos]
      have h1g_pos : 0 < 1 - g := by linarith [g_lt_one]
      nlinarith [one_sub_g_mul_two_add_g]
    rw [hconj_eq]
    unfold stepSign
    cases stepBit s0.val <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg]
    · have heq : (1 : ℝ) / (s0.conj - (nearestInt s0.val : ℝ)) =
          -(1 / ((nearestInt s0.val : ℝ) - s0.conj)) := by
        rw [← neg_sub (nearestInt s0.val : ℝ) s0.conj, div_neg]
      rw [heq]
      have hpos_inv : 0 < 1 / ((nearestInt s0.val : ℝ) - s0.conj) := by positivity
      exact ⟨by linarith [one_sub_g_lt_g], by linarith [g_lt_one]⟩
    · have heq : (-1 : ℝ) / (s0.conj - (nearestInt s0.val : ℝ)) =
          1 / ((nearestInt s0.val : ℝ) - s0.conj) := by
        rw [← neg_sub (nearestInt s0.val : ℝ) s0.conj, neg_div_neg_eq]
      rw [heq]
      have hpos_inv : 0 < 1 / ((nearestInt s0.val : ℝ) - s0.conj) := by positivity
      exact ⟨by linarith [g_pos], le_of_lt hinv⟩

private theorem InR.hm {n : ℕ} {s : QState n} (hs : InR s) :
    s.conj < (nearestInt s.val : ℝ) := by
  have hm2 : (2 : ℤ) ≤ nearestInt s.val := by
    unfold nearestInt
    exact Int.le_floor.mpr (by push_cast; linarith [hs.1])
  have hm2R : (2 : ℝ) ≤ (nearestInt s.val : ℝ) := by exact_mod_cast hm2
  linarith [hs.2.2, g_pos]

private theorem InR.next_inR {n : ℕ} (hn : 0 < n) {s : QState n} (hs : InR s) :
    InR (s.next hn hs.hm) := by
  set s' := s.next hn hs.hm
  have hval : 2 < s'.val := by
    rw [QState.next_val]
    exact T_gt_two (s.halfIntFree hn)
  have hconj_eq : s'.conj = (stepSign s.val : ℝ) / (s.conj - (nearestInt s.val : ℝ)) :=
    QState.next_conj hn s hs.hm
  have hm2 : (2 : ℤ) ≤ nearestInt s.val := by
    unfold nearestInt
    exact Int.le_floor.mpr (by push_cast; linarith [hs.1])
  refine ⟨hval, ?_⟩
  rcases eq_or_lt_of_le hm2 with hm_eq | hm_gt2
  · have hm_eq' : nearestInt s.val = 2 := hm_eq.symm
    have hconj_lt : s.conj < 1 - g := by
      refine lt_of_le_of_ne hs.2.2 ?_
      intro heq
      have hRne : (s.R : ℝ) ≠ 0 := Int.cast_ne_zero.mpr s.hR.ne'
      unfold QState.conj g at heq
      have hlin : ((2 * s.P - 3 * s.R : ℤ) : ℝ) =
          (((2 * (n : ℤ) - s.R) : ℤ) : ℝ) * Real.sqrt 5 := by
        push_cast
        have := congrArg (fun t : ℝ => t * (2 * (s.R : ℝ))) heq
        field_simp at this
        linarith
      have hR2n : 2 * (n : ℤ) = s.R := by
        by_contra hne
        exact sqrt5_not_rat _ _ (sub_ne_zero.mpr hne) hlin
      have hP3n : 2 * s.P = 3 * s.R := by
        rw [hR2n] at hlin
        have h0 : ((2 * s.P - 3 * s.R : ℤ) : ℝ) = 0 := by simpa using hlin
        have hZ : 2 * s.P - 3 * s.R = 0 := Int.cast_eq_zero.mp h0
        omega
      have hval_eq : s.val = (3 + Real.sqrt 5) / 2 := by
        unfold QState.val
        have hPR : (2 : ℝ) * (s.P : ℝ) = 3 * (s.R : ℝ) := by exact_mod_cast hP3n
        have hRR : (2 : ℝ) * (n : ℝ) = (s.R : ℝ) := by exact_mod_cast hR2n
        field_simp
        calc
          ((s.P : ℝ) + (n : ℝ) * Real.sqrt 5) * 2
              = 2 * (s.P : ℝ) + 2 * (n : ℝ) * Real.sqrt 5 := by ring
          _ = 3 * (s.R : ℝ) + (s.R : ℝ) * Real.sqrt 5 := by rw [hPR, hRR]
          _ = (s.R : ℝ) * (3 + Real.sqrt 5) := by ring
      have hge3 : (3 : ℤ) ≤ nearestInt s.val := by
        unfold nearestInt
        exact Int.le_floor.mpr (by push_cast; rw [hval_eq]; linarith [sqrt5_gt_two])
      omega
    have hb : stepBit s.val = false := stepBit_eq_false (by rw [hm_eq']; push_cast; linarith [hs.1])
    have hsig : stepSign s.val = 1 := by simp [stepSign, hb]
    rw [hconj_eq, hsig, hm_eq']
    push_cast
    have hdenom : 1 + g < 2 - s.conj := by linarith
    have hdenom_pos : 0 < 2 - s.conj := by linarith [g_pos]
    have heq : (1 : ℝ) / (s.conj - 2) = -(1 / (2 - s.conj)) := by
      rw [← neg_sub (2 : ℝ) s.conj, div_neg]
    rw [heq]
    have hinv_lt : 1 / (2 - s.conj) < g := by
      rw [div_lt_iff₀ hdenom_pos]
      nlinarith [g_pos, g_mul_one_add_g]
    have hpos_inv : 0 < 1 / (2 - s.conj) := by positivity
    exact ⟨by linarith, by linarith [g_lt_one]⟩
  · have hm3 : (3 : ℤ) ≤ nearestInt s.val := by omega
    have hm3R : (3 : ℝ) ≤ (nearestInt s.val : ℝ) := by exact_mod_cast hm3
    have hdenom_ge : 2 + g ≤ (nearestInt s.val : ℝ) - s.conj := by linarith [hs.2.2]
    have hdenom_pos : 0 < (nearestInt s.val : ℝ) - s.conj := by linarith [g_pos]
    have hinv_le : 1 / ((nearestInt s.val : ℝ) - s.conj) ≤ 1 - g := by
      rw [div_le_iff₀ hdenom_pos]
      have h1g_pos : 0 < 1 - g := by linarith [g_lt_one]
      nlinarith [one_sub_g_mul_two_add_g]
    have hpos_inv : 0 < 1 / ((nearestInt s.val : ℝ) - s.conj) := by positivity
    rw [hconj_eq]
    unfold stepSign
    cases stepBit s.val <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg]
    · have heq : (1 : ℝ) / (s.conj - (nearestInt s.val : ℝ)) =
          -(1 / ((nearestInt s.val : ℝ) - s.conj)) := by
        rw [← neg_sub (nearestInt s.val : ℝ) s.conj, div_neg]
      rw [heq]
      exact ⟨by linarith [one_sub_g_lt_g], by linarith [g_lt_one]⟩
    · have heq : (-1 : ℝ) / (s.conj - (nearestInt s.val : ℝ)) =
          1 / ((nearestInt s.val : ℝ) - s.conj) := by
        rw [← neg_sub (nearestInt s.val : ℝ) s.conj, neg_div_neg_eq]
      rw [heq]
      exact ⟨by linarith [g_pos], hinv_le⟩

private theorem InR.bounds {n : ℕ} (hn : 0 < n) {s : QState n} (hs : InR s) :
    s.R < 6 * (n : ℤ) ∧ -(6 * (n : ℤ)) < s.P ∧ s.P < 9 * (n : ℤ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hRR : (0 : ℝ) < (s.R : ℝ) := Int.cast_pos.mpr s.hR
  have hdiff : 1 < s.val - s.conj := by linarith [hs.1, hs.2.2, g_pos]
  rw [s.val_sub_conj, lt_div_iff₀ hRR] at hdiff
  have hR_ltR : (s.R : ℝ) < 6 * (n : ℝ) := by nlinarith [sqrt5_lt_three]
  have hR_lt : s.R < 6 * (n : ℤ) := by exact_mod_cast hR_ltR
  have hconj_gt : -1 < s.conj := by linarith [hs.2.1, g_lt_one]
  have hconj_lt : s.conj < 1 := by linarith [hs.2.2, g_pos]
  unfold QState.conj at hconj_gt hconj_lt
  rw [lt_div_iff₀ hRR] at hconj_gt
  rw [div_lt_iff₀ hRR] at hconj_lt
  have hP_gtR : -(6 * (n : ℝ)) < (s.P : ℝ) := by nlinarith [sqrt5_pos]
  have hP_ltR : (s.P : ℝ) < 9 * (n : ℝ) := by nlinarith [sqrt5_lt_three]
  have hP_gt : -(6 * (n : ℤ)) < s.P := by exact_mod_cast hP_gtR
  have hP_lt : s.P < 9 * (n : ℤ) := by exact_mod_cast hP_ltR
  exact ⟨hR_lt, hP_gt, hP_lt⟩

private theorem InR.next_injective {n : ℕ} (hn : 0 < n) {s₁ s₂ : QState n}
    (hs₁ : InR s₁) (hs₂ : InR s₂) (hT : T s₁.val = T s₂.val) : s₁ = s₂ := by
  have hnext_val : (s₁.next hn hs₁.hm).val = (s₂.next hn hs₂.hm).val := by
    rw [QState.next_val, QState.next_val, hT]
  have hnext_eq : s₁.next hn hs₁.hm = s₂.next hn hs₂.hm := QState.eq_of_val_eq hn hnext_val
  have hconj_eq : (stepSign s₁.val : ℝ) / (s₁.conj - (nearestInt s₁.val : ℝ)) =
      (stepSign s₂.val : ℝ) / (s₂.conj - (nearestInt s₂.val : ℝ)) := by
    rw [← QState.next_conj hn s₁ hs₁.hm, ← QState.next_conj hn s₂ hs₂.hm, hnext_eq]
  have hd₁ : s₁.conj - (nearestInt s₁.val : ℝ) < 0 := sub_neg.mpr hs₁.hm
  have hd₂ : s₂.conj - (nearestInt s₂.val : ℝ) < 0 := sub_neg.mpr hs₂.hm
  have hbit_eq : stepBit s₁.val = stepBit s₂.val := by
    cases h1 : stepBit s₁.val <;> cases h2 : stepBit s₂.val
    · rfl
    · exfalso
      simp only [stepSign, h1, h2, Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg] at hconj_eq
      have hneg : (1 : ℝ) / (s₁.conj - (nearestInt s₁.val : ℝ)) < 0 := div_neg_of_pos_of_neg one_pos hd₁
      have hpos : 0 < (-1 : ℝ) / (s₂.conj - (nearestInt s₂.val : ℝ)) := div_pos_of_neg_of_neg (by norm_num) hd₂
      linarith
    · exfalso
      simp only [stepSign, h1, h2, Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg] at hconj_eq
      have hpos : 0 < (-1 : ℝ) / (s₁.conj - (nearestInt s₁.val : ℝ)) := div_pos_of_neg_of_neg (by norm_num) hd₁
      have hneg : (1 : ℝ) / (s₂.conj - (nearestInt s₂.val : ℝ)) < 0 := div_neg_of_pos_of_neg one_pos hd₂
      linarith
    · rfl
  have hsig_eq : stepSign s₁.val = stepSign s₂.val := by simp [stepSign, hbit_eq]
  have hsig_ne : (stepSign s₁.val : ℝ) ≠ 0 := by
    have := stepSign_sq s₁.val
    intro h0
    have hZ : stepSign s₁.val = 0 := Int.cast_eq_zero.mp h0
    rw [hZ] at this
    omega
  rw [hsig_eq] at hconj_eq
  have hden_eq : s₁.conj - (nearestInt s₁.val : ℝ) = s₂.conj - (nearestInt s₂.val : ℝ) := by
    have hsig_ne2 : (stepSign s₂.val : ℝ) ≠ 0 := hsig_eq ▸ hsig_ne
    rw [div_eq_div_iff hd₁.ne hd₂.ne] at hconj_eq
    exact mul_left_cancel₀ hsig_ne2 (by linarith)
  have hm_eq : nearestInt s₁.val = nearestInt s₂.val := by
    have hsubR : ((nearestInt s₁.val - nearestInt s₂.val : ℤ) : ℝ) = s₁.conj - s₂.conj := by
      push_cast; linarith
    have hgt : (-1 : ℝ) < ((nearestInt s₁.val - nearestInt s₂.val : ℤ) : ℝ) := by
      rw [hsubR]; linarith [hs₁.2.1, hs₂.2.2]
    have hlt : ((nearestInt s₁.val - nearestInt s₂.val : ℤ) : ℝ) < (1 : ℝ) := by
      rw [hsubR]; linarith [hs₁.2.2, hs₂.2.1]
    have hgtZ : (-1 : ℤ) < nearestInt s₁.val - nearestInt s₂.val := by exact_mod_cast hgt
    have hltZ : nearestInt s₁.val - nearestInt s₂.val < (1 : ℤ) := by exact_mod_cast hlt
    omega
  have hval_eq : s₁.val = s₂.val := by
    unfold T at hT
    rw [hsig_eq, hm_eq] at hT
    have hv₁ : s₁.val - (nearestInt s₂.val : ℝ) ≠ 0 := by
      have := stepSign_mul_sub_pos (s₁.halfIntFree hn)
      rw [hm_eq] at this
      intro h0
      rw [h0, mul_zero] at this
      exact lt_irrefl 0 this
    have hv₂ : s₂.val - (nearestInt s₂.val : ℝ) ≠ 0 := by
      have := stepSign_mul_sub_pos (s₂.halfIntFree hn)
      intro h0
      rw [h0, mul_zero] at this
      exact lt_irrefl 0 this
    have hsig_ne2 : (stepSign s₂.val : ℝ) ≠ 0 := hsig_eq ▸ hsig_ne
    rw [div_eq_div_iff hv₁ hv₂] at hT
    have := mul_left_cancel₀ hsig_ne2 (by linarith : (stepSign s₂.val : ℝ) * (s₂.val - (nearestInt s₂.val : ℝ)) =
      (stepSign s₂.val : ℝ) * (s₁.val - (nearestInt s₂.val : ℝ)))
    linarith
  exact QState.eq_of_val_eq hn hval_eq

private noncomputable def orbit1 {n : ℕ} (hn : 0 < n) : ℕ → {s : QState n // InR s}
  | 0 => ⟨(initState n).next hn (initState_hm hn), initState_next_inR hn⟩
  | k + 1 => ⟨(orbit1 hn k).1.next hn (orbit1 hn k).2.hm, (orbit1 hn k).2.next_inR hn⟩

private noncomputable def orbit {n : ℕ} (hn : 0 < n) : ℕ → QState n
  | 0 => initState n
  | k + 1 => (orbit1 hn k).1

private theorem orbit_step_val {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (orbit hn (k + 1)).val = T (orbit hn k).val := by
  cases k with
  | zero =>
    exact QState.next_val hn (initState n) (initState_hm hn)
  | succ k =>
    exact QState.next_val hn (orbit1 hn k).1 (orbit1 hn k).2.hm

private theorem orbit_val_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < (orbit hn k).val := by
  cases k with
  | zero =>
    rw [orbit, initState_val]
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hphi : 0 < (1 + Real.sqrt 5) / 2 := by linarith [sqrt5_pos]
    positivity
  | succ k =>
    exact lt_trans (by norm_num) (orbit1 hn k).2.1

private theorem stepBit_eq_of_same_next {n : ℕ} (hn : 0 < n)
    {s₁ s₂ : QState n} (hm₁ : s₁.conj < (nearestInt s₁.val : ℝ))
    (hm₂ : s₂.conj < (nearestInt s₂.val : ℝ))
    (hnext : s₁.next hn hm₁ = s₂.next hn hm₂) :
    stepBit s₁.val = stepBit s₂.val := by
  set t := s₁.next hn hm₁
  have hval₁ : t.val = (stepSign s₁.val : ℝ) / (s₁.val - (nearestInt s₁.val : ℝ)) :=
    QState.next_val hn s₁ hm₁
  have hconj₁ : t.conj = (stepSign s₁.val : ℝ) / (s₁.conj - (nearestInt s₁.val : ℝ)) :=
    QState.next_conj hn s₁ hm₁
  have hval₂ : t.val = (stepSign s₂.val : ℝ) / (s₂.val - (nearestInt s₂.val : ℝ)) := by
    rw [hnext]; exact QState.next_val hn s₂ hm₂
  have hconj₂ : t.conj = (stepSign s₂.val : ℝ) / (s₂.conj - (nearestInt s₂.val : ℝ)) := by
    rw [hnext]; exact QState.next_conj hn s₂ hm₂
  have hdiff₁ : s₁.val - s₁.conj = (stepSign s₁.val : ℝ) * (t.val⁻¹ - t.conj⁻¹) := by
    have hε₁ : (stepSign s₁.val : ℝ) ^ 2 = 1 := by exact_mod_cast stepSign_sq s₁.val
    have hε₁_ne : (stepSign s₁.val : ℝ) ≠ 0 := by intro h0; rw [h0] at hε₁; norm_num at hε₁
    rw [hval₁, hconj₁, inv_div, inv_div]
    field_simp
    nlinarith [hε₁]
  have hdiff₂ : s₂.val - s₂.conj = (stepSign s₂.val : ℝ) * (t.val⁻¹ - t.conj⁻¹) := by
    have hε₂ : (stepSign s₂.val : ℝ) ^ 2 = 1 := by exact_mod_cast stepSign_sq s₂.val
    have hε₂_ne : (stepSign s₂.val : ℝ) ≠ 0 := by intro h0; rw [h0] at hε₂; norm_num at hε₂
    rw [hval₂, hconj₂, inv_div, inv_div]
    field_simp
    nlinarith [hε₂]
  have hp₁ : 0 < s₁.val - s₁.conj := s₁.val_sub_conj_pos hn
  have hp₂ : 0 < s₂.val - s₂.conj := s₂.val_sub_conj_pos hn
  cases h1 : stepBit s₁.val <;> cases h2 : stepBit s₂.val
  · rfl
  · exfalso
    simp only [stepSign, h1, h2, Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg] at hdiff₁ hdiff₂
    linarith
  · exfalso
    simp only [stepSign, h1, h2, Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg] at hdiff₁ hdiff₂
    linarith
  · rfl

theorem solved : ∀ n : ℕ, 0 < n →
    ∃ (s : ℕ → Bool) (L : ℕ), 0 < L ∧
      HasTrace ((n : ℝ) * ((1 + Real.sqrt 5) / 2)) s ∧ Function.Periodic s L := by
  intro n hn
  let box : ℕ → Fin (15 * n) × Fin (6 * n) := fun k =>
    have hb := (orbit1 hn k).2.bounds hn
    have hR := (orbit1 hn k).1.hR
    (⟨((orbit1 hn k).1.P + 6 * (n : ℤ)).toNat, by omega⟩, ⟨(orbit1 hn k).1.R.toNat, by omega⟩)
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite box
  have hst_eq : ∀ i j, box i = box j → orbit1 hn i = orbit1 hn j := by
    intro i j hij
    have hbi := (orbit1 hn i).2.bounds hn
    have hbj := (orbit1 hn j).2.bounds hn
    have hRi := (orbit1 hn i).1.hR
    have hRj := (orbit1 hn j).1.hR
    have h1 := congrArg (fun x => x.1.val) hij
    have h2 := congrArg (fun x => x.2.val) hij
    dsimp only [box] at h1 h2
    have hP : (orbit1 hn i).1.P = (orbit1 hn j).1.P := by omega
    have hR : (orbit1 hn i).1.R = (orbit1 hn j).1.R := by omega
    apply Subtype.ext
    apply QState.eq_of_val_eq hn
    unfold QState.val
    rw [hP, hR]
  have hab_lt : ∃ a' L : ℕ, 0 < L ∧ orbit1 hn (a' + L) = orbit1 hn a' := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨a, b - a, by omega, ?_⟩
      rw [Nat.add_sub_cancel' hlt.le]
      exact (hst_eq a b heq).symm
    · refine ⟨b, a - b, by omega, ?_⟩
      rw [Nat.add_sub_cancel' hgt.le]
      exact hst_eq a b heq
  obtain ⟨a', L, hL, hcycle_a⟩ := hab_lt
  have hcycle0 : orbit1 hn L = orbit1 hn 0 := by
    induction a' with
    | zero => simpa using hcycle_a
    | succ a' ih =>
      apply ih
      have hval : T (orbit1 hn (a' + L)).1.val = T (orbit1 hn a').1.val := by
        have h1 : (orbit1 hn (a' + 1 + L)).1.val = T (orbit1 hn (a' + L)).1.val := by
          rw [show a' + 1 + L = (a' + L) + 1 by omega]
          exact QState.next_val hn (orbit1 hn (a' + L)).1 (orbit1 hn (a' + L)).2.hm
        have h2 : (orbit1 hn (a' + 1)).1.val = T (orbit1 hn a').1.val :=
          QState.next_val hn (orbit1 hn a').1 (orbit1 hn a').2.hm
        rw [← h1, ← h2, hcycle_a]
      exact Subtype.ext (InR.next_injective hn (orbit1 hn (a' + L)).2 (orbit1 hn a').2 hval)
  have hper1 : ∀ k : ℕ, orbit1 hn (k + L) = orbit1 hn k := by
    intro k
    induction k with
    | zero => simpa using hcycle0
    | succ k ih =>
      apply Subtype.ext
      have hval : (orbit1 hn (k + 1 + L)).1.val = (orbit1 hn (k + 1)).1.val := by
        rw [show k + 1 + L = (k + L) + 1 by omega]
        rw [orbit1, orbit1]
        dsimp only
        rw [QState.next_val, QState.next_val, ih]
      exact QState.eq_of_val_eq hn hval
  refine ⟨fun i => stepBit (orbit hn i).val, L, hL, ?_, ?_⟩
  · have htr := hasTrace_of_orbit (fun i => (orbit hn i).val)
      (orbit_val_pos hn) (fun i => (orbit hn i).halfIntFree hn) (orbit_step_val hn)
    simpa [orbit, initState_val] using htr
  · intro k
    cases k with
    | zero =>
      dsimp only
      rw [Nat.zero_add]
      obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
      have hnext_eq : (initState n).next hn (initState_hm hn) =
          (orbit1 hn L').1.next hn (orbit1 hn L').2.hm := by
        have h0 : (orbit1 hn 0).1 = (initState n).next hn (initState_hm hn) := rfl
        have h1 : (orbit1 hn (L' + 1)).1 = (orbit1 hn L').1.next hn (orbit1 hn L').2.hm := rfl
        rw [← h0, ← h1, hcycle0]
      exact (stepBit_eq_of_same_next hn (initState_hm hn) (orbit1 hn L').2.hm hnext_eq).symm
    | succ k =>
      dsimp only [orbit]
      have hidx : k + 1 + L = (k + L) + 1 := by omega
      rw [hidx]
      dsimp only [orbit]
      rw [hper1 k]

end QuadraticOrbit

end OMA.S_oeis_a228489

theorem OMA.solution : type_of% @OMA.S_oeis_a228489.main := OMA.S_oeis_a228489.solved
