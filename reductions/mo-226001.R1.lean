import OMAStatements.S_mo_226001

-- Reduction mo-226001.R1 of mo-226001
-- Credit: @UlteriorAI

/-!
# Finite endpoint tests for the number of Collatz classes

Use starts strictly between 64·2^d and 65·2^d. After d+1 ordinary Collatz
steps, retain only the endpoints with at least ⌊d/4⌋+1 distinct starts.
Every positive orbit class supplies a fixed endpoint that survives this test
at every sufficiently large scale. H1 concerns endpoints with an observed
repeat. H2 concerns those that remain after an independently chosen finite
search for repeats. Both hypotheses allow the covering representatives to vary.

The proof that powers of three divided by powers of two are dense is from
@ubuwaits, Left to Solve, reductions/Erdos30.erdos_30.R3.lean. For the
predecessor construction, see Kenneth M. Monks, The sufficiency of arithmetic
progressions for the 3x+1 conjecture, https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf.
The ternary order and long-rise arguments build on worker 8’s archived proof
for this exact target. The inverse family 4b+1 for odd b is classical.
-/

namespace OMA.R_mo_226001_R1

open OMA.S_mo_226001
open Set

private def window (d : ℕ) : Finset ℕ := Finset.Ioo (64 * 2 ^ d) (65 * 2 ^ d)

/-- Endpoints reached by at least ⌊d/4⌋+1 distinct window starts at time d+1. -/
private def endpoints (d : ℕ) : Finset ℕ :=
  ((window d).image (f^[d + 1])).filter fun b =>
    d / 4 + 1 ≤ ((window d).filter fun n => f^[d + 1] n = b).card

private def repeatsBy (t n : ℕ) : Prop :=
  ∃ j ∈ Finset.range (t + 1), ∃ i ∈ Finset.range j, f^[i] n = f^[j] n

private def meetsBy (t m n : ℕ) : Prop :=
  ∃ i ∈ Finset.range (t + 1), ∃ j ∈ Finset.range (t + 1), f^[i] m = f^[j] n

/-- At arbitrarily large scales, a bounded number of endpoints covers those
whose next d steps already exhibit a repetition. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, ∃ d ≥ N,
    let W : Finset ℕ := Finset.Ioo (64 * 2 ^ d) (65 * 2 ^ d)
    let E := (W.image (f^[d + 1])).filter fun b =>
      d / 4 + 1 ≤ (W.filter fun n => f^[d + 1] n = b).card
    ∃ t : ℕ, ∃ F ⊆ E, F.card ≤ K ∧ ∀ b ∈ E,
      (∃ j ∈ Finset.range (d + 1), ∃ i ∈ Finset.range j, f^[i] b = f^[j] b) →
      ∃ m ∈ F, ∃ i ∈ Finset.range (t + 1), ∃ j ∈ Finset.range (t + 1), f^[i] m = f^[j] b

/-- At arbitrarily large scales some finite horizon resolves all retained
endpoints into observed repetitions or a bounded number of meeting classes. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, ∃ d ≥ N,
    let W : Finset ℕ := Finset.Ioo (64 * 2 ^ d) (65 * 2 ^ d)
    let E := (W.image (f^[d + 1])).filter fun b =>
      d / 4 + 1 ≤ (W.filter fun n => f^[d + 1] n = b).card
    ∃ t : ℕ, ∃ F ⊆ E, F.card ≤ K ∧ ∀ b ∈ E,
      (∃ j ∈ Finset.range (t + 1), ∃ i ∈ Finset.range j, f^[i] b = f^[j] b) ∨
      ∃ m ∈ F, ∃ i ∈ Finset.range (t + 1), ∃ j ∈ Finset.range (t + 1), f^[i] m = f^[j] b

section

private lemma merge_trans {x y z : ℕ} (hxy : Equiv' x y) (hyz : Equiv' y z) :
    Equiv' x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨c, d, hcd⟩ := hyz
  refine ⟨c + a, b + d, ?_⟩
  calc
    f^[c + a] x = f^[c] (f^[b] y) := by rw [Function.iterate_add_apply, hab]
    _ = f^[b] (f^[c] y) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm c b]
    _ = f^[b + d] z := by rw [Function.iterate_add_apply, hcd]


private lemma dyadic_multiple {a c : ℕ} (ha : ¬ 3 ∣ a) (hc : ¬ 3 ∣ c) (k : ℕ) :
    ∃ L : ℕ, c ≤ 2 ^ L * a ∧ 2 ^ L * a ≡ c [MOD 3 ^ (k + 1)] := by
  let M := 3 ^ (k + 1)
  have hM : 3 ≤ M := Nat.le_self_pow (by omega : k + 1 ≠ 0) 3
  let _ : NeZero M := ⟨by omega⟩
  let _ : Nontrivial (ZMod M) := ZMod.nontrivial_iff.mpr (by omega)
  have h₁ : orderOf (-1 : ZMod M) = 2 := by
    rw [orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg (by omega)]
  have h₂ : orderOf (-2 : ZMod M) = 3 ^ k := by
    convert ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) (-1) (by decide) k using 1
    norm_num [M]
  have horder : orderOf (2 : ZMod M) = 2 * 3 ^ k := by
    calc
      _ = orderOf ((-1 : ZMod M) * (-2)) := by norm_num
      _ = _ := by
        rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, h₁, h₂]
        rw [h₁, h₂]
        exact (by decide : Nat.Coprime 2 3).pow_right k
  let u := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right (k + 1))
  let va := ZMod.unitOfCoprime a (Nat.prime_three.coprime_pow_of_not_dvd (m := k + 1) ha)
  let vc := ZMod.unitOfCoprime c (Nat.prime_three.coprime_pow_of_not_dvd (m := k + 1) hc)
  have hu : (u.val : ZMod M) = 2 := by simp [u]
  have htop : Subgroup.zpowers u = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers, ← orderOf_units, hu, horder, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_three]
    omega
  have hmem : vc / (u ^ c * va) ∈ Subgroup.zpowers u := by rw [htop]; trivial
  obtain ⟨r, hr⟩ := (isOfFinOrder_of_finite u).mem_powers_iff_mem_zpowers.mpr hmem
  change u ^ r = vc / (u ^ c * va) at hr
  have heq : u ^ (r + c) * va = vc := by
    rw [pow_add u r c, mul_assoc, hr, div_mul_cancel]
  have hap : 0 < a := by by_contra! h; apply ha; simp [show a = 0 by omega]
  refine ⟨r + c, ?_, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · have hlarge := Nat.lt_two_pow_self (n := r + c)
    exact (show c ≤ 2 ^ (r + c) by omega).trans (Nat.le_mul_of_pos_right _ hap)
  · push_cast
    simpa [u, va, vc, ZMod.coe_unitOfCoprime] using congrArg Units.val heq

private lemma rise_endpoint {n v : ℕ} (k : ℕ) (h : n + 1 = 2 ^ k * v) :
    f^[2 * k] n + 1 = 3 ^ k * v := by
  induction k generalizing n v with
  | zero => simpa using h
  | succ k ih =>
    have hlen : n + 1 = 2 * (2 ^ k * v) := by rw [h, pow_succ]; ring
    have ho : n % 2 = 1 := by omega
    have ho' : (3 * n + 1) % 2 = 0 := by omega
    have hs : f^[2] n = (3 * n + 1) / 2 := by
      change f (f n) = _
      simp [f, ho, ho']
    have hs' : (3 * n + 1) / 2 + 1 = 2 ^ k * (3 * v) := by
      rw [show 2 ^ k * (3 * v) = 3 * (2 ^ k * v) by ring]
      omega
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Function.iterate_add_apply, hs, ih hs',
      pow_succ]
    ring

private lemma halve_dyadic (L a : ℕ) : f^[L] (2 ^ L * a) = a := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hx : 2 ^ (L + 1) * a = 2 * (2 ^ L * a) := by rw [pow_succ]; ring
    simpa [Function.iterate_succ_apply, hx, f] using ih


private lemma hits_ternary_unit {a : ℕ} (ha : 0 < a) : ∃ t : ℕ, ¬ 3 ∣ f^[t] a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ht : 3 ∣ a
    · by_cases he : a % 2 = 0
      · obtain ⟨t, hgood⟩ := ih (a / 2) (by omega) (by omega)
        exact ⟨t + 1, by simpa [Function.iterate_succ_apply, f, he] using hgood⟩
      · exact ⟨1, by simp [f, he]; omega⟩
    · exact ⟨0, by simpa using ht⟩


private lemma irrational_log_three_two : Irrational (Real.log 3 / Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rintro ⟨q, hq⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_eq_div_iff hd.ne' h2.ne'] at hq
  have hn : (0 : ℝ) < q.num := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h h2.le
    nlinarith [mul_pos h3 hd]
  have hi : 0 ≤ q.num := by exact_mod_cast hn.le
  have hh : Real.log ((3 : ℝ) ^ q.den) = Real.log ((2 : ℝ) ^ q.num.toNat) := by
    rw [Real.log_pow, Real.log_pow]
    have hc : (q.num.toNat : ℝ) = q.num := by
      exact_mod_cast Int.toNat_of_nonneg hi
    rw [hc]
    linarith
  have hp := Real.log_injOn_pos (by positivity : 0 < (3 : ℝ) ^ q.den)
    (by positivity : 0 < (2 : ℝ) ^ q.num.toNat) hh
  have hnat : (3 : ℕ) ^ q.den = 2 ^ q.num.toNat := by exact_mod_cast hp
  have hdvd : 3 ∣ (3 : ℕ) ^ q.den := dvd_pow_self 3 q.den_ne_zero
  rw [hnat] at hdvd
  have hf := Nat.prime_three.dvd_of_dvd_pow hdvd
  norm_num at hf

/-- An interval of positive real slopes contains 3ⁱ/2ʲ with i and j natural. -/
private lemma power_ratio_between {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ i j : ℕ, 0 < i ∧ a * (2 : ℝ) ^ j < 3 ^ i ∧ (3 : ℝ) ^ i < b * 2 ^ j := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let : Fact (0 < Real.log 2) := ⟨h2⟩
  have hb : 0 < b := ha.trans hab
  have hd : DenseRange (fun n : ℕ ↦ n • (Real.log 3 : AddCircle (Real.log 2))) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr irrational_log_three_two)
  obtain ⟨t, ht⟩ := exists_nat_gt (max (Real.log b / Real.log 3) 0)
  have htpos : 0 < t := by exact_mod_cast (le_max_right _ _).trans_lt ht
  have htb := (div_lt_iff₀ h3).mp ((le_max_left _ _).trans_lt ht)
  let l := Real.log a - t * Real.log 3
  let u := Real.log b - t * Real.log 3
  have hlu : l < u := sub_lt_sub_right (Real.log_lt_log ha hab) _
  let Q := (fun x : ℝ ↦ (x : AddCircle (Real.log 2)))
  have hop : IsOpen (Q '' Ioo l u) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨n, x, hx, hxn⟩ := hd.exists_mem_open hop ((nonempty_Ioo.mpr hlu).image Q)
  have heq : ((n • Real.log 3 - x : ℝ) : AddCircle (Real.log 2)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_nsmul, sub_eq_zero]
    exact hxn.symm
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff _).mp heq
  rw [zsmul_eq_mul, nsmul_eq_mul] at hz
  have hx0 : x < 0 := lt_trans hx.2 (by dsimp [u]; linarith)
  have hzpos : (0 : ℝ) < z := by
    by_contra! h
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h3.le
    have hz' := mul_nonpos_of_nonpos_of_nonneg h h2.le
    linarith
  have hzcast : (z.toNat : ℝ) = z := by
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hzpos.le)
  refine ⟨n + t, z.toNat, by omega, ?_, ?_⟩
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul ha.ne' (by positivity), Real.log_pow, Real.log_pow, hzcast, Nat.cast_add]
    have hxl := hx.1
    dsimp [l] at hxl
    linarith
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (ha.trans hab).ne' (by positivity), Real.log_pow, Real.log_pow,
      hzcast, Nat.cast_add]
    have hxu := hx.2
    dsimp [u] at hxu
    linarith

private lemma inverse_slope (a p q : ℕ) (ha : 0 < a) (hp : 0 < p) (hpq : p < q) :
    ∃ i j : ℕ, 0 < i ∧ p * 3 ^ i < a * 2 ^ j ∧ a * 2 ^ j < q * 3 ^ i := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hq' := hp'.trans hpq'
  obtain ⟨i, j, hi, hl, hu⟩ := power_ratio_between (div_pos ha' hq')
    (div_lt_div_of_pos_left ha' hp' hpq')
  rw [div_mul_eq_mul_div, div_lt_iff₀ hq'] at hl
  rw [div_mul_eq_mul_div, lt_div_iff₀ hp'] at hu
  refine ⟨i, j, hi, ?_, ?_⟩
  · exact_mod_cast (by simpa [mul_comm] using hu : (p : ℝ) * 3 ^ i < a * 2 ^ j)
  · exact_mod_cast (by simpa [mul_comm] using hl : (a : ℝ) * 2 ^ j < q * 3 ^ i)

private lemma large_negative_residue {a i : ℕ} (ha : ¬ 3 ∣ a) (hi : 0 < i) (h : ℕ) :
    ∃ L : ℕ, h ≤ L ∧ 3 ^ i ∣ 2 ^ L * a + 1 := by
  let S := 3 ^ i
  let c := S * (2 ^ h * a + 1) - 1
  have hS : 0 < S := by dsimp [S]; positivity
  have hc : c + 1 = S * (2 ^ h * a + 1) := Nat.sub_add_cancel (Nat.mul_pos hS (Nat.succ_pos _))
  have hdS : 3 ∣ S := dvd_pow_self _ hi.ne'
  have hdc : 3 ∣ c + 1 := hc ▸ dvd_mul_of_dvd_left hdS _
  have hunit : ¬ 3 ∣ c := by omega
  obtain ⟨L, hL, hmod⟩ := dyadic_multiple ha hunit i
  have hsmall := Nat.le_mul_of_pos_left (2 ^ h * a + 1) hS
  have hbound : 2 ^ h * a ≤ 2 ^ L * a := by omega
  have hap : 0 < a := by by_contra! h; exact ha (by simp [show a = 0 by omega])
  have hh : h ≤ L := by
    by_contra! hbad
    exact hbound.not_gt (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hbad) hap)
  refine ⟨L, hh, ?_⟩
  have hmod' := (hmod.of_dvd (pow_dvd_pow 3 (by omega : i ≤ i + 1))).add_right 1
  apply Nat.modEq_zero_iff_dvd.mp
  exact hmod'.trans (Nat.modEq_zero_iff_dvd.mpr ⟨_, hc⟩)

/-- A predecessor of a given ternary unit can be placed strictly inside any
fixed positive interval after scaling its endpoints by the same power of two. -/
theorem predecessor_in_dyadic_window {a p q : ℕ} (ha : ¬ 3 ∣ a) (hp : 0 < p) (hpq : p < q) :
    ∃ k b t : ℕ, p * 2 ^ k < b ∧ b < q * 2 ^ k ∧ b % 2 = 1 ∧ f^[t] b = a := by
  have hap : 0 < a := by by_contra! h; exact ha (by simp [show a = 0 by omega])
  obtain ⟨i, j, hi, hlo, hup⟩ := inverse_slope a p q hap hp hpq
  let S := 3 ^ i
  let R := 2 ^ i
  obtain ⟨L, hj, v, hv⟩ := large_negative_residue ha hi (j + S)
  change 2 ^ L * a + 1 = S * v at hv
  have hvpos : 0 < v := by by_contra! h; simp [show v = 0 by omega] at hv
  have hR : 0 < R := by dsimp [R]; positivity
  let b := R * v - 1
  have hb : b + 1 = R * v := Nat.sub_add_cancel (Nat.mul_pos hR hvpos)
  have reach : f^[2 * i] b = 2 ^ L * a := by
    have hr := rise_endpoint i (show b + 1 = 2 ^ i * v from hb)
    change f^[2 * i] b + 1 = S * v at hr
    omega
  let k := i + (L - j)
  let X := 2 ^ k
  change j + S ≤ L at hj
  have hjL := (Nat.le_add_right j S).trans hj
  have htime : k + j = i + L := by simp [k, Nat.add_assoc, Nat.sub_add_cancel hjL]
  have hX : S ≤ X := by
    have h := Nat.lt_two_pow_self (n := k)
    dsimp [X, k] at *
    omega
  have hRS : R ≤ S := Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
  have identity : b * S + S = (a * 2 ^ j) * X + R := by
    calc
      _ = (b + 1) * S := by ring
      _ = R * (S * v) := by rw [hb]; ring
      _ = R * (2 ^ L * a + 1) := by rw [hv]
      _ = (a * (2 ^ (k + j))) + R := by rw [htime, pow_add]; dsimp [R]; ring
      _ = _ := by rw [pow_add]; dsimp [X]; ring
  change p * S < a * 2 ^ j at hlo
  change a * 2 ^ j < q * S at hup
  have hposX : 0 < X := by dsimp [X]; positivity
  have hlo' := Nat.mul_le_mul_right X (show p * S + 1 ≤ a * 2 ^ j from hlo)
  have hup' := Nat.mul_lt_mul_of_pos_right hup hposX
  have hm : p * X < b := by
    have hh : p * X * S + X ≤ (a * 2 ^ j) * X := by
      calc
        _ = (p * S + 1) * X := by ring
        _ ≤ _ := hlo'
    exact Nat.lt_of_mul_lt_mul_right (by omega : p * X * S < b * S)
  have hn : b < q * X := by
    have hh : (a * 2 ^ j) * X < q * X * S := by
      calc
        _ < (q * S) * X := hup'
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right (by omega : b * S < q * X * S)
  have hbo : 2 ∣ b + 1 := hb ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hi.ne') v
  refine ⟨k, b, L + 2 * i, hm, hn, by omega, ?_⟩
  rw [Function.iterate_add_apply, reach, halve_dyadic]

private def oddPreimage (b : ℕ) : ℕ → ℕ
  | 0 => b
  | t + 1 => 4 * oddPreimage b t + 1

private lemma oddPreimage_mod {b : ℕ} (hb : b % 2 = 1) (t : ℕ) :
    oddPreimage b t % 2 = 1 := by
  cases t with
  | zero => exact hb
  | succ t => simp [oddPreimage, Nat.add_mod, Nat.mul_mod]

private lemma oddPreimage_value (b t : ℕ) :
    3 * oddPreimage b t + 1 = 2 ^ (2 * t) * (3 * b + 1) := by
  induction t with
  | zero => simp [oddPreimage]
  | succ t ih =>
    rw [oddPreimage, show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]
    calc
      3 * (4 * oddPreimage b t + 1) + 1 = 4 * (3 * oddPreimage b t + 1) := by ring
      _ = _ := by rw [ih]; ring

private lemma oddPreimage_bounds {b l u : ℕ} (hl : l < b) (hu : b < u) (t : ℕ) :
    l * 2 ^ (2 * t) < oddPreimage b t ∧ oddPreimage b t < u * 2 ^ (2 * t) := by
  induction t with
  | zero => simpa [oddPreimage] using And.intro hl hu
  | succ t ih =>
    simp only [oddPreimage, Nat.mul_succ, pow_add, ← Nat.mul_assoc]
    norm_num
    omega

/-- An odd seed gives witnesses with distinct powers of two dividing them.
After d+1 steps all of them are at a single endpoint independent of d. -/
private lemma many_from_seed {b k : ℕ} (hl : 64 * 2 ^ k < b) (hu : b < 65 * 2 ^ k)
    (hb : b % 2 = 1) {d : ℕ} (hd : 2 * k ≤ d) :
    f^[k] (3 * b + 1) ∈ endpoints d := by
  let I := Finset.range (d / 4 + 1)
  let e (t : ℕ) := d - (k + 2 * t)
  let x (t : ℕ) := 2 ^ e t * oddPreimage b t
  have hexp {t : ℕ} (ht : t ∈ I) : k + 2 * t + e t = d := by
    have ht' : t < d / 4 + 1 := Finset.mem_range.mp ht
    dsimp [e]
    omega
  have hwin {t : ℕ} (ht : t ∈ I) : x t ∈ window d := by
    obtain ⟨hl', hu'⟩ := oddPreimage_bounds hl hu t
    have hpos : 0 < 2 ^ e t := by positivity
    have hw := hexp ht
    apply Finset.mem_Ioo.mpr
    constructor
    · calc
        64 * 2 ^ d = 2 ^ e t * (64 * 2 ^ k * 2 ^ (2 * t)) := by
          conv_lhs => rw [← hw, pow_add, pow_add]
          ring
        _ < _ := Nat.mul_lt_mul_of_pos_left hl' hpos
    · calc
        x t < 2 ^ e t * (65 * 2 ^ k * 2 ^ (2 * t)) := Nat.mul_lt_mul_of_pos_left hu' hpos
        _ = 65 * 2 ^ d := by
          conv_rhs => rw [← hw, pow_add, pow_add]
          ring
  have hreach {t : ℕ} (ht : t ∈ I) : f^[d + 1] (x t) = f^[k] (3 * b + 1) := by
    have htime : d + 1 = k + (2 * t + (1 + e t)) := by have := hexp ht; omega
    dsimp only [x]
    rw [htime, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, halve_dyadic, f, oddPreimage_mod hb,
      if_neg (by decide : ¬ 1 = 0), oddPreimage_value, halve_dyadic]
  have hmass {t : ℕ} (ht : t ∈ I) :
      3 * x t + 2 ^ e t = 2 ^ (d - k) * (3 * b + 1) := by
    have hg : e t + 2 * t = d - k := by have := hexp ht; omega
    calc
      _ = 2 ^ e t * (3 * oddPreimage b t + 1) := by dsimp [x]; ring
      _ = _ := by rw [oddPreimage_value, ← Nat.mul_assoc, ← pow_add, hg]
  have hinj : Set.InjOn x (I : Set ℕ) := by
    intro s hs t ht heq
    have hps := hmass hs
    have hpt := hmass ht
    rw [heq] at hps
    have he : 2 ^ e s = 2 ^ e t := by omega
    have he' : e s = e t := (Nat.pow_right_injective (by decide : 2 ≤ 2)) he
    have := hexp hs
    have := hexp ht
    omega
  have hsubset : I.image x ⊆ (window d).filter (fun n => f^[d + 1] n = f^[k] (3 * b + 1)) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_filter.mpr ⟨hwin ht, hreach ht⟩
  have hzero : 0 ∈ I := Finset.mem_range.mpr (Nat.succ_pos _)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨x 0, hwin hzero, hreach hzero⟩, ?_⟩
  have hc := Finset.card_le_card hsubset
  rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hc

/-- Each positive class has a fixed endpoint occurring in all sufficiently
large samples with at least ⌊d/4⌋+1 synchronized predecessors per sample. -/
theorem persistent_endpoint {a : ℕ} (ha : 0 < a) :
    ∃ y D : ℕ, Equiv' a y ∧ ∀ d ≥ D, y ∈ endpoints d := by
  obtain ⟨s, hs⟩ := hits_ternary_unit ha
  obtain ⟨k, b, t, hl, hu, hb, ht⟩ :=
    predecessor_in_dyadic_window hs (by decide : 0 < 64) (by decide : 64 < 65)
  refine ⟨f^[k] (3 * b + 1), 2 * k, ?_, fun _ hd => many_from_seed hl hu hb hd⟩
  have hstep : f b = 3 * b + 1 := by simp [f, hb]
  apply merge_trans (y := b) ⟨s, t, ht.symm⟩
  exact ⟨k + 1, 0, by simp [Function.iterate_succ_apply, hstep]⟩

private lemma meet_symm {m n : ℕ} : Equiv' m n → Equiv' n m := by
  rintro ⟨i, j, h⟩
  exact ⟨j, i, h.symm⟩

private lemma positive_iterate {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < f^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', f]
    split <;> omega

private lemma meeting_exists (n : ℕ) : ∃ m, Equiv' m n := ⟨n, 0, 0, rfl⟩

private noncomputable def label (n : ℕ) : ℕ := by
  classical
  exact Nat.find (meeting_exists n)

private lemma label_meets (n : ℕ) : Equiv' (label n) n := by
  classical
  exact Nat.find_spec (meeting_exists n)

private lemma same_label {m n : ℕ} (h : Equiv' m n) : label m = label n := by
  classical
  exact le_antisymm (Nat.find_min' (meeting_exists m) (merge_trans (label_meets n) (meet_symm h)))
    (Nat.find_min' (meeting_exists n) (merge_trans (label_meets m) h))

private lemma label_pos {n : ℕ} (h : 0 < n) : 0 < label n := by
  by_contra! hzero
  obtain ⟨i, j, hij⟩ := label_meets n
  have hfix : Function.IsFixedPt f 0 := by decide
  rw [show label n = 0 by omega, hfix.iterate i] at hij
  exact (positive_iterate h j).ne' hij.symm

private lemma meet_of_bounded {t m n : ℕ} : meetsBy t m n → Equiv' m n := by
  rintro ⟨i, _, j, _, hij⟩
  exact ⟨i, j, hij⟩

private lemma repeats_mono {s t b : ℕ} (hst : s ≤ t) : repeatsBy s b → repeatsBy t b := by
  rintro ⟨j, hj, i, hi, he⟩
  exact ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), i, hi, he⟩

private lemma labels_card_le {S F : Finset ℕ} (h : ∀ n ∈ S, ∃ m ∈ F, Equiv' m n) :
    (S.image label).card ≤ F.card := by
  classical
  have hs : S.image label ⊆ F.image label := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨m, hm, he⟩ := h n hn
    exact Finset.mem_image.mpr ⟨m, hm, same_label he⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

/-- Finitely many labels can persist in every sufficiently late sample if the
sample sizes are bounded on a cofinal set of scales. -/
private def permanent (G : ℕ → Finset ℕ) : Set ℕ := {a | ∃ k, ∀ d ≥ k, a ∈ G d}

private lemma finite_permanent {G : ℕ → Finset ℕ} {K : ℕ}
    (h : ∀ N, ∃ d ≥ N, (G d).card ≤ K) : (permanent G).Finite := by
  classical
  by_contra hinf
  obtain ⟨T, hT, hcard⟩ := (show (permanent G).Infinite from hinf).exists_subset_card_eq (K + 1)
  have chooseBound (a : ℕ) : ∃ k : ℕ, ∀ d ≥ k, a ∈ T → a ∈ G d := by
    by_cases ha : a ∈ T
    · obtain ⟨k, hk⟩ := hT ha
      exact ⟨k, fun d hd _ => hk d hd⟩
    · exact ⟨0, fun _ _ hcontra => (ha hcontra).elim⟩
  choose bound hbound using chooseBound
  obtain ⟨d, hd, hcount⟩ := h (T.sup bound)
  have hsub : T ⊆ G d := fun a ha => hbound a d ((Finset.le_sup ha).trans hd) ha
  have := Finset.card_le_card hsub
  omega

private noncomputable def observed (d : ℕ) : Finset ℕ := by
  classical
  exact ((endpoints d).filter (repeatsBy d)).image label

private noncomputable def nonrepeating (d : ℕ) : Finset ℕ := by
  classical
  exact ((endpoints d).filter (fun b => ¬ ∃ t, repeatsBy t b)).image label

theorem main : H1 → H2 → type_of% @OMA.S_mo_226001.main := by
  classical
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  have hperiodic : (permanent observed).Finite := by
    apply finite_permanent (K := K)
    intro N
    obtain ⟨d, hd, t, F, _, hf, hcover⟩ := hK N
    refine ⟨d, hd, (labels_card_le (F := F) ?_).trans hf⟩
    intro b hb
    obtain ⟨hb', hrep⟩ := Finset.mem_filter.mp hb
    obtain ⟨m, hm, hmeet⟩ := hcover b hb' hrep
    exact ⟨m, hm, meet_of_bounded hmeet⟩
  have hopen : (permanent nonrepeating).Finite := by
    apply finite_permanent (K := L)
    intro N
    obtain ⟨d, hd, t, F, _, hf, hcover⟩ := hL N
    refine ⟨d, hd, (labels_card_le (F := F) ?_).trans hf⟩
    intro b hb
    obtain ⟨hb', hnever⟩ := Finset.mem_filter.mp hb
    obtain ⟨m, hm, hmeet⟩ := (hcover b hb').resolve_left (fun hr => hnever ⟨t, hr⟩)
    exact ⟨m, hm, meet_of_bounded hmeet⟩
  let G := (hperiodic.union hopen).toFinset
  refine ⟨G.filter (0 < ·), fun b hb => (Finset.mem_filter.mp hb).2, ?_⟩
  intro a ha
  obtain ⟨y, D, hmeet, hy⟩ := persistent_endpoint ha
  refine ⟨label a, Finset.mem_filter.mpr ⟨?_, label_pos ha⟩, label_meets a⟩
  apply (hperiodic.union hopen).mem_toFinset.mpr
  rw [same_label hmeet]
  by_cases hrep : ∃ t, repeatsBy t y
  · obtain ⟨t, ht⟩ := hrep
    left
    refine ⟨max t D, fun d hd => Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩⟩
    · exact hy d ((le_max_right _ _).trans hd)
    · exact repeats_mono ((le_max_left _ _).trans hd) ht
  · right
    exact ⟨D, fun d hd => Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy d hd, hrep⟩, rfl⟩⟩

private lemma meets_mono {s t m n : ℕ} (hst : s ≤ t) : meetsBy s m n → meetsBy t m n := by
  rintro ⟨i, hi, j, hj, he⟩
  refine ⟨i, Finset.mem_range.mpr ?_, j, Finset.mem_range.mpr ?_, he⟩
  · have := Finset.mem_range.mp hi
    omega
  · have := Finset.mem_range.mp hj
    omega

private lemma finite_window_cover (S : Finset ℕ) :
    ∃ t : ℕ, ∃ F ⊆ S, F.card ≤ (S.image label).card ∧
      ∀ b ∈ S, ∃ m ∈ F, meetsBy t m b := by
  classical
  have hsurj : (↑S : Set ℕ).SurjOn label (↑(S.image label) : Set ℕ) := by
    intro c hc
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hc
    exact ⟨b, hb, he⟩
  obtain ⟨F, hsub, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  have htimes (b : ℕ) : ∃ t, b ∈ S → ∃ m ∈ F, meetsBy t m b := by
    by_cases hb : b ∈ S
    · have hmem : label b ∈ F.image label := himg ▸ Finset.mem_image_of_mem label hb
      obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hmem
      have hmeet : Equiv' m b := by
        apply merge_trans (meet_symm (label_meets m))
        rw [he]
        exact label_meets b
      obtain ⟨i, j, hij⟩ := hmeet
      refine ⟨max i j, fun _ => ⟨m, hm, i, Finset.mem_range.mpr ?_, j, Finset.mem_range.mpr ?_, hij⟩⟩
      · have := le_max_left i j
        omega
      · have := le_max_right i j
        omega
    · exact ⟨0, fun hc => (hb hc).elim⟩
  choose T hT using htimes
  refine ⟨S.sup T, F, hsub, ?_, ?_⟩
  · rw [← himg, Finset.card_image_of_injOn hinj]
  · intro b hb
    obtain ⟨m, hm, he⟩ := hT b hb
    exact ⟨m, hm, meets_mono (Finset.le_sup hb) he⟩

/-- A finite global cover also supplies the two finite-window tests. -/
theorem tests_of_finite_classes (h : type_of% @OMA.S_mo_226001.main) : H1 ∧ H2 := by
  classical
  obtain ⟨G, _, hG⟩ := h
  have cover (d : ℕ) : ∃ t : ℕ, ∃ F ⊆ endpoints d, F.card ≤ G.card ∧
      ∀ b ∈ endpoints d, ∃ m ∈ F, meetsBy t m b := by
    obtain ⟨t, F, hF, hc, hh⟩ := finite_window_cover (endpoints d)
    refine ⟨t, F, hF, hc.trans (labels_card_le ?_), hh⟩
    intro b hb
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
    have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioo.mp hn).1
    exact hG _ (positive_iterate hnpos _)
  constructor
  · refine ⟨G.card, fun N => ?_⟩
    obtain ⟨t, F, hF, hc, hh⟩ := cover N
    exact ⟨N, le_rfl, t, F, hF, hc, fun b hb _ => hh b hb⟩
  · refine ⟨G.card, fun N => ?_⟩
    obtain ⟨t, F, hF, hc, hh⟩ := cover N
    exact ⟨N, le_rfl, t, F, hF, hc, fun b hb => Or.inr (hh b hb)⟩

end

end OMA.R_mo_226001_R1
