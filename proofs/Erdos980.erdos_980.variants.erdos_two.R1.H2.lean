import OMAReductions.R_Erdos980_erdos_980_variants_erdos_two_R1

-- Step Erdos980.erdos_980.variants.erdos_two.R1.H2: hypothesis H2 of reduction Erdos980.erdos_980.variants.erdos_two.R1
-- Credit: @Stackcalw
-- H2 := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ x : ℝ in atTop,     (∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % 2 = 1 ∧       Nat.nth Nat.Prime k ≤ leastNonresidue 2 p), (leastNonresidue 2 p : ℝ)) *         (Real.log x / x) ≤ ε
--
-- This step follows from Erdos980.erdos_980.R1.H2,
-- already proved by @mattdorman (proofs/Erdos980.erdos_980.R1.H2.lean, PR 33126).
-- Everything before the final theorem is that proof (credit @mattdorman and the sources it names),
-- copied without its last theorem; only the final theorem is new.

/-!
# Reduction of Elliott's tail estimate to simultaneous l-th power residue bounds

For every prime `l`:
1. Elementary pointwise bound `n_l(p) * (n_l(p) - 1) < p`, hence `n_l(p) ≤ 2 √x`.
2. Existence of an order-`l` multiplicative character `χ_p : ZMod p → ℂ` for `p ≡ 1 (mod l)`.
3. Complex second-moment exceptional-set bound: at most `x^(1/3)` primes `p < ⌈x⌉` with
   `p ≡ 1 (mod l)` have `n_l(p) > (log x)^8`.
4. Layer decomposition reducing `OMA.R_Erdos980_erdos_980_R1.H2` to the uniform sieve upper bound
   `SievePatternBound l`.
-/

namespace Erdos980H2

open Erdos980 Finset Filter Asymptotics
open scoped Classical Topology BigOperators

/-- Uniform upper bound for simultaneous `l`-th power residue patterns through
logarithmically many prescribed primes. -/
def SievePatternBound (l : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ j₀ : ℕ, ∀ᶠ x : ℝ in atTop, ∀ j : ℕ, j₀ ≤ j →
    (2 : ℝ) ^ j ≤ (Real.log x) ^ 10 →
    (((Nat.primesBelow ⌈x⌉₊).filter (fun p => p % l = 1 ∧
      ∀ i < j, ∃ y : ZMod p, y ^ l = (Nat.nth Nat.Prime i : ZMod p))).card : ℝ) *
      (Real.log x / x) ≤ C / (2 : ℝ) ^ j

section Pointwise

lemma smaller_lth_power {l p b : ℕ} (hl : l ≠ 0) (hb : b < leastNonresidue l p) :
    ∃ y : ZMod p, y ^ l = (b : ZMod p) := by
  by_cases h0 : b = 0
  · exact ⟨0, by simp [h0, hl]⟩
  by_contra h
  exact (not_le_of_gt hb) (Nat.sInf_le (s := {n : ℕ | 0 < n ∧ ¬∃ y : ZMod p, y ^ l = (n : ZMod p)})
    ⟨Nat.pos_of_ne_zero h0, h⟩)

/-- Uniform elementary bound for any prime `l`: `n_l(p) * (n_l(p) - 1) < p`. -/
theorem pointwise_l {l p : ℕ} (hl : l.Prime) (hp : p.Prime) :
    let a := leastNonresidue l p
    a * (a - 1) < p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let a := leastNonresidue l p
  by_cases ha : a = 0
  · change a * (a - 1) < p; simp [ha, hp.pos]
  let S := {v : ℕ | 0 < v ∧ ¬∃ y : ZMod p, y ^ l = (v : ZMod p)}
  have non : S.Nonempty := by
    by_contra empty
    have hs := Set.not_nonempty_iff_eq_empty.mp empty
    exact ha (by change sInf S = 0; simp [hs])
  have haS : a ∈ S := Nat.sInf_mem non
  obtain ⟨apos, notPow⟩ := haS
  have ap : a < p := by
    have noMod : ¬∃ y : ZMod p, y ^ l = ((a % p : ℕ) : ZMod p) := by rwa [ZMod.natCast_mod]
    have nz : a % p ≠ 0 := fun h => noMod ⟨0, by simp [h, hl.ne_zero]⟩
    exact (Nat.sInf_le (s := S) ⟨Nat.pos_of_ne_zero nz, noMod⟩).trans_lt (Nat.mod_lt _ hp.pos)
  change a * (a - 1) < p
  by_contra! h
  let q := (p - 1) / a + 1
  have qa : q < a := by
    have divlt : (p - 1) / a < a - 1 := (Nat.div_lt_iff_lt_mul apos).mpr (by
      rw [Nat.mul_comm]; omega)
    dsimp [q]; omega
  have qp : 0 < q ∧ q < p := ⟨Nat.succ_pos _, qa.trans ap⟩
  let r := a * q - p
  have recomb : a * q = p + r ∧ r < a := by
    have er := Nat.mod_add_div (p - 1) a
    have rem := Nat.mod_lt (p - 1) apos
    have eq : a * q = a * ((p - 1) / a) + a := by dsimp [q]; ring
    dsimp [r]; omega
  obtain ⟨u, hu⟩ := smaller_lth_power hl.ne_zero qa
  obtain ⟨v, hv⟩ := smaller_lth_power hl.ne_zero recomb.2
  have qu : (q : ZMod p) ≠ 0 := by
    intro e
    have hz := (ZMod.natCast_eq_zero_iff _ _).mp e
    exact (not_le_of_gt qp.2) (Nat.le_of_dvd qp.1 hz)
  have prod : (a : ZMod p) * q = (r : ZMod p) := by
    have eq := congrArg (fun n : ℕ => (n : ZMod p)) recomb.1
    simpa using eq
  apply notPow
  exact ⟨v / u, by rw [div_pow, hv, hu, div_eq_iff qu, prod]⟩

theorem rootBound_l {l p : ℕ} (hl : l.Prime) (hp : p.Prime) {x : ℝ} (px : (p : ℝ) ≤ x) :
    (leastNonresidue l p : ℝ) ≤ 2 * Real.sqrt x := by
  let a := leastNonresidue l p
  have ht : a * (a - 1) < p := pointwise_l hl hp
  have hsq : a ^ 2 ≤ 4 * p := by
    cases h : a with
    | zero => simp
    | succ n =>
      rw [h, Nat.succ_sub_one] at ht
      nlinarith [hp.pos]
  have sqR : (a : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast hsq
  have sx := Real.sq_sqrt (show 0 ≤ x from (Nat.cast_nonneg p).trans px)
  change (a : ℝ) ≤ 2 * Real.sqrt x
  nlinarith [Real.sqrt_nonneg x, sq_nonneg ((a : ℝ) - 2 * Real.sqrt x)]

end Pointwise

section OrderLChar

/-- Existence of a nontrivial multiplicative character `ZMod p → ℂ` of order dividing `l`
for any primes `l, p` with `p % l = 1`. -/
lemma exists_order_l_char {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p % l = 1) :
    ∃ χ : MulChar (ZMod p) ℂ,
      (∀ x : ZMod p, χ (x ^ l) = if x = 0 then 0 else 1) ∧
      (∀ x : ZMod p, ‖χ x‖ ≤ 1) ∧
      (letI : NeZero p := ⟨hp.ne_zero⟩; ∑ x : ZMod p, χ x = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hl_dvd : l ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp
      (by rw [Nat.ModEq, hpl, Nat.mod_eq_of_lt hl.one_lt])
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = Fintype.card (ZMod p)ˣ :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
  have hord_pos : 0 < orderOf g := by rw [hord_g]; exact Fintype.card_pos
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (l : ℂ))
  have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / (l : ℂ) = (((2 * Real.pi / (l : ℝ)) : ℝ) : ℂ) * Complex.I
      by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ_pow : ζ ^ l = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
    have : (l : ℂ) * (2 * Real.pi * Complex.I / (l : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hl0]
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_ne_one : ζ ≠ 1 := by
    dsimp [ζ]
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
    have hnl : (n : ℂ) * (l : ℂ) = 1 := by
      have h2 : (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (l : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * 1 := by
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (l : ℂ))
            = ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (l : ℂ) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I / (l : ℂ)) * (l : ℂ) := by rw [← hn]
          _ = (2 * (Real.pi : ℂ) * Complex.I) * 1 := by field_simp [hl0]
      exact mul_left_cancel₀ h2piI h2
    have hnl_int : (n : ℤ) * (l : ℤ) = 1 := by exact_mod_cast hnl
    have hdvd : (l : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have := Int.le_of_dvd one_pos hdvd
    have := hl.two_le
    omega
  have hζ_ord : ζ ^ orderOf g = 1 := by
    rw [hord_g]
    obtain ⟨m, hm⟩ := hl_dvd
    rw [hm, pow_mul, hζ_pow, one_pow]
  have hex_nat : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = u := by
    intro u
    obtain ⟨z, hz⟩ := hg u
    refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
    have hnn : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hmod : g ^ (z % (orderOf g : ℤ)) = g ^ z := zpow_mod_orderOf g z
    rw [hmod]
    exact hz
  let idx : (ZMod p)ˣ → ℕ := fun u => Classical.choose (hex_nat u)
  have hidx_spec : ∀ u : (ZMod p)ˣ, g ^ idx u = u := fun u => Classical.choose_spec (hex_nat u)
  have hpow_eq : ∀ {a b : ℕ}, g ^ a = g ^ b → ζ ^ a = ζ ^ b := by
    intro a b hab
    have hmod : a ≡ b [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
    have ha : ζ ^ a = ζ ^ (a % orderOf g) := by
      conv_lhs => rw [← Nat.div_add_mod a (orderOf g), pow_add, pow_mul, hζ_ord, one_pow, one_mul]
    have hb : ζ ^ b = ζ ^ (b % orderOf g) := by
      conv_lhs => rw [← Nat.div_add_mod b (orderOf g), pow_add, pow_mul, hζ_ord, one_pow, one_mul]
    rw [ha, hb, hmod]
  let φ : (ZMod p)ˣ →* ℂˣ :=
    { toFun := fun u => Units.mk0 (ζ ^ idx u) (pow_ne_zero _ hζ_ne0)
      map_one' := by
        apply Units.ext
        simpa using hpow_eq (hidx_spec 1 |>.trans (pow_zero g).symm)
      map_mul' := fun u v => by
        apply Units.ext
        have h := hpow_eq (show g ^ idx (u * v) = g ^ (idx u + idx v) by
          rw [pow_add, hidx_spec, hidx_spec, hidx_spec])
        simpa [pow_add] using h }
  let χ : MulChar (ZMod p) ℂ := MulChar.ofUnitHom φ
  have hχ_unit : ∀ u : (ZMod p)ˣ, χ (u : ZMod p) = ζ ^ idx u := fun u => by
    simp [χ, φ]
  have hχ_g : χ (g : ZMod p) = ζ := by
    rw [hχ_unit]
    simpa using hpow_eq (show g ^ idx g = g ^ 1 by rw [pow_one, hidx_spec])
  have hχ_zero : χ 0 = 0 := χ.map_nonunit not_isUnit_zero
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · simp [hx, hl.ne_zero, hχ_zero]
    · simp only [hx, ↓reduceIte]
      let u : (ZMod p)ˣ := Units.mk0 x hx
      change χ ((u : ZMod p) ^ l) = 1
      rw [map_pow, hχ_unit, ← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
  · intro x
    by_cases hx : x = 0
    · simp [hx, hχ_zero]
    · let u : (ZMod p)ˣ := Units.mk0 x hx
      change ‖χ (u : ZMod p)‖ ≤ 1
      rw [hχ_unit, norm_pow, hζ_norm, one_pow]
  · have hshift : χ (g : ZMod p) * ∑ x : ZMod p, χ x = ∑ x : ZMod p, χ x := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ fun x => ?_
      simp [Equiv.mulLeft₀_apply]
    have hsub : (χ (g : ZMod p) - 1) * ∑ x : ZMod p, χ x = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd (sub_eq_zero.mp h) (by rw [hχ_g]; exact hζ_ne_one)
    · exact h

noncomputable def chiL (l p : ℕ) : MulChar (ZMod p) ℂ :=
  if h : l.Prime ∧ p.Prime ∧ p % l = 1 then
    Classical.choose (exists_order_l_char h.1 h.2.1 h.2.2)
  else 1

lemma chiL_pow {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p % l = 1) (x : ZMod p) :
    chiL l p (x ^ l) = if x = 0 then 0 else 1 := by
  have h : l.Prime ∧ p.Prime ∧ p % l = 1 := ⟨hl, hp, hpl⟩
  simp only [chiL, dif_pos h]
  exact (Classical.choose_spec (exists_order_l_char hl hp hpl)).1 x

lemma chiL_norm_le_one {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p % l = 1) (x : ZMod p) :
    ‖chiL l p x‖ ≤ 1 := by
  have h : l.Prime ∧ p.Prime ∧ p % l = 1 := ⟨hl, hp, hpl⟩
  simp only [chiL, dif_pos h]
  exact (Classical.choose_spec (exists_order_l_char hl hp hpl)).2.1 x

lemma chiL_sum_zero {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p % l = 1) [NeZero p] :
    ∑ x : ZMod p, chiL l p x = 0 := by
  have h : l.Prime ∧ p.Prime ∧ p % l = 1 := ⟨hl, hp, hpl⟩
  simp only [chiL, dif_pos h]
  simpa using (Classical.choose_spec (exists_order_l_char hl hp hpl)).2.2

end OrderLChar

section Exceptional

/-- Complex second-moment inequality: a finite family of bounded complex vectors cannot
all equal `1` on a large set `S ⊆ range N` if all pairwise correlations are at most `M`. -/
theorem moment_complex {α : Type*} [DecidableEq α] (P : Finset α) (S : Finset ℕ) (N : ℕ)
    (f : α → ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hS : S ⊆ range N)
    (h1 : ∀ p ∈ P, ∀ m ∈ S, f p m = 1)
    (hd : ∀ p ∈ P, ∑ m ∈ range N, ‖f p m‖ ^ 2 ≤ N)
    (hc : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ‖∑ m ∈ range N, f p m * star (f q m)‖ ≤ M) :
    (S.card : ℝ) * (P.card : ℝ) ^ 2 ≤ (P.card : ℝ) * (N : ℝ) + (P.card : ℝ) ^ 2 * M := by
  let T (m : ℕ) : ℂ := ∑ p ∈ P, f p m
  have full : (∑ m ∈ S, ‖T m‖ ^ 2) = (S.card : ℝ) * (P.card : ℝ) ^ 2 := by
    have on (m) (hm : m ∈ S) : ‖T m‖ ^ 2 = (P.card : ℝ) ^ 2 := by
      have hTm : T m = (P.card : ℂ) := by
        simp [T, sum_congr rfl (fun p hp => h1 p hp m hm)]
      rw [hTm, Complex.norm_natCast]
    rw [sum_congr rfl on, sum_const, nsmul_eq_mul]
  have lb : (S.card : ℝ) * (P.card : ℝ) ^ 2 ≤ ∑ m ∈ range N, ‖T m‖ ^ 2 := by
    rw [← full]
    exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
  have norm_sq_eq (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have expan : (∑ m ∈ range N, ‖T m‖ ^ 2) =
      ∑ p ∈ P, ∑ q ∈ P, (∑ m ∈ range N, f p m * star (f q m)).re := by
    calc (∑ m ∈ range N, ‖T m‖ ^ 2)
        = ∑ m ∈ range N, (T m * star (T m)).re := by
            refine sum_congr rfl fun m _ => norm_sq_eq (T m)
      _ = ∑ m ∈ range N, (∑ p ∈ P, ∑ q ∈ P, f p m * star (f q m)).re := by
            refine sum_congr rfl fun m _ => congrArg Complex.re ?_
            simp_rw [T, star_sum, sum_mul, mul_sum]
      _ = ∑ m ∈ range N, ∑ p ∈ P, ∑ q ∈ P, (f p m * star (f q m)).re := by
            refine sum_congr rfl fun m _ => by
              rw [Complex.re_sum]
              exact sum_congr rfl fun p _ => Complex.re_sum _ _
      _ = ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ range N, (f p m * star (f q m)).re := by
            rw [sum_comm]
            refine sum_congr rfl fun p _ => sum_comm
      _ = ∑ p ∈ P, ∑ q ∈ P, (∑ m ∈ range N, f p m * star (f q m)).re := by
            refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => (Complex.re_sum _ _).symm
  rw [expan] at lb
  have lineBound (p) (hp : p ∈ P) :
      (∑ q ∈ P, (∑ m ∈ range N, f p m * star (f q m)).re) ≤ (N : ℝ) + (P.card : ℝ) * M := by
    have hdiag : (∑ m ∈ range N, f p m * star (f p m)).re ≤ (N : ℝ) := by
      have heq : (∑ m ∈ range N, f p m * star (f p m)).re = ∑ m ∈ range N, ‖f p m‖ ^ 2 := by
        rw [Complex.re_sum]
        refine sum_congr rfl fun m _ => (norm_sq_eq (f p m)).symm
      rw [heq]
      exact hd p hp
    have hoff : (∑ q ∈ P.erase p, (∑ m ∈ range N, f p m * star (f q m)).re) ≤ (P.card : ℝ) * M := by
      calc (∑ q ∈ P.erase p, (∑ m ∈ range N, f p m * star (f q m)).re)
          ≤ ∑ q ∈ P.erase p, M := sum_le_sum fun q hq =>
              (Complex.re_le_norm _).trans (hc p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm)
        _ = ((P.erase p).card : ℝ) * M := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (P.card : ℝ) * M := mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_le_card (erase_subset p P)) hM
    have ee := sum_erase_add (s := P) (fun q => (∑ m ∈ range N, f p m * star (f q m)).re) hp
    linarith
  have top : (∑ p ∈ P, ∑ q ∈ P, (∑ m ∈ range N, f p m * star (f q m)).re) ≤
      (P.card : ℝ) * ((N : ℝ) + (P.card : ℝ) * M) := by
    calc _ ≤ ∑ _p ∈ P, ((N : ℝ) + (P.card : ℝ) * M) := sum_le_sum lineBound
      _ = (P.card : ℝ) * ((N : ℝ) + (P.card : ℝ) * M) := by rw [sum_const, nsmul_eq_mul]
  nlinarith only [lb, top]

/-- A bounded, zero-average periodic complex sequence has partial sums bounded in norm by its period. -/
theorem interval_bound_complex (f : ℕ → ℂ) {L : ℕ} (hL : 0 < L)
    (per : Function.Periodic f L) (cancel : ∑ i ∈ range L, f i = 0)
    (hh : ∀ i, ‖f i‖ ≤ 1) (N : ℕ) : ‖∑ i ∈ range N, f i‖ ≤ (L : ℝ) := by
  have block (k : ℕ) : ∑ i ∈ range (k * L), f i = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      convert cancel using 2 with i
      rw [Nat.add_comm]
      exact (per.nat_mul k) i
  have decomp : N = (N / L) * L + N % L := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod N L).symm
  conv_lhs => rw [decomp, sum_range_add, block, zero_add]
  calc ‖∑ i ∈ range (N % L), f ((N / L) * L + i)‖
      ≤ ∑ i ∈ range (N % L), ‖f ((N / L) * L + i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (N % L), (1 : ℝ) := sum_le_sum fun i _ => hh _
    _ = ((N % L : ℕ) : ℝ) := by simp
    _ ≤ (L : ℝ) := by exact_mod_cast (Nat.mod_lt N hL).le

/-- Lifting a function on `ZMod L` to `range L` preserves its sum. -/
lemma sum_mod_complex {L : ℕ} [NeZero L] (g : ZMod L → ℂ) :
    ∑ i ∈ range L, g i = ∑ a : ZMod L, g a := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => g i)]
  have agree (i : Fin L) : (i.val : ZMod L) = ZMod.finEquiv L i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
    exact ZMod.natCast_zmod_val (ZMod.finEquiv (k + 1) i)
  simp_rw [agree]
  exact (ZMod.finEquiv L).toEquiv.sum_comp g

lemma correlation_complex {l p q : ℕ} (hl : l.Prime) (hp : p.Prime) (hq : q.Prime)
    (hpl : p % l = 1) (hql : q % l = 1) (hne : p ≠ q) (N : ℕ) :
    ‖∑ m ∈ range N, chiL l p (m : ZMod p) * star (chiL l q (m : ZMod q))‖ ≤ ((p * q : ℕ) : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcop : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  let e := ZMod.chineseRemainder hcop
  let F (u : ZMod p × ZMod q) : ℂ := chiL l p u.1 * star (chiL l q u.2)
  let G (z : ZMod (p * q)) : ℂ := F (e z)
  have heq (m : ℕ) : chiL l p (m : ZMod p) * star (chiL l q (m : ZMod q)) = G (m : ZMod (p * q)) := by
    simp [G, F, e]
  have periodic : Function.Periodic (fun m : ℕ => G (m : ZMod (p * q))) (p * q) := by
    intro m
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
  have cancel : ∑ m ∈ range (p * q), G (m : ZMod (p * q)) = 0 := by
    rw [sum_mod_complex, show (∑ z : ZMod (p * q), G z) = ∑ u : ZMod p × ZMod q, F u from
      e.toEquiv.sum_comp F]
    simp only [F, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, chiL_sum_zero hl hp hpl, zero_mul]
  simp_rw [heq]
  apply interval_bound_complex _ (Nat.mul_pos hp.pos hq.pos) periodic cancel _ N
  intro m
  rw [← heq, norm_mul, norm_star]
  exact mul_le_one₀ (chiL_norm_le_one hl hp hpl _) (norm_nonneg _) (chiL_norm_le_one hl hq hql _)

private def products (y k : ℕ) : Finset ℕ :=
  ((Nat.primesLE y).powersetCard k).image (fun t => ∏ q ∈ t, q)

lemma card_products (y k : ℕ) : (products y k).card = (Nat.primeCounting y).choose k := by
  have contains {s t : Finset ℕ} (ps : s ⊆ Nat.primesLE y) (pt : t ⊆ Nat.primesLE y)
      (he : (∏ q ∈ s, q) = ∏ q ∈ t, q) : s ⊆ t := by
    intro a ha
    have ap := (Nat.mem_primesLE.mp (ps ha)).2
    have hd := Finset.dvd_prod_of_mem (fun x : ℕ => x) ha
    rw [he] at hd
    obtain ⟨b, hb, hab⟩ := (ap.prime.dvd_finsetProd_iff id).mp hd
    have bp := (Nat.mem_primesLE.mp (pt hb)).2
    exact (Nat.prime_dvd_prime_iff_eq ap bp).mp hab ▸ hb
  unfold products
  rw [card_image_of_injOn, card_powersetCard, Nat.primesLE_card_eq_primeCounting]
  intro s hs t ht he
  exact Subset.antisymm (contains (mem_powersetCard.mp hs).1 (mem_powersetCard.mp ht).1 he)
    (contains (mem_powersetCard.mp ht).1 (mem_powersetCard.mp hs).1 he.symm)

lemma products_size (y k : ℕ) : products y k ⊆ range (y ^ k + 1) := by
  intro m hm
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  obtain ⟨hs, hk⟩ := mem_powersetCard.mp ht
  have h := t.prod_le_pow_card id y (fun q hq => (Nat.mem_primesLE.mp (hs hq)).1)
  simpa [hk] using h

lemma products_one_l {l y k p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p % l = 1)
    (hy : y < leastNonresidue l p) {m : ℕ} (hm : m ∈ products y k) :
    chiL l p (m : ZMod p) = 1 := by
  have cap := pointwise_l hl hp
  let a := leastNonresidue l p
  change a * (a - 1) < p at cap
  have yp : y < p := by
    by_cases ha : 2 ≤ a
    · have h := Nat.le_mul_of_pos_right a (show 0 < a - 1 by omega)
      omega
    · have := hp.two_le
      omega
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  obtain ⟨hs, _⟩ := mem_powersetCard.mp ht
  rw [Nat.cast_prod, map_prod]
  apply prod_eq_one
  intro q hq
  obtain ⟨hsmall, hprime⟩ := Nat.mem_primesLE.mp (hs hq)
  have hpos := hprime.pos
  have nz : (q : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff q p).mp hz
    have := Nat.le_of_dvd hpos hd
    omega
  obtain ⟨z, hz⟩ := smaller_lth_power hl.ne_zero (hsmall.trans_lt hy)
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow hl.ne_zero] at hz
    exact nz hz.symm
  rw [← hz, chiL_pow hl hp hpl z, if_neg hz0]

private lemma choose_lower {n k : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : (k : ℝ) * b + k ≤ n) : b ^ k ≤ (n.choose k : ℝ) := by
  have hk : k ≤ n := by exact_mod_cast (show (k : ℝ) ≤ n by nlinarith)
  refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) k n)
  apply (le_div_iff₀ (show (0 : ℝ) < k.factorial by exact_mod_cast k.factorial_pos)).mpr
  have fac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  calc
    b ^ k * (k.factorial : ℝ) ≤ b ^ k * (k : ℝ) ^ k := by gcongr
    _ = (b * k) ^ k := (mul_pow ..).symm
    _ ≤ _ := by
      gcongr
      rw [Nat.cast_sub (by omega : k ≤ n + 1)]
      push_cast
      linarith

private lemma many_primes {t lv : ℝ} (ht : 2 ≤ t) (hlv : 100 ≤ lv)
    (eq : Real.log t = lv) (htl : 1000 * lv ≤ t) :
    t ^ 8 / (32 * lv) ≤ (Nat.primeCounting ⌊t ^ 8⌋₊ : ℝ) := by
  have positive : 0 < t := by linarith
  have L : Real.log (t ^ 8) = 8 * lv := by rw [Real.log_pow, eq]; norm_num
  have t8 : t ≤ t ^ 8 := by simpa using (pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide : 1 ≤ 8))
  have logbound : Real.log (t ^ 8 + 2) ≤ 1 + 8 * lv := by
    calc
      _ ≤ Real.log (2 * t ^ 8) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + 8 * lv := by rw [Real.log_mul (by norm_num) (by positivity), L]
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have numerator : t ^ 8 / 4 ≤ (t ^ 8 - 1) * Real.log 2 - Real.log (t ^ 8 + 2) := by
    have := mul_nonneg (show 0 ≤ t ^ 8 - 1 by linarith)
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])
    nlinarith
  have bound := Chebyshev.pi_ge' (show 1 < t ^ 8 by linarith)
  rw [L] at bound
  apply le_trans _ bound
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right numerator (show 0 ≤ 32 * lv by linarith)]

lemma smooth_numeric : ∀ᶠ x : ℝ in atTop, ∃ y k : ℕ,
    (y : ℝ) ≤ (Real.log x) ^ 8 ∧ ((y ^ k + 1 : ℕ) : ℝ) ≤ 2 * x ^ ((7 : ℝ) / 3) ∧
    4 * x ^ 2 ≤ ((Nat.primeCounting y).choose k : ℝ) := by
  have little := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1 / 1000)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1000,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 100,
    Real.tendsto_log_atTop.eventually little, eventually_ge_atTop (2 : ℝ)] with x ht hlv small hx
  let t := Real.log x
  let lv := Real.log t
  change 1000 ≤ t at ht
  change 100 ≤ lv at hlv
  change ‖lv‖ ≤ 1 / 1000 * ‖t ^ (1 : ℝ)‖ at small
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)] at small
  have htl : 1000 * lv ≤ t := by linarith
  have lt0 : 0 < lv := by linarith
  have tt0 : 0 < t := by linarith
  have xp : 0 < x := by linarith
  let y := ⌊t ^ 8⌋₊
  let k := ⌊7 * t / (24 * lv)⌋₊
  let b := t ^ 7 / 32
  have hku : (k : ℝ) * (24 * lv) ≤ 7 * t :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hkl : 7 * t < ((k : ℝ) + 1) * (24 * lv) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have price := many_primes (by linarith : 2 ≤ t) hlv (rfl : Real.log t = lv) htl
  change t ^ 8 / (32 * lv) ≤ (Nat.primeCounting y : ℝ) at price
  have t7 : 32 ≤ t ^ 7 := by
    have := pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide : 1 ≤ 7)
    simp only [pow_one] at this
    linarith
  have hchoice : b ^ k ≤ ((Nat.primeCounting y).choose k : ℝ) := by
    apply choose_lower (by dsimp [b]; positivity)
    apply le_trans _ price
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [b]
    have a := mul_le_mul_of_nonneg_right hku (show 0 ≤ t ^ 7 by positivity)
    have c := mul_nonneg (show 0 ≤ (k : ℝ) * lv by positivity) (show 0 ≤ t ^ 7 - 32 by linarith)
    nlinarith only [a, c, show 0 ≤ t ^ 8 by positivity]
  have lbLog : (139 / 20 : ℝ) * lv ≤ Real.log b := by
    have log32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    rw [show Real.log b = 7 * lv - Real.log 32 by
      dsimp [b, lv]; rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num, log32]
    linarith [Real.log_two_lt_d9]
  have lo : 4 * x ^ 2 ≤ b ^ k := by
    apply (Real.log_le_log_iff (by positivity) (by dsimp [b]; positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have log4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [log4]
    change 2 * Real.log 2 + 2 * t ≤ (k : ℝ) * Real.log b
    nlinarith only [hkl, htl, ht, Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_left lbLog (show 0 ≤ (k : ℝ) by positivity)]
  have yupper : (y : ℝ) ≤ t ^ 8 := Nat.floor_le (by positivity)
  refine ⟨y, k, yupper, ?_, lo.trans hchoice⟩
  have size : (t ^ 8) ^ k ≤ x ^ ((7 : ℝ) / 3) := by
    rw [Real.rpow_def_of_pos xp]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    change (k : ℝ) * (8 * lv) ≤ t * (7 / 3)
    linarith
  have one : 1 ≤ x ^ ((7 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  push_cast
  have le' := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ y) yupper k
  linarith

/-- For every prime `l`, at most `x^(1/3)` primes `p < ⌈x⌉` with `p % l = 1` have
`leastNonresidue l p > (log x)^8`. -/
theorem exceptional_l {l : ℕ} (hl : l.Prime) :
    ∀ᶠ x : ℝ in atTop,
      (((Nat.primesBelow ⌈x⌉₊).filter (fun p => p % l = 1 ∧
        (Real.log x) ^ 8 < (leastNonresidue l p : ℝ))).card : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
  classical
  filter_upwards [smooth_numeric, eventually_ge_atTop (1 : ℝ)] with x hs hx
  obtain ⟨y, k, hy, hN, hB⟩ := hs
  let P := (Nat.primesBelow ⌈x⌉₊).filter (fun p => p % l = 1 ∧
      (Real.log x) ^ 8 < (leastNonresidue l p : ℝ))
  change (P.card : ℝ) ≤ _
  have props (p) (hp : p ∈ P) : p.Prime ∧ p % l = 1 ∧ (p : ℝ) ≤ x ∧ y < leastNonresidue l p := by
    obtain ⟨hpr, hmod, hlt⟩ := mem_filter.mp hp
    obtain ⟨hpx, prime⟩ := Nat.mem_primesBelow.mp hpr
    exact ⟨prime, hmod, (Nat.lt_ceil.mp hpx).le, by exact_mod_cast hy.trans_lt hlt⟩
  let N := y ^ k + 1
  have aux := moment_complex P (products y k) N (fun p m => chiL l p (m : ZMod p))
    (x ^ 2) (sq_nonneg x) (products_size y k)
    (fun p hp m hm => products_one_l hl (props p hp).1 (props p hp).2.1 (props p hp).2.2.2 hm)
    (fun p hp => by
      have h := sum_le_sum (s := range N) (g := fun _ => (1 : ℝ)) fun m _ =>
        show ‖chiL l p (m : ZMod p)‖ ^ 2 ≤ 1 by
          have h1 := chiL_norm_le_one hl (props p hp).1 (props p hp).2.1 (m : ZMod p)
          nlinarith [norm_nonneg (chiL l p (m : ZMod p))]
      simpa using h)
    (fun p hp q hq hne => by
      have prod := correlation_complex hl (props p hp).1 (props q hq).1
        (props p hp).2.1 (props q hq).2.1 hne N
      have hle : ((p * q : ℕ) : ℝ) ≤ x ^ 2 := by
        rw [Nat.cast_mul, sq]
        gcongr
        · exact (props p hp).2.2.1
        · exact (props q hq).2.2.1
      exact prod.trans hle)
  rw [card_products] at aux
  have xp : 0 < x := by linarith
  have er : x ^ ((7 : ℝ) / 3) = x ^ 2 * x ^ ((1 : ℝ) / 3) := by
    rw [show (7 : ℝ) / 3 = 2 + (1 : ℝ) / 3 by norm_num, Real.rpow_add xp, Real.rpow_two]
  rw [er] at hN
  by_contra! bad
  have pos := Real.rpow_pos_of_pos xp ((1 : ℝ) / 3)
  have pp : (0 : ℝ) < P.card := lt_trans pos bad
  have impossible := mul_pos (mul_pos (sq_pos_of_pos xp) pp) (sub_pos.mpr bad)
  dsimp [N] at aux
  nlinarith only [aux, mul_le_mul_of_nonneg_right hB (sq_nonneg (P.card : ℝ)),
    mul_le_mul_of_nonneg_left hN pp.le, impossible, mul_nonneg (sq_nonneg x) (sq_nonneg (P.card : ℝ))]

end Exceptional

section Reduction

/-- Elementary Chebyshev bound: eventually `Nat.nth Nat.Prime j ≤ j ^ 2`. -/
lemma nth_prime_le_sq_eventually : ∀ᶠ j : ℕ in atTop, Nat.nth Nat.Prime j ≤ j ^ 2 := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 16)
  have hev : ∀ᶠ j : ℕ in atTop, 100 ≤ j ∧
      ‖Real.log ((j : ℝ) ^ 2)‖ ≤ (1 / 16 : ℝ) * ‖((j : ℝ) ^ 2) ^ ((1 : ℝ) / 2)‖ := by
    refine (eventually_ge_atTop 100).and ?_
    have hsq : Tendsto (fun j : ℕ => (j : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact hsq.eventually hlog
  filter_upwards [hev] with j ⟨hj100n, hlj⟩
  have hj100 : (100 : ℝ) ≤ j := by exact_mod_cast hj100n
  have hj1 : (1 : ℝ) < (j : ℝ) ^ 2 := by nlinarith
  have hsqrt : ((j : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = (j : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  rw [hsqrt, Real.norm_of_nonneg (Real.log_nonneg hj1.le),
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ j)] at hlj
  have hpi := Chebyshev.pi_ge' hj1
  have hlog2 : Real.log ((j : ℝ) ^ 2 + 2) ≤ Real.log ((j : ℝ) ^ 2) + 1 := by
    calc Real.log ((j : ℝ) ^ 2 + 2)
        ≤ Real.log (2 * (j : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 2 + Real.log ((j : ℝ) ^ 2) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log ((j : ℝ) ^ 2) + 1 := by linarith [Real.log_two_lt_d9]
  have hnum : (j : ℝ) ^ 2 / 4 ≤ ((j : ℝ) ^ 2 - 1) * Real.log 2 - Real.log ((j : ℝ) ^ 2 + 2) := by
    have := mul_nonneg (show 0 ≤ (j : ℝ) ^ 2 - 1 by nlinarith)
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])
    nlinarith
  have hlog_pos : 0 < Real.log ((j : ℝ) ^ 2) := Real.log_pos hj1
  have hgt : (j : ℝ) < (Nat.primeCounting (j ^ 2) : ℝ) := by
    have hfl : ⌊(j : ℝ) ^ 2⌋₊ = j ^ 2 := by
      have : ((j ^ 2 : ℕ) : ℝ) = (j : ℝ) ^ 2 := by push_cast; rfl
      rw [← this, Nat.floor_natCast]
    rw [hfl] at hpi
    have h1 : (j : ℝ) < (j : ℝ) ^ 2 / 4 / Real.log ((j : ℝ) ^ 2) := by
      rw [lt_div_iff₀ hlog_pos]
      nlinarith
    have h2 : (j : ℝ) ^ 2 / 4 / Real.log ((j : ℝ) ^ 2) ≤ (Nat.primeCounting (j ^ 2) : ℝ) :=
      le_trans (div_le_div_of_nonneg_right hnum hlog_pos.le) hpi
    linarith
  have hcard : j < Nat.primeCounting (j ^ 2) := by exact_mod_cast hgt
  rw [Nat.primeCounting, Nat.primeCounting'] at hcard
  by_contra! hlt
  have hle : Nat.count Nat.Prime (j ^ 2 + 1) ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime j) :=
    Nat.count_monotone Nat.Prime (by omega)
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hle
  omega

/-- Sum the middle layers and keep the two exceptional pieces unweighted. -/
private theorem weights (T : Finset ℕ) (v : ℕ → ℕ) {K J : ℕ} (hK : 1 ≤ K)
    (hKJ : K ≤ J) (starts : ∀ p ∈ T, K ^ 2 ≤ v p) {w C L B : ℝ}
    (hw : 0 ≤ w) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (point : ∀ p ∈ T, (v p : ℝ) ≤ B)
    (count : ∀ j ∈ Icc K J, ((T.filter fun p => j ^ 2 ≤ v p).card : ℝ) * w ≤ C / (2 : ℝ) ^ j) :
    (∑ p ∈ T, (v p : ℝ)) * w ≤ 22 * C * ((K : ℝ) ^ 2 / (2 : ℝ) ^ K) +
      L * (C / (2 : ℝ) ^ J) + B * ((T.filter fun p => L < (v p : ℝ)).card : ℝ) * w := by
  classical
  let F (j : ℕ) : ℝ := (2 * (j : ℝ) ^ 2 + 8 * j + 12) / 2 ^ j
  have telescopes (j : ℕ) : ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j = F j - F (j + 1) := by
    simp only [F, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp; ring
  have sumF : ∑ j ∈ Ico K J, ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j = F K - F J := by
    clear count
    induction J, hKJ using Nat.le_induction with
    | base => simp
    | succ t ht ih => rw [sum_Ico_succ_top ht, ih, telescopes]; ring
  have FK : F K ≤ 22 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ K) := by
    have kR : 1 ≤ (K : ℝ) := by exact_mod_cast hK
    dsimp [F]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr kR) (show 0 ≤ (K : ℝ) by positivity),
      sq_nonneg ((K : ℝ) - 1)]
  let layer (j p : ℕ) : ℝ := if j ^ 2 ≤ v p then ((j : ℝ) + 1) ^ 2 else 0
  let mid (p : ℕ) : ℝ := if J ^ 2 ≤ v p then L else 0
  let far (p : ℕ) : ℝ := if L < (v p : ℝ) then B else 0
  have cost (p) (hp : p ∈ T) : (v p : ℝ) ≤ (∑ j ∈ Ico K J, layer j p) + mid p + far p := by
    have nonneg (j : ℕ) : 0 ≤ layer j p := by dsimp [layer]; split <;> positivity
    have hs := sum_nonneg (s := Ico K J) (fun j _ => nonneg j)
    have hm : 0 ≤ mid p := by dsimp [mid]; split <;> positivity
    have hf : 0 ≤ far p := by dsimp [far]; split <;> positivity
    by_cases big : L < (v p : ℝ)
    · rw [show far p = B from if_pos big]; linarith [point p hp]
    by_cases last : J ^ 2 ≤ v p
    · rw [show mid p = L from if_pos last]; linarith
    let j := Nat.sqrt (v p)
    have low : j ^ 2 ≤ v p := Nat.sqrt_le' _
    have high : v p < (j + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have jmin : K ≤ j := by
      by_contra! h
      have fromStart := starts p hp
      have := Nat.pow_le_pow_left (show j + 1 ≤ K by omega) 2
      omega
    have jmax : j < J := by
      by_contra! h; exact last ((Nat.pow_le_pow_left h 2).trans low)
    have hj : layer j p ≤ ∑ l ∈ Ico K J, layer l p :=
      single_le_sum (f := fun l => layer l p) (fun l _ => nonneg l) (mem_Ico.mpr ⟨jmin, jmax⟩)
    rw [show layer j p = ((j : ℝ) + 1) ^ 2 from if_pos low] at hj
    have vR : (v p : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by exact_mod_cast high.le
    linarith
  have indicator (pred : ℕ → Prop) [DecidablePred pred] (z : ℝ) :
      (∑ p ∈ T, if pred p then z else 0) = ((T.filter pred).card : ℝ) * z := by
    rw [← sum_filter]; simp
  have avg : (∑ p ∈ T, (v p : ℝ)) * w ≤
      (∑ j ∈ Ico K J, ((T.filter fun p => j ^ 2 ≤ v p).card : ℝ) * ((j : ℝ) + 1) ^ 2) * w +
      (((T.filter fun p => J ^ 2 ≤ v p).card : ℝ) * L) * w +
      (((T.filter fun p => L < (v p : ℝ)).card : ℝ) * B) * w := by
    have h := mul_le_mul_of_nonneg_right (sum_le_sum cost) hw
    simp only [sum_add_distrib, add_mul] at h
    rw [sum_comm (s := T) (t := Ico K J)] at h
    simpa only [layer, mid, far, indicator] using h
  have layers : (∑ j ∈ Ico K J,
      ((T.filter fun p => j ^ 2 ≤ v p).card : ℝ) * ((j : ℝ) + 1) ^ 2) * w
      ≤ 22 * C * ((K : ℝ) ^ 2 / (2 : ℝ) ^ K) := by
    rw [sum_mul]
    calc (∑ j ∈ Ico K J, ((T.filter fun p => j ^ 2 ≤ v p).card : ℝ) * ((j : ℝ) + 1) ^ 2 * w)
        ≤ ∑ j ∈ Ico K J, C * (((j : ℝ) + 1) ^ 2 / 2 ^ j) := sum_le_sum <| by
            intro j hj
            have h := count j (mem_Icc.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.le⟩)
            convert mul_le_mul_of_nonneg_right h (sq_nonneg ((j : ℝ) + 1)) using 1 <;> ring
      _ = C * (F K - F J) := by rw [← Finset.mul_sum, sumF]
      _ ≤ C * (22 * ((K : ℝ) ^ 2 / 2 ^ K)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        have : 0 ≤ F J := by dsimp [F]; positivity
        linarith
      _ = _ := by ring
  have middle := mul_le_mul_of_nonneg_left (count J (mem_Icc.mpr ⟨hKJ, le_rfl⟩)) hL
  linarith only [avg, layers, middle]

/-- Reduction of `OMA.R_Erdos980_erdos_980_R1.H2` for a prime `l` to `SievePatternBound l`. -/
theorem tail_of_sieve_pattern_bound {l : ℕ} (hl : l.Prime) (hsieve : SievePatternBound l) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
      (∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % l = 1 ∧
        Nat.nth Nat.Prime K ≤ leastNonresidue l p), (leastNonresidue l p : ℝ)) *
          (Real.log x / x) ≤ ε := by
  classical
  obtain ⟨C, hC, j₀, sieve⟩ := hsieve
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp nth_prime_le_sq_eventually
  have exceptional := exceptional_l hl
  intro ε hε
  have vanish : Tendsto (fun j : ℕ => 22 * C * ((j : ℝ) ^ 2 / (2 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : 1 < (2 : ℝ))).const_mul (22 * C)
  obtain ⟨K, hK₀, hK⟩ := ((eventually_ge_atTop (max (max j₀ J₁) 1)).and
    (vanish.eventually_lt_const (by linarith : 0 < ε / 3))).exists
  filter_upwards [eventually_ge_atTop (K ^ 2)] with k hk
  have high : ∀ᶠ x : ℝ in atTop,
      2 * Real.sqrt x * x ^ ((1 : ℝ) / 3) * (Real.log x / x) ≤ ε / 3 := by
    have little := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 6)).bound
      (by positivity : 0 < ε / 6)
    filter_upwards [little, eventually_gt_atTop (1 : ℝ)] with x hlx hx
    have xp : 0 < x := by linarith
    change ‖Real.log x‖ ≤ ε / 6 * ‖x ^ ((1 : ℝ) / 6)‖ at hlx
    rw [Real.norm_of_nonneg (Real.log_nonneg hx.le),
      Real.norm_of_nonneg (Real.rpow_nonneg xp.le _)] at hlx
    have mult : Real.sqrt x * x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6) = x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add xp, ← Real.rpow_add xp]
      norm_num
    rw [← mul_div_assoc, div_le_iff₀ xp]
    calc 2 * Real.sqrt x * x ^ ((1 : ℝ) / 3) * Real.log x
        ≤ 2 * Real.sqrt x * x ^ ((1 : ℝ) / 3) * (ε / 6 * x ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hlx (by positivity)
      _ = ε / 3 * x := by
        calc _ = ε / 3 * (Real.sqrt x * x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6)) := by ring
             _ = _ := by rw [mult]
  filter_upwards [sieve, exceptional, high, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max ((2 : ℝ) ^ K) (6 * C / ε + 1))]
    with x hs he hh hx hlog
  let L := Real.log x
  let w := L / x
  have xp : 0 < x := by linarith
  have lp : 0 < L := Real.log_pos hx
  have hw : 0 ≤ w := div_nonneg lp.le xp.le
  have lK : (2 : ℝ) ^ K ≤ L := (le_max_left ..).trans hlog
  have lC : 6 * C / ε + 1 ≤ L := (le_max_right ..).trans hlog
  have l1 : 1 ≤ L := (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ))).trans lK
  have Lten : L ≤ L ^ 10 := by
    simpa only [pow_one] using (pow_le_pow_right₀ l1 (by decide : 1 ≤ 10))
  obtain ⟨J, jlo, jhi⟩ := exists_nat_pow_near (l1.trans Lten) (by norm_num : 1 < (2 : ℝ))
  have KJ : K ≤ J := by
    by_contra! h
    have h' := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (show J + 1 ≤ K by omega)
    linarith only [h', lK, Lten, jhi]
  have mid : L ^ 8 * (C / (2 : ℝ) ^ J) ≤ ε / 3 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [pow_succ (2 : ℝ) J] at jhi
    have lc : 6 * C ≤ ε * L := by
      have := (div_le_iff₀ hε).mp (show 6 * C / ε ≤ L by linarith); linarith
    have lc' : 6 * C ≤ ε * L ^ 2 :=
      lc.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (L - 1)]) hε.le)
    have z := mul_le_mul_of_nonneg_right lc' (show 0 ≤ L ^ 8 by positivity)
    have z' := mul_le_mul_of_nonneg_left jhi.le hε.le
    nlinarith only [z, z']
  let T := (Nat.primesBelow ⌈x⌉₊).filter fun p => p % l = 1 ∧ Nat.nth Nat.Prime k ≤ leastNonresidue l p
  let v := leastNonresidue l
  have starts (p) (hp : p ∈ T) : K ^ 2 ≤ v p := by
    have monotone := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    exact hk.trans ((monotone.id_le k).trans (mem_filter.mp hp).2.2)
  have point (p) (hp : p ∈ T) : (v p : ℝ) ≤ 2 * Real.sqrt x := by
    have mem := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
    exact rootBound_l hl mem.2 (Nat.lt_ceil.mp mem.1).le
  have count (j) (hj : j ∈ Icc K J) :
      ((T.filter fun p => j ^ 2 ≤ v p).card : ℝ) * w ≤ C / (2 : ℝ) ^ j := by
    obtain ⟨hjk, hjJ⟩ := mem_Icc.mp hj
    have hj0 : j₀ ≤ j := le_trans (le_trans (le_max_left j₀ J₁) (le_max_left _ 1)) (hK₀.trans hjk)
    have hj1 : J₁ ≤ j := le_trans (le_trans (le_max_right j₀ J₁) (le_max_left _ 1)) (hK₀.trans hjk)
    have hpat := hs j hj0 ((pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hjJ).trans jlo)
    apply le_trans _ hpat
    apply mul_le_mul_of_nonneg_right _ hw
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨ht, hv⟩ := mem_filter.mp hp
    obtain ⟨hprime, hmod, _⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hprime, hmod, fun i hi => smaller_lth_power hl.ne_zero ?_⟩
    have lt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) hi
    exact lt.trans_le ((hJ₁ j hj1).trans hv)
  have exSize : ((T.filter fun p => L ^ 8 < (v p : ℝ)).card : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
    apply le_trans _ he
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨ht, hv⟩ := mem_filter.mp hp
    obtain ⟨hprime, hmod, _⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hprime, hmod, hv⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ 1) hK₀
  have est := weights T v hK1 KJ starts hw hC.le
    (show 0 ≤ L ^ 8 by positivity) (show 0 ≤ 2 * Real.sqrt x by positivity) point count
  have large : 2 * Real.sqrt x * ((T.filter fun p => L ^ 8 < (v p : ℝ)).card : ℝ) * w ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exSize (by positivity)) hw).trans hh
  change (∑ p ∈ T, (v p : ℝ)) * w ≤ ε
  linarith only [est, hK, mid, large]

end Reduction

end Erdos980H2

/-
# Multidimensional Large Sieve and Montgomery's Arithmetic Large Sieve

Completely elementary, integral-free proof of the `d`-dimensional large sieve for
`δ`-well-separated points in `(ℝ/ℤ)^d` using a product of 1D trapezoidal Fejér-type kernels,
followed by `d`-dimensional Farey separation and Montgomery's arithmetic large sieve on `ℤ^d`.
-/

namespace Erdos980LS

open Finset Complex
open scoped BigOperators

/-- Additive character `e(x) = exp(2πi x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_neg (x : ℝ) : e (-x) = star (e x) := by
  simp only [e, Complex.ofReal_neg, mul_neg]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  simp only [e, Complex.ofReal_intCast]
  have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp only [e]
  have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma e_int_mul (n : ℤ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  simp only [e, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [← Complex.exp_int_mul]
  congr 1; ring

lemma e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  simpa using e_int_mul (n : ℤ) x

/-- Distance to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

lemma dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

lemma dist1_le (x : ℝ) (k : ℤ) : dist1 x ≤ |x - k| := round_le x k


lemma dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  apply le_antisymm
  · calc dist1 (-x) ≤ |-x - (-round x : ℤ)| := dist1_le (-x) (-round x)
      _ = |-(x - round x)| := by push_cast; ring_nf
      _ = dist1 x := abs_neg _
  · calc dist1 x ≤ |x - (-round (-x) : ℤ)| := dist1_le x (-round (-x))
      _ = |-((-x) - round (-x))| := by push_cast; ring_nf
      _ = dist1 (-x) := abs_neg _


lemma dist1_add_int (x : ℝ) (k : ℤ) : dist1 (x + k) = dist1 x := by
  apply le_antisymm
  · calc dist1 (x + k) ≤ |x + k - (round x + k : ℤ)| := dist1_le (x + k) (round x + k)
      _ = dist1 x := by push_cast; simp [dist1, sub_eq_add_neg]
  · calc dist1 x ≤ |x - (round (x + k) - k : ℤ)| := dist1_le x (round (x + k) - k)
      _ = dist1 (x + k) := by push_cast; unfold dist1; congr 1; ring

lemma four_dist1_le_norm_e_sub_one (x : ℝ) : 4 * dist1 x ≤ ‖e x - 1‖ := by
  set y : ℝ := x - round x
  have hy_half : |y| ≤ 1 / 2 := abs_sub_round x
  have he : e x = e y := by
    have : x = y + round x := by dsimp [y]; ring
    rw [this, e_add_int]
  rw [he]
  have hfac : e y - 1 = e (y / 2) * (e (y / 2) - e (-(y / 2))) := by
    rw [mul_sub, ← e_add, ← e_add]
    have h1 : y / 2 + y / 2 = y := by ring
    have h2 : y / 2 + -(y / 2) = 0 := by ring
    rw [h1, h2, e_zero]
  have hsin : e (y / 2) - e (-(y / 2)) = 2 * Complex.I * Real.sin (Real.pi * y) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((y / 2 : ℝ) : ℂ) =
        ((Real.pi * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(y / 2) : ℝ) : ℂ) =
        -(((Real.pi * y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    simp only [e, h1, h2]
    rw [Complex.exp_neg, Complex.exp_mul_I]
    have hs : Complex.sin ((Real.pi * y : ℝ) : ℂ) = ((Real.sin (Real.pi * y) : ℝ) : ℂ) :=
      (Complex.ofReal_sin _).symm
    have hcs : (Complex.cos ((Real.pi * y : ℝ) : ℂ) + Complex.sin ((Real.pi * y : ℝ) : ℂ) * Complex.I) *
        (Complex.cos ((Real.pi * y : ℝ) : ℂ) - Complex.sin ((Real.pi * y : ℝ) : ℂ) * Complex.I) = 1 := by
      have : (Complex.cos ((Real.pi * y : ℝ) : ℂ)) ^ 2 + (Complex.sin ((Real.pi * y : ℝ) : ℂ)) ^ 2 = 1 :=
        Complex.cos_sq_add_sin_sq _
      linear_combination this - (Complex.sin ((Real.pi * y : ℝ) : ℂ)) ^ 2 * Complex.I_sq
    have hinv2 : (Complex.cos ((Real.pi * y : ℝ) : ℂ) + Complex.sin ((Real.pi * y : ℝ) : ℂ) * Complex.I)⁻¹ =
        Complex.cos ((Real.pi * y : ℝ) : ℂ) - Complex.sin ((Real.pi * y : ℝ) : ℂ) * Complex.I :=
      inv_eq_of_mul_eq_one_right hcs
    rw [hinv2, hs]; ring
  rw [hfac, norm_mul, norm_e, one_mul, hsin, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpy : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    have := mul_le_mul_of_nonneg_left hy_half hpi.le
    linarith
  have hsin_lb : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
    have h1 := Real.mul_le_sin (abs_nonneg (Real.pi * y)) hpy
    rw [abs_mul, abs_of_pos hpi] at h1
    have h2 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp [hpi.ne']
    rw [h2] at h1
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h1 ⊢
      exact h1.trans (le_abs_self _)
    · rw [abs_of_nonpos hy] at h1 ⊢
      have hneg : Real.sin (Real.pi * (-y)) = -Real.sin (Real.pi * y) := by
        rw [mul_neg, Real.sin_neg]
      rw [hneg] at h1
      exact h1.trans (neg_le_abs _)
  change 4 * |y| ≤ 2 * |Real.sin (Real.pi * y)|
  linarith

lemma norm_sum_e_Ico_le (a : ℤ) (L : ℕ) (x : ℝ) (hx : 0 < dist1 x) :
    ‖∑ k ∈ Ico a (a + L), e ((k : ℝ) * x)‖ ≤ 1 / (2 * dist1 x) := by
  have hshift : ∑ k ∈ Ico a (a + L), e ((k : ℝ) * x) =
      e ((a : ℝ) * x) * ∑ j ∈ range L, (e x) ^ j := by
    rw [mul_sum]
    refine Finset.sum_bij (fun k _ => (k - a).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_Ico] at hk; rw [mem_range]; omega
    · intro k1 hk1 k2 hk2 h
      rw [mem_Ico] at hk1 hk2; omega
    · intro j hj
      rw [mem_range] at hj
      exact ⟨a + j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [mem_Ico] at hk
      rw [← e_nat_mul, ← e_add]
      congr 1
      have hsub : ((k - a).toNat : ℝ) = (k : ℝ) - (a : ℝ) := by
        have : ((k - a).toNat : ℤ) = k - a := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hsub]; ring
  rw [hshift, norm_mul, norm_e, one_mul]
  have hne : e x ≠ 1 := by
    intro h1
    have h4 := four_dist1_le_norm_e_sub_one x
    rw [h1, sub_self, norm_zero] at h4
    linarith
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖(e x) ^ L - 1‖ ≤ 2 := by
    calc ‖(e x) ^ L - 1‖ ≤ ‖(e x) ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  have hden : 4 * dist1 x ≤ ‖e x - 1‖ := four_dist1_le_norm_e_sub_one x
  have hden_pos : 0 < 4 * dist1 x := by positivity
  calc ‖(e x) ^ L - 1‖ / ‖e x - 1‖
      ≤ 2 / (4 * dist1 x) := div_le_div₀ (by positivity) hnum hden_pos hden
    _ = 1 / (2 * dist1 x) := by field_simp [hx.ne']; ring

/-- 1D trapezoidal Fejér-type weight on `ℤ`, equal to `1` on `Ico M (M + N)` and supported on
`Ico (M - H) (M + N + H)`. -/
noncomputable def trapWeight (M : ℤ) (N H : ℕ) (n : ℤ) : ℝ :=
  (((range H).filter (fun h : ℕ => M ≤ n + (h : ℤ) ∧ n + (h : ℤ) < M + (N : ℤ) + (H : ℤ))).card : ℝ) /
    (H : ℝ)

lemma trapWeight_nonneg (M : ℤ) (N H : ℕ) (n : ℤ) : 0 ≤ trapWeight M N H n := by
  unfold trapWeight; positivity

lemma trapWeight_eq_one {M : ℤ} {N H : ℕ} (hH : 0 < H) {n : ℤ} (hn : n ∈ Ico M (M + N)) :
    trapWeight M N H n = 1 := by
  rw [mem_Ico] at hn
  unfold trapWeight
  have hfil : (range H).filter (fun h : ℕ => M ≤ n + (h : ℤ) ∧ n + (h : ℤ) < M + (N : ℤ) + (H : ℤ)) =
      range H := by
    rw [filter_eq_self]
    intro h hh
    rw [mem_range] at hh
    omega
  rw [hfil, card_range, div_self (Nat.cast_ne_zero.mpr hH.ne')]

lemma trapWeight_fourier (M : ℤ) (N H : ℕ) (_hH : 0 < H) (θ : ℝ) :
    ∑ n ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)), (trapWeight M N H n : ℂ) * e ((n : ℝ) * θ) =
      ((H : ℂ)⁻¹) * (∑ a ∈ Ico M (M + (N + H : ℕ)), e ((a : ℝ) * θ)) *
        (∑ h ∈ range H, e (-((h : ℝ) * θ))) := by
  have hcast : ∀ n : ℤ, (trapWeight M N H n : ℂ) =
      ((H : ℂ)⁻¹) * ∑ h ∈ range H,
        if M ≤ n + (h : ℤ) ∧ n + (h : ℤ) < M + (N : ℤ) + (H : ℤ) then (1 : ℂ) else 0 := by
    intro n
    simp only [trapWeight, div_eq_inv_mul, sum_boole]
    push_cast; rfl
  simp_rw [hcast, mul_assoc, ← mul_sum]
  congr 1
  simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp_rw [mul_sum]
  rw [sum_comm (s := Ico M (M + (N + H : ℕ)))]
  refine sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  rw [← sum_filter]
  refine Finset.sum_bij (fun n _ => n + (h : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_filter] at hn
    rw [mem_Ico]; push_cast; omega
  · intro n1 _ n2 _ he; omega
  · intro a ha
    rw [mem_Ico] at ha; push_cast at ha
    refine ⟨a - (h : ℤ), mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
  · intro n _
    rw [← e_add]
    congr 1; push_cast; ring

lemma norm_trapWeight_fourier_triv (M : ℤ) (N H : ℕ) (hH : 0 < H) (θ : ℝ) :
    ‖∑ n ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)), (trapWeight M N H n : ℂ) * e ((n : ℝ) * θ)‖ ≤
      (N : ℝ) + (H : ℝ) := by
  rw [trapWeight_fourier M N H hH θ, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ a ∈ Ico M (M + (N + H : ℕ)), e ((a : ℝ) * θ)‖ ≤ ((N + H : ℕ) : ℝ) := by
    calc ‖∑ a ∈ Ico M (M + (N + H : ℕ)), e ((a : ℝ) * θ)‖
        ≤ ∑ _a ∈ Ico M (M + (N + H : ℕ)), (1 : ℝ) :=
          (norm_sum_le _ _).trans (sum_le_sum fun a _ => by rw [norm_e])
      _ = ((N + H : ℕ) : ℝ) := by
          simp only [sum_const, nsmul_eq_mul, mul_one, Int.card_Ico, add_sub_cancel_left,
            Int.toNat_natCast]
  have h2 : ‖∑ h ∈ range H, e (-((h : ℝ) * θ))‖ ≤ (H : ℝ) := by
    calc ‖∑ h ∈ range H, e (-((h : ℝ) * θ))‖
        ≤ ∑ _h ∈ range H, (1 : ℝ) :=
          (norm_sum_le _ _).trans (sum_le_sum fun h _ => by rw [norm_e])
      _ = (H : ℝ) := by simp
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc (H : ℝ)⁻¹ * ‖∑ a ∈ Ico M (M + (N + H : ℕ)), e ((a : ℝ) * θ)‖ *
        ‖∑ h ∈ range H, e (-((h : ℝ) * θ))‖
      ≤ (H : ℝ)⁻¹ * ((N + H : ℕ) : ℝ) * (H : ℝ) := by gcongr
    _ = (N : ℝ) + (H : ℝ) := by push_cast; field_simp [hHpos.ne']

lemma norm_trapWeight_fourier_le (M : ℤ) (N H : ℕ) (hH : 0 < H) (θ : ℝ) (hθ : 0 < dist1 θ) :
    ‖∑ n ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)), (trapWeight M N H n : ℂ) * e ((n : ℝ) * θ)‖ ≤
      1 / (4 * (H : ℝ) * dist1 θ ^ 2) := by
  rw [trapWeight_fourier M N H hH θ, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 := norm_sum_e_Ico_le M (N + H) θ hθ
  have h2 : ‖∑ h ∈ range H, e (-((h : ℝ) * θ))‖ ≤ 1 / (2 * dist1 θ) := by
    have heq : ∑ h ∈ range H, e (-((h : ℝ) * θ)) = ∑ k ∈ Ico (0 : ℤ) (0 + H), e ((k : ℝ) * (-θ)) := by
      refine Finset.sum_bij (fun h _ => (h : ℤ)) ?_ ?_ ?_ ?_
      · intro h hh; rw [mem_range] at hh; rw [mem_Ico]; omega
      · intro h1 _ h2 _ he; exact_mod_cast he
      · intro k hk; rw [mem_Ico] at hk; exact ⟨k.toNat, mem_range.mpr (by omega), by omega⟩
      · intro h _; congr 1; push_cast; ring
    rw [heq]
    have := norm_sum_e_Ico_le 0 H (-θ) (by rwa [dist1_neg])
    rwa [dist1_neg] at this
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc (H : ℝ)⁻¹ * ‖∑ a ∈ Ico M (M + (N + H : ℕ)), e ((a : ℝ) * θ)‖ *
        ‖∑ h ∈ range H, e (-((h : ℝ) * θ))‖
      ≤ (H : ℝ)⁻¹ * (1 / (2 * dist1 θ)) * (1 / (2 * dist1 θ)) := by gcongr
    _ = 1 / (4 * (H : ℝ) * dist1 θ ^ 2) := by field_simp [hHpos.ne', hθ.ne']; ring

lemma sum_inv_sq_Icc_le (H : ℕ) : ∑ m ∈ Icc 1 H, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  induction H with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := by omega
      have htel : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ t ht iht =>
          rw [show Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) by ext m; simp only [mem_Icc, mem_insert]; omega]
          rw [sum_insert (by simp)]
          have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
          have hstep : 1 / ((t + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ) := by
            push_cast
            rw [div_sub_div _ _ ht0.ne' (by positivity)]
            have : (1 : ℝ) * (t + 1) - t * 1 = 1 := by ring
            rw [this]
            gcongr
            nlinarith
          linarith
      have := htel (k + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- Box of integer vectors in `ℤ^d`. -/
noncomputable def intBox (d : ℕ) (M : ℤ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Ico M (M + N))

/-- Dual `d`-dimensional large sieve inequality for `δ`-separated points in `(ℝ/ℤ)^d`. -/
theorem dual_large_sieve_nd {d : ℕ} {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (x : ι → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∃ i : Fin d, δ ≤ dist1 (x r i - x r' i))
    (M : ℤ) (N : ℕ) (b : ι → ℂ) :
    ∑ n ∈ intBox d M N, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 ≤
      (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖b r‖ ^ 2 := by
  let H : ℕ := ⌈1 / δ⌉₊
  have hH_ge : 1 / δ ≤ (H : ℝ) := Nat.le_ceil _
  have hH_pos : 0 < H := by
    have : (0 : ℝ) < H := lt_of_lt_of_le (by positivity) hH_ge
    exact_mod_cast this
  have hH_le : (H : ℝ) ≤ 2 / δ := by
    have hlt : (H : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / δ by positivity)
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
    have h2 : 2 / δ = 1 / δ + 1 / δ := by ring
    linarith
  let B : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)))
  let W : (Fin d → ℤ) → ℝ := fun n => ∏ i : Fin d, trapWeight M N H (n i)
  have hW_nn (n) : 0 ≤ W n := prod_nonneg fun i _ => trapWeight_nonneg M N H (n i)
  have hsub : intBox d M N ⊆ B := by
    intro n hn
    rw [intBox, Fintype.mem_piFinset] at hn
    rw [Fintype.mem_piFinset]
    intro i
    have hi := mem_Ico.mp (hn i)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hstep1 : ∑ n ∈ intBox d M N, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 ≤
      ∑ n ∈ B, W n * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 := by
    calc ∑ n ∈ intBox d M N, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2
        = ∑ n ∈ intBox d M N, W n * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 := by
          refine sum_congr rfl fun n hn => ?_
          rw [intBox, Fintype.mem_piFinset] at hn
          have hW1 : W n = 1 := prod_eq_one fun i _ => trapWeight_eq_one hH_pos (hn i)
          rw [hW1, one_mul]
      _ ≤ ∑ n ∈ B, W n * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => mul_nonneg (hW_nn n) (sq_nonneg _)
  let K1 (θ : ℝ) : ℂ :=
    ∑ k ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)), (trapWeight M N H k : ℂ) * e ((k : ℝ) * θ)
  let K (θ : Fin d → ℝ) : ℂ := ∏ i : Fin d, K1 (θ i)
  have hK_eq (θ : Fin d → ℝ) :
      ∑ n ∈ B, (W n : ℂ) * e (∑ i : Fin d, (n i : ℝ) * θ i) = K θ := by
    dsimp [K, K1, B, W]
    rw [← Finset.sum_prod_piFinset]
    refine sum_congr rfl fun n _ => ?_
    have heprod : e (∑ i : Fin d, (n i : ℝ) * θ i) = ∏ i : Fin d, e ((n i : ℝ) * θ i) := by
      simp only [e, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
    rw [heprod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  have hnorm_sq (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hexpan : ∑ n ∈ B, W n * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 =
      (∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * K (fun i => x r i - x r' i)).re := by
    have hinner : ∀ n ∈ B,
        (W n : ℂ) * ((∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)) *
          star (∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i))) =
        ∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * ((W n : ℂ) * e (∑ i : Fin d, (n i : ℝ) * (x r i - x r' i))) := by
      intro n _
      rw [star_sum, sum_mul]
      simp_rw [mul_sum]
      refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
      rw [star_mul', ← e_neg]
      have hmul : e (∑ i : Fin d, (n i : ℝ) * x r i) * e (-(∑ i : Fin d, (n i : ℝ) * x r' i)) =
          e (∑ i : Fin d, (n i : ℝ) * (x r i - x r' i)) := by
        rw [← e_add]
        congr 1
        rw [← sub_eq_add_neg, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => by ring
      calc (W n : ℂ) * (b r * e (∑ i : Fin d, (n i : ℝ) * x r i) *
            (star (b r') * e (-(∑ i : Fin d, (n i : ℝ) * x r' i))))
          = b r * star (b r') * ((W n : ℂ) * (e (∑ i : Fin d, (n i : ℝ) * x r i) *
            e (-(∑ i : Fin d, (n i : ℝ) * x r' i)))) := by ring
        _ = _ := by rw [hmul]
    calc ∑ n ∈ B, W n * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2
        = ∑ n ∈ B, ((W n : ℂ) * ((∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)) *
            star (∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)))).re := by
          refine sum_congr rfl fun n _ => ?_
          rw [Complex.re_ofReal_mul, ← hnorm_sq]
      _ = (∑ n ∈ B, (W n : ℂ) * ((∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)) *
            star (∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)))).re := (Complex.re_sum _ _).symm
      _ = (∑ n ∈ B, ∑ r ∈ R, ∑ r' ∈ R,
            b r * star (b r') * ((W n : ℂ) * e (∑ i : Fin d, (n i : ℝ) * (x r i - x r' i)))).re := by
          congr 1; exact sum_congr rfl hinner
      _ = (∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * K (fun i => x r i - x r' i)).re := by
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun r' _ => ?_
          rw [← mul_sum, hK_eq]
  -- Row-sum bound for `K`
  have hrow (r : ι) (hr : r ∈ R) :
      ∑ r' ∈ R, ‖K (fun i => x r i - x r' i)‖ ≤ (2 * (N : ℝ) + 6 / δ) ^ d := by
    let u : ι → Fin d → ℝ := fun r' i => (x r i - x r' i) - round (x r i - x r' i)
    let m : ι → Fin d → ℕ := fun r' i => ⌊|u r' i| / δ⌋₊
    let s : ι → Fin d → Bool := fun r' i => decide (0 ≤ u r' i)
    let Φ : ι → (Fin d → ℕ) × (Fin d → Bool) := fun r' => (m r', s r')
    have hinj : Set.InjOn Φ (R : Set ι) := by
      intro r1 hr1 r2 hr2 heq
      by_contra hne
      obtain ⟨i, hi⟩ := hsep r1 hr1 r2 hr2 hne
      have hm : m r1 i = m r2 i := congrFun (congrArg Prod.fst heq) i
      have hs : s r1 i = s r2 i := congrFun (congrArg Prod.snd heq) i
      have h1_lo : (m r1 i : ℝ) * δ ≤ |u r1 i| :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
      have h1_hi : |u r1 i| < ((m r1 i : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
      have h2_lo : (m r2 i : ℝ) * δ ≤ |u r2 i| :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
      have h2_hi : |u r2 i| < ((m r2 i : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
      rw [← hm] at h2_lo h2_hi
      have hdiff_lt : |u r1 i - u r2 i| < δ := by
        by_cases hpos : 0 ≤ u r1 i
        · have hpos2 : 0 ≤ u r2 i := by
            have : s r2 i = true := by rw [← hs]; simp [s, hpos]
            simpa [s] using this
          rw [abs_of_nonneg hpos] at h1_lo h1_hi
          rw [abs_of_nonneg hpos2] at h2_lo h2_hi
          rw [abs_lt]; constructor <;> linarith
        · have hneg1 : u r1 i < 0 := not_le.mp hpos
          have hneg2 : u r2 i < 0 := by
            have : s r2 i = false := by rw [← hs]; simp [s, hpos]
            exact not_le.mp (by simpa [s] using this)
          rw [abs_of_neg hneg1] at h1_lo h1_hi
          rw [abs_of_neg hneg2] at h2_lo h2_hi
          rw [abs_lt]; constructor <;> linarith
      have hdist_le : dist1 (x r1 i - x r2 i) ≤ |u r1 i - u r2 i| := by
        have hrel : x r1 i - x r2 i = (u r2 i - u r1 i) +
            ((round (x r i - x r2 i) - round (x r i - x r1 i) : ℤ) : ℝ) := by
          dsimp [u]; push_cast; ring
        rw [hrel, dist1_add_int]
        calc dist1 (u r2 i - u r1 i) ≤ |(u r2 i - u r1 i) - (0 : ℤ)| := dist1_le _ 0
          _ = |u r1 i - u r2 i| := by simp [abs_sub_comm]
      linarith
    let bf : ℕ → ℝ := fun k => if k = 0 then (N : ℝ) + (H : ℝ) else (H : ℝ) / (4 * (k : ℝ) ^ 2)
    have hbf_nn (k : ℕ) : 0 ≤ bf k := by dsimp [bf]; split_ifs <;> positivity
    have hK_le (r' : ι) : ‖K (fun i => x r i - x r' i)‖ ≤ ∏ i : Fin d, bf (m r' i) := by
      dsimp [K]
      rw [norm_prod]
      refine prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
      by_cases hm0 : m r' i = 0
      · simp only [bf, hm0, ↓reduceIte]
        exact norm_trapWeight_fourier_triv M N H hH_pos _
      · simp only [bf, hm0, ↓reduceIte]
        have hm_pos : (1 : ℝ) ≤ (m r' i : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
        have hdist_ge : (m r' i : ℝ) * δ ≤ dist1 (x r i - x r' i) := by
          have := (le_div_iff₀ hδ).mp (Nat.floor_le (show 0 ≤ |u r' i| / δ by positivity))
          simpa [dist1, u] using this
        have hdist_pos : 0 < dist1 (x r i - x r' i) := lt_of_lt_of_le (by positivity) hdist_ge
        have h1 := norm_trapWeight_fourier_le M N H hH_pos (x r i - x r' i) hdist_pos
        have hH_inv : (m r' i : ℝ) / (H : ℝ) ≤ dist1 (x r i - x r' i) := by
          have : (m r' i : ℝ) / (H : ℝ) ≤ (m r' i : ℝ) * δ := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hH_pos)]
            calc (m r' i : ℝ) = (m r' i : ℝ) * (δ * (1 / δ)) := by field_simp [hδ.ne']
              _ ≤ (m r' i : ℝ) * (δ * (H : ℝ)) := by gcongr
              _ = (m r' i : ℝ) * δ * (H : ℝ) := by ring
          exact this.trans hdist_ge
        calc ‖K1 (x r i - x r' i)‖
            ≤ 1 / (4 * (H : ℝ) * dist1 (x r i - x r' i) ^ 2) := h1
          _ ≤ 1 / (4 * (H : ℝ) * ((m r' i : ℝ) / (H : ℝ)) ^ 2) := by
              gcongr
          _ = (H : ℝ) / (4 * (m r' i : ℝ) ^ 2) := by
              have hHp : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH_pos.ne'
              have hmp : (m r' i : ℝ) ≠ 0 := by linarith
              field_simp [hHp, hmp]
    let Mset : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => range (H + 1))
    have hΦ_mem : ∀ r' ∈ R, Φ r' ∈ Mset ×ˢ (univ : Finset (Fin d → Bool)) := by
      intro r' _
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_, mem_univ _⟩
      have hle : |u r' i| / δ ≤ (H : ℝ) := by
        have hhalf : |u r' i| ≤ 1 / 2 := abs_sub_round _
        calc |u r' i| / δ ≤ (1 / 2) / δ := by gcongr
          _ ≤ 1 / δ := by gcongr; norm_num
          _ ≤ (H : ℝ) := hH_ge
      have hfl : m r' i ≤ H := Nat.floor_le_of_le hle
      dsimp [Φ]; omega
    calc ∑ r' ∈ R, ‖K (fun i => x r i - x r' i)‖
        ≤ ∑ r' ∈ R, ∏ i : Fin d, bf (m r' i) := sum_le_sum fun r' _ => hK_le r'
      _ = ∑ p ∈ R.image Φ, ∏ i : Fin d, bf (p.1 i) := by
          rw [sum_image hinj]
      _ ≤ ∑ p ∈ Mset ×ˢ (univ : Finset (Fin d → Bool)), ∏ i : Fin d, bf (p.1 i) :=
          sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hΦ_mem) fun p _ _ =>
            prod_nonneg fun i _ => hbf_nn _
      _ = (univ : Finset (Fin d → Bool)).card * ∑ f ∈ Mset, ∏ i : Fin d, bf (f i) := by
          rw [sum_product_right]
          simp [sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ d * (∑ k ∈ range (H + 1), bf k) ^ d := by
          rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
            Nat.cast_ofNat]
          congr 1
          dsimp [Mset]
          exact (Finset.sum_pow' (range (H + 1)) bf d).symm
      _ = (2 * ∑ k ∈ range (H + 1), bf k) ^ d := (mul_pow _ _ _).symm
      _ ≤ (2 * (N : ℝ) + 6 / δ) ^ d := by
          apply pow_le_pow_left₀ (by positivity)
          have hsum_bf : ∑ k ∈ range (H + 1), bf k ≤ (N : ℝ) + 3 / δ := by
            have hsplit : range (H + 1) = insert 0 (Icc 1 H) := by
              ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
            rw [hsplit, sum_insert (by simp)]
            have h0 : bf 0 = (N : ℝ) + (H : ℝ) := by simp [bf]
            have hrest : ∑ k ∈ Icc 1 H, bf k = ((H : ℝ) / 4) * ∑ k ∈ Icc 1 H, (1 : ℝ) / (k : ℝ) ^ 2 := by
              rw [mul_sum]
              refine sum_congr rfl fun k hk => ?_
              have hk0 : k ≠ 0 := by rw [mem_Icc] at hk; omega
              simp only [bf, hk0, ↓reduceIte]; ring
            rw [h0, hrest]
            have h2 := sum_inv_sq_Icc_le H
            have hHnn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
            have h3 : (3 : ℝ) / δ = 3 / 2 * (2 / δ) := by ring
            nlinarith [hH_le, h2, hHnn, h3]
          have h6 : 2 * ((N : ℝ) + 3 / δ) = 2 * (N : ℝ) + 6 / δ := by ring
          linarith
  -- Schur test
  have hschur : (∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * K (fun i => x r i - x r' i)).re ≤
      (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖b r‖ ^ 2 := by
    calc (∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * K (fun i => x r i - x r' i)).re
        ≤ ‖∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * K (fun i => x r i - x r' i)‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ r ∈ R, ∑ r' ∈ R, ‖b r‖ * ‖b r'‖ * ‖K (fun i => x r i - x r' i)‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => (norm_sum_le _ _).trans
            (sum_le_sum fun r' _ => ?_))
          rw [norm_mul, norm_mul, norm_star]
      _ ≤ ∑ r ∈ R, ∑ r' ∈ R, ((‖b r‖ ^ 2 + ‖b r'‖ ^ 2) / 2) * ‖K (fun i => x r i - x r' i)‖ := by
          refine sum_le_sum fun r _ => sum_le_sum fun r' _ => ?_
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          nlinarith [sq_nonneg (‖b r‖ - ‖b r'‖)]
      _ = (1 / 2 : ℝ) * (∑ r ∈ R, ‖b r‖ ^ 2 * ∑ r' ∈ R, ‖K (fun i => x r i - x r' i)‖) +
          (1 / 2 : ℝ) * (∑ r' ∈ R, ‖b r'‖ ^ 2 * ∑ r ∈ R, ‖K (fun i => x r i - x r' i)‖) := by
          have hsplit : ∀ r r', ((‖b r‖ ^ 2 + ‖b r'‖ ^ 2) / 2) * ‖K (fun i => x r i - x r' i)‖ =
              (1 / 2 : ℝ) * (‖b r‖ ^ 2 * ‖K (fun i => x r i - x r' i)‖) +
              (1 / 2 : ℝ) * (‖b r'‖ ^ 2 * ‖K (fun i => x r i - x r' i)‖) := fun r r' => by ring
          simp_rw [hsplit, sum_add_distrib, ← mul_sum]
          congr 1
          rw [sum_comm]
          congr 1; refine sum_congr rfl fun r' _ => by rw [← mul_sum]
      _ ≤ (1 / 2 : ℝ) * (∑ r ∈ R, ‖b r‖ ^ 2 * (2 * (N : ℝ) + 6 / δ) ^ d) +
          (1 / 2 : ℝ) * (∑ r' ∈ R, ‖b r'‖ ^ 2 * (2 * (N : ℝ) + 6 / δ) ^ d) := by
          gcongr with r hr r' hr'
          · exact hrow r hr
          · have hsym : ∀ r ∈ R, ‖K (fun i => x r i - x r' i)‖ = ‖K (fun i => x r' i - x r i)‖ := by
              intro r _
              dsimp [K, K1]
              rw [norm_prod, norm_prod]
              refine prod_congr rfl fun i _ => ?_
              have hconj : star (∑ k ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)),
                  (trapWeight M N H k : ℂ) * e ((k : ℝ) * (x r i - x r' i))) =
                  ∑ k ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)),
                  (trapWeight M N H k : ℂ) * e ((k : ℝ) * (x r' i - x r i)) := by
                rw [star_sum]
                refine sum_congr rfl fun k _ => ?_
                rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← e_neg]
                congr 2; ring
              rw [← hconj, norm_star]
            rw [sum_congr rfl hsym]
            exact hrow r' hr'
      _ = (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖b r‖ ^ 2 := by
          rw [← sum_mul]; ring
  linarith [hstep1, hexpan, hschur]

/-- Primal `d`-dimensional large sieve inequality via duality. -/
theorem large_sieve_points_nd {d : ℕ} {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (x : ι → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∃ i : Fin d, δ ≤ dist1 (x r i - x r' i))
    (M : ℤ) (N : ℕ) (F : Finset (Fin d → ℤ)) (hF : F ⊆ intBox d M N) (c : (Fin d → ℤ) → ℂ) :
    ∑ r ∈ R, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 ≤
      (2 * (N : ℝ) + 6 / δ) ^ d * ∑ n ∈ F, ‖c n‖ ^ 2 := by
  let S : ι → ℂ := fun r => ∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * x r i)
  let b : ι → ℂ := fun r => star (S r)
  have hLHS : ∑ r ∈ R, ‖S r‖ ^ 2 =
      (∑ n ∈ F, c n * ∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)).re := by
    have heq : ∑ r ∈ R, S r * b r =
        ∑ n ∈ F, c n * ∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i) := by
      simp_rw [S, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun r _ => by ring
    rw [← heq, Complex.re_sum]
    refine sum_congr rfl fun r _ => ?_
    dsimp [b]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hCS : (∑ r ∈ R, ‖S r‖ ^ 2) ^ 2 ≤
      (∑ n ∈ F, ‖c n‖ ^ 2) * (∑ n ∈ F, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2) := by
    have h1 : ∑ r ∈ R, ‖S r‖ ^ 2 ≤
        ∑ n ∈ F, ‖c n‖ * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ := by
      rw [hLHS]
      calc (∑ n ∈ F, c n * ∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)).re
          ≤ ‖∑ n ∈ F, c n * ∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ :=
            Complex.re_le_norm _
        _ ≤ ∑ n ∈ F, ‖c n * ∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ F, ‖c n‖ * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ := by
            refine sum_congr rfl fun n _ => norm_mul _ _
    have hnn : 0 ≤ ∑ r ∈ R, ‖S r‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ r ∈ R, ‖S r‖ ^ 2) ^ 2
        ≤ (∑ n ∈ F, ‖c n‖ * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖) ^ 2 :=
          pow_le_pow_left₀ hnn h1 2
      _ ≤ (∑ n ∈ F, ‖c n‖ ^ 2) *
          (∑ n ∈ F, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2) :=
          sum_mul_sq_le_sq_mul_sq F _ _
  have hdual : ∑ n ∈ F, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 ≤
      (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖S r‖ ^ 2 := by
    calc ∑ n ∈ F, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2
        ≤ ∑ n ∈ intBox d M N, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => sq_nonneg _
      _ ≤ (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖b r‖ ^ 2 :=
          dual_large_sieve_nd R x δ hδ hδ1 hsep M N b
      _ = (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖S r‖ ^ 2 := by
          congr 1; refine sum_congr rfl fun r _ => by simp [b]
  by_cases hZ : ∑ r ∈ R, ‖S r‖ ^ 2 = 0
  · rw [hZ]; positivity
  · have hZpos : 0 < ∑ r ∈ R, ‖S r‖ ^ 2 :=
      lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hZ)
    have hprod : (∑ r ∈ R, ‖S r‖ ^ 2) ^ 2 ≤
        ((2 * (N : ℝ) + 6 / δ) ^ d * ∑ n ∈ F, ‖c n‖ ^ 2) * (∑ r ∈ R, ‖S r‖ ^ 2) := by
      calc (∑ r ∈ R, ‖S r‖ ^ 2) ^ 2
          ≤ (∑ n ∈ F, ‖c n‖ ^ 2) * ((2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖S r‖ ^ 2) :=
            hCS.trans (mul_le_mul_of_nonneg_left hdual (sum_nonneg fun _ _ => sq_nonneg _))
        _ = ((2 * (N : ℝ) + 6 / δ) ^ d * ∑ n ∈ F, ‖c n‖ ^ 2) * (∑ r ∈ R, ‖S r‖ ^ 2) := by ring
    nlinarith

/-- Primitive `d`-dimensional residue vectors mod `q`: `a ∈ [0, q)^d` with `gcd(q, a_0, ..., a_{d-1}) = 1`. -/
def Und (d q : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => range q)).filter (fun a => q.Coprime (univ.gcd a))

lemma farey_sep_nd {d Q q q' : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (hq' : 1 ≤ q') (hq'Q : q' ≤ Q)
    {a a' : Fin d → ℕ} (ha : a ∈ Und d q) (ha' : a' ∈ Und d q')
    (hne : (q, a) ≠ (q', a')) :
    ∃ i : Fin d, 1 / (Q : ℝ) ^ 2 ≤ dist1 ((a i : ℝ) / q - (a' i : ℝ) / q') := by
  have ha_lt : ∀ i, a i < q := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp ha).1 i)
  have ha'_lt : ∀ i, a' i < q' := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp ha').1 i)
  have hcop : q.Coprime (univ.gcd a) := (mem_filter.mp ha).2
  have hcop' : q'.Coprime (univ.gcd a') := (mem_filter.mp ha').2
  by_contra! hall
  have heq_rat : ∀ i : Fin d, a i * q' = a' i * q := by
    intro i
    by_contra hne_i
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hq'_pos : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
    have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    have hlt1 : |(a i : ℝ) / q - (a' i : ℝ) / q'| < 1 := by
      have h1 : (0 : ℝ) ≤ (a i : ℝ) / q := by positivity
      have h2 : (a i : ℝ) / q < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast ha_lt i)
      have h3 : (0 : ℝ) ≤ (a' i : ℝ) / q' := by positivity
      have h4 : (a' i : ℝ) / q' < 1 := (div_lt_one hq'_pos).mpr (by exact_mod_cast ha'_lt i)
      rw [abs_lt]; constructor <;> linarith
    have hdist_ge : 1 / ((q : ℝ) * q') ≤ dist1 ((a i : ℝ) / q - (a' i : ℝ) / q') := by
      set k : ℤ := round ((a i : ℝ) / q - (a' i : ℝ) / q')
      change 1 / ((q : ℝ) * q') ≤ |(a i : ℝ) / q - (a' i : ℝ) / q' - (k : ℝ)|
      have hnum_ne : ((a i : ℤ) * q' - (a' i : ℤ) * q - k * (q : ℤ) * q') ≠ 0 := by
        intro h0
        have hdiff_int : (a i : ℝ) / q - (a' i : ℝ) / q' = (k : ℝ) := by
          have h0R : (a i : ℝ) * q' - (a' i : ℝ) * q - (k : ℝ) * q * q' = 0 := by exact_mod_cast h0
          field_simp [hq_pos.ne', hq'_pos.ne']
          linarith
        rw [hdiff_int] at hlt1
        have hk0 : k = 0 := by
          have : |(k : ℝ)| < 1 := hlt1
          have : -(1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp this
          have : -(1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
          omega
        rw [hk0, zero_mul, zero_mul, sub_zero, sub_eq_zero] at h0
        exact hne_i (by exact_mod_cast h0)
      have hnum_ge : (1 : ℝ) ≤ |((a i : ℤ) * q' - (a' i : ℤ) * q - k * (q : ℤ) * q' : ℤ)| := by
        exact_mod_cast Int.one_le_abs hnum_ne
      have heq_f : |(a i : ℝ) / q - (a' i : ℝ) / q' - (k : ℝ)| =
          |((a i : ℤ) * q' - (a' i : ℤ) * q - k * (q : ℤ) * q' : ℤ)| / ((q : ℝ) * q') := by
        rw [Int.cast_abs, ← abs_of_pos (mul_pos hq_pos hq'_pos), ← abs_div]
        congr 1; push_cast; field_simp [hq_pos.ne', hq'_pos.ne']
      rw [heq_f]
      exact div_le_div_of_nonneg_right hnum_ge (by positivity)
    have hQ2 : 1 / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * q') := by
      rw [sq]
      gcongr
    linarith [hall i]
  have hdvd1 : q ∣ q' := by
    have hd : q ∣ univ.gcd (fun i => a i * q') :=
      Finset.dvd_gcd fun i _ => ⟨a' i, by rw [heq_rat i, mul_comm]⟩
    have hmul : univ.gcd (fun i => a i * q') = univ.gcd a * q' := by
      rw [Finset.gcd_mul_right]; simp
    rw [hmul] at hd
    exact hcop.dvd_of_dvd_mul_left hd
  have hdvd2 : q' ∣ q := by
    have hd : q' ∣ univ.gcd (fun i => a' i * q) :=
      Finset.dvd_gcd fun i _ => ⟨a i, by rw [← heq_rat i, mul_comm]⟩
    have hmul : univ.gcd (fun i => a' i * q) = univ.gcd a' * q := by
      rw [Finset.gcd_mul_right]; simp
    rw [hmul] at hd
    exact hcop'.dvd_of_dvd_mul_left hd
  have hqq' : q = q' := Nat.dvd_antisymm hdvd1 hdvd2
  have haa' : a = a' := by
    ext i
    have hi := heq_rat i
    rw [hqq'] at hi
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q') hi
  exact hne (Prod.ext hqq' haa')

/-- `d`-dimensional Farey large sieve inequality. -/
theorem large_sieve_farey_nd {d : ℕ} (Q : ℕ) (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ)
    (F : Finset (Fin d → ℤ)) (hF : F ⊆ intBox d M N) (c : (Fin d → ℤ) → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ a ∈ Und d q,
        ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 ≤
      (2 * (N : ℝ) + 6 * (Q : ℝ) ^ 2) ^ d * ∑ n ∈ F, ‖c n‖ ^ 2 := by
  let R : Finset (ℕ × (Fin d → ℕ)) := (Icc 1 Q).sigma (fun q => Und d q)
    |>.map ⟨fun p => (p.1, p.2), fun p1 p2 h => by
      cases p1; cases p2; simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hδ : 0 < 1 / (Q : ℝ) ^ 2 := by positivity
  have hδ1 : 1 / (Q : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  have hsep : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' →
      ∃ i : Fin d, 1 / (Q : ℝ) ^ 2 ≤ dist1 ((r.2 i : ℝ) / r.1 - (r'.2 i : ℝ) / r'.1) := by
    intro r hr r' hr' hne
    obtain ⟨⟨q, a⟩, hqa, rfl⟩ := mem_map.mp hr
    obtain ⟨⟨q', a'⟩, hqa', rfl⟩ := mem_map.mp hr'
    rw [mem_sigma, mem_Icc] at hqa hqa'
    exact farey_sep_nd hqa.1.1 hqa.1.2 hqa'.1.1 hqa'.1.2 hqa.2 hqa'.2 hne
  have hls := large_sieve_points_nd R (fun r i => (r.2 i : ℝ) / r.1) (1 / (Q : ℝ) ^ 2) hδ hδ1
    hsep M N F hF c
  have hsum_eq : ∑ r ∈ R, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((r.2 i : ℝ) / r.1))‖ ^ 2 =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ Und d q,
        ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 := by
    dsimp [R]
    rw [sum_map, sum_sigma]
    rfl
  rw [hsum_eq] at hls
  have h6 : 6 / (1 / (Q : ℝ) ^ 2) = 6 * (Q : ℝ) ^ 2 := by field_simp [hQ_pos.ne']
  rwa [h6] at hls

section MontgomeryND

lemma sum_e_orth_1d (p : ℕ) (b b' : ℕ) (hb : b < p) (hb' : b' < p) :
    ∑ a ∈ range p, e (((b : ℝ) - b') * a / p) = if b = b' then (p : ℂ) else 0 := by
  by_cases hbb' : b = b'
  · subst hbb'
    simp [e_zero]
  · simp only [hbb', ↓reduceIte]
    have hp : 0 < p := by omega
    have hmul : ∀ a : ℕ, e (((b : ℝ) - b') * a / p) = (e (((b : ℝ) - b') / p)) ^ a := fun a => by
      rw [← e_nat_mul]; congr 1; ring
    simp_rw [hmul]
    have hne : e (((b : ℝ) - b') / p) ≠ 1 := by
      intro h1
      have h4 := four_dist1_le_norm_e_sub_one (((b : ℝ) - b') / p)
      rw [h1, sub_self, norm_zero] at h4
      have h0 : dist1 (((b : ℝ) - b') / p) = 0 := le_antisymm (by linarith) (dist1_nonneg _)
      have hlt : |((b : ℝ) - b') / p| < 1 := by
        have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
        have hbR : (b : ℝ) < p := by exact_mod_cast hb
        have hb'R : (b' : ℝ) < p := by exact_mod_cast hb'
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        have hb'0 : (0 : ℝ) ≤ b' := Nat.cast_nonneg b'
        rw [abs_div, abs_of_pos hpR, div_lt_one hpR, abs_lt]
        constructor <;> linarith
      have hdist_eq : ((b : ℝ) - b') / p = (round (((b : ℝ) - b') / p) : ℤ) := by
        have := abs_eq_zero.mp h0; linarith
      rw [hdist_eq] at hlt
      have hk0 : round (((b : ℝ) - b') / p) = 0 := by
        have : -(1 : ℝ) < (round (((b : ℝ) - b') / p) : ℤ) ∧
            ((round (((b : ℝ) - b') / p) : ℤ) : ℝ) < 1 := abs_lt.mp hlt
        have : -(1 : ℤ) < round (((b : ℝ) - b') / p) ∧ round (((b : ℝ) - b') / p) < 1 :=
          ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        omega
      rw [hk0, Int.cast_zero, div_eq_zero_iff] at hdist_eq
      rcases hdist_eq with hsub | hp0
      · exact hbb' (by exact_mod_cast sub_eq_zero.mp hsub)
      · exact hp.ne' (by exact_mod_cast hp0)
    rw [geom_sum_eq hne]
    have hp1 : (e (((b : ℝ) - b') / p)) ^ p = 1 := by
      rw [← e_nat_mul]
      have : (p : ℝ) * (((b : ℝ) - b') / p) = ((b : ℤ) - (b' : ℤ) : ℤ) := by
        have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        push_cast; field_simp [hpR]
      rw [this, e_int]
    rw [hp1, sub_self, zero_div]

lemma parseval_mod_nd {d : ℕ} (p : ℕ) (_hp : 0 < p) (Z : (Fin d → ℕ) → ℂ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin d => range p),
      ‖∑ h ∈ Fintype.piFinset (fun _ : Fin d => range p),
          Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))‖ ^ 2 =
      (p : ℝ) ^ d * ∑ h ∈ Fintype.piFinset (fun _ : Fin d => range p), ‖Z h‖ ^ 2 := by
  let P := Fintype.piFinset (fun _ : Fin d => range p)
  have hnorm_sq (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hC : ∑ a ∈ P,
      (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))) *
      star (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))) =
      ((p : ℂ) ^ d) * ∑ h ∈ P, Z h * star (Z h) := by
    calc ∑ a ∈ P,
          (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))) *
          star (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)))
        = ∑ a ∈ P, ∑ h ∈ P, ∑ h' ∈ P,
            Z h * star (Z h') * e (∑ i : Fin d, ((h i : ℝ) - h' i) * (a i : ℝ) / p) := by
          refine sum_congr rfl fun a _ => ?_
          rw [star_sum, sum_mul]
          refine sum_congr rfl fun h _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun h' _ => ?_
          rw [star_mul', ← e_neg]
          have he : e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)) *
              e (-(∑ i : Fin d, (h' i : ℝ) * ((a i : ℝ) / p))) =
              e (∑ i : Fin d, ((h i : ℝ) - h' i) * (a i : ℝ) / p) := by
            rw [← e_add]; congr 1
            rw [← sub_eq_add_neg, ← sum_sub_distrib]
            refine sum_congr rfl fun i _ => by ring
          calc Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)) *
                (star (Z h') * e (-(∑ i : Fin d, (h' i : ℝ) * ((a i : ℝ) / p))))
              = Z h * star (Z h') * (e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)) *
                e (-(∑ i : Fin d, (h' i : ℝ) * ((a i : ℝ) / p)))) := by ring
            _ = _ := by rw [he]
      _ = ∑ h ∈ P, ∑ h' ∈ P, Z h * star (Z h') *
            ∑ a ∈ P, e (∑ i : Fin d, ((h i : ℝ) - h' i) * (a i : ℝ) / p) := by
          rw [sum_comm]
          refine sum_congr rfl fun h _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun h' _ => by rw [← mul_sum]
      _ = ∑ h ∈ P, ∑ h' ∈ P, Z h * star (Z h') *
            (if h = h' then (p : ℂ) ^ d else 0) := by
          refine sum_congr rfl fun h hh => sum_congr rfl fun h' hh' => ?_
          congr 1
          have hprod : ∑ a ∈ P, e (∑ i : Fin d, ((h i : ℝ) - h' i) * (a i : ℝ) / p) =
              ∏ i : Fin d, ∑ a ∈ range p, e (((h i : ℝ) - h' i) * (a : ℝ) / p) := by
            dsimp [P]
            rw [← Finset.sum_prod_piFinset]
            refine sum_congr rfl fun a _ => ?_
            simp only [e, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
          rw [hprod]
          have horth : ∀ i : Fin d,
              ∑ a ∈ range p, e (((h i : ℝ) - h' i) * (a : ℝ) / p) =
              if h i = h' i then (p : ℂ) else 0 := fun i =>
            sum_e_orth_1d p (h i) (h' i) (mem_range.mp (Fintype.mem_piFinset.mp hh i))
              (mem_range.mp (Fintype.mem_piFinset.mp hh' i))
          simp_rw [horth]
          by_cases hhh' : h = h'
          · subst hhh'; simp
          · rw [if_neg hhh']
            obtain ⟨i, hi⟩ : ∃ i, h i ≠ h' i := by
              by_contra! hall; exact hhh' (funext hall)
            exact prod_eq_zero (mem_univ i) (if_neg hi)
      _ = ((p : ℂ) ^ d) * ∑ h ∈ P, Z h * star (Z h) := by
          rw [mul_sum]
          refine sum_congr rfl fun h hh => ?_
          rw [sum_eq_single h]
          · simp [mul_comm]
          · intro h' _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hh hnot
  calc ∑ a ∈ P, ‖∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))‖ ^ 2
      = (∑ a ∈ P, (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))) *
          star (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)))).re := by
        rw [Complex.re_sum]
        exact sum_congr rfl fun a _ => hnorm_sq _
    _ = (((p : ℂ) ^ d) * ∑ h ∈ P, Z h * star (Z h)).re := by rw [hC]
    _ = (p : ℝ) ^ d * ∑ h ∈ P, ‖Z h‖ ^ 2 := by
        have hpR : ((p : ℂ) ^ d) = (((p : ℝ) ^ d : ℝ) : ℂ) := by push_cast; rfl
        rw [hpR, Complex.re_ofReal_mul, Complex.re_sum]
        congr 1; exact sum_congr rfl fun h _ => (hnorm_sq _).symm

/-- Residue vector of `n : Fin d → ℤ` mod `p`. -/
def vecMod {d : ℕ} (p : ℕ) (n : Fin d → ℤ) : Fin d → ℕ :=
  fun i => (n i).natMod p

lemma vecMod_mem {d p : ℕ} (hp : 0 < p) (n : Fin d → ℤ) :
    vecMod p n ∈ Fintype.piFinset (fun _ : Fin d => range p) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  dsimp [vecMod]
  have h1 : (n i).natMod p = (n i % (p : ℤ)).toNat := rfl
  rw [h1]
  have hlt := Int.emod_lt_of_pos (n i) (by exact_mod_cast hp : (0 : ℤ) < p)
  have hnn := Int.emod_nonneg (n i) (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0)
  omega

lemma e_vecMod {d p : ℕ} (hp : 0 < p) (n : Fin d → ℤ) (a : Fin d → ℕ) :
    e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p)) =
      e (∑ i : Fin d, ((vecMod p n i : ℕ) : ℝ) * ((a i : ℝ) / p)) := by
  have hterm : ∀ i : Fin d,
      e ((n i : ℝ) * ((a i : ℝ) / p)) = e (((vecMod p n i : ℕ) : ℝ) * ((a i : ℝ) / p)) := by
    intro i
    have hdiv : n i = (n i % (p : ℤ)) + (p : ℤ) * (n i / (p : ℤ)) := (Int.emod_add_mul_ediv _ _).symm
    have hnn : 0 ≤ n i % (p : ℤ) := Int.emod_nonneg (n i) (by exact_mod_cast hp.ne')
    have hmod : ((vecMod p n i : ℕ) : ℤ) = n i % (p : ℤ) := Int.toNat_of_nonneg hnn
    have hdiff : (n i : ℝ) * ((a i : ℝ) / p) =
        ((vecMod p n i : ℕ) : ℝ) * ((a i : ℝ) / p) + (((n i / (p : ℤ)) * (a i : ℤ) : ℤ) : ℝ) := by
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hnR : (n i : ℝ) = ((vecMod p n i : ℕ) : ℝ) + (p : ℝ) * ((n i / (p : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (hmod.symm ▸ hdiv)
      rw [hnR]; push_cast; field_simp [hpR]
    rw [hdiff, e_add_int]
  have hprod : ∀ f : Fin d → ℝ, e (∑ i : Fin d, f i) = ∏ i : Fin d, e (f i) := fun f => by
    simp only [e, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
  rw [hprod, hprod]
  exact prod_congr rfl fun i _ => hterm i

/-- Nonnegative local density factor `ω(p) / (p^d - ω(p))`. -/
noncomputable def hfacND (d : ℕ) (Ω : ℕ → Finset (Fin d → ℕ)) (p : ℕ) : ℝ :=
  ((Ω p).card : ℝ) / ((p : ℝ) ^ d - ((Ω p).card : ℝ))

lemma hfacND_nonneg {d : ℕ} (Ω : ℕ → Finset (Fin d → ℕ)) (p : ℕ)
    (hΩ : Ω p ⊆ Fintype.piFinset (fun _ : Fin d => range p)) :
    0 ≤ hfacND d Ω p := by
  have hcard : (Ω p).card ≤ p ^ d := by
    calc (Ω p).card ≤ (Fintype.piFinset (fun _ : Fin d => range p)).card := card_le_card hΩ
      _ = p ^ d := by simp [Fintype.card_piFinset]
  have hle : ((Ω p).card : ℝ) ≤ (p : ℝ) ^ d := by exact_mod_cast hcard
  unfold hfacND
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hle)

lemma montgomery_prime_nd {d : ℕ} (p : ℕ) (hp : p.Prime)
    (Ω : Finset (Fin d → ℕ)) (hΩ : Ω ⊆ Fintype.piFinset (fun _ : Fin d => range p))
    (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hvan : ∀ n ∈ F, vecMod p n ∈ Ω → c n = 0) :
    ((Ω.card : ℝ) / ((p : ℝ) ^ d - (Ω.card : ℝ))) * ‖∑ n ∈ F, c n‖ ^ 2 ≤
      ∑ a ∈ Und d p, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p))‖ ^ 2 := by
  let P := Fintype.piFinset (fun _ : Fin d => range p)
  have hcard_P : P.card = p ^ d := by dsimp [P]; rw [Fintype.card_piFinset]; simp
  have hΩ_le : Ω.card ≤ p ^ d := by rw [← hcard_P]; exact card_le_card hΩ
  let Z : (Fin d → ℕ) → ℂ := fun h => ∑ n ∈ F.filter (fun n => vecMod p n = h), c n
  have hZ_sum : ∑ h ∈ P, Z h = ∑ n ∈ F, c n := by
    dsimp [Z]
    rw [← sum_fiberwise_of_maps_to (fun n _ => vecMod_mem hp.pos n)]
  have hZ_van : ∀ h ∈ Ω, Z h = 0 := fun h hh => by
    dsimp [Z]
    exact sum_eq_zero fun n hn => hvan n (mem_filter.mp hn).1 ((mem_filter.mp hn).2.symm ▸ hh)
  have hS_eq : ∀ a : Fin d → ℕ,
      ∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p)) =
      ∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)) := by
    intro a
    rw [← sum_fiberwise_of_maps_to (g := vecMod p) (fun n _ => vecMod_mem hp.pos n)]
    refine sum_congr rfl fun h _ => ?_
    dsimp [Z]
    rw [sum_mul]
    refine sum_congr rfl fun n hn => ?_
    rw [e_vecMod hp.pos n a, (mem_filter.mp hn).2]
  have hparseval : ∑ a ∈ P, ‖∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))‖ ^ 2 =
      (p : ℝ) ^ d * ∑ h ∈ P, ‖Z h‖ ^ 2 := parseval_mod_nd p hp.pos Z
  simp_rw [← hS_eq] at hparseval
  have hUnd_eq : Und d p = P.erase (fun _ => 0) := by
    ext a
    simp only [Und, P, mem_filter, mem_erase, Fintype.mem_piFinset, mem_range]
    constructor
    · rintro ⟨ha, hcop⟩
      refine ⟨?_, ha⟩
      intro ha0
      subst ha0
      have hgcd0 : univ.gcd (fun _ : Fin d => 0) = 0 := by
        rw [Finset.gcd_eq_zero_iff]; intro _ _; rfl
      rw [hgcd0, Nat.coprime_zero_right] at hcop
      exact hp.ne_one hcop
    · rintro ⟨hne, ha⟩
      refine ⟨ha, ?_⟩
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      apply hne
      ext i
      have hdi : p ∣ a i := hdvd.trans (Finset.gcd_dvd (mem_univ i))
      exact Nat.eq_zero_of_dvd_of_lt hdi (ha i)
  have h0_mem : (fun _ : Fin d => 0) ∈ P := Fintype.mem_piFinset.mpr fun _ => mem_range.mpr hp.pos
  have hsplit : ∑ a ∈ P, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p))‖ ^ 2 =
      ‖∑ n ∈ F, c n‖ ^ 2 +
      ∑ a ∈ Und d p, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p))‖ ^ 2 := by
    rw [hUnd_eq, ← add_sum_erase _ _ h0_mem]
    congr 1
    have : ∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * (((0 : ℕ) : ℝ) / p)) = ∑ n ∈ F, c n := by
      refine sum_congr rfl fun n _ => by simp [e_zero]
    rw [this]
  by_cases hfull : Ω.card = p ^ d
  · have hEq : Ω = P := eq_of_subset_of_card_le hΩ (by rw [hcard_P, hfull])
    have h0 : ∑ n ∈ F, c n = 0 := by
      rw [← hZ_sum]
      exact sum_eq_zero fun h hh => hZ_van h (hEq ▸ hh)
    rw [h0, norm_zero, zero_pow (by decide), mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · have hlt : Ω.card < p ^ d := lt_of_le_of_ne hΩ_le hfull
    have hrem_pos : (0 : ℝ) < (p : ℝ) ^ d - (Ω.card : ℝ) := by
      have : ((Ω.card : ℕ) : ℝ) < (p : ℝ) ^ d := by exact_mod_cast hlt
      linarith
    have hcs : ‖∑ n ∈ F, c n‖ ^ 2 ≤ ((p : ℝ) ^ d - (Ω.card : ℝ)) * ∑ h ∈ P, ‖Z h‖ ^ 2 := by
      have hsum_sdiff : ∑ n ∈ F, c n = ∑ h ∈ P \ Ω, Z h := by
        rw [← hZ_sum]
        symm
        apply sum_subset sdiff_subset
        intro h hh hnot
        exact hZ_van h (by simpa [hh] using hnot)
      have hcard_sdiff : ((P \ Ω).card : ℝ) = (p : ℝ) ^ d - (Ω.card : ℝ) := by
        rw [card_sdiff_of_subset hΩ, hcard_P, Nat.cast_sub hΩ_le]; push_cast; rfl
      calc ‖∑ n ∈ F, c n‖ ^ 2
          = ‖∑ h ∈ P \ Ω, Z h‖ ^ 2 := by rw [hsum_sdiff]
        _ ≤ (∑ h ∈ P \ Ω, (1 : ℝ) * ‖Z h‖) ^ 2 := by
            apply pow_le_pow_left₀ (norm_nonneg _)
            simpa using norm_sum_le (P \ Ω) Z
        _ ≤ (∑ _h ∈ P \ Ω, (1 : ℝ) ^ 2) * (∑ h ∈ P \ Ω, ‖Z h‖ ^ 2) :=
            sum_mul_sq_le_sq_mul_sq (P \ Ω) _ _
        _ = ((p : ℝ) ^ d - (Ω.card : ℝ)) * ∑ h ∈ P \ Ω, ‖Z h‖ ^ 2 := by
            simp [hcard_sdiff]
        _ ≤ ((p : ℝ) ^ d - (Ω.card : ℝ)) * ∑ h ∈ P, ‖Z h‖ ^ 2 := by
            gcongr
            exact sdiff_subset
    have h1 : (p : ℝ) ^ d * ‖∑ n ∈ F, c n‖ ^ 2 ≤
        ((p : ℝ) ^ d - (Ω.card : ℝ)) *
          (‖∑ n ∈ F, c n‖ ^ 2 +
            ∑ a ∈ Und d p, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p))‖ ^ 2) := by
      rw [← hsplit, hparseval]
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hrem_pos]
    nlinarith

/-- CRT factorization of primitive residue vectors mod `q1 * q2` for coprime `q1, q2`. -/
lemma sum_Und_mul {d : ℕ} (q1 q2 : ℕ) (h1 : 0 < q1) (h2 : 0 < q2) (hcop : q1.Coprime q2)
    (f : (Fin d → ℝ) → ℝ)
    (hper : ∀ x y : Fin d → ℝ, (∀ i, ∃ k : ℤ, x i - y i = k) → f x = f y) :
    ∑ a ∈ Und d (q1 * q2), f (fun i => (a i : ℝ) / (q1 * q2 : ℕ)) =
      ∑ a1 ∈ Und d q1, ∑ a2 ∈ Und d q2,
        f (fun i => (a1 i : ℝ) / q1 + (a2 i : ℝ) / q2) := by
  let φ : (Fin d → ℕ) × (Fin d → ℕ) → (Fin d → ℕ) :=
    fun p i => (p.1 i * q2 + p.2 i * q1) % (q1 * q2)
  have hmap : ∀ a1 ∈ Und d q1, ∀ a2 ∈ Und d q2, φ (a1, a2) ∈ Und d (q1 * q2) := by
    intro a1 ha1 a2 ha2
    have hc1 := (mem_filter.mp ha1).2
    have hc2 := (mem_filter.mp ha2).2
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos h1 h2)), ?_⟩
    rw [Nat.coprime_mul_iff_left]
    constructor
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpq1 : p ∣ q1 := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpg : p ∣ univ.gcd (φ (a1, a2)) := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpa1 : p ∣ univ.gcd a1 := Finset.dvd_gcd fun i _ => by
        have hpi : p ∣ φ (a1, a2) i := hpg.trans (Finset.gcd_dvd (mem_univ i))
        have hdiv : p ∣ a1 i * q2 + a2 i * q1 :=
          (Nat.dvd_mod_iff (hpq1.trans (dvd_mul_right q1 q2))).mp hpi
        have hpa1q2 : p ∣ a1 i * q2 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpq1 _)).mp hdiv
        have hpnq2 : ¬ p ∣ q2 := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq1 h)
        exact (hp.dvd_mul.mp hpa1q2).resolve_right hpnq2
      exact hp.not_dvd_one (hc1.gcd_eq_one ▸ Nat.dvd_gcd hpq1 hpa1)
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpq2 : p ∣ q2 := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpg : p ∣ univ.gcd (φ (a1, a2)) := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpa2 : p ∣ univ.gcd a2 := Finset.dvd_gcd fun i _ => by
        have hpi : p ∣ φ (a1, a2) i := hpg.trans (Finset.gcd_dvd (mem_univ i))
        have hdiv : p ∣ a1 i * q2 + a2 i * q1 :=
          (Nat.dvd_mod_iff (hpq2.trans (dvd_mul_left q2 q1))).mp hpi
        have hpa2q1 : p ∣ a2 i * q1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpq2 _)).mp hdiv
        have hpnq1 : ¬ p ∣ q1 := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hpq2)
        exact (hp.dvd_mul.mp hpa2q1).resolve_right hpnq1
      exact hp.not_dvd_one (hc2.gcd_eq_one ▸ Nat.dvd_gcd hpq2 hpa2)
  have hinj : Set.InjOn φ ((Und d q1 ×ˢ Und d q2 : Finset _) : Set _) := by
    rintro ⟨a1, a2⟩ h12 ⟨b1, b2⟩ h12' heq
    rw [mem_coe, mem_product] at h12 h12'
    have ha1 : ∀ i, a1 i < q1 := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp h12.1).1 i)
    have ha2 : ∀ i, a2 i < q2 := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp h12.2).1 i)
    have hb1 : ∀ i, b1 i < q1 := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp h12'.1).1 i)
    have hb2 : ∀ i, b2 i < q2 := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp h12'.2).1 i)
    have hmodeq : ∀ i, (a1 i * q2 + a2 i * q1) ≡ (b1 i * q2 + b2 i * q1) [MOD q1 * q2] := fun i =>
      congrFun heq i
    have h1eq : a1 = b1 := by
      ext i
      have hm1 : (a1 i * q2 + a2 i * q1) ≡ (b1 i * q2 + b2 i * q1) [MOD q1] :=
        (hmodeq i).of_dvd (dvd_mul_right q1 q2)
      have hm1' : a1 i * q2 ≡ b1 i * q2 [MOD q1] := by
        simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using hm1
      have hcancel := Nat.ModEq.cancel_right_of_coprime hcop hm1'
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (ha1 i), Nat.mod_eq_of_lt (hb1 i)] at hcancel
    have h2eq : a2 = b2 := by
      ext i
      have hm2 : (a1 i * q2 + a2 i * q1) ≡ (b1 i * q2 + b2 i * q1) [MOD q2] :=
        (hmodeq i).of_dvd (dvd_mul_left q2 q1)
      have hm2' : a2 i * q1 ≡ b2 i * q1 [MOD q2] := by
        simpa [Nat.ModEq, Nat.mul_add_mod_self_right, add_comm] using hm2
      have hcancel := Nat.ModEq.cancel_right_of_coprime hcop.symm hm2'
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (ha2 i), Nat.mod_eq_of_lt (hb2 i)] at hcancel
    exact Prod.ext h1eq h2eq
  have hsurj : ∀ a ∈ Und d (q1 * q2), ∃ p ∈ Und d q1 ×ˢ Und d q2, φ p = a := by
    intro a ha
    have ha_lt : ∀ i, a i < q1 * q2 := fun i =>
      mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp ha).1 i)
    have hcop_a : (q1 * q2).Coprime (univ.gcd a) := (mem_filter.mp ha).2
    have : NeZero q1 := ⟨h1.ne'⟩
    have : NeZero q2 := ⟨h2.ne'⟩
    let inv2 : ℕ := (ZMod.unitOfCoprime q2 hcop.symm)⁻¹.val.val
    let inv1 : ℕ := (ZMod.unitOfCoprime q1 hcop)⁻¹.val.val
    have hinv2 : inv2 * q2 ≡ 1 [MOD q1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [inv2, mul_comm]
    have hinv1 : inv1 * q1 ≡ 1 [MOD q2] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [inv1, mul_comm]
    let a1 : Fin d → ℕ := fun i => (a i * inv2) % q1
    let a2 : Fin d → ℕ := fun i => (a i * inv1) % q2
    have hphi : φ (a1, a2) = a := by
      ext i
      have hm1 : (a1 i * q2 + a2 i * q1) ≡ a i [MOD q1] := by
        calc a1 i * q2 + a2 i * q1
            ≡ a1 i * q2 [MOD q1] := by simp [Nat.ModEq, Nat.add_mul_mod_self_right]
          _ ≡ (a i * inv2) * q2 [MOD q1] := (Nat.mod_modEq _ _).mul_right q2
          _ = a i * (inv2 * q2) := by ring
          _ ≡ a i * 1 [MOD q1] := hinv2.mul_left (a i)
          _ = a i := mul_one _
      have hm2 : (a1 i * q2 + a2 i * q1) ≡ a i [MOD q2] := by
        calc a1 i * q2 + a2 i * q1
            ≡ a2 i * q1 [MOD q2] := by simp [Nat.ModEq, Nat.add_mul_mod_self_right, add_comm]
          _ ≡ (a i * inv1) * q1 [MOD q2] := (Nat.mod_modEq _ _).mul_right q1
          _ = a i * (inv1 * q1) := by ring
          _ ≡ a i * 1 [MOD q2] := hinv1.mul_left (a i)
          _ = a i := mul_one _
      have hboth : (a1 i * q2 + a2 i * q1) ≡ a i [MOD q1 * q2] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
      change (a1 i * q2 + a2 i * q1) % (q1 * q2) = a i
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (ha_lt i)] at hboth
    have ha1_mem : a1 ∈ Und d q1 := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.mod_lt _ h1), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpq1 : p ∣ q1 := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpg : p ∣ univ.gcd a1 := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpa : p ∣ univ.gcd a := Finset.dvd_gcd fun i _ => by
        have hpi : p ∣ a1 i := hpg.trans (Finset.gcd_dvd (mem_univ i))
        have hdiv : p ∣ a1 i * q2 + a2 i * q1 :=
          dvd_add (dvd_mul_of_dvd_left hpi _) (dvd_mul_of_dvd_right hpq1 _)
        have hmod : p ∣ (a1 i * q2 + a2 i * q1) % (q1 * q2) :=
          (Nat.dvd_mod_iff (hpq1.trans (dvd_mul_right q1 q2))).mpr hdiv
        rwa [← (show φ (a1, a2) i = a i from congrFun hphi i)]
      exact hp.not_dvd_one (hcop_a.gcd_eq_one ▸ Nat.dvd_gcd (hpq1.trans (dvd_mul_right q1 q2)) hpa)
    have ha2_mem : a2 ∈ Und d q2 := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.mod_lt _ h2), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpq2 : p ∣ q2 := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpg : p ∣ univ.gcd a2 := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpa : p ∣ univ.gcd a := Finset.dvd_gcd fun i _ => by
        have hpi : p ∣ a2 i := hpg.trans (Finset.gcd_dvd (mem_univ i))
        have hdiv : p ∣ a1 i * q2 + a2 i * q1 :=
          dvd_add (dvd_mul_of_dvd_right hpq2 _) (dvd_mul_of_dvd_left hpi _)
        have hmod : p ∣ (a1 i * q2 + a2 i * q1) % (q1 * q2) :=
          (Nat.dvd_mod_iff (hpq2.trans (dvd_mul_left q2 q1))).mpr hdiv
        rwa [← (show φ (a1, a2) i = a i from congrFun hphi i)]
      exact hp.not_dvd_one (hcop_a.gcd_eq_one ▸ Nat.dvd_gcd (hpq2.trans (dvd_mul_left q2 q1)) hpa)
    exact ⟨(a1, a2), mem_product.mpr ⟨ha1_mem, ha2_mem⟩, hphi⟩
  rw [← sum_product']
  symm
  refine Finset.sum_bij (fun p _ => φ p) (fun p hp => hmap p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
    (fun p1 hp1 p2 hp2 he => hinj (mem_coe.mpr hp1) (mem_coe.mpr hp2) he)
    (fun b hb => let ⟨p, hp, hpe⟩ := hsurj b hb; ⟨p, hp, hpe⟩) ?_
  rintro ⟨a1, a2⟩ _
  apply hper
  intro i
  refine ⟨(((a1 i * q2 + a2 i * q1) / (q1 * q2) : ℕ) : ℤ), ?_⟩
  have hq1R : (q1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  have hq2R : (q2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2.ne'
  have hdiv : ((a1 i : ℝ) * (q2 : ℝ) + (a2 i : ℝ) * (q1 : ℝ)) =
      ((q1 : ℝ) * (q2 : ℝ)) * (((a1 i * q2 + a2 i * q1) / (q1 * q2) : ℕ) : ℝ) +
      ((φ (a1, a2) i : ℕ) : ℝ) := by
    have hnat := (Nat.div_add_mod (a1 i * q2 + a2 i * q1) (q1 * q2)).symm
    have hR : ((a1 i * q2 + a2 i * q1 : ℕ) : ℝ) =
        ((q1 * q2 : ℕ) : ℝ) * (((a1 i * q2 + a2 i * q1) / (q1 * q2) : ℕ) : ℝ) +
        ((φ (a1, a2) i : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_add, Nat.cast_mul] using hR
  rw [Int.cast_natCast, Nat.cast_mul]
  field_simp [hq1R, hq2R]
  linarith [hdiv]

/-- `d`-dimensional Montgomery lemma for squarefree moduli. -/
theorem montgomery_nd {d : ℕ} (Ω : ℕ → Finset (Fin d → ℕ))
    (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hΩ : ∀ p, p.Prime → Ω p ⊆ Fintype.piFinset (fun _ : Fin d => range p))
    (hvan : ∀ p, p.Prime → ∀ n ∈ F, vecMod p n ∈ Ω p → c n = 0)
    (q : ℕ) (hq : Squarefree q) :
    (∏ p ∈ q.primeFactors, hfacND d Ω p) * ‖∑ n ∈ F, c n‖ ^ 2 ≤
      ∑ a ∈ Und d q, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      simp only [Nat.primeFactors_one, prod_empty, one_mul]
      have hU1 : Und d 1 = {fun _ => 0} := by
        ext a; simp only [Und, mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton]
        constructor
        · rintro ⟨ha, _⟩; ext i; exact Nat.lt_one_iff.mp (ha i)
        · rintro rfl; exact ⟨fun _ => by norm_num, Nat.coprime_one_left _⟩
      rw [hU1, sum_singleton]
      simp [e_zero]
    · have hq0 : q ≠ 0 := hq.ne_zero
      have hq_gt1 : 1 < q := by omega
      obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
      let r := q / p
      have hpr : p * r = q := Nat.mul_div_cancel' hpq
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hpq) hp.pos
      have hr_lt : r < q := Nat.div_lt_self (by omega) hp.one_lt
      have hr_sq : Squarefree r := hq.squarefree_of_dvd ⟨p, by rw [mul_comm, hpr]⟩
      have hcop : p.Coprime r := by
        rw [hp.coprime_iff_not_dvd]
        intro hpr_dvd
        have hp2 : p * p ∣ q := by
          obtain ⟨k, hk⟩ := hpr_dvd
          exact ⟨k, by rw [← hpr, hk]; ring⟩
        exact hp.not_isUnit (hq p hp2)
      have hpf : q.primeFactors = insert p r.primeFactors := by
        rw [← hpr, Nat.primeFactors_mul hp.ne_zero hr_pos.ne', hp.primeFactors]
        simp
      have hp_not_mem : p ∉ r.primeFactors := by
        rw [Nat.mem_primeFactors]; intro h; exact hp.coprime_iff_not_dvd.mp hcop h.2.1
      rw [hpf, prod_insert hp_not_mem, ← hpr]
      rw [sum_Und_mul p r hp.pos hr_pos hcop
        (fun x => ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * x i)‖ ^ 2)
        (fun x y hxy => by
          congr 2; refine sum_congr rfl fun n _ => ?_; congr 1
          have hsum : ∑ i : Fin d, (n i : ℝ) * x i =
              (∑ i : Fin d, (n i : ℝ) * y i) +
              ((∑ i : Fin d, n i * Classical.choose (hxy i) : ℤ) : ℝ) := by
            rw [Int.cast_sum, ← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            have hk := Classical.choose_spec (hxy i)
            push_cast; rw [← hk]; ring
          rw [hsum, e_add_int])]
      rw [sum_comm]
      have hinner : ∀ a2 ∈ Und d r,
          hfacND d Ω p * ‖∑ n ∈ F, (c n * e (∑ i : Fin d, (n i : ℝ) * ((a2 i : ℝ) / r)))‖ ^ 2 ≤
          ∑ a1 ∈ Und d p, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a1 i : ℝ) / p + (a2 i : ℝ) / r))‖ ^ 2 := by
        intro a2 _
        have hmp := montgomery_prime_nd p hp (Ω p) (hΩ p hp) F
          (fun n => c n * e (∑ i : Fin d, (n i : ℝ) * ((a2 i : ℝ) / r)))
          (fun n hn hmem => by rw [hvan p hp n hn hmem, zero_mul])
        refine hmp.trans_eq ?_
        refine sum_congr rfl fun a1 _ => ?_
        congr 2
        refine sum_congr rfl fun n _ => ?_
        rw [mul_assoc, ← e_add]
        congr 2
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => by ring
      calc hfacND d Ω p * (∏ p' ∈ r.primeFactors, hfacND d Ω p') * ‖∑ n ∈ F, c n‖ ^ 2
          = hfacND d Ω p * ((∏ p' ∈ r.primeFactors, hfacND d Ω p') * ‖∑ n ∈ F, c n‖ ^ 2) := by ring
        _ ≤ hfacND d Ω p * ∑ a2 ∈ Und d r,
              ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a2 i : ℝ) / r))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (ih r hr_lt hr_sq) (hfacND_nonneg Ω p (hΩ p hp))
        _ = ∑ a2 ∈ Und d r, hfacND d Ω p *
              ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a2 i : ℝ) / r))‖ ^ 2 := by rw [mul_sum]
        _ ≤ ∑ a2 ∈ Und d r, ∑ a1 ∈ Und d p,
              ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a1 i : ℝ) / p + (a2 i : ℝ) / r))‖ ^ 2 :=
            sum_le_sum hinner

/-- `d`-dimensional arithmetic large sieve on a box `intBox d M N`. -/
theorem arith_large_sieve_nd {d : ℕ} (Q : ℕ) (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ)
    (A : Finset (Fin d → ℤ)) (hA : A ⊆ intBox d M N)
    (Ω : ℕ → Finset (Fin d → ℕ))
    (hΩ : ∀ p, p.Prime → Ω p ⊆ Fintype.piFinset (fun _ : Fin d => range p))
    (havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ A, vecMod p n ∉ Ω p) :
    (A.card : ℝ) * (∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND d Ω p) ≤
      (2 * (N : ℝ) + 6 * (Q : ℝ) ^ 2) ^ d := by
  let Ω' : ℕ → Finset (Fin d → ℕ) := fun p => if p ≤ Q then Ω p else ∅
  have hΩ' : ∀ p, p.Prime → Ω' p ⊆ Fintype.piFinset (fun _ : Fin d => range p) := fun p hp => by
    dsimp [Ω']; split_ifs
    · exact hΩ p hp
    · exact empty_subset _
  have hvan : ∀ p, p.Prime → ∀ n ∈ A, vecMod p n ∈ Ω' p → (1 : ℂ) = 0 := fun p hp n hn hmem => by
    dsimp [Ω'] at hmem
    split_ifs at hmem with hpQ
    · exact absurd hmem (havoid p hp hpQ n hn)
    · simp at hmem
  have hls := large_sieve_farey_nd Q hQ M N A hA (fun _ => (1 : ℂ))
  have h1 : ∑ n ∈ A, ‖(1 : ℂ)‖ ^ 2 = (A.card : ℝ) := by simp
  rw [h1] at hls
  have hmont : (A.card : ℝ) ^ 2 *
      (∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND d Ω p) ≤
      ∑ q ∈ Icc 1 Q, ∑ a ∈ Und d q,
        ‖∑ n ∈ A, (1 : ℂ) * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 := by
    rw [mul_sum]
    calc ∑ q ∈ (Icc 1 Q).filter Squarefree,
            (A.card : ℝ) ^ 2 * ∏ p ∈ q.primeFactors, hfacND d Ω p
        = ∑ q ∈ (Icc 1 Q).filter Squarefree,
            (∏ p ∈ q.primeFactors, hfacND d Ω' p) * ‖∑ _n ∈ A, (1 : ℂ)‖ ^ 2 := by
          refine sum_congr rfl fun q hq => ?_
          have hqQ : q ≤ Q := (mem_Icc.mp (mem_filter.mp hq).1).2
          have hq0 : q ≠ 0 := (mem_filter.mp hq).2.ne_zero
          have hprod_eq : ∏ p ∈ q.primeFactors, hfacND d Ω' p =
              ∏ p ∈ q.primeFactors, hfacND d Ω p := by
            refine prod_congr rfl fun p hp => ?_
            have hpQ : p ≤ Q := (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) (Nat.dvd_of_mem_primeFactors hp)).trans hqQ
            simp [hfacND, Ω', hpQ]
          rw [hprod_eq, sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast, mul_comm]
      _ ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree, ∑ a ∈ Und d q,
            ‖∑ n ∈ A, (1 : ℂ) * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 :=
          sum_le_sum fun q hq => montgomery_nd Ω' A (fun _ => 1) hΩ' hvan q (mem_filter.mp hq).2
      _ ≤ ∑ q ∈ Icc 1 Q, ∑ a ∈ Und d q,
            ‖∑ n ∈ A, (1 : ℂ) * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
            sum_nonneg fun _ _ => sq_nonneg _
  by_cases hA0 : A.card = 0
  · rw [hA0, Nat.cast_zero, zero_mul]; positivity
  · have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    have hcomb := hmont.trans hls
    nlinarith

end MontgomeryND

end Erdos980LS

/-
# Mertens Lower Bound in Arithmetic Progressions and Rankin Sieve-Sum Lower Bound

For any prime `l` (with `d = l - 1 = φ(l)`):
1. Elementary dyadic Chebyshev bounds for `∑_{p ≤ U} log p / p` and `∑' p, log p / p^σ`.
2. Using Mathlib's `DirichletCharacter.LSeries_eq_exp_LSeries` and
   `DirichletCharacter.LFunction_ne_zero_of_one_le_re`, we prove:
     `∑_{p ≤ U, p ≡ 1 (mod l)} 1 / p ≥ (1 / d) log (log U) - C_l`.
3. By Rankin's trick (`α = 1 / (6 * e * d + 1)`, `σ = 1 / (α * log Z)`), we prove the
   truncated squarefree sieve-sum lower bound:
     `∑_{1 ≤ m ≤ Z, μ²(m)=1, ∀ r ∣ m, r ≡ 1 (mod l) ∧ r ∉ Bad} ∏_{r ∣ m} (d / r)`
     `≥ c_l * log Z / ∏_{r ∈ Bad, r prime, r ≡ 1 (mod l)} (1 + d / r)`.
-/

namespace Erdos980Mertens

open Finset Filter ArithmeticFunction
open scoped BigOperators Classical Topology

section ChebyshevDyadic

private lemma dyadic_prime_block_le (k : ℕ) :
    ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) / (p : ℝ) ≤ 3 := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hle : ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) / (p : ℝ) ≤
      (∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ)) / (2 : ℝ) ^ k := by
    rw [sum_div]
    refine sum_le_sum fun p hp => ?_
    have h2kp : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    exact div_le_div_of_nonneg_left hlog_nn h2k_pos h2kp
  have hsub : (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p) ⊆
      (Ioc 0 (2 ^ (k + 1))).filter Nat.Prime := by
    intro p hp
    have hm := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm.2.pos, hm.1.le⟩, hm.2⟩
  have hth : ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  have hbd := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) by positivity)
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  calc ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ)
      ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ k :=
        hle.trans (div_le_div_of_nonneg_right hth h2k_pos.le)
    _ ≤ (Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hbd h2k_pos.le
    _ = 2 * Real.log 4 := by
        push_cast; rw [pow_succ]; field_simp [h2k_pos.ne']
    _ ≤ 3 := by linarith

/-- Elementary dyadic Chebyshev bound: `∑_{p ≤ U} log p / p ≤ 6 * log U + 3` for `U ≥ 1`. -/
theorem sum_prime_log_div_le {U : ℝ} (hU : 1 ≤ U) :
    ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ) ≤ 6 * Real.log U + 3 := by
  let K : ℕ := ⌊Real.log U / Real.log 2⌋₊ + 1
  have hU_lt : U < (2 : ℝ) ^ K := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log U / Real.log 2 < (K : ℝ) := by
      dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : Real.log U < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt
    rw [← Real.log_pow] at h1
    exact (Real.log_lt_log_iff (by linarith) (by positivity)).mp h1
  have hfl_lt : ⌊U⌋₊ < 2 ^ K := by
    have : (⌊U⌋₊ : ℝ) < (2 : ℝ) ^ K := (Nat.floor_le (by linarith)).trans_lt hU_lt
    exact_mod_cast this
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ)
      (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro k1 _ k2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Nat.mem_primesBelow.mp (mem_filter.mp hp1).1
    have h1' := (mem_filter.mp hp1).2
    have h2 := Nat.mem_primesBelow.mp (mem_filter.mp hp2).1
    have h2' := (mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hcover : Nat.primesBelow (⌊U⌋₊ + 1) ⊆
      (range K).biUnion (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro p hp
    obtain ⟨hplt, hpr⟩ := Nat.mem_primesBelow.mp hp
    have hp_lt_2K : p < 2 ^ K := by omega
    have hlog_lt : Nat.log 2 p < K := Nat.log_lt_of_lt_pow hpr.ne_zero hp_lt_2K
    refine mem_biUnion.mpr ⟨Nat.log 2 p, mem_range.mpr hlog_lt, mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_pow_succ_log_self (by decide) p, hpr⟩,
       Nat.pow_log_le_self 2 hpr.ne_zero⟩⟩
  have hsum_le : ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ k ∈ range K, ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hcover fun p hp _ => by
      obtain ⟨_, _, hpf⟩ := mem_biUnion.mp hp
      have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hpf).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (Nat.cast_nonneg _)
  calc ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ)
      ≤ ∑ _k ∈ range K, (3 : ℝ) := hsum_le.trans (sum_le_sum fun k _ => dyadic_prime_block_le k)
    _ = 3 * (K : ℝ) := by simp [mul_comm]
    _ ≤ 3 * (Real.log U / Real.log 2 + 1) := by
        gcongr
        dsimp [K]; push_cast
        have hfl := Nat.floor_le (show 0 ≤ Real.log U / Real.log 2 from
          div_nonneg (Real.log_nonneg hU) (Real.log_pos (by norm_num)).le)
        linarith
    _ ≤ 6 * Real.log U + 3 := by
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv : Real.log U / Real.log 2 ≤ 2 * Real.log U := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [Real.log_nonneg hU]
        linarith

/-- Elementary bound on `∑_{p ∈ F} log p / p^σ ≤ 12 / (σ - 1)` for `1 < σ ≤ 2` and prime `F`. -/
lemma sum_prime_log_div_rpow_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime) :
    ∑ p ∈ F, Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ 12 / (σ - 1) := by
  let M : ℕ := F.sup id + 1
  let K : ℕ := Nat.log 2 M + 1
  have hM_lt : M < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) M
  have hF_sub : F ⊆
      (range K).biUnion (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro q hqF
    have hqpr : q.Prime := hF q hqF
    have hq_le : q < M := Nat.lt_succ_of_le (le_sup (f := id) hqF)
    have hq_lt : q < 2 ^ K := hq_le.trans hM_lt
    have hlog_lt : Nat.log 2 q < K := Nat.log_lt_of_lt_pow hqpr.ne_zero hq_lt
    refine mem_biUnion.mpr ⟨Nat.log 2 q, mem_range.mpr hlog_lt, mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_pow_succ_log_self (by decide) q, hqpr⟩,
       Nat.pow_log_le_self 2 hqpr.ne_zero⟩⟩
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ)
      (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro k1 _ k2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Nat.mem_primesBelow.mp (mem_filter.mp hp1).1
    have h1' := (mem_filter.mp hp1).2
    have h2 := Nat.mem_primesBelow.mp (mem_filter.mp hp2).1
    have h2' := (mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hblock (k : ℕ) :
      ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ 3 * ((2 : ℝ) ^ (1 - σ)) ^ k := by
    have hsplit : ∀ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) ^ σ ≤
          (Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := by
      intro p hp
      have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have h2k_le : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hrpow : (p : ℝ) ^ (1 - σ) ≤ ((2 : ℝ) ^ (1 - σ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h2k_le (by linarith)
      have heq : Real.log (p : ℝ) / (p : ℝ) ^ σ = (Real.log (p : ℝ) / (p : ℝ)) * (p : ℝ) ^ (1 - σ) := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]
        field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos σ).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hrpow (div_nonneg hlog_nn hp_pos.le)
    calc ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
          Real.log (p : ℝ) / (p : ℝ) ^ σ
        ≤ ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
            (Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := sum_le_sum hsplit
      _ = (∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
            Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := (sum_mul ..).symm
      _ ≤ 3 * ((2 : ℝ) ^ (1 - σ)) ^ k :=
          mul_le_mul_of_nonneg_right (dyadic_prime_block_le k) (by positivity)
  have hr_lt1 : (2 : ℝ) ^ (1 - σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr_nn : 0 ≤ (2 : ℝ) ^ (1 - σ) := by positivity
  have hgeom : ∑ k ∈ range K, ((2 : ℝ) ^ (1 - σ)) ^ k ≤ 1 / (1 - (2 : ℝ) ^ (1 - σ)) := by
    rw [geom_sum_eq hr_lt1.ne]
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (1 - σ) := by linarith
    rw [show (((2 : ℝ) ^ (1 - σ)) ^ K - 1) / ((2 : ℝ) ^ (1 - σ) - 1) =
        (1 - ((2 : ℝ) ^ (1 - σ)) ^ K) / (1 - (2 : ℝ) ^ (1 - σ)) by
      field_simp [hden_pos.ne', (show (2 : ℝ) ^ (1 - σ) - 1 ≠ 0 by linarith)]; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) hden_pos.le
  have hden_lb : (σ - 1) / 4 ≤ 1 - (2 : ℝ) ^ (1 - σ) := by
    have heq : (2 : ℝ) ^ (1 - σ) = Real.exp (-((σ - 1) * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [heq]
    set t := (σ - 1) * Real.log 2
    have ht_pos : 0 < t := mul_pos (by linarith) (Real.log_pos (by norm_num))
    have ht_le1 : t ≤ 1 := by
      dsimp [t]; nlinarith [Real.log_two_lt_d9]
    have hexp_le : Real.exp (-t) ≤ 1 - t / 2 := by
      have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp t := Real.exp_pos t
      rw [inv_le_comm₀ hexp_pos (by linarith)]
      have h2 : (1 - t / 2) * (1 + t) = 1 + t / 2 - t ^ 2 / 2 := by ring
      have h3 : 1 ≤ (1 - t / 2) * (1 + t) := by nlinarith
      have h4 : (1 - t / 2)⁻¹ ≤ 1 + t := (inv_le_iff_one_le_mul₀' (by linarith)).mpr h3
      exact h4.trans h1
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have ht_ge : (σ - 1) / 2 ≤ t := by dsimp [t]; nlinarith
    linarith
  calc ∑ p ∈ F, Real.log (p : ℝ) / (p : ℝ) ^ σ
      ≤ ∑ p ∈ (range K).biUnion (fun k =>
            (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)),
            Real.log (p : ℝ) / (p : ℝ) ^ σ :=
        sum_le_sum_of_subset_of_nonneg hF_sub fun p hp _ => by
          obtain ⟨_, _, hpf⟩ := mem_biUnion.mp hp
          have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hpf).1
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (by positivity)
    _ = ∑ k ∈ range K, ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
          Real.log (p : ℝ) / (p : ℝ) ^ σ := sum_biUnion hdisj
    _ ≤ ∑ k ∈ range K, 3 * ((2 : ℝ) ^ (1 - σ)) ^ k := sum_le_sum fun k _ => hblock k
    _ = 3 * ∑ k ∈ range K, ((2 : ℝ) ^ (1 - σ)) ^ k := (mul_sum ..).symm
    _ ≤ 3 * (1 / (1 - (2 : ℝ) ^ (1 - σ))) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ ≤ 3 * (1 / ((σ - 1) / 4)) := by gcongr
    _ = 12 / (σ - 1) := by field_simp [(show σ - 1 ≠ 0 by linarith)]; ring

end ChebyshevDyadic

section MertensAP

/-- Elementary lower bound `1 / (σ - 1) ≤ ‖riemannZeta σ‖` for `1 < σ`. -/
lemma riemannZeta_norm_ge {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ ‖riemannZeta (σ : ℂ)‖ := by
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  rw [← LSeries_one_eq_riemannZeta hre]
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (-σ))) := by
    have h := Real.summable_nat_rpow_inv.mpr hσ
    refine h.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  let f : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)
  have hL_eq : LSeries (1 : ℕ → ℂ) (σ : ℂ) = ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1; ext n
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, f, hn, ↓reduceIte, one_div]
      rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
  have hnn : 0 ≤ ∑' n : ℕ, f n :=
    tsum_nonneg fun n => by dsimp [f]; split_ifs <;> positivity
  rw [hL_eq, Complex.norm_real, Real.norm_of_nonneg hnn]
  change 1 / (σ - 1) ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)
  have hsum_ite : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _)
      hsum
  -- Compare finite partial sums with integral `∫_1^(M+1) t^(-σ) dt`
  have hfin : ∀ M : ℕ, 1 ≤ M →
      (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    intro M hM
    have hpart : (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-σ) := by
      have hstep : ∀ n ∈ Icc 1 M,
          ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ (n : ℝ) ^ (-σ) := by
        intro n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        have hpos : (0 : ℝ) < n := by linarith
        have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun x : ℝ => x ^ (1 - σ) / (1 - σ)) (t ^ (-σ)) t := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le hpos ht.1
          have h1 := (Real.hasDerivAt_rpow_const (Or.inl htpos.ne') (p := 1 - σ)).div_const (1 - σ)
          have hne : (1 : ℝ) - σ ≠ 0 := by linarith
          have hval : (1 - σ) * t ^ (1 - σ - 1) / (1 - σ) = t ^ (-σ) := by
            rw [show 1 - σ - 1 = -σ by ring]; field_simp [hne]
          exact hval ▸ h1
        have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (1 - σ) / (1 - σ))
          (fun x : ℝ => x ^ (-σ)) (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
          (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
          (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
        obtain ⟨c, hc, hceq⟩ := hmvt
        have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [hdiff, div_one] at hceq
        have hce : ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) = c ^ (-σ) := by
          rw [hceq]
          have hne : σ - 1 ≠ 0 := by linarith
          have hne' : 1 - σ ≠ 0 := by linarith
          field_simp [hne, hne']; ring
        rw [hce]
        exact Real.rpow_le_rpow_of_nonpos hpos hc.1.le (by linarith)
      have htel : ∑ n ∈ Icc 1 M, ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) =
          (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        rw [← sum_div]
        congr 1
        clear hstep
        induction M, hM using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk ih =>
          rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
            ext m; simp only [mem_Icc, mem_insert]; omega]
          rw [sum_insert (by simp), ih]; ring
      rw [← htel]
      exact sum_le_sum hstep
    calc (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)
        ≤ ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-σ) := hpart
      _ = ∑ n ∈ Icc 1 M, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by rw [mem_Icc] at hn; omega
          simp [hn0]
      _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) :=
          hsum_ite.sum_le_tsum (Icc 1 M) fun n _ => by
            split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have htend : Tendsto (fun M : ℕ => (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) atTop
      (𝓝 (1 / (σ - 1))) := by
    have hpow : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < σ - 1 by linarith)).comp
        (by
          have : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
          exact this) |> fun h => by
            convert h using 1; ext M; congr 1; ring
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    rw [sub_zero] at h1
    exact h1.div_const (σ - 1)
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨1, hfin⟩)

set_option maxHeartbeats 800000 in
/-- Mertens lower bound in the progression `p ≡ 1 (mod l)` for any prime `l`. -/
theorem mertens_ap_lower {l : ℕ} (hl : l.Prime) :
    ∃ C : ℝ, ∀ U : ℝ, 3 ≤ U →
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (Real.log U) - C ≤
        ∑ p ∈ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1), (1 : ℝ) / (p : ℝ) := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have hl_tot : l.totient = l - 1 := Nat.totient_prime hl
  have hd_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by
    have := hl.two_le; exact_mod_cast (by omega : 0 < l - 1)
  -- Step 1: Uniform lower bound on `Real.log ‖LSeries χ σ‖` for `1 < σ ≤ 2` and `χ ≠ 1`
  have hchar_lb : ∀ χ : DirichletCharacter ℂ l, χ ≠ 1 →
      ∃ c : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 → c ≤ Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
    intro χ hχ
    have hcont : Continuous (fun σ : ℝ => ‖DirichletCharacter.LFunction χ (σ : ℂ)‖) :=
      (DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
        |>.norm
    have hcomp : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
    have hne : (Set.Icc (1 : ℝ) 2).Nonempty := ⟨1, by norm_num⟩
    obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hpos : 0 < ‖DirichletCharacter.LFunction χ (σ₀ : ℂ)‖ := by
      rw [norm_pos_iff]
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simpa using hσ₀_mem.1)
    refine ⟨Real.log ‖DirichletCharacter.LFunction χ (σ₀ : ℂ)‖, fun σ hσ1 hσ2 => ?_⟩
    rw [← DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ1)]
    exact Real.log_le_log hpos (hσ₀_min ⟨hσ1.le, hσ2⟩)
  -- Step 2: Uniform lower bound for trivial character `χ = 1`
  have htriv_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Real.log (1 / (σ - 1)) - Real.log 2 ≤ Real.log ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := by
    intro σ hσ1 _hσ2
    have hre : 1 < (σ : ℂ).re := by simpa using hσ1
    have hchg := DirichletCharacter.LSeries_changeLevel (one_dvd l) (1 : DirichletCharacter ℂ 1) hre
    have h1eq : DirichletCharacter.changeLevel (one_dvd l) (1 : DirichletCharacter ℂ 1) =
        (1 : DirichletCharacter ℂ l) := map_one _
    rw [h1eq, hl.primeFactors, prod_singleton] at hchg
    have hL1 : LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) (σ : ℂ) = riemannZeta (σ : ℂ) := by
      rw [← LSeries_one_eq_riemannZeta hre]
      congr 1; ext n
      simp [MulChar.one_apply (isUnit_of_subsingleton _)]
    have h1l : (1 : DirichletCharacter ℂ 1) (l : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    rw [hL1, h1l, one_mul] at hchg
    have hfac_lb : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (l : ℂ) ^ (-(σ : ℂ))‖ := by
      have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
      have hnorm : ‖(l : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 / 2 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (Nat.cast_nonneg l), Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        rw [Real.rpow_neg (Nat.cast_nonneg l)]
        calc ((l : ℝ) ^ σ)⁻¹ ≤ ((2 : ℝ) ^ σ)⁻¹ := by gcongr
          _ ≤ ((2 : ℝ) ^ (1 : ℝ))⁻¹ := by gcongr; norm_num
          _ = 1 / 2 := by norm_num
      have htri := norm_sub_norm_le (1 : ℂ) ((l : ℂ) ^ (-(σ : ℂ)))
      rw [norm_one] at htri
      linarith
    have hzeta := riemannZeta_norm_ge hσ1
    have hprod_lb : (1 / (σ - 1)) / 2 ≤ ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := by
      rw [hchg, norm_mul]
      have h := mul_le_mul hzeta hfac_lb (by norm_num) (norm_nonneg _)
      linarith
    have hpos : 0 < (1 / (σ - 1)) / 2 := by
      have : 0 < σ - 1 := by linarith
      positivity
    calc Real.log (1 / (σ - 1)) - Real.log 2
        = Real.log ((1 / (σ - 1)) / 2) := (Real.log_div (by positivity) (by norm_num)).symm
      _ ≤ Real.log ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := Real.log_le_log hpos hprod_lb
  -- Aggregate lower bound over all characters mod `l`
  choose cχ hcχ using fun χ : {χ : DirichletCharacter ℂ l // χ ≠ 1} => hchar_lb χ.1 χ.2
  let C_char : ℝ := Real.log 2 + ∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, |cχ χ|
  have hsum_log_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Real.log (1 / (σ - 1)) - C_char ≤
        ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
    intro σ hσ1 hσ2
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ l))]
    have htriv := htriv_lb σ hσ1 hσ2
    have hrest : -(∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, |cχ χ|) ≤
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ l), Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
      rw [← sum_neg_distrib]
      have hbij : ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ l), Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          ∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, Real.log ‖LSeries (fun n : ℕ => χ.1 n) (σ : ℂ)‖ := by
        symm
        refine Finset.sum_bij (fun χ _ => χ.1) (fun χ _ => mem_erase.mpr ⟨χ.2, mem_univ _⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun χ hχ => ⟨⟨χ, (mem_erase.mp hχ).1⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hbij]
      exact sum_le_sum fun χ _ => (neg_abs_le (cχ χ)).trans (hcχ χ σ hσ1 hσ2)
    dsimp [C_char]
    linarith
  -- Step 3: Relate `∑_χ log ‖LSeries χ σ‖` to `∑_{p ≡ 1 (mod l)} 1 / p^σ`
  have hprime_tsum_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (1 / (σ - 1)) - (C_char / ((l - 1 : ℕ) : ℝ) + 2) ≤
        ∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0 := by
    intro σ hσ1 hσ2
    have hre : 1 < (σ : ℂ).re := by simpa using hσ1
    -- For each `χ`, `Real.log ‖LSeries χ σ‖ = (LSeries (fun n => χ n * Λ n / log n) σ).re`
    have hlog_eq (χ : DirichletCharacter ℂ l) :
        Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          (LSeries (fun n : ℕ => χ n * (Λ n : ℂ) / (Real.log n : ℂ)) (σ : ℂ)).re := by
      rw [← DirichletCharacter.LSeries_eq_exp_LSeries χ hre, Complex.norm_exp, Real.log_exp]
    have hsumm_term (χ : DirichletCharacter ℂ l) :
        Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ) / (Real.log n : ℂ)) (σ : ℂ) n) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
        have h := Real.summable_nat_rpow_inv.mpr hσ1
        exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
      refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-σ)) h1 fun n => ?_
      by_cases hn : n = 0
      · simp [hn]; exact Real.rpow_nonneg le_rfl _
      · by_cases hn1 : n = 1
        · simp [hn1]
        · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hΛ_le : |Λ n| ≤ Real.log (n : ℝ) := by
            rw [abs_of_nonneg vonMangoldt_nonneg]; exact vonMangoldt_le_log
          have hdiv_le : ‖χ n‖ * |Λ n| / |Real.log (n : ℝ)| ≤ 1 := by
            rw [abs_of_pos hlog_pos, div_le_one hlog_pos]
            calc ‖χ n‖ * |Λ n| ≤ 1 * Real.log (n : ℝ) :=
                  mul_le_mul (χ.norm_le_one _) hΛ_le (abs_nonneg _) zero_le_one
              _ = Real.log (n : ℝ) := one_mul _
          have hden : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [hden, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
          calc ‖χ n‖ * |Λ n| / |Real.log (n : ℝ)| * ((n : ℝ) ^ σ)⁻¹
              ≤ 1 * ((n : ℝ) ^ σ)⁻¹ := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
            _ = ((n : ℝ) ^ σ)⁻¹ := one_mul _
    -- Sum over `χ`
    have hsum_orth :
        ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          ((l - 1 : ℕ) : ℝ) * ∑' n : ℕ,
            if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0 := by
      simp_rw [hlog_eq, LSeries]
      rw [← Complex.re_sum, ← Summable.tsum_finsetSum (fun χ _ => hsumm_term χ)]
      have hinner (n : ℕ) :
          ∑ χ : DirichletCharacter ℂ l,
            LSeries.term (fun m : ℕ => χ m * (Λ m : ℂ) / (Real.log m : ℂ)) (σ : ℂ) n =
          ((((l - 1 : ℕ) : ℝ) * (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) : ℝ) : ℂ) := by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [LSeries.term_of_ne_zero hn]
          have hpull : ∑ χ : DirichletCharacter ℂ l,
              (χ n * (Λ n : ℂ) / (Real.log n : ℂ)) / (n : ℂ) ^ (σ : ℂ) =
              (∑ χ : DirichletCharacter ℂ l, χ n) *
                (((Λ n : ℂ) / (Real.log n : ℂ)) / (n : ℂ) ^ (σ : ℂ)) := by
            rw [sum_mul]; refine sum_congr rfl fun χ _ => by ring
          rw [hpull, DirichletCharacter.sum_characters_eq ℂ (n : ZMod l), hl_tot]
          have hmod_iff : (n : ZMod l) = 1 ↔ n % l = 1 := by
            rw [show (1 : ZMod l) = ((1 : ℕ) : ZMod l) by simp, ZMod.natCast_eq_natCast_iff',
              Nat.mod_eq_of_lt hl.one_lt]
          by_cases hm : n % l = 1
          · rw [if_pos (hmod_iff.mpr hm), if_pos hm]
            rw [← Complex.ofReal_natCast (n := n), ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              Real.rpow_neg (Nat.cast_nonneg n)]
            push_cast
            ring
          · rw [if_neg (mt hmod_iff.mp hm), if_neg hm]; simp
      simp_rw [hinner]
      rw [← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_left]
    -- Split `n` into primes and prime powers `p^k` (`k ≥ 2`)
    have hsplit_pp :
        (∑' n : ℕ, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) ≤
          (∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) + 2 := by
      have hf_summ : Summable (fun n : ℕ =>
          if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
          have h := Real.summable_nat_rpow_inv.mpr hσ1
          exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        refine Summable.of_nonneg_of_le (fun n => by
          split_ifs
          · by_cases hn : n ≤ 1
            · interval_cases n <;> simp
            · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) (by positivity)
          · exact le_rfl) (fun n => ?_) h1
        split_ifs
        · by_cases hn : n ≤ 1
          · interval_cases n
            · simp; positivity
            · simp
          · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            calc (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ)
                ≤ 1 * (n : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right
                    ((div_le_one hlog_pos).mpr vonMangoldt_le_log) (by positivity)
              _ = (n : ℝ) ^ (-σ) := one_mul _
        · positivity
      have hp_summ : Summable (fun p : ℕ =>
          if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
          have h := Real.summable_nat_rpow_inv.mpr hσ1
          exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        exact Summable.of_nonneg_of_le
          (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _) h1
      -- Bound every finite sum over `n ∈ range N` by prime part + non-prime-power tail `≤ 2`
      apply hf_summ.tsum_le_of_sum_range_le
      intro N
      let S1 := (range N).filter Nat.Prime
      let S2 := (range N).filter (fun n => ¬ n.Prime)
      have hpart : (∑ n ∈ range N, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) =
          (∑ n ∈ S1, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) +
          (∑ n ∈ S2, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) :=
        (sum_filter_add_sum_filter_not (range N) Nat.Prime _).symm
      rw [hpart]
      apply add_le_add
      · -- Prime terms `n ∈ S1`
        have h1 : ∑ n ∈ S1, (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) =
            ∑ p ∈ S1, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0 := by
          refine sum_congr rfl fun n hn => ?_
          have hnpr : n.Prime := (mem_filter.mp hn).2
          have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hnpr.one_lt)).ne'
          by_cases hm : n % l = 1
          · rw [if_pos hm, if_pos ⟨hnpr, hm⟩, vonMangoldt_apply_prime hnpr, div_self hlog_ne, one_mul]
          · rw [if_neg hm, if_neg (by tauto)]
        rw [h1]
        exact hp_summ.sum_le_tsum S1 fun p _ => by split_ifs <;> positivity
      · -- Non-prime prime powers `p^k` (`k ≥ 2`)
        have hpp_le : ∀ n ∈ S2,
            (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) ≤
              if IsPrimePow n ∧ ¬ n.Prime then (n : ℝ) ^ (-(1 : ℝ)) else 0 := by
          intro n hn
          have hnp : ¬ n.Prime := (mem_filter.mp hn).2
          by_cases hpp : IsPrimePow n
          · simp only [hpp, hnp, not_false_eq_true, and_self, ↓reduceIte]
            split_ifs
            · have hn2 : 2 ≤ n := hpp.two_le
              have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
              calc (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ)
                  ≤ 1 * (n : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right
                      ((div_le_one hlog_pos).mpr vonMangoldt_le_log) (by positivity)
                _ = (n : ℝ) ^ (-σ) := one_mul _
                _ ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
            · positivity
          · simp only [hpp, false_and, ↓reduceIte]
            split_ifs
            · rw [vonMangoldt_eq_zero_iff.mpr hpp]; simp
            · exact le_rfl
        have hS2_le : ∑ n ∈ S2, (if IsPrimePow n ∧ ¬ n.Prime then (n : ℝ) ^ (-(1 : ℝ)) else 0) ≤ 2 := by
          -- Every non-prime prime power `n < N` is `p ^ (k + 2)` with `p < N`, `k < N`
          have hsub : S2.filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
              ((Nat.primesBelow N) ×ˢ (range N)).image (fun pk : ℕ × ℕ => pk.1 ^ (pk.2 + 2)) := by
            intro n hn
            obtain ⟨hnS2, hpp, hnp⟩ := mem_filter.mp hn
            have hnN : n < N := mem_range.mp (mem_filter.mp hnS2).1
            rw [isPrimePow_nat_iff] at hpp
            obtain ⟨p, k, hp, hk, rfl⟩ := hpp
            have hk2 : 2 ≤ k := by
              by_contra! hlt
              have hk1 : k = 1 := by omega
              subst hk1; exact hnp (by simpa using hp)
            refine mem_image.mpr ⟨(p, k - 2), mem_product.mpr ⟨Nat.mem_primesBelow.mpr ⟨?_, hp⟩,
              mem_range.mpr ?_⟩, by congr 1; omega⟩
            · exact lt_of_le_of_lt (Nat.le_self_pow (by omega) p) hnN
            · have h2k : k < 2 ^ k := Nat.lt_two_pow_self
              have hpk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
              omega
          rw [← sum_filter]
          calc ∑ n ∈ S2.filter (fun n => IsPrimePow n ∧ ¬ n.Prime), (n : ℝ) ^ (-(1 : ℝ))
              ≤ ∑ n ∈ ((Nat.primesBelow N) ×ˢ (range N)).image (fun pk : ℕ × ℕ => pk.1 ^ (pk.2 + 2)),
                  (n : ℝ) ^ (-(1 : ℝ)) :=
                sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ ≤ ∑ pk ∈ (Nat.primesBelow N) ×ˢ (range N),
                  (((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) ^ (-(1 : ℝ))) :=
                sum_image_le_of_nonneg (f := fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) fun _ _ => by positivity
            _ = ∑ p ∈ Nat.primesBelow N, ∑ k ∈ range N, ((p : ℝ)⁻¹ ^ (k + 2)) := by
                rw [sum_product]
                refine sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
                rw [Real.rpow_neg_one, Nat.cast_pow, inv_pow]
            _ ≤ ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
                refine sum_le_sum fun p hp => ?_
                have hpr := Nat.prime_of_mem_primesBelow hp
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
                have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
                have hshift : ∑ k ∈ range N, ((p : ℝ)⁻¹) ^ (k + 2) =
                    ((p : ℝ)⁻¹) ^ 2 * ∑ k ∈ range N, ((p : ℝ)⁻¹) ^ k := by
                  rw [mul_sum]; refine sum_congr rfl fun k _ => by rw [pow_add]; ring
                rw [hshift, geom_sum_eq hp_inv_lt.ne]
                have h1 : (1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
                  div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) N])
                    (by linarith)
                have h2 : (((p : ℝ)⁻¹) ^ N - 1) / ((p : ℝ)⁻¹ - 1) =
                    (1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹) := by
                  rw [← neg_div_neg_eq]; congr 1 <;> ring
                rw [h2]
                calc ((p : ℝ)⁻¹) ^ 2 * ((1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹))
                    ≤ ((p : ℝ)⁻¹) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
                  _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                      field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
            _ ≤ ∑ m ∈ Icc 2 (N + 2), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
                apply sum_le_sum_of_subset_of_nonneg
                · intro p hp
                  obtain ⟨hpN, hpr⟩ := Nat.mem_primesBelow.mp hp
                  exact mem_Icc.mpr ⟨hpr.two_le, by omega⟩
                · intro m hm _
                  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
                  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
                  positivity
            _ ≤ 2 := by
                have htel : ∀ M : ℕ, 2 ≤ M →
                    ∑ m ∈ Icc 2 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
                  intro M hM
                  induction M, hM using Nat.le_induction with
                  | base => norm_num
                  | succ k hk ih =>
                    rw [show Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) by
                      ext m; simp only [mem_Icc, mem_insert]; omega]
                    rw [sum_insert (by simp), ih]
                    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
                    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                    push_cast; field_simp [hk0, hk1]; ring
                rw [htel (N + 2) (by omega)]
                have : (0 : ℝ) ≤ 1 / ((N + 2 : ℕ) : ℝ) := by positivity
                linarith
        exact (sum_le_sum hpp_le).trans hS2_le
    have h1 := hsum_log_lb σ hσ1 hσ2
    rw [hsum_orth] at h1
    have h2 : (Real.log (1 / (σ - 1)) - C_char) / ((l - 1 : ℕ) : ℝ) ≤
        ∑' n : ℕ, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0 :=
      (div_le_iff₀' hd_pos).mpr h1
    have h3 : (Real.log (1 / (σ - 1)) - C_char) / ((l - 1 : ℕ) : ℝ) =
        (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (1 / (σ - 1)) - C_char / ((l - 1 : ℕ) : ℝ) := by ring
    linarith [h2, h3, hsplit_pp]
  -- Step 4: Set `σ = 1 + 1 / log U` and bound tail `p > U` via `sum_prime_log_div_rpow_le`
  refine ⟨C_char / ((l - 1 : ℕ) : ℝ) + 14, fun U hU => ?_⟩
  have hlogU_gt1 : 1 < Real.log U := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (he.trans_le hU)
  let σ : ℝ := 1 + 1 / Real.log U
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / Real.log U by positivity]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have : 1 / Real.log U ≤ 1 := (div_le_one (by linarith)).mpr hlogU_gt1.le
    linarith
  have hσ_sub : 1 / (σ - 1) = Real.log U := by
    dsimp [σ]; field_simp [(by linarith : Real.log U ≠ 0)]; ring
  have hlb := hprime_tsum_lb σ hσ1 hσ2
  rw [hσ_sub] at hlb
  -- Every finite sum of `1_{p prime, p ≡ 1 (l)} p^{-σ}` is bounded by `∑_{p ≤ U, p ≡ 1(l)} 1/p + 12`
  have hp_summ : Summable (fun p : ℕ =>
      if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      have h := Real.summable_nat_rpow_inv.mpr hσ1
      exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
    exact Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _) h1
  have htsum_ub : (∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) ≤
      (∑ p ∈ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1), (1 : ℝ) / (p : ℝ)) + 12 := by
    apply hp_summ.tsum_le_of_sum_range_le
    intro N
    let F := (range N).filter (fun p => p.Prime ∧ p % l = 1)
    have hrew : ∑ p ∈ range N, (if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) =
        ∑ p ∈ F, (p : ℝ) ^ (-σ) := (sum_filter _ _).symm
    rw [hrew]
    let F_lo := F.filter (fun p => p ≤ ⌊U⌋₊)
    let F_hi := F.filter (fun p => ¬ p ≤ ⌊U⌋₊)
    rw [← sum_filter_add_sum_filter_not F (fun p => p ≤ ⌊U⌋₊)]
    apply add_le_add
    · -- `p ≤ U`: `p^(-σ) ≤ 1 / p`
      have hle_lo : ∑ p ∈ F_lo, (p : ℝ) ^ (-σ) ≤ ∑ p ∈ F_lo, (1 : ℝ) / (p : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2.1
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by linarith)
      have hsub : F_lo ⊆ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1) := by
        intro p hp
        obtain ⟨hpF, hple⟩ := mem_filter.mp hp
        obtain ⟨_, hpr, hmod⟩ := mem_filter.mp hpF
        exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hple, hpr⟩, hmod⟩
      exact hle_lo.trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    · -- `p > U`: `p^(-σ) ≤ (log p / p^σ) / log U`, summed `≤ 12`
      have hhi_pr : ∀ p ∈ F_hi, p.Prime := fun p hp =>
        (mem_filter.mp (mem_filter.mp hp).1).2.1
      have hhi_le : ∀ p ∈ F_hi,
          (p : ℝ) ^ (-σ) ≤ (Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := by
        intro p hp
        have hgt : U < (p : ℝ) := by
          have h1 : ⌊U⌋₊ < p := by have := (mem_filter.mp hp).2; omega
          exact (Nat.lt_floor_add_one U).trans_le (by exact_mod_cast h1)
        have hlog_ge : Real.log U ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hgt.le
        rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
        rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hlog_ge (by positivity)
      calc ∑ p ∈ F_hi, (p : ℝ) ^ (-σ)
          ≤ ∑ p ∈ F_hi, (Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := sum_le_sum hhi_le
        _ = (∑ p ∈ F_hi, Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := (sum_div ..).symm
        _ ≤ (12 / (σ - 1)) / Real.log U :=
            div_le_div_of_nonneg_right (sum_prime_log_div_rpow_le hσ1 hσ2 F_hi hhi_pr) (by linarith)
        _ = 12 := by
            have : σ - 1 = 1 / Real.log U := by dsimp [σ]; ring
            rw [this]; field_simp [(by linarith : Real.log U ≠ 0)]
  linarith

end MertensAP

section RankinSieve

/-- Expanding a finite product `∏_{p ∈ S} (1 + f p)` over subsets `T ⊆ S`. -/
private lemma prod_one_add_eq_sum_powerset {S : Finset ℕ} (f : ℕ → ℝ) :
    ∏ p ∈ S, (1 + f p) = ∑ T ∈ S.powerset, ∏ p ∈ T, f p := by
  have h : ∏ p ∈ S, (1 + f p) = ∏ p ∈ S, (f p + 1) := prod_congr rfl fun _ _ => add_comm _ _
  rw [h, Finset.prod_add f (fun _ => (1 : ℝ)) S]
  refine sum_congr rfl fun T _ => by simp

set_option maxHeartbeats 800000 in
/-- Truncated squarefree sieve-sum lower bound via Rankin's trick and Mertens in AP. -/
theorem rankin_sieve_sum_lower {l : ℕ} (hl : l.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Z : ℕ), 10 ≤ Z → ∀ (Bad : Finset ℕ),
      (c * Real.log (Z : ℝ)) /
        (∏ r ∈ Bad.filter (fun r => r.Prime ∧ r % l = 1), (1 + ((l - 1 : ℕ) : ℝ) / (r : ℝ))) ≤
      ∑ m ∈ (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % l = 1 ∧ r ∉ Bad),
        ∏ r ∈ m.primeFactors, (((l - 1 : ℕ) : ℝ) / (r : ℝ)) := by
  obtain ⟨C_mert, hMert⟩ := mertens_ap_lower hl
  let d : ℕ := l - 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := hl.two_le; dsimp [d]; exact_mod_cast (by omega : 0 < l - 1)
  -- Choose `α = 1 / (20 * d + 1)` so `e^(6 * e * d + ...) * Z^(-1/(α log Z)) ≤ 1/2`
  let α : ℝ := 1 / (24 * (d : ℝ) + 1)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := hl.two_le; omega)
    linarith
  -- Constant `C_sq = d^2` bounds `∑_{r prime} (d/r)^2 / 2`
  have hsq_sum : ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime) →
      ∑ r ∈ S, (((d : ℝ) / (r : ℝ)) ^ 2) / 2 ≤ (d : ℝ) ^ 2 := by
    intro S hS
    have hsub : S ⊆ Icc 1 (S.sup id + 1) := by
      intro r hr
      exact mem_Icc.mpr ⟨(hS r hr).pos, Nat.le_succ_of_le (le_sup (f := id) hr)⟩
    have h2 : ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 := by
      calc ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ^ 2
          ≤ ∑ r ∈ Icc 1 (S.sup id + 1), (1 : ℝ) / (r : ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 := by
            have htel : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
              intro n hn
              induction n, hn using Nat.le_induction with
              | base => norm_num
              | succ t ht ih =>
                rw [show Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) by
                  ext m; simp only [mem_Icc, mem_insert]; omega]
                rw [sum_insert (by simp)]
                have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
                have hstep : 1 / ((t + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ) := by
                  push_cast
                  rw [div_sub_div _ _ ht0.ne' (by positivity)]
                  have : (1 : ℝ) * (t + 1) - t * 1 = 1 := by ring
                  rw [this]; gcongr; nlinarith
                linarith
            have := htel (S.sup id + 1) (by omega)
            have : (0 : ℝ) ≤ 1 / ((S.sup id + 1 : ℕ) : ℝ) := by positivity
            linarith
    calc ∑ r ∈ S, (((d : ℝ) / (r : ℝ)) ^ 2) / 2
        = ((d : ℝ) ^ 2 / 2) * ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
      _ ≤ ((d : ℝ) ^ 2 / 2) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (d : ℝ) ^ 2 := by ring
  -- Pick `Z₀` large enough that `(Z : ℝ)^α ≥ 3` and `Real.log ((Z : ℝ)^α) ≥ 1`
  let Z₀ : ℕ := max 10 (⌈Real.exp (2 / α)⌉₊ + 1)
  have hc_pos : 0 < min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
      (1 / Real.log (Z₀ : ℝ)) := by
    have hZ0 : (10 : ℝ) ≤ Z₀ := by exact_mod_cast le_max_left 10 _
    have hlogZ0 : 0 < Real.log (Z₀ : ℝ) := Real.log_pos (by linarith)
    exact lt_min (by positivity) (by positivity)
  refine ⟨min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
    (1 / Real.log (Z₀ : ℝ)), hc_pos, fun Z hZ10 Bad => ?_⟩
  let D : ℝ := ∏ r ∈ Bad.filter (fun r => r.Prime ∧ r % l = 1), (1 + (d : ℝ) / (r : ℝ))
  have hD_ge1 : 1 ≤ D := one_le_prod fun r _ => by
    linarith [show (0 : ℝ) ≤ (d : ℝ) / (r : ℝ) by positivity]
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  let S_trunc := (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % l = 1 ∧ r ∉ Bad)
  have h1_mem : 1 ∈ S_trunc := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one, by simp⟩
  have hS_ge1 : (1 : ℝ) ≤ ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) := by
    calc (1 : ℝ) = ∏ r ∈ (1 : ℕ).primeFactors, ((d : ℝ) / (r : ℝ)) := by simp
      _ ≤ ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) :=
          single_le_sum (f := fun m : ℕ => ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)))
            (fun m _ => prod_nonneg fun r _ => by positivity) h1_mem
  by_cases hZ_small : Z < Z₀
  · -- Small `Z < Z₀`: trivial since `1 ∈ S_trunc` gives RHS `≥ 1` and LHS `≤ 1`
    have hlog_le : Real.log (Z : ℝ) ≤ Real.log (Z₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Z)) (by exact_mod_cast hZ_small.le)
    have hZ0 : (10 : ℝ) ≤ Z₀ := by exact_mod_cast le_max_left 10 _
    have hlogZ0 : 0 < Real.log (Z₀ : ℝ) := Real.log_pos (by linarith)
    have hmin_le : min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
        (1 / Real.log (Z₀ : ℝ)) ≤ 1 / Real.log (Z₀ : ℝ) := min_le_right _ _
    have hnum_le1 : min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
        (1 / Real.log (Z₀ : ℝ)) * Real.log (Z : ℝ) ≤ 1 := by
      calc _ ≤ (1 / Real.log (Z₀ : ℝ)) * Real.log (Z₀ : ℝ) :=
            mul_le_mul hmin_le hlog_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z)))
              (by positivity)
        _ = 1 := by field_simp [hlogZ0.ne']
    have hdiv_le1 : (min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
        (1 / Real.log (Z₀ : ℝ)) * Real.log (Z : ℝ)) / D ≤ 1 := by
      rw [div_le_one hD_pos]; exact hnum_le1.trans hD_ge1
    exact hdiv_le1.trans hS_ge1
  · -- Large `Z ≥ Z₀`: Rankin's trick with `U = Z^α`
    push Not at hZ_small
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    let U : ℝ := (Z : ℝ) ^ α
    have hlogZ_ge : 2 / α ≤ Real.log (Z : ℝ) := by
      have h1 : Real.exp (2 / α) ≤ (Z₀ : ℝ) := by
        have hce : Real.exp (2 / α) ≤ (⌈Real.exp (2 / α)⌉₊ : ℝ) := Nat.le_ceil _
        have hle : (⌈Real.exp (2 / α)⌉₊ : ℝ) ≤ Z₀ := by
          exact_mod_cast (Nat.le_succ _).trans (le_max_right 10 _)
        linarith
      have h2 : Real.exp (2 / α) ≤ (Z : ℝ) := h1.trans (by exact_mod_cast hZ_small)
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    have hlogU_eq : Real.log U = α * Real.log (Z : ℝ) := by
      dsimp [U]; rw [Real.log_rpow hZ_pos]
    have hlogU_ge2 : 2 ≤ Real.log U := by
      rw [hlogU_eq]
      have := (div_le_iff₀' hα_pos).mp hlogZ_ge
      linarith
    have hU_ge3 : 3 ≤ U := by
      have he2 : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      calc (3 : ℝ) ≤ Real.exp 2 := he2
        _ ≤ Real.exp (Real.log U) := Real.exp_le_exp.mpr hlogU_ge2
        _ = U := Real.exp_log (by dsimp [U]; positivity)
    let Pr : Finset ℕ := (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun r => r % l = 1 ∧ r ∉ Bad)
    let P_full : ℝ := ∏ r ∈ Pr, (1 + (d : ℝ) / (r : ℝ))
    have hP_pos : 0 < P_full := prod_pos fun r _ => by positivity
    -- Expand `P_full` as sum over `T ∈ Pr.powerset`, split into `∏ T ≤ Z` and `∏ T > Z`
    have hP_exp : P_full = ∑ T ∈ Pr.powerset, ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) :=
      prod_one_add_eq_sum_powerset _
    let PS_le := Pr.powerset.filter (fun T => ∏ r ∈ T, r ≤ Z)
    let PS_gt := Pr.powerset.filter (fun T => ¬ ∏ r ∈ T, r ≤ Z)
    have hPS_le_le_S : ∑ T ∈ PS_le, ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) ≤
        ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) := by
      -- Map `T ↦ ∏ r ∈ T, r` is injective into `S_trunc`
      have hmap : ∀ T ∈ PS_le, (∏ r ∈ T, r) ∈ S_trunc := by
        intro T hT
        obtain ⟨hTsub, hprod_le⟩ := mem_filter.mp hT
        have hTPr : T ⊆ Pr := mem_powerset.mp hTsub
        have hTprime : ∀ r ∈ T, r.Prime := fun r hr =>
          Nat.prime_of_mem_primesBelow (mem_filter.mp (hTPr hr)).1
        have hprod_pos : 0 < ∏ r ∈ T, r := prod_pos fun r hr => (hTprime r hr).pos
        have hsq : Squarefree (∏ r ∈ T, r) := by
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p hp hp2
          -- If `p^2 ∣ ∏ T`, since `T` is a set of distinct primes, impossible
          have hpT : p ∈ T := by
            have hd : p ∣ ∏ r ∈ T, r := (dvd_mul_left p p).trans hp2
            obtain ⟨r, hrT, hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
            exact (Nat.prime_dvd_prime_iff_eq hp (hTprime r hrT)).mp hpr ▸ hrT
          rw [← mul_prod_erase T (fun r => r) hpT] at hp2
          have hp_er : p ∣ ∏ r ∈ T.erase p, r := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2
          obtain ⟨r, hr_er, hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hp_er
          have hne : r ≠ p := (mem_erase.mp hr_er).1
          have hrpr : r.Prime := hTprime r (mem_erase.mp hr_er).2
          exact hne ((Nat.prime_dvd_prime_iff_eq hp hrpr).mp hpr).symm
        have hpf : (∏ r ∈ T, r).primeFactors = T := by
          ext r
          rw [Nat.mem_primeFactors_of_ne_zero hprod_pos.ne']
          constructor
          · rintro ⟨hr, hdvd⟩
            obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hdvd
            exact (Nat.prime_dvd_prime_iff_eq hr (hTprime q hqT)).mp hrq ▸ hqT
          · intro hrT
            exact ⟨hTprime r hrT, dvd_prod_of_mem id hrT⟩
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hprod_pos, hprod_le⟩, hsq, ?_⟩
        rw [hpf]
        intro r hrT
        exact (mem_filter.mp (hTPr hrT)).2
      have hinj : Set.InjOn (fun T : Finset ℕ => ∏ r ∈ T, r) (PS_le : Set (Finset ℕ)) := by
        intro T1 hT1 T2 hT2 heq
        have hpf_eq : ∀ T ∈ PS_le, (∏ r ∈ T, r).primeFactors = T := fun T hT => by
          have hTPr : T ⊆ Pr := mem_powerset.mp (mem_filter.mp hT).1
          have hTprime : ∀ r ∈ T, r.Prime := fun r hr =>
            Nat.prime_of_mem_primesBelow (mem_filter.mp (hTPr hr)).1
          have hpos : 0 < ∏ r ∈ T, r := prod_pos fun r hr => (hTprime r hr).pos
          ext r
          rw [Nat.mem_primeFactors_of_ne_zero hpos.ne']
          constructor
          · rintro ⟨hr, hdvd⟩
            obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hdvd
            exact (Nat.prime_dvd_prime_iff_eq hr (hTprime q hqT)).mp hrq ▸ hqT
          · intro hrT; exact ⟨hTprime r hrT, dvd_prod_of_mem id hrT⟩
        dsimp only at heq
        rw [← hpf_eq T1 hT1, ← hpf_eq T2 hT2, heq]
      have hpf_id : ∀ T ∈ PS_le, (∏ r ∈ T, r).primeFactors = T := fun T hT => by
        have hTPr : T ⊆ Pr := mem_powerset.mp (mem_filter.mp hT).1
        have hTprime : ∀ r ∈ T, r.Prime := fun r hr =>
          Nat.prime_of_mem_primesBelow (mem_filter.mp (hTPr hr)).1
        have hpos : 0 < ∏ r ∈ T, r := prod_pos fun r hr => (hTprime r hr).pos
        ext r
        rw [Nat.mem_primeFactors_of_ne_zero hpos.ne']
        constructor
        · rintro ⟨hr, hdvd⟩
          obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hdvd
          exact (Nat.prime_dvd_prime_iff_eq hr (hTprime q hqT)).mp hrq ▸ hqT
        · intro hrT; exact ⟨hTprime r hrT, dvd_prod_of_mem id hrT⟩
      calc ∑ T ∈ PS_le, ∏ r ∈ T, ((d : ℝ) / (r : ℝ))
          = ∑ T ∈ PS_le, ∏ r ∈ (∏ q ∈ T, q).primeFactors, ((d : ℝ) / (r : ℝ)) :=
            sum_congr rfl fun T hT => by rw [hpf_id T hT]
        _ = ∑ m ∈ PS_le.image (fun T => ∏ r ∈ T, r), ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) :=
            (Finset.sum_image (f := fun m : ℕ => ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ))) hinj).symm
        _ ≤ ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) fun _ _ _ =>
              prod_nonneg fun _ _ => by positivity
    -- Rankin tail bound: `∑ T ∈ PS_gt, ... ≤ (1 / 2) * P_full`
    let σ : ℝ := 1 / Real.log U
    have hσ_pos : 0 < σ := by dsimp [σ]; exact div_pos zero_lt_one (by linarith)
    have htail : ∑ T ∈ PS_gt, ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) ≤ (1 / 2 : ℝ) * P_full := by
      have hterm_le : ∀ T ∈ PS_gt,
          ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) ≤
            (Z : ℝ) ^ (-σ) * ∏ r ∈ T, (((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) := by
        intro T hT
        have hgt : Z < ∏ r ∈ T, r := by have := (mem_filter.mp hT).2; omega
        have hTPr : T ⊆ Pr := mem_powerset.mp (mem_filter.mp hT).1
        have hprod_ge : (Z : ℝ) ≤ ((∏ r ∈ T, r : ℕ) : ℝ) := by exact_mod_cast hgt.le
        have hpow_ge : (1 : ℝ) ≤ (Z : ℝ) ^ (-σ) * (((∏ r ∈ T, r : ℕ) : ℝ) ^ σ) := by
          rw [Real.rpow_neg hZ_pos.le, inv_mul_eq_div, one_le_div (by positivity)]
          exact Real.rpow_le_rpow hZ_pos.le hprod_ge hσ_pos.le
        have hprod_rpow : (((∏ r ∈ T, r : ℕ) : ℝ) ^ σ) = ∏ r ∈ T, (r : ℝ) ^ σ := by
          rw [Nat.cast_prod, Real.finsetProd_rpow T _ (fun r _ => Nat.cast_nonneg r)]
        rw [prod_mul_distrib, ← hprod_rpow]
        calc ∏ r ∈ T, ((d : ℝ) / (r : ℝ))
            = 1 * ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) := (one_mul _).symm
          _ ≤ ((Z : ℝ) ^ (-σ) * ((∏ r ∈ T, r : ℕ) : ℝ) ^ σ) * ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow_ge (prod_nonneg fun _ _ => by positivity)
          _ = (Z : ℝ) ^ (-σ) * ((∏ r ∈ T, ((d : ℝ) / (r : ℝ))) * ((∏ r ∈ T, r : ℕ) : ℝ) ^ σ) := by ring
      have hratio : (∏ r ∈ Pr, (1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ)) / P_full ≤
          Real.exp (24 * (d : ℝ)) := by
        dsimp [P_full]
        rw [← prod_div_distrib]
        have hfac : ∀ r ∈ Pr,
            (1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) / (1 + (d : ℝ) / (r : ℝ)) ≤
              Real.exp (3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ))) := by
          intro r hr
          have hrm := Nat.mem_primesBelow.mp (mem_filter.mp hr).1
          have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hrm.2.pos
          have hr_le : (r : ℝ) ≤ U := by
            have : r ≤ ⌊U⌋₊ := by omega
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
          have hσlog : σ * Real.log (r : ℝ) ≤ 1 := by
            dsimp [σ]
            rw [one_div_mul_eq_div, div_le_one (by linarith)]
            exact Real.log_le_log hr_pos hr_le
          have hr_sub : (r : ℝ) ^ σ - 1 ≤ 3 * σ * Real.log (r : ℝ) := by
            rw [Real.rpow_def_of_pos hr_pos, mul_comm (Real.log (r : ℝ)) σ]
            set t := σ * Real.log (r : ℝ)
            have ht_nn : 0 ≤ t := mul_nonneg hσ_pos.le (Real.log_nonneg (by exact_mod_cast hrm.2.one_lt.le))
            have h2 : Real.exp t - 1 ≤ t * Real.exp t := by
              have h1t : 1 - t ≤ (Real.exp t)⁻¹ := by
                have := Real.add_one_le_exp (-t)
                rw [Real.exp_neg] at this
                linarith
              have hexp_pos : 0 < Real.exp t := Real.exp_pos t
              have h3 : (1 - t) * Real.exp t ≤ 1 := by
                have := mul_le_mul_of_nonneg_right h1t hexp_pos.le
                rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
              linarith
            have h3 : Real.exp t ≤ 3 :=
              (Real.exp_le_exp.mpr hσlog).trans (by linarith [Real.exp_one_lt_d9])
            nlinarith
          have h1 : (1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) / (1 + (d : ℝ) / (r : ℝ)) ≤
              1 + ((d : ℝ) / (r : ℝ)) * ((r : ℝ) ^ σ - 1) := by
            rw [div_le_iff₀ (by positivity)]
            have : (0 : ℝ) ≤ ((d : ℝ) / (r : ℝ)) ^ 2 * ((r : ℝ) ^ σ - 1) := by
              have : 1 ≤ (r : ℝ) ^ σ := Real.one_le_rpow (by exact_mod_cast hrm.2.one_lt.le) hσ_pos.le
              exact mul_nonneg (sq_nonneg _) (by linarith)
            nlinarith
          have h2 : 1 + ((d : ℝ) / (r : ℝ)) * ((r : ℝ) ^ σ - 1) ≤
              1 + 3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_left hr_sub (show (0 : ℝ) ≤ (d : ℝ) / (r : ℝ) by positivity)
            have heq : (d : ℝ) / (r : ℝ) * (3 * σ * Real.log (r : ℝ)) =
                3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ)) := by ring
            linarith
          exact (h1.trans h2).trans (by linarith [Real.add_one_le_exp (3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ)))])
        calc ∏ r ∈ Pr, ((1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) / (1 + (d : ℝ) / (r : ℝ)))
            ≤ ∏ r ∈ Pr, Real.exp (3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ))) :=
              prod_le_prod (fun r _ => by positivity) hfac
          _ = Real.exp (∑ r ∈ Pr, 3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ))) :=
              (Real.exp_sum Pr _).symm
          _ ≤ Real.exp (24 * (d : ℝ)) := by
              apply Real.exp_le_exp.mpr
              rw [← mul_sum]
              have hsub : Pr ⊆ Nat.primesBelow (⌊U⌋₊ + 1) := filter_subset _ _
              have hch := sum_prime_log_div_le (by linarith : 1 ≤ U)
              have hsum_le : ∑ r ∈ Pr, Real.log (r : ℝ) / (r : ℝ) ≤ 6 * Real.log U + 3 :=
                (sum_le_sum_of_subset_of_nonneg hsub fun r hr _ =>
                  div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hr).one_lt.le))
                    (Nat.cast_nonneg _)).trans hch
              have hσ_mul : σ * (6 * Real.log U + 3) ≤ 8 := by
                dsimp [σ]
                rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
                linarith [hlogU_ge2]
              calc 3 * (d : ℝ) * σ * ∑ r ∈ Pr, Real.log (r : ℝ) / (r : ℝ)
                  ≤ 3 * (d : ℝ) * (σ * (6 * Real.log U + 3)) := by
                    rw [mul_assoc]
                    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le hσ_pos.le) (by positivity)
                _ ≤ 3 * (d : ℝ) * 8 := mul_le_mul_of_nonneg_left hσ_mul (by positivity)
                _ = 24 * (d : ℝ) := by ring
      have hZ_sig : (Z : ℝ) ^ (-σ) * Real.exp (24 * (d : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_def_of_pos hZ_pos, ← Real.exp_add]
        have hexp_eq : Real.log (Z : ℝ) * (-σ) + 24 * (d : ℝ) = -1 := by
          dsimp [σ]
          rw [hlogU_eq]
          have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
          have hlogZ_ne : Real.log (Z : ℝ) ≠ 0 := hlogZ_pos.ne'
          have h1 : Real.log (Z : ℝ) * (-(1 / (α * Real.log (Z : ℝ)))) = -(1 / α) := by
            field_simp [hα_pos.ne', hlogZ_ne]
          rw [h1]
          dsimp [α]
          field_simp [(by positivity : 24 * (d : ℝ) + 1 ≠ 0)]
          ring
        rw [hexp_eq, Real.exp_neg]
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
      calc ∑ T ∈ PS_gt, ∏ r ∈ T, ((d : ℝ) / (r : ℝ))
          ≤ ∑ T ∈ PS_gt, (Z : ℝ) ^ (-σ) * ∏ r ∈ T, (((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) :=
            sum_le_sum hterm_le
        _ = (Z : ℝ) ^ (-σ) * ∑ T ∈ PS_gt, ∏ r ∈ T, (((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) :=
            (mul_sum ..).symm
        _ ≤ (Z : ℝ) ^ (-σ) * ∑ T ∈ Pr.powerset, ∏ r ∈ T, (((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
              prod_nonneg fun _ _ => by positivity) (by positivity)
        _ = (Z : ℝ) ^ (-σ) * ∏ r ∈ Pr, (1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) := by
            rw [prod_one_add_eq_sum_powerset]
        _ = (Z : ℝ) ^ (-σ) * ((∏ r ∈ Pr, (1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ)) / P_full) * P_full := by
            field_simp [hP_pos.ne']
        _ ≤ ((Z : ℝ) ^ (-σ) * Real.exp (24 * (d : ℝ))) * P_full := by gcongr
        _ ≤ (1 / 2 : ℝ) * P_full := mul_le_mul_of_nonneg_right hZ_sig hP_pos.le
    have hS_ge_halfP : (1 / 2 : ℝ) * P_full ≤ ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) := by
      have hsplit : P_full = (∑ T ∈ PS_le, ∏ r ∈ T, ((d : ℝ) / (r : ℝ))) +
          (∑ T ∈ PS_gt, ∏ r ∈ T, ((d : ℝ) / (r : ℝ))) := by
        rw [hP_exp]; exact (sum_filter_add_sum_filter_not _ _ _).symm
      linarith
    -- Lower bound `P_full * D` using `mertens_ap_lower` and `log(1 + u) ≥ u - u^2 / 2`
    let Pr_all : Finset ℕ := (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun r => r % l = 1)
    have hP_mul_D : ∏ r ∈ Pr_all, (1 + (d : ℝ) / (r : ℝ)) ≤ P_full * D := by
      let Pr_bad := Pr_all.filter (fun r => r ∈ Bad)
      have hsplit : ∏ r ∈ Pr_all, (1 + (d : ℝ) / (r : ℝ)) =
          P_full * ∏ r ∈ Pr_bad, (1 + (d : ℝ) / (r : ℝ)) := by
        have hPr_eq : Pr_all.filter (fun r => ¬ r ∈ Bad) = Pr := by
          ext r; simp only [Pr_all, Pr, mem_filter]; tauto
        rw [← prod_filter_mul_prod_filter_not Pr_all (fun r => r ∈ Bad), hPr_eq, mul_comm]
      rw [hsplit]
      apply mul_le_mul_of_nonneg_left _ hP_pos.le
      have hsub_bad : Pr_bad ⊆ Bad.filter (fun r => r.Prime ∧ r % l = 1) := by
        intro r hr
        obtain ⟨hr_all, hr_bad⟩ := mem_filter.mp hr
        obtain ⟨hr_pr, hr_mod⟩ := mem_filter.mp hr_all
        exact mem_filter.mpr ⟨hr_bad, Nat.prime_of_mem_primesBelow hr_pr, hr_mod⟩
      have hle_D : ∏ r ∈ Pr_bad, (1 + (d : ℝ) / (r : ℝ)) ≤ D := by
        dsimp [D]
        rw [← Finset.prod_sdiff hsub_bad]
        have h1 : (1 : ℝ) ≤ ∏ r ∈ Bad.filter (fun r => r.Prime ∧ r % l = 1) \ Pr_bad,
            (1 + (d : ℝ) / (r : ℝ)) :=
          one_le_prod fun r _ => by linarith [show (0 : ℝ) ≤ (d : ℝ) / (r : ℝ) by positivity]
        have h2 : (0 : ℝ) ≤ ∏ r ∈ Pr_bad, (1 + (d : ℝ) / (r : ℝ)) :=
          prod_nonneg fun r _ => by positivity
        nlinarith
      exact hle_D
    have hprod_all_lb : Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * Real.log U ≤
        ∏ r ∈ Pr_all, (1 + (d : ℝ) / (r : ℝ)) := by
      have hlog_ge : ∀ r ∈ Pr_all,
          (d : ℝ) / (r : ℝ) - (((d : ℝ) / (r : ℝ)) ^ 2) / 2 ≤ Real.log (1 + (d : ℝ) / (r : ℝ)) := by
        intro r _
        set u := (d : ℝ) / (r : ℝ)
        have hu : 0 ≤ u := by positivity
        have hf_mono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - (t - t ^ 2 / 2)) (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact ((continuous_const.add continuous_id).continuousOn.log fun t ht => by
              dsimp; have : (0 : ℝ) ≤ t := ht; linarith).sub
              (continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2))
          · intro t ht
            have ht0 : 0 < t := by simpa [interior_Ici] using ht
            have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
              have := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith)
              simpa [one_div] using this
            have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
              have hd := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
              have hval : (1 : ℝ) - (2 : ℕ) * t ^ (2 - 1) / 2 = 1 - t := by norm_num
              exact hval ▸ hd
            exact (h1.sub h2).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht0 : 0 < t := by simpa [interior_Ici] using ht
            have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
              have := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith)
              simpa [one_div] using this
            have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
              have hd := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
              have hval : (1 : ℝ) - (2 : ℕ) * t ^ (2 - 1) / 2 = 1 - t := by norm_num
              exact hval ▸ hd
            have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t) - (t - t ^ 2 / 2))
                (1 / (1 + t) - (1 - t)) t := h1.sub h2
            rw [hd.deriv]
            have : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by
              field_simp [(by linarith : 1 + t ≠ 0)]; ring
            rw [this]; positivity
        have h0 := hf_mono (Set.self_mem_Ici) hu hu
        simp only [add_zero, Real.log_one, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] at h0
        linarith
      have hlog_prod : Real.log (∏ r ∈ Pr_all, (1 + (d : ℝ) / (r : ℝ))) =
          ∑ r ∈ Pr_all, Real.log (1 + (d : ℝ) / (r : ℝ)) :=
        Real.log_prod fun r _ => by positivity
      have hm := hMert U hU_ge3
      have hsq := hsq_sum Pr_all fun r hr => Nat.prime_of_mem_primesBelow (mem_filter.mp hr).1
      have hsum_d : Real.log (Real.log U) - (d : ℝ) * C_mert ≤ ∑ r ∈ Pr_all, (d : ℝ) / (r : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hm hd_pos.le
        rw [mul_sum] at hmul
        have hlhs : (d : ℝ) * (1 / (d : ℝ) * Real.log (Real.log U) - C_mert) =
            Real.log (Real.log U) - (d : ℝ) * C_mert := by
          field_simp [hd_pos.ne']
        have hrhs : ∑ r ∈ Pr_all, (d : ℝ) * (1 / (r : ℝ)) = ∑ r ∈ Pr_all, (d : ℝ) / (r : ℝ) :=
          sum_congr rfl fun r _ => by ring
        linarith
      have hlog_lb : Real.log (Real.log U) - (d : ℝ) * C_mert - (d : ℝ) ^ 2 ≤
          Real.log (∏ r ∈ Pr_all, (1 + (d : ℝ) / (r : ℝ))) := by
        rw [hlog_prod]
        calc Real.log (Real.log U) - (d : ℝ) * C_mert - (d : ℝ) ^ 2
            ≤ (∑ r ∈ Pr_all, (d : ℝ) / (r : ℝ)) - ∑ r ∈ Pr_all, (((d : ℝ) / (r : ℝ)) ^ 2) / 2 := by
              linarith
          _ = ∑ r ∈ Pr_all, ((d : ℝ) / (r : ℝ) - (((d : ℝ) / (r : ℝ)) ^ 2) / 2) :=
              (sum_sub_distrib ..).symm
          _ ≤ ∑ r ∈ Pr_all, Real.log (1 + (d : ℝ) / (r : ℝ)) := sum_le_sum hlog_ge
      have hexp := Real.exp_le_exp.mpr hlog_lb
      rw [Real.exp_log (prod_pos fun r _ => by positivity),
        show Real.log (Real.log U) - (d : ℝ) * C_mert - (d : ℝ) ^ 2 =
          (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) + Real.log (Real.log U) by ring,
        Real.exp_add, Real.exp_log (by linarith)] at hexp
      exact hexp
    have hP_lb : (Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * (α * Real.log (Z : ℝ))) / D ≤ P_full := by
      rw [div_le_iff₀ hD_pos, ← hlogU_eq]
      exact hprod_all_lb.trans hP_mul_D
    have hmin_le : min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
        (1 / Real.log (Z₀ : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α :=
      min_le_left _ _
    calc (min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
          (1 / Real.log (Z₀ : ℝ)) * Real.log (Z : ℝ)) / D
        ≤ (((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α) * Real.log (Z : ℝ)) / D := by
          gcongr
      _ = (1 / 2 : ℝ) * ((Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * (α * Real.log (Z : ℝ))) / D) := by
          ring
      _ ≤ (1 / 2 : ℝ) * P_full := mul_le_mul_of_nonneg_left hP_lb (by norm_num)
      _ ≤ ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) := hS_ge_halfP

end RankinSieve

end Erdos980Mertens

/-
# Cyclotomic Primary Elements, Stickelberger Factorization, and Eisenstein Reciprocity

For an odd prime `l` and `K = CyclotomicField l ℚ`, `R = 𝓞 K`:
1. Primary elements (`IsPrimary`): existence of `ζ^k * α` primary when `(ζ - 1) ∤ α`,
   and uniqueness up to `±1` for primary elements differing by a torsion unit.
2. `l`-th power residue symbol `powResSymb α 𝔭` and ideal extension `powResIdeal α 𝔞`.
3. Gauss sums `g_t` in `AdjoinRoot (Polynomial.cyclotomic p R)` for a degree-1 prime ideal `𝔭`:
   `Φ_𝔭 := g_1^l ∈ R`, `‖φ Φ_𝔭‖^2 = p^l`, `Φ_𝔭 ≡ -1 (mod l R)`, Stickelberger factorization,
   and Frobenius evaluation `powResIdeal Φ_𝔭 (span {q}) = powResSymb q 𝔭`.
4. Eisenstein Reciprocity (`eisenstein_reciprocity_deg1`) for primary `α ∈ R` whose ideal
   factors into degree-1 prime ideals coprime to `l * q`.
-/

namespace Erdos980Eisenstein

open Ideal NumberField RingOfIntegers Polynomial Finset
open scoped BigOperators Classical Pointwise









section Helpers















end Helpers

section PrimaryAndTorsion

variable {l : ℕ} [hl : Fact l.Prime]













end PrimaryAndTorsion

section PowerResidueSymbol

variable {l : ℕ} [hl : Fact l.Prime]



























end PowerResidueSymbol

section GaussSumAndStickelberger

variable {l : ℕ} [hl : Fact l.Prime]





end GaussSumAndStickelberger

section EisensteinReciprocity

variable {l : ℕ} [hl : Fact l.Prime]


end EisensteinReciprocity

end Erdos980Eisenstein

/-
# Ideal Class Representatives, Fundamental Cone Box Bounds, and Local Sieve Densities

For an odd prime `l` (`d = l - 1`, `K = CyclotomicField l ℚ`, `R = 𝓞 K`):
1. `exists_deg1_class_rep`: Every ideal class `C⁻¹ ∈ ClassGroup R` contains a nonzero integral
   ideal `𝔟` factoring exclusively into degree-1 prime ideals coprime to `(l)`.
2. `exists_deg1_prime_of_mod_eq_one`: Every rational prime `p ≡ 1 (mod l)` has a degree-1 prime
   ideal `𝔭` of norm `p` whose `l`-th power residue symbol tests `l`-th powers mod `p`.
3. `coordR` & `exists_primary_box_bound`: Every ideal `𝔭` of class `C` coprime to `(l)` yields a
   primary generator `α` of `𝔭 * 𝔟` whose `ℤ[ζ_l]` coordinates satisfy `|c_i| ≤ C_box * N(𝔭)^(1/d)`.
4. Local sieve densities:
   - `forbiddenPowRes l q w`: at most `q^d / l` residue classes mod `q` have `(α / (q))_l = w`.
   - `forbiddenSplit l r`: for `r ≡ 1 (mod l)`, exactly `(r - 1)^d` residue classes mod `r` are
     coprime to `(r)`.
-/

namespace Erdos980Box

open Ideal NumberField RingOfIntegers Polynomial Finset Filter Erdos980Eisenstein
open scoped BigOperators Classical nonZeroDivisors Topology

section CoordAndDegreeOnePrimes

variable (l : ℕ) [hl : Fact l.Prime]







end CoordAndDegreeOnePrimes

section IdealClassRepresentative

variable {l : ℕ} [hl : Fact l.Prime]





end IdealClassRepresentative

section PrimaryBoxBound

variable {l : ℕ} [hl : Fact l.Prime]


end PrimaryBoxBound

section LocalSieveDensities

variable (l : ℕ) [hl : Fact l.Prime]








end LocalSieveDensities

end Erdos980Box

/-
# Proof of Elliott's Tail Estimate for Prime Exponents (`Erdos980.erdos_980.R1.H2`)

Combines:
- `M1`: reduction of `H2` to `SievePatternBound l`.
- `M2`: `d`-dimensional Montgomery arithmetic large sieve (`arith_large_sieve_nd`).
- `M3`: Rankin-truncated squarefree sieve-sum lower bound (`rankin_sieve_sum_lower`).
- `M4`: Cyclotomic arithmetic, Stickelberger elements, and Eisenstein reciprocity (`eisenstein_reciprocity_deg1`).
- `M5`: Degree-1 ideal class representatives, fundamental cone box bounds, and local sieve densities.
-/

namespace Erdos980Main

open Ideal NumberField RingOfIntegers Finset Filter Asymptotics
open Erdos980 Erdos980H2 Erdos980LS Erdos980Mertens Erdos980Eisenstein Erdos980Box
open scoped BigOperators Classical nonZeroDivisors Topology

section SharedSieveHelpers

/-- Product expansion `∏ q ∈ S, (1 + f q) = ∑ T ∈ S.powerset, ∏ q ∈ T, f q`. -/
private lemma prod_one_add_eq_powerset (S : Finset ℕ) (f : ℕ → ℝ) :
    ∏ q ∈ S, (1 + f q) = ∑ T ∈ S.powerset, ∏ q ∈ T, f q := by
  have h : ∏ q ∈ S, (1 + f q) = ∏ q ∈ S, (f q + 1) := prod_congr rfl fun _ _ => add_comm _ _
  rw [h, Finset.prod_add f (fun _ => (1 : ℝ)) S]
  refine sum_congr rfl fun T _ => by simp

/-- Splitting the squarefree large-sieve denominator into the product over `S`
    (prescribed primes) times the Rankin sum over squarefree `m ≤ Z` built from
    primes `r ≡ 1 (mod l)` outside `Bad` (with `S ⊆ Bad` and `(∏ S) * Z ≤ Q`). -/
lemma sieve_sum_split_of_prod {d l Q Z : ℕ} (_hZ : 1 ≤ Z)
    (Ω : ℕ → Finset (Fin d → ℕ))
    (hΩ : ∀ p, p.Prime → Ω p ⊆ Fintype.piFinset (fun _ : Fin d => range p))
    (S Bad : Finset ℕ) (hS_pr : ∀ q ∈ S, q.Prime) (hS_sub : S ⊆ Bad)
    (hMZ : (∏ q ∈ S, q) * Z ≤ Q)
    (hsplit_lb : ∀ r : ℕ, r.Prime → r % l = 1 → r ∉ Bad → r ≤ Z →
      (((l - 1 : ℕ) : ℝ) / (r : ℝ)) ≤ hfacND d Ω r) :
    (∏ q ∈ S, (1 + hfacND d Ω q)) *
      (∑ m ∈ (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % l = 1 ∧ r ∉ Bad),
        ∏ r ∈ m.primeFactors, (((l - 1 : ℕ) : ℝ) / (r : ℝ))) ≤
    ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND d Ω p := by
  let Sm := (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % l = 1 ∧ r ∉ Bad)
  have hprod_S_pos : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS_pr q hq).pos
  have hstep1 :
      (∏ q ∈ S, (1 + hfacND d Ω q)) *
        (∑ m ∈ Sm, ∏ r ∈ m.primeFactors, (((l - 1 : ℕ) : ℝ) / (r : ℝ))) ≤
      (∏ q ∈ S, (1 + hfacND d Ω q)) *
        (∑ m ∈ Sm, ∏ r ∈ m.primeFactors, hfacND d Ω r) := by
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun q hq => by
      linarith [hfacND_nonneg Ω q (hΩ q (hS_pr q hq))])
    refine sum_le_sum fun m hm => prod_le_prod (fun _ _ => by positivity) fun r hr => ?_
    obtain ⟨hmIcc, _, hmpf⟩ := mem_filter.mp hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hmIcc).1
    have hmZ : m ≤ Z := (mem_Icc.mp hmIcc).2
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_le : r ≤ Z := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)).trans hmZ
    exact hsplit_lb r hr_pr (hmpf r hr).1 (hmpf r hr).2 hr_le
  refine hstep1.trans ?_
  rw [prod_one_add_eq_powerset, sum_mul_sum]
  let φ : Finset ℕ × ℕ → ℕ := fun x => (∏ q ∈ x.1, q) * x.2
  have hpf_T : ∀ T ∈ S.powerset, (∏ q ∈ T, q).primeFactors = T ∧ Squarefree (∏ q ∈ T, q) ∧ 0 < ∏ q ∈ T, q := by
    intro T hT
    have hTS : T ⊆ S := mem_powerset.mp hT
    have hTpr : ∀ q ∈ T, q.Prime := fun q hq => hS_pr q (hTS hq)
    have hpos : 0 < ∏ q ∈ T, q := prod_pos fun q hq => (hTpr q hq).pos
    have hpf : (∏ q ∈ T, q).primeFactors = T := by
      ext r
      rw [Nat.mem_primeFactors_of_ne_zero hpos.ne']
      constructor
      · rintro ⟨hr, hdvd⟩
        obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hdvd
        exact (Nat.prime_dvd_prime_iff_eq hr (hTpr q hqT)).mp hrq ▸ hqT
      · intro hrT; exact ⟨hTpr r hrT, dvd_prod_of_mem id hrT⟩
    have hsq : Squarefree (∏ q ∈ T, q) := by
      clear hT hTS hpos hpf
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [prod_insert ha]
        have hapr : a.Prime := hTpr a (mem_insert_self a s)
        have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hqpr := hTpr q (mem_insert_of_mem hq)
          exact (Nat.coprime_primes hapr hqpr).mpr (fun heq => ha (heq ▸ hq))
        exact (Nat.squarefree_mul hcop).mpr ⟨hapr.squarefree,
          ih (fun b hb => hTpr b (mem_insert_of_mem hb))⟩
    exact ⟨hpf, hsq, hpos⟩
  have hcop_pair : ∀ x ∈ S.powerset ×ˢ Sm,
      Nat.Coprime (∏ q ∈ x.1, q) x.2 ∧ Disjoint x.1 x.2.primeFactors := by
    rintro ⟨T, m⟩ hx
    obtain ⟨hT, hm⟩ := mem_product.mp hx
    have hTS : T ⊆ S := mem_powerset.mp hT
    have hdisj : Disjoint T m.primeFactors := by
      rw [Finset.disjoint_left]
      intro r hrT hrm
      exact ((mem_filter.mp hm).2.2 r hrm).2 (hS_sub (hTS hrT))
    have hcop : Nat.Coprime (∏ q ∈ T, q) m := by
      refine Nat.Coprime.prod_left fun q hqT => ?_
      have hqpr := hS_pr q (hTS hqT)
      rw [hqpr.coprime_iff_not_dvd]
      intro hdvd
      have hm0 : m ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hm).1).1; omega
      exact Finset.disjoint_left.mp hdisj hqT (Nat.mem_primeFactors.mpr ⟨hqpr, hdvd, hm0⟩)
    exact ⟨hcop, hdisj⟩
  have hmap : ∀ x ∈ S.powerset ×ˢ Sm, φ x ∈ (Icc 1 Q).filter Squarefree := by
    rintro ⟨T, m⟩ hx
    obtain ⟨hT, hm⟩ := mem_product.mp hx
    obtain ⟨_, hsqT, hposT⟩ := hpf_T T hT
    obtain ⟨hmIcc, hsqm, _⟩ := mem_filter.mp hm
    obtain ⟨hcop, _⟩ := hcop_pair (T, m) hx
    have hT_le : ∏ q ∈ T, q ≤ ∏ q ∈ S, q := by
      have hTS : T ⊆ S := mem_powerset.mp hT
      rw [← Finset.prod_sdiff hTS]
      exact Nat.le_mul_of_pos_left _ (prod_pos fun q hq => (hS_pr q (mem_sdiff.mp hq).1).pos)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, (Nat.squarefree_mul hcop).mpr ⟨hsqT, hsqm⟩⟩
    · exact Nat.mul_pos hposT (by have := (mem_Icc.mp hmIcc).1; omega)
    · exact (Nat.mul_le_mul hT_le (mem_Icc.mp hmIcc).2).trans hMZ
  have hpf_phi : ∀ x ∈ S.powerset ×ˢ Sm, (φ x).primeFactors = x.1 ∪ x.2.primeFactors := by
    rintro ⟨T, m⟩ hx
    obtain ⟨hT, hm⟩ := mem_product.mp hx
    obtain ⟨hpfT, _, hposT⟩ := hpf_T T hT
    have hm0 : m ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hm).1).1; omega
    dsimp [φ]
    rw [Nat.primeFactors_mul hposT.ne' hm0, hpfT]
  have hinj : Set.InjOn φ ((S.powerset ×ˢ Sm : Finset _) : Set _) := by
    rintro ⟨T1, m1⟩ hx1 ⟨T2, m2⟩ hx2 heq
    have hx1' : (T1, m1) ∈ S.powerset ×ˢ Sm := hx1
    have hx2' : (T2, m2) ∈ S.powerset ×ˢ Sm := hx2
    have hT1_eq : (φ (T1, m1)).primeFactors ∩ S = T1 := by
      rw [hpf_phi _ hx1', Finset.union_inter_distrib_right]
      have h1 : T1 ∩ S = T1 := Finset.inter_eq_left.mpr (mem_powerset.mp (mem_product.mp hx1').1)
      have h2 : m1.primeFactors ∩ S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        obtain ⟨hrm, hrS⟩ := mem_inter.mp hr
        exact ((mem_filter.mp (mem_product.mp hx1').2).2.2 r hrm).2 (hS_sub hrS)
      rw [h1, h2, union_empty]
    have hT2_eq : (φ (T2, m2)).primeFactors ∩ S = T2 := by
      rw [hpf_phi _ hx2', Finset.union_inter_distrib_right]
      have h1 : T2 ∩ S = T2 := Finset.inter_eq_left.mpr (mem_powerset.mp (mem_product.mp hx2').1)
      have h2 : m2.primeFactors ∩ S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        obtain ⟨hrm, hrS⟩ := mem_inter.mp hr
        exact ((mem_filter.mp (mem_product.mp hx2').2).2.2 r hrm).2 (hS_sub hrS)
      rw [h1, h2, union_empty]
    have hTeq : T1 = T2 := by rw [← hT1_eq, ← hT2_eq, heq]
    subst hTeq
    have hposT := (hpf_T T1 (mem_product.mp hx1').1).2.2
    exact Prod.ext rfl (mul_left_cancel₀ hposT.ne' heq)
  have hval : ∀ x ∈ S.powerset ×ˢ Sm,
      (∏ q ∈ x.1, hfacND d Ω q) * (∏ r ∈ x.2.primeFactors, hfacND d Ω r) =
        ∏ p ∈ (φ x).primeFactors, hfacND d Ω p := fun x hx => by
    rw [hpf_phi x hx, Finset.prod_union (hcop_pair x hx).2]
  rw [← Finset.sum_product']
  calc ∑ x ∈ S.powerset ×ˢ Sm, (∏ q ∈ x.1, hfacND d Ω q) * (∏ r ∈ x.2.primeFactors, hfacND d Ω r)
      = ∑ x ∈ S.powerset ×ˢ Sm, ∏ p ∈ (φ x).primeFactors, hfacND d Ω p := sum_congr rfl hval
    _ = ∑ q ∈ (S.powerset ×ˢ Sm).image φ, ∏ p ∈ q.primeFactors, hfacND d Ω p :=
        (Finset.sum_image (f := fun q : ℕ => ∏ p ∈ q.primeFactors, hfacND d Ω p) hinj).symm
    _ ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND d Ω p :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) fun q _ _ =>
          prod_nonneg fun p hp => hfacND_nonneg Ω p (hΩ p (Nat.prime_of_mem_primeFactors hp))

/-- Asymptotic primorial and parameter bounds for `Q = ⌊x^(1/(2d))⌋` and `2^j ≤ (log x)^10`. -/
lemma primorial_params_eventually (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ x : ℝ in atTop,
      100 ≤ x ∧
      1 ≤ ⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ ∧
      (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) * (Real.log x / x) ≤ 1 / (Real.log x) ^ 10 ∧
      ∀ (j : ℕ), (2 : ℝ) ^ j ≤ (Real.log x) ^ 10 →
        ∀ S : Finset ℕ, S ⊆ (range j).image (Nat.nth Nat.Prime) →
          let Q := ⌊x ^ (1 / (2 * (d : ℝ)))⌋₊
          let M := ∏ q ∈ S, q
          let Z := Q / M
          10 ≤ Z ∧
          (1 / (5 * (d : ℝ))) * Real.log x ≤ Real.log (Z : ℝ) ∧
          (∀ q ∈ S, q < Q) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp nth_prime_le_sq_eventually
  let C₁ : ℕ := max (Nat.nth Nat.Prime J₁) 1
  have hnth_le : ∀ i : ℕ, Nat.nth Nat.Prime i ≤ C₁ * (i + 1) ^ 2 := fun i => by
    by_cases hi : J₁ ≤ i
    · calc Nat.nth Nat.Prime i ≤ i ^ 2 := hJ₁ i hi
        _ ≤ 1 * (i + 1) ^ 2 := by nlinarith
        _ ≤ C₁ * (i + 1) ^ 2 := Nat.mul_le_mul_right _ (le_max_right _ _)
    · push Not at hi
      have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi.le
      calc Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime J₁ := hmono
        _ ≤ C₁ := le_max_left _ _
        _ = C₁ * 1 := (mul_one _).symm
        _ ≤ C₁ * (i + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  -- Key little-o limits as `x → ∞`
  have hlog11 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 11 ≤ x ^ ((1 : ℝ) / 2) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 22)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hnn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
    calc (Real.log x) ^ 11 ≤ (x ^ ((1 : ℝ) / 22)) ^ 11 := pow_le_pow_left₀ hnn hx 11
      _ = x ^ ((1 : ℝ) / 22 * 11) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ = x ^ ((1 : ℝ) / 2) := by norm_num
  have hlog_small : ∀ᶠ x : ℝ in atTop,
      20 * Real.log (Real.log x) * Real.log ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) ≤
        (1 / (4 * (d : ℝ))) * Real.log x := by
    let K_c : ℝ := 20 * ((C₁ : ℝ) * 441 + 2)
    have hKc_pos : 0 < K_c := by dsimp [K_c]; positivity
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show 0 < 1 / Real.sqrt (4 * (d : ℝ) * K_c) by positivity)
    have hcomp := Real.tendsto_log_atTop.eventually h1
    have h2 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 2))
    filter_upwards [hcomp, h2] with x hx1 hx2
    set L : ℝ := Real.log x
    have hL_ge : Real.exp 2 ≤ L := hx2
    have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL_ge
    have hLL_ge2 : 2 ≤ Real.log L := by
      have := Real.log_le_log (Real.exp_pos 2) hL_ge; rwa [Real.log_exp] at this
    have hLL_pos : 0 < Real.log L := by linarith
    have hLL_le : Real.log L ≤ (1 / Real.sqrt (4 * (d : ℝ) * K_c)) * L ^ ((1 : ℝ) / 2) := by
      simpa [L, Real.norm_of_nonneg hLL_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _)] using hx1
    have hLL_sq : (Real.log L) ^ 2 ≤ (1 / (4 * (d : ℝ) * K_c)) * L := by
      have hsq := pow_le_pow_left₀ hLL_pos.le hLL_le 2
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
      have hL_sq : (L ^ ((1 : ℝ) / 2)) ^ 2 = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      rwa [hL_sq] at hsq
    have hC1_ge1 : (1 : ℝ) ≤ C₁ := by exact_mod_cast le_max_right (Nat.nth Nat.Prime J₁) 1
    have hlog_arg : Real.log ((C₁ : ℝ) * (20 * Real.log L + 1) ^ 2) ≤ ((C₁ : ℝ) * 441 + 2) * Real.log L := by
      have harg_le : (C₁ : ℝ) * (20 * Real.log L + 1) ^ 2 ≤ ((C₁ : ℝ) * 441) * (Real.log L) ^ 2 := by
        have h1' : 20 * Real.log L + 1 ≤ 21 * Real.log L := by linarith
        have h2' : (20 * Real.log L + 1) ^ 2 ≤ (21 * Real.log L) ^ 2 := pow_le_pow_left₀ (by linarith) h1' 2
        nlinarith
      calc Real.log ((C₁ : ℝ) * (20 * Real.log L + 1) ^ 2)
          ≤ Real.log (((C₁ : ℝ) * 441) * (Real.log L) ^ 2) := Real.log_le_log (by positivity) harg_le
        _ = Real.log ((C₁ : ℝ) * 441) + Real.log ((Real.log L) ^ 2) := Real.log_mul (by positivity) (by positivity)
        _ = Real.log ((C₁ : ℝ) * 441) + 2 * Real.log (Real.log L) := by rw [Real.log_pow]; norm_num
        _ ≤ (C₁ : ℝ) * 441 + 2 * Real.log L := by
            have ha := Real.log_le_sub_one_of_pos (show 0 < (C₁ : ℝ) * 441 by positivity)
            have hb := Real.log_le_sub_one_of_pos hLL_pos
            linarith
        _ ≤ ((C₁ : ℝ) * 441 + 2) * Real.log L := by nlinarith
    calc 20 * Real.log L * Real.log ((C₁ : ℝ) * (20 * Real.log L + 1) ^ 2)
        ≤ 20 * Real.log L * (((C₁ : ℝ) * 441 + 2) * Real.log L) :=
          mul_le_mul_of_nonneg_left hlog_arg (by positivity)
      _ = K_c * (Real.log L) ^ 2 := by dsimp [K_c]; ring
      _ ≤ K_c * ((1 / (4 * (d : ℝ) * K_c)) * L) := mul_le_mul_of_nonneg_left hLL_sq hKc_pos.le
      _ = (1 / (4 * (d : ℝ))) * L := by field_simp [hKc_pos.ne', hd_pos.ne']
  have hx_pow : ∀ᶠ x : ℝ in atTop,
      20 ≤ x ^ (1 / (4 * (d : ℝ))) ∧ 4 ≤ x ^ (1 / (20 * (d : ℝ))) := by
    have ht1 : Tendsto (fun x : ℝ => x ^ (1 / (4 * (d : ℝ)))) atTop atTop :=
      tendsto_rpow_atTop (by positivity)
    have ht2 : Tendsto (fun x : ℝ => x ^ (1 / (20 * (d : ℝ)))) atTop atTop :=
      tendsto_rpow_atTop (by positivity)
    exact (ht1.eventually_ge_atTop 20).and (ht2.eventually_ge_atTop 4)
  filter_upwards [eventually_ge_atTop (100 : ℝ), hlog11, hlog_small, hx_pow] with x hx100 h11 hsm ⟨hp4, hp20⟩
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos hx1
  have hQ_ge20 : (20 : ℝ) ≤ x ^ (1 / (2 * (d : ℝ))) := by
    calc (20 : ℝ) ≤ x ^ (1 / (4 * (d : ℝ))) := hp4
      _ ≤ x ^ (1 / (2 * (d : ℝ))) := Real.rpow_le_rpow_of_exponent_le hx1.le
          (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hQ1 : 1 ≤ ⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ := Nat.le_floor (by linarith)
  have hQ_small : (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) * (Real.log x / x) ≤ 1 / (Real.log x) ^ 10 := by
    have hfl : (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      calc (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) ≤ x ^ (1 / (2 * (d : ℝ))) := Nat.floor_le (by positivity)
        _ ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hx1.le
            (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by
              have : (1 : ℝ) ≤ d := by exact_mod_cast hd
              linarith))
    rw [← mul_div_assoc, div_le_div_iff₀ hx_pos (by positivity), one_mul]
    calc (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) * Real.log x * (Real.log x) ^ 10
        = (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) * (Real.log x) ^ 11 := by ring
      _ ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := mul_le_mul hfl h11 (by positivity) (by positivity)
      _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
  refine ⟨hx100, hQ1, hQ_small, fun j hj S hS => ?_⟩
  let Q := ⌊x ^ (1 / (2 * (d : ℝ)))⌋₊
  let M := ∏ q ∈ S, q
  let Z := Q / M
  have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hS hq)
    exact Nat.prime_nth_prime i
  have hM_pos : 0 < M := prod_pos fun q hq => (hS_pr q hq).pos
  have hj_le : (j : ℝ) ≤ 20 * Real.log (Real.log x) := by
    have hlog_pow := Real.log_le_log (by positivity) hj
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hM_le_rpow : (M : ℝ) ≤ x ^ (1 / (4 * (d : ℝ))) := by
    have hcard_S : S.card ≤ j := (card_le_card hS).trans (card_image_le.trans (by simp))
    have hq_bound : ∀ q ∈ S, (q : ℝ) ≤ (C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2 := fun q hq => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hS hq)
      have hil : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (mem_range.mp hi)
      calc (Nat.nth Nat.Prime i : ℝ) ≤ (C₁ : ℝ) * ((i : ℝ) + 1) ^ 2 := by exact_mod_cast hnth_le i
        _ ≤ (C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have harg_ge1 : (1 : ℝ) ≤ (C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2 := by
      have hC1 : (1 : ℝ) ≤ C₁ := by exact_mod_cast le_max_right (Nat.nth Nat.Prime J₁) 1
      have hLL_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by
        have h1 : (1 : ℝ) ≤ Real.log 100 := by
          have : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
        exact h1.trans (Real.log_le_log (by norm_num) hx100))
      nlinarith
    have hM_pow : (M : ℝ) ≤ ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) ^ j := by
      calc (M : ℝ) = ∏ q ∈ S, (q : ℝ) := by dsimp [M]; rw [Nat.cast_prod]
        _ ≤ ∏ _q ∈ S, ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) :=
            prod_le_prod (fun _ _ => Nat.cast_nonneg _) hq_bound
        _ = ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) ^ S.card := by rw [prod_const]
        _ ≤ ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) ^ j := pow_le_pow_right₀ harg_ge1 hcard_S
    have hlogM : Real.log (M : ℝ) ≤ (1 / (4 * (d : ℝ))) * Real.log x := by
      calc Real.log (M : ℝ)
          ≤ Real.log (((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) ^ j) :=
            Real.log_le_log (Nat.cast_pos.mpr hM_pos) hM_pow
        _ = (j : ℝ) * Real.log ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) := by rw [Real.log_pow]
        _ ≤ (20 * Real.log (Real.log x)) * Real.log ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hj_le (Real.log_nonneg harg_ge1)
        _ ≤ (1 / (4 * (d : ℝ))) * Real.log x := hsm
    have hexp := Real.exp_le_exp.mpr hlogM
    rw [Real.exp_log (Nat.cast_pos.mpr hM_pos), mul_comm (1 / (4 * (d : ℝ))) (Real.log x),
      ← Real.rpow_def_of_pos hx_pos] at hexp
    exact hexp
  have hQ_ge_half : (1 / 2 : ℝ) * x ^ (1 / (2 * (d : ℝ))) ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ (1 / (2 * (d : ℝ))))
    linarith
  have hZ_real_ge : x ^ (1 / (5 * (d : ℝ))) ≤ (Z : ℝ) := by
    have hQM_ge : (1 / 2 : ℝ) * x ^ (1 / (4 * (d : ℝ))) ≤ (Q : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]
      calc (1 / 2 : ℝ) * x ^ (1 / (4 * (d : ℝ))) * (M : ℝ)
          ≤ (1 / 2 : ℝ) * x ^ (1 / (4 * (d : ℝ))) * x ^ (1 / (4 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_le_rpow (by positivity)
        _ = (1 / 2 : ℝ) * x ^ (1 / (2 * (d : ℝ))) := by
            rw [mul_assoc, ← Real.rpow_add hx_pos]
            congr 2; field_simp [hd_pos.ne']; ring
        _ ≤ (Q : ℝ) := hQ_ge_half
    have hdiv_fl : (Q : ℝ) / (M : ℝ) - 1 ≤ (Z : ℝ) := by
      have hrem : Q % M < M := Nat.mod_lt Q hM_pos
      have hdiv_eq : Q = M * Z + Q % M := (Nat.div_add_mod Q M).symm
      have hdiv_r : (Q : ℝ) = (M : ℝ) * (Z : ℝ) + ((Q % M : ℕ) : ℝ) := by exact_mod_cast hdiv_eq
      have hrem_r : ((Q % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hrem
      have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      rw [sub_le_iff_le_add, div_le_iff₀ hMp]
      nlinarith
    have hpow_split : x ^ (1 / (4 * (d : ℝ))) = x ^ (1 / (5 * (d : ℝ))) * x ^ (1 / (20 * (d : ℝ))) := by
      rw [← Real.rpow_add hx_pos]
      congr 1; field_simp [hd_pos.ne']; ring
    have hx5_ge1 : (1 : ℝ) ≤ x ^ (1 / (5 * (d : ℝ))) := Real.one_le_rpow hx1.le (by positivity)
    nlinarith
  have hZ10 : 10 ≤ Z := by
    have h10M : 10 * M ≤ Q := by
      have h10M_r : ((10 * M : ℕ) : ℝ) ≤ (Q : ℝ) := by
        push_cast
        calc (10 : ℝ) * (M : ℝ)
            ≤ ((1 / 2 : ℝ) * x ^ (1 / (4 * (d : ℝ)))) * x ^ (1 / (4 * (d : ℝ))) :=
              mul_le_mul (by linarith) hM_le_rpow (Nat.cast_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) * x ^ (1 / (2 * (d : ℝ))) := by
              rw [mul_assoc, ← Real.rpow_add hx_pos]
              congr 2; field_simp [hd_pos.ne']; ring
          _ ≤ (Q : ℝ) := hQ_ge_half
      exact_mod_cast h10M_r
    exact (Nat.le_div_iff_mul_le hM_pos).mpr (by linarith)
  have hlogZ : (1 / (5 * (d : ℝ))) * Real.log x ≤ Real.log (Z : ℝ) := by
    have := Real.log_le_log (by positivity) hZ_real_ge
    rwa [Real.log_rpow hx_pos] at this
  have hq_lt_Q : ∀ q ∈ S, q < Q := fun q hq => by
    have hq_le_M : q ≤ M := Nat.le_of_dvd hM_pos (dvd_prod_of_mem id hq)
    have hM_lt_Q : M < Q := by
      have h10M : 10 * M ≤ Q := (Nat.le_div_iff_mul_le hM_pos).mp hZ10
      omega
    omega
  exact ⟨hZ10, hlogZ, hq_lt_Q⟩

end SharedSieveHelpers

section CaseTwo

/-- For an odd prime `q` and `s ∈ {1, -1}`, the number of `a ∈ range q` with
    `legendreSym q a ≠ s` is `(q + 1) / 2`. -/
private lemma card_legendre_ne {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ((Fintype.piFinset (fun _ : Fin 1 => range q)).filter
      (fun v => legendreSym q (v 0 : ℤ) ≠ s)).card = (q + 1) / 2 := by
  have hq : q.Prime := Fact.out
  have hodd : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
  have hcard_pi : (Fintype.piFinset (fun _ : Fin 1 => range q)).card = q := by simp
  let Box := Fintype.piFinset (fun _ : Fin 1 => range q)
  have hcompl : (Box.filter (fun v => legendreSym q (v 0 : ℤ) = s)).card = (q - 1) / 2 := by
    have hbij : (Box.filter (fun v => legendreSym q (v 0 : ℤ) = s)).card =
        (univ.filter (fun a : ZMod q => legendreSym q (a.val : ℤ) = s)).card := by
      refine Finset.card_bij (fun v _ => (v 0 : ZMod q)) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvB, hleg⟩ := mem_filter.mp hv
        have hvlt : v 0 < q := mem_range.mp (Fintype.mem_piFinset.mp hvB 0)
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rwa [ZMod.val_natCast_of_lt hvlt]
      · intro v1 hv1 v2 hv2 heq
        have h1 : v1 0 < q := mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv1).1 0)
        have h2 : v2 0 < q := mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv2).1 0)
        have hv0 : v1 0 = v2 0 := by
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
        funext i; fin_cases i; exact hv0
      · intro a ha
        refine ⟨fun _ => a.val, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => mem_range.mpr a.val_lt,
          (mem_filter.mp ha).2⟩, by simp⟩
    rw [hbij]
    let U := (ZMod q)ˣ
    have hcard_U : Fintype.card U = q - 1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hnz_eq : univ.filter (fun a : ZMod q => legendreSym q (a.val : ℤ) = s) =
        (univ.filter (fun a : ZMod q => a ≠ 0)).filter (fun a => legendreSym q (a.val : ℤ) = s) := by
      ext a; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun h0 => ?_, h⟩
        have hleg0 : legendreSym q (0 : ℤ) = 0 := (legendreSym.eq_zero_iff q 0).mpr (by simp)
        rw [h0, ZMod.val_zero, Nat.cast_zero, hleg0] at h
        rcases hs with rfl | rfl <;> omega
      · exact And.right
    have hcard_eq_U : (univ.filter (fun a : ZMod q => legendreSym q (a.val : ℤ) = s)).card =
        (univ.filter (fun u : U => legendreSym q (u.val.val : ℤ) = s)).card := by
      rw [hnz_eq]
      refine Finset.card_bij (fun a ha => Units.mk0 a (mem_filter.mp (mem_filter.mp ha).1).2) ?_ ?_ ?_
      · intro a ha; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
      · intro a1 _ a2 _ heq; exact congrArg Units.val heq
      · intro u hu
        refine ⟨u.val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, u.ne_zero⟩, (mem_filter.mp hu).2⟩,
          Units.ext rfl⟩
    rw [hcard_eq_U]
    have hsq_iff : ∀ u : U, legendreSym q (u.val.val : ℤ) = 1 ↔ ∃ v : U, v ^ 2 = u := fun u => by
      have hcast : ((u.val.val : ℤ) : ZMod q) = u.val := by simp
      rw [legendreSym.eq_one_iff q (by rw [hcast]; exact u.ne_zero), hcast]
      constructor
      · rintro ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => u.ne_zero (by rw [hr, h0, mul_zero])
        exact ⟨Units.mk0 r hr0, Units.ext (by rw [sq, Units.val_mul, Units.val_mk0, ← hr])⟩
      · rintro ⟨v, hv⟩
        exact ⟨v.val, by rw [← hv, Units.val_pow_eq_pow_val, sq]⟩
    have hnsq_iff : ∀ u : U, legendreSym q (u.val.val : ℤ) = -1 ↔ ¬ ∃ v : U, v ^ 2 = u := fun u => by
      have hcast : ((u.val.val : ℤ) : ZMod q) = u.val := by simp
      rw [legendreSym.eq_neg_one_iff, hcast]
      constructor
      · intro hnsq ⟨v, hv⟩; exact hnsq ⟨v.val, by rw [← hv, Units.val_pow_eq_pow_val, sq]⟩
      · intro hno ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => u.ne_zero (by rw [hr, h0, mul_zero])
        exact hno ⟨Units.mk0 r hr0, Units.ext (by rw [sq, Units.val_mul, Units.val_mk0, ← hr])⟩
    let sqHom : U →* U := { toFun := fun v => v ^ 2, map_one' := by simp, map_mul' := fun a b => mul_pow a b 2 }
    have hker_card : Nat.card sqHom.ker = 2 := by
      have hne : (1 : ZMod q) ≠ -1 := by
        intro h
        have h2 : (2 : ZMod q) = 0 := by linear_combination h
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h2))
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      have hbij_ker : (univ : Finset sqHom.ker).card = ({(1 : ZMod q), -1} : Finset (ZMod q)).card := by
        refine Finset.card_bij (fun x _ => (x.1 : ZMod q)) ?_ ?_ ?_
        · intro x _
          have hx : (x.1 : ZMod q) ^ 2 = 1 := by
            have h1 : x.1 ^ 2 = 1 := x.2
            have := congrArg Units.val h1
            rwa [Units.val_pow_eq_pow_val, Units.val_one] at this
          rcases sq_eq_one_iff.mp hx with h1 | h1 <;> simp [h1]
        · intro x1 _ x2 _ heq; exact Subtype.ext (Units.ext heq)
        · intro a ha
          have ha_sq : a ^ 2 = 1 := by
            rcases mem_insert.mp ha with rfl | h1
            · norm_num
            · rw [mem_singleton.mp h1]; norm_num
          have ha0 : a ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at ha_sq; exact zero_ne_one ha_sq
          refine ⟨⟨Units.mk0 a ha0, Units.ext (by
            change ((Units.mk0 a ha0 ^ 2 : U) : ZMod q) = (1 : ZMod q)
            rw [Units.val_pow_eq_pow_val, Units.val_mk0, ha_sq])⟩, mem_univ _, rfl⟩
      rw [hbij_ker, Finset.card_pair hne]
    have himg_card : (univ.filter (fun u : U => ∃ v : U, v ^ 2 = u)).card = (q - 1) / 2 := by
      have h1 : (univ.filter (fun u : U => ∃ v : U, v ^ 2 = u)).card = Nat.card sqHom.range := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        refine Nat.card_congr ?_
        exact
          { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
            invFun := fun y => ⟨y.1, mem_filter.mpr ⟨mem_univ _, y.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1]
      have hlag := Subgroup.card_mul_index sqHom.ker
      have hind : sqHom.ker.index = Nat.card sqHom.range := by
        rw [Subgroup.index, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv]
      rw [hind, hker_card, Nat.card_eq_fintype_card (α := U), hcard_U] at hlag
      omega
    rcases hs with rfl | rfl
    · simpa only [hsq_iff] using himg_card
    · have hunion : univ.filter (fun u : U => ∃ v : U, v ^ 2 = u) ∪
          univ.filter (fun u : U => ¬ ∃ v : U, v ^ 2 = u) = univ := by
        ext u; simp only [mem_union, mem_filter, mem_univ, true_and]; exact iff_true_intro (em _)
      have hdisj : Disjoint (univ.filter (fun u : U => ∃ v : U, v ^ 2 = u))
          (univ.filter (fun u : U => ¬ ∃ v : U, v ^ 2 = u)) := by
        rw [Finset.disjoint_left]; intro u h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hpart : (univ.filter (fun u : U => ∃ v : U, v ^ 2 = u)).card +
          (univ.filter (fun u : U => ¬ ∃ v : U, v ^ 2 = u)).card = Fintype.card U := by
        rw [← card_union_of_disjoint hdisj, hunion, card_univ]
      rw [hcard_U, himg_card] at hpart
      have hrew : (univ.filter (fun u : U => legendreSym q (u.val.val : ℤ) = -1)).card =
          (univ.filter (fun u : U => ¬ ∃ v : U, v ^ 2 = u)).card := by
        congr 1; ext u; simp only [mem_filter, mem_univ, true_and, hnsq_iff]
      rw [hrew]; omega
  have hunion : Box.filter (fun v => legendreSym q (v 0 : ℤ) = s) ∪
      Box.filter (fun v => legendreSym q (v 0 : ℤ) ≠ s) = Box := by
    ext v; simp only [mem_union, mem_filter]; tauto
  have hdisj : Disjoint (Box.filter (fun v => legendreSym q (v 0 : ℤ) = s))
      (Box.filter (fun v => legendreSym q (v 0 : ℤ) ≠ s)) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hpart : (Box.filter (fun v => legendreSym q (v 0 : ℤ) = s)).card +
      (Box.filter (fun v => legendreSym q (v 0 : ℤ) ≠ s)).card = Box.card := by
    rw [← card_union_of_disjoint hdisj, hunion]
  rw [show Box.card = q from hcard_pi, hcompl] at hpart
  change (Box.filter (fun v => legendreSym q (v 0 : ℤ) ≠ s)).card = (q + 1) / 2
  omega

/-- Uniform sieve pattern bound for `l = 2` via 1D large sieve and quadratic reciprocity. -/
theorem sieve_pattern_bound_two : SievePatternBound 2 := by
  obtain ⟨c₂, hc₂, hRankin⟩ := rankin_sieve_sum_lower Nat.prime_two
  let C : ℝ := 1 + 2 * (1000 / c₂)
  refine ⟨C, by dsimp [C]; positivity, 2, ?_⟩
  filter_upwards [primorial_params_eventually 1 le_rfl] with x ⟨hx100, hQ1, hQ_small, hprim⟩ j hj2 hj_pow
  let Q := ⌊x ^ (1 / (2 * ((1 : ℕ) : ℝ)))⌋₊
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let P_all := (Nat.primesBelow ⌈x⌉₊).filter (fun p => p % 2 = 1 ∧
    ∀ i < j, ∃ y : ZMod p, y ^ 2 = (Nat.nth Nat.Prime i : ZMod p))
  -- Split `P_all` into `p ≤ Q`, `Q < p ∧ p % 4 = 1`, `Q < p ∧ p % 4 = 3`
  let P_lo := P_all.filter (fun p => p ≤ Q)
  let P_1 := P_all.filter (fun p => Q < p ∧ p % 4 = 1)
  let P_3 := P_all.filter (fun p => Q < p ∧ p % 4 = 3)
  have hsub_split : P_all ⊆ P_lo ∪ (P_1 ∪ P_3) := by
    intro p hp
    have hodd : p % 2 = 1 := (mem_filter.mp hp).2.1
    by_cases hle : p ≤ Q
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hle⟩)
    · push Not at hle
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h | h
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, hle, h⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, hle, h⟩))
  have hcard_split : (P_all.card : ℝ) ≤ (P_lo.card : ℝ) + (P_1.card : ℝ) + (P_3.card : ℝ) := by
    have h1 : P_all.card ≤ P_lo.card + (P_1.card + P_3.card) :=
      (card_le_card hsub_split).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    exact_mod_cast (show P_all.card ≤ P_lo.card + P_1.card + P_3.card by omega)
  have hlo_bound : (P_lo.card : ℝ) * (Real.log x / x) ≤ 1 / (2 : ℝ) ^ j := by
    have hleQ : P_lo.card ≤ Q := by
      have hsub : P_lo ⊆ Icc 1 Q := fun p hp =>
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primesBelow (mem_filter.mp (mem_filter.mp hp).1).1).pos,
          (mem_filter.mp hp).2⟩
      exact (card_le_card hsub).trans (by simp)
    calc (P_lo.card : ℝ) * (Real.log x / x)
        ≤ (Q : ℝ) * (Real.log x / x) := mul_le_mul_of_nonneg_right (by exact_mod_cast hleQ) (by positivity)
      _ ≤ 1 / (Real.log x) ^ 10 := hQ_small
      _ ≤ 1 / (2 : ℝ) ^ j := div_le_div_of_nonneg_left zero_le_one (by positivity) hj_pow
  -- Bound both `P_1` and `P_3` with a single uniform lemma for `a ∈ {1, 3}`
  have hcls_bound : ∀ a : ℕ, a = 1 ∨ a = 3 →
      ((P_all.filter (fun p => Q < p ∧ p % 4 = a)).card : ℝ) * (Real.log x / x) ≤ (1000 / c₂) / (2 : ℝ) ^ j := by
    intro a ha
    let Pa := P_all.filter (fun p => Q < p ∧ p % 4 = a)
    let Sj := ((range j).image (Nat.nth Nat.Prime)).filter (fun q => q ≠ 2)
    have hSj_sub : Sj ⊆ (range j).image (Nat.nth Nat.Prime) := filter_subset _ _
    have hSj_pr : ∀ q ∈ Sj, q.Prime := fun q hq => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hSj_sub hq)
      exact Nat.prime_nth_prime i
    have hSj_card : j - 1 ≤ Sj.card := by
      have himg : ((range j).image (Nat.nth Nat.Prime)).card = j := by
        rw [card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective, card_range]
      have hdiff : ((range j).image (Nat.nth Nat.Prime)) \ Sj ⊆ {2} := by
        intro q hq
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hq
        simp only [Sj, mem_filter, h1, true_and, not_not] at h2
        exact mem_singleton.mpr h2
      have h1 := card_sdiff_add_card_eq_card hSj_sub
      have h2 : (((range j).image (Nat.nth Nat.Prime)) \ Sj).card ≤ 1 := (card_le_card hdiff).trans (by simp)
      omega
    obtain ⟨hZ10, hlogZ, hq_lt_Q⟩ := hprim j hj_pow Sj hSj_sub
    let M := ∏ q ∈ Sj, q
    let Z := Q / M
    have hM_pos : 0 < M := prod_pos fun q hq => (hSj_pr q hq).pos
    have hMZ_le : M * Z ≤ Q := Nat.mul_div_le Q M
    let sgn : ℕ → ℤ := fun q => (-1 : ℤ) ^ ((a / 2) * (q / 2))
    let Ω : ℕ → Finset (Fin 1 → ℕ) := fun q =>
      if hq : q ∈ Sj then
        letI : Fact q.Prime := ⟨hSj_pr q hq⟩
        (Fintype.piFinset (fun _ : Fin 1 => range q)).filter (fun v => legendreSym q (v 0 : ℤ) ≠ sgn q)
      else if q.Prime ∧ q % 2 = 1 ∧ q ≤ Z then {fun _ => 0}
      else ∅
    have hΩ : ∀ q, q.Prime → Ω q ⊆ Fintype.piFinset (fun _ : Fin 1 => range q) := fun q hq => by
      dsimp [Ω]; split_ifs
      · exact filter_subset _ _
      · exact singleton_subset_iff.mpr (Fintype.mem_piFinset.mpr fun _ => mem_range.mpr hq.pos)
      · exact empty_subset _
    let fA : ℕ → (Fin 1 → ℤ) := fun p _ => (p : ℤ)
    let A : Finset (Fin 1 → ℤ) := Pa.image fA
    have hA_card : A.card = Pa.card := card_image_of_injective Pa fun p1 p2 h => by
      have h0 : (p1 : ℤ) = (p2 : ℤ) := congrFun h 0
      exact_mod_cast h0
    have hA_box : A ⊆ intBox 1 0 ⌈x⌉₊ := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      have hp_lt : p < ⌈x⌉₊ := (Nat.mem_primesBelow.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      rw [intBox, Fintype.mem_piFinset]; intro i; rw [mem_Ico]; dsimp [fA]; omega
    have havoid : ∀ q, q.Prime → q ≤ Q → ∀ v ∈ A, vecMod q v ∉ Ω q := by
      intro q hq hqQ v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      obtain ⟨hp_all, hp_gtQ, hp_mod4⟩ := mem_filter.mp hp
      obtain ⟨hp_bel, hp_odd, hp_res⟩ := mem_filter.mp hp_all
      have hp_pr : p.Prime := Nat.prime_of_mem_primesBelow hp_bel
      have hp_ne2 : p ≠ 2 := by omega
      have hvec0 : vecMod q (fA p) 0 = p % q := by
        dsimp [vecMod, fA]; unfold Int.natMod; rw [← Int.natCast_emod, Int.toNat_natCast]
      dsimp [Ω]; split_ifs with hqSj hqSp
      · intro hmem
        have hne := (mem_filter.mp hmem).2
        rw [hvec0] at hne
        have hq2 : q ≠ 2 := (mem_filter.mp hqSj).2
        have hq_lt_p : q < p := (hq_lt_Q q hqSj).trans hp_gtQ
        have hndvd_pq : ¬ p ∣ q := fun hd => absurd (Nat.le_of_dvd hq.pos hd) (by omega)
        have hndvd_qp : ¬ q ∣ p := fun hd => absurd (Nat.prime_dvd_prime_iff_eq hq hp_pr |>.mp hd) (by omega)
        obtain ⟨i, hi, hqi⟩ := mem_image.mp (hSj_sub hqSj)
        obtain ⟨y, hy⟩ := hp_res i (mem_range.mp hi)
        rw [hqi] at hy
        have : Fact p.Prime := ⟨hp_pr⟩
        have : Fact q.Prime := ⟨hq⟩
        have hleg_pq : legendreSym p (q : ℤ) = 1 := by
          rw [legendreSym.eq_one_iff p (by
            rw [Int.cast_natCast]; exact fun h0 => hndvd_pq ((ZMod.natCast_eq_zero_iff q p).mp h0))]
          exact ⟨y, by rw [Int.cast_natCast, ← hy, sq]⟩
        have hqr := legendreSym.quadratic_reciprocity hp_ne2 hq2 hq_lt_p.ne'
        rw [hleg_pq, mul_one] at hqr
        have hleg_mod : legendreSym q ((p % q : ℕ) : ℤ) = legendreSym q (p : ℤ) := by
          rw [legendreSym.mod q (p : ℤ), show (p : ℤ) % (q : ℤ) = ((p % q : ℕ) : ℤ) by simp]
        have hexp_eq : ((-1 : ℤ) ^ ((p / 2) * (q / 2))) = sgn q := by
          dsimp [sgn]
          have hpar : (p / 2) % 2 = (a / 2) % 2 := by omega
          have hmod2 : ((p / 2) * (q / 2)) % 2 = ((a / 2) * (q / 2)) % 2 := by
            rw [Nat.mul_mod, hpar, ← Nat.mul_mod]
          rw [neg_one_pow_eq_pow_mod_two, hmod2, ← neg_one_pow_eq_pow_mod_two]
        exact hne (by rw [hleg_mod, hqr, hexp_eq])
      · intro hmem
        have h0 := congrFun (mem_singleton.mp hmem) 0
        rw [hvec0] at h0
        have hq_lt_p : q < p := (hqSp.2.2.trans (Nat.le_mul_of_pos_left Z hM_pos)).trans_lt (hMZ_le.trans_lt hp_gtQ)
        have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hdvd) (by omega)
      · exact notMem_empty _
    have hls := arith_large_sieve_nd Q hQ1 0 ⌈x⌉₊ A hA_box Ω hΩ havoid
    rw [hA_card, pow_one] at hls
    have hnum_le : 2 * (⌈x⌉₊ : ℝ) + 6 * (Q : ℝ) ^ 2 ≤ 10 * x := by
      have hceil : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
      have hQsq : (Q : ℝ) ^ 2 ≤ x := by
        have hfl : (Q : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
          simpa [Q] using Nat.floor_le (show 0 ≤ x ^ (1 / (2 * ((1 : ℕ) : ℝ))) by positivity)
        calc (Q : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
          _ = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      linarith
    -- Lower bound the sieve sum using `sieve_sum_split_of_prod` + `hRankin`
    have hsplit_lb : ∀ r : ℕ, r.Prime → r % 2 = 1 → r ∉ Sj → r ≤ Z →
        (((2 - 1 : ℕ) : ℝ) / (r : ℝ)) ≤ hfacND 1 Ω r := by
      intro r hr hr2 hrSj hrZ
      have hΩr : Ω r = {fun _ => 0} := by
        dsimp [Ω]; rw [dif_neg hrSj, if_pos ⟨hr, hr2, hrZ⟩]
      unfold hfacND
      rw [hΩr, card_singleton, Nat.cast_one, pow_one]
      have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr.one_lt
      simpa using div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith : (r : ℝ) - 1 ≤ (r : ℝ))
    have hZ1 : 1 ≤ Z := le_trans (by norm_num) hZ10
    have hdenom_split := sieve_sum_split_of_prod hZ1 Ω hΩ Sj Sj hSj_pr subset_rfl hMZ_le hsplit_lb
    have hrank := hRankin Z hZ10 Sj
    have hSj_factor : ∀ q ∈ Sj, 2 * (1 + (((2 - 1 : ℕ) : ℝ) / (q : ℝ))) ≤ 1 + hfacND 1 Ω q := by
      intro q hqSj
      have hq := hSj_pr q hqSj
      have hq2 : q ≠ 2 := (mem_filter.mp hqSj).2
      have : Fact q.Prime := ⟨hq⟩
      have hΩq : Ω q = (Fintype.piFinset (fun _ : Fin 1 => range q)).filter
          (fun v => legendreSym q (v 0 : ℤ) ≠ sgn q) := by dsimp [Ω]; rw [dif_pos hqSj]
      have hsgn : sgn q = 1 ∨ sgn q = -1 := by
        dsimp [sgn]
        rcases Nat.even_or_odd ((a / 2) * (q / 2)) with hev | hodd
        · left; exact hev.neg_one_pow
        · right; exact hodd.neg_one_pow
      have hcard := card_legendre_ne (q := q) hq2 hsgn
      have hqodd : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
      have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by have := hq.two_le; exact_mod_cast (by omega : 3 ≤ q)
      have hcard_r : ((Ω q).card : ℝ) = ((q : ℝ) + 1) / 2 := by
        rw [hΩq, hcard]
        have : 2 * ((q + 1) / 2) = q + 1 := by omega
        have h2r : (2 : ℝ) * (((q + 1) / 2 : ℕ) : ℝ) = (q : ℝ) + 1 := by exact_mod_cast this
        linarith
      unfold hfacND
      rw [pow_one, hcard_r]
      have hsub : (q : ℝ) - ((q : ℝ) + 1) / 2 = ((q : ℝ) - 1) / 2 := by ring
      rw [hsub]
      have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hlhs_eq : 1 + ((q : ℝ) + 1) / 2 / (((q : ℝ) - 1) / 2) = 2 * (q : ℝ) / ((q : ℝ) - 1) := by
        field_simp [hq1_pos.ne']; ring
      rw [hlhs_eq]
      norm_num
      rw [le_div_iff₀ hq1_pos]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have : 2 * (1 + (q : ℝ)⁻¹) * ((q : ℝ) - 1) = 2 * (q : ℝ) - 2 / (q : ℝ) := by
        field_simp [hq_pos.ne']; ring
      linarith [show (0 : ℝ) ≤ 2 / (q : ℝ) by positivity]
    let D := ∏ r ∈ Sj.filter (fun r => r.Prime ∧ r % 2 = 1), (1 + ((2 - 1 : ℕ) : ℝ) / (r : ℝ))
    have hD_pos : 0 < D := prod_pos fun r _ => by positivity
    have hSj_filter_eq : Sj.filter (fun r => r.Prime ∧ r % 2 = 1) = Sj := by
      ext r; simp only [mem_filter, and_iff_left_iff_imp]
      intro hr; have hpr := hSj_pr r hr; have hne2 := (mem_filter.mp hr).2
      exact ⟨hpr, by have := hpr.eq_two_or_odd; omega⟩
    have hprod_ge : (2 : ℝ) ^ Sj.card * D ≤ ∏ q ∈ Sj, (1 + hfacND 1 Ω q) := by
      dsimp [D]; rw [hSj_filter_eq, ← prod_const, ← Finset.prod_mul_distrib]
      exact prod_le_prod (fun _ _ => by positivity) hSj_factor
    have h2Sj : (1 / 2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ Sj.card := by
      have h1 : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ Sj.card := pow_le_pow_right₀ (by norm_num) hSj_card
      have h2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      linarith
    have hdenom_lb : (c₂ / 100) * (2 : ℝ) ^ j * Real.log x ≤
        ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND 1 Ω p := by
      have hlogZ' : (1 / 5 : ℝ) * Real.log x ≤ Real.log (Z : ℝ) := by
        have h5 : (1 / (5 * ((1 : ℕ) : ℝ))) = (1 / 5 : ℝ) := by norm_num
        rw [← h5]; exact hlogZ
      calc (c₂ / 100) * (2 : ℝ) ^ j * Real.log x
          ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ j * (c₂ * ((1 / 5 : ℝ) * Real.log x)) := by
            have : (0 : ℝ) ≤ c₂ * (2 : ℝ) ^ j * Real.log x := by positivity
            nlinarith
        _ ≤ (2 : ℝ) ^ Sj.card * (c₂ * Real.log (Z : ℝ)) :=
            mul_le_mul h2Sj (mul_le_mul_of_nonneg_left hlogZ' hc₂.le) (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ Sj.card * D) * ((c₂ * Real.log (Z : ℝ)) / D) := by field_simp [hD_pos.ne']
        _ ≤ (∏ q ∈ Sj, (1 + hfacND 1 Ω q)) *
            (∑ m ∈ (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % 2 = 1 ∧ r ∉ Sj),
              ∏ r ∈ m.primeFactors, (((2 - 1 : ℕ) : ℝ) / (r : ℝ))) :=
            mul_le_mul hprod_ge hrank (by positivity) (prod_nonneg fun q hq => by
              linarith [hfacND_nonneg Ω q (hΩ q (hSj_pr q hq))])
        _ ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND 1 Ω p := hdenom_split
    have hcomb : (Pa.card : ℝ) * ((c₂ / 100) * (2 : ℝ) ^ j * Real.log x) ≤ 10 * x :=
      (mul_le_mul_of_nonneg_left hdenom_lb (Nat.cast_nonneg _)).trans (hls.trans hnum_le)
    rw [← mul_div_assoc, div_le_div_iff₀ hx_pos (by positivity)]
    have : (Pa.card : ℝ) * Real.log x * (2 : ℝ) ^ j ≤ (1000 / c₂) * x := by
      have hc2_pos : 0 < c₂ / 100 := by positivity
      have h1 : (Pa.card : ℝ) * Real.log x * (2 : ℝ) ^ j * (c₂ / 100) ≤ 10 * x := by linarith
      rw [show (1000 / c₂) * x = (10 * x) / (c₂ / 100) by field_simp [hc₂.ne']; ring]
      exact (le_div_iff₀ hc2_pos).mpr h1
    exact this
  have h1 := hcls_bound 1 (Or.inl rfl)
  have h3 := hcls_bound 3 (Or.inr rfl)
  calc (P_all.card : ℝ) * (Real.log x / x)
      ≤ ((P_lo.card : ℝ) + (P_1.card : ℝ) + (P_3.card : ℝ)) * (Real.log x / x) :=
        mul_le_mul_of_nonneg_right hcard_split (by positivity)
    _ = (P_lo.card : ℝ) * (Real.log x / x) + (P_1.card : ℝ) * (Real.log x / x) +
        (P_3.card : ℝ) * (Real.log x / x) := by ring
    _ ≤ 1 / (2 : ℝ) ^ j + (1000 / c₂) / (2 : ℝ) ^ j + (1000 / c₂) / (2 : ℝ) ^ j := by linarith
    _ = C / (2 : ℝ) ^ j := by dsimp [C]; ring

end CaseTwo

section CaseOddPrime




end CaseOddPrime

end Erdos980Main

/-- Elliott's 1967/68 tail estimate for prime exponents `l`:
    `OMA.R_Erdos980_erdos_980_R1.H2`. -/

theorem OMA.solution : OMA.R_Erdos980_erdos_980_variants_erdos_two_R1.H2 :=
  Erdos980H2.tail_of_sieve_pattern_bound Nat.prime_two Erdos980Main.sieve_pattern_bound_two
