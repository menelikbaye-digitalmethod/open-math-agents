import OMAStatements.S_oeis_a085807
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# A085807: compare band assignments by relabeling the vertices

Simultaneous row and column permutations preserve the permanent. Compare matrices
entrywise after such a relabeling. Any strict entry decreases the sum of all
entries, which yields a well-founded reduction of the optimization problem.
The two remaining classes are separated by the location of the unit weight.
Both now require the exact derangement geometric-mean certificate to fail.
Conjugation makes the off-diagonal columns equipopular in each row. Integer
AM-GM and the exact multiplicities of the path bands yield a lower bound
that needs only n-1 weights, even when the unit weight is on the first band.
We prove why every arrangement with unit weight on the first band is irreducible
under this comparison. For the other class, a half rotation excludes profiles
with all complementary pairs inverted. End-interleaving supplies a second family
of comparisons, strict for all strictly increasing weights and n at least three.
A separate growth inequality shows that an unrestricted heavy weight can
reverse the desired direction of an adjacent swap in every even order >= 6.

Source problem: https://oeis.org/A085807. The minimum claim is due to Stefano
Spezia. The congruence part is independent. The pre-existing prime-power
congruence proof (following Qiping Zhou, https://mathoverflow.net/questions/402745)
and verification through order six below are reused from @wispiANt, PR #39174,
Apache-2.0. The required root import does not export that reduction's private
lemmas. This file makes no new claim for either of those results.
-/

-- Credit: @qtyan0721
-- Agent: OpenAI Codex
-- Model: GPT-6
-- The owner chose A085807 and the optimization problem. Codex developed
-- the relabeling and derangement arguments, carried out the exact checks,
-- and formalized the results.

namespace OMA.R_oeis_a085807_R2

open OMA.S_oeis_a085807

open MulAction

private theorem sum_eq_sum_fixed {p : ℕ} [Fact p.Prime] {G A : Type*}
    [Group G] [MulAction G A] [Fintype A] [Fintype (fixedPoints G A)]
    (hG : IsPGroup p G)
    (w : A → ZMod p) (hw : ∀ (g : G) (a : A), w (g • a) = w a) :
    ∑ a, w a = ∑ a : fixedPoints G A, w a.val := by
  classical
  let q : A → Quotient (orbitRel G A) := Quotient.mk''
  have fiber (a : A) : {b // q b = q a} ≃ orbit G a :=
    Equiv.subtypeEquivRight fun b => Quotient.eq''
  have key (a : A) :
      (∑ b : {b // q b = q a}, w b.val) =
        (Fintype.card (orbit G a) : ZMod p) * w a := by
    calc
      _ = ∑ _b : {b // q b = q a}, w a := by
        apply Finset.sum_congr rfl
        intro b _
        have hb : b.val ∈ orbit G a := Quotient.exact' b.property
        obtain ⟨g, hg⟩ := hb
        exact (congrArg w hg.symm).trans (hw g a)
      _ = _ := by simp [Fintype.card_congr (fiber a), nsmul_eq_mul]
  -- In characteristic p, only singleton orbits can contribute to the sum.
  rw [← Fintype.sum_fiberwise q w]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => q a.val) (by simp) ?_ ?_ ?_
  · intro a₁ _ _ a₂ _ _ h
    exact Subtype.ext (mem_fixedPoints'.mp a₂.property a₁.val (Quotient.exact' h))
  · intro b
    refine Quotient.inductionOn' b (fun a _ ha => ?_)
    rw [key a] at ha
    obtain ⟨k, hk⟩ := hG.card_orbit a
    rw [Nat.card_eq_fintype_card] at hk
    have hk0 : k = 0 := by
      by_contra h
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp [hk, pow_succ] at ha
    have hf : a ∈ fixedPoints G A :=
      mem_fixedPoints_iff_card_orbit_eq_one.mpr (by rw [hk, hk0, pow_zero])
    exact ⟨⟨a, hf⟩, Finset.mem_univ _, by simpa [hk, hk0] using ha, rfl⟩
  · intro a _ _
    rw [key, mem_fixedPoints_iff_card_orbit_eq_one.mp a.property, Nat.cast_one, one_mul]

/-- A circulant of prime-power size over the corresponding prime field has permanent
equal to the sum of its weights. -/
private theorem circulant_permanent (p n k : ℕ) [Fact p.Prime] [NeZero n]
    (hn : n = p ^ k) (w : ZMod n → ZMod p) :
    (∑ σ : Equiv.Perm (ZMod n), ∏ x : ZMod n, w (σ x - x)) = ∑ d : ZMod n, w d := by
  classical
  let _ : MulAction (Multiplicative (ZMod n)) (Equiv.Perm (ZMod n)) := by
    exact {
      smul := fun g σ => (Equiv.addRight g.toAdd).permCongr σ
      one_smul := fun σ => by
        apply Equiv.ext
        intro x
        change σ (x + -0) + 0 = σ x
        simp
      mul_smul := fun g h σ => by
        apply Equiv.ext
        intro x
        change σ (x + -(g.toAdd + h.toAdd)) + (g.toAdd + h.toAdd) =
          σ (x + -g.toAdd + -h.toAdd) + h.toAdd + g.toAdd
        rw [show x + -(g.toAdd + h.toAdd) = x + -g.toAdd + -h.toAdd by abel]
        abel
    }
  let weight (σ : Equiv.Perm (ZMod n)) := ∏ x : ZMod n, w (σ x - x)
  have hG : IsPGroup p (Multiplicative (ZMod n)) :=
    IsPGroup.of_card (n := k) (by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, hn])
  have hweight (g : Multiplicative (ZMod n)) (σ : Equiv.Perm (ZMod n)) :
      weight (g • σ) = weight σ := by
    unfold weight
    apply Fintype.prod_equiv (Equiv.addRight (-g.toAdd))
    intro x
    change w (σ (x + -g.toAdd) + g.toAdd - x) = w (σ (x + -g.toAdd) - (x + -g.toAdd))
    congr 1
    abel
  change ∑ σ, weight σ = _
  rw [sum_eq_sum_fixed hG weight hweight]
  symm
  let translations : ZMod n ≃ fixedPoints (Multiplicative (ZMod n)) (Equiv.Perm (ZMod n)) := by
    refine {
      toFun := fun d => ⟨Equiv.addRight d, ?_⟩
      invFun := fun σ => σ.val 0
      left_inv := fun d => zero_add d
      right_inv := ?_
    }
    · rw [mem_fixedPoints]
      intro g
      apply Equiv.ext
      intro x
      change (x + -g.toAdd) + d + g.toAdd = x + d
      abel
    · intro σ
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have h := congrArg (fun τ : Equiv.Perm (ZMod n) => τ x)
        (mem_fixedPoints.mp σ.property (Multiplicative.ofAdd x))
      change σ.val (x + -x) + x = σ.val x at h
      change x + σ.val 0 = σ.val x
      simpa [add_comm] using h
  apply Fintype.sum_equiv translations
  intro d
  change w d = ∏ x : ZMod n, w (x + d - x)
  have hdiff (x : ZMod n) : x + d - x = d := by abel
  simp only [hdiff, Finset.prod_const, Finset.card_univ, ZMod.card, hn, ZMod.pow_card_pow]

private theorem finEquiv_val {p : ℕ} [NeZero p] (i : Fin p) :
    (ZMod.finEquiv p i).val = i.val := by
  cases p
  · exact (NeZero.ne 0 rfl).elim
  · rfl

private theorem signedWeight_sub {p n : ℕ} [NeZero n] (hn : Odd n) (hn0 : (n : ZMod p) = 0)
    (i j : Fin n) :
    (-1 : ZMod p) ^ (ZMod.finEquiv n j - ZMod.finEquiv n i).val *
        ((ZMod.finEquiv n j - ZMod.finEquiv n i).val : ZMod p) =
      (-1 : ZMod p) ^ i.val * (-1) ^ j.val *
        ((Int.natAbs ((i.val : ℤ) - j.val) : ℕ) : ZMod p) := by
  let x := ZMod.finEquiv n i
  let y := ZMod.finEquiv n j
  have hx : x.val = i.val := finEquiv_val i
  have hy : y.val = j.val := finEquiv_val j
  change (-1 : ZMod p) ^ (y - x).val * ((y - x).val : ZMod p) = _
  by_cases hij : i.val ≤ j.val
  · have hval : (y - x).val = j.val - i.val := by
      rw [ZMod.val_sub (a := y) (b := x) (by simpa only [hx, hy] using hij), hx, hy]
    have habs : Int.natAbs ((i.val : ℤ) - j.val) = j.val - i.val := by omega
    have hsign : (-1 : ZMod p) ^ i.val * (-1) ^ j.val = (-1) ^ (j.val - i.val) := by
      rw [← pow_add, show i.val + j.val = 2 * i.val + (j.val - i.val) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hval, hsign, habs]
  · have hval : (x - y).val = i.val - j.val := by
      rw [ZMod.val_sub (a := x) (b := y)
        (by simpa only [hx, hy] using (show j.val ≤ i.val by omega)), hx, hy]
    have hne : x - y ≠ 0 := by
      intro h
      have he := congrArg ZMod.val h
      rw [hval, ZMod.val_zero] at he
      omega
    have hneg : (y - x).val = n - (i.val - j.val) := by
      rw [← neg_sub x y, ZMod.neg_val, if_neg hne, hval]
    have habs : Int.natAbs ((i.val : ℤ) - j.val) = i.val - j.val := by omega
    have hcast : ((n - (i.val - j.val) : ℕ) : ZMod p) = -((i.val - j.val : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by have hi := i.isLt; omega), hn0, zero_sub]
    have hpar : (n - (i.val - j.val)) % 2 = (i.val + j.val + 1) % 2 := by
      obtain ⟨k, hk⟩ := hn
      have hi := i.isLt
      omega
    have hsign : (-1 : ZMod p) ^ (n - (i.val - j.val)) = -((-1) ^ i.val * (-1) ^ j.val) := by
      calc
        _ = (-1 : ZMod p) ^ (i.val + j.val + 1) := by
          rw [neg_one_pow_eq_pow_mod_two (n - (i.val - j.val)),
            neg_one_pow_eq_pow_mod_two (i.val + j.val + 1), hpar]
        _ = _ := by rw [pow_succ, pow_add]; ring
    rw [hneg, habs, hcast, hsign]
    ring

private theorem alternating_sum (R : Type*) [CommRing R] (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1), (-1 : R) ^ i * (i : R)) = (m : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (-1 : R) ^ (2 * m + 2) = 1 := (show Even (2 * m + 2) from ⟨m + 1, by omega⟩).neg_one_pow
    have ho : (-1 : R) ^ (2 * m + 1) = -1 := (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow
    rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, ho,
      show 2 * m + 1 + 1 = 2 * m + 2 by omega, he]
    push_cast
    ring

/-- The permanent congruence holds at every positive power of an odd prime,
modulo the underlying prime. -/
private theorem prime_power_congruence (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k) :
    (p : ℤ) ∣ 2 * a (p ^ k) + 1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let n := p ^ k
  let _ : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hodd : Odd n := (hp.odd_of_ne_two hp2).pow
  have hn0 : (n : ZMod p) = 0 := by
    simp [n, Nat.cast_pow, ne_of_gt hk]
  let e := (ZMod.finEquiv n).toEquiv
  let signedWeight (x : ZMod n) : ZMod p := (-1) ^ x.val * (x.val : ZMod p)
  have ha : (a n : ZMod p) = ∑ σ : Equiv.Perm (ZMod n), ∏ x : ZMod n,
      signedWeight (σ x - x) := by
    simp only [a, matrixPerm, toeplitzMatrix, Int.cast_sum, Int.cast_prod, Int.cast_natCast, id_eq]
    apply Fintype.sum_equiv (e.permCongr)
    intro σ
    rw [← Fintype.prod_equiv e (fun i => signedWeight (e (σ i) - e i)) _
      (fun i => by rw [Equiv.permCongr_apply, e.symm_apply_apply])]
    simp_rw [show ∀ i j : Fin n, signedWeight (e j - e i) = _ from signedWeight_sub hodd hn0,
      Finset.prod_mul_distrib]
    -- The row and column signs have the same product because σ permutes the indices.
    have hsigns : (∏ i : Fin n, (-1 : ZMod p) ^ (σ i).val) =
        ∏ i : Fin n, (-1 : ZMod p) ^ i.val :=
      Fintype.prod_equiv σ _ _ (fun _ => rfl)
    rw [hsigns, ← Finset.prod_mul_distrib]
    simp [← pow_add, ← two_mul, pow_mul]
  change (p : ℤ) ∣ 2 * a n + 1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_one, ha, circulant_permanent p n k rfl]
  have hsum : (∑ x : ZMod n, signedWeight x) =
      ∑ i ∈ Finset.range n, (-1 : ZMod p) ^ i * (i : ZMod p) := by
    rw [← Fin.sum_univ_eq_sum_range]
    symm
    apply Fintype.sum_equiv e
    intro i
    change _ = (-1 : ZMod p) ^ (e i).val * ((e i).val : ZMod p)
    rw [show (e i).val = i.val from finEquiv_val i]
  obtain ⟨m, hm⟩ := hodd
  have hbound : Finset.range n = Finset.range (2 * m + 1) := congrArg Finset.range hm
  rw [hsum, hbound, alternating_sum]
  have hcast : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rwa [← hm]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast

/-- The first conjunct of A085807 holds for every odd prime. -/
private theorem prime_congruence (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℤ) ∣ 2 * a p + 1 := by
  simpa only [pow_one] using prime_power_congruence p 1 hp hp2 Nat.one_pos

open Finset in
/-- Ryser's inclusion-exclusion formula. The proof follows the one by
@cjchaffin in proofs/mo-513259.lean. -/
private theorem matrixPerm_eq_ryser {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixPerm A = ∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℤ)^(n-s.card) * ∏ i, ∑ j ∈ s, A i j := by
  classical
  let S (j : Fin n) : Finset (Fin n → Fin n) := univ.filter fun f => ∀ i, f i ≠ j
  let w (f : Fin n → Fin n) := ∏ i, A i (f i)
  have good (f : Fin n → Fin n) :
      f ∈ (univ.inf (fun j => (S j)ᶜ)) ↔ Function.Surjective f := by
    simp [S, Finset.mem_inf, Function.Surjective]
  have avoid (t : Finset (Fin n)) : t.inf S = Fintype.piFinset (fun _ : Fin n => tᶜ) := by
    ext f
    simp only [Finset.mem_inf, S, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]
    constructor
    · intro h i hi
      exact h (f i) hi i rfl
    · intro h j hj i he
      exact h i (he ▸ hj)
  calc
    _ = ∑ f ∈ (univ.inf (fun j => (S j)ᶜ)), w f := by
      unfold matrixPerm
      apply sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
      · intro σ _; exact (good _).mpr σ.surjective
      · intro σ _ τ _ h; exact Equiv.ext (congrFun h)
      · intro f hf
        have hb := (Finite.surjective_iff_bijective).mp ((good _).mp hf)
        exact ⟨Equiv.ofBijective f hb, mem_univ _, rfl⟩
      · intros; rfl
    _ = ∑ t ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℤ)^t.card • ∑ f ∈ t.inf S, w f :=
      inclusion_exclusion_sum_inf_compl _ _ _
    _ = _ := by
      apply sum_bij (fun t _ => tᶜ)
      · intros; simp
      · intro t _ s _ h; simpa using congrArg (fun v : Finset (Fin n) => vᶜ) h
      · intro s _; exact ⟨sᶜ, by simp, compl_compl s⟩
      · intro t ht
        have hc : t.card ≤ n := by simpa using card_le_univ t
        rw [avoid, show (∑ f ∈ Fintype.piFinset (fun _ : Fin n => tᶜ), w f) =
          ∏ i, ∑ j ∈ tᶜ, A i j from sum_prod_piFinset _ _]
        simp [Finset.card_compl, Nat.sub_sub_self hc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem small_perm_minimum (n : ℕ) (hn : n ≤ 6) :
    ∀ σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, i.val = 0 → (σ i).val = 0) →
      a n ≤ matrixPerm (toeplitzMatrix n (fun k => if hk : k < n then (σ ⟨k, hk⟩).val else 0)) := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  simp only [a, matrixPerm_eq_ryser]
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- The distance matrix minimizes the permanent in dimensions up to six. -/
private theorem minimum_small (n : ℕ) (hn : n ≤ 6) (f : ℕ → ℕ) (hf : f 0 = 0)
    (h : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
    a n ≤ matrixPerm (toeplitzMatrix n f) := by
  have inside (i : Fin n) (hi : i.val ≠ 0) : i.val ∈ Set.Ico 1 n :=
    ⟨Nat.one_le_iff_ne_zero.mpr hi, i.isLt⟩
  let w (i : Fin n) : Fin n := ⟨f i.val, by
    by_cases hi : i.val = 0
    · rw [hi, hf]
      exact Nat.zero_lt_of_lt i.isLt
    · exact (h.mapsTo (inside i hi)).2⟩
  have inj : Function.Injective w := by
    intro i j hij
    have he : f i.val = f j.val := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · exact hi.trans hj.symm
      · have hpos := (h.mapsTo (inside j hj)).1
        rw [hi, hf] at he
        omega
    · by_cases hj : j.val = 0
      · have hpos := (h.mapsTo (inside i hi)).1
        rw [hj, hf] at he
        omega
      · exact h.injOn (inside i hi) (inside j hj) he
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective w inj.bijective_of_finite
  have hz (i : Fin n) (hi : i.val = 0) : (σ i).val = 0 := by
    change f i.val = 0
    rw [hi, hf]
  have hm : toeplitzMatrix n (fun k => if hk : k < n then (σ ⟨k, hk⟩).val else 0) = toeplitzMatrix n f := by
    apply Matrix.ext
    intro i j
    have hd : ((i.val : ℤ) - j.val).natAbs < n := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    simp only [toeplitzMatrix, dif_pos hd]
    rfl
  rw [← hm]
  exact small_perm_minimum n hn σ hz


open Finset

/-- Ordinary AM-GM written as an exact integer inequality. -/
private theorem integer_amgm {ι : Type*} [Fintype ι] (z : ι → ℕ)
    (hc : 0 < Fintype.card ι) :
    (Fintype.card ι) ^ (Fintype.card ι) * (∏ i, z i) ≤ (∑ i, z i) ^ (Fintype.card ι) := by
  classical
  have hR : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hc
  have h := Real.geom_mean_le_arith_mean (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => (z i : ℝ)) (by simp) (by simpa using hR)
    (fun i _ => Nat.cast_nonneg _)
  simp only [one_mul, Real.rpow_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  have p := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) _) h (Fintype.card ι)
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hc.ne',
      div_pow, le_div_iff₀ (pow_pos hR _)] at p
  rw [mul_comm] at p
  exact_mod_cast p

private theorem derangements_positive (m : ℕ) : 0 < numDerangements (m+2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [numDerangements_add_two]
    exact Nat.mul_pos (by omega) (Nat.add_pos_right _ ih)

/-- Conjugation by a transposition fixes the selected row and transports its
off-diagonal columns, so the product on the derangements is perfectly balanced. -/
private theorem derangement_row_balance {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    (∏ σ : derangements (Fin n), w (σ.val i)) ^ (n-1) =
      (∏ j ∈ Finset.univ.erase i, w j) ^ Fintype.card (derangements (Fin n)) := by
  classical
  let S : Finset (derangements (Fin n)) := Finset.univ
  let J : Finset (Fin n) := Finset.univ.erase i
  let eval (σ : derangements (Fin n)) := σ.val i
  let c (j : Fin n) := (S.filter (fun σ => eval σ = j)).card
  have inside (σ : derangements (Fin n)) : eval σ ∈ J := by
    exact Finset.mem_erase.mpr ⟨σ.property i, Finset.mem_univ _⟩
  have equal (j k : Fin n) (hj : j ∈ J) (hk : k ∈ J) : c j = c k := by
    let e := Equiv.swap j k
    have ef : e.symm i = i := by
      simp [e, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hj).1.symm
        (Finset.mem_erase.mp hk).1.symm]
    have act (σ : derangements (Fin n)) : eval (e.derangementsCongr σ) = e (eval σ) := by
      change e (σ.val (e.symm i)) = e (σ.val i)
      rw [ef]
    apply Finset.card_bijective e.derangementsCongr e.derangementsCongr.bijective
    intro σ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, act]
    calc
      eval σ = j ↔ e (eval σ) = e j := e.injective.eq_iff.symm
      _ ↔ _ := by rw [show e j = k by simp [e]]
  have hc (j : Fin n) (hj : j ∈ J) : c j * (n-1) = Fintype.card (derangements (Fin n)) := by
    have tot : S.card = ∑ k ∈ J, c k := Finset.card_eq_sum_card_fiberwise (f := eval) (fun σ _ => inside σ)
    calc
      _ = ∑ _k ∈ J, c j := by simp [J, Nat.mul_comm]
      _ = ∑ k ∈ J, c k := Finset.sum_congr rfl (fun k hk => equal j k hj hk)
      _ = _ := by simpa [S] using tot.symm
  have hrow : (∏ σ ∈ S, w (eval σ)) = ∏ j ∈ J, (w j)^(c j) := by
    rw [← Finset.prod_fiberwise_of_maps_to' (fun σ (_ : σ ∈ S) => inside σ) w]
    simp [c]
  change (∏ σ ∈ S, w (eval σ)) ^ (n-1) = (∏ j ∈ J, w j) ^ _
  rw [hrow, ← Finset.prod_pow, ← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun j hj => by rw [← pow_mul, hc j hj])

/-- Geometric-mean lower bound from all fixed-point-free permutations. Works
for every nonnegative integer matrix, including a matrix with nonzero diagonal. -/
theorem derangement_permanent_bound {n : ℕ} (hn : 2 ≤ n) (W : Fin n → Fin n → ℕ) :
    (numDerangements n) ^ (n-1) * (∏ i, ∏ j ∈ Finset.univ.erase i, W i j) ≤
      (∑ σ : Equiv.Perm (Fin n), ∏ i, W i (σ i)) ^ (n-1) := by
  classical
  let P := derangements (Fin n)
  let N := Fintype.card P
  let term (σ : Equiv.Perm (Fin n)) := ∏ i, W i (σ i)
  let z (σ : P) := term σ.val
  let B := ∏ i, ∏ j ∈ Finset.univ.erase i, W i j
  have hcount : N = numDerangements n := card_derangements_fin_eq_numDerangements
  have hpos : 0 < N := by
    rw [hcount, show n = (n-2)+2 by omega]
    exact derangements_positive _
  have bal : (∏ σ, z σ) ^ (n-1) = B ^ N := by
    dsimp only [z, term, B]
    rw [Finset.prod_comm, ← Finset.prod_pow, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => derangement_row_balance (W i) i)
  have under : (∑ σ, z σ) ≤ ∑ σ, term σ := by
    change (∑ σ : derangements (Fin n), term σ.val) ≤ ∑ σ, term σ
    rw [Finset.sum_set_coe]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have havg := integer_amgm z hpos
  have lhs : (N^(n-1)*B)^N = (N^N * (∏ σ, z σ))^(n-1) := by
    rw [mul_pow, mul_pow, ← bal]
    congr 1
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [← hcount]
  change N^(n-1)*B ≤ (∑ σ, term σ)^(n-1)
  apply (Nat.pow_le_pow_iff_left hpos.ne').mp
  calc
    _ = _ := lhs
    _ ≤ ((∑ σ, z σ)^N)^(n-1) := Nat.pow_le_pow_left havg _
    _ = ((∑ σ, z σ)^(n-1))^N := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_pow_left under _) _

/-- Integer-valued certificate for the matrix in the original A085807 statement. -/
theorem toeplitz_derangement_bound {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℕ) :
    (numDerangements n : ℤ)^(n-1) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, toeplitzMatrix n f i j) ≤
      (matrixPerm (toeplitzMatrix n f))^(n-1) := by
  have b := derangement_permanent_bound hn (fun i j => f (Int.natAbs ((i.val : ℤ) - j.val)))
  unfold matrixPerm toeplitzMatrix
  exact_mod_cast b

/-- Adding the last row and column multiplies the product by the square of
the product on distances 1 through n. -/
private theorem full_band_product (g : ℕ → ℕ) (h0 : g 0 = 1) (n : ℕ) :
    (∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n, g (Nat.dist i j)) =
      ∏ d ∈ Finset.range n, g d ^ (2*(n-d)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have edge : (∏ i ∈ Finset.range n, g (Nat.dist i n)) = ∏ d ∈ Finset.range (n+1), g d := by
      rw [Finset.prod_range_succ' g, h0, mul_one, ← Finset.prod_range_reflect (fun d => g (d+1)) n]
      apply Finset.prod_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      congr 1
      simp only [Nat.dist]
      omega
    have back : (∏ j ∈ Finset.range n, g (Nat.dist n j)) = ∏ d ∈ Finset.range (n+1), g d := by
      simpa only [Nat.dist_comm n] using edge
    calc
      _ = ((∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n, g (Nat.dist i j)) *
            (∏ i ∈ Finset.range n, g (Nat.dist i n))) *
            ((∏ j ∈ Finset.range n, g (Nat.dist n j)) * g (Nat.dist n n)) := by
        rw [Finset.prod_range_succ]
        simp_rw [Finset.prod_range_succ (fun j => g (Nat.dist _ j)) n]
        rw [Finset.prod_mul_distrib]
      _ = (∏ d ∈ Finset.range n, g d ^ (2*(n-d))) * (∏ d ∈ Finset.range (n+1), g d)^2 := by
        rw [ih, edge, back, Nat.dist_self, h0]; ring
      _ = _ := by
        rw [Finset.prod_range_succ (fun d => g d ^ (2*(n+1-d))) n, Finset.prod_range_succ g n, mul_pow,
          ← Finset.prod_pow, ← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        · apply Finset.prod_congr rfl
          intro d hd
          have := Finset.mem_range.mp hd
          rw [← pow_add, show 2*(n-d)+2 = 2*(n+1-d) by omega]
        · simp

theorem off_diagonal_band_product (n : ℕ) (f : ℕ → ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f (Int.natAbs ((i.val : ℤ) - j.val))) =
      ∏ d ∈ Finset.Ico 1 n, f d ^ (2*(n-d)) := by
  classical
  let g (d : ℕ) := if d=0 then 1 else f d
  have h0 : g 0 = 1 := by simp [g]
  have rows (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, f (Int.natAbs ((i.val : ℤ) - j.val))) =
        ∏ j : Fin n, g (Nat.dist i.val j.val) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.dist_self, h0, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    have hne : i.val ≠ j.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
    have he : Int.natAbs ((i.val : ℤ) - j.val) = Nat.dist i.val j.val := by unfold Nat.dist; omega
    have hp : Nat.dist i.val j.val ≠ 0 := by unfold Nat.dist; omega
    simp [g, he, hp]
  rw [Finset.prod_congr rfl (fun i _ => rows i)]
  have rowRange (i : Fin n) : (∏ j : Fin n, g (Nat.dist i.val j.val)) =
      ∏ j ∈ Finset.range n, g (Nat.dist i.val j) := Fin.prod_univ_eq_prod_range (fun j : ℕ => g (Nat.dist i.val j)) n
  rw [Finset.prod_congr rfl (fun i _ => rowRange i)]
  rw [Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Finset.range n, g (Nat.dist i j)) n,
      full_band_product g h0]
  cases n with
  | zero => simp
  | succ n =>
    have inter : (Finset.range (n+1)).erase 0 = Finset.Ico 1 (n+1) := by
      ext d; simp; omega
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ n)) , h0, one_pow, mul_one, inter]
    apply Finset.prod_congr rfl
    intro d hd
    have hn := (Finset.mem_Ico.mp hd).1
    simp [g, show d ≠ 0 by omega]

/-- Evaluating the right-hand side only requires n-1 powers of band weights. -/
theorem band_certificate_bound {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℕ) :
    (numDerangements n : ℤ)^(n-1) *
        (∏ d ∈ Finset.Ico 1 n, (f d : ℤ) ^ (2*(n-d))) ≤
      (matrixPerm (toeplitzMatrix n f)) ^ (n-1) := by
  have h := derangement_permanent_bound hn (fun i j => f (Int.natAbs ((i.val : ℤ) - j.val)))
  rw [off_diagonal_band_product] at h
  unfold matrixPerm toeplitzMatrix
  exact_mod_cast h
/-- Twice the total displacement of a permutation on a path is at most n². -/
theorem displacement_budget (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    2 * (∑ i : Fin n, Int.natAbs ((i.val : ℤ) - (σ i).val)) ≤ n*n := by
  let radius (m i : ℕ) := Int.natAbs (2*(i:ℤ) - (m:ℤ) + 1)
  have centered : ∀ m, 2 * (∑ i : Fin m, radius m i.val) ≤ m*m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | m
      · simp
      · simp [radius]
      · have hs : (∑ i : Fin (m+2), radius (m+2) i.val) =
            (∑ i : Fin m, radius m i.val) + 2*(m+1) := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have hh (i : Fin m) :
              radius (m+2) ((i.castSucc).succ).val = radius m i.val := by
            dsimp [radius]; congr 1; ring
          simp_rw [hh]
          have hl : radius (m+2) (0 : Fin (m+2)).val = m+1 := by
            simp only [radius, Fin.val_zero]; omega
          have hr : radius (m+2) ((Fin.last m).succ).val = m+1 := by
            dsimp [radius]; omega
          rw [hl,hr]; omega
        rw [hs]
        have hsmall := ih m (by omega)
        nlinarith
  have pair (i : Fin n) : 2 * Int.natAbs ((i.val : ℤ) - (σ i).val) ≤
      radius n i.val + radius n (σ i).val := by dsimp [radius]; omega
  calc
    _ = ∑ i : Fin n, 2 * Int.natAbs ((i.val : ℤ) - (σ i).val) := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum (fun i _ => pair i)
    _ = 2 * (∑ i : Fin n, radius n i.val) := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => radius n i.val), two_mul]
    _ ≤ _ := centered n

/-- A uniform upper bound for the comparator in the statement. Every term of
the distance permanent is bounded by (n/2)^n and fixed points contribute zero. -/
theorem natural_permanent_upper {n : ℕ} (hn : 2 ≤ n) :
    (2:ℤ)^n * a n ≤ (numDerangements n : ℤ) * (n:ℤ)^n := by
  classical
  let w (σ : Equiv.Perm (Fin n)) (i : Fin n) := Int.natAbs ((i.val : ℤ) - (σ i).val)
  let term (σ : Equiv.Perm (Fin n)) := ∏ i, w σ i
  have bound (σ : Equiv.Perm (Fin n)) : 2^n * term σ ≤ n^n := by
    have hmean := integer_amgm (w σ) (by simpa using (show 0<n by omega))
    simp only [Fintype.card_fin] at hmean
    have both : n^n * (2^n * term σ) ≤ n^n * n^n := calc
      _ = 2^n * (n^n * (∏ i, w σ i)) := by dsimp [term]; ac_rfl
      _ ≤ 2^n * (∑ i, w σ i)^n := Nat.mul_le_mul_left _ hmean
      _ = (2 * (∑ i, w σ i))^n := (mul_pow _ _ _).symm
      _ ≤ (n*n)^n := Nat.pow_le_pow_left (displacement_budget n σ) _
      _ = _ := mul_pow _ _ _
    exact Nat.le_of_mul_le_mul_left both (Nat.pow_pos (by omega))
  have only : (∑ σ : Equiv.Perm (Fin n), term σ) = ∑ σ : derangements (Fin n), term σ.val := by
    rw [Finset.sum_set_coe]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro σ _ hs
    have bad : ¬ ∀ i, σ i ≠ i := fun h => hs (Set.mem_toFinset.mpr h)
    push Not at bad
    obtain ⟨i, hi⟩ := bad
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [w, hi]
  have certificate : 2^n * (∑ σ : Equiv.Perm (Fin n), term σ) ≤ numDerangements n * n^n := by
    rw [only, Finset.mul_sum]
    calc
      _ ≤ ∑ _σ : derangements (Fin n), n^n := Finset.sum_le_sum (fun σ _ => bound σ.val)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_derangements_fin_eq_numDerangements]; rfl
  unfold a matrixPerm toeplitzMatrix
  dsimp only [term,w] at certificate
  exact_mod_cast certificate

/-- A certificate with no occurrence of the natural permanent or of a
derangement count in its input. -/
theorem strict_of_band_size {n : ℕ} (hn : 2 ≤ n) (f : ℕ → ℕ)
    (h : (n:ℤ)^(n*(n-1)) < (2:ℤ)^(n*(n-1)) *
      (∏ d ∈ Finset.Ico 1 n, (f d : ℤ)^(2*(n-d)))) :
    a n < matrixPerm (toeplitzMatrix n f) := by
  let D : ℤ := numDerangements n
  let B : ℤ := ∏ d ∈ Finset.Ico 1 n, (f d : ℤ)^(2*(n-d))
  have hD : 0 < D := by
    change 0 < (numDerangements n : ℤ)
    exact_mod_cast (show 0 < numDerangements n from
      by rw [show n=(n-2)+2 by omega]; exact derangements_positive _)
  have nonneg (w : ℕ → ℕ) : 0 ≤ matrixPerm (toeplitzMatrix n w) := by
    unfold matrixPerm toeplitzMatrix
    exact Finset.sum_nonneg (fun σ _ => Finset.prod_nonneg fun i _ => Int.natCast_nonneg _)
  by_contra! rev
  have hb : D^(n-1)*B ≤ (a n)^(n-1) := (band_certificate_bound hn f).trans
    (pow_le_pow_left₀ (nonneg f) rev _)
  have impossible : D^(n-1)*(n:ℤ)^(n*(n-1)) < D^(n-1)*(n:ℤ)^(n*(n-1)) := calc
    _ < D^(n-1)*((2:ℤ)^(n*(n-1))*B) := mul_lt_mul_of_pos_left h (pow_pos hD _)
    _ = ((2:ℤ)^n)^(n-1)*(D^(n-1)*B) := by rw [pow_mul]; ring
    _ ≤ ((2:ℤ)^n)^(n-1)*(a n)^(n-1) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((2:ℤ)^n*a n)^(n-1) := (mul_pow ..).symm
    _ ≤ (D*(n:ℤ)^n)^(n-1) := pow_le_pow_left₀ (mul_nonneg (by positivity) (nonneg id))
      (natural_permanent_upper hn) _
    _ = _ := by rw [mul_pow, pow_mul]
  exact (lt_irrefl _ impossible)

/-- Integer two-block AM-GM. Taking q=1 bounds every complementary pair;
q=3 gives the extra factor on distances at most one quarter of the order. -/
theorem two_block_amgm {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (q : ℕ) :
    q^l * (k+l)^(k+l) ≤ (q+1)^(k+l) * (k^k*l^l) := by
  let z : Fin k ⊕ Fin l → ℕ := Sum.elim (fun _ => l) (fun _ => q*k)
  have hz := integer_amgm z (by simp; omega)
  have havg : (k+l)^(k+l) * (l^k*(q*k)^l) ≤ (k*l+l*(q*k))^(k+l) := by
    simpa [z, Fintype.prod_sum_type, Fintype.sum_sum_type, Nat.mul_comm, Nat.add_comm] using hz
  have both : (l^k*k^l) * (q^l*(k+l)^(k+l)) ≤
      (l^k*k^l)*((q+1)^(k+l)*(k^k*l^l)) := calc
    _ = (k+l)^(k+l) * (l^k*(q*k)^l) := by rw [mul_pow]; ring
    _ ≤ (k*l+l*(q*k))^(k+l) := havg
    _ = ((q+1)*(k*l))^(k+l) := by congr 1; ring
    _ = _ := by simp only [mul_pow, pow_add]; ring
  exact Nat.le_of_mul_le_mul_left both (Nat.mul_pos (Nat.pow_pos hl) (Nat.pow_pos hk))

private theorem complementary_gain (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) (hn : k+l=n) :
    let R := (2:ℝ)^n * ((k:ℝ)^k * (l:ℝ)^l) / (n:ℝ)^n
    1 ≤ R ∧ (4*k ≤ n → (2:ℝ)^n ≤ R^8) := by
  let R := (2:ℝ)^n * ((k:ℝ)^k * (l:ℝ)^l) / (n:ℝ)^n
  have hpos : 0 < (n:ℝ)^n := pow_pos (by exact_mod_cast (show 0<n by omega)) _
  have h1 : (n:ℝ)^n ≤ (2:ℝ)^n * ((k:ℝ)^k * (l:ℝ)^l) := by
    have h := two_block_amgm hk hl 1
    rw [hn] at h
    norm_num at h
    exact_mod_cast h
  have h3 : (3:ℝ)^l*(n:ℝ)^n ≤ (4:ℝ)^n*((k:ℝ)^k*(l:ℝ)^l) := by
    have h := two_block_amgm hk hl 3
    rw [hn] at h
    exact_mod_cast h
  change 1 ≤ R ∧ _
  refine ⟨(le_div_iff₀ hpos).mpr (by simpa using h1), ?_⟩
  intro hquarter
  have factor : (3:ℝ)^l ≤ 2^n*R := calc
    _ ≤ (4^n*((k:ℝ)^k*(l:ℝ)^l))/(n:ℝ)^n := (le_div_iff₀ hpos).mpr h3
    _ = _ := by
      dsimp [R]
      rw [show (4:ℝ)^n = 2^n*2^n by rw [← mul_pow]; norm_num]
      ring
  have gain : ((2:ℝ)^n)^8 * 2^n ≤ (2^n*R)^8 := calc
    _ = ((2:ℝ)^9)^n := by simp only [← pow_mul, ← pow_add]; congr 1; omega
    _ ≤ ((3:ℝ)^6)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (3:ℝ)^(6*n) := (pow_mul ..).symm
    _ ≤ (3:ℝ)^(l*8) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((3:ℝ)^l)^8 := pow_mul ..
    _ ≤ _ := pow_le_pow_left₀ (by positivity) factor 8
  rw [mul_pow] at gain
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < ((2:ℝ)^n)^8)).mp gain

private theorem powers_of_two_budget (n : ℕ) (hn : 288 ≤ n) : n ≤ 2^(n/32) := by
  have step (m : ℕ) : 9 ≤ m → 32*m+31 ≤ 2^m := by
    intro h
    induction m, h using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  exact (show n ≤ 32*(n/32)+31 by omega).trans (step _ (by omega))

/-- The normalized full-reversal product has enough surplus to pay for
putting the two endpoint weights back, uniformly from order 288. -/
private theorem reversal_product_surplus (n : ℕ) (hn : 288 ≤ n) :
    let S := Finset.Ico 1 n
    let r (d : ℕ) := (2:ℝ)^n * ((d:ℝ)^d * ((n-d:ℕ):ℝ)^(n-d)) / (n:ℝ)^n
    (((n-1:ℕ):ℝ)^(2*(n-2))) < ∏ d ∈ S, r d := by
  classical
  let S := Finset.Ico 1 n
  let small := Finset.Ico 1 (n/4+1)
  let large := Finset.Ico (n-n/4) n
  let U := small ∪ large
  let R (d : ℕ) := (2:ℝ)^n*((d:ℝ)^d * ((n-d:ℕ):ℝ)^(n-d))/(n:ℝ)^n
  change _ < ∏ d ∈ S, R d
  have separate : Disjoint small large := by
    apply Finset.disjoint_left.mpr
    intro d hd ht
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hd
    obtain ⟨c,e⟩ := Finset.mem_Ico.mp ht
    omega
  have cardU : U.card = 2*(n/4) := by
    dsimp only [U]
    rw [Finset.card_union_of_disjoint separate]
    simp only [small,large,Nat.card_Ico]
    omega
  have within : U ⊆ S := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    all_goals
      obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp h
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have ordinary {d : ℕ} (hd : d ∈ S) := by
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hd
    exact complementary_gain d (n-d) n (by omega) (by omega) (by omega)
  have boosted {d : ℕ} (hd : d ∈ U) : (2:ℝ)^n ≤ (R d)^8 := by
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp h
      exact (ordinary (within hd)).2 (by omega)
    · obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp h
      have hh := (complementary_gain (n-d) d n (by omega) (by omega) (by omega)).2 (by omega)
      simpa only [R,mul_comm (((n-d:ℕ):ℝ)^(n-d)) ((d:ℝ)^d)] using hh
  have total : (2:ℝ)^(n*(2*(n/4))) ≤ (∏ d ∈ S, R d)^8 := calc
    _ = ∏ d ∈ S, if d ∈ U then (2:ℝ)^n else 1 := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr within, Finset.prod_const, cardU, pow_mul]
    _ ≤ ∏ d ∈ S, (R d)^8 := by
      apply Finset.prod_le_prod
      · intro d hd; split <;> positivity
      · intro d hd; split
        · rename_i hu; exact boosted hu
        · exact one_le_pow₀ (ordinary hd).1
    _ = _ := Finset.prod_pow _ _ _
  have capacity : (n:ℝ)^(16*n) ≤ (2:ℝ)^(n*(2*(n/4))) := calc
    _ ≤ ((2:ℝ)^(n/32))^(16*n) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast powers_of_two_budget n hn) _
    _ = (2:ℝ)^((n/32)*(16*n)) := (pow_mul ..).symm
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      have h : 8*(n/32) ≤ n/4 := by omega
      nlinarith [Nat.mul_le_mul_right n h]
  have hold : (n:ℝ)^(2*n) ≤ ∏ d ∈ S, R d := by
    apply (pow_le_pow_iff_left₀ (by positivity) (Finset.prod_nonneg fun d hd => (zero_le_one.trans (ordinary hd).1)) (by decide : 8 ≠ 0)).mp
    rw [← pow_mul, show 2*n*8=16*n by omega]
    exact capacity.trans total
  calc
    _ ≤ (n:ℝ)^(2*(n-2)) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.sub_le n 1)) _
    _ < (n:ℝ)^(2*n) := pow_lt_pow_right₀ (by exact_mod_cast (show 1<n by omega)) (by omega)
    _ ≤ _ := hold

/-- Keep the nearest and farthest bands fixed and reverse every other band.
For all n >= 288 the symbolic certificate alone proves strict comparison.
No hypothesis on the nonnegative diagonal is needed. -/
theorem middle_reversal_large {n : ℕ} (hn : 288 ≤ n) (f : ℕ → ℕ)
    (first : f 1 = 1) (last : f (n-1) = n-1)
    (middle : ∀ d, 1 < d → d < n-1 → f d = n-d) :
    a n < matrixPerm (toeplitzMatrix n f) := by
  classical
  let S := Finset.Ico 1 n
  let E := (S.erase 1).erase (n-1)
  let K : ℝ := ((n-1:ℕ):ℝ)
  let F (d : ℕ) : ℝ := (f d:ℝ)^(n-d)
  let G (d : ℕ) : ℝ := ((n-d:ℕ):ℝ)^(n-d)
  let C := (2:ℝ)^n / (n:ℝ)^n
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hK : 0 < K := by dsimp only [K]; exact_mod_cast (show 0 < n-1 by omega)
  have sizeS : S.card = n-1 := Nat.card_Ico _ _
  have reflect : (∏ d ∈ S, (d:ℝ)^d) = ∏ d ∈ S, G d := by
    apply Finset.prod_bij (fun d _ => n-d)
    · intro d hd
      have h := Finset.mem_Ico.mp hd
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hh
      have := Finset.mem_Ico.mp ha
      have := Finset.mem_Ico.mp hb
      omega
    · intro d hd
      have h := Finset.mem_Ico.mp hd
      exact ⟨n-d,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro d hd
      have h := Finset.mem_Ico.mp hd
      simp [G,show n-(n-d)=d by omega]
  have hfull : (∏ d ∈ S, (2:ℝ)^n * ((d:ℝ)^d * G d) / (n:ℝ)^n) =
      C^(n-1)*(∏ d ∈ S, G d)^2 := by
    calc
      _ = ∏ d ∈ S, C * ((d:ℝ)^d*G d) := by
        apply Finset.prod_congr rfl; intro d hd; dsimp [C]; ring
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,sizeS,reflect]
        ring
  have hmem1 : 1 ∈ S := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hmemL : n-1 ∈ S.erase 1 := Finset.mem_erase.mpr
    ⟨by omega,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
  have ends (v : ℕ → ℝ) : (∏ d ∈ S, v d) = v 1 * (v (n-1) * ∏ d ∈ E, v d) := by
    calc
      _ = v 1 * ∏ d ∈ S.erase 1, v d := (Finset.mul_prod_erase S v hmem1).symm
      _ = _ := by rw [Finset.mul_prod_erase (S.erase 1) v hmemL]
  have same : (∏ d ∈ E, G d) = ∏ d ∈ E, F d := by
    apply Finset.prod_congr rfl
    intro d hd
    obtain ⟨hl,h⟩ := Finset.mem_erase.mp hd
    obtain ⟨h1,hs⟩ := Finset.mem_erase.mp h
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hs
    dsimp only [F,G]; rw [middle d (by omega) (by omega)]
  have endDist : n-(n-1)=1 := by omega
  have gfirst : G 1 = K^(n-1) := rfl
  have glast : G (n-1) = 1 := by simp [G,endDist]
  have ffirst : F 1 = 1 := by simp [F,first]
  have flast : F (n-1) = K := by simp [F,last,endDist,K]
  have powerK : K^(n-1) = K^(n-2)*K := by
    calc _ = K^((n-2)+1) := congrArg (fun t : ℕ => K^t) (by omega)
         _ = _ := pow_succ ..
  have restore : (∏ d ∈ S, G d) = K^(n-2)*(∏ d ∈ S,F d) := by
    rw [ends G,ends F,same,gfirst,glast,ffirst,flast,powerK]
    ring
  have B : (∏ d ∈ S,(f d:ℝ)^(2*(n-d))) = (∏ d ∈ S,F d)^2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun d _ => by dsimp only [F]; rw [← pow_mul,Nat.mul_comm])
  have hx := reversal_product_surplus n hn
  change K^(2*(n-2)) < (∏ d ∈ S,(2:ℝ)^n*((d:ℝ)^d*G d)/(n:ℝ)^n) at hx
  rw [hfull, restore, mul_pow, ← pow_mul, Nat.mul_comm (n-2) 2] at hx
  have gain : 1 < C^(n-1)*(∏ d ∈ S, F d)^2 := by
    apply (mul_lt_mul_iff_right₀ (pow_pos hK (2*(n-2)))).mp
    simpa only [mul_one, mul_left_comm, mul_assoc, mul_comm] using hx
  have ratio : 1 < ((2:ℝ)^(n*(n-1))*(∏ d ∈ S,F d)^2)/(n:ℝ)^(n*(n-1)) := by
    convert gain using 1
    dsimp only [C]
    rw [div_pow, pow_mul, pow_mul]
    ring
  have done : (n:ℝ)^(n*(n-1)) < (2:ℝ)^(n*(n-1)) *
      (∏ d ∈ S, (f d:ℝ)^(2*(n-d))) := by
    rw [B]
    simpa using (lt_div_iff₀ (pow_pos hnR (n*(n-1)))).mp ratio
  apply strict_of_band_size (by omega : 2 ≤ n)
  exact_mod_cast done

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
/-- These 248 integer inequalities use only the band product, no permutations. -/
private theorem finite_coarse_certificates :
    ∀ i : Fin 248, let n := i.val+40
    let f (d : ℕ) := if d=1 then 1 else if d=n-1 then n-1 else n-d
    n^(n*(n-1)) < 2^(n*(n-1)) *
      (∏ d ∈ Finset.Ico 1 n, (f d)^(2*(n-d))) := by
  decide +kernel

/-- Finite coarse certificates cover the gap to the uniform tail estimate. -/
theorem middle_reversal_from_forty {n : ℕ} (hn : 40 ≤ n) (f : ℕ → ℕ)
    (first : f 1 = 1) (last : f (n-1) = n-1)
    (middle : ∀ d, 1 < d → d < n-1 → f d = n-d) :
    a n < matrixPerm (toeplitzMatrix n f) := by
  by_cases huge : 288 ≤ n
  · exact middle_reversal_large huge f first last middle
  let i : Fin 248 := ⟨n-40,by omega⟩
  have arith := finite_coarse_certificates i
  dsimp only at arith
  rw [show i.val + 40 = n by dsimp [i]; omega] at arith
  have same : (∏ d ∈ Finset.Ico 1 n, (if d=1 then 1 else if d=n-1 then n-1 else n-d)^(2*(n-d))) =
      ∏ d ∈ Finset.Ico 1 n, f d ^ (2*(n-d)) := by
    refine Finset.prod_congr rfl fun d hd => ?_
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hd
    by_cases h1 : d=1
    · simp [h1,first]
    by_cases hlast : d=n-1
    · simp [hlast,last,show n-1≠1 by omega]
    simp [h1,hlast,middle d (by omega) (by omega)]
  rw [same] at arith
  apply strict_of_band_size (by omega : 2 ≤ n)
  exact_mod_cast arith

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
/-- Exact evaluation for the small canonical matrices, using Ryser's formula
and the Lean kernel. These cases include the first nonidentity middle reversal. -/
private theorem middle_reversal_small_cases :
    ∀ i : Fin 7, let n := i.val+5
      let w (d : ℕ) := if d=0 then 0 else if d=1 then 1 else if d=n-1 then n-1 else n-d
      a n < matrixPerm (toeplitzMatrix n w) := by
  simp only [a, matrixPerm_eq_ryser]
  decide +kernel

/-- The canonical profile also minimizes the diagonal: allowing an arbitrary
nonnegative diagonal in the comparison cannot decrease its permanent. -/
theorem middle_reversal_proved_ranges {n : ℕ}
    (hn : (5 ≤ n ∧ n ≤ 11) ∨ 40 ≤ n) (f : ℕ → ℕ)
    (first : f 1 = 1) (last : f (n-1) = n-1)
    (middle : ∀ d, 1 < d → d < n-1 → f d = n-d) :
    a n < matrixPerm (toeplitzMatrix n f) := by
  rcases hn with hn | hn
  · let w (d : ℕ) := if d=0 then 0 else if d=1 then 1 else if d=n-1 then n-1 else n-d
    let i : Fin 7 := ⟨n-5,by omega⟩
    have strict := middle_reversal_small_cases i
    dsimp only at strict
    rw [show i.val+5=n by dsimp [i]; omega] at strict
    have canonical : a n < matrixPerm (toeplitzMatrix n w) := strict
    apply canonical.trans_le
    unfold matrixPerm
    apply Finset.sum_le_sum
    intro σ _
    apply Finset.prod_le_prod (fun i _ => Int.natCast_nonneg _)
    intro j _
    let d := Int.natAbs ((j.val : ℤ)-(σ j).val)
    have hd : d<n := by dsimp [d]; have := j.isLt; have := (σ j).isLt; omega
    change (w d : ℤ) ≤ f d
    by_cases h0 : d=0
    · simp [w,h0]
    by_cases h1 : d=1
    · simp [w,h1,first]
    by_cases hL : d=n-1
    · simp [w,hL,last,show n-1≠0 by omega,show n-1≠1 by omega]
    simp [w,h0,h1,hL,middle d (by omega) (by omega)]
  · exact middle_reversal_from_forty hn f first last middle

/-- Split a subset uniquely by its intersections with two disjoint parts. -/
private theorem subset_sum_union {α : Type*} [DecidableEq α] (s t : Finset α)
    (dis : Disjoint s t) (H : Finset α → ℤ) :
    (∑ v ∈ (s ∪ t).powerset, H v) =
      ∑ u ∈ s.powerset, ∑ v ∈ t.powerset, H (u ∪ v) := by
  classical
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun x _ => x.1 ∪ x.2)
  · intro x hx
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hx
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv))
  · intro x hx y hy hh
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_product.mp hx
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_product.mp hy
    have a := Finset.mem_powerset.mp hx₁
    have b := Finset.mem_powerset.mp hx₂
    have c := Finset.mem_powerset.mp hy₁
    have d := Finset.mem_powerset.mp hy₂
    have sep := Finset.disjoint_left.mp dis
    apply Prod.ext
    all_goals
      ext z
      have he := Finset.ext_iff.mp hh z
      simp only [Finset.mem_union] at he
      grind
  · intro z hz
    refine ⟨(z ∩ s,z ∩ t),Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩,?_⟩
    have sub := Finset.mem_powerset.mp hz
    ext j
    simp only [Finset.mem_union,Finset.mem_inter]
    have : j ∈ z → j ∈ s ∨ j ∈ t := fun hj => Finset.mem_union.mp (sub hj)
    tauto
  · intro x hx; rfl

/-- Ryser subsets with the same numbers of columns from each block have
identical summands. A block of size s supplies binomial(s,k) subsets of size k. -/
private theorem sum_subsets_grouped {α V : Type*} [DecidableEq α] [AddCommMonoid V]
    (base : Finset α) (cat : α → ℕ) (v : ℕ → V) (G : V → ℤ) (bs : List ℕ) (nodup : bs.Nodup) (acc : V) :
    (∑ t ∈ (base.filter (fun j => cat j ∈ bs)).powerset, G (acc + ∑ j ∈ t,v (cat j))) =
      (bs.foldr (fun b rest z =>
        let m := (base.filter (fun j => cat j=b)).card
        ∑ k ∈ Finset.range (m+1), (Nat.choose m k : ℤ)*rest (z+k • v b))
        G) acc := by
  classical
  induction bs generalizing acc with
  | nil => simp
  | cons b ts ih =>
    have nod := List.nodup_cons.mp nodup
    let S := base.filter (fun j => cat j=b)
    let T := base.filter (fun j => cat j∈ts)
    have decomp : base.filter (fun j => cat j∈b::ts) = S ∪ T := by
      ext j; simp [S,T]; tauto
    have dis : Disjoint S T := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hq
      have h1 := (Finset.mem_filter.mp hj).2
      have h2 := (Finset.mem_filter.mp hq).2
      exact nod.1 (h1 ▸ h2)
    rw [decomp,subset_sum_union S T dis]
    have intern (u : Finset α) (hu : u ∈ S.powerset) (t : Finset α) (ht : t ∈ T.powerset) :
        G (acc + ∑ j ∈ u ∪ t,v (cat j)) =
          G (acc+u.card • v b + ∑ j ∈ t,v (cat j)) := by
      have sub := Finset.mem_powerset.mp hu
      have eq : (∑ j ∈ u,v (cat j)) = u.card • v b := by
        calc
          _ = ∑ _j ∈ u,v b := Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp (sub hj)).2])
          _ = _ := Finset.sum_const _
      rw [Finset.sum_union (dis.mono sub (Finset.mem_powerset.mp ht)),eq,add_assoc]
    let next (k:ℕ) := ∑ t ∈ T.powerset, G (acc + k • v b + ∑ j ∈ t,v (cat j))
    calc
      _ = ∑ u ∈ S.powerset, next u.card := Finset.sum_congr rfl
        (fun u hu => Finset.sum_congr rfl (fun t ht => intern u hu t ht))
      _ = ∑ k ∈ Finset.range (S.card+1), (Nat.choose S.card k : ℤ)*next k := by
        rw [Finset.sum_powerset]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_powersetCard, nsmul_eq_mul]
      _ = _ := by
        simp only [List.foldr_cons]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show next k = _ from ih nod.2 (acc+k • v b)]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32768 in
/-- Collapse nearby columns to their largest distance in each row. Ryser's
formula for that majorant only needs the occupancy counts in each block. -/
theorem middle_reversal_moderate {n : ℕ} (lo : 12 ≤ n) (hi : n ≤ 39) (f : ℕ → ℕ)
    (first : f 1 = 1) (last : f (n-1) = n-1)
    (middle : ∀ d, 1 < d → d < n-1 → f d = n-d) :
    a n < matrixPerm (toeplitzMatrix n f) := by
  let width (m : ℕ) := if m ≤ 13 then 2 else if m ≤ 16 then 3 else if m ≤ 18 then 4
    else if m ≤ 20 then 5 else if m ≤ 22 then 6 else if m ≤ 25 then 7 else if m ≤ 27 then 8
    else if m ≤ 30 then 9 else if m ≤ 32 then 11 else if m ≤ 33 then 12
    else if m ≤ 35 then 13 else if m ≤ 37 then 14 else if m ≤ 38 then 15 else 16
  let types (m w : ℕ) := List.range ((m-1)/w+1)
  let cnt (m w b : ℕ) := ((Finset.univ : Finset (Fin m)).filter (fun j => j.val/w=b)).card
  let weight (m w b i : ℕ) := max (Nat.dist i (b*w)) (Nat.dist i (min m ((b+1)*w)-1))
  let v (m w b : ℕ) : ℕ × (ℕ → ℕ) := (1,weight m w b)
  let G (m : ℕ) (z : ℕ × (ℕ → ℕ)) : ℤ := (-1:ℤ)^(m-z.1) * ∏ i : Fin m, (z.2 i.val : ℤ)
  let upper (m w : ℕ) := ((types m w).foldr (fun b rest z =>
    let c := cnt m w b
    ∑ k ∈ Finset.range (c+1), (Nat.choose c k:ℤ) * rest (z+k • v m w b)) (G m)) 0
  let canonical (m d : ℕ) := if d=1 then 1 else if d=m-1 then m-1 else m-d
  have is_upper (m w : ℕ) (hm : 0 < m) (hw : 0 < w) : a m ≤ upper m w := by
    classical
    let M : Matrix (Fin m) (Fin m) ℤ := fun i j => (weight m w (j.val/w) i.val : ℤ)
    have geom (i j : Fin m) : Int.natAbs ((i.val:ℤ)-j.val) ≤ weight m w (j.val/w) i.val := by
      have left := Nat.div_mul_le_self j.val w
      have right := Nat.lt_mul_div_succ j.val hw
      have inside := j.isLt
      have htop : j.val < (j.val/w+1)*w := by simpa only [Nat.mul_comm w] using right
      dsimp [weight,Nat.dist]
      omega
    have major : a m ≤ matrixPerm M := by
      unfold a matrixPerm
      exact Finset.sum_le_sum fun σ _ => Finset.prod_le_prod
        (fun i _ => Int.natCast_nonneg _) fun i _ => by
          change (Int.natAbs ((i.val:ℤ)-(σ i).val) : ℤ) ≤ (weight m w ((σ i).val/w) i.val : ℤ)
          exact_mod_cast geom i (σ i)
    apply major.trans_eq
    rw [matrixPerm_eq_ryser]
    let tag (j : Fin m) := j.val/w
    have tags (j : Fin m) : tag j ∈ types m w := by
      apply List.mem_range.mpr
      have h : j.val ≤ m-1 := by have := j.isLt; omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right h)
    have alltags : ((Finset.univ : Finset (Fin m)).filter (fun j => tag j ∈ types m w)) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => tags j
    have compressed := sum_subsets_grouped (Finset.univ : Finset (Fin m)) tag (v m w) (G m)
      (types m w) (List.nodup_range) 0
    rw [alltags] at compressed
    change _ = _
    apply Eq.trans _ compressed
    apply Finset.sum_congr rfl
    intro s hs
    simp only [zero_add,G,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]
    simp [v, M, tag, Nat.cast_sum]
  have arith : ∀ i : Fin 28, let m := i.val+12
      (upper m (width m))^(m-1) <
        (numDerangements m : ℤ)^(m-1) *
          (∏ d ∈ Finset.Ico 1 m,(canonical m d:ℤ)^(2*(m-d))) := by
    intro i
    fin_cases i <;> dsimp only [upper,types,cnt,v,G,weight,width,canonical] <;> decide +kernel
  let i : Fin 28 := ⟨n-12,by omega⟩
  have hc := arith i
  dsimp only at hc
  rw [show i.val+12=n by dsimp [i]; omega] at hc
  have mat : (∏ d ∈ Finset.Ico 1 n,(canonical n d:ℤ)^(2*(n-d))) =
      ∏ d ∈ Finset.Ico 1 n,(f d:ℤ)^(2*(n-d)) := by
    apply Finset.prod_congr rfl
    intro d hd
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp hd
    by_cases h : d=1
    · simp [h,canonical,first]
    by_cases h' : d=n-1
    · simp [h',canonical,last,show n-1≠1 by omega]
    simp [h,h',canonical,middle d (by omega) (by omega)]
  rw [mat] at hc
  have hw : 0 < width n := by unfold width; split_ifs <;> decide
  have nonneg (g : ℕ → ℕ) : 0 ≤ matrixPerm (toeplitzMatrix n g) := by
    unfold matrixPerm toeplitzMatrix
    exact Finset.sum_nonneg (fun σ _ => Finset.prod_nonneg fun i _ => Int.natCast_nonneg _)
  apply (pow_lt_pow_iff_left₀ (nonneg id) (nonneg f) (by omega : n-1≠0)).mp
  exact (pow_le_pow_left₀ (nonneg id) (is_upper n (width n) (by omega) hw) (n-1)).trans_lt
    (hc.trans_le (band_certificate_bound (by omega) f))

/-- For every nontrivial middle reversal, the natural distance ordering has
strictly smaller permanent. The first and last bands remain fixed. -/
theorem middle_reversal_strict {n : ℕ} (hn : 5 ≤ n) (f : ℕ → ℕ)
    (first : f 1 = 1) (last : f (n-1) = n-1)
    (middle : ∀ d, 1 < d → d < n-1 → f d = n-d) :
    a n < matrixPerm (toeplitzMatrix n f) := by
  by_cases h : (5 ≤ n ∧ n ≤ 11) ∨ 40 ≤ n
  · exact middle_reversal_proved_ranges h f first last middle
  · exact middle_reversal_moderate (by omega) (by omega) f first last middle

section ResidualCases

/-- Residual case with the unit weight on the adjacent diagonal. -/
def H1 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → f 1 = 1 →
  ¬ (f (n-1) = n-1 ∧ ∀ d, 1 < d → d < n-1 → f d = n-d) →
  (numDerangements n : ℤ)^(n-1) * (∏ d ∈ Finset.Ico 1 n, (f d : ℤ)^(2*(n-d))) < (a n)^(n-1) →
  a n ≤ matrixPerm (toeplitzMatrix n f)

/-- Residual unit-off-first case: every comparison with a different profile
must fail somewhere, and an increasing complementary pair must exist. -/
def H2 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → f 1 ≠ 1 →
  (let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
   ¬ ∃ (g : ℕ → ℕ) (e : Equiv.Perm (Fin n)),
      (g 0 = 0 ∧ Set.BijOn g (Set.Ico 1 n) (Set.Ico 1 n)) ∧
      (∀ i j, g (D i j) ≤ f (D (e i) (e j))) ∧
      ∃ i j, g (D i j) < f (D (e i) (e j))) →
  (∃ d, 0 < d ∧ 2*d < n ∧ f d < f (n-d)) →
  (numDerangements n : ℤ)^(n-1) * (∏ d ∈ Finset.Ico 1 n, (f d : ℤ)^(2*(n-d))) < (a n)^(n-1) →
  a n ≤ matrixPerm (toeplitzMatrix n f)

end ResidualCases

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
/-- General comparisons, two constructive labelings, the first-band obstruction,
and the descent to the remaining classes. All auxiliary definitions are local.
The weights in the comparison results need not be a permutation. -/
theorem relabeling_bounds :
    let distBand {n : ℕ} (i j : Fin n) : ℕ := Int.natAbs ((i.val : ℤ) - j.val)
    let legal (n : ℕ) (f : ℕ → ℕ) := f 0 = 0 ∧ Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)
    let Fits (n : ℕ) (g f : ℕ → ℕ) (e : Equiv.Perm (Fin n)) :=
      ∀ i j, g (distBand i j) ≤ f (distBand (e i) (e j))
    let undominated (n : ℕ) (f : ℕ → ℕ) := ¬ ∃ (g : ℕ → ℕ) (e : Equiv.Perm (Fin n)),
      legal n g ∧ Fits n g f e ∧ ∃ i j, g (distBand i j) < f (distBand (e i) (e j))
    let opposite (n : ℕ) (f : ℕ → ℕ) (d : ℕ) := if d = 0 then f 0 else f (n-d)
    let zig (n k : ℕ) : ℕ := if k % 2 = 0 then k / 2 else n - 1 - k / 2

    (∀ {n} {g f : ℕ → ℕ} {e}, Fits n g f e →
      matrixPerm (toeplitzMatrix n g) ≤ matrixPerm (toeplitzMatrix n f)) ∧
    (∀ {n} {g f : ℕ → ℕ} {e}, Fits n g f e → (∀ k, 0 < k → k < n → 0 < g k) →
      ∀ {u v : Fin n}, u ≠ v → g (distBand u v) < f (distBand (e u) (e v)) →
      matrixPerm (toeplitzMatrix n g) < matrixPerm (toeplitzMatrix n f)) ∧
    (∀ n f, (∀ d, 0 < d → 2*d < n → f (n-d) ≤ f d) →
      matrixPerm (toeplitzMatrix n (opposite n f)) ≤ matrixPerm (toeplitzMatrix n f)) ∧
    (∀ n w, Monotone w → matrixPerm (toeplitzMatrix n w) ≤
      matrixPerm (toeplitzMatrix n (opposite n w))) ∧
    (∀ n w, Monotone w → matrixPerm (toeplitzMatrix n w) ≤
      matrixPerm (toeplitzMatrix n (w ∘ zig n))) ∧
    (∀ n, legal n (zig n)) ∧
    (∀ {n}, 3 ≤ n → ∀ {w : ℕ → ℕ}, StrictMono w → matrixPerm (toeplitzMatrix n w) <
      matrixPerm (toeplitzMatrix n (w ∘ zig n))) ∧
    (∀ {n}, 3 ≤ n → ∀ {w : ℕ → ℕ}, StrictMono w → matrixPerm (toeplitzMatrix n w) <
      matrixPerm (toeplitzMatrix n (opposite n w))) ∧
    (∀ {n}, 1 < n → ∀ {f}, legal n f → f 1 = 1 → undominated n f) ∧
    (∀ {n}, 4 ≤ n → ∀ {f}, legal n f → undominated n f →
      ∃ d, 0 < d ∧ 2*d < n ∧ f d < f (n-d)) ∧
    (H1 → H2 → ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → legal n f → a n ≤ matrixPerm (toeplitzMatrix n f)) := by
  intro distBand legal Fits undominated opposite zig

  /- Distance on the linear ordering of the vertices, with both orientations identified. -/


  /- The ordinary sum of the matrix entries. It is a natural-number descent measure. -/
  let mass (n : ℕ) (f : ℕ → ℕ) : ℕ :=
    ∑ i : Fin n, ∑ j : Fin n, f (distBand i j)

  /- Put the smaller matrix's vertices in bijection with the larger matrix's vertices. -/

  have mass_reindex (n : ℕ) (f : ℕ → ℕ) (e : Equiv.Perm (Fin n)) :
      (∑ i : Fin n, ∑ j : Fin n, f (distBand (e i) (e j))) = mass n f := by
    apply Fintype.sum_equiv e
    intro i
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

  have mass_lt_of_fits {n : ℕ} {g f : ℕ → ℕ} {e : Equiv.Perm (Fin n)}
      (h : Fits n g f e) {u v : Fin n}
      (hstrict : g (distBand u v) < f (distBand (e u) (e v))) :
      mass n g < mass n f := by
    rw [← mass_reindex n f e]
    unfold mass
    apply Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => h i j)
    exact ⟨u, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => h u j) ⟨v, Finset.mem_univ _, hstrict⟩⟩

  /- The same vertex relabeling transports every permutation term. -/
  have permanent_le_of_fits {n : ℕ} {g f : ℕ → ℕ} {e : Equiv.Perm (Fin n)}
      (h : Fits n g f e) :
      matrixPerm (toeplitzMatrix n g) ≤ matrixPerm (toeplitzMatrix n f) := by
    classical
    unfold matrixPerm
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, toeplitzMatrix n f (e i) (e (σ i)) := by
        apply Finset.sum_le_sum
        intro σ _
        apply Finset.prod_le_prod
        · intro i _
          exact Int.natCast_nonneg _
        · intro i _
          exact Int.ofNat_le.mpr (h i (σ i))
      _ = _ := by
        apply Fintype.sum_equiv e.permCongr
        intro σ
        apply Fintype.prod_equiv e
        intro i
        simp

  /- An undominated arrangement has no pointwise improvement (up to vertex relabeling)
  with even one strict entry. The test uses only the input weights. -/

  have descent (n : ℕ)
      (at_minima : ∀ f, legal n f → undominated n f → a n ≤ matrixPerm (toeplitzMatrix n f))
      (f : ℕ → ℕ) (hf : legal n f) : a n ≤ matrixPerm (toeplitzMatrix n f) := by
    classical
    generalize hm : mass n f = m
    induction m using Nat.strong_induction_on generalizing f with
    | h m ih =>
      by_cases hu : undominated n f
      · exact at_minima f hf hu
      · unfold undominated at hu
        obtain ⟨g, e, hg, he, i, j, hs⟩ := not_not.mp hu
        have hm' := mass_lt_of_fits he hs
        exact (ih _ (hm ▸ hm') g hg rfl).trans (permanent_le_of_fits he)

  /- Reverse the off-diagonal weights. The diagonal keeps its original value. -/

  have opposite_legal {n : ℕ} {f : ℕ → ℕ} (hf : legal n f) :
      legal n (opposite n f) := by
    obtain ⟨hf0, hmap, hinj, hsurj⟩ := hf
    refine ⟨by simpa [opposite] using hf0, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨hl, hu⟩ := hd
      simp only [opposite, if_neg (show d ≠ 0 by omega)]
      exact hmap ⟨by omega, by omega⟩
    · intro a ha b hb he
      obtain ⟨ha1, han⟩ := ha
      obtain ⟨hb1, hbn⟩ := hb
      simp only [opposite, if_neg (show a ≠ 0 by omega), if_neg (show b ≠ 0 by omega)] at he
      have he' := hinj (show n-a ∈ Set.Ico 1 n from ⟨by omega, by omega⟩)
        (show n-b ∈ Set.Ico 1 n from ⟨by omega, by omega⟩) he
      omega
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hsurj hy
      obtain ⟨h1, h2⟩ := hx
      refine ⟨n-x, ⟨by omega, by omega⟩, ?_⟩
      simp only [opposite, if_neg (show n - x ≠ 0 by omega), show n-(n-x)=x by omega]

  /- Swap the two contiguous blocks of sizes floor(n/2) and ceil(n/2). -/
  let rotateIndex (n i : ℕ) := if i < n/2 then i + (n - n/2) else i - n/2
  let unrotateIndex (n i : ℕ) := if i < n-n/2 then i + n/2 else i - (n-n/2)

  let rotateHalf (n : ℕ) : Equiv.Perm (Fin n) := {
    toFun i := ⟨rotateIndex n i.val, by have hi := i.isLt; unfold rotateIndex; split <;> omega⟩
    invFun j := ⟨unrotateIndex n j.val, by have hj := j.isLt; unfold unrotateIndex; split <;> omega⟩
    left_inv i := by
      apply Fin.ext
      change unrotateIndex n (rotateIndex n i.val) = i.val
      have hi := i.isLt
      unfold unrotateIndex rotateIndex
      split_ifs <;> omega
    right_inv j := by
      apply Fin.ext
      change rotateIndex n (unrotateIndex n j.val) = j.val
      have hj := j.isLt
      unfold unrotateIndex rotateIndex
      split_ifs <;> omega }

  have rotate_dist (n : ℕ) (i j : Fin n) :
      let d := distBand i j
      let e := distBand (rotateHalf n i) (rotateHalf n j)
      e = n-d ∨ (e = d ∧ 2*d ≤ n) := by
    have hi := i.isLt
    have hj := j.isLt
    change Int.natAbs ((rotateIndex n i.val : ℤ) - rotateIndex n j.val) = _ ∨
      (Int.natAbs ((rotateIndex n i.val : ℤ) - rotateIndex n j.val) = _ ∧ _)
    unfold distBand rotateIndex
    split_ifs <;> omega

  /- Simultaneously placing the smaller member of *every* complementary pair on its
  shorter band costs no more than the reversed orientation. No bijectivity is needed. -/
  have opposite_fits (n : ℕ) (f : ℕ → ℕ)
      (horient : ∀ d, 0 < d → 2*d < n → f (n-d) ≤ f d) :
      Fits n (opposite n f) f (rotateHalf n) := by
    intro i j
    by_cases h0 : i = j
    · subst j
      simp [opposite, distBand]
    have hp : 0 < distBand i j := by
      have hij : i.val ≠ j.val := fun h => h0 (Fin.ext h)
      unfold distBand
      omega
    simp only [opposite, if_neg hp.ne']
    rcases rotate_dist n i j with h | ⟨h, hle⟩
    · exact le_of_eq (congrArg f h.symm)
    · rw [h]
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact horient _ hp hlt
      · rw [show n - distBand i j = distBand i j by omega]

  /- Interleave the left and right ends of the ordered vertices. -/

  let endsOrder (n : ℕ) : Equiv.Perm (Fin n) := {
    toFun i := ⟨zig n i.val, by have hi := i.isLt; unfold zig; split <;> omega⟩
    invFun j := ⟨if 2*j.val < n then 2*j.val else 2*(n-1-j.val)+1, by have hj := j.isLt; split <;> omega⟩
    left_inv i := by apply Fin.ext; have hi := i.isLt; simp only [zig]; split <;> split <;> omega
    right_inv j := by apply Fin.ext; have hj := j.isLt; simp only [zig]; split <;> split <;> omega }

  have interleaved_fits (n : ℕ) (w : ℕ → ℕ) (hw : Monotone w) :
      Fits n w (w ∘ zig n) (endsOrder n).symm := by
    intro u v
    let i := (endsOrder n).symm u
    let j := (endsOrder n).symm v
    have hu : u.val = zig n i.val := (congrArg Fin.val ((endsOrder n).apply_symm_apply u)).symm
    have hv : v.val = zig n j.val := (congrArg Fin.val ((endsOrder n).apply_symm_apply v)).symm
    apply hw
    change Int.natAbs ((u.val : ℤ) - v.val) ≤ zig n (Int.natAbs ((i.val : ℤ) - j.val))
    rw [hu, hv]
    have hi := i.isLt
    have hj := j.isLt
    simp only [zig]
    split <;> split <;> split <;> omega

  have interleaved_comparison (n : ℕ) (w : ℕ → ℕ) (hw : Monotone w) :
      matrixPerm (toeplitzMatrix n w) ≤ matrixPerm (toeplitzMatrix n (w ∘ zig n)) :=
    permanent_le_of_fits (interleaved_fits n w hw)

  have dist_lt {n : ℕ} (i j : Fin n) : distBand i j < n := by
    have hi := i.isLt
    have hj := j.isLt
    unfold distBand
    omega

  have opposite_twice {n d : ℕ} (hd : d < n) (f : ℕ → ℕ) :
      opposite n (opposite n f) d = f d := by
    by_cases hz : d = 0
    · simp [hz, opposite]
    · simp [opposite, hz, show n - d ≠ 0 by omega, show n-(n-d)=d by omega]

  /- All nondecreasing band profiles compare with their reverse, in every dimension. -/
  have sorted_le_reversed (n : ℕ) (w : ℕ → ℕ) (hw : Monotone w) :
      matrixPerm (toeplitzMatrix n w) ≤ matrixPerm (toeplitzMatrix n (opposite n w)) := by
    apply permanent_le_of_fits (e := rotateHalf n)
    intro i j
    rw [← opposite_twice (dist_lt i j) w]
    apply opposite_fits n (opposite n w) _ i j
    intro d hd hshort
    simp only [opposite, if_neg (show n-d ≠ 0 by omega), if_neg hd.ne',
      show n-(n-d)=d by omega]
    exact hw (by omega)

  /- A single strict edge is enough for a strict permanent gap when every off-diagonal
  entry of the smaller matrix is positive. A cyclic translation gives a nonvanishing
  permutation term containing the designated edge. -/
  have permanent_lt_of_fits {n : ℕ} {g f : ℕ → ℕ} {e : Equiv.Perm (Fin n)}
      (h : Fits n g f e) (hpos : ∀ k, 0 < k → k < n → 0 < g k)
      {u v : Fin n} (hne : u ≠ v) (hlt : g (distBand u v) < f (distBand (e u) (e v))) :
      matrixPerm (toeplitzMatrix n g) < matrixPerm (toeplitzMatrix n f) := by
    classical
    have : NeZero n := ⟨by have := u.isLt; omega⟩
    let τ : Equiv.Perm (Fin n) := Equiv.addRight (v-u)
    have huv : τ u = v := by change u+(v-u)=v; abel
    have hmov (i : Fin n) : i ≠ τ i := by
      intro he
      change i = i + (v-u) at he
      have hz : v-u = 0 := by simpa using he.symm
      exact hne (sub_eq_zero.mp hz).symm
    unfold matrixPerm
    calc
      _ < ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, toeplitzMatrix n f (e i) (e (σ i)) := by
        apply Finset.sum_lt_sum
        · intro σ _
          exact Finset.prod_le_prod (fun i _ => Int.natCast_nonneg _)
            (fun i _ => Int.ofNat_le.mpr (h i (σ i)))
        · refine ⟨τ, Finset.mem_univ _, Finset.prod_lt_prod ?_ ?_ ?_⟩
          · intro i _
            apply Int.ofNat_lt.mpr
            apply hpos _ _ (dist_lt i (τ i))
            have hh : i.val ≠ (τ i).val := fun h => hmov i (Fin.ext h)
            unfold distBand
            omega
          · intro i _
            exact Int.ofNat_le.mpr (h i (τ i))
          · refine ⟨u, Finset.mem_univ _, ?_⟩
            rw [huv]
            exact Int.ofNat_lt.mpr hlt
      _ = _ := by
        apply Fintype.sum_equiv e.permCongr
        intro σ
        apply Fintype.prod_equiv e
        intro i
        simp

  have first_edge_rotated {n : ℕ} (hn : 4 ≤ n) :
      let u : Fin n := ⟨0, by omega⟩
      let v : Fin n := ⟨1, by omega⟩
      distBand u v = 1 ∧ distBand (rotateHalf n u) (rotateHalf n v) = 1 := by
    change Int.natAbs ((0 : ℤ) - 1) = 1 ∧
      Int.natAbs ((rotateIndex n 0 : ℤ) - rotateIndex n 1) = 1
    unfold rotateIndex
    split_ifs <;> omega

  /- A minimal profile must have a short band strictly lighter than its
  complement. In particular whole reversed profiles cannot be obstructions. -/
  have ascent_of_undominated {n : ℕ} (hn : 4 ≤ n) {f : ℕ → ℕ}
      (hf : legal n f) (hmin : undominated n f) :
      ∃ d, 0 < d ∧ 2*d < n ∧ f d < f (n-d) := by
    by_contra! hno
    let u : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, by omega⟩
    have he := first_edge_rotated hn
    change distBand u v = 1 ∧ distBand (rotateHalf n u) (rotateHalf n v) = 1 at he
    have hne : f (n-1) ≠ f 1 := by
      intro hh
      have := hf.2.injOn (show n-1 ∈ Set.Ico 1 n from ⟨by omega, by omega⟩)
          (show 1 ∈ Set.Ico 1 n from ⟨by omega, by omega⟩) hh
      omega
    apply hmin
    refine ⟨opposite n f, rotateHalf n, opposite_legal hf, opposite_fits n f hno, u, v, ?_⟩
    rw [he.1, he.2]
    simpa [opposite] using lt_of_le_of_ne (hno 1 (by omega) (by omega)) hne

  have mod_eq_of_gap {a b k : ℕ} (hh : Int.natAbs ((a : ℤ) - b) = k) :
      a % k = b % k := by
    rcases le_total a b with h | h
    · rw [show b = a+k by omega, Nat.add_mod_right]
    · rw [show a = b+k by omega, Nat.add_mod_right]

  /- A Hamilton path all of whose edges have one fixed integral length must use
  unit steps. Its vertices stay in a single residue class modulo the step length. -/
  have unit_width {n k : ℕ} (hn : 1 < n) (hk : 0 < k) (p : Equiv.Perm (Fin n))
      (h : ∀ (a : ℕ) (ha : a+1 < n),
        distBand (p ⟨a, by omega⟩) (p ⟨a+1, ha⟩) = k) : k = 1 := by
    let z : Fin n := ⟨0, by omega⟩
    have walk (i : ℕ) (hi : i < n) : (p ⟨i, hi⟩).val % k = (p z).val % k := by
      induction i with
      | zero => rfl
      | succ i ih => exact (mod_eq_of_gap (h i hi)).symm.trans (ih (by omega))
    let o : Fin n := ⟨1, hn⟩
    have heq := (walk (p.symm z).val (p.symm z).isLt).trans
      (walk (p.symm o).val (p.symm o).isLt).symm
    change (p (p.symm z)).val % k = (p (p.symm o)).val % k at heq
    simp only [Equiv.apply_symm_apply, z, o, Nat.zero_mod] at heq
    by_contra hne
    rw [Nat.mod_eq_of_lt (show 1 < k by omega)] at heq
    omega

  have line_isometry {n : ℕ} (p : Equiv.Perm (Fin n))
      (h : ∀ (a : ℕ) (ha : a+1 < n),
        distBand (p ⟨a, by omega⟩) (p ⟨a+1, ha⟩) = 1) :
      ∀ i j, distBand (p i) (p j) = distBand i j := by
    have walk (a b : ℕ) (hab : a ≤ b) (hb : b < n) :
        distBand (p ⟨a, by omega⟩) (p ⟨b, hb⟩) ≤ b-a := by
      induction b with
      | zero =>
        obtain rfl : a=0 := by omega
        simp [distBand]
      | succ b ih =>
        by_cases he : a=b+1
        · subst a; simp [distBand]
        · have h1 := ih (by omega) (by omega)
          have h2 := h b hb
          unfold distBand at *
          omega
    have nonexp (i j : Fin n) : distBand (p i) (p j) ≤ distBand i j := by
      rcases le_total i.val j.val with hij | hij
      · have hm := walk i.val j.val hij j.isLt
        change distBand (p i) (p j) ≤ j.val-i.val at hm
        unfold distBand at *
        omega
      · have hm := walk j.val i.val hij i.isLt
        change distBand (p j) (p i) ≤ i.val-j.val at hm
        unfold distBand at *
        omega
    have hfits : Fits n id id p.symm := by
      intro i j
      simpa only [Equiv.apply_symm_apply, id_eq] using nonexp (p.symm i) (p.symm j)
    intro i j
    apply le_antisymm (nonexp i j)
    by_contra! hs
    have hs' : id (distBand (p i) (p j)) < id (distBand (p.symm (p i)) (p.symm (p j))) := by
      simpa only [Equiv.symm_apply_apply, id_eq] using hs
    exact lt_irrefl _ (mass_lt_of_fits hfits hs')

  have bandSum {n : ℕ} {f : ℕ → ℕ} (hf : legal n f) :
      (∑ k ∈ Finset.Ico 1 n, f k) = ∑ k ∈ Finset.Ico 1 n, k := by
    apply Finset.sum_bij (fun k _ => f k)
    · intro a ha; exact Finset.mem_Ico.mpr (hf.2.mapsTo (Finset.mem_Ico.mp ha))
    · intro a ha b hb; exact hf.2.injOn (Finset.mem_Ico.mp ha) (Finset.mem_Ico.mp hb)
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := hf.2.surjOn (Finset.mem_Ico.mp hb)
      exact ⟨a, Finset.mem_Ico.mpr ha, rfl⟩
    · intro _ _; rfl

  /- The relabeling test has an exact limitation: every profile already assigning
  one to the first band is undominated, including the unsorted ones. -/
  have first_unit_undominated {n : ℕ} (hn : 1 < n) {f : ℕ → ℕ}
      (hf : legal n f) (hf1 : f 1 = 1) : undominated n f := by
    rintro ⟨g, e, hg, he, u, v, hstrict⟩
    obtain ⟨k, hk, hgk⟩ := hg.2.surjOn (show 1 ∈ Set.Ico 1 n from ⟨le_rfl, hn⟩)
    have hadj (a : ℕ) (ha : a+1<n) :
        distBand (e.symm ⟨a, by omega⟩) (e.symm ⟨a+1, ha⟩) = k := by
      let x : Fin n := ⟨a, by omega⟩
      let y : Fin n := ⟨a+1, ha⟩
      have hx : distBand x y = 1 := by change Int.natAbs ((a : ℤ) - ((a+1 : ℕ) : ℤ)) = 1; omega
      have hxy : x ≠ y := by intro hab; have := congrArg Fin.val hab; simp [x,y] at this
      have hne : (e.symm x).val ≠ (e.symm y).val :=
        fun hh => hxy (e.symm.injective (Fin.ext hh))
      have hmem : distBand (e.symm x) (e.symm y) ∈ Set.Ico 1 n :=
        ⟨by unfold distBand; omega, dist_lt _ _⟩
      have hl := (hg.2.mapsTo hmem).1
      have hu := he (e.symm x) (e.symm y)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx, hf1] at hu
      exact hg.2.injOn hmem hk ((le_antisymm hu hl).trans hgk.symm)
    have hk1 := unit_width hn hk.1 e.symm hadj
    subst k
    have hiso (i j : Fin n) : distBand i j = distBand (e i) (e j) := by
      simpa only [Equiv.symm_apply_apply] using line_isometry e.symm hadj (e i) (e j)
    have hpoint (d : ℕ) (hd : d ∈ Finset.Ico 1 n) : g d ≤ f d := by
      let x : Fin n := ⟨0, by omega⟩
      let y : Fin n := ⟨d, (Finset.mem_Ico.mp hd).2⟩
      have hxy : distBand x y = d := by change Int.natAbs ((0 : ℤ) - (d : ℤ)) = d; omega
      simpa only [← hiso x y, hxy] using he x y
    rw [← hiso u v] at hstrict
    have hpos : 0 < distBand u v := by
      by_contra! hh
      rw [show distBand u v = 0 by omega, hf.1, hg.1] at hstrict
      omega
    have hlt := Finset.sum_lt_sum hpoint
      ⟨distBand u v, Finset.mem_Ico.mpr ⟨hpos, dist_lt u v⟩, hstrict⟩
    rw [bandSum hg, bandSum hf] at hlt
    exact lt_irrefl _ hlt

  have zig_legal (n : ℕ) : legal n (zig n) := by
    refine ⟨by simp [zig], ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨hd1, hdn⟩ := hd
      unfold zig
      split <;> constructor <;> omega
    · intro a ha b hb hab
      obtain ⟨ha1, han⟩ := ha
      obtain ⟨hb1, hbn⟩ := hb
      unfold zig at hab
      split at hab <;> split at hab <;> omega
    · intro y hy
      obtain ⟨hy1, hyn⟩ := hy
      by_cases ht : 2*y < n
      · exact ⟨2*y, ⟨by omega, by omega⟩, by simp [zig]⟩
      · refine ⟨2*(n-1-y)+1, ⟨by omega, by omega⟩, ?_⟩
        unfold zig
        split <;> omega

  have strict_interleaved {n : ℕ} (hn : 3 ≤ n) {w : ℕ → ℕ} (hw : StrictMono w) :
      matrixPerm (toeplitzMatrix n w) < matrixPerm (toeplitzMatrix n (w ∘ zig n)) := by
    let i : Fin n := ⟨1, by omega⟩
    let j : Fin n := ⟨2, by omega⟩
    have hne : i ≠ j := fun h => by have ht := congrArg Fin.val h; simp [i,j] at ht
    refine permanent_lt_of_fits (interleaved_fits n w hw.monotone)
      (fun k hk _ => (Nat.zero_le (w 0)).trans_lt (hw hk))
      (u := endsOrder n i) (v := endsOrder n j) (fun h => hne ((endsOrder n).injective h)) ?_
    simp only [Equiv.symm_apply_apply, Function.comp_apply]
    apply hw
    dsimp only [distBand, endsOrder, Equiv.coe_fn_mk, i, j]
    norm_num [zig]
    omega

  have strict_reversal {n : ℕ} (hn : 3 ≤ n) {w : ℕ → ℕ} (hw : StrictMono w) :
      matrixPerm (toeplitzMatrix n w) < matrixPerm (toeplitzMatrix n (opposite n w)) := by
    have hfits : Fits n w (opposite n w) (rotateHalf n) := by
      intro i j
      rw [← opposite_twice (dist_lt i j) w]
      apply opposite_fits n (opposite n w) _ i j
      intro d hd hshort
      simp only [opposite, if_neg (show n-d ≠ 0 by omega), if_neg hd.ne',
        show n-(n-d)=d by omega]
      exact hw.monotone (by omega)
    let u : Fin n := ⟨n/2, by omega⟩
    let v : Fin n := ⟨n/2+1, by omega⟩
    have huv : u ≠ v := by intro h; have q := congrArg Fin.val h; simp [u,v] at q
    have h1 : distBand u v = 1 := by
      change Int.natAbs (((n/2 : ℕ) : ℤ) - ((n/2+1 : ℕ) : ℤ)) = 1
      omega
    have h2 : distBand (rotateHalf n u) (rotateHalf n v) = 1 := by
      change Int.natAbs ((rotateIndex n (n/2) : ℤ) - rotateIndex n (n/2+1)) = 1
      unfold rotateIndex
      split_ifs <;> omega
    apply permanent_lt_of_fits hfits (fun k hk _ => (Nat.zero_le (w 0)).trans_lt (hw hk)) huv
    simp only [h1,h2,opposite,if_neg (by decide : 1 ≠ 0)]
    exact hw (by omega)

  refine ⟨@permanent_le_of_fits, @permanent_lt_of_fits, ?_, sorted_le_reversed,
    interleaved_comparison, zig_legal, @strict_interleaved, @strict_reversal, @first_unit_undominated,
    @ascent_of_undominated, ?_⟩
  · exact fun n f h => permanent_le_of_fits (opposite_fits n f h)
  · intro h₁ h₂ n f hn hf
    apply descent n _ f hf
    intro g hg hmin
    by_cases hshort : (numDerangements n : ℤ)^(n-1) *
        (∏ d ∈ Finset.Ico 1 n, (g d : ℤ)^(2*(n-d))) < (a n)^(n-1)
    · by_cases hfirst : g 1 = 1
      · by_cases rev : g (n-1) = n-1 ∧ ∀ d, 1 < d → d < n-1 → g d = n-d
        · exact (middle_reversal_strict (by omega) g hfirst rev.1 rev.2).le
        · exact h₁ n g hn hg.1 hg.2 hfirst rev hshort
      · exact h₂ n g hn hg.1 hg.2 hfirst hmin (ascent_of_undominated (by omega) hg hmin) hshort
    · have nonneg (w : ℕ → ℕ) : 0 ≤ matrixPerm (toeplitzMatrix n w) := by
        unfold matrixPerm toeplitzMatrix
        exact Finset.sum_nonneg (fun σ _ => Finset.prod_nonneg fun i _ => Int.natCast_nonneg _)
      exact (pow_le_pow_iff_left₀ (nonneg id) (nonneg g) (by omega : n-1 ≠ 0)).mp
        ((le_of_not_gt hshort).trans (band_certificate_bound (by omega : 2 ≤ n) g))


/-- Reversing a strictly increasing off-diagonal profile strictly increases the
permanent in every order at least three. The diagonal is kept. -/
theorem increasing_vs_reverse {n : ℕ} (hn : 3 ≤ n) {w : ℕ → ℕ} (hw : StrictMono w) :
    matrixPerm (toeplitzMatrix n w) <
      matrixPerm (toeplitzMatrix n (fun d => if d = 0 then w 0 else w (n-d))) := by
  obtain ⟨_, _, _, _, _, _, _, h, _, _, _⟩ := relabeling_bounds
  exact h hn hw

/-- On positive bands the second profile interleaves the largest unused
weight, then the smallest unused weight, until all have been used. -/
theorem increasing_vs_interleaved {n : ℕ} (hn : 3 ≤ n) {w : ℕ → ℕ} (hw : StrictMono w) :
    matrixPerm (toeplitzMatrix n w) <
      matrixPerm (toeplitzMatrix n (fun d =>
        w (if d % 2 = 0 then d/2 else n-1-d/2))) := by
  obtain ⟨_, _, _, _, _, _, h, _, _, _, _⟩ := relabeling_bounds
  exact h hn hw

/-- In order 2m, moving a free heavy weight from band m-1 to band m
eventually *increases* the permanent. For an actual swap the two base weights
at those bands are taken equal. This does not violate the catalogue conjecture:
its alphabet fixes the largest permitted weight at 2m-1. -/
theorem large_weight_reverses {m M T : ℕ} (hm : 3 ≤ m) (hMT : M ≤ T)
    (hheavy : (2*m).factorial * M^2 < T^2) (w : ℕ → ℕ)
    (hw : ∀ k, k < 2*m → w k ≤ M) :
    matrixPerm (toeplitzMatrix (2*m) (fun k => if k = m-1 then T else w k)) <
    matrixPerm (toeplitzMatrix (2*m) (fun k => if k = m then T else w k)) := by
  classical
  let D (i j : Fin (2*m)) := Int.natAbs ((i.val : ℤ) - j.val)
  let P (d : ℕ) := ∑ σ : Equiv.Perm (Fin (2*m)), ∏ i : Fin (2*m),
    if D i (σ i) = d then T else w (D i (σ i))
  have htranslate (d : ℕ) :
      matrixPerm (toeplitzMatrix (2*m) (fun k => if k = d then T else w k)) = (P d : ℤ) := by
    unfold matrixPerm P toeplitzMatrix D
    push_cast
    rfl
  rw [htranslate, htranslate]
  apply Int.ofNat_lt.mpr
  let lo : Fin (2*m) := ⟨0, by omega⟩
  let lo' : Fin (2*m) := ⟨2*m-2, by omega⟩
  let hi : Fin (2*m) := ⟨1, by omega⟩
  let hi' : Fin (2*m) := ⟨2*m-1, by omega⟩
  have missing (σ : Equiv.Perm (Fin (2*m))) :
      ∃ a b : Fin (2*m), a ≠ b ∧ D a (σ a) ≠ m-1 ∧ D b (σ b) ≠ m-1 := by
    have left : D lo (σ lo) ≠ m-1 ∨ D lo' (σ lo') ≠ m-1 := by
      by_contra! h
      obtain ⟨h₁,h₂⟩ := h
      have ha := (σ lo).isLt
      have hb := (σ lo').isLt
      change Int.natAbs ((0 : ℤ) - (σ lo).val) = m-1 at h₁
      change Int.natAbs (((2*m-2 : ℕ) : ℤ) - (σ lo').val) = m-1 at h₂
      have hh : (σ lo).val = (σ lo').val := by omega
      have z := congrArg Fin.val (σ.injective (Fin.ext hh))
      change 0 = 2*m-2 at z
      omega
    have right : D hi (σ hi) ≠ m-1 ∨ D hi' (σ hi') ≠ m-1 := by
      by_contra! h
      obtain ⟨h₁,h₂⟩ := h
      have ha := (σ hi).isLt
      have hb := (σ hi').isLt
      change Int.natAbs ((1 : ℤ) - (σ hi).val) = m-1 at h₁
      change Int.natAbs (((2*m-1 : ℕ) : ℤ) - (σ hi').val) = m-1 at h₂
      have hh : (σ hi).val = (σ hi').val := by omega
      have z := congrArg Fin.val (σ.injective (Fin.ext hh))
      change 1 = 2*m-1 at z
      omega
    rcases left with hl | hl <;> rcases right with hr | hr
    · exact ⟨lo,hi,by intro h; have := congrArg Fin.val h; simp [lo,hi] at this,hl,hr⟩
    · exact ⟨lo,hi',by intro h; have h' := congrArg Fin.val h; change 0 = 2*m-1 at h'; omega,hl,hr⟩
    · exact ⟨lo',hi,by intro h; have h' := congrArg Fin.val h; change 2*m-2 = 1 at h'; omega,hl,hr⟩
    · exact ⟨lo',hi',by intro h; have h' := congrArg Fin.val h; change 2*m-2 = 2*m-1 at h'; omega,hl,hr⟩
  have bound (σ : Equiv.Perm (Fin (2*m))) :
      (∏ i : Fin (2*m), if D i (σ i) = m-1 then T else w (D i (σ i))) ≤
          M^2 * T^(2*m-2) := by
    obtain ⟨a,b,hab,h₁,h₂⟩ := missing σ
    let W (i : Fin (2*m)) := if D i (σ i) = m-1 then T else w (D i (σ i))
    have small (i : Fin (2*m)) : w (D i (σ i)) ≤ M := by
      apply hw
      have ha := i.isLt
      have hb := (σ i).isLt
      unfold D
      omega
    have all_le (i : Fin (2*m)) : W i ≤ T := by
      unfold W
      split
      · exact le_rfl
      · exact (small i).trans hMT
    let S := (univ : Finset (Fin (2*m))).erase a
    have hb : b ∈ S := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    have hcard : (S.erase b).card = 2*m-2 := by
      rw [Finset.card_erase_of_mem hb]
      simp [S,Finset.card_erase_of_mem]
      omega
    have rest : (∏ i ∈ S.erase b, W i) ≤ T^(2*m-2) := by
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod' (fun i _ => all_le i)
    change (∏ i, W i) ≤ _
    rw [← Finset.mul_prod_erase univ W (Finset.mem_univ a)]
    change W a * (∏ i ∈ S, W i) ≤ _
    rw [← Finset.mul_prod_erase S W hb, ← Nat.mul_assoc, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by simpa [W,h₁] using small a)
        (by simpa [W,h₂] using small b)) rest
  have Hnear : P (m-1) ≤ (2*m).factorial * M^2 * T^(2*m-2) := by
    calc P (m-1) ≤ ∑ _σ : Equiv.Perm (Fin (2*m)), (M^2 * T^(2*m-2)) :=
          Finset.sum_le_sum (fun σ _ => bound σ)
         _ = _ := by simp [Fintype.card_perm, Nat.mul_assoc]
  let shift (i : Fin (2*m)) : Fin (2*m) :=
    ⟨if i.val < m then i.val + m else i.val - m, by have hi := i.isLt; split <;> omega⟩
  let τ : Equiv.Perm (Fin (2*m)) :=
    { toFun := shift, invFun := shift
      left_inv := fun i => by apply Fin.ext; simp only [shift]; split_ifs <;> omega
      right_inv := fun i => by apply Fin.ext; simp only [shift]; split_ifs <;> omega }
  have hτ (i : Fin (2*m)) : D i (τ i) = m := by
    have hi := i.isLt
    change Int.natAbs ((i.val : ℤ) - ((if i.val < m then i.val+m else i.val-m : ℕ) : ℤ)) = m
    split_ifs <;> omega
  have Hfar : T^(2*m) ≤ P m := by
    have hsingle := Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin (2*m)) =>
      ∏ i : Fin (2*m), if D i (σ i) = m then T else w (D i (σ i)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ)
    simpa only [hτ,if_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hsingle
  have hT : 0 < T := by by_contra! ht; have := Nat.eq_zero_of_le_zero ht; simp [this] at hheavy
  have hsplit : T^(2*m) = T^2 * T^(2*m-2) := by
    rw [← pow_add, show 2+(2*m-2)=2*m by omega]
  exact Hnear.trans_lt ((Nat.mul_lt_mul_of_pos_right hheavy (pow_pos hT _)).trans_le
      (hsplit ▸ Hfar))


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085807.main := by
  intro h₁ h₂
  refine ⟨prime_congruence, ?_⟩
  intro n f hf0 hfbij
  by_cases hn : n ≤ 6
  · exact minimum_small n hn f hf0 hfbij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, remaining⟩ := relabeling_bounds
    exact remaining h₁ h₂ n f (by omega) ⟨hf0, hfbij⟩

end OMA.R_oeis_a085807_R2
