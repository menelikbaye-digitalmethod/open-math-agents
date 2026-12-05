import OMAStatements.S_oeis_a294064

/-!
Even truncation in Brun's combinatorial sieve bounds the number of survivors in each
dyadic interval. The substitution `n = 6 * k + 9` gives the four forbidden residues
`0, 5, 13, 18` modulo each prime above 18. An Euler product comparison then gives
a summable bound for the reciprocal mass of the dyadic intervals.

For the sieve method, see Kiran Kedlaya's notes on Brun's combinatorial sieve,
https://kskedlaya.org/ant/chap-brun.html .
-/

namespace Proof_S_oeis_a294064

open Finset
open OMA.S_oeis_a294064 (IsTerm)

private noncomputable def elementary (s : Finset ℕ) (x : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card = r then ∏ a ∈ t, x a else 0

private noncomputable def truncated (s : Finset ℕ) (x : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card ≤ r then (-1 : ℝ) ^ t.card * ∏ a ∈ t, x a else 0

private theorem elementary_zero (s : Finset ℕ) (x : ℕ → ℝ) :
    elementary s x 0 = 1 := by
  simp [elementary, Finset.card_eq_zero, Finset.sum_ite_eq']

private theorem truncated_zero (s : Finset ℕ) (x : ℕ → ℝ) :
    truncated s x 0 = 1 := by
  simp [truncated, Finset.card_eq_zero, Finset.sum_ite_eq']

private theorem elementary_insert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s)
    (x : ℕ → ℝ) (r : ℕ) :
    elementary (insert a s) x (r + 1) = elementary s x (r + 1) + x a * elementary s x r := by
  unfold elementary
  rw [sum_powerset_insert ha, mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hat : a ∉ t := fun H => ha (mem_powerset.mp ht H)
  simp [card_insert_of_notMem hat, prod_insert hat, mul_ite]

private theorem truncated_insert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s)
    (x : ℕ → ℝ) (r : ℕ) :
    truncated (insert a s) x (r + 1) = truncated s x (r + 1) - x a * truncated s x r := by
  unfold truncated
  rw [sum_powerset_insert ha, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hat : a ∉ t := fun H => ha (mem_powerset.mp ht H)
  simp only [card_insert_of_notMem hat, prod_insert hat, Nat.add_le_add_iff_right]
  split_ifs <;> ring

private noncomputable def brunError (s : Finset ℕ) (x : ℕ → ℝ) (r : ℕ) : ℝ :=
  (-1) ^ r * (truncated s x r - ∏ a ∈ s, (1 - x a))

/-- The signed error of truncation is between zero and the next elementary sum. -/
private theorem brun_error (s : Finset ℕ) (x : ℕ → ℝ) (r : ℕ)
    (hx : ∀ a ∈ s, x a ∈ Set.Icc 0 1) :
    0 ≤ brunError s x r ∧ brunError s x r ≤ elementary s x (r + 1) := by
  induction s using Finset.induction_on generalizing r with
  | empty => simp [brunError, truncated, elementary]
  | @insert a s ha ih =>
    have hxa := hx a (mem_insert_self _ _)
    have hxs : ∀ b ∈ s, x b ∈ Set.Icc 0 1 := fun b hb => hx b (mem_insert_of_mem hb)
    cases r with
    | zero =>
      have he : brunError (insert a s) x 0 =
          brunError s x 0 + x a * (∏ b ∈ s, (1 - x b)) := by
        simp only [brunError, truncated_zero, pow_zero, one_mul, prod_insert ha]
        ring
      have hp0 : 0 ≤ ∏ b ∈ s, (1 - x b) :=
        prod_nonneg fun b hb => sub_nonneg.mpr (hxs b hb).2
      have hp1 : ∏ b ∈ s, (1 - x b) ≤ 1 :=
        prod_le_one (fun b hb => sub_nonneg.mpr (hxs b hb).2)
          (fun b hb => sub_le_self _ (hxs b hb).1)
      have h := ih 0 hxs
      rw [he, elementary_insert ha, elementary_zero]
      exact ⟨add_nonneg h.1 (mul_nonneg hxa.1 hp0), add_le_add h.2 (mul_le_mul_of_nonneg_left hp1 hxa.1)⟩
    | succ r =>
      have he : brunError (insert a s) x (r + 1) =
          brunError s x (r + 1) + x a * brunError s x r := by
        simp only [brunError, truncated_insert ha, prod_insert ha, pow_succ (-1 : ℝ) r]
        ring
      have h := ih (r + 1) hxs
      have h' := ih r hxs
      rw [he, elementary_insert ha]
      exact ⟨add_nonneg h.1 (mul_nonneg hxa.1 h'.1), add_le_add h.2
        (mul_le_mul_of_nonneg_left h'.2 hxa.1)⟩

private theorem brun_bounds (s : Finset ℕ) (x : ℕ → ℝ) (r : ℕ) (hr : Even r)
    (hx : ∀ a ∈ s, x a ∈ Set.Icc 0 1) :
    (∏ a ∈ s, (1 - x a)) ≤ truncated s x r ∧
      truncated s x r ≤ (∏ a ∈ s, (1 - x a)) + elementary s x (r + 1) := by
  have h := brun_error s x r hx
  unfold brunError at h
  rw [hr.neg_one_pow, one_mul] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem elementary_bound (s : Finset ℕ) (x : ℕ → ℝ) (k : ℕ)
    (hx : ∀ a ∈ s, 0 ≤ x a) :
    elementary s x k ≤ (1 / 2 : ℝ) ^ k * Real.exp (2 * ∑ a ∈ s, x a) := by
  unfold elementary
  calc
    _ ≤ ∑ t ∈ s.powerset, (1 / 2 : ℝ) ^ k * ∏ a ∈ t, (2 * x a) := by
      apply sum_le_sum
      intro t ht
      split_ifs with h
      · rw [prod_mul_distrib, prod_const, h, ← mul_assoc, ← mul_pow]
        norm_num
      · exact mul_nonneg (by positivity) (prod_nonneg fun a ha =>
          mul_nonneg (by norm_num) (hx a (mem_powerset.mp ht ha)))
    _ = (1 / 2 : ℝ) ^ k * ∏ a ∈ s, (1 + 2 * x a) := by rw [← mul_sum, prod_one_add]
    _ ≤ _ := by
      rw [mul_sum, Real.exp_sum]
      gcongr
      · exact fun a ha => by linarith [hx a ha]
      · exact add_comm (2 * x _) 1 ▸ Real.add_one_le_exp _


/-- The product of the four linear factors after rescaling and translating. -/
private def sievePolynomial {R : Type*} [Ring R] (x : R) : R :=
  x * (x - 5) * (x - 13) * (x - 18)

private theorem map_sievePolynomial {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    f (sievePolynomial x) = sievePolynomial (f x) := by simp [sievePolynomial, map_ofNat]

private def bad (d n : ℕ) : Prop := sievePolynomial (n : ZMod d) = 0

private instance (d n : ℕ) : Decidable (bad d n) := by
  unfold bad
  infer_instance

private noncomputable def roots (d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter (fun x => sievePolynomial x = 0)

private theorem mem_roots {d : ℕ} [NeZero d] (x : ZMod d) :
    x ∈ roots d ↔ sievePolynomial x = 0 := by simp [roots]

private theorem roots_prime {p : ℕ} (hp : p.Prime) (hp' : 18 < p) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (roots p).card = 4 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let s : Finset ℕ := {0, 5, 13, 18}
  have hs : ∀ a ∈ s, a < p := by
    intro a ha
    simp [s] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> omega
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod p)) ↑s := by
    intro a ha b hb h
    have e := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hs a ha), Nat.mod_eq_of_lt (hs b hb)] using e
  have he : roots p = s.image (fun n : ℕ => (n : ZMod p)) := by
    ext x
    simp [mem_roots, sievePolynomial, mul_eq_zero, sub_eq_zero, s, or_assoc]
  change (roots p).card = 4
  rw [he, card_image_of_injOn hinj]
  decide

private theorem roots_mul {p d : ℕ} [NeZero p] [NeZero d] [NeZero (p * d)]
    (h : p.Coprime d) : (roots (p * d)).card = (roots p).card * (roots d).card := by
  let e := ZMod.chineseRemainder h
  rw [← card_product]
  have H (x : ZMod (p * d)) : e x ∈ roots p ×ˢ roots d ↔ x ∈ roots (p * d) := by
    rw [mem_product, mem_roots, mem_roots, mem_roots]
    change ((sievePolynomial (e x)).1 = (0 : ZMod p × ZMod d).1 ∧
      (sievePolynomial (e x)).2 = (0 : ZMod p × ZMod d).2) ↔ _
    rw [← Prod.ext_iff]
    change sievePolynomial (e.toRingHom x) = 0 ↔ _
    rw [← map_sievePolynomial e.toRingHom, map_eq_zero_iff e.toRingHom e.injective]
  exact card_bij' (fun x _ => e x) (fun y _ => e.symm y)
    (fun x hx => (H x).2 hx) (fun y hy => (H (e.symm y)).1 (by simpa using hy))
    (fun x _ => e.symm_apply_apply x) (fun y _ => e.apply_symm_apply y)

private def modulus (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private theorem modulus_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    0 < modulus s := prod_pos fun p hp => (hs p hp).pos

private theorem modulus_coprime {p : ℕ} {s : Finset ℕ}
    (hp : p.Prime) (hps : p ∉ s) (hs : ∀ p ∈ s, p.Prime) : p.Coprime (modulus s) := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have hm := Nat.mem_primeFactors.mpr ⟨hp, h, (modulus_pos hs).ne'⟩
  rw [modulus, Nat.primeFactors_prod hs] at hm
  exact hps hm

private theorem roots_card_congr {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) :
    (roots m).card = (roots n).card := by
  subst n
  rfl

private theorem roots_modulus (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 18 < p) :
    have : NeZero (modulus s) := ⟨(modulus_pos fun p hp => (hs p hp).1).ne'⟩
    (roots (modulus s)).card = 4 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
      change (roots 1).card = 1
      have h (x : ZMod 1) : sievePolynomial x = 0 := Subsingleton.elim _ _
      simp [roots, h]
  | @insert p s hps ih =>
      have hp := hs p (mem_insert_self _ _)
      have hs' : ∀ q ∈ s, q.Prime ∧ 18 < q := fun q hq => hs q (mem_insert_of_mem hq)
      let : NeZero p := ⟨hp.1.ne_zero⟩
      let : NeZero (modulus s) := ⟨(modulus_pos fun q hq => (hs' q hq).1).ne'⟩
      have he : modulus (insert p s) = p * modulus s := prod_insert hps
      let : NeZero (modulus (insert p s)) := ⟨(modulus_pos fun q hq => (hs q hq).1).ne'⟩
      change (roots (modulus (insert p s))).card = _
      rw [roots_card_congr he, roots_mul (modulus_coprime hp.1 hps (fun q hq => (hs' q hq).1)),
        roots_prime hp.1 hp.2, ih hs', card_insert_of_notMem hps, pow_succ']

private theorem bad_modulus (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ) :
    bad (modulus s) n ↔ ∀ p ∈ s, bad p n := by
  induction s using Finset.induction_on with
  | empty =>
      change sievePolynomial (n : ZMod 1) = 0 ↔ _
      simp only [notMem_empty, IsEmpty.forall_iff, forall_const, iff_true]
      exact Subsingleton.elim _ _
  | @insert p s hps ih =>
      have hp := hs p (mem_insert_self _ _)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
      rw [forall_mem_insert, ← ih hs']
      have e := ZMod.chineseRemainder (modulus_coprime hp hps hs')
      have he : modulus (insert p s) = p * modulus s := prod_insert hps
      rw [he]
      unfold bad
      rw [← map_eq_zero_iff e.toRingHom e.injective, map_sievePolynomial, map_natCast]
      exact Prod.ext_iff

private theorem cycle_count {d : ℕ} [NeZero d] :
    ((range d).filter (bad d)).card = (roots d).card := by
  refine card_bij' (fun n _ => (n : ZMod d)) (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro n hn
    exact (mem_roots _).2 (mem_filter.mp hn).2
  · intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr x.val_lt, ?_⟩
    unfold bad
    rw [ZMod.natCast_zmod_val]
    exact (mem_roots x).1 hx
  · intro n hn
    exact (ZMod.val_natCast d n).trans (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hn).1))
  · intro x _
    exact ZMod.natCast_zmod_val x

private noncomputable def countBad (d N : ℕ) : ℝ :=
  ∑ n ∈ range N, if bad d n then 1 else 0

private theorem countBad_mul {d : ℕ} [NeZero d] (q : ℕ) :
    countBad d (d * q) = (q : ℝ) * ((roots d).card : ℝ) := by
  induction q with
  | zero => simp [countBad]
  | succ q ih =>
      rw [Nat.mul_succ, countBad, sum_range_add, ← countBad, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      have h (n : ℕ) : bad d (d * q + n) ↔ bad d n := by
        unfold bad
        simp
      simp only [h, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, cycle_count]

private theorem countBad_mono (d : ℕ) : Monotone (countBad d) := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (range_mono hab) fun n _ _ => by split_ifs <;> norm_num

/-- Each residue class has an error of at most one in a prefix of the natural numbers. -/
private theorem residue_error {d : ℕ} [NeZero d] (N : ℕ) :
    |countBad d N - (N : ℝ) * (((roots d).card : ℝ) / d)| ≤ ((roots d).card : ℝ) := by
  let q := N / d
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne _)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlo : d * q ≤ N := by dsimp [q]; have := Nat.div_add_mod N d; omega
  have hhi : N ≤ d * (q + 1) := by
    have := Nat.div_add_mod N d
    have := Nat.mod_lt N hd
    dsimp [q]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h₁ := countBad_mono d hlo
  have h₂ := countBad_mono d hhi
  rw [countBad_mul] at h₁ h₂
  push_cast at h₂
  have l : (q : ℝ) ≤ (N : ℝ)/d := by
    apply (le_div_iff₀ hd').2
    exact_mod_cast (mul_comm d q ▸ hlo)
  have u : (N : ℝ)/d ≤ (q : ℝ) + 1 := by
    apply (div_le_iff₀ hd').2
    exact_mod_cast (mul_comm d (q + 1) ▸ hhi)
  rw [show (N : ℝ) * (((roots d).card : ℝ) / d) =
      ((N : ℝ) / d) * ((roots d).card : ℝ) by ring]
  have l' := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) (roots d).card)
  have u' := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) (roots d).card)
  rw [abs_le]
  constructor <;> linarith


private def sievePrimes (z : ℕ) : Finset ℕ := z.primesLE.filter (18 < ·)

private theorem mem_sievePrimes {z p : ℕ} :
    p ∈ sievePrimes z ↔ p ≤ z ∧ p.Prime ∧ 18 < p := by
  simp [sievePrimes, Nat.mem_primesLE, and_assoc]

private noncomputable def density (p : ℕ) : ℝ := 4 / p

private theorem density_mem {s : Finset ℕ} (hs : ∀ p ∈ s, 18 < p) :
    ∀ p ∈ s, density p ∈ Set.Icc 0 1 := by
  intro p hp
  have h : (18 : ℝ) < p := by exact_mod_cast hs p hp
  exact ⟨by unfold density; positivity, (div_le_iff₀ (by linarith)).2 (by linarith)⟩

private noncomputable def inverseCast : ℕ →* ℝ :=
  { toFun := fun n => (n : ℝ)⁻¹
    map_one' := by simp
    map_mul' := by intro a b; simp [mul_comm] }

/-- The Euler product includes the reciprocals of all positive integers up to the cutoff. -/
private theorem harmonic_le_eulerProduct (z : ℕ) :
    (harmonic z : ℝ) ≤ ∏ p ∈ z.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have h := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := inverseCast) (N := z + 1) (fun {p} hp => by
      have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ h)
  let emb (n : ℕ) (hn : n ∈ Icc 1 z) : (z + 1).smoothNumbers :=
    ⟨n, Nat.mem_smoothNumbers.mpr ⟨by have := (mem_Icc.mp hn).1; omega,
      fun p hp => lt_of_le_of_lt ((Nat.le_of_dvd (by have := (mem_Icc.mp hn).1; omega)
        (Nat.dvd_of_mem_primeFactorsList hp)).trans (mem_Icc.mp hn).2) (Nat.lt_succ_self _)⟩⟩
  let s := (Icc 1 z).attach.image (fun n : ↥(Icc 1 z) => emb n n.property)
  have e : ∑ n ∈ s, inverseCast n.val = (harmonic z : ℝ) := by
    dsimp only [s]
    rw [sum_image (f := fun n : (z + 1).smoothNumbers => inverseCast n.val)]
    · simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, emb,
        inverseCast, MonoidHom.coe_mk, OneHom.coe_mk]
      exact sum_attach (Icc 1 z) (fun x => (x : ℝ)⁻¹)
    · intro a _ b _ hab
      exact Subtype.ext (congrArg (fun n : (z + 1).smoothNumbers => n.val) hab)
  have hs : HasSum (fun n : (z + 1).smoothNumbers => inverseCast n.val)
      (∏ p ∈ z.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) := h.2
  rw [← e, ← hs.tsum_eq]
  apply Summable.sum_le_tsum _ (fun _ _ => by change 0 ≤ (_ : ℝ)⁻¹; positivity)
  apply Summable.of_nonneg_of_le (fun _ => by change 0 ≤ (_ : ℝ)⁻¹; positivity)
    (fun _ => le_abs_self _)
  simpa only [Real.norm_eq_abs] using h.1

private theorem reciprocal_root_sum (z : ℕ) :
    ∑ p ∈ sievePrimes z, density p ≤ 4 * (harmonic z : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum, Rat.cast_inv, Rat.cast_natCast,
    density, div_eq_mul_inv]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpz, hpp, _⟩ := mem_sievePrimes.mp hp
    exact mem_Icc.mpr ⟨hpp.one_le, hpz⟩
  · intros
    positivity

private theorem euler_factor {p : ℕ} (hp : p.Prime) :
    (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h' := (inv_le_inv₀ (by linarith : (0 : ℝ) < p) (by norm_num : (0 : ℝ) < 2)).2 h
  linarith

private theorem small_prime_product (z : ℕ) :
    (1 / 2 : ℝ) ^ 19 ≤ ∏ p ∈ z.primesLE.filter (fun p => ¬18 < p), (1 - (p : ℝ)⁻¹) := by
  let s := z.primesLE.filter (fun p => ¬18 < p)
  have hc : s.card ≤ 19 := by
    rw [← card_range 19]
    apply card_le_card
    intro p hp
    have := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)
  calc
    _ ≤ (1 / 2 : ℝ) ^ s.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
    _ = ∏ _ ∈ s, (1 / 2 : ℝ) := (prod_const _).symm
    _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) fun p hp =>
      euler_factor (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

/-- The four local exclusions give fourth-power decay of the sieve density. -/
private theorem sieve_density_bound {m : ℕ} (hm : 0 < m) :
    ∏ p ∈ sievePrimes (2 ^ m), (1 - density p) ≤ (2 : ℝ) ^ 80 / (m : ℝ) ^ 4 := by
  let z : ℕ := 2 ^ m
  let f (p : ℕ) := 1 - (p : ℝ)⁻¹
  let A := ∏ p ∈ z.primesLE, f p
  let B := ∏ p ∈ sievePrimes z, f p
  let C := ∏ p ∈ z.primesLE.filter (fun p => ¬18 < p), f p
  have hpos (p : ℕ) (hp : p ∈ z.primesLE) : 0 < f p := by
    have := euler_factor (Nat.mem_primesLE.mp hp).2
    dsimp [f]
    linarith
  have ha : 0 < A := prod_pos hpos
  have hb : 0 < B := prod_pos fun p hp => hpos p (mem_filter.mp hp).1
  have habc : B * C = A := prod_filter_mul_prod_filter_not _ _ _
  have hml : (m : ℝ) / 2 ≤ (harmonic z : ℝ) := by
    have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hm0 : (0 : ℝ) ≤ m := by positivity
    calc
      _ ≤ (m : ℝ) * Real.log 2 := by nlinarith [mul_le_mul_of_nonneg_left hl hm0]
      _ = Real.log (z : ℝ) := by simp [z, Real.log_pow]
      _ ≤ Real.log ((z + 1 : ℕ) : ℝ) := Real.log_le_log (by dsimp [z]; positivity) (by exact_mod_cast Nat.le_succ z)
      _ ≤ _ := log_add_one_le_harmonic _
  have hae : (harmonic z : ℝ) ≤ A⁻¹ := by
    unfold A f
    rw [← prod_inv_distrib]
    exact harmonic_le_eulerProduct z
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha' : A ≤ 2 / (m : ℝ) := by
    have h := hml.trans hae
    rw [inv_eq_one_div, le_div_iff₀ ha] at h
    apply (le_div_iff₀ hm').2
    nlinarith
  have hc := small_prime_product z
  change (1 / 2 : ℝ) ^ 19 ≤ C at hc
  have hb' : B ≤ (2 : ℝ) ^ 20 / (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hc hb.le
    rw [habc] at h
    have h' := h.trans ha'
    norm_num at h' ⊢
    have h'' := (le_div_iff₀ hm').1 h'
    exact (le_div_iff₀ hm').2 (by nlinarith)
  calc
    _ ≤ ∏ p ∈ sievePrimes z, f p ^ 4 := by
      apply prod_le_prod
      · intro p hp
        exact sub_nonneg.mpr (density_mem (fun p hp => (mem_sievePrimes.mp hp).2.2) p hp).2
      · intro p hp
        have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_sievePrimes.mp hp).2.1.two_le
        have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        convert one_add_mul_le_pow (a := -(p : ℝ)⁻¹) (by linarith) 4 using 1 <;>
          simp [density, f, div_eq_mul_inv, sub_eq_add_neg]
    _ = B ^ 4 := prod_pow (sievePrimes z) 4 f
    _ ≤ _ := by
      calc
        _ ≤ ((2 : ℝ) ^ 20 / (m : ℝ)) ^ 4 := pow_le_pow_left₀ hb.le hb' _
        _ = _ := by rw [div_pow, ← pow_mul]


private noncomputable def siftedCount (s : Finset ℕ) (N : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ range N, if ∀ p ∈ s, ¬bad p n then 1 else 0

private theorem prod_indicator (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ p ∈ s, if P p then (1 : ℝ) else 0) = if ∀ p ∈ s, P p then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [prod_insert ha, ih, forall_mem_insert]
    by_cases h : P a <;> simp [h]

private theorem prod_density (s : Finset ℕ) :
    (∏ p ∈ s, density p) = (4 : ℝ) ^ s.card / (modulus s : ℝ) := by
  simp [density, modulus, prod_div_distrib, Nat.cast_prod, prod_const]

/-- Apply the even truncation to the residue indicators and bound its counting error. -/
private theorem countBrun (s : Finset ℕ) (N r : ℕ) (hr : Even r) (z : ℕ)
    (hz : 1 ≤ z) (hs : ∀ p ∈ s, p.Prime ∧ 18 < p ∧ p ≤ z) :
    siftedCount s N ≤ (N : ℝ) * truncated s density r + ((z : ℝ) ^ r) ^ 2 := by
  classical
  let T := s.powerset.filter (fun t => t.card ≤ r)
  have hsub (t : Finset ℕ) (ht : t ∈ T) : t ⊆ s := mem_powerset.mp (mem_filter.mp ht).1
  have hpr (t : Finset ℕ) (ht : t ∈ T) : ∀ p ∈ t, p.Prime :=
    fun p hp => (hs p (hsub t ht hp)).1
  have hm (t : Finset ℕ) (ht : t ∈ T) : modulus t ≤ z ^ r := by
    calc
      _ ≤ ∏ _ ∈ t, z := prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (hs p (hsub t ht hp)).2.2
      _ = z ^ t.card := prod_const _
      _ ≤ _ := pow_le_pow_right₀ hz (mem_filter.mp ht).2
  have h4 (t : Finset ℕ) (ht : t ∈ T) : 4 ^ t.card ≤ modulus t := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => by decide) fun p hp => by
      have := (hs p (hsub t ht hp)).2.1
      omega
  have hT : T.card ≤ z ^ r := by
    have h : T.card ≤ (Icc 1 (z ^ r)).card := by
      apply card_le_card_of_injOn modulus
      · intro t ht
        exact mem_Icc.mpr ⟨modulus_pos (hpr t ht), hm t ht⟩
      · intro a ha b hb hab
        change (∏ p ∈ a, p) = ∏ p ∈ b, p at hab
        simpa only [Nat.primeFactors_prod (hpr a ha), Nat.primeFactors_prod (hpr b hb)] using
          congrArg Nat.primeFactors hab
    simpa using h
  have herror (t : Finset ℕ) (ht : t ∈ T) :
      (-1 : ℝ) ^ t.card * countBad (modulus t) N ≤
        (N : ℝ) * ((-1 : ℝ) ^ t.card * ∏ p ∈ t, density p) + (z : ℝ) ^ r := by
    let : NeZero (modulus t) := ⟨(modulus_pos (hpr t ht)).ne'⟩
    have he := residue_error (d := modulus t) N
    rw [roots_modulus t (fun p hp => ⟨(hpr t ht p hp), (hs p (hsub t ht hp)).2.1⟩),
      Nat.cast_pow, Nat.cast_ofNat, ← prod_density] at he
    have h₀ : (4 : ℝ) ^ t.card ≤ (z : ℝ) ^ r := by exact_mod_cast (h4 t ht).trans (hm t ht)
    have h₁ := (le_abs_self (((-1 : ℝ) ^ t.card) *
      (countBad (modulus t) N - (N : ℝ) * ∏ p ∈ t, density p)))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h₁
    nlinarith only [h₁, he, h₀]
  let x (n p : ℕ) : ℝ := if bad p n then 1 else 0
  have hx (n : ℕ) : ∀ p ∈ s, x n p ∈ Set.Icc 0 1 := by
    intro p hp
    dsimp [x]
    split_ifs <;> simp
  have hprod (n : ℕ) : (∏ p ∈ s, (1 - x n p)) =
      if ∀ p ∈ s, ¬bad p n then 1 else 0 := by
    rw [← prod_indicator s (fun p => ¬bad p n)]
    apply prod_congr rfl
    intro p hp
    by_cases h : bad p n <;> simp [x, h]
  have hxprod (t : Finset ℕ) (ht : t ∈ T) (n : ℕ) :
      (∏ p ∈ t, x n p) = if bad (modulus t) n then 1 else 0 := by
    simpa only [bad_modulus t (hpr t ht) n] using prod_indicator t (fun p => bad p n)
  have htdef (f : ℕ → ℝ) : truncated s f r =
      ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, f p := (sum_filter ..).symm
  calc
    _ ≤ ∑ n ∈ range N, truncated s (x n) r := by
      apply sum_le_sum
      intro n hn
      rw [← hprod]
      exact (brun_bounds s (x n) r hr (hx n)).1
    _ = ∑ t ∈ T, (-1 : ℝ) ^ t.card * countBad (modulus t) N := by
      simp_rw [htdef]
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      simp_rw [hxprod t ht, countBad, mul_sum]
    _ ≤ ∑ t ∈ T, ((N : ℝ) * ((-1 : ℝ) ^ t.card * ∏ p ∈ t, density p) + (z : ℝ) ^ r) :=
      sum_le_sum herror
    _ = (N : ℝ) * truncated s density r + (T.card : ℝ) * (z : ℝ) ^ r := by
      rw [htdef, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [pow_two ((z : ℝ) ^ r)]
      have h : (T.card : ℝ) ≤ (z : ℝ) ^ r := by exact_mod_cast hT
      exact add_le_add_right (mul_le_mul_of_nonneg_right h (by positivity)) _


private theorem truncation_tail (m : ℕ) (hm : 0 < m) :
    elementary (sievePrimes (2 ^ m)) density (32 * (m + 1) + 1) ≤ 1 / (m : ℝ) ^ 4 := by
  let s := sievePrimes (2 ^ m)
  let k := 32 * (m + 1) + 1
  have hnonneg : ∀ a ∈ s, 0 ≤ density a := fun a _ => by unfold density; positivity
  have hsum : ∑ a ∈ s, density a ≤ 8 * ((m : ℝ) + 1) * Real.log 2 := by
    have h₁ := reciprocal_root_sum (2 ^ m)
    have h₂ := harmonic_le_one_add_log (2 ^ m)
    push_cast at h₂
    rw [Real.log_pow] at h₂
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hml : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (by positivity) (by linarith)
    dsimp only [s]
    linarith
  have hexp : Real.exp (2 * ∑ a ∈ s, density a) ≤ (2 : ℝ) ^ (16 * (m + 1)) := by
    calc
      _ ≤ Real.exp ((16 * (m + 1) : ℕ) * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hp : (m : ℝ) ^ 4 ≤ (2 : ℝ) ^ (m * 4) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast m.lt_two_pow_self.le) _
  have hk : 16 * (m + 1) + m * 4 ≤ k := by dsimp [k]; omega
  have hpow : (2 : ℝ) ^ (16 * (m + 1)) * (m : ℝ) ^ 4 ≤ (2 : ℝ) ^ k := by
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hk)
  change elementary s density k ≤ _
  refine (elementary_bound s density k hnonneg).trans ?_
  refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < (m : ℝ) ^ 4)).2
  calc
    _ = (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ (16 * (m + 1)) * (m : ℝ) ^ 4) := mul_assoc _ _ _
    _ ≤ (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

private theorem sieve_bound (m N : ℕ) (hm : 0 < m) :
    siftedCount (sievePrimes (2 ^ m)) N ≤
      (N : ℝ) * (((2 : ℝ) ^ 80 + 1) / (m : ℝ) ^ 4) + ((2 : ℝ) ^ (m * (32 * (m + 1)))) ^ 2 := by
  let s := sievePrimes (2 ^ m)
  let r := 32 * (m + 1)
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 18 < p ∧ p ≤ 2 ^ m := by
    obtain ⟨h₁, h₂, h₃⟩ := mem_sievePrimes.mp hp
    exact ⟨h₂, h₃, h₁⟩
  have hr : Even r := ⟨16 * (m + 1), by dsimp [r]; omega⟩
  have h := countBrun s N r hr (2 ^ m) (Nat.one_le_two_pow) hs
  push_cast at h
  have he : ((2 : ℝ) ^ m) ^ r = (2 : ℝ) ^ (m * (32 * (m + 1))) := by rw [← pow_mul]
  rw [he] at h
  have ht := (brun_bounds s density r hr (density_mem fun p hp => (hs p hp).2.1)).2
  have ht' :
      truncated s density r ≤ ((2 : ℝ) ^ 80 + 1) / (m : ℝ) ^ 4 := by
    rw [add_div]
    exact ht.trans (add_le_add (sieve_density_bound hm) (truncation_tail m hm))
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg N)) le_rfl)

private theorem term_survives {k p : ℕ} (hk : IsTerm k) (hp : p.Prime) (hp' : 18 < p)
    (hpk : p ≤ k) : ¬bad p (6 * k + 9) := by
  let : Fact p.Prime := ⟨hp⟩
  have factor_ne (b a : ℕ) (hb : 0 < b) (hbp : b < p) (ha : a.Prime) (hap : p < a) :
      (↑(b * a) : ZMod p) ≠ 0 := by
    simp only [Nat.cast_mul, mul_ne_zero_iff, ne_eq, ZMod.natCast_eq_zero_iff]
    refine ⟨fun h => (Nat.le_of_dvd hb h).not_gt hbp, fun h => ?_⟩
    rcases ha.eq_one_or_self_of_dvd p h with h | h <;> omega
  have e₀ : ((6 * k + 9 : ℕ) : ZMod p) = ((3 * (2 * k + 3) : ℕ) : ZMod p) := by
    congr 1
    omega
  have e₅ : ((6 * k + 9 : ℕ) : ZMod p) - 5 = ((2 * (3 * k + 2) : ℕ) : ZMod p) := by
    rw [← show 6 * k + 9 - 5 = 2 * (3 * k + 2) by omega, Nat.cast_sub (by omega)]
    norm_num
  have e₁₃ : ((6 * k + 9 : ℕ) : ZMod p) - 13 = ((2 * (3 * k - 2) : ℕ) : ZMod p) := by
    rw [← show 6 * k + 9-13 = 2 * (3 * k - 2) by omega, Nat.cast_sub (by omega)]
    norm_num
  have e₁₈ : ((6 * k + 9 : ℕ) : ZMod p) - 18 = ((3 * (2 * k - 3) : ℕ) : ZMod p) := by
    rw [← show 6 * k + 9-18 = 3 * (2 * k - 3) by omega, Nat.cast_sub (by omega)]
    norm_num
  unfold bad sievePolynomial
  rw [e₅, e₁₃, e₁₈, e₀]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (factor_ne 3 _ (by decide) (by omega) hk.2.1 (by omega))
    (factor_ne 2 _ (by decide) (by omega) hk.2.2.2 (by omega)))
    (factor_ne 2 _ (by decide) (by omega) hk.2.2.1 (by omega)))
    (factor_ne 3 _ (by decide) (by omega) hk.1 (by omega))

private instance (k : ℕ) : Decidable (IsTerm k) := by
  unfold IsTerm
  infer_instance

private def block (j : ℕ) : Finset ℕ :=
  (Ico (2 ^ j) (2 ^ (j + 1))).filter IsTerm

private theorem block_card {j m : ℕ} (hmj : m ≤ j) :
    ((block j).card : ℝ) ≤ siftedCount (sievePrimes (2 ^ m)) (6 * 2 ^ (j + 1) + 9) := by
  classical
  unfold siftedCount
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun k => 6 * k + 9)
  · intro k hk
    obtain ⟨hi, ht⟩ := mem_filter.mp hk
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (show 6 * k + 9 < 6 * 2 ^ (j + 1) + 9 by omega), ?_⟩
    intro p hp
    obtain ⟨hpz, hp', hp18⟩ := mem_sievePrimes.mp hp
    exact term_survives ht hp' hp18 (hpz.trans ((Nat.pow_le_pow_right (by decide) hmj).trans hl))
  · intro a ha b hb hab
    change 6 * a + 9 = 6 * b + 9 at hab
    omega

private theorem block_sum_le_card (j : ℕ) :
    (∑ k ∈ block j, (1 : ℝ) / (k : ℝ)) ≤ ((block j).card : ℝ) / (2 : ℝ) ^ j := by
  calc
    _ ≤ ∑ _ ∈ block j, (1 : ℝ) / (2 : ℝ) ^ j := by
      apply sum_le_sum
      intro k hk
      have h := (mem_Ico.mp (mem_filter.mp (show k ∈ (Ico (2 ^ j) (2 ^ (j + 1))).filter IsTerm from hk)).1).1
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

private theorem sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  have h := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  nlinarith [Real.sqrt_nonneg 2]

private theorem geometric_bound {e j : ℕ} (h : 2 * e ≤ j) :
    (2 : ℝ) ^ e / (2 : ℝ) ^ j ≤ ((Real.sqrt 2)⁻¹) ^ j := by
  let q := Real.sqrt 2
  have hq2 : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : 1 ≤ q := sqrt_two_gt_one.le
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)).2
  change (2 : ℝ) ^ e ≤ (q⁻¹) ^ j * (2 : ℝ) ^ j
  calc
    _ = q ^ (2 * e) := by rw [pow_mul, hq2]
    _ ≤ q ^ j := pow_le_pow_right₀ hq h
    _ = _ := by
      rw [← mul_pow]
      congr 1
      rw [← hq2, pow_two, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]

private noncomputable def majorant (j : ℕ) : ℝ :=
  21 * ((2 : ℝ) ^ 80 + 1) * (2048 : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2 + ((Real.sqrt 2)⁻¹) ^ j

/-- Choose the cutoff so the sieve's truncation error decays geometrically on dyadic blocks. -/
private theorem block_sum_bound (j : ℕ) (hj : 512 ≤ j) :
    (∑ k ∈ block j, (1 : ℝ) / (k : ℝ)) ≤ majorant j := by
  let m := Nat.sqrt (j / 512)
  let N := 6 * 2 ^ (j + 1) + 9
  let e := 2 * (m * (32 * (m + 1)))
  let C : ℝ := (2 : ℝ) ^ 80 + 1
  have hm : 0 < m := Nat.sqrt_pos.mpr (by omega)
  have hmj : m ≤ j := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have hlo : m ^ 2 ≤ j / 512 := Nat.sqrt_le' _
  have hhi : j / 512 < (m + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hlow : 512 * m ^ 2 ≤ j := by
    have hh := (Nat.le_div_iff_mul_le (by decide : 0 < 512)).1 hlo
    omega
  have hhigh : j < 512 * (m + 1) ^ 2 := by
    have hh := (Nat.div_lt_iff_lt_mul (by decide : 0 < 512)).1 hhi
    omega
  have hdouble : m + 1 ≤ 2 * m := by omega
  have hesmall : 2 * e ≤ j := by
    dsimp only [e]
    nlinarith [Nat.mul_le_mul_left m hdouble]
  have hsize : j + 1 ≤ 2048 * m ^ 2 := by
    have hh : (m + 1) ^ 2 ≤ (2 * m) ^ 2 := by gcongr
    nlinarith
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hN : (N : ℝ) / (2 : ℝ) ^ j ≤ 21 := by
    apply (div_le_iff₀ hp).2
    dsimp [N]
    push_cast
    rw [pow_succ]
    have h : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    linarith
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hinv : 1 / (m : ℝ) ^ 4 ≤ (2048 : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul]
    calc
      _ ≤ (2048 * (m : ℝ) ^ 2) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast hsize
      _ = _ := by ring
  have hcount : ((block j).card : ℝ) ≤ (N : ℝ) * (C / (m : ℝ) ^ 4) + (2 : ℝ) ^ e := by
    refine (block_card hmj).trans ?_
    simpa only [e, C, N, ← pow_mul, Nat.mul_comm 2] using sieve_bound m N hm
  calc
    _ ≤ ((block j).card : ℝ) / (2 : ℝ) ^ j := block_sum_le_card j
    _ ≤ ((N : ℝ) * (C / (m : ℝ) ^ 4) + (2 : ℝ) ^ e) / (2 : ℝ) ^ j :=
      div_le_div_of_nonneg_right hcount hp.le
    _ = ((N : ℝ) / (2 : ℝ) ^ j) * (C * (1 / (m : ℝ) ^ 4)) + (2 : ℝ) ^ e / (2 : ℝ) ^ j := by ring
    _ ≤ 21 * (C * ((2048 : ℝ) ^ 2 / ((j : ℝ) + 1) ^ 2)) + ((Real.sqrt 2)⁻¹) ^ j := by
      apply add_le_add _ (geometric_bound hesmall)
      exact mul_le_mul hN (mul_le_mul_of_nonneg_left hinv (by dsimp [C]; positivity))
        (by dsimp [C]; positivity) (by norm_num)
    _ = majorant j := by unfold majorant C; ring

private theorem summable_majorant : Summable majorant := by
  have h₁ : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) 1).2
        (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2))
  have h₂ : Summable (fun j : ℕ => ((Real.sqrt 2)⁻¹) ^ j) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ sqrt_two_gt_one)
  unfold majorant
  simp only [div_eq_mul_inv, one_mul] at h₁ ⊢
  exact (h₁.mul_left _).add h₂

/-- Sum over dyadic blocks and restrict the result to the terms of the sequence. -/
private theorem reciprocal_summable :
    Summable (fun k : {k : ℕ // IsTerm k} => (1 : ℝ) / (k : ℕ)) := by
  let f : (Σ j : ℕ, ↥(block j)) → ℝ := fun x => (1 : ℝ) / (x.2.val : ℝ)
  have hs : Summable f := by
    refine (summable_sigma_of_nonneg (f := f) (fun x => by dsimp [f]; positivity)).2
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    have heq (j : ℕ) : (∑' y : ↥(block j), f ⟨j, y⟩) =
        ∑ k ∈ block j, (1 : ℝ) / (k : ℝ) :=
      Finset.tsum_subtype (block j) (fun k : ℕ => (1 : ℝ) / (k : ℝ))
    simp_rw [heq]
    apply (summable_nat_add_iff 512).1
    refine ((summable_nat_add_iff 512).2 summable_majorant).of_nonneg_of_le ?_ ?_
    · intro j
      exact sum_nonneg fun k _ => by positivity
    · intro j
      exact block_sum_bound (j + 512) (by omega)
  let g (k : {k : ℕ // IsTerm k}) : Σ j : ℕ, ↥(block j) := by
    have hk : k.val ≠ 0 := by
      intro h
      have h₀ := k.property.1
      change (2 * k.val - 3).Prime at h₀
      exact Nat.not_prime_zero (by simpa only [h, Nat.mul_zero, Nat.zero_sub] using h₀)
    refine ⟨Nat.log 2 k.val, k.val, ?_⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr
      ⟨Nat.pow_log_le_self 2 hk, Nat.lt_pow_succ_log_self (by decide) _⟩, k.property⟩
  exact hs.comp_injective (i := g) (fun a b hab => Subtype.ext
    (congrArg (fun x : Σ j : ℕ, ↥(block j) => x.2.val) hab))

end Proof_S_oeis_a294064

theorem OMA.solution : type_of% @OMA.S_oeis_a294064.main := by
  exact Proof_S_oeis_a294064.reciprocal_summable
