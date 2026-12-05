import OMAStatements.S_oeis_a289740
import Mathlib

-- Problem: A289740: Prime powers P for which the number of modulo P residues among sums of three sixth powers is less than P.
-- Upstream: statements/oeis-a289740.lean (declaration OMA.S_oeis_a289740.main)
-- Original proof by nnkostov, PR #36179.
-- For @follperson, OpenAI Codex (gpt-6.2-astra) supplied the finite bitset
-- proof with two bases at most ten and reused Mathlib's two-squares theorem.

namespace A289740Proof

open scoped BigOperators

/-! ### Part 1: p = 31 is prime and has a missing residue (15 mod 31) -/

private lemma thirtyone_prime : Nat.Prime 31 := by decide

private lemma sixth_mod_31_mem (x : Fin 31) :
    x.val ^ 6 % 31 = 0 ∨ x.val ^ 6 % 31 = 1 ∨ x.val ^ 6 % 31 = 2 ∨
    x.val ^ 6 % 31 = 4 ∨ x.val ^ 6 % 31 = 8 ∨ x.val ^ 6 % 31 = 16 := by
  revert x
  decide

private lemma sum_three_sixth_ne_15 :
    ∀ u ∈ ([0, 1, 2, 4, 8, 16] : List ℕ),
    ∀ v ∈ ([0, 1, 2, 4, 8, 16] : List ℕ),
    ∀ w ∈ ([0, 1, 2, 4, 8, 16] : List ℕ),
    (u + v + w) % 31 ≠ 15 := by
  decide

private lemma thirtyone_has_missing : OMA.S_oeis_a289740.HasMissingResidue 31 := by
  refine ⟨15, ?_⟩
  rintro ⟨a, b, c, h⟩
  have hmem (x : ZMod 31) : (x ^ 6).val ∈ ([0, 1, 2, 4, 8, 16] : List ℕ) := by
    have hx := sixth_mod_31_mem ⟨x.val, x.val_lt⟩
    have hv : (x ^ 6).val = x.val ^ 6 % 31 := by
      have hxcast : x ^ 6 = ((x.val ^ 6 : ℕ) : ZMod 31) := by
        rw [Nat.cast_pow, ZMod.natCast_zmod_val]
      rw [hxcast, ZMod.val_natCast]
    rw [hv]
    rcases hx with h | h | h | h | h | h <;> simp [h]
  have hsum : ((a ^ 6).val + (b ^ 6).val + (c ^ 6).val) % 31 = 15 := by
    have hv := congr_arg ZMod.val h
    have h15 : (15 : ZMod 31).val = 15 := by decide
    rw [ZMod.val_add, ZMod.val_add, Nat.mod_add_mod, h15] at hv
    exact hv
  exact sum_three_sixth_ne_15 _ (hmem a) _ (hmem b) _ (hmem c) hsum

/-! ### Part 2: Primes p > 31 with p % 6 ≠ 1 (i.e. p % 6 = 5) -/

private lemma no_missing_of_mod6_ne_one (p : ℕ) [hp : Fact p.Prime] (h31 : 31 < p) (h6 : p % 6 ≠ 1) :
    ¬ OMA.S_oeis_a289740.HasMissingResidue p := by
  have hp5 : p % 6 = 5 := by
    have h2 : p % 2 = 1 := by
      have hodd := hp.out.eq_two_or_odd.resolve_left (by omega)
      exact hodd
    have h3 : p % 3 ≠ 0 := by
      intro hdiv
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hdiv
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp.out).mp hd
      omega
    omega
  have hsq_is_sixth : ∀ x : ZMod p, ∃ y : ZMod p, y ^ 6 = x ^ 2 := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · refine ⟨x ^ (4 * (p / 6) + 3), ?_⟩
      have hexp : 3 * (4 * (p / 6) + 3) = 2 * (p - 1) + 1 := by omega
      have hflt : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
      calc
        (x ^ (4 * (p / 6) + 3)) ^ 6
            = (x ^ (3 * (4 * (p / 6) + 3))) ^ 2 := by rw [← pow_mul, ← pow_mul]; ring_nf
        _ = (x ^ (2 * (p - 1) + 1)) ^ 2 := by rw [hexp]
        _ = ((x ^ (p - 1)) ^ 2 * x) ^ 2 := by rw [pow_add, pow_one, pow_mul']
        _ = x ^ 2 := by rw [hflt, one_pow, one_mul]
  rintro ⟨r, hr⟩
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p r
  obtain ⟨a', ha'⟩ := hsq_is_sixth a
  obtain ⟨b', hb'⟩ := hsq_is_sixth b
  refine hr ⟨a', b', 0, ?_⟩
  simp [ha', hb', hab]

/-! ### Part 3: Finite coverage by sums with two bases at most ten -/

section
/-- Translate every represented integer by each of the first `count` sixth-power
residues. An ordinary sum of three residues is below `3*p`. -/
private def addPowers (p mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => addPowers p mask k ||| (mask <<< (k^6 % p))

private lemma bit_witness {p mask k n : ℕ} (h : (addPowers p mask k).testBit n = true) :
    ∃ a < k, ∃ b, mask.testBit b = true ∧ n = a^6 % p + b := by
  induction k with
  | zero => simp [addPowers] at h
  | succ k ih =>
    simp only [addPowers, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨le, h⟩
    · obtain ⟨a, ha, b, hb, e⟩ := ih h
      exact ⟨a, by omega, b, hb, e⟩
    · exact ⟨k, by omega, n - k^6 % p, h, by omega⟩

private def triple (p : ℕ) : ℕ := addPowers p (addPowers p (addPowers p 1 109) 11) 11

private lemma triple_sound {p n : ℕ} (h : (triple p).testBit n = true) :
    ∃ a b c : ℕ, a < 11 ∧ b < 11 ∧ c < 109 ∧ (a : ZMod p)^6 + (b : ZMod p)^6 + (c : ZMod p)^6 = n := by
  obtain ⟨a, ha, s, hs, rfl⟩ := bit_witness h
  obtain ⟨b, hb, t, ht, rfl⟩ := bit_witness hs
  obtain ⟨c, hc, u, hu, rfl⟩ := bit_witness ht
  obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hu
  exact ⟨a,b,c,ha,hb,hc,by simp only [add_zero, Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow, add_assoc]⟩

private def folded (p : ℕ) : ℕ :=
  let bits := triple p
  bits ||| (bits >>> p) ||| (bits >>> (2*p))

private def covered (p : ℕ) : Bool := (folded p % 2^p) == 2^p - 1

private lemma covered_sound {p : ℕ} [NeZero p] (h : covered p = true) (r : ZMod p) :
    ∃ a b c : ℕ, a < 11 ∧ b < 11 ∧ c < 109 ∧ (a : ZMod p)^6 + (b : ZMod p)^6 + (c : ZMod p)^6 = r := by
  have hr := r.val_lt
  have e : folded p % 2^p = 2^p-1 := beq_iff_eq.mp h
  have bit := congrArg (fun x : ℕ => x.testBit r.val) e
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hr, decide_true,
    Bool.true_and, folded, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at bit
  rcases bit with (h|h)|h <;> simpa using triple_sound h

set_option maxRecDepth 10000 in
private theorem finite_coverage : ∀ i : Fin 105,
    let p := 6*i.val+1
    (!decide (31 < p ∧ p.Prime) || covered p) = true := by
  decide +kernel

/-- In the finite range with six sixth-power classes, two bases at most 10 and
a third at most 108 suffice for every residue. -/
theorem bounded_sixth_powers (p : ℕ) [hp : Fact p.Prime]
    (hlo : 31 < p) (hhi : p ≤ 625) (h6 : p % 6 = 1) (r : ZMod p) :
    ∃ a b c : ℕ, a < 11 ∧ b < 11 ∧ c < 109 ∧ (a : ZMod p)^6 + (b : ZMod p)^6 + (c : ZMod p)^6 = r := by
  have cert := finite_coverage ⟨p/6,by omega⟩
  dsimp only at cert
  rw [show 6*(p/6)+1 = p by omega] at cert
  apply covered_sound
  simpa [hlo, hp.out] using cert

private lemma no_missing_of_small_mod6_one (p : ℕ) [Fact p.Prime]
    (hlo : 31 < p) (hhi : p ≤ 625) (h6 : p % 6 = 1) :
    ¬ OMA.S_oeis_a289740.HasMissingResidue p := by
  rintro ⟨r, miss⟩
  obtain ⟨a,b,c,_,_,_,e⟩ := bounded_sixth_powers p hlo hhi h6 r
  exact miss ⟨a,b,c,e⟩
end

/-! ### Part 4: Primes p > 625 with p % 6 = 1 via Gauss sums -/

private lemma geom_sum_sixth_root {z : ℂ} (hz6 : z ^ 6 = 1) :
    ∑ j ∈ Finset.range 6, z ^ j = if z = 1 then 6 else 0 := by
  split_ifs with h
  · simp [h]
  · have hmul : (z - 1) * ∑ j ∈ Finset.range 6, z ^ j = 0 := by
      have hg := mul_geom_sum z 6
      rw [hz6, sub_self] at hg
      exact hg
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h)

private lemma norm_exp_two_pi_I_div (n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I / (n : ℂ) = ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma sum_zmod_erase_zero {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) :
    ∑ x ∈ Finset.univ.erase (0 : ZMod p), f x = ∑ u : (ZMod p)ˣ, f (u : ZMod p) := by
  classical
  symm
  refine Finset.sum_bij (fun u _ => (u : ZMod p)) ?_ ?_ ?_ ?_
  · intro u _; exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
  · intro u1 _ u2 _ h; exact Units.ext h
  · intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
  · intro u _; rfl

private lemma sum_sixth_zmod_mul {p : ℕ} [NeZero (p - 1)] (hp6 : p % 6 = 1) (h31 : 31 < p)
    (f : ZMod (p - 1) → ℂ) :
    ∑ m : ZMod (p - 1), f (6 * m) =
      ∑ k : ZMod (p - 1), (if 6 ∣ k.val then (6 : ℂ) else 0) * f k := by
  set q := (p - 1) / 6
  have h6q : 6 * q = p - 1 := by omega
  have hq_pos : 0 < q := by omega
  let eFin : Fin 6 × Fin q ≃ ZMod (p - 1) :=
    { toFun := fun ab => ((ab.1.val * q + ab.2.val : ℕ) : ZMod (p - 1))
      invFun := fun m =>
        (⟨m.val / q, by
          have hlt := m.val_lt
          by_contra h
          push Not at h
          have h1 : 6 * q ≤ m.val / q * q := Nat.mul_le_mul_right q h
          have h2 : m.val / q * q ≤ m.val := Nat.div_mul_le_self m.val q
          omega⟩,
         ⟨m.val % q, Nat.mod_lt _ hq_pos⟩)
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
        have hlt : a * q + b < p - 1 := by nlinarith
        have hv : (((a * q + b : ℕ) : ZMod (p - 1)).val) = a * q + b := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        ext
        · simp only [hv]
          rw [Nat.mul_comm a q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hb, add_zero]
        · simp only [hv]
          rw [Nat.mul_comm a q, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      right_inv := fun m => by
        have hdiv : m.val / q * q + m.val % q = m.val := by
          rw [mul_comm]
          exact Nat.div_add_mod m.val q
        simp [hdiv] }
  have hlhs : ∑ m : ZMod (p - 1), f (6 * m) = 6 * ∑ b : Fin q, f ((6 * b.val : ℕ) : ZMod (p - 1)) := by
    rw [← Fintype.sum_equiv eFin (fun ab => f (6 * eFin ab)) (fun m => f (6 * m)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin 6) (b : Fin q), 6 * eFin (a, b) = ((6 * b.val : ℕ) : ZMod (p - 1)) := by
      intro a b
      show (6 : ZMod (p - 1)) * ((a.val * q + b.val : ℕ) : ZMod (p - 1)) = ((6 * b.val : ℕ) : ZMod (p - 1))
      have hnat : 6 * (a.val * q + b.val) = a.val * (p - 1) + 6 * b.val := by
        rw [← h6q]
        ring
      have hcast : (6 : ZMod (p - 1)) * ((a.val * q + b.val : ℕ) : ZMod (p - 1)) =
          ((a.val * (p - 1) + 6 * b.val : ℕ) : ZMod (p - 1)) := by
        rw [← hnat]
        push_cast
        rfl
      rw [hcast]
      simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hrhs : ∑ k : ZMod (p - 1), (if 6 ∣ k.val then (6 : ℂ) else 0) * f k =
      6 * ∑ b : Fin q, f ((6 * b.val : ℕ) : ZMod (p - 1)) := by
    let eFin2 : Fin q × Fin 6 ≃ ZMod (p - 1) :=
      { toFun := fun br => ((6 * br.1.val + br.2.val : ℕ) : ZMod (p - 1))
        invFun := fun k => (⟨k.val / 6, by have := k.val_lt; omega⟩, ⟨k.val % 6, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨⟨b, hb⟩, ⟨r, hr⟩⟩ => by
          have hlt : 6 * b + r < p - 1 := by omega
          have hv : (((6 * b + r : ℕ) : ZMod (p - 1)).val) = 6 * b + r := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          ext
          · simp only [hv]; omega
          · simp only [hv]; omega
        right_inv := fun k => by
          have hdiv : 6 * (k.val / 6) + k.val % 6 = k.val := Nat.div_add_mod k.val 6
          simp [hdiv] }
    rw [← Fintype.sum_equiv eFin2 (fun br => (if 6 ∣ (eFin2 br).val then (6 : ℂ) else 0) * f (eFin2 br))
        (fun k => (if 6 ∣ k.val then (6 : ℂ) else 0) * f k) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (0 : Fin 6)]
    · have hlt : 6 * b.val < p - 1 := by omega
      have hv : (eFin2 (b, 0)).val = 6 * b.val := by
        show ((6 * b.val + 0 : ℕ) : ZMod (p - 1)).val = 6 * b.val
        rw [add_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hdvd : 6 ∣ (eFin2 (b, 0)).val := by rw [hv]; exact dvd_mul_right 6 b.val
      rw [if_pos hdvd]
      simp [eFin2]
    · intro r _ hr0
      have hlt : 6 * b.val + r.val < p - 1 := by have := r.isLt; omega
      have hv : (eFin2 (b, r)).val = 6 * b.val + r.val := by
        show ((6 * b.val + r.val : ℕ) : ZMod (p - 1)).val = 6 * b.val + r.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hndvd : ¬ 6 ∣ (eFin2 (b, r)).val := by
        rw [hv]
        have hrpos : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
        have hrlt : r.val < 6 := r.isLt
        omega
      rw [if_neg hndvd, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hlhs, hrhs]

private lemma exists_units_iso_and_char (p : ℕ) [hp : Fact p.Prime] [NeZero (p - 1)]
    (h31 : 31 < p) (hp6 : p % 6 = 1) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (6 : ℂ))
    ∃ (e : Multiplicative (ZMod (p - 1)) ≃* (ZMod p)ˣ) (χ : MulChar (ZMod p) ℂ),
      (∀ (j : ℕ) (k : ZMod (p - 1)),
        (χ ^ j) ((e (Multiplicative.ofAdd k) : (ZMod p)ˣ) : ZMod p) = ω ^ (j * k.val)) ∧
      (∀ j ∈ Finset.Ico 1 6, χ ^ j ≠ 1) := by
  intro ω
  have hω_prim : IsPrimitiveRoot ω 6 := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  have hω_ne : ω ≠ 0 := hω_prim.ne_zero (by norm_num)
  let ωu : ℂˣ := Units.mk0 ω hω_ne
  have hωu6 : ωu ^ 6 = 1 := Units.ext hω_prim.pow_eq_one
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hgpow : g ^ (p - 1) = 1 := by
    rw [← hcard_u]
    exact pow_card_eq_one
  let φ : Multiplicative (ZMod (p - 1)) →* (ZMod p)ˣ :=
    { toFun := fun k => g ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add]
        rw [← pow_eq_pow_mod _ hgpow, pow_add] }
  have hφ_surj : Function.Surjective φ := by
    intro u
    obtain ⟨k, hk⟩ := hg u
    have hm_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
    have hnonneg : 0 ≤ k % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg k (ne_of_gt hm_pos)
    have hpow : g ^ ((k % ((p - 1 : ℕ) : ℤ)).toNat) = u := by
      have hdiv := Int.emod_add_mul_ediv k ((p - 1 : ℕ) : ℤ)
      rw [← hk]
      conv_rhs => rw [← hdiv]
      dsimp only
      rw [zpow_add, zpow_mul, zpow_natCast, hgpow, one_zpow, mul_one]
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
    refine ⟨Multiplicative.ofAdd (((k % ((p - 1 : ℕ) : ℤ)).toNat : ℕ) : ZMod (p - 1)), ?_⟩
    show g ^ (((k % ((p - 1 : ℕ) : ℤ)).toNat : ZMod (p - 1)).val) = u
    have hlt : (k % ((p - 1 : ℕ) : ℤ)).toNat < p - 1 := by
      have := Int.emod_lt_of_pos k hm_pos
      omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact hpow
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hφ_surj, ?_⟩
    rw [Fintype.card_multiplicative, ZMod.card, hcard_u]
  let e : Multiplicative (ZMod (p - 1)) ≃* (ZMod p)ˣ := MulEquiv.ofBijective φ hφ_bij
  let f6 : Multiplicative (ZMod (p - 1)) →* ℂˣ :=
    { toFun := fun k => ωu ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add]
        have h6dvd : 6 ∣ p - 1 := ⟨(p - 1) / 6, by omega⟩
        rw [pow_eq_pow_mod _ hωu6, Nat.mod_mod_of_dvd _ h6dvd, ← pow_eq_pow_mod _ hωu6, pow_add] }
  let χu : (ZMod p)ˣ →* ℂˣ := f6.comp e.symm.toMonoidHom
  let χ : MulChar (ZMod p) ℂ :=
    { toFun := fun x => if hx : x = 0 then 0 else ((χu (Units.mk0 x hx) : ℂˣ) : ℂ)
      map_one' := by simp
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        · by_cases hy : y = 0
          · simp [hy]
          · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
            simp only [hx, hy, hxy, ↓reduceDIte]
            have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by
              ext; rfl
            rw [hu, map_mul, Units.val_mul]
      map_nonunit' := fun a ha => by
        have ha0 : a = 0 := by
          by_contra h
          exact ha (Ne.isUnit h)
        simp [ha0] }
  have hχ_pow_unit : ∀ (j : ℕ) (k : ZMod (p - 1)),
      (χ ^ j) ((e (Multiplicative.ofAdd k) : (ZMod p)ˣ) : ZMod p) = ω ^ (j * k.val) := by
    intro j k
    have hne : ((e (Multiplicative.ofAdd k) : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
    have h1 : χ ((e (Multiplicative.ofAdd k) : (ZMod p)ˣ) : ZMod p) = ω ^ k.val := by
      simp only [χ, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceDIte]
      have hmk : Units.mk0 ((e (Multiplicative.ofAdd k) : (ZMod p)ˣ) : ZMod p) hne =
          e (Multiplicative.ofAdd k) := by ext; rfl
      rw [hmk]
      simp [χu, f6, ωu]
    cases j with
    | zero =>
      simp [MulChar.one_apply_coe]
    | succ j =>
      rw [MulChar.pow_apply' _ (Nat.succ_ne_zero j), h1, ← pow_mul, mul_comm]
  have hχ_ne_one : ∀ j ∈ Finset.Ico 1 6, χ ^ j ≠ 1 := by
    intro j hj heq
    rw [Finset.mem_Ico] at hj
    have hval := congr_arg
      (fun c : MulChar (ZMod p) ℂ => c ((e (Multiplicative.ofAdd (1 : ZMod (p - 1))) : (ZMod p)ˣ) : ZMod p)) heq
    rw [hχ_pow_unit] at hval
    have h1val : (1 : ZMod (p - 1)).val = 1 := by
      have : Fact (1 < p - 1) := ⟨by omega⟩
      exact ZMod.val_one (p - 1)
    have hne : ((e (Multiplicative.ofAdd (1 : ZMod (p - 1))) : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
    rw [h1val, mul_one, MulChar.one_apply (Ne.isUnit hne)] at hval
    exact hω_prim.pow_ne_one_of_pos_of_lt (by omega) hj.2 hval
  exact ⟨e, χ, hχ_pow_unit, hχ_ne_one⟩

private lemma sixth_power_sum_eq_gauss (p : ℕ) [Fact p.Prime] [NeZero (p - 1)]
    (h31 : 31 < p) (hp6 : p % 6 = 1)
    (ψ : AddChar (ZMod p) ℂ) (hψ_prim : ψ.IsPrimitive)
    (e : Multiplicative (ZMod (p - 1)) ≃* (ZMod p)ˣ) (χ : MulChar (ZMod p) ℂ)
    (hχ_pow : ∀ (j : ℕ) (k : ZMod (p - 1)),
      (χ ^ j) ((e (Multiplicative.ofAdd k) : (ZMod p)ˣ) : ZMod p) =
        (Complex.exp (2 * Real.pi * Complex.I / (6 : ℂ))) ^ (j * k.val))
    (t : ZMod p) (ht : t ≠ 0) :
    ∑ x : ZMod p, ψ (t * x ^ 6) = ∑ j ∈ Finset.Ico 1 6, gaussSum (χ ^ j) (ψ.mulShift t) := by
  classical
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (6 : ℂ))
  have hω_prim : IsPrimitiveRoot ω 6 := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  have hsum6 : ∑ j ∈ Finset.range 6, gaussSum (χ ^ j) (ψ.mulShift t) =
      (∑ x : ZMod p, ψ (t * x ^ 6)) - 1 := by
    have hswap : ∑ j ∈ Finset.range 6, gaussSum (χ ^ j) (ψ.mulShift t) =
        ∑ y : ZMod p, (∑ j ∈ Finset.range 6, (χ ^ j) y) * ψ (t * y) := by
      simp_rw [gaussSum, AddChar.mulShift_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hswap]
    have hsplit_y : ∑ y : ZMod p, (∑ j ∈ Finset.range 6, (χ ^ j) y) * ψ (t * y) =
        ∑ u : (ZMod p)ˣ, (∑ j ∈ Finset.range 6, (χ ^ j) (u : ZMod p)) * ψ (t * (u : ZMod p)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have hz : (∑ j ∈ Finset.range 6, (χ ^ j) (0 : ZMod p)) = 0 :=
        Finset.sum_eq_zero fun j _ => MulChar.map_zero (χ ^ j)
      rw [hz, zero_mul, zero_add]
      exact sum_zmod_erase_zero (fun y => (∑ j ∈ Finset.range 6, (χ ^ j) y) * ψ (t * y))
    rw [hsplit_y]
    let e' : ZMod (p - 1) ≃ (ZMod p)ˣ := Multiplicative.ofAdd.trans e.toEquiv
    have he_y : ∑ u : (ZMod p)ˣ, (∑ j ∈ Finset.range 6, (χ ^ j) (u : ZMod p)) * ψ (t * (u : ZMod p)) =
        ∑ k : ZMod (p - 1), (if 6 ∣ k.val then (6 : ℂ) else 0) * ψ (t * (e (Multiplicative.ofAdd k) : ZMod p)) := by
      rw [← Fintype.sum_equiv e'
          (fun k => (∑ j ∈ Finset.range 6, (χ ^ j) (e (Multiplicative.ofAdd k) : ZMod p)) * ψ (t * (e (Multiplicative.ofAdd k) : ZMod p)))
          (fun u => (∑ j ∈ Finset.range 6, (χ ^ j) (u : ZMod p)) * ψ (t * (u : ZMod p)))
          (fun _ => rfl)]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hpow6 : (ω ^ k.val) ^ 6 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hω_prim.pow_eq_one, one_pow]
      have hgeom : ∑ j ∈ Finset.range 6, (χ ^ j) (e (Multiplicative.ofAdd k) : ZMod p) =
          ∑ j ∈ Finset.range 6, (ω ^ k.val) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hχ_pow j k, ← pow_mul, mul_comm j k.val]
      rw [hgeom, geom_sum_sixth_root hpow6]
      have hiff : ω ^ k.val = 1 ↔ 6 ∣ k.val := hω_prim.pow_eq_one_iff_dvd k.val
      simp [hiff]
    rw [he_y, ← sum_sixth_zmod_mul hp6 h31 (fun k => ψ (t * (e (Multiplicative.ofAdd k) : ZMod p)))]
    have hsplit_x : (∑ x : ZMod p, ψ (t * x ^ 6)) - 1 = ∑ u : (ZMod p)ˣ, ψ (t * (u : ZMod p) ^ 6) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have h0 : ψ (t * (0 : ZMod p) ^ 6) = 1 := by simp
      rw [h0, add_sub_cancel_left]
      exact sum_zmod_erase_zero (fun x => ψ (t * x ^ 6))
    rw [hsplit_x]
    rw [← Fintype.sum_equiv e'
        (fun m => ψ (t * (e (Multiplicative.ofAdd m) : ZMod p) ^ 6))
        (fun u => ψ (t * (u : ZMod p) ^ 6))
        (fun _ => rfl)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h6m : (e (Multiplicative.ofAdd m) : (ZMod p)ˣ) ^ 6 = e (Multiplicative.ofAdd (6 * m)) := by
      rw [← map_pow]
      congr 1
      have : (Multiplicative.ofAdd m) ^ 6 = Multiplicative.ofAdd (6 • m) := (ofAdd_nsmul 6 m).symm
      rw [this, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← Units.val_pow_eq_pow_val, h6m]
  have hsplit_j : ∑ j ∈ Finset.range 6, gaussSum (χ ^ j) (ψ.mulShift t) =
      gaussSum (1 : MulChar (ZMod p) ℂ) (ψ.mulShift t) +
        ∑ j ∈ Finset.Ico 1 6, gaussSum (χ ^ j) (ψ.mulShift t) := by
    have hrange : Finset.range 6 = insert 0 (Finset.Ico 1 6) := by decide
    rw [hrange, Finset.sum_insert (by decide), pow_zero]
  have htriv : gaussSum (1 : MulChar (ZMod p) ℂ) (ψ.mulShift t) = -1 :=
    gaussSum_one_left (hψ_prim ht)
  rw [hsplit_j, htriv] at hsum6
  linear_combination -hsum6

private lemma card_sixth_pairs (p : ℕ) [Fact p.Prime] [NeZero (p - 1)]
    (h31 : 31 < p) (hp6 : p % 6 = 1)
    (e : Multiplicative (ZMod (p - 1)) ≃* (ZMod p)ˣ) :
    ∑ x : ZMod p, ∑ y : ZMod p, (if x ^ 6 = y ^ 6 then (1 : ℂ) else 0) =
      (6 * (p : ℂ) - 5) := by
  classical
  have hunit_sols : ∀ x : (ZMod p)ˣ,
      ∑ y : (ZMod p)ˣ, (if (x : ZMod p) ^ 6 = (y : ZMod p) ^ 6 then (1 : ℂ) else 0) = 6 := by
    intro x
    have hbij : ∑ y : (ZMod p)ˣ, (if (x : ZMod p) ^ 6 = (y : ZMod p) ^ 6 then (1 : ℂ) else 0) =
        ∑ w : (ZMod p)ˣ, (if (w : ZMod p) ^ 6 = 1 then (1 : ℂ) else 0) := by
      refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun y => ?_
      have hiff : (x : ZMod p) ^ 6 = (y : ZMod p) ^ 6 ↔ ((x⁻¹ * y : (ZMod p)ˣ) : ZMod p) ^ 6 = 1 := by
        rw [Units.val_mul, mul_pow]
        constructor
        · intro h
          rw [← h, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
        · intro h
          have := congr_arg (fun z => (x : ZMod p) ^ 6 * z) h
          simp only [mul_one, ← mul_assoc, ← mul_pow, ← Units.val_mul, mul_inv_cancel,
            one_mul] at this
          exact this.symm
      rw [if_congr hiff rfl rfl]
      rfl
    rw [hbij]
    let e' : ZMod (p - 1) ≃ (ZMod p)ˣ := Multiplicative.ofAdd.trans e.toEquiv
    rw [← Fintype.sum_equiv e'
        (fun m => if (e (Multiplicative.ofAdd m) : ZMod p) ^ 6 = 1 then (1 : ℂ) else 0)
        (fun w => if (w : ZMod p) ^ 6 = 1 then (1 : ℂ) else 0)
        (fun _ => rfl)]
    have hiff : ∀ m : ZMod (p - 1), ((e (Multiplicative.ofAdd m) : ZMod p) ^ 6 = 1) ↔ (6 * m = 0) := by
      intro m
      have h6m : (e (Multiplicative.ofAdd m) : (ZMod p)ˣ) ^ 6 = e (Multiplicative.ofAdd (6 * m)) := by
        rw [← map_pow]
        congr 1
        have : (Multiplicative.ofAdd m) ^ 6 = Multiplicative.ofAdd (6 • m) := (ofAdd_nsmul 6 m).symm
        rw [this, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← Units.val_pow_eq_pow_val, h6m, Units.val_eq_one]
      constructor
      · intro h
        have he1 : e (Multiplicative.ofAdd (6 * m)) = e (Multiplicative.ofAdd 0) := by
          simpa using h
        exact Multiplicative.ofAdd.injective (e.injective he1)
      · intro h
        rw [h]
        simp
    simp_rw [hiff]
    have hstep := sum_sixth_zmod_mul hp6 h31 (fun k => if k = 0 then (1 : ℂ) else 0)
    rw [hstep, Finset.sum_eq_single (0 : ZMod (p - 1))]
    · simp
    · intro k _ hk; simp [hk]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have hx0 : ∑ y : ZMod p, (if (0 : ZMod p) ^ 6 = y ^ 6 then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp
    · intro y _ hy
      have : y ^ 6 ≠ 0 := pow_ne_zero 6 hy
      simp [this.symm]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hx0]
  have hrest : ∑ x ∈ Finset.univ.erase (0 : ZMod p),
      ∑ y : ZMod p, (if x ^ 6 = y ^ 6 then (1 : ℂ) else 0) = 6 * ((p : ℂ) - 1) := by
    have hterm : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
        ∑ y : ZMod p, (if x ^ 6 = y ^ 6 then (1 : ℂ) else 0) = 6 := by
      intro x hx
      have hxne : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have hy0 : (if x ^ 6 = (0 : ZMod p) ^ 6 then (1 : ℂ) else 0) = 0 := by
        have : x ^ 6 ≠ 0 := pow_ne_zero 6 hxne
        simp [this]
      rw [hy0, zero_add]
      rw [sum_zmod_erase_zero (fun y => if x ^ 6 = y ^ 6 then (1 : ℂ) else 0)]
      exact hunit_sols (Units.mk0 x hxne)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    ring
  rw [hrest]
  ring

private lemma no_missing_of_large_mod6_one (p : ℕ) [hp : Fact p.Prime]
    (h625 : 625 < p) (h6 : p % 6 = 1) :
    ¬ OMA.S_oeis_a289740.HasMissingResidue p := by
  classical
  have h31 : 31 < p := by omega
  have : NeZero (p - 1) := ⟨by omega⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ_prim : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  let ψ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hζ_prim.pow_eq_one
  have hψ_prim : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ_prim
  have hψ_norm : ∀ x : ZMod p, ‖ψ x‖ = 1 := by
    intro x
    show ‖ζ ^ x.val‖ = 1
    rw [norm_pow, norm_exp_two_pi_I_div, one_pow]
  obtain ⟨e, χ, hχ_pow, hχ_ne_one⟩ := exists_units_iso_and_char p h31 h6
  let S : ZMod p → ℂ := fun t => ∑ x : ZMod p, ψ (t * x ^ 6)
  have hS_bound : ∀ t : ZMod p, t ≠ 0 → ‖S t‖ ≤ 5 * Real.sqrt (p : ℝ) := by
    intro t ht
    show ‖∑ x : ZMod p, ψ (t * x ^ 6)‖ ≤ 5 * Real.sqrt (p : ℝ)
    rw [sixth_power_sum_eq_gauss p h31 h6 ψ hψ_prim e χ hχ_pow t ht]
    have hprim_t : (ψ.mulShift t).IsPrimitive := AddChar.IsPrimitive.of_ne_one (hψ_prim ht)
    have hterm : ∀ j ∈ Finset.Ico 1 6, ‖gaussSum (χ ^ j) (ψ.mulShift t)‖ = Real.sqrt (p : ℝ) := by
      intro j hj
      have hne1 : χ ^ j ≠ 1 := hχ_ne_one j hj
      have hmul := gaussSum_mul_gaussSum_eq_card hne1 hprim_t
      rw [← star_gaussSum_eq, ZMod.card] at hmul
      have hnorm_sq : ((‖gaussSum (χ ^ j) (ψ.mulShift t)‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        simpa [Complex.star_def] using hmul
      have hreal : ‖gaussSum (χ ^ j) (ψ.mulShift t)‖ ^ 2 = (p : ℝ) := by
        exact_mod_cast hnorm_sq
      rw [← hreal, Real.sqrt_sq (norm_nonneg _)]
    calc
      ‖∑ j ∈ Finset.Ico 1 6, gaussSum (χ ^ j) (ψ.mulShift t)‖
          ≤ ∑ j ∈ Finset.Ico 1 6, ‖gaussSum (χ ^ j) (ψ.mulShift t)‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Finset.Ico 1 6, Real.sqrt (p : ℝ) := Finset.sum_congr rfl hterm
      _ = 5 * Real.sqrt (p : ℝ) := by
        rw [Finset.sum_const, show (Finset.Ico 1 6).card = 5 by decide, nsmul_eq_mul, Nat.cast_ofNat]
  have hparseval : ∑ t ∈ Finset.univ.erase (0 : ZMod p), ‖S t‖ ^ 2 = 5 * (p : ℝ) * ((p : ℝ) - 1) := by
    have htotal : ∑ t : ZMod p, S t * star (S t) = (p : ℂ) * (6 * (p : ℂ) - 5) := by
      have hstar : ∀ t : ZMod p, star (S t) = ∑ y : ZMod p, ψ (-(t * y ^ 6)) := by
        intro t
        simp only [S, map_sum, ← starRingEnd_apply]
        refine Finset.sum_congr rfl fun y _ => (AddChar.map_neg_eq_conj ψ _).symm
      calc
        ∑ t : ZMod p, S t * star (S t)
            = ∑ t : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p, ψ (t * (x ^ 6 - y ^ 6)) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [hstar t]
              dsimp only [S]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← AddChar.map_add_eq_mul]
              congr 1
              ring
        _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ t : ZMod p, ψ (t * (x ^ 6 - y ^ 6)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ y : ZMod p, (if x ^ 6 = y ^ 6 then (p : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [AddChar.sum_mulShift _ hψ_prim, ZMod.card]
              simp [sub_eq_zero]
        _ = (p : ℂ) * ∑ x : ZMod p, ∑ y : ZMod p, (if x ^ 6 = y ^ 6 then (1 : ℂ) else 0) := by
              simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
        _ = (p : ℂ) * (6 * (p : ℂ) - 5) := by rw [card_sixth_pairs p h31 h6 e]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at htotal
    have hS0 : S 0 = (p : ℂ) := by simp [S, ZMod.card]
    have h0term : S 0 * star (S 0) = (p : ℂ) ^ 2 := by rw [hS0]; simp [sq]
    rw [h0term] at htotal
    have hterm_norm : ∀ t : ZMod p, S t * star (S t) = ((‖S t‖ ^ 2 : ℝ) : ℂ) := by
      intro t
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hterm_norm] at htotal
    have herase_c : ((∑ t ∈ Finset.univ.erase (0 : ZMod p), ‖S t‖ ^ 2 : ℝ) : ℂ) =
        ((5 * (p : ℝ) * ((p : ℝ) - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hrhs : ((5 * (p : ℝ) * ((p : ℝ) - 1) : ℝ) : ℂ) =
          (p : ℂ) * (6 * (p : ℂ) - 5) - (p : ℂ) ^ 2 := by
        push_cast
        ring
      rw [hrhs]
      linear_combination htotal
    exact Complex.ofReal_injective herase_c
  rintro ⟨r, hr⟩
  have hzero : ∑ t : ZMod p, ψ (-(t * r)) * (S t) ^ 3 = 0 := by
    have hexpand : ∑ t : ZMod p, ψ (-(t * r)) * (S t) ^ 3 =
        ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
          ∑ t : ZMod p, ψ (t * (a ^ 6 + b ^ 6 + c ^ 6 - r)) := by
      have hcub : ∀ t : ZMod p, ψ (-(t * r)) * (S t) ^ 3 =
          ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, ψ (t * (a ^ 6 + b ^ 6 + c ^ 6 - r)) := by
        intro t
        have hpow3 : (S t) ^ 3 = S t * S t * S t := by ring
        rw [hpow3]
        simp only [S, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp_rw [hcub]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    rw [hexpand]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    rw [AddChar.sum_mulShift _ hψ_prim]
    have hne : a ^ 6 + b ^ 6 + c ^ 6 - r ≠ 0 := fun h => hr ⟨a, b, c, sub_eq_zero.mp h⟩
    simp [hne]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hzero
  have hS0 : S 0 = (p : ℂ) := by simp [S, ZMod.card]
  have h0val : ψ (-((0 : ZMod p) * r)) * (S 0) ^ 3 = (p : ℂ) ^ 3 := by simp [hS0]
  rw [h0val] at hzero
  have heq_neg : ((p : ℂ) ^ 3) = - ∑ t ∈ Finset.univ.erase (0 : ZMod p), ψ (-(t * r)) * (S t) ^ 3 := by
    linear_combination hzero
  have hnorm_le : (p : ℝ) ^ 3 ≤ 25 * Real.sqrt (p : ℝ) * (p : ℝ) * ((p : ℝ) - 1) := by
    have h1 : (p : ℝ) ^ 3 = ‖(p : ℂ) ^ 3‖ := by rw [norm_pow, Complex.norm_natCast]
    rw [h1, heq_neg, norm_neg]
    calc
      ‖∑ t ∈ Finset.univ.erase (0 : ZMod p), ψ (-(t * r)) * (S t) ^ 3‖
          ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p), ‖ψ (-(t * r)) * (S t) ^ 3‖ := norm_sum_le _ _
      _ = ∑ t ∈ Finset.univ.erase (0 : ZMod p), ‖S t‖ * ‖S t‖ ^ 2 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [norm_mul, hψ_norm, one_mul, norm_pow]
            ring
      _ ≤ ∑ t ∈ Finset.univ.erase (0 : ZMod p), (5 * Real.sqrt (p : ℝ)) * ‖S t‖ ^ 2 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
            exact mul_le_mul_of_nonneg_right (hS_bound t ht0) (sq_nonneg _)
      _ = (5 * Real.sqrt (p : ℝ)) * ∑ t ∈ Finset.univ.erase (0 : ZMod p), ‖S t‖ ^ 2 := by
            rw [← Finset.mul_sum]
      _ = 25 * Real.sqrt (p : ℝ) * (p : ℝ) * ((p : ℝ) - 1) := by
            rw [hparseval]
            ring
  have hp_real : (625 : ℝ) < (p : ℝ) := by exact_mod_cast h625
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqrt_sq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hle_p3 : (p : ℝ) ^ 3 ≤ 25 * Real.sqrt (p : ℝ) * (p : ℝ) ^ 2 := by
    have h1 : 25 * Real.sqrt (p : ℝ) * (p : ℝ) * ((p : ℝ) - 1) ≤
        25 * Real.sqrt (p : ℝ) * (p : ℝ) * (p : ℝ) := by
      have hfac : 0 ≤ 25 * Real.sqrt (p : ℝ) * (p : ℝ) := by positivity
      nlinarith
    nlinarith
  have hp_le_25sqrt : (p : ℝ) ≤ 25 * Real.sqrt (p : ℝ) := by
    have hmul : (p : ℝ) * (p : ℝ) ^ 2 ≤ (25 * Real.sqrt (p : ℝ)) * (p : ℝ) ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hp_pos)
  have hp_le_625 : (p : ℝ) ≤ 625 := by
    nlinarith
  linarith

end A289740Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a289740.main := by
  refine ⟨⟨A289740Proof.thirtyone_prime, A289740Proof.thirtyone_has_missing⟩, ?_⟩
  rintro p ⟨hp, hmiss⟩
  by_contra hgt
  push Not at hgt
  have : Fact p.Prime := ⟨hp⟩
  by_cases h6 : p % 6 = 1
  · by_cases h625 : p ≤ 625
    · exact A289740Proof.no_missing_of_small_mod6_one p hgt h625 h6 hmiss
    · exact A289740Proof.no_missing_of_large_mod6_one p (by omega) h6 hmiss
  · exact A289740Proof.no_missing_of_mod6_ne_one p hgt h6 hmiss
