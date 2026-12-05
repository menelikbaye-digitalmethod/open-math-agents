import OMAReductions.R_Erdos940_erdos_940_variants_large_integers_R1_H2_R1
import Mathlib
-- Erdos940.erdos_940.variants.large_integers.R1.H2.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- Credit: @kumagi

/-!
The quadratic character of modulus 4D is constructed from the Jacobi symbol.
Nonprincipality follows from prescribed quadratic signs. The proof bounds the
L-series by summation by parts and removes the smoothing using the factorial
bound for the weighted prime harmonic sum.

This proves the rational component of Equation (10) in
https://erdosproblems.ai/wiki/research/erdos_940/quartic_euler_majorant
-/

namespace Erdos940RationalPrimes

open Filter Set ArithmeticFunction vonMangoldt
open scoped Topology

private theorem scaled_log_over_rpow_le {n : ℕ} (hn : 0 < n) {x : ℝ} :
    ((x-1) * Real.log (n : ℝ)) / (n : ℝ)^x ≤ 1 / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ)^x = n * Real.exp ((x-1) * Real.log (n : ℝ)) := by
    conv_lhs => rw [show x = 1+(x-1) by ring, Real.rpow_add hnR, Real.rpow_one,
      Real.rpow_def_of_pos hnR, mul_comm (Real.log _)]
  rw [he]
  apply (div_le_div_iff₀ (mul_pos hnR (Real.exp_pos _)) hnR).mpr
  set t := (x-1) * Real.log (n : ℝ)
  have ht : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  calc
    _ = (n : ℝ) * t := by ring
    _ ≤ (n : ℝ) * Real.exp t := mul_le_mul_of_nonneg_left ht hnR.le
    _ = _ := by simp

/-- Reciprocal primes diverge in every invertible residue class. The
simple pole of the von Mangoldt series supplies the lower bound. -/
theorem not_summable_primes_in_class {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun p : {p : ℕ // p.Prime ∧ (p : ZMod q) = a} => (1 : ℝ) / p.val) := by
  classical
  intro hS
  let P : Set ℕ := {p | p.Prime ∧ (p : ZMod q) = a}
  let W (n : ℕ) : ℝ := P.indicator (fun n => (1 : ℝ)/n) n +
    (if n.Prime then 0 else residueClass a n)/n
  have hw1 : Summable (P.indicator (fun n => (1 : ℝ)/n)) :=
    (summable_subtype_iff_indicator (s := P)).mp hS
  have hW : Summable W := hw1.add (summable_residueClass_non_primes_div a)
  let F (x : ℝ) (n : ℕ) : ℝ := (x-1) * (residueClass a n / (n : ℝ)^x)
  have hOne : Tendsto (fun x : ℝ => x-1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
      continuous_id.continuousWithinAt
    simpa only [sub_self] using ht.sub_const (1 : ℝ)
  have hPoint (n : ℕ) : Tendsto (fun x : ℝ => F x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    by_cases hn : n = 0
    · subst n
      simp [F, residueClass]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hDen : Continuous (fun x : ℝ => (n : ℝ)^x) := Real.continuous_const_rpow (by positivity)
    have hct : Tendsto (fun x : ℝ => residueClass a n / (n : ℝ)^x) (𝓝[>] (1 : ℝ))
        (𝓝 (residueClass a n / (n : ℝ)^ (1 : ℝ))) :=
      tendsto_const_nhds.div hDen.continuousAt.continuousWithinAt (Real.rpow_pos_of_pos hnR _).ne'
    simpa only [F, zero_mul] using hOne.mul hct
  have hNear : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), x ∈ Ioc (1 : ℝ) 2 :=
    Ioc_mem_nhdsGT (by norm_num)
  have hMajor : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), ∀ n : ℕ, ‖F x n‖ ≤ W n := by
    filter_upwards [hNear] with x hx n
    have hnon : 0 ≤ F x n := mul_nonneg (sub_nonneg.mpr hx.1.le)
      (div_nonneg (residueClass_nonneg a n) (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    by_cases hn : n.Prime
    · by_cases hres : (n : ZMod q) = a
      · have hin : n ∈ P := ⟨hn,hres⟩
        have hr : residueClass a n = Real.log n := by
          simp [residueClass, hres, vonMangoldt_apply_prime hn]
        simp only [W, indicator_of_mem hin, if_pos hn, zero_div, add_zero, F, hr, ← mul_div_assoc]
        exact scaled_log_over_rpow_le hn.pos
      · have hnot : n ∉ P := fun h => hres h.2
        have hr : residueClass a n = 0 := by
          simp [residueClass, hres]
        simp [W, F, indicator_of_notMem hnot, hn, hr]
    · have hnot : n ∉ P := fun h => hn h.1
      simp only [W, indicator_of_notMem hnot, if_neg hn, zero_add]
      by_cases h0 : n = 0
      · subst n
        simp [residueClass, F]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hnR : (0 : ℝ) < n := by linarith
      have hPow : (n : ℝ) ≤ (n : ℝ)^x := by
        nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 hx.1.le
      calc
        _ ≤ 1 * (residueClass a n / (n : ℝ)^x) := mul_le_mul_of_nonneg_right
          (by linarith [hx.2]) (div_nonneg (residueClass_nonneg a n) (by positivity))
        _ ≤ _ := by
          rw [one_mul]
          exact div_le_div_of_nonneg_left (residueClass_nonneg a n) hnR hPow
  have hSum : Tendsto (fun x : ℝ => ∑' n, F x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hW hPoint hMajor
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hcompare : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
      (q.totient : ℝ)⁻¹ - C*(x-1) ≤ ∑' n, F x n := by
    filter_upwards [hNear] with x hx
    have hx0 : 0 < x-1 := sub_pos.mpr hx.1
    have hm := mul_le_mul_of_nonneg_left (hC hx) hx0.le
    rw [mul_sub, mul_div_cancel₀ _ hx0.ne', ← tsum_mul_left] at hm
    simpa only [F, mul_comm C] using hm
  have hlim : Tendsto (fun x : ℝ => (q.totient : ℝ)⁻¹ - C*(x-1))
      (𝓝[>] (1 : ℝ)) (𝓝 ((q.totient : ℝ)⁻¹)) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hOne.const_mul C)
  have hzero := le_of_tendsto_of_tendsto hlim hSum hcompare
  exact (not_le_of_gt (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero))) hzero

end Erdos940RationalPrimes



namespace Erdos940RationalPrimes

open Finset ZMod

/-- A nonnegative solution of any finite, pairwise coprime CRT system. -/
theorem assemble_congruences {ι : Type} (S : Finset ι) (m r : ι → ℕ)
    (hm : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m i).Coprime (m j)) :
    ∃ a : ℕ, ∀ i ∈ S, a ≡ r i [MOD m i] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun i hi => (Finset.notMem_empty i hi).elim⟩
  | insert i S hi ih =>
    have hSub : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → (m j).Coprime (m k) :=
      fun j hj k hk hne => hm j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hne
    obtain ⟨a,ha⟩ := ih hSub
    have hcop : (m i).Coprime (∏ j ∈ S, m j) :=
      Nat.Coprime.prod_right fun j hj => hm i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun h => hi (h ▸ hj))
    let A := Nat.chineseRemainder hcop (r i) a
    refine ⟨A.val, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact A.property.1
    · exact (A.property.2.of_dvd (Finset.dvd_prod_of_mem m hj)).trans (ha j hj)

def signInt (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private theorem exists_local_symbol {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ a : ℕ, ¬p ∣ a ∧ quadraticChar (ZMod p) (a : ZMod p) = s := by
  let : Fact p.Prime := ⟨hp⟩
  rcases hs with rfl | rfl
  · exact ⟨1, hp.not_dvd_one, by simp⟩
  · obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ringChar_zmod_n])
    have h0 : a ≠ 0 := fun h => by simp [h] at ha
    refine ⟨a.val, ?_, by simpa only [ZMod.natCast_zmod_val] using ha⟩
    intro hd
    apply h0
    rw [← ZMod.natCast_zmod_val a]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hd

private def eightResidue (P : Finset ℕ) (s : P → ZMod 2) : ℕ :=
  if h : 2 ∈ P then (if s ⟨2,h⟩ = 0 then 7 else 3) else 7

private theorem eightResidue_cases (P : Finset ℕ) (s : P → ZMod 2) :
    eightResidue P s = 7 ∨ eightResidue P s = 3 := by
  unfold eightResidue
  split
  · split <;> simp
  · simp

/-- Every prescribed system of quadratic symbols on finitely many rational
primes occurs in an invertible residue class of primes p = 3 mod 4. -/
theorem exists_class_for_symbols (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) (s : P → ZMod 2) :
    ∃ (M : ℕ) (u : ZMod M), 0 < M ∧ IsUnit u ∧
      ∀ (p : ℕ) (hp : p.Prime), (p : ZMod M) = u →
        p % 4 = 3 ∧ ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l) := by
  classical
  let Q := (Finset.univ : Finset P).filter (fun p => p.val ≠ 2)
  let m : P → ℕ := Subtype.val
  let sym (l : P) := if l.val % 4 = 1 then signInt (s l) else -signInt (s l)
  have hs (l : P) : sym l = 1 ∨ sym l = -1 := by
    unfold sym signInt
    split <;> split <;> norm_num
  have choose_r (l : P) : ∃ r : ℕ, l ∈ Q →
      (letI : Fact l.val.Prime := ⟨hP l.val l.property⟩
       ¬ l.val ∣ r ∧ quadraticChar (ZMod l.val) (r : ZMod l.val) = sym l) := by
    by_cases hq : l ∈ Q
    · have hn : l.val ≠ 2 := (Finset.mem_filter.mp hq).2
      obtain ⟨r,hr⟩ := exists_local_symbol (hP l.val l.property) hn (hs l)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨1, fun h => (hq h).elim⟩
  choose r hr using choose_r
  obtain ⟨v,hv⟩ := assemble_congruences Q m r (by
    intro i _ j _ hne
    have hi := hP i.val i.property
    have hj := hP j.val j.property
    exact hi.coprime_iff_not_dvd.mpr
      (fun hd => hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hi hj).mp hd))))
  let L := ∏ l ∈ Q, m l
  have hL : 0 < L := Finset.prod_pos fun l _ => (hP l.val l.property).pos
  have h8 : (8 : ℕ).Coprime L := by
    apply Nat.Coprime.prod_right
    intro l hl
    have hprime := hP l.val l.property
    have hn := (Finset.mem_filter.mp hl).2
    rw [show (8 : ℕ) = 2^3 by decide]
    apply Nat.Coprime.pow_left
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hn (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm)))
  let r8 := eightResidue P s
  let A := Nat.chineseRemainder h8 r8 v
  let M := 8*L
  have hM : 0 < M := Nat.mul_pos (by decide) hL
  have hmod8 (p : ℕ) (hp : p ≡ A.val [MOD M]) : p % 8 = r8 := by
    have hsmall := (hp.of_dvd (dvd_mul_right 8 L)).trans A.property.1
    have hlt : r8 < 8 := (eightResidue_cases P s).elim (fun h => by change r8 = _ at h; omega) (fun h => by change r8 = _ at h; omega)
    exact (show p % 8 = r8 % 8 from hsmall).trans (Nat.mod_eq_of_lt hlt)
  have hmodl (p : ℕ) (hp : p ≡ A.val [MOD M]) (l : P) (hl : l ∈ Q) :
      (p : ZMod l.val) = (r l : ZMod l.val) := by
    have hD : l.val ∣ L := Finset.dvd_prod_of_mem m hl
    have h₁ : p ≡ A.val [MOD l.val] := hp.of_dvd (hD.trans (dvd_mul_left L 8))
    have h₂ : A.val ≡ v [MOD l.val] := A.property.2.of_dvd hD
    exact (ZMod.natCast_eq_natCast_iff p (r l) l.val).mpr (h₁.trans (h₂.trans (hv l hl)))
  have hUnit : IsUnit (A.val : ZMod M) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    have ha8 := hmod8 A.val Nat.ModEq.rfl
    have hOdd : ¬ 2 ∣ A.val := by
      rcases eightResidue_cases P s with h | h <;> change r8 = _ at h <;> omega
    have hc2 : A.val.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hOdd).symm
    have hct : A.val.Coprime L := Nat.Coprime.prod_right fun l hl => by
      have hn : ¬ l.val ∣ A.val := by
        intro hD
        have hz : (A.val : ZMod l.val) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hD
        rw [hmodl A.val Nat.ModEq.rfl l hl] at hz
        exact (hr l hl).1 ((ZMod.natCast_eq_zero_iff _ _).1 hz)
      exact ((hP l.val l.property).coprime_iff_not_dvd.mpr hn).symm
    exact (show A.val.Coprime 8 from by
      exact hc2.pow_right 3).mul_right hct
  refine ⟨M, (A.val : ZMod M), hM, hUnit, ?_⟩
  intro p hp he
  let : Fact p.Prime := ⟨hp⟩
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  have hp8 := hmod8 p hmod
  have h3 : p % 4 = 3 := by
    rcases eightResidue_cases P s with h | h <;> change r8 = _ at h <;> omega
  have hp2 : p ≠ 2 := by omega
  refine ⟨h3, fun l => ?_⟩
  by_cases hl2 : l.val = 2
  · have hmem : 2 ∈ P := hl2 ▸ l.property
    have hl : l = ⟨2,hmem⟩ := Subtype.ext hl2
    subst l
    change legendreSym p 2 = signInt (s ⟨2,hmem⟩)
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, hp8]
    have hodd : p%2 ≠ 0 := by omega
    rw [if_neg hodd]
    by_cases he : s ⟨2,hmem⟩ = 0
    · simp [r8, eightResidue, hmem, signInt, he]
    · simp [r8, eightResidue, hmem, signInt, he]
  · have hl : l ∈ Q := mem_filter.mpr ⟨mem_univ _, hl2⟩
    let : Fact l.val.Prime := ⟨hP l.val l.property⟩
    have hLQ : legendreSym l.val (p : ℤ) = sym l := by
      change quadraticChar (ZMod l.val) ((p : ℤ) : ZMod l.val) = _
      rw [Int.cast_natCast, hmodl p hmod l hl]
      exact (hr l hl).2
    by_cases hl1 : l.val%4 = 1
    · rw [legendreSym.quadratic_reciprocity_one_mod_four hl1 hp2, hLQ]
      exact if_pos hl1
    · have hlodd := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hl2
      have hl3 : l.val%4=3 := by omega
      rw [legendreSym.quadratic_reciprocity_three_mod_four hl3 h3, hLQ]
      simp [sym, hl1]

/-- Primes realizing any such finite list of quadratic symbols have divergent
reciprocal sum. -/
theorem not_summable_symbol_primes (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) (s : P → ZMod 2) :
    ¬ Summable (fun p : {p : ℕ // ∃ hp : p.Prime, p%4=3 ∧
      ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l)} => (1 : ℝ)/p.val) := by
  intro h
  obtain ⟨M,u,hM,hu,hSymbols⟩ := exists_class_for_symbols P hP s
  let : NeZero M := ⟨hM.ne'⟩
  let f (p : {p : ℕ // p.Prime ∧ (p : ZMod M) = u}) :
      {p : ℕ // ∃ hp : p.Prime, p%4=3 ∧
        ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l)} :=
    ⟨p.val, ⟨p.property.1, hSymbols p.val p.property.1 p.property.2⟩⟩
  apply not_summable_primes_in_class u hu
  exact h.comp_injective (i := f) (fun _ _ h => Subtype.ext (congrArg (fun q => q.val) h))

end Erdos940RationalPrimes


namespace Erdos940RationalBias

open Finset

private def sign (t : ZMod 2) : ℝ := if t = 0 then 1 else -1

private theorem sign_zero : sign 0 = 1 := by simp [sign]

private theorem sign_one : sign 1 = -1 := by simp [sign]

private theorem two_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem one_add_one_two : (1 : ZMod 2) + 1 = 0 := by decide

private theorem sign_add (s t : ZMod 2) : sign (s+t) = sign s * sign t := by
  rcases two_cases s with rfl | rfl <;> rcases two_cases t with rfl | rfl <;>
    simp [sign_zero, sign_one, one_add_one_two]

/-- The real quadratic character indexed by a parity vector. -/
def character {ι : Type} [Fintype ι] (a b : ι → ZMod 2) : ℝ :=
  sign (∑ i, a i * b i)

theorem abs_character {ι : Type} [Fintype ι] (a b : ι → ZMod 2) :
    |character a b| = 1 := by
  unfold character sign
  split <;> norm_num

theorem character_add_left {ι : Type} [Fintype ι] (a b g : ι → ZMod 2) :
    character (a+b) g = character a g * character b g := by
  simp only [character, Pi.add_apply, add_mul, Finset.sum_add_distrib, sign_add]

theorem character_add_right {ι : Type} [Fintype ι] (a b g : ι → ZMod 2) :
    character a (b+g) = character a b * character a g := by
  simp only [character, Pi.add_apply, mul_add, Finset.sum_add_distrib, sign_add]

private theorem character_sum {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ZMod 2) :
    ∑ g, character a g = if a = 0 then (Fintype.card (ι → ZMod 2) : ℝ) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, character, sign_zero]
  rw [if_neg ha]
  have hOne : ∃ i, a i ≠ 0 := by
    by_contra! hh
    apply ha
    funext i
    exact hh i
  obtain ⟨j,hj⟩ := hOne
  let e : ι → ZMod 2 := fun i => if i = j then 1 else 0
  have hj1 : a j = 1 := (two_cases (a j)).resolve_left hj
  have he : character a e = -1 := by
    unfold character
    have hsum : (∑ i, a i * e i) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [e, hj1]
      · intro i _ hn
        simp [e, hn]
      · simp
    rw [hsum, sign_one]
  have hshift := Fintype.sum_equiv (Equiv.addLeft e)
    (fun g => character a (e+g)) (character a) (fun _ => rfl)
  have hneg : ∑ g, character a (e+g) = -(∑ g, character a g) := by
    simp only [character_add_right, he, neg_one_mul, sum_neg_distrib]
  change (∑ g, character a (e+g)) = ∑ g, character a g at hshift
  rw [hneg] at hshift
  linarith

private theorem add_eq_zero_iff_eq {ι : Type} (a b : ι → ZMod 2) :
    a+b=0 ↔ a=b := by
  constructor
  · intro h
    funext i
    have hi := congrArg (fun f : ι → ZMod 2 => f i) h
    change a i + b i = 0 at hi
    rcases two_cases (a i) with hA | hA <;> rcases two_cases (b i) with hB | hB <;>
      simp [hA, hB] at hi ⊢
  · rintro rfl
    funext i
    change a i + a i = 0
    rcases two_cases (a i) with h | h <;> simp [h, one_add_one_two]

theorem orthogonality {ι : Type} [Fintype ι] [DecidableEq ι]
    (a b : ι → ZMod 2) :
    (∑ g, character a g * character b g) =
      if a = b then (Fintype.card (ι → ZMod 2) : ℝ) else 0 := by
  simp only [← character_add_left, character_sum, add_eq_zero_iff_eq]

noncomputable def bias {ι : Type} [Fintype ι] (S : Finset (ι → ZMod 2))
    (c : (ι → ZMod 2) → ℝ) (g : ι → ZMod 2) : ℝ :=
  1 - ∑ a ∈ S, c a * character a g

end Erdos940RationalBias


namespace Erdos940RationalPrimes

open Finset Filter Set Erdos940RationalBias

/-- Arithmetic condition defining a band of primes with the same character pattern. -/
def realizes (P : Finset ℕ) (s : P → ZMod 2) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, p % 4 = 3 ∧
    ∀ l : P, @legendreSym p ⟨hp⟩ (l.val : ℤ) = signInt (s l)

end Erdos940RationalPrimes

namespace Erdos940RationalPrimes

open Finset Erdos940RationalBias

private theorem signInt_mul (s t : ZMod 2) : signInt (s + t) = signInt s * signInt t := by
  rcases Erdos940RationalBias.two_cases s with rfl | rfl <;>
    rcases Erdos940RationalBias.two_cases t with rfl | rfl <;>
    simp [signInt, Erdos940RationalBias.one_add_one_two]

private theorem signInt_nsmul (n : ℕ) (s : ZMod 2) :
    signInt ((n : ZMod 2) * s) = (signInt s)^n := by
  induction n with
  | zero => simp [signInt]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, signInt_mul, ih, pow_succ]

private theorem signInt_sum {ι : Type} (S : Finset ι) (f : ι → ZMod 2) :
    signInt (∑ i ∈ S, f i) = ∏ i ∈ S, signInt (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [signInt]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, signInt_mul, ih]

/-- The parity vector of the prime exponents of a positive coefficient product. -/
def parity (P : Finset ℕ) (D : ℕ) (l : P) : ZMod 2 := D.factorization l.val

private theorem factorization_over {P : Finset ℕ} {D : ℕ} (hD : D ≠ 0)
    (hP : D.primeFactors ⊆ P) : D = ∏ l : P, l.val ^ D.factorization l.val := by
  calc
    D = ∏ l ∈ D.primeFactors, l ^ D.factorization l := Nat.prod_primeFactors_pow_factorization hD
    _ = ∏ l ∈ P, l ^ D.factorization l := by
      apply Finset.prod_subset hP
      intro l _ hl
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hl
      rw [hl, pow_zero]
    _ = _ := by simp

theorem parity_ne_zero {P : Finset ℕ} {D : ℕ} (hD : D ≠ 0)
    (hP : D.primeFactors ⊆ P) (hn : ¬ IsSquare D) : parity P D ≠ 0 := by
  intro h
  apply hn
  refine ⟨∏ l : P, l.val ^ (D.factorization l.val / 2), ?_⟩
  rw [← pow_two, ← Finset.prod_pow]
  calc
    D = ∏ l : P, l.val ^ D.factorization l.val := factorization_over hD hP
    _ = _ := by
      apply Finset.prod_congr rfl
      intro l _
      have he : (D.factorization l.val : ZMod 2) = 0 := congrFun h l
      obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff (D.factorization l.val) 2).mp he
      rw [← pow_mul]
      congr 1
      omega

theorem legendre_product_of_realizes {P : Finset ℕ} {D p : ℕ} (hD : D ≠ 0)
    (hP : D.primeFactors ⊆ P) [Fact p.Prime] {s : P → ZMod 2}
    (hs : realizes P s p) :
    (legendreSym p (D : ℤ) : ℝ) = character (parity P D) s := by
  obtain ⟨hp,_,hs⟩ := hs
  have hDProd : (D : ℤ) = ∏ l : P, (l.val : ℤ) ^ D.factorization l.val := by
    exact_mod_cast factorization_over hD hP
  have hInt : legendreSym p (D : ℤ) = signInt (∑ l : P, parity P D l * s l) := by
    rw [hDProd, signInt_sum]
    change (legendreSym.hom p) (∏ l : P, (l.val : ℤ)^D.factorization l.val) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro l _
    rw [map_pow, parity, signInt_nsmul]
    exact congrArg (fun j : ℤ => j ^ D.factorization l.val) (hs l)
  rw [hInt]
  unfold character signInt Erdos940RationalBias.sign
  split <;> norm_num

end Erdos940RationalPrimes


namespace Erdos940RationalQuadratic

open Finset Erdos940RationalPrimes Erdos940RationalBias

private def jacobiOfNat (D n : ℕ) : ℤ :=
  if Odd n then jacobiSym (D : ℤ) n else 0

private theorem jacobiOfNat_mod (D n : ℕ) : jacobiOfNat D (n % (4*D)) = jacobiOfNat D n := by
  have h2 : 2 ∣ 4*D := ⟨2*D,by ring⟩
  have hOdd : Odd (n % (4*D)) ↔ Odd n := by
    simp only [Nat.odd_iff, Nat.mod_mod_of_dvd _ h2]
  unfold jacobiOfNat
  by_cases hn : Odd n
  · rw [if_pos (hOdd.mpr hn),if_pos hn]
    exact (jacobiSym.mod_right' D hn).symm
  · rw [if_neg (fun h => hn (hOdd.mp h)),if_neg hn]

private theorem jacobiOfNat_mul (D a b : ℕ) :
    jacobiOfNat D (a*b) = jacobiOfNat D a * jacobiOfNat D b := by
  unfold jacobiOfNat
  by_cases ha : Odd a <;> by_cases hb : Odd b
  · simp only [Nat.odd_mul,ha,hb,and_self,if_true]
    exact jacobiSym.mul_right' _ ha.pos.ne' hb.pos.ne'
  · simp [Nat.odd_mul,ha,hb]
  · simp [Nat.odd_mul,ha,hb]
  · simp [Nat.odd_mul,ha,hb]

private theorem jacobiOfNat_eq_zero_of_not_coprime {D n : ℕ} (h : ¬n.Coprime (4*D)) :
    jacobiOfNat D n = 0 := by
  by_cases hn : Odd n
  · have hn4 : n.Coprime 4 := by
      have hn2 : n.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hn))).symm
      exact (show n.Coprime (2^2) from hn2.pow_right 2)
    have hD' : ¬ n.Coprime D := fun hc => h (hn4.mul_right hc)
    let : NeZero n := ⟨hn.pos.ne'⟩
    unfold jacobiOfNat
    rw [if_pos hn,jacobiSym.eq_zero_iff_not_coprime,Int.gcd_natCast_natCast,Nat.gcd_comm]
    exact hD'
  · simp [jacobiOfNat,hn]

/-- Jacobi's symbol, extended by zero on even integers, is the rational
quadratic character of the presented modulus 4D. -/
def presentedCharacter (D : ℕ) (hD : 0 < D) : MulChar (ZMod (4*D)) ℤ where
  toFun x := jacobiOfNat D x.val
  map_one' := by
    have hlt : 1 < 4*D := by omega
    have hEq : (1 : ZMod (4*D)).val = 1 := by
      rw [← Nat.cast_one,ZMod.val_natCast,Nat.mod_eq_of_lt hlt]
    simp [hEq,jacobiOfNat]
  map_mul' a b := by
    have hM : NeZero (4*D) := ⟨by omega⟩
    have hEq : (a*b).val = (a.val*b.val)%(4*D) := by
      calc
        _ = (((a.val*b.val : ℕ) : ZMod (4*D))).val := by
          rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
        _ = _ := ZMod.val_natCast _ _
    rw [hEq,jacobiOfNat_mod,jacobiOfNat_mul]
  map_nonunit' a h := by
    have hM : NeZero (4*D) := ⟨by omega⟩
    apply jacobiOfNat_eq_zero_of_not_coprime
    intro hc
    apply h
    rw [← ZMod.natCast_zmod_val a]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hc

theorem presentedCharacter_apply_nat (D : ℕ) (hD : 0 < D) (n : ℕ) :
    presentedCharacter D hD (n : ZMod (4*D)) = jacobiOfNat D n := by
  change jacobiOfNat D (n : ZMod (4*D)).val = jacobiOfNat D n
  rw [ZMod.val_natCast,jacobiOfNat_mod]

/-- The presented character is nonprincipal for every nonsquare D. -/
theorem presentedCharacter_ne_one {D : ℕ} (hD : 0 < D) (hSq : ¬IsSquare D) :
    presentedCharacter D hD ≠ 1 := by
  classical
  let P := D.primeFactors
  let a := parity P D
  have ha : a ≠ 0 := parity_ne_zero hD.ne' (Finset.Subset.refl _) hSq
  have hExists : ∃ j : P, a j ≠ 0 := by
    by_contra! h
    apply ha
    funext j
    exact h j
  obtain ⟨j,hj⟩ := hExists
  have hj' : a j = 1 := (Erdos940RationalBias.two_cases (a j)).resolve_left hj
  let s (k : P) : ZMod 2 := if k=j then 1 else 0
  have hSign : character a s = -1 := by
    unfold character
    have he : (∑ k, a k*s k) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [s,hj']
      · intro k _ hk
        simp [s,hk]
      · simp
    rw [he,Erdos940RationalBias.sign_one]
  have hNs := not_summable_symbol_primes P (fun _ hp => Nat.prime_of_mem_primeFactors hp) s
  have hEx : ∃ p : ℕ, realizes P s p := by
    by_contra! h
    let : IsEmpty {p : ℕ // realizes P s p} := ⟨fun p => h p.val p.property⟩
    apply hNs
    change Summable (fun p : {p : ℕ // realizes P s p} => (1 : ℝ)/p.val)
    convert summable_zero using 1
  obtain ⟨p,hp⟩ := hEx
  have hp' := hp
  obtain ⟨hPrime,h3,_⟩ := hp'
  let : Fact p.Prime := ⟨hPrime⟩
  have hLeg : (legendreSym p (D : ℤ) : ℝ) = -1 := by
    rw [legendre_product_of_realizes hD.ne' (Finset.Subset.refl _) hp]
    exact hSign
  have hJ : jacobiSym (D : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact_mod_cast hLeg
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hE : presentedCharacter D hD (p : ZMod (4*D)) = -1 := by
    rw [presentedCharacter_apply_nat]
    simp [jacobiOfNat,hpOdd,hJ]
  have hU : IsUnit (p : ZMod (4*D)) := by
    by_contra hn
    have hz := (presentedCharacter D hD).map_nonunit hn
    linarith
  intro h
  rw [h,MulChar.one_apply hU] at hE
  norm_num at hE

end Erdos940RationalQuadratic



namespace Erdos940RationalPrimeHarmonic

open Finset Filter
open scoped Topology

def primesThrough (B : ℕ) : Finset ℕ := (Finset.range (B+1)).filter Nat.Prime

theorem mem_primesThrough {B p : ℕ} : p ∈ primesThrough B ↔ p.Prime ∧ p ≤ B := by
  simp [primesThrough, and_comm]

private theorem primeFactors_factorial (B : ℕ) : B.factorial.primeFactors = primesThrough B := by
  ext p
  rw [Nat.mem_primeFactors, mem_primesThrough]
  refine ⟨fun h => ⟨h.1, h.1.dvd_factorial.mp h.2.1⟩, fun h => ?_⟩
  exact ⟨h.1,h.1.dvd_factorial.mpr h.2,Nat.factorial_ne_zero _⟩

private theorem div_le_factorial_exp {B p : ℕ} (hp : p.Prime) :
    B/p ≤ B.factorial.factorization p := by
  let k := Nat.log p B + 2
  rw [Nat.factorization_factorial hp (show Nat.log p B < k by dsimp [k]; omega)]
  have h := Finset.single_le_sum
    (s := Finset.Ico 1 k) (f := fun i => B/p^i) (fun i _ => Nat.zero_le _) (a := 1)
    (by simp [k])
  simpa only [pow_one] using h

private theorem div_real_le_twice_nat_div {B p : ℕ} (hp : 0 < p) (hb : p ≤ B) :
    (B : ℝ)/(p : ℝ) ≤ 2 * (B/p : ℕ) := by
  have hq : 0 < B/p := Nat.div_pos hb hp
  have hB : B ≤ 2*p*(B/p) := by
    calc
      B = p*(B/p)+B%p := (Nat.div_add_mod _ _).symm
      _ ≤ p*(B/p)+p*(B/p) := Nat.add_le_add_left
        ((Nat.mod_lt _ hp).le.trans (Nat.le_mul_of_pos_right p hq)) _
      _ = _ := by ring
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ hpR).mpr
  have hBR : (B : ℝ) ≤ 2*(p : ℝ)*(B/p : ℕ) := by exact_mod_cast hB
  linarith only [hBR]

/-- A factorial bound on the weighted prime harmonic sum, with no
asymptotic prime-counting result. -/
theorem weighted_harmonic_le {B : ℕ} (hB : 0 < B) :
    (∑ p ∈ primesThrough B, Real.log p / (p : ℝ)) ≤ 2*Real.log B := by
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hLog : (∑ p ∈ primesThrough B, (B.factorial.factorization p : ℝ)*Real.log p) =
      Real.log (B.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      primeFactors_factorial]
  have hFact : Real.log (B.factorial : ℝ) ≤ (B : ℝ)*Real.log B := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos B)
    exact_mod_cast Nat.factorial_le_pow B
  calc
    _ ≤ ∑ p ∈ primesThrough B,
        (2 / (B : ℝ)) * ((B.factorial.factorization p : ℝ)*Real.log p) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hPrime,hpB⟩ := mem_primesThrough.mp hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hPrime.pos
      have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hPrime.pos)
      have hq := div_real_le_twice_nat_div hPrime.pos hpB
      have he : ((B/p : ℕ) : ℝ) ≤ (B.factorial.factorization p : ℝ) := by
        exact_mod_cast div_le_factorial_exp hPrime (B := B)
      have hI := hq.trans (mul_le_mul_of_nonneg_left he (by norm_num))
      have hJ := mul_le_mul_of_nonneg_right hI hlog
      apply (mul_le_mul_iff_right₀ hBR).mp
      calc
        _ = ((B : ℝ)/p)*Real.log p := by field_simp
        _ ≤ (2 * B.factorial.factorization p) * Real.log p := hJ
        _ = _ := by field_simp
    _ = (2/(B : ℝ))*Real.log (B.factorial : ℝ) := by rw [← Finset.mul_sum, hLog]
    _ ≤ (2/(B : ℝ))*((B : ℝ)*Real.log B) := mul_le_mul_of_nonneg_left hFact (by positivity)
    _ = _ := by field_simp

end Erdos940RationalPrimeHarmonic



namespace Erdos940RationalPrimeHarmonic

open Finset

private noncomputable def smoothingExponent (B : ℕ) : ℝ := 1 / Real.log B

private theorem smoothingExponent_pos {B : ℕ} (hB : 1 < B) : 0 < smoothingExponent B :=
  one_div_pos.mpr (Real.log_pos (by exact_mod_cast hB))

private theorem harmonic_power_band {B k : ℕ} (hB : 1 < B) (hk : 1 ≤ k)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ B^k ≤ p ∧ p < B^(k+1)) :
    (∑ p ∈ S, (1 : ℝ)/p) ≤ 4 := by
  have hlog : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hA : 0 < (k : ℝ)*Real.log B := mul_pos hk0 hlog
  have hS' : S ⊆ primesThrough (B^(k+1)) :=
    fun p hp => mem_primesThrough.mpr ⟨(hS p hp).1,(hS p hp).2.2.le⟩
  have hB' : 0 < B^(k+1) := pow_pos (by omega) _
  have hC (p : ℕ) (hp : p ∈ S) : (k : ℝ)*Real.log B ≤ Real.log p := by
    rw [← Real.log_pow,← Nat.cast_pow]
    exact Real.log_le_log (by exact_mod_cast (show 0 < B^k by positivity))
      (by exact_mod_cast (hS p hp).2.1)
  apply (mul_le_mul_iff_right₀ hA).mp
  calc
    _ = ∑ p ∈ S, ((k : ℝ)*Real.log B) / (p : ℝ) := by simp only [Finset.mul_sum,div_eq_mul_inv,one_mul]
    _ ≤ ∑ p ∈ S, Real.log p/(p : ℝ) :=
      Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right (hC p hp) (by positivity)
    _ ≤ ∑ p ∈ primesThrough (B^(k+1)), Real.log p/(p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hS'
      intro p hp _
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesThrough.mp hp).1.pos)) (by positivity)
    _ ≤ 2*Real.log (↑(B^(k+1)) : ℝ) := weighted_harmonic_le hB'
    _ = 2*((k : ℝ)+1)*Real.log B := by rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]; ring
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hkR) hlog.le]

/-- Farther primes cost an absolute constant at exponent 1+1/log B.
The proof uses power bands of B and the factorial bound. -/
theorem summable_tail_smoothing_bound {B : ℕ} (hB : 1 < B) :
    (∑' p : {p : ℕ // p.Prime ∧ B < p},
      (p.val : ℝ)^(-(1+smoothingExponent B))) ≤
      ∑' k : ℕ, 4*Real.exp (-(k : ℝ)) := by
  classical
  let I := {p : ℕ // p.Prime ∧ B < p}
  let f (p : I) : ℝ := (p.val : ℝ)^(-(1+smoothingExponent B))
  let g (k : ℕ) : ℝ := 4*Real.exp (-(k : ℝ))
  have hG : Summable g := by
    have hq : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hs := (summable_geometric_of_lt_one (Real.exp_nonneg (-1)) hq).mul_left (4 : ℝ)
    simpa only [g,← Real.exp_nat_mul,mul_neg,mul_one] using hs
  have hF : Summable f := by
    have hq : -(1+smoothingExponent B) < -1 := by linarith [smoothingExponent_pos hB]
    exact ((Real.summable_nat_rpow.mpr hq)).comp_injective Subtype.val_injective
  apply hF.tsum_le_of_sum_le
  intro S
  let k (p : I) := Nat.log B p.val
  let K := S.image k
  have hMap (p : I) (hp : p ∈ S) : k p ∈ K := Finset.mem_image_of_mem _ hp
  have hGroup (j : ℕ) (hj : j ∈ K) : (∑ p ∈ S.filter (fun p => k p=j), f p) ≤ g j := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    let j := k p
    have hj : 1 ≤ j := Nat.le_log_of_pow_le hB (by simpa using p.property.2.le)
    let R := S.filter (fun q => k q=j)
    let R' := R.map (⟨Subtype.val,Subtype.val_injective⟩ : I ↪ ℕ)
    have hBounds (q : I) (hq : q ∈ R) : B^j ≤ q.val ∧ q.val < B^(j+1) := by
      have he := (Finset.mem_filter.mp hq).2
      rw [← he]
      exact ⟨Nat.pow_log_le_self _ q.property.1.ne_zero,Nat.lt_pow_succ_log_self hB _⟩
    have hRec : (∑ q ∈ R, (1 : ℝ)/(q.val : ℝ)) ≤ 4 := by
      have hr := harmonic_power_band hB hj R' (by
        intro q hq
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hq
        exact ⟨v.property.1,hBounds v hv⟩)
      dsimp only [R'] at hr
      rw [Finset.sum_map] at hr
      exact hr
    have hf (q : I) (hq : q ∈ R) :
        f q ≤ (1/(q.val : ℝ))*Real.exp (-(j : ℝ)) := by
      have hqR : 0 < (q.val : ℝ) := by exact_mod_cast q.property.1.pos
      have hB' : 0 < B^j := pow_pos (by omega) _
      have hD : (j : ℝ)*Real.log B ≤ Real.log q.val := by
        rw [← Real.log_pow,← Nat.cast_pow]
        exact Real.log_le_log (by exact_mod_cast hB') (by exact_mod_cast (hBounds q hq).1)
      have hLog : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
      have hE : (q.val : ℝ)^(-smoothingExponent B) ≤ Real.exp (-(j : ℝ)) := by
        rw [Real.rpow_def_of_pos hqR]
        apply Real.exp_le_exp.mpr
        unfold smoothingExponent
        have hh := (le_div_iff₀ hLog).mpr hD
        rw [mul_neg,mul_one_div]
        exact neg_le_neg hh
      unfold f
      rw [neg_add,Real.rpow_add hqR,Real.rpow_neg_one,← one_div]
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    calc
      _ ≤ ∑ q ∈ R, (1/(q.val : ℝ))*Real.exp (-(j : ℝ)) := Finset.sum_le_sum hf
      _ = (∑ q ∈ R, (1 : ℝ)/(q.val : ℝ))*Real.exp (-(j : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hRec (Real.exp_nonneg _)
  change (∑ p ∈ S, f p) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hMap f]
  exact (Finset.sum_le_sum hGroup).trans (hG.sum_le_tsum K (fun _ _ => by unfold g; positivity))

/-- Changing 1/p to 1/p^(1+1/log B) below B has total absolute error at most 2. -/
theorem finite_smoothing_error {B : ℕ} (hB : 1 < B) :
    (∑ p ∈ primesThrough B, ((1 : ℝ)/p - (p : ℝ)^(-(1+smoothingExponent B)))) ≤ 2 := by
  have hlog : 0 < Real.log B := Real.log_pos (by exact_mod_cast hB)
  let δ := smoothingExponent B
  have hδ : 0 < δ := smoothingExponent_pos hB
  calc
    _ ≤ ∑ p ∈ primesThrough B, δ*(Real.log p/(p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast (mem_primesThrough.mp hp).1.pos
      have hE := Real.add_one_le_exp (Real.log p * (-δ))
      have he : 1 - Real.exp (Real.log p*(-δ)) ≤ δ*Real.log p := by linarith
      have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ (1 : ℝ)/p by positivity)
      change (1 : ℝ)/p - (p : ℝ)^(-(1+δ)) ≤ _
      rw [neg_add,Real.rpow_add hpR,Real.rpow_neg_one,Real.rpow_def_of_pos hpR]
      calc
        _ = (1/(p : ℝ))*(1-Real.exp (Real.log p*(-δ))) := by ring
        _ ≤ (1/(p : ℝ))*(δ*Real.log p) := hx
        _ = _ := by ring
    _ = δ*(∑ p ∈ primesThrough B, Real.log p/(p : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ δ*(2*Real.log B) := mul_le_mul_of_nonneg_left (weighted_harmonic_le (by omega)) hδ.le
    _ = _ := by unfold δ smoothingExponent; field_simp

end Erdos940RationalPrimeHarmonic



namespace Erdos940RationalPrimeHarmonic

open Finset

/-- Remove the smoothing from a signed prime sum at a uniformly bounded cost. -/
theorem finite_signed_le_smoothed {B : ℕ} (hB : 1 < B) (w : ℕ → ℝ)
    (hw : ∀ p, p.Prime → |w p| ≤ 1) :
    (∑ p ∈ primesThrough B, w p/(p : ℝ)) ≤
      (∑' p : Nat.Primes, w p.val*(p.val : ℝ)^(-(1+smoothingExponent B))) +
         2 + ∑' k : ℕ, 4*Real.exp (-(k : ℝ)) := by
  classical
  let e := -(1+smoothingExponent B)
  let P := (primesThrough B).subtype Nat.Prime
  let f (p : {p : ℕ // p.Prime}) := w p.val*(p.val : ℝ)^e
  have he : e < -1 := by dsimp [e]; linarith [smoothingExponent_pos hB]
  have heS : Summable (fun n : ℕ => (n : ℝ)^e) := Real.summable_nat_rpow.mpr he
  have hSf : Summable f := by
    apply (heS.comp_injective (i := @Subtype.val ℕ Nat.Prime) Subtype.val_injective).of_norm_bounded
    intro p
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.val : ℝ)^e)]
    exact mul_le_of_le_one_left (by positivity) (hw _ p.property)
  have hEq : (∑ p ∈ P, f p) = ∑ p ∈ primesThrough B, w p*(p : ℝ)^e := by
    have hMem (p : ℕ) (hp : p ∈ primesThrough B) : p.Prime := (mem_primesThrough.mp hp).1
    have hSum := Finset.sum_subtype_eq_sum_filter (s := primesThrough B)
      (fun p : ℕ => w p*(p : ℝ)^e) (p := Nat.Prime)
    rw [Finset.filter_true_of_mem hMem] at hSum
    exact hSum
  have hBelow : (∑ p ∈ primesThrough B, w p/(p : ℝ)) ≤ (∑ p ∈ P, f p)+2 := by
    rw [hEq]
    apply sub_le_iff_le_add'.mp
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.sum_le_sum ?_) (finite_smoothing_error hB)
    intro p hp
    obtain ⟨hpPrime,_⟩ := mem_primesThrough.mp hp
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.pos
    have hR : (p : ℝ)^e ≤ 1/(p : ℝ) := by
      rw [one_div,← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hpR he.le
    have hW : w p ≤ 1 := (le_abs_self _).trans (hw _ hpPrime)
    calc
      _ = w p*(1/(p : ℝ)-(p : ℝ)^e) := by ring
      _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr hR) hW
  let T := {p : {p : ℕ // p.Prime} // p ∉ P}
  let U := {p : ℕ // p.Prime ∧ B < p}
  have hP (p : {p : ℕ // p.Prime}) : p ∈ P ↔ p.val ≤ B := by
    unfold P
    rw [Finset.mem_subtype,mem_primesThrough]
    exact ⟨And.right,fun h => ⟨p.property,h⟩⟩
  let E : T ≃ U :=
    { toFun := fun p => ⟨p.val.val,p.val.property,not_le.mp (fun h => p.property ((hP _).mpr h))⟩
      invFun := fun p => ⟨⟨p.val,p.property.1⟩,fun h => (not_le_of_gt p.property.2) ((hP _).mp h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hTailS : Summable (fun p : T => (p.val.val : ℝ)^e) :=
    heS.comp_injective (Subtype.val_injective.comp Subtype.val_injective)
  have hTail : -(∑' p : T, f p.val) ≤ ∑' k : ℕ, 4*Real.exp (-(k : ℝ)) := by
    rw [← tsum_neg]
    calc
      _ ≤ ∑' p : T, (p.val.val : ℝ)^e := by
        apply ((hSf.subtype _).neg).tsum_le_tsum _ hTailS
        intro p
        change -(w p.val.val*(p.val.val : ℝ)^e) ≤ _
        rw [← neg_mul]
        have hw' : -w p.val.val ≤ 1 := (neg_le_abs _).trans (hw _ p.val.property)
        exact mul_le_of_le_one_left (by positivity) hw'
      _ = ∑' p : U, (p.val : ℝ)^e := E.tsum_eq (fun p : U => (p.val : ℝ)^e)
      _ ≤ _ := summable_tail_smoothing_bound hB
  have hs := hSf.sum_add_tsum_subtype_compl P
  change (∑ p ∈ P, f p)+(∑' p : T, f p.val) = ∑' p : {p : ℕ // p.Prime}, f p at hs
  change (∑ p ∈ primesThrough B, w p/(p : ℝ)) ≤
    (∑' p : {p : ℕ // p.Prime}, f p)+2+∑' k : ℕ, 4*Real.exp (-(k : ℝ))
  linarith

end Erdos940RationalPrimeHarmonic



namespace Erdos940RationalDirichlet

open Finset Filter
open scoped Topology

private theorem full_period_zero {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ ≠ 1) :
    (∑ n ∈ Finset.range M, χ (n : ZMod M)) = 0 := by
  let e := (ZMod.finEquiv M).toEquiv
  have hVal (i : Fin M) : (e i).val = i.val := by
    cases M with
    | zero => exact Fin.elim0 i
    | succ M => rfl
  have hE (i : Fin M) : e i = (i.val : ZMod M) := by
    rw [← hVal i,ZMod.natCast_zmod_val]
  rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => χ (n : ZMod M)) M]
  have hc := Fintype.sum_equiv e (fun i => χ (i.val : ZMod M)) χ (fun i => by rw [hE])
  rw [hc]
  exact MulChar.sum_eq_zero_of_ne_one hχ

private theorem partialSum_bound {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, χ (n : ZMod M)‖ ≤ (M : ℝ) := by
  let g (n : ℕ) := χ (n : ZMod M)
  have hp (k n : ℕ) : g (M*k+n) = g n := by
    unfold g
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
  have h0 (k : ℕ) : (∑ n ∈ Finset.range (M*k), g n) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Finset.sum_range_add,ih]
      simp_rw [hp]
      simpa only [zero_add,g] using full_period_zero hχ
  have hEq : (∑ n ∈ Finset.range N, g n) = ∑ n ∈ Finset.range (N%M), g n := by
    conv_lhs => rw [← Nat.div_add_mod N M,Finset.sum_range_add,h0,zero_add]
    simp_rw [hp]
  change ‖∑ n ∈ Finset.range N, g n‖ ≤ (M : ℝ)
  rw [hEq]
  calc
    _ ≤ ∑ n ∈ Finset.range (N%M), ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range (N%M), (1 : ℝ) := Finset.sum_le_sum fun n _ => χ.norm_le_one _
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      exact_mod_cast (Nat.mod_lt N (NeZero.pos M)).le

private noncomputable def seriesWeight (s : ℝ) (n : ℕ) : ℝ := (n : ℝ)^(-s)

private theorem seriesTerm_eq {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℝ} (hs : 1 < s) (n : ℕ) :
    LSeries.term (fun i : ℕ => χ (i : ZMod M)) (s : ℂ) n =
      seriesWeight s n • χ (n : ZMod M) := by
  rw [LSeries.term_def]
  by_cases hn : n = 0
  · simp [hn,seriesWeight,Real.zero_rpow (by linarith : -s ≠ 0)]
  rw [if_neg hn,Complex.real_smul,seriesWeight,Complex.ofReal_cpow (by positivity),
    Complex.ofReal_natCast,Complex.ofReal_neg,Complex.cpow_neg,div_eq_mul_inv,mul_comm]

private theorem initial_LSeries_bound {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {s : ℝ} (hs : 1 < s) :
    ‖∑ n ∈ Finset.range M, seriesWeight s n • χ (n : ZMod M)‖ ≤ 1+Real.log M := by
  have hW (n : ℕ) : ‖seriesWeight s n • χ (n : ZMod M)‖ ≤ (n : ℝ)⁻¹ := by
    by_cases hn : n = 0
    · simp [hn,seriesWeight,Real.zero_rpow (by linarith : -s ≠ 0)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold seriesWeight; positivity)]
    calc
      _ ≤ seriesWeight s n * 1 :=
        mul_le_mul_of_nonneg_left (χ.norm_le_one _) (by unfold seriesWeight; positivity)
      _ ≤ _ := by
        rw [mul_one,seriesWeight,← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc
    _ ≤ ∑ n ∈ Finset.range M, ‖seriesWeight s n • χ (n : ZMod M)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range M, (n : ℝ)⁻¹ := Finset.sum_le_sum fun n _ => hW n
    _ ≤ (harmonic M : ℝ) := by
      have h0 : 0 ∈ Finset.range M := Finset.mem_range.mpr (NeZero.pos M)
      rw [← Finset.sum_erase_add _ _ h0,Nat.cast_zero,inv_zero,add_zero,harmonic_eq_sum_Icc]
      push_cast
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hn0,hnM⟩ := Finset.mem_erase.mp hn
        exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0,(Finset.mem_range.mp hnM).le⟩
      · intro _ _ _
        positivity
    _ ≤ _ := harmonic_le_one_add_log M

private theorem tail_LSeries_bound {M N : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s) (hNM : M < N) :
    ‖∑ n ∈ Finset.Ico M N, seriesWeight s n • χ (n : ZMod M)‖ ≤ 1 := by
  let f := seriesWeight s
  let g (n : ℕ) := χ (n : ZMod M)
  let A (n : ℕ) := ∑ i ∈ Finset.range n, g i
  have hA (n : ℕ) : ‖A n‖ ≤ M := partialSum_bound hχ n
  have hZero : A M=0 := full_period_zero hχ
  have hNonneg (n : ℕ) : 0 ≤ f n := by unfold f seriesWeight; positivity
  have hDec (n : ℕ) (hn : M ≤ n) : f (n+1) ≤ f n := by
    have hPos : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos M).trans_le hn
    exact Real.rpow_le_rpow_of_nonpos hPos (by exact_mod_cast Nat.le_succ n) (by linarith)
  have hAbl := Finset.sum_Ico_by_parts f g hNM
  change (∑ i ∈ Finset.Ico M N, f i • g i) =
    f (N-1) • A N-f M • A M-
      ∑ i ∈ Finset.Ico M (N-1), (f (i+1)-f i) • A (i+1) at hAbl
  change ‖∑ i ∈ Finset.Ico M N, f i • g i‖ ≤ 1
  rw [hAbl,hZero,smul_zero,sub_zero]
  calc
    _ ≤ ‖f (N-1) • A N‖ + ‖∑ i ∈ Finset.Ico M (N-1), (f (i+1)-f i) • A (i+1)‖ :=
      norm_sub_le _ _
    _ ≤ f (N-1)*(M : ℝ) + ∑ i ∈ Finset.Ico M (N-1), (f i-f (i+1))*(M : ℝ) := by
      apply add_le_add
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hNonneg _)]
        exact mul_le_mul_of_nonneg_left (hA N) (hNonneg _)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
        intro i hi
        have hD := hDec i (Finset.mem_Ico.mp hi).1
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hD),neg_sub]
        exact mul_le_mul_of_nonneg_left (hA _) (sub_nonneg.mpr hD)
    _ = f M*(M : ℝ) := by
      rw [← Finset.sum_mul]
      have hTel := Finset.sum_Ico_sub f (m := M) (n := N-1) (by omega)
      have hEq : (∑ i ∈ Finset.Ico M (N-1), (f i-f (i+1))) = f M-f (N-1) := by
        calc
          _ = ∑ i ∈ Finset.Ico M (N-1), -(f (i+1)-f i) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = _ := by rw [Finset.sum_neg_distrib,hTel,neg_sub]
      rw [hEq]
      ring
    _ ≤ 1 := by
      have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.pos M
      have he : f M ≤ (M : ℝ)⁻¹ := by
        unfold f seriesWeight
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      exact (mul_le_mul_of_nonneg_right he hM.le).trans_eq (inv_mul_cancel₀ hM.ne')

/-- A uniform elementary bound for a nonprincipal rational Dirichlet
L-series on the real line to the right of one. -/
theorem norm_LSeries_le_log {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ ≠ 1)
    {s : ℝ} (hs : 1 < s) :
    ‖LSeries (fun n : ℕ => χ (n : ZMod M)) (s : ℂ)‖ ≤ 2+Real.log M := by
  have hS := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ (s := (s : ℂ)) (by simpa using hs)).LSeriesHasSum
  apply le_of_tendsto hS.tendsto_sum_nat.norm
  filter_upwards [eventually_gt_atTop M] with N hN
  simp_rw [seriesTerm_eq χ hs]
  rw [← Finset.sum_range_add_sum_Ico _ hN.le]
  have h := (norm_add_le _ _).trans (add_le_add (initial_LSeries_bound χ hs) (tail_LSeries_bound hχ hs hN))
  linarith

end Erdos940RationalDirichlet



namespace Erdos940RationalDirichlet

open Finset

private theorem re_log_euler_factor_lower (z : ℂ) (hz : ‖z‖ < 1) :
    z.re-‖z‖^2/2 ≤ (-Complex.log (1-z)).re := by
  have hz1 : (1 : ℂ)-z ≠ 0 := by
    intro h
    have he : z=1 := (sub_eq_zero.mp h).symm
    simp [he] at hz
  have hPos := norm_pos_iff.mpr hz1
  have hId : ‖(1 : ℂ)-z‖^2 = 1-2*z.re+‖z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have h := Real.log_le_sub_one_of_pos (pow_pos hPos 2)
  rw [Real.log_pow] at h
  norm_num at h
  rw [hId] at h
  rw [Complex.neg_re,Complex.log_re]
  linarith

private theorem re_complex_prime_weight {M : ℕ} (χ : DirichletCharacter ℂ M)
    (s : ℝ) (p : Nat.Primes) :
    (χ (p.val : ZMod M) * (p.val : ℂ)^(-(s : ℂ))).re =
      (χ (p.val : ZMod M)).re*(p.val : ℝ)^(-s) := by
  have hPow : (p.val : ℂ)^(-(s : ℂ)) = ↑((p.val : ℝ)^(-s)) := by
    rw [Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,Complex.ofReal_neg]
  rw [hPow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- The smoothed signed sum is bounded by the log of the L-value plus
a constant for higher powers. -/
theorem smoothed_prime_sum_upper {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (hχ : χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, (χ (p.val : ZMod M)).re*(p.val : ℝ)^(-s)) ≤
      Real.log (2+Real.log M) + (∑' n : ℕ, (n : ℝ)^(-(2 : ℝ)))/2 := by
  let z (p : Nat.Primes) := χ (p.val : ZMod M) * (p.val : ℂ)^(-(s : ℂ))
  let f (p : Nat.Primes) := (-Complex.log (1-z p)).re
  let g (p : Nat.Primes) := (χ (p.val : ZMod M)).re*(p.val : ℝ)^(-s)
  let L := LSeries (fun n : ℕ => χ (n : ZMod M)) (s : ℂ)
  have hsR : 1 < (s : ℂ).re := by simpa using hs
  have hzB (p : Nat.Primes) : ‖z p‖ ≤ (p.val : ℝ)^(-s) := by
    unfold z
    have hPow : (p.val : ℂ)^(-(s : ℂ)) = ↑((p.val : ℝ)^(-s)) := by
      rw [Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,Complex.ofReal_neg]
    rw [hPow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have hzLt (p : Nat.Primes) : ‖z p‖ < 1 := by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    exact (hzB p).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))
  have hzS : Summable z := by
    have hh : Summable (fun n : ℕ => (n : ℝ)^(-s)) := Real.summable_nat_rpow.mpr (by linarith)
    exact ((hh.comp_injective Subtype.val_injective : Summable
      (fun p : Nat.Primes => (p.val : ℝ)^(-s)))).of_norm_bounded hzB
  have hLogS : Summable (fun p : Nat.Primes => -Complex.log (1-z p)) := hzS.clog_one_sub.neg
  have hfS : Summable f := hLogS.map Complex.reCLM Complex.reCLM.continuous
  have hgS : Summable g := by
    have hh : (fun p : Nat.Primes => (z p).re) = g := funext (re_complex_prime_weight χ s)
    rw [← hh]
    exact hzS.map Complex.reCLM Complex.reCLM.continuous
  have hSqS' : Summable (fun n : ℕ => (n : ℝ)^(-(2 : ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
  have hSqS : Summable (fun p : Nat.Primes => (p.val : ℝ)^(-(2 : ℝ))) :=
    hSqS'.comp_injective Subtype.val_injective
  have hzSq (p : Nat.Primes) : ‖z p‖^2 ≤ (p.val : ℝ)^(-(2 : ℝ)) := by
    have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.pos
    calc
      _ ≤ ((p.val : ℝ)^(-s))^2 := pow_le_pow_left₀ (norm_nonneg _) (hzB p) _
      _ = (p.val : ℝ)^(-s*2) := (Real.rpow_mul_natCast (by positivity) _ 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  have hcompare (p : Nat.Primes) : g p ≤ f p + (p.val : ℝ)^(-(2 : ℝ))/2 := by
    have he : (z p).re = g p := re_complex_prime_weight χ s p
    have hl := re_log_euler_factor_lower (z p) (hzLt p)
    rw [he] at hl
    change g p-‖z p‖^2/2 ≤ f p at hl
    linarith [hzSq p]
  have hF : (∑' p : Nat.Primes, f p) = Real.log ‖L‖ := by
    have hL : Complex.exp (∑' p : Nat.Primes, -Complex.log (1-z p)) = L :=
      DirichletCharacter.LSeries_eulerProduct_exp_log χ hsR
    rw [← hL,Complex.norm_exp,Real.log_exp]
    exact (Complex.reCLM.map_tsum hLogS).symm
  have hL0 : 0 < ‖L‖ := by
    unfold L
    rw [← DirichletCharacter.LSeries_eulerProduct_exp_log χ hsR]
    exact norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hLbd : Real.log ‖L‖ ≤ Real.log (2+Real.log M) :=
    Real.log_le_log hL0 (norm_LSeries_le_log hχ hs)
  have hSqBd : (∑' p : Nat.Primes, (p.val : ℝ)^(-(2 : ℝ))) ≤
      ∑' n : ℕ, (n : ℝ)^(-(2 : ℝ)) :=
    hSqS.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ => by positivity)
      (fun _ => le_rfl) hSqS'
  calc
    _ ≤ ∑' p : Nat.Primes, (f p+(p.val : ℝ)^(-(2 : ℝ))/2) :=
      hgS.tsum_le_tsum hcompare (hfS.add (hSqS.div_const _))
    _ = Real.log ‖L‖ +(∑' p : Nat.Primes, (p.val : ℝ)^(-(2 : ℝ)))/2 := by
      rw [hfS.tsum_add (hSqS.div_const _),tsum_div_const,hF]
    _ ≤ _ := add_le_add hLbd (div_le_div_of_nonneg_right hSqBd (by norm_num))

end Erdos940RationalDirichlet



namespace Erdos940RationalQuadratic

open Finset Erdos940RationalPrimeHarmonic Erdos940RationalDirichlet

private def complexPresented (D : ℕ) (hD : 0 < D) : DirichletCharacter ℂ (4*D) :=
  (presentedCharacter D hD).ringHomComp (Int.castRingHom ℂ)

private theorem complexPresented_ne_one {D : ℕ} (hD : 0 < D) (hSq : ¬IsSquare D) :
    complexPresented D hD ≠ 1 := by
  intro h
  apply presentedCharacter_ne_one hD hSq
  apply MulChar.ext
  intro x
  have he := congrArg (fun t : DirichletCharacter ℂ (4*D) => t (x : ZMod (4*D))) h
  simp only [complexPresented,MulChar.ringHomComp_apply,MulChar.one_apply_coe] at he
  change ((presentedCharacter D hD (x : ZMod (4*D)) : ℤ) : ℂ) = 1 at he
  rw [MulChar.one_apply_coe]
  exact_mod_cast he

private theorem complexPresented_re_nat {D : ℕ} (hD : 0 < D) (p : ℕ) :
    (complexPresented D hD (p : ZMod (4*D))).re = (jacobiOfNat D p : ℝ) := by
  change ((presentedCharacter D hD (p : ZMod (4*D)) : ℤ) : ℂ).re =
    (jacobiOfNat D p : ℝ)
  rw [Complex.intCast_re,presentedCharacter_apply_nat]

private theorem presented_sum_eq {D : ℕ} (hD : 0 < D) (B : ℕ) :
    (∑ p ∈ (primesThrough B).erase 2 with ¬p ∣ D, (jacobiSym (D : ℤ) p : ℝ)/(p : ℝ)) =
      ∑ p ∈ primesThrough B, (complexPresented D hD (p : ZMod (4*D))).re/(p : ℝ) := by
  classical
  let R := ((primesThrough B).erase 2).filter (fun p => ¬p ∣ D)
  have hSub : R ⊆ primesThrough B :=
    (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hEq (p : ℕ) (hp : p ∈ R) : (jacobiSym (D : ℤ) p : ℝ) =
      (complexPresented D hD (p : ZMod (4*D))).re := by
    have hp' := (Finset.mem_filter.mp hp).1
    have hp2 := (Finset.mem_erase.mp hp').1
    have hpPrime := (mem_primesThrough.mp (Finset.mem_erase.mp hp').2).1
    have hpOdd := hpPrime.eq_two_or_odd'.resolve_left hp2
    simp [complexPresented_re_nat,hpOdd,jacobiOfNat]
  change (∑ p ∈ R, (jacobiSym (D : ℤ) p : ℝ)/(p : ℝ)) = _
  calc
    _ = ∑ p ∈ R, (complexPresented D hD (p : ZMod (4*D))).re/(p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hEq p hp]
    _ = _ := by
      apply Finset.sum_subset hSub
      intro p hp hR
      have hpPrime := (mem_primesThrough.mp hp).1
      by_cases h₂ : p=2
      · subst p
        have he := complexPresented_re_nat hD 2
        change ((complexPresented D hD) ((2 : ℕ) : ZMod (4*D))).re/(2 : ℝ)=0
        rw [he]
        norm_num [jacobiOfNat,Nat.odd_iff]
      · have hpD : p ∣ D := by
          by_contra! hn
          exact hR (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h₂,hp⟩,hn⟩)
        have hn : ¬p.Coprime (4*D) := fun hc =>
          (hpPrime.coprime_iff_not_dvd.mp hc) (hpD.trans (dvd_mul_left _ _))
        rw [complexPresented_re_nat,jacobiOfNat_eq_zero_of_not_coprime hn,Int.cast_zero,zero_div]

private theorem log_log_upper (M : ℕ) (hM : 0 < M) :
    Real.log (2+Real.log M) ≤ Real.log 202+(1/200)*Real.log M := by
  let t := Real.log (M : ℝ)/200
  have hLog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have ht : 0 ≤ t := by unfold t; positivity
  have hExp := Real.add_one_le_exp t
  have hPos : 0 < 2+Real.log (M : ℝ) := by linarith
  have hb : 2+Real.log (M : ℝ) ≤ 202*Real.exp t := by
    dsimp [t] at *
    linarith
  refine (Real.log_le_log hPos hb).trans_eq ?_
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp]
  unfold t
  ring

/-- The ordinary quadratic part of the quartic problem is uniform in the
cutoff and grows more slowly than the stipulated power of the coefficient product. -/
theorem rational_quadratic_prime_harmonic_bound :
    ∃ C : ℝ, ∀ (D : ℕ), 0 < D → ¬IsSquare D → ∀ B : ℕ,
      (∑ p ∈ (primesThrough B).erase 2 with ¬p ∣ D, (jacobiSym (D : ℤ) p : ℝ)/(p : ℝ)) ≤
        C+(1/200)*Real.log D := by
  let K := (∑' n : ℕ, (n : ℝ)^(-(2 : ℝ)))/2+2+(∑' n : ℕ, 4*Real.exp (-(n : ℝ)))
  let C := K+Real.log 202+(1/200)*Real.log 4
  refine ⟨C,?_⟩
  intro D hD hSq B
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 ≤ C := add_nonneg (add_nonneg hK (Real.log_nonneg (by norm_num)))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hDlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  by_cases hB : 1 < B
  · let M := 4*D
    have hM : 0 < M := by dsimp [M]; omega
    let : NeZero M := ⟨hM.ne'⟩
    let χ := complexPresented D hD
    let w (p : ℕ) := (χ (p : ZMod M)).re
    have hw (p : ℕ) (_ : p.Prime) : |w p| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
    let s := 1+smoothingExponent B
    have hs : 1 < s := by dsimp [s]; linarith [smoothingExponent_pos hB]
    have hf := finite_signed_le_smoothed hB w hw
    have ht := smoothed_prime_sum_upper (M := M) (complexPresented_ne_one hD hSq) hs
    have hE := log_log_upper M hM
    rw [presented_sum_eq hD B]
    change (∑ p ∈ primesThrough B, w p/(p : ℝ)) ≤ _
    have hLog : Real.log (M : ℝ) = Real.log 4+Real.log D := by
      unfold M
      rw [Nat.cast_mul, Nat.cast_ofNat,Real.log_mul (by norm_num)]
      exact_mod_cast hD.ne'
    change (∑' p : Nat.Primes, w p.val*(p.val : ℝ)^(-s)) ≤ _ at ht
    change (∑ p ∈ primesThrough B, w p/(p : ℝ)) ≤
      (∑' p : Nat.Primes, w p.val*(p.val : ℝ)^(-s))+2+∑' n : ℕ, 4*Real.exp (-(n : ℝ)) at hf
    unfold C K
    linarith [hLog]
  · have hEmpty : primesThrough B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hpB⟩ := mem_primesThrough.mp hp
      have hTwo := hp.two_le
      omega
    rw [hEmpty]
    simp only [Finset.erase_empty,Finset.filter_empty,Finset.sum_empty]
    exact add_nonneg hC (mul_nonneg (by norm_num) hDlog)

end Erdos940RationalQuadratic

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H2_R1.H1 := by
  obtain ⟨C,hC⟩ := Erdos940RationalQuadratic.rational_quadratic_prime_harmonic_bound
  refine ⟨C,?_⟩
  intro B a ha
  dsimp
  intro hSq
  exact hC (∏ i, a i) (Finset.prod_pos fun i _ => (ha i).1) hSq B
