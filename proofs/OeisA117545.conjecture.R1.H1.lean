import OMAReductions.R_OeisA117545_conjecture_R1
import Mathlib

/-! Certificate arithmetic adapted from Kenny Lau and Bhavik Mehta, PrimeCert, commit facd28a9b31c0434ed9b486efb0bfbcbc5505598. Copyright (c) 2022 Bhavik Mehta. Copyright (c) 2025 Kenny Lau and Bhavik Mehta. Their source files are published under Apache 2.0. The repository license notice follows.

MIT License

Copyright (c) 2026 Bhavik Mehta

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

@[simp] theorem Nat.mod_eq_mod {a b : Nat} : a.mod b = a % b := rfl
@[simp] theorem Nat.div_eq_div {a b : Nat} : a.div b = a / b := rfl

theorem Nat.prime_iff_not_exists_mul_eq' (p : ℕ) :
    Nat.Prime p ↔ 2 ≤ p ∧ ¬∃ m n, 2 ≤ m ∧ m < p ∧ 2 ≤ n ∧ n < p ∧ m * n = p := by
  rw [prime_iff_not_exists_mul_eq]
  refine and_congr_right fun hp ↦ not_congr <| exists_congr fun m ↦ exists_congr fun n ↦ ?_
  refine ⟨fun ⟨hmp, hnp, hmnp⟩ ↦ ⟨?_, hmp, ?_, hnp, hmnp⟩, by tauto⟩
  · by_contra hm; interval_cases m <;> lia
  · by_contra hn; interval_cases n <;> lia

theorem Nat.modEq_finset_prod_iff {a b : ℕ} {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (co : (s : Set ι).Pairwise (Coprime.onFun e)) :
    a ≡ b [MOD ∏ i ∈ s, e i] ↔ ∀ i ∈ s, a ≡ b [MOD e i] := by
  classical
  obtain ⟨l, hl, rfl⟩ := s.exists_list_nodup_eq
  rw [List.prod_toFinset e hl, Nat.modEq_list_map_prod_iff]
  · simp_rw [List.mem_toFinset]
  · rwa [← List.pairwise_iff_coe_toFinset_pairwise hl]

theorem Nat.modEq_iff_forall_prime_dvd {a b n : ℕ} (hn₀ : n ≠ 0) :
    a ≡ b [MOD n] ↔ ∀ p : ℕ, p ∣ n → p.Prime → a ≡ b [MOD p ^ multiplicity p n] := by
  conv_lhs => rw [← prod_factorization_pow_eq_self hn₀]
  rw [Finsupp.prod, modEq_finset_prod_iff]
  · simp_rw [support_factorization, mem_primeFactors_of_ne_zero hn₀, and_comm, and_imp]
    refine forall_congr' fun p ↦ imp_congr_right fun hpn ↦ imp_congr_right fun hp ↦ ?_
    rw [multiplicity_eq_factorization hp hn₀]
  · grind [support_factorization, coprime_pow_primes, Set.Pairwise]

theorem Nat.pow_multiplicity_dvd_of_dvd_of_not_dvd_div
    {q n x : ℕ} (hq : q.Prime) (hxn : x ∣ n) (hxnq : ¬ x ∣ n / q) :
    q ^ multiplicity q n ∣ x := by
  by_cases hqn : q ∣ n
  · obtain ⟨n, rfl⟩ := hqn
    rw [Nat.mul_div_cancel_left _ hq.pos] at hxnq
    by_cases hn₀ : n = 0
    · subst hn₀; exact (hxnq <| dvd_zero _).elim
    have hqn₀ : q * n ≠ 0 := mul_ne_zero hq.ne_zero hn₀
    have hx₀ : x ≠ 0 := by rintro rfl; exact hqn₀ <| zero_dvd_iff.mp hxn
    rw [← Nat.factorization_le_iff_dvd hx₀ hn₀] at hxnq
    rw [← Nat.factorization_le_iff_dvd hx₀ hqn₀] at hxn
    rw [Nat.factorization_mul hq.ne_zero hn₀, hq.factorization, add_comm] at hxn
    refine pow_dvd_of_le_multiplicity ?_
    rw [multiplicity_eq_factorization hq hqn₀, multiplicity_eq_factorization hq hx₀,
      Nat.factorization_mul hq.ne_zero hn₀, Finsupp.add_apply, hq.factorization,
      Finsupp.single_apply, if_pos rfl, add_comm]
    refine le_of_not_gt fun h ↦ hxnq fun p ↦ ?_
    by_cases hpq : p = q
    · subst hpq; exact Nat.lt_succ_iff.mp h
    convert hxn p using 1
    rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hpq), add_zero]
  · rw [multiplicity_eq_factorization hq (fun h => hqn (by rw [h]; exact dvd_zero _)), factorization_eq_zero_of_not_dvd hqn, pow_zero]
    exact one_dvd _

theorem Nat.modEq_one_of_dvd_of_prime (n b : ℕ)
    (prime : ∀ p, Nat.Prime p → p ∣ n → p ≡ 1 [MOD b])
    (d : ℕ) (hdn : d ∣ n) : d ≡ 1 [MOD b] := by
  by_cases hn : n = 0
  · have := prime 2 prime_two <| hn ▸ dvd_zero _
    rw [ModEq.comm, modEq_iff_dvd' (by lia), dvd_one] at this
    exact this ▸ modEq_one
  have hd : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hdn; lia
  rw [← prod_factorization_pow_eq_self hd, Finsupp.prod,
    ← Finset.prod_const_one (s := d.factorization.support)]
  refine Nat.ModEq.prod fun p hp ↦ ?_
  rw [support_factorization, mem_primeFactors] at hp
  exact ((prime p hp.1 (hp.2.1.trans hdn)).pow _).trans <| by simp; rfl

theorem Nat.add_sq_eq_dist_sq_add_four_mul (c d : ℕ) :
    (c + d) ^ 2 = (max c d - min c d) ^ 2 + 4 * (c * d) := by
  wlog h : c ≤ d
  · rw [add_comm, max_comm, min_comm, mul_comm c d]; exact this d c (by order)
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp h
  rw [max_eq_right h, min_eq_left h, Nat.add_sub_cancel_left]
  ring

open Nat

/-- The pow-mod auxiliary function, named explicitly to allow more precise control of reduction. -/
def powModAux (a b c n : ℕ) : ℕ := (a ^ b * c) % n

/-- Kernel-reducible tail-recursive modular exponentiation: computes `a ^ b % n`.
Uses `Nat.rec` with bounded fuel, in a form the kernel reduces. -/
noncomputable def powModK (a b n : Nat) : Nat :=
  aux b.succ (a.mod n) b 1
where
  aux : Nat → ((a b c : Nat) → Nat) :=
    Nat.rec (fun _ _ _ => 0)
      (fun _ r a b c =>
        (b.beq 0).rec
          (((b.mod 2).beq 0).rec
            (r ((a.mul a).mod n) (b.div 2) ((a.mul c).mod n))
            (r ((a.mul a).mod n) (b.div 2) c))
          (c.mod n))

@[simp] lemma powModK_aux_zero_eq {n a b c : ℕ} :
    powModK.aux n 0 a b c = 0 := rfl

lemma powModK_aux_succ_eq {n a b c fuel : ℕ} :
    powModK.aux n (fuel + 1) a b c =
      (b.beq 0).rec (true := c % n)
      (((b % 2).beq 0).rec
        (powModK.aux n fuel (a * a % n) (b / 2) (a * c % n))
        (powModK.aux n fuel (a * a % n) (b / 2) c)) := by
  rfl

lemma powModK_aux_succ_eq' {n a b c fuel : ℕ} :
    powModK.aux n (fuel + 1) a b c =
      if b = 0 then c % n else
      if b % 2 = 0 then powModK.aux n fuel (a * a % n) (b / 2) c
      else powModK.aux n fuel (a * a % n) (b / 2) (a * c % n) := by
  simp only [powModK_aux_succ_eq, Bool.rec_eq, beq_eq]

lemma powModK_aux_eq (n a b c fuel) (hfuel : b < fuel) :
    powModK.aux n fuel a b c = powModAux a b c n := by
  induction fuel generalizing a b c with
  | zero => omega
  | succ fuel ih =>
    rw [powModK_aux_succ_eq']
    split
    case isTrue hb0 => rw [hb0, powModAux, pow_zero, one_mul]
    split
    case isTrue hb0 hbe =>
      rw [ih _ _ _ (by omega)]
      rw [powModAux, powModAux, Nat.mul_mod _ c, Nat.mul_mod _ c]
      conv_rhs =>
        rw [← Nat.mod_add_div b 2]
      rw [hbe, zero_add, pow_mul, ← pow_two, ← Nat.pow_mod]
    case isFalse hb0 hbo =>
      rw [ih _ _ _ (by omega)]
      rw [powModAux, powModAux, Nat.mul_mod, Nat.mod_mod, ← pow_two,
        ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.mul_mod, ← mul_assoc, ← Nat.pow_add_one]
      congr! 3
      lia

lemma powModK_eq (a b n : ℕ) : powModK a b n = a ^ b % n := by
  rw [powModK, powModK_aux_eq _ _ _ _ _ (by omega)]
  rw [powModAux, mul_one, mod_eq_mod, ← Nat.pow_mod]

lemma powMod_eq_of_powModK (a b n m : ℕ) (h : (powModK a b n).beq m) :
    a ^ b % n = m := by
  rwa [powModK_eq, beq_eq] at h

lemma powMod_ne_of_powModK (a b n m : ℕ) (h : (powModK a b n).beq m = false) :
    a ^ b % n ≠ m := by
  have := Nat.ne_of_beq_eq_false h
  rwa [powModK_eq] at this

theorem List.rec_and {α : Type*} (f : α → Bool) (b : Bool) (l : List α) :
    List.rec b (fun hd _ ih ↦ (f hd).and ih) l = true ↔ b = true ∧ ∀ x ∈ l, f x := by
  induction l with
  | nil => simp
  | cons _ _ ih => grind

namespace PrimeCert

/-- `f` holds at each of the `len` elements `start, start + step, …`, as a `Bool`.
`forallB_iff` states this as an ordinary `∀`. -/
noncomputable def forallB (f : ℕ → Bool) (start len : ℕ) (step : ℕ) : Bool :=
  len.rec true fun n b ↦ (f ((n.mul step).add start)).and b

@[simp] theorem forallB_zero (f : ℕ → Bool) (start step : ℕ) :
    forallB f start 0 step = true :=
  rfl

@[simp] theorem forallB_succ (f : ℕ → Bool) (start len step : ℕ) :
    forallB f start (len + 1) step =
      (f ((len.mul step).add start)).and (forallB f start len step) :=
  rfl

/-- Read the fold as a statement about the indices `0` to `len`, whose elements are
`n * step + start`. -/
theorem forallB_iff (f : ℕ → Bool) (start len step : ℕ) :
    forallB f start len step ↔ ∀ n < len, f (n * step + start) := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [forallB_succ, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hlt⟩ i hi
      rcases le_or_gt n i with hni | hin
      · have : i = n := by omega
        simpa [this] using h
      · exact hlt i hin
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-- Read a fold whose first element is `start * step + r` as a statement about the indices from
`start` to `start + len`. -/
theorem forallB_iff' (f : ℕ → Bool) (start r len step : ℕ) :
    forallB f (start * step + r) len step ↔
    ∀ n, start ≤ n → n < start + len → f (n * step + r) := by
  simp_rw [forallB_iff, ← add_assoc, ← add_mul, le_iff_exists_add, exists_imp,
    forall_eq_apply_imp_iff, add_lt_add_iff_left, add_comm]

/-- Read the fold over `start, start + step, …` as a statement about every `n` below `len * step`
whose remainder mod `step` is `start`. -/
theorem forallB_of_mod (f : ℕ → Bool) {start len step : ℕ}
    (h : forallB f start len step) : ∀ n < len * step, n % step = start → f n := by
  grind [forallB_iff, Nat.div_lt_of_lt_mul, Nat.div_add_mod']

end PrimeCert

theorem pocklington_test (N F₁ : ℕ) (hn₀ : 0 < N) (hf₁ : F₁ ∣ N - 1)
    (primitive : ∀ p ∈ F₁.primeFactors, ∃ a : ℕ, a ^ (N - 1) ≡ 1 [MOD N] ∧
      Nat.gcd (a ^ ((N - 1) / p) - 1) N = 1)
    (p : ℕ) (hp : p.Prime) (hpn : p ∣ N) : p ≡ 1 [MOD F₁] := by
  by_cases hn₁ : N = 1
  · rw [hn₁, Nat.dvd_one] at hpn
    exact absurd (hpn ▸ hp) Nat.not_prime_one
  -- `omega` is >2x faster than `lia` here (56ms vs 144ms median over 5 runs)
  replace hn₁ : 1 < N := by omega
  have hf₀ : F₁ ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hf₁
    omega
  rw [Nat.modEq_iff_forall_prime_dvd hf₀]
  intro q hqf hq
  have := Fact.mk hp
  have := (Nat.prime_iff_card_units _).mp hp
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hp.one_le, ← this]
  obtain ⟨a, han, hanq⟩ := primitive q (Nat.mem_primeFactors.mpr ⟨hq, hqf, hf₀⟩)
  have hanp := han.of_dvd hpn
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at hanp
  let a' : (ZMod p)ˣ := Units.ofPowEqOne _ _ hanp (by grind)
  refine dvd_trans ?_ (orderOf_dvd_card (x := a'))
  have : multiplicity q F₁ ≤ multiplicity q (N - 1) := by
    rw [Nat.multiplicity_eq_factorization hq hf₀, Nat.multiplicity_eq_factorization hq (by omega)]
    exact (Nat.factorization_le_iff_dvd hf₀ (by grind)).mpr hf₁ _
  refine dvd_trans (pow_dvd_pow _ this) ?_
  refine Nat.pow_multiplicity_dvd_of_dvd_of_not_dvd_div hq ?_ ?_
  · rwa [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val]
  · rw [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val]
    unfold a'
    have : 1 ≤ a ^ ((N - 1) / q) := Nat.one_le_pow _ _ <| pos_of_ne_zero fun ha₀ ↦ by
      subst ha₀; rw [Nat.cast_zero, zero_pow (by grind)] at hanp; simp at hanp
    rw [Units.val_ofPowEqOne, ← Nat.cast_pow, Units.val_one, ← Nat.cast_one (R := ZMod p),
      ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd' this,
      ← hp.coprime_iff_not_dvd]
    rw [← Nat.coprime_iff_gcd_eq_one] at hanq
    exact hanq.symm.coprime_dvd_left hpn

theorem Nat.modEq_iff_exists_mul_add' {p q b : ℕ} (hqp : q ≤ p) :
    p ≡ q [MOD b] ↔ ∃ k, k * b + q = p := by
  rw [ModEq.comm, modEq_iff_dvd' hqp]
  rw [le_iff_exists_add'] at hqp
  obtain ⟨c, rfl⟩ := hqp
  simp_rw [add_tsub_cancel_right, add_left_inj, dvd_iff_exists_eq_mul_left, eq_comm]

namespace PrimeCert

/-- The non-square certificate: one of three conditions that rule out `r² - 8s` being a
perfect square, which is needed to exclude composite factorisations. -/
def Pocklington3Cert (r s : ℕ) : Prop :=
  s = 0 ∨ ¬ IsSquare (r ^ 2 - 8 * s) ∨ r ^ 2 < 8 * s

theorem pocklington3_test (N F R m r s : ℕ)
    (R_def : F * R + 1 = N) (r_def : R % (2 * F) = r) (s_def : R / (2 * F) = s)
    (h2n : 2 ≤ N) (odd_n : Odd N) (odd_R : Odd R)
    (primitive : ∀ p ∈ F.primeFactors, ∃ a, a ^ (N - 1) ≡ 1 [MOD N] ∧
      (a ^ ((N - 1) / p) - 1).gcd N = 1)
    (divisors : ∀ l, 1 ≤ l → l < m → ¬ l * F + 1 ∣ N)
    (bound : N + (m * F + 1) * (m * F) < (m * F + 1) * (2 * F ^ 2 + r * F + 1))
    (cert : s = 0 ∨ ¬ IsSquare (r ^ 2 - 8 * s) ∨ r ^ 2 < 8 * s) :
    Nat.Prime N := by
  simp_rw [Nat.prime_iff_not_exists_mul_eq', not_exists, not_and]
  refine ⟨by lia, fun p q h2p hpn h2q hqn hpq ↦ ?_⟩
  have := pocklington_test N F (by lia)
    (by rw [← R_def, Nat.add_sub_cancel_right]; exact dvd_mul_right _ _) primitive
  replace this := Nat.modEq_one_of_dvd_of_prime _ _ this
  have hp := this p (hpq ▸ dvd_mul_right _ _)
  have hq := this q (hpq ▸ dvd_mul_left _ _)
  rw [Nat.modEq_iff_exists_mul_add' (by lia)] at hp hq
  obtain ⟨c, rfl⟩ := hp
  obtain ⟨d, rfl⟩ := hq
  have hmc : m ≤ c := le_of_not_gt fun hcm ↦ by
    obtain hc | hc := le_or_gt 1 c
    · exact divisors c hc hcm (hpq ▸ dvd_mul_right _ _)
    · interval_cases c; rw [zero_mul] at h2p; lia
  have hmd : m ≤ d := le_of_not_gt fun hdm ↦ by
    obtain hd | hd := le_or_gt 1 d
    · exact divisors d hd hdm (hpq ▸ dvd_mul_left _ _)
    · interval_cases d; rw [zero_mul] at h2q; lia
  have hf₀ : F ≠ 0 := by rintro rfl; rw [zero_mul] at R_def; lia
  have hR₂ := Nat.div_add_mod R (2 * F)
  rw [r_def, s_def] at hR₂
  rw [show (c * F + 1) * (d * F + 1) = F * ((c * d) * F + (c + d)) + 1 by ring,
    ← R_def, add_left_inj, Nat.mul_right_inj hf₀] at hpq
  have even_F : Even F := by
    rw [← R_def, Nat.odd_add_one, Nat.not_odd_iff_even, Nat.even_mul] at odd_n
    exact odd_n.resolve_right (Nat.not_even_iff_odd.mpr odd_R)
  have odd_cd : Odd (c + d) := by
    rw [← hpq] at odd_R
    refine (Nat.odd_add'.mp odd_R).mpr <| Even.mul_left even_F _
  have even_cd : Even (c * d) := by
    rw [Nat.odd_add, ← Nat.not_even_iff_odd] at odd_cd
    rw [Nat.even_mul]; exact (em (Even c)).imp id odd_cd.mp
  have hcdr : (c + d) % (2 * F) = r := by
    obtain ⟨q, hq⟩ := even_iff_exists_two_mul.mp even_cd
    replace hpq := congr($hpq % (2 * F))
    rwa [hq, mul_right_comm, Nat.mul_add_mod, r_def] at hpq
  have hcdm : (c + d) * m ≤ c * d + m ^ 2 := by
    rw [add_mul]
    obtain ⟨c, hc⟩ := le_iff_exists_add.mp hmc
    obtain ⟨d, hd⟩ := le_iff_exists_add.mp hmd
    rw [hc, hd]
    lia
  have hcdr₁ : c + d < 2 * F + r := by
    rw [← R_def, ← hpq] at bound
    conv_lhs at bound => exact
      show _ = (c * d + m ^ 2) * F ^ 2 + (c + d) * F + (m * F + 1) by ring
    grw [← hcdm] at bound
    conv_lhs at bound => exact show _ = (m * F + 1) * ((c + d) * F + 1) by ring
    rw [mul_lt_mul_iff_right₀ (by lia), add_lt_add_iff_right] at bound
    conv_rhs at bound => exact show _ = (2 * F + r) * F by ring
    rwa [mul_lt_mul_iff_left₀ (by lia)] at bound
  have hcdr₂ := Nat.div_add_mod (c + d) (2 * F)
  rw [hcdr] at hcdr₂
  rw [← hcdr₂, add_lt_add_iff_right, mul_lt_iff_lt_one_right (by lia), Nat.lt_one_iff] at hcdr₁
  rw [hcdr₁, mul_zero, zero_add] at hcdr₂
  have hscd := hR₂.trans hpq.symm
  rw [← hcdr₂, add_left_inj, mul_right_comm, mul_left_inj' (by lia)] at hscd
  obtain cert | cert := cert
  · -- first case: s = 0
    rw [cert, mul_zero, eq_comm, mul_eq_zero] at hscd
    lia
  · -- second case: r^2-8s is not square
    have square : r ^ 2 = 8 * s + (max c d - min c d) ^ 2 := by
      rw [hcdr₂, show 8 = 4 * 2 by rfl, mul_assoc, hscd, Nat.add_sq_eq_dist_sq_add_four_mul,
        add_comm]
    rw [square, Nat.add_sub_cancel_left] at cert
    obtain cert | cert := cert
    · exact cert ⟨_, sq _⟩
    · lia

theorem Pocklington3Cert.of_prime (r s p : Nat) (hp : Nat.Prime p) (h2p : 2 < p)
    (cond : (r ^ 2 - 8 * s) ^ (p / 2) % p = p - 1) :
    Pocklington3Cert r s := by
  refine .inr <| .inl fun h ↦ ?_
  have p_odd : p % 2 = 1 := by rw [← Nat.not_even_iff, Nat.Prime.even_iff hp]; lia
  obtain ⟨a, ha⟩ := h
  rw [ha, ← sq, ← pow_mul, Nat.two_mul_odd_div_two p_odd] at cond
  replace cond := congr(($cond : ZMod p))
  have := Fact.mk hp
  rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub,
    Nat.cast_one] at cond
  have ha : (a : ZMod p) ≠ 0 := by
    rintro ha; rw [ha, zero_pow (by lia), eq_comm, neg_eq_zero] at cond; grind
  rw [ZMod.pow_card_sub_one_eq_one ha, eq_neg_iff_add_eq_zero, one_add_one_eq_two, ← Nat.cast_two,
    ZMod.natCast_eq_zero_iff] at cond
  exact not_lt_of_ge (Nat.le_of_dvd (by lia) cond) h2p

/-- How to discharge the `Pocklington3Cert` obligation:
- `zero`: `s = 0`
- `prime p hp`: witness that `r² - 8s` is a quadratic non-residue mod `p`
- `lt`: `r² < 8s` -/
inductive Pocklington3CertMode : Type
  | zero | prime (p : ℕ) (hp : Nat.Prime p) | lt

noncomputable def Pocklington3CertMode.calculate (m : Pocklington3CertMode)
    (r s : ℕ) : Bool :=
  m.rec (s.beq 0) (fun p _ ↦ (2).blt p && (powModK (r.pow 2 |>.sub <| s.mul 8) (p.div 2) p).beq
    p.pred) (r.pow 2 |>.blt <| s.mul 8)

theorem Pocklington3CertMode.to_cert (m : Pocklington3CertMode) (r s : ℕ) (h : m.calculate r s) :
    Pocklington3Cert r s := by
  cases m with
  | zero => exact .inl <| Nat.beq_eq.to_iff.mp h
  | prime p hp =>
    simp only [calculate, Nat.pow_eq, Nat.mul_eq, Nat.sub_eq, Nat.div_eq_div, Nat.pred_eq_sub_one,
      Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, mul_comm s, powModK_eq] at h
    exact .of_prime _ _ p hp h.1 h.2
  | lt => exact .inr <| .inr <| Nat.blt_eq.to_iff.mp <| mul_comm 8 s ▸ h

structure PrimePow : Type where
  (prime : ℕ) (pow : ℕ) (pf : prime.Prime) (pow_ne_zero : (0).blt pow)

noncomputable def PrimePow.toNat (pp : PrimePow) : ℕ :=
  pp.rec fun p v _ _ ↦ p.pow v

@[simp] theorem PrimePow.toNat_def (pp : PrimePow) : pp.toNat = pp.prime ^ pp.pow := rfl

theorem PrimePow.prime_dvd_toNat (pp : PrimePow) : pp.prime ∣ pp.toNat :=
  dvd_pow_self _ <| ne_of_gt <| Nat.blt_eq.to_iff.mp pp.pow_ne_zero

noncomputable def pocklington3_calculate (N e root m : ℕ) (F' : List PrimePow)
    (mode : Pocklington3CertMode) : Bool :=
  let F := Nat.mul (F'.rec 1 fun pp _ ih ↦ pp.rec fun p vp _ _ ↦ ih.mul <| p.pow vp) <| (2).pow e
  let two_F := F.mul 2
  let R := N.div F
  let r := R.mod two_F
  let s := R.div two_F
  F'.rec (powModK root (N.div 2) N |>.pred.gcd N |>.beq 1)
    (fun pp _ ih ↦ pp.rec fun p _ _ _ ↦
      (powModK root (N.div p) N |>.pred.gcd N |>.beq 1).and ih) &&
  (0).blt e &&
  (mode.calculate r s) &&
  (N.mod F |>.beq 1) &&
  (R.mod 2 |>.beq 1) &&
  (powModK root N.pred N |>.beq 1) &&
  (forallB (fun l ↦ Nat.blt 0 (N.mod l)) F.succ m.pred F) &&
  (s.mul 2 |>.add (m.pow 2) |>.blt (two_F.add r |>.mul m |>.add 2))

theorem mem_primeFactors_prod_toNat (L : List PrimePow) (p : ℕ) :
    p ∈ (L.map PrimePow.toNat |>.prod |>.primeFactors) → ∃ pp ∈ L, pp.prime = p := by
  induction L with
  | nil => simp
  | cons pp _ ih =>
    rw [List.map_cons, List.prod_cons, Nat.primeFactors_mul, List.exists_mem_cons_iff,
      Finset.mem_union, pp.toNat_def]
    · refine Or.imp ?_ ih
      · by_cases h0 : pp.pow = 0
        · rw [h0, pow_zero, Nat.primeFactors_one]; grind
        · rw [Nat.primeFactors_prime_pow h0 pp.pf]; grind
    · exact pow_ne_zero _ pp.pf.ne_zero
    · refine List.prod_ne_zero ?_
      rw [List.mem_map, not_exists]
      exact fun pp h ↦ absurd h.2 <| pow_ne_zero _ pp.pf.ne_zero

-- `omega` is >2x faster than `lia` here (57ms vs 148ms median over 5 runs)
theorem of_gcd_pred_mod_eq_one (a b : ℕ) (h : (a % b - 1).gcd b = 1)
    (hb : 2 ≤ b) : (a - 1).gcd b = 1 := by
  have hpos : 1 ≤ a % b := by
    by_cases h₀ : a % b = 0
    · rw [h₀, Nat.zero_sub, Nat.gcd_zero_left] at h; omega
    · omega
  rwa [Nat.gcd_comm, Nat.gcd_rec, ← Nat.mod_sub_of_le hpos]

/--
Inputs (not all needed):
* `N`: the number to be certified as prime
* `F`: an even divisor of `N-1`, fully factored, to be given as a literal
* `F'`: the odd part of `F`, given in factorised form
* `e`: the exponent of `2` in `F`, so that `F = 2^e * F'`
* `R`: the quotient `(N-1)/F`, odd, given as a literal.
* `root`: a pseudo-primitive root (for `F`)
* `m`: an arbitrary number (`> 0`), which should be small for better performance.
* `s, r := divmod(R, 2*F)`, given as literals
-/
theorem pocklington3_certK (N root m e : ℕ) (F' : List PrimePow)
    (mode : Pocklington3CertMode) (cert : pocklington3_calculate N e root m F' mode) :
    Nat.Prime N := by
  unfold pocklington3_calculate at cert
  extract_lets F two_F R r s at cert
  simp only [Nat.div_eq_div, powModK_eq, Nat.pred_eq_sub_one, Nat.mod_eq_mod, Nat.succ_eq_add_one,
    Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨primitive, e_pos⟩, cert⟩, hnf⟩, odd_R⟩, psp⟩, divisors⟩, bound⟩ := cert
  have R_def : F * R + 1 = N := by
    rw [← Nat.div_add_mod N F, hnf]; rfl
  have even_F : Even F :=
    (Nat.even_pow.mpr ⟨even_two, e_pos.ne'⟩).mul_left _
  have odd_N : Odd N := by
    rw [← R_def, Nat.odd_add_one, Nat.not_odd_iff_even]
    exact even_F.mul_right _
  have F_def : F = (F'.map PrimePow.toNat).prod * 2 ^ e := by
    simp only [F, Nat.mul_eq, Nat.pow_eq]
    congr 1
    clear * - F'
    induction F' with
    | nil => rfl
    | cons h _ ih => simp only [ih, List.map_cons, List.prod_cons, mul_comm h.toNat]; rfl
  have hf₀ : F ≠ 0 := by
    rw [F_def]
    refine mul_ne_zero (List.prod_ne_zero ?_) (pow_ne_zero _ <| by decide)
    rw [List.mem_map, not_exists]
    exact fun pp h ↦ absurd (h.2) <| pow_ne_zero _ pp.pf.ne_zero
  have hf₂ : 2 ≤ F := by lia
  have hn₁ : N ≠ 1 := by
    rintro rfl
    rw [add_eq_right, mul_eq_zero] at R_def
    rw [R_def.resolve_left hf₀] at odd_R
    grind
  have hn₃ : 3 ≤ N := by grind
  have dvd_F_of_mem_F' (pp) (h : pp ∈ F') : pp.prime ∣ F := by
    rw [F_def]
    exact dvd_mul_of_dvd_left (dvd_trans pp.prime_dvd_toNat <| List.dvd_prod <|
      List.mem_map_of_mem h) _
  have h_two_F : two_F = 2 * F := mul_comm F 2
  have hrs : 2 * F * s + r = R := by
    rw [← Nat.div_add_mod R (2 * F), ← h_two_F]; rfl
  refine pocklington3_test N F R m r s R_def (mul_comm 2 F ▸ rfl) (mul_comm 2 F ▸ rfl)
    (by lia) odd_N (Nat.odd_iff.mpr odd_R) ?_ ?_ ?_ ?_
  · simp only [List.rec_and, Nat.beq_eq] at primitive
    rw [F_def, ← PrimePow.toNat_def ⟨2, e, Nat.prime_two, by simpa⟩, mul_comm, ← List.prod_cons,
      ← List.map_cons]
    refine fun p hp ↦ ⟨root, ?_, ?_⟩
    · rw [Nat.ModEq, Nat.one_mod_eq_one.mpr hn₁, psp]
    · obtain ⟨pp, hpp, rfl⟩ := mem_primeFactors_prod_toNat _ _ hp
      rw [List.mem_cons] at hpp
      refine of_gcd_pred_mod_eq_one _ _ ?_ (by lia)
      obtain rfl | hpp := hpp
      · convert primitive.1 using 5
        convert Nat.div_eq_sub_mod_div.symm
        exact (Nat.odd_iff.mp odd_N).symm
      · convert primitive.2 pp hpp using 5
        convert Nat.div_eq_sub_mod_div.symm
        rw [eq_comm, ← Nat.one_mod_eq_one.mpr pp.pf.ne_one, ← Nat.ModEq]
        refine Nat.ModEq.of_dvd (dvd_F_of_mem_F' _ hpp) ?_
        rw [Nat.ModEq, Nat.one_mod_eq_one.mpr (by lia), hnf]
  · rw [show F + 1 = 1 * F + 1 by simp, forallB_iff'] at divisors
    simp only [Nat.blt_eq, Nat.pos_iff_ne_zero, ne_eq, ← Nat.dvd_iff_mod_eq_zero] at divisors
    exact fun l hl₁ hl₂ ↦ divisors l hl₁ (by lia)
  · rw [← R_def, ← hrs]
    conv_lhs => exact show _ = ((s * 2 + m ^ 2) * F + r + m) * F + 1 by ring
    conv_rhs => exact show _ = (((F * 2 + r) * m + 2) * F + r + m) * F + 1 by ring
    gcongr 5
    exact bound
  · exact mode.to_cert _ _ cert

end PrimeCert


open Polynomial Finset

namespace CyclotomicCertificate

private def value (a : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | t+1, k => if k = 0 then 1 else (a^k-1) / ∏ d ∈ k.properDivisors, value a t d

private theorem value_eq {a : ℕ} (ha : 1 < a) (t k : ℕ) (hk : k ≤ t) :
    value (a : ℤ) t k = (cyclotomic k ℤ).eval (a : ℤ) := by
  induction t generalizing k with
  | zero =>
    have he : k = 0 := by omega
    simp [he, value]
  | succ t ih =>
    rcases k with _ | k
    · simp [value]
    rw [value, if_neg (Nat.succ_ne_zero k)]
    have hp := congrArg (Polynomial.eval (a : ℤ))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos k) ℤ)
    rw [← Nat.cons_self_properDivisors (Nat.succ_ne_zero k), Finset.prod_cons] at hp
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hp
    have he : (∏ d ∈ (k+1).properDivisors, value (a:ℤ) t d) =
        ∏ d ∈ (k+1).properDivisors, (cyclotomic d ℤ).eval (a:ℤ) := by
      apply Finset.prod_congr rfl
      intro d hd
      have hlt := (Nat.mem_properDivisors.mp hd).2
      exact ih d (by omega)
    rw [he, ← hp]
    have hnonzero : (a:ℤ)^(k+1)-1 ≠ 0 := by
      exact sub_ne_zero.mpr (one_lt_pow₀ (show (1:ℤ) < a by exact_mod_cast ha) (Nat.succ_ne_zero k)).ne'
    have hprod : (∏ d ∈ (k+1).properDivisors, (cyclotomic d ℤ).eval (a:ℤ)) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hp
      exact hnonzero hp.symm
    exact Int.mul_ediv_cancel _ hprod

private theorem witness {a k p : ℕ} (ha : 1 < a) (hk : 0 < k ∧ k ≤ 400)
    (hp : p.Prime) (hc : (value (a:ℤ) k k).natAbs = p) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 400 ∧ ((cyclotomic j ℤ).eval (a:ℤ)).natAbs.Prime := by
  refine ⟨k, hk.1, hk.2, ?_⟩
  rwa [← value_eq ha k k le_rfl, hc]

end CyclotomicCertificate

namespace CyclotomicCertificate

set_option maxRecDepth 16000 in
private theorem p2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 16000 in
private theorem p3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 16000 in
private theorem p5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 16000 in
private theorem p7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 16000 in
private theorem p11 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 16000 in
private theorem p13 : Nat.Prime 13 := by norm_num

set_option maxRecDepth 16000 in
private theorem p17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 16000 in
private theorem p19 : Nat.Prime 19 := by norm_num

set_option maxRecDepth 16000 in
private theorem p23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 16000 in
private theorem p29 : Nat.Prime 29 := by norm_num

set_option maxRecDepth 16000 in
private theorem p31 : Nat.Prime 31 := by norm_num

set_option maxRecDepth 16000 in
private theorem p37 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 16000 in
private theorem p41 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 16000 in
private theorem p43 : Nat.Prime 43 := by norm_num

set_option maxRecDepth 16000 in
private theorem p47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 16000 in
private theorem p53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 16000 in
private theorem p59 : Nat.Prime 59 := by norm_num

set_option maxRecDepth 16000 in
private theorem p61 : Nat.Prime 61 := by norm_num

set_option maxRecDepth 16000 in
private theorem p67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 16000 in
private theorem p71 : Nat.Prime 71 := by norm_num

set_option maxRecDepth 16000 in
private theorem p73 : Nat.Prime 73 := by norm_num

set_option maxRecDepth 16000 in
private theorem p79 : Nat.Prime 79 := by norm_num

set_option maxRecDepth 16000 in
private theorem p83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 16000 in
private theorem p89 : Nat.Prime 89 := by norm_num

set_option maxRecDepth 16000 in
private theorem p97 : Nat.Prime 97 := by norm_num

set_option maxRecDepth 16000 in
private theorem p101 : Nat.Prime 101 := by norm_num

set_option maxRecDepth 16000 in
private theorem p103 : Nat.Prime 103 := by norm_num

set_option maxRecDepth 16000 in
private theorem p107 : Nat.Prime 107 := by norm_num

set_option maxRecDepth 16000 in
private theorem p109 : Nat.Prime 109 := by norm_num

set_option maxRecDepth 16000 in
private theorem p113 : Nat.Prime 113 := by norm_num

set_option maxRecDepth 16000 in
private theorem p127 : Nat.Prime 127 := by norm_num

set_option maxRecDepth 16000 in
private theorem p131 : Nat.Prime 131 := by norm_num

set_option maxRecDepth 16000 in
private theorem p137 : Nat.Prime 137 := by norm_num

set_option maxRecDepth 16000 in
private theorem p139 : Nat.Prime 139 := by norm_num

set_option maxRecDepth 16000 in
private theorem p149 : Nat.Prime 149 := by norm_num

set_option maxRecDepth 16000 in
private theorem p151 : Nat.Prime 151 := by norm_num

set_option maxRecDepth 16000 in
private theorem p157 : Nat.Prime 157 := by norm_num

set_option maxRecDepth 16000 in
private theorem p163 : Nat.Prime 163 := by norm_num

set_option maxRecDepth 16000 in
private theorem p167 : Nat.Prime 167 := by norm_num

set_option maxRecDepth 16000 in
private theorem p173 : Nat.Prime 173 := by norm_num

set_option maxRecDepth 16000 in
private theorem p179 : Nat.Prime 179 := by norm_num

set_option maxRecDepth 16000 in
private theorem p181 : Nat.Prime 181 := by norm_num

set_option maxRecDepth 16000 in
private theorem p191 : Nat.Prime 191 := by norm_num

set_option maxRecDepth 16000 in
private theorem p193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 16000 in
private theorem p197 : Nat.Prime 197 := by norm_num

set_option maxRecDepth 16000 in
private theorem p199 : Nat.Prime 199 := by norm_num

set_option maxRecDepth 16000 in
private theorem p211 : Nat.Prime 211 := by norm_num

set_option maxRecDepth 16000 in
private theorem p223 : Nat.Prime 223 := by norm_num

set_option maxRecDepth 16000 in
private theorem p227 : Nat.Prime 227 := by norm_num

set_option maxRecDepth 16000 in
private theorem p229 : Nat.Prime 229 := by norm_num

set_option maxRecDepth 16000 in
private theorem p233 : Nat.Prime 233 := by norm_num

set_option maxRecDepth 16000 in
private theorem p239 : Nat.Prime 239 := by norm_num

set_option maxRecDepth 16000 in
private theorem p241 : Nat.Prime 241 := by norm_num

set_option maxRecDepth 16000 in
private theorem p251 : Nat.Prime 251 := by norm_num

set_option maxRecDepth 16000 in
private theorem p257 : Nat.Prime 257 := by norm_num

set_option maxRecDepth 16000 in
private theorem p263 : Nat.Prime 263 := by norm_num

set_option maxRecDepth 16000 in
private theorem p269 : Nat.Prime 269 := by norm_num

set_option maxRecDepth 16000 in
private theorem p271 : Nat.Prime 271 := by norm_num

set_option maxRecDepth 16000 in
private theorem p277 : Nat.Prime 277 := by norm_num

set_option maxRecDepth 16000 in
private theorem p281 : Nat.Prime 281 := by norm_num

set_option maxRecDepth 16000 in
private theorem p283 : Nat.Prime 283 := by norm_num

set_option maxRecDepth 16000 in
private theorem p293 : Nat.Prime 293 := by norm_num

set_option maxRecDepth 16000 in
private theorem p307 : Nat.Prime 307 := by norm_num

set_option maxRecDepth 16000 in
private theorem p463 : Nat.Prime 463 := by norm_num

set_option maxRecDepth 16000 in
private theorem p601 : Nat.Prime 601 := by norm_num

set_option maxRecDepth 16000 in
private theorem p677 : Nat.Prime 677 := by norm_num

set_option maxRecDepth 16000 in
private theorem p757 : Nat.Prime 757 := by norm_num

set_option maxRecDepth 16000 in
private theorem p1123 : Nat.Prime 1123 := by norm_num

set_option maxRecDepth 16000 in
private theorem p1483 : Nat.Prime 1483 := by norm_num

set_option maxRecDepth 16000 in
private theorem p1723 : Nat.Prime 1723 := by norm_num

set_option maxRecDepth 16000 in
private theorem p2551 : Nat.Prime 2551 := by norm_num

set_option maxRecDepth 16000 in
private theorem p2971 : Nat.Prime 2971 := by norm_num

set_option maxRecDepth 16000 in
private theorem p3137 : Nat.Prime 3137 := by norm_num

set_option maxRecDepth 16000 in
private theorem p3307 : Nat.Prime 3307 := by norm_num

set_option maxRecDepth 16000 in
private theorem p3541 : Nat.Prime 3541 := by norm_num

set_option maxRecDepth 16000 in
private theorem p3907 : Nat.Prime 3907 := by norm_num

set_option maxRecDepth 16000 in
private theorem p4423 : Nat.Prime 4423 := by norm_num

set_option maxRecDepth 16000 in
private theorem p4831 : Nat.Prime 4831 := by norm_num

set_option maxRecDepth 16000 in
private theorem p5113 : Nat.Prime 5113 := by norm_num

set_option maxRecDepth 16000 in
private theorem p5701 : Nat.Prime 5701 := by norm_num

set_option maxRecDepth 16000 in
private theorem p6007 : Nat.Prime 6007 := by norm_num

set_option maxRecDepth 16000 in
private theorem p6163 : Nat.Prime 6163 := by norm_num

set_option maxRecDepth 16000 in
private theorem p6481 : Nat.Prime 6481 := by norm_num

set_option maxRecDepth 16000 in
private theorem p8011 : Nat.Prime 8011 := by norm_num

set_option maxRecDepth 16000 in
private theorem p8191 : Nat.Prime 8191 := by norm_num

set_option maxRecDepth 16000 in
private theorem p8837 : Nat.Prime 8837 := by norm_num

set_option maxRecDepth 16000 in
private theorem p9901 : Nat.Prime 9901 := by norm_num

set_option maxRecDepth 16000 in
private theorem p10303 : Nat.Prime 10303 := by norm_num

set_option maxRecDepth 16000 in
private theorem p11131 : Nat.Prime 11131 := by norm_num

set_option maxRecDepth 16000 in
private theorem p12433 : Nat.Prime 12433 := by norm_num

set_option maxRecDepth 16000 in
private theorem p13421 : Nat.Prime 13421 := by norm_num

set_option maxRecDepth 16000 in
private theorem p13457 : Nat.Prime 13457 := by norm_num

set_option maxRecDepth 16000 in
private theorem p13807 : Nat.Prime 13807 := by norm_num

set_option maxRecDepth 16000 in
private theorem p14281 : Nat.Prime 14281 := by norm_num

set_option maxRecDepth 16000 in
private theorem p14401 : Nat.Prime 14401 := by norm_num

set_option maxRecDepth 16000 in
private theorem p15377 : Nat.Prime 15377 := by norm_num

set_option maxRecDepth 16000 in
private theorem p17293 : Nat.Prime 17293 := by norm_num

set_option maxRecDepth 16000 in
private theorem p17957 : Nat.Prime 17957 := by norm_num

set_option maxRecDepth 16000 in
private theorem p19183 : Nat.Prime 19183 := by norm_num

set_option maxRecDepth 16000 in
private theorem p20023 : Nat.Prime 20023 := by norm_num

set_option maxRecDepth 16000 in
private theorem p20593 : Nat.Prime 20593 := by norm_num

set_option maxRecDepth 16000 in
private theorem p21317 : Nat.Prime 21317 := by norm_num

set_option maxRecDepth 16000 in
private theorem p21757 : Nat.Prime 21757 := by norm_num

set_option maxRecDepth 16000 in
private theorem p22651 : Nat.Prime 22651 := by norm_num

set_option maxRecDepth 16000 in
private theorem p23563 : Nat.Prime 23563 := by norm_num

set_option maxRecDepth 16000 in
private theorem p24181 : Nat.Prime 24181 := by norm_num

set_option maxRecDepth 16000 in
private theorem p25601 : Nat.Prime 25601 := by norm_num

set_option maxRecDepth 16000 in
private theorem p26083 : Nat.Prime 26083 := by norm_num

set_option maxRecDepth 16000 in
private theorem p26407 : Nat.Prime 26407 := by norm_num

set_option maxRecDepth 16000 in
private theorem p27061 : Nat.Prime 27061 := by norm_num

set_option maxRecDepth 16000 in
private theorem p28057 : Nat.Prime 28057 := by norm_num

set_option maxRecDepth 16000 in
private theorem p28393 : Nat.Prime 28393 := by norm_num

set_option maxRecDepth 16000 in
private theorem p28901 : Nat.Prime 28901 := by norm_num

set_option maxRecDepth 16000 in
private theorem p30103 : Nat.Prime 30103 := by norm_num

set_option maxRecDepth 16000 in
private theorem p31153 : Nat.Prime 31153 := by norm_num

set_option maxRecDepth 16000 in
private theorem p33857 : Nat.Prime 33857 := by norm_num

set_option maxRecDepth 16000 in
private theorem p35533 : Nat.Prime 35533 := by norm_num

set_option maxRecDepth 16000 in
private theorem p35911 : Nat.Prime 35911 := by norm_num

set_option maxRecDepth 16000 in
private theorem p37057 : Nat.Prime 37057 := by norm_num

set_option maxRecDepth 16000 in
private theorem p37831 : Nat.Prime 37831 := by norm_num

set_option maxRecDepth 16000 in
private theorem p41413 : Nat.Prime 41413 := by norm_num

set_option maxRecDepth 16000 in
private theorem p41617 : Nat.Prime 41617 := by norm_num

set_option maxRecDepth 16000 in
private theorem p42643 : Nat.Prime 42643 := by norm_num

set_option maxRecDepth 16000 in
private theorem p43891 : Nat.Prime 43891 := by norm_num

set_option maxRecDepth 16000 in
private theorem p46441 : Nat.Prime 46441 := by norm_num

set_option maxRecDepth 16000 in
private theorem p47743 : Nat.Prime 47743 := by norm_num

set_option maxRecDepth 16000 in
private theorem p53593 : Nat.Prime 53593 := by norm_num

set_option maxRecDepth 16000 in
private theorem p55933 : Nat.Prime 55933 := by norm_num

set_option maxRecDepth 16000 in
private theorem p60271 : Nat.Prime 60271 := by norm_num

set_option maxRecDepth 16000 in
private theorem p60763 : Nat.Prime 60763 := by norm_num

set_option maxRecDepth 16000 in
private theorem p67601 : Nat.Prime 67601 := by norm_num

set_option maxRecDepth 16000 in
private theorem p71023 : Nat.Prime 71023 := by norm_num

set_option maxRecDepth 16000 in
private theorem p74257 : Nat.Prime 74257 := by norm_num

set_option maxRecDepth 16000 in
private theorem p78121 : Nat.Prime 78121 := by norm_num

set_option maxRecDepth 16000 in
private theorem p82657 : Nat.Prime 82657 := by norm_num

set_option maxRecDepth 16000 in
private theorem p83233 : Nat.Prime 83233 := by norm_num

set_option maxRecDepth 16000 in
private theorem p84391 : Nat.Prime 84391 := by norm_num

set_option maxRecDepth 16000 in
private theorem p86143 : Nat.Prime 86143 := by norm_num

set_option maxRecDepth 16000 in
private theorem p90001 : Nat.Prime 90001 := by norm_num

set_option maxRecDepth 16000 in
private theorem p119101 : Nat.Prime 119101 :=
  PrimeCert.pocklington3_certK 119101 2 1 2 [⟨397, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p132631 : Nat.Prime 132631 :=
  PrimeCert.pocklington3_certK 132631 3 1 1 [⟨4421, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p153067 : Nat.Prime 153067 :=
  PrimeCert.pocklington3_certK 153067 2 1 1 [⟨263, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p159431 : Nat.Prime 159431 :=
  PrimeCert.pocklington3_certK 159431 17 1 1 [⟨149, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p217081 : Nat.Prime 217081 :=
  PrimeCert.pocklington3_certK 217081 11 1 3 [⟨3, 4, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p237409 : Nat.Prime 237409 :=
  PrimeCert.pocklington3_certK 237409 11 1 5 [⟨2473, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p263677 : Nat.Prime 263677 :=
  PrimeCert.pocklington3_certK 263677 2 1 2 [⟨73, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p292561 : Nat.Prime 292561 :=
  PrimeCert.pocklington3_certK 292561 7 1 4 [⟨53, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p301993 : Nat.Prime 301993 :=
  PrimeCert.pocklington3_certK 301993 5 1 3 [⟨12583, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p319411 : Nat.Prime 319411 :=
  PrimeCert.pocklington3_certK 319411 2 1 1 [⟨13, 2, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p357073 : Nat.Prime 357073 :=
  PrimeCert.pocklington3_certK 357073 5 1 4 [⟨173, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p391151 : Nat.Prime 391151 :=
  PrimeCert.pocklington3_certK 391151 13 1 1 [⟨7823, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p394201 : Nat.Prime 394201 :=
  PrimeCert.pocklington3_certK 394201 7 1 3 [⟨73, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p487313 : Nat.Prime 487313 :=
  PrimeCert.pocklington3_certK 487313 3 1 4 [⟨229, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p511627 : Nat.Prime 511627 :=
  PrimeCert.pocklington3_certK 511627 2 1 1 [⟨1201, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p644801 : Nat.Prime 644801 :=
  PrimeCert.pocklington3_certK 644801 3 1 6 [] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p732541 : Nat.Prime 732541 :=
  PrimeCert.pocklington3_certK 732541 2 1 2 [⟨421, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p922561 : Nat.Prime 922561 :=
  PrimeCert.pocklington3_certK 922561 7 1 6 [⟨31, 2, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1530601 : Nat.Prime 1530601 :=
  PrimeCert.pocklington3_certK 1530601 11 1 3 [⟨2551, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1824841 : Nat.Prime 1824841 :=
  PrimeCert.pocklington3_certK 1824841 11 1 3 [⟨137, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1968749 : Nat.Prime 1968749 :=
  PrimeCert.pocklington3_certK 1968749 2 1 2 [⟨15877, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2127857 : Nat.Prime 2127857 :=
  PrimeCert.pocklington3_certK 2127857 3 1 4 [⟨7823, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p3500201 : Nat.Prime 3500201 :=
  PrimeCert.pocklington3_certK 3500201 3 1 3 [⟨43, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4778021 : Nat.Prime 4778021 :=
  PrimeCert.pocklington3_certK 4778021 2 1 2 [⟨47, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4988699 : Nat.Prime 4988699 :=
  PrimeCert.pocklington3_certK 4988699 2 1 1 [⟨17443, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p12896021 : Nat.Prime 12896021 :=
  PrimeCert.pocklington3_certK 12896021 2 1 2 [⟨644801, 1, p644801, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p13842121 : Nat.Prime 13842121 :=
  PrimeCert.pocklington3_certK 13842121 7 1 3 [⟨61, 2, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p17846401 : Nat.Prime 17846401 :=
  PrimeCert.pocklington3_certK 17846401 7 1 7 [⟨13, 2, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p22996651 : Nat.Prime 22996651 :=
  PrimeCert.pocklington3_certK 22996651 2 1 1 [⟨8069, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p25148801 : Nat.Prime 25148801 :=
  PrimeCert.pocklington3_certK 25148801 3 1 7 [⟨271, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p28792661 : Nat.Prime 28792661 :=
  PrimeCert.pocklington3_certK 28792661 2 1 2 [⟨73, 1, (by norm_num), by decide⟩] (.prime 11 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p47482849 : Nat.Prime 47482849 :=
  PrimeCert.pocklington3_certK 47482849 11 1 5 [⟨2617, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p48037081 : Nat.Prime 48037081 :=
  PrimeCert.pocklington3_certK 48037081 17 1 3 [⟨83, 1, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p52822061 : Nat.Prime 52822061 :=
  PrimeCert.pocklington3_certK 52822061 2 1 2 [⟨3613, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p59274119 : Nat.Prime 59274119 :=
  PrimeCert.pocklington3_certK 59274119 7 1 1 [⟨357073, 1, p357073, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p70173073 : Nat.Prime 70173073 :=
  PrimeCert.pocklington3_certK 70173073 5 1 4 [⟨487313, 1, p487313, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p71630833 : Nat.Prime 71630833 :=
  PrimeCert.pocklington3_certK 71630833 5 1 4 [⟨23, 2, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p76602853 : Nat.Prime 76602853 :=
  PrimeCert.pocklington3_certK 76602853 2 1 2 [⟨2127857, 1, p2127857, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p80005193 : Nat.Prime 80005193 :=
  PrimeCert.pocklington3_certK 80005193 3 1 3 [⟨5179, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p115616513 : Nat.Prime 115616513 :=
  PrimeCert.pocklington3_certK 115616513 3 1 8 [⟨41057, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p141146281 : Nat.Prime 141146281 :=
  PrimeCert.pocklington3_certK 141146281 7 1 3 [⟨109, 2, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p212601841 : Nat.Prime 212601841 :=
  PrimeCert.pocklington3_certK 212601841 17 1 4 [⟨7321, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p223364311 : Nat.Prime 223364311 :=
  PrimeCert.pocklington3_certK 223364311 3 1 1 [⟨229, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p231233027 : Nat.Prime 231233027 :=
  PrimeCert.pocklington3_certK 231233027 2 1 1 [⟨115616513, 1, p115616513, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p262209281 : Nat.Prime 262209281 :=
  PrimeCert.pocklington3_certK 262209281 3 1 8 [⟨1613, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p279086341 : Nat.Prime 279086341 :=
  PrimeCert.pocklington3_certK 279086341 2 1 2 [⟨157, 1, (by norm_num), by decide⟩] (.prime 7 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p303999937 : Nat.Prime 303999937 :=
  PrimeCert.pocklington3_certK 303999937 5 1 6 [⟨2131, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p310565641 : Nat.Prime 310565641 :=
  PrimeCert.pocklington3_certK 310565641 23 1 3 [⟨61, 1, (by norm_num), by decide⟩, ⟨29, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p329708341 : Nat.Prime 329708341 :=
  PrimeCert.pocklington3_certK 329708341 2 1 2 [⟨701, 1, (by norm_num), by decide⟩] (.prime 17 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p445120421 : Nat.Prime 445120421 :=
  PrimeCert.pocklington3_certK 445120421 2 1 2 [⟨10513, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p603727801 : Nat.Prime 603727801 :=
  PrimeCert.pocklington3_certK 603727801 11 1 3 [⟨157, 1, (by norm_num), by decide⟩] (.prime 7 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p883050313 : Nat.Prime 883050313 :=
  PrimeCert.pocklington3_certK 883050313 5 1 3 [⟨21013, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p943280801 : Nat.Prime 943280801 :=
  PrimeCert.pocklington3_certK 943280801 3 1 5 [⟨15313, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1121479633 : Nat.Prime 1121479633 :=
  PrimeCert.pocklington3_certK 1121479633 5 1 4 [⟨61, 2, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1171316401 : Nat.Prime 1171316401 :=
  PrimeCert.pocklington3_certK 1171316401 7 1 4 [⟨37, 2, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1387398163 : Nat.Prime 1387398163 :=
  PrimeCert.pocklington3_certK 1387398163 2 1 1 [⟨231233027, 1, p231233027, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1880816081 : Nat.Prime 1880816081 :=
  PrimeCert.pocklington3_certK 1880816081 3 1 4 [⟨509, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2342560001 : Nat.Prime 2342560001 :=
  PrimeCert.pocklington3_certK 2342560001 3 1 8 [⟨11, 4, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2461933381 : Nat.Prime 2461933381 :=
  PrimeCert.pocklington3_certK 2461933381 2 1 2 [⟨4973, 1, (by norm_num), by decide⟩] (.prime 7 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2562840001 : Nat.Prime 2562840001 :=
  PrimeCert.pocklington3_certK 2562840001 11 1 6 [⟨5, 4, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2666986681 : Nat.Prime 2666986681 :=
  PrimeCert.pocklington3_certK 2666986681 11 1 3 [⟨5153, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2750006041 : Nat.Prime 2750006041 :=
  PrimeCert.pocklington3_certK 2750006041 7 1 3 [⟨229, 2, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p3249797293 : Nat.Prime 3249797293 :=
  PrimeCert.pocklington3_certK 3249797293 2 1 2 [⟨12896021, 1, p12896021, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p3276517921 : Nat.Prime 3276517921 :=
  PrimeCert.pocklington3_certK 3276517921 7 1 5 [⟨13, 4, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p3544475761 : Nat.Prime 3544475761 :=
  PrimeCert.pocklington3_certK 3544475761 11 1 4 [⟨61, 2, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p3782742017 : Nat.Prime 3782742017 :=
  PrimeCert.pocklington3_certK 3782742017 3 1 12 [] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p3859624501 : Nat.Prime 3859624501 :=
  PrimeCert.pocklington3_certK 3859624501 2 1 2 [⟨1069, 1, (by norm_num), by decide⟩] (.prime 11 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p3953375501 : Nat.Prime 3953375501 :=
  PrimeCert.pocklington3_certK 3953375501 2 1 2 [⟨17, 2, (by norm_num), by decide⟩, ⟨251, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4081021561 : Nat.Prime 4081021561 :=
  PrimeCert.pocklington3_certK 4081021561 13 1 3 [⟨173, 1, (by norm_num), by decide⟩] (.prime 23 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4178766091 : Nat.Prime 4178766091 :=
  PrimeCert.pocklington3_certK 4178766091 2 1 1 [⟨433, 1, (by norm_num), by decide⟩, ⟨149, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4244897281 : Nat.Prime 4244897281 :=
  PrimeCert.pocklington3_certK 4244897281 31 1 9 [⟨61, 1, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4345561601 : Nat.Prime 4345561601 :=
  PrimeCert.pocklington3_certK 4345561601 3 1 9 [⟨1321, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4640402521 : Nat.Prime 4640402521 :=
  PrimeCert.pocklington3_certK 4640402521 7 1 3 [⟨29, 2, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4802611441 : Nat.Prime 4802611441 :=
  PrimeCert.pocklington3_certK 4802611441 7 1 4 [⟨6917, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4950230741 : Nat.Prime 4950230741 :=
  PrimeCert.pocklington3_certK 4950230741 2 1 2 [⟨73, 1, (by norm_num), by decide⟩, ⟨53, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p5236041961 : Nat.Prime 5236041961 :=
  PrimeCert.pocklington3_certK 5236041961 7 1 3 [⟨269, 2, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p5549114897 : Nat.Prime 5549114897 :=
  PrimeCert.pocklington3_certK 5549114897 3 1 4 [⟨15271, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p5657051951 : Nat.Prime 5657051951 :=
  PrimeCert.pocklington3_certK 5657051951 11 1 1 [⟨389, 1, (by norm_num), by decide⟩, ⟨193, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p5740013401 : Nat.Prime 5740013401 :=
  PrimeCert.pocklington3_certK 5740013401 7 1 3 [⟨37813, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p5908670381 : Nat.Prime 5908670381 :=
  PrimeCert.pocklington3_certK 5908670381 2 1 2 [⟨7673, 1, (by norm_num), by decide⟩] (.prime 11 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p6620731261 : Nat.Prime 6620731261 :=
  PrimeCert.pocklington3_certK 6620731261 2 1 2 [⟨2389, 1, (by norm_num), by decide⟩] (.prime 13 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p6667273471 : Nat.Prime 6667273471 :=
  PrimeCert.pocklington3_certK 6667273471 3 1 1 [⟨521, 1, (by norm_num), by decide⟩, ⟨157, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p7676563457 : Nat.Prime 7676563457 :=
  PrimeCert.pocklington3_certK 7676563457 3 1 12 [] (.prime 17 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p7754717521 : Nat.Prime 7754717521 :=
  PrimeCert.pocklington3_certK 7754717521 7 1 4 [⟨8821, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p7992449401 : Nat.Prime 7992449401 :=
  PrimeCert.pocklington3_certK 7992449401 7 1 3 [⟨23, 2, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p13564461457 : Nat.Prime 13564461457 :=
  PrimeCert.pocklington3_certK 13564461457 5 1 4 [⟨181, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p16936647121 : Nat.Prime 16936647121 :=
  PrimeCert.pocklington3_certK 16936647121 29 1 4 [⟨3833, 1, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p61070817601 : Nat.Prime 61070817601 :=
  PrimeCert.pocklington3_certK 61070817601 7 1 6 [⟨2347, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p224561296787 : Nat.Prime 224561296787 :=
  PrimeCert.pocklington3_certK 224561296787 2 1 1 [⟨4988699, 1, p4988699, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p399917037031 : Nat.Prime 399917037031 :=
  PrimeCert.pocklington3_certK 399917037031 3 1 1 [⟨2437, 1, (by norm_num), by decide⟩, ⟨1069, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p438668366137 : Nat.Prime 438668366137 :=
  PrimeCert.pocklington3_certK 438668366137 5 1 3 [⟨1069, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p654022685443 : Nat.Prime 654022685443 :=
  PrimeCert.pocklington3_certK 654022685443 2 1 1 [⟨1249, 1, (by norm_num), by decide⟩, ⟨199, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p742912017121 : Nat.Prime 742912017121 :=
  PrimeCert.pocklington3_certK 742912017121 11 1 5 [⟨1303, 1, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2098303812601 : Nat.Prime 2098303812601 :=
  PrimeCert.pocklington3_certK 2098303812601 7 1 3 [⟨59274119, 1, p59274119, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2333350772341 : Nat.Prime 2333350772341 :=
  PrimeCert.pocklington3_certK 2333350772341 2 1 2 [⟨4447, 1, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p8897836752781 : Nat.Prime 8897836752781 :=
  PrimeCert.pocklington3_certK 8897836752781 2 1 2 [⟨153067, 1, p153067, by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p11016462577051 : Nat.Prime 11016462577051 :=
  PrimeCert.pocklington3_certK 11016462577051 2 1 1 [⟨7351, 1, (by norm_num), by decide⟩, ⟨149, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p11674274614609 : Nat.Prime 11674274614609 :=
  PrimeCert.pocklington3_certK 11674274614609 7 1 4 [⟨25148801, 1, p25148801, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p16157823282721 : Nat.Prime 16157823282721 :=
  PrimeCert.pocklington3_certK 16157823282721 11 1 5 [⟨53, 3, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p16806825723601 : Nat.Prime 16806825723601 :=
  PrimeCert.pocklington3_certK 16806825723601 17 1 4 [⟨5113, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p25002115044733 : Nat.Prime 25002115044733 :=
  PrimeCert.pocklington3_certK 25002115044733 2 1 2 [⟨19, 3, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p41631195371767 : Nat.Prime 41631195371767 :=
  PrimeCert.pocklington3_certK 41631195371767 3 1 1 [⟨4969, 1, (by norm_num), by decide⟩, ⟨2647, 1, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p48551233240513 : Nat.Prime 48551233240513 :=
  PrimeCert.pocklington3_certK 48551233240513 5 1 6 [⟨191, 3, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p61085389725361 : Nat.Prime 61085389725361 :=
  PrimeCert.pocklington3_certK 61085389725361 19 1 4 [⟨281, 1, (by norm_num), by decide⟩, ⟨271, 1, (by norm_num), by decide⟩] (.prime 11 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p117037014538627 : Nat.Prime 117037014538627 :=
  PrimeCert.pocklington3_certK 117037014538627 2 1 1 [⟨853, 1, (by norm_num), by decide⟩, ⟨163, 1, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p169145005496461 : Nat.Prime 169145005496461 :=
  PrimeCert.pocklington3_certK 169145005496461 2 1 2 [⟨433, 1, (by norm_num), by decide⟩, ⟨139, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p396109924202611 : Nat.Prime 396109924202611 :=
  PrimeCert.pocklington3_certK 396109924202611 2 1 1 [⟨271, 3, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p490563386242441 : Nat.Prime 490563386242441 :=
  PrimeCert.pocklington3_certK 490563386242441 11 1 3 [⟨26227, 1, (by norm_num), by decide⟩] (.prime 7 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p589824581036191 : Nat.Prime 589824581036191 :=
  PrimeCert.pocklington3_certK 589824581036191 3 1 1 [⟨1387398163, 1, p1387398163, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p697979488493827 : Nat.Prime 697979488493827 :=
  PrimeCert.pocklington3_certK 697979488493827 2 1 1 [⟨4243, 1, (by norm_num), by decide⟩, ⟨1321, 1, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2681921038140191 : Nat.Prime 2681921038140191 :=
  PrimeCert.pocklington3_certK 2681921038140191 7 1 1 [⟨132631, 1, p132631, by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2936286128417731 : Nat.Prime 2936286128417731 :=
  PrimeCert.pocklington3_certK 2936286128417731 2 1 1 [⟨8897836752781, 1, p8897836752781, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p17181861667239601 : Nat.Prime 17181861667239601 :=
  PrimeCert.pocklington3_certK 17181861667239601 7 1 4 [⟨107, 4, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p36764961690006289 : Nat.Prime 36764961690006289 :=
  PrimeCert.pocklington3_certK 36764961690006289 7 1 4 [⟨511627, 1, p511627, by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p51963194757316081 : Nat.Prime 51963194757316081 :=
  PrimeCert.pocklington3_certK 51963194757316081 11 1 4 [⟨263677, 1, p263677, by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p60081451169922001 : Nat.Prime 60081451169922001 :=
  PrimeCert.pocklington3_certK 60081451169922001 11 1 4 [⟨1968749, 1, p1968749, by decide⟩] (.prime 7 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p441179540280075469 : Nat.Prime 441179540280075469 :=
  PrimeCert.pocklington3_certK 441179540280075469 2 1 2 [⟨36764961690006289, 1, p36764961690006289, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1151901497068423921 : Nat.Prime 1151901497068423921 :=
  PrimeCert.pocklington3_certK 1151901497068423921 11 1 4 [⟨301993, 1, p301993, by decide⟩] (.prime 11 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1487319446744617201 : Nat.Prime 1487319446744617201 :=
  PrimeCert.pocklington3_certK 1487319446744617201 19 1 4 [⟨7187, 1, (by norm_num), by decide⟩, ⟨269, 1, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1559555708812695313 : Nat.Prime 1559555708812695313 :=
  PrimeCert.pocklington3_certK 1559555708812695313 5 1 4 [⟨883050313, 1, p883050313, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2459374189984879201 : Nat.Prime 2459374189984879201 :=
  PrimeCert.pocklington3_certK 2459374189984879201 7 1 5 [⟨199, 4, (by norm_num), by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2758390168567407151 : Nat.Prime 2758390168567407151 :=
  PrimeCert.pocklington3_certK 2758390168567407151 3 1 1 [⟨8161, 1, (by norm_num), by decide⟩, ⟨1031, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4236788916445091761 : Nat.Prime 4236788916445091761 :=
  PrimeCert.pocklington3_certK 4236788916445091761 7 1 4 [⟨71, 4, (by norm_num), by decide⟩] (.prime 11 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p4894089763731084001 : Nat.Prime 4894089763731084001 :=
  PrimeCert.pocklington3_certK 4894089763731084001 11 1 5 [⟨971, 1, (by norm_num), by decide⟩, ⟨419, 1, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p8649270237608151841 : Nat.Prime 8649270237608151841 :=
  PrimeCert.pocklington3_certK 8649270237608151841 11 1 5 [⟨159431, 1, p159431, by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p14629523839100351479 : Nat.Prime 14629523839100351479 :=
  PrimeCert.pocklington3_certK 14629523839100351479 3 1 1 [⟨11674274614609, 1, p11674274614609, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p20248745063943374161 : Nat.Prime 20248745063943374161 :=
  PrimeCert.pocklington3_certK 20248745063943374161 11 1 4 [⟨37, 4, (by norm_num), by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p40997198072299574641 : Nat.Prime 40997198072299574641 :=
  PrimeCert.pocklington3_certK 40997198072299574641 11 1 4 [⟨12097, 1, (by norm_num), by decide⟩, ⟨8009, 1, (by norm_num), by decide⟩] (.prime 13 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p59105668059197932127 : Nat.Prime 59105668059197932127 :=
  PrimeCert.pocklington3_certK 59105668059197932127 5 1 1 [⟨3249797293, 1, p3249797293, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p2346320474383711003267 : Nat.Prime 2346320474383711003267 :=
  PrimeCert.pocklington3_certK 2346320474383711003267 2 1 1 [⟨319411, 1, p319411, by decide⟩, ⟨5591, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p13076104954312123998277 : Nat.Prime 13076104954312123998277 :=
  PrimeCert.pocklington3_certK 13076104954312123998277 2 1 2 [⟨224561296787, 1, p224561296787, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p700994606958659438042689 : Nat.Prime 700994606958659438042689 :=
  PrimeCert.pocklington3_certK 700994606958659438042689 13 1 6 [⟨80005193, 1, p80005193, by decide⟩] (.prime 7 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p3416516508195339882861023497 : Nat.Prime 3416516508195339882861023497 :=
  PrimeCert.pocklington3_certK 3416516508195339882861023497 5 1 3 [⟨197, 2, (by norm_num), by decide⟩, ⟨36013, 1, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p9268083170677055675093747311 : Nat.Prime 9268083170677055675093747311 :=
  PrimeCert.pocklington3_certK 9268083170677055675093747311 3 1 1 [⟨2936286128417731, 1, p2936286128417731, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p38388136780797099494125767841 : Nat.Prime 38388136780797099494125767841 :=
  PrimeCert.pocklington3_certK 38388136780797099494125767841 19 1 5 [⟨237409, 1, p237409, by decide⟩, ⟨241, 2, (by norm_num), by decide⟩] (.prime 23 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1719123581448138027562643544243028633 : Nat.Prime 1719123581448138027562643544243028633 :=
  PrimeCert.pocklington3_certK 1719123581448138027562643544243028633 5 1 3 [⟨47482849, 1, p47482849, by decide⟩, ⟨217081, 1, p217081, by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p9728856030052409345441917701015540001 : Nat.Prime 9728856030052409345441917701015540001 :=
  PrimeCert.pocklington3_certK 9728856030052409345441917701015540001 11 1 5 [⟨1559555708812695313, 1, p1559555708812695313, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p3300858755870761330802332018946952560321 : Nat.Prime 3300858755870761330802332018946952560321 :=
  PrimeCert.pocklington3_certK 3300858755870761330802332018946952560321 3 1 6 [⟨5549114897, 1, p5549114897, by decide⟩, ⟨303999937, 1, p303999937, by decide⟩] .zero (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p35792133474583554973841412894654212574781 : Nat.Prime 35792133474583554973841412894654212574781 :=
  PrimeCert.pocklington3_certK 35792133474583554973841412894654212574781 2 1 2 [⟨76602853, 1, p76602853, by decide⟩, ⟨70173073, 1, p70173073, by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p286766907934000005344533511826140260681801 : Nat.Prime 286766907934000005344533511826140260681801 :=
  PrimeCert.pocklington3_certK 286766907934000005344533511826140260681801 7 1 3 [⟨67, 9, (by norm_num), by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p1484520425576434196455942238665054573307722183 : Nat.Prime 1484520425576434196455942238665054573307722183 :=
  PrimeCert.pocklington3_certK 1484520425576434196455942238665054573307722183 3 1 1 [⟨14629523839100351479, 1, p14629523839100351479, by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p60642762024776630618548144033976511585264903474210444721 : Nat.Prime 60642762024776630618548144033976511585264903474210444721 :=
  PrimeCert.pocklington3_certK 60642762024776630618548144033976511585264903474210444721 11 1 4 [⟨441179540280075469, 1, p441179540280075469, by decide⟩] (.prime 5 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 : Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 :=
  PrimeCert.pocklington3_certK 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 43 1 12 [⟨13076104954312123998277, 1, p13076104954312123998277, by decide⟩, ⟨59105668059197932127, 1, p59105668059197932127, by decide⟩] (.prime 3 (by norm_num)) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem p18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001 : Nat.Prime 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001 :=
  PrimeCert.pocklington3_certK 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001 17 1 4 [⟨589824581036191, 1, p589824581036191, by decide⟩, ⟨2098303812601, 1, p2098303812601, by decide⟩, ⟨3, 25, (by norm_num), by decide⟩, ⟨61070817601, 1, p61070817601, by decide⟩, ⟨22996651, 1, p22996651, by decide⟩, ⟨1530601, 1, p1530601, by decide⟩, ⟨394201, 1, p394201, by decide⟩, ⟨391151, 1, p391151, by decide⟩, ⟨119101, 1, p119101, by decide⟩, ⟨26251, 1, (by norm_num), by decide⟩, ⟨9601, 1, (by norm_num), by decide⟩, ⟨8951, 1, (by norm_num), by decide⟩, ⟨4561, 1, (by norm_num), by decide⟩] (.prime 11 (by norm_num)) (by decide +kernel)

end CyclotomicCertificate

namespace CyclotomicCertificate

/-- The cyclotomic index and a certified prime value for one input. -/
private structure Row where
  k : ℕ
  p : ℕ
  prime : p.Prime

set_option maxRecDepth 16000 in
private def rows : Array Row := #[
  ⟨2, 3, p3⟩,
  ⟨1, 2, p2⟩,
  ⟨1, 3, p3⟩,
  ⟨3, 31, p31⟩,
  ⟨1, 5, p5⟩,
  ⟨6, 43, p43⟩,
  ⟨1, 7, p7⟩,
  ⟨6, 73, p73⟩,
  ⟨2, 11, p11⟩,
  ⟨10, 13421, p13421⟩,
  ⟨1, 11, p11⟩,
  ⟨6, 157, p157⟩,
  ⟨1, 13, p13⟩,
  ⟨3, 241, p241⟩,
  ⟨2, 17, p17⟩,
  ⟨3, 307, p307⟩,
  ⟨1, 17, p17⟩,
  ⟨20, 16936647121, p16936647121⟩,
  ⟨1, 19, p19⟩,
  ⟨3, 463, p463⟩,
  ⟨2, 23, p23⟩,
  ⟨5, 292561, p292561⟩,
  ⟨1, 23, p23⟩,
  ⟨6, 601, p601⟩,
  ⟨4, 677, p677⟩,
  ⟨3, 757, p757⟩,
  ⟨2, 29, p29⟩,
  ⟨5, 732541, p732541⟩,
  ⟨1, 29, p29⟩,
  ⟨12, 922561, p922561⟩,
  ⟨1, 31, p31⟩,
  ⟨3, 1123, p1123⟩,
  ⟨6, 1123, p1123⟩,
  ⟨22, 2681921038140191, p2681921038140191⟩,
  ⟨2, 37, p37⟩,
  ⟨10, 1824841, p1824841⟩,
  ⟨1, 37, p37⟩,
  ⟨6, 1483, p1483⟩,
  ⟨2, 41, p41⟩,
  ⟨3, 1723, p1723⟩,
  ⟨1, 41, p41⟩,
  ⟨5, 3500201, p3500201⟩,
  ⟨1, 43, p43⟩,
  ⟨20, 16806825723601, p16806825723601⟩,
  ⟨2, 47, p47⟩,
  ⟨10, 4778021, p4778021⟩,
  ⟨1, 47, p47⟩,
  ⟨14, 13564461457, p13564461457⟩,
  ⟨3, 2551, p2551⟩,
  ⟨6, 2551, p2551⟩,
  ⟨2, 53, p53⟩,
  ⟨15, 61085389725361, p61085389725361⟩,
  ⟨1, 53, p53⟩,
  ⟨6, 2971, p2971⟩,
  ⟨4, 3137, p3137⟩,
  ⟨3, 3307, p3307⟩,
  ⟨2, 59, p59⟩,
  ⟨3, 3541, p3541⟩,
  ⟨1, 59, p59⟩,
  ⟨12, 13842121, p13842121⟩,
  ⟨1, 61, p61⟩,
  ⟨6, 3907, p3907⟩,
  ⟨204, 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721, p39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721⟩,
  ⟨12, 17846401, p17846401⟩,
  ⟨2, 67, p67⟩,
  ⟨6, 4423, p4423⟩,
  ⟨1, 67, p67⟩,
  ⟨3, 4831, p4831⟩,
  ⟨2, 71, p71⟩,
  ⟨3, 5113, p5113⟩,
  ⟨1, 71, p71⟩,
  ⟨5, 28792661, p28792661⟩,
  ⟨1, 73, p73⟩,
  ⟨3, 5701, p5701⟩,
  ⟨6, 5701, p5701⟩,
  ⟨3, 6007, p6007⟩,
  ⟨2, 79, p79⟩,
  ⟨6, 6163, p6163⟩,
  ⟨1, 79, p79⟩,
  ⟨6, 6481, p6481⟩,
  ⟨2, 83, p83⟩,
  ⟨5, 48037081, p48037081⟩,
  ⟨1, 83, p83⟩,
  ⟨5, 52822061, p52822061⟩,
  ⟨14, 399917037031, p399917037031⟩,
  ⟨7, 438668366137, p438668366137⟩,
  ⟨2, 89, p89⟩,
  ⟨3, 8011, p8011⟩,
  ⟨1, 89, p89⟩,
  ⟨6, 8191, p8191⟩,
  ⟨12, 71630833, p71630833⟩,
  ⟨7, 654022685443, p654022685443⟩,
  ⟨4, 8837, p8837⟩,
  ⟨7, 742912017121, p742912017121⟩,
  ⟨2, 97, p97⟩,
  ⟨42, 700994606958659438042689, p700994606958659438042689⟩,
  ⟨1, 97, p97⟩,
  ⟨3, 9901, p9901⟩,
  ⟨2, 101, p101⟩,
  ⟨3, 10303, p10303⟩,
  ⟨1, 101, p101⟩,
  ⟨19, 1719123581448138027562643544243028633, p1719123581448138027562643544243028633⟩,
  ⟨1, 103, p103⟩,
  ⟨3, 11131, p11131⟩,
  ⟨2, 107, p107⟩,
  ⟨24, 17181861667239601, p17181861667239601⟩,
  ⟨1, 107, p107⟩,
  ⟨12, 141146281, p141146281⟩,
  ⟨1, 109, p109⟩,
  ⟨3, 12433, p12433⟩,
  ⟨2, 113, p113⟩,
  ⟨23, 1484520425576434196455942238665054573307722183, p1484520425576434196455942238665054573307722183⟩,
  ⟨1, 113, p113⟩,
  ⟨7, 2333350772341, p2333350772341⟩,
  ⟨4, 13457, p13457⟩,
  ⟨3, 13807, p13807⟩,
  ⟨6, 13807, p13807⟩,
  ⟨3, 14281, p14281⟩,
  ⟨4, 14401, p14401⟩,
  ⟨10, 212601841, p212601841⟩,
  ⟨5, 223364311, p223364311⟩,
  ⟨15, 51963194757316081, p51963194757316081⟩,
  ⟨4, 15377, p15377⟩,
  ⟨30, 60081451169922001, p60081451169922001⟩,
  ⟨2, 127, p127⟩,
  ⟨5, 262209281, p262209281⟩,
  ⟨1, 127, p127⟩,
  ⟨5, 279086341, p279086341⟩,
  ⟨2, 131, p131⟩,
  ⟨3, 17293, p17293⟩,
  ⟨1, 131, p131⟩,
  ⟨10, 310565641, p310565641⟩,
  ⟨4, 17957, p17957⟩,
  ⟨10, 329708341, p329708341⟩,
  ⟨2, 137, p137⟩,
  ⟨11, 2346320474383711003267, p2346320474383711003267⟩,
  ⟨1, 137, p137⟩,
  ⟨6, 19183, p19183⟩,
  ⟨1, 139, p139⟩,
  ⟨3, 20023, p20023⟩,
  ⟨6, 20023, p20023⟩,
  ⟨3, 20593, p20593⟩,
  ⟨6, 20593, p20593⟩,
  ⟨5, 445120421, p445120421⟩,
  ⟨4, 21317, p21317⟩,
  ⟨3, 21757, p21757⟩,
  ⟨2, 149, p149⟩,
  ⟨7, 11016462577051, p11016462577051⟩,
  ⟨1, 149, p149⟩,
  ⟨6, 22651, p22651⟩,
  ⟨1, 151, p151⟩,
  ⟨3, 23563, p23563⟩,
  ⟨6, 23563, p23563⟩,
  ⟨3, 24181, p24181⟩,
  ⟨2, 157, p157⟩,
  ⟨10, 603727801, p603727801⟩,
  ⟨1, 157, p157⟩,
  ⟨9, 16157823282721, p16157823282721⟩,
  ⟨4, 25601, p25601⟩,
  ⟨3, 26083, p26083⟩,
  ⟨2, 163, p163⟩,
  ⟨6, 26407, p26407⟩,
  ⟨1, 163, p163⟩,
  ⟨6, 27061, p27061⟩,
  ⟨2, 167, p167⟩,
  ⟨3, 28057, p28057⟩,
  ⟨1, 167, p167⟩,
  ⟨6, 28393, p28393⟩,
  ⟨4, 28901, p28901⟩,
  ⟨9, 25002115044733, p25002115044733⟩,
  ⟨2, 173, p173⟩,
  ⟨3, 30103, p30103⟩,
  ⟨1, 173, p173⟩,
  ⟨5, 943280801, p943280801⟩,
  ⟨3, 31153, p31153⟩,
  ⟨6, 31153, p31153⟩,
  ⟨2, 179, p179⟩,
  ⟨19, 35792133474583554973841412894654212574781, p35792133474583554973841412894654212574781⟩,
  ⟨1, 179, p179⟩,
  ⟨20, 1151901497068423921, p1151901497068423921⟩,
  ⟨1, 181, p181⟩,
  ⟨12, 1121479633, p1121479633⟩,
  ⟨4, 33857, p33857⟩,
  ⟨12, 1171316401, p1171316401⟩,
  ⟨7, 41631195371767, p41631195371767⟩,
  ⟨15, 1487319446744617201, p1487319446744617201⟩,
  ⟨3, 35533, p35533⟩,
  ⟨3, 35911, p35911⟩,
  ⟨2, 191, p191⟩,
  ⟨9, 48551233240513, p48551233240513⟩,
  ⟨1, 191, p191⟩,
  ⟨6, 37057, p37057⟩,
  ⟨1, 193, p193⟩,
  ⟨6, 37831, p37831⟩,
  ⟨2, 197, p197⟩,
  ⟨28, 3416516508195339882861023497, p3416516508195339882861023497⟩,
  ⟨1, 197, p197⟩,
  ⟨24, 2459374189984879201, p2459374189984879201⟩,
  ⟨1, 199, p199⟩,
  ⟨54, 286766907934000005344533511826140260681801, p286766907934000005344533511826140260681801⟩,
  ⟨15, 2758390168567407151, p2758390168567407151⟩,
  ⟨3, 41413, p41413⟩,
  ⟨4, 41617, p41617⟩,
  ⟨40, 9728856030052409345441917701015540001, p9728856030052409345441917701015540001⟩,
  ⟨3, 42643, p42643⟩,
  ⟨6, 42643, p42643⟩,
  ⟨5, 1880816081, p1880816081⟩,
  ⟨3, 43891, p43891⟩,
  ⟨2, 211, p211⟩,
  ⟨90, 60642762024776630618548144033976511585264903474210444721, p60642762024776630618548144033976511585264903474210444721⟩,
  ⟨1, 211, p211⟩,
  ⟨24, 4236788916445091761, p4236788916445091761⟩,
  ⟨42, 9268083170677055675093747311, p9268083170677055675093747311⟩,
  ⟨3, 46441, p46441⟩,
  ⟨6, 46441, p46441⟩,
  ⟨15, 4894089763731084001, p4894089763731084001⟩,
  ⟨3, 47743, p47743⟩,
  ⟨6, 47743, p47743⟩,
  ⟨8, 2342560001, p2342560001⟩,
  ⟨7, 117037014538627, p117037014538627⟩,
  ⟨2, 223, p223⟩,
  ⟨10, 2461933381, p2461933381⟩,
  ⟨1, 223, p223⟩,
  ⟨12, 2562840001, p2562840001⟩,
  ⟨2, 227, p227⟩,
  ⟨5, 2666986681, p2666986681⟩,
  ⟨1, 227, p227⟩,
  ⟨12, 2750006041, p2750006041⟩,
  ⟨1, 229, p229⟩,
  ⟨3, 53593, p53593⟩,
  ⟨2, 233, p233⟩,
  ⟨15, 8649270237608151841, p8649270237608151841⟩,
  ⟨1, 233, p233⟩,
  ⟨7, 169145005496461, p169145005496461⟩,
  ⟨3, 55933, p55933⟩,
  ⟨6, 55933, p55933⟩,
  ⟨2, 239, p239⟩,
  ⟨5, 3276517921, p3276517921⟩,
  ⟨1, 239, p239⟩,
  ⟨28, 38388136780797099494125767841, p38388136780797099494125767841⟩,
  ⟨1, 241, p241⟩,
  ⟨175, 18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001, p18739277038825823128863025759546687793783083153768551666991681990309500679362357626267262998347958714834919777547467677932547065232824915206533458047445913721787844617626160365555267462593237999235573413074988391334690952823620362488915251975909859182543104712900847683845212717068550001⟩,
  ⟨12, 3544475761, p3544475761⟩,
  ⟨3, 60271, p60271⟩,
  ⟨3, 60763, p60763⟩,
  ⟨6, 60763, p60763⟩,
  ⟨8, 3782742017, p3782742017⟩,
  ⟨5, 3859624501, p3859624501⟩,
  ⟨2, 251, p251⟩,
  ⟨10, 3953375501, p3953375501⟩,
  ⟨1, 251, p251⟩,
  ⟨10, 4081021561, p4081021561⟩,
  ⟨5, 4178766091, p4178766091⟩,
  ⟨5, 4244897281, p4244897281⟩,
  ⟨2, 257, p257⟩,
  ⟨10, 4345561601, p4345561601⟩,
  ⟨1, 257, p257⟩,
  ⟨24, 20248745063943374161, p20248745063943374161⟩,
  ⟨4, 67601, p67601⟩,
  ⟨12, 4640402521, p4640402521⟩,
  ⟨2, 263, p263⟩,
  ⟨5, 4802611441, p4802611441⟩,
  ⟨1, 263, p263⟩,
  ⟨5, 4950230741, p4950230741⟩,
  ⟨3, 71023, p71023⟩,
  ⟨6, 71023, p71023⟩,
  ⟨2, 269, p269⟩,
  ⟨12, 5236041961, p5236041961⟩,
  ⟨1, 269, p269⟩,
  ⟨18, 396109924202611, p396109924202611⟩,
  ⟨1, 271, p271⟩,
  ⟨6, 74257, p74257⟩,
  ⟨5, 5657051951, p5657051951⟩,
  ⟨5, 5740013401, p5740013401⟩,
  ⟨2, 277, p277⟩,
  ⟨5, 5908670381, p5908670381⟩,
  ⟨1, 277, p277⟩,
  ⟨3, 78121, p78121⟩,
  ⟨2, 281, p281⟩,
  ⟨14, 490563386242441, p490563386242441⟩,
  ⟨1, 281, p281⟩,
  ⟨15, 40997198072299574641, p40997198072299574641⟩,
  ⟨1, 283, p283⟩,
  ⟨5, 6620731261, p6620731261⟩,
  ⟨10, 6667273471, p6667273471⟩,
  ⟨3, 82657, p82657⟩,
  ⟨3, 83233, p83233⟩,
  ⟨6, 83233, p83233⟩,
  ⟨3, 84391, p84391⟩,
  ⟨6, 84391, p84391⟩,
  ⟨2, 293, p293⟩,
  ⟨3, 86143, p86143⟩,
  ⟨1, 293, p293⟩,
  ⟨17, 3300858755870761330802332018946952560321, p3300858755870761330802332018946952560321⟩,
  ⟨8, 7676563457, p7676563457⟩,
  ⟨10, 7754717521, p7754717521⟩,
  ⟨14, 697979488493827, p697979488493827⟩,
  ⟨12, 7992449401, p7992449401⟩,
  ⟨4, 90001, p90001⟩]

set_option maxRecDepth 8000 in
private def row (i : Fin 299) : Row := rows[i.val]'i.isLt

set_option maxRecDepth 16000 in
private theorem table_ok : ∀ i : Fin 299,
    0 < (row i).k ∧ (row i).k ≤ 400 ∧
    (value ((i.val + 2 : ℕ):ℤ) (row i).k (row i).k).natAbs = (row i).p := by
  decide +kernel

theorem solve : OMA.R_OeisA117545_conjecture_R1.H1 := by
  intro a ha hmax
  by_cases h1 : a = 1
  · subst a
    exact ⟨2, by decide, by decide, by norm_num [Polynomial.cyclotomic_two]⟩
  let i : Fin 299 := ⟨a - 2, by omega⟩
  obtain ⟨hk, hb, hv⟩ := table_ok i
  have hi : i.val + 2 = a := by dsimp [i]; omega
  rw [hi] at hv
  exact witness (by omega) ⟨hk, hb⟩ (row i).prime hv

end CyclotomicCertificate

theorem OMA.solution : OMA.R_OeisA117545_conjecture_R1.H1 :=
  CyclotomicCertificate.solve
