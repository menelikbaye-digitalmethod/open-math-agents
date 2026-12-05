import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Mod-3/mod-5 parity lock and quadratic-residue seed exclusion for pure binary shifts

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H1` (uniform bound on pure binary-branching
primes `p in S` satisfying `exists r in S, exists r' in S, r < r' and ordCompl[2] (1 + p) = r * r'`
for a fixed odd powerful core `c`).

For every pure binary-branching shift `1 + p = 2^v * (r * r')` (`r < r'` in `S`, `v = v_2(1 + p) >= 1`),
we prove three unconditional results:
1. Unconditional elimination of all even-exponent binary shifts (`even_binary_shifts_le`):
   if neither `r` nor `r'` lies in `{3} union {w in S | 3 | 1 + w}`, then `r % 3 = r' % 3 = 1`,
   forcing `(1 + p) % 3 = 1` when `v` is even, impossible since `p >= 29` is prime. By
   `unique_shift_parent` and `demand_budget` at `3`, the number of binary shifts with even
   `v_2(1 + p)` is unconditionally at most `c.factorization 3 + 2`.
2. Mod-3 and mod-5 child-demand elimination (`child_witness_card_le`):
   by `unique_shift_parent` and `demand_budget` at `3` and `5`, at most
   `c.factorization 3 + c.factorization 5 + 4` binary shifts meet `{3, 5}` or `{w in S | 3 | 1 + w}`
   or `{w in S | 5 | 1 + w}`. Every remaining binary shift has odd `v`, `7 <= r < r'`,
   `r % 3 = r' % 3 = p % 3 = 1`, and `r % 5, r' % 5 in {1, 2, 3}`.
3. Quadratic-residue seed exclusion (`not_dvd_seed_of_eight_dvd_shift`, `high_shift_has_parent`):
   whenever `v >= 3` (`8 | 1 + p`, i.e. `p % 8 = 7`), `2` is a square modulo `p` while `(p - 1) / 2`
   is odd, so `2^((p - 1) / 2) = 1 (mod p)` and `p` can never divide `2^a + 1` for any `a`. Outside
   at most `omega(sigma*(c))` primes dividing `sigma*(c)`, every high-dyadic binary shift (`8 | 1 + p`)
   cannot be a seed root and must have a strictly larger parent `q in S` with `p | 1 + q`.

This splits the remaining odd-exponent binary-branching shifts cleanly into:
- `H1`: minimal-multiplier binary shifts `1 + p = 2 * (r * r')` (`v = 1`), where additionally
  `(r * r') % 5 != 3` (these shifts can occur as seed roots dividing `2^a + 1`).
- `H2`: high-dyadic internal binary shifts (`8 | 1 + p` with odd `v_2(1 + p) >= 3`), which are
  excluded from `2^a + 1` and guaranteed to have a strictly larger parent `q in S` (`p | 1 + q`).

Credit: @dguera
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1

/-- Uniform bound on minimal-multiplier pure binary shifts `1 + p = 2 * (r * r')` with
mod-3 and mod-5 locked children `7 <= r < r'` in `S`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
        7 ≤ r ∧ r < r' ∧ 1 + p = 2 * (r * r') ∧
        r % 3 = 1 ∧ r' % 3 = 1 ∧
        (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
        (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3) ∧
        (r * r') % 5 ≠ 3)).card ≤ K

/-- Uniform bound on high-dyadic internal pure binary shifts (`8 | 1 + p`, odd `v_2(1 + p) >= 3`),
which never divide `2^a + 1` and always admit a strictly larger parent `q in S` (`p | 1 + q`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => 8 ∣ 1 + p ∧ (1 + p).factorization 2 % 2 = 1 ∧
        ¬ p ∣ 2 ^ a + 1 ∧ (∃ q ∈ S, p < q ∧ p ∣ 1 + q) ∧
        p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
          7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r' ∧
          r % 3 = 1 ∧ r' % 3 = 1 ∧
          (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
          (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3))).card ≤ K

/-- Periodic residue of `2^v` modulo `3`. -/
theorem two_pow_mod_three (v : ℕ) : 2 ^ v % 3 = if v % 2 = 0 then 1 else 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- Odd-part divisibility `∏ q ∈ S, ordCompl[2] (1 + q) ∣ c * ∏ q ∈ S, q`. -/
theorem odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s := S) (fun q : ℕ => ordCompl[2] (1 + q))
    (fun q => 1 + q) (fun q _ => Nat.ordCompl_dvd (1 + q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1 + q))
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
  rw [hbal, show (2 * (2 ^ a * c)) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) by
    rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1 + q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + q ≠ 0))).symm
  exact (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left hm

/-- Quadratic-residue seed exclusion: no prime `p` with `8 ∣ 1 + p` (`p ≡ 7 (mod 8)`)
can divide `2^a + 1` for any `a`. -/
theorem not_dvd_seed_of_eight_dvd_shift {p a : ℕ} (hp : p.Prime) (h8 : 8 ∣ 1 + p) :
    ¬ p ∣ 2 ^ a + 1 := by
  intro hdvd
  have hle8 : 8 ≤ 1 + p := Nat.le_of_dvd (by omega : 0 < 1 + p) h8
  have hp7 : 7 ≤ p := by omega
  have hp_ne2 : p ≠ 2 := by omega
  have hp_mod8 : p % 8 = 7 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff hp_ne2).mpr (Or.inr hp_mod8)
  obtain ⟨x, hx⟩ := hsq
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hx
    have h20 : (2 : ZMod p) = 0 := hx
    have hdiv2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
    omega
  let m := (p - 1) / 2
  have hm_mul : 2 * m = p - 1 := by dsimp [m]; omega
  have hm_odd : Odd m := ⟨p / 8 * 2 + 1, by dsimp [m]; omega⟩
  have hpow1 : (2 : ZMod p) ^ m = 1 := by
    calc (2 : ZMod p) ^ m = (x * x) ^ m := by rw [hx]
      _ = (x ^ 2) ^ m := by rw [sq]
      _ = x ^ (2 * m) := by rw [← pow_mul]
      _ = x ^ (p - 1) := by rw [hm_mul]
      _ = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hz : (2 : ZMod p) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdvd
  have hn : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  have hbad : (1 : ZMod p) = -1 := calc
    (1 : ZMod p) = ((2 : ZMod p) ^ m) ^ a := by simp [hpow1]
    _ = ((2 : ZMod p) ^ a) ^ m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = -1 := by rw [hn, hm_odd.neg_one_pow]
  have htwo0 : (2 : ZMod p) = 0 := by linear_combination hbad
  have hdiv2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using htwo0)
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
  omega

/-- Every prime `p ∈ S` with `8 ∣ 1 + p` not dividing `σ*(c)` has a strictly larger
shift-parent `q ∈ S` (`p < q` and `p ∣ 1 + q`). -/
theorem high_shift_has_parent {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    (hpS : p ∈ S) (h8 : 8 ∣ 1 + p)
    (hnotsig : ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) :
    ∃ q ∈ S, p < q ∧ p ∣ 1 + q := by
  have hcov := feeding_cover ha hc hp hbal hpS
  rcases Finset.mem_union.mp hcov with hleft | hright
  · rcases Finset.mem_union.mp hleft with hseed | hsig
    · exact absurd (Finset.mem_filter.mp hseed).2
        (not_dvd_seed_of_eight_dvd_shift (hp p hpS).1 h8)
    · exact absurd (Finset.mem_filter.mp hsig).2 hnotsig
  · obtain ⟨q, hqF, hpq⟩ := Finset.mem_biUnion.mp hright
    have hqS : q ∈ S := (Finset.mem_filter.mp hqF).1
    have hdvd : p ∣ 1 + q := (Finset.mem_filter.mp hpq).2
    have hle : p ≤ 1 + q := Nat.le_of_dvd (by omega : 0 < 1 + q) hdvd
    have hpp := (hp p hpS).1
    have hqp := (hp q hqS).1
    have hp_ne2 : p ≠ 2 := fun h2 => (hp p hpS).2 (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    have hq_ne2 : q ≠ 2 := fun h2 => (hp q hqS).2 (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    have hp_odd := hpp.odd_of_ne_two hp_ne2
    have hq_odd := hqp.odd_of_ne_two hq_ne2
    have hlt : p < q := by
      by_contra! hge
      have hcases : p = q ∨ p = 1 + q := by omega
      rcases hcases with rfl | heq
      · exact hpp.not_dvd_one ((Nat.dvd_add_iff_left dvd_rfl).mpr hdvd)
      · obtain ⟨i, hi⟩ := hp_odd
        obtain ⟨j, hj⟩ := hq_odd
        omega
    exact ⟨q, hqS, hlt, hdvd⟩

/-- Pairwise disjointness of child sets bounds any set `E ⊆ S` of parents whose shifts each
contain a child in `T ⊆ S` by `T.card`. -/
theorem child_witness_card_le {a c : ℕ} {S E T : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hES : E ⊆ S) (hwit : ∀ p ∈ E, ∃ w ∈ T, w ∈ S ∧ w ∣ 1 + p) :
    E.card ≤ T.card := by
  classical
  let F (p : ℕ) := T.filter (fun w => w ∈ S ∧ w ∣ 1 + p)
  have hpos : ∀ p ∈ E, 1 ≤ (F p).card := by
    intro p hpE
    obtain ⟨w, hwT, hwS, hwdvd⟩ := hwit p hpE
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwT, hwS, hwdvd⟩⟩
  have hdisj : (E : Set ℕ).PairwiseDisjoint F := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    obtain ⟨_, hwS, hd₁⟩ := Finset.mem_filter.mp hw₁
    obtain ⟨_, _, hd₂⟩ := Finset.mem_filter.mp hw₂
    exact hne (unique_shift_parent ha hc hp hbal hwS (hES hp₁) (hES hp₂) hd₁ hd₂)
  have hsub : E.biUnion F ⊆ T := by
    intro w hw
    obtain ⟨p, _, hwF⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_filter.mp hwF).1
  calc E.card = ∑ _p ∈ E, 1 := by simp
    _ ≤ ∑ p ∈ E, (F p).card := Finset.sum_le_sum hpos
    _ = (E.biUnion F).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub

/-- Unconditional mod-3 elimination: the number of pure binary-branching shifts with even
2-adic valuation `v_2(1 + p)` is at most `c.factorization 3 + 2`. -/
theorem even_binary_shifts_le {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => (1 + p).factorization 2 % 2 = 0 ∧
      ∃ r ∈ S, ∃ r' ∈ S, r < r' ∧ ordCompl[2] (1 + p) = r * r')).card ≤
      c.factorization 3 + 2 := by
  classical
  let E := S.filter (fun p => (1 + p).factorization 2 % 2 = 0 ∧
    ∃ r ∈ S, ∃ r' ∈ S, r < r' ∧ ordCompl[2] (1 + p) = r * r')
  let T3 := insert 3 (S.filter (fun w => 3 ∣ ordCompl[2] (1 + w)))
  have hwit : ∀ p ∈ E, ∃ w ∈ T3, w ∈ S ∧ w ∣ 1 + p := by
    intro p hpE
    obtain ⟨hpS, heven, r, hrS, r', hr'S, hlt, hord⟩ := Finset.mem_filter.mp hpE
    have hrdvd : r ∣ 1 + p :=
      (dvd_mul_right r r').trans (hord ▸ Nat.ordCompl_dvd (1 + p) 2)
    have hr'dvd : r' ∣ 1 + p :=
      (dvd_mul_left r' r).trans (hord ▸ Nat.ordCompl_dvd (1 + p) 2)
    by_cases hrT : r = 3 ∨ 3 ∣ 1 + r
    · refine ⟨r, ?_, hrS, hrdvd⟩
      rcases hrT with rfl | h3r
      · exact Finset.mem_insert_self 3 _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨hrS, Nat.dvd_ordCompl_of_dvd_not_dvd h3r (by decide : ¬ 2 ∣ 3)⟩)
    · by_cases hr'T : r' = 3 ∨ 3 ∣ 1 + r'
      · refine ⟨r', ?_, hr'S, hr'dvd⟩
        rcases hr'T with rfl | h3r'
        · exact Finset.mem_insert_self 3 _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨hr'S, Nat.dvd_ordCompl_of_dvd_not_dvd h3r' (by decide : ¬ 2 ∣ 3)⟩)
      · exfalso
        push Not at hrT hr'T
        have hrp := (hp r hrS).1
        have hr'p := (hp r' hr'S).1
        have hpp := (hp p hpS).1
        have hr_ge2 := hrp.two_le
        have hr3_ne0 : r % 3 ≠ 0 := fun h =>
          hrT.1 ((hrp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h))
        have hr'3_ne0 : r' % 3 ≠ 0 := fun h =>
          hr'T.1 ((hr'p.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h))
        have hr3_ne2 : r % 3 ≠ 2 := fun h => hrT.2 (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
        have hr'3_ne2 : r' % 3 ≠ 2 := fun h => hr'T.2 (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
        have hr3 : r % 3 = 1 := by omega
        have hr'3 : r' % 3 = 1 := by omega
        have hsplit : 2 ^ ((1 + p).factorization 2) * (r * r') = 1 + p := by
          have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
          rwa [hord] at h
        have h2pos : 1 ≤ 2 ^ ((1 + p).factorization 2) := Nat.one_le_two_pow
        have hrr : 6 ≤ r * r' := Nat.mul_le_mul hr_ge2 (by omega : 3 ≤ r')
        have hmul : 6 ≤ 2 ^ ((1 + p).factorization 2) * (r * r') :=
          le_trans hrr (Nat.le_mul_of_pos_left _ (by omega))
        have hp_gt3 : 3 < p := by omega
        have hp3_ne0 : p % 3 ≠ 0 := fun h => by
          have heq := (hpp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
          omega
        have hmod : (1 + p) % 3 = 1 := by
          rw [← hsplit, Nat.mul_mod, two_pow_mod_three, if_pos heven, Nat.mul_mod r r', hr3, hr'3]
        omega
  have hE_le := child_witness_card_le ha hc hp hbal (Finset.filter_subset _ S) hwit
  have hd_ne : ∀ q ∈ S, ordCompl[2] (1 + q) ≠ 0 := fun q _ =>
    (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'
  have hbud := demand_budget hc.pos.ne' (fun q hq => (hp q hq).1) hd_ne
    (odd_demands_divide hbal) Nat.prime_three
  have h3_le : (S.filter (fun w => 3 ∣ ordCompl[2] (1 + w))).card ≤ c.factorization 3 + 1 := by
    change (S.filter (fun w => 3 ∣ ordCompl[2] (1 + w))).card ≤ _ at hbud
    split_ifs at hbud <;> omega
  have hT3_le : T3.card ≤ (S.filter (fun w => 3 ∣ ordCompl[2] (1 + w))).card + 1 :=
    Finset.card_insert_le _ _
  exact hE_le.trans (by omega)

/-- Classification of every pure binary shift outside the bounded mod-3, mod-5, and `σ*(c)`
exceptional sets into either a minimal dyadic shift (`1 + p = 2 * (r * r')`) or a high-dyadic
internal shift (`8 ∣ 1 + p` with odd `v_2(1 + p) >= 3`). -/
theorem classify_nonexceptional_binary_shift {a c p r r' : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    (hpS : p ∈ S) (hrS : r ∈ S) (hr'S : r' ∈ S) (hlt : r < r')
    (hord : ordCompl[2] (1 + p) = r * r')
    (hnotsig : ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
    (hr_exc : ¬ (r = 3 ∨ 3 ∣ 1 + r ∨ r = 5 ∨ 5 ∣ 1 + r))
    (hr'_exc : ¬ (r' = 3 ∨ 3 ∣ 1 + r' ∨ r' = 5 ∨ 5 ∣ 1 + r')) :
    7 ≤ r ∧ p % 3 = 1 ∧ r % 3 = 1 ∧ r' % 3 = 1 ∧
      (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
      (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3) ∧
      ((1 + p = 2 * (r * r') ∧ (r * r') % 5 ≠ 3) ∨
       (8 ∣ 1 + p ∧ (1 + p).factorization 2 % 2 = 1 ∧ ¬ p ∣ 2 ^ a + 1 ∧
        ∃ q ∈ S, p < q ∧ p ∣ 1 + q)) := by
  push Not at hr_exc hr'_exc
  obtain ⟨hr_ne3, hr_not3, hr_ne5, hr_not5⟩ := hr_exc
  obtain ⟨hr'_ne3, hr'_not3, hr'_ne5, hr'_not5⟩ := hr'_exc
  have hpp := (hp p hpS).1
  have hrp := (hp r hrS).1
  have hr'p := (hp r' hr'S).1
  have hp_ne2 : p ≠ 2 := fun h2 => (hp p hpS).2 (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hr_ne2 : r ≠ 2 := fun h2 => (hp r hrS).2 (h2 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hr_odd := hrp.odd_of_ne_two hr_ne2
  have hp_odd := hpp.odd_of_ne_two hp_ne2
  have hr_ge7 : 7 ≤ r := by
    have hr2 := hrp.two_le
    obtain ⟨k, hk⟩ := hr_odd
    omega
  have hr3_ne0 : r % 3 ≠ 0 := fun h =>
    hr_ne3 ((hrp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hr'3_ne0 : r' % 3 ≠ 0 := fun h =>
    hr'_ne3 ((hr'p.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hr3_ne2 : r % 3 ≠ 2 := fun h => hr_not3 (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  have hr'3_ne2 : r' % 3 ≠ 2 := fun h => hr'_not3 (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  have hr3 : r % 3 = 1 := by omega
  have hr'3 : r' % 3 = 1 := by omega
  have hr5_ne0 : r % 5 ≠ 0 := fun h =>
    hr_ne5 ((hrp.dvd_iff_eq (by decide : 5 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hr'5_ne0 : r' % 5 ≠ 0 := fun h =>
    hr'_ne5 ((hr'p.dvd_iff_eq (by decide : 5 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hr5_ne4 : r % 5 ≠ 4 := fun h => hr_not5 (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  have hr'5_ne4 : r' % 5 ≠ 4 := fun h => hr'_not5 (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  have hr5 : r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 := by omega
  have hr'5 : r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3 := by omega
  let v := (1 + p).factorization 2
  have hsplit : 2 ^ v * (r * r') = 1 + p := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rwa [hord] at h
  have hv_ge1 : 1 ≤ v := by
    apply (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 1 + p ≠ 0)).mp
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k + 1, by omega⟩
  have h2pos : 2 ≤ 2 ^ v := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv_ge1
  have hrr : 56 ≤ r * r' := Nat.mul_le_mul hr_ge7 (by omega : 8 ≤ r')
  have hmul : 56 ≤ 2 ^ v * (r * r') := le_trans hrr (Nat.le_mul_of_pos_left _ (by omega))
  have hp_gt5 : 5 < p := by omega
  have hp3_ne0 : p % 3 ≠ 0 := fun h => by
    have heq := (hpp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hp5_ne0 : p % 5 ≠ 0 := fun h => by
    have heq := (hpp.dvd_iff_eq (by decide : 5 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hv_odd : v % 2 = 1 := by
    by_contra he
    have hv0 : v % 2 = 0 := by omega
    have hmod : (1 + p) % 3 = 1 := by
      rw [← hsplit, Nat.mul_mod, two_pow_mod_three, if_pos hv0, Nat.mul_mod r r', hr3, hr'3]
    omega
  have hp3 : p % 3 = 1 := by
    have hmod : (1 + p) % 3 = 2 := by
      rw [← hsplit, Nat.mul_mod, two_pow_mod_three, if_neg (by omega), Nat.mul_mod r r', hr3, hr'3]
    omega
  refine ⟨hr_ge7, hp3, hr3, hr'3, hr5, hr'5, ?_⟩
  by_cases hv1 : v = 1
  · left
    have h1p : 1 + p = 2 * (r * r') := by
      rw [← hsplit, hv1, pow_one]
    refine ⟨h1p, ?_⟩
    intro hrr5
    have hmod5 : (1 + p) % 5 = 1 := by
      rw [h1p, Nat.mul_mod, hrr5]
    omega
  · right
    have hv_ge3 : 3 ≤ v := by omega
    have h8 : 8 ∣ 1 + p := by
      rw [← hsplit]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hv_ge3) (r * r')
    exact ⟨h8, hv_odd, not_dvd_seed_of_eight_dvd_shift hpp h8,
      high_shift_has_parent ha hc hp hbal hpS h8 hnotsig⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.H1 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  refine ⟨σ.primeFactors.card + c.factorization 3 + c.factorization 5 + 4 + K1 + K2, ?_⟩
  intro a S b u ha hS hsub hp hbal
  have ha0 : 0 < a := by omega
  let Bin := S.filter (fun p => ∃ r ∈ S, ∃ r' ∈ S, r < r' ∧ ordCompl[2] (1 + p) = r * r')
  let Sig := S.filter (fun p => p ∣ σ)
  let Exc := Bin.filter (fun p => ∃ w ∈ S, w ∣ 1 + p ∧ (w = 3 ∨ 3 ∣ 1 + w ∨ w = 5 ∨ 5 ∣ 1 + w))
  let B1 := S.filter (fun p => p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
    7 ≤ r ∧ r < r' ∧ 1 + p = 2 * (r * r') ∧
    r % 3 = 1 ∧ r' % 3 = 1 ∧
    (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
    (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3) ∧
    (r * r') % 5 ≠ 3)
  let B2 := S.filter (fun p => 8 ∣ 1 + p ∧ (1 + p).factorization 2 % 2 = 1 ∧
    ¬ p ∣ 2 ^ a + 1 ∧ (∃ q ∈ S, p < q ∧ p ∣ 1 + q) ∧
    p % 3 = 1 ∧ ∃ r ∈ S, ∃ r' ∈ S,
      7 ≤ r ∧ r < r' ∧ ordCompl[2] (1 + p) = r * r' ∧
      r % 3 = 1 ∧ r' % 3 = 1 ∧
      (r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3) ∧
      (r' % 5 = 1 ∨ r' % 5 = 2 ∨ r' % 5 = 3))
  have hcover : Bin ⊆ Sig ∪ Exc ∪ B1 ∪ B2 := by
    intro p hpBin
    obtain ⟨hpS, r, hrS, r', hr'S, hlt, hord⟩ := Finset.mem_filter.mp hpBin
    by_cases hsig : p ∣ σ
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hsig⟩)))
    · by_cases hexc : ∃ w ∈ S, w ∣ 1 + p ∧ (w = 3 ∨ 3 ∣ 1 + w ∨ w = 5 ∨ 5 ∣ 1 + w)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpBin, hexc⟩)))
      · have hrdvd : r ∣ 1 + p :=
          (dvd_mul_right r r').trans (hord ▸ Nat.ordCompl_dvd (1 + p) 2)
        have hr'dvd : r' ∣ 1 + p :=
          (dvd_mul_left r' r).trans (hord ▸ Nat.ordCompl_dvd (1 + p) 2)
        have hr_exc : ¬ (r = 3 ∨ 3 ∣ 1 + r ∨ r = 5 ∨ 5 ∣ 1 + r) :=
          fun h => hexc ⟨r, hrS, hrdvd, h⟩
        have hr'_exc : ¬ (r' = 3 ∨ 3 ∣ 1 + r' ∨ r' = 5 ∨ 5 ∣ 1 + r') :=
          fun h => hexc ⟨r', hr'S, hr'dvd, h⟩
        obtain ⟨hr7, hp3, hr3, hr'3, hr5, hr'5, hbranch⟩ :=
          classify_nonexceptional_binary_shift ha0 hc hp hbal hpS hrS hr'S hlt hord
            hsig hr_exc hr'_exc
        rcases hbranch with ⟨h1p, hrr5⟩ | ⟨h8, hvodd, hnotseed, hpar⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hpS, hp3, r, hrS, r', hr'S,
              hr7, hlt, h1p, hr3, hr'3, hr5, hr'5, hrr5⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hpS, h8, hvodd, hnotseed, hpar, hp3,
              r, hrS, r', hr'S, hr7, hlt, hord, hr3, hr'3, hr5, hr'5⟩)
  have hσ0 : σ ≠ 0 := (Finset.prod_pos fun _ _ => by omega).ne'
  have hSig_sub : Sig ⊆ σ.primeFactors := by
    intro p hpSig
    obtain ⟨hpS, hpdvd⟩ := Finset.mem_filter.mp hpSig
    exact Nat.mem_primeFactors.mpr ⟨(hp p hpS).1, hpdvd, hσ0⟩
  have hSig_le : Sig.card ≤ σ.primeFactors.card := Finset.card_le_card hSig_sub
  let T35 := ({3, 5} : Finset ℕ) ∪ S.filter (fun w => 3 ∣ ordCompl[2] (1 + w)) ∪
    S.filter (fun w => 5 ∣ ordCompl[2] (1 + w))
  have hwit35 : ∀ p ∈ Exc, ∃ w ∈ T35, w ∈ S ∧ w ∣ 1 + p := by
    intro p hpExc
    obtain ⟨_, w, hwS, hwdvd, hex⟩ := Finset.mem_filter.mp hpExc
    refine ⟨w, ?_, hwS, hwdvd⟩
    rcases hex with rfl | h3w | rfl | h5w
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hwS, Nat.dvd_ordCompl_of_dvd_not_dvd h3w (by decide : ¬ 2 ∣ 3)⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hwS, Nat.dvd_ordCompl_of_dvd_not_dvd h5w (by decide : ¬ 2 ∣ 5)⟩)
  have hExc_sub_S : Exc ⊆ S := (Finset.filter_subset _ Bin).trans (Finset.filter_subset _ S)
  have hExc_le : Exc.card ≤ T35.card := child_witness_card_le ha0 hc hp hbal hExc_sub_S hwit35
  have hd_ne : ∀ q ∈ S, ordCompl[2] (1 + q) ≠ 0 := fun q _ =>
    (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'
  have hdiv := odd_demands_divide hbal
  have hbud3 := demand_budget hc.pos.ne' (fun q hq => (hp q hq).1) hd_ne hdiv Nat.prime_three
  have hbud5 := demand_budget hc.pos.ne' (fun q hq => (hp q hq).1) hd_ne hdiv (by decide : Nat.Prime 5)
  have h3_le : (S.filter (fun w => 3 ∣ ordCompl[2] (1 + w))).card ≤ c.factorization 3 + 1 := by
    change (S.filter (fun w => 3 ∣ ordCompl[2] (1 + w))).card ≤ _ at hbud3
    split_ifs at hbud3 <;> omega
  have h5_le : (S.filter (fun w => 5 ∣ ordCompl[2] (1 + w))).card ≤ c.factorization 5 + 1 := by
    change (S.filter (fun w => 5 ∣ ordCompl[2] (1 + w))).card ≤ _ at hbud5
    split_ifs at hbud5 <;> omega
  have hT35_le : T35.card ≤ c.factorization 3 + c.factorization 5 + 4 := by
    have hu1 := Finset.card_union_le
      (({3, 5} : Finset ℕ) ∪ S.filter (fun w => 3 ∣ ordCompl[2] (1 + w)))
      (S.filter (fun w => 5 ∣ ordCompl[2] (1 + w)))
    have hu2 := Finset.card_union_le ({3, 5} : Finset ℕ)
      (S.filter (fun w => 3 ∣ ordCompl[2] (1 + w)))
    have hpair : ({3, 5} : Finset ℕ).card = 2 := by decide
    change T35.card ≤ _ at hu1
    omega
  have hB1_le : B1.card ≤ K1 := hK1 a S ha hS hsub hp hbal
  have hB2_le : B2.card ≤ K2 := hK2 a S ha hS hsub hp hbal
  have hBin_union : Bin.card ≤ Sig.card + Exc.card + B1.card + B2.card := by
    have hc0 := Finset.card_le_card hcover
    have hc1 := Finset.card_union_le (Sig ∪ Exc ∪ B1) B2
    have hc2 := Finset.card_union_le (Sig ∪ Exc) B1
    have hc3 := Finset.card_union_le Sig Exc
    omega
  change Bin.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H1_R1
