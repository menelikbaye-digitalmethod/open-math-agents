import OMAStatements.S_oeis_a335654
import Mathlib

-- Reduction oeis-a335654.R1 of A335654: Numbers m such that the elements of all Pythagorean quadruples belonging to the set of divisors are exactly their first k divisors
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- uses note #565543 (the a <= 6 case of the co-divisor lemma, extended here to a <= 10)

/-!
`main` proves Conjecture 2 outright from Conjecture 1, and splits Conjecture 1 as `H1` (every term
is divisible by `8`) and `H2` (every term is divisible by `9`).

Write a quadruple of divisors `x < y < z < w` of `m` in co-divisor form `a = m/w`, `b = m/z`,
`c = m/y`, `d = m/x`. Then `1/a^2 = 1/b^2 + 1/c^2 + 1/d^2` with `a < b < c < d`. For `a ≤ 10` the
only solutions are `(6, 7, 14, 21)` and `(8, 9, 18, 72)` (`classify`). This is a finite check by
`decide +kernel` with a square-root certificate, and it extends the lemma of desk note #565543.
For a term `m = 72 t`:
* `m/8 = 9t` is in `quadElems` via `(t, 4t, 8t, 9t)`. `quadElems` is an initial segment of the
  divisors (`first_closed`), so every divisor `≤ m/8` is in it;
* `m/10` is never in `quadElems`, hence `5 ∤ m`;
* `m/7` is in `quadElems` when `7 ∣ m`, via `(m/21, m/14, m/7, m/6)`;
* `m, m/2, m/3, m/4` are never in `quadElems`.
So the complement of `quadElems` in the divisors contains `{m, m/2, m/3, m/4}` and lies inside
`{m, m/2, m/3, m/4, m/6}`, which gives `tau(m) - k ∈ {4, 5}` (`conj2_of`).
-/

namespace OMA.R_oeis_a335654_R1

open OMA.S_oeis_a335654

/-- Every term of A335654 is divisible by `8`. -/
def H1 : Prop := ∀ m : ℕ, InSeq m → 8 ∣ m

/-- Every term of A335654 is divisible by `9`. -/
def H2 : Prop := ∀ m : ℕ, InSeq m → 9 ∣ m

/-! ### The co-divisor equation `1/a^2 = 1/b^2 + 1/c^2 + 1/d^2` with `a ≤ 10` -/

/-- The finite table behind `classify`, as one Boolean check over the admissible triples
`(a, b, c)` with `a ≤ 10`. For such a triple the last index is determined by `d ^ 2 = q`. Either `q`
is the square of one of the two solutions (or of a number `≤ c`), or `q` lies strictly between two
consecutive squares. `r` is a Newton candidate for the integer square root, used only as a
certificate. -/
theorem table (r : ℕ → ℕ)
    (hr : r = fun q => if q ≤ 1 then q else
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun g => g)
        (fun _ ih g => if (g + q / g) / 2 < g then ih ((g + q / g) / 2) else g) 100 q) :
    ((List.range 11).all fun a => (List.range 18).all fun b =>
      !(decide (a < b) && decide (b ^ 2 < 3 * a ^ 2)) || (List.range 241).all fun c =>
        !(decide (b < c) && decide (c ^ 2 * b ^ 2 < 2 * a ^ 2 * b ^ 2 + c ^ 2 * a ^ 2) &&
            decide (a ^ 2 * (b ^ 2 + c ^ 2) < b ^ 2 * c ^ 2) &&
            decide (a ^ 2 * b ^ 2 * c ^ 2 % (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) = 0)) ||
          (if r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) *
                r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) =
              a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) then
            decide (a = 6 ∧ b = 7 ∧ c = 14 ∧
              r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) = 21) ||
            decide (a = 8 ∧ b = 9 ∧ c = 18 ∧
              r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) = 72) ||
            decide (r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) ≤ c)
          else
            decide (r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) *
                r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) <
              a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) &&
            decide (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) <
              (r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) + 1) *
                (r (a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2))) + 1)))) =
      true := by
  subst hr
  decide +kernel

/-- The co-divisor equation `1/a^2 = 1/b^2 + 1/c^2 + 1/d^2` with `a < b < c < d` and `a ≤ 10`
has exactly the solutions `(6, 7, 14, 21)` and `(8, 9, 18, 72)`. -/
theorem classify {a b c d : ℕ} (ha : a ≤ 10) (ha0 : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d)
    (heq : a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2) = b ^ 2 * c ^ 2 * d ^ 2) :
    (a = 6 ∧ b = 7 ∧ c = 14 ∧ d = 21) ∨ (a = 8 ∧ b = 9 ∧ c = 18 ∧ d = 72) := by
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have hexp : b ^ 2 * c ^ 2 * d ^ 2 =
      a ^ 2 * b ^ 2 * c ^ 2 + a ^ 2 * b ^ 2 * d ^ 2 + a ^ 2 * c ^ 2 * d ^ 2 := by
    rw [← heq]; ring
  have hb : b ^ 2 < 3 * a ^ 2 := by
    have hbd : b ^ 2 < d ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have hbc2 : b ^ 2 < c ^ 2 := Nat.pow_lt_pow_left hbc (by norm_num)
    have h1 : (a ^ 2 * c ^ 2) * b ^ 2 < (a ^ 2 * c ^ 2) * d ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hbd (by positivity)
    have h2 : (a ^ 2 * d ^ 2) * b ^ 2 < (a ^ 2 * d ^ 2) * c ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hbc2 (by positivity)
    have h3 : b ^ 2 * (c ^ 2 * d ^ 2) < 3 * a ^ 2 * (c ^ 2 * d ^ 2) := by
      have e : b ^ 2 * (c ^ 2 * d ^ 2) = b ^ 2 * c ^ 2 * d ^ 2 := by ring
      rw [e, hexp]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right h3
  have hc : c ^ 2 * b ^ 2 < 2 * a ^ 2 * b ^ 2 + c ^ 2 * a ^ 2 := by
    have hcd2 : c ^ 2 < d ^ 2 := Nat.pow_lt_pow_left hcd (by norm_num)
    have h1 : (a ^ 2 * b ^ 2) * c ^ 2 < (a ^ 2 * b ^ 2) * d ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hcd2 (by positivity)
    have h3 : (c ^ 2 * b ^ 2) * d ^ 2 < (2 * a ^ 2 * b ^ 2 + c ^ 2 * a ^ 2) * d ^ 2 := by
      have e : (c ^ 2 * b ^ 2) * d ^ 2 = b ^ 2 * c ^ 2 * d ^ 2 := by ring
      rw [e, hexp]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right h3
  have ha2 : a ^ 2 ≤ 100 := by nlinarith
  have hb18 : b < 18 := by nlinarith
  have hb2 : b ^ 2 ≤ 289 := by nlinarith
  have hab2 : a ^ 2 + 1 ≤ b ^ 2 := by nlinarith
  have hc1 : c ^ 2 * (a ^ 2 + 1) ≤ c ^ 2 * b ^ 2 := Nat.mul_le_mul_left _ hab2
  have hc2' : a ^ 2 * b ^ 2 ≤ 100 * 289 := Nat.mul_le_mul ha2 hb2
  have hc2 : c ^ 2 < 57800 := by nlinarith
  have hc241 : c < 241 := by nlinarith
  have hrel : d ^ 2 * (b ^ 2 * c ^ 2) =
      a ^ 2 * b ^ 2 * c ^ 2 + d ^ 2 * (a ^ 2 * (b ^ 2 + c ^ 2)) := by
    calc d ^ 2 * (b ^ 2 * c ^ 2) = b ^ 2 * c ^ 2 * d ^ 2 := by ring
      _ = a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2) := heq.symm
      _ = a ^ 2 * b ^ 2 * c ^ 2 + d ^ 2 * (a ^ 2 * (b ^ 2 + c ^ 2)) := by ring
  have hN : 0 < a ^ 2 * b ^ 2 * c ^ 2 := by positivity
  have hPQ : a ^ 2 * (b ^ 2 + c ^ 2) < b ^ 2 * c ^ 2 := by
    by_contra hcon
    push Not at hcon
    have : d ^ 2 * (b ^ 2 * c ^ 2) ≤ d ^ 2 * (a ^ 2 * (b ^ 2 + c ^ 2)) :=
      Nat.mul_le_mul_left _ hcon
    omega
  have hD : (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) * d ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by
    rw [Nat.sub_mul]
    have e1 : b ^ 2 * c ^ 2 * d ^ 2 = d ^ 2 * (b ^ 2 * c ^ 2) := by ring
    have e2 : a ^ 2 * (b ^ 2 + c ^ 2) * d ^ 2 = d ^ 2 * (a ^ 2 * (b ^ 2 + c ^ 2)) := by ring
    rw [e1, e2]
    omega
  have hmod : a ^ 2 * b ^ 2 * c ^ 2 % (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) = 0 := by
    rw [← hD]; exact Nat.mul_mod_right _ _
  have hq : a ^ 2 * b ^ 2 * c ^ 2 / (b ^ 2 * c ^ 2 - a ^ 2 * (b ^ 2 + c ^ 2)) = d ^ 2 := by
    rw [← hD]; exact Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hPQ)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, r = fun q => if q ≤ 1 then q else
      Nat.rec (motive := fun _ => ℕ → ℕ) (fun g => g)
        (fun _ ih g => if (g + q / g) / 2 < g then ih ((g + q / g) / 2) else g) 100 q :=
    ⟨_, rfl⟩
  have h := table r hr
  simp only [List.all_eq_true, List.mem_range] at h
  have h3 := h a (by omega) b hb18
  simp only [hab, hb, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.all_eq_true, List.mem_range] at h3
  have h4 := h3 c hc241
  simp only [hbc, hc, hPQ, hmod, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    hq] at h4
  by_cases hs : r (d ^ 2) * r (d ^ 2) = d ^ 2
  · rw [if_pos hs] at h4
    have hsd : r (d ^ 2) = d := Nat.mul_self_inj.mp (hs.trans (sq d))
    rw [hsd] at h4
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h4
    rcases h4 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · rw [if_neg hs] at h4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨e1, e2⟩ := h4
    generalize r (d ^ 2) = s at e1 e2
    rw [sq] at e1 e2
    have h5 : s < d := Nat.mul_self_lt_mul_self_iff.mp e1
    have h6 : d < s + 1 := Nat.mul_self_lt_mul_self_iff.mp e2
    omega

/-! ### Quadruples of divisors -/

theorem lt_hyp {x y z w : ℕ} (hx : 0 < x) (heq : x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2) : z < w := by
  by_contra h
  push Not at h
  have h1 : w ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left h 2
  have h2 : 0 < x ^ 2 := by positivity
  have h3 : 0 ≤ y ^ 2 := Nat.zero_le _
  omega

/-- A quadruple of divisors of `m` whose largest entry `w` satisfies `m ≤ 10 w` is
`m/21, m/14, m/7, m/6` or `m/72, m/18, m/9, m/8`. -/
theorem quad_classify {m x y z w : ℕ} (hm : 0 < m) (hx : x ∣ m) (hy : y ∣ m) (hz : z ∣ m)
    (hw : w ∣ m) (hxy : x < y) (hyz : y < z) (heq : x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2)
    (hlarge : m ≤ 10 * w) :
    (m = 6 * w ∧ m = 7 * z ∧ m = 14 * y ∧ m = 21 * x) ∨
      (m = 8 * w ∧ m = 9 * z ∧ m = 18 * y ∧ m = 72 * x) := by
  have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx hm
  have hzw : z < w := lt_hyp hx0 heq
  obtain ⟨d, hd⟩ := hx
  obtain ⟨c, hc⟩ := hy
  obtain ⟨b, hb⟩ := hz
  obtain ⟨a, ha⟩ := hw
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at ha; omega
    · exact h
  have hab : a < b := by nlinarith
  have hbc : b < c := by nlinarith
  have hcd : c < d := by nlinarith
  have ha10 : a ≤ 10 := by
    have hw0 : 0 < w := by omega
    have : w * a ≤ w * 10 := by rw [← ha]; omega
    exact Nat.le_of_mul_le_mul_left this hw0
  have key : a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2) = b ^ 2 * c ^ 2 * d ^ 2 := by
    have hm2 : 0 < m ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hm2
    have e1 : m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) = (a * b * c * d) ^ 2 * x ^ 2 := by rw [hd]; ring
    have e2 : m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * y ^ 2 := by rw [hc]; ring
    have e3 : m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * z ^ 2 := by rw [hb]; ring
    have e4 : m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) = (a * b * c * d) ^ 2 * w ^ 2 := by rw [ha]; ring
    calc m ^ 2 * (a ^ 2 * (b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2))
        = m ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) + m ^ 2 * (a ^ 2 * b ^ 2 * d ^ 2) +
            m ^ 2 * (a ^ 2 * c ^ 2 * d ^ 2) := by ring
      _ = (a * b * c * d) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by rw [e1, e2, e3]; ring
      _ = (a * b * c * d) ^ 2 * w ^ 2 := by rw [heq]
      _ = m ^ 2 * (b ^ 2 * c ^ 2 * d ^ 2) := by rw [e4]
  rcases classify ha10 ha0 hab hbc hcd key with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · left; exact ⟨by omega, by omega, by omega, by omega⟩
  · right; exact ⟨by omega, by omega, by omega, by omega⟩

theorem quad_mem {m x y z w e : ℕ} (hm : m ≠ 0) (hx : x ∣ m) (hy : y ∣ m) (hz : z ∣ m)
    (hw : w ∣ m) (hxy : x < y) (hyz : y < z) (heq : x ^ 2 + y ^ 2 + z ^ 2 = w ^ 2)
    (he : e = x ∨ e = y ∨ e = z ∨ e = w) : e ∈ quadElems m := by
  unfold quadElems
  rw [Finset.mem_filter]
  have hed : e ∣ m := by rcases he with rfl | rfl | rfl | rfl <;> assumption
  exact ⟨Nat.mem_divisors.mpr ⟨hed, hm⟩, x, Nat.mem_divisors.mpr ⟨hx, hm⟩,
    y, Nat.mem_divisors.mpr ⟨hy, hm⟩, z, Nat.mem_divisors.mpr ⟨hz, hm⟩,
    w, Nat.mem_divisors.mpr ⟨hw, hm⟩, hxy, hyz, heq, he⟩

/-- An element `e` of a quadruple of divisors with `m ≤ 10 e` is `m/j` for
`j ∈ {6, 7, 14, 21, 8, 9, 18, 72}`. -/
theorem elem_index {m e : ℕ} (hm : 0 < m) (he : e ∈ quadElems m) (hlarge : m ≤ 10 * e) :
    m = 6 * e ∨ m = 7 * e ∨ m = 14 * e ∨ m = 21 * e ∨
      m = 8 * e ∨ m = 9 * e ∨ m = 18 * e ∨ m = 72 * e := by
  unfold quadElems at he
  rw [Finset.mem_filter] at he
  obtain ⟨_, x, hx, y, hy, z, hz, w, hw, hxy, hyz, heq, hex⟩ := he
  rw [Nat.mem_divisors] at hx hy hz hw
  have hzw : z < w := lt_hyp (Nat.pos_of_dvd_of_pos hx.1 hm) heq
  have hew : e ≤ w := by rcases hex with rfl | rfl | rfl | rfl <;> omega
  have hlw : m ≤ 10 * w := by omega
  rcases quad_classify hm hx.1 hy.1 hz.1 hw.1 hxy hyz heq hlw with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rcases hex with rfl | rfl | rfl | rfl <;> omega

/-! ### `firstDivisors` is an initial segment -/

theorem take_closed {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) {k e e' : ℕ}
    (he : e ∈ l.take k) (he' : e' ∈ l) (hle : e' ≤ e) : e' ∈ l.take k := by
  have hsplit := List.take_append_drop k l
  rw [← hsplit] at hl hnd he'
  rw [List.mem_append] at he'
  rcases he' with h | h
  · exact h
  · exfalso
    have h1 := (List.pairwise_append.mp hl).2.2 e he e' h
    have h2 := (List.nodup_append.mp hnd).2.2 e he e' h
    omega

theorem first_closed {m k e e' : ℕ} (he : e ∈ firstDivisors m k) (he' : e' ∈ m.divisors)
    (hle : e' ≤ e) : e' ∈ firstDivisors m k := by
  unfold firstDivisors at he ⊢
  rw [List.mem_toFinset] at he ⊢
  exact take_closed (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _) he
    ((Finset.mem_sort _).mpr he') hle

theorem card_first {m k : ℕ} (hk : k ≤ m.divisors.card) : (firstDivisors m k).card = k := by
  unfold firstDivisors
  rw [List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)),
    List.length_take, Finset.length_sort]
  omega

/-! ### Conjecture 2 from `72 ∣ m` -/

theorem conj2_of {m k : ℕ} (hm : 0 < m) (h72 : 72 ∣ m) (hg : Good m k) :
    k = m.divisors.card - 4 ∨ k = m.divisors.card - 5 := by
  obtain ⟨_, hk, hQ⟩ := hg
  obtain ⟨t, rfl⟩ := h72
  have ht : 0 < t := by omega
  have hm0 : 72 * t ≠ 0 := by omega
  -- `m/8 = 9t` is in `quadElems` via `(t, 4t, 8t, 9t)`.
  have h9 : 9 * t ∈ quadElems (72 * t) :=
    quad_mem (x := t) (y := 4 * t) (z := 8 * t) (w := 9 * t) hm0 ⟨72, by ring⟩ ⟨18, by ring⟩
      ⟨9, by ring⟩ ⟨8, by ring⟩ (by omega) (by omega) (by ring) (Or.inr (Or.inr (Or.inr rfl)))
  -- Every divisor `≤ m/8` is in `quadElems`.
  have hlow : ∀ e ∈ (72 * t).divisors, e ≤ 9 * t → e ∈ quadElems (72 * t) := by
    intro e he hle
    rw [hQ] at h9 ⊢
    exact first_closed h9 he hle
  -- `5 ∤ m`, since `m/10` would be in `quadElems`.
  have h5 : ¬ 5 ∣ 72 * t := by
    intro h5
    have h5t : 5 ∣ t := (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 5 72)).mp h5
    obtain ⟨u, rfl⟩ := h5t
    have hmem : 36 * u ∈ quadElems (72 * (5 * u)) := by
      apply hlow
      · exact Nat.mem_divisors.mpr ⟨⟨10, by ring⟩, hm0⟩
      · omega
    have := elem_index hm hmem (by omega)
    omega
  -- The complement.
  set C := (72 * t).divisors \ quadElems (72 * t) with hC
  have hsub : quadElems (72 * t) ⊆ (72 * t).divisors := Finset.filter_subset _ _
  have hcardC : C.card = (72 * t).divisors.card - k := by
    rw [hC, Finset.card_sdiff_of_subset hsub, hQ, card_first hk.le]
  have hnot : ∀ e, 18 * t ≤ e → e ∉ quadElems (72 * t) := by
    intro e he hmem
    have := elem_index hm hmem (by omega)
    omega
  have hS4 : [72 * t, 36 * t, 24 * t, 18 * t].toFinset ⊆ C := by
    intro e he
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [hC, Finset.mem_sdiff]
    refine ⟨Nat.mem_divisors.mpr ⟨?_, hm0⟩, hnot e (by omega)⟩
    rcases he with rfl | rfl | rfl | rfl
    · exact dvd_rfl
    · exact ⟨2, by ring⟩
    · exact ⟨3, by ring⟩
    · exact ⟨4, by ring⟩
  have hS5 : C ⊆ [72 * t, 36 * t, 24 * t, 18 * t, 12 * t].toFinset := by
    intro e he
    rw [hC, Finset.mem_sdiff] at he
    obtain ⟨hed, hnq⟩ := he
    have hgt : 9 * t < e := by
      by_contra hle
      exact hnq (hlow e hed (by omega))
    obtain ⟨j, hj⟩ := (Nat.mem_divisors.mp hed).1
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, mul_zero] at hj; omega
      · exact h
    have hj8 : j < 8 := by nlinarith
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    interval_cases j
    · omega
    · omega
    · omega
    · omega
    · exact absurd ⟨e, by omega⟩ h5
    · omega
    · exfalso
      have hs : t = 7 * (t / 7) := by omega
      set s := t / 7
      have he72 : e = 72 * s := by omega
      apply hnq
      have hm' : 72 * t = 504 * s := by omega
      rw [hm']
      have hs0 : 504 * s ≠ 0 := by omega
      exact quad_mem (x := 24 * s) (y := 36 * s) (z := 72 * s) (w := 84 * s) hs0 ⟨21, by ring⟩
        ⟨14, by ring⟩ ⟨7, by ring⟩ ⟨6, by ring⟩ (by omega) (by omega) (by ring)
        (Or.inr (Or.inr (Or.inl he72)))
  have h4 : 4 ≤ C.card := by
    have hc4 : [72 * t, 36 * t, 24 * t, 18 * t].toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup]
      · rfl
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
          List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
    rw [← hc4]
    exact Finset.card_le_card hS4
  have h5' : C.card ≤ 5 :=
    (Finset.card_le_card hS5).trans (List.toFinset_card_le _)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335654.main := by
  intro h1 h2
  have h72 : ∀ m : ℕ, InSeq m → 72 ∣ m := fun m hm =>
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8 9) (h1 m hm) (h2 m hm)
  exact ⟨h72, fun m k hm hg => conj2_of hm (h72 m ⟨hm, k, hg⟩) hg⟩

end OMA.R_oeis_a335654_R1
