import OMAStatements.S_oeis_a122270
import Mathlib

namespace W184A122270

def PI (p e : ℕ) (x : ℚ) : Prop := ∃ z d : ℤ, ¬ (p:ℤ) ∣ d ∧ x * d = (p:ℚ)^e * z

lemma PI_zero (p e : ℕ) (hp : p.Prime) : PI p e 0 :=
  ⟨0, 1, by
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    have : p = 1 := by exact_mod_cast this
    exact hp.one_lt.ne' this, by simp⟩

lemma PI_add {p e : ℕ} {x y : ℚ} (hp : p.Prime) (hx : PI p e x) (hy : PI p e y) :
    PI p e (x + y) := by
  obtain ⟨z1, d1, h1, e1⟩ := hx
  obtain ⟨z2, d2, h2, e2⟩ := hy
  refine ⟨z1 * d2 + z2 * d1, d1 * d2, ?_, ?_⟩
  · intro h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h | h <;> tauto
  · push_cast
    linear_combination (d2:ℚ) * e1 + (d1:ℚ) * e2

lemma PI_neg {p e : ℕ} {x : ℚ} (hx : PI p e x) : PI p e (-x) := by
  obtain ⟨z, d, h, e1⟩ := hx
  exact ⟨-z, d, h, by push_cast; linear_combination -e1⟩

lemma PI_sub {p e : ℕ} {x y : ℚ} (hp : p.Prime) (hx : PI p e x) (hy : PI p e y) :
    PI p e (x - y) := by
  rw [sub_eq_add_neg]; exact PI_add hp hx (PI_neg hy)

lemma PI_mul {p e f : ℕ} {x y : ℚ} (hp : p.Prime) (hx : PI p e x) (hy : PI p f y) :
    PI p (e + f) (x * y) := by
  obtain ⟨z1, d1, h1, e1⟩ := hx
  obtain ⟨z2, d2, h2, e2⟩ := hy
  refine ⟨z1 * z2, d1 * d2, ?_, ?_⟩
  · intro h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h | h <;> tauto
  · push_cast
    rw [pow_add]
    linear_combination (y * d2) * e1 + ((p:ℚ)^e * z1) * e2

lemma PI_int {p : ℕ} (hp : p.Prime) (z : ℤ) : PI p 0 (z : ℚ) :=
  ⟨z, 1, by
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    have : p = 1 := by exact_mod_cast this
    exact hp.one_lt.ne' this, by simp⟩

lemma PI_mono {p e f : ℕ} {x : ℚ} (hfe : f ≤ e) (hx : PI p e x) : PI p f x := by
  obtain ⟨z, d, h, e1⟩ := hx
  refine ⟨(p:ℤ)^(e - f) * z, d, h, ?_⟩
  rw [e1]; push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hfe]

lemma PI_ppow {p : ℕ} (hp : p.Prime) (e : ℕ) : PI p e ((p:ℚ)^e) :=
  ⟨1, 1, by
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    have : p = 1 := by exact_mod_cast this
    exact hp.one_lt.ne' this, by simp⟩

lemma PI_inv {p : ℕ} {d : ℤ} (hd : ¬ (p:ℤ) ∣ d) : PI p 0 (1 / (d:ℚ)) := by
  have hd0 : (d:ℚ) ≠ 0 := by
    intro h; apply hd; rw [show d = 0 by exact_mod_cast h]; exact dvd_zero _
  exact ⟨1, d, hd, by field_simp; simp⟩

lemma PI_sum {p e : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PI p e (f i)) : PI p e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact PI_zero p e hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact PI_add hp (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma not_dvd_nat {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) : ¬ (p:ℤ) ∣ (q:ℤ) := by
  intro h
  have h' : p ∣ q := by exact_mod_cast h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h').symm

lemma PI_bern {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (i : ℕ) : PI p 0 ((p:ℚ) * bernoulli i) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ho
  · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [← two_mul]
    have hb : bernoulli (2 * k) = (z:ℚ) - ∑ q ∈ Finset.range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k,
        (1 : ℚ) / q := by rw [hz]; ring
    rw [hb, mul_sub, Finset.mul_sum]
    refine PI_sub hp ?_ (PI_sum hp _ _ ?_)
    · have := PI_int hp ((p:ℤ) * z); push_cast at this; exact this
    · intro q hq
      simp only [Finset.mem_filter] at hq
      by_cases hqp : q = p
      · subst hqp
        have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.2.1.ne_zero
        have := PI_int hq.2.1 1
        rw [show (q:ℚ) * (1 / q) = ((1:ℤ):ℚ) by rw [mul_one_div_cancel hq0]; simp]
        exact this
      · refine ⟨p, q, not_dvd_nat hp hq.2.1 hqp, ?_⟩
        have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.2.1.ne_zero
        push_cast; field_simp
  · by_cases h1 : i = 1
    · subst h1
      rw [bernoulli_one]
      refine ⟨-p, 2, ?_, ?_⟩
      · exact not_dvd_nat hp Nat.prime_two (Ne.symm hp2)
      · push_cast; ring
    · rw [bernoulli_eq_zero_of_odd ho (by obtain ⟨t, rfl⟩ := ho; omega), mul_zero]
      have := PI_int hp 0; push_cast at this; exact this

lemma PI_num {p e : ℕ} (hp : p.Prime) {x : ℚ} (hx : PI p e x) : (p:ℤ)^e ∣ x.num := by
  obtain ⟨z, d, hd, e1⟩ := hx
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have key : (x.num : ℚ) * d = (p:ℚ)^e * (z * x.den) := by
    rw [← Rat.num_div_den x] at e1
    field_simp at e1
    linear_combination e1
  have key' : x.num * d = (p:ℤ)^e * (z * x.den) := by exact_mod_cast key
  have hcop : IsCoprime ((p:ℤ)^e) d := by
    apply IsCoprime.pow_left
    exact (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hd
  exact hcop.dvd_of_dvd_mul_right ⟨z * x.den, key'⟩

lemma PI_cancel_ppow {p e k : ℕ} (hp : p.Prime) {y : ℚ} (hx : PI p (e + k) ((p:ℚ)^e * y)) :
    PI p k y := by
  obtain ⟨z, d, hd, e1⟩ := hx
  refine ⟨z, d, hd, ?_⟩
  have hpe : (p:ℚ)^e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  rw [pow_add] at e1
  apply mul_left_cancel₀ hpe
  linear_combination e1

lemma PI_cancel_unit {p k : ℕ} (hp : p.Prime) {c : ℤ} (hc : ¬ (p:ℤ) ∣ c) {y : ℚ}
    (hx : PI p k ((c:ℚ) * y)) : PI p k y := by
  obtain ⟨z, d, hd, e1⟩ := hx
  refine ⟨z, c * d, ?_, ?_⟩
  · intro h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h | h <;> tauto
  · push_cast; linear_combination e1

lemma int_fact (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p:ℤ)^k)^2 ∣ (2^(2*p^k) - 1) * ∑ j ∈ Finset.range (p^k), (j:ℤ)^(2*p^k) := by
  set N := p^k with hN
  set m := 2 * N with hm
  have hNodd : N % 2 = 1 := by
    rw [hN, Nat.pow_mod]
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · rw [h]; simp
  have hNpos : 0 < N := by omega
  set h := (N + 1) / 2 with hh
  have h2 : 2 * h = N + 1 := by omega
  have hperm : ∑ j ∈ Finset.range N, (((2 * j % N : ℕ)) : ℤ)^m =
      ∑ j ∈ Finset.range N, (j:ℤ)^m := by
    apply Finset.sum_nbij' (fun j => 2 * j % N) (fun i => i * h % N)
    · intro a _; simp only [Finset.mem_range]; exact Nat.mod_lt _ hNpos
    · intro a _; simp only [Finset.mem_range]; exact Nat.mod_lt _ hNpos
    · intro a ha
      simp only [Finset.mem_range] at ha
      have : 2 * a % N * h ≡ a [MOD N] := by
        calc 2 * a % N * h ≡ 2 * a * h [MOD N] := Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
          _ = a * N + a := by rw [mul_comm 2 a, mul_assoc, h2]; ring
          _ ≡ 0 + a [MOD N] := Nat.ModEq.add_right _ (by simp [Nat.ModEq])
          _ = a := by ring
      simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using this
    · intro a ha
      simp only [Finset.mem_range] at ha
      have : 2 * (a * h % N) ≡ a [MOD N] := by
        calc 2 * (a * h % N) ≡ 2 * (a * h) [MOD N] := Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
          _ = a * N + a := by rw [mul_comm 2, mul_assoc, mul_comm h, h2]; ring
          _ ≡ 0 + a [MOD N] := Nat.ModEq.add_right _ (by simp [Nat.ModEq])
          _ = a := by ring
      simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using this
    · intro a _; rfl
  have hterm : ∀ j : ℕ, ((N:ℤ))^2 ∣ (((2 * j % N : ℕ)) : ℤ)^m - (2 * (j:ℤ))^m := by
    intro j
    have hmd := Nat.mod_add_div (2 * j) N
    have hcast : (((2 * j % N : ℕ)) : ℤ) = 2 * (j:ℤ) + -((N:ℤ) * ((2 * j / N : ℕ) : ℤ)) := by
      have : (((2 * j % N : ℕ)) : ℤ) + (N:ℤ) * ((2 * j / N : ℕ) : ℤ) = 2 * (j:ℤ) := by
        exact_mod_cast hmd
      linarith
    rw [hcast]
    have key := sq_dvd_add_pow_sub_sub (-((N:ℤ) * ((2 * j / N : ℕ) : ℤ))) (2 * (j:ℤ)) m
    have d1 : ((N:ℤ))^2 ∣ (-((N:ℤ) * ((2 * j / N : ℕ) : ℤ)))^2 :=
      ⟨((2 * j / N : ℕ) : ℤ)^2, by ring⟩
    have d2 : ((N:ℤ))^2 ∣ (2 * (j:ℤ))^(m-1) * (-((N:ℤ) * ((2 * j / N : ℕ) : ℤ))) * (m:ℤ) :=
      ⟨-(2 * (j:ℤ))^(m-1) * ((2 * j / N : ℕ) : ℤ) * 2, by rw [hm]; push_cast; ring⟩
    have := dvd_add (d1.trans key) d2
    rw [show ∀ A M X : ℤ, A - M - X + M = A - X from fun A M X => by ring] at this
    exact this
  have hsum := Finset.dvd_sum (fun j _ => hterm j) (s := Finset.range N)
  rw [Finset.sum_sub_distrib, hperm] at hsum
  have h2s : ∑ j ∈ Finset.range N, (2 * (j:ℤ))^m = 2^m * ∑ j ∈ Finset.range N, (j:ℤ)^m := by
    rw [Finset.mul_sum]; congr 1; ext j; rw [mul_pow]
  rw [h2s] at hsum
  have e : ((p:ℤ)^k)^2 = (N:ℤ)^2 := by rw [hN]; push_cast; ring
  rw [e, show ((2:ℤ)^m - 1) * ∑ j ∈ Finset.range N, (j:ℤ)^m =
    -(∑ j ∈ Finset.range N, (j:ℤ)^m - 2^m * ∑ j ∈ Finset.range N, (j:ℤ)^m) by ring]
  exact dvd_neg.mpr hsum

theorem adams (p k : ℕ) (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k) :
    (p:ℤ)^k ∣ (bernoulli (2 * p^k)).num := by
  have hp2 : p ≠ 2 := by omega
  set N := p^k with hN
  set m := 2 * N with hm
  have hm10 : 8 ≤ m := by
    have : p ≤ N := by
      rw [hN]; calc p = p^1 := (pow_one p).symm
        _ ≤ p^k := Nat.pow_le_pow_right hp.pos hk
    omega
  -- integer fact
  obtain ⟨w, hw⟩ := int_fact p k hp hp2
  have hwq : ((2:ℚ)^m - 1) * ∑ j ∈ Finset.range N, (j:ℚ)^m = (p:ℚ)^(2*k) * w := by
    have : (((2:ℤ)^m - 1) * ∑ j ∈ Finset.range N, (j:ℤ)^m : ℤ) = (((p:ℤ)^k)^2 * w : ℤ) := hw
    have := congrArg (fun z : ℤ => (z:ℚ)) this
    push_cast at this
    rw [this, ← pow_mul, mul_comm k 2]
  -- Faulhaber
  have hF := sum_range_pow N m
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at hF
  set R := ∑ i ∈ Finset.range m, bernoulli i * ((m + 1).choose i : ℚ) * (N:ℚ)^(m + 1 - i) / (m + 1)
    with hR
  have hm1 : ((m:ℚ) + 1) ≠ 0 := by positivity
  have hlast : bernoulli m * ((m + 1 : ℕ) : ℚ) * (N:ℚ)^(m + 1 - m) / (m + 1) = (N:ℚ) * bernoulli m := by
    rw [show m + 1 - m = 1 by omega]; push_cast; field_simp
  rw [hlast] at hF
  have hpm1 : ¬ (p:ℤ) ∣ ((m + 1 : ℕ) : ℤ) := by
    intro h
    have h' : p ∣ m + 1 := by exact_mod_cast h
    have h2 : p ∣ m := by
      rw [hm, hN]; exact Dvd.dvd.mul_left (dvd_pow_self p hk.ne') 2
    have : p ∣ 1 := (Nat.dvd_add_right h2).mp h'
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hRPI : PI p (2 * k) R := by
    apply PI_sum hp
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases him : i = m - 1
    · rw [bernoulli_eq_zero_of_odd (by rw [him]; exact ⟨N - 1, by omega⟩) (by omega)]
      simp only [zero_mul, zero_div]
      exact PI_zero p _ hp
    · have hi2 : 3 ≤ m + 1 - i := by omega
      have hexp : 3 * k ≤ k * (m + 1 - i) := by
        rw [mul_comm 3 k]; exact Nat.mul_le_mul_left k hi2
      have heq : bernoulli i * ((m + 1).choose i : ℚ) * (N:ℚ)^(m + 1 - i) / (m + 1) =
          ((p:ℚ) * bernoulli i) * (((m + 1).choose i : ℤ) : ℚ) *
            (p:ℚ)^(k * (m + 1 - i) - 1) * (1 / (((m + 1 : ℕ) : ℤ) : ℚ)) := by
        have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have : (N:ℚ)^(m + 1 - i) = (p:ℚ) * (p:ℚ)^(k * (m + 1 - i) - 1) := by
          rw [← pow_succ', hN]; push_cast; rw [← pow_mul]; congr 1; omega
        rw [this]; push_cast; field_simp
      rw [heq]
      have := PI_mul hp (PI_mul hp (PI_mul hp (PI_bern hp hp2 i) (PI_int hp ((m+1).choose i)))
        (PI_ppow hp (k * (m + 1 - i) - 1))) (PI_inv hpm1)
      exact PI_mono (by omega) this
  -- combine
  have hS : PI p (2 * k) (((2:ℚ)^m - 1) * ∑ j ∈ Finset.range N, (j:ℚ)^m) := by
    rw [hwq]
    exact ⟨w, 1, by
      intro h
      have := Int.eq_one_of_dvd_one (by positivity) h
      have : p = 1 := by exact_mod_cast this
      exact hp.one_lt.ne' this, by simp⟩
  have hT : PI p (2 * k) ((p:ℚ)^k * ((((2:ℤ)^m - 1 : ℤ) : ℚ) * bernoulli m)) := by
    have e2 : (p:ℚ)^k * ((((2:ℤ)^m - 1 : ℤ) : ℚ) * bernoulli m) =
        ((2:ℚ)^m - 1) * ∑ j ∈ Finset.range N, (j:ℚ)^m - (((2:ℤ)^m - 1 : ℤ) : ℚ) * R := by
      rw [hF, hN]; push_cast; ring
    rw [e2]
    refine PI_sub hp hS ?_
    have := PI_mul hp (PI_int hp ((2:ℤ)^m - 1)) hRPI
    simpa using this
  have hT' : PI p k ((((2:ℤ)^m - 1 : ℤ) : ℚ) * bernoulli m) :=
    PI_cancel_ppow hp (by rw [show k + k = 2 * k by ring]; exact hT)
  have hunit : ¬ (p:ℤ) ∣ (2:ℤ)^m - 1 := by
    have := Fact.mk hp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hm, hN, pow_mul', ZMod.pow_card_pow]
    norm_num
    intro h
    have h3 : ((3:ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  exact PI_num hp (PI_cancel_unit hp hunit hT')

end W184A122270

theorem OMA.solution : type_of% @OMA.S_oeis_a122270.main := by
  intro p k hreg hp3 hk
  exact W184A122270.adams p k hreg.1 hp3 hk
