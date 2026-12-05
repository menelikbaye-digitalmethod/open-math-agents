import OMAStatements.S_mo_366114

namespace OMA.S_mo_366114
open Finset Polynomial

variable {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
variable (b : Module.Basis (Fin (n+1)) (ZMod 2) K)

private def bit (x i : ℕ) : ZMod 2 := if x.testBit i then 1 else 0

private theorem enc_zero : encode b 0 = 0 := by
  simp [encode]

private theorem enc_pow : encode b (2^n) = b (Fin.last n) := by
  unfold encode
  rw [sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
  · simp [Nat.testBit_two_pow_self]
  · intro i _ hi
    have hv : n ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [Nat.testBit_two_pow_of_ne hv]

private theorem enc_xor (x y : ℕ) : encode b (x ^^^ y) = encode b x + encode b y := by
  unfold encode
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_smul, Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> congr 1 <;> decide

private theorem enc_injFull : Set.InjOn (encode b) (↑(range (2^(n+1))) : Set ℕ) := by
  have repr (x : ℕ) : b.repr (encode b x) = ∑ i : Fin (n+1), Finsupp.single i (bit x i) := by
    unfold encode
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  have coord (x : ℕ) (i : Fin (n+1)) : b.repr (encode b x) i = bit x i := by
    rw [repr, Finsupp.finsetSum_apply, sum_eq_single_of_mem i (mem_univ _)]
    · simp
    · intro j _ hj
      simp [Finsupp.single_apply, hj]
  intro x hx y hy he
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n+1
  · have h := congrArg (fun t => b.repr t ⟨i,hi⟩) he
    simp only [coord, bit] at h
    cases h₁ : x.testBit i <;> cases h₂ : y.testBit i <;> simp_all
  · have hn : n+1 ≤ i := by omega
    have hni : (2:ℕ)^(n+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) hn
    exact (Nat.testBit_lt_two_pow ((mem_range.mp hx).trans_le hni)).trans
      (Nat.testBit_lt_two_pow ((mem_range.mp hy).trans_le hni)).symm

private theorem enc_inj : Set.InjOn (encode b) (↑(range (2^n)) : Set ℕ) :=
  (enc_injFull b).mono fun i hi => by
    change i ∈ range (2^n) at hi
    change i ∈ range (2^(n+1))
    exact mem_range.mpr ((mem_range.mp hi).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))

private theorem equalDenom (i : ℕ) (hi : i ∈ range (2^n)) :
    ∏ j ∈ (range (2^n)).erase i, (encode b i - encode b j) =
      ∏ j ∈ (range (2^n)).erase 0, (0 - encode b j) := by
  have hx (j : ℕ) (hj : j ∈ range (2^n)) : i ^^^ j ∈ range (2^n) :=
    mem_range.mpr (Nat.xor_lt_two_pow (mem_range.mp hi) (mem_range.mp hj))
  have hi' (j : ℕ) : i ^^^ (i ^^^ j) = j := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hc (j : ℕ) : i ^^^ j = 0 ↔ j = i := by
    constructor
    · intro h
      simpa [h] using (hi' j).symm
    · rintro rfl; simp
  refine prod_nbij' (fun j => i ^^^ j) (fun j => i ^^^ j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_erase.mpr ⟨fun he => (mem_erase.mp hj).1 ((hc j).mp he), hx j (mem_erase.mp hj).2⟩
  · intro j hj
    refine mem_erase.mpr ⟨?_, hx j (mem_erase.mp hj).2⟩
    intro he
    have hh := hi' j
    rw [he, Nat.xor_self] at hh
    exact (mem_erase.mp hj).1 hh.symm
  · intro j _; exact hi' j
  · intro j _; exact hi' j
  · intro j _
    rw [enc_xor]
    have h : -encode b i = encode b i := by
      apply neg_eq_iff_add_eq_zero.mpr
      have hz := enc_xor b i i
      rw [Nat.xor_self, enc_zero] at hz
      exact hz.symm
    rw [zero_sub, neg_add, h, sub_eq_add_neg]

private theorem sum_low (q : Polynomial K) (hq : q.natDegree < 2^n - 1) :
    ∑ i ∈ range (2^n), q.eval (encode b i) = 0 := by
  let D := ∏ j ∈ (range (2^n)).erase 0, (0 - encode b j)
  have hD : D ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj hj'
    have hz : 0 ∈ range (2^n) := mem_range.mpr (by positivity)
    have hh : encode b j = encode b 0 := by simpa [enc_zero] using (sub_eq_zero.mp hj').symm
    exact (mem_erase.mp hj).1 (enc_inj b (mem_erase.mp hj).2 hz hh)
  have hp : q.degree < ((range (2^n)).card : WithBot ℕ) := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [card_range]
    change ((q.natDegree : ℕ) : WithBot ℕ) < (((2:ℕ)^n : ℕ) : WithBot ℕ)
    exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le hq (Nat.sub_le _ _))
  have hc := Lagrange.coeff_eq_sum (s := range (2^n)) (v := encode b) (P := q) (enc_inj b) hp
  rw [card_range, coeff_eq_zero_of_natDegree_lt hq] at hc
  have hd : (∑ i ∈ range (2^n), q.eval (encode b i) / ∏ j ∈ (range (2^n)).erase i, (encode b i - encode b j)) =
      ∑ i ∈ range (2^n), q.eval (encode b i) / D := by
    refine sum_congr rfl fun i hi => ?_
    rw [equalDenom b i hi]
  have hh : (∑ i ∈ range (2^n), q.eval (encode b i)) / D = 0 :=
    (sum_div _ _ _).trans ((hc.trans hd).symm)
  exact (div_eq_zero_iff.mp hh).resolve_right hD

private theorem sum_shift (N : ℕ) (g : ℕ → K) :
    (∑ i ∈ range N, g (i+1)) + g 0 = (∑ i ∈ range N, g i) + g N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ]
    calc
      (∑ i ∈ range N, g (i+1)) + g (N+1) + g 0 =
          ((∑ i ∈ range N, g (i+1)) + g 0) + g (N+1) := by ac_rfl
      _ = _ := by rw [ih]

end OMA.S_mo_366114

open OMA.S_mo_366114 in
theorem OMA.solution : type_of% @OMA.S_mo_366114.main := by
  intro n K _ _ b P h
  by_contra! hdeg
  let q := P.map (Polynomial.evalRingHom (encode b 1))
  have hq : q.natDegree < 2^n - 1 := Polynomial.natDegree_map_le.trans_lt hdeg
  have hp : 0 < (2:ℕ)^n := by positivity
  have hy : 1 < (2:ℕ)^(n+1) := by rw [pow_succ]; omega
  by_cases hn : 2 ≤ n
  swap
  · have hn1 : n = 1 := by
      rcases n with _ | n
      · simp at hdeg
      · omega
    have hq0 : q.natDegree = 0 := by rw [hn1] at hq; norm_num at hq; omega
    have hx : 0 < (2:ℕ)^(n+1) := by positivity
    have h1 : q.eval (encode b 0) = encode b 1 := by simpa [q] using h 0 1 hx hy
    have h2 : q.eval (encode b 1) = encode b 2 := h 1 1 hy hy
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.eval_C] at h1 h2
    have htwo : 2 < (2:ℕ)^(n+1) := by rw [hn1]; decide
    have h12 := enc_injFull b (x₁ := 1) (x₂ := 2) (Finset.mem_range.mpr hy) (Finset.mem_range.mpr htwo) (h1.symm.trans h2)
    omega
  have h₀ := sum_low b (Polynomial.X : Polynomial K) (show (Polynomial.X : Polynomial K).natDegree < 2^n-1 by
    rw [Polynomial.natDegree_X]
    have hh : (2:ℕ)^2 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
    omega)
  simp only [Polynomial.eval_X] at h₀
  have hs := sum_low b q hq
  have he : (∑ i ∈ Finset.range (2^n), q.eval (encode b i)) = ∑ i ∈ Finset.range (2^n), encode b (i+1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact h i 1 (by rw [pow_succ]; omega) hy
  rw [he] at hs
  have hh := sum_shift (2^n) (encode b)
  rw [hs, h₀, enc_zero, enc_pow, zero_add, zero_add] at hh
  exact b.ne_zero _ hh.symm
