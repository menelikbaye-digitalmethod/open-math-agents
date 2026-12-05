import OMAStatements.S_oeis_a186864
import Mathlib

namespace OMA.S_oeis_a186864

def mx (u : Fin 5 → ℤ) : ℤ := max (max (max (max (u 0) (u 1)) (u 2)) (u 3)) (u 4)
def mn (u : Fin 5 → ℤ) : ℤ := min (min (min (min (u 0) (u 1)) (u 2)) (u 3)) (u 4)

lemma offsets_eq (u : Fin 5 → ℤ) (n : ℕ) (h0 : u 0 = 0) :
    offsets u n = Finset.Ico (-mn u) ((n : ℤ) - mx u) := by
  ext z
  simp only [offsets, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨_, h⟩
    have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    have e3 := h 3
    have e4 := h 4
    simp only [mx, mn]
    omega
  · intro hz
    simp only [mx, mn] at hz
    refine ⟨by omega, fun t => ?_⟩
    fin_cases t <;> simp <;> omega


def sx (w : Word) : ℤ := mx (coordinate dx w) - mn (coordinate dx w)
def sy (w : Word) : ℤ := mx (coordinate dy w) - mn (coordinate dy w)

lemma coord0 (step : Fin 8 → ℤ) (w : Word) : coordinate step w 0 = 0 := by
  simp [coordinate]

lemma a_eq (n : ℕ) : (a n : ℤ) = ∑ w ∈ shapes, (((n : ℤ) - sx w).toNat : ℤ) * (((n : ℤ) - sy w).toNat : ℤ) := by
  unfold a
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [offsets_eq _ _ (coord0 dx w), offsets_eq _ _ (coord0 dy w), Int.card_Ico, Int.card_Ico]
  simp only [sx, sy]
  push_cast
  congr 2 <;> ring_nf

lemma span_le (w : Word) : sx w ≤ 4 ∧ sy w ≤ 4 := by
  have hdx : ∀ i, -1 ≤ dx i ∧ dx i ≤ 1 := by decide
  have hdy : ∀ i, -1 ≤ dy i ∧ dy i ≤ 1 := by decide
  have := hdx (w 0); have := hdx (w 1); have := hdx (w 2); have := hdx (w 3)
  have := hdy (w 0); have := hdy (w 1); have := hdy (w 2); have := hdy (w 3)
  simp only [sx, sy, mx, mn, coordinate]
  simp
  omega

def t (k : ℕ) (w : Word) : ℤ := (((k : ℤ) - sx w).toNat : ℤ) * (((k : ℤ) - sy w).toNat : ℤ)

def wordEquiv : Word ≃ Fin 8 × Fin 8 × Fin 8 × Fin 8 where
  toFun w := (w 0, w 1, w 2, w 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv w := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by rfl

def gfun (p : Fin 8 × Fin 8 × Fin 8 × Fin 8) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let w : Word := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  if SelfAvoiding w then ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w) else 0

def chunk (a : Fin 8) : ℤ × ℤ × ℤ × ℤ × ℤ := ∑ b : Fin 8, ∑ c : Fin 8, ∑ d : Fin 8, gfun (a, b, c, d)

lemma ch0 : chunk 0 = (297, 1392, 1568, 0, 122) := by
  decide +kernel

lemma ch1 : chunk 1 = (287, 1222, 1222, 0, 180) := by
  decide +kernel

lemma ch2 : chunk 2 = (297, 1392, 1568, 0, 122) := by
  decide +kernel

lemma ch3 : chunk 3 = (287, 1222, 1222, 0, 180) := by
  decide +kernel

lemma ch4 : chunk 4 = (287, 1222, 1222, 0, 180) := by
  decide +kernel

lemma ch5 : chunk 5 = (297, 1392, 1568, 0, 122) := by
  decide +kernel

lemma ch6 : chunk 6 = (287, 1222, 1222, 0, 180) := by
  decide +kernel

lemma ch7 : chunk 7 = (297, 1392, 1568, 0, 122) := by
  decide +kernel

lemma consts : ∑ w ∈ shapes, ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w) = (2336, 10456, 11160, 0, 1208) := by
  have h1 : ∑ w ∈ shapes, ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w) =
      ∑ a : Fin 8, chunk a := by
    unfold shapes
    rw [Finset.sum_filter, ← Equiv.sum_comp wordEquiv.symm]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    rfl
  rw [h1, Fin.sum_univ_eight, ch0, ch1, ch2, ch3, ch4, ch5, ch6, ch7]
  decide

lemma a_poly (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = 2336 * (n : ℤ) ^ 2 - 10456 * n + 11160 := by
  rw [a_eq]
  have h : ∀ w ∈ shapes, (((n : ℤ) - sx w).toNat : ℤ) * (((n : ℤ) - sy w).toNat : ℤ) =
      (n : ℤ) ^ 2 * 1 - n * (sx w + sy w) + sx w * sy w := by
    intro w _
    have := span_le w
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have c1 : ∑ w ∈ shapes, (1 : ℤ) = 2336 := by
    have h : (∑ w ∈ shapes, ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w)).1 = (2336 : ℤ) := by rw [consts]
    simpa only [Prod.fst_sum] using h
  have c2 : ∑ w ∈ shapes, (sx w + sy w) = 10456 := by
    have h : (∑ w ∈ shapes, ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w)).2.1 = (10456 : ℤ) := by rw [consts]
    simpa only [Prod.snd_sum, Prod.fst_sum] using h
  have c3 : ∑ w ∈ shapes, sx w * sy w = 11160 := by
    have h : (∑ w ∈ shapes, ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w)).2.2.1 = (11160 : ℤ) := by rw [consts]
    simpa only [Prod.snd_sum, Prod.fst_sum] using h
  rw [c1, c2, c3]
  ring

lemma a_two : a 2 = 0 := by
  have h : (∑ w ∈ shapes, ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w)).2.2.2.1 = (0 : ℤ) := by rw [consts]
  simp only [Prod.snd_sum, Prod.fst_sum] at h
  have := a_eq 2
  have h2 : (a 2 : ℤ) = 0 := by rw [this]; exact h
  exact_mod_cast h2

lemma a_three : a 3 = 1208 := by
  have h : (∑ w ∈ shapes, ((1 : ℤ), sx w + sy w, sx w * sy w, t 2 w, t 3 w)).2.2.2.2 = (1208 : ℤ) := by rw [consts]
  simp only [Prod.snd_sum, Prod.fst_sum] at h
  have := a_eq 3
  have h2 : (a 3 : ℤ) = 1208 := by rw [this]; exact h
  exact_mod_cast h2

lemma a_le_two (n : ℕ) (hn : n ≤ 2) : a n = 0 := by
  have h : (a n : ℤ) ≤ (a 2 : ℤ) := by
    rw [a_eq, a_eq]
    refine Finset.sum_le_sum fun w _ => ?_
    apply mul_le_mul
    · exact_mod_cast Int.toNat_le_toNat (by omega)
    · exact_mod_cast Int.toNat_le_toNat (by omega)
    · positivity
    · positivity
  rw [a_two] at h
  omega

section
open PowerSeries

lemma gf3 (b : ℕ → ℤ) (n : ℕ) : coeff n (mk b * (1 - X) ^ 3) =
    b n - 3 * (if 1 ≤ n then b (n - 1) else 0) + 3 * (if 2 ≤ n then b (n - 2) else 0)
      - (if 3 ≤ n then b (n - 3) else 0) := by
  have : (1 - X : PowerSeries ℤ) ^ 3 = 1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [mul_sub, mul_add, map_sub, map_add, mul_one]
  rw [show mk b * (C 3 * X ^ 1) = C 3 * (mk b * X ^ 1) by ring, show mk b * (C 3 * X ^ 2) = C 3 * (mk b * X ^ 2) by ring]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]

lemma rhs_coeff (n : ℕ) : coeff n (8 * (X : PowerSeries ℤ) ^ 3 * (151 + 386 * X + 96 * X ^ 2 - 49 * X ^ 3)) =
    (if n = 3 then 1208 else 0) + (if n = 4 then 3088 else 0) + (if n = 5 then 768 else 0) - (if n = 6 then 392 else 0) := by
  have : 8 * (X : PowerSeries ℤ) ^ 3 * (151 + 386 * X + 96 * X ^ 2 - 49 * X ^ 3) =
      C 1208 * X ^ 3 + C 3088 * X ^ 4 + C 768 * X ^ 5 - C 392 * X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [this]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow]
  simp
end

end OMA.S_oeis_a186864


open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a186864.main := by
  have p4 : ((OMA.S_oeis_a186864.a 4 : ℕ) : ℤ) = 6712 := by
    rw [OMA.S_oeis_a186864.a_poly 4 (by omega)]; norm_num
  have p5 : ((OMA.S_oeis_a186864.a 5 : ℕ) : ℤ) = 17280 := by
    rw [OMA.S_oeis_a186864.a_poly 5 (by omega)]; norm_num
  have p6 : ((OMA.S_oeis_a186864.a 6 : ℕ) : ℤ) = 32520 := by
    rw [OMA.S_oeis_a186864.a_poly 6 (by omega)]; norm_num
  have a3 := OMA.S_oeis_a186864.a_three
  refine ⟨fun n hn => OMA.S_oeis_a186864.a_poly n hn, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simp (disch := omega) only [Nat.reduceSubDiff, if_pos, if_neg, OMA.S_oeis_a186864.a_poly]
    push_cast
    ring
  · ext n
    show coeff n (mk (fun n => ((OMA.S_oeis_a186864.a n : ℕ) : ℤ)) * (1 - PowerSeries.X) ^ 3) = coeff n (8 * PowerSeries.X ^ 3 * (151 + 386 * PowerSeries.X + 96 * PowerSeries.X ^ 2 - 49 * PowerSeries.X ^ 3))
    rw [OMA.S_oeis_a186864.gf3, OMA.S_oeis_a186864.rhs_coeff]
    rcases Nat.lt_or_ge n 7 with h | h
    · have z0 := OMA.S_oeis_a186864.a_le_two 0 (by omega)
      have z1 := OMA.S_oeis_a186864.a_le_two 1 (by omega)
      have z2 := OMA.S_oeis_a186864.a_le_two 2 (by omega)
      have a3' : ((OMA.S_oeis_a186864.a 3 : ℕ) : ℤ) = 1208 := by rw [a3]; rfl
      interval_cases n <;> simp only [z0, z1, z2, a3', p4, p5, p6] <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      simp (disch := omega) only [Nat.reduceSubDiff, if_pos, if_neg, OMA.S_oeis_a186864.a_poly]
      push_cast
      ring
