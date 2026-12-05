import OMAStatements.S_mo_340006

/-!
*First part.* `|pairSums A v| = |A| ^ 2` says that `(a, b) ↦ v a + b` is injective on `A × A`,
which is the stated condition.

*Second part.* Here `v ^ 2 + v + 1 = 0`. If two points `(a, b)`, `(a', b')` of the box
`[0, m) ^ 2` have the same value, their difference `(x, y)` satisfies `v x + y = 0`, hence
`p ∣ Q x y` with `Q x y = x ^ 2 - x y + y ^ 2`, and `0 < Q x y ≤ 3 (m - 1) ^ 2`.

* If `3 (m - 1) ^ 2 < p` this is impossible, so the map is injective.
* In general every fibre has at most two points. Three points with the same value give
  differences `d₁`, `d₂`, `d₂ - d₁` with `Q ≥ p`. Their determinant is divisible by `p` and at most
  `(m - 1) ^ 2 < p` in absolute value, so it vanishes; for parallel vectors one of the three
  values of `Q` is then at least `4 p`, contradicting `Q ≤ 3 (m - 1) ^ 2 < 3 p`.
* `v ^ 2 a + v b + c = v (b - a) + (c - a)`, and there are `(2 m - 1) ^ 2` pairs
  `(b - a, c - a)`.
-/

namespace MO340006

open OMA.S_mo_340006

/-- The norm form of the Eisenstein lattice. -/
def Q (x y : ℤ) : ℤ := x ^ 2 - x * y + y ^ 2

theorem Q_pos {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < Q x y := by
  unfold Q
  rcases h with h | h
  · have hx : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg (2 * y - x)]
  · have hy : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg (2 * x - y)]

theorem Q_le {x y s : ℤ} (hx1 : -s ≤ x) (hx2 : x ≤ s) (hy1 : -s ≤ y) (hy2 : y ≤ s) :
    Q x y ≤ 3 * s ^ 2 := by
  unfold Q
  nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (by linarith : (0 : ℤ) ≤ s + x),
    mul_nonneg (sub_nonneg.mpr hy2) (by linarith : (0 : ℤ) ≤ s + y),
    mul_nonneg (by linarith : (0 : ℤ) ≤ s + x) (sub_nonneg.mpr hy2),
    mul_nonneg (sub_nonneg.mpr hx2) (by linarith : (0 : ℤ) ≤ s + y)]

/-- A determinant bound for difference vectors of three points of a box of side `s`. -/
theorem det_le {X2 X3 Y2 Y3 s : ℤ} (hs : 0 ≤ s) (hX2 : X2 ≤ s) (hX2' : -s ≤ X2) (hX3 : X3 ≤ s)
    (hX3' : -s ≤ X3) (hXd : X2 - X3 ≤ s) (hXd' : -s ≤ X2 - X3) (hY2 : Y2 ≤ s) (hY2' : -s ≤ Y2)
    (hY3 : Y3 ≤ s) (hY3' : -s ≤ Y3) (hYd : Y3 - Y2 ≤ s) (hYd' : -s ≤ Y3 - Y2) :
    X2 * Y3 - X3 * Y2 ≤ s ^ 2 := by
  rcases le_total 0 X2 with h2 | h2 <;> rcases le_total 0 X3 with h3 | h3
  · rcases le_total X3 X2 with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hY3 (sub_nonneg.mpr h),
        mul_le_mul_of_nonneg_left hYd h3, mul_le_mul_of_nonneg_right hX2 hs]
    · nlinarith [mul_le_mul_of_nonneg_left hYd h2,
        mul_le_mul_of_nonneg_left hY2' (sub_nonneg.mpr h), mul_le_mul_of_nonneg_right hX3 hs]
  · nlinarith [mul_le_mul_of_nonneg_left hY3 h2,
      mul_le_mul_of_nonneg_left hY2 (neg_nonneg.mpr h3), mul_le_mul_of_nonneg_right hXd hs]
  · nlinarith [mul_le_mul_of_nonneg_left hY3' (neg_nonneg.mpr h2),
      mul_le_mul_of_nonneg_left hY2' h3, mul_le_mul_of_nonneg_right hXd' hs]
  · rcases le_total X2 X3 with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hY3' (sub_nonneg.mpr h),
        mul_le_mul_of_nonneg_left hYd' (neg_nonneg.mpr h3), mul_le_mul_of_nonneg_right hX2' hs]
    · nlinarith [mul_le_mul_of_nonneg_left hYd' (neg_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hY2 (sub_nonneg.mpr h), mul_le_mul_of_nonneg_right hX3' hs]

/-- For two parallel vectors, one of `Q d₁`, `Q d₂`, `Q (d₂ - d₁)` is at least `4 p`. -/
theorem collinear {x1 y1 x2 y2 p : ℤ} (hp : 0 < p) (hdet : x1 * y2 - x2 * y1 = 0)
    (h1 : p ≤ Q x1 y1) (h2 : p ≤ Q x2 y2) (h3 : p ≤ Q (x2 - x1) (y2 - y1)) :
    4 * p ≤ Q x1 y1 ∨ 4 * p ≤ Q x2 y2 ∨ 4 * p ≤ Q (x2 - x1) (y2 - y1) := by
  have hT : (2 * x1 * x2 - x1 * y2 - x2 * y1 + 2 * y1 * y2) ^ 2 = 4 * Q x1 y1 * Q x2 y2 := by
    unfold Q
    linear_combination (-3 : ℤ) * (x1 * y2 - x2 * y1) * hdet
  have hQ3 : Q (x2 - x1) (y2 - y1)
      = Q x1 y1 + Q x2 y2 - (2 * x1 * x2 - x1 * y2 - x2 * y1 + 2 * y1 * y2) := by
    unfold Q
    ring
  generalize 2 * x1 * x2 - x1 * y2 - x2 * y1 + 2 * y1 * y2 = T at hT hQ3
  generalize Q x1 y1 = Q1 at hT hQ3 h1 ⊢
  generalize Q x2 y2 = Q2 at hT hQ3 h2 ⊢
  generalize Q (x2 - x1) (y2 - y1) = Q3 at hQ3 h3 ⊢
  rcases le_or_gt T 0 with hT0 | hT0
  · right
    right
    have hTp : 2 * p ≤ -T := by
      by_contra hcon
      have hlt : -T < 2 * p := not_le.mp hcon
      nlinarith [mul_le_mul h1 h2 hp.le (le_trans hp.le h1)]
    linarith
  · rcases le_total Q1 Q2 with h12 | h12
    · right
      left
      have hU0 : 0 ≤ T - 2 * Q1 := by
        by_contra hcon
        have hlt : T < 2 * Q1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h12 (le_trans hp.le h1)]
      have hU2 : (T - 2 * Q1) ^ 2 = 4 * Q1 * Q3 := by
        rw [hQ3]
        linear_combination hT
      have hUp : 2 * p ≤ T - 2 * Q1 := by
        by_contra hcon
        have hlt : T - 2 * Q1 < 2 * p := not_le.mp hcon
        nlinarith [mul_le_mul h1 h3 hp.le (le_trans hp.le h1)]
      linarith
    · left
      have hU0 : 0 ≤ T - 2 * Q2 := by
        by_contra hcon
        have hlt : T < 2 * Q2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h12 (le_trans hp.le h2)]
      have hU2 : (T - 2 * Q2) ^ 2 = 4 * Q2 * Q3 := by
        rw [hQ3]
        linear_combination hT
      have hUp : 2 * p ≤ T - 2 * Q2 := by
        by_contra hcon
        have hlt : T - 2 * Q2 < 2 * p := not_le.mp hcon
        nlinarith [mul_le_mul h2 h3 hp.le (le_trans hp.le h2)]
      linarith

variable {p : ℕ} [Fact p.Prime]

theorem dvd_Q (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (x y : ℤ)
    (h : v * (x : ZMod p) + (y : ZMod p) = 0) : (p : ℤ) ∣ Q x y := by
  have h0 : ((Q x y : ℤ) : ZMod p) = 0 := by
    unfold Q
    push_cast
    linear_combination (x : ZMod p) ^ 2 * hv + ((y : ZMod p) - v * (x : ZMod p) - (x : ZMod p)) * h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0

theorem dvd_det (v : ZMod p) (x1 y1 x2 y2 : ℤ) (h1 : v * (x1 : ZMod p) + (y1 : ZMod p) = 0)
    (h2 : v * (x2 : ZMod p) + (y2 : ZMod p) = 0) : (p : ℤ) ∣ x1 * y2 - x2 * y1 := by
  have h0 : ((x1 * y2 - x2 * y1 : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (x1 : ZMod p) * h2 - (x2 : ZMod p) * h1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0

/-- The difference of two points with the same value lies in the lattice. -/
theorem diff_mem {m : ℕ} (v : ZMod p) (P P' : Fin m × Fin m) (h : value v P = value v P') :
    v * (((P'.1.val : ℤ) - (P.1.val : ℤ) : ℤ) : ZMod p)
      + (((P'.2.val : ℤ) - (P.2.val : ℤ) : ℤ) : ZMod p) = 0 := by
  have e : v * (P.1.val : ZMod p) + (P.2.val : ZMod p)
      = v * (P'.1.val : ZMod p) + (P'.2.val : ZMod p) := h
  push_cast
  linear_combination -e

theorem diff_ne {m : ℕ} (P P' : Fin m × Fin m) (h : P ≠ P') :
    (P'.1.val : ℤ) - (P.1.val : ℤ) ≠ 0 ∨ (P'.2.val : ℤ) - (P.2.val : ℤ) ≠ 0 := by
  by_contra hcon
  have h1 : (P'.1.val : ℤ) - (P.1.val : ℤ) = 0 := not_not.mp fun h1 => hcon (Or.inl h1)
  have h2 : (P'.2.val : ℤ) - (P.2.val : ℤ) = 0 := not_not.mp fun h2 => hcon (Or.inr h2)
  apply h
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · omega
  · omega

theorem fiber_le_two {m : ℕ} (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (hmp : m ^ 2 < p)
    (w : ZMod p) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun a => value v a = w)).card ≤ 2 := by
  by_contra hcon
  obtain ⟨P1, hP1, P2, hP2, P3, hP3, h12, h13, h23⟩ := Finset.two_lt_card.mp (not_le.mp hcon)
  have e1 : value v P1 = w := (Finset.mem_filter.mp hP1).2
  have e2 : value v P2 = w := (Finset.mem_filter.mp hP2).2
  have e3 : value v P3 = w := (Finset.mem_filter.mp hP3).2
  have hmZ : ((m : ℤ)) ^ 2 < (p : ℤ) := by exact_mod_cast hmp
  have hppos : (0 : ℤ) < (p : ℤ) := by
    have := (Fact.out : p.Prime).pos
    exact_mod_cast this
  have b11 := P1.1.isLt
  have b12 := P1.2.isLt
  have b21 := P2.1.isLt
  have b22 := P2.2.isLt
  have b31 := P3.1.isLt
  have b32 := P3.2.isLt
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hs : (0 : ℤ) ≤ (m : ℤ) - 1 := by linarith
  have hsq : ((m : ℤ) - 1) ^ 2 < (p : ℤ) := by nlinarith
  -- the three difference vectors
  have m1 := diff_mem v P1 P2 (e1.trans e2.symm)
  have m2 := diff_mem v P1 P3 (e1.trans e3.symm)
  have m3 := diff_mem v P2 P3 (e2.trans e3.symm)
  have q1 := Int.le_of_dvd (Q_pos (diff_ne P1 P2 h12)) (dvd_Q v hv _ _ m1)
  have q2 := Int.le_of_dvd (Q_pos (diff_ne P1 P3 h13)) (dvd_Q v hv _ _ m2)
  have q3 := Int.le_of_dvd (Q_pos (diff_ne P2 P3 h23)) (dvd_Q v hv _ _ m3)
  have hdvd := dvd_det v _ _ _ _ m1 m2
  have hdet : ((P2.1.val : ℤ) - (P1.1.val : ℤ)) * ((P3.2.val : ℤ) - (P1.2.val : ℤ))
      - ((P3.1.val : ℤ) - (P1.1.val : ℤ)) * ((P2.2.val : ℤ) - (P1.2.val : ℤ)) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hdvd ?_
    refine lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) hsq
    · have h := det_le (X2 := (P2.1.val : ℤ) - (P1.1.val : ℤ))
        (X3 := (P3.1.val : ℤ) - (P1.1.val : ℤ)) (Y2 := -((P2.2.val : ℤ) - (P1.2.val : ℤ)))
        (Y3 := -((P3.2.val : ℤ) - (P1.2.val : ℤ))) (s := (m : ℤ) - 1) hs
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      linarith
    · exact det_le (X2 := (P2.1.val : ℤ) - (P1.1.val : ℤ))
        (X3 := (P3.1.val : ℤ) - (P1.1.val : ℤ)) (Y2 := (P2.2.val : ℤ) - (P1.2.val : ℤ))
        (Y3 := (P3.2.val : ℤ) - (P1.2.val : ℤ)) (s := (m : ℤ) - 1) hs
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
  have e : Q ((P3.1.val : ℤ) - (P2.1.val : ℤ)) ((P3.2.val : ℤ) - (P2.2.val : ℤ))
      = Q (((P3.1.val : ℤ) - (P1.1.val : ℤ)) - ((P2.1.val : ℤ) - (P1.1.val : ℤ)))
          (((P3.2.val : ℤ) - (P1.2.val : ℤ)) - ((P2.2.val : ℤ) - (P1.2.val : ℤ))) := by
    congr 1 <;> ring
  rw [e] at q3
  have u1 := Q_le (x := (P2.1.val : ℤ) - (P1.1.val : ℤ)) (y := (P2.2.val : ℤ) - (P1.2.val : ℤ))
    (s := (m : ℤ) - 1) (by omega) (by omega) (by omega) (by omega)
  have u2 := Q_le (x := (P3.1.val : ℤ) - (P1.1.val : ℤ)) (y := (P3.2.val : ℤ) - (P1.2.val : ℤ))
    (s := (m : ℤ) - 1) (by omega) (by omega) (by omega) (by omega)
  have u3 := Q_le
    (x := ((P3.1.val : ℤ) - (P1.1.val : ℤ)) - ((P2.1.val : ℤ) - (P1.1.val : ℤ)))
    (y := ((P3.2.val : ℤ) - (P1.2.val : ℤ)) - ((P2.2.val : ℤ) - (P1.2.val : ℤ)))
    (s := (m : ℤ) - 1) (by omega) (by omega) (by omega) (by omega)
  rcases collinear hppos hdet q1 q2 q3 with h | h | h
  · linarith
  · linarith
  · linarith

theorem card_univ_box (m : ℕ) : (Finset.univ : Finset (Fin m × Fin m)).card = m ^ 2 := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

theorem partA {m : ℕ} (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (hmp : m ^ 2 < p) :
    m ^ 2 ≤ 2 * (intervalSums p m v).card := by
  classical
  have h := Finset.card_le_mul_card_image (f := value (m := m) v)
    (Finset.univ : Finset (Fin m × Fin m)) 2 (fun w _ => fiber_le_two v hv hmp w)
  rw [card_univ_box] at h
  exact h

theorem partB {m : ℕ} (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (hm : 0 < m)
    (h3 : 3 * (m - 1) ^ 2 < p) : (intervalSums p m v).card = m ^ 2 := by
  classical
  have hinj : Function.Injective (value (m := m) v) := by
    intro P1 P2 heq
    by_contra hne
    have b11 := P1.1.isLt
    have b12 := P1.2.isLt
    have b21 := P2.1.isLt
    have b22 := P2.2.isLt
    have q := Int.le_of_dvd (Q_pos (diff_ne P1 P2 hne)) (dvd_Q v hv _ _ (diff_mem v P1 P2 heq))
    have u := Q_le (x := (P2.1.val : ℤ) - (P1.1.val : ℤ)) (y := (P2.2.val : ℤ) - (P1.2.val : ℤ))
      (s := (m : ℤ) - 1) (by omega) (by omega) (by omega) (by omega)
    have h3Z : 3 * ((m : ℤ) - 1) ^ 2 < (p : ℤ) := by
      have hc : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
        rw [Nat.cast_sub hm]
        rfl
      rw [← hc]
      exact_mod_cast h3
    linarith
  unfold intervalSums
  rw [Finset.card_image_of_injective _ hinj, card_univ_box]

theorem partC {m : ℕ} (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (hm : 0 < m) :
    (tripleSums p m v).card ≤ (2 * m - 1) ^ 2 := by
  classical
  have hsub : tripleSums p m v ⊆
      ((Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)) ×ˢ (Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1))).image
        (fun z : ℤ × ℤ => v * (z.1 : ZMod p) + (z.2 : ZMod p)) := by
    intro w hw
    unfold tripleSums at hw
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hw
    have b1 := a.1.isLt
    have b2 := a.2.1.isLt
    have b3 := a.2.2.isLt
    refine Finset.mem_image.mpr ⟨((a.2.1.val : ℤ) - (a.1.val : ℤ), (a.2.2.val : ℤ) - (a.1.val : ℤ)),
      ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> show (_ : ℤ) ≤ _ <;> omega
    · show v * (((a.2.1.val : ℤ) - (a.1.val : ℤ) : ℤ) : ZMod p)
          + (((a.2.2.val : ℤ) - (a.1.val : ℤ) : ℤ) : ZMod p)
        = v ^ 2 * (a.1.val : ZMod p) + v * (a.2.1.val : ZMod p) + (a.2.2.val : ZMod p)
      push_cast
      linear_combination (-(a.1.val : ZMod p)) * hv
  have hcard : (Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)).card = 2 * m - 1 := by
    rw [Int.card_Icc]
    omega
  calc (tripleSums p m v).card
      ≤ (((Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)) ×ˢ
          (Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1))).image
            (fun z : ℤ × ℤ => v * (z.1 : ZMod p) + (z.2 : ZMod p))).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)) ×ˢ
          (Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1))).card := Finset.card_image_le
    _ = (2 * m - 1) ^ 2 := by rw [Finset.card_product, hcard, sq]

theorem part1 (v : ZMod p) (A : Finset (ZMod p)) :
    (pairSums A v).card = A.card ^ 2 ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ c → v * (a - c) ≠ d - b := by
  classical
  have hc : (A ×ˢ A).card = A.card ^ 2 := by rw [Finset.card_product, sq]
  unfold pairSums
  rw [← hc, Finset.card_image_iff]
  constructor
  · intro hinj a ha b hb c hcA d hd hac heq
    have hmem1 : (a, b) ∈ (↑(A ×ˢ A) : Set (ZMod p × ZMod p)) :=
      Finset.mem_coe.mpr (Finset.mk_mem_product ha hb)
    have hmem2 : (c, d) ∈ (↑(A ×ˢ A) : Set (ZMod p × ZMod p)) :=
      Finset.mem_coe.mpr (Finset.mk_mem_product hcA hd)
    have hval : v * a + b = v * c + d := by linear_combination heq
    have hpair : (a, b) = (c, d) := hinj hmem1 hmem2 hval
    exact hac (congrArg Prod.fst hpair)
  · intro h x hx y hy hxy
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    have hx' := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_product.mp (Finset.mem_coe.mp hy)
    have hval : v * a + b = v * c + d := hxy
    by_cases hac : a = c
    · have hbd : b = d := by
        rw [hac] at hval
        exact add_left_cancel hval
      rw [hac, hbd]
    · exact absurd (by linear_combination hval : v * (a - c) = d - b)
        (h a hx'.1 b hx'.2 c hy'.1 d hy'.2 hac)

end MO340006

theorem OMA.solution : type_of% @OMA.S_mo_340006.main := by
  intro p _ v _
  refine ⟨fun A => MO340006.part1 v A, ?_⟩
  intro hv3 hv1 m hm hmp
  have hv : v ^ 2 + v + 1 = 0 := by
    have h : (v - 1) * (v ^ 2 + v + 1) = 0 := by linear_combination hv3
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) hv1
    · exact h
  exact ⟨MO340006.partA v hv hmp, MO340006.partB v hv hm, MO340006.partC v hv hm⟩
