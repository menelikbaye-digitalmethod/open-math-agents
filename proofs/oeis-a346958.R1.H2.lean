import OMAReductions.R_oeis_a346958_R1

-- Original proof, released under Apache-2.0.
-- Upstream target and arithmetic lemmas: reductions/oeis-a346958.R1.lean on main.
-- Upstream reduction credit: @7fff-zip; Apache-2.0.

namespace OMA_H2

noncomputable def root (t : ℕ) : ℝ := Real.sqrt (2 * (t : ℝ) - 1)
noncomputable def poly (u : ℝ) : ℝ := (u ^ 3 - 3 * u ^ 2 + 5 * u - 3) / 12
noncomputable def potential (t : ℕ) : ℝ := if t = 0 then 0 else poly (root t)
noncomputable def slope (u : ℝ) : ℝ := (u ^ 2 + 1) / (4 * (u + 1))
noncomputable def secant (u v : ℝ) : ℝ := (u ^ 2 + u * v + v ^ 2 - 3 * (u + v) + 5) / (6 * (u + v))

lemma root_sq {t : ℕ} (ht : 0 < t) : root t ^ 2 = 2 * (t : ℝ) - 1 := by
  unfold root
  apply Real.sq_sqrt
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  linarith

lemma root_one_le {t : ℕ} (ht : 0 < t) : 1 ≤ root t := by
  have hsq := root_sq ht
  have hn : 0 ≤ root t := Real.sqrt_nonneg _
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  nlinarith

lemma root_mono {a b : ℕ} (hab : a ≤ b) : root a ≤ root b := by
  apply Real.sqrt_le_sqrt
  have h : (a : ℝ) ≤ b := by exact_mod_cast hab
  linarith

lemma layer_root_bound (s b : ℕ) (hs : 0 < s) (hb : 4 ≤ b)
    (hi : 8 * s + 4 * b ≤ b ^ 2 + 8) : 2 + 2 * root s ≤ (b : ℝ) := by
  have hu := root_one_le hs
  have hsq := root_sq hs
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hi' : 8 * (s : ℝ) + 4 * b ≤ (b : ℝ) ^ 2 + 8 := by exact_mod_cast hi
  by_contra hn
  have h1 : 0 < 2 + 2 * root s - (b : ℝ) := by linarith
  have h2 : 0 < 2 * root s + (b : ℝ) - 2 := by linarith
  have hp := mul_pos h1 h2
  nlinarith

lemma potential_zero : potential 0 = 0 := by simp [potential]

lemma potential_pos_formula {t : ℕ} (ht : 0 < t) : potential t = poly (root t) := by
  simp [potential, Nat.ne_of_gt ht]

lemma potential_identity {t : ℕ} (ht : 0 < t) :
    (t : ℝ) + 2 * potential t = (root t ^ 3 + 5 * root t) / 6 := by
  rw [potential_pos_formula ht]
  unfold poly
  nlinarith [root_sq ht]

lemma slope_pos {u : ℝ} (hu : 1 ≤ u) : 0 < slope u := by
  unfold slope
  have hd : 0 < 4 * (u + 1) := by linarith
  exact div_pos (by positivity) hd

lemma slope_mul (u : ℝ) (hu : 1 ≤ u) :
    slope u * (2 + 2 * u) = (u ^ 2 + 1) / 2 := by
  unfold slope
  field_simp [show u + 1 ≠ 0 by linarith]
  <;> ring

lemma slope_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : slope u ≤ slope v := by
  have hv : 1 ≤ v := hu.trans huv
  have hprod : 1 ≤ u * v := by
    nlinarith [mul_nonneg (show 0 ≤ u - 1 by linarith) (show 0 ≤ v - 1 by linarith)]
  have hp : 0 ≤ (v - u) * (u * v + u + v - 1) := by
    apply mul_nonneg
    · linarith
    · linarith
  unfold slope
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

lemma poly_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ poly u := by
  have he : poly u = (u - 1) * ((u - 1) ^ 2 + 2) / 12 := by
    unfold poly
    ring
  rw [he]
  have hh : 0 ≤ u - 1 := by linarith
  positivity

lemma potential_nonneg (t : ℕ) : 0 ≤ potential t := by
  by_cases ht : t = 0
  · simp [ht, potential_zero]
  · rw [potential_pos_formula (Nat.pos_of_ne_zero ht)]
    exact poly_nonneg (root_one_le (Nat.pos_of_ne_zero ht))

lemma poly_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : poly u ≤ poly v := by
  have hv : 1 ≤ v := hu.trans huv
  have hu0 : 0 ≤ u - 1 := by linarith
  have hv0 : 0 ≤ v - 1 := by linarith
  have huv0 : 0 ≤ v - u := by linarith
  have hp : 0 ≤ (v - u) * ((u - 1) ^ 2 + (u - 1) * (v - 1) + (v - 1) ^ 2 + 2) := by
    positivity
  unfold poly
  nlinarith

lemma poly_shift (u : ℝ) : poly (u + 2) = poly u + (u ^ 2 + 1) / 2 := by
  unfold poly
  ring

lemma poly_upper {u : ℝ} (hu : 1 ≤ u) :
    poly u ≤ slope u * ((u ^ 2 + 1) / 2) := by
  have he : slope u * ((u ^ 2 + 1) / 2) - poly u =
      ((u - 1) ^ 4 + 8 * (u - 1) ^ 3 + 20 * (u - 1) ^ 2 + 16 * (u - 1) + 12) /
        (24 * (u + 1)) := by
    unfold slope poly
    field_simp [show u + 1 ≠ 0 by linarith]
    <;> ring
  rw [← sub_nonneg, he]
  have hh : 0 ≤ u - 1 := by linarith
  have hd : 0 < 24 * (u + 1) := by linarith
  positivity

lemma secant_mono_first (a b c : ℝ)
    (hac : 0 < a + c) (hbc : 0 < b + c)
    (hab : a ≤ b) (hcoef : 0 ≤ a * b + c * (a + b) - 5) :
    secant a c ≤ secant b c := by
  have hp := mul_nonneg (sub_nonneg.mpr hab) hcoef
  unfold secant
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

lemma secant_comm (a b : ℝ) : secant a b = secant b a := by
  unfold secant
  congr 1 <;> ring

lemma secant_upper (U w v : ℝ) (hU : 1 ≤ U) (hw : 1 ≤ w) (hv : 3 ≤ v)
    (hwU : w ≤ U) (hvU : v ≤ U + 2) : secant w v ≤ slope U := by
  have hprod : 1 ≤ w * U := by
    nlinarith [mul_nonneg (show 0 ≤ w - 1 by linarith) (show 0 ≤ U - 1 by linarith)]
  have hsum : 6 ≤ v * (w + U) := by
    nlinarith [mul_nonneg (show 0 ≤ v - 3 by linarith) (show 0 ≤ w + U by linarith)]
  have h1 : secant w v ≤ secant U v :=
    secant_mono_first w U v (by linarith) (by linarith) hwU (by linarith)
  have hprod2 : 9 ≤ v * (U + 2) := by
    nlinarith [mul_nonneg (show 0 ≤ v - 3 by linarith) (show 0 ≤ U + 2 by linarith)]
  have hprod3 : 0 ≤ U * (v + (U + 2)) := by positivity
  have h2 : secant v U ≤ secant (U + 2) U :=
    secant_mono_first v (U + 2) U (by linarith) (by linarith) hvU (by linarith)
  have he : secant U (U + 2) = slope U := by
    unfold secant slope
    field_simp [show U + 1 ≠ 0 by linarith, show U + (U + 2) ≠ 0 by linarith]
    <;> ring
  calc
    secant w v ≤ secant U v := h1
    _ = secant v U := secant_comm _ _
    _ ≤ secant (U + 2) U := h2
    _ = secant U (U + 2) := secant_comm _ _
    _ = slope U := he

lemma poly_secant (w v : ℝ) (hwv : 0 < w + v) :
    poly v - poly w = secant w v * (((v ^ 2 + 1) / 2) - ((w ^ 2 + 1) / 2)) := by
  unfold poly secant
  field_simp [ne_of_gt hwv]
  <;> ring

lemma positive_step (U u w q : ℝ)
    (hU : 1 ≤ U) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (huU : u ≤ U) (hwU : w ≤ U)
    (hq : 2 + 2 * u ≤ q)
    (hqa : (w ^ 2 + 1) / 2 ≤ (u ^ 2 + 1) / 2 + q) :
    (u ^ 2 + 1) / 2 + poly u - poly w ≤
      slope U * (q + (u ^ 2 + 1) / 2 - (w ^ 2 + 1) / 2) := by
  have hLam := le_of_lt (slope_pos hU)
  by_cases hwu : u + 2 ≤ w
  · have hp := poly_mono (show 1 ≤ u + 2 by linarith) hwu
    rw [poly_shift] at hp
    have hh : 0 ≤ slope U * (q + (u ^ 2 + 1) / 2 - (w ^ 2 + 1) / 2) := by
      apply mul_nonneg hLam
      linarith
    linarith
  · have hwv : w ≤ u + 2 := le_of_lt (lt_of_not_ge hwu)
    have hd : 0 ≤ ((u + 2) ^ 2 + 1) / 2 - (w ^ 2 + 1) / 2 := by
      nlinarith [mul_nonneg (show 0 ≤ u + 2 - w by linarith) (show 0 ≤ u + 2 + w by linarith)]
    have hs := secant_upper U w (u + 2) hU hw (by linarith) hwU (by linarith)
    have he := poly_secant w (u + 2) (by linarith)
    have hp := mul_le_mul_of_nonneg_right hs hd
    have hq' : ((u + 2) ^ 2 + 1) / 2 - (w ^ 2 + 1) / 2 ≤
        q + (u ^ 2 + 1) / 2 - (w ^ 2 + 1) / 2 := by nlinarith
    have hq'' := mul_le_mul_of_nonneg_left hq' hLam
    rw [poly_shift] at he
    linarith

lemma step (M a s : ℕ) (q : ℝ) (hM : 0 < M) (ha : a ≤ M) (hs : s ≤ M)
    (hqa : (a : ℝ) ≤ (s : ℝ) + q) (hq0 : 0 ≤ q)
    (hq : 0 < s → 2 + 2 * root s ≤ q) :
    slope (root M) * q - (s : ℝ) ≥
      (slope (root M) * (a : ℝ) - potential a) -
        (slope (root M) * (s : ℝ) - potential s) := by
  have hU := root_one_le hM
  have hLam := le_of_lt (slope_pos hU)
  by_cases hs0 : s = 0
  · subst s
    simp only [Nat.cast_zero, potential_zero, mul_zero, sub_zero, zero_add] at hqa ⊢
    have hh := mul_le_mul_of_nonneg_left hqa hLam
    have hp := potential_nonneg a
    linarith
  have hsp : 0 < s := Nat.pos_of_ne_zero hs0
  have hu := root_one_le hsp
  have huU := root_mono hs
  have hsr : (s : ℝ) = (root s ^ 2 + 1) / 2 := by nlinarith [root_sq hsp]
  by_cases ha0 : a = 0
  · subst a
    simp only [Nat.cast_zero, potential_zero, mul_zero, zero_sub] at hqa ⊢
    have hlam := slope_mono hu huU
    have hp := poly_upper hu
    have hsnon : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hh := mul_le_mul_of_nonneg_right hlam hsnon
    rw [← hsr] at hp
    rw [potential_pos_formula hsp]
    have hq' := mul_le_mul_of_nonneg_left (hq hsp) hLam
    have hs' := mul_le_mul_of_nonneg_right hlam (show 0 ≤ 2 + 2 * root s by linarith)
    rw [slope_mul (root s) hu, ← hsr] at hs'
    linarith
  have hap : 0 < a := Nat.pos_of_ne_zero ha0
  have hw := root_one_le hap
  have hwU := root_mono ha
  have har : (a : ℝ) = (root a ^ 2 + 1) / 2 := by nlinarith [root_sq hap]
  have h := positive_step (root M) (root s) (root a) q hU hu hw huU hwU (hq hsp)
    (by rw [← har, ← hsr]; exact hqa)
  rw [← har, ← hsr] at h
  rw [potential_pos_formula hap, potential_pos_formula hsp]
  linarith

lemma calibration (U W : ℝ) (hU : 1 ≤ U) (hUW : U ≤ W) :
    slope U * ((W + 1) ^ 2 - (U + 1) ^ 2) + (U ^ 3 + 5 * U) / 6 ≤
      (W ^ 3 + 5 * W) / 6 := by
  have hcoef : 0 ≤ U ^ 2 + 2 * U - 1 := by nlinarith
  have he : (W ^ 3 + 5 * W) / 6 -
      (slope U * ((W + 1) ^ 2 - (U + 1) ^ 2) + (U ^ 3 + 5 * U) / 6) =
      (W - U) * (4 * (U + 1) + 3 * (U ^ 2 + 2 * U - 1) * (W - U) +
        2 * (U + 1) * (W - U) ^ 2) / (12 * (U + 1)) := by
    unfold slope
    field_simp [show U + 1 ≠ 0 by linarith]
    <;> ring
  rw [← sub_nonneg, he]
  have hd : 0 ≤ W - U := by linarith
  have hden : 0 < 12 * (U + 1) := by linarith
  have hu : 0 < U + 1 := by linarith
  positivity

end OMA_H2

namespace OMA_H2Seq

lemma sum_split {α : Type*} [AddCommMonoid α] (a j b : ℤ)
    (haj : a ≤ j) (hjb : j ≤ b) (f : ℤ → α) :
    (∑ z ∈ Finset.Icc a b, f z) =
      (∑ z ∈ Finset.Ico a j, f z) + f j + ∑ z ∈ Finset.Ioc j b, f z := by
  have hu : Finset.Icc a b = (Finset.Ico a j ∪ {j}) ∪ Finset.Ioc j b := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
      Finset.mem_Ioc]
    omega
  have hd1 : Disjoint (Finset.Ico a j) ({j} : Finset ℤ) := by simp
  have hd2 : Disjoint (Finset.Ico a j ∪ {j}) (Finset.Ioc j b) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hz
    simp only [Finset.mem_Ioc] at hz'
    omega
  rw [hu, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]

lemma sum_shift_right {α : Type*} [AddCommMonoid α] (a j : ℤ) (f : ℤ → α) :
    (∑ z ∈ Finset.Ico a j, f (z + 1)) = ∑ z ∈ Finset.Ioc a j, f z := by
  apply Finset.sum_bij (fun z _ => z + 1)
  · intro z hz
    simp only [Finset.mem_Ico] at hz
    simp only [Finset.mem_Ioc]
    omega
  · intro z hz w hw he
    omega
  · intro z hz
    refine ⟨z - 1, ?_, ?_⟩
    · simp only [Finset.mem_Ioc] at hz
      simp only [Finset.mem_Ico]
      omega
    · omega
  · intro z hz
    rfl

lemma sum_shift_left {α : Type*} [AddCommMonoid α] (j b : ℤ) (f : ℤ → α) :
    (∑ z ∈ Finset.Ioc j b, f (z - 1)) = ∑ z ∈ Finset.Ico j b, f z := by
  apply Finset.sum_bij (fun z _ => z - 1)
  · intro z hz
    simp only [Finset.mem_Ioc] at hz
    simp only [Finset.mem_Ico]
    omega
  · intro z hz w hw he
    omega
  · intro z hz
    refine ⟨z + 1, ?_, ?_⟩
    · simp only [Finset.mem_Ico] at hz
      simp only [Finset.mem_Ioc]
      omega
    · omega
  · intro z hz
    rfl

lemma telescope_left (a j : ℤ) (haj : a ≤ j) (p : ℤ → ℝ) :
    (∑ z ∈ Finset.Ico a j, (p (z+1)-p z)) = p j-p a := by
  rw [Finset.sum_sub_distrib, sum_shift_right]
  have h1 := Finset.sum_Ico_add_eq_sum_Icc (f := p) haj
  have h2 := Finset.add_sum_Ioc_eq_sum_Icc (f := p) haj
  linarith

lemma telescope_right (j b : ℤ) (hjb : j ≤ b) (p : ℤ → ℝ) :
    (∑ z ∈ Finset.Ioc j b, (p (z-1)-p z)) = p j-p b := by
  rw [Finset.sum_sub_distrib, sum_shift_left]
  have h1 := Finset.sum_Ico_add_eq_sum_Icc (f := p) hjb
  have h2 := Finset.add_sum_Ioc_eq_sum_Icc (f := p) hjb
  linarith

lemma potential_sum (a j b : ℤ) (haj : a ≤ j) (hjb : j ≤ b) (p f : ℤ → ℝ)
    (hl : ∀ z ∈ Finset.Ico a j, p (z+1)-p z ≤ f z)
    (hr : ∀ z ∈ Finset.Ioc j b, p (z-1)-p z ≤ f z) :
    2*p j-p a-p b+f j ≤ ∑ z ∈ Finset.Icc a b, f z := by
  have h1 := Finset.sum_le_sum hl
  have h2 := Finset.sum_le_sum hr
  rw [telescope_left a j haj p] at h1
  rw [telescope_right j b hjb p] at h2
  rw [sum_split a j b haj hjb f]
  linarith

lemma charge_sum (a j b : ℤ) (haj : a ≤ j) (hjb : j ≤ b)
    (s n : ℤ → ℕ) (p : ℕ → ℝ) (l : ℝ)
    (ha : s a = 0) (hb : s b = 0) (hp : p 0 = 0)
    (hl : ∀ z ∈ Finset.Ico a j,
      (l*(s (z+1):ℝ)-p (s (z+1)))-(l*(s z:ℝ)-p (s z)) ≤
        l*((n z:ℝ)-(s z:ℝ))-(s z:ℝ))
    (hr : ∀ z ∈ Finset.Ioc j b,
      (l*(s (z-1):ℝ)-p (s (z-1)))-(l*(s z:ℝ)-p (s z)) ≤
        l*((n z:ℝ)-(s z:ℝ))-(s z:ℝ)) :
    2*(l*(s j:ℝ)-p (s j))+(l*((n j:ℝ)-(s j:ℝ))-(s j:ℝ)) ≤
      l*((∑ z ∈ Finset.Icc a b, n z : ℕ)-(∑ z ∈ Finset.Icc a b, s z : ℕ))-
        (∑ z ∈ Finset.Icc a b, s z : ℕ) := by
  have hh := potential_sum a j b haj hjb (fun z => l*(s z:ℝ)-p (s z))
    (fun z => l*((n z:ℝ)-(s z:ℝ))-(s z:ℝ)) hl hr
  simp only [ha,hb,hp,Nat.cast_zero,mul_zero,sub_zero] at hh
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum] using hh

lemma peak_layer_bound (a j b : ℤ) (s n : ℤ → ℕ) (c : ℕ)
    (haj : a ≤ j) (hjb : j ≤ b)
    (ha : s a = 0) (hb : s b = 0)
    (hleft : ∀ z : ℤ, s (z - 1) ≤ n z)
    (hright : ∀ z : ℤ, s (z + 1) ≤ n z)
    (hj : s j + c ≤ n j) :
    (∑ z ∈ Finset.Icc a b, s z) + 2 * s j + c ≤
      ∑ z ∈ Finset.Icc a b, n z := by
  have hl : (∑ z ∈ Finset.Ioc a j, s z) ≤ ∑ z ∈ Finset.Ico a j, n z := by
    rw [← sum_shift_right]
    exact Finset.sum_le_sum fun z _ => hright z
  have hr : (∑ z ∈ Finset.Ico j b, s z) ≤ ∑ z ∈ Finset.Ioc j b, n z := by
    rw [← sum_shift_left]
    exact Finset.sum_le_sum fun z _ => hleft z
  have hsl := Finset.sum_Ico_add_eq_sum_Icc (f := s) haj
  have hsr := Finset.add_sum_Ioc_eq_sum_Icc (f := s) haj
  have htl := Finset.sum_Ico_add_eq_sum_Icc (f := s) hjb
  have htr := Finset.add_sum_Ioc_eq_sum_Icc (f := s) hjb
  rw [ha] at hsr
  rw [hb] at htl
  have hs := sum_split a j b haj hjb s
  have hn := sum_split a j b haj hjb n
  omega

lemma peak_scalar_bound (m t b : ℕ)
    (ht : 2 * m ^ 2 + 2 * m + 1 ≤ t)
    (hb : 4 ≤ b) (hi : 8 * t + 4 * b ≤ b ^ 2 + 8) :
    4 * (m + 1) ^ 2 + 2 ≤ 2 * t + b := by
  have hb' : 4 * m + 4 ≤ b := by
    by_contra hn
    have h : b ≤ 4 * m + 3 := by omega
    have hc : b - 2 + 2 = b := Nat.sub_add_cancel (by omega)
    have hc' : b - 2 ≤ 4 * m + 1 := by omega
    have hs := Nat.mul_self_le_mul_self hc'
    have he : b = (b - 2) + 2 := hc.symm
    rw [he] at hi
    nlinarith
  nlinarith

end OMA_H2Seq


namespace OMA_H2Seq

lemma main_of_potential (r p : ℕ → ℝ) (f : ℝ → ℝ)
    (hrsq : ∀ t : ℕ, 0<t → r t ^ 2 = 2*(t:ℝ)-1)
    (hrone : ∀ t : ℕ, 0<t → 1 ≤ r t)
    (hpzero : p 0 = 0)
    (hpid : ∀ t : ℕ, 0<t → (t:ℝ)+2*p t=(r t ^ 3+5*r t)/6)
    (hpos : ∀ U : ℝ, 1≤U → 0<f U)
    (hplane : ∀ s b : ℕ, 0<s → 4≤b → 8*s+4*b≤b^2+8 → 2+2*r s≤(b:ℝ))
    (hstep : ∀ (M a s : ℕ) (q : ℝ), 0<M → a≤M → s≤M →
      (a:ℝ)≤(s:ℝ)+q → 0≤q → (0<s → 2+2*r s≤q) →
        (f (r M)*(a:ℝ)-p a)-(f (r M)*(s:ℝ)-p s) ≤ f (r M)*q-(s:ℝ))
    (hcal : ∀ U W : ℝ, 1≤U → U≤W →
      f U*((W+1)^2-(U+1)^2)+(U^3+5*U)/6 ≤ (W^3+5*W)/6)
    (m L : ℕ) (s n : ℤ → ℕ)
    (hsupport : ∀ z : ℤ, s z≠0 → -(L:ℤ)<z ∧ z<(L:ℤ))
    (hleft : ∀ z : ℤ, s (z-1)≤n z)
    (hright : ∀ z : ℤ, s (z+1)≤n z)
    (hlayer : ∀ z : ℤ, 0<s z → ∃ b : ℕ, 4≤b ∧ 8*s z+4*b≤b^2+8 ∧ s z+b≤n z)
    (hvolume : ((∑ z ∈ Finset.Icc (-(L:ℤ)) (L:ℤ), s z : ℕ):ℝ)=
      ((2*(m:ℝ)+1)^3+5*(2*(m:ℝ)+1))/6) :
    (∑ z ∈ Finset.Icc (-(L:ℤ)) (L:ℤ), s z)+4*(m+1)^2+2 ≤
      ∑ z ∈ Finset.Icc (-(L:ℤ)) (L:ℤ), n z := by
  let I : Finset ℤ := Finset.Icc (-(L:ℤ)) (L:ℤ)
  let S : ℕ := ∑ z ∈ I, s z
  let N : ℕ := ∑ z ∈ I, n z
  change S+4*(m+1)^2+2≤N
  have hI : I.Nonempty := ⟨0, by simp [I]⟩
  obtain ⟨j,hj,hmax⟩ := I.exists_max_image s hI
  have hjbounds : -(L:ℤ)≤j ∧ j≤(L:ℤ) := Finset.mem_Icc.mp hj
  have hW : (0:ℝ)<2*(m:ℝ)+1 := by positivity
  have hSpos : 0<S := by
    have hSreal : (0:ℝ)<S := by
      change (0:ℝ)<((∑ z ∈ Finset.Icc (-(L:ℤ)) (L:ℤ), s z : ℕ):ℝ)
      rw [hvolume]
      positivity
    exact_mod_cast hSreal
  let M := s j
  have hM : 0<M := by
    by_contra h
    have hzero : M=0 := by omega
    have hsumzero : S=0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have h := hmax z hz
      change s z≤M at h
      omega
    omega
  have hmaxall : ∀ z : ℤ, s z≤M := by
    intro z
    by_cases hz : z∈I
    · exact hmax z hz
    · have hs0 : s z=0 := by
        by_contra hs0
        obtain ⟨ha,hb⟩ := hsupport z hs0
        apply hz
        exact Finset.mem_Icc.mpr ⟨le_of_lt ha,le_of_lt hb⟩
      rw [hs0]
      exact Nat.zero_le _
  have ha : s (-(L:ℤ))=0 := by
    by_contra h
    have hh := hsupport (-(L:ℤ)) h
    omega
  have hb : s (L:ℤ)=0 := by
    by_contra h
    have hh := hsupport (L:ℤ) h
    omega
  obtain ⟨bj,hbj,hbij,hjbig⟩ := hlayer j hM
  by_cases hpeak : 2*m^2+2*m+1≤M
  · have hpeakbound := peak_layer_bound (-(L:ℤ)) j (L:ℤ) s n bj
      hjbounds.1 hjbounds.2 ha hb hleft hright hjbig
    have hscalar := peak_scalar_bound m M bj hpeak hbj hbij
    change S+2*M+bj≤N at hpeakbound
    omega
  have hns : ∀ z : ℤ, s z≤n z := by
    intro z
    by_cases hs0 : s z=0
    · simp [hs0]
    · obtain ⟨b,_,_,h⟩ := hlayer z (Nat.pos_of_ne_zero hs0)
      omega
  have hqroot : ∀ z : ℤ, 0<s z → 2+2*r (s z) ≤ (n z:ℝ)-(s z:ℝ) := by
    intro z hz
    obtain ⟨b,hb,hi,hn⟩ := hlayer z hz
    have hr := hplane (s z) b hz hb hi
    have hn' : (s z:ℝ)+(b:ℝ)≤(n z:ℝ) := by exact_mod_cast hn
    linarith
  let U := r M
  let W : ℝ := 2*(m:ℝ)+1
  let l := f U
  let D : ℝ := (N:ℝ)-(S:ℝ)
  have hU : 1≤U := hrone M hM
  have hsquare : U^2=2*(M:ℝ)-1 := hrsq M hM
  have hWone : 1≤W := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    dsimp [W]
    linarith
  have hUW : U≤W := by
    have hMbound : M≤2*m^2+2*m+1 := by omega
    have hMbound' : (M:ℝ)≤2*(m:ℝ)^2+2*(m:ℝ)+1 := by exact_mod_cast hMbound
    dsimp [W]
    nlinarith
  have hlpos : 0<l := hpos U hU
  have hpl : ∀ z ∈ Finset.Ico (-(L:ℤ)) j,
      (l*(s (z+1):ℝ)-p (s (z+1)))-(l*(s z:ℝ)-p (s z)) ≤
        l*((n z:ℝ)-(s z:ℝ))-(s z:ℝ) := by
    intro z hz
    apply hstep M (s (z+1)) (s z) ((n z:ℝ)-(s z:ℝ)) hM (hmaxall _) (hmaxall _)
    · have hh : (s (z+1):ℝ)≤(n z:ℝ) := by exact_mod_cast hright z
      linarith
    · exact sub_nonneg.mpr (by exact_mod_cast hns z)
    · exact hqroot z
  have hpr : ∀ z ∈ Finset.Ioc j (L:ℤ),
      (l*(s (z-1):ℝ)-p (s (z-1)))-(l*(s z:ℝ)-p (s z)) ≤
        l*((n z:ℝ)-(s z:ℝ))-(s z:ℝ) := by
    intro z hz
    apply hstep M (s (z-1)) (s z) ((n z:ℝ)-(s z:ℝ)) hM (hmaxall _) (hmaxall _)
    · have hh : (s (z-1):ℝ)≤(n z:ℝ) := by exact_mod_cast hleft z
      linarith
    · exact sub_nonneg.mpr (by exact_mod_cast hns z)
    · exact hqroot z
  have hcharge := charge_sum (-(L:ℤ)) j (L:ℤ) hjbounds.1 hjbounds.2
    s n p l ha hb hpzero hpl hpr
  change 2*(l*(M:ℝ)-p M)+(l*((n j:ℝ)-(M:ℝ))-(M:ℝ))≤l*D-(S:ℝ) at hcharge
  have hcenter : l*(2+2*U)≤l*((n j:ℝ)-(M:ℝ)) :=
    mul_le_mul_of_nonneg_left (hqroot j hM) (le_of_lt hlpos)
  have hcombined : (S:ℝ)≤l*(D-(2*(M:ℝ)+2+2*U))+((M:ℝ)+2*p M) := by
    nlinarith
  have hsize : 2*(M:ℝ)+2+2*U=(U+1)^2+2 := by nlinarith
  have hpidM : (M:ℝ)+2*p M=(U^3+5*U)/6 := hpid M hM
  rw [hsize,hpidM] at hcombined
  by_contra hgoal
  have hNlt : N<S+4*(m+1)^2+2 := Nat.lt_of_not_ge hgoal
  have hNlt' : (N:ℝ)<(S:ℝ)+4*((m:ℝ)+1)^2+2 := by exact_mod_cast hNlt
  have hDlt : D<(W+1)^2+2 := by dsimp [D,W]; nlinarith
  have hstrict : l*(D-((U+1)^2+2))+(U^3+5*U)/6 <
      l*(((W+1)^2+2)-((U+1)^2+2))+(U^3+5*U)/6 := by
    have hh := mul_lt_mul_of_pos_left hDlt hlpos
    linarith
  have hcalibrated := hcal U W hU hUW
  have hrewrite : ((W+1)^2+2)-((U+1)^2+2)=(W+1)^2-(U+1)^2 := by ring
  rw [hrewrite] at hstrict
  have hvolume' : (S:ℝ)=(W^3+5*W)/6 := hvolume
  change l*((W+1)^2-(U+1)^2)+(U^3+5*U)/6≤(W^3+5*W)/6 at hcalibrated
  linarith

end OMA_H2Seq


namespace OMA_H2Seq
lemma volume_cast (m : ℕ)
    (hd : 3 ∣ (2*m+1)*(2*m^2+2*m+3)) :
    ((((2*m+1)*(2*m^2+2*m+3)/3 : ℕ)):ℝ)=
      ((2*(m:ℝ)+1)^3+5*(2*(m:ℝ)+1))/6 := by
  have hn := Nat.mul_div_cancel' hd
  have hr : (3:ℝ)*(((2*m+1)*(2*m^2+2*m+3)/3 : ℕ):ℝ)=
      (2*(m:ℝ)+1)*(2*(m:ℝ)^2+2*(m:ℝ)+3) := by exact_mod_cast hn
  nlinarith only [hr]
end OMA_H2Seq
theorem OMA.solution : OMA.R_oeis_a346958_R1.H2 := by
  intro m L s n hsupport hleft hright hlayer hsum
  have hvolume : ((∑ z ∈ Finset.Icc (-(L:ℤ)) (L:ℤ), s z : ℕ):ℝ)=
      ((2*(m:ℝ)+1)^3+5*(2*(m:ℝ)+1))/6 := by
    rw [hsum]
    exact OMA_H2Seq.volume_cast m (OMA.R_oeis_a346958_R1.V_dvd m)
  have hh := OMA_H2Seq.main_of_potential OMA_H2.root OMA_H2.potential OMA_H2.slope
    (fun t ht => OMA_H2.root_sq ht)
    (fun t ht => OMA_H2.root_one_le ht)
    OMA_H2.potential_zero
    (fun t ht => OMA_H2.potential_identity ht)
    (fun U hU => OMA_H2.slope_pos hU)
    OMA_H2.layer_root_bound
    OMA_H2.step OMA_H2.calibration
    m L s n hsupport hleft hright hlayer hvolume
  rw [hsum] at hh
  rw [OMA.R_oeis_a346958_R1.V_succ]
  simpa only [Nat.add_assoc] using hh
