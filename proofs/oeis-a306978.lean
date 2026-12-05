import OMAStatements.S_oeis_a306978

namespace OMA.Aux306978
open OMA.S_oeis_a306978

lemma sqrt_spec (x : ℕ) : Nat.sqrt (3*x*x) * Nat.sqrt (3*x*x) ≤ 3*x*x ∧
    3*x*x < (Nat.sqrt (3*x*x) + 1) * (Nat.sqrt (3*x*x) + 1) :=
  Nat.eq_sqrt.mp rfl

lemma step_mul (x : ℕ) (h : x % 3 = 0) : step x = x / 3 := by simp [step, h]
lemma step_not (x : ℕ) (h : x % 3 ≠ 0) : step x = Nat.sqrt (3*x*x) := by simp [step, h]

lemma arith1 (x y W : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hW : 0 ≤ W)
    (a2 : 3*x*x < (y+1)*(y+1)) (b2 : 3*y*y < W*W) (hc : W + 2 ≤ 3*x) : False := by
  have hx1 : 1 ≤ x := by omega
  have h1 : W * W ≤ (3*x-2)*(3*x-2) := mul_le_mul (by omega) (by omega) hW (by omega)
  have h2 : 2 * x ≤ y + 1 := by
    have : 12 * x < 6 * y + 7 := by nlinarith
    omega
  have h3 : (2*x-1)*(2*x-1) ≤ y*y := mul_le_mul (by omega) (by omega) (by omega) hy
  nlinarith

def G (x : ℕ) : Prop := 2 ≤ x ∧ x % 3 ≠ 0 ∧ step x % 3 ≠ 0

lemma G_step {x : ℕ} (h : G x) : G (step x) := by
  obtain ⟨h2, h3, h4⟩ := h
  have hs := step_not x h3
  obtain ⟨a1, a2⟩ := sqrt_spec x
  rw [← hs] at a1 a2
  have hy3 := step_not (step x) h4
  obtain ⟨b1, b2⟩ := sqrt_spec (step x)
  rw [← hy3] at b1 b2
  show 2 ≤ step x ∧ step x % 3 ≠ 0 ∧ step (step x) % 3 ≠ 0
  generalize step (step x) = w at b1 b2 hy3 ⊢
  generalize step x = y at a1 a2 b1 b2 h4 ⊢
  have hxy : x ≤ y := by
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul (show y + 1 ≤ x by omega) (show y + 1 ≤ x by omega)
    nlinarith
  refine ⟨by omega, h4, ?_⟩
  have hw1 : w < 3 * x := by
    by_contra hc
    push_neg at hc
    have h9 := Nat.mul_le_mul hc hc
    have he : y * y = 3 * (x * x) := by nlinarith
    have hd : 3 ∣ y * y := ⟨x * x, he⟩
    have hd' : 3 ∣ y := by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with h | h <;> exact h
    omega
  have hw2 : 3 * x < w + 3 := by
    by_contra hc
    push_neg at hc
    have hc' : (w:ℤ) + 3 ≤ 3 * (x:ℤ) := by exact_mod_cast hc
    have a2' : 3 * (x:ℤ) * x < ((y:ℤ) + 1) * (y + 1) := by exact_mod_cast a2
    have b2' : 3 * (y:ℤ) * y < ((w:ℤ) + 1) * (w + 1) := by exact_mod_cast b2
    exact arith1 (x : ℤ) (y : ℤ) ((w : ℤ) + 1) (by positivity) (by positivity) (by positivity)
      a2' b2' (by linarith)
  omega

lemma G_iter {x : ℕ} (h : G x) : ∀ k, G (step^[k] x) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact G_step ih

lemma G_never {x : ℕ} (h : G x) (k : ℕ) : step^[k] x ≠ 1 := by
  have := (G_iter h k).1
  omega

def Min (t n : ℕ) : Prop := step^[t] n = 1 ∧ ∀ j, j < t → step^[j] n ≠ 1

lemma Min_step {t n : ℕ} (h : Min (t+1) n) : Min t (step n) := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := h.1
    rwa [Function.iterate_succ_apply] at this
  · have := h.2 (j+1) (by omega)
    rwa [Function.iterate_succ_apply] at this

lemma Min_of_step {t n : ℕ} (h : Min t (step n)) (hn : n ≠ 1) : Min (t+1) n := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [Function.iterate_succ_apply]; exact h.1
  · cases j with
    | zero => simpa using hn
    | succ j => rw [Function.iterate_succ_apply]; exact h.2 j (by omega)

lemma Min_ne_one {t n : ℕ} (h : Min (t+1) n) : n ≠ 1 := by
  simpa using h.2 0 (by omega)

lemma Min_zero {n : ℕ} (h : Min 0 n) : n = 1 := by simpa using h.1

lemma find_eq {p : ℕ → Prop} (inst : DecidablePred p) (h : ∃ k, p k) (t : ℕ) (h1 : p t)
    (h2 : ∀ j, j < t → ¬ p j) : @Nat.find p inst h = t := by
  apply le_antisymm (Nat.find_min' h h1)
  by_contra hc
  push_neg at hc
  exact h2 _ hc (Nat.find_spec h)

lemma iters_of_Min {t n : ℕ} (h : Min t n) : iters n = t := by
  have hex : ∃ k, step^[k] n = 1 := ⟨t, h.1⟩
  rw [iters, dif_pos hex]
  exact_mod_cast find_eq _ hex t h.1 h.2

lemma Min_of_iters {n : ℕ} (h : 0 ≤ iters n) : ∃ t : ℕ, iters n = t ∧ Min t n := by
  by_cases hex : ∃ k, step^[k] n = 1
  · have hm : Min (Nat.find hex) n := ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    exact ⟨Nat.find hex, iters_of_Min hm, hm⟩
  · exfalso
    rw [iters, dif_neg hex] at h
    omega

lemma key : ∀ t n, Min t n →
    (n = 1 ∧ t = 0) ∨ ∃ p, 3 ∣ t + p ∧ 3^p ≤ n*n ∧ (n+1)*(n+1) ≤ 3^(p+1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro n h
  rcases t with _ | t
  · left; exact ⟨Min_zero h, rfl⟩
  right
  have hn1 := Min_ne_one h
  have hm := Min_step h
  by_cases h3 : n % 3 = 0
  · rw [step_mul n h3] at hm
    obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n/3, by omega⟩
    rw [Nat.mul_div_cancel_left m (by norm_num)] at hm
    rcases ih t (by omega) m hm with ⟨rfl, rfl⟩ | ⟨p, hp, l, u⟩
    · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
    · refine ⟨p+2, by omega, ?_, ?_⟩
      · have e : 3^(p+2) = 9 * 3^p := by ring
        rw [e]; nlinarith
      · have e : 3^(p+2+1) = 9 * 3^(p+1) := by ring
        rw [e]; nlinarith
  · rw [step_not n h3] at hm
    obtain ⟨a1, a2⟩ := sqrt_spec n
    generalize hy : Nat.sqrt (3*n*n) = y at hm a1 a2
    have hn2 : 2 ≤ n := by omega
    have hn4 := Nat.mul_le_mul hn2 hn2
    have hy1 : y ≠ 1 := by
      rintro rfl
      nlinarith
    rcases t with _ | t
    · exact absurd (Min_zero hm) hy1
    have hy3 : y % 3 = 0 := by
      by_contra hc
      have hG : G n := ⟨hn2, h3, by rw [step_not n h3, hy]; exact hc⟩
      exact G_never hG _ h.1
    have hz := Min_step hm
    rw [step_mul y hy3] at hz
    obtain ⟨z, rfl⟩ : ∃ z, y = 3 * z := ⟨y/3, by omega⟩
    rw [Nat.mul_div_cancel_left z (by norm_num)] at hz
    rcases ih t (by omega) z hz with ⟨rfl, rfl⟩ | ⟨p, hp, l, u⟩
    · have hle : n ≤ 2 := by
        by_contra hc
        push_neg at hc
        have := Nat.mul_le_mul (show 3 ≤ n by omega) (show 3 ≤ n by omega)
        nlinarith
      obtain rfl : n = 2 := by omega
      exact ⟨1, by norm_num, by norm_num, by norm_num⟩
    · have hnz : n ≤ 2 * z := by
        by_contra hc
        push_neg at hc
        have := Nat.mul_le_mul (show 2 * z + 1 ≤ n by omega) (show 2 * z + 1 ≤ n by omega)
        nlinarith
      refine ⟨p+1, by omega, ?_, ?_⟩
      · have e : 3^(p+1) = 3 * 3^p := by ring
        rw [e]; nlinarith
      · have e : 3^(p+1+1) = 3 * 3^(p+1) := by ring
        rw [e]; nlinarith

lemma Min_three_mul {r t : ℕ} (hr : 1 ≤ r) (h : Min t r) : Min (t+1) (3*r) := by
  apply Min_of_step _ (by omega)
  rw [step_mul _ (by omega), Nat.mul_div_cancel_left _ (by norm_num)]
  exact h

lemma next_record {r : ℕ} (hr : IsRecord r) : ∃ m, IsRecord m ∧ r < m ∧ m ≤ 3 * r := by
  classical
  obtain ⟨h1, h0, hall⟩ := hr
  obtain ⟨t, ht, hmin⟩ := Min_of_iters h0
  have h3 : iters (3*r) = ((t+1 : ℕ) : ℤ) := iters_of_Min (Min_three_mul h1 hmin)
  have h3' : iters r < iters (3*r) := by rw [h3, ht]; push_cast; omega
  have hex : ∃ m, r < m ∧ iters r < iters m := ⟨3*r, by omega, h3'⟩
  have hs1 := (Nat.find_spec hex).1
  have hs2 := (Nat.find_spec hex).2
  refine ⟨Nat.find hex, ⟨by omega, by omega, ?_⟩, hs1, Nat.find_min' hex ⟨by omega, h3'⟩⟩
  intro q hq1 hq2
  by_cases hqr : q ≤ r
  · rcases Nat.lt_or_ge q r with h | h
    · have := hall q hq1 h
      omega
    · have hqe : q = r := by omega
      rw [hqe]; exact hs2
  · have hmn := Nat.find_min hex hq2
    push_neg at hmn
    have := hmn (by omega)
    omega

lemma rec_one : IsRecord 1 := by
  have hm : Min 0 1 := ⟨rfl, by intro j hj; omega⟩
  refine ⟨le_refl _, ?_, ?_⟩
  · rw [iters_of_Min hm]; norm_num
  · intro m h1 h2; omega

lemma rec_unbounded : ∀ a : ℕ, ∃ b, IsRecord b ∧ a < b := by
  intro a
  induction a with
  | zero => exact ⟨1, rec_one, by norm_num⟩
  | succ a ih =>
    obtain ⟨b, hb, hab⟩ := ih
    by_cases h : a + 1 < b
    · exact ⟨b, hb, h⟩
    · obtain ⟨m, hm, hlt, -⟩ := next_record hb
      exact ⟨m, hm, by omega⟩

lemma rec_infinite : (setOf IsRecord).Infinite :=
  Set.infinite_of_forall_exists_gt rec_unbounded

lemma gap {r r' : ℕ} (hr : IsRecord r) (hr' : IsRecord r') (hlt : r < r') :
    3 * r * r < r' * r' := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h0, hall⟩ := hr
  obtain ⟨t, ht, hmin⟩ := Min_of_iters h0
  obtain ⟨s, hs, hmin'⟩ := Min_of_iters hr'.2.1
  have hts : iters r < iters r' := hr'.2.2 r h1 hlt
  rw [ht, hs] at hts
  have hts' : t < s := by exact_mod_cast hts
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s-1, by omega⟩
  have hm := Min_step hmin'
  have hr1 := Nat.mul_le_mul h1 h1
  by_cases h3 : r' % 3 = 0
  · rw [step_mul _ h3] at hm
    obtain ⟨m, rfl⟩ : ∃ m, r' = 3 * m := ⟨r'/3, by omega⟩
    rw [Nat.mul_div_cancel_left m (by norm_num)] at hm
    have hmr : m < r := by
      by_contra h
      push_neg at h
      have := Nat.mul_le_mul h h
      nlinarith
    have hlt2 := hall m (by omega) hmr
    rw [iters_of_Min hm, ht] at hlt2
    have : s < t := by exact_mod_cast hlt2
    omega
  · rw [step_not _ h3] at hm
    obtain ⟨a1, a2⟩ := sqrt_spec r'
    generalize hy : Nat.sqrt (3*r'*r') = y at hm a1 a2
    have hr2 : 2 ≤ r' := by omega
    have hr4 := Nat.mul_le_mul hr2 hr2
    have hy1 : y ≠ 1 := by
      rintro rfl
      nlinarith
    rcases s with _ | s
    · exact hy1 (Min_zero hm)
    have hy3 : y % 3 = 0 := by
      by_contra hc'
      have hG : G r' := ⟨hr2, h3, by rw [step_not _ h3, hy]; exact hc'⟩
      exact G_never hG _ hmin'.1
    have hz := Min_step hm
    rw [step_mul y hy3] at hz
    obtain ⟨z, rfl⟩ : ∃ z, y = 3 * z := ⟨y/3, by omega⟩
    rw [Nat.mul_div_cancel_left z (by norm_num)] at hz
    have hz1 : 1 ≤ z := by
      by_contra h
      have hz0 : z = 0 := by omega
      subst hz0
      nlinarith
    have hzr' : z ≤ r := by
      by_contra h
      push_neg at h
      have := Nat.mul_le_mul (show r + 1 ≤ z by omega) (show r + 1 ≤ z by omega)
      nlinarith
    have hzne : z ≠ r := by
      rintro rfl
      have he : r' * r' = 3 * (z * z) := by nlinarith
      have hd : 3 ∣ r' * r' := ⟨z * z, he⟩
      have hd' : 3 ∣ r' := by
        rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with h | h <;> exact h
      omega
    have hzr : z < r := by omega
    have hlt2 := hall z hz1 hzr
    rw [iters_of_Min hz, ht] at hlt2
    have hst : s < t := by exact_mod_cast hlt2
    obtain rfl : t = s + 1 := by omega
    rcases key _ _ hmin with ⟨-, h⟩ | ⟨p, hp, l, u⟩
    · omega
    rcases key _ _ hmin' with ⟨-, h⟩ | ⟨p', hp', l', u'⟩
    · omega
    have hrr := Nat.mul_le_mul hlt.le hlt.le
    rcases Nat.lt_or_ge p' p with hpp | hpp
    · have : 3^(p'+1) ≤ 3^p := Nat.pow_le_pow_right (by norm_num) hpp
      nlinarith
    · have hpp2 : p + 2 ≤ p' := by omega
      have h9 : 3^(p+2) ≤ 3^p' := Nat.pow_le_pow_right (by norm_num) hpp2
      have e : 3^(p+2) = 3 * 3^(p+1) := by ring
      rw [e] at h9
      nlinarith

lemma final (r r' : ℕ) (h1 : 1 ≤ r) (hgap : 3*r*r < r'*r') (hle : r' ≤ 3*r) :
    Real.sqrt 3 < (r':ℝ)/(r:ℝ) ∧ (r':ℝ)/(r:ℝ) ≤ 3 := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast h1
  constructor
  · rw [lt_div_iff₀ hr0]
    have hg : (3:ℝ) * r * r < r' * r' := by exact_mod_cast hgap
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    by_contra hc
    push_neg at hc
    have hr'0 : (0:ℝ) ≤ r' := Nat.cast_nonneg _
    have h2 := mul_le_mul hc hc hr'0 (by positivity)
    have e : Real.sqrt 3 * (r:ℝ) * (Real.sqrt 3 * (r:ℝ)) = 3 * r * r := by
      rw [show Real.sqrt 3 * (r:ℝ) * (Real.sqrt 3 * (r:ℝ)) = Real.sqrt 3 ^ 2 * r * r by ring, hs]
    rw [e] at h2
    linarith
  · rw [div_le_iff₀ hr0]
    exact_mod_cast hle

end OMA.Aux306978

theorem OMA.solution : type_of% @OMA.S_oeis_a306978.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  have hinf := OMA.Aux306978.rec_infinite
  have e1 : OMA.S_oeis_a306978.a (k+2) = Nat.nth OMA.S_oeis_a306978.IsRecord (k+1) := by
    unfold OMA.S_oeis_a306978.a
    rw [show k + 2 - 1 = k + 1 by omega]
  have e2 : OMA.S_oeis_a306978.a (k+2-1) = Nat.nth OMA.S_oeis_a306978.IsRecord k := by
    unfold OMA.S_oeis_a306978.a
    rw [show k + 2 - 1 - 1 = k by omega]
  have hr : OMA.S_oeis_a306978.IsRecord (Nat.nth OMA.S_oeis_a306978.IsRecord k) :=
    Nat.nth_mem_of_infinite hinf k
  have hr' : OMA.S_oeis_a306978.IsRecord (Nat.nth OMA.S_oeis_a306978.IsRecord (k+1)) :=
    Nat.nth_mem_of_infinite hinf (k+1)
  have hlt : Nat.nth OMA.S_oeis_a306978.IsRecord k < Nat.nth OMA.S_oeis_a306978.IsRecord (k+1) :=
    Nat.nth_strictMono hinf (Nat.lt_succ_self k)
  have hgap := OMA.Aux306978.gap hr hr' hlt
  obtain ⟨m, hm, hrm, hm3⟩ := OMA.Aux306978.next_record hr
  have hle : Nat.nth OMA.S_oeis_a306978.IsRecord (k+1) ≤ 3 * Nat.nth OMA.S_oeis_a306978.IsRecord k := by
    by_contra hc
    push_neg at hc
    have hmlt : m < Nat.nth OMA.S_oeis_a306978.IsRecord (k+1) := by omega
    have := Nat.le_nth_of_lt_nth_succ hmlt hm
    omega
  rw [e1, e2]
  exact OMA.Aux306978.final _ _ hr.1 hgap hle
