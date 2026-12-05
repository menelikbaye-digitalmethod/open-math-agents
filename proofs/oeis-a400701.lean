import OMAStatements.S_oeis_a400701

namespace OMA.Proof_oeis_a400701

open OMA.S_oeis_a400701 Set

noncomputable def ω : ℂ := 1 / 2 + Complex.I * (Real.sqrt 3 / 2)

noncomputable def emb (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * ω

private lemma emb_sub (p q : ℤ × ℤ) : emb p - emb q = emb (p - q) := by
  simp only [emb, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

private lemma dist_emb_sq (p q : ℤ × ℤ) :
    dist (emb p) (emb q) ^ 2 =
      ((q.1 - p.1 : ℤ) : ℝ) ^ 2 + (q.1 - p.1 : ℤ) * (q.2 - p.2 : ℤ) +
        ((q.2 - p.2 : ℤ) : ℝ) ^ 2 := by
  rw [dist_comm, Complex.dist_eq, emb_sub, Complex.sq_norm]
  dsimp [emb, ω]
  rw [Complex.normSq_apply]
  have hre : (((q.1 - p.1 : ℤ) : ℂ) + ((q.2 - p.2 : ℤ) : ℂ) * (1 / 2 + Complex.I * (Real.sqrt 3 / 2))).re =
      ((q.1 - p.1 : ℤ) : ℝ) + ((q.2 - p.2 : ℤ) : ℝ) / 2 := by simp; ring
  have him : (((q.1 - p.1 : ℤ) : ℂ) + ((q.2 - p.2 : ℤ) : ℂ) * (1 / 2 + Complex.I * (Real.sqrt 3 / 2))).im =
      ((q.2 - p.2 : ℤ) : ℝ) * Real.sqrt 3 / 2 := by simp; ring
  rw [hre, him]
  have hsq : Real.sqrt 3 ^ 2 = 3 := by norm_num
  linear_combination ((q.2 - p.2 : ℤ) : ℝ) ^ 2 / 4 * hsq

private lemma emb_inj : Function.Injective emb := by
  intro p q hpq
  have h0 : dist (emb p) (emb q) ^ 2 = 0 := by rw [hpq, dist_self]; norm_num
  rw [dist_emb_sq] at h0
  have h0z : (q.1 - p.1) ^ 2 + (q.1 - p.1) * (q.2 - p.2) + (q.2 - p.2) ^ 2 = 0 := by
    exact_mod_cast h0
  have hz : (2 * (q.1 - p.1) + (q.2 - p.2)) ^ 2 + 3 * (q.2 - p.2) ^ 2 = 0 := by linarith
  have hq2sq : (q.2 - p.2) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * (q.1 - p.1) + (q.2 - p.2))]
  have hq2 : q.2 - p.2 = 0 := sq_eq_zero_iff.mp hq2sq
  have hq1sq : (q.1 - p.1) ^ 2 = 0 := by rw [hq2] at h0z; linarith
  have hq1 : q.1 - p.1 = 0 := sq_eq_zero_iff.mp hq1sq
  ext <;> omega

private lemma adj_iff_quad (p q : ℤ × ℤ) :
    Adj p q ↔ (q.1 - p.1) ^ 2 + (q.1 - p.1) * (q.2 - p.2) + (q.2 - p.2) ^ 2 = 1 := by
  dsimp [Adj]
  constructor
  · intro h
    rcases h with h | h | h | h | h | h <;>
      have h1 : q.1 - p.1 = (q - p).1 := rfl <;>
      have h2 : q.2 - p.2 = (q - p).2 := rfl <;>
      rw [h] at h1 h2 <;> simp at h1 h2 <;> rw [h1, h2] <;> decide
  · intro h
    have h4 : (2 * (q.1 - p.1) + (q.2 - p.2)) ^ 2 + 3 * (q.2 - p.2) ^ 2 = 4 := by linarith
    set a := q.1 - p.1
    set b := q.2 - p.2
    have hqp : q - p = (a, b) := rfl
    rw [hqp]
    have hb1 : -1 ≤ b := by by_contra hbad; nlinarith [sq_nonneg (2 * a + b)]
    have hb2 : b ≤ 1 := by by_contra hbad; nlinarith [sq_nonneg (2 * a + b)]
    have ha1 : -2 ≤ a := by by_contra hbad; nlinarith [sq_nonneg b]
    have ha2 : a ≤ 2 := by by_contra hbad; nlinarith [sq_nonneg b]
    interval_cases b <;> interval_cases a <;> simp_all

private lemma dist_emb_eq_one_iff (p q : ℤ × ℤ) : dist (emb p) (emb q) = 1 ↔ Adj p q := by
  rw [adj_iff_quad]
  constructor
  · intro h
    have hsq : dist (emb p) (emb q) ^ 2 = 1 := by rw [h]; norm_num
    rw [dist_emb_sq] at hsq
    exact_mod_cast hsq
  · intro h
    have hsq : dist (emb p) (emb q) ^ 2 = 1 := by
      rw [dist_emb_sq]
      exact_mod_cast h
    nlinarith [dist_nonneg (x := emb p) (y := emb q)]

private lemma unit_circle_inter_mem_range {p₁ p₂ : ℤ × ℤ} (hne : p₁ ≠ p₂) {z : ℂ}
    (h1 : dist z (emb p₁) = 1) (h2 : dist z (emb p₂) = 1) :
    ∃ q : ℤ × ℤ, z = emb q ∧ Adj q p₁ ∧ Adj q p₂ := by
  let w : ℂ := z - emb p₁
  let x : ℝ := w.re
  let y : ℝ := w.im
  let a : ℤ := p₂.1 - p₁.1
  let b : ℤ := p₂.2 - p₁.2
  let u : ℝ := (a : ℝ) + (b : ℝ) / 2
  let v : ℝ := (b : ℝ) * Real.sqrt 3 / 2
  let N : ℤ := a ^ 2 + a * b + b ^ 2
  have hw1 : x ^ 2 + y ^ 2 = 1 := by
    have := congrArg (· ^ 2) h1
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply] at this
    change x * x + y * y = 1 ^ 2 at this
    linarith
  have hd_re : (emb p₂ - emb p₁).re = u := by
    rw [emb_sub]
    dsimp [emb, ω, u, a, b]
    simp
    ring
  have hd_im : (emb p₂ - emb p₁).im = v := by
    rw [emb_sub]
    dsimp [emb, ω, v, a, b]
    simp
    ring
  have hw2 : (x - u) ^ 2 + (y - v) ^ 2 = 1 := by
    have := congrArg (· ^ 2) h2
    have hsub : z - emb p₂ = w - (emb p₂ - emb p₁) := by ring
    rw [Complex.dist_eq, hsub, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, hd_re, hd_im] at this
    change (x - u) * (x - u) + (y - v) * (y - v) = 1 ^ 2 at this
    linarith
  have huv : u ^ 2 + v ^ 2 = (N : ℝ) := by
    dsimp [u, v, N]
    have hsq : Real.sqrt 3 ^ 2 = 3 := by norm_num
    push_cast
    linear_combination (b : ℝ) ^ 2 / 4 * hsq
  have hN_pos : 1 ≤ N := by
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      apply hne
      ext <;> omega
    have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 * N := by dsimp [N]; ring
    have hsq_pos : ∀ k : ℤ, k ≠ 0 → 1 ≤ k ^ 2 := by
      intro k hk
      rcases lt_trichotomy k 0 with h | h | h
      · nlinarith
      · exact False.elim (hk h)
      · nlinarith
    rcases hab with ha0 | hb0
    · have ha2 : 1 ≤ a ^ 2 := hsq_pos a ha0
      by_cases hb : b = 0
      · have h2ab : (2 * a + b) ^ 2 = 4 * a ^ 2 := by rw [hb]; ring
        have hb2 : b ^ 2 = 0 := by rw [hb]; ring
        omega
      · have hb2 : 1 ≤ b ^ 2 := hsq_pos b hb
        have : 0 < (2 * a + b) ^ 2 + 3 * b ^ 2 := by nlinarith [sq_nonneg (2 * a + b)]
        omega
    · have hb2 : 1 ≤ b ^ 2 := hsq_pos b hb0
      have : 0 < (2 * a + b) ^ 2 + 3 * b ^ 2 := by nlinarith [sq_nonneg (2 * a + b)]
      omega
  have huxvy : 2 * (u * x + v * y) = (N : ℝ) := by linarith
  have hcross_sq : (2 * (u * y - v * x)) ^ 2 = 4 * (N : ℝ) - (N : ℝ) ^ 2 := by
    have hid : (2 * (u * x + v * y)) ^ 2 + (2 * (u * y - v * x)) ^ 2 =
        4 * (u ^ 2 + v ^ 2) * (x ^ 2 + y ^ 2) := by ring
    rw [huxvy, huv, hw1] at hid
    linarith
  have hN_le : N ≤ 4 := by
    have hnn : (0 : ℝ) ≤ 4 * (N : ℝ) - (N : ℝ) ^ 2 := by
      rw [← hcross_sq]
      exact sq_nonneg _
    have hni : N ^ 2 ≤ 4 * N := by exact_mod_cast (by linarith : (N : ℝ) ^ 2 ≤ 4 * N)
    nlinarith
  have huxvy' : u * x + v * y = (N : ℝ) / 2 := by linarith
  have hmem : ∃ q₀ : ℤ × ℤ, w = emb q₀ := by
    have hN14 : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 := by omega
    rcases hN14 with hN | hN | hN | hN
    · have hc : (2 * (u * y - v * x)) ^ 2 = Real.sqrt 3 ^ 2 := by
        rw [hcross_sq, hN]
        norm_num
      have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hc
      rcases hpm with hp | hm
      · have hcp : u * y - v * x = Real.sqrt 3 / 2 := by linarith
        refine ⟨(-b, a + b), Complex.ext ?_ ?_⟩
        · dsimp [emb, ω]
          have h1' : (N : ℝ) * x = u * (u * x + v * y) - v * (u * y - v * x) := by rw [← huv]; ring
          rw [huxvy', hcp, hN] at h1'
          have hvv : Real.sqrt 3 * v = 3 * (b : ℝ) / 2 := by
            dsimp [v]; rw [mul_div_assoc', mul_comm (b : ℝ), ← mul_assoc]; norm_num
          simp
          dsimp [u] at h1'
          linarith
        · dsimp [emb, ω]
          have h2' : (N : ℝ) * y = v * (u * x + v * y) + u * (u * y - v * x) := by rw [← huv]; ring
          rw [huxvy', hcp, hN] at h2'
          simp
          dsimp [u, v] at h2'
          linarith
      · have hcm : u * y - v * x = -Real.sqrt 3 / 2 := by linarith
        refine ⟨(a + b, -a), Complex.ext ?_ ?_⟩
        · dsimp [emb, ω]
          have h1' : (N : ℝ) * x = u * (u * x + v * y) - v * (u * y - v * x) := by rw [← huv]; ring
          rw [huxvy', hcm, hN] at h1'
          have hvv : Real.sqrt 3 * v = 3 * (b : ℝ) / 2 := by
            dsimp [v]; rw [mul_div_assoc', mul_comm (b : ℝ), ← mul_assoc]; norm_num
          simp
          dsimp [u] at h1'
          linarith
        · dsimp [emb, ω]
          have h2' : (N : ℝ) * y = v * (u * x + v * y) + u * (u * y - v * x) := by rw [← huv]; ring
          rw [huxvy', hcm, hN] at h2'
          simp
          dsimp [u, v] at h2'
          linarith
    · exfalso
      have h8 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 8 := by dsimp [N] at hN; linarith
      have hb1 : -1 ≤ b := by by_contra hbad; nlinarith [sq_nonneg (2 * a + b)]
      have hb2 : b ≤ 1 := by by_contra hbad; nlinarith [sq_nonneg (2 * a + b)]
      have ha1 : -2 ≤ a := by by_contra hbad; nlinarith [sq_nonneg b]
      have ha2 : a ≤ 2 := by by_contra hbad; nlinarith [sq_nonneg b]
      interval_cases b <;> interval_cases a <;> omega
    · have h3dvd : 3 ∣ a - b := by
        have hsq : (a - b) ^ 2 + 3 * a * b = 3 := by dsimp [N] at hN; linarith
        have hm3 : ((a - b) * (a - b)) % 3 = 0 := by
          have : (a - b) * (a - b) = 3 * (1 - a * b) := by linarith
          omega
        have hpow : ((a - b) % 3) * ((a - b) % 3) % 3 = 0 := by
          rw [← Int.mul_emod]
          exact hm3
        have hlt3 : (a - b) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
        have hnn3 : 0 ≤ (a - b) % 3 := Int.emod_nonneg _ (by decide)
        interval_cases hm : (a - b) % 3
        · exact Int.dvd_of_emod_eq_zero hm
        · omega
        · omega
      have hc : (2 * (u * y - v * x)) ^ 2 = Real.sqrt 3 ^ 2 := by
        rw [hcross_sq, hN]
        norm_num
      have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hc
      rcases hpm with hp | hm
      · have hcp : u * y - v * x = Real.sqrt 3 / 2 := by linarith
        let i0 := (a - b) / 3
        let j0 := (a + 2 * b) / 3
        have hi0 : 3 * i0 = a - b := Int.mul_ediv_cancel' h3dvd
        have hj0 : 3 * j0 = a + 2 * b := Int.mul_ediv_cancel' (by
          have : a + 2 * b = (a - b) + 3 * b := by ring
          rw [this]
          exact dvd_add h3dvd (dvd_mul_right 3 b))
        refine ⟨(i0, j0), Complex.ext ?_ ?_⟩
        · dsimp [emb, ω]
          have h1' : (N : ℝ) * x = u * (u * x + v * y) - v * (u * y - v * x) := by rw [← huv]; ring
          rw [huxvy', hcp, hN] at h1'
          have hvv : Real.sqrt 3 * v = 3 * (b : ℝ) / 2 := by
            dsimp [v]; rw [mul_div_assoc', mul_comm (b : ℝ), ← mul_assoc]; norm_num
          have hi0r : 3 * (i0 : ℝ) = a - b := by exact_mod_cast hi0
          have hj0r : 3 * (j0 : ℝ) = a + 2 * b := by exact_mod_cast hj0
          simp
          dsimp [u] at h1'
          linarith
        · dsimp [emb, ω]
          have h2' : (N : ℝ) * y = v * (u * x + v * y) + u * (u * y - v * x) := by rw [← huv]; ring
          rw [huxvy', hcp, hN] at h2'
          have hj0r : 3 * (j0 : ℝ) = a + 2 * b := by exact_mod_cast hj0
          simp
          dsimp [u, v] at h2'
          linear_combination (h2' - (Real.sqrt 3 / 2) * hj0r) / 3
      · have hcm : u * y - v * x = -Real.sqrt 3 / 2 := by linarith
        let i0 := (2 * a + b) / 3
        let j0 := (b - a) / 3
        have hi0 : 3 * i0 = 2 * a + b := Int.mul_ediv_cancel' (by
          have : 2 * a + b = 3 * a - (a - b) := by ring
          rw [this]
          exact dvd_sub (dvd_mul_right 3 a) h3dvd)
        have hj0 : 3 * j0 = b - a := Int.mul_ediv_cancel' (by
          have : b - a = -(a - b) := by ring
          rw [this]
          exact dvd_neg.mpr h3dvd)
        refine ⟨(i0, j0), Complex.ext ?_ ?_⟩
        · dsimp [emb, ω]
          have h1' : (N : ℝ) * x = u * (u * x + v * y) - v * (u * y - v * x) := by rw [← huv]; ring
          rw [huxvy', hcm, hN] at h1'
          have hvv : Real.sqrt 3 * v = 3 * (b : ℝ) / 2 := by
            dsimp [v]; rw [mul_div_assoc', mul_comm (b : ℝ), ← mul_assoc]; norm_num
          have hi0r : 3 * (i0 : ℝ) = 2 * a + b := by exact_mod_cast hi0
          have hj0r : 3 * (j0 : ℝ) = b - a := by exact_mod_cast hj0
          simp
          dsimp [u] at h1'
          linarith
        · dsimp [emb, ω]
          have h2' : (N : ℝ) * y = v * (u * x + v * y) + u * (u * y - v * x) := by rw [← huv]; ring
          rw [huxvy', hcm, hN] at h2'
          have hj0r : 3 * (j0 : ℝ) = b - a := by exact_mod_cast hj0
          simp
          dsimp [u, v] at h2'
          linear_combination (h2' - (Real.sqrt 3 / 2) * hj0r) / 3
    · have hcross0 : u * y - v * x = 0 := by
        have h0 : (2 * (u * y - v * x)) ^ 2 = 0 := by rw [hcross_sq, hN]; norm_num
        nlinarith
      have h16 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 16 := by dsimp [N] at hN; linarith
      have hsq_b : 3 * b ^ 2 ≤ 16 := by nlinarith [sq_nonneg (2 * a + b)]
      have hb1 : -2 ≤ b := by by_contra hbad; nlinarith
      have hb2 : b ≤ 2 := by by_contra hbad; nlinarith
      have ha1 : -3 ≤ a := by
        have h2a_b : (2 * a + b) ^ 2 ≤ 16 := by nlinarith [sq_nonneg b]
        have h1 : -4 ≤ 2 * a + b := by by_contra hbad; nlinarith
        omega
      have ha2 : a ≤ 3 := by
        have h2a_b : (2 * a + b) ^ 2 ≤ 16 := by nlinarith [sq_nonneg b]
        have h2 : 2 * a + b ≤ 4 := by by_contra hbad; nlinarith
        omega
      have heven : 2 ∣ a ∧ 2 ∣ b := by
        interval_cases b <;> interval_cases a <;> omega
      let i0 := a / 2
      let j0 := b / 2
      have hi0 : 2 * i0 = a := Int.mul_ediv_cancel' heven.1
      have hj0 : 2 * j0 = b := Int.mul_ediv_cancel' heven.2
      refine ⟨(i0, j0), Complex.ext ?_ ?_⟩
      · dsimp [emb, ω]
        have h1' : (N : ℝ) * x = u * (u * x + v * y) - v * (u * y - v * x) := by rw [← huv]; ring
        rw [huxvy', hcross0, hN] at h1'
        have hi0r : 2 * (i0 : ℝ) = a := by exact_mod_cast hi0
        have hj0r : 2 * (j0 : ℝ) = b := by exact_mod_cast hj0
        simp
        dsimp [u] at h1'
        linarith
      · dsimp [emb, ω]
        have h2' : (N : ℝ) * y = v * (u * x + v * y) + u * (u * y - v * x) := by rw [← huv]; ring
        rw [huxvy', hcross0, hN] at h2'
        have hj0r : 2 * (j0 : ℝ) = b := by exact_mod_cast hj0
        simp
        dsimp [v] at h2'
        linear_combination (h2' - Real.sqrt 3 * hj0r) / 4
  obtain ⟨q₀, hq₀⟩ := hmem
  refine ⟨p₁ + q₀, ?_, ?_, ?_⟩
  · have hz' : z = emb p₁ + w := by ring
    rw [hz', hq₀]
    dsimp [emb]
    push_cast
    ring
  · rw [← dist_emb_eq_one_iff]
    have hq' : emb (p₁ + q₀) = z := by
      have hz' : z = emb p₁ + w := by ring
      rw [hz', hq₀]
      dsimp [emb]
      push_cast
      ring
    rwa [hq']
  · rw [← dist_emb_eq_one_iff]
    have hq' : emb (p₁ + q₀) = z := by
      have hz' : z = emb p₁ + w := by ring
      rw [hz', hq₀]
      dsimp [emb]
      push_cast
      ring
    rwa [hq']

def VZ : ℕ → Set (ℤ × ℤ)
  | 0 => {(0, 0), (1, 0)}
  | k + 1 => VZ k ∪ {p | ∃ q₁ ∈ VZ k, ∃ q₂ ∈ VZ k, q₁ ≠ q₂ ∧ Adj p q₁ ∧ Adj p q₂}

private lemma V_eq_emb_VZ (n : ℕ) : V n = emb '' VZ n := by
  induction n with
  | zero =>
    ext z
    simp only [V, VZ, mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨(0, 0), Or.inl rfl, by simp [emb]⟩
      · exact ⟨(1, 0), Or.inr rfl, by simp [emb]⟩
    · rintro ⟨p, rfl | rfl, rfl⟩
      · left; simp [emb]
      · right; simp [emb]
  | succ k ih =>
    ext z
    simp only [V, VZ, mem_union, mem_ofPred_eq, mem_image]
    constructor
    · rintro (hz | ⟨c₁, hc₁, c₂, hc₂, hne, hd1, hd2⟩)
      · rw [ih] at hz
        obtain ⟨p, hp, rfl⟩ := hz
        exact ⟨p, Or.inl hp, rfl⟩
      · rw [ih] at hc₁ hc₂
        obtain ⟨p₁, hp₁, rfl⟩ := hc₁
        obtain ⟨p₂, hp₂, rfl⟩ := hc₂
        have hpne : p₁ ≠ p₂ := fun heq => hne (congrArg emb heq)
        obtain ⟨q, rfl, ha1, ha2⟩ := unit_circle_inter_mem_range hpne hd1 hd2
        exact ⟨q, Or.inr ⟨p₁, hp₁, p₂, hp₂, hpne, ha1, ha2⟩, rfl⟩
    · rintro ⟨p, hp | ⟨q₁, hq₁, q₂, hq₂, hne, ha1, ha2⟩, rfl⟩
      · left
        rw [ih]
        exact ⟨p, hp, rfl⟩
      · right
        refine ⟨emb q₁, ?_, emb q₂, ?_, fun h => hne (emb_inj h), ?_, ?_⟩
        · rw [ih]; exact ⟨q₁, hq₁, rfl⟩
        · rw [ih]; exact ⟨q₂, hq₂, rfl⟩
        · exact (dist_emb_eq_one_iff p q₁).mpr ha1
        · exact (dist_emb_eq_one_iff p q₂).mpr ha2

def A (n : ℕ) : ℤ := (2 * (n : ℤ) + 2) / 3
def J (n : ℕ) : ℤ := (2 * (n : ℤ) + 1) / 3

def Poly12 (s1 s2 : ℤ) (n : ℕ) (p : ℤ × ℤ) : Prop :=
  1 - A n ≤ p.1 ∧ p.1 ≤ A n + s1 ∧
  -(J n + s2) ≤ p.2 ∧ p.2 ≤ J n + s2 ∧
  1 - A n ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ A n + s1 ∧
  1 - (n : ℤ) ≤ 2 * p.1 + p.2 ∧ 2 * p.1 + p.2 ≤ (n : ℤ) + 1 + 2 * s1 ∧
  -(n : ℤ) ≤ p.1 + 2 * p.2 ∧ p.1 + 2 * p.2 ≤ (n : ℤ) + 1 + s1 ∧
  -(n : ℤ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ (n : ℤ) + 1 + s1

instance (s1 s2 : ℤ) (n : ℕ) : DecidablePred (Poly12 s1 s2 n) := fun _ => by
  dsimp [Poly12]
  infer_instance

private lemma AJ_cases (n : ℕ) :
    let q : ℤ := (n : ℤ) / 3
    ((n : ℤ) = 3 * q ∧ A n = 2 * q ∧ J n = 2 * q ∧ A (n + 1) = 2 * q + 1 ∧ J (n + 1) = 2 * q + 1) ∨
    ((n : ℤ) = 3 * q + 1 ∧ A n = 2 * q + 1 ∧ J n = 2 * q + 1 ∧ A (n + 1) = 2 * q + 2 ∧ J (n + 1) = 2 * q + 1) ∨
    ((n : ℤ) = 3 * q + 2 ∧ A n = 2 * q + 2 ∧ J n = 2 * q + 1 ∧ A (n + 1) = 2 * q + 2 ∧ J (n + 1) = 2 * q + 2) := by
  dsimp only
  have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hdiv : (n : ℤ) = 3 * ((n : ℤ) / 3) + (n % 3 : ℕ) := by omega
  dsimp [A, J]
  interval_cases hr : n % 3
  · left; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · right; left; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · right; right; refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma adj_iff_coords (p q : ℤ × ℤ) :
    Adj p q ↔
      (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1) ∨
      (q.1 = p.1 + 1 ∧ q.2 = p.2 - 1) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2 + 1) := by
  dsimp [Adj]
  simp only [mem_insert_iff, mem_singleton_iff, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  omega

private lemma poly12_step_sound (s1 s2 : ℤ) (hs : (s1 = 0 ∧ s2 = 0) ∨ (s1 = 3 ∧ s2 = 1))
    {n : ℕ} (_hn : 2 ≤ n) {p q₁ q₂ : ℤ × ℤ} (hq₁ : Poly12 s1 s2 n q₁) (hq₂ : Poly12 s1 s2 n q₂)
    (hne : q₁ ≠ q₂) (ha1 : Adj p q₁) (ha2 : Adj p q₂) : Poly12 s1 s2 (n + 1) p := by
  rw [adj_iff_coords] at ha1 ha2
  dsimp [Poly12] at hq₁ hq₂
  have hb1 : p.1 - 1 ≤ q₁.1 ∧ q₁.1 ≤ p.1 + 1 ∧ p.2 - 1 ≤ q₁.2 ∧ q₁.2 ≤ p.2 + 1 ∧
      p.1 + p.2 - 1 ≤ q₁.1 + q₁.2 ∧ q₁.1 + q₁.2 ≤ p.1 + p.2 + 1 := by
    rcases ha1 with h | h | h | h | h | h <;> omega
  have hb2 : p.1 - 1 ≤ q₂.1 ∧ q₂.1 ≤ p.1 + 1 ∧ p.2 - 1 ≤ q₂.2 ∧ q₂.2 ≤ p.2 + 1 ∧
      p.1 + p.2 - 1 ≤ q₂.1 + q₂.2 ∧ q₂.1 + q₂.2 ≤ p.1 + p.2 + 1 := by
    rcases ha2 with h | h | h | h | h | h <;> omega
  have hAJ := AJ_cases n
  have hg1 : 1 - A (n + 1) ≤ p.1 := by
    by_contra hbad
    have hq1_eq : q₁.1 = p.1 + 1 := by
      rcases hAJ with ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ <;> omega
    have hq2_eq : q₂.1 = p.1 + 1 := by
      rcases hAJ with ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ <;> omega
    have hy : (q₁.2 = p.2 ∧ q₂.2 = p.2 - 1) ∨ (q₁.2 = p.2 - 1 ∧ q₂.2 = p.2) := by
      rcases ha1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
        rcases ha2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
        (try omega) <;>
        exact absurd (Prod.ext (by omega) (by omega)) hne
    rcases hAJ with ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ <;>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with hy | hy <;> omega
  have hg2 : p.1 ≤ A (n + 1) + s1 := by
    by_contra hbad
    have hq1_eq : q₁.1 = p.1 - 1 := by
      rcases hAJ with ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ <;> omega
    have hq2_eq : q₂.1 = p.1 - 1 := by
      rcases hAJ with ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ <;> omega
    have hy : (q₁.2 = p.2 ∧ q₂.2 = p.2 + 1) ∨ (q₁.2 = p.2 + 1 ∧ q₂.2 = p.2) := by
      rcases ha1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
        rcases ha2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
        (try omega) <;>
        exact absurd (Prod.ext (by omega) (by omega)) hne
    rcases hAJ with ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ <;>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with hy | hy <;> omega
  have hg3 : -(J (n + 1) + s2) ≤ p.2 := by
    by_contra hbad
    have hq1_eq : q₁.2 = p.2 + 1 := by
      rcases hAJ with ⟨_, _, hJ0, _, hJ1⟩ | ⟨_, _, hJ0, _, hJ1⟩ | ⟨_, _, hJ0, _, hJ1⟩ <;> omega
    have hq2_eq : q₂.2 = p.2 + 1 := by
      rcases hAJ with ⟨_, _, hJ0, _, hJ1⟩ | ⟨_, _, hJ0, _, hJ1⟩ | ⟨_, _, hJ0, _, hJ1⟩ <;> omega
    have hx : (q₁.1 = p.1 ∧ q₂.1 = p.1 - 1) ∨ (q₁.1 = p.1 - 1 ∧ q₂.1 = p.1) := by
      rcases ha1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
        rcases ha2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
        (try omega) <;>
        exact absurd (Prod.ext (by omega) (by omega)) hne
    rcases hAJ with ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ <;>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with hx | hx <;> omega
  have hg4 : p.2 ≤ J (n + 1) + s2 := by
    by_contra hbad
    have hq1_eq : q₁.2 = p.2 - 1 := by
      rcases hAJ with ⟨_, _, hJ0, _, hJ1⟩ | ⟨_, _, hJ0, _, hJ1⟩ | ⟨_, _, hJ0, _, hJ1⟩ <;> omega
    have hq2_eq : q₂.2 = p.2 - 1 := by
      rcases hAJ with ⟨_, _, hJ0, _, hJ1⟩ | ⟨_, _, hJ0, _, hJ1⟩ | ⟨_, _, hJ0, _, hJ1⟩ <;> omega
    have hx : (q₁.1 = p.1 ∧ q₂.1 = p.1 + 1) ∨ (q₁.1 = p.1 + 1 ∧ q₂.1 = p.1) := by
      rcases ha1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
        rcases ha2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
        (try omega) <;>
        exact absurd (Prod.ext (by omega) (by omega)) hne
    rcases hAJ with ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ <;>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with hx | hx <;> omega
  have hg5 : 1 - A (n + 1) ≤ p.1 + p.2 := by
    by_contra hbad
    have hq1_eq : q₁.1 + q₁.2 = p.1 + p.2 + 1 := by
      rcases hAJ with ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ <;> omega
    have hq2_eq : q₂.1 + q₂.2 = p.1 + p.2 + 1 := by
      rcases hAJ with ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ <;> omega
    have hxy : (q₁.1 = p.1 + 1 ∧ q₁.2 = p.2 ∧ q₂.1 = p.1 ∧ q₂.2 = p.2 + 1) ∨
        (q₁.1 = p.1 ∧ q₁.2 = p.2 + 1 ∧ q₂.1 = p.1 + 1 ∧ q₂.2 = p.2) := by
      rcases ha1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
        rcases ha2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
        (try omega) <;>
        exact absurd (Prod.ext (by omega) (by omega)) hne
    rcases hAJ with ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ <;>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> omega
  have hg6 : p.1 + p.2 ≤ A (n + 1) + s1 := by
    by_contra hbad
    have hq1_eq : q₁.1 + q₁.2 = p.1 + p.2 - 1 := by
      rcases hAJ with ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ <;> omega
    have hq2_eq : q₂.1 + q₂.2 = p.1 + p.2 - 1 := by
      rcases hAJ with ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ | ⟨_, hA0, _, hA1, _⟩ <;> omega
    have hxy : (q₁.1 = p.1 - 1 ∧ q₁.2 = p.2 ∧ q₂.1 = p.1 ∧ q₂.2 = p.2 - 1) ∨
        (q₁.1 = p.1 ∧ q₁.2 = p.2 - 1 ∧ q₂.1 = p.1 - 1 ∧ q₂.2 = p.2) := by
      rcases ha1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
        rcases ha2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
        (try omega) <;>
        exact absurd (Prod.ext (by omega) (by omega)) hne
    rcases hAJ with ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ | ⟨_, hA0, hJ0, hA1, hJ1⟩ <;>
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> omega
  have hg7 : 1 - ((n + 1 : ℕ) : ℤ) ≤ 2 * p.1 + p.2 := by
    by_contra hbad
    have h1 : q₁.1 = p.1 + 1 ∧ q₁.2 = p.2 := by
      rcases ha1 with h | h | h | h | h | h <;> omega
    have h2 : q₂.1 = p.1 + 1 ∧ q₂.2 = p.2 := by
      rcases ha2 with h | h | h | h | h | h <;> omega
    exact hne (Prod.ext (by omega) (by omega))
  have hg8 : 2 * p.1 + p.2 ≤ ((n + 1 : ℕ) : ℤ) + 1 + 2 * s1 := by
    by_contra hbad
    have h1 : q₁.1 = p.1 - 1 ∧ q₁.2 = p.2 := by
      rcases ha1 with h | h | h | h | h | h <;> omega
    have h2 : q₂.1 = p.1 - 1 ∧ q₂.2 = p.2 := by
      rcases ha2 with h | h | h | h | h | h <;> omega
    exact hne (Prod.ext (by omega) (by omega))
  have hg9 : -((n + 1 : ℕ) : ℤ) ≤ p.1 + 2 * p.2 := by
    by_contra hbad
    have h1 : q₁.1 = p.1 ∧ q₁.2 = p.2 + 1 := by
      rcases ha1 with h | h | h | h | h | h <;> omega
    have h2 : q₂.1 = p.1 ∧ q₂.2 = p.2 + 1 := by
      rcases ha2 with h | h | h | h | h | h <;> omega
    exact hne (Prod.ext (by omega) (by omega))
  have hg10 : p.1 + 2 * p.2 ≤ ((n + 1 : ℕ) : ℤ) + 1 + s1 := by
    by_contra hbad
    have h1 : q₁.1 = p.1 ∧ q₁.2 = p.2 - 1 := by
      rcases ha1 with h | h | h | h | h | h <;> omega
    have h2 : q₂.1 = p.1 ∧ q₂.2 = p.2 - 1 := by
      rcases ha2 with h | h | h | h | h | h <;> omega
    exact hne (Prod.ext (by omega) (by omega))
  have hg11 : -((n + 1 : ℕ) : ℤ) ≤ p.1 - p.2 := by
    by_contra hbad
    have h1 : q₁.1 = p.1 + 1 ∧ q₁.2 = p.2 - 1 := by
      rcases ha1 with h | h | h | h | h | h <;> omega
    have h2 : q₂.1 = p.1 + 1 ∧ q₂.2 = p.2 - 1 := by
      rcases ha2 with h | h | h | h | h | h <;> omega
    exact hne (Prod.ext (by omega) (by omega))
  have hg12 : p.1 - p.2 ≤ ((n + 1 : ℕ) : ℤ) + 1 + s1 := by
    by_contra hbad
    have h1 : q₁.1 = p.1 - 1 ∧ q₁.2 = p.2 + 1 := by
      rcases ha1 with h | h | h | h | h | h <;> omega
    have h2 : q₂.1 = p.1 - 1 ∧ q₂.2 = p.2 + 1 := by
      rcases ha2 with h | h | h | h | h | h <;> omega
    exact hne (Prod.ext (by omega) (by omega))
  exact ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11, hg12⟩

private def dir6 (m : Fin 6) : ℤ × ℤ :=
  match m with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | 5 => (1, -1)

private lemma dir6_adj (p : ℤ × ℤ) (m : Fin 6) : Adj p (p + dir6 m) := by
  fin_cases m <;> simp [Adj, dir6]

private lemma dir6_ne (p : ℤ × ℤ) (m : Fin 6) : p + dir6 m ≠ p + dir6 (m + 1) := by
  intro h
  have h1 : dir6 m = dir6 (m + 1) := by
    have := congrArg (· - p) h
    simpa using this
  revert h1
  fin_cases m <;> decide

private lemma poly12_complete_c7_c12 (s1 s2 : ℤ) (hs : (s1 = 0 ∧ s2 = 0) ∨ (s1 = 3 ∧ s2 = 1))
    (n : ℕ) (hn : 2 ≤ (n : ℤ)) {p : ℤ × ℤ} (a0 j0 a1 j1 : ℤ)
    (hA0 : A n = a0) (hJ0 : J n = j0) (hA1 : A (n + 1) = a1) (hJ1 : J (n + 1) = j1)
    (ha_step : a1 = a0 ∨ a1 = a0 + 1) (hj_step : j1 = j0 ∨ j1 = j0 + 1)
    (ha0_le : 3 * a0 ≤ 2 * (n : ℤ) + 2 ∧ 2 * (n : ℤ) + 2 ≤ 3 * a0 + 2)
    (hj0_le : 3 * j0 ≤ 2 * (n : ℤ) + 1 ∧ 2 * (n : ℤ) + 1 ≤ 3 * j0 + 2)
    (hp : Poly12 s1 s2 (n + 1) p) (hcur : ¬ Poly12 s1 s2 n p)
    (hc1 : 1 - a0 ≤ p.1) (hc2 : p.1 ≤ a0 + s1) (hc3 : -(j0 + s2) ≤ p.2) (hc4 : p.2 ≤ j0 + s2)
    (hc5 : 1 - a0 ≤ p.1 + p.2) (hc6 : p.1 + p.2 ≤ a0 + s1) :
    ∃ m : Fin 6, Poly12 s1 s2 n (p + dir6 m) ∧ Poly12 s1 s2 n (p + dir6 (m + 1)) := by
  dsimp [Poly12] at hp hcur
  rw [hA1, hJ1] at hp
  rw [hA0, hJ0] at hcur
  by_cases c7 : 1 - (n : ℤ) ≤ 2 * p.1 + p.2
  · by_cases c8 : 2 * p.1 + p.2 ≤ (n : ℤ) + 1 + 2 * s1
    · by_cases c9 : -(n : ℤ) ≤ p.1 + 2 * p.2
      · by_cases c10 : p.1 + 2 * p.2 ≤ (n : ℤ) + 1 + s1
        · by_cases c11 : -(n : ℤ) ≤ p.1 - p.2
          · have c12 : ¬ (p.1 - p.2 ≤ (n : ℤ) + 1 + s1) :=
              fun h12 => hcur ⟨hc1, hc2, hc3, hc4, hc5, hc6, c7, c8, c9, c10, c11, h12⟩
            by_cases hsum : p.1 + p.2 ≤ s1
            · exact ⟨1, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
            · exact ⟨2, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
          · by_cases hsum : 1 ≤ p.1 + p.2
            · exact ⟨4, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
            · exact ⟨5, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
        · by_cases hp1 : s1 + 1 ≤ p.1
          · exact ⟨3, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
          · exact ⟨4, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
      · by_cases hp1 : p.1 ≤ 0
        · exact ⟨0, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
        · exact ⟨1, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
    · by_cases hp2 : p.2 ≤ 0
      · exact ⟨2, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
      · exact ⟨3, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
  · by_cases hp2 : p.2 ≤ 0
    · exact ⟨0, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
    · exact ⟨5, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩

private lemma poly12_step_complete_aux (s1 s2 : ℤ) (hs : (s1 = 0 ∧ s2 = 0) ∨ (s1 = 3 ∧ s2 = 1))
    (n : ℕ) (hn : 2 ≤ (n : ℤ)) {p : ℤ × ℤ} (a0 j0 a1 j1 : ℤ)
    (hA0 : A n = a0) (hJ0 : J n = j0) (hA1 : A (n + 1) = a1) (hJ1 : J (n + 1) = j1)
    (ha_step : a1 = a0 ∨ a1 = a0 + 1) (hj_step : j1 = j0 ∨ j1 = j0 + 1)
    (hp : Poly12 s1 s2 (n + 1) p) (hcur : ¬ Poly12 s1 s2 n p) :
    ∃ m : Fin 6, Poly12 s1 s2 n (p + dir6 m) ∧ Poly12 s1 s2 n (p + dir6 (m + 1)) := by
  have ha0_le : 3 * a0 ≤ 2 * (n : ℤ) + 2 ∧ 2 * (n : ℤ) + 2 ≤ 3 * a0 + 2 := by
    dsimp [A] at hA0; omega
  have hj0_le : 3 * j0 ≤ 2 * (n : ℤ) + 1 ∧ 2 * (n : ℤ) + 1 ≤ 3 * j0 + 2 := by
    dsimp [J] at hJ0; omega
  have hp_orig := hp
  dsimp [Poly12] at hp
  rw [hA1, hJ1] at hp
  by_cases c1 : 1 - a0 ≤ p.1
  · by_cases c2 : p.1 ≤ a0 + s1
    · by_cases c3 : -(j0 + s2) ≤ p.2
      · by_cases c4 : p.2 ≤ j0 + s2
        · by_cases c5 : 1 - a0 ≤ p.1 + p.2
          · by_cases c6 : p.1 + p.2 ≤ a0 + s1
            · exact poly12_complete_c7_c12 s1 s2 hs n hn a0 j0 a1 j1 hA0 hJ0 hA1 hJ1
                ha_step hj_step ha0_le hj0_le hp_orig hcur c1 c2 c3 c4 c5 c6
            · exact ⟨3, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
          · exact ⟨0, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
        · exact ⟨4, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
      · exact ⟨1, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
    · exact ⟨2, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩
  · exact ⟨5, by dsimp [Poly12, dir6]; rw [hA0, hJ0]; omega⟩

private lemma poly12_step_complete (s1 s2 : ℤ) (hs : (s1 = 0 ∧ s2 = 0) ∨ (s1 = 3 ∧ s2 = 1))
    {n : ℕ} (hn : 2 ≤ n) {p : ℤ × ℤ} (hp : Poly12 s1 s2 (n + 1) p) :
    Poly12 s1 s2 n p ∨ ∃ m : Fin 6, Poly12 s1 s2 n (p + dir6 m) ∧ Poly12 s1 s2 n (p + dir6 (m + 1)) := by
  by_cases hcur : Poly12 s1 s2 n p
  · exact Or.inl hcur
  · right
    have hn_z : 2 ≤ (n : ℤ) := by exact_mod_cast hn
    rcases AJ_cases n with ⟨hn_eq, hA0, hJ0, hA1, hJ1⟩ |
      ⟨hn_eq, hA0, hJ0, hA1, hJ1⟩ | ⟨hn_eq, hA0, hJ0, hA1, hJ1⟩
    · exact poly12_step_complete_aux s1 s2 hs n hn_z _ _ _ _ hA0 hJ0 hA1 hJ1
        (Or.inr rfl) (Or.inr rfl) hp hcur
    · exact poly12_step_complete_aux s1 s2 hs n hn_z _ _ _ _ hA0 hJ0 hA1 hJ1
        (Or.inr rfl) (Or.inl rfl) hp hcur
    · exact poly12_step_complete_aux s1 s2 hs n hn_z _ _ _ _ hA0 hJ0 hA1 hJ1
        (Or.inl rfl) (Or.inr rfl) hp hcur

private lemma poly12_mono {s1 s2 : ℤ} (_hs : (s1 = 0 ∧ s2 = 0) ∨ (s1 = 3 ∧ s2 = 1))
    {n : ℕ} {p : ℤ × ℤ} (hp : Poly12 s1 s2 n p) : Poly12 s1 s2 (n + 1) p := by
  dsimp [Poly12] at hp ⊢
  rcases AJ_cases n with ⟨hn_eq, hA0, hJ0, hA1, hJ1⟩ |
    ⟨hn_eq, hA0, hJ0, hA1, hJ1⟩ | ⟨hn_eq, hA0, hJ0, hA1, hJ1⟩ <;>
  [rw [hA0, hJ0] at hp; rw [hA0, hJ0] at hp; rw [hA0, hJ0] at hp] <;>
  [rw [hA1, hJ1]; rw [hA1, hJ1]; rw [hA1, hJ1]] <;>
  omega

private def box2 : Finset (ℤ × ℤ) :=
  ((Finset.range 14).image (fun k : ℕ => (k : ℤ) - 5)) ×ˢ
    ((Finset.range 11).image (fun k : ℕ => (k : ℤ) - 5))

private lemma mem_box2_iff (p : ℤ × ℤ) :
    p ∈ box2 ↔ -5 ≤ p.1 ∧ p.1 ≤ 8 ∧ -5 ≤ p.2 ∧ p.2 ≤ 5 := by
  dsimp [box2]
  simp only [Finset.mem_product, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨k1, hk1, hk1_eq⟩, ⟨k2, hk2, hk2_eq⟩⟩
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨(p.1 + 5).toNat, by omega, by omega⟩, ⟨(p.2 + 5).toNat, by omega, by omega⟩⟩

private def adjFin (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1), (p.1 + 1, p.2 - 1), (p.1 - 1, p.2 + 1)}

private lemma mem_adjFin_iff (p q : ℤ × ℤ) : q ∈ adjFin p ↔ Adj p q := by
  dsimp [adjFin, Adj]
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · left; ext <;> simp
    rcases Finset.mem_insert.mp h with rfl | h
    · right; left; ext <;> simp
    rcases Finset.mem_insert.mp h with rfl | h
    · right; right; left; ext <;> simp
    rcases Finset.mem_insert.mp h with rfl | h
    · right; right; right; left; ext <;> simp
    rcases Finset.mem_insert.mp h with rfl | h
    · right; right; right; right; left; ext <;> simp
    · rw [Finset.mem_singleton] at h; subst h; right; right; right; right; right; ext <;> simp
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_insert_iff, mem_singleton_iff,
      Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at h ⊢
    omega

private def stepFin (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S ∪ (box2.filter fun p => 2 ≤ (adjFin p ∩ S).card)

private lemma stepFin_eq (S : Finset (ℤ × ℤ))
    (hbound : ∀ p, (∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧ Adj p q₁ ∧ Adj p q₂) → p ∈ box2) :
    (stepFin S : Set (ℤ × ℤ)) =
      (S : Set (ℤ × ℤ)) ∪ {p | ∃ q₁ ∈ (S : Set (ℤ × ℤ)), ∃ q₂ ∈ (S : Set (ℤ × ℤ)),
        q₁ ≠ q₂ ∧ Adj p q₁ ∧ Adj p q₂} := by
  ext p
  simp only [stepFin, Finset.coe_union, Finset.coe_filter, mem_union, Finset.mem_coe, mem_ofPred_eq]
  constructor
  · rintro (hp | ⟨_, hcard⟩)
    · exact Or.inl hp
    · right
      have hlt : 1 < (adjFin p ∩ S).card := hcard
      rw [Finset.one_lt_card_iff] at hlt
      obtain ⟨q₁, q₂, hq₁, hq₂, hne⟩ := hlt
      rw [Finset.mem_inter, mem_adjFin_iff] at hq₁ hq₂
      exact ⟨q₁, hq₁.2, q₂, hq₂.2, hne, hq₁.1, hq₂.1⟩
  · rintro (hp | ⟨q₁, hq₁, q₂, hq₂, hne, ha1, ha2⟩)
    · exact Or.inl hp
    · right
      refine ⟨hbound p ⟨q₁, hq₁, q₂, hq₂, hne, ha1, ha2⟩, ?_⟩
      exact Nat.succ_le_of_lt (Finset.one_lt_card_iff.mpr
        ⟨q₁, q₂, Finset.mem_inter.mpr ⟨(mem_adjFin_iff p q₁).mpr ha1, hq₁⟩,
          Finset.mem_inter.mpr ⟨(mem_adjFin_iff p q₂).mpr ha2, hq₂⟩, hne⟩)

private def W0_fin : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)}
private def V0_fin : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}

private lemma W2_eq_poly12 : W 2 = {p | Poly12 3 1 2 p} := by
  have hW0 : W 0 = (W0_fin : Set (ℤ × ℤ)) := by
    ext ⟨i, j⟩
    simp only [W, W0_fin, Finset.coe_insert, Finset.coe_singleton, mem_ofPred_eq, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq]
    omega
  have hW1 : W 1 = (stepFin W0_fin : Set (ℤ × ℤ)) := by
    change W 0 ∪ {p | ∃ q₁ ∈ W 0, ∃ q₂ ∈ W 0, q₁ ≠ q₂ ∧ Adj p q₁ ∧ Adj p q₂} = _
    rw [hW0, ← stepFin_eq]
    intro p ⟨q₁, hq₁, q₂, hq₂, _, ha1, _⟩
    have hq1_b : 0 ≤ q₁.1 ∧ q₁.1 ≤ 4 ∧ q₁.2 = 0 := by
      simp only [W0_fin, Finset.mem_insert, Finset.mem_singleton] at hq₁
      rcases hq₁ with rfl | rfl | rfl | rfl | rfl <;> omega
    have ha1_b : -1 ≤ p.1 - q₁.1 ∧ p.1 - q₁.1 ≤ 1 ∧ -1 ≤ p.2 - q₁.2 ∧ p.2 - q₁.2 ≤ 1 := by
      rw [adj_iff_coords] at ha1
      rcases ha1 with h | h | h | h | h | h <;> omega
    rw [mem_box2_iff]
    omega
  have hW2 : W 2 = (stepFin (stepFin W0_fin) : Set (ℤ × ℤ)) := by
    change W 1 ∪ {p | ∃ q₁ ∈ W 1, ∃ q₂ ∈ W 1, q₁ ≠ q₂ ∧ Adj p q₁ ∧ Adj p q₂} = _
    rw [hW1, ← stepFin_eq]
    intro p ⟨q₁, hq₁, _, _, _, ha1, _⟩
    have hdec1 : ∀ q ∈ stepFin W0_fin, -3 ≤ q.1 ∧ q.1 ≤ 6 ∧ -3 ≤ q.2 ∧ q.2 ≤ 3 := by decide
    have hq1_b := hdec1 q₁ hq₁
    have ha1_b : -1 ≤ p.1 - q₁.1 ∧ p.1 - q₁.1 ≤ 1 ∧ -1 ≤ p.2 - q₁.2 ∧ p.2 - q₁.2 ≤ 1 := by
      rw [adj_iff_coords] at ha1
      rcases ha1 with h | h | h | h | h | h <;> omega
    rw [mem_box2_iff]
    omega
  rw [hW2]
  ext p
  simp only [Finset.mem_coe, mem_ofPred_eq]
  have hdec : stepFin (stepFin W0_fin) = box2.filter (fun p => Poly12 3 1 2 p) := by decide
  rw [hdec, Finset.mem_filter]
  constructor
  · intro h; exact h.2
  · intro hp
    refine ⟨?_, hp⟩
    dsimp [Poly12, A, J] at hp
    rw [mem_box2_iff]
    omega

private lemma VZ2_eq_poly12 : VZ 2 = {p | Poly12 0 0 2 p} := by
  have hV0 : VZ 0 = (V0_fin : Set (ℤ × ℤ)) := by
    ext ⟨i, j⟩
    simp only [VZ, V0_fin, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq]
  have hV1 : VZ 1 = (stepFin V0_fin : Set (ℤ × ℤ)) := by
    change VZ 0 ∪ {p | ∃ q₁ ∈ VZ 0, ∃ q₂ ∈ VZ 0, q₁ ≠ q₂ ∧ Adj p q₁ ∧ Adj p q₂} = _
    rw [hV0, ← stepFin_eq]
    intro p ⟨q₁, hq₁, _, _, _, ha1, _⟩
    have hq1_b : -3 ≤ q₁.1 ∧ q₁.1 ≤ 3 ∧ -3 ≤ q₁.2 ∧ q₁.2 ≤ 3 := by
      simp only [V0_fin, Finset.mem_insert, Finset.mem_singleton] at hq₁
      rcases hq₁ with rfl | rfl <;> omega
    have ha1_b : -1 ≤ p.1 - q₁.1 ∧ p.1 - q₁.1 ≤ 1 ∧ -1 ≤ p.2 - q₁.2 ∧ p.2 - q₁.2 ≤ 1 := by
      rw [adj_iff_coords] at ha1
      rcases ha1 with h | h | h | h | h | h <;> omega
    rw [mem_box2_iff]
    omega
  have hV2 : VZ 2 = (stepFin (stepFin V0_fin) : Set (ℤ × ℤ)) := by
    change VZ 1 ∪ {p | ∃ q₁ ∈ VZ 1, ∃ q₂ ∈ VZ 1, q₁ ≠ q₂ ∧ Adj p q₁ ∧ Adj p q₂} = _
    rw [hV1, ← stepFin_eq]
    intro p ⟨q₁, hq₁, _, _, _, ha1, _⟩
    have hdec1 : ∀ q ∈ stepFin V0_fin, -3 ≤ q.1 ∧ q.1 ≤ 3 ∧ -3 ≤ q.2 ∧ q.2 ≤ 3 := by decide
    have hq1_b := hdec1 q₁ hq₁
    have ha1_b : -1 ≤ p.1 - q₁.1 ∧ p.1 - q₁.1 ≤ 1 ∧ -1 ≤ p.2 - q₁.2 ∧ p.2 - q₁.2 ≤ 1 := by
      rw [adj_iff_coords] at ha1
      rcases ha1 with h | h | h | h | h | h <;> omega
    rw [mem_box2_iff]
    omega
  rw [hV2]
  ext p
  simp only [Finset.mem_coe, mem_ofPred_eq]
  have hdec : stepFin (stepFin V0_fin) = box2.filter (fun p => Poly12 0 0 2 p) := by decide
  rw [hdec, Finset.mem_filter]
  constructor
  · intro h; exact h.2
  · intro hp
    refine ⟨?_, hp⟩
    dsimp [Poly12, A, J] at hp
    rw [mem_box2_iff]
    omega

private lemma W_eq_poly12 {n : ℕ} (hn : 2 ≤ n) : W n = {p | Poly12 3 1 n p} := by
  induction n, hn using Nat.le_induction with
  | base => exact W2_eq_poly12
  | succ k hk ih =>
    change W k ∪ {p | ∃ q₁ ∈ W k, ∃ q₂ ∈ W k, q₁ ≠ q₂ ∧ Adj p q₁ ∧ Adj p q₂} = _
    rw [ih]
    ext p
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (hp | ⟨q₁, hq₁, q₂, hq₂, hne, ha1, ha2⟩)
      · exact poly12_mono (Or.inr ⟨rfl, rfl⟩) hp
      · exact poly12_step_sound 3 1 (Or.inr ⟨rfl, rfl⟩) hk hq₁ hq₂ hne ha1 ha2
    · intro hp
      rcases poly12_step_complete 3 1 (Or.inr ⟨rfl, rfl⟩) hk hp with hcur | ⟨m, hm1, hm2⟩
      · exact Or.inl hcur
      · exact Or.inr ⟨p + dir6 m, hm1, p + dir6 (m + 1), hm2, dir6_ne p m,
          dir6_adj p m, dir6_adj p (m + 1)⟩

private lemma VZ_eq_poly12 {n : ℕ} (hn : 2 ≤ n) : VZ n = {p | Poly12 0 0 n p} := by
  induction n, hn using Nat.le_induction with
  | base => exact VZ2_eq_poly12
  | succ k hk ih =>
    change VZ k ∪ {p | ∃ q₁ ∈ VZ k, ∃ q₂ ∈ VZ k, q₁ ≠ q₂ ∧ Adj p q₁ ∧ Adj p q₂} = _
    rw [ih]
    ext p
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (hp | ⟨q₁, hq₁, q₂, hq₂, hne, ha1, ha2⟩)
      · exact poly12_mono (Or.inl ⟨rfl, rfl⟩) hp
      · exact poly12_step_sound 0 0 (Or.inl ⟨rfl, rfl⟩) hk hq₁ hq₂ hne ha1 ha2
    · intro hp
      rcases poly12_step_complete 0 0 (Or.inl ⟨rfl, rfl⟩) hk hp with hcur | ⟨m, hm1, hm2⟩
      · exact Or.inl hcur
      · exact Or.inr ⟨p + dir6 m, hm1, p + dir6 (m + 1), hm2, dir6_ne p m,
          dir6_adj p m, dir6_adj p (m + 1)⟩

private lemma poly12_mid_row {n : ℕ} (hn : 2 ≤ n) {j : ℤ} (hj : -J n ≤ j ∧ j ≤ J n) :
    Poly12 0 0 n ((1 - j) / 2, j) := by
  let i := (1 - j) / 2
  have hi2 : 2 * i + j = 0 ∨ 2 * i + j = 1 := by
    dsimp [i]
    omega
  dsimp [Poly12]
  rcases AJ_cases n with ⟨hn_eq, hA0, hJ0, _, _⟩ |
    ⟨hn_eq, hA0, hJ0, _, _⟩ | ⟨hn_eq, hA0, hJ0, _, _⟩ <;>
  (rcases hi2 with h0 | h0 <;> omega)

private lemma poly12_row_diff_three {n : ℕ} (hn : 2 ≤ n) {j : ℤ} (hj : -J n ≤ j ∧ j ≤ J n) :
    ({i : ℤ | Poly12 3 1 n (i, j) ∧ ¬ Poly12 0 0 n (i, j)}).ncard = 3 := by
  let S : Finset ℤ := (Finset.Icc (1 - A n) (A n)).filter (fun i => Poly12 0 0 n (i, j))
  have hmid : (1 - j) / 2 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hm := poly12_mid_row hn hj
    exact ⟨⟨hm.1, hm.2.1⟩, hm⟩
  let i0 : ℤ := S.max' ⟨(1 - j) / 2, hmid⟩
  have hi0_mem : Poly12 0 0 n (i0, j) := by
    have := Finset.max'_mem S ⟨(1 - j) / 2, hmid⟩
    rw [Finset.mem_filter] at this
    exact this.2
  have hi0_max : ¬ Poly12 0 0 n (i0 + 1, j) := by
    intro h1
    have hmem : i0 + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨h1.1, h1.2.1⟩, h1⟩
    have hle := Finset.le_max' S (i0 + 1) hmem
    omega
  have hset : {i : ℤ | Poly12 3 1 n (i, j) ∧ ¬ Poly12 0 0 n (i, j)} = ({i0 + 1, i0 + 2, i0 + 3} : Set ℤ) := by
    ext i
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    dsimp [Poly12] at hi0_mem hi0_max ⊢
    constructor
    · rintro ⟨hw, hv⟩
      omega
    · rintro (rfl | rfl | rfl) <;> constructor <;> omega
  rw [hset, ncard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff]; omega),
    ncard_insert_of_notMem (by simp only [mem_singleton_iff]; omega), ncard_singleton]

private lemma poly12_top_row_ncard {n : ℕ} (hn : 2 ≤ n) :
    ({i : ℤ | Poly12 3 1 n (i, J n + 1) ∧ ¬ Poly12 0 0 n (i, J n + 1)}).ncard =
      if n % 3 = 0 then 2 else if n % 3 = 1 then 1 else 3 := by
  let q : ℤ := (n : ℤ) / 3
  have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hAJ := AJ_cases n
  interval_cases hr : n % 3
  · have hq_eq : (n : ℤ) = 3 * q ∧ A n = 2 * q ∧ J n = 2 * q := by
      rcases hAJ with ⟨h1, h2, h3, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨h1, h2, h3⟩
      · omega
      · omega
    have hset : {i : ℤ | Poly12 3 1 n (i, J n + 1) ∧ ¬ Poly12 0 0 n (i, J n + 1)} =
        ({1 - q, 2 - q} : Set ℤ) := by
      ext i
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      dsimp [Poly12]
      rw [hq_eq.1, hq_eq.2.1, hq_eq.2.2]
      constructor
      · rintro ⟨hw, _⟩; omega
      · rintro (rfl | rfl) <;> constructor <;> omega
    rw [hset, ncard_insert_of_notMem (by simp only [mem_singleton_iff]; omega), ncard_singleton]
    decide
  · have hq_eq : (n : ℤ) = 3 * q + 1 ∧ A n = 2 * q + 1 ∧ J n = 2 * q + 1 := by
      rcases hAJ with ⟨h1, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, _⟩
      · omega
      · exact ⟨h1, h2, h3⟩
      · omega
    have hset : {i : ℤ | Poly12 3 1 n (i, J n + 1) ∧ ¬ Poly12 0 0 n (i, J n + 1)} =
        ({1 - q} : Set ℤ) := by
      ext i
      simp only [mem_ofPred_eq, mem_singleton_iff]
      dsimp [Poly12]
      rw [hq_eq.1, hq_eq.2.1, hq_eq.2.2]
      constructor
      · rintro ⟨hw, _⟩; omega
      · rintro rfl; constructor <;> omega
    rw [hset, ncard_singleton]
    decide
  · have hq_eq : (n : ℤ) = 3 * q + 2 ∧ A n = 2 * q + 2 ∧ J n = 2 * q + 1 := by
      rcases hAJ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2, h3, _⟩
      · omega
      · omega
      · exact ⟨h1, h2, h3⟩
    have hset : {i : ℤ | Poly12 3 1 n (i, J n + 1) ∧ ¬ Poly12 0 0 n (i, J n + 1)} =
        ({-q, 1 - q, 2 - q} : Set ℤ) := by
      ext i
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      dsimp [Poly12]
      rw [hq_eq.1, hq_eq.2.1, hq_eq.2.2]
      constructor
      · rintro ⟨hw, _⟩; omega
      · rintro (rfl | rfl | rfl) <;> constructor <;> omega
    rw [hset, ncard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff]; omega),
      ncard_insert_of_notMem (by simp only [mem_singleton_iff]; omega), ncard_singleton]
    decide

private lemma poly12_bot_row_ncard {n : ℕ} (hn : 2 ≤ n) :
    ({i : ℤ | Poly12 3 1 n (i, -(J n + 1)) ∧ ¬ Poly12 0 0 n (i, -(J n + 1))}).ncard =
      if n % 3 = 0 then 2 else if n % 3 = 1 then 1 else 3 := by
  let q : ℤ := (n : ℤ) / 3
  have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hAJ := AJ_cases n
  interval_cases hr : n % 3
  · have hq_eq : (n : ℤ) = 3 * q ∧ A n = 2 * q ∧ J n = 2 * q := by
      rcases hAJ with ⟨h1, h2, h3, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨h1, h2, h3⟩
      · omega
      · omega
    have hset : {i : ℤ | Poly12 3 1 n (i, -(J n + 1)) ∧ ¬ Poly12 0 0 n (i, -(J n + 1))} =
        ({q + 2, q + 3} : Set ℤ) := by
      ext i
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      dsimp [Poly12]
      rw [hq_eq.1, hq_eq.2.1, hq_eq.2.2]
      constructor
      · rintro ⟨hw, _⟩; omega
      · rintro (rfl | rfl) <;> constructor <;> omega
    rw [hset, ncard_insert_of_notMem (by simp only [mem_singleton_iff]; omega), ncard_singleton]
    decide
  · have hq_eq : (n : ℤ) = 3 * q + 1 ∧ A n = 2 * q + 1 ∧ J n = 2 * q + 1 := by
      rcases hAJ with ⟨h1, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, _⟩
      · omega
      · exact ⟨h1, h2, h3⟩
      · omega
    have hset : {i : ℤ | Poly12 3 1 n (i, -(J n + 1)) ∧ ¬ Poly12 0 0 n (i, -(J n + 1))} =
        ({q + 3} : Set ℤ) := by
      ext i
      simp only [mem_ofPred_eq, mem_singleton_iff]
      dsimp [Poly12]
      rw [hq_eq.1, hq_eq.2.1, hq_eq.2.2]
      constructor
      · rintro ⟨hw, _⟩; omega
      · rintro rfl; constructor <;> omega
    rw [hset, ncard_singleton]
    decide
  · have hq_eq : (n : ℤ) = 3 * q + 2 ∧ A n = 2 * q + 2 ∧ J n = 2 * q + 1 := by
      rcases hAJ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2, h3, _⟩
      · omega
      · omega
      · exact ⟨h1, h2, h3⟩
    have hset : {i : ℤ | Poly12 3 1 n (i, -(J n + 1)) ∧ ¬ Poly12 0 0 n (i, -(J n + 1))} =
        ({q + 2, q + 3, q + 4} : Set ℤ) := by
      ext i
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      dsimp [Poly12]
      rw [hq_eq.1, hq_eq.2.1, hq_eq.2.2]
      constructor
      · rintro ⟨hw, _⟩; omega
      · rintro (rfl | rfl | rfl) <;> constructor <;> omega
    rw [hset, ncard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff]; omega),
      ncard_insert_of_notMem (by simp only [mem_singleton_iff]; omega), ncard_singleton]
    decide

private lemma poly12_diff_ncard {n : ℕ} (hn : 2 ≤ n) :
    ({p : ℤ × ℤ | Poly12 3 1 n p ∧ ¬ Poly12 0 0 n p}).ncard = 4 * n + 7 := by
  let B : Finset (ℤ × ℤ) := Finset.Icc (1 - A n) (A n + 3) ×ˢ Finset.Icc (-(J n + 1)) (J n + 1)
  let D : Finset (ℤ × ℤ) := B.filter (fun p => Poly12 3 1 n p ∧ ¬ Poly12 0 0 n p)
  have hD_eq : ({p : ℤ × ℤ | Poly12 3 1 n p ∧ ¬ Poly12 0 0 n p}) = (D : Set (ℤ × ℤ)) := by
    ext p
    simp only [D, Finset.coe_filter, mem_ofPred_eq, B, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨hw, hv⟩
      have h1 := hw.1
      have h2 := hw.2.1
      have h3 := hw.2.2.1
      have h4 := hw.2.2.2.1
      exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hw, hv⟩
    · rintro ⟨_, hw, hv⟩
      exact ⟨hw, hv⟩
  rw [hD_eq, ncard_coe_finset]
  let rows : Finset ℤ := Finset.Icc (-(J n + 1)) (J n + 1)
  have hmap : D = rows.biUnion (fun j =>
      ((Finset.Icc (1 - A n) (A n + 3)).filter (fun i => Poly12 3 1 n (i, j) ∧ ¬ Poly12 0 0 n (i, j))).map
        ⟨fun i => (i, j), fun a b h => (Prod.mk.inj h).1⟩) := by
    ext ⟨i, j⟩
    simp only [D, B, rows, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨hi, hj⟩, hp⟩
      exact ⟨j, hj, i, ⟨hi, hp⟩, rfl⟩
    · rintro ⟨j', hj', i', ⟨hi', hp'⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨hi', hj'⟩, hp'⟩
  rw [hmap, Finset.card_biUnion]
  · have hrow_card : ∀ j : ℤ,
        ((Finset.Icc (1 - A n) (A n + 3)).filter (fun i => Poly12 3 1 n (i, j) ∧ ¬ Poly12 0 0 n (i, j))).card =
          ({i : ℤ | Poly12 3 1 n (i, j) ∧ ¬ Poly12 0 0 n (i, j)}).ncard := by
      intro j
      rw [← ncard_coe_finset]
      congr 1
      ext i
      simp only [Finset.coe_filter, mem_ofPred_eq, Finset.mem_Icc]
      constructor
      · intro h; exact h.2
      · intro h
        refine ⟨⟨h.1.1, h.1.2.1⟩, h⟩
    simp_rw [Finset.card_map, hrow_card]
    have hJ0 : 0 ≤ J n := by dsimp [J]; omega
    have hrows_split : rows = insert (J n + 1) (insert (-(J n + 1)) (Finset.Icc (-J n) (J n))) := by
      ext j
      simp only [rows, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hrows_split, Finset.sum_insert, Finset.sum_insert]
    · have hmid_sum : ∑ j ∈ Finset.Icc (-J n) (J n),
          ({i : ℤ | Poly12 3 1 n (i, j) ∧ ¬ Poly12 0 0 n (i, j)}).ncard =
          (2 * J n + 1).toNat * 3 := by
        calc ∑ j ∈ Finset.Icc (-J n) (J n),
              ({i : ℤ | Poly12 3 1 n (i, j) ∧ ¬ Poly12 0 0 n (i, j)}).ncard
            = ∑ _j ∈ Finset.Icc (-J n) (J n), 3 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              exact poly12_row_diff_three hn hj
          _ = (Finset.Icc (-J n) (J n)).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ = (2 * J n + 1).toNat * 3 := by rw [Int.card_Icc]; ring_nf
      rw [hmid_sum, poly12_top_row_ncard hn, poly12_bot_row_ncard hn]
      have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
      have hAJ := AJ_cases n
      interval_cases hr : n % 3
      · have hq_eq : (n : ℤ) = 3 * ((n : ℤ) / 3) ∧ J n = 2 * ((n : ℤ) / 3) := by
          rcases hAJ with ⟨h1, _, h3, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact ⟨h1, h3⟩; omega; omega]
        rw [hq_eq.2]
        simp only [ite_true]
        omega
      · have hq_eq : (n : ℤ) = 3 * ((n : ℤ) / 3) + 1 ∧ J n = 2 * ((n : ℤ) / 3) + 1 := by
          rcases hAJ with ⟨h1, _⟩ | ⟨h1, _, h3, _⟩ | ⟨h1, _⟩ <;> [omega; exact ⟨h1, h3⟩; omega]
        rw [hq_eq.2]
        simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
        omega
      · have hq_eq : (n : ℤ) = 3 * ((n : ℤ) / 3) + 2 ∧ J n = 2 * ((n : ℤ) / 3) + 1 := by
          rcases hAJ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _, h3, _⟩ <;> [omega; omega; exact ⟨h1, h3⟩]
        rw [hq_eq.2]
        simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]
        omega
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, heq⟩ := hp2
    exact hne (Prod.mk.inj heq).2.symm

private lemma main' : ∀ n : ℕ, 2 ≤ n → a n = b n + 4 * n + 7 := by
  intro n hn
  dsimp [a, b]
  rw [W_eq_poly12 hn, V_eq_emb_VZ n, VZ_eq_poly12 hn, ncard_image_of_injective _ emb_inj]
  have hsub : {p : ℤ × ℤ | Poly12 0 0 n p} ⊆ {p : ℤ × ℤ | Poly12 3 1 n p} := by
    intro p hp
    dsimp [Poly12] at hp ⊢
    omega
  have hfin : {p : ℤ × ℤ | Poly12 3 1 n p}.Finite := by
    refine ((Set.finite_Icc (1 - A n) (A n + 3)).prod
      (Set.finite_Icc (-(J n + 1)) (J n + 1))).subset ?_
    intro p hp
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  have hdiff := ncard_sdiff_add_ncard_of_subset hsub hfin
  have hdiff_set : {p : ℤ × ℤ | Poly12 3 1 n p} \ {p : ℤ × ℤ | Poly12 0 0 n p} =
      {p : ℤ × ℤ | Poly12 3 1 n p ∧ ¬ Poly12 0 0 n p} := rfl
  rw [hdiff_set, poly12_diff_ncard hn] at hdiff
  omega

end OMA.Proof_oeis_a400701

theorem OMA.solution : type_of% @OMA.S_oeis_a400701.main := OMA.Proof_oeis_a400701.main'
