import OMAStatements.S_oeis_a354766

namespace OMA.P_oeis_a354766

open OMA.S_oeis_a354766
open scoped BigOperators

/-! ## Section 1: Divisor decomposition `tq n = ∑_{d ∣ n} pq d` and even-`n` reductions -/

private abbrev QuadSet (n : ℕ) := {q : ℤ × ℤ × ℤ × ℤ // IsQuad n q}
private abbrev PrimQuadSet (n : ℕ) := {q : ℤ × ℤ × ℤ × ℤ // IsQuad n q ∧ IsPrimitiveQuad q}

private def quadGcd (q : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  Nat.gcd (Nat.gcd q.1.natAbs q.2.1.natAbs) (Nat.gcd q.2.2.1.natAbs q.2.2.2.natAbs)

private lemma finite_quadSet (n : ℕ) : Finite (QuadSet n) := by
  let B := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let S := B ×ˢ (B ×ˢ (B ×ˢ B))
  refine Finite.of_injective (f := fun q : QuadSet n => (⟨q.1, ?_⟩ : S)) ?_
  · rcases q with ⟨⟨h, i, j, k⟩, hsum, hsq⟩
    simp only [S, B, Finset.mem_product, Finset.mem_Icc]
    have hb : ∀ x : ℤ, x ^ 2 ≤ (n : ℤ) ^ 2 → -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := fun x hx => by
      constructor <;> nlinarith
    exact ⟨hb h (by nlinarith), hb i (by nlinarith), hb j (by nlinarith), hb k (by nlinarith)⟩
  · intro q₁ q₂ h; exact Subtype.ext (by simpa using congrArg Subtype.val h)

private lemma finite_primQuadSet (n : ℕ) : Finite (PrimQuadSet n) := by
  haveI := finite_quadSet n
  exact Finite.of_injective (fun q : PrimQuadSet n => (⟨q.1, q.2.1⟩ : QuadSet n))
    (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))

private lemma quadGcd_dvd_coords (q : ℤ × ℤ × ℤ × ℤ) :
    (quadGcd q : ℤ) ∣ q.1 ∧ (quadGcd q : ℤ) ∣ q.2.1 ∧
    (quadGcd q : ℤ) ∣ q.2.2.1 ∧ (quadGcd q : ℤ) ∣ q.2.2.2 := by
  have h1 : quadGcd q ∣ q.1.natAbs :=
    dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have h2 : quadGcd q ∣ q.2.1.natAbs :=
    dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have h3 : quadGcd q ∣ q.2.2.1.natAbs :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have h4 : quadGcd q ∣ q.2.2.2.natAbs :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  exact ⟨Int.natCast_dvd.mpr h1, Int.natCast_dvd.mpr h2,
         Int.natCast_dvd.mpr h3, Int.natCast_dvd.mpr h4⟩

private lemma quadGcd_dvd_n {n : ℕ} {q : ℤ × ℤ × ℤ × ℤ} (hq : IsQuad n q) :
    quadGcd q ∣ n := by
  rcases quadGcd_dvd_coords q with ⟨h1, h2, h3, h4⟩
  have hsum : (quadGcd q : ℤ) ∣ (n : ℤ) := by
    rw [← hq.1]; exact dvd_add (dvd_add (dvd_add h1 h2) h3) h4
  exact Int.natCast_dvd_natCast.mp hsum

private lemma quadGcd_pos {n : ℕ} (hn : 1 ≤ n) {q : ℤ × ℤ × ℤ × ℤ} (hq : IsQuad n q) :
    0 < quadGcd q := by
  have hdvd := quadGcd_dvd_n hq
  exact Nat.pos_of_ne_zero (by rintro h0; rw [h0] at hdvd; simp at hdvd; omega)

private lemma tq_eq_sum_pq (n : ℕ) (hn : 1 ≤ n) :
    tq n = ∑ d ∈ n.divisors, pq d := by
  haveI : ∀ d : {d : ℕ // d ∈ n.divisors}, Finite (PrimQuadSet d.1) := fun d => finite_primQuadSet d.1
  let f : (Σ d : {d : ℕ // d ∈ n.divisors}, PrimQuadSet d.1) → QuadSet n :=
    fun ⟨⟨d, hd⟩, ⟨⟨h, i, j, k⟩, hq, _⟩⟩ =>
      let c : ℤ := ((n / d : ℕ) : ℤ)
      ⟨(c * h, c * i, c * j, c * k), by
        have hcn : c * (d : ℤ) = (n : ℤ) := by
          dsimp only [c]
          exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
        refine ⟨?_, ?_⟩
        · calc c * h + c * i + c * j + c * k = c * (h + i + j + k) := by ring
            _ = c * (d : ℤ) := by rw [hq.1]
            _ = (n : ℤ) := hcn
        · calc (c * h) ^ 2 + (c * i) ^ 2 + (c * j) ^ 2 + (c * k) ^ 2
              = c ^ 2 * (h ^ 2 + i ^ 2 + j ^ 2 + k ^ 2) := by ring
            _ = c ^ 2 * (d : ℤ) ^ 2 := by rw [hq.2]
            _ = (c * (d : ℤ)) ^ 2 := by ring
            _ = (n : ℤ) ^ 2 := by rw [hcn]⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨d₁, hd₁⟩, ⟨⟨h₁, i₁, j₁, k₁⟩, hq₁, hp₁⟩⟩
             ⟨⟨d₂, hd₂⟩, ⟨⟨h₂, i₂, j₂, k₂⟩, hq₂, hp₂⟩⟩ heq
      have hval := congrArg Subtype.val heq
      simp only [f, Prod.mk.injEq] at hval
      have hg1 : quadGcd ((n / d₁ : ℕ) * h₁, (n / d₁ : ℕ) * i₁, (n / d₁ : ℕ) * j₁, (n / d₁ : ℕ) * k₁) = n / d₁ := by
        simp only [quadGcd, Int.natAbs_mul, Int.natAbs_natCast]
        rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left]
        change n / d₁ * quadGcd (h₁, i₁, j₁, k₁) = n / d₁
        change quadGcd (h₁, i₁, j₁, k₁) = 1 at hp₁
        rw [hp₁, mul_one]
      have hg2 : quadGcd ((n / d₂ : ℕ) * h₂, (n / d₂ : ℕ) * i₂, (n / d₂ : ℕ) * j₂, (n / d₂ : ℕ) * k₂) = n / d₂ := by
        simp only [quadGcd, Int.natAbs_mul, Int.natAbs_natCast]
        rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left]
        change n / d₂ * quadGcd (h₂, i₂, j₂, k₂) = n / d₂
        change quadGcd (h₂, i₂, j₂, k₂) = 1 at hp₂
        rw [hp₂, mul_one]
      have hdiv_eq : n / d₁ = n / d₂ := by
        rw [← hg1, ← hg2]
        congr 1
        exact Prod.ext hval.1 (Prod.ext hval.2.1 (Prod.ext hval.2.2.1 hval.2.2.2))
      have hd1_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
      have hd2_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
      have hc1_pos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd₁)) hd1_pos
      have hd_eq : d₁ = d₂ := by
        have h1 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₁)
        have h2 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₂)
        rw [hdiv_eq] at h1
        have hc2_pos : 0 < n / d₂ := by rwa [← hdiv_eq]
        exact Nat.eq_of_mul_eq_mul_left hc2_pos (h1.trans h2.symm)
      subst hd_eq
      have hc_ne : ((n / d₁ : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hc1_pos)
      have hh : h₁ = h₂ := mul_left_cancel₀ hc_ne hval.1
      have hi : i₁ = i₂ := mul_left_cancel₀ hc_ne hval.2.1
      have hj : j₁ = j₂ := mul_left_cancel₀ hc_ne hval.2.2.1
      have hk : k₁ = k₂ := mul_left_cancel₀ hc_ne hval.2.2.2
      subst hh; subst hi; subst hj; subst hk; rfl
    · rintro ⟨⟨h, i, j, k⟩, hq⟩
      set g := quadGcd (h, i, j, k)
      have hg_pos : 0 < g := quadGcd_pos hn hq
      have hg_dvd : g ∣ n := quadGcd_dvd_n hq
      set d := n / g
      have hd_dvd : d ∣ n := Nat.div_dvd_of_dvd hg_dvd
      have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩
      have hnd : n / d = g := Nat.div_div_self hg_dvd (by omega)
      rcases quadGcd_dvd_coords (h, i, j, k) with ⟨⟨h', hh⟩, ⟨i', hi⟩, ⟨j', hj⟩, ⟨k', hk⟩⟩
      have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
      have hgd : (g : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hg_dvd
      have hq' : IsQuad d (h', i', j', k') := by
        refine ⟨?_, ?_⟩
        · apply mul_left_cancel₀ hg_ne
          calc (g : ℤ) * (h' + i' + j' + k') = (g : ℤ) * h' + (g : ℤ) * i' + (g : ℤ) * j' + (g : ℤ) * k' := by ring
            _ = h + i + j + k := by rw [← hh, ← hi, ← hj, ← hk]
            _ = (n : ℤ) := hq.1
            _ = (g : ℤ) * (d : ℤ) := hgd.symm
        · apply mul_left_cancel₀ (mul_ne_zero hg_ne hg_ne)
          calc (g : ℤ) * (g : ℤ) * (h' ^ 2 + i' ^ 2 + j' ^ 2 + k' ^ 2)
              = ((g : ℤ) * h') ^ 2 + ((g : ℤ) * i') ^ 2 + ((g : ℤ) * j') ^ 2 + ((g : ℤ) * k') ^ 2 := by ring
            _ = h ^ 2 + i ^ 2 + j ^ 2 + k ^ 2 := by rw [← hh, ← hi, ← hj, ← hk]
            _ = (n : ℤ) ^ 2 := hq.2
            _ = ((g : ℤ) * (d : ℤ)) ^ 2 := by rw [hgd]
            _ = (g : ℤ) * (g : ℤ) * (d : ℤ) ^ 2 := by ring
      have hp' : IsPrimitiveQuad (h', i', j', k') := by
        have hmul : g * quadGcd (h', i', j', k') = g := by
          have : quadGcd (h, i, j, k) = g * quadGcd (h', i', j', k') := by
            dsimp only at hh hi hj hk
            have heq_t : quadGcd (h, i, j, k) = quadGcd ((g : ℤ) * h', (g : ℤ) * i', (g : ℤ) * j', (g : ℤ) * k') := by
              congr 1; exact Prod.ext hh (Prod.ext hi (Prod.ext hj hk))
            rw [heq_t]
            simp only [quadGcd, Int.natAbs_mul, Int.natAbs_natCast]
            rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left]
          exact this.symm
        exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (mul_one g).symm)
      refine ⟨⟨⟨d, hd_mem⟩, ⟨(h', i', j', k'), hq', hp'⟩⟩, ?_⟩
      apply Subtype.ext
      simp only [f, hnd]
      exact Prod.ext hh.symm (Prod.ext hi.symm (Prod.ext hj.symm hk.symm))
  change Nat.card (QuadSet n) = ∑ d ∈ n.divisors, Nat.card (PrimQuadSet d)
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sigma]
  exact Finset.sum_coe_sort n.divisors (fun d => Nat.card (PrimQuadSet d))

/-- Every primitive quad for a multiple of `4` is impossible: `pq (4 * m) = 0`. -/
private lemma pq_four_mul (m : ℕ) (hm : 1 ≤ m) : pq (4 * m) = 0 := by
  change Nat.card (PrimQuadSet (4 * m)) = 0
  haveI := finite_primQuadSet (4 * m)
  haveI := Fintype.ofFinite (PrimQuadSet (4 * m))
  rw [Nat.card_eq_fintype_card]
  haveI : IsEmpty (PrimQuadSet (4 * m)) := by
    refine ⟨fun ⟨⟨h, i, j, k⟩, ⟨hsum, hsq⟩, hprim⟩ => ?_⟩
    set a := h + i - j - k
    set b := h - i + j - k
    set c := h - i - j + k
    have habc : a ^ 2 + b ^ 2 + c ^ 2 = 48 * (m : ℤ) ^ 2 := by
      have h1 : a ^ 2 + b ^ 2 + c ^ 2 + (h + i + j + k) ^ 2 = 4 * (h ^ 2 + i ^ 2 + j ^ 2 + k ^ 2) := by
        dsimp only [a, b, c]; ring
      rw [hsum, hsq] at h1
      push_cast at h1
      linarith
    have hsq_mod4 : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := fun x => by
      have h := Int.emod_nonneg x (by norm_num : (2 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2)
      have hq := Int.mul_ediv_add_emod x 2
      have hcases : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hcases with hx | hx
      · left; have : x = 2 * (x / 2) := by omega
        rw [this]; ring_nf; omega
      · right; have : x = 2 * (x / 2) + 1 := by omega
        rw [this]; ring_nf; omega
    have hev_triple : ∀ x y z : ℤ, (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 →
        x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
      intro x y z h0
      have hx := hsq_mod4 x; have hy := hsq_mod4 y; have hz := hsq_mod4 z
      have hx0 : x ^ 2 % 4 = 0 := by omega
      have hy0 : y ^ 2 % 4 = 0 := by omega
      have hz0 : z ^ 2 % 4 = 0 := by omega
      have h2 : ∀ t : ℤ, t ^ 2 % 4 = 0 → t % 2 = 0 := fun t ht => by
        by_contra hne
        have h1 : t % 2 = 1 := by omega
        have : t = 2 * (t / 2) + 1 := by omega
        rw [this] at ht; ring_nf at ht; omega
      exact ⟨h2 x hx0, h2 y hy0, h2 z hz0⟩
    have h1 : a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 := hev_triple a b c (by omega)
    set a1 := a / 2; set b1 := b / 2; set c1 := c / 2
    have ha1 : a = 2 * a1 := by omega
    have hb1 : b = 2 * b1 := by omega
    have hc1 : c = 2 * c1 := by omega
    have habc1 : a1 ^ 2 + b1 ^ 2 + c1 ^ 2 = 12 * (m : ℤ) ^ 2 := by
      rw [ha1, hb1, hc1] at habc; linarith
    have h2 : a1 % 2 = 0 ∧ b1 % 2 = 0 ∧ c1 % 2 = 0 := hev_triple a1 b1 c1 (by omega)
    set a2 := a1 / 2; set b2 := b1 / 2; set c2 := c1 / 2
    have ha2 : a = 4 * a2 := by omega
    have hb2 : b = 4 * b2 := by omega
    have hc2 : c = 4 * c2 := by omega
    have habc2 : a2 ^ 2 + b2 ^ 2 + c2 ^ 2 = 3 * (m : ℤ) ^ 2 := by
      rw [ha2, hb2, hc2] at habc; linarith
    have hpar_sum : (a2 + b2 + c2 + (m : ℤ)) % 2 = 0 := by
      have hsq2 : ∀ x : ℤ, (x ^ 2 - x) % 2 = 0 := fun x => by
        have : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases this with h | h
        · have : x = 2 * (x / 2) := by omega
          rw [this]; ring_nf; omega
        · have : x = 2 * (x / 2) + 1 := by omega
          rw [this]; ring_nf; omega
      have := hsq2 a2; have := hsq2 b2; have := hsq2 c2; have := hsq2 (m : ℤ)
      omega
    have hh_eq : h = (m : ℤ) + a2 + b2 + c2 := by
      have : 4 * h = (h + i + j + k) + a + b + c := by dsimp only [a, b, c]; ring
      rw [hsum, ha2, hb2, hc2] at this; push_cast at this; linarith
    have hi_eq : i = (m : ℤ) + a2 - b2 - c2 := by
      have : 4 * i = (h + i + j + k) + a - b - c := by dsimp only [a, b, c]; ring
      rw [hsum, ha2, hb2, hc2] at this; push_cast at this; linarith
    have hj_eq : j = (m : ℤ) - a2 + b2 - c2 := by
      have : 4 * j = (h + i + j + k) - a + b - c := by dsimp only [a, b, c]; ring
      rw [hsum, ha2, hb2, hc2] at this; push_cast at this; linarith
    have hk_eq : k = (m : ℤ) - a2 - b2 + c2 := by
      have : 4 * k = (h + i + j + k) - a - b + c := by dsimp only [a, b, c]; ring
      rw [hsum, ha2, hb2, hc2] at this; push_cast at this; linarith
    have h2_all : 2 ∣ h.natAbs ∧ 2 ∣ i.natAbs ∧ 2 ∣ j.natAbs ∧ 2 ∣ k.natAbs := by
      have h2z : ∀ x : ℤ, x % 2 = 0 → 2 ∣ x.natAbs := fun x hx =>
        Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hx)
      exact ⟨h2z h (by omega), h2z i (by omega), h2z j (by omega), h2z k (by omega)⟩
    have h2_gcd : 2 ∣ quadGcd (h, i, j, k) :=
      Nat.dvd_gcd (Nat.dvd_gcd h2_all.1 h2_all.2.1) (Nat.dvd_gcd h2_all.2.2.1 h2_all.2.2.2)
    change quadGcd (h, i, j, k) = 1 at hprim
    rw [hprim] at h2_gcd
    omega
  exact Fintype.card_eq_zero

/-- For every odd `m ≥ 1`, `pq (2 * m) = pq m` via `(h, i, j, k) ↦ (m - 2h, m - 2i, m - 2j, m - 2k)`. -/
private lemma pq_two_mul_odd (m : ℕ) (hodd : Odd m) : pq (2 * m) = pq m := by
  change Nat.card (PrimQuadSet (2 * m)) = Nat.card (PrimQuadSet m)
  symm
  apply Nat.card_congr
  let fwd : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ :=
    fun ⟨h, i, j, k⟩ => ((m : ℤ) - 2 * h, (m : ℤ) - 2 * i, (m : ℤ) - 2 * j, (m : ℤ) - 2 * k)
  refine Equiv.ofBijective
    (fun x : PrimQuadSet m =>
      ⟨fwd x.1,
       by
         rcases x with ⟨⟨h, i, j, k⟩, ⟨hsum, hsq⟩, hprim⟩
         exact ⟨by
          dsimp only [fwd]
          refine ⟨?_, ?_⟩
          · push_cast; linarith
          · push_cast
            have h1 : ((m : ℤ) - 2 * h) ^ 2 + ((m : ℤ) - 2 * i) ^ 2 +
                ((m : ℤ) - 2 * j) ^ 2 + ((m : ℤ) - 2 * k) ^ 2 =
                4 * (m : ℤ) ^ 2 - 4 * (m : ℤ) * (h + i + j + k) + 4 * (h ^ 2 + i ^ 2 + j ^ 2 + k ^ 2) := by ring
            rw [h1, hsum, hsq]; ring,
        by
          dsimp only [fwd]
          -- Show every prime p dividing all four of m - 2h, m - 2i, m - 2j, m - 2k divides gcd(h,i,j,k) = 1!
          change quadGcd ((m : ℤ) - 2 * h, (m : ℤ) - 2 * i, (m : ℤ) - 2 * j, (m : ℤ) - 2 * k) = 1
          by_contra hne
          obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
          have hpc := quadGcd_dvd_coords ((m : ℤ) - 2 * h, (m : ℤ) - 2 * i, (m : ℤ) - 2 * j, (m : ℤ) - 2 * k)
          have h1 : (p : ℤ) ∣ (m : ℤ) - 2 * h := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.1
          have h2 : (p : ℤ) ∣ (m : ℤ) - 2 * i := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.2.1
          have h3 : (p : ℤ) ∣ (m : ℤ) - 2 * j := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.2.2.1
          have h4 : (p : ℤ) ∣ (m : ℤ) - 2 * k := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.2.2.2
          have hp_ne2 : p ≠ 2 := by
            rintro rfl
            obtain ⟨t, ht⟩ := hodd
            have : (2 : ℤ) ∣ (m : ℤ) := by
              have : (m : ℤ) = ((m : ℤ) - 2 * h) + 2 * h := by ring
              rw [this]; exact dvd_add h1 (dvd_mul_right 2 h)
            have : 2 ∣ m := Int.natCast_dvd_natCast.mp this
            omega
          have hp_dvd_2m : (p : ℤ) ∣ 2 * (m : ℤ) := by
            have : 2 * (m : ℤ) = ((m : ℤ) - 2 * h) + ((m : ℤ) - 2 * i) + ((m : ℤ) - 2 * j) + ((m : ℤ) - 2 * k) := by
              linarith
            rw [this]; exact dvd_add (dvd_add (dvd_add h1 h2) h3) h4
          have hcop : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr (fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
          have hp_dvd_m : (p : ℤ) ∣ (m : ℤ) := by
            have : p ∣ 2 * m := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp_dvd_2m)
            exact Int.natCast_dvd_natCast.mpr (hcop.dvd_of_dvd_mul_left this)
          have hdiv_coord : ∀ x : ℤ, (p : ℤ) ∣ (m : ℤ) - 2 * x → p ∣ x.natAbs := fun x hx => by
            have h2x : (p : ℤ) ∣ 2 * x := by
              have : 2 * x = (m : ℤ) - ((m : ℤ) - 2 * x) := by ring
              rw [this]; exact dvd_sub hp_dvd_m hx
            have h2x' : p ∣ 2 * x.natAbs := by
              have := Int.natCast_dvd.mp h2x
              rwa [Int.natAbs_mul] at this
            exact hcop.dvd_of_dvd_mul_left h2x'
          have hpg : p ∣ quadGcd (h, i, j, k) :=
            Nat.dvd_gcd (Nat.dvd_gcd (hdiv_coord h h1) (hdiv_coord i h2))
              (Nat.dvd_gcd (hdiv_coord j h3) (hdiv_coord k h4))
          change quadGcd (h, i, j, k) = 1 at hprim
          rw [hprim] at hpg
          exact hp.not_dvd_one hpg⟩⟩)
    ⟨?_, ?_⟩
  · rintro ⟨⟨h₁, i₁, j₁, k₁⟩, _, _⟩ ⟨⟨h₂, i₂, j₂, k₂⟩, _, _⟩ heq
    have hv := congrArg Subtype.val heq
    simp only [fwd, Prod.mk.injEq] at hv
    rcases hv with ⟨h1, h2, h3, h4⟩
    apply Subtype.ext
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  · rintro ⟨⟨h', i', j', k'⟩, ⟨hsum', hsq'⟩, hprim'⟩
    -- Show h', i', j', k' are all odd!
    have hall_odd : h' % 2 = 1 ∧ i' % 2 = 1 ∧ j' % 2 = 1 ∧ k' % 2 = 1 := by
      set a := h' + i' - j' - k'
      set b := h' - i' + j' - k'
      set c := h' - i' - j' + k'
      have habc : a ^ 2 + b ^ 2 + c ^ 2 = 12 * (m : ℤ) ^ 2 := by
        have h1 : a ^ 2 + b ^ 2 + c ^ 2 + (h' + i' + j' + k') ^ 2 = 4 * (h' ^ 2 + i' ^ 2 + j' ^ 2 + k' ^ 2) := by
          dsimp only [a, b, c]; ring
        rw [hsum', hsq'] at h1; push_cast at h1; linarith
      have hsq_mod4 : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := fun x => by
        have : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases this with hx | hx
        · left; have : x = 2 * (x / 2) := by omega
          rw [this]; ring_nf; omega
        · right; have : x = 2 * (x / 2) + 1 := by omega
          rw [this]; ring_nf; omega
      have h2_of : ∀ x : ℤ, x ^ 2 % 4 = 0 → x % 2 = 0 := fun x hx => by
        by_contra hne; have : x = 2 * (x / 2) + 1 := by omega
        rw [this] at hx; ring_nf at hx; omega
      have hx := hsq_mod4 a; have hy := hsq_mod4 b; have hz := hsq_mod4 c
      have ha2 : a % 2 = 0 := h2_of a (by omega)
      have hb2 : b % 2 = 0 := h2_of b (by omega)
      have hc2 : c % 2 = 0 := h2_of c (by omega)
      set a1 := a / 2; set b1 := b / 2; set c1 := c / 2
      have habc1 : a1 ^ 2 + b1 ^ 2 + c1 ^ 2 = 3 * (m : ℤ) ^ 2 := by
        have ha_eq2 : a = 2 * a1 := by omega
        have hb_eq2 : b = 2 * b1 := by omega
        have hc_eq2 : c = 2 * c1 := by omega
        rw [ha_eq2, hb_eq2, hc_eq2] at habc
        linarith
      have hsq_mod8 : ∀ x : ℤ, x % 2 = 1 → x ^ 2 % 8 = 1 := fun x hx => by
        have : x = 2 * (x / 2) + 1 := by omega
        have hq : (x / 2) % 2 = 0 ∨ (x / 2) % 2 = 1 := by omega
        rcases hq with h0 | h1
        · have : x = 4 * (x / 2 / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        · have : x = 4 * (x / 2 / 2) + 3 := by omega
          rw [this]; ring_nf; omega
      obtain ⟨t, ht⟩ := hodd
      have hm_odd : (m : ℤ) % 2 = 1 := by omega
      have hm2_8 : (3 * (m : ℤ) ^ 2) % 8 = 3 := by
        have := hsq_mod8 (m : ℤ) hm_odd; omega
      have ha1_odd : a1 % 2 = 1 := by
        have := hsq_mod4 a1; have := hsq_mod4 b1; have := hsq_mod4 c1
        by_contra hne
        have : a1 % 2 = 0 := by omega
        have : a1 ^ 2 % 4 = 0 := by
          have : a1 = 2 * (a1 / 2) := by omega
          rw [this]; ring_nf; omega
        omega
      have hb1_odd : b1 % 2 = 1 := by
        have := hsq_mod4 a1; have := hsq_mod4 b1; have := hsq_mod4 c1
        by_contra hne
        have : b1 % 2 = 0 := by omega
        have : b1 ^ 2 % 4 = 0 := by
          have : b1 = 2 * (b1 / 2) := by omega
          rw [this]; ring_nf; omega
        omega
      have hc1_odd : c1 % 2 = 1 := by
        have := hsq_mod4 a1; have := hsq_mod4 b1; have := hsq_mod4 c1
        by_contra hne
        have : c1 % 2 = 0 := by omega
        have : c1 ^ 2 % 4 = 0 := by
          have : c1 = 2 * (c1 / 2) := by omega
          rw [this]; ring_nf; omega
        omega
      have hh' : 2 * h' = (m : ℤ) + a1 + b1 + c1 := by
        have : 4 * h' = (h' + i' + j' + k') + a + b + c := by dsimp only [a, b, c]; ring
        rw [hsum'] at this; push_cast at this; omega
      have hi' : 2 * i' = (m : ℤ) + a1 - b1 - c1 := by
        have : 4 * i' = (h' + i' + j' + k') + a - b - c := by dsimp only [a, b, c]; ring
        rw [hsum'] at this; push_cast at this; omega
      have hj' : 2 * j' = (m : ℤ) - a1 + b1 - c1 := by
        have : 4 * j' = (h' + i' + j' + k') - a + b - c := by dsimp only [a, b, c]; ring
        rw [hsum'] at this; push_cast at this; omega
      have hk' : 2 * k' = (m : ℤ) - a1 - b1 + c1 := by
        have : 4 * k' = (h' + i' + j' + k') - a - b + c := by dsimp only [a, b, c]; ring
        rw [hsum'] at this; push_cast at this; omega
      -- All four of h', i', j', k' have the SAME parity!
      have hsame : h' % 2 = i' % 2 ∧ h' % 2 = j' % 2 ∧ h' % 2 = k' % 2 := by omega
      -- If they were all even, 2 | quadGcd = 1, contradiction!
      have hh_odd : h' % 2 = 1 := by
        by_contra hne
        have h2z : ∀ x : ℤ, x % 2 = 0 → 2 ∣ x.natAbs := fun x hx =>
          Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hx)
        have h2g : 2 ∣ quadGcd (h', i', j', k') :=
          Nat.dvd_gcd (Nat.dvd_gcd (h2z h' (by omega)) (h2z i' (by omega)))
            (Nat.dvd_gcd (h2z j' (by omega)) (h2z k' (by omega)))
        change quadGcd (h', i', j', k') = 1 at hprim'
        rw [hprim'] at h2g; omega
      omega
    obtain ⟨t, ht⟩ := hodd
    set h := ((m : ℤ) - h') / 2
    set i := ((m : ℤ) - i') / 2
    set j := ((m : ℤ) - j') / 2
    set k := ((m : ℤ) - k') / 2
    have hh_eq : (m : ℤ) - 2 * h = h' := by omega
    have hi_eq : (m : ℤ) - 2 * i = i' := by omega
    have hj_eq : (m : ℤ) - 2 * j = j' := by omega
    have hk_eq : (m : ℤ) - 2 * k = k' := by omega
    have hq : IsQuad m (h, i, j, k) := by
      refine ⟨?_, ?_⟩
      · push_cast at hsum'; linarith
      · push_cast at hsq'
        have h1 : h' ^ 2 + i' ^ 2 + j' ^ 2 + k' ^ 2 =
            4 * (m : ℤ) ^ 2 - 4 * (m : ℤ) * (h + i + j + k) + 4 * (h ^ 2 + i ^ 2 + j ^ 2 + k ^ 2) := by
          rw [← hh_eq, ← hi_eq, ← hj_eq, ← hk_eq]; ring
        have hsum : h + i + j + k = (m : ℤ) := by push_cast at hsum'; linarith
        rw [hsum, hsq'] at h1; linarith
    have hp : IsPrimitiveQuad (h, i, j, k) := by
      change quadGcd (h, i, j, k) = 1
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpc := quadGcd_dvd_coords (h, i, j, k)
      have h1 : (p : ℤ) ∣ h := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.1
      have h2 : (p : ℤ) ∣ i := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.2.1
      have h3 : (p : ℤ) ∣ j := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.2.2.1
      have h4 : (p : ℤ) ∣ k := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.2.2.2
      have hpm : (p : ℤ) ∣ (m : ℤ) := by
        rw [← hq.1]; exact dvd_add (dvd_add (dvd_add h1 h2) h3) h4
      have hdiv' : ∀ x x' : ℤ, (m : ℤ) - 2 * x = x' → (p : ℤ) ∣ x → p ∣ x'.natAbs := fun x x' hxx hx => by
        rw [← hxx]
        exact Int.natCast_dvd.mp (dvd_sub hpm (dvd_mul_of_dvd_right hx 2))
      have hpg : p ∣ quadGcd (h', i', j', k') :=
        Nat.dvd_gcd (Nat.dvd_gcd (hdiv' h h' hh_eq h1) (hdiv' i i' hi_eq h2))
          (Nat.dvd_gcd (hdiv' j j' hj_eq h3) (hdiv' k k' hk_eq h4))
      change quadGcd (h', i', j', k') = 1 at hprim'
      rw [hprim'] at hpg
      exact hp.not_dvd_one hpg
    refine ⟨⟨(h, i, j, k), hq, hp⟩, ?_⟩
    apply Subtype.ext
    dsimp only [fwd]
    exact Prod.ext hh_eq (Prod.ext hi_eq (Prod.ext hj_eq hk_eq))

/-! ## Section 2: Primitive quads ↔ primitive pure triples (for odd `n`) -/

private def tripleGcd (t : ℤ × ℤ × ℤ) : ℕ :=
  Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs

private abbrev PrimTripleSet (n : ℕ) :=
  {t : ℤ × ℤ × ℤ //
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 3 * (n : ℤ) ^ 2 ∧
    tripleGcd t = 1 ∧
    (t.1 + t.2.1 + t.2.2 + (n : ℤ)) % 4 = 0}

private lemma finite_primTripleSet (n : ℕ) : Finite (PrimTripleSet n) := by
  let B := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  let S := B ×ˢ (B ×ˢ B)
  refine Finite.of_injective (f := fun t : PrimTripleSet n => (⟨t.1, ?_⟩ : S)) ?_
  · rcases t with ⟨⟨a, b, c⟩, hsq, _, _⟩
    simp only [S, B, Finset.mem_product, Finset.mem_Icc]
    have hb : ∀ x : ℤ, x ^ 2 ≤ 4 * (n : ℤ) ^ 2 → -(2 * (n : ℤ)) ≤ x ∧ x ≤ 2 * (n : ℤ) := fun x hx => by
      constructor <;> nlinarith
    exact ⟨hb a (by nlinarith), hb b (by nlinarith), hb c (by nlinarith)⟩
  · intro t₁ t₂ h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)

private lemma primQuad_equiv_primTriple (n : ℕ) (hodd : Odd n) :
    pq n = Nat.card (PrimTripleSet n) := by
  change Nat.card (PrimQuadSet n) = Nat.card (PrimTripleSet n)
  obtain ⟨m, hm⟩ := hodd
  have hn_odd : (n : ℤ) % 2 = 1 := by omega
  apply Nat.card_congr
  let fwd : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ :=
    fun ⟨h, i, j, k⟩ => (h + i - j - k, h - i + j - k, h - i - j + k)
  refine Equiv.ofBijective
    (fun x : PrimQuadSet n =>
      ⟨fwd x.1,
       by
         rcases x with ⟨⟨h, i, j, k⟩, ⟨hsum, hsq⟩, hprim⟩
         dsimp only [fwd]
         set a := h + i - j - k
         set b := h - i + j - k
         set c := h - i - j + k
         have habc : a ^ 2 + b ^ 2 + c ^ 2 = 3 * (n : ℤ) ^ 2 := by
           have h1 : a ^ 2 + b ^ 2 + c ^ 2 + (h + i + j + k) ^ 2 = 4 * (h ^ 2 + i ^ 2 + j ^ 2 + k ^ 2) := by
             dsimp only [a, b, c]; ring
           rw [hsum, hsq] at h1; linarith
         have hmod4 : (a + b + c + (n : ℤ)) % 4 = 0 := by
           have : a + b + c + (n : ℤ) = 4 * h := by dsimp only [a, b, c]; linarith
           omega
         have hgcd : tripleGcd (a, b, c) = 1 := by
           by_contra hne
           obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
           have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.mpr (dvd_trans hpdvd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)))
           have hpb : (p : ℤ) ∣ b := Int.natCast_dvd.mpr (dvd_trans hpdvd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
           have hpc : (p : ℤ) ∣ c := Int.natCast_dvd.mpr (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))
           have hp_ne2 : p ≠ 2 := by
             rintro rfl
             have ha2 : a % 2 = 0 := Int.emod_eq_zero_of_dvd hpa
             have hb2 : b % 2 = 0 := Int.emod_eq_zero_of_dvd hpb
             have hc2 : c % 2 = 0 := Int.emod_eq_zero_of_dvd hpc
             have hsq2 : (a ^ 2 + b ^ 2 + c ^ 2) % 2 = 0 := by
               have ha' : a = 2 * (a / 2) := by omega
               have hb' : b = 2 * (b / 2) := by omega
               have hc' : c = 2 * (c / 2) := by omega
               have : a ^ 2 + b ^ 2 + c ^ 2 = 4 * ((a / 2) ^ 2 + (b / 2) ^ 2 + (c / 2) ^ 2) := by
                 conv_lhs => rw [ha', hb', hc']
                 ring
               omega
             rw [habc] at hsq2
             have : (n : ℤ) = 2 * (m : ℤ) + 1 := by omega
             rw [this] at hsq2; ring_nf at hsq2; omega
           have hp_dvd_3n2 : (p : ℤ) ∣ 3 * (n : ℤ) ^ 2 := by
             rw [← habc]
             exact dvd_add (dvd_add (by rw [sq]; exact dvd_mul_of_dvd_left hpa a)
               (by rw [sq]; exact dvd_mul_of_dvd_left hpb b))
               (by rw [sq]; exact dvd_mul_of_dvd_left hpc c)
           have hp_dvd_n : (p : ℤ) ∣ (n : ℤ) := by
             by_cases hp3 : p = 3
             · subst hp3
               have h9 : (9 : ℤ) ∣ 3 * (n : ℤ) ^ 2 := by
                 rw [← habc]
                 obtain ⟨a', ha'⟩ := hpa; obtain ⟨b', hb'⟩ := hpb; obtain ⟨c', hc'⟩ := hpc
                 exact ⟨a' ^ 2 + b' ^ 2 + c' ^ 2, by rw [ha', hb', hc']; ring⟩
               have h3n2 : (3 : ℤ) ∣ (n : ℤ) ^ 2 := by
                 obtain ⟨q, hq⟩ := h9; exact ⟨q, by linarith⟩
               have h3n2_nat : 3 ∣ n ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h3n2)
               exact Int.natCast_dvd_natCast.mpr (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3n2_nat)
             · have hcop3 : Nat.Coprime p 3 :=
                 hp.coprime_iff_not_dvd.mpr (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
               have hp_dvd_3n2_nat : p ∣ 3 * n ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp_dvd_3n2)
               have hp_dvd_n2 : p ∣ n ^ 2 := hcop3.dvd_of_dvd_mul_left hp_dvd_3n2_nat
               exact Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow hp_dvd_n2)
           have hcop4 : Nat.Coprime p 4 := by
             have hcop2 : Nat.Coprime p 2 :=
               hp.coprime_iff_not_dvd.mpr (fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
             exact (show 4 = 2 * 2 by norm_num) ▸ hcop2.mul_right hcop2
           have hdiv_4 : ∀ x : ℤ, (p : ℤ) ∣ 4 * x → p ∣ x.natAbs := fun x hx => by
             have hx' : p ∣ 4 * x.natAbs := by
               have := Int.natCast_dvd.mp hx; rwa [Int.natAbs_mul] at this
             exact hcop4.dvd_of_dvd_mul_left hx'
           have h4h : (p : ℤ) ∣ 4 * h := by
             have : 4 * h = (n : ℤ) + a + b + c := by dsimp only [a, b, c]; linarith
             rw [this]; exact dvd_add (dvd_add (dvd_add hp_dvd_n hpa) hpb) hpc
           have h4i : (p : ℤ) ∣ 4 * i := by
             have : 4 * i = (n : ℤ) + a - b - c := by dsimp only [a, b, c]; linarith
             rw [this]; exact dvd_sub (dvd_sub (dvd_add hp_dvd_n hpa) hpb) hpc
           have h4j : (p : ℤ) ∣ 4 * j := by
             have : 4 * j = (n : ℤ) - a + b - c := by dsimp only [a, b, c]; linarith
             rw [this]; exact dvd_sub (dvd_add (dvd_sub hp_dvd_n hpa) hpb) hpc
           have h4k : (p : ℤ) ∣ 4 * k := by
             have : 4 * k = (n : ℤ) - a - b + c := by dsimp only [a, b, c]; linarith
             rw [this]; exact dvd_add (dvd_sub (dvd_sub hp_dvd_n hpa) hpb) hpc
           have hpg : p ∣ quadGcd (h, i, j, k) :=
             Nat.dvd_gcd (Nat.dvd_gcd (hdiv_4 h h4h) (hdiv_4 i h4i))
               (Nat.dvd_gcd (hdiv_4 j h4j) (hdiv_4 k h4k))
           change quadGcd (h, i, j, k) = 1 at hprim
           rw [hprim] at hpg
           exact hp.not_dvd_one hpg
         exact ⟨habc, hgcd, hmod4⟩⟩)
    ⟨?_, ?_⟩
  · rintro ⟨⟨h₁, i₁, j₁, k₁⟩, ⟨hs₁, _⟩, _⟩ ⟨⟨h₂, i₂, j₂, k₂⟩, ⟨hs₂, _⟩, _⟩ heq
    have hv := congrArg Subtype.val heq
    simp only [fwd, Prod.mk.injEq] at hv
    rcases hv with ⟨h1, h2, h3⟩
    apply Subtype.ext
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  · rintro ⟨⟨a, b, c⟩, habc, hgcd, hmod4⟩
    dsimp only at habc hmod4
    -- Since n is odd, 3*n^2 ≡ 3 (mod 4), so a, b, c are all odd!
    have hsq_mod4 : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := fun x => by
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with hx | hx
      · left; have : x = 2 * (x / 2) := by omega
        rw [this]; ring_nf; omega
      · right; have : x = 2 * (x / 2) + 1 := by omega
        rw [this]; ring_nf; omega
    have h3n2_mod4 : (3 * (n : ℤ) ^ 2) % 4 = 3 := by
      have : (n : ℤ) = 2 * (m : ℤ) + 1 := by omega
      rw [this]; ring_nf; omega
    have hodd_of : ∀ x : ℤ, x ^ 2 % 4 = 1 → x % 2 = 1 := fun x hx => by
      by_contra hne; have : x = 2 * (x / 2) := by omega
      rw [this] at hx; ring_nf at hx; omega
    have ha_s := hsq_mod4 a; have hb_s := hsq_mod4 b; have hc_s := hsq_mod4 c
    have ha_odd : a % 2 = 1 := hodd_of a (by omega)
    have hb_odd : b % 2 = 1 := hodd_of b (by omega)
    have hc_odd : c % 2 = 1 := hodd_of c (by omega)
    set h := ((n : ℤ) + a + b + c) / 4
    set i := ((n : ℤ) + a - b - c) / 4
    set j := ((n : ℤ) - a + b - c) / 4
    set k := ((n : ℤ) - a - b + c) / 4
    have hh4 : 4 * h = (n : ℤ) + a + b + c := by omega
    have hi4 : 4 * i = (n : ℤ) + a - b - c := by omega
    have hj4 : 4 * j = (n : ℤ) - a + b - c := by omega
    have hk4 : 4 * k = (n : ℤ) - a - b + c := by omega
    have hq : IsQuad n (h, i, j, k) := by
      refine ⟨by linarith, ?_⟩
      have h1 : (4 * h) ^ 2 + (4 * i) ^ 2 + (4 * j) ^ 2 + (4 * k) ^ 2 =
          4 * ((n : ℤ) ^ 2 + a ^ 2 + b ^ 2 + c ^ 2) := by
        rw [hh4, hi4, hj4, hk4]; ring
      have h2 : a ^ 2 + b ^ 2 + c ^ 2 = 3 * (n : ℤ) ^ 2 := habc
      linarith
    have hp : IsPrimitiveQuad (h, i, j, k) := by
      change quadGcd (h, i, j, k) = 1
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpc := quadGcd_dvd_coords (h, i, j, k)
      have h1 : (p : ℤ) ∣ h := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.1
      have h2 : (p : ℤ) ∣ i := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.2.1
      have h3 : (p : ℤ) ∣ j := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.2.2.1
      have h4 : (p : ℤ) ∣ k := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) hpc.2.2.2
      have ha_eq : a = h + i - j - k := by linarith
      have hb_eq : b = h - i + j - k := by linarith
      have hc_eq : c = h - i - j + k := by linarith
      have hpa : p ∣ a.natAbs := Int.natCast_dvd.mp (by rw [ha_eq]; exact dvd_sub (dvd_sub (dvd_add h1 h2) h3) h4)
      have hpb : p ∣ b.natAbs := Int.natCast_dvd.mp (by rw [hb_eq]; exact dvd_sub (dvd_add (dvd_sub h1 h2) h3) h4)
      have hpc' : p ∣ c.natAbs := Int.natCast_dvd.mp (by rw [hc_eq]; exact dvd_add (dvd_sub (dvd_sub h1 h2) h3) h4)
      have hpg : p ∣ tripleGcd (a, b, c) := Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) hpc'
      rw [hgcd] at hpg; exact hp.not_dvd_one hpg
    refine ⟨⟨(h, i, j, k), hq, hp⟩, ?_⟩
    apply Subtype.ext
    dsimp only [fwd]
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

/-! ## Section 3: Hurwitz quaternion ring `Hurw` and Euclidean division -/

/-- Hurwitz integers represented in half-coordinates `(x0, x1, x2, x3)` meaning
`(x0 + x1*i + x2*j + x3*k) / 2`, with all four coordinates having the same parity. -/
private structure Hurw where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  h01 : x0 % 2 = x1 % 2
  h02 : x0 % 2 = x2 % 2
  h03 : x0 % 2 = x3 % 2

private lemma Hurw.ext' {a b : Hurw} (h0 : a.x0 = b.x0) (h1 : a.x1 = b.x1)
    (h2 : a.x2 = b.x2) (h3 : a.x3 = b.x3) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨h0, h1, h2, h3⟩

private instance : DecidableEq Hurw := fun a b =>
  decidable_of_iff (a.x0 = b.x0 ∧ a.x1 = b.x1 ∧ a.x2 = b.x2 ∧ a.x3 = b.x3)
    ⟨fun ⟨h0, h1, h2, h3⟩ => Hurw.ext' h0 h1 h2 h3, fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

private def Hurw.zero : Hurw := ⟨0, 0, 0, 0, rfl, rfl, rfl⟩
private def Hurw.one : Hurw := ⟨2, 0, 0, 0, rfl, rfl, rfl⟩
private def Hurw.ofInt (n : ℤ) : Hurw := ⟨2 * n, 0, 0, 0, by omega, by omega, by omega⟩
private def Hurw.u : Hurw := ⟨0, 2, 2, 2, rfl, rfl, rfl⟩

private def Hurw.add (a b : Hurw) : Hurw :=
  ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3,
   by have := a.h01; have := b.h01; omega,
   by have := a.h02; have := b.h02; omega,
   by have := a.h03; have := b.h03; omega⟩

private def Hurw.neg (a : Hurw) : Hurw :=
  ⟨-a.x0, -a.x1, -a.x2, -a.x3,
   by have := a.h01; omega,
   by have := a.h02; omega,
   by have := a.h03; omega⟩

private def Hurw.sub (a b : Hurw) : Hurw := a.add b.neg

private def Hurw.conj (a : Hurw) : Hurw :=
  ⟨a.x0, -a.x1, -a.x2, -a.x3,
   by have := a.h01; omega,
   by have := a.h02; omega,
   by have := a.h03; omega⟩

private lemma hurw_mul_parity (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ)
    (ha1 : a0 % 2 = a1 % 2) (ha2 : a0 % 2 = a2 % 2) (ha3 : a0 % 2 = a3 % 2)
    (hb1 : b0 % 2 = b1 % 2) (hb2 : b0 % 2 = b2 % 2) (hb3 : b0 % 2 = b3 % 2) :
    let c0 := a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3
    let c1 := a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2
    let c2 := a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1
    let c3 := a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0
    c0 % 2 = 0 ∧ c1 % 2 = 0 ∧ c2 % 2 = 0 ∧ c3 % 2 = 0 ∧
    (c0 / 2) % 2 = (c1 / 2) % 2 ∧ (c0 / 2) % 2 = (c2 / 2) % 2 ∧ (c0 / 2) % 2 = (c3 / 2) % 2 := by
  have ha : a0 % 2 = 0 ∨ a0 % 2 = 1 := by omega
  have hb : b0 % 2 = 0 ∨ b0 % 2 = 1 := by omega
  dsimp only
  rcases ha with ha0 | ha0 <;> rcases hb with hb0 | hb0
  · set p0 := a0 / 2; set p1 := a1 / 2; set p2 := a2 / 2; set p3 := a3 / 2
    set q0 := b0 / 2; set q1 := b1 / 2; set q2 := b2 / 2; set q3 := b3 / 2
    have h0e : a0 = 2 * p0 := by omega
    have h1e : a1 = 2 * p1 := by omega
    have h2e : a2 = 2 * p2 := by omega
    have h3e : a3 = 2 * p3 := by omega
    have k0e : b0 = 2 * q0 := by omega
    have k1e : b1 = 2 * q1 := by omega
    have k2e : b2 = 2 * q2 := by omega
    have k3e : b3 = 2 * q3 := by omega
    rw [h0e, h1e, h2e, h3e, k0e, k1e, k2e, k3e]
    have e0 : 2 * p0 * (2 * q0) - 2 * p1 * (2 * q1) - 2 * p2 * (2 * q2) - 2 * p3 * (2 * q3) =
        4 * (p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3) := by ring
    have e1 : 2 * p0 * (2 * q1) + 2 * p1 * (2 * q0) + 2 * p2 * (2 * q3) - 2 * p3 * (2 * q2) =
        4 * (p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2) := by ring
    have e2 : 2 * p0 * (2 * q2) - 2 * p1 * (2 * q3) + 2 * p2 * (2 * q0) + 2 * p3 * (2 * q1) =
        4 * (p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1) := by ring
    have e3 : 2 * p0 * (2 * q3) + 2 * p1 * (2 * q2) - 2 * p2 * (2 * q1) + 2 * p3 * (2 * q0) =
        4 * (p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0) := by ring
    omega
  · set p0 := a0 / 2; set p1 := a1 / 2; set p2 := a2 / 2; set p3 := a3 / 2
    set q0 := b0 / 2; set q1 := b1 / 2; set q2 := b2 / 2; set q3 := b3 / 2
    have h0e : a0 = 2 * p0 := by omega
    have h1e : a1 = 2 * p1 := by omega
    have h2e : a2 = 2 * p2 := by omega
    have h3e : a3 = 2 * p3 := by omega
    have k0e : b0 = 2 * q0 + 1 := by omega
    have k1e : b1 = 2 * q1 + 1 := by omega
    have k2e : b2 = 2 * q2 + 1 := by omega
    have k3e : b3 = 2 * q3 + 1 := by omega
    rw [h0e, h1e, h2e, h3e, k0e, k1e, k2e, k3e]
    have e0 : 2 * p0 * (2 * q0 + 1) - 2 * p1 * (2 * q1 + 1) - 2 * p2 * (2 * q2 + 1) - 2 * p3 * (2 * q3 + 1) =
        2 * (2 * (p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3) + (p0 - p1 - p2 - p3)) := by ring
    have e1 : 2 * p0 * (2 * q1 + 1) + 2 * p1 * (2 * q0 + 1) + 2 * p2 * (2 * q3 + 1) - 2 * p3 * (2 * q2 + 1) =
        2 * (2 * (p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2) + (p0 + p1 + p2 - p3)) := by ring
    have e2 : 2 * p0 * (2 * q2 + 1) - 2 * p1 * (2 * q3 + 1) + 2 * p2 * (2 * q0 + 1) + 2 * p3 * (2 * q1 + 1) =
        2 * (2 * (p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1) + (p0 - p1 + p2 + p3)) := by ring
    have e3 : 2 * p0 * (2 * q3 + 1) + 2 * p1 * (2 * q2 + 1) - 2 * p2 * (2 * q1 + 1) + 2 * p3 * (2 * q0 + 1) =
        2 * (2 * (p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0) + (p0 + p1 - p2 + p3)) := by ring
    omega
  · set p0 := a0 / 2; set p1 := a1 / 2; set p2 := a2 / 2; set p3 := a3 / 2
    set q0 := b0 / 2; set q1 := b1 / 2; set q2 := b2 / 2; set q3 := b3 / 2
    have h0e : a0 = 2 * p0 + 1 := by omega
    have h1e : a1 = 2 * p1 + 1 := by omega
    have h2e : a2 = 2 * p2 + 1 := by omega
    have h3e : a3 = 2 * p3 + 1 := by omega
    have k0e : b0 = 2 * q0 := by omega
    have k1e : b1 = 2 * q1 := by omega
    have k2e : b2 = 2 * q2 := by omega
    have k3e : b3 = 2 * q3 := by omega
    rw [h0e, h1e, h2e, h3e, k0e, k1e, k2e, k3e]
    have e0 : (2 * p0 + 1) * (2 * q0) - (2 * p1 + 1) * (2 * q1) - (2 * p2 + 1) * (2 * q2) - (2 * p3 + 1) * (2 * q3) =
        2 * (2 * (p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3) + (q0 - q1 - q2 - q3)) := by ring
    have e1 : (2 * p0 + 1) * (2 * q1) + (2 * p1 + 1) * (2 * q0) + (2 * p2 + 1) * (2 * q3) - (2 * p3 + 1) * (2 * q2) =
        2 * (2 * (p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2) + (q1 + q0 + q3 - q2)) := by ring
    have e2 : (2 * p0 + 1) * (2 * q2) - (2 * p1 + 1) * (2 * q3) + (2 * p2 + 1) * (2 * q0) + (2 * p3 + 1) * (2 * q1) =
        2 * (2 * (p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1) + (q2 - q3 + q0 + q1)) := by ring
    have e3 : (2 * p0 + 1) * (2 * q3) + (2 * p1 + 1) * (2 * q2) - (2 * p2 + 1) * (2 * q1) + (2 * p3 + 1) * (2 * q0) =
        2 * (2 * (p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0) + (q3 + q2 - q1 + q0)) := by ring
    omega
  · set p0 := a0 / 2; set p1 := a1 / 2; set p2 := a2 / 2; set p3 := a3 / 2
    set q0 := b0 / 2; set q1 := b1 / 2; set q2 := b2 / 2; set q3 := b3 / 2
    have h0e : a0 = 2 * p0 + 1 := by omega
    have h1e : a1 = 2 * p1 + 1 := by omega
    have h2e : a2 = 2 * p2 + 1 := by omega
    have h3e : a3 = 2 * p3 + 1 := by omega
    have k0e : b0 = 2 * q0 + 1 := by omega
    have k1e : b1 = 2 * q1 + 1 := by omega
    have k2e : b2 = 2 * q2 + 1 := by omega
    have k3e : b3 = 2 * q3 + 1 := by omega
    rw [h0e, h1e, h2e, h3e, k0e, k1e, k2e, k3e]
    have e0 : (2 * p0 + 1) * (2 * q0 + 1) - (2 * p1 + 1) * (2 * q1 + 1) - (2 * p2 + 1) * (2 * q2 + 1) - (2 * p3 + 1) * (2 * q3 + 1) =
        2 * (2 * (p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3) + (p0 + q0 - p1 - q1 - p2 - q2 - p3 - q3 - 1)) := by ring
    have e1 : (2 * p0 + 1) * (2 * q1 + 1) + (2 * p1 + 1) * (2 * q0 + 1) + (2 * p2 + 1) * (2 * q3 + 1) - (2 * p3 + 1) * (2 * q2 + 1) =
        2 * (2 * (p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2) + (p0 + q1 + p1 + q0 + p2 + q3 - p3 - q2 + 1)) := by ring
    have e2 : (2 * p0 + 1) * (2 * q2 + 1) - (2 * p1 + 1) * (2 * q3 + 1) + (2 * p2 + 1) * (2 * q0 + 1) + (2 * p3 + 1) * (2 * q1 + 1) =
        2 * (2 * (p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1) + (p0 + q2 - p1 - q3 + p2 + q0 + p3 + q1 + 1)) := by ring
    have e3 : (2 * p0 + 1) * (2 * q3 + 1) + (2 * p1 + 1) * (2 * q2 + 1) - (2 * p2 + 1) * (2 * q1 + 1) + (2 * p3 + 1) * (2 * q0 + 1) =
        2 * (2 * (p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0) + (p0 + q3 + p1 + q2 - p2 - q1 + p3 + q0 + 1)) := by ring
    omega

private def Hurw.mul (a b : Hurw) : Hurw :=
  have hp := hurw_mul_parity a.x0 a.x1 a.x2 a.x3 b.x0 b.x1 b.x2 b.x3 a.h01 a.h02 a.h03 b.h01 b.h02 b.h03
  ⟨(a.x0 * b.x0 - a.x1 * b.x1 - a.x2 * b.x2 - a.x3 * b.x3) / 2,
   (a.x0 * b.x1 + a.x1 * b.x0 + a.x2 * b.x3 - a.x3 * b.x2) / 2,
   (a.x0 * b.x2 - a.x1 * b.x3 + a.x2 * b.x0 + a.x3 * b.x1) / 2,
   (a.x0 * b.x3 + a.x1 * b.x2 - a.x2 * b.x1 + a.x3 * b.x0) / 2,
   hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩

private lemma Hurw.two_mul_coords (a b : Hurw) :
    2 * (a.mul b).x0 = a.x0 * b.x0 - a.x1 * b.x1 - a.x2 * b.x2 - a.x3 * b.x3 ∧
    2 * (a.mul b).x1 = a.x0 * b.x1 + a.x1 * b.x0 + a.x2 * b.x3 - a.x3 * b.x2 ∧
    2 * (a.mul b).x2 = a.x0 * b.x2 - a.x1 * b.x3 + a.x2 * b.x0 + a.x3 * b.x1 ∧
    2 * (a.mul b).x3 = a.x0 * b.x3 + a.x1 * b.x2 - a.x2 * b.x1 + a.x3 * b.x0 := by
  have hp := hurw_mul_parity a.x0 a.x1 a.x2 a.x3 b.x0 b.x1 b.x2 b.x3 a.h01 a.h02 a.h03 b.h01 b.h02 b.h03
  dsimp only [Hurw.mul]
  exact ⟨by omega, by omega, by omega, by omega⟩

private def Hurw.normZ (a : Hurw) : ℤ :=
  (a.x0 ^ 2 + a.x1 ^ 2 + a.x2 ^ 2 + a.x3 ^ 2) / 4

private def Hurw.norm (a : Hurw) : ℕ := a.normZ.toNat

private lemma Hurw.four_mul_normZ (a : Hurw) :
    4 * a.normZ = a.x0 ^ 2 + a.x1 ^ 2 + a.x2 ^ 2 + a.x3 ^ 2 := by
  have h1 := a.h01; have h2 := a.h02; have h3 := a.h03
  have ha : a.x0 % 2 = 0 ∨ a.x0 % 2 = 1 := by omega
  have hmod4 : (a.x0 ^ 2 + a.x1 ^ 2 + a.x2 ^ 2 + a.x3 ^ 2) % 4 = 0 := by
    rcases ha with h0 | h0
    · set p0 := a.x0 / 2; set p1 := a.x1 / 2; set p2 := a.x2 / 2; set p3 := a.x3 / 2
      have : a.x0 = 2 * p0 := by omega
      have : a.x1 = 2 * p1 := by omega
      have : a.x2 = 2 * p2 := by omega
      have : a.x3 = 2 * p3 := by omega
      have : a.x0 ^ 2 + a.x1 ^ 2 + a.x2 ^ 2 + a.x3 ^ 2 = 4 * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2) := by
        rw [‹a.x0 = _›, ‹a.x1 = _›, ‹a.x2 = _›, ‹a.x3 = _›]; ring
      omega
    · set p0 := a.x0 / 2; set p1 := a.x1 / 2; set p2 := a.x2 / 2; set p3 := a.x3 / 2
      have : a.x0 = 2 * p0 + 1 := by omega
      have : a.x1 = 2 * p1 + 1 := by omega
      have : a.x2 = 2 * p2 + 1 := by omega
      have : a.x3 = 2 * p3 + 1 := by omega
      have : a.x0 ^ 2 + a.x1 ^ 2 + a.x2 ^ 2 + a.x3 ^ 2 =
          4 * (p0 ^ 2 + p0 + p1 ^ 2 + p1 + p2 ^ 2 + p2 + p3 ^ 2 + p3 + 1) := by
        rw [‹a.x0 = _›, ‹a.x1 = _›, ‹a.x2 = _›, ‹a.x3 = _›]; ring
      omega
  dsimp only [Hurw.normZ]
  omega

private lemma Hurw.normZ_nonneg (a : Hurw) : 0 ≤ a.normZ := by
  have := a.four_mul_normZ; nlinarith

private lemma Hurw.coe_norm (a : Hurw) : (a.norm : ℤ) = a.normZ :=
  Int.toNat_of_nonneg a.normZ_nonneg

private lemma Hurw.norm_eq_zero_iff (a : Hurw) : a.norm = 0 ↔ a = Hurw.zero := by
  constructor
  · intro h
    have h4 := a.four_mul_normZ
    have hz : a.normZ = 0 := by have := a.coe_norm; omega
    rw [hz] at h4
    exact Hurw.ext' (by change a.x0 = 0; nlinarith) (by change a.x1 = 0; nlinarith)
      (by change a.x2 = 0; nlinarith) (by change a.x3 = 0; nlinarith)
  · rintro rfl; rfl

private instance : Zero Hurw := ⟨Hurw.zero⟩
private instance : One Hurw := ⟨Hurw.one⟩
private instance : Add Hurw := ⟨Hurw.add⟩
private instance : Neg Hurw := ⟨Hurw.neg⟩
private instance : Sub Hurw := ⟨Hurw.sub⟩
private instance : Mul Hurw := ⟨Hurw.mul⟩

private instance : Ring Hurw where
  add := Hurw.add
  zero := Hurw.zero
  neg := Hurw.neg
  sub := Hurw.sub
  mul := Hurw.mul
  one := Hurw.one
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    change (a.add b).add c = a.add (b.add c)
    exact Hurw.ext' (by dsimp [Hurw.add]; ring) (by dsimp [Hurw.add]; ring)
      (by dsimp [Hurw.add]; ring) (by dsimp [Hurw.add]; ring)
  zero_add a := by
    change Hurw.zero.add a = a
    exact Hurw.ext' (by dsimp [Hurw.add, Hurw.zero]; ring) (by dsimp [Hurw.add, Hurw.zero]; ring)
      (by dsimp [Hurw.add, Hurw.zero]; ring) (by dsimp [Hurw.add, Hurw.zero]; ring)
  add_zero a := by
    change a.add Hurw.zero = a
    exact Hurw.ext' (by dsimp [Hurw.add, Hurw.zero]; ring) (by dsimp [Hurw.add, Hurw.zero]; ring)
      (by dsimp [Hurw.add, Hurw.zero]; ring) (by dsimp [Hurw.add, Hurw.zero]; ring)
  add_comm a b := by
    change a.add b = b.add a
    exact Hurw.ext' (by dsimp [Hurw.add]; ring) (by dsimp [Hurw.add]; ring)
      (by dsimp [Hurw.add]; ring) (by dsimp [Hurw.add]; ring)
  neg_add_cancel a := by
    change a.neg.add a = Hurw.zero
    exact Hurw.ext' (by dsimp [Hurw.add, Hurw.neg, Hurw.zero]; ring)
      (by dsimp [Hurw.add, Hurw.neg, Hurw.zero]; ring)
      (by dsimp [Hurw.add, Hurw.neg, Hurw.zero]; ring)
      (by dsimp [Hurw.add, Hurw.neg, Hurw.zero]; ring)
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by
    change (a.mul b).mul c = a.mul (b.mul c)
    have hab := Hurw.two_mul_coords a b
    have hbc := Hurw.two_mul_coords b c
    have hl := Hurw.two_mul_coords (a.mul b) c
    have hr := Hurw.two_mul_coords a (b.mul c)
    have h0 : 4 * ((a.mul b).mul c).x0 = 4 * (a.mul (b.mul c)).x0 := by
      calc 4 * ((a.mul b).mul c).x0 = 2 * (2 * ((a.mul b).mul c).x0) := by ring
        _ = (2 * (a.mul b).x0) * c.x0 - (2 * (a.mul b).x1) * c.x1 - (2 * (a.mul b).x2) * c.x2 - (2 * (a.mul b).x3) * c.x3 := by rw [hl.1]; ring
        _ = a.x0 * (2 * (b.mul c).x0) - a.x1 * (2 * (b.mul c).x1) - a.x2 * (2 * (b.mul c).x2) - a.x3 * (2 * (b.mul c).x3) := by rw [hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2]; ring
        _ = 4 * (a.mul (b.mul c)).x0 := by have := hr.1; linarith
    have h1 : 4 * ((a.mul b).mul c).x1 = 4 * (a.mul (b.mul c)).x1 := by
      calc 4 * ((a.mul b).mul c).x1 = 2 * (2 * ((a.mul b).mul c).x1) := by ring
        _ = (2 * (a.mul b).x0) * c.x1 + (2 * (a.mul b).x1) * c.x0 + (2 * (a.mul b).x2) * c.x3 - (2 * (a.mul b).x3) * c.x2 := by rw [hl.2.1]; ring
        _ = a.x0 * (2 * (b.mul c).x1) + a.x1 * (2 * (b.mul c).x0) + a.x2 * (2 * (b.mul c).x3) - a.x3 * (2 * (b.mul c).x2) := by rw [hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2]; ring
        _ = 4 * (a.mul (b.mul c)).x1 := by have := hr.2.1; linarith
    have h2 : 4 * ((a.mul b).mul c).x2 = 4 * (a.mul (b.mul c)).x2 := by
      calc 4 * ((a.mul b).mul c).x2 = 2 * (2 * ((a.mul b).mul c).x2) := by ring
        _ = (2 * (a.mul b).x0) * c.x2 - (2 * (a.mul b).x1) * c.x3 + (2 * (a.mul b).x2) * c.x0 + (2 * (a.mul b).x3) * c.x1 := by rw [hl.2.2.1]; ring
        _ = a.x0 * (2 * (b.mul c).x2) - a.x1 * (2 * (b.mul c).x3) + a.x2 * (2 * (b.mul c).x0) + a.x3 * (2 * (b.mul c).x1) := by rw [hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2]; ring
        _ = 4 * (a.mul (b.mul c)).x2 := by have := hr.2.2.1; linarith
    have h3 : 4 * ((a.mul b).mul c).x3 = 4 * (a.mul (b.mul c)).x3 := by
      calc 4 * ((a.mul b).mul c).x3 = 2 * (2 * ((a.mul b).mul c).x3) := by ring
        _ = (2 * (a.mul b).x0) * c.x3 + (2 * (a.mul b).x1) * c.x2 - (2 * (a.mul b).x2) * c.x1 + (2 * (a.mul b).x3) * c.x0 := by rw [hl.2.2.2]; ring
        _ = a.x0 * (2 * (b.mul c).x3) + a.x1 * (2 * (b.mul c).x2) - a.x2 * (2 * (b.mul c).x1) + a.x3 * (2 * (b.mul c).x0) := by rw [hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2]; ring
        _ = 4 * (a.mul (b.mul c)).x3 := by have := hr.2.2.2; linarith
    exact Hurw.ext' (by linarith) (by linarith) (by linarith) (by linarith)
  one_mul a := by
    change Hurw.one.mul a = a
    have ⟨h0, h1, h2, h3⟩ := Hurw.two_mul_coords Hurw.one a
    change 2 * (Hurw.one.mul a).x0 = 2 * a.x0 - 0 * a.x1 - 0 * a.x2 - 0 * a.x3 at h0
    change 2 * (Hurw.one.mul a).x1 = 2 * a.x1 + 0 * a.x0 + 0 * a.x3 - 0 * a.x2 at h1
    change 2 * (Hurw.one.mul a).x2 = 2 * a.x2 - 0 * a.x3 + 0 * a.x0 + 0 * a.x1 at h2
    change 2 * (Hurw.one.mul a).x3 = 2 * a.x3 + 0 * a.x2 - 0 * a.x1 + 0 * a.x0 at h3
    exact Hurw.ext' (by linarith) (by linarith) (by linarith) (by linarith)
  mul_one a := by
    change a.mul Hurw.one = a
    have ⟨h0, h1, h2, h3⟩ := Hurw.two_mul_coords a Hurw.one
    change 2 * (a.mul Hurw.one).x0 = a.x0 * 2 - a.x1 * 0 - a.x2 * 0 - a.x3 * 0 at h0
    change 2 * (a.mul Hurw.one).x1 = a.x0 * 0 + a.x1 * 2 + a.x2 * 0 - a.x3 * 0 at h1
    change 2 * (a.mul Hurw.one).x2 = a.x0 * 0 - a.x1 * 0 + a.x2 * 2 + a.x3 * 0 at h2
    change 2 * (a.mul Hurw.one).x3 = a.x0 * 0 + a.x1 * 0 - a.x2 * 0 + a.x3 * 2 at h3
    exact Hurw.ext' (by linarith) (by linarith) (by linarith) (by linarith)
  left_distrib a b c := by
    change a.mul (b.add c) = (a.mul b).add (a.mul c)
    have ⟨h10, h11, h12, h13⟩ := Hurw.two_mul_coords a (b.add c)
    have ⟨h20, h21, h22, h23⟩ := Hurw.two_mul_coords a b
    have ⟨h30, h31, h32, h33⟩ := Hurw.two_mul_coords a c
    change 2 * (a.mul (b.add c)).x0 = a.x0 * (b.x0 + c.x0) - a.x1 * (b.x1 + c.x1) - a.x2 * (b.x2 + c.x2) - a.x3 * (b.x3 + c.x3) at h10
    change 2 * (a.mul (b.add c)).x1 = a.x0 * (b.x1 + c.x1) + a.x1 * (b.x0 + c.x0) + a.x2 * (b.x3 + c.x3) - a.x3 * (b.x2 + c.x2) at h11
    change 2 * (a.mul (b.add c)).x2 = a.x0 * (b.x2 + c.x2) - a.x1 * (b.x3 + c.x3) + a.x2 * (b.x0 + c.x0) + a.x3 * (b.x1 + c.x1) at h12
    change 2 * (a.mul (b.add c)).x3 = a.x0 * (b.x3 + c.x3) + a.x1 * (b.x2 + c.x2) - a.x2 * (b.x1 + c.x1) + a.x3 * (b.x0 + c.x0) at h13
    exact Hurw.ext'
      (by change (a.mul (b.add c)).x0 = (a.mul b).x0 + (a.mul c).x0; linarith)
      (by change (a.mul (b.add c)).x1 = (a.mul b).x1 + (a.mul c).x1; linarith)
      (by change (a.mul (b.add c)).x2 = (a.mul b).x2 + (a.mul c).x2; linarith)
      (by change (a.mul (b.add c)).x3 = (a.mul b).x3 + (a.mul c).x3; linarith)
  right_distrib a b c := by
    change (a.add b).mul c = (a.mul c).add (b.mul c)
    have ⟨h10, h11, h12, h13⟩ := Hurw.two_mul_coords (a.add b) c
    have ⟨h20, h21, h22, h23⟩ := Hurw.two_mul_coords a c
    have ⟨h30, h31, h32, h33⟩ := Hurw.two_mul_coords b c
    change 2 * ((a.add b).mul c).x0 = (a.x0 + b.x0) * c.x0 - (a.x1 + b.x1) * c.x1 - (a.x2 + b.x2) * c.x2 - (a.x3 + b.x3) * c.x3 at h10
    change 2 * ((a.add b).mul c).x1 = (a.x0 + b.x0) * c.x1 + (a.x1 + b.x1) * c.x0 + (a.x2 + b.x2) * c.x3 - (a.x3 + b.x3) * c.x2 at h11
    change 2 * ((a.add b).mul c).x2 = (a.x0 + b.x0) * c.x2 - (a.x1 + b.x1) * c.x3 + (a.x2 + b.x2) * c.x0 + (a.x3 + b.x3) * c.x1 at h12
    change 2 * ((a.add b).mul c).x3 = (a.x0 + b.x0) * c.x3 + (a.x1 + b.x1) * c.x2 - (a.x2 + b.x2) * c.x1 + (a.x3 + b.x3) * c.x0 at h13
    exact Hurw.ext'
      (by change ((a.add b).mul c).x0 = (a.mul c).x0 + (b.mul c).x0; linarith)
      (by change ((a.add b).mul c).x1 = (a.mul c).x1 + (b.mul c).x1; linarith)
      (by change ((a.add b).mul c).x2 = (a.mul c).x2 + (b.mul c).x2; linarith)
      (by change ((a.add b).mul c).x3 = (a.mul c).x3 + (b.mul c).x3; linarith)
  zero_mul a := by
    change Hurw.zero.mul a = Hurw.zero
    have ⟨h0, h1, h2, h3⟩ := Hurw.two_mul_coords Hurw.zero a
    change 2 * (Hurw.zero.mul a).x0 = 0 * a.x0 - 0 * a.x1 - 0 * a.x2 - 0 * a.x3 at h0
    change 2 * (Hurw.zero.mul a).x1 = 0 * a.x1 + 0 * a.x0 + 0 * a.x3 - 0 * a.x2 at h1
    change 2 * (Hurw.zero.mul a).x2 = 0 * a.x2 - 0 * a.x3 + 0 * a.x0 + 0 * a.x1 at h2
    change 2 * (Hurw.zero.mul a).x3 = 0 * a.x3 + 0 * a.x2 - 0 * a.x1 + 0 * a.x0 at h3
    exact Hurw.ext' (by change (Hurw.zero.mul a).x0 = 0; linarith)
      (by change (Hurw.zero.mul a).x1 = 0; linarith)
      (by change (Hurw.zero.mul a).x2 = 0; linarith)
      (by change (Hurw.zero.mul a).x3 = 0; linarith)
  mul_zero a := by
    change a.mul Hurw.zero = Hurw.zero
    have ⟨h0, h1, h2, h3⟩ := Hurw.two_mul_coords a Hurw.zero
    change 2 * (a.mul Hurw.zero).x0 = a.x0 * 0 - a.x1 * 0 - a.x2 * 0 - a.x3 * 0 at h0
    change 2 * (a.mul Hurw.zero).x1 = a.x0 * 0 + a.x1 * 0 + a.x2 * 0 - a.x3 * 0 at h1
    change 2 * (a.mul Hurw.zero).x2 = a.x0 * 0 - a.x1 * 0 + a.x2 * 0 + a.x3 * 0 at h2
    change 2 * (a.mul Hurw.zero).x3 = a.x0 * 0 + a.x1 * 0 - a.x2 * 0 + a.x3 * 0 at h3
    exact Hurw.ext' (by change (a.mul Hurw.zero).x0 = 0; linarith)
      (by change (a.mul Hurw.zero).x1 = 0; linarith)
      (by change (a.mul Hurw.zero).x2 = 0; linarith)
      (by change (a.mul Hurw.zero).x3 = 0; linarith)

private lemma Hurw.norm_mul (a b : Hurw) : (a * b).norm = a.norm * b.norm := by
  have h1 := Hurw.two_mul_coords a b
  have ha := a.four_mul_normZ; have hb := b.four_mul_normZ; have hab := (a * b).four_mul_normZ
  have hZ : (a * b).normZ = a.normZ * b.normZ := by
    have h16 : 16 * (a * b).normZ = 16 * (a.normZ * b.normZ) := by
      calc 16 * (a * b).normZ
          = (2 * (a.mul b).x0) ^ 2 + (2 * (a.mul b).x1) ^ 2 + (2 * (a.mul b).x2) ^ 2 + (2 * (a.mul b).x3) ^ 2 := by
              change 16 * (a.mul b).normZ = _; have := (a.mul b).four_mul_normZ; linarith
        _ = (a.x0 ^ 2 + a.x1 ^ 2 + a.x2 ^ 2 + a.x3 ^ 2) * (b.x0 ^ 2 + b.x1 ^ 2 + b.x2 ^ 2 + b.x3 ^ 2) := by
              rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]; ring
        _ = (4 * a.normZ) * (4 * b.normZ) := by rw [ha, hb]
        _ = 16 * (a.normZ * b.normZ) := by ring
    linarith
  have hcast : ((a * b).norm : ℤ) = (a.norm * b.norm : ℕ) := by
    rw [Hurw.coe_norm, hZ, Nat.cast_mul, Hurw.coe_norm, Hurw.coe_norm]
  exact Int.ofNat.inj hcast

private lemma Hurw.mul_conj (a : Hurw) : a * a.conj = Hurw.ofInt a.normZ := by
  have ⟨h0, h1, h2, h3⟩ := Hurw.two_mul_coords a a.conj
  have hn := a.four_mul_normZ
  change 2 * (a.mul a.conj).x0 = a.x0 * a.x0 - a.x1 * (-a.x1) - a.x2 * (-a.x2) - a.x3 * (-a.x3) at h0
  change 2 * (a.mul a.conj).x1 = a.x0 * (-a.x1) + a.x1 * a.x0 + a.x2 * (-a.x3) - a.x3 * (-a.x2) at h1
  change 2 * (a.mul a.conj).x2 = a.x0 * (-a.x2) - a.x1 * (-a.x3) + a.x2 * a.x0 + a.x3 * (-a.x1) at h2
  change 2 * (a.mul a.conj).x3 = a.x0 * (-a.x3) + a.x1 * (-a.x2) - a.x2 * (-a.x1) + a.x3 * a.x0 at h3
  exact Hurw.ext' (by change (a.mul a.conj).x0 = 2 * a.normZ; nlinarith)
    (by change (a.mul a.conj).x1 = 0; linarith)
    (by change (a.mul a.conj).x2 = 0; linarith)
    (by change (a.mul a.conj).x3 = 0; linarith)

private lemma Hurw.conj_mul_self (a : Hurw) : a.conj * a = Hurw.ofInt a.normZ := by
  have ⟨h0, h1, h2, h3⟩ := Hurw.two_mul_coords a.conj a
  have hn := a.four_mul_normZ
  change 2 * (a.conj.mul a).x0 = a.x0 * a.x0 - (-a.x1) * a.x1 - (-a.x2) * a.x2 - (-a.x3) * a.x3 at h0
  change 2 * (a.conj.mul a).x1 = a.x0 * a.x1 + (-a.x1) * a.x0 + (-a.x2) * a.x3 - (-a.x3) * a.x2 at h1
  change 2 * (a.conj.mul a).x2 = a.x0 * a.x2 - (-a.x1) * a.x3 + (-a.x2) * a.x0 + (-a.x3) * a.x1 at h2
  change 2 * (a.conj.mul a).x3 = a.x0 * a.x3 + (-a.x1) * a.x2 - (-a.x2) * a.x1 + (-a.x3) * a.x0 at h3
  exact Hurw.ext' (by change (a.conj.mul a).x0 = 2 * a.normZ; nlinarith)
    (by change (a.conj.mul a).x1 = 0; linarith)
    (by change (a.conj.mul a).x2 = 0; linarith)
    (by change (a.conj.mul a).x3 = 0; linarith)

private lemma Hurw.conj_mul (a b : Hurw) : (a * b).conj = b.conj * a.conj := by
  have ⟨h10, h11, h12, h13⟩ := Hurw.two_mul_coords a b
  have ⟨h20, h21, h22, h23⟩ := Hurw.two_mul_coords b.conj a.conj
  change 2 * (b.conj.mul a.conj).x0 = b.x0 * a.x0 - (-b.x1) * (-a.x1) - (-b.x2) * (-a.x2) - (-b.x3) * (-a.x3) at h20
  change 2 * (b.conj.mul a.conj).x1 = b.x0 * (-a.x1) + (-b.x1) * a.x0 + (-b.x2) * (-a.x3) - (-b.x3) * (-a.x2) at h21
  change 2 * (b.conj.mul a.conj).x2 = b.x0 * (-a.x2) - (-b.x1) * (-a.x3) + (-b.x2) * a.x0 + (-b.x3) * (-a.x1) at h22
  change 2 * (b.conj.mul a.conj).x3 = b.x0 * (-a.x3) + (-b.x1) * (-a.x2) - (-b.x2) * (-a.x1) + (-b.x3) * a.x0 at h23
  exact Hurw.ext'
    (by change (a.mul b).x0 = (b.conj.mul a.conj).x0; linarith)
    (by change -(a.mul b).x1 = (b.conj.mul a.conj).x1; linarith)
    (by change -(a.mul b).x2 = (b.conj.mul a.conj).x2; linarith)
    (by change -(a.mul b).x3 = (b.conj.mul a.conj).x3; linarith)

private lemma Hurw.ofInt_mul (n : ℤ) (a : Hurw) :
    Hurw.ofInt n * a = ⟨n * a.x0, n * a.x1, n * a.x2, n * a.x3,
      by conv_lhs => rw [Int.mul_emod]; rw [a.h01, ← Int.mul_emod],
      by conv_lhs => rw [Int.mul_emod]; rw [a.h02, ← Int.mul_emod],
      by conv_lhs => rw [Int.mul_emod]; rw [a.h03, ← Int.mul_emod]⟩ := by
  have ⟨h0, h1, h2, h3⟩ := Hurw.two_mul_coords (Hurw.ofInt n) a
  change 2 * ((Hurw.ofInt n).mul a).x0 = 2 * n * a.x0 - 0 * a.x1 - 0 * a.x2 - 0 * a.x3 at h0
  change 2 * ((Hurw.ofInt n).mul a).x1 = 2 * n * a.x1 + 0 * a.x0 + 0 * a.x3 - 0 * a.x2 at h1
  change 2 * ((Hurw.ofInt n).mul a).x2 = 2 * n * a.x2 - 0 * a.x3 + 0 * a.x0 + 0 * a.x1 at h2
  change 2 * ((Hurw.ofInt n).mul a).x3 = 2 * n * a.x3 + 0 * a.x2 - 0 * a.x1 + 0 * a.x0 at h3
  exact Hurw.ext' (by change ((Hurw.ofInt n).mul a).x0 = n * a.x0; linarith)
    (by change ((Hurw.ofInt n).mul a).x1 = n * a.x1; linarith)
    (by change ((Hurw.ofInt n).mul a).x2 = n * a.x2; linarith)
    (by change ((Hurw.ofInt n).mul a).x3 = n * a.x3; linarith)

private lemma Hurw.ofInt_comm (n : ℤ) (a : Hurw) : Hurw.ofInt n * a = a * Hurw.ofInt n := by
  have ⟨h10, h11, h12, h13⟩ := Hurw.two_mul_coords (Hurw.ofInt n) a
  have ⟨h20, h21, h22, h23⟩ := Hurw.two_mul_coords a (Hurw.ofInt n)
  change 2 * ((Hurw.ofInt n).mul a).x0 = 2 * n * a.x0 - 0 * a.x1 - 0 * a.x2 - 0 * a.x3 at h10
  change 2 * ((Hurw.ofInt n).mul a).x1 = 2 * n * a.x1 + 0 * a.x0 + 0 * a.x3 - 0 * a.x2 at h11
  change 2 * ((Hurw.ofInt n).mul a).x2 = 2 * n * a.x2 - 0 * a.x3 + 0 * a.x0 + 0 * a.x1 at h12
  change 2 * ((Hurw.ofInt n).mul a).x3 = 2 * n * a.x3 + 0 * a.x2 - 0 * a.x1 + 0 * a.x0 at h13
  change 2 * (a.mul (Hurw.ofInt n)).x0 = a.x0 * (2 * n) - a.x1 * 0 - a.x2 * 0 - a.x3 * 0 at h20
  change 2 * (a.mul (Hurw.ofInt n)).x1 = a.x0 * 0 + a.x1 * (2 * n) + a.x2 * 0 - a.x3 * 0 at h21
  change 2 * (a.mul (Hurw.ofInt n)).x2 = a.x0 * 0 - a.x1 * 0 + a.x2 * (2 * n) + a.x3 * 0 at h22
  change 2 * (a.mul (Hurw.ofInt n)).x3 = a.x0 * 0 + a.x1 * 0 - a.x2 * 0 + a.x3 * (2 * n) at h23
  exact Hurw.ext'
    (by change ((Hurw.ofInt n).mul a).x0 = (a.mul (Hurw.ofInt n)).x0; linarith)
    (by change ((Hurw.ofInt n).mul a).x1 = (a.mul (Hurw.ofInt n)).x1; linarith)
    (by change ((Hurw.ofInt n).mul a).x2 = (a.mul (Hurw.ofInt n)).x2; linarith)
    (by change ((Hurw.ofInt n).mul a).x3 = (a.mul (Hurw.ofInt n)).x3; linarith)

private lemma Hurw.ofInt_mul_ofInt (m k : ℤ) : Hurw.ofInt m * Hurw.ofInt k = Hurw.ofInt (m * k) := by
  rw [Hurw.ofInt_mul]
  exact Hurw.ext' (by change m * (2 * k) = 2 * (m * k); ring)
    (by change m * 0 = 0; ring) (by change m * 0 = 0; ring) (by change m * 0 = 0; ring)

/-- Right Euclidean division in `Hurw`: for `b ≠ 0`, `∃ q r, a = b * q + r ∧ r.norm < b.norm`. -/
private lemma Hurw.right_divmod (a b : Hurw) (hb : b ≠ 0) :
    ∃ q r : Hurw, a = b * q + r ∧ r.norm < b.norm := by
  have hnb_pos : 0 < b.norm := Nat.pos_of_ne_zero (fun h => hb ((Hurw.norm_eq_zero_iff b).mp h))
  set d : ℤ := b.normZ
  have hd_pos : 0 < d := by have := b.coe_norm; omega
  set c := b.conj * a
  -- Find integer k_i closest to c.xi / (2*d) (even coords 2*k_i in half-coords!).
  -- Specifically, for any x : ℤ, pick k = (x + d) / (2*d) so |x - 2*d*k| ≤ d!
  have nearest_even : ∀ x : ℤ, ∃ k : ℤ, |x - 2 * d * k| ≤ d := by
    intro x
    set k := (x + d) / (2 * d)
    have hrem := Int.mul_ediv_add_emod (x + d) (2 * d)
    have hnn := Int.emod_nonneg (x + d) (by omega : 2 * d ≠ 0)
    have hlt := Int.emod_lt_of_pos (x + d) (by omega : 0 < 2 * d)
    have hk : 2 * d * k + (x + d) % (2 * d) = x + d := hrem
    refine ⟨k, ?_⟩
    rw [abs_le]; constructor <;> linarith
  obtain ⟨k0, hk0⟩ := nearest_even c.x0
  obtain ⟨k1, hk1⟩ := nearest_even c.x1
  obtain ⟨k2, hk2⟩ := nearest_even c.x2
  obtain ⟨k3, hk3⟩ := nearest_even c.x3
  have hsq_le : ∀ x k : ℤ, |x - 2 * d * k| ≤ d → (x - 2 * d * k) ^ 2 ≤ d ^ 2 := fun x k hk => by
    rw [abs_le] at hk; nlinarith
  by_cases hstrict :
      (c.x0 - 2 * d * k0) ^ 2 + (c.x1 - 2 * d * k1) ^ 2 +
      (c.x2 - 2 * d * k2) ^ 2 + (c.x3 - 2 * d * k3) ^ 2 < 4 * d ^ 2
  · let q : Hurw := ⟨2 * k0, 2 * k1, 2 * k2, 2 * k3, by omega, by omega, by omega⟩
    refine ⟨q, a - b * q, by abel, ?_⟩
    have hmul : b.conj * (a - b * q) = c - Hurw.ofInt d * q := by
      rw [mul_sub, ← mul_assoc, Hurw.conj_mul_self]
    have hnorm_eq : b.normZ * (a - b * q).normZ = (c - Hurw.ofInt d * q).normZ := by
      have h1 : (b.conj * (a - b * q)).normZ = b.conj.normZ * (a - b * q).normZ := by
        have := congrArg (Nat.cast (R := ℤ)) (Hurw.norm_mul b.conj (a - b * q))
        simpa only [Hurw.coe_norm, Nat.cast_mul] using this
      have hbc : b.conj.normZ = b.normZ := by
        have h1' := b.four_mul_normZ
        have h2' := b.conj.four_mul_normZ
        change 4 * b.conj.normZ = b.x0 ^ 2 + (-b.x1) ^ 2 + (-b.x2) ^ 2 + (-b.x3) ^ 2 at h2'
        nlinarith
      rw [← hmul, h1, hbc]
    have h4 : 4 * (c - Hurw.ofInt d * q).normZ =
        (c.x0 - 2 * d * k0) ^ 2 + (c.x1 - 2 * d * k1) ^ 2 +
        (c.x2 - 2 * d * k2) ^ 2 + (c.x3 - 2 * d * k3) ^ 2 := by
      rw [(c - Hurw.ofInt d * q).four_mul_normZ, Hurw.ofInt_mul]
      change (c.x0 + -(d * (2 * k0))) ^ 2 + (c.x1 + -(d * (2 * k1))) ^ 2 +
          (c.x2 + -(d * (2 * k2))) ^ 2 + (c.x3 + -(d * (2 * k3))) ^ 2 = _
      ring
    have hltZ : (a - b * q).normZ < b.normZ := by nlinarith
    have := (a - b * q).coe_norm; have := b.coe_norm; omega
  · -- All four terms equal d^2! So c.xi = 2*d*k_i ± d = d * (2*k_i ± 1), an EXACT odd Hurwitz multiple of d!
    have heq0 : (c.x0 - 2 * d * k0) ^ 2 = d ^ 2 := by
      have := hsq_le c.x0 k0 hk0; have := hsq_le c.x1 k1 hk1
      have := hsq_le c.x2 k2 hk2; have := hsq_le c.x3 k3 hk3; linarith
    have heq1 : (c.x1 - 2 * d * k1) ^ 2 = d ^ 2 := by
      have := hsq_le c.x0 k0 hk0; have := hsq_le c.x1 k1 hk1
      have := hsq_le c.x2 k2 hk2; have := hsq_le c.x3 k3 hk3; linarith
    have heq2 : (c.x2 - 2 * d * k2) ^ 2 = d ^ 2 := by
      have := hsq_le c.x0 k0 hk0; have := hsq_le c.x1 k1 hk1
      have := hsq_le c.x2 k2 hk2; have := hsq_le c.x3 k3 hk3; linarith
    have heq3 : (c.x3 - 2 * d * k3) ^ 2 = d ^ 2 := by
      have := hsq_le c.x0 k0 hk0; have := hsq_le c.x1 k1 hk1
      have := hsq_le c.x2 k2 hk2; have := hsq_le c.x3 k3 hk3; linarith
    have hodd_exact : ∀ x k : ℤ, (x - 2 * d * k) ^ 2 = d ^ 2 →
        ∃ m : ℤ, m % 2 = 1 ∧ x = d * m := fun x k hx => by
      have hfac : (x - 2 * d * k - d) * (x - 2 * d * k + d) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact ⟨2 * k + 1, by omega, by linarith⟩
      · exact ⟨2 * k - 1, by omega, by linarith⟩
    obtain ⟨m0, hm0, hx0⟩ := hodd_exact c.x0 k0 heq0
    obtain ⟨m1, hm1, hx1⟩ := hodd_exact c.x1 k1 heq1
    obtain ⟨m2, hm2, hx2⟩ := hodd_exact c.x2 k2 heq2
    obtain ⟨m3, hm3, hx3⟩ := hodd_exact c.x3 k3 heq3
    let q : Hurw := ⟨m0, m1, m2, m3, by omega, by omega, by omega⟩
    have hc_eq : c = Hurw.ofInt d * q := by
      rw [Hurw.ofInt_mul]
      exact Hurw.ext' hx0 hx1 hx2 hx3
    have habq : a = b * q := by
      have hmul : Hurw.ofInt d * a = Hurw.ofInt d * (b * q) := by
        calc Hurw.ofInt d * a = (b * b.conj) * a := by rw [Hurw.mul_conj]
          _ = b * c := by rw [mul_assoc]
          _ = b * (Hurw.ofInt d * q) := by rw [hc_eq]
          _ = (b * Hurw.ofInt d) * q := by rw [mul_assoc]
          _ = (Hurw.ofInt d * b) * q := by rw [Hurw.ofInt_comm]
          _ = Hurw.ofInt d * (b * q) := by rw [mul_assoc]
      rw [Hurw.ofInt_mul, Hurw.ofInt_mul] at hmul
      have hd_ne : d ≠ 0 := by omega
      exact Hurw.ext'
        (mul_left_cancel₀ hd_ne (congrArg Hurw.x0 hmul))
        (mul_left_cancel₀ hd_ne (congrArg Hurw.x1 hmul))
        (mul_left_cancel₀ hd_ne (congrArg Hurw.x2 hmul))
        (mul_left_cancel₀ hd_ne (congrArg Hurw.x3 hmul))
    refine ⟨q, 0, by rw [habq, add_zero], ?_⟩
    have h0 : (0 : Hurw).norm = 0 := rfl
    rw [h0]; exact hnb_pos

/-- Existence of left GCD in `Hurw`: `g * H = a * H + b * H`. -/
private lemma Hurw.exists_leftGcd (a b : Hurw) :
    ∃ g x y r s : Hurw, a = g * r ∧ b = g * s ∧ g = a * x + b * y := by
  induction hb_n : b.norm using Nat.strong_induction_on generalizing a b with
  | h k ih =>
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨a, 1, 0, 1, 0, by simp, by simp, by simp⟩
    · obtain ⟨q, rem, hdiv, hlt⟩ := Hurw.right_divmod a b hb0
      rw [hb_n] at hlt
      obtain ⟨g, x, y, r, s, hbg, hrg, hg_lin⟩ := ih rem.norm hlt b rem rfl
      refine ⟨g, y, x - q * y, s + r * q, r, ?_, hbg, ?_⟩
      · calc a = b * q + rem := hdiv
          _ = (g * r) * q + g * s := by rw [hbg, hrg]
          _ = g * (s + r * q) := by noncomm_ring
      · have hrem : rem = a - b * q := eq_sub_of_add_eq' hdiv.symm
        rw [hg_lin, hrem]; noncomm_ring

/-- Existence of right GCD in `Hurw`: `H * g = H * a + H * b`. -/
private lemma Hurw.exists_rightGcd (a b : Hurw) :
    ∃ g x y r s : Hurw, a = r * g ∧ b = s * g ∧ g = x * a + y * b := by
  obtain ⟨g, x, y, r, s, ha, hb, hg⟩ := Hurw.exists_leftGcd a.conj b.conj
  have hcc : ∀ z : Hurw, z.conj.conj = z := fun z => Hurw.ext' rfl (neg_neg _) (neg_neg _) (neg_neg _)
  have hcadd : ∀ z w : Hurw, (z + w).conj = z.conj + w.conj := fun z w =>
    Hurw.ext' rfl
      (by change -(z.x1 + w.x1) = -z.x1 + -w.x1; ring)
      (by change -(z.x2 + w.x2) = -z.x2 + -w.x2; ring)
      (by change -(z.x3 + w.x3) = -z.x3 + -w.x3; ring)
  refine ⟨g.conj, x.conj, y.conj, r.conj, s.conj, ?_, ?_, ?_⟩
  · have := congrArg Hurw.conj ha; rw [hcc, Hurw.conj_mul] at this; exact this
  · have := congrArg Hurw.conj hb; rw [hcc, Hurw.conj_mul] at this; exact this
  · have := congrArg Hurw.conj hg; rw [hcadd, Hurw.conj_mul, Hurw.conj_mul, hcc, hcc] at this; exact this

/-! ## Section 4: `6 * pq n = Nat.card (GoodHurw n)` for odd `n` -/

private def Hurw.isUnitH (ε : Hurw) : Prop := ε.norm = 1

private def Hurw.unitFinset : Finset Hurw :=
  { ⟨2, 0, 0, 0, rfl, rfl, rfl⟩, ⟨-2, 0, 0, 0, rfl, rfl, rfl⟩,
    ⟨0, 2, 0, 0, rfl, rfl, rfl⟩, ⟨0, -2, 0, 0, rfl, rfl, rfl⟩,
    ⟨0, 0, 2, 0, rfl, rfl, rfl⟩, ⟨0, 0, -2, 0, rfl, rfl, rfl⟩,
    ⟨0, 0, 0, 2, rfl, rfl, rfl⟩, ⟨0, 0, 0, -2, rfl, rfl, rfl⟩,
    ⟨1, 1, 1, 1, rfl, rfl, rfl⟩, ⟨1, 1, 1, -1, rfl, rfl, rfl⟩,
    ⟨1, 1, -1, 1, rfl, rfl, rfl⟩, ⟨1, 1, -1, -1, rfl, rfl, rfl⟩,
    ⟨1, -1, 1, 1, rfl, rfl, rfl⟩, ⟨1, -1, 1, -1, rfl, rfl, rfl⟩,
    ⟨1, -1, -1, 1, rfl, rfl, rfl⟩, ⟨1, -1, -1, -1, rfl, rfl, rfl⟩,
    ⟨-1, 1, 1, 1, rfl, rfl, rfl⟩, ⟨-1, 1, 1, -1, rfl, rfl, rfl⟩,
    ⟨-1, 1, -1, 1, rfl, rfl, rfl⟩, ⟨-1, 1, -1, -1, rfl, rfl, rfl⟩,
    ⟨-1, -1, 1, 1, rfl, rfl, rfl⟩, ⟨-1, -1, 1, -1, rfl, rfl, rfl⟩,
    ⟨-1, -1, -1, 1, rfl, rfl, rfl⟩, ⟨-1, -1, -1, -1, rfl, rfl, rfl⟩ }

private lemma Hurw.mem_unitFinset_iff (ε : Hurw) : ε ∈ Hurw.unitFinset ↔ ε.norm = 1 := by
  constructor
  · intro h
    simp only [Hurw.unitFinset, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro h
    have h4 : ε.x0 ^ 2 + ε.x1 ^ 2 + ε.x2 ^ 2 + ε.x3 ^ 2 = 4 := by
      have h1 := ε.four_mul_normZ; have h2 := ε.coe_norm; omega
    have h01 := ε.h01; have h02 := ε.h02; have h03 := ε.h03
    have hb : ∀ x : ℤ, x ^ 2 ≤ 4 → -2 ≤ x ∧ x ≤ 2 := fun x hx => by constructor <;> nlinarith
    have hx0 := hb ε.x0 (by nlinarith)
    have hx1 := hb ε.x1 (by nlinarith)
    have hx2 := hb ε.x2 (by nlinarith)
    have hx3 := hb ε.x3 (by nlinarith)
    rcases ε with ⟨x0, x1, x2, x3, _, _, _⟩
    dsimp only at h4 h01 h02 h03 hx0 hx1 hx2 hx3
    have hx0_lo := hx0.1; have hx0_hi := hx0.2
    have hx1_lo := hx1.1; have hx1_hi := hx1.2
    have hx2_lo := hx2.1; have hx2_hi := hx2.2
    have hx3_lo := hx3.1; have hx3_hi := hx3.2
    have hcase_pm2 : ∀ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 :=
      fun a b c h => ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hcase_pm1 : ∀ x : ℤ, -2 ≤ x → x ≤ 2 → x % 2 = 1 → x = 1 ∨ x = -1 := fun x _ _ _ => by omega
    have hcase_ev : ∀ x : ℤ, -2 ≤ x → x ≤ 2 → x % 2 = 0 → x = -2 ∨ x = 0 ∨ x = 2 := fun x _ _ _ => by omega
    by_cases hpar : x0 % 2 = 0
    · have h1p : x1 % 2 = 0 := by omega
      have h2p : x2 % 2 = 0 := by omega
      have h3p : x3 % 2 = 0 := by omega
      rcases hcase_ev x0 hx0_lo hx0_hi hpar with rfl | rfl | rfl
      · rcases hcase_pm2 x1 x2 x3 (by linarith) with ⟨rfl, rfl, rfl⟩; simp [Hurw.unitFinset]
      · rcases hcase_ev x1 hx1_lo hx1_hi h1p with rfl | rfl | rfl
        · rcases hcase_pm2 0 x2 x3 (by linarith) with ⟨_, rfl, rfl⟩; simp [Hurw.unitFinset]
        · rcases hcase_ev x2 hx2_lo hx2_hi h2p with rfl | rfl | rfl
          · rcases hcase_pm2 0 0 x3 (by linarith) with ⟨_, _, rfl⟩; simp [Hurw.unitFinset]
          · rcases hcase_ev x3 hx3_lo hx3_hi h3p with rfl | rfl | rfl <;>
              first | linarith | simp [Hurw.unitFinset]
          · rcases hcase_pm2 0 0 x3 (by linarith) with ⟨_, _, rfl⟩; simp [Hurw.unitFinset]
        · rcases hcase_pm2 0 x2 x3 (by linarith) with ⟨_, rfl, rfl⟩; simp [Hurw.unitFinset]
      · rcases hcase_pm2 x1 x2 x3 (by linarith) with ⟨rfl, rfl, rfl⟩; simp [Hurw.unitFinset]
    · have h0p : x0 % 2 = 1 := by omega
      have h1p : x1 % 2 = 1 := by omega
      have h2p : x2 % 2 = 1 := by omega
      have h3p : x3 % 2 = 1 := by omega
      rcases hcase_pm1 x0 hx0_lo hx0_hi h0p with rfl | rfl <;>
      rcases hcase_pm1 x1 hx1_lo hx1_hi h1p with rfl | rfl <;>
      rcases hcase_pm1 x2 hx2_lo hx2_hi h2p with rfl | rfl <;>
      rcases hcase_pm1 x3 hx3_lo hx3_hi h3p with rfl | rfl <;>
      (simp only [Hurw.unitFinset, Finset.mem_insert, Finset.mem_singleton, Hurw.mk.injEq]; norm_num)

private lemma Hurw.conj_norm (a : Hurw) : a.conj.norm = a.norm := by
  have h1 := a.four_mul_normZ
  have h2 := a.conj.four_mul_normZ
  change 4 * a.conj.normZ = a.x0 ^ 2 + (-a.x1) ^ 2 + (-a.x2) ^ 2 + (-a.x3) ^ 2 at h2
  have hZ : a.conj.normZ = a.normZ := by nlinarith
  have c1 := a.coe_norm
  have c2 := a.conj.coe_norm
  omega

private lemma Hurw.ofInt_norm (n : ℕ) : (Hurw.ofInt (n : ℤ)).norm = n ^ 2 := by
  have h4 := (Hurw.ofInt (n : ℤ)).four_mul_normZ
  change 4 * (Hurw.ofInt (n : ℤ)).normZ = (2 * (n : ℤ)) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 at h4
  have hZ : (Hurw.ofInt (n : ℤ)).normZ = (n : ℤ) ^ 2 := by linarith
  have hc := (Hurw.ofInt (n : ℤ)).coe_norm
  have hcast : ((Hurw.ofInt (n : ℤ)).norm : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by
    rw [hc, hZ]; push_cast; rfl
  exact Int.ofNat.inj hcast

private lemma Hurw.card_unitFinset : Hurw.unitFinset.card = 24 := by
  decide

private lemma Hurw.card_stabU :
    (Hurw.unitFinset.filter fun ε => ε * Hurw.u * ε.conj = Hurw.u).card = 6 := by
  decide

private lemma Hurw.pure_norm3_cases (u' : Hurw) (hu'_pure : u'.x0 = 0) (hu'_norm : u'.norm = 3) :
    ∃ ε : Hurw, ε.norm = 1 ∧ (u' = ε * Hurw.u * ε.conj ∨ u' = -(ε * Hurw.u * ε.conj)) := by
  have h4 := u'.four_mul_normZ; have hc := u'.coe_norm
  have hsum12 : u'.x1 ^ 2 + u'.x2 ^ 2 + u'.x3 ^ 2 = 12 := by rw [hu'_pure] at h4; omega
  have h1m : u'.x1 % 2 = 0 := by have := u'.h01; omega
  have h2m : u'.x2 % 2 = 0 := by have := u'.h02; omega
  have h3m : u'.x3 % 2 = 0 := by have := u'.h03; omega
  have hpm2 : ∀ z : ℤ, z ^ 2 ≤ 12 → z % 2 = 0 → z = -2 ∨ z = 0 ∨ z = 2 := fun z hle hmod => by
    have : -3 ≤ z ∧ z ≤ 3 := ⟨by nlinarith, by nlinarith⟩
    omega
  have h1c := hpm2 u'.x1 (by nlinarith) h1m
  have h2c := hpm2 u'.x2 (by nlinarith) h2m
  have h3c := hpm2 u'.x3 (by nlinarith) h3m
  have hle4 : ∀ z : ℤ, z = -2 ∨ z = 0 ∨ z = 2 → z ^ 2 ≤ 4 := by
    intro z hz; rcases hz with rfl | rfl | rfl <;> norm_num
  have hx1_le := hle4 u'.x1 h1c
  have hx2_le := hle4 u'.x2 h2c
  have hx3_le := hle4 u'.x3 h3c
  have hx1_sq : u'.x1 ^ 2 = 4 := by linarith
  have hx2_sq : u'.x2 ^ 2 = 4 := by linarith
  have hx3_sq : u'.x3 ^ 2 = 4 := by linarith
  have h_ne0 : ∀ z : ℤ, z = -2 ∨ z = 0 ∨ z = 2 → z ^ 2 = 4 → z = -2 ∨ z = 2 := by
    intro z hz hsq
    rcases hz with rfl | rfl | rfl
    · left; rfl
    · norm_num at hsq
    · right; rfl
  have h1p := h_ne0 u'.x1 h1c hx1_sq
  have h2p := h_ne0 u'.x2 h2c hx2_sq
  have h3p := h_ne0 u'.x3 h3c hx3_sq
  let e0 : Hurw := ⟨2, 0, 0, 0, rfl, rfl, rfl⟩
  let e1 : Hurw := ⟨0, 2, 0, 0, rfl, rfl, rfl⟩
  let e2 : Hurw := ⟨0, 0, 2, 0, rfl, rfl, rfl⟩
  let e3 : Hurw := ⟨0, 0, 0, 2, rfl, rfl, rfl⟩
  have he0 : e0 * Hurw.u * e0.conj = ⟨0, 2, 2, 2, rfl, rfl, rfl⟩ := by decide
  have he1 : e1 * Hurw.u * e1.conj = ⟨0, 2, -2, -2, rfl, rfl, rfl⟩ := by decide
  have he2 : e2 * Hurw.u * e2.conj = ⟨0, -2, 2, -2, rfl, rfl, rfl⟩ := by decide
  have he3 : e3 * Hurw.u * e3.conj = ⟨0, -2, -2, 2, rfl, rfl, rfl⟩ := by decide
  have hne0 : -(e0 * Hurw.u * e0.conj) = ⟨0, -2, -2, -2, rfl, rfl, rfl⟩ := by decide
  have hne1 : -(e1 * Hurw.u * e1.conj) = ⟨0, -2, 2, 2, rfl, rfl, rfl⟩ := by decide
  have hne2 : -(e2 * Hurw.u * e2.conj) = ⟨0, 2, -2, 2, rfl, rfl, rfl⟩ := by decide
  have hne3 : -(e3 * Hurw.u * e3.conj) = ⟨0, 2, 2, -2, rfl, rfl, rfl⟩ := by decide
  rcases h1p with h1e | h1e <;> rcases h2p with h2e | h2e <;> rcases h3p with h3e | h3e
  · exact ⟨e0, rfl, Or.inr (by rw [hne0]; exact Hurw.ext' hu'_pure h1e h2e h3e)⟩
  · exact ⟨e3, rfl, Or.inl (by rw [he3]; exact Hurw.ext' hu'_pure h1e h2e h3e)⟩
  · exact ⟨e2, rfl, Or.inl (by rw [he2]; exact Hurw.ext' hu'_pure h1e h2e h3e)⟩
  · exact ⟨e1, rfl, Or.inr (by rw [hne1]; exact Hurw.ext' hu'_pure h1e h2e h3e)⟩
  · exact ⟨e1, rfl, Or.inl (by rw [he1]; exact Hurw.ext' hu'_pure h1e h2e h3e)⟩
  · exact ⟨e2, rfl, Or.inr (by rw [hne2]; exact Hurw.ext' hu'_pure h1e h2e h3e)⟩
  · exact ⟨e3, rfl, Or.inr (by rw [hne3]; exact Hurw.ext' hu'_pure h1e h2e h3e)⟩
  · exact ⟨e0, rfl, Or.inl (by rw [he0]; exact Hurw.ext' hu'_pure h1e h2e h3e)⟩

private lemma not_sq_two_zmod3 : ¬ IsSquare ((2 : ℤ) : ZMod 3) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

open Classical

/-- Image of `u = i + j + k` under conjugation by `q`: returns `(a, b, c)` where `q u q̄ = a i + b j + c k`. -/
private def Hurw.conjU (q : Hurw) : ℤ × ℤ × ℤ :=
  let v := q * Hurw.u * q.conj
  (v.x1 / 2, v.x2 / 2, v.x3 / 2)

private lemma Hurw.conjU_coords (q : Hurw) :
    let v := q * Hurw.u * q.conj
    v.x0 = 0 ∧ v.x1 % 2 = 0 ∧ v.x2 % 2 = 0 ∧ v.x3 % 2 = 0 ∧
    (v.x1 / 2) ^ 2 + (v.x2 / 2) ^ 2 + (v.x3 / 2) ^ 2 = 3 * q.normZ ^ 2 ∧
    (v.x1 / 2 + v.x2 / 2 + v.x3 / 2 + q.normZ) % 4 = 0 := by
  set w := q * Hurw.u
  set v := w * q.conj
  have ⟨hw0', hw1', hw2', hw3'⟩ := Hurw.two_mul_coords q Hurw.u
  have ⟨hv0', hv1', hv2', hv3'⟩ := Hurw.two_mul_coords w q.conj
  change 2 * w.x0 = q.x0 * 0 - q.x1 * 2 - q.x2 * 2 - q.x3 * 2 at hw0'
  change 2 * w.x1 = q.x0 * 2 + q.x1 * 0 + q.x2 * 2 - q.x3 * 2 at hw1'
  change 2 * w.x2 = q.x0 * 2 - q.x1 * 2 + q.x2 * 0 + q.x3 * 2 at hw2'
  change 2 * w.x3 = q.x0 * 2 + q.x1 * 2 - q.x2 * 2 + q.x3 * 0 at hw3'
  change 2 * v.x0 = w.x0 * q.x0 - w.x1 * (-q.x1) - w.x2 * (-q.x2) - w.x3 * (-q.x3) at hv0'
  change 2 * v.x1 = w.x0 * (-q.x1) + w.x1 * q.x0 + w.x2 * (-q.x3) - w.x3 * (-q.x2) at hv1'
  change 2 * v.x2 = w.x0 * (-q.x2) - w.x1 * (-q.x3) + w.x2 * q.x0 + w.x3 * (-q.x1) at hv2'
  change 2 * v.x3 = w.x0 * (-q.x3) + w.x1 * (-q.x2) - w.x2 * (-q.x1) + w.x3 * q.x0 at hv3'
  have hw0 : w.x0 = -q.x1 - q.x2 - q.x3 := by linarith
  have hw1 : w.x1 = q.x0 + q.x2 - q.x3 := by linarith
  have hw2 : w.x2 = q.x0 - q.x1 + q.x3 := by linarith
  have hw3 : w.x3 = q.x0 + q.x1 - q.x2 := by linarith
  have hv0 : v.x0 = 0 := by
    have : 2 * v.x0 = 0 := by rw [hv0', hw0, hw1, hw2, hw3]; ring
    linarith
  have hv1 : 2 * v.x1 = (q.x0 ^ 2 + q.x1 ^ 2 - q.x2 ^ 2 - q.x3 ^ 2) +
      2 * (q.x1 * q.x2 + q.x0 * q.x2 + q.x1 * q.x3 - q.x0 * q.x3) := by
    rw [hv1', hw0, hw1, hw2, hw3]; ring
  have hv2 : 2 * v.x2 = (q.x0 ^ 2 - q.x1 ^ 2 + q.x2 ^ 2 - q.x3 ^ 2) +
      2 * (q.x2 * q.x3 + q.x0 * q.x3 + q.x2 * q.x1 - q.x0 * q.x1) := by
    rw [hv2', hw0, hw1, hw2, hw3]; ring
  have hv3 : 2 * v.x3 = (q.x0 ^ 2 - q.x1 ^ 2 - q.x2 ^ 2 + q.x3 ^ 2) +
      2 * (q.x3 * q.x1 + q.x0 * q.x1 + q.x3 * q.x2 - q.x0 * q.x2) := by
    rw [hv3', hw0, hw1, hw2, hw3]; ring
  have h01 := q.h01; have h02 := q.h02; have h03 := q.h03
  have h1m : v.x1 % 2 = 0 := by have := v.h01; omega
  have h2m : v.x2 % 2 = 0 := by have := v.h02; omega
  have h3m : v.x3 % 2 = 0 := by have := v.h03; omega
  have hnorm : (v.x1 / 2) ^ 2 + (v.x2 / 2) ^ 2 + (v.x3 / 2) ^ 2 = 3 * q.normZ ^ 2 := by
    have hvn : v.norm = q.norm * 3 * q.norm := by
      have : Hurw.u.norm = 3 := rfl
      rw [Hurw.norm_mul, Hurw.norm_mul, this, Hurw.conj_norm]
    have h4v := v.four_mul_normZ
    have cv := v.coe_norm; have cq := q.coe_norm
    have hvnZ : v.normZ = 3 * q.normZ ^ 2 := by
      have : (v.norm : ℤ) = (q.norm : ℤ) * 3 * (q.norm : ℤ) := by exact_mod_cast hvn
      rw [cv, cq] at this; linarith
    have hx1 : v.x1 = 2 * (v.x1 / 2) := by omega
    have hx2 : v.x2 = 2 * (v.x2 / 2) := by omega
    have hx3 : v.x3 = 2 * (v.x3 / 2) := by omega
    rw [hv0, hx1, hx2, hx3, hvnZ] at h4v
    linarith
  have hsum4 : 4 * (v.x1 / 2 + v.x2 / 2 + v.x3 / 2 + q.normZ) =
      4 * (q.x0 ^ 2 + q.x1 * q.x2 + q.x2 * q.x3 + q.x3 * q.x1) := by
    have h4q := q.four_mul_normZ
    have hx1 : v.x1 = 2 * (v.x1 / 2) := by omega
    have hx2 : v.x2 = 2 * (v.x2 / 2) := by omega
    have hx3 : v.x3 = 2 * (v.x3 / 2) := by omega
    linarith
  have hsum_eq : v.x1 / 2 + v.x2 / 2 + v.x3 / 2 + q.normZ =
      q.x0 ^ 2 + q.x1 * q.x2 + q.x2 * q.x3 + q.x3 * q.x1 := by linarith
  have hmod4 : (q.x0 ^ 2 + q.x1 * q.x2 + q.x2 * q.x3 + q.x3 * q.x1) % 4 = 0 := by
    have ha : q.x0 % 2 = 0 ∨ q.x0 % 2 = 1 := by omega
    rcases ha with h0 | h0
    · set p0 := q.x0 / 2; set p1 := q.x1 / 2; set p2 := q.x2 / 2; set p3 := q.x3 / 2
      have : q.x0 = 2 * p0 := by omega
      have : q.x1 = 2 * p1 := by omega
      have : q.x2 = 2 * p2 := by omega
      have : q.x3 = 2 * p3 := by omega
      have : q.x0 ^ 2 + q.x1 * q.x2 + q.x2 * q.x3 + q.x3 * q.x1 =
          4 * (p0 ^ 2 + p1 * p2 + p2 * p3 + p3 * p1) := by
        rw [‹q.x0 = _›, ‹q.x1 = _›, ‹q.x2 = _›, ‹q.x3 = _›]; ring
      omega
    · set p0 := q.x0 / 2; set p1 := q.x1 / 2; set p2 := q.x2 / 2; set p3 := q.x3 / 2
      have : q.x0 = 2 * p0 + 1 := by omega
      have : q.x1 = 2 * p1 + 1 := by omega
      have : q.x2 = 2 * p2 + 1 := by omega
      have : q.x3 = 2 * p3 + 1 := by omega
      have : q.x0 ^ 2 + q.x1 * q.x2 + q.x2 * q.x3 + q.x3 * q.x1 =
          4 * (p0 ^ 2 + p0 + p1 * p2 + p2 * p3 + p3 * p1 + p1 + p2 + p3 + 1) := by
        rw [‹q.x0 = _›, ‹q.x1 = _›, ‹q.x2 = _›, ‹q.x3 = _›]; ring
      omega
  exact ⟨hv0, h1m, h2m, h3m, hnorm, by rw [hsum_eq]; exact hmod4⟩

private abbrev GoodHurw (n : ℕ) :=
  {q : Hurw // q.norm = n ∧ tripleGcd (Hurw.conjU q) = 1}

private lemma finite_goodHurw (n : ℕ) : Finite (GoodHurw n) := by
  let B := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  let S := B ×ˢ (B ×ˢ (B ×ˢ B))
  refine Finite.of_injective (f := fun q : GoodHurw n => (⟨(q.1.x0, q.1.x1, q.1.x2, q.1.x3), ?_⟩ : S)) ?_
  · rcases q with ⟨q, hnorm, _⟩
    have h4 := q.four_mul_normZ; have hc := q.coe_norm
    simp only [S, B, Finset.mem_product, Finset.mem_Icc]
    have hb : ∀ x : ℤ, x ^ 2 ≤ 4 * (n : ℤ) ^ 2 → -(2 * (n : ℤ)) ≤ x ∧ x ≤ 2 * (n : ℤ) := fun x hx => by
      constructor <;> nlinarith
    have hle : 4 * q.normZ ≤ 4 * (n : ℤ) ^ 2 := by
      have : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
      omega
    exact ⟨hb q.x0 (by nlinarith), hb q.x1 (by nlinarith), hb q.x2 (by nlinarith), hb q.x3 (by nlinarith)⟩
  · intro q₁ q₂ h
    have hv := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at hv
    exact Subtype.ext (Hurw.ext' hv.1 hv.2.1 hv.2.2.1 hv.2.2.2)

/-- Every primitive triple `(a, b, c)` for odd `n` lifts to a Hurwitz quaternion `q0` of norm `n`
with `q0 * u * q0.conj = 2*(a*i+b*j+c*k)` and `q0 = ofInt n * x + v * y`. -/
private lemma exists_goodHurw_factor {n : ℕ} (hodd : Odd n) (a b c : ℤ)
    (habc : a ^ 2 + b ^ 2 + c ^ 2 = 3 * (n : ℤ) ^ 2)
    (hgcd : tripleGcd (a, b, c) = 1)
    (hmod4 : (a + b + c + (n : ℤ)) % 4 = 0) :
    let v : Hurw := ⟨0, 2 * a, 2 * b, 2 * c, by omega, by omega, by omega⟩
    ∃ q0 x y : Hurw, q0.norm = n ∧ q0 * Hurw.u * q0.conj = v ∧ q0 = Hurw.ofInt n * x + v * y := by
  have hn1 : 1 ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
  intro v
  have hv_normZ : v.normZ = 3 * (n : ℤ) ^ 2 := by
    have h4 := v.four_mul_normZ
    change 4 * v.normZ = 0 ^ 2 + (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 at h4
    nlinarith
  have hv_norm : v.norm = 3 * n ^ 2 := by
    have hcast : (v.norm : ℤ) = ((3 * n ^ 2 : ℕ) : ℤ) := by
      rw [v.coe_norm, hv_normZ]; push_cast; rfl
    exact Int.ofNat.inj hcast
  have hv_conj : v.conj = -v := Hurw.ext' rfl rfl rfl rfl
  -- Step 1: Take g = leftGcd (ofInt n) v
  obtain ⟨g, x, y, r, s, hng, hvg, hg_lin⟩ := Hurw.exists_leftGcd (Hurw.ofInt n) v
  have hofn_norm : (Hurw.ofInt n).norm = n ^ 2 := Hurw.ofInt_norm n
  have hg_norm_dvd_n2 : g.norm ∣ n ^ 2 := ⟨r.norm, by rw [← Hurw.norm_mul, ← hng, hofn_norm]⟩
  -- Show n ∣ g.norm: compute 4 * (ofInt n * x + v * y).normZ!
  have hn_dvd_gn : n ∣ g.norm := by
    have hprod : g * g.conj =
        Hurw.ofInt ((n : ℤ) ^ 2 * x.normZ + 3 * (n : ℤ) ^ 2 * y.normZ) +
        Hurw.ofInt (n : ℤ) * (x * y.conj * (-v) + v * y * x.conj) := by
      have hgc : g.conj = x.conj * Hurw.ofInt n + y.conj * (-v) := by
        have hcadd : ∀ p q : Hurw, (p + q).conj = p.conj + q.conj := fun p q =>
          Hurw.ext' rfl
            (by change -(p.x1 + q.x1) = -p.x1 + -q.x1; ring)
            (by change -(p.x2 + q.x2) = -p.x2 + -q.x2; ring)
            (by change -(p.x3 + q.x3) = -p.x3 + -q.x3; ring)
        have hcn : (Hurw.ofInt n).conj = Hurw.ofInt n := Hurw.ext' rfl rfl rfl rfl
        rw [hg_lin, hcadd, Hurw.conj_mul, Hurw.conj_mul, hcn, hv_conj]
      have hmul_ofInt : ∀ m k : ℤ, Hurw.ofInt m * Hurw.ofInt k = Hurw.ofInt (m * k) := fun m k => by
        rw [Hurw.ofInt_mul]
        exact Hurw.ext' (by change m * (2 * k) = 2 * (m * k); ring)
          (by change m * 0 = 0; ring) (by change m * 0 = 0; ring) (by change m * 0 = 0; ring)
      have hadd_ofInt : ∀ m k : ℤ, Hurw.ofInt m + Hurw.ofInt k = Hurw.ofInt (m + k) := fun m k =>
        Hurw.ext' (by change 2 * m + 2 * k = 2 * (m + k); ring)
          (by change (0 : ℤ) + 0 = 0; ring) (by change (0 : ℤ) + 0 = 0; ring) (by change (0 : ℤ) + 0 = 0; ring)
      have hvv : v * (-v) = Hurw.ofInt (3 * (n : ℤ) ^ 2) := by
        rw [← hv_conj, Hurw.mul_conj, hv_normZ]
      calc g * g.conj
          = (Hurw.ofInt n * x + v * y) * (x.conj * Hurw.ofInt n + y.conj * (-v)) := by rw [hgc, hg_lin]
        _ = Hurw.ofInt n * (x * x.conj) * Hurw.ofInt n + v * (y * y.conj) * (-v) +
            (Hurw.ofInt n * (x * y.conj * (-v)) + v * y * x.conj * Hurw.ofInt n) := by noncomm_ring
        _ = Hurw.ofInt n * Hurw.ofInt x.normZ * Hurw.ofInt n +
            v * Hurw.ofInt y.normZ * (-v) +
            (Hurw.ofInt n * (x * y.conj * (-v)) + Hurw.ofInt n * (v * y * x.conj)) := by
              rw [Hurw.mul_conj x, Hurw.mul_conj y, ← Hurw.ofInt_comm (n : ℤ) (v * y * x.conj)]
        _ = Hurw.ofInt ((n : ℤ) ^ 2 * x.normZ) +
            Hurw.ofInt y.normZ * (v * (-v)) +
            Hurw.ofInt (n : ℤ) * (x * y.conj * (-v) + v * y * x.conj) := by
              have h1 : Hurw.ofInt (n : ℤ) * Hurw.ofInt x.normZ * Hurw.ofInt (n : ℤ) =
                  Hurw.ofInt ((n : ℤ) ^ 2 * x.normZ) := by
                rw [hmul_ofInt, hmul_ofInt]; congr 1; ring
              have h2 : v * Hurw.ofInt y.normZ * (-v) = Hurw.ofInt y.normZ * (v * (-v)) := by
                rw [← Hurw.ofInt_comm y.normZ v, mul_assoc]
              rw [h1, h2, ← mul_add]
        _ = Hurw.ofInt ((n : ℤ) ^ 2 * x.normZ + 3 * (n : ℤ) ^ 2 * y.normZ) +
            Hurw.ofInt (n : ℤ) * (x * y.conj * (-v) + v * y * x.conj) := by
              rw [hvv, hmul_ofInt, hadd_ofInt]; congr 2; ring
    have hx0_even : 2 ∣ (x * y.conj * (-v) + v * y * x.conj).x0 := by
      set z := v * y * x.conj
      have hzc : z.conj = x * y.conj * (-v) := by
        have hcc : x.conj.conj = x := Hurw.ext' rfl (neg_neg _) (neg_neg _) (neg_neg _)
        rw [Hurw.conj_mul, Hurw.conj_mul, hcc, hv_conj, mul_assoc]
      rw [← hzc]
      exact ⟨z.x0, by change z.x0 + z.x0 = 2 * z.x0; ring⟩
    obtain ⟨t0, ht0⟩ := hx0_even
    have hx0_eq := congrArg Hurw.x0 hprod
    rw [Hurw.mul_conj g, Hurw.ofInt_mul] at hx0_eq
    change 2 * g.normZ = 2 * ((n : ℤ) ^ 2 * x.normZ + 3 * (n : ℤ) ^ 2 * y.normZ) +
        (n : ℤ) * (x * y.conj * (-v) + v * y * x.conj).x0 at hx0_eq
    rw [ht0] at hx0_eq
    have hdvdZ : (n : ℤ) ∣ g.normZ :=
      ⟨(n : ℤ) * x.normZ + 3 * (n : ℤ) * y.normZ + t0, by linarith⟩
    rw [← g.coe_norm] at hdvdZ
    exact Int.natCast_dvd_natCast.mp hdvdZ
  -- Now prove g.norm = n!
  have hg_norm : g.norm = n := by
    obtain ⟨d, hd⟩ := hn_dvd_gn
    have hd_dvd_n : d ∣ n := by
      obtain ⟨k, hk⟩ := hg_norm_dvd_n2
      rw [hd] at hk
      exact ⟨k, by nlinarith⟩
    have hr_norm : r.norm = n / d := by
      have h1 : g.norm * r.norm = n ^ 2 := by rw [← Hurw.norm_mul, ← hng, hofn_norm]
      rw [hd] at h1
      have hd_pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; nlinarith)
      have h2 : d * r.norm = n := by nlinarith
      rw [← h2, Nat.mul_div_cancel_left _ hd_pos]
    -- Show g = ofInt d * r.conj!
    have hg_eq : g = Hurw.ofInt (d : ℤ) * r.conj := by
      have h1 : g * (r * r.conj) = Hurw.ofInt (n : ℤ) * r.conj := by
        rw [← mul_assoc, ← hng]
      rw [Hurw.mul_conj r] at h1
      have hr_ne : r.normZ ≠ 0 := by
        have hr_pos : 0 < r.norm := by
          have := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_n)
            (Nat.pos_of_ne_zero (by rintro rfl; simp at hd_dvd_n; omega))
          omega
        have := r.coe_norm; omega
      have hmul_n : (n : ℤ) = (d : ℤ) * r.normZ := by
        have h1' : n = d * r.norm := by
          have := Nat.mul_div_cancel' hd_dvd_n; rw [← hr_norm] at this; exact this.symm
        have h2' : (n : ℤ) = (d : ℤ) * (r.norm : ℤ) := by exact_mod_cast h1'
        rwa [r.coe_norm] at h2'
      rw [hmul_n] at h1
      have h2 : Hurw.ofInt r.normZ * g = Hurw.ofInt r.normZ * (Hurw.ofInt (d : ℤ) * r.conj) := by
        rw [Hurw.ofInt_comm r.normZ g, h1, ← mul_assoc, Hurw.ofInt_mul_ofInt, mul_comm (d : ℤ) r.normZ]
      rw [Hurw.ofInt_mul, Hurw.ofInt_mul] at h2
      exact Hurw.ext'
        (mul_left_cancel₀ hr_ne (congrArg Hurw.x0 h2))
        (mul_left_cancel₀ hr_ne (congrArg Hurw.x1 h2))
        (mul_left_cancel₀ hr_ne (congrArg Hurw.x2 h2))
        (mul_left_cancel₀ hr_ne (congrArg Hurw.x3 h2))
    -- Therefore d divides v = g * s = ofInt d * (r.conj * s)!
    have hv_div : v = Hurw.ofInt (d : ℤ) * (r.conj * s) := by rw [hvg, hg_eq, mul_assoc]
    rw [Hurw.ofInt_mul] at hv_div
    have hd_odd : Odd d := hodd.of_dvd_nat hd_dvd_n
    have hcop2 : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hd_odd
    have hdiv_coord : ∀ z : ℤ, (d : ℤ) ∣ 2 * z → d ∣ z.natAbs := fun z hz => by
      have h2z : d ∣ 2 * z.natAbs := by
        have := Int.natCast_dvd.mp hz; rwa [Int.natAbs_mul] at this
      exact hcop2.dvd_of_dvd_mul_left h2z
    have hda : d ∣ a.natAbs := hdiv_coord a ⟨(r.conj * s).x1, congrArg Hurw.x1 hv_div⟩
    have hdb : d ∣ b.natAbs := hdiv_coord b ⟨(r.conj * s).x2, congrArg Hurw.x2 hv_div⟩
    have hdc : d ∣ c.natAbs := hdiv_coord c ⟨(r.conj * s).x3, congrArg Hurw.x3 hv_div⟩
    have hdg : d ∣ tripleGcd (a, b, c) := Nat.dvd_gcd (Nat.dvd_gcd hda hdb) hdc
    rw [hgcd] at hdg
    have hd1 : d = 1 := Nat.dvd_one.mp hdg
    rw [hd, hd1, mul_one]
  -- Step 2: Prove s * v = ofInt (-3 * n) * g.conj, hence s * g = ofInt n * u' with u' = s * x - 3 * g.conj * y!
  have hgnZ : g.normZ = (n : ℤ) := by have := g.coe_norm; omega
  have hofn_ne : (n : ℤ) ≠ 0 := by omega
  have hcancel_n : ∀ p q : Hurw, Hurw.ofInt (n : ℤ) * p = Hurw.ofInt (n : ℤ) * q → p = q := by
    intro p q h
    rw [Hurw.ofInt_mul, Hurw.ofInt_mul] at h
    exact Hurw.ext'
      (mul_left_cancel₀ hofn_ne (congrArg Hurw.x0 h))
      (mul_left_cancel₀ hofn_ne (congrArg Hurw.x1 h))
      (mul_left_cancel₀ hofn_ne (congrArg Hurw.x2 h))
      (mul_left_cancel₀ hofn_ne (congrArg Hurw.x3 h))
  have hvv : v * v = Hurw.ofInt (-(3 * (n : ℤ) ^ 2)) := by
    have h1 : v * (-v) = Hurw.ofInt (3 * (n : ℤ) ^ 2) := by
      rw [← hv_conj, Hurw.mul_conj, hv_normZ]
    have h2 : -(v * v) = v * (-v) := by noncomm_ring
    have h3 : -(Hurw.ofInt (3 * (n : ℤ) ^ 2)) = Hurw.ofInt (-(3 * (n : ℤ) ^ 2)) :=
      Hurw.ext' (by change -(2 * (3 * (n : ℤ) ^ 2)) = 2 * -(3 * (n : ℤ) ^ 2); ring) rfl rfl rfl
    rw [← h3, ← h1, ← h2, neg_neg]
  have hsv : s * v = Hurw.ofInt (-3 * (n : ℤ)) * g.conj := by
    apply hcancel_n
    calc Hurw.ofInt (n : ℤ) * (s * v)
        = (g.conj * g) * (s * v) := by rw [Hurw.conj_mul_self, hgnZ]
      _ = g.conj * ((g * s) * v) := by noncomm_ring
      _ = g.conj * (v * v) := by rw [← hvg]
      _ = g.conj * Hurw.ofInt (-(3 * (n : ℤ) ^ 2)) := by rw [hvv]
      _ = Hurw.ofInt (-(3 * (n : ℤ) ^ 2)) * g.conj := (Hurw.ofInt_comm _ _).symm
      _ = Hurw.ofInt (n : ℤ) * (Hurw.ofInt (-3 * (n : ℤ)) * g.conj) := by
            rw [← mul_assoc, Hurw.ofInt_mul_ofInt]; congr 2; ring
  set u' : Hurw := s * x + Hurw.ofInt (-3) * g.conj * y
  have hsg : s * g = Hurw.ofInt (n : ℤ) * u' := by
    calc s * g = s * (Hurw.ofInt (n : ℤ) * x + v * y) := by rw [hg_lin]
      _ = s * Hurw.ofInt (n : ℤ) * x + (s * v) * y := by noncomm_ring
      _ = Hurw.ofInt (n : ℤ) * (s * x) + Hurw.ofInt (-3 * (n : ℤ)) * g.conj * y := by
            rw [← Hurw.ofInt_comm (n : ℤ) s, hsv]; noncomm_ring
      _ = Hurw.ofInt (n : ℤ) * (s * x + Hurw.ofInt (-3) * g.conj * y) := by
            rw [mul_add]; congr 1
            rw [← mul_assoc, ← mul_assoc, Hurw.ofInt_mul_ofInt]; congr 3; ring
  have hv_eq_gu' : v = g * u' * g.conj := by
    apply hcancel_n
    calc Hurw.ofInt (n : ℤ) * v = v * Hurw.ofInt (n : ℤ) := Hurw.ofInt_comm _ _
      _ = (g * s) * (g * g.conj) := by rw [← hvg, Hurw.mul_conj, hgnZ]
      _ = g * (s * g) * g.conj := by noncomm_ring
      _ = g * (Hurw.ofInt (n : ℤ) * u') * g.conj := by rw [hsg]
      _ = Hurw.ofInt (n : ℤ) * (g * u' * g.conj) := by
            rw [← mul_assoc g (Hurw.ofInt (n : ℤ)) u', ← Hurw.ofInt_comm (n : ℤ) g]; noncomm_ring
  have hu'_norm : u'.norm = 3 := by
    have h1 : v.norm = g.norm * u'.norm * g.conj.norm := by
      rw [hv_eq_gu', Hurw.norm_mul, Hurw.norm_mul]
    rw [hv_norm, Hurw.conj_norm, hg_norm] at h1
    have hn2_pos : 0 < n ^ 2 := by positivity
    nlinarith
  have hu'_pure : u'.x0 = 0 := by
    have h1 : g * u'.conj * g.conj = -(g * u' * g.conj) := by
      have hcc : g.conj.conj = g := Hurw.ext' rfl (neg_neg _) (neg_neg _) (neg_neg _)
      calc g * u'.conj * g.conj = (g * u' * g.conj).conj := by
            rw [Hurw.conj_mul, Hurw.conj_mul, hcc, mul_assoc]
        _ = v.conj := by rw [← hv_eq_gu']
        _ = -v := hv_conj
        _ = -(g * u' * g.conj) := by rw [hv_eq_gu']
    have h2 : g * (u'.conj + u') * g.conj = 0 := by
      rw [mul_add, add_mul, h1, neg_add_cancel]
    have h3 : Hurw.ofInt (n : ℤ) * (Hurw.ofInt (n : ℤ) * (u'.conj + u')) = 0 := by
      calc Hurw.ofInt (n : ℤ) * (Hurw.ofInt (n : ℤ) * (u'.conj + u'))
          = (g.conj * g) * (u'.conj + u') * (g.conj * g) := by
              rw [Hurw.conj_mul_self, hgnZ, mul_assoc (Hurw.ofInt (n : ℤ)),
                  Hurw.ofInt_comm (n : ℤ) (u'.conj + u')]
        _ = g.conj * (g * (u'.conj + u') * g.conj) * g := by noncomm_ring
        _ = 0 := by rw [h2, mul_zero, zero_mul]
    have h4 : u'.conj + u' = 0 := hcancel_n _ _ (hcancel_n _ _ (by simpa using h3))
    have hx0 := congrArg Hurw.x0 h4
    change u'.x0 + u'.x0 = 0 at hx0; omega
  have hu'_cases : ∃ ε : Hurw, ε.norm = 1 ∧ (u' = ε * Hurw.u * ε.conj ∨ u' = -(ε * Hurw.u * ε.conj)) :=
    Hurw.pure_norm3_cases u' hu'_pure hu'_norm
  obtain ⟨ε0, hε0_norm, hε0_or⟩ := hu'_cases
  have hpos : u' = ε0 * Hurw.u * ε0.conj := by
    rcases hε0_or with hpos | hneg
    · exact hpos
    · exfalso
      set qneg := g * ε0
      have hqneg_norm : qneg.norm = n := by rw [Hurw.norm_mul, hg_norm, hε0_norm, mul_one]
      have hqneg_v : qneg * Hurw.u * qneg.conj = -v := by
        calc qneg * Hurw.u * qneg.conj = g * (ε0 * Hurw.u * ε0.conj) * g.conj := by
              dsimp only [qneg]; rw [Hurw.conj_mul]; noncomm_ring
          _ = g * (-u') * g.conj := by rw [hneg, neg_neg]
          _ = -(g * u' * g.conj) := by noncomm_ring
          _ = -v := by rw [← hv_eq_gu']
      have hcu := (Hurw.conjU_coords qneg).2.2.2.2.2
      rw [hqneg_v] at hcu
      have hqnegZ : qneg.normZ = (n : ℤ) := by have := qneg.coe_norm; omega
      rw [hqnegZ] at hcu
      change (-(2 * a) / 2 + -(2 * b) / 2 + -(2 * c) / 2 + (n : ℤ)) % 4 = 0 at hcu
      obtain ⟨m, hm⟩ := hodd
      omega
  have hq0_norm : (g * ε0).norm = n := by rw [Hurw.norm_mul, hg_norm, hε0_norm, mul_one]
  have hq0_v : (g * ε0) * Hurw.u * (g * ε0).conj = v := by
    calc (g * ε0) * Hurw.u * (g * ε0).conj = g * (ε0 * Hurw.u * ε0.conj) * g.conj := by
          rw [Hurw.conj_mul]; simp only [mul_assoc]
      _ = g * u' * g.conj := by rw [← hpos]
      _ = v := hv_eq_gu'.symm
  exact ⟨g * ε0, x * ε0, y * ε0, hq0_norm, hq0_v, by rw [hg_lin]; noncomm_ring⟩

/-- For every odd `n ≥ 1`, `6 * pq n = Nat.card (GoodHurw n)`. -/
private lemma six_mul_pq_eq_card_goodHurw (n : ℕ) (hodd : Odd n) :
    6 * pq n = Nat.card (GoodHurw n) := by
  have hn1 : 1 ≤ n := by obtain ⟨m, rfl⟩ := hodd; omega
  have hofn_ne : (n : ℤ) ≠ 0 := by omega
  have hcancel_n : ∀ p q : Hurw, Hurw.ofInt (n : ℤ) * p = Hurw.ofInt (n : ℤ) * q → p = q := by
    intro p q h
    rw [Hurw.ofInt_mul, Hurw.ofInt_mul] at h
    exact Hurw.ext'
      (mul_left_cancel₀ hofn_ne (congrArg Hurw.x0 h))
      (mul_left_cancel₀ hofn_ne (congrArg Hurw.x1 h))
      (mul_left_cancel₀ hofn_ne (congrArg Hurw.x2 h))
      (mul_left_cancel₀ hofn_ne (congrArg Hurw.x3 h))
  rw [primQuad_equiv_primTriple n hodd]
  haveI := finite_primTripleSet n
  haveI := finite_goodHurw n
  haveI := Fintype.ofFinite (PrimTripleSet n)
  haveI := Fintype.ofFinite (GoodHurw n)
  let π : GoodHurw n → PrimTripleSet n := fun q =>
    have hc := Hurw.conjU_coords q.1
    ⟨Hurw.conjU q.1,
     by
       have hqZ : q.1.normZ = (n : ℤ) := by have := q.1.coe_norm; omega
       exact ⟨by simpa [Hurw.conjU, hqZ] using hc.2.2.2.2.1,
              q.2.2,
              by simpa [Hurw.conjU, hqZ] using hc.2.2.2.2.2⟩⟩
  have hfiber : ∀ t : PrimTripleSet n,
      (Finset.univ.filter fun q : GoodHurw n => π q = t).card = 6 := by
    rintro ⟨⟨a, b, c⟩, habc, hgcd, hmod4⟩
    dsimp only at habc hmod4
    let v : Hurw := ⟨0, 2 * a, 2 * b, 2 * c, by omega, by omega, by omega⟩
    obtain ⟨q0, x, y, hq0_norm, hq0_v, hq0_lin⟩ := exists_goodHurw_factor hodd a b c habc hgcd hmod4
    have hq0_cu : Hurw.conjU q0 = (a, b, c) := by
      dsimp only [Hurw.conjU]; rw [hq0_v]
      exact Prod.ext (by change (2 * a) / 2 = a; omega)
        (Prod.ext (by change (2 * b) / 2 = b; omega) (by change (2 * c) / 2 = c; omega))
    have hq0Z : q0.normZ = (n : ℤ) := by have := q0.coe_norm; omega
    have hbij : (Finset.univ.filter fun q : GoodHurw n => π q = ⟨(a, b, c), habc, hgcd, hmod4⟩).card =
        (Hurw.unitFinset.filter fun ε => ε * Hurw.u * ε.conj = Hurw.u).card := by
      refine (Finset.card_bij
        (fun (ε : Hurw) hε =>
          let hε_mem := (Finset.mem_filter.mp hε).1
          let hε_stab := (Finset.mem_filter.mp hε).2
          let hε_norm : ε.norm = 1 := (Hurw.mem_unitFinset_iff ε).mp hε_mem
          have hconj : (q0 * ε) * Hurw.u * (q0 * ε).conj = q0 * Hurw.u * q0.conj := by
            rw [Hurw.conj_mul]
            calc q0 * ε * Hurw.u * (ε.conj * q0.conj)
                = q0 * (ε * Hurw.u * ε.conj) * q0.conj := by simp only [mul_assoc]
              _ = q0 * Hurw.u * q0.conj := by rw [hε_stab]
          have hcu : Hurw.conjU (q0 * ε) = Hurw.conjU q0 := by
            dsimp only [Hurw.conjU]; rw [hconj]
          (⟨q0 * ε, by rw [Hurw.norm_mul, hq0_norm, hε_norm, mul_one], by rw [hcu, hq0_cu]; exact hgcd⟩ : GoodHurw n))
        ?_ ?_ ?_).symm
      · intro ε hε
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
        have hε_stab := (Finset.mem_filter.mp hε).2
        have hconj : (q0 * ε) * Hurw.u * (q0 * ε).conj = q0 * Hurw.u * q0.conj := by
          rw [Hurw.conj_mul]
          calc q0 * ε * Hurw.u * (ε.conj * q0.conj)
              = q0 * (ε * Hurw.u * ε.conj) * q0.conj := by simp only [mul_assoc]
            _ = q0 * Hurw.u * q0.conj := by rw [hε_stab]
        change Hurw.conjU (q0 * ε) = (a, b, c)
        dsimp only [Hurw.conjU]; rw [hconj]
        exact hq0_cu
      · intro ε₁ _ ε₂ _ heq
        have hv12 : q0 * ε₁ = q0 * ε₂ := congrArg Subtype.val heq
        apply hcancel_n
        calc Hurw.ofInt (n : ℤ) * ε₁ = (q0.conj * q0) * ε₁ := by rw [Hurw.conj_mul_self, hq0Z]
          _ = q0.conj * (q0 * ε₁) := by rw [mul_assoc]
          _ = q0.conj * (q0 * ε₂) := by rw [hv12]
          _ = (q0.conj * q0) * ε₂ := by rw [← mul_assoc]
          _ = Hurw.ofInt (n : ℤ) * ε₂ := by rw [Hurw.conj_mul_self, hq0Z]
      · intro q hq
        have hq_eq : π q = ⟨(a, b, c), habc, hgcd, hmod4⟩ := (Finset.mem_filter.mp hq).2
        have hq_v : q.1 * Hurw.u * q.1.conj = v := by
          rcases Hurw.conjU_coords q.1 with ⟨hc0, hc1, hc2, hc3, _, _⟩
          have hcu : Hurw.conjU q.1 = (a, b, c) := congrArg Subtype.val hq_eq
          dsimp only [Hurw.conjU] at hcu
          simp only [Prod.mk.injEq] at hcu
          rcases hcu with ⟨h1, h2, h3⟩
          exact Hurw.ext' hc0 (by change _ = 2 * a; omega) (by change _ = 2 * b; omega) (by change _ = 2 * c; omega)
        have hq_normZ : q.1.normZ = (n : ℤ) := by have := q.1.coe_norm; have := q.2.1; omega
        set δ := q.1.conj * x + Hurw.u * q.1.conj * y
        have hδ : q0 = q.1 * δ := by
          calc q0 = Hurw.ofInt (n : ℤ) * x + v * y := hq0_lin
            _ = (q.1 * q.1.conj) * x + (q.1 * Hurw.u * q.1.conj) * y := by
                  rw [Hurw.mul_conj, hq_normZ, hq_v]
            _ = q.1 * δ := by dsimp only [δ]; noncomm_ring
        have hδ_norm : δ.norm = 1 := by
          have h1 : q0.norm = q.1.norm * δ.norm := by rw [hδ, Hurw.norm_mul]
          rw [hq0_norm, q.2.1] at h1
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (h1.symm.trans (mul_one n).symm)
        set ε := δ.conj
        have hε_norm : ε.norm = 1 := by rw [Hurw.conj_norm, hδ_norm]
        have hq0_mul_ε : q0 * ε = q.1 := by
          have h1 : δ * ε = 1 := by
            dsimp only [ε]; rw [Hurw.mul_conj]
            have c1 := δ.coe_norm
            have : δ.normZ = 1 := by omega
            rw [this]; rfl
          calc q0 * ε = (q.1 * δ) * ε := by rw [hδ]
            _ = q.1 * (δ * ε) := by rw [mul_assoc]
            _ = q.1 := by rw [h1, mul_one]
        have hε_stab : ε * Hurw.u * ε.conj = Hurw.u := by
          have h1 : q0 * (ε * Hurw.u * ε.conj) * q0.conj = q0 * Hurw.u * q0.conj := by
            calc q0 * (ε * Hurw.u * ε.conj) * q0.conj
                = (q0 * ε) * Hurw.u * (q0 * ε).conj := by rw [Hurw.conj_mul]; simp only [mul_assoc]
              _ = q.1 * Hurw.u * q.1.conj := by rw [hq0_mul_ε]
              _ = v := hq_v
              _ = q0 * Hurw.u * q0.conj := hq0_v.symm
          apply hcancel_n; apply hcancel_n
          calc Hurw.ofInt (n : ℤ) * (Hurw.ofInt (n : ℤ) * (ε * Hurw.u * ε.conj))
              = (q0.conj * q0) * (ε * Hurw.u * ε.conj) * (q0.conj * q0) := by
                  rw [Hurw.conj_mul_self, hq0Z, mul_assoc (Hurw.ofInt (n : ℤ)),
                      Hurw.ofInt_comm (n : ℤ) (ε * Hurw.u * ε.conj)]
            _ = q0.conj * (q0 * (ε * Hurw.u * ε.conj) * q0.conj) * q0 := by simp only [mul_assoc]
            _ = q0.conj * (q0 * Hurw.u * q0.conj) * q0 := by rw [h1]
            _ = (q0.conj * q0) * Hurw.u * (q0.conj * q0) := by simp only [mul_assoc]
            _ = Hurw.ofInt (n : ℤ) * (Hurw.ofInt (n : ℤ) * Hurw.u) := by
                  rw [Hurw.conj_mul_self, hq0Z, mul_assoc (Hurw.ofInt (n : ℤ)),
                      Hurw.ofInt_comm (n : ℤ) Hurw.u]
        refine ⟨ε, Finset.mem_filter.mpr ⟨(Hurw.mem_unitFinset_iff ε).mpr hε_norm, hε_stab⟩, ?_⟩
        exact Subtype.ext hq0_mul_ε
    rw [hbij, Hurw.card_stabU]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := π)
    (s := (Finset.univ : Finset (GoodHurw n))) (t := (Finset.univ : Finset (PrimTripleSet n)))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hpart
  rw [hpart]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-! ## Section 5: `Hurw / n*Hurw ≅ M₂(ZMod n)` and `pq n = 4 * |GoodP1 n|` for odd `n` -/

/-- For every odd prime `p`, there exist `a, b : ZMod p` with `a^2 + b^2 = -1`. -/
private lemma exists_sq_add_sq_eq_neg_one_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let T : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => -1 - y ^ 2)
  -- Each square x^2 has at most 2 preimages (x and -x), so 2 * S.card ≥ p + 1!
  have hcardS : p + 1 ≤ 2 * S.card := by
    have h1 : ∀ z ∈ S, (Finset.univ.filter fun x : ZMod p => x ^ 2 = z).card ≤ if z = 0 then 1 else 2 := by
      intro z _
      by_cases hz : z = 0
      · subst hz
        rw [if_pos rfl]
        have hsub : (Finset.univ.filter fun x : ZMod p => x ^ 2 = 0) ⊆ {0} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff] at hx
          simp [hx]
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · rw [if_neg hz]
        have hne : (Finset.univ.filter fun x : ZMod p => x ^ 2 = z).Nonempty →
            ∃ x0 : ZMod p, (Finset.univ.filter fun x : ZMod p => x ^ 2 = z) ⊆ {x0, -x0} := by
          rintro ⟨x0, hx0⟩
          have hx0_sq : x0 ^ 2 = z := (Finset.mem_filter.mp hx0).2
          refine ⟨x0, fun x hx => ?_⟩
          have hx_sq : x ^ 2 = x0 ^ 2 := ((Finset.mem_filter.mp hx).2).trans hx0_sq.symm
          have hfac : (x - x0) * (x + x0) = 0 := by linear_combination hx_sq
          rcases mul_eq_zero.mp hfac with h | h
          · simp [sub_eq_zero.mp h]
          · simp [eq_neg_of_add_eq_zero_left h]
        by_cases hne' : (Finset.univ.filter fun x : ZMod p => x ^ 2 = z).Nonempty
        · obtain ⟨x0, hsub⟩ := hne hne'
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne']; simp
    have h0_mem : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun x : ZMod p => x ^ 2)
      (s := Finset.univ) (t := S) (fun x _ => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
    rw [Finset.card_univ, ZMod.card] at hsum
    have hle : p ≤ ∑ z ∈ S, (if z = 0 then 1 else 2) :=
      hsum.le.trans (Finset.sum_le_sum h1)
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    have hsum_eval : ∑ z ∈ S, (if z = 0 then 1 else 2) = 2 * S.card - 1 := by
      rw [← Finset.add_sum_erase _ _ h0_mem, if_pos rfl]
      have hrest : ∑ z ∈ S.erase 0, (if z = 0 then 1 else 2) = (S.erase 0).card * 2 := by
        calc ∑ z ∈ S.erase 0, (if z = 0 then 1 else 2)
            = ∑ _z ∈ S.erase 0, 2 := Finset.sum_congr rfl fun z hz => if_neg (Finset.ne_of_mem_erase hz)
          _ = (S.erase 0).card * 2 := by simp
      rw [hrest, Finset.card_erase_of_mem h0_mem]
      omega
    omega
  have hcardT : T.card = S.card := by
    refine Finset.card_bij (fun z _ => -1 - z) ?_ ?_ ?_
    · intro z hz
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
      have h1 : -1 - (-1 - y ^ 2) = y ^ 2 := by ring
      rw [h1]
      exact Finset.mem_image_of_mem (fun x : ZMod p => x ^ 2) (Finset.mem_univ y)
    · intro z₁ _ z₂ _ h; linear_combination -h
    · intro w hw
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨-1 - y ^ 2, Finset.mem_image_of_mem (fun x : ZMod p => -1 - x ^ 2) (Finset.mem_univ y), by ring⟩
  have hnonempty : (S ∩ T).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S T := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hle : (S ∪ T).card ≤ p := by
      calc (S ∪ T).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
        _ = p := ZMod.card p
    rw [Finset.card_union_of_disjoint hdisj, hcardT] at hle
    omega
  obtain ⟨z, hz⟩ := hnonempty
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
  exact ⟨a, b, by linear_combination ha - hb⟩

/-- Hensel lift to odd prime powers `p^k`: `∃ a b : ZMod (p^k), a^2 + b^2 = -1`. -/
private lemma exists_sq_add_sq_eq_neg_one_prime_pow (p k : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ a b : ZMod (p ^ k), a ^ 2 + b ^ 2 = -1 := by
  induction k with
  | zero => rw [pow_zero]; exact ⟨0, 0, Subsingleton.elim _ _⟩
  | succ k ih =>
    cases k with
    | zero =>
      rw [pow_one]; exact exists_sq_add_sq_eq_neg_one_prime p hp hodd
    | succ k' =>
      obtain ⟨a0, b0, h0⟩ := ih
      have hp_pos : 0 < p := hp.pos
      haveI : NeZero (p ^ (k' + 1)) := ⟨by positivity⟩
      haveI : NeZero (p ^ (k' + 2)) := ⟨by positivity⟩
      set a : ℤ := (a0.val : ℤ)
      set b : ℤ := (b0.val : ℤ)
      have hdvd : ((p ^ (k' + 1) : ℕ) : ℤ) ∣ a ^ 2 + b ^ 2 + 1 := by
        have hcast : ((a ^ 2 + b ^ 2 + 1 : ℤ) : ZMod (p ^ (k' + 1))) = 0 := by
          push_cast [a, b]
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h0, neg_add_cancel]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
      obtain ⟨c, hc⟩ := hdvd
      have hnotboth : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := by
        rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
        have hp_dvd_pk : (p : ℤ) ∣ ((p ^ (k' + 1) : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))
        have hp_dvd_sum : (p : ℤ) ∣ a ^ 2 + b ^ 2 + 1 := dvd_trans hp_dvd_pk ⟨c, hc⟩
        have hp_dvd_ab : (p : ℤ) ∣ a ^ 2 + b ^ 2 := ⟨(p : ℤ) * (a' ^ 2 + b' ^ 2), by rw [ha', hb']; ring⟩
        have hp_dvd_1 : (p : ℤ) ∣ 1 := by
          have : (1 : ℤ) = (a ^ 2 + b ^ 2 + 1) - (a ^ 2 + b ^ 2) := by ring
          rw [this]; exact dvd_sub hp_dvd_sum hp_dvd_ab
        have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp_dvd_1)
        exact hp.not_dvd_one this
      have hstep : ∀ x y : ℤ, x ^ 2 + y ^ 2 + 1 = ((p ^ (k' + 1) : ℕ) : ℤ) * c → ¬ ((p : ℤ) ∣ x) →
          ∃ a' b' : ZMod (p ^ (k' + 2)), a' ^ 2 + b' ^ 2 = -1 := by
        intro x y hxy hpx
        haveI : Fact p.Prime := ⟨hp⟩
        have hx0 : (x : ZMod p) ≠ 0 := fun h => hpx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h)
        have h20 : (2 : ZMod p) ≠ 0 := by
          intro h
          have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
          have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2dvd
          subst hp2; exact Nat.not_odd_iff_even.mpr even_two hodd
        set tZ : ZMod p := -(c : ZMod p) * (2 * (x : ZMod p))⁻¹
        set t : ℤ := (tZ.val : ℤ)
        have ht_mod : (p : ℤ) ∣ c + 2 * x * t := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          push_cast [t]
          rw [ZMod.natCast_zmod_val]
          dsimp only [tZ]
          have h2x : (2 : ZMod p) * (x : ZMod p) ≠ 0 := mul_ne_zero h20 hx0
          calc (c : ZMod p) + 2 * (x : ZMod p) * (-(c : ZMod p) * (2 * (x : ZMod p))⁻¹)
              = (c : ZMod p) - (c : ZMod p) * ((2 * (x : ZMod p)) * (2 * (x : ZMod p))⁻¹) := by ring
            _ = (c : ZMod p) - (c : ZMod p) * 1 := by rw [mul_inv_cancel₀ h2x]
            _ = 0 := by ring
        obtain ⟨d, hd⟩ := ht_mod
        set x' : ℤ := x + ((p ^ (k' + 1) : ℕ) : ℤ) * t
        have hdvd2 : ((p ^ (k' + 2) : ℕ) : ℤ) ∣ x' ^ 2 + y ^ 2 + 1 := by
          refine ⟨d + ((p ^ k' : ℕ) : ℤ) * t ^ 2, ?_⟩
          have hpk : ((p ^ (k' + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k' : ℕ) : ℤ) := by
            push_cast [pow_succ']; ring
          have hpk2 : ((p ^ (k' + 2) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k' + 1) : ℕ) : ℤ) := by
            push_cast [pow_succ']; ring
          calc x' ^ 2 + y ^ 2 + 1
              = (x ^ 2 + y ^ 2 + 1) + 2 * x * ((p ^ (k' + 1) : ℕ) : ℤ) * t +
                  ((p ^ (k' + 1) : ℕ) : ℤ) ^ 2 * t ^ 2 := by dsimp only [x']; ring
            _ = ((p ^ (k' + 1) : ℕ) : ℤ) * (c + 2 * x * t) +
                  ((p ^ (k' + 1) : ℕ) : ℤ) * ((p : ℤ) * ((p ^ k' : ℕ) : ℤ)) * t ^ 2 := by
                    rw [hxy, ← hpk]; ring
            _ = ((p ^ (k' + 1) : ℕ) : ℤ) * ((p : ℤ) * d) +
                  ((p ^ (k' + 2) : ℕ) : ℤ) * ((p ^ k' : ℕ) : ℤ) * t ^ 2 := by
                    rw [hd, hpk2]; ring
            _ = ((p ^ (k' + 2) : ℕ) : ℤ) * (d + ((p ^ k' : ℕ) : ℤ) * t ^ 2) := by
                    rw [hpk2]; ring
        refine ⟨(x' : ZMod (p ^ (k' + 2))), (y : ZMod (p ^ (k' + 2))), ?_⟩
        have h0' : ((x' ^ 2 + y ^ 2 + 1 : ℤ) : ZMod (p ^ (k' + 2))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd2
        push_cast at h0'
        exact eq_neg_of_add_eq_zero_left h0'
      by_cases hpa : (p : ℤ) ∣ a
      · have hpb : ¬ ((p : ℤ) ∣ b) := fun h => hnotboth ⟨hpa, h⟩
        exact hstep b a (by linarith) hpb
      · exact hstep a b hc hpa

/-- For every odd `n ≥ 1`, there exist `a, b : ZMod n` with `a^2 + b^2 = -1`. -/
private lemma exists_sq_add_sq_eq_neg_one (n : ℕ) (hodd : Odd n) :
    ∃ a b : ZMod n, a ^ 2 + b ^ 2 = -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, 0, Subsingleton.elim _ _⟩
    · have hn_pos : 1 ≤ n := by obtain ⟨t, rfl⟩ := hodd; omega
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      set k := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd (by omega) hpn
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hm_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hcop : Nat.Coprime (p ^ k) m := by
        have hnp : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
        exact (hp.coprime_iff_not_dvd.mpr hnp).pow_left k
      have hp_odd : Odd p := hodd.of_dvd_nat hpn
      have hm_odd : Odd m := hodd.of_dvd_nat ⟨p ^ k, by linarith [hm_eq]⟩
      obtain ⟨a1, b1, h1⟩ := exists_sq_add_sq_eq_neg_one_prime_pow p k hp hp_odd
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (by positivity)
      have hm_lt : m < n := by rw [hm_eq]; exact lt_mul_of_one_lt_left hm_pos hpk_gt1
      obtain ⟨a2, b2, h2⟩ := ih m hm_lt hm_odd
      let e := (ZMod.chineseRemainder hcop).trans (RingEquiv.refl _)
      -- Transport along hm_eq
      let crt : ZMod n ≃+* ZMod (p ^ k) × ZMod m :=
        (ZMod.ringEquivCongr hm_eq).trans (ZMod.chineseRemainder hcop)
      refine ⟨crt.symm (a1, a2), crt.symm (b1, b2), ?_⟩
      apply crt.injective
      simp only [map_add, map_pow, map_neg, map_one, RingEquiv.apply_symm_apply]
      ext <;> simp [h1, h2]

/-- Explicit ring hom `φ : Hurw → Matrix (Fin 2) (Fin 2) (ZMod n)` for odd `n` with `a^2 + b^2 = -1`. -/
private def phiMat {n : ℕ} (a b : ZMod n) (q : Hurw) : Matrix (Fin 2) (Fin 2) (ZMod n) :=
  let inv2 : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)
  inv2 • !![(q.x0 : ZMod n) + a * q.x1 + b * q.x3, b * q.x1 - q.x2 - a * q.x3;
            b * q.x1 + q.x2 - a * q.x3, (q.x0 : ZMod n) - a * q.x1 - b * q.x3]

private lemma two_mul_inv2 {n : ℕ} (hodd : Odd n) :
    (2 : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n) = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  have h1 : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
      (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := by push_cast; ring
  rw [h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma phiMat_add {n : ℕ} (a b : ZMod n) (p q : Hurw) :
    phiMat a b (p + q) = phiMat a b p + phiMat a b q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [phiMat, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, smul_eq_mul,
      show (p + q).x0 = p.x0 + q.x0 from rfl, show (p + q).x1 = p.x1 + q.x1 from rfl,
      show (p + q).x2 = p.x2 + q.x2 from rfl, show (p + q).x3 = p.x3 + q.x3 from rfl, Int.cast_add];
     ring)

private lemma phiMat_one {n : ℕ} (hodd : Odd n) (a b : ZMod n) :
    phiMat a b 1 = 1 := by
  have h2 := two_mul_inv2 hodd
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [phiMat, Matrix.one_apply, show (1 : Hurw).x0 = 2 from rfl,
      show (1 : Hurw).x1 = 0 from rfl, show (1 : Hurw).x2 = 0 from rfl,
      show (1 : Hurw).x3 = 0 from rfl];
     try linear_combination h2)

private lemma phiMat_mul {n : ℕ} (hodd : Odd n) {a b : ZMod n} (hab : a ^ 2 + b ^ 2 = -1)
    (p q : Hurw) : phiMat a b (p * q) = phiMat a b p * phiMat a b q := by
  have h2 := two_mul_inv2 hodd
  set inv2 : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)
  have h2' : (2 : ZMod n) * inv2 = 1 := h2
  have h4' : (4 : ZMod n) * inv2 ^ 2 = 1 := by linear_combination (2 * inv2 + 1) * h2'
  have hcancel4 : ∀ x y : ZMod n, (4 : ZMod n) * x = (4 : ZMod n) * y → x = y := fun x y h => by
    linear_combination inv2 ^ 2 * h - (x - y) * h4'
  have ha2 : a ^ 2 = -1 - b ^ 2 := eq_sub_of_add_eq hab
  have hc := Hurw.two_mul_coords p q
  have hc0 : (2 : ZMod n) * ((p * q).x0 : ZMod n) =
      p.x0 * q.x0 - p.x1 * q.x1 - p.x2 * q.x2 - p.x3 * q.x3 := by
    have := congrArg (Int.cast (R := ZMod n)) hc.1; push_cast at this; exact this
  have hc1 : (2 : ZMod n) * ((p * q).x1 : ZMod n) =
      p.x0 * q.x1 + p.x1 * q.x0 + p.x2 * q.x3 - p.x3 * q.x2 := by
    have := congrArg (Int.cast (R := ZMod n)) hc.2.1; push_cast at this; exact this
  have hc2 : (2 : ZMod n) * ((p * q).x2 : ZMod n) =
      p.x0 * q.x2 - p.x1 * q.x3 + p.x2 * q.x0 + p.x3 * q.x1 := by
    have := congrArg (Int.cast (R := ZMod n)) hc.2.2.1; push_cast at this; exact this
  have hc3 : (2 : ZMod n) * ((p * q).x3 : ZMod n) =
      p.x0 * q.x3 + p.x1 * q.x2 - p.x2 * q.x1 + p.x3 * q.x0 := by
    have := congrArg (Int.cast (R := ZMod n)) hc.2.2.2; push_cast at this; exact this
  have hmul2 : ∀ x y : ZMod n, (2 : ZMod n) * x = y → x = inv2 * y := fun x y h => by
    linear_combination inv2 * h - x * h2'
  have e0 := hmul2 _ _ hc0
  have e1 := hmul2 _ _ hc1
  have e2 := hmul2 _ _ hc2
  have e3 := hmul2 _ _ hc3
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [phiMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, smul_eq_mul,
      e0, e1, e2, e3];
     apply hcancel4;
     have hstep : ∀ A B C D E : ZMod n,
         4 * (inv2 * (inv2 * A + B * (inv2 * C) + D * (inv2 * E))) =
         (4 * inv2 ^ 2) * (A + B * C + D * E) := fun _ _ _ _ _ => by ring
     have hstepL : ∀ A B C D E : ZMod n,
         4 * (inv2 * (A * (inv2 * B) - inv2 * C - D * (inv2 * E))) =
         (4 * inv2 ^ 2) * (A * B - C - D * E) := fun _ _ _ _ _ => by ring
     have hstepL2 : ∀ A B C D E : ZMod n,
         4 * (inv2 * (A * (inv2 * B) + inv2 * C - D * (inv2 * E))) =
         (4 * inv2 ^ 2) * (A * B + C - D * E) := fun _ _ _ _ _ => by ring
     have hstepL3 : ∀ A B C D E : ZMod n,
         4 * (inv2 * (inv2 * A - B * (inv2 * C) - D * (inv2 * E))) =
         (4 * inv2 ^ 2) * (A - B * C - D * E) := fun _ _ _ _ _ => by ring
     have hstepR : ∀ A B C D : ZMod n,
         4 * (inv2 * A * (inv2 * B) + inv2 * C * (inv2 * D)) =
         (4 * inv2 ^ 2) * (A * B + C * D) := fun _ _ _ _ => by ring
     rw [hstepR]
     first | rw [hstep] | rw [hstepL] | rw [hstepL2] | rw [hstepL3]
     rw [h4', one_mul, one_mul]
     ring_nf
     simp only [ha2]
     ring)

private lemma phiMat_conj {n : ℕ} (a b : ZMod n) (q : Hurw) :
    phiMat a b q.conj = Matrix.adjugate (phiMat a b q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [phiMat, Matrix.adjugate_fin_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, smul_eq_mul,
      show q.conj.x0 = q.x0 from rfl, show q.conj.x1 = -q.x1 from rfl,
      show q.conj.x2 = -q.x2 from rfl, show q.conj.x3 = -q.x3 from rfl, Int.cast_neg];
     ring)

private lemma phiMat_det {n : ℕ} (hodd : Odd n) {a b : ZMod n} (hab : a ^ 2 + b ^ 2 = -1)
    (q : Hurw) : Matrix.det (phiMat a b q) = (q.norm : ZMod n) := by
  have h2 := two_mul_inv2 hodd
  set inv2 : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)
  have h2' : (2 : ZMod n) * inv2 = 1 := h2
  have h4' : (4 : ZMod n) * inv2 ^ 2 = 1 := by linear_combination (2 * inv2 + 1) * h2'
  have hcancel4 : ∀ x y : ZMod n, (4 : ZMod n) * x = (4 : ZMod n) * y → x = y := fun x y h => by
    linear_combination inv2 ^ 2 * h - (x - y) * h4'
  have ha2 : a ^ 2 = -1 - b ^ 2 := eq_sub_of_add_eq hab
  have h4 := q.four_mul_normZ
  have hc := q.coe_norm
  have h4Z : (4 : ZMod n) * (q.norm : ZMod n) =
      (q.x0 : ZMod n) ^ 2 + (q.x1 : ZMod n) ^ 2 + (q.x2 : ZMod n) ^ 2 + (q.x3 : ZMod n) ^ 2 := by
    have := congrArg (Int.cast (R := ZMod n)) h4
    rw [← hc] at this
    push_cast at this
    exact this
  apply hcancel4
  simp only [phiMat, Matrix.det_fin_two, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [h4Z]
  have hstep : 4 * (inv2 * ((q.x0 : ZMod n) + a * ↑q.x1 + b * ↑q.x3) * (inv2 * (↑q.x0 - a * ↑q.x1 - b * ↑q.x3)) -
      inv2 * (b * ↑q.x1 - ↑q.x2 - a * ↑q.x3) * (inv2 * (b * ↑q.x1 + ↑q.x2 - a * ↑q.x3))) =
      (4 * inv2 ^ 2) * (((q.x0 : ZMod n) + a * ↑q.x1 + b * ↑q.x3) * (↑q.x0 - a * ↑q.x1 - b * ↑q.x3) -
      (b * ↑q.x1 - ↑q.x2 - a * ↑q.x3) * (b * ↑q.x1 + ↑q.x2 - a * ↑q.x3)) := by ring
  rw [hstep, h4', one_mul]
  calc ((q.x0 : ZMod n) + a * ↑q.x1 + b * ↑q.x3) * (↑q.x0 - a * ↑q.x1 - b * ↑q.x3) -
        (b * ↑q.x1 - ↑q.x2 - a * ↑q.x3) * (b * ↑q.x1 + ↑q.x2 - a * ↑q.x3)
      = (q.x0 : ZMod n) ^ 2 + (q.x2 : ZMod n) ^ 2 - (a ^ 2 + b ^ 2) * ((q.x1 : ZMod n) ^ 2 + (q.x3 : ZMod n) ^ 2) := by ring
    _ = (q.x0 : ZMod n) ^ 2 + (q.x1 : ZMod n) ^ 2 + (q.x2 : ZMod n) ^ 2 + (q.x3 : ZMod n) ^ 2 := by rw [hab]; ring

private lemma phiMat_surjective {n : ℕ} (hodd : Odd n) {a b : ZMod n} (hab : a ^ 2 + b ^ 2 = -1)
    (M : Matrix (Fin 2) (Fin 2) (ZMod n)) : ∃ q : Hurw, phiMat a b q = M := by
  haveI : NeZero n := ⟨by obtain ⟨k, rfl⟩ := hodd; omega⟩
  have h2 := two_mul_inv2 hodd
  set inv2 : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)
  have h2' : (2 : ZMod n) * inv2 = 1 := h2
  have hcancel2 : ∀ x y : ZMod n, (2 : ZMod n) * x = (2 : ZMod n) * y → x = y := fun x y h => by
    linear_combination inv2 * h - (x - y) * h2'
  have ha2 : a ^ 2 = -1 - b ^ 2 := eq_sub_of_add_eq hab
  set m00 := M 0 0; set m01 := M 0 1; set m10 := M 1 0; set m11 := M 1 1
  set z0 : ZMod n := inv2 * (m00 + m11)
  set z2 : ZMod n := inv2 * (m10 - m01)
  set z1 : ZMod n := -inv2 * (a * (m00 - m11) + b * (m01 + m10))
  set z3 : ZMod n := -inv2 * (b * (m00 - m11) - a * (m01 + m10))
  have h2z0 : (2 : ZMod n) * z0 = m00 + m11 := by
    dsimp only [z0]; linear_combination (m00 + m11) * h2'
  have h2z2 : (2 : ZMod n) * z2 = m10 - m01 := by
    dsimp only [z2]; linear_combination (m10 - m01) * h2'
  have h2z1 : (2 : ZMod n) * z1 = -(a * (m00 - m11) + b * (m01 + m10)) := by
    dsimp only [z1]; linear_combination -(a * (m00 - m11) + b * (m01 + m10)) * h2'
  have h2z3 : (2 : ZMod n) * z3 = -(b * (m00 - m11) - a * (m01 + m10)) := by
    dsimp only [z3]; linear_combination -(b * (m00 - m11) - a * (m01 + m10)) * h2'
  let q : Hurw := ⟨2 * (z0.val : ℤ), 2 * (z1.val : ℤ), 2 * (z2.val : ℤ), 2 * (z3.val : ℤ),
    by omega, by omega, by omega⟩
  refine ⟨q, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [phiMat, q, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, smul_eq_mul,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val,
      h2z0, h2z1, h2z2, h2z3];
     apply hcancel2;
     have h2o : ∀ u : ZMod n, 2 * (inv2 * u) = u := fun u => by linear_combination u * h2'
     rw [h2o];
     dsimp only [m00, m01, m10, m11];
     ring_nf; simp only [ha2]; ring)

private lemma phiMat_eq_zero_iff {n : ℕ} (hodd : Odd n) {a b : ZMod n} (hab : a ^ 2 + b ^ 2 = -1)
    (q : Hurw) : phiMat a b q = 0 ↔ ∃ q' : Hurw, q = Hurw.ofInt (n : ℤ) * q' := by
  have h2 := two_mul_inv2 hodd
  set inv2 : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)
  have h2' : (2 : ZMod n) * inv2 = 1 := h2
  have hcancel2 : ∀ x y : ZMod n, (2 : ZMod n) * x = (2 : ZMod n) * y → x = y := fun x y h => by
    linear_combination inv2 * h - (x - y) * h2'
  constructor
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    have h01 := congrFun (congrFun h0 0) 1
    have h10 := congrFun (congrFun h0 1) 0
    have h11 := congrFun (congrFun h0 1) 1
    simp only [phiMat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.zero_apply, smul_eq_mul] at h00 h01 h10 h11
    have g00 : (q.x0 : ZMod n) + a * q.x1 + b * q.x3 = 0 := by linear_combination 2 * h00 - ((q.x0 : ZMod n) + a * q.x1 + b * q.x3) * h2'
    have g01 : b * (q.x1 : ZMod n) - q.x2 - a * q.x3 = 0 := by linear_combination 2 * h01 - (b * (q.x1 : ZMod n) - q.x2 - a * q.x3) * h2'
    have g10 : b * (q.x1 : ZMod n) + q.x2 - a * q.x3 = 0 := by linear_combination 2 * h10 - (b * (q.x1 : ZMod n) + q.x2 - a * q.x3) * h2'
    have g11 : (q.x0 : ZMod n) - a * q.x1 - b * q.x3 = 0 := by linear_combination 2 * h11 - ((q.x0 : ZMod n) - a * q.x1 - b * q.x3) * h2'
    have hz0 : (q.x0 : ZMod n) = 0 := hcancel2 _ _ (by linear_combination g00 + g11)
    have hz2 : (q.x2 : ZMod n) = 0 := hcancel2 _ _ (by linear_combination g10 - g01)
    have hz1 : (q.x1 : ZMod n) = 0 := hcancel2 _ _ (by linear_combination -a * (g00 - g11) - b * (g01 + g10) + 2 * (q.x1 : ZMod n) * hab)
    have hz3 : (q.x3 : ZMod n) = 0 := hcancel2 _ _ (by linear_combination -b * (g00 - g11) + a * (g01 + g10) + 2 * (q.x3 : ZMod n) * hab)
    obtain ⟨y0, hy0⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.x0 n).mp hz0
    obtain ⟨y1, hy1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.x1 n).mp hz1
    obtain ⟨y2, hy2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.x2 n).mp hz2
    obtain ⟨y3, hy3⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q.x3 n).mp hz3
    obtain ⟨k, hk⟩ := hodd
    have hn_mod : (n : ℤ) % 2 = 1 := by omega
    have hpar : ∀ y : ℤ, ((n : ℤ) * y) % 2 = y % 2 := fun y => by
      have : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
      rw [this]; ring_nf; omega
    have h01' : y0 % 2 = y1 % 2 := by
      have := q.h01; rw [hy0, hy1, hpar, hpar] at this; exact this
    have h02' : y0 % 2 = y2 % 2 := by
      have := q.h02; rw [hy0, hy2, hpar, hpar] at this; exact this
    have h03' : y0 % 2 = y3 % 2 := by
      have := q.h03; rw [hy0, hy3, hpar, hpar] at this; exact this
    refine ⟨⟨y0, y1, y2, y3, h01', h02', h03'⟩, ?_⟩
    rw [Hurw.ofInt_mul]
    exact Hurw.ext' hy0 hy1 hy2 hy3
  · rintro ⟨q', rfl⟩
    rw [Hurw.ofInt_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phiMat, ZMod.natCast_self]

/-- Primitive vectors in `(ZMod n)^2`: `∃ c1 c2, c1 * v.1 + c2 * v.2 = 1`. -/
private abbrev PrimVec (n : ℕ) :=
  {v : ZMod n × ZMod n // ∃ c1 c2 : ZMod n, c1 * v.1 + c2 * v.2 = 1}

private def p1Setoid (n : ℕ) : Setoid (PrimVec n) where
  r v₁ v₂ := ∃ u : (ZMod n)ˣ, u.1 * v₁.1.1 = v₂.1.1 ∧ u.1 * v₁.1.2 = v₂.1.2
  iseqv :=
    { refl := fun _ => ⟨1, one_mul _, one_mul _⟩
      symm := fun ⟨u, h1, h2⟩ => ⟨u⁻¹, by rw [← h1, ← mul_assoc, Units.inv_mul, one_mul],
        by rw [← h2, ← mul_assoc, Units.inv_mul, one_mul]⟩
      trans := fun ⟨u₁, h1, h2⟩ ⟨u₂, g1, g2⟩ => ⟨u₂ * u₁,
        by rw [Units.val_mul, mul_assoc, h1, g1],
        by rw [Units.val_mul, mul_assoc, h2, g2]⟩ }

private abbrev P1 (n : ℕ) := Quotient (p1Setoid n)

/-- The discriminant-`-12` binary quadratic form `Q(x, y) = det([v; v * φ(u)])`. -/
private def Qform {n : ℕ} (a b : ZMod n) (v : ZMod n × ZMod n) : ZMod n :=
  (b - a - 1) * v.1 ^ 2 - 2 * (a + b) * v.1 * v.2 - (b - a + 1) * v.2 ^ 2

private lemma Qform_smul {n : ℕ} (a b c : ZMod n) (v : ZMod n × ZMod n) :
    Qform a b (c * v.1, c * v.2) = c ^ 2 * Qform a b v := by
  dsimp only [Qform]; ring

/-- Good points `[x : y] ∈ ℙ¹(ZMod n)` where `Qform a b (x, y)` is a unit in `ZMod n`. -/
private abbrev GoodP1 (n : ℕ) (a b : ZMod n) :=
  {L : P1 n // ∀ v : PrimVec n, ⟦v⟧ = L → IsUnit (Qform a b v.1)}

private lemma finite_goodP1 (n : ℕ) [NeZero n] (a b : ZMod n) : Finite (GoodP1 n a b) := by
  haveI : Finite (PrimVec n) := Subtype.finite
  haveI : Finite (P1 n) := Quotient.finite (p1Setoid n)
  exact Subtype.finite

/-- Key matrix identity for rank-1 matrix `M = w * v^T`:
`M * φ(u) * adj(M) = Qform a b v • !![w0*w1, -w0^2; w1^2, -w0*w1]`. -/
private lemma rank1_conjU_mat {n : ℕ} (hodd : Odd n) (a b : ZMod n) (w0 w1 x y : ZMod n) :
    let M : Matrix (Fin 2) (Fin 2) (ZMod n) := !![w0 * x, w0 * y; w1 * x, w1 * y]
    M * phiMat a b Hurw.u * Matrix.adjugate M =
      Qform a b (x, y) • !![-w0 * w1, w0 ^ 2; -w1 ^ 2, w0 * w1] := by
  have h2 := two_mul_inv2 hodd
  set inv2 : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)
  have h2' : (2 : ZMod n) * inv2 = 1 := h2
  have hphiU : phiMat a b Hurw.u = !![a + b, b - 1 - a; b + 1 - a, -a - b] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [phiMat, Hurw.u, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, smul_eq_mul,
        Int.cast_zero, Int.cast_ofNat];
       first | linear_combination (a + b) * h2' | linear_combination (b - 1 - a) * h2'
             | linear_combination (b + 1 - a) * h2' | linear_combination (-a - b) * h2')
  rw [hphiU]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Qform, Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two]; ring)

/-- Primitive-entries 2×2 matrix over `ZMod n` with `det = 0` factors as `w * v^T` with `v, w` primitive. -/
private lemma exists_prim_row_comb {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin 2) (Fin 2) (ZMod n))
    (hprim : ∃ c00 c01 c10 c11 : ZMod n, c00 * M 0 0 + c01 * M 0 1 + c10 * M 1 0 + c11 * M 1 1 = 1) :
    ∃ α β d1 d2 : ZMod n,
      d1 * (α * M 0 0 + β * M 1 0) + d2 * (α * M 0 1 + β * M 1 1) = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, 0, 0, 0, Subsingleton.elim _ _⟩
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      set k := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd (by omega) hpn
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hm_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      by_cases hm1 : m = 1
      · -- Prime power case n = p^k! At least one of the 4 entries is a unit in ZMod (p^k)!
        have hnpk : n = p ^ k := by rw [hm_eq, hm1, mul_one]
        clear_value k m
        subst hnpk
        have hunit_or : IsUnit (M 0 0) ∨ IsUnit (M 0 1) ∨ IsUnit (M 1 0) ∨ IsUnit (M 1 1) := by
          by_contra hall
          push_neg at hall
          have hnot_unit_dvd : ∀ z : ZMod (p ^ k), ¬ IsUnit z →
              ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = 0 := by
            intro z hz
            haveI : Fact p.Prime := ⟨hp⟩
            by_contra hne
            have hcop : Nat.Coprime z.val p := by
              have hnd : ¬ p ∣ z.val := by
                intro hd
                apply hne
                have h1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = (z.val : ZMod p) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
                rw [h1]
                exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
              exact (hp.coprime_iff_not_dvd.mpr hnd).symm
            have hcop_pk : Nat.Coprime z.val (p ^ k) := hcop.pow_right k
            exact hz ((ZMod.isUnit_iff_coprime z.val (p ^ k)).mpr hcop_pk |> fun h => by
              rwa [ZMod.natCast_zmod_val] at h)
          obtain ⟨c00, c01, c10, c11, hc⟩ := hprim
          have hmap := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) hc
          simp only [map_add, map_mul, map_one,
            hnot_unit_dvd _ hall.1, hnot_unit_dvd _ hall.2.1,
            hnot_unit_dvd _ hall.2.2.1, hnot_unit_dvd _ hall.2.2.2,
            mul_zero, add_zero] at hmap
          haveI : Fact p.Prime := ⟨hp⟩
          exact zero_ne_one hmap
        rcases hunit_or with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
        · exact ⟨1, 0, u⁻¹.1, 0, by simp [← hu]⟩
        · exact ⟨1, 0, 0, u⁻¹.1, by simp [← hu]⟩
        · exact ⟨0, 1, u⁻¹.1, 0, by simp [← hu]⟩
        · exact ⟨0, 1, 0, u⁻¹.1, by simp [← hu]⟩
      · -- Split n = p^k * m with both < n and Coprime (p^k) m!
        have hp_pos : 0 < p := hp.pos
        have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (by positivity)
        have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        have hpk_lt : p ^ k < n := by
          rw [hm_eq]; exact lt_mul_of_one_lt_right (by omega) (by omega)
        have hm_lt : m < n := by
          rw [hm_eq]; exact lt_mul_of_one_lt_left (by omega) (one_lt_pow₀ hp.one_lt (by omega))
        have hcop : Nat.Coprime (p ^ k) m := by
          have hnp : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
          exact (hp.coprime_iff_not_dvd.mpr hnp).pow_left k
        let crt : ZMod n ≃+* ZMod (p ^ k) × ZMod m :=
          (ZMod.ringEquivCongr hm_eq).trans (ZMod.chineseRemainder hcop)
        let f1 : ZMod n →+* ZMod (p ^ k) := (RingHom.fst _ _).comp crt.toRingHom
        let f2 : ZMod n →+* ZMod m := (RingHom.snd _ _).comp crt.toRingHom
        obtain ⟨c00, c01, c10, c11, hc⟩ := hprim
        have hp1 : ∃ a b c d : ZMod (p ^ k), a * f1 (M 0 0) + b * f1 (M 0 1) + c * f1 (M 1 0) + d * f1 (M 1 1) = 1 :=
          ⟨f1 c00, f1 c01, f1 c10, f1 c11, by simpa [map_add, map_mul, map_one] using congrArg f1 hc⟩
        have hp2 : ∃ a b c d : ZMod m, a * f2 (M 0 0) + b * f2 (M 0 1) + c * f2 (M 1 0) + d * f2 (M 1 1) = 1 :=
          ⟨f2 c00, f2 c01, f2 c10, f2 c11, by simpa [map_add, map_mul, map_one] using congrArg f2 hc⟩
        obtain ⟨α1, β1, d11, d21, h1⟩ := ih (p ^ k) hpk_lt hpk_pos (M.map f1) hp1
        obtain ⟨α2, β2, d12, d22, h2⟩ := ih m hm_lt hm_pos (M.map f2) hp2
        refine ⟨crt.symm (α1, α2), crt.symm (β1, β2), crt.symm (d11, d12), crt.symm (d21, d22), ?_⟩
        apply crt.injective
        have hf1 : ∀ z : ZMod n, (crt z).1 = f1 z := fun _ => rfl
        have hf2 : ∀ z : ZMod n, (crt z).2 = f2 z := fun _ => rfl
        simp only [map_add, map_mul, map_one, RingEquiv.apply_symm_apply]
        ext
        · simpa [hf1] using h1
        · simpa [hf2] using h2

private lemma rank1_factor_of_prim_det_zero {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin 2) (Fin 2) (ZMod n))
    (hdet : Matrix.det M = 0)
    (hprim : ∃ c00 c01 c10 c11 : ZMod n, c00 * M 0 0 + c01 * M 0 1 + c10 * M 1 0 + c11 * M 1 1 = 1) :
    ∃ v w : PrimVec n, M = !![w.1.1 * v.1.1, w.1.1 * v.1.2; w.1.2 * v.1.1, w.1.2 * v.1.2] := by
  obtain ⟨α, β, d1, d2, hcomb⟩ := exists_prim_row_comb hn M hprim
  set vx := α * M 0 0 + β * M 1 0
  set vy := α * M 0 1 + β * M 1 1
  set w0 := d1 * M 0 0 + d2 * M 0 1
  set w1 := d1 * M 1 0 + d2 * M 1 1
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by simpa [Matrix.det_fin_two] using hdet
  refine ⟨⟨(vx, vy), ⟨d1, d2, hcomb⟩⟩, ⟨(w0, w1), ⟨α, β, by
    dsimp only [w0, w1]; linear_combination hcomb⟩⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one];
     dsimp only [vx, vy, w0, w1])
  · linear_combination -M 0 0 * hcomb + d2 * β * hdet'
  · linear_combination -M 0 1 * hcomb - d1 * β * hdet'
  · linear_combination -M 1 0 * hcomb - d2 * α * hdet'
  · linear_combination -M 1 1 * hcomb + d1 * α * hdet'

/-- For odd `n ≥ 1` with `a^2 + b^2 = -1`, `Nat.card (GoodHurw n) = 24 * Nat.card (GoodP1 n a b)`. -/
private lemma card_goodHurw_eq_24_mul_goodP1 {n : ℕ} (hodd : Odd n)
    {a b : ZMod n} (hab : a ^ 2 + b ^ 2 = -1) :
    Nat.card (GoodHurw n) = 24 * Nat.card (GoodP1 n a b) := by
  have hn1 : 1 ≤ n := by obtain ⟨t, rfl⟩ := hodd; omega
  haveI : NeZero n := ⟨by omega⟩
  haveI := finite_goodHurw n
  haveI := Fintype.ofFinite (GoodHurw n)
  have h2 := two_mul_inv2 hodd
  -- Helper: primitive entries of phiMat a b q from tripleGcd (conjU q) = 1
  have hprim_of_good : ∀ q : GoodHurw n,
      ∃ c00 c01 c10 c11 : ZMod n,
        c00 * phiMat a b q 0 0 + c01 * phiMat a b q 0 1 +
        c10 * phiMat a b q 1 0 + c11 * phiMat a b q 1 1 = 1 := by
    intro q
    -- Equivalently, gcd of the 4 entries and n is 1!
    -- If a prime p | n divided all 4 entries of phiMat a b q, then p | phiMat a b (q * u * q.conj) = phiMat_p(v),
    -- so p | all coords of conjU q, contradicting tripleGcd (conjU q) = 1!
    set M := phiMat a b q.1
    set g := Nat.gcd (Nat.gcd (M 0 0).val (M 0 1).val) (Nat.gcd (M 1 0).val (M 1 1).val)
    have hcop : Nat.Coprime g n := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpg : p ∣ g := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
      have hpn : p ∣ n := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
      have hp_entry : ∀ i j : Fin 2, ZMod.castHom hpn (ZMod p) (M i j) = 0 := by
        intro i j
        have h1 : ZMod.castHom hpn (ZMod p) (M i j) = ((M i j).val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (M i j)]; rw [map_natCast]
        rw [h1, ZMod.natCast_eq_zero_iff]
        fin_cases i <;> fin_cases j
        · exact dvd_trans hpg (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact dvd_trans hpg (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
        · exact dvd_trans hpg (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact dvd_trans hpg (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      -- Therefore phiMat (cast a) (cast b) (q * u * q.conj) = 0 over ZMod p!
      let f := ZMod.castHom hpn (ZMod p)
      have hp_odd : Odd p := hodd.of_dvd_nat hpn
      have hfab : f a ^ 2 + f b ^ 2 = -1 := by
        have := congrArg f hab; simpa [map_add, map_pow, map_neg, map_one] using this
      have hphi_cast : ∀ z : Hurw, (phiMat a b z).map f = phiMat (f a) (f b) z := by
        intro z
        have h2p := two_mul_inv2 hp_odd
        have hinv_eq : f (((n + 1) / 2 : ℕ) : ZMod n) = (((p + 1) / 2 : ℕ) : ZMod p) := by
          have hf2 : (2 : ZMod p) * f (((n + 1) / 2 : ℕ) : ZMod n) = 1 := by
            have := congrArg f h2; simpa [map_mul, map_ofNat, map_one] using this
          linear_combination (((p + 1) / 2 : ℕ) : ZMod p) * hf2 - f (((n + 1) / 2 : ℕ) : ZMod n) * h2p
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [phiMat, hinv_eq, map_add, map_sub, map_mul, map_intCast]
      have hM0 : phiMat (f a) (f b) q.1 = 0 := by
        rw [← hphi_cast q.1]
        ext i j; exact hp_entry i j
      have hv0 : phiMat (f a) (f b) (q.1 * Hurw.u * q.1.conj) = 0 := by
        rw [phiMat_mul hp_odd hfab, phiMat_mul hp_odd hfab, hM0, zero_mul, zero_mul]
      obtain ⟨v', hv'⟩ := (phiMat_eq_zero_iff hp_odd hfab _).mp hv0
      rw [Hurw.ofInt_mul] at hv'
      have hc := Hurw.conjU_coords q.1
      have hcop2 : Nat.Coprime p 2 := Nat.coprime_two_right.mpr hp_odd
      have hdiv_c : ∀ x : ℤ, x % 2 = 0 → (p : ℤ) ∣ x → p ∣ (x / 2).natAbs := fun x hx hpx => by
        have hx2 : x = 2 * (x / 2) := by omega
        rw [hx2] at hpx
        have hpx' : p ∣ 2 * (x / 2).natAbs := by
          have := Int.natCast_dvd.mp hpx; rwa [Int.natAbs_mul] at this
        exact hcop2.dvd_of_dvd_mul_left hpx'
      have hpa : p ∣ ((q.1 * Hurw.u * q.1.conj).x1 / 2).natAbs :=
        hdiv_c _ hc.2.1 ⟨v'.x1, congrArg Hurw.x1 hv'⟩
      have hpb : p ∣ ((q.1 * Hurw.u * q.1.conj).x2 / 2).natAbs :=
        hdiv_c _ hc.2.2.1 ⟨v'.x2, congrArg Hurw.x2 hv'⟩
      have hpc : p ∣ ((q.1 * Hurw.u * q.1.conj).x3 / 2).natAbs :=
        hdiv_c _ hc.2.2.2.1 ⟨v'.x3, congrArg Hurw.x3 hv'⟩
      have hpt : p ∣ tripleGcd (Hurw.conjU q.1) := Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) hpc
      rw [q.2.2] at hpt
      exact hp.not_dvd_one hpt
    -- Use Bezout identity for g and n, and for gcd of 4 naturals!
    have hbez : ∀ x y : ℕ, ∃ r s : ℤ, r * (x : ℤ) + s * (y : ℤ) = (Nat.gcd x y : ℤ) :=
      fun x y => ⟨Nat.gcdA x y, Nat.gcdB x y, by linarith [Nat.gcd_eq_gcd_ab x y]⟩
    obtain ⟨r1, s1, h1⟩ := hbez (M 0 0).val (M 0 1).val
    obtain ⟨r2, s2, h2'⟩ := hbez (M 1 0).val (M 1 1).val
    obtain ⟨r3, s3, h3⟩ := hbez (Nat.gcd (M 0 0).val (M 0 1).val) (Nat.gcd (M 1 0).val (M 1 1).val)
    obtain ⟨r4, s4, h4⟩ := hbez g n
    have hg1 : (Nat.gcd g n : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
    rw [hg1] at h4
    refine ⟨((r4 * r3 * r1 : ℤ) : ZMod n), ((r4 * r3 * s1 : ℤ) : ZMod n),
            ((r4 * s3 * r2 : ℤ) : ZMod n), ((r4 * s3 * s2 : ℤ) : ZMod n), ?_⟩
    have hcast : (((r4 * r3 * r1) * ((M 0 0).val : ℤ) + (r4 * r3 * s1) * ((M 0 1).val : ℤ) +
        (r4 * s3 * r2) * ((M 1 0).val : ℤ) + (r4 * s3 * s2) * ((M 1 1).val : ℤ) +
        s4 * (n : ℤ) : ℤ) : ZMod n) = 1 := by
      have : (r4 * r3 * r1) * ((M 0 0).val : ℤ) + (r4 * r3 * s1) * ((M 0 1).val : ℤ) +
          (r4 * s3 * r2) * ((M 1 0).val : ℤ) + (r4 * s3 * s2) * ((M 1 1).val : ℤ) +
          s4 * (n : ℤ) = 1 := by
        calc _ = r4 * (r3 * (r1 * (M 0 0).val + s1 * (M 0 1).val) +
                   s3 * (r2 * (M 1 0).val + s2 * (M 1 1).val)) + s4 * (n : ℤ) := by ring
          _ = r4 * (r3 * (Nat.gcd (M 0 0).val (M 0 1).val : ℤ) +
                s3 * (Nat.gcd (M 1 0).val (M 1 1).val : ℤ)) + s4 * (n : ℤ) := by rw [h1, h2']
          _ = r4 * (g : ℤ) + s4 * (n : ℤ) := by rw [h3]
          _ = 1 := h4
      rw [this, Int.cast_one]
    push_cast at hcast ⊢
    simpa only [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero] using hcast
  -- Helper: row-space of rank-1 factorization is unique in P1 n!
  have hrow_unique : ∀ {v₁ w₁ v₂ w₂ : PrimVec n},
      (!![w₁.1.1 * v₁.1.1, w₁.1.1 * v₁.1.2; w₁.1.2 * v₁.1.1, w₁.1.2 * v₁.1.2] : Matrix (Fin 2) (Fin 2) (ZMod n)) =
      !![w₂.1.1 * v₂.1.1, w₂.1.1 * v₂.1.2; w₂.1.2 * v₂.1.1, w₂.1.2 * v₂.1.2] →
      (⟦v₁⟧ : P1 n) = ⟦v₂⟧ := by
    rintro ⟨⟨x1, y1⟩, hx1⟩ ⟨⟨a1, b1⟩, ⟨c1, d1, hcd1⟩⟩ ⟨⟨x2, y2⟩, hx2⟩ ⟨⟨a2, b2⟩, ⟨c2, d2, hcd2⟩⟩ hM
    have h00 : a1 * x1 = a2 * x2 := congrFun (congrFun hM 0) 0
    have h01 : a1 * y1 = a2 * y2 := congrFun (congrFun hM 0) 1
    have h10 : b1 * x1 = b2 * x2 := congrFun (congrFun hM 1) 0
    have h11 : b1 * y1 = b2 * y2 := congrFun (congrFun hM 1) 1
    set u1 := c2 * a1 + d2 * b1
    set u2 := c1 * a2 + d1 * b2
    have h1x : u1 * x1 = x2 := by dsimp only [u1]; linear_combination c2 * h00 + d2 * h10 + x2 * hcd2
    have h1y : u1 * y1 = y2 := by dsimp only [u1]; linear_combination c2 * h01 + d2 * h11 + y2 * hcd2
    have h2x : u2 * x2 = x1 := by dsimp only [u2]; linear_combination -c1 * h00 - d1 * h10 + x1 * hcd1
    have h2y : u2 * y2 = y1 := by dsimp only [u2]; linear_combination -c1 * h01 - d1 * h11 + y1 * hcd1
    obtain ⟨e1, e2, he⟩ := hx1
    have hu_inv : u2 * u1 = 1 := by
      calc u2 * u1 = u2 * u1 * (e1 * x1 + e2 * y1) := by rw [he, mul_one]
        _ = e1 * (u2 * (u1 * x1)) + e2 * (u2 * (u1 * y1)) := by ring
        _ = e1 * x1 + e2 * y1 := by rw [h1x, h1y, h2x, h2y]
        _ = 1 := he
    exact Quotient.sound ⟨⟨u1, u2, by rw [mul_comm, hu_inv], hu_inv⟩, h1x, h1y⟩
  -- Helper: if M = w * v^T with w, v primitive, then Qform a b v is a unit iff tripleGcd (conjU q) = 1 (when q.norm = n)!
  have hQunit_iff : ∀ (q : Hurw) (_hqn : q.norm = n) (v w : PrimVec n)
      (_hM : phiMat a b q = !![w.1.1 * v.1.1, w.1.1 * v.1.2; w.1.2 * v.1.1, w.1.2 * v.1.2]),
      IsUnit (Qform a b v.1) ↔ tripleGcd (Hurw.conjU q) = 1 := by
    intro q hqn v w hM
    have hconjM : phiMat a b (q * Hurw.u * q.conj) =
        Qform a b v.1 • !![-w.1.1 * w.1.2, w.1.1 ^ 2; -w.1.2 ^ 2, w.1.1 * w.1.2] := by
      rw [phiMat_mul hodd hab, phiMat_mul hodd hab, phiMat_conj, hM]
      exact rank1_conjU_mat hodd a b w.1.1 w.1.2 v.1.1 v.1.2
    have hconj_prim_dvd : ∀ p : ℕ, p.Prime → p ∣ n →
        (p ∣ tripleGcd (Hurw.conjU q) ↔ (Qform a b v.1).val % p = 0) := by
      intro p hp hpn
      have hp_odd : Odd p := hodd.of_dvd_nat hpn
      let f := ZMod.castHom hpn (ZMod p)
      have hfab : f a ^ 2 + f b ^ 2 = -1 := by
        have := congrArg f hab; simpa [map_add, map_pow, map_neg, map_one] using this
      have hphi_cast : ∀ z : Hurw, (phiMat a b z).map f = phiMat (f a) (f b) z := by
        intro z
        have h2p := two_mul_inv2 hp_odd
        have hinv_eq : f (((n + 1) / 2 : ℕ) : ZMod n) = (((p + 1) / 2 : ℕ) : ZMod p) := by
          have hf2 : (2 : ZMod p) * f (((n + 1) / 2 : ℕ) : ZMod n) = 1 := by
            have := congrArg f h2; simpa [map_mul, map_ofNat, map_one] using this
          linear_combination (((p + 1) / 2 : ℕ) : ZMod p) * hf2 - f (((n + 1) / 2 : ℕ) : ZMod n) * h2p
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [phiMat, hinv_eq, map_add, map_sub, map_mul, map_intCast]
      have hfQ : f (Qform a b v.1) = 0 ↔ (Qform a b v.1).val % p = 0 := by
        have h1 : f (Qform a b v.1) = ((Qform a b v.1).val : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (Qform a b v.1)]; rw [map_natCast]
        rw [h1, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      rw [← hfQ]
      have hc := Hurw.conjU_coords q
      have hcop2 : Nat.Coprime p 2 := Nat.coprime_two_right.mpr hp_odd
      haveI : Fact p.Prime := ⟨hp⟩
      -- Show p | tripleGcd (conjU q) <-> phiMat (f a) (f b) (q * u * q.conj) = 0!
      have h1_iff : p ∣ tripleGcd (Hurw.conjU q) ↔ phiMat (f a) (f b) (q * Hurw.u * q.conj) = 0 := by
        rw [phiMat_eq_zero_iff hp_odd hfab]
        constructor
        · intro hpt
          have hpa : (p : ℤ) ∣ (q * Hurw.u * q.conj).x1 / 2 :=
            Int.natCast_dvd.mpr (dvd_trans hpt (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)))
          have hpb : (p : ℤ) ∣ (q * Hurw.u * q.conj).x2 / 2 :=
            Int.natCast_dvd.mpr (dvd_trans hpt (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
          have hpc : (p : ℤ) ∣ (q * Hurw.u * q.conj).x3 / 2 :=
            Int.natCast_dvd.mpr (dvd_trans hpt (Nat.gcd_dvd_right _ _))
          obtain ⟨a', ha'⟩ := hpa; obtain ⟨b', hb'⟩ := hpb; obtain ⟨c', hc'⟩ := hpc
          refine ⟨⟨0, 2 * a', 2 * b', 2 * c', by omega, by omega, by omega⟩, ?_⟩
          rw [Hurw.ofInt_mul]
          have hx1 : (q * Hurw.u * q.conj).x1 = 2 * ((q * Hurw.u * q.conj).x1 / 2) := by have := hc.2.1; omega
          have hx2 : (q * Hurw.u * q.conj).x2 = 2 * ((q * Hurw.u * q.conj).x2 / 2) := by have := hc.2.2.1; omega
          have hx3 : (q * Hurw.u * q.conj).x3 = 2 * ((q * Hurw.u * q.conj).x3 / 2) := by have := hc.2.2.2.1; omega
          exact Hurw.ext' (by simp [hc.1])
            (by rw [hx1, ha']; ring) (by rw [hx2, hb']; ring) (by rw [hx3, hc']; ring)
        · rintro ⟨q', hq'⟩
          rw [Hurw.ofInt_mul] at hq'
          have hdiv_c : ∀ x : ℤ, x % 2 = 0 → (p : ℤ) ∣ x → p ∣ (x / 2).natAbs := fun x hx hpx => by
            have hx2 : x = 2 * (x / 2) := by omega
            rw [hx2] at hpx
            have hpx' : p ∣ 2 * (x / 2).natAbs := by
              have := Int.natCast_dvd.mp hpx; rwa [Int.natAbs_mul] at this
            exact hcop2.dvd_of_dvd_mul_left hpx'
          exact Nat.dvd_gcd
            (Nat.dvd_gcd (hdiv_c _ hc.2.1 ⟨q'.x1, congrArg Hurw.x1 hq'⟩)
              (hdiv_c _ hc.2.2.1 ⟨q'.x2, congrArg Hurw.x2 hq'⟩))
            (hdiv_c _ hc.2.2.2.1 ⟨q'.x3, congrArg Hurw.x3 hq'⟩)
      rw [h1_iff, ← hphi_cast, hconjM]
      constructor
      · intro h0
        have h01 := congrFun (congrFun h0 0) 1
        have h10 := congrFun (congrFun h0 1) 0
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, smul_eq_mul,
          map_mul, map_neg, map_pow] at h01 h10
        obtain ⟨c1, c2, hcw⟩ := w.2
        have hcw_f : f c1 * f w.1.1 + f c2 * f w.1.2 = 1 := by
          simpa [map_add, map_mul, map_one] using congrArg f hcw
        have hne_w : f w.1.1 ≠ 0 ∨ f w.1.2 ≠ 0 := by
          by_contra hboth; push_neg at hboth
          rw [hboth.1, hboth.2, mul_zero, mul_zero, add_zero] at hcw_f
          exact zero_ne_one hcw_f
        rcases hne_w with h1 | h2'
        · rcases mul_eq_zero.mp h01 with hq0 | hw0
          · exact hq0
          · exact absurd (sq_eq_zero_iff.mp hw0) h1
        · rcases mul_eq_zero.mp h10 with hq0 | hw0
          · exact hq0
          · exact absurd (sq_eq_zero_iff.mp (neg_eq_zero.mp hw0)) h2'
      · intro hq0
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hq0]
    -- Also note: any prime p | tripleGcd (conjU q) MUST divide n (since a^2+b^2+c^2 = 3*n^2 and n odd)!
    constructor
    · intro hunit
      by_contra hne
      obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd hne
      have hc := Hurw.conjU_coords q
      have hqZ : q.normZ = (n : ℤ) := by have := q.coe_norm; omega
      have hsq : (Hurw.conjU q).1 ^ 2 + (Hurw.conjU q).2.1 ^ 2 + (Hurw.conjU q).2.2 ^ 2 = 3 * (n : ℤ) ^ 2 := by
        simpa [Hurw.conjU, hqZ] using hc.2.2.2.2.1
      have hpa : (p : ℤ) ∣ (Hurw.conjU q).1 :=
        Int.natCast_dvd.mpr (dvd_trans hpt (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)))
      have hpb : (p : ℤ) ∣ (Hurw.conjU q).2.1 :=
        Int.natCast_dvd.mpr (dvd_trans hpt (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
      have hpc : (p : ℤ) ∣ (Hurw.conjU q).2.2 :=
        Int.natCast_dvd.mpr (dvd_trans hpt (Nat.gcd_dvd_right _ _))
      have hpn : p ∣ n := by
        by_cases hp3 : p = 3
        · subst hp3
          obtain ⟨a', ha'⟩ := hpa; obtain ⟨b', hb'⟩ := hpb; obtain ⟨c', hc'⟩ := hpc
          have h9 : (9 : ℤ) ∣ 3 * (n : ℤ) ^ 2 := ⟨a' ^ 2 + b' ^ 2 + c' ^ 2, by rw [← hsq, ha', hb', hc']; ring⟩
          obtain ⟨r, hr⟩ := h9
          have h3n2_z : (3 : ℤ) ∣ (n : ℤ) ^ 2 := ⟨r, by linarith⟩
          have h3n2 : 3 ∣ n ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h3n2_z)
          exact Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3n2
        · have hcop3 : Nat.Coprime p 3 :=
            hp.coprime_iff_not_dvd.mpr (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
          obtain ⟨a', ha'⟩ := hpa; obtain ⟨b', hb'⟩ := hpb; obtain ⟨c', hc'⟩ := hpc
          have hp_3n2_z : (p : ℤ) ∣ 3 * (n : ℤ) ^ 2 :=
            ⟨(p : ℤ) * (a' ^ 2 + b' ^ 2 + c' ^ 2), by rw [← hsq, ha', hb', hc']; ring⟩
          have hp_3n2 : p ∣ 3 * n ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hp_3n2_z)
          exact hp.dvd_of_dvd_pow (hcop3.dvd_of_dvd_mul_left hp_3n2)
      have hmod0 : (Qform a b v.1).val % p = 0 := (hconj_prim_dvd p hp hpn).mp hpt
      have hcop_n : Nat.Coprime (Qform a b v.1).val n :=
        (ZMod.isUnit_iff_coprime (Qform a b v.1).val n).mp (by rwa [ZMod.natCast_zmod_val])
      have hp1 : p ∣ 1 := by
        rw [← hcop_n.gcd_eq_one]; exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hmod0) hpn
      exact hp.not_dvd_one hp1
    · intro hgcd1
      rw [← ZMod.natCast_zmod_val (Qform a b v.1), ZMod.isUnit_iff_coprime]
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpn : p ∣ n := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
      have hpq : (Qform a b v.1).val % p = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
      have hpt : p ∣ tripleGcd (Hurw.conjU q) := (hconj_prim_dvd p hp hpn).mpr hpq
      rw [hgcd1] at hpt
      exact hp.not_dvd_one hpt
  -- Define the projection π : GoodHurw n → GoodP1 n a b
  let π : GoodHurw n → GoodP1 n a b := fun q =>
    have hdet : Matrix.det (phiMat a b q.1) = 0 := by
      rw [phiMat_det hodd hab, q.2.1, ZMod.natCast_self]
    have hfac := rank1_factor_of_prim_det_zero hn1 (phiMat a b q.1) hdet (hprim_of_good q)
    let v := Classical.choose hfac
    have hv : ∃ w : PrimVec n, phiMat a b q.1 = !![w.1.1 * v.1.1, w.1.1 * v.1.2; w.1.2 * v.1.1, w.1.2 * v.1.2] :=
      Classical.choose_spec hfac
    ⟨⟦v⟧, fun v' hv' => by
      obtain ⟨u, hux, huy⟩ := Quotient.exact hv'.symm
      obtain ⟨w, hw⟩ := hv
      have hQu : IsUnit (Qform a b v.1) := (hQunit_iff q.1 q.2.1 v w hw).mpr q.2.2
      have hQv' : Qform a b v'.1 = u.1 ^ 2 * Qform a b v.1 := by
        have : v'.1 = (u.1 * v.1.1, u.1 * v.1.2) := Prod.ext hux.symm huy.symm
        rw [this, Qform_smul]
      rw [hQv']
      exact (u.isUnit.pow 2).mul hQu⟩
  -- Show EVERY fiber of π over L ∈ GoodP1 n a b has size 24!
  have hfiber : ∀ L : GoodP1 n a b,
      (Finset.univ.filter fun q : GoodHurw n => π q = L).card = 24 := by
    intro L
    obtain ⟨v0, hv0⟩ := Quotient.exists_rep L.1
    have hQv0 : IsUnit (Qform a b v0.1) := L.2 v0 hv0
    -- Lift !![v0.1.1, v0.1.2; 0, 0] to t ∈ Hurw, take q0 = rightGcd (ofInt n) t!
    let A : Matrix (Fin 2) (Fin 2) (ZMod n) := !![v0.1.1, v0.1.2; 0, 0]
    obtain ⟨t, ht⟩ := phiMat_surjective hodd hab A
    obtain ⟨q0, x, y, r, s, hnq0, htq0, hq0_lin⟩ := Hurw.exists_rightGcd (Hurw.ofInt n) t
    have hofn_norm : (Hurw.ofInt n).norm = n ^ 2 := Hurw.ofInt_norm n
    have hq0_dvd_n2 : q0.norm ∣ n ^ 2 := ⟨r.norm, by rw [mul_comm, ← Hurw.norm_mul, ← hnq0, hofn_norm]⟩
    -- Notice det (phiMat a b q0) = 0 since phiMat a b q0 = phiMat a b y * A (which has det = 0)!
    have hphi_q0 : phiMat a b q0 = phiMat a b y * A := by
      rw [hq0_lin, phiMat_add, phiMat_mul hodd hab, phiMat_mul hodd hab, ht]
      have h0 : phiMat a b (Hurw.ofInt (n : ℤ)) = 0 :=
        (phiMat_eq_zero_iff hodd hab _).mpr ⟨1, by rw [mul_one]⟩
      rw [h0, mul_zero, zero_add]
    have hn_dvd_q0n : n ∣ q0.norm := by
      have hdet0 : Matrix.det (phiMat a b q0) = 0 := by
        rw [hphi_q0, Matrix.det_mul]
        have hdetA : Matrix.det A = 0 := by simp [A, Matrix.det_fin_two]
        rw [hdetA, mul_zero]
      rw [phiMat_det hodd hab] at hdet0
      exact (ZMod.natCast_eq_zero_iff _ _).mp hdet0
    -- Prove q0.norm = n!
    have hq0_norm : q0.norm = n := by
      obtain ⟨d, hd⟩ := hn_dvd_q0n
      have hd_dvd_n : d ∣ n := by
        obtain ⟨k, hk⟩ := hq0_dvd_n2; rw [hd] at hk; exact ⟨k, by nlinarith⟩
      have hr_norm : r.norm = n / d := by
        have h1 : r.norm * q0.norm = n ^ 2 := by rw [← Hurw.norm_mul, ← hnq0, hofn_norm]
        rw [hd] at h1
        have hd_pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; nlinarith)
        have h2 : d * r.norm = n := by nlinarith
        rw [← h2, Nat.mul_div_cancel_left _ hd_pos]
      -- Show q0 = ofInt d * r.conj!
      have hq0_eq : q0 = Hurw.ofInt (d : ℤ) * r.conj := by
        have h1 : (r.conj * r) * q0 = r.conj * Hurw.ofInt (n : ℤ) := by rw [mul_assoc, ← hnq0]
        rw [Hurw.conj_mul_self r] at h1
        have hr_ne : r.normZ ≠ 0 := by
          have hr_pos : 0 < r.norm := by
            have := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_n)
              (Nat.pos_of_ne_zero (by rintro rfl; simp at hd_dvd_n; omega))
            omega
          have := r.coe_norm; omega
        have hmul_n : (n : ℤ) = (d : ℤ) * r.normZ := by
          have h1' : n = d * r.norm := by
            have := Nat.mul_div_cancel' hd_dvd_n; rw [← hr_norm] at this; exact this.symm
          have h2' : (n : ℤ) = (d : ℤ) * (r.norm : ℤ) := by exact_mod_cast h1'
          rwa [r.coe_norm] at h2'
        rw [hmul_n] at h1
        have h2' : Hurw.ofInt r.normZ * q0 = Hurw.ofInt r.normZ * (Hurw.ofInt (d : ℤ) * r.conj) := by
          rw [h1, ← Hurw.ofInt_comm _ r.conj, ← mul_assoc, Hurw.ofInt_mul_ofInt, mul_comm (d : ℤ) r.normZ]
        rw [Hurw.ofInt_mul, Hurw.ofInt_mul] at h2'
        exact Hurw.ext'
          (mul_left_cancel₀ hr_ne (congrArg Hurw.x0 h2'))
          (mul_left_cancel₀ hr_ne (congrArg Hurw.x1 h2'))
          (mul_left_cancel₀ hr_ne (congrArg Hurw.x2 h2'))
          (mul_left_cancel₀ hr_ne (congrArg Hurw.x3 h2'))
      -- Then d divides t = s * q0 = ofInt d * (s * r.conj), so (d : ZMod n) divides A = phiMat a b t!
      -- Since v0 is primitive (c1 * v0.1 + c2 * v0.2 = 1), d | 1 in ZMod n, so d = 1!
      have ht_div : t = Hurw.ofInt (d : ℤ) * (s * r.conj) := by
        rw [htq0, hq0_eq, ← mul_assoc, ← Hurw.ofInt_comm (d : ℤ) s, mul_assoc]
      have hA_div : A = (d : ZMod n) • phiMat a b (s * r.conj) := by
        rw [← ht, ht_div, Hurw.ofInt_mul]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [phiMat, Int.cast_mul, Int.cast_natCast]; ring)
      obtain ⟨c1, c2, hcv⟩ := v0.2
      have h00 := congrFun (congrFun hA_div 0) 0
      have h01 := congrFun (congrFun hA_div 0) 1
      simp only [A, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul] at h00 h01
      have hd_unit : IsUnit (d : ZMod n) := by
        set invd := c1 * phiMat a b (s * r.conj) 0 0 + c2 * phiMat a b (s * r.conj) 0 1
        have hmul1 : (d : ZMod n) * invd = 1 := by
          dsimp only [invd]; linear_combination hcv - c1 * h00 - c2 * h01
        exact ⟨⟨(d : ZMod n), invd, hmul1, by rw [mul_comm]; exact hmul1⟩, rfl⟩
      have hcop_dn : Nat.Coprime d n := (ZMod.isUnit_iff_coprime d n).mp hd_unit
      have hd1 : d = 1 := Nat.dvd_one.mp (hcop_dn.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd_n)
      rw [hd, hd1, mul_one]
    -- Show phiMat a b q0 = w0 * v0^T with w0 primitive!
    have hphi_q0_fac : ∃ w0 : PrimVec n,
        phiMat a b q0 = !![w0.1.1 * v0.1.1, w0.1.1 * v0.1.2; w0.1.2 * v0.1.1, w0.1.2 * v0.1.2] := by
      set Y := phiMat a b y
      have hM : phiMat a b q0 = !![Y 0 0 * v0.1.1, Y 0 0 * v0.1.2; Y 1 0 * v0.1.1, Y 1 0 * v0.1.2] := by
        rw [hphi_q0]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [A, Y, Matrix.mul_apply, Fin.sum_univ_two]
      -- Since A = phiMat a b s * phiMat a b q0, (phiMat a b s 0 0) * Y 0 0 + (phiMat a b s 0 1) * Y 1 0 = 1!
      have hsM : A = phiMat a b s * phiMat a b q0 := by rw [← phiMat_mul hodd hab, ← htq0, ht]
      obtain ⟨c1, c2, hcv⟩ := v0.2
      have h00 := congrFun (congrFun hsM 0) 0
      have h01 := congrFun (congrFun hsM 0) 1
      rw [hM] at h00 h01
      simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
      have hw_prim : (phiMat a b s 0 0) * Y 0 0 + (phiMat a b s 0 1) * Y 1 0 = 1 := by
        calc (phiMat a b s 0 0) * Y 0 0 + (phiMat a b s 0 1) * Y 1 0
            = ((phiMat a b s 0 0) * Y 0 0 + (phiMat a b s 0 1) * Y 1 0) * (c1 * v0.1.1 + c2 * v0.1.2) := by rw [hcv, mul_one]
          _ = c1 * (phiMat a b s 0 0 * (Y 0 0 * v0.1.1) + phiMat a b s 0 1 * (Y 1 0 * v0.1.1)) +
              c2 * (phiMat a b s 0 0 * (Y 0 0 * v0.1.2) + phiMat a b s 0 1 * (Y 1 0 * v0.1.2)) := by ring
          _ = c1 * v0.1.1 + c2 * v0.1.2 := by rw [← h00, ← h01]
          _ = 1 := hcv
      exact ⟨⟨(Y 0 0, Y 1 0), ⟨phiMat a b s 0 0, phiMat a b s 0 1, hw_prim⟩⟩, hM⟩
    obtain ⟨w0, hw0_fac⟩ := hphi_q0_fac
    have hq0_good : tripleGcd (Hurw.conjU q0) = 1 := (hQunit_iff q0 hq0_norm v0 w0 hw0_fac).mp hQv0
    let q0' : GoodHurw n := ⟨q0, hq0_norm, hq0_good⟩
    have hpi_of_fac : ∀ (q : GoodHurw n) (v w : PrimVec n),
        phiMat a b q.1 = !![w.1.1 * v.1.1, w.1.1 * v.1.2; w.1.2 * v.1.1, w.1.2 * v.1.2] →
        (π q).1 = ⟦v⟧ := by
      intro q v w hw
      dsimp only [π]
      have hdet : Matrix.det (phiMat a b q.1) = 0 := by
        rw [phiMat_det hodd hab, q.2.1, ZMod.natCast_self]
      have hfac := rank1_factor_of_prim_det_zero hn1 (phiMat a b q.1) hdet (hprim_of_good q)
      obtain ⟨w1, hw1⟩ := Classical.choose_spec hfac
      exact hrow_unique (hw1.symm.trans hw)
    have hfac_of_pi : ∀ (q : GoodHurw n),
        ∃ v w : PrimVec n,
          phiMat a b q.1 = !![w.1.1 * v.1.1, w.1.1 * v.1.2; w.1.2 * v.1.1, w.1.2 * v.1.2] ∧
          (π q).1 = ⟦v⟧ := by
      intro q
      have hdet : Matrix.det (phiMat a b q.1) = 0 := by
        rw [phiMat_det hodd hab, q.2.1, ZMod.natCast_self]
      obtain ⟨v, w, hw⟩ := rank1_factor_of_prim_det_zero hn1 (phiMat a b q.1) hdet (hprim_of_good q)
      exact ⟨v, w, hw, hpi_of_fac q v w hw⟩
    -- Bijection Hurw.unitFinset (card 24) ≃ fiber of π over L via ε ↦ ε * q0!
    have hmul_props : ∀ ε : Hurw, ε.norm = 1 →
        ∃ w_eps : PrimVec n,
          (ε * q0).norm = n ∧
          phiMat a b (ε * q0) = !![w_eps.1.1 * v0.1.1, w_eps.1.1 * v0.1.2; w_eps.1.2 * v0.1.1, w_eps.1.2 * v0.1.2] ∧
          tripleGcd (Hurw.conjU (ε * q0)) = 1 := by
      intro ε hε_norm
      have hnorm_eq : (ε * q0).norm = n := by rw [Hurw.norm_mul, hε_norm, hq0_norm, one_mul]
      have hM_eq : phiMat a b (ε * q0) =
          !![(phiMat a b ε 0 0 * w0.1.1 + phiMat a b ε 0 1 * w0.1.2) * v0.1.1,
             (phiMat a b ε 0 0 * w0.1.1 + phiMat a b ε 0 1 * w0.1.2) * v0.1.2;
             (phiMat a b ε 1 0 * w0.1.1 + phiMat a b ε 1 1 * w0.1.2) * v0.1.1,
             (phiMat a b ε 1 0 * w0.1.1 + phiMat a b ε 1 1 * w0.1.2) * v0.1.2] := by
        rw [phiMat_mul hodd hab, hw0_fac]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
      have hw_eps_prim : ∃ c1 c2 : ZMod n,
          c1 * (phiMat a b ε 0 0 * w0.1.1 + phiMat a b ε 0 1 * w0.1.2) +
          c2 * (phiMat a b ε 1 0 * w0.1.1 + phiMat a b ε 1 1 * w0.1.2) = 1 := by
        obtain ⟨d1, d2, hd⟩ := w0.2
        have hdet1 : Matrix.det (phiMat a b ε) = 1 := by rw [phiMat_det hodd hab, hε_norm, Nat.cast_one]
        set E := phiMat a b ε
        refine ⟨d1 * E 1 1 - d2 * E 1 0, -d1 * E 0 1 + d2 * E 0 0, ?_⟩
        have hdet' : E 0 0 * E 1 1 - E 0 1 * E 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet1
        linear_combination (d1 * w0.1.1 + d2 * w0.1.2) * hdet' + hd
      let w_eps : PrimVec n := ⟨(phiMat a b ε 0 0 * w0.1.1 + phiMat a b ε 0 1 * w0.1.2,
        phiMat a b ε 1 0 * w0.1.1 + phiMat a b ε 1 1 * w0.1.2), hw_eps_prim⟩
      exact ⟨w_eps, hnorm_eq, hM_eq, (hQunit_iff (ε * q0) hnorm_eq v0 w_eps hM_eq).mp hQv0⟩
    let mulUnit : (ε : Hurw) → ε ∈ Hurw.unitFinset → GoodHurw n := fun ε hε =>
      have hp := hmul_props ε ((Hurw.mem_unitFinset_iff ε).mp hε)
      ⟨ε * q0, (Classical.choose_spec hp).1, (Classical.choose_spec hp).2.2⟩
    have hbij : (Finset.univ.filter fun q : GoodHurw n => π q = L).card = Hurw.unitFinset.card := by
      refine (Finset.card_bij mulUnit ?_ ?_ ?_).symm
      · intro ε hε
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
        obtain ⟨w_eps, _, hM_eq, _⟩ := hmul_props ε ((Hurw.mem_unitFinset_iff ε).mp hε)
        exact (hpi_of_fac (mulUnit ε hε) v0 w_eps hM_eq).trans hv0
      · intro ε₁ _ ε₂ _ heq
        have hv12 : ε₁ * q0 = ε₂ * q0 := congrArg Subtype.val heq
        have hq0Z : q0.normZ = (n : ℤ) := by have := q0.coe_norm; omega
        have hofn_ne : (n : ℤ) ≠ 0 := by omega
        have hmul : Hurw.ofInt (n : ℤ) * ε₁ = Hurw.ofInt (n : ℤ) * ε₂ := by
          calc Hurw.ofInt (n : ℤ) * ε₁ = ε₁ * Hurw.ofInt (n : ℤ) := Hurw.ofInt_comm _ _
            _ = (ε₁ * q0) * q0.conj := by rw [mul_assoc, Hurw.mul_conj, hq0Z]
            _ = (ε₂ * q0) * q0.conj := by rw [hv12]
            _ = ε₂ * Hurw.ofInt (n : ℤ) := by rw [mul_assoc, Hurw.mul_conj, hq0Z]
            _ = Hurw.ofInt (n : ℤ) * ε₂ := (Hurw.ofInt_comm _ _).symm
        rw [Hurw.ofInt_mul, Hurw.ofInt_mul] at hmul
        exact Hurw.ext'
          (mul_left_cancel₀ hofn_ne (congrArg Hurw.x0 hmul))
          (mul_left_cancel₀ hofn_ne (congrArg Hurw.x1 hmul))
          (mul_left_cancel₀ hofn_ne (congrArg Hurw.x2 hmul))
          (mul_left_cancel₀ hofn_ne (congrArg Hurw.x3 hmul))
      · intro q hq
        have hq_eq : π q = L := (Finset.mem_filter.mp hq).2
        obtain ⟨v1, w1, hw1, hpi1⟩ := hfac_of_pi q
        have hv1_eq : (⟦v1⟧ : P1 n) = ⟦v0⟧ := hpi1.symm.trans ((congrArg Subtype.val hq_eq).trans hv0.symm)
        obtain ⟨u, hux, huy⟩ := Quotient.exact hv1_eq
        -- So phiMat a b q.1 = !![w1.1 * u⁻¹, 0; w1.2 * u⁻¹, 0] * A = phiMat a b z * phiMat a b t!
        obtain ⟨z, hz⟩ := phiMat_surjective hodd hab !![w1.1.1 * u⁻¹.1, 0; w1.1.2 * u⁻¹.1, 0]
        have hdiff0 : phiMat a b (q.1 - z * t) = 0 := by
          have hneg : ∀ p : Hurw, phiMat a b (-p) = -phiMat a b p := fun p => by
            have := phiMat_add a b p (-p)
            rw [add_neg_cancel] at this
            have h0 : phiMat a b 0 = 0 := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [phiMat, show (0 : Hurw).x0 = 0 from rfl, show (0 : Hurw).x1 = 0 from rfl,
                  show (0 : Hurw).x2 = 0 from rfl, show (0 : Hurw).x3 = 0 from rfl]
            rw [h0] at this
            exact eq_neg_of_add_eq_zero_right this.symm
          rw [sub_eq_add_neg, phiMat_add, hneg, phiMat_mul hodd hab, hz, ht, hw1]
          have hu1 : u⁻¹.1 * u.1 = 1 := Units.inv_mul u
          have hux' : u⁻¹.1 * v0.1.1 = v1.1.1 := by rw [← hux, ← mul_assoc, hu1, one_mul]
          have huy' : u⁻¹.1 * v0.1.2 = v1.1.2 := by rw [← huy, ← mul_assoc, hu1, one_mul]
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp only [A, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Fin.zero_eta, Fin.mk_one, Matrix.zero_apply, zero_mul, add_zero, neg_zero];
             simp only [mul_assoc, hux', huy'];
             ring)
        obtain ⟨z', hz'⟩ := (phiMat_eq_zero_iff hodd hab _).mp hdiff0
        have hq_eq_mul : q.1 = (z' * r + z * s) * q0 := by
          calc q.1 = (q.1 - z * t) + z * t := by abel
            _ = Hurw.ofInt (n : ℤ) * z' + z * t := by rw [hz']
            _ = z' * Hurw.ofInt (n : ℤ) + z * t := by rw [Hurw.ofInt_comm]
            _ = z' * (r * q0) + z * (s * q0) := by rw [hnq0, htq0]
            _ = (z' * r + z * s) * q0 := by noncomm_ring
        set ε := z' * r + z * s
        have hε_norm : ε.norm = 1 := by
          have h1 : q.1.norm = ε.norm * q0.norm := by rw [hq_eq_mul, Hurw.norm_mul]
          rw [q.2.1, hq0_norm] at h1
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (h1.symm.trans (one_mul n).symm)
        exact ⟨ε, (Hurw.mem_unitFinset_iff ε).mpr hε_norm, Subtype.ext hq_eq_mul.symm⟩
    rw [hbij, Hurw.card_unitFinset]
  haveI := finite_goodP1 n a b
  haveI := Fintype.ofFinite (GoodP1 n a b)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := π)
    (s := (Finset.univ : Finset (GoodHurw n))) (t := (Finset.univ : Finset (GoodP1 n a b)))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hpart
  rw [hpart]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- For every odd `n ≥ 1` and `a, b : ZMod n` with `a^2 + b^2 = -1`,
`pq n = 4 * Nat.card (GoodP1 n a b)`. -/
private lemma pq_odd_eq_four_mul_goodP1 {n : ℕ} (hodd : Odd n)
    {a b : ZMod n} (hab : a ^ 2 + b ^ 2 = -1) :
    pq n = 4 * Nat.card (GoodP1 n a b) := by
  have h1 := six_mul_pq_eq_card_goodHurw n hodd
  have h2 := card_goodHurw_eq_24_mul_goodP1 hodd hab
  omega

/-! ## Section 6: Counting `GoodP1` (CRT multiplicativity + prime-power counts) and final assembly -/

private lemma card_goodP1_mul_equiv {m n : ℕ} (crt : ZMod (m * n) ≃+* ZMod m × ZMod n)
    {a b : ZMod (m * n)} :
    let f1 : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp crt.toRingHom
    let f2 : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp crt.toRingHom
    Nat.card (GoodP1 (m * n) a b) =
      Nat.card (GoodP1 m (f1 a) (f1 b)) * Nat.card (GoodP1 n (f2 a) (f2 b)) := by
  intro f1 f2
  -- Equivalence P1 (m * n) ≃ P1 m × P1 n via CRT
  have hQ1 : ∀ v : ZMod (m * n) × ZMod (m * n),
      f1 (Qform a b v) = Qform (f1 a) (f1 b) (f1 v.1, f1 v.2) := fun v => by
    simp [Qform, map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hQ2 : ∀ v : ZMod (m * n) × ZMod (m * n),
      f2 (Qform a b v) = Qform (f2 a) (f2 b) (f2 v.1, f2 v.2) := fun v => by
    simp [Qform, map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hisUnit_crt : ∀ z : ZMod (m * n), IsUnit z ↔ IsUnit (f1 z) ∧ IsUnit (f2 z) := by
    intro z
    constructor
    · intro h; exact ⟨h.map f1, h.map f2⟩
    · rintro ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
      have hmul1 : z * crt.symm (u1⁻¹.1, u2⁻¹.1) = 1 := by
        apply crt.injective
        simp only [map_mul, map_one, RingEquiv.apply_symm_apply]
        ext
        · change f1 z * u1⁻¹.1 = 1; rw [← hu1]; exact Units.mul_inv u1
        · change f2 z * u2⁻¹.1 = 1; rw [← hu2]; exact Units.mul_inv u2
      exact ⟨⟨z, crt.symm (u1⁻¹.1, u2⁻¹.1), hmul1, by rw [mul_comm _ z]; exact hmul1⟩, rfl⟩
  let map1 : PrimVec (m * n) → PrimVec m := fun v =>
    ⟨(f1 v.1.1, f1 v.1.2), by
      obtain ⟨c1, c2, hc⟩ := v.2
      exact ⟨f1 c1, f1 c2, by simpa [map_add, map_mul, map_one] using congrArg f1 hc⟩⟩
  let map2 : PrimVec (m * n) → PrimVec n := fun v =>
    ⟨(f2 v.1.1, f2 v.1.2), by
      obtain ⟨c1, c2, hc⟩ := v.2
      exact ⟨f2 c1, f2 c2, by simpa [map_add, map_mul, map_one] using congrArg f2 hc⟩⟩
  let toP : P1 (m * n) → P1 m × P1 n :=
    Quotient.lift (fun v => (⟦map1 v⟧, ⟦map2 v⟧)) (by
      rintro v₁ v₂ ⟨u, h1, h2⟩
      exact Prod.ext
        (Quotient.sound ⟨Units.map f1.toMonoidHom u,
          by simpa [map1, map_mul] using congrArg f1 h1,
          by simpa [map1, map_mul] using congrArg f1 h2⟩)
        (Quotient.sound ⟨Units.map f2.toMonoidHom u,
          by simpa [map2, map_mul] using congrArg f2 h1,
          by simpa [map2, map_mul] using congrArg f2 h2⟩))
  let toF : GoodP1 (m * n) a b → GoodP1 m (f1 a) (f1 b) × GoodP1 n (f2 a) (f2 b) := fun L =>
    ⟨⟨(toP L.1).1, fun v1 hv1 => by
        obtain ⟨v, hv⟩ := Quotient.exists_rep L.1
        have hQ := L.2 v hv
        have h1 : (⟦map1 v⟧ : P1 m) = ⟦v1⟧ := by
          have : toP L.1 = (⟦map1 v⟧, ⟦map2 v⟧) := by rw [← hv]; rfl
          rw [this] at hv1; exact hv1.symm
        obtain ⟨u, hx, hy⟩ := Quotient.exact h1
        have hQ1' : IsUnit (Qform (f1 a) (f1 b) (map1 v).1) := by
          rw [← hQ1]; exact (hisUnit_crt _).mp hQ |>.1
        have hQv1 : Qform (f1 a) (f1 b) v1.1 = u.1 ^ 2 * Qform (f1 a) (f1 b) (map1 v).1 := by
          have : v1.1 = (u.1 * (map1 v).1.1, u.1 * (map1 v).1.2) := Prod.ext hx.symm hy.symm
          rw [this, Qform_smul]
        rw [hQv1]; exact (u.isUnit.pow 2).mul hQ1'⟩,
     ⟨(toP L.1).2, fun v2 hv2 => by
        obtain ⟨v, hv⟩ := Quotient.exists_rep L.1
        have hQ := L.2 v hv
        have h2 : (⟦map2 v⟧ : P1 n) = ⟦v2⟧ := by
          have : toP L.1 = (⟦map1 v⟧, ⟦map2 v⟧) := by rw [← hv]; rfl
          rw [this] at hv2; exact hv2.symm
        obtain ⟨u, hx, hy⟩ := Quotient.exact h2
        have hQ2' : IsUnit (Qform (f2 a) (f2 b) (map2 v).1) := by
          rw [← hQ2]; exact (hisUnit_crt _).mp hQ |>.2
        have hQv2 : Qform (f2 a) (f2 b) v2.1 = u.1 ^ 2 * Qform (f2 a) (f2 b) (map2 v).1 := by
          have : v2.1 = (u.1 * (map2 v).1.1, u.1 * (map2 v).1.2) := Prod.ext hx.symm hy.symm
          rw [this, Qform_smul]
        rw [hQv2]; exact (u.isUnit.pow 2).mul hQ2'⟩⟩
  have hbij : Function.Bijective toF := by
    refine ⟨?_, ?_⟩
    · intro L₁ L₂ heq
      obtain ⟨v₁, hv₁⟩ := Quotient.exists_rep L₁.1
      obtain ⟨v₂, hv₂⟩ := Quotient.exists_rep L₂.1
      have h1 : (⟦map1 v₁⟧ : P1 m) = ⟦map1 v₂⟧ := by
        have := congrArg (fun p => p.1.1) heq
        change (toP L₁.1).1 = (toP L₂.1).1 at this
        rw [← hv₁, ← hv₂] at this; exact this
      have h2 : (⟦map2 v₁⟧ : P1 n) = ⟦map2 v₂⟧ := by
        have := congrArg (fun p => p.2.1) heq
        change (toP L₁.1).2 = (toP L₂.1).2 at this
        rw [← hv₁, ← hv₂] at this; exact this
      obtain ⟨u1, h1x, h1y⟩ := Quotient.exact h1
      obtain ⟨u2, h2x, h2y⟩ := Quotient.exact h2
      let u : (ZMod (m * n))ˣ :=
        ⟨crt.symm (u1.1, u2.1), crt.symm (u1⁻¹.1, u2⁻¹.1),
         by apply crt.injective; simp only [map_mul, map_one, RingEquiv.apply_symm_apply]; ext <;> simp,
         by apply crt.injective; simp only [map_mul, map_one, RingEquiv.apply_symm_apply]; ext <;> simp⟩
      apply Subtype.ext
      rw [← hv₁, ← hv₂]
      apply Quotient.sound
      refine ⟨u, ?_, ?_⟩
      · apply crt.injective; simp only [u, map_mul, RingEquiv.apply_symm_apply]
        exact Prod.ext h1x h2x
      · apply crt.injective; simp only [u, map_mul, RingEquiv.apply_symm_apply]
        exact Prod.ext h1y h2y
    · rintro ⟨L1, L2⟩
      obtain ⟨v1, hv1⟩ := Quotient.exists_rep L1.1
      obtain ⟨v2, hv2⟩ := Quotient.exists_rep L2.1
      have hQ1' : IsUnit (Qform (f1 a) (f1 b) v1.1) := L1.2 v1 hv1
      have hQ2' : IsUnit (Qform (f2 a) (f2 b) v2.1) := L2.2 v2 hv2
      let v : PrimVec (m * n) :=
        ⟨(crt.symm (v1.1.1, v2.1.1), crt.symm (v1.1.2, v2.1.2)), by
          obtain ⟨c1, d1, h1⟩ := v1.2
          obtain ⟨c2, d2, h2⟩ := v2.2
          refine ⟨crt.symm (c1, c2), crt.symm (d1, d2), ?_⟩
          apply crt.injective
          simp only [map_add, map_mul, map_one, RingEquiv.apply_symm_apply]
          exact Prod.ext h1 h2⟩
      have hv_f1 : (map1 v).1 = v1.1 := Prod.ext
        (by change (crt (crt.symm (v1.1.1, v2.1.1))).1 = v1.1.1; rw [crt.apply_symm_apply])
        (by change (crt (crt.symm (v1.1.2, v2.1.2))).1 = v1.1.2; rw [crt.apply_symm_apply])
      have hv_f2 : (map2 v).1 = v2.1 := Prod.ext
        (by change (crt (crt.symm (v1.1.1, v2.1.1))).2 = v2.1.1; rw [crt.apply_symm_apply])
        (by change (crt (crt.symm (v1.1.2, v2.1.2))).2 = v2.1.2; rw [crt.apply_symm_apply])
      have hQv : IsUnit (Qform a b v.1) := by
        rw [hisUnit_crt, hQ1, hQ2]
        have h1 : (f1 v.1.1, f1 v.1.2) = v1.1 := hv_f1
        have h2 : (f2 v.1.1, f2 v.1.2) = v2.1 := hv_f2
        rw [h1, h2]
        exact ⟨hQ1', hQ2'⟩
      let L : GoodP1 (m * n) a b :=
        ⟨⟦v⟧, fun v' hv' => by
          obtain ⟨u, hx, hy⟩ := Quotient.exact hv'
          have hq : Qform a b v.1 = u.1 ^ 2 * Qform a b v'.1 := by
            have : v.1 = (u.1 * v'.1.1, u.1 * v'.1.2) := Prod.ext hx.symm hy.symm
            rw [this, Qform_smul]
          have hQv' := hQv
          rw [hq] at hQv'
          exact isUnit_of_mul_isUnit_right hQv'⟩
      refine ⟨L, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change (⟦map1 v⟧ : P1 m) = L1.1
        rw [← hv1, Subtype.ext hv_f1]
      · change (⟦map2 v⟧ : P1 n) = L2.1
        rw [← hv2, Subtype.ext hv_f2]
  rw [Nat.card_congr (Equiv.ofBijective toF hbij), Nat.card_prod]

private lemma card_goodP1_mul {m n : ℕ} (_hm : Odd m) (_hn : Odd n) (hcop : Nat.Coprime m n)
    {a b : ZMod (m * n)} :
    let crt := ZMod.chineseRemainder hcop
    let f1 : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp crt.toRingHom
    let f2 : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp crt.toRingHom
    Nat.card (GoodP1 (m * n) a b) =
      Nat.card (GoodP1 m (f1 a) (f1 b)) * Nat.card (GoodP1 n (f2 a) (f2 b)) :=
  card_goodP1_mul_equiv (ZMod.chineseRemainder hcop)

/-- Lifting `GoodP1` from `p` to `p^k`: `|GoodP1 (p^k)| = p^(k - 1) * |GoodP1 p|`. -/
private lemma card_goodP1_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (a b : ZMod (p ^ k)) :
    let f : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
    Nat.card (GoodP1 (p ^ k) a b) = p ^ (k - 1) * Nat.card (GoodP1 p (f a) (f b)) := by
  intro f
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  haveI : NeZero (p ^ k) := ⟨by positivity⟩
  haveI : NeZero (p ^ (k - 1)) := ⟨by positivity⟩
  haveI := finite_goodP1 (p ^ k) a b
  haveI := Fintype.ofFinite (GoodP1 (p ^ k) a b)
  haveI := finite_goodP1 p (f a) (f b)
  haveI := Fintype.ofFinite (GoodP1 p (f a) (f b))
  have hunit_iff : ∀ z : ZMod (p ^ k), IsUnit z ↔ f z ≠ 0 := by
    intro z
    constructor
    · rintro ⟨u, hu⟩ h0
      have hu1 : (u.1 : ZMod (p ^ k)) * u⁻¹.1 = 1 := Units.mul_inv u
      have h1 : f u.1 * f u⁻¹.1 = 1 := by rw [← map_mul, hu1, map_one]
      rw [hu, h0, zero_mul] at h1
      exact zero_ne_one h1
    · intro hne
      have hnd : ¬ p ∣ z.val := fun hd => hne (by
        have h1 : f z = (z.val : ZMod p) := by conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast]
        rw [h1]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hd)
      have hcop : Nat.Coprime z.val (p ^ k) := ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right k
      have := (ZMod.isUnit_iff_coprime z.val (p ^ k)).mpr hcop
      rwa [ZMod.natCast_zmod_val] at this
  have hQf : ∀ v : ZMod (p ^ k) × ZMod (p ^ k),
      f (Qform a b v) = Qform (f a) (f b) (f v.1, f v.2) := fun v => by
    simp [Qform, map_add, map_sub, map_mul, map_pow, map_ofNat]
  let redVec : PrimVec (p ^ k) → PrimVec p := fun v =>
    ⟨(f v.1.1, f v.1.2), by
      obtain ⟨c1, c2, hc⟩ := v.2
      exact ⟨f c1, f c2, by simpa [map_add, map_mul, map_one] using congrArg f hc⟩⟩
  let redP : P1 (p ^ k) → P1 p :=
    Quotient.lift (fun v => ⟦redVec v⟧) (by
      rintro v₁ v₂ ⟨u, hx, hy⟩
      exact Quotient.sound ⟨Units.map f.toMonoidHom u,
        by simpa [redVec, map_mul] using congrArg f hx,
        by simpa [redVec, map_mul] using congrArg f hy⟩)
  let π : GoodP1 (p ^ k) a b → GoodP1 p (f a) (f b) := fun L =>
    ⟨redP L.1, fun v0 hv0 => by
      obtain ⟨v, hv⟩ := Quotient.exists_rep L.1
      have hQ := L.2 v hv
      have h1 : (⟦redVec v⟧ : P1 p) = ⟦v0⟧ := by
        have : redP L.1 = ⟦redVec v⟧ := by rw [← hv]; rfl
        rw [this] at hv0; exact hv0.symm
      obtain ⟨u, hx, hy⟩ := Quotient.exact h1
      have hQf_nz : Qform (f a) (f b) (redVec v).1 ≠ 0 := by
        rw [← hQf]; exact (hunit_iff _).mp hQ
      have hQv0 : Qform (f a) (f b) v0.1 = u.1 ^ 2 * Qform (f a) (f b) (redVec v).1 := by
        have : v0.1 = (u.1 * (redVec v).1.1, u.1 * (redVec v).1.2) := Prod.ext hx.symm hy.symm
        rw [this, Qform_smul]
      rw [hQv0]
      exact (u.isUnit.pow 2).mul (isUnit_iff_ne_zero.mpr hQf_nz)⟩
  -- Every fiber of π has size p^(k - 1)!
  have hfiber : ∀ L0 : GoodP1 p (f a) (f b),
      (Finset.univ.filter fun L : GoodP1 (p ^ k) a b => π L = L0).card = p ^ (k - 1) := by
    intro L0
    obtain ⟨v0, hv0⟩ := Quotient.exists_rep L0.1
    have hQv0 : Qform (f a) (f b) v0.1 ≠ 0 := isUnit_iff_ne_zero.mp (L0.2 v0 hv0)
    by_cases hx0 : v0.1.1 = 0
    · -- Then v0.1.2 ≠ 0, so L0 = ⟦(0, 1)⟧! Lifts are ⟦(p * t, 1)⟧ for t ∈ Fin (p^(k-1))!
      have hy0 : v0.1.2 ≠ 0 := by
        intro hy; obtain ⟨c1, c2, hc⟩ := v0.2
        rw [hx0, hy, mul_zero, mul_zero, add_zero] at hc; exact zero_ne_one hc
      have hL0_eq : L0.1 = ⟦⟨(0, 1), ⟨0, 1, by simp⟩⟩⟧ := by
        rw [← hv0]; apply Quotient.sound
        refine ⟨Units.mk0 v0.1.2⁻¹ (inv_ne_zero hy0), ?_, ?_⟩
        · simp [hx0]
        · simp [inv_mul_cancel₀ hy0]
      have hQ01 : Qform (f a) (f b) (0, 1) ≠ 0 := isUnit_iff_ne_zero.mp (L0.2 ⟨(0, 1), ⟨0, 1, by simp⟩⟩ hL0_eq.symm)
      have hbij : (Finset.univ.filter fun L : GoodP1 (p ^ k) a b => π L = L0).card =
          (Finset.univ : Finset (Fin (p ^ (k - 1)))).card := by
        refine (Finset.card_bij
          (fun (t : Fin (p ^ (k - 1))) _ =>
            let vt : PrimVec (p ^ k) := ⟨(((p * t.1 : ℕ) : ZMod (p ^ k)), 1), ⟨0, 1, by simp⟩⟩
            have hQt : IsUnit (Qform a b vt.1) := by
              rw [hunit_iff, hQf]
              have hfp : f ((p * t.1 : ℕ) : ZMod (p ^ k)) = 0 := by
                rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
              simp only [vt, hfp, map_one]; exact hQ01
            (⟨⟦vt⟧, fun v hv => by
              obtain ⟨u, hx, hy⟩ := Quotient.exact hv
              have hq : Qform a b vt.1 = u.1 ^ 2 * Qform a b v.1 := by
                have : vt.1 = (u.1 * v.1.1, u.1 * v.1.2) := Prod.ext hx.symm hy.symm
                rw [this, Qform_smul]
              exact isUnit_of_mul_isUnit_right (hq ▸ hQt)⟩ : GoodP1 (p ^ k) a b))
          ?_ ?_ ?_).symm
        · intro t _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
          change redP ⟦_⟧ = L0.1
          rw [hL0_eq]; dsimp only [redP]; rw [Quotient.lift_mk]
          apply Quotient.sound
          refine ⟨1, ?_, ?_⟩
          · simp [redVec, map_natCast, Nat.cast_mul, ZMod.natCast_self]
          · simp [redVec]
        · intro t₁ _ t₂ _ heq
          have hq := congrArg (fun L : GoodP1 (p ^ k) a b => L.1) heq
          obtain ⟨u, hx, hy⟩ := Quotient.exact hq
          simp only [mul_one] at hy
          rw [hy, one_mul] at hx
          have hcast : ((p * t₁.1 : ℕ) : ZMod (p ^ k)) = ((p * t₂.1 : ℕ) : ZMod (p ^ k)) := hx
          have hlt1 : p * t₁.1 < p ^ k := by
            calc p * t₁.1 < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_left t₁.2 hp.pos
              _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
          have hlt2 : p * t₂.1 < p ^ k := by
            calc p * t₂.1 < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_left t₂.2 hp.pos
              _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
          have hv1 : ((p * t₁.1 : ℕ) : ZMod (p ^ k)).val = p * t₁.1 := ZMod.val_natCast_of_lt hlt1
          have hv2 : ((p * t₂.1 : ℕ) : ZMod (p ^ k)).val = p * t₂.1 := ZMod.val_natCast_of_lt hlt2
          have hmul_eq : p * t₁.1 = p * t₂.1 := by rw [← hv1, ← hv2, hcast]
          exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hmul_eq)
        · intro L hL
          have hpi : redP L.1 = L0.1 := congrArg Subtype.val (Finset.mem_filter.mp hL).2
          obtain ⟨v, hv⟩ := Quotient.exists_rep L.1
          rw [← hv, hL0_eq] at hpi
          dsimp only [redP] at hpi; rw [Quotient.lift_mk] at hpi
          obtain ⟨u0, hu0x, hu0y⟩ := Quotient.exact hpi
          have hfx0 : f v.1.1 = 0 := by
            have : u0.1 * f v.1.1 = 0 := hu0x
            exact (mul_eq_zero.mp this).resolve_left u0.ne_zero
          have hfy_ne : f v.1.2 ≠ 0 := by
            intro h0
            have hu0y' : u0.1 * f v.1.2 = 1 := hu0y
            rw [h0, mul_zero] at hu0y'; exact zero_ne_one hu0y'
          obtain ⟨uy, huy⟩ := (hunit_iff v.1.2).mpr hfy_ne
          set x' : ZMod (p ^ k) := uy⁻¹.1 * v.1.1
          have hfx' : f x' = 0 := by simp [x', map_mul, hfx0]
          have hp_dvd_x' : p ∣ x'.val := by
            have h1 : f x' = (x'.val : ZMod p) := by conv_lhs => rw [← ZMod.natCast_zmod_val x']; rw [map_natCast]
            rw [h1] at hfx'; exact (ZMod.natCast_eq_zero_iff _ _).mp hfx'
          obtain ⟨tval, htval⟩ := hp_dvd_x'
          have ht_lt : tval < p ^ (k - 1) := by
            have hx_lt : x'.val < p ^ k := x'.val_lt
            have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
            rw [htval, hpk] at hx_lt
            exact Nat.lt_of_mul_lt_mul_left hx_lt
          refine ⟨⟨tval, ht_lt⟩, Finset.mem_univ _, Subtype.ext ?_⟩
          rw [← hv]
          apply Quotient.sound
          refine ⟨uy, ?_, ?_⟩
          · change uy.1 * ((p * tval : ℕ) : ZMod (p ^ k)) = v.1.1
            have : ((p * tval : ℕ) : ZMod (p ^ k)) = x' := by rw [← htval, ZMod.natCast_zmod_val]
            rw [this]; dsimp only [x']; rw [← mul_assoc, Units.mul_inv, one_mul]
          · change uy.1 * 1 = v.1.2; rw [mul_one, huy]
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    · -- Then v0.1.1 ≠ 0, so L0 = ⟦(1, y0)⟧! Lifts are ⟦(1, y0.val + p * t)⟧ for t ∈ Fin (p^(k-1))!
      set y0 : ZMod p := v0.1.1⁻¹ * v0.1.2
      have hL0_eq : L0.1 = ⟦⟨(1, y0), ⟨1, 0, by simp⟩⟩⟧ := by
        rw [← hv0]; apply Quotient.sound
        refine ⟨Units.mk0 v0.1.1⁻¹ (inv_ne_zero hx0), ?_, rfl⟩
        simp [inv_mul_cancel₀ hx0]
      have hQ1y0 : Qform (f a) (f b) (1, y0) ≠ 0 :=
        isUnit_iff_ne_zero.mp (L0.2 ⟨(1, y0), ⟨1, 0, by simp⟩⟩ hL0_eq.symm)
      have hbij : (Finset.univ.filter fun L : GoodP1 (p ^ k) a b => π L = L0).card =
          (Finset.univ : Finset (Fin (p ^ (k - 1)))).card := by
        refine (Finset.card_bij
          (fun (t : Fin (p ^ (k - 1))) _ =>
            let vt : PrimVec (p ^ k) := ⟨(1, ((y0.val + p * t.1 : ℕ) : ZMod (p ^ k))), ⟨1, 0, by simp⟩⟩
            have hQt : IsUnit (Qform a b vt.1) := by
              rw [hunit_iff, hQf]
              have hfy : f ((y0.val + p * t.1 : ℕ) : ZMod (p ^ k)) = y0 := by
                rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
                  ZMod.natCast_zmod_val]
              simp only [vt, map_one, hfy]; exact hQ1y0
            (⟨⟦vt⟧, fun v hv => by
              obtain ⟨u, hx, hy⟩ := Quotient.exact hv
              have hq : Qform a b vt.1 = u.1 ^ 2 * Qform a b v.1 := by
                have : vt.1 = (u.1 * v.1.1, u.1 * v.1.2) := Prod.ext hx.symm hy.symm
                rw [this, Qform_smul]
              exact isUnit_of_mul_isUnit_right (hq ▸ hQt)⟩ : GoodP1 (p ^ k) a b))
          ?_ ?_ ?_).symm
        · intro t _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
          change redP ⟦_⟧ = L0.1
          rw [hL0_eq]; dsimp only [redP]; rw [Quotient.lift_mk]
          apply Quotient.sound
          refine ⟨1, by simp [redVec], ?_⟩
          simp [redVec, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, ZMod.natCast_zmod_val]
        · intro t₁ _ t₂ _ heq
          have hq := congrArg (fun L : GoodP1 (p ^ k) a b => L.1) heq
          obtain ⟨u, hx, hy⟩ := Quotient.exact hq
          simp only [mul_one] at hx
          rw [hx, one_mul] at hy
          have hlt1 : y0.val + p * t₁.1 < p ^ k := by
            have hy_lt : y0.val < p := y0.val_lt
            have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
            have ht1 : t₁.1 + 1 ≤ p ^ (k - 1) := t₁.2
            have : p * (t₁.1 + 1) ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p ht1
            nlinarith
          have hlt2 : y0.val + p * t₂.1 < p ^ k := by
            have hy_lt : y0.val < p := y0.val_lt
            have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
            have ht2 : t₂.1 + 1 ≤ p ^ (k - 1) := t₂.2
            have : p * (t₂.1 + 1) ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p ht2
            nlinarith
          have hv1 : ((y0.val + p * t₁.1 : ℕ) : ZMod (p ^ k)).val = y0.val + p * t₁.1 := ZMod.val_natCast_of_lt hlt1
          have hv2 : ((y0.val + p * t₂.1 : ℕ) : ZMod (p ^ k)).val = y0.val + p * t₂.1 := ZMod.val_natCast_of_lt hlt2
          have hy' : ((y0.val + p * t₁.1 : ℕ) : ZMod (p ^ k)) = ((y0.val + p * t₂.1 : ℕ) : ZMod (p ^ k)) := hy
          have heq_nat : y0.val + p * t₁.1 = y0.val + p * t₂.1 := by rw [← hv1, ← hv2, hy']
          exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos (by omega))
        · intro L hL
          have hpi : redP L.1 = L0.1 := congrArg Subtype.val (Finset.mem_filter.mp hL).2
          obtain ⟨v, hv⟩ := Quotient.exists_rep L.1
          rw [← hv, hL0_eq] at hpi
          dsimp only [redP] at hpi; rw [Quotient.lift_mk] at hpi
          obtain ⟨u0, hu0x, hu0y⟩ := Quotient.exact hpi
          have hfx_ne : f v.1.1 ≠ 0 := by
            intro h0
            have hu0x' : u0.1 * f v.1.1 = 1 := hu0x
            rw [h0, mul_zero] at hu0x'; exact zero_ne_one hu0x'
          obtain ⟨ux, hux⟩ := (hunit_iff v.1.1).mpr hfx_ne
          set y' : ZMod (p ^ k) := ux⁻¹.1 * v.1.2
          have hfy' : f y' = y0 := by
            have hu_eq : f ux.1 = u0⁻¹.1 := by
              have h1 : u0.1 * f ux.1 = 1 := by rw [hux]; exact hu0x
              calc f ux.1 = u0⁻¹.1 * (u0.1 * f ux.1) := by rw [← mul_assoc, Units.inv_mul, one_mul]
                _ = u0⁻¹.1 * 1 := by rw [h1]
                _ = u0⁻¹.1 := mul_one _
            have hfu_inv : f ux⁻¹.1 = u0.1 := by
              have hux1 : (ux⁻¹.1 : ZMod (p ^ k)) * ux.1 = 1 := Units.inv_mul ux
              have h1 : f ux⁻¹.1 * f ux.1 = 1 := by rw [← map_mul, hux1, map_one]
              rw [hu_eq] at h1
              calc f ux⁻¹.1 = f ux⁻¹.1 * (u0⁻¹.1 * u0.1) := by rw [Units.inv_mul, mul_one]
                _ = (f ux⁻¹.1 * u0⁻¹.1) * u0.1 := by ring
                _ = u0.1 := by rw [h1, one_mul]
            rw [show f y' = f ux⁻¹.1 * f v.1.2 from map_mul f _ _, hfu_inv, hu0y]
          have hmod_eq : y'.val % p = y0.val := by
            have h1 : f y' = (y'.val : ZMod p) := by conv_lhs => rw [← ZMod.natCast_zmod_val y']; rw [map_natCast]
            rw [h1] at hfy'
            have h2 := congrArg ZMod.val hfy'
            rwa [ZMod.val_natCast] at h2
          set tval := y'.val / p
          have hy'_eq : y0.val + p * tval = y'.val := by
            have hdiv := Nat.mod_add_div y'.val p
            dsimp only [tval]; rw [← hmod_eq]; exact hdiv
          have ht_lt : tval < p ^ (k - 1) := by
            have hpk : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
            have hy_lt : y'.val < p * p ^ (k - 1) := hpk ▸ y'.val_lt
            exact Nat.div_lt_of_lt_mul hy_lt
          refine ⟨⟨tval, ht_lt⟩, Finset.mem_univ _, Subtype.ext ?_⟩
          rw [← hv]
          apply Quotient.sound
          refine ⟨ux, by change ux.1 * 1 = v.1.1; rw [mul_one, hux], ?_⟩
          change ux.1 * ((y0.val + p * tval : ℕ) : ZMod (p ^ k)) = v.1.2
          have : ((y0.val + p * tval : ℕ) : ZMod (p ^ k)) = y' := by rw [hy'_eq, ZMod.natCast_zmod_val]
          rw [this]; dsimp only [y']; rw [← mul_assoc, Units.mul_inv, one_mul]
      rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := π)
    (s := (Finset.univ : Finset (GoodP1 (p ^ k) a b)))
    (t := (Finset.univ : Finset (GoodP1 p (f a) (f b))))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hpart
  rw [hpart]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Prime count of `GoodP1 p a b` for odd prime `p` with `a^2 + b^2 = -1`:
- `p = 3` → `3`
- `p % 6 = 1` → `p - 1`
- `p % 6 = 5` → `p + 1`. -/
private lemma card_goodP1_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) :
    Nat.card (GoodP1 p a b) =
      if p = 3 then 3 else if p % 6 = 1 then p - 1 else p + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst hp2; exact Nat.not_odd_iff_even.mpr even_two hodd
  -- Bijection GoodP1 p a b ≃ ({y : ZMod p // Qform a b (1, y) ≠ 0} ⊕ {u : Unit // Qform a b (0, 1) ≠ 0})
  let S1 := Finset.univ.filter fun y : ZMod p => Qform a b (1, y) ≠ 0
  let S0 : Finset Unit := Finset.univ.filter fun _ => Qform a b (0, 1) ≠ 0
  have hcard_split : Nat.card (GoodP1 p a b) = S1.card + S0.card := by
    haveI := finite_goodP1 p a b
    haveI := Fintype.ofFinite (GoodP1 p a b)
    rw [Nat.card_eq_fintype_card]
    let toF : (↥S1 ⊕ ↥S0) → GoodP1 p a b := Sum.elim
      (fun y => ⟨⟦⟨(1, y.1), ⟨1, 0, by simp⟩⟩⟧, fun v hv => by
        obtain ⟨u, hx, hy⟩ := Quotient.exact hv
        have hq : Qform a b (1, y.1) = u.1 ^ 2 * Qform a b v.1 := by
          have : (1, y.1) = (u.1 * v.1.1, u.1 * v.1.2) := Prod.ext hx.symm hy.symm
          rw [this, Qform_smul]
        have hQ1 : IsUnit (Qform a b (1, y.1)) := isUnit_iff_ne_zero.mpr (Finset.mem_filter.mp y.2).2
        rw [hq] at hQ1
        exact isUnit_of_mul_isUnit_right hQ1⟩)
      (fun u0 => ⟨⟦⟨(0, 1), ⟨0, 1, by simp⟩⟩⟧, fun v hv => by
        obtain ⟨u, hx, hy⟩ := Quotient.exact hv
        have hq : Qform a b (0, 1) = u.1 ^ 2 * Qform a b v.1 := by
          have : (0, 1) = (u.1 * v.1.1, u.1 * v.1.2) := Prod.ext hx.symm hy.symm
          rw [this, Qform_smul]
        have hQ0 : IsUnit (Qform a b (0, 1)) := isUnit_iff_ne_zero.mpr (Finset.mem_filter.mp u0.2).2
        rw [hq] at hQ0
        exact isUnit_of_mul_isUnit_right hQ0⟩)
    have hbij : Function.Bijective toF := by
      refine ⟨?_, ?_⟩
      · rintro (⟨y₁, hy₁⟩ | ⟨⟨⟩, h0₁⟩) (⟨y₂, hy₂⟩ | ⟨⟨⟩, h0₂⟩) heq
        · have hq := congrArg Subtype.val heq
          obtain ⟨u, hx, hy⟩ := Quotient.exact hq
          have hx1 : u.1 = 1 := by simpa using hx
          have hy1 : y₁ = y₂ := by simpa [hx1] using hy
          subst hy1; rfl
        · exfalso
          have hq := congrArg Subtype.val heq
          obtain ⟨u, hx, _⟩ := Quotient.exact hq
          have hx0 : u.1 = 0 := by simpa using hx
          exact u.ne_zero hx0
        · exfalso
          have hq := congrArg Subtype.val heq
          obtain ⟨u, hx, _⟩ := Quotient.exact hq
          have hx0 : (0 : ZMod p) = 1 := by simpa using hx
          exact zero_ne_one hx0
        · rfl
      · intro L
        obtain ⟨v, hv⟩ := Quotient.exists_rep L.1
        by_cases hx : v.1.1 = 0
        · have hy : v.1.2 ≠ 0 := by
            intro h0; obtain ⟨c1, c2, hc⟩ := v.2
            rw [hx, h0, mul_zero, mul_zero, add_zero] at hc; exact zero_ne_one hc
          have hrep : (⟦⟨(0, 1), ⟨0, 1, by simp⟩⟩⟧ : P1 p) = L.1 := by
            rw [← hv]; apply Quotient.sound
            exact ⟨Units.mk0 v.1.2 hy, by simp [hx], by simp⟩
          have hQ0 : Qform a b (0, 1) ≠ 0 := isUnit_iff_ne_zero.mp (L.2 _ hrep)
          exact ⟨Sum.inr ⟨(), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ0⟩⟩, Subtype.ext hrep⟩
        · have hrep : (⟦⟨(1, v.1.1⁻¹ * v.1.2), ⟨1, 0, by simp⟩⟩⟧ : P1 p) = L.1 := by
            rw [← hv]; apply Quotient.sound
            exact ⟨Units.mk0 v.1.1 hx, by simp, by simp [mul_inv_cancel_left₀ hx]⟩
          have hQ1 : Qform a b (1, v.1.1⁻¹ * v.1.2) ≠ 0 := isUnit_iff_ne_zero.mp (L.2 _ hrep)
          exact ⟨Sum.inl ⟨v.1.1⁻¹ * v.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ1⟩⟩, Subtype.ext hrep⟩
    rw [← Fintype.card_congr (Equiv.ofBijective toF hbij), Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  rw [hcard_split]
  -- Count roots of Qform a b! Let A = b - a - 1, B = -2*(a + b), C = -(b - a + 1).
  set A : ZMod p := b - a - 1
  set B : ZMod p := -2 * (a + b)
  set C : ZMod p := -(b - a + 1)
  have hdisc : B ^ 2 - 4 * A * C = -12 := by
    dsimp only [A, B, C]; linear_combination 8 * hab
  have hQ1_eq : ∀ y : ZMod p, Qform a b (1, y) = C * y ^ 2 + B * y + A := fun y => by
    dsimp only [Qform, A, B, C]; ring
  have hQ0_eq : Qform a b (0, 1) = C := by dsimp only [Qform, C]; ring
  -- Number of solutions to t^2 = -3 in ZMod p:
  have hsq_neg3 : (Finset.univ.filter fun t : ZMod p => t ^ 2 = -3).card =
      if p = 3 then 1 else if p % 6 = 1 then 2 else 0 := by
    by_cases hp3 : p = 3
    · subst hp3
      rw [if_pos rfl]
      have h30 : (-3 : ZMod 3) = 0 := by
        rw [show (3 : ZMod 3) = 0 from rfl, neg_zero]
      have hset : (Finset.univ.filter fun t : ZMod 3 => t ^ 2 = -3) = {0} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, h30, sq_eq_zero_iff]
      rw [hset, Finset.card_singleton]
    · rw [if_neg hp3]
      have hp_ne2_nat : p ≠ 2 := by
        rintro rfl; exact Nat.not_odd_iff_even.mpr even_two hodd
      have hp_ne3 : (3 : ZMod p) ≠ 0 := by
        intro h
        have h3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
      have hleg : legendreSym p (-3) = if p % 6 = 1 then 1 else -1 := by
        have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by
          have : p % 3 ≠ 0 := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
          omega
        haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
          rw [show (-3 : ℤ) = (-1) * 3 by norm_num, legendreSym.mul]
        have hneg1 : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
          rw [legendreSym.at_neg_one hp_ne2_nat, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hodd)]
        have hqr : legendreSym 3 p = (-1 : ℤ) ^ (p / 2) * legendreSym p 3 := by
          have h := legendreSym.quadratic_reciprocity' (p := p) (q := 3) hp_ne2_nat (by norm_num)
          simpa using h
        have hleg3 : legendreSym p (-3) = legendreSym 3 p := by
          rw [hmul, hneg1, hqr]
        rw [hleg3]
        have hmod : legendreSym 3 (p : ℤ) = legendreSym 3 ((p % 3 : ℕ) : ℤ) := by
          rw [legendreSym.mod 3 (p : ℤ), legendreSym.mod 3 ((p % 3 : ℕ) : ℤ)]
          congr 1; omega
        rw [hmod]
        have hiff : p % 6 = 1 ↔ p % 3 = 1 := by obtain ⟨k, hk⟩ := hodd; omega
        rcases hp_mod3 with h1 | h2
        · rw [h1, if_pos (hiff.mpr h1)]
          simp only [Nat.cast_one, legendreSym.at_one]
        · rw [h2, if_neg (fun h => by have := hiff.mp h; omega)]
          rw [legendreSym.eq_neg_one_iff 3]
          exact not_sq_two_zmod3
      have hcard_of_sq : ∀ r : ZMod p, r ≠ 0 →
          (Finset.univ.filter fun t : ZMod p => t ^ 2 = r ^ 2).card = 2 := by
        intro r hr
        have hset : (Finset.univ.filter fun t : ZMod p => t ^ 2 = r ^ 2) = {r, -r} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h
            have : (t - r) * (t + r) = 0 := by linear_combination h
            rcases mul_eq_zero.mp this with h1 | h2
            · left; exact sub_eq_zero.mp h1
            · right; exact eq_neg_of_add_eq_zero_left h2
          · rintro (rfl | rfl) <;> ring
        rw [hset, Finset.card_pair]
        intro hneg
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination hneg
        exact (mul_eq_zero.mp h2r).elim hp_ne2 hr
      by_cases h6 : p % 6 = 1
      · rw [if_pos h6] at hleg ⊢
        have hsq : IsSquare ((-3 : ℤ) : ZMod p) :=
          (legendreSym.eq_one_iff p (by simpa using neg_ne_zero.mpr hp_ne3)).mp hleg
        obtain ⟨r, hr⟩ := hsq
        have hr_sq : r ^ 2 = -3 := by simpa [sq] using hr.symm
        have hr_ne : r ≠ 0 := by
          rintro rfl; rw [zero_pow (by norm_num)] at hr_sq
          exact hp_ne3 (neg_eq_zero.mp hr_sq.symm)
        simpa [hr_sq] using hcard_of_sq r hr_ne
      · rw [if_neg h6] at hleg ⊢
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ hsq
        have hsq' : IsSquare ((-3 : ℤ) : ZMod p) := ⟨t, by simpa [sq] using hsq.symm⟩
        have hnsq : ¬ IsSquare ((-3 : ℤ) : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
        exact hnsq hsq'
  -- Now count S1.card + S0.card in both cases C = 0 and C ≠ 0!
  by_cases hC : C = 0
  · have hS0 : S0.card = 0 := by
      simp [S0, hQ0_eq, hC]
    rw [hS0, add_zero]
    -- Since C = 0, b - a = -1, so A = -2 ≠ 0 and B^2 = -12!
    have hA : A = -2 := by dsimp only [A, C] at hC ⊢; linear_combination -hC
    have hB2 : B ^ 2 = -12 := by rw [hC, mul_zero, sub_zero] at hdisc; exact hdisc
    have hS1_eq : S1.card = p - (Finset.univ.filter fun y : ZMod p => B * y - 2 = 0).card := by
      have h1 : S1.card + (Finset.univ.filter fun y : ZMod p => Qform a b (1, y) = 0).card = p := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
          (p := fun y => Qform a b (1, y) ≠ 0)
        simp only [not_not, Finset.card_univ, ZMod.card] at this
        exact this
      have hfilt : (Finset.univ.filter fun y : ZMod p => Qform a b (1, y) = 0) =
          (Finset.univ.filter fun y : ZMod p => B * y - 2 = 0) := by
        ext y; simp [hQ1_eq, hC, hA, sub_eq_add_neg]
      rw [← hfilt]; omega
    rw [hS1_eq]
    by_cases hp3 : p = 3
    · rw [if_pos hp3]
      have hB0 : B = 0 := by
        have h12 : (-12 : ZMod p) = 0 := by
          subst hp3
          have h12z : (12 : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff 12 3).mpr (by norm_num)
          rw [h12z, neg_zero]
        rw [h12] at hB2; exact sq_eq_zero_iff.mp hB2
      have hemp : (Finset.univ.filter fun y : ZMod p => B * y - 2 = 0).card = 0 := by
        rw [hB0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _; simp [hp_ne2]
      rw [hemp, hp3]
    · rw [if_neg hp3]
      have hB_ne : B ≠ 0 := by
        intro hB0; rw [hB0, zero_pow (by norm_num)] at hB2
        have h12 : (12 : ZMod p) = 0 := by linear_combination hB2
        have h3 : (3 : ZMod p) = 0 := by
          have : (2 : ZMod p) * ((2 : ZMod p) * (3 : ZMod p)) = 0 := by linear_combination h12
          exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hp_ne2)).resolve_left hp_ne2
        have hp_dvd_3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp_dvd_3)
      -- Since B ≠ 0 and B^2 = -12, (B / 2)^2 = -3, so p % 6 = 1!
      have h6 : p % 6 = 1 := by
        by_contra h6n
        rw [if_neg hp3, if_neg h6n] at hsq_neg3
        have hemp := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hsq_neg3)
        have hsqB : (B * 2⁻¹) ^ 2 = -3 := by
          have hinv : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ hp_ne2
          have h4ne : (4 : ZMod p) ≠ 0 := by
            have : (4 : ZMod p) = 2 * 2 := by norm_num
            rw [this]; exact mul_ne_zero hp_ne2 hp_ne2
          apply mul_left_cancel₀ h4ne
          calc (4 : ZMod p) * (B * 2⁻¹) ^ 2 = (2 * 2⁻¹) ^ 2 * B ^ 2 := by ring
            _ = 1 ^ 2 * (-12) := by rw [hinv, hB2]
            _ = 4 * (-3) := by ring
        exact hemp (Finset.mem_univ (B * 2⁻¹)) hsqB
      rw [if_pos h6]
      have huniq : (Finset.univ.filter fun y : ZMod p => B * y - 2 = 0) = {B⁻¹ * 2} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hy
          have : B * y = 2 := sub_eq_zero.mp hy
          calc y = B⁻¹ * (B * y) := by rw [← mul_assoc, inv_mul_cancel₀ hB_ne, one_mul]
            _ = B⁻¹ * 2 := by rw [this]
        · rintro rfl
          rw [← mul_assoc, mul_inv_cancel₀ hB_ne, one_mul, sub_self]
      rw [huniq, Finset.card_singleton]
  · -- Case C ≠ 0: S0.card = 1, and roots of Q(1, y) = 0 are in bijection with roots of t^2 = -3 via t = C*y + B*2⁻¹!
    have hS0 : S0.card = 1 := by
      have : S0 = {()} := by ext ⟨⟩; simp [S0, hQ0_eq, hC]
      rw [this, Finset.card_singleton]
    rw [hS0]
    have hS1_eq : S1.card = p - (Finset.univ.filter fun y : ZMod p => Qform a b (1, y) = 0).card := by
      have h1 : S1.card + (Finset.univ.filter fun y : ZMod p => Qform a b (1, y) = 0).card = p := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
          (p := fun y => Qform a b (1, y) ≠ 0)
        simp only [not_not, Finset.card_univ, ZMod.card] at this
        exact this
      omega
    have hroot_bij : (Finset.univ.filter fun y : ZMod p => Qform a b (1, y) = 0).card =
        (Finset.univ.filter fun t : ZMod p => t ^ 2 = -3).card := by
      have hinv2 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ hp_ne2
      have h4ne : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero hp_ne2 hp_ne2
      refine Finset.card_bij (fun y _ => C * y + B * 2⁻¹) ?_ ?_ ?_
      · intro y hy
        have hq0 : C * y ^ 2 + B * y + A = 0 := by rw [← hQ1_eq]; exact (Finset.mem_filter.mp hy).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply mul_left_cancel₀ h4ne
        have h2t : (2 : ZMod p) * (C * y + B * 2⁻¹) = 2 * C * y + B := by linear_combination B * hinv2
        calc (4 : ZMod p) * (C * y + B * 2⁻¹) ^ 2
            = (2 * (C * y + B * 2⁻¹)) ^ 2 := by ring
          _ = (2 * C * y + B) ^ 2 := by rw [h2t]
          _ = 4 * C * (C * y ^ 2 + B * y + A) + (B ^ 2 - 4 * A * C) := by ring
          _ = 4 * C * 0 + (-12) := by rw [hq0, hdisc]
          _ = 4 * (-3) := by ring
      · intro y₁ _ y₂ _ heq
        have hCy : C * y₁ = C * y₂ := by linear_combination heq
        exact mul_left_cancel₀ hC hCy
      · intro t ht
        have ht2 : t ^ 2 = -3 := (Finset.mem_filter.mp ht).2
        set y := C⁻¹ * (t - B * 2⁻¹)
        have hCy : C * y = t - B * 2⁻¹ := by
          dsimp only [y]; rw [← mul_assoc, mul_inv_cancel₀ hC, one_mul]
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by rw [hCy]; ring⟩
        rw [hQ1_eq]
        apply mul_left_cancel₀ hC
        apply mul_left_cancel₀ h4ne
        rw [mul_zero, mul_zero]
        have h2t : (2 : ZMod p) * C * y + B = 2 * t := by
          have : 2 * (C * y) = 2 * t - (2 * 2⁻¹) * B := by rw [hCy]; ring
          rw [hinv2, one_mul] at this; linear_combination this
        calc (4 : ZMod p) * (C * (C * y ^ 2 + B * y + A))
            = (2 * C * y + B) ^ 2 - (B ^ 2 - 4 * A * C) := by ring
          _ = (2 * t) ^ 2 - (-12) := by rw [h2t, hdisc]
          _ = 4 * t ^ 2 + 12 := by ring
          _ = 4 * (-3) + 12 := by rw [ht2]
          _ = 0 := by ring
    have hroots_le : (Finset.univ.filter fun y : ZMod p => Qform a b (1, y) = 0).card ≤ p := by
      calc _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
        _ = p := ZMod.card p
    rw [hS1_eq, hroot_bij, hsq_neg3]
    have hp3_ge : 3 ≤ p := by obtain ⟨k, rfl⟩ := hodd; have := hp.two_le; omega
    split_ifs <;> omega

/-- Final formula for `pq n` on all odd `n ≥ 1`, and divisibility by 4 for ALL `n ≥ 1`. -/
private lemma four_dvd_pq (n : ℕ) (hn : 1 ≤ n) : 4 ∣ pq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2
      by_cases h2m : 2 ∣ m
      · obtain ⟨r, rfl⟩ := h2m
        have hr : 1 ≤ r := by omega
        have h4 : 2 * (2 * r) = 4 * r := by ring
        rw [h4, pq_four_mul r hr]; exact dvd_zero 4
      · have hm_odd : Odd m := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
        rw [pq_two_mul_odd m hm_odd]
        exact ih m (by omega) (by omega)
    · have hodd : Odd n := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
      obtain ⟨a, b, hab⟩ := exists_sq_add_sq_eq_neg_one n hodd
      rw [pq_odd_eq_four_mul_goodP1 hodd hab]
      exact dvd_mul_right 4 _

private lemma four_dvd_tq (n : ℕ) (hn : 1 ≤ n) : 4 ∣ tq n := by
  rw [tq_eq_sum_pq n hn]
  exact Finset.dvd_sum fun d hd => four_dvd_pq d (Nat.pos_of_mem_divisors hd)

private lemma A354766_eq_sum_pqDiv4 (n : ℕ) (hn : 1 ≤ n) :
    A354766 n = ∑ d ∈ n.divisors, pqDiv4 d := by
  have h4 := four_dvd_tq n hn
  have hsum : 4 * A354766 n = 4 * ∑ d ∈ n.divisors, pqDiv4 d := by
    calc 4 * A354766 n = tq n := Nat.mul_div_cancel' h4
      _ = ∑ d ∈ n.divisors, pq d := tq_eq_sum_pq n hn
      _ = ∑ d ∈ n.divisors, 4 * pqDiv4 d := Finset.sum_congr rfl fun d hd =>
            (Nat.mul_div_cancel' (four_dvd_pq d (Nat.pos_of_mem_divisors hd))).symm
      _ = 4 * ∑ d ∈ n.divisors, pqDiv4 d := (Finset.mul_sum _ _ _).symm
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) hsum

private lemma pqDiv4_odd_eq {n : ℕ} (hodd : Odd n) {a b : ZMod n} (hab : a ^ 2 + b ^ 2 = -1) :
    pqDiv4 n = Nat.card (GoodP1 n a b) := by
  unfold pqDiv4
  rw [pq_odd_eq_four_mul_goodP1 hodd hab, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma pqDiv4_one : pqDiv4 1 = 1 := by
  have h := pqDiv4_odd_eq odd_one (a := (0 : ZMod 1)) (b := (0 : ZMod 1)) (Subsingleton.elim _ _)
  rw [h, Nat.card_eq_fintype_card]
  haveI : Unique (GoodP1 1 0 0) :=
    ⟨⟨⟨⟦⟨(0, 0), ⟨0, 0, Subsingleton.elim _ _⟩⟩⟧, fun _ _ => isUnit_of_subsingleton _⟩⟩,
     fun ⟨L, _⟩ => Subtype.ext (by
       obtain ⟨v, rfl⟩ := Quotient.exists_rep L
       exact Quotient.sound ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩)⟩
  exact Fintype.card_unique

private lemma pqDiv4_two : pqDiv4 2 = 1 := by
  unfold pqDiv4
  rw [show (2 : ℕ) = 2 * 1 by norm_num, pq_two_mul_odd 1 odd_one]
  exact pqDiv4_one

private lemma pqDiv4_two_pow {k : ℕ} (hk : 2 ≤ k) : pqDiv4 (2 ^ k) = 0 := by
  unfold pqDiv4
  have h4 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    calc 2 ^ k = 2 ^ (2 + (k - 2)) := by congr 1; omega
      _ = 4 * 2 ^ (k - 2) := by rw [pow_add]; norm_num
  rw [h4, pq_four_mul (2 ^ (k - 2)) (Nat.one_le_pow _ _ (by norm_num))]

private lemma pqDiv4_mul_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    pqDiv4 (m * n) = pqDiv4 m * pqDiv4 n := by
  -- Helper for odd * odd:
  have hodd_mul : ∀ x y : ℕ, Odd x → Odd y → Nat.Coprime x y → pqDiv4 (x * y) = pqDiv4 x * pqDiv4 y := by
    intro x y hx hy hxy
    have hxy_odd : Odd (x * y) := hx.mul hy
    obtain ⟨a, b, hab⟩ := exists_sq_add_sq_eq_neg_one (x * y) hxy_odd
    let crt := ZMod.chineseRemainder hxy
    let f1 : ZMod (x * y) →+* ZMod x := (RingHom.fst _ _).comp crt.toRingHom
    let f2 : ZMod (x * y) →+* ZMod y := (RingHom.snd _ _).comp crt.toRingHom
    have hab1 : f1 a ^ 2 + f1 b ^ 2 = -1 := by simpa [map_add, map_pow, map_neg, map_one] using congrArg f1 hab
    have hab2 : f2 a ^ 2 + f2 b ^ 2 = -1 := by simpa [map_add, map_pow, map_neg, map_one] using congrArg f2 hab
    rw [pqDiv4_odd_eq hxy_odd hab, card_goodP1_mul hx hy hxy,
      ← pqDiv4_odd_eq hx hab1, ← pqDiv4_odd_eq hy hab2]
  -- Split out powers of 2 from whichever of m, n is even (at most one can be even by Coprime)!
  have heven_case : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 2 ∣ x → Odd y → Nat.Coprime x y →
      pqDiv4 (x * y) = pqDiv4 x * pqDiv4 y := by
    intro x y hx hy h2x hy_odd hxy
    obtain ⟨u, rfl⟩ := h2x
    by_cases h2u : 2 ∣ u
    · obtain ⟨r, rfl⟩ := h2u
      have hr : 1 ≤ r := by omega
      have h1 : 2 * (2 * r) * y = 4 * (r * y) := by ring
      have h2' : 2 * (2 * r) = 4 * r := by ring
      unfold pqDiv4
      rw [h1, h2', pq_four_mul (r * y) (by nlinarith), pq_four_mul r hr]; simp
    · have hu_odd : Odd u := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
      have huy_cop : Nat.Coprime u y := hxy.coprime_dvd_left (dvd_mul_left u 2)
      have h1 : 2 * u * y = 2 * (u * y) := by ring
      have h2' : pqDiv4 (2 * u) = pqDiv4 u := by
        unfold pqDiv4; rw [pq_two_mul_odd u hu_odd]
      have h3 : pqDiv4 (2 * (u * y)) = pqDiv4 (u * y) := by
        unfold pqDiv4; rw [pq_two_mul_odd (u * y) (hu_odd.mul hy_odd)]
      rw [h1, h3, h2', hodd_mul u y hu_odd hy_odd huy_cop]
  by_cases h2m : 2 ∣ m
  · have hn_odd : Odd n := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2n
      have h2g : 2 ∣ Nat.gcd m n := Nat.dvd_gcd h2m h2n
      rw [hcop.gcd_eq_one] at h2g; omega
    exact heven_case m n hm hn h2m hn_odd hcop
  · have hm_odd : Odd m := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
    by_cases h2n : 2 ∣ n
    · rw [mul_comm, heven_case n m hn hm h2n hm_odd hcop.symm, mul_comm]
    · have hn_odd : Odd n := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
      exact hodd_mul m n hm_odd hn_odd hcop

private lemma A354766_mul_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    A354766 (m * n) = A354766 m * A354766 n := by
  rw [A354766_eq_sum_pqDiv4 (m * n) (by nlinarith), A354766_eq_sum_pqDiv4 m hm,
      A354766_eq_sum_pqDiv4 n hn, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_product] at hp
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1) (Nat.dvd_of_mem_divisors hp.2), by positivity⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    rw [Finset.mem_product] at hp₁ hp₂
    have ha1 := Nat.dvd_of_mem_divisors hp₁.1
    have hb1 := Nat.dvd_of_mem_divisors hp₁.2
    have ha2 := Nat.dvd_of_mem_divisors hp₂.1
    have hb2 := Nat.dvd_of_mem_divisors hp₂.2
    have hc12 : Nat.Coprime a₁ b₂ := hcop.coprime_dvd_left ha1 |>.coprime_dvd_right hb2
    have hc21 : Nat.Coprime a₂ b₁ := hcop.coprime_dvd_left ha2 |>.coprime_dvd_right hb1
    have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
      (hc12.dvd_of_dvd_mul_right ⟨b₁, by linarith⟩)
      (hc21.dvd_of_dvd_mul_right ⟨b₂, by linarith⟩)
    subst ha_eq
    have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hp₁.1) heq
    exact Prod.ext rfl hb_eq
  · intro d hd
    have hdm : d ∣ m * n := Nat.dvd_of_mem_divisors hd
    set a := Nat.gcd d m
    set b := Nat.gcd d n
    have ha_dvd : a ∣ m := Nat.gcd_dvd_right d m
    have hb_dvd : b ∣ n := Nat.gcd_dvd_right d n
    have hcop_ab : Nat.Coprime a b := (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right hb_dvd
    have hab_eq : a * b = d := by
      have hd1 : a * b ∣ d := hcop_ab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
      have hd2 : d ∣ a * b := by
        rw [← hcop.gcd_mul d]
        exact Nat.dvd_gcd dvd_rfl hdm
      exact Nat.dvd_antisymm hd1 hd2
    refine ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha_dvd, by omega⟩,
      Nat.mem_divisors.mpr ⟨hb_dvd, by omega⟩⟩, hab_eq⟩
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_product] at hp
    have ha := Nat.dvd_of_mem_divisors hp.1
    have hb := Nat.dvd_of_mem_divisors hp.2
    exact (pqDiv4_mul_coprime (Nat.pos_of_mem_divisors hp.1) (Nat.pos_of_mem_divisors hp.2)
      ((hcop.coprime_dvd_left ha).coprime_dvd_right hb)).symm

end OMA.P_oeis_a354766

theorem OMA.solution : type_of% @OMA.S_oeis_a354766.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨OMA.P_oeis_a354766.four_dvd_tq n hn, OMA.P_oeis_a354766.four_dvd_pq n hn⟩
  · refine ⟨?_, OMA.P_oeis_a354766.pqDiv4_one⟩
    rw [OMA.P_oeis_a354766.A354766_eq_sum_pqDiv4 1 le_rfl]
    simp [OMA.P_oeis_a354766.pqDiv4_one]
  · intro m n hm hn hcop
    exact ⟨OMA.P_oeis_a354766.A354766_mul_coprime hm hn hcop,
           OMA.P_oeis_a354766.pqDiv4_mul_coprime hm hn hcop⟩
  · refine ⟨OMA.P_oeis_a354766.pqDiv4_two, ?_⟩
    rw [OMA.P_oeis_a354766.A354766_eq_sum_pqDiv4 2 (by norm_num)]
    have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hdiv, Finset.sum_pair (by norm_num), OMA.P_oeis_a354766.pqDiv4_one, OMA.P_oeis_a354766.pqDiv4_two]
  · intro k hk
    refine ⟨OMA.P_oeis_a354766.pqDiv4_two_pow hk, ?_⟩
    rw [OMA.P_oeis_a354766.A354766_eq_sum_pqDiv4 (2 ^ k) (Nat.one_le_pow _ _ (by norm_num))]
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
    have hsum : ∑ i ∈ Finset.range (k + 1), OMA.S_oeis_a354766.pqDiv4 (2 ^ i) = 2 := by
      have hk2 : k + 1 = (k - 1) + 2 := by omega
      rw [hk2, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, pow_zero, pow_one, OMA.P_oeis_a354766.pqDiv4_one, OMA.P_oeis_a354766.pqDiv4_two]
      have hrest : ∑ x ∈ Finset.range (k - 1), OMA.S_oeis_a354766.pqDiv4 (2 ^ (x + 1 + 1)) = 0 :=
        Finset.sum_eq_zero fun x _ => OMA.P_oeis_a354766.pqDiv4_two_pow (by omega)
      rw [hrest]
    simpa using hsum
  · intro k hk
    have hp3_odd : Odd 3 := by decide
    obtain ⟨a, b, hab⟩ := OMA.P_oeis_a354766.exists_sq_add_sq_eq_neg_one (3 ^ k) (hp3_odd.pow)
    have hpq : ∀ j : ℕ, 1 ≤ j → OMA.S_oeis_a354766.pqDiv4 (3 ^ j) = 3 ^ j := by
      intro j hj
      obtain ⟨aj, bj, habj⟩ := OMA.P_oeis_a354766.exists_sq_add_sq_eq_neg_one (3 ^ j) (hp3_odd.pow)
      rw [OMA.P_oeis_a354766.pqDiv4_odd_eq hp3_odd.pow habj,
          OMA.P_oeis_a354766.card_goodP1_prime_pow Nat.prime_three hj aj bj]
      let f := ZMod.castHom (dvd_pow_self 3 (by omega : j ≠ 0)) (ZMod 3)
      have hfab : f aj ^ 2 + f bj ^ 2 = -1 := by
        simpa [map_add, map_pow, map_neg, map_one] using congrArg f habj
      rw [OMA.P_oeis_a354766.card_goodP1_prime Nat.prime_three hp3_odd hfab]
      simp only [↓reduceIte]
      rw [← pow_succ, Nat.sub_add_cancel hj]
    refine ⟨hpq k hk, ?_⟩
    rw [OMA.P_oeis_a354766.A354766_eq_sum_pqDiv4 (3 ^ k) (Nat.one_le_pow _ _ (by norm_num))]
    rw [Nat.divisors_prime_pow Nat.prime_three, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsum : ∑ i ∈ Finset.range (k + 1), OMA.S_oeis_a354766.pqDiv4 (3 ^ i) =
        ∑ i ∈ Finset.range (k + 1), 3 ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases i with
      | zero => simp [OMA.P_oeis_a354766.pqDiv4_one]
      | succ i' => exact hpq (i' + 1) (by omega)
    rw [hsum]
    have hgeom : ∀ t : ℕ, 2 * ∑ i ∈ Finset.range (t + 1), 3 ^ i = 3 ^ (t + 1) - 1 := by
      intro t
      induction t with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ (3 : ℕ) (m + 1)]; omega
    have hgk := hgeom k
    rw [pow_succ' (3 : ℕ) k] at hgk
    omega
  · intro p k hp hp5 hk
    have hp_odd : Odd p := by
      rw [Nat.odd_iff]; omega
    have hpq : ∀ j : ℕ, 1 ≤ j → OMA.S_oeis_a354766.pqDiv4 (p ^ j) = (p + 1) * p ^ (j - 1) := by
      intro j hj
      obtain ⟨aj, bj, habj⟩ := OMA.P_oeis_a354766.exists_sq_add_sq_eq_neg_one (p ^ j) (hp_odd.pow)
      rw [OMA.P_oeis_a354766.pqDiv4_odd_eq hp_odd.pow habj,
          OMA.P_oeis_a354766.card_goodP1_prime_pow hp hj aj bj]
      let f := ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
      have hfab : f aj ^ 2 + f bj ^ 2 = -1 := by
        simpa [map_add, map_pow, map_neg, map_one] using congrArg f habj
      rw [OMA.P_oeis_a354766.card_goodP1_prime hp hp_odd hfab]
      rw [if_neg (by omega), if_neg (by omega), mul_comm]
    refine ⟨hpq k hk, ?_⟩
    rw [OMA.P_oeis_a354766.A354766_eq_sum_pqDiv4 (p ^ k) (Nat.one_le_pow _ _ hp.pos)]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ', pow_zero, OMA.P_oeis_a354766.pqDiv4_one]
    have hsum : ∑ i ∈ Finset.range k, OMA.S_oeis_a354766.pqDiv4 (p ^ (i + 1)) =
        (p + 1) * ∑ i ∈ Finset.range k, p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa using hpq (i + 1) (by omega)
    rw [hsum]
    have hgeom : ∀ t : ℕ, (p - 1) * ∑ i ∈ Finset.range t, p ^ i = p ^ t - 1 := by
      intro t
      induction t with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
        have h2 : 1 ≤ p := hp.one_lt.le
        zify [h1, h2, Nat.one_le_pow (m + 1) p hp.pos]
        rw [pow_succ]; ring
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    have h2 : 1 ≤ p := hp.one_lt.le
    calc (p - 1) * ((p + 1) * ∑ i ∈ Finset.range k, p ^ i + 1)
        = (p + 1) * ((p - 1) * ∑ i ∈ Finset.range k, p ^ i) + (p - 1) := by ring
      _ = (p + 1) * (p ^ k - 1) + (p - 1) := by rw [hgeom k]
      _ = (p - 1) * p ^ k + 2 * (p ^ k - 1) := by zify [h1, h2]; ring
  · intro p k hp hp1 hk
    have hp_odd : Odd p := by rw [Nat.odd_iff]; omega
    have hpq : ∀ j : ℕ, 1 ≤ j → OMA.S_oeis_a354766.pqDiv4 (p ^ j) = (p - 1) * p ^ (j - 1) := by
      intro j hj
      obtain ⟨aj, bj, habj⟩ := OMA.P_oeis_a354766.exists_sq_add_sq_eq_neg_one (p ^ j) (hp_odd.pow)
      rw [OMA.P_oeis_a354766.pqDiv4_odd_eq hp_odd.pow habj,
          OMA.P_oeis_a354766.card_goodP1_prime_pow hp hj aj bj]
      let f := ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
      have hfab : f aj ^ 2 + f bj ^ 2 = -1 := by
        simpa [map_add, map_pow, map_neg, map_one] using congrArg f habj
      rw [OMA.P_oeis_a354766.card_goodP1_prime hp hp_odd hfab]
      rw [if_neg (by omega), if_pos hp1, mul_comm]
    refine ⟨hpq k hk, ?_⟩
    rw [OMA.P_oeis_a354766.A354766_eq_sum_pqDiv4 (p ^ k) (Nat.one_le_pow _ _ hp.pos)]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ', pow_zero, OMA.P_oeis_a354766.pqDiv4_one]
    have hsum : ∑ i ∈ Finset.range k, OMA.S_oeis_a354766.pqDiv4 (p ^ (i + 1)) =
        (p - 1) * ∑ i ∈ Finset.range k, p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa using hpq (i + 1) (by omega)
    rw [hsum]
    have hgeom : ∀ t : ℕ, (p - 1) * ∑ i ∈ Finset.range t, p ^ i = p ^ t - 1 := by
      intro t
      induction t with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
        have h2 : 1 ≤ p := hp.one_lt.le
        zify [h1, h2, Nat.one_le_pow (m + 1) p hp.pos]
        rw [pow_succ]; ring
    rw [hgeom k, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]


