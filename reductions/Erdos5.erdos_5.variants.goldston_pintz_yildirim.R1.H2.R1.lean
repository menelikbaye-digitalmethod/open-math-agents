import OMAReductions.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.goldston_pintz_yildirim.R1.H2.R1 of step Erdos5.erdos_5.variants.goldston_pintz_yildirim.R1.H2
-- Credit: @bluesky314

/-!
# Goldston–Pintz–Yıldırım prime-weighted moment (outside-tuple shifts a outside S)

We decompose `Erdos5.erdos_5.variants.goldston_pintz_yildirim.R1.H2` into two independent analytic number theory inputs:

* `H1`: Prime Number Theorem on `(N, 2N]` together with dyadic Bombieri–Vinogradov equidistribution
  up to any exponent `θ < 1/2` for shifts `a ≤ ⌊log N⌋₊`.
* `H2`: Asymptotic evaluation of the resulting Euler-totient-weighted 2D Selberg divisor-sieve
  moment averaged over `S ∈ (Icc 1 (h N)).powersetCard k`.
-/

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1_H2_R1

/-- Dyadic Prime Number Theorem and Bombieri–Vinogradov equidistribution for prime shifts
`a ≤ ⌊log N⌋₊` up to any modulus exponent `θ < 1/2`. -/
def H1 : Prop :=
  (Tendsto (fun N : ℕ => (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (N : ℝ))
    atTop (𝓝 1)) ∧
  ∀ θ : ℝ, θ < 1 / 2 → ∀ A : ℝ, 0 < A → ∃ B > (0 : ℝ), ∀ N : ℕ, 2 < N →
    ∃ E : ℕ → ℝ, (∀ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, 0 ≤ E q ∧
      ∀ c a : ℕ, a ≤ ⌊log (N : ℝ)⌋₊ → Nat.Coprime (c + a) q →
        |(∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % q = c % q),
            log ((n + a : ℕ) : ℝ)) -
          (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (q.totient : ℝ)| ≤ E q) ∧
      ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, E q ≤ B * (N : ℝ) / (log (N : ℝ)) ^ A

/-- Asymptotic evaluation of the Euler-totient-weighted 2D Selberg sieve moment for outside-tuple shifts a outside S. -/
def H2 : Prop :=
  ∀ (η r : ℝ), 0 < η → η ≤ 1 → 0 < r → r < 1 / 4 →
  ∀ k l : ℕ, 0 < k → 0 < l →
  let h (N : ℕ) : ℕ := ⌊η * log (N : ℝ)⌋₊
  let R (N : ℕ) : ℝ := (N : ℝ) ^ r
  let T (N : ℕ) := (Icc 1 (h N)).powersetCard k
  let M (N : ℕ) (S : Finset ℕ) (a : ℕ) : ℝ :=
    ∑ d₁ ∈ Icc 1 ⌊R N⌋₊, ∑ d₂ ∈ Icc 1 ⌊R N⌋₊,
      ((μ d₁ : ℝ) * (log (R N / d₁)) ^ (k + l) / (Nat.factorial (k + l) : ℝ)) *
      ((μ d₂ : ℝ) * (log (R N / d₂)) ^ (k + l) / (Nat.factorial (k + l) : ℝ)) *
      ((((range (Nat.lcm d₁ d₂)).filter (fun c =>
          Nat.Coprime (c + a) (Nat.lcm d₁ d₂) ∧
          Nat.lcm d₁ d₂ ∣ ∏ b ∈ S.erase a, (c + b))).card : ℝ) /
        ((Nat.lcm d₁ d₂).totient : ℝ))
  let C (N : ℕ) : ℝ := (N : ℝ) * (h N : ℝ) ^ k * (log (R N)) ^ (k + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 2 * l) : ℝ))
  Tendsto (fun N : ℕ => ((N : ℝ) * ∑ S ∈ T N, ∑ a ∈ Icc 1 (h N) \ S, M N S a) / (C N * log (N : ℝ))) atTop
    (𝓝 η)

lemma nat_coprime_prime_of_gt {p d : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p) :
    Nat.Coprime d p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd) hdp

lemma nat_lcm_le_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Nat.lcm a b ≤ a * b :=
  Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd_mul a b)

lemma squarefree_lcm {d₁ d₂ : ℕ} (h1 : Squarefree d₁) (h2 : Squarefree d₂) :
    Squarefree (Nat.lcm d₁ d₂) := by
  rw [Nat.squarefree_iff_prime_squarefree] at h1 h2 ⊢
  intro p hp hpp
  by_cases hpd1 : p ∣ d₁
  · by_cases hpd2 : p ∣ d₂
    · obtain ⟨m₁, hm₁⟩ := hpd1
      obtain ⟨m₂, hm₂⟩ := hpd2
      have hd1_mul : d₁ ∣ p * (m₁ * m₂) := ⟨m₂, by rw [hm₁]; ring⟩
      have hd2_mul : d₂ ∣ p * (m₁ * m₂) := ⟨m₁, by rw [hm₂]; ring⟩
      have hlcm_dvd : Nat.lcm d₁ d₂ ∣ p * (m₁ * m₂) := Nat.lcm_dvd hd1_mul hd2_mul
      have hpp_mul : p * p ∣ p * (m₁ * m₂) := dvd_trans hpp hlcm_dvd
      have hp_m12 : p ∣ m₁ * m₂ := Nat.dvd_of_mul_dvd_mul_left hp.pos hpp_mul
      rcases hp.dvd_mul.mp hp_m12 with hpm1 | hpm2
      · obtain ⟨u, hu⟩ := hpm1
        exact h1 p hp ⟨u, by rw [hm₁, hu]; ring⟩
      · obtain ⟨u, hu⟩ := hpm2
        exact h2 p hp ⟨u, by rw [hm₂, hu]; ring⟩
    · have hcop2 : Nat.Coprime (p * p) d₂ := by
        have hc : Nat.Coprime p d₂ := hp.coprime_iff_not_dvd.mpr hpd2
        exact hc.mul_left hc
      have hpp_prod : p * p ∣ d₂ * d₁ :=
        dvd_trans hpp (Nat.mul_comm d₁ d₂ ▸ Nat.lcm_dvd_mul d₁ d₂)
      exact h1 p hp (hcop2.dvd_of_dvd_mul_left hpp_prod)
  · have hcop1 : Nat.Coprime (p * p) d₁ := by
      have hc : Nat.Coprime p d₁ := hp.coprime_iff_not_dvd.mpr hpd1
      exact hc.mul_left hc
    have hpp_prod : p * p ∣ d₁ * d₂ := dvd_trans hpp (Nat.lcm_dvd_mul d₁ d₂)
    exact h2 p hp (hcop1.dvd_of_dvd_mul_left hpp_prod)

lemma mod_finset_prod_add (F : Finset ℕ) {m u v : ℕ} (huv : u ≡ v [MOD m]) :
    (∏ b ∈ F, (u + b)) ≡ (∏ b ∈ F, (v + b)) [MOD m] := by
  classical
  induction F using Finset.induction_on with
  | empty => rfl
  | @insert b₀ F' hb₀ ihF =>
    rw [Finset.prod_insert hb₀, Finset.prod_insert hb₀]
    exact (huv.add_right b₀).mul ihF

lemma divisors_mul_coprime_two_le {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hcop : Nat.Coprime p m) :
    2 * m.divisors.card ≤ (p * m).divisors.card := by
  classical
  have hp_ne1 : (1 : ℕ) ≠ p := hp.one_lt.ne
  have hpm_ne0 : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
  let B : Finset ℕ := {1, p}
  have hB_card : B.card = 2 := Finset.card_pair hp_ne1
  let S_prod : Finset (ℕ × ℕ) := B ×ˢ m.divisors
  have hnp_m : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hcop
  have hinj : Set.InjOn (fun bd : ℕ × ℕ => bd.1 * bd.2) (S_prod : Set (ℕ × ℕ)) := by
    rintro ⟨b₁, d₁⟩ h₁ ⟨b₂, d₂⟩ h₂ heq
    dsimp at heq
    have h₁' := Finset.mem_product.mp (show (b₁, d₁) ∈ B ×ˢ m.divisors from h₁)
    have h₂' := Finset.mem_product.mp (show (b₂, d₂) ∈ B ×ˢ m.divisors from h₂)
    have hd₁ : d₁ ∣ m := (Nat.mem_divisors.mp h₁'.2).1
    have hd₂ : d₂ ∣ m := (Nat.mem_divisors.mp h₂'.2).1
    have hb₁ : b₁ = 1 ∨ b₁ = p := by simpa [B] using h₁'.1
    have hb₂ : b₂ = 1 ∨ b₂ = p := by simpa [B] using h₂'.1
    have hnp₁ : ¬ p ∣ d₁ := fun hpd => hnp_m (dvd_trans hpd hd₁)
    have hnp₂ : ¬ p ∣ d₂ := fun hpd => hnp_m (dvd_trans hpd hd₂)
    have hb_eq : b₁ = b₂ := by
      rcases hb₁ with hb₁_1 | hb₁_p <;> rcases hb₂ with hb₂_1 | hb₂_p
      · rw [hb₁_1, hb₂_1]
      · exfalso; exact hnp₁ ⟨d₂, by rw [hb₁_1, hb₂_p] at heq; linarith⟩
      · exfalso; exact hnp₂ ⟨d₁, by rw [hb₁_p, hb₂_1] at heq; linarith⟩
      · rw [hb₁_p, hb₂_p]
    subst hb_eq
    have hb_pos : 0 < b₁ := by
      rcases hb₁ with hb₁_1 | hb₁_p
      · omega
      · rw [hb₁_p]; exact hp.pos
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hb_pos heq)
  have hmaps : ∀ bd ∈ S_prod, bd.1 * bd.2 ∈ (p * m).divisors := by
    rintro ⟨b, d⟩ hbd
    have hbd' := Finset.mem_product.mp hbd
    have hb : b = 1 ∨ b = p := by simpa [B] using hbd'.1
    have hd : d ∣ m := (Nat.mem_divisors.mp hbd'.2).1
    refine Nat.mem_divisors.mpr ⟨?_, hpm_ne0⟩
    rcases hb with hb_1 | hb_p
    · rw [hb_1, one_mul]; exact dvd_mul_of_dvd_right hd p
    · rw [hb_p]; exact mul_dvd_mul_left p hd
  have hle := Finset.card_le_card_of_injOn (fun bd : ℕ × ℕ => bd.1 * bd.2) hmaps hinj
  simpa [S_prod, Finset.card_product, hB_card] using hle

lemma squarefree_le_divisors_mul_totient :
    ∀ L : ℕ, 1 ≤ L → Squarefree L → L ≤ L.divisors.card * L.totient := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hL1 hsq
    by_cases hgt : 1 < L
    · let p := L.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ L := Nat.minFac_dvd L
      let m := L / p
      have hL_eq : p * m = L := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hL1 hp_dvd) hp.pos
      have hm_lt : m < L := Nat.div_lt_self (by omega) hp.one_lt
      have hm_sq : Squarefree m := hsq.squarefree_of_dvd ⟨p, by linarith⟩
      have hnp_m : ¬ p ∣ m := by
        intro hpm
        obtain ⟨u, hu⟩ := hpm
        have hpp : p * p ∣ L := ⟨u, by rw [← hL_eq, hu]; ring⟩
        exact hp.not_isUnit (hsq p hpp)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnp_m
      have ihm := ih m hm_lt hm1 hm_sq
      have hdiv2 := divisors_mul_coprime_two_le hp hm1 hcop
      rw [hL_eq] at hdiv2
      have htot : L.totient = (p - 1) * m.totient := by
        rw [← hL_eq, Nat.totient_mul hcop, Nat.totient_prime hp]
      have hp2 : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
      calc L = p * m := hL_eq.symm
        _ ≤ (2 * (p - 1)) * (m.divisors.card * m.totient) := Nat.mul_le_mul hp2 ihm
        _ = (2 * m.divisors.card) * ((p - 1) * m.totient) := by ring
        _ ≤ L.divisors.card * L.totient := by rw [← htot]; exact Nat.mul_le_mul_right _ hdiv2
    · have hL_one : L = 1 := by omega
      subst hL_one
      simp

lemma card_roots_squarefree_le (F : Finset ℕ) :
    ∀ L : ℕ, 1 ≤ L → Squarefree L →
      ((range L).filter (fun c => L ∣ ∏ b ∈ F, (c + b))).card ≤ (L.divisors.card) ^ F.card := by
  classical
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hL1 hsq
    by_cases hgt : 1 < L
    · let p := L.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ L := Nat.minFac_dvd L
      let m := L / p
      have hL_eq : p * m = L := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hL1 hp_dvd) hp.pos
      have hm_lt : m < L := Nat.div_lt_self (by omega) hp.one_lt
      have hm_sq : Squarefree m := hsq.squarefree_of_dvd ⟨p, by linarith⟩
      have hnp_m : ¬ p ∣ m := by
        intro hpm
        obtain ⟨u, hu⟩ := hpm
        exact hp.not_isUnit (hsq p ⟨u, by rw [← hL_eq, hu]; ring⟩)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnp_m
      have ihm := ih m hm_lt hm1 hm_sq
      have hdiv2 := divisors_mul_coprime_two_le hp hm1 hcop
      rw [hL_eq] at hdiv2
      let A := (range L).filter (fun c => L ∣ ∏ b ∈ F, (c + b))
      let B := (range m).filter (fun c => m ∣ ∏ b ∈ F, (c + b))
      have hex : ∀ c ∈ A, ∃ b ∈ F, p ∣ c + b := by
        intro c hc
        have hL_prod : L ∣ ∏ b ∈ F, (c + b) := (mem_filter.mp hc).2
        have hp_prod : p ∣ ∏ b ∈ F, (c + b) := dvd_trans hp_dvd hL_prod
        exact (Prime.dvd_finsetProd_iff hp.prime _).mp hp_prod
      let pick : ℕ → ℕ := fun c => if hc : c ∈ A then Classical.choose (hex c hc) else 0
      have hpick_mem : ∀ c (hc : c ∈ A), pick c ∈ F := by
        intro c hc; dsimp [pick]; rw [dif_pos hc]; exact (Classical.choose_spec (hex c hc)).1
      have hpick_dvd : ∀ c (hc : c ∈ A), p ∣ c + pick c := by
        intro c hc; dsimp [pick]; rw [dif_pos hc]; exact (Classical.choose_spec (hex c hc)).2
      let FB : Finset (ℕ × ℕ) := F ×ˢ B
      have hmaps : ∀ c ∈ A, (pick c, c % m) ∈ FB := by
        intro c hc
        have hcB : c % m ∈ B := by
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt c hm1), ?_⟩
          have hm_dvd_L : m ∣ L := ⟨p, by linarith⟩
          have hm_c : m ∣ ∏ b ∈ F, (c + b) := dvd_trans hm_dvd_L (mem_filter.mp hc).2
          have hcongr := mod_finset_prod_add F (Nat.mod_modEq c m)
          exact (Nat.ModEq.dvd_iff hcongr.symm dvd_rfl).mp hm_c
        exact Finset.mem_product.mpr ⟨hpick_mem c hc, hcB⟩
      have hinj : Set.InjOn (fun c => (pick c, c % m)) (A : Set ℕ) := by
        intro c₁ hc₁ c₂ hc₂ heq
        have hc₁' : c₁ ∈ A := hc₁
        have hc₂' : c₂ ∈ A := hc₂
        have hpeq : pick c₁ = pick c₂ := congrArg Prod.fst heq
        have hmeq : c₁ % m = c₂ % m := congrArg Prod.snd heq
        have hp₁ : p ∣ c₁ + pick c₁ := hpick_dvd c₁ hc₁'
        have hp₂ : p ∣ c₂ + pick c₁ := hpeq ▸ hpick_dvd c₂ hc₂'
        have hmod_p : c₁ ≡ c₂ [MOD p] := by
          have h1 : c₁ + pick c₁ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hp₁
          have h2 : c₂ + pick c₁ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hp₂
          exact Nat.ModEq.add_right_cancel' (pick c₁) (h1.trans h2.symm)
        have hmod_m : c₁ ≡ c₂ [MOD m] := hmeq
        have hmod_L : c₁ ≡ c₂ [MOD L] := by
          rw [← hL_eq, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
          exact ⟨hmod_p, hmod_m⟩
        have hc₁_lt : c₁ < L := mem_range.mp (mem_filter.mp hc₁').1
        have hc₂_lt : c₂ < L := mem_range.mp (mem_filter.mp hc₂').1
        rw [Nat.ModEq, Nat.mod_eq_of_lt hc₁_lt, Nat.mod_eq_of_lt hc₂_lt] at hmod_L
        exact hmod_L
      have hcard_le := Finset.card_le_card_of_injOn (fun c => (pick c, c % m)) hmaps hinj
      have hFB_card : FB.card = F.card * B.card := Finset.card_product F B
      rw [hFB_card] at hcard_le
      have hk_two : F.card ≤ 2 ^ F.card := Nat.lt_two_pow_self.le
      calc A.card ≤ F.card * B.card := hcard_le
        _ ≤ (2 ^ F.card) * (m.divisors.card ^ F.card) := Nat.mul_le_mul hk_two ihm
        _ = (2 * m.divisors.card) ^ F.card := (Nat.mul_pow 2 m.divisors.card F.card).symm
        _ ≤ (L.divisors.card) ^ F.card := Nat.pow_le_pow_left hdiv2 F.card
    · have hL_one : L = 1 := by omega
      subst hL_one
      calc ((range 1).filter (fun c => 1 ∣ ∏ b ∈ F, (c + b))).card
          ≤ (range 1).card := card_filter_le _ _
        _ = 1 := by simp
        _ ≤ ((1 : ℕ).divisors.card) ^ F.card := by simp

lemma divisors_mul_card_le {d u : ℕ} (hd : 0 < d) (hu : 0 < u) :
    (d * u).divisors.card ≤ d.divisors.card * u.divisors.card := by
  classical
  let DU : Finset (ℕ × ℕ) := d.divisors ×ˢ u.divisors
  have hmaps : ∀ e ∈ (d * u).divisors, (Nat.gcd e d, e / Nat.gcd e d) ∈ DU := by
    intro e he
    have he_dvd : e ∣ d * u := (Nat.mem_divisors.mp he).1
    let g := Nat.gcd e d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right e hd
    have hg_d : g ∣ d := Nat.gcd_dvd_right e d
    have hg_e : g ∣ e := Nat.gcd_dvd_left e d
    have hcop : Nat.Coprime (e / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul_dvd : g * (e / g) ∣ g * ((d / g) * u) := by
      rw [Nat.mul_div_cancel' hg_e, ← mul_assoc, Nat.mul_div_cancel' hg_d]
      exact he_dvd
    have he_du : e / g ∣ (d / g) * u := Nat.dvd_of_mul_dvd_mul_left hg_pos hmul_dvd
    have he_u : e / g ∣ u := hcop.dvd_of_dvd_mul_left he_du
    have h1 : g ∈ d.divisors := Nat.mem_divisors.mpr ⟨hg_d, hd.ne'⟩
    have h2 : e / g ∈ u.divisors := Nat.mem_divisors.mpr ⟨he_u, hu.ne'⟩
    exact Finset.mem_product.mpr ⟨h1, h2⟩
  have hinj : Set.InjOn (fun e => (Nat.gcd e d, e / Nat.gcd e d)) ((d * u).divisors : Set ℕ) := by
    intro e₁ _ e₂ _ heq
    have h1 : Nat.gcd e₁ d = Nat.gcd e₂ d := congrArg Prod.fst heq
    have h2 : e₁ / Nat.gcd e₁ d = e₂ / Nat.gcd e₂ d := congrArg Prod.snd heq
    have hm1 : Nat.gcd e₁ d * (e₁ / Nat.gcd e₁ d) = e₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left e₁ d)
    have hm2 : Nat.gcd e₂ d * (e₂ / Nat.gcd e₂ d) = e₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left e₂ d)
    calc e₁ = Nat.gcd e₁ d * (e₁ / Nat.gcd e₁ d) := hm1.symm
      _ = Nat.gcd e₂ d * (e₂ / Nat.gcd e₂ d) := congr_arg₂ (· * ·) h1 h2
      _ = e₂ := hm2
  have hle := Finset.card_le_card_of_injOn (fun e => (Nat.gcd e d, e / Nat.gcd e d)) hmaps hinj
  simpa [DU, Finset.card_product] using hle

lemma sum_divisors_pow_div_le (m Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((q.divisors.card : ℝ) ^ m) / (q : ℝ) ≤ (1 + log (Q : ℝ)) ^ (2 ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero, pow_one]
    calc ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q : ℝ) = (harmonic Q : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ 1 + log (Q : ℝ) := harmonic_le_one_add_log Q
  | succ m ih =>
    classical
    let SigmaQ := (Icc 1 Q).sigma Nat.divisors
    have h1 : ∑ q ∈ Icc 1 Q, ((q.divisors.card : ℝ) ^ (m + 1)) / (q : ℝ) =
        ∑ x ∈ SigmaQ, ((x.1.divisors.card : ℝ) ^ m) / (x.1 : ℝ) := by
      dsimp [SigmaQ]
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun q _ => ?_
      dsimp only []
      rw [sum_const, nsmul_eq_mul, pow_succ']
      ring
    rw [h1]
    let f : (q : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    let g : ℕ × ℕ → ℝ := fun y =>
      ((y.1.divisors.card : ℝ) ^ m / (y.1 : ℝ)) * ((y.2.divisors.card : ℝ) ^ m / (y.2 : ℝ))
    have hmaps : ∀ x ∈ SigmaQ, f x ∈ Icc 1 Q ×ˢ Icc 1 Q := by
      rintro ⟨q, d⟩ hx
      have hq : q ∈ Icc 1 Q := (mem_sigma.mp hx).1
      have hd : d ∈ q.divisors := (mem_sigma.mp hx).2
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hqQ : q ≤ Q := (mem_Icc.mp hq).2
      have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq1
      have hu_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd) hd_pos
      have hd_le : d ≤ Q := (Nat.le_of_dvd hq1 hd_dvd).trans hqQ
      have hu_le : q / d ≤ Q := (Nat.div_le_self q d).trans hqQ
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd_le⟩, mem_Icc.mpr ⟨hu_pos, hu_le⟩⟩
    have hinj : Set.InjOn f (SigmaQ : Set _) := by
      rintro ⟨q₁, d₁⟩ hx₁ ⟨q₂, d₂⟩ hx₂ heq
      have hd₁ : d₁ ∣ q₁ := (Nat.mem_divisors.mp (mem_sigma.mp hx₁).2).1
      have hd₂ : d₂ ∣ q₂ := (Nat.mem_divisors.mp (mem_sigma.mp hx₂).2).1
      have hfst : d₁ = d₂ := congrArg Prod.fst heq
      have hsnd : q₁ / d₁ = q₂ / d₂ := congrArg Prod.snd heq
      have hq_eq : q₁ = q₂ := by
        calc q₁ = d₁ * (q₁ / d₁) := (Nat.mul_div_cancel' hd₁).symm
          _ = d₂ * (q₂ / d₂) := congr_arg₂ (· * ·) hfst hsnd
          _ = q₂ := Nat.mul_div_cancel' hd₂
      subst hq_eq; subst hfst; rfl
    have hval : ∀ x ∈ SigmaQ, ((x.1.divisors.card : ℝ) ^ m) / (x.1 : ℝ) ≤ g (f x) := by
      rintro ⟨q, d⟩ hx
      have hq1 : 1 ≤ q := (mem_Icc.mp (mem_sigma.mp hx).1).1
      have hd_dvd : d ∣ q := (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq1
      have hu_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd) hd_pos
      have hq_eq : d * (q / d) = q := Nat.mul_div_cancel' hd_dvd
      have hcard : q.divisors.card ≤ d.divisors.card * (q / d).divisors.card := by
        simpa [hq_eq] using divisors_mul_card_le hd_pos hu_pos
      have hpow : ((q.divisors.card : ℝ) ^ m) ≤
          ((d.divisors.card : ℝ) ^ m) * (((q / d).divisors.card : ℝ) ^ m) := by
        rw [← mul_pow]
        exact_mod_cast Nat.pow_le_pow_left hcard m
      have hqR : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast hq_eq.symm
      dsimp [f, g]
      rw [div_mul_div_comm, ← hqR]
      exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg q)
    have hsum_le : ∑ x ∈ SigmaQ, ((x.1.divisors.card : ℝ) ^ m) / (x.1 : ℝ) ≤
        ∑ y ∈ Icc 1 Q ×ˢ Icc 1 Q, g y := by
      calc ∑ x ∈ SigmaQ, ((x.1.divisors.card : ℝ) ^ m) / (x.1 : ℝ)
          ≤ ∑ x ∈ SigmaQ, g (f x) := sum_le_sum hval
        _ = ∑ y ∈ SigmaQ.image f, g y := (Finset.sum_image (f := g) hinj).symm
        _ ≤ ∑ y ∈ Icc 1 Q ×ˢ Icc 1 Q, g y := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro y hy
              obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
              exact hmaps x hx
            · intro y _ _; dsimp [g]; positivity
    have hprod_eq : ∑ y ∈ Icc 1 Q ×ˢ Icc 1 Q, g y =
        (∑ d ∈ Icc 1 Q, ((d.divisors.card : ℝ) ^ m) / (d : ℝ)) ^ 2 := by
      dsimp [g]
      rw [sq, sum_mul_sum, ← sum_product']
    have hnn : 0 ≤ ∑ d ∈ Icc 1 Q, ((d.divisors.card : ℝ) ^ m) / (d : ℝ) :=
      sum_nonneg fun d _ => by positivity
    calc ∑ x ∈ SigmaQ, ((x.1.divisors.card : ℝ) ^ m) / (x.1 : ℝ)
        ≤ (∑ d ∈ Icc 1 Q, ((d.divisors.card : ℝ) ^ m) / (d : ℝ)) ^ 2 := hprod_eq ▸ hsum_le
      _ ≤ ((1 + log (Q : ℝ)) ^ (2 ^ m)) ^ 2 := pow_le_pow_left₀ hnn ih 2
      _ = (1 + log (Q : ℝ)) ^ (2 ^ (m + 1)) := by rw [← pow_mul, pow_succ]

lemma level_split_bound {K δ E M W : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hW : 0 < W) (hδE : δ ≤ E) (hδM : δ ≤ M) :
    K * δ ≤ W * E + (K ^ 2 / W) * M := by
  have h2 : 0 ≤ (K ^ 2 / W) * M := by positivity
  have h1 : 0 ≤ W * E := by positivity
  by_cases hKW : K ≤ W
  · have : K * δ ≤ W * E := by
      calc K * δ ≤ K * E := mul_le_mul_of_nonneg_left hδE hK
        _ ≤ W * E := mul_le_mul_of_nonneg_right hKW hE
    linarith
  · have hKW' : W < K := lt_of_not_ge hKW
    have hK_le : K ≤ K ^ 2 / W := by
      rw [le_div_iff₀ hW]
      nlinarith
    have : K * δ ≤ (K ^ 2 / W) * M := by
      calc K * δ ≤ K * M := mul_le_mul_of_nonneg_left hδM hK
        _ ≤ (K ^ 2 / W) * M := mul_le_mul_of_nonneg_right hK_le hM
    linarith

lemma card_Ioc_mod_le (N q c : ℕ) (hq : 1 ≤ q) :
    ((Ioc N (2 * N)).filter (fun n => n % q = c % q)).card ≤ N / q + 1 := by
  classical
  let A := (Ioc N (2 * N)).filter (fun n => n % q = c % q)
  have hmaps : ∀ n ∈ A, (n - (N + 1)) / q ∈ range (N / q + 1) := by
    intro n hn
    have hn_Ioc := mem_Ioc.mp (mem_filter.mp hn).1
    have hle : n - (N + 1) ≤ N := by omega
    have hdiv : (n - (N + 1)) / q ≤ N / q := Nat.div_le_div_right hle
    exact mem_range.mpr (Nat.lt_succ_of_le hdiv)
  have hstep : ∀ n₁ ∈ A, ∀ n₂ ∈ A, n₁ ≤ n₂ →
      (n₁ - (N + 1)) / q = (n₂ - (N + 1)) / q → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ hle heq
    have h1 := mem_Ioc.mp (mem_filter.mp hn₁).1
    have h2 := mem_Ioc.mp (mem_filter.mp hn₂).1
    have hm1 := (mem_filter.mp hn₁).2
    have hm2 := (mem_filter.mp hn₂).2
    have hmeq : n₁ ≡ n₂ [MOD q] := hm1.trans hm2.symm
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmeq
    by_cases ht0 : t = 0
    · subst ht0; omega
    · exfalso
      have hge : q ≤ n₂ - n₁ := by
        calc q = q * 1 := (mul_one q).symm
          _ ≤ q * t := Nat.mul_le_mul_left q (Nat.pos_of_ne_zero ht0)
          _ = n₂ - n₁ := ht.symm
      have hsub : (n₁ - (N + 1)) + q ≤ n₂ - (N + 1) := by omega
      have hdiv_lt : (n₁ - (N + 1)) / q + 1 ≤ (n₂ - (N + 1)) / q := by
        rw [← Nat.add_div_right (n₁ - (N + 1)) hq]
        exact Nat.div_le_div_right hsub
      omega
  have hinj : Set.InjOn (fun n => (n - (N + 1)) / q) (A : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    rcases le_total n₁ n₂ with hle | hle
    · exact hstep n₁ hn₁ n₂ hn₂ hle heq
    · exact (hstep n₂ hn₂ n₁ hn₁ hle heq.symm).symm
  simpa using Finset.card_le_card_of_injOn (fun n => (n - (N + 1)) / q) hmaps hinj

lemma trivial_dyadic_prime_discrepancy {N q c a : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (ha : a ≤ N) :
    |(∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % q = c % q),
        log ((n + a : ℕ) : ℝ)) -
      (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (q.totient : ℝ)| ≤
      6 * (N : ℝ) * log (3 * (N : ℝ)) / (q.totient : ℝ) := by
  have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlog3N_nn : 0 ≤ log (3 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
  have htot_le_q : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  let S_p := ∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % q = c % q),
      log ((n + a : ℕ) : ℝ)
  have hsum_nn : 0 ≤ S_p := sum_nonneg fun n _ => Real.log_natCast_nonneg (n + a)
  have hsum_le : S_p ≤ 2 * (N : ℝ) * log (3 * (N : ℝ)) / (q.totient : ℝ) := by
    have hsub : (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % q = c % q) ⊆
        (Ioc N (2 * N)).filter (fun n => n % q = c % q) :=
      fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.2⟩
    have hcard : (((Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % q = c % q)).card : ℝ) ≤
        ((N / q + 1 : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_Ioc_mod_le N q c hq1)
    have hdiv_le : ((N / q + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (q : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have h1 : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        exact_mod_cast Nat.div_mul_le_self N q
      have h2 : (1 : ℝ) ≤ (N : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr (by exact_mod_cast hqN)
      have hsum12 : ((N / q : ℕ) : ℝ) + 1 ≤ (N : ℝ) / (q : ℝ) + (N : ℝ) / (q : ℝ) := add_le_add h1 h2
      have htwo : (N : ℝ) / (q : ℝ) + (N : ℝ) / (q : ℝ) = 2 * (N : ℝ) / (q : ℝ) := by ring
      linarith
    calc S_p ≤ ∑ _n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % q = c % q),
            log (3 * (N : ℝ)) := by
          refine sum_le_sum fun n hn => ?_
          have hn_Ioc := mem_Ioc.mp (mem_filter.mp hn).1
          apply Real.log_le_log (by exact_mod_cast (show 0 < n + a by omega))
          exact_mod_cast (show n + a ≤ 3 * N by omega)
      _ = (((Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % q = c % q)).card : ℝ) *
            log (3 * (N : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (N : ℝ) / (q : ℝ)) * log (3 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (hcard.trans hdiv_le) hlog3N_nn
      _ = 2 * (N : ℝ) * log (3 * (N : ℝ)) / (q : ℝ) := by ring
      _ ≤ 2 * (N : ℝ) * log (3 * (N : ℝ)) / (q.totient : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) htot_pos htot_le_q
  let T_th := (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (q.totient : ℝ)
  have htheta_nn : 0 ≤ T_th := by
    apply div_nonneg _ htot_pos.le
    exact sub_nonneg.mpr (Chebyshev.theta_mono (by linarith))
  have htheta_le : T_th ≤ 4 * (N : ℝ) * log (3 * (N : ℝ)) / (q.totient : ℝ) := by
    apply div_le_div_of_nonneg_right _ htot_pos.le
    have hth2 : Chebyshev.theta (2 * (N : ℝ)) ≤ 2 * (N : ℝ) * log (3 * (N : ℝ)) := by
      have hfl2N : ⌊2 * (N : ℝ)⌋₊ = 2 * N := by
        rw [show (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      rw [Chebyshev.theta, hfl2N]
      calc ∑ p ∈ (Ioc 0 (2 * N)).filter Nat.Prime, log (p : ℝ)
          ≤ ∑ _p ∈ Ioc 0 (2 * N), log (3 * (N : ℝ)) := by
            calc ∑ p ∈ (Ioc 0 (2 * N)).filter Nat.Prime, log (p : ℝ)
                ≤ ∑ _p ∈ (Ioc 0 (2 * N)).filter Nat.Prime, log (3 * (N : ℝ)) := by
                  refine sum_le_sum fun p hp => ?_
                  have hp_Ioc := mem_Ioc.mp (mem_filter.mp hp).1
                  apply Real.log_le_log (by exact_mod_cast hp_Ioc.1)
                  exact_mod_cast (show p ≤ 3 * N by omega)
              _ ≤ ∑ _p ∈ Ioc 0 (2 * N), log (3 * (N : ℝ)) :=
                  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hlog3N_nn)
        _ = 2 * (N : ℝ) * log (3 * (N : ℝ)) := by
            rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
            push_cast; ring
    have hthN_nn : 0 ≤ Chebyshev.theta (N : ℝ) := Chebyshev.theta_nonneg (N : ℝ)
    have h2Nlog_nn : 0 ≤ 2 * (N : ℝ) * log (3 * (N : ℝ)) := by positivity
    linarith
  change |S_p - T_th| ≤ 6 * (N : ℝ) * log (3 * (N : ℝ)) / (q.totient : ℝ)
  have h6eq : 2 * (N : ℝ) * log (3 * (N : ℝ)) / (q.totient : ℝ) +
      4 * (N : ℝ) * log (3 * (N : ℝ)) / (q.totient : ℝ) =
      6 * (N : ℝ) * log (3 * (N : ℝ)) / (q.totient : ℝ) := by ring
  have h2_nn : 0 ≤ 2 * (N : ℝ) * log (3 * (N : ℝ)) / (q.totient : ℝ) := by positivity
  have h4_nn : 0 ≤ 4 * (N : ℝ) * log (3 * (N : ℝ)) / (q.totient : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma prime_shift_sieve_identity {N a : ℕ} {R_val : ℝ} {S : Finset ℕ} {m_exp : ℕ}
    (hRN : ⌊R_val⌋₊ ^ 2 ≤ N) (hR1 : 1 ≤ R_val) :
    (∑ n ∈ Ioc N (2 * N),
      (if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) *
        (((∑ d ∈ (Icc 1 ⌊R_val⌋₊).filter (fun d => d ∣ ∏ b ∈ S, (n + b)),
            (μ d : ℝ) * (log (R_val / d)) ^ m_exp) / (Nat.factorial m_exp : ℝ)) ^ 2)) =
    ∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∑ d₂ ∈ Icc 1 ⌊R_val⌋₊,
      ((μ d₁ : ℝ) * (log (R_val / d₁)) ^ m_exp / (Nat.factorial m_exp : ℝ)) *
      ((μ d₂ : ℝ) * (log (R_val / d₂)) ^ m_exp / (Nat.factorial m_exp : ℝ)) *
      (∑ c ∈ (range (Nat.lcm d₁ d₂)).filter (fun c =>
          Nat.Coprime (c + a) (Nat.lcm d₁ d₂) ∧ Nat.lcm d₁ d₂ ∣ ∏ b ∈ S.erase a, (c + b)),
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % (Nat.lcm d₁ d₂) = c % (Nat.lcm d₁ d₂)),
          log ((n + a : ℕ) : ℝ)) := by
  classical
  let α (d : ℕ) : ℝ := (μ d : ℝ) * (log (R_val / d)) ^ m_exp / (Nat.factorial m_exp : ℝ)
  have hM1 : 1 ≤ ⌊R_val⌋₊ := Nat.le_floor (by exact_mod_cast hR1)
  have hstep1 : ∀ n ∈ Ioc N (2 * N),
      (if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) *
        (((∑ d ∈ (Icc 1 ⌊R_val⌋₊).filter (fun d => d ∣ ∏ b ∈ S, (n + b)),
            (μ d : ℝ) * (log (R_val / d)) ^ m_exp) / (Nat.factorial m_exp : ℝ)) ^ 2) =
      ∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∑ d₂ ∈ Icc 1 ⌊R_val⌋₊,
        α d₁ * α d₂ *
          (if (n + a).Prime ∧ Nat.lcm d₁ d₂ ∣ ∏ b ∈ S.erase a, (n + b)
           then log ((n + a : ℕ) : ℝ) else 0) := by
    intro n hn
    have hn_gt : N < n := (mem_Ioc.mp hn).1
    by_cases hp : (n + a).Prime
    · have hdvd_iff : ∀ d ∈ Icc 1 ⌊R_val⌋₊, (d ∣ ∏ b ∈ S, (n + b)) ↔ (d ∣ ∏ b ∈ S.erase a, (n + b)) := by
        intro d hd
        by_cases haS : a ∈ S
        · rw [← Finset.mul_prod_erase S (fun b => n + b) haS]
          have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
          have hM_le_N : ⌊R_val⌋₊ ≤ N :=
            (Nat.le_mul_of_pos_right _ hM1).trans ((sq ⌊R_val⌋₊).symm ▸ hRN)
          have hdp : d < n + a := by have := (mem_Icc.mp hd).2; omega
          have hcop : Nat.Coprime d (n + a) := nat_coprime_prime_of_gt hp hd1 hdp
          exact ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h (n + a)⟩
        · rw [Finset.erase_eq_of_notMem haS]
      have hfilt : (Icc 1 ⌊R_val⌋₊).filter (fun d => d ∣ ∏ b ∈ S, (n + b)) =
          (Icc 1 ⌊R_val⌋₊).filter (fun d => d ∣ ∏ b ∈ S.erase a, (n + b)) :=
        filter_congr fun d hd => hdvd_iff d hd
      rw [if_pos hp, hfilt, sum_div]
      change log ((n + a : ℕ) : ℝ) * (∑ d ∈ (Icc 1 ⌊R_val⌋₊).filter (fun d => d ∣ ∏ b ∈ S.erase a, (n + b)), α d) ^ 2 = _
      rw [sq, sum_filter, mul_sum]
      simp_rw [sum_mul, mul_sum]
      refine sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => ?_
      simp only [Nat.lcm_dvd_iff]
      by_cases hd1 : d₁ ∣ ∏ b ∈ S.erase a, (n + b) <;> by_cases hd2 : d₂ ∣ ∏ b ∈ S.erase a, (n + b)
      · simp only [hd1, hd2, hp, and_self, ↓reduceIte]; ring
      · simp [hd1, hd2]
      · simp [hd1, hd2]
      · simp [hd1, hd2]
    · simp [hp]
  rw [sum_congr rfl hstep1, sum_comm]
  refine sum_congr rfl fun d₁ hd₁ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d₂ hd₂ => ?_
  rw [← mul_sum]
  congr 1
  let L := Nat.lcm d₁ d₂
  have hd₁1 : 1 ≤ d₁ := (mem_Icc.mp hd₁).1
  have hd₂1 : 1 ≤ d₂ := (mem_Icc.mp hd₂).1
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hL_le_N : L ≤ N := by
    have h1 : L ≤ d₁ * d₂ := nat_lcm_le_mul hd₁1 hd₂1
    have h2 : d₁ * d₂ ≤ ⌊R_val⌋₊ ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (mem_Icc.mp hd₁).2 (mem_Icc.mp hd₂).2
    exact h1.trans (h2.trans hRN)
  rw [← sum_filter]
  let Adm := (range L).filter (fun c => Nat.Coprime (c + a) L ∧ L ∣ ∏ b ∈ S.erase a, (c + b))
  have hmaps : ∀ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ L ∣ ∏ b ∈ S.erase a, (n + b)),
      n % L ∈ Adm := by
    intro n hn
    have hn_Ioc := (mem_filter.mp hn).1
    have hp := (mem_filter.mp hn).2.1
    have hLdvd := (mem_filter.mp hn).2.2
    have hn_gt : N < n := (mem_Ioc.mp hn_Ioc).1
    have hLp : L < n + a := by omega
    have hcop_na : Nat.Coprime (n + a) L := (nat_coprime_prime_of_gt hp hL1 hLp).symm
    have hcop_ca : Nat.Coprime (n % L + a) L := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      rw [← hcop_na.gcd_eq_one]
      refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hdiv_eq : (n % L + a) + L * (n / L) = n + a := by
        have := Nat.mod_add_div n L; omega
      rw [← hdiv_eq]
      exact dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    have hprod_meq := mod_finset_prod_add (S.erase a) (Nat.mod_modEq n L)
    have hLdvd_c : L ∣ ∏ b ∈ S.erase a, (n % L + b) :=
      (Nat.ModEq.dvd_iff hprod_meq.symm dvd_rfl).mp hLdvd
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hL1), hcop_ca, hLdvd_c⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun c hc => ?_
  have hc_lt : c < L := mem_range.mp (mem_filter.mp hc).1
  have hc_dvd : L ∣ ∏ b ∈ S.erase a, (c + b) := (mem_filter.mp hc).2.2
  have hc_mod : c % L = c := Nat.mod_eq_of_lt hc_lt
  congr 1
  ext n
  simp only [mem_filter]
  change ((n ∈ Ioc N (2 * N) ∧ (n + a).Prime ∧ L ∣ ∏ b ∈ S.erase a, (n + b)) ∧ n % L = c) ↔
    n ∈ Ioc N (2 * N) ∧ (n + a).Prime ∧ n % L = c % L
  rw [hc_mod]
  constructor
  · rintro ⟨⟨hn1, hp, _⟩, hmod⟩
    exact ⟨hn1, hp, hmod⟩
  · rintro ⟨hn1, hp, hmod⟩
    have hmeq : n ≡ c [MOD L] := by rw [Nat.ModEq, hc_mod]; exact hmod
    have hprod_meq := mod_finset_prod_add (S.erase a) hmeq
    have hLdvd_n : L ∣ ∏ b ∈ S.erase a, (n + b) :=
      (Nat.ModEq.dvd_iff hprod_meq dvd_rfl).mpr hc_dvd
    exact ⟨⟨hn1, hp, hLdvd_n⟩, hmod⟩

lemma pair_discrepancy_bound {N Q k l a : ℕ} {R_val : ℝ} {S : Finset ℕ} {E : ℕ → ℝ}
    (hN2 : 2 ≤ N) (hQ_le_N : Q ≤ N) (hR1 : 1 ≤ R_val) (hR_le_N : R_val ≤ (N : ℝ))
    (hRN_sq_Q : ⌊R_val⌋₊ ^ 2 ≤ Q)
    (ha_le_log : a ≤ ⌊log (N : ℝ)⌋₊) (ha_le_N : a ≤ N) (hF_card : (S.erase a).card ≤ k)
    (hE_prop : ∀ q ∈ Icc 1 Q, 0 ≤ E q ∧ ∀ c a' : ℕ, a' ≤ ⌊log (N : ℝ)⌋₊ → Nat.Coprime (c + a') q →
      |(∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a').Prime ∧ n % q = c % q),
          log ((n + a' : ℕ) : ℝ)) -
        (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (q.totient : ℝ)| ≤ E q) :
    |(∑ n ∈ Ioc N (2 * N),
        (if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) *
          (((∑ d ∈ (Icc 1 ⌊R_val⌋₊).filter (fun d => d ∣ ∏ b ∈ S, (n + b)),
              (μ d : ℝ) * (log (R_val / d)) ^ (k + l)) / (Nat.factorial (k + l) : ℝ)) ^ 2)) -
      (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) *
        (∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∑ d₂ ∈ Icc 1 ⌊R_val⌋₊,
          ((μ d₁ : ℝ) * (log (R_val / d₁)) ^ (k + l) / (Nat.factorial (k + l) : ℝ)) *
          ((μ d₂ : ℝ) * (log (R_val / d₂)) ^ (k + l) / (Nat.factorial (k + l) : ℝ)) *
          ((((range (Nat.lcm d₁ d₂)).filter (fun c =>
              Nat.Coprime (c + a) (Nat.lcm d₁ d₂) ∧
              Nat.lcm d₁ d₂ ∣ ∏ b ∈ S.erase a, (c + b))).card : ℝ) /
            ((Nat.lcm d₁ d₂).totient : ℝ)))| ≤
      (log (N : ℝ)) ^ (2 * k + 2 * l) *
        ∑ L ∈ Icc 1 Q,
          if Squarefree L then
            ((L.divisors.card : ℝ) ^ (k + 2)) *
              min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ))
          else 0 := by
  classical
  have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlogN_nn : 0 ≤ log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlog3N_nn : 0 ≤ log (3 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hR_pos : 0 < R_val := by linarith
  have hRN_sq_N : ⌊R_val⌋₊ ^ 2 ≤ N := hRN_sq_Q.trans hQ_le_N
  have hid := prime_shift_sieve_identity (N := N) (a := a) (R_val := R_val) (S := S) (m_exp := k + l)
    hRN_sq_N hR1
  let α (d : ℕ) : ℝ := (μ d : ℝ) * (log (R_val / d)) ^ (k + l) / (Nat.factorial (k + l) : ℝ)
  have hα_abs : ∀ d ∈ Icc 1 ⌊R_val⌋₊, |α d| ≤ (log (N : ℝ)) ^ (k + l) := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    have hdR : (d : ℝ) ≤ R_val := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hR_pos.le)
    have hdiv1 : 1 ≤ R_val / d := (one_le_div (by positivity)).mpr hdR
    have hdiv_le : R_val / d ≤ (N : ℝ) := (div_le_self hR_pos.le hd1).trans hR_le_N
    have hlog_nn : 0 ≤ log (R_val / d) := Real.log_nonneg hdiv1
    have hlog_le : log (R_val / d) ≤ log (N : ℝ) := Real.log_le_log (by positivity) hdiv_le
    have hmu_le : |(μ d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k + l) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + l)
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial (k + l) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + l)
    dsimp [α]
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hlog_nn _), abs_of_pos hfac_pos]
    calc |(μ d : ℝ)| * (log (R_val / d)) ^ (k + l) / (Nat.factorial (k + l) : ℝ)
        ≤ 1 * (log (N : ℝ)) ^ (k + l) / 1 := by
          apply div_le_div₀ (by positivity)
          · exact mul_le_mul hmu_le (pow_le_pow_left₀ hlog_nn hlog_le _) (by positivity) zero_le_one
          · norm_num
          · exact hfac1
      _ = (log (N : ℝ)) ^ (k + l) := by ring
  let δ_term (L : ℕ) : ℝ :=
    if L ∈ Icc 1 Q ∧ Squarefree L then
      ((L.divisors.card : ℝ) ^ k) *
        min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ))
    else 0
  let F_d (d₁ d₂ : ℕ) : ℝ :=
    α d₁ * α d₂ *
      (∑ c ∈ (range (Nat.lcm d₁ d₂)).filter (fun c =>
          Nat.Coprime (c + a) (Nat.lcm d₁ d₂) ∧ Nat.lcm d₁ d₂ ∣ ∏ b ∈ S.erase a, (c + b)),
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % (Nat.lcm d₁ d₂) = c % (Nat.lcm d₁ d₂)),
          log ((n + a : ℕ) : ℝ)) -
    (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) *
      (α d₁ * α d₂ *
        ((((range (Nat.lcm d₁ d₂)).filter (fun c =>
            Nat.Coprime (c + a) (Nat.lcm d₁ d₂) ∧ Nat.lcm d₁ d₂ ∣ ∏ b ∈ S.erase a, (c + b))).card : ℝ) /
          ((Nat.lcm d₁ d₂).totient : ℝ)))
  have hgoal_eq :
      (∑ n ∈ Ioc N (2 * N),
        (if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) *
          (((∑ d ∈ (Icc 1 ⌊R_val⌋₊).filter (fun d => d ∣ ∏ b ∈ S, (n + b)),
              (μ d : ℝ) * (log (R_val / d)) ^ (k + l)) / (Nat.factorial (k + l) : ℝ)) ^ 2)) -
      (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) *
        (∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∑ d₂ ∈ Icc 1 ⌊R_val⌋₊,
          ((μ d₁ : ℝ) * (log (R_val / d₁)) ^ (k + l) / (Nat.factorial (k + l) : ℝ)) *
          ((μ d₂ : ℝ) * (log (R_val / d₂)) ^ (k + l) / (Nat.factorial (k + l) : ℝ)) *
          ((((range (Nat.lcm d₁ d₂)).filter (fun c =>
              Nat.Coprime (c + a) (Nat.lcm d₁ d₂) ∧
              Nat.lcm d₁ d₂ ∣ ∏ b ∈ S.erase a, (c + b))).card : ℝ) /
            ((Nat.lcm d₁ d₂).totient : ℝ))) =
      ∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∑ d₂ ∈ Icc 1 ⌊R_val⌋₊, F_d d₁ d₂ := by
    rw [hid, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
  rw [hgoal_eq]
  have hd12_bound : ∀ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∀ d₂ ∈ Icc 1 ⌊R_val⌋₊,
      |F_d d₁ d₂| ≤ (log (N : ℝ)) ^ (2 * k + 2 * l) * δ_term (Nat.lcm d₁ d₂) := by
    intro d₁ hd₁ d₂ hd₂
    by_cases hsq12 : Squarefree d₁ ∧ Squarefree d₂
    · have hL_sq : Squarefree (Nat.lcm d₁ d₂) := squarefree_lcm hsq12.1 hsq12.2
      let L := Nat.lcm d₁ d₂
      have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
        (by have := (mem_Icc.mp hd₁).1; omega) (by have := (mem_Icc.mp hd₂).1; omega))
      have hLQ : L ≤ Q := by
        have h1 : L ≤ d₁ * d₂ := nat_lcm_le_mul (mem_Icc.mp hd₁).1 (mem_Icc.mp hd₂).1
        have h2 : d₁ * d₂ ≤ ⌊R_val⌋₊ ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (mem_Icc.mp hd₁).2 (mem_Icc.mp hd₂).2
        exact h1.trans (h2.trans hRN_sq_Q)
      have hL_mem : L ∈ Icc 1 Q := mem_Icc.mpr ⟨hL1, hLQ⟩
      let Adm := (range L).filter (fun c => Nat.Coprime (c + a) L ∧ L ∣ ∏ b ∈ S.erase a, (c + b))
      have hrewrite : F_d d₁ d₂ =
          (α d₁ * α d₂) * ∑ c ∈ Adm,
            ((∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % L = c % L),
                log ((n + a : ℕ) : ℝ)) -
              (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (L.totient : ℝ)) := by
        dsimp [F_d, L, Adm]
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
        ring
      rw [hrewrite, abs_mul, abs_mul]
      have hα12 : |α d₁| * |α d₂| ≤ (log (N : ℝ)) ^ (2 * k + 2 * l) := by
        calc |α d₁| * |α d₂| ≤ (log (N : ℝ)) ^ (k + l) * (log (N : ℝ)) ^ (k + l) :=
              mul_le_mul (hα_abs d₁ hd₁) (hα_abs d₂ hd₂) (abs_nonneg _) (by positivity)
          _ = (log (N : ℝ)) ^ (2 * k + 2 * l) := by rw [← pow_add]; ring_nf
      have hc_each : ∀ c ∈ Adm,
          |(∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % L = c % L),
              log ((n + a : ℕ) : ℝ)) -
            (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (L.totient : ℝ)| ≤
          min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)) := by
        intro c hc
        have hcop_ca : Nat.Coprime (c + a) L := (mem_filter.mp hc).2.1
        exact le_min ((hE_prop L hL_mem).2 c a ha_le_log hcop_ca)
          (trivial_dyadic_prime_discrepancy hN2 hL1 (hLQ.trans hQ_le_N) ha_le_N)
      have hAdm_card : (Adm.card : ℝ) ≤ (L.divisors.card : ℝ) ^ k := by
        have hsub_adm : Adm ⊆ (range L).filter (fun c => L ∣ ∏ b ∈ S.erase a, (c + b)) :=
          fun c hc => mem_filter.mpr ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2.2⟩
        have h1 := (card_le_card hsub_adm).trans (card_roots_squarefree_le (S.erase a) L hL1 hL_sq)
        have hdiv_ge1 : 1 ≤ L.divisors.card :=
          Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd L, by omega⟩⟩
        have h2 : (L.divisors.card) ^ (S.erase a).card ≤ (L.divisors.card) ^ k :=
          Nat.pow_le_pow_right hdiv_ge1 hF_card
        exact_mod_cast h1.trans h2
      have hmin_nn : 0 ≤ min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)) :=
        le_min (hE_prop L hL_mem).1 (div_nonneg (by positivity) (Nat.cast_nonneg _))
      have hsum_adm : |∑ c ∈ Adm,
            ((∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % L = c % L),
                log ((n + a : ℕ) : ℝ)) -
              (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (L.totient : ℝ))| ≤
          δ_term L := by
        dsimp [δ_term]
        rw [if_pos ⟨hL_mem, hL_sq⟩]
        let term_c (c : ℕ) : ℝ :=
          (∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % L = c % L),
              log ((n + a : ℕ) : ℝ)) -
            (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (L.totient : ℝ)
        calc |∑ c ∈ Adm, term_c c|
            ≤ ∑ c ∈ Adm, |term_c c| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _c ∈ Adm, min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)) :=
              sum_le_sum hc_each
          _ = (Adm.card : ℝ) * min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ((L.divisors.card : ℝ) ^ k) *
                min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)) :=
              mul_le_mul_of_nonneg_right hAdm_card hmin_nn
      exact mul_le_mul hα12 hsum_adm (abs_nonneg _) (by positivity)
    · have hzero : α d₁ * α d₂ = 0 := by
        by_cases h1 : Squarefree d₁
        · have h2 : ¬ Squarefree d₂ := fun h2 => hsq12 ⟨h1, h2⟩
          have hm2 : μ d₂ = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree h2
          dsimp [α]; simp [hm2]
        · have hm1 : μ d₁ = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree h1
          dsimp [α]; simp [hm1]
      have hFd0 : F_d d₁ d₂ = 0 := by
        dsimp [F_d]; rw [hzero]; ring
      have hδ_nn : 0 ≤ δ_term (Nat.lcm d₁ d₂) := by
        dsimp [δ_term]
        split_ifs with hL
        · have hm : 0 ≤ min (E (Nat.lcm d₁ d₂))
              (6 * (N : ℝ) * log (3 * (N : ℝ)) / ((Nat.lcm d₁ d₂).totient : ℝ)) :=
            le_min (hE_prop _ hL.1).1 (div_nonneg (by positivity) (Nat.cast_nonneg _))
          positivity
        · norm_num
      rw [hFd0, abs_zero]
      positivity
  have hsum_δ : ∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∑ d₂ ∈ Icc 1 ⌊R_val⌋₊, δ_term (Nat.lcm d₁ d₂) ≤
      ∑ L ∈ Icc 1 Q,
        if Squarefree L then
          ((L.divisors.card : ℝ) ^ (k + 2)) *
            min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ))
        else 0 := by
    rw [← sum_product']
    have hmaps_L : ∀ p ∈ Icc 1 ⌊R_val⌋₊ ×ˢ Icc 1 ⌊R_val⌋₊, Nat.lcm p.1 p.2 ∈ Icc 1 Q := by
      rintro ⟨d₁, d₂⟩ hp
      have hd₁ := (mem_product.mp hp).1
      have hd₂ := (mem_product.mp hp).2
      have hL1 : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
        (by have := (mem_Icc.mp hd₁).1; omega) (by have := (mem_Icc.mp hd₂).1; omega))
      have hmul_R : d₁ * d₂ ≤ ⌊R_val⌋₊ ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (mem_Icc.mp hd₁).2 (mem_Icc.mp hd₂).2
      have hLQ : Nat.lcm d₁ d₂ ≤ Q :=
        (nat_lcm_le_mul (mem_Icc.mp hd₁).1 (mem_Icc.mp hd₂).1).trans (hmul_R.trans hRN_sq_Q)
      exact mem_Icc.mpr ⟨hL1, hLQ⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_L]
    refine sum_le_sum fun L hL => ?_
    have hconst_fib : ∑ p ∈ (Icc 1 ⌊R_val⌋₊ ×ˢ Icc 1 ⌊R_val⌋₊).filter (fun p => Nat.lcm p.1 p.2 = L),
          δ_term (Nat.lcm p.1 p.2) =
        (((Icc 1 ⌊R_val⌋₊ ×ˢ Icc 1 ⌊R_val⌋₊).filter (fun p => Nat.lcm p.1 p.2 = L)).card : ℝ) * δ_term L := by
      calc ∑ p ∈ (Icc 1 ⌊R_val⌋₊ ×ˢ Icc 1 ⌊R_val⌋₊).filter (fun p => Nat.lcm p.1 p.2 = L), δ_term (Nat.lcm p.1 p.2)
          = ∑ _p ∈ (Icc 1 ⌊R_val⌋₊ ×ˢ Icc 1 ⌊R_val⌋₊).filter (fun p => Nat.lcm p.1 p.2 = L), δ_term L :=
            sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
        _ = (((Icc 1 ⌊R_val⌋₊ ×ˢ Icc 1 ⌊R_val⌋₊).filter (fun p => Nat.lcm p.1 p.2 = L)).card : ℝ) * δ_term L := by
            rw [sum_const, nsmul_eq_mul]
    rw [hconst_fib]
    by_cases hL_sq : Squarefree L
    · rw [if_pos hL_sq]
      have hfib_sub : (Icc 1 ⌊R_val⌋₊ ×ˢ Icc 1 ⌊R_val⌋₊).filter (fun p => Nat.lcm p.1 p.2 = L) ⊆
          L.divisors ×ˢ L.divisors := by
        rintro ⟨d₁, d₂⟩ hp
        have heq := (mem_filter.mp hp).2
        have hL_ne0 : L ≠ 0 := by have := (mem_Icc.mp hL).1; omega
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨heq ▸ Nat.dvd_lcm_left d₁ d₂, hL_ne0⟩,
          Nat.mem_divisors.mpr ⟨heq ▸ Nat.dvd_lcm_right d₁ d₂, hL_ne0⟩⟩
      have hcard_fib : (((Icc 1 ⌊R_val⌋₊ ×ˢ Icc 1 ⌊R_val⌋₊).filter (fun p => Nat.lcm p.1 p.2 = L)).card : ℝ) ≤
          (L.divisors.card : ℝ) ^ 2 := by
        have hle_c := card_le_card hfib_sub
        rw [card_product, ← sq] at hle_c
        exact_mod_cast hle_c
      have hδ_eq : δ_term L = ((L.divisors.card : ℝ) ^ k) *
          min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)) := by
        dsimp [δ_term]; rw [if_pos ⟨hL, hL_sq⟩]
      have hδ_nn : 0 ≤ δ_term L := by
        rw [hδ_eq]
        have hm : 0 ≤ min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)) :=
          le_min (hE_prop L hL).1 (div_nonneg (by positivity) (Nat.cast_nonneg _))
        positivity
      calc (((Icc 1 ⌊R_val⌋₊ ×ˢ Icc 1 ⌊R_val⌋₊).filter (fun p => Nat.lcm p.1 p.2 = L)).card : ℝ) * δ_term L
          ≤ ((L.divisors.card : ℝ) ^ 2) * δ_term L := mul_le_mul_of_nonneg_right hcard_fib hδ_nn
        _ = ((L.divisors.card : ℝ) ^ (k + 2)) *
              min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)) := by
            rw [hδ_eq]; ring
    · rw [if_neg hL_sq]
      have hδ0 : δ_term L = 0 := by dsimp [δ_term]; exact if_neg (fun hh => hL_sq hh.2)
      rw [hδ0, mul_zero]
  calc |∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∑ d₂ ∈ Icc 1 ⌊R_val⌋₊, F_d d₁ d₂|
      ≤ ∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, |∑ d₂ ∈ Icc 1 ⌊R_val⌋₊, F_d d₁ d₂| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∑ d₂ ∈ Icc 1 ⌊R_val⌋₊, |F_d d₁ d₂| :=
        sum_le_sum fun d₁ _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∑ d₂ ∈ Icc 1 ⌊R_val⌋₊,
          (log (N : ℝ)) ^ (2 * k + 2 * l) * δ_term (Nat.lcm d₁ d₂) :=
        sum_le_sum fun d₁ hd₁ => sum_le_sum fun d₂ hd₂ => hd12_bound d₁ hd₁ d₂ hd₂
    _ = (log (N : ℝ)) ^ (2 * k + 2 * l) *
          ∑ d₁ ∈ Icc 1 ⌊R_val⌋₊, ∑ d₂ ∈ Icc 1 ⌊R_val⌋₊, δ_term (Nat.lcm d₁ d₂) := by
        simp_rw [← mul_sum]
    _ ≤ (log (N : ℝ)) ^ (2 * k + 2 * l) *
          ∑ L ∈ Icc 1 Q,
            if Squarefree L then
              ((L.divisors.card : ℝ) ^ (k + 2)) *
                min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ))
            else 0 :=
        mul_le_mul_of_nonneg_left hsum_δ (by positivity)

lemma err_L_bound {N Q k deg_W : ℕ} {B_bv : ℝ} {E : ℕ → ℝ}
    (hB_pos : 0 < B_bv) (hN_pos : (0 : ℝ) < N) (hlogN_ge4 : 4 ≤ log (N : ℝ))
    (hQ_le_N : Q ≤ N) (hE_nn : ∀ L ∈ Icc 1 Q, 0 ≤ E L)
    (hE_sum : ∑ L ∈ Icc 1 Q, E L ≤ B_bv * (N : ℝ) / (log (N : ℝ)) ^ (2 * (deg_W : ℝ))) :
    (∑ L ∈ Icc 1 Q,
      if Squarefree L then
        ((L.divisors.card : ℝ) ^ (k + 2)) *
          min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ))
      else 0) ≤
    (B_bv + 6 * (2 : ℝ) ^ (2 ^ (2 * k + 5) + 1)) * (N : ℝ) *
      (log (N : ℝ)) ^ (2 ^ (2 * k + 5) + 1) / (log (N : ℝ)) ^ deg_W := by
  let p_div : ℕ := 2 * k + 5
  let W : ℝ := (log (N : ℝ)) ^ deg_W
  have hlogN_pos : 0 < log (N : ℝ) := by linarith
  have hlogN_ge1 : 1 ≤ log (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ N := by
    by_contra! hlt
    linarith [Real.log_nonpos hN_pos.le hlt.le]
  have hW_pos : 0 < W := pow_pos hlogN_pos deg_W
  have hterm_L : ∀ L ∈ Icc 1 Q,
      (if Squarefree L then
        ((L.divisors.card : ℝ) ^ (k + 2)) *
          min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ))
      else 0) ≤
      W * E L + (6 * (N : ℝ) * log (3 * (N : ℝ)) / W) *
        (((L.divisors.card : ℝ) ^ p_div) / (L : ℝ)) := by
    intro L hL
    have hEL_nn : 0 ≤ E L := hE_nn L hL
    have hL1 : 1 ≤ L := (mem_Icc.mp hL).1
    have hlog3N_nn : 0 ≤ log (3 * (N : ℝ)) := Real.log_nonneg (by linarith)
    have hM_nn : 0 ≤ 6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ) :=
      div_nonneg (by positivity) (Nat.cast_nonneg _)
    split_ifs with hL_sq
    · have hsplit := level_split_bound
        (K := (L.divisors.card : ℝ) ^ (k + 2))
        (δ := min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)))
        (E := E L)
        (M := 6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ))
        (W := W)
        (by positivity) hEL_nn hM_nn hW_pos
        (min_le_left _ _) (min_le_right _ _)
      have htot_inv : 1 / (L.totient : ℝ) ≤ (L.divisors.card : ℝ) / (L : ℝ) := by
        have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
        have htot_pos : (0 : ℝ) < L.totient := by exact_mod_cast Nat.totient_pos.mpr hL1
        rw [div_le_div_iff₀ htot_pos hL_pos, one_mul]
        exact_mod_cast squarefree_le_divisors_mul_totient L hL1 hL_sq
      have hsecond : (((L.divisors.card : ℝ) ^ (k + 2)) ^ 2 / W) *
            (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)) ≤
          (6 * (N : ℝ) * log (3 * (N : ℝ)) / W) *
            (((L.divisors.card : ℝ) ^ p_div) / (L : ℝ)) := by
        have hpow_eq : ((L.divisors.card : ℝ) ^ (k + 2)) ^ 2 * (L.divisors.card : ℝ) =
            (L.divisors.card : ℝ) ^ p_div := by
          dsimp [p_div]; ring
        calc (((L.divisors.card : ℝ) ^ (k + 2)) ^ 2 / W) *
              (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ))
            = (6 * (N : ℝ) * log (3 * (N : ℝ)) / W) *
                (((L.divisors.card : ℝ) ^ (k + 2)) ^ 2 * (1 / (L.totient : ℝ))) := by ring
          _ ≤ (6 * (N : ℝ) * log (3 * (N : ℝ)) / W) *
                (((L.divisors.card : ℝ) ^ (k + 2)) ^ 2 * ((L.divisors.card : ℝ) / (L : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) hW_pos.le)
              exact mul_le_mul_of_nonneg_left htot_inv (by positivity)
          _ = (6 * (N : ℝ) * log (3 * (N : ℝ)) / W) *
                (((L.divisors.card : ℝ) ^ p_div) / (L : ℝ)) := by
              rw [← mul_div_assoc, hpow_eq]
      linarith
    · have h1 : 0 ≤ W * E L := mul_nonneg hW_pos.le hEL_nn
      have h2 : 0 ≤ (6 * (N : ℝ) * log (3 * (N : ℝ)) / W) *
          (((L.divisors.card : ℝ) ^ p_div) / (L : ℝ)) := by positivity
      linarith
  have hsum1 : W * ∑ L ∈ Icc 1 Q, E L ≤ B_bv * (N : ℝ) / W := by
    have hA_eq : (log (N : ℝ)) ^ (2 * (deg_W : ℝ)) = W * W := by
      dsimp [W]
      rw [show (2 : ℝ) * (deg_W : ℝ) = (deg_W : ℝ) + (deg_W : ℝ) by ring,
        Real.rpow_add hlogN_pos, Real.rpow_natCast]
    calc W * ∑ L ∈ Icc 1 Q, E L
        ≤ W * (B_bv * (N : ℝ) / (log (N : ℝ)) ^ (2 * (deg_W : ℝ))) :=
          mul_le_mul_of_nonneg_left hE_sum hW_pos.le
      _ = W * (B_bv * (N : ℝ) / (W * W)) := by rw [hA_eq]
      _ = B_bv * (N : ℝ) / W := by have := hW_pos.ne'; field_simp
  have h1_logQ : 1 + log (Q : ℝ) ≤ 2 * log (N : ℝ) := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]; linarith
    · have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ0
      have hlogQ_le : log (Q : ℝ) ≤ log (N : ℝ) := Real.log_le_log hQ_pos (by exact_mod_cast hQ_le_N)
      linarith
  have hlog3N_le : log (3 * (N : ℝ)) ≤ 2 * log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) hN_pos.ne']
    have h3_lt_4 : log (3 : ℝ) ≤ log (4 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
    have hlog4 : log (4 : ℝ) ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have hdiv_sum := sum_divisors_pow_div_le p_div Q
  have h1_logQ_nn : 0 ≤ 1 + log (Q : ℝ) := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · exact add_nonneg zero_le_one (Real.log_natCast_nonneg Q)
  have hpow_logQ : (1 + log (Q : ℝ)) ^ (2 ^ p_div) ≤ (2 : ℝ) ^ (2 ^ p_div) * (log (N : ℝ)) ^ (2 ^ p_div) := by
    calc (1 + log (Q : ℝ)) ^ (2 ^ p_div)
        ≤ (2 * log (N : ℝ)) ^ (2 ^ p_div) := pow_le_pow_left₀ h1_logQ_nn h1_logQ _
      _ = (2 : ℝ) ^ (2 ^ p_div) * (log (N : ℝ)) ^ (2 ^ p_div) := mul_pow _ _ _
  have hsum2 : (6 * (N : ℝ) * log (3 * (N : ℝ)) / W) *
        ∑ L ∈ Icc 1 Q, (((L.divisors.card : ℝ) ^ p_div) / (L : ℝ)) ≤
      6 * (2 : ℝ) ^ (2 ^ p_div + 1) * (N : ℝ) * (log (N : ℝ)) ^ (2 ^ p_div + 1) / W := by
    calc (6 * (N : ℝ) * log (3 * (N : ℝ)) / W) *
          ∑ L ∈ Icc 1 Q, (((L.divisors.card : ℝ) ^ p_div) / (L : ℝ))
        ≤ (6 * (N : ℝ) * (2 * log (N : ℝ)) / W) *
            ((2 : ℝ) ^ (2 ^ p_div) * (log (N : ℝ)) ^ (2 ^ p_div)) := by
          refine mul_le_mul ?_ (hdiv_sum.trans hpow_logQ)
            (sum_nonneg fun L _ => by positivity) (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog3N_le (by positivity)) hW_pos.le
      _ = 6 * (2 : ℝ) ^ (2 ^ p_div + 1) * (N : ℝ) * (log (N : ℝ)) ^ (2 ^ p_div + 1) / W := by
          rw [pow_succ, pow_succ]; ring
  have h1_upgrade : B_bv * (N : ℝ) / W ≤
      B_bv * (N : ℝ) * (log (N : ℝ)) ^ (2 ^ p_div + 1) / W := by
    apply div_le_div_of_nonneg_right _ hW_pos.le
    have hp1 : (1 : ℝ) ≤ (log (N : ℝ)) ^ (2 ^ p_div + 1) := one_le_pow₀ hlogN_ge1
    nlinarith [mul_nonneg hB_pos.le hN_pos.le]
  calc (∑ L ∈ Icc 1 Q,
        if Squarefree L then
          ((L.divisors.card : ℝ) ^ (k + 2)) *
            min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ))
        else 0)
      ≤ ∑ L ∈ Icc 1 Q, (W * E L + (6 * (N : ℝ) * log (3 * (N : ℝ)) / W) *
          (((L.divisors.card : ℝ) ^ p_div) / (L : ℝ))) := sum_le_sum hterm_L
    _ = W * (∑ L ∈ Icc 1 Q, E L) +
          (6 * (N : ℝ) * log (3 * (N : ℝ)) / W) *
            ∑ L ∈ Icc 1 Q, (((L.divisors.card : ℝ) ^ p_div) / (L : ℝ)) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ B_bv * (N : ℝ) * (log (N : ℝ)) ^ (2 ^ p_div + 1) / W +
          6 * (2 : ℝ) ^ (2 ^ p_div + 1) * (N : ℝ) * (log (N : ℝ)) ^ (2 ^ p_div + 1) / W :=
        add_le_add (hsum1.trans h1_upgrade) hsum2
    _ = (B_bv + 6 * (2 : ℝ) ^ (2 ^ p_div + 1)) * (N : ℝ) *
          (log (N : ℝ)) ^ (2 ^ p_div + 1) / W := by ring


set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1.H2 := by
  classical
  rintro ⟨hPNT, hBV⟩ hSieve η r hη0 hη1 hr0 hr4 k l hk hl
  let h (N : ℕ) : ℕ := ⌊η * log (N : ℝ)⌋₊
  let R (N : ℕ) : ℝ := (N : ℝ) ^ r
  let T (N : ℕ) := (Icc 1 (h N)).powersetCard k
  let w (N n : ℕ) (S : Finset ℕ) : ℝ :=
    ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (μ d : ℝ) * (log (R N / d)) ^ (k + l)) / (Nat.factorial (k + l) : ℝ)) ^ 2
  let M (N : ℕ) (S : Finset ℕ) (a : ℕ) : ℝ :=
    ∑ d₁ ∈ Icc 1 ⌊R N⌋₊, ∑ d₂ ∈ Icc 1 ⌊R N⌋₊,
      ((μ d₁ : ℝ) * (log (R N / d₁)) ^ (k + l) / (Nat.factorial (k + l) : ℝ)) *
      ((μ d₂ : ℝ) * (log (R N / d₂)) ^ (k + l) / (Nat.factorial (k + l) : ℝ)) *
      ((((range (Nat.lcm d₁ d₂)).filter (fun c =>
          Nat.Coprime (c + a) (Nat.lcm d₁ d₂) ∧
          Nat.lcm d₁ d₂ ∣ ∏ b ∈ S.erase a, (c + b))).card : ℝ) /
        ((Nat.lcm d₁ d₂).totient : ℝ))
  let C (N : ℕ) : ℝ := (N : ℝ) * (h N : ℝ) ^ k * (log (R N)) ^ (k + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 2 * l) : ℝ))
  have hmain_lim := hPNT.mul (hSieve η r hη0 hη1 hr0 hr4 k l hk hl)
  rw [one_mul] at hmain_lim
  let p_div : ℕ := 2 * k + 5
  let deg_W : ℕ := 2 ^ p_div + 3 * k + 2 * l + 8
  have hdeg_pos : 0 < deg_W := Nat.add_pos_right _ (by omega)
  have h2r_lt : 2 * r < 1 / 2 := by linarith
  obtain ⟨B_bv, hB_pos, hBV_2r⟩ := hBV (2 * r) h2r_lt (2 * (deg_W : ℝ))
    (by exact_mod_cast Nat.mul_pos zero_lt_two hdeg_pos)
  suffices herr_zero : Tendsto (fun N : ℕ =>
      ((∑ S ∈ T N, ∑ n ∈ Ioc N (2 * N),
          (∑ a ∈ Icc 1 (h N) \ S, if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) * w N n S) -
        ((Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) *
          ∑ S ∈ T N, ∑ a ∈ Icc 1 (h N) \ S, M N S a)) / (C N * log (N : ℝ))) atTop (𝓝 0) by
    have hsum := hmain_lim.add herr_zero
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN3
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hC_ne_or : (N : ℝ) ≠ 0 := hN_pos.ne'
    calc (((Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (N : ℝ)) *
            (((N : ℝ) * ∑ S ∈ T N, ∑ a ∈ Icc 1 (h N) \ S, M N S a) / (C N * log (N : ℝ)))) +
          (((∑ S ∈ T N, ∑ n ∈ Ioc N (2 * N),
              (∑ a ∈ Icc 1 (h N) \ S, if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) * w N n S) -
            ((Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) *
              ∑ S ∈ T N, ∑ a ∈ Icc 1 (h N) \ S, M N S a)) / (C N * log (N : ℝ)))
        = (((Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) *
              ∑ S ∈ T N, ∑ a ∈ Icc 1 (h N) \ S, M N S a) / (C N * log (N : ℝ))) +
          (((∑ S ∈ T N, ∑ n ∈ Ioc N (2 * N),
              (∑ a ∈ Icc 1 (h N) \ S, if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) * w N n S) -
            ((Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) *
              ∑ S ∈ T N, ∑ a ∈ Icc 1 (h N) \ S, M N S a)) / (C N * log (N : ℝ))) := by
            congr 1
            rw [div_mul_div_comm, mul_left_comm _ (N : ℝ), mul_div_mul_left _ _ hC_ne_or]
      _ = (∑ S ∈ T N, ∑ n ∈ Ioc N (2 * N),
            (∑ a ∈ Icc 1 (h N) \ S, if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) * w N n S) /
          (C N * log (N : ℝ)) := by rw [← add_div, add_sub_cancel]
  have hlog_top : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR_top : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop hr0).comp tendsto_natCast_atTop_atTop
  let c_denom : ℝ := η ^ k * r ^ (k + 2 * l) * (Nat.choose (2 * l) l : ℝ) /
    ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (Nat.factorial (k + 2 * l) : ℝ))
  have hc_denom_pos : 0 < c_denom := by
    dsimp [c_denom]
    have hch : 0 < Nat.choose (2 * l) l := Nat.choose_pos (by omega)
    positivity
  let K_const : ℝ := (B_bv + 6 * (2 : ℝ) ^ (2 ^ p_div + 1)) / c_denom
  have hinv_zero : Tendsto (fun N : ℕ => K_const / log (N : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (log (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlog_top
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := K_const)).mul h1
  refine squeeze_zero_norm' ?_ hinv_zero
  filter_upwards [eventually_ge_atTop (16 : ℕ), hlog_top.eventually_ge_atTop (max 4 (2 / η)),
    hR_top.eventually_ge_atTop 2] with N hN16 hlog_big hR2
  rw [Real.norm_eq_abs]
  have hN_gt2 : 2 < N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN_ge4 : 4 ≤ log (N : ℝ) := (le_max_left _ _).trans hlog_big
  have hlogN_eta : 2 / η ≤ log (N : ℝ) := (le_max_right _ _).trans hlog_big
  have hlogN_pos : 0 < log (N : ℝ) := by linarith
  have hlogN_ge1 : 1 ≤ log (N : ℝ) := by linarith
  have hlog3N_nn : 0 ≤ log (3 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hh_ge2 : 2 ≤ η * log (N : ℝ) := by
    have := (div_le_iff₀ hη0).mp hlogN_eta
    linarith
  have hh_lower : η * log (N : ℝ) / 2 ≤ (h N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (η * log (N : ℝ))
    change η * log (N : ℝ) < (h N : ℝ) + 1 at hlt
    linarith
  have hh_pos : 0 < (h N : ℝ) := by linarith
  have hh_upper : (h N : ℝ) ≤ log (N : ℝ) :=
    (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left hlogN_pos.le hη1)
  have hh_le_log : h N ≤ ⌊log (N : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_of_le_one_left hlogN_pos.le hη1)
  have hh_le_N : h N ≤ N := by
    have h3 : log (N : ℝ) ≤ (N : ℝ) := (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
    exact_mod_cast hh_upper.trans h3
  have hR_le_N : R N ≤ (N : ℝ) := by
    calc R N ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hRN_sq_le_2r : ⌊R N⌋₊ ^ 2 ≤ ⌊(N : ℝ) ^ (2 * r)⌋₊ := by
    apply Nat.le_floor
    have hfl : (⌊R N⌋₊ : ℝ) ≤ (N : ℝ) ^ r := Nat.floor_le (by positivity)
    calc ((⌊R N⌋₊ ^ 2 : ℕ) : ℝ) = (⌊R N⌋₊ : ℝ) ^ 2 := by push_cast; ring
      _ ≤ ((N : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
      _ = (N : ℝ) ^ (2 * r) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; ring_nf
  have h2r_le_N : ⌊(N : ℝ) ^ (2 * r)⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    calc (N : ℝ) ^ (2 * r) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  obtain ⟨E, hE_prop, hE_sum⟩ := hBV_2r N hN_gt2
  let Q := ⌊(N : ℝ) ^ (2 * r)⌋₊
  let Err_L : ℝ := ∑ L ∈ Icc 1 Q,
    if Squarefree L then
      ((L.divisors.card : ℝ) ^ (k + 2)) *
        min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ))
    else 0
  have hErr_L_nn : 0 ≤ Err_L := by
    refine sum_nonneg fun L hL => ?_
    split_ifs
    · have hm : 0 ≤ min (E L) (6 * (N : ℝ) * log (3 * (N : ℝ)) / (L.totient : ℝ)) :=
        le_min (hE_prop L hL).1 (div_nonneg (by positivity) (Nat.cast_nonneg _))
      positivity
    · norm_num
  have hpair_err : ∀ S ∈ T N, ∀ a ∈ Icc 1 (h N) \ S,
      |(∑ n ∈ Ioc N (2 * N), (if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) * w N n S) -
        (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) * M N S a| ≤
      (log (N : ℝ)) ^ (2 * k + 2 * l) * Err_L := by
    intro S hS a ha_mem
    have hS_sub : S ⊆ Icc 1 (h N) := (mem_powersetCard.mp hS).1
    have hS_card : S.card = k := (mem_powersetCard.mp hS).2
    have ha_Icc : a ∈ Icc 1 (h N) := by exact (mem_sdiff.mp ha_mem).1
    have ha_le_h : a ≤ h N := (mem_Icc.mp ha_Icc).2
    have hF_card : (S.erase a).card ≤ k := (card_erase_le).trans hS_card.le
    exact pair_discrepancy_bound (by omega) h2r_le_N (by linarith) hR_le_N hRN_sq_le_2r
      (ha_le_h.trans hh_le_log) (ha_le_h.trans hh_le_N) hF_card hE_prop
  have hErr_L_bound : Err_L ≤ (B_bv + 6 * (2 : ℝ) ^ (2 ^ p_div + 1)) * (N : ℝ) *
      (log (N : ℝ)) ^ (2 ^ p_div + 1) / (log (N : ℝ)) ^ deg_W :=
    err_L_bound hB_pos hN_pos hlogN_ge4 h2r_le_N (fun L hL => (hE_prop L hL).1) hE_sum
  have hcard_T : ((T N).card : ℝ) ≤ (log (N : ℝ)) ^ k := by
    have h1 : (T N).card = (h N).choose k := by
      dsimp [T]; rw [card_powersetCard, Nat.card_Icc]; simp
    have h2 : (h N).choose k ≤ (h N) ^ k := by
      calc (h N).choose k ≤ (h N).choose k * k.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
        _ = (h N).descFactorial k := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ (h N) ^ k := Nat.descFactorial_le_pow (h N) k
    calc ((T N).card : ℝ) ≤ ((h N : ℝ) ^ k) := by rw [h1]; exact_mod_cast h2
      _ ≤ (log (N : ℝ)) ^ k := pow_le_pow_left₀ hh_pos.le hh_upper k
  let Num_val : ℝ :=
    (∑ S ∈ T N, ∑ n ∈ Ioc N (2 * N),
      (∑ a ∈ Icc 1 (h N) \ S, if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) * w N n S) -
    ((Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) *
      ∑ S ∈ T N, ∑ a ∈ Icc 1 (h N) \ S, M N S a)
  have hnum_bound : |Num_val| ≤ (log (N : ℝ)) ^ (3 * k + 2 * l + 1) * Err_L := by
    let Δ_pair (S : Finset ℕ) (a : ℕ) : ℝ :=
      (∑ n ∈ Ioc N (2 * N), (if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) * w N n S) -
        (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) * M N S a
    have hswap : Num_val = ∑ S ∈ T N, ∑ a ∈ Icc 1 (h N) \ S, Δ_pair S a := by
      dsimp [Num_val, Δ_pair]
      have h1 : ∑ S ∈ T N, ∑ n ∈ Ioc N (2 * N),
            (∑ a ∈ Icc 1 (h N) \ S, if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) * w N n S =
          ∑ S ∈ T N, ∑ a ∈ Icc 1 (h N) \ S,
            ∑ n ∈ Ioc N (2 * N), (if (n + a).Prime then log ((n + a : ℕ) : ℝ) else 0) * w N n S := by
        refine sum_congr rfl fun S _ => ?_
        simp_rw [sum_mul]
        exact sum_comm
      rw [h1, mul_sum]
      simp_rw [mul_sum, ← sum_sub_distrib]
    rw [hswap]
    have hS_bound : ∀ S ∈ T N,
        |∑ a ∈ Icc 1 (h N) \ S, Δ_pair S a| ≤ (log (N : ℝ)) ^ (2 * k + 2 * l + 1) * Err_L := by
      intro S hS
      have hS_sub : S ⊆ Icc 1 (h N) := (mem_powersetCard.mp hS).1
      have hS_card : S.card = k := (mem_powersetCard.mp hS).2
      have hcard_sh : ((Icc 1 (h N) \ S).card : ℕ) ≤ h N := by
        exact (card_le_card sdiff_subset).trans (by rw [Nat.card_Icc]; simp)
      have hcard_shR : (((Icc 1 (h N) \ S).card : ℕ) : ℝ) ≤ log (N : ℝ) :=
        (Nat.cast_le.mpr hcard_sh).trans hh_upper
      calc |∑ a ∈ Icc 1 (h N) \ S, Δ_pair S a|
          ≤ ∑ a ∈ Icc 1 (h N) \ S, |Δ_pair S a| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ Icc 1 (h N) \ S, (log (N : ℝ)) ^ (2 * k + 2 * l) * Err_L :=
            sum_le_sum fun a ha => hpair_err S hS a ha
        _ = (((Icc 1 (h N) \ S).card : ℕ) : ℝ) * ((log (N : ℝ)) ^ (2 * k + 2 * l) * Err_L) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ log (N : ℝ) * ((log (N : ℝ)) ^ (2 * k + 2 * l) * Err_L) :=
            mul_le_mul_of_nonneg_right hcard_shR (mul_nonneg (pow_nonneg hlogN_pos.le _) hErr_L_nn)
        _ = (log (N : ℝ)) ^ (2 * k + 2 * l + 1) * Err_L := by rw [pow_succ]; ring
    calc |∑ S ∈ T N, ∑ a ∈ Icc 1 (h N) \ S, Δ_pair S a|
        ≤ ∑ S ∈ T N, |∑ a ∈ Icc 1 (h N) \ S, Δ_pair S a| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ T N, (log (N : ℝ)) ^ (2 * k + 2 * l + 1) * Err_L := sum_le_sum hS_bound
      _ = ((T N).card : ℝ) * ((log (N : ℝ)) ^ (2 * k + 2 * l + 1) * Err_L) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (log (N : ℝ)) ^ k * ((log (N : ℝ)) ^ (2 * k + 2 * l + 1) * Err_L) :=
          mul_le_mul_of_nonneg_right hcard_T (mul_nonneg (pow_nonneg hlogN_pos.le _) hErr_L_nn)
      _ = (log (N : ℝ)) ^ (3 * k + 2 * l + 1) * Err_L := by
          rw [← mul_assoc, ← pow_add]; ring_nf
  have hlogR_eq : log (R N) = r * log (N : ℝ) := by dsimp [R]; rw [Real.log_rpow hN_pos]
  have hC_lower : c_denom * (N : ℝ) * (log (N : ℝ)) ^ (2 * k + 2 * l + 1) ≤ C N * log (N : ℝ) := by
    have hh_pow : (η * log (N : ℝ) / 2) ^ k ≤ (h N : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hh_lower k
    have hch : 0 < Nat.choose (2 * l) l := Nat.choose_pos (by omega)
    dsimp [C, c_denom]
    rw [hlogR_eq]
    have hnonneg_rest : 0 ≤ (N : ℝ) * ((r * log (N : ℝ)) ^ (k + 2 * l) *
        (Nat.choose (2 * l) l : ℝ) / ((k.factorial : ℝ) * ((k + 2 * l).factorial : ℝ)) * log (N : ℝ)) := by
      positivity
    calc η ^ k * r ^ (k + 2 * l) * (Nat.choose (2 * l) l : ℝ) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((k + 2 * l).factorial : ℝ)) *
          (N : ℝ) * (log (N : ℝ)) ^ (2 * k + 2 * l + 1)
        = ((η * log (N : ℝ) / 2) ^ k) *
            ((N : ℝ) * ((r * log (N : ℝ)) ^ (k + 2 * l) *
              (Nat.choose (2 * l) l : ℝ) /
              ((k.factorial : ℝ) * ((k + 2 * l).factorial : ℝ)) * log (N : ℝ))) := by
          rw [show 2 * k + 2 * l + 1 = k + (k + 2 * l) + 1 by omega, pow_add, pow_add, pow_one,
            div_pow, mul_pow, mul_pow]
          ring
      _ ≤ ((h N : ℝ) ^ k) *
            ((N : ℝ) * ((r * log (N : ℝ)) ^ (k + 2 * l) *
              (Nat.choose (2 * l) l : ℝ) /
              ((k.factorial : ℝ) * ((k + 2 * l).factorial : ℝ)) * log (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hh_pow hnonneg_rest
      _ = (N : ℝ) * (h N : ℝ) ^ k * (r * log (N : ℝ)) ^ (k + 2 * l) *
            (Nat.choose (2 * l) l : ℝ) /
            ((k.factorial : ℝ) * ((k + 2 * l).factorial : ℝ)) * log (N : ℝ) := by ring
  have hc_low_pos : 0 < c_denom * (N : ℝ) * (log (N : ℝ)) ^ (2 * k + 2 * l + 1) :=
    mul_pos (mul_pos hc_denom_pos hN_pos) (pow_pos hlogN_pos _)
  have hC_log_pos : 0 < C N * log (N : ℝ) := lt_of_lt_of_le hc_low_pos hC_lower
  change |Num_val / (C N * log (N : ℝ))| ≤ K_const / log (N : ℝ)
  rw [abs_div, abs_of_pos hC_log_pos]
  calc |Num_val| / (C N * log (N : ℝ))
      ≤ ((log (N : ℝ)) ^ (3 * k + 2 * l + 1) * Err_L) /
          (c_denom * (N : ℝ) * (log (N : ℝ)) ^ (2 * k + 2 * l + 1)) :=
        div_le_div₀ (mul_nonneg (pow_nonneg hlogN_pos.le _) hErr_L_nn) hnum_bound hc_low_pos hC_lower
    _ ≤ ((log (N : ℝ)) ^ (3 * k + 2 * l + 1) *
          ((B_bv + 6 * (2 : ℝ) ^ (2 ^ p_div + 1)) * (N : ℝ) *
            (log (N : ℝ)) ^ (2 ^ p_div + 1) / (log (N : ℝ)) ^ deg_W)) /
          (c_denom * (N : ℝ) * (log (N : ℝ)) ^ (2 * k + 2 * l + 1)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hErr_L_bound (pow_nonneg hlogN_pos.le _)) hc_low_pos.le
    _ ≤ K_const / log (N : ℝ) := by
        dsimp [K_const]
        rw [div_le_div_iff₀ hc_low_pos hlogN_pos]
        have hexp_le : (3 * k + 2 * l + 1) + (2 ^ p_div + 1) + 1 ≤ deg_W + (2 * k + 2 * l + 1) := by
          dsimp [deg_W]; omega
        have hpow_cmp : (log (N : ℝ)) ^ ((3 * k + 2 * l + 1) + (2 ^ p_div + 1) + 1) ≤
            (log (N : ℝ)) ^ (deg_W + (2 * k + 2 * l + 1)) :=
          pow_le_pow_right₀ hlogN_ge1 hexp_le
        have hlhs : ((log (N : ℝ)) ^ (3 * k + 2 * l + 1) *
              ((B_bv + 6 * (2 : ℝ) ^ (2 ^ p_div + 1)) * (N : ℝ) *
                (log (N : ℝ)) ^ (2 ^ p_div + 1) / (log (N : ℝ)) ^ deg_W)) * log (N : ℝ) =
            (B_bv + 6 * (2 : ℝ) ^ (2 ^ p_div + 1)) * (N : ℝ) *
              ((log (N : ℝ)) ^ ((3 * k + 2 * l + 1) + (2 ^ p_div + 1) + 1) / (log (N : ℝ)) ^ deg_W) := by
          rw [pow_add, pow_add, pow_one]
          ring
        have hrhs : (B_bv + 6 * (2 : ℝ) ^ (2 ^ p_div + 1)) / c_denom *
              (c_denom * (N : ℝ) * (log (N : ℝ)) ^ (2 * k + 2 * l + 1)) =
            (B_bv + 6 * (2 : ℝ) ^ (2 ^ p_div + 1)) * (N : ℝ) *
              (log (N : ℝ)) ^ (2 * k + 2 * l + 1) := by
          have hc_ne : c_denom ≠ 0 := hc_denom_pos.ne'
          field_simp
        rw [hlhs, hrhs]
        have hpref_nn : 0 ≤ (B_bv + 6 * (2 : ℝ) ^ (2 ^ p_div + 1)) * (N : ℝ) :=
          mul_nonneg (add_nonneg hB_pos.le (mul_nonneg (by norm_num) (pow_nonneg zero_le_two _))) hN_pos.le
        refine mul_le_mul_of_nonneg_left ?_ hpref_nn
        rw [div_le_iff₀ (pow_pos hlogN_pos deg_W), ← pow_add, add_comm _ deg_W]
        exact hpow_cmp

end OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1_H2_R1
