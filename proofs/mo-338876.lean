import OMAStatements.S_mo_338876

-- Problem: On the values of $\prod_{k=1}^{(p-1)/2}(e^{2\pi i/12}-e^{2\pi i k^2/p})$ for primes $p>3$
-- Upstream: formal-conjectures statements/mo-338876.lean:0 (declaration OMA.S_mo_338876.main)
-- Credit: @MattPrig (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_338876

open Polynomial Complex
open scoped NumberTheorySymbols

/-! ### Section 1: Basic Legendre/Jacobi symbol values for primes `p ≡ 19 (mod 24)` -/

private lemma jacobi_neg_one_of_mod24 {p : ℕ} (hp24 : p % 24 = 19) : J(-1 | p) = -1 := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four (by omega)]

private lemma jacobi_two_of_mod24 {p : ℕ} (hp24 : p % 24 = 19) : J(2 | p) = -1 := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  have h1 : p % 2 ≠ 0 := by omega
  have h2 : p % 8 = 3 := by omega
  simp [h1, h2]

private lemma jacobi_three_of_mod24 {p : ℕ} (hp24 : p % 24 = 19) : J(3 | p) = -1 := by
  have h1 : J((3 : ℕ) | p) = -J((p : ℕ) | 3) :=
    jacobiSym.quadratic_reciprocity_three_mod_four (by norm_num) (by omega)
  have h2 : J((p : ℕ) | 3) = J(1 | 3) :=
    jacobiSym.mod_left' (by omega)
  simpa [jacobiSym.one_left] using h1.trans (congrArg Neg.neg h2)

private lemma jacobi_neg_two_of_mod24 {p : ℕ} (hp24 : p % 24 = 19) : J(-2 | p) = 1 := by
  have h : (-2 : ℤ) = (-1) * 2 := by norm_num
  rw [h, jacobiSym.mul_left, jacobi_neg_one_of_mod24 hp24, jacobi_two_of_mod24 hp24]
  norm_num

private lemma jacobi_six_of_mod24 {p : ℕ} (hp24 : p % 24 = 19) : J(6 | p) = 1 := by
  have h : (6 : ℤ) = 2 * 3 := by norm_num
  rw [h, jacobiSym.mul_left, jacobi_two_of_mod24 hp24, jacobi_three_of_mod24 hp24]
  norm_num

private lemma zmod_nat_ne_zero {p k : ℕ} (hp24 : p % 24 = 19) (hk0 : 0 < k) (hk19 : k < 19) :
    (k : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
  have := Nat.le_of_dvd hk0 hdvd
  omega

private lemma not_isSquare_neg_one {p : ℕ} [Fact p.Prime] (hp24 : p % 24 = 19) :
    ¬ IsSquare (-1 : ZMod p) := by
  simpa using (ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := -1) (p := p)).mp (jacobi_neg_one_of_mod24 hp24)

private lemma not_isSquare_two {p : ℕ} [Fact p.Prime] (hp24 : p % 24 = 19) :
    ¬ IsSquare (2 : ZMod p) := by
  simpa using (ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := 2) (p := p)).mp (jacobi_two_of_mod24 hp24)

private lemma not_isSquare_three {p : ℕ} [Fact p.Prime] (hp24 : p % 24 = 19) :
    ¬ IsSquare (3 : ZMod p) := by
  simpa using (ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := 3) (p := p)).mp (jacobi_three_of_mod24 hp24)

private lemma isSquare_mul_of_nonsquare {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) :
    IsSquare (a * b) := by
  have h1 : legendreSym p a.val = -1 :=
    (legendreSym.eq_neg_one_iff p).mpr (by simpa [ZMod.natCast_zmod_val] using hna)
  have h2 : legendreSym p b.val = -1 :=
    (legendreSym.eq_neg_one_iff p).mpr (by simpa [ZMod.natCast_zmod_val] using hnb)
  have h3 : legendreSym p ((a.val : ℤ) * (b.val : ℤ)) = 1 := by
    rw [legendreSym.mul, h1, h2]; norm_num
  have hne : (((a.val : ℤ) * (b.val : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    push_cast; simp [mul_ne_zero ha hb]
  have h4 := (legendreSym.eq_one_iff p hne).mp h3
  simpa [ZMod.natCast_zmod_val] using h4

private lemma isSquare_inv_iff {p : ℕ} [Fact p.Prime] {a : ZMod p} :
    IsSquare a⁻¹ ↔ IsSquare a :=
  ⟨fun ⟨b, hb⟩ => ⟨b⁻¹, by rw [← mul_inv, ← hb, inv_inv]⟩,
   fun ⟨b, hb⟩ => ⟨b⁻¹, by rw [← mul_inv, ← hb]⟩⟩

private lemma not_isSquare_mul_of_square_nonsquare {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ≠ 0) (hsa : IsSquare a) (hnb : ¬ IsSquare b) :
    ¬ IsSquare (a * b) := by
  rintro ⟨c, hc⟩
  rcases hsa with ⟨d, rfl⟩
  have hd : d ≠ 0 := by intro h0; subst h0; simp at ha
  apply hnb
  refine ⟨c / d, ?_⟩
  field_simp [hd]
  linear_combination hc

/-! ### Section 2: Thue's pigeonhole lemma for `p = u^2 + 18 * w^2` -/

private lemma exists_u_w_rep {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    ∃ u w : ℕ, 0 < u ∧ 0 < w ∧ Odd u ∧ Odd w ∧ p = u ^ 2 + 18 * w ^ 2 := by
  have hsq : IsSquare (-2 : ZMod p) := by
    have := ZMod.isSquare_of_jacobiSym_eq_one (a := -2) (p := p) (jacobi_neg_two_of_mod24 hp24)
    simpa using this
  obtain ⟨t, ht⟩ := hsq
  have ht2 : t ^ 2 = -2 := by rw [sq, ← ht]
  let m := Nat.sqrt p
  have hmp : m ^ 2 < p := by
    have hle : m ^ 2 ≤ p := by simpa [sq] using Nat.sqrt_le p
    refine lt_of_le_of_ne hle ?_
    intro heq
    have h1 : m ∣ p := ⟨m, by linarith⟩
    rcases hp.out.eq_one_or_self_of_dvd m h1 with hm1 | hmp'
    · rw [hm1] at heq; omega
    · nlinarith [hp.out.two_le]
  have hpm : p < (m + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt p
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p :=
    fun ab => (ab.1.val : ZMod p) + t * (ab.2.val : ZMod p)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    simpa [sq] using hpm
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let U : ℤ := (a₁.val : ℤ) - (a₂.val : ℤ)
  let V : ℤ := (b₁.val : ℤ) - (b₂.val : ℤ)
  have hUV_ne : U ≠ 0 ∨ V ≠ 0 := by
    by_contra h
    push Not at h
    have hU0 : a₁.val = a₂.val := by
      have : (a₁.val : ℤ) - (a₂.val : ℤ) = 0 := h.1
      omega
    have hV0 : b₁.val = b₂.val := by
      have : (b₁.val : ℤ) - (b₂.val : ℤ) = 0 := h.2
      omega
    exact hne (Prod.ext (Fin.ext hU0) (Fin.ext hV0))
  have hU_lt : U ^ 2 < (p : ℤ) := by
    have h1 : |U| ≤ (m : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    have h2 : U ^ 2 ≤ (m : ℤ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg U]
    have h3 : (m : ℤ) ^ 2 < (p : ℤ) := by exact_mod_cast hmp
    linarith
  have hV_lt : V ^ 2 < (p : ℤ) := by
    have h1 : |V| ≤ (m : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    have h2 : V ^ 2 ≤ (m : ℤ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg V]
    have h3 : (m : ℤ) ^ 2 < (p : ℤ) := by exact_mod_cast hmp
    linarith
  have hmod : ((U ^ 2 + 2 * V ^ 2 : ℤ) : ZMod p) = 0 := by
    have h1 : (U : ZMod p) + t * (V : ZMod p) = 0 := by
      dsimp only [f] at heq
      have hcast : (U : ZMod p) = (a₁.val : ZMod p) - (a₂.val : ZMod p) := by simp [U]
      have hcast2 : (V : ZMod p) = (b₁.val : ZMod p) - (b₂.val : ZMod p) := by simp [V]
      rw [hcast, hcast2]
      linear_combination heq
    have h2 : (U : ZMod p) = -(t * (V : ZMod p)) := eq_neg_of_add_eq_zero_left h1
    push_cast
    rw [h2]
    linear_combination (V : ZMod p) ^ 2 * ht2
  have hdvd : (p : ℤ) ∣ U ^ 2 + 2 * V ^ 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < U ^ 2 + 2 * V ^ 2 := by
    rcases hUV_ne with hU | hV
    · positivity
    · positivity
  have hk_range : k = 1 ∨ k = 2 := by
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.out.pos
    have hlt3 : U ^ 2 + 2 * V ^ 2 < 3 * (p : ℤ) := by linarith
    have hk1 : 0 < k := by nlinarith
    have hk3 : k < 3 := by nlinarith
    omega
  have huv_nat : ∃ u v : ℕ, p = u ^ 2 + 2 * v ^ 2 := by
    rcases hk_range with rfl | rfl
    · refine ⟨U.natAbs, V.natAbs, ?_⟩
      zify
      simpa [sq_abs] using hk.symm
    · have hUeven : (2 : ℤ) ∣ U := by
        have h2 : (2 : ℤ) ∣ U ^ 2 := ⟨p - V ^ 2, by linarith⟩
        exact Int.prime_two.dvd_of_dvd_pow h2
      obtain ⟨U', hU'⟩ := hUeven
      refine ⟨V.natAbs, U'.natAbs, ?_⟩
      zify
      have : (p : ℤ) = V ^ 2 + 2 * U' ^ 2 := by rw [hU'] at hk; linarith
      simpa [sq_abs] using this
  obtain ⟨u, v, hpuv⟩ := huv_nat
  have hv3 : 3 ∣ v := by
    have h1 : (u ^ 2 + 2 * v ^ 2) % 3 = 1 := by omega
    have hu3 : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    have hv3' : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
    have hsq3 : ∀ n : ℕ, n ^ 2 % 3 = (n % 3) ^ 2 % 3 := fun n => by
      rw [sq, sq, Nat.mul_mod]
    have : (u ^ 2 % 3 + 2 * (v ^ 2 % 3)) % 3 = 1 := by
      have := h1
      rw [Nat.add_mod, Nat.mul_mod] at this ⊢
      simpa using this
    rw [hsq3 u, hsq3 v] at this
    rcases hu3 with h | h | h <;> rcases hv3' with h' | h' | h' <;> simp [h, h'] at this
    · exact Nat.dvd_of_mod_eq_zero h'
    · exact Nat.dvd_of_mod_eq_zero h'
  obtain ⟨w, rfl⟩ := hv3
  have hpeq : p = u ^ 2 + 18 * w ^ 2 := by linarith
  have hu_pos : 0 < u := by
    by_contra h0
    have : u = 0 := by omega
    subst this
    omega
  have hw_pos : 0 < w := by
    by_contra h0
    have : w = 0 := by omega
    subst this
    have hp_sq : p = u ^ 2 := by linarith
    have h1 : u ∣ p := ⟨u, by linarith⟩
    rcases hp.out.eq_one_or_self_of_dvd u h1 with hu1 | hup
    · rw [hu1] at hp_sq; omega
    · nlinarith [hp.out.two_le]
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    by_contra h
    have h2 : u % 2 = 0 := by omega
    have : u ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h2]
    omega
  have hw_odd : Odd w := by
    rw [Nat.odd_iff]
    have hu8 : u ^ 2 % 8 = 1 := by
      obtain ⟨k, rfl⟩ := hu_odd
      have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
      have h8 : (2 * k + 1) ^ 2 = 8 * j + 1 := by linarith
      omega
    by_contra h
    have h2 : w % 2 = 0 := by omega
    obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero h2
    have : (18 * (2 * j) ^ 2) % 8 = 0 := by
      have : 18 * (2 * j) ^ 2 = 8 * (9 * j ^ 2) := by ring
      omega
    omega
  exact ⟨u, w, hu_pos, hw_pos, hu_odd, hw_odd, hpeq⟩

/-! ### Section 3: Elementary `ℤ` reciprocity for `legendreSym p (2 + s) = - (-1)^x` -/

private lemma legendre_two_add_s_eq_neg_two_add_t {p : ℕ} [hp : Fact p.Prime]
    (hp24 : p % 24 = 19) {s t : ZMod p} (hs : s ^ 2 = 6) (ht : t ^ 2 = -2) :
    legendreSym p (2 + s).val = - legendreSym p (2 + t).val := by
  have hp2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 2) hp24 (by norm_num) (by norm_num)
  have hp4 : (4 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 4) hp24 (by norm_num) (by norm_num)
  have hp6 : (6 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 6) hp24 (by norm_num) (by norm_num)
  have h2s_ne : (2 + s : ZMod p) ≠ 0 := by
    intro h
    have : (2 : ZMod p) = 0 := by linear_combination -hs + (s - 2) * h
    exact hp2 this
  have h2t_ne : (2 + t : ZMod p) ≠ 0 := by
    intro h
    have : (6 : ZMod p) = 0 := by linear_combination ht - (t - 2) * h
    exact hp6 this
  have hiff : IsSquare (2 + s : ZMod p) ↔ IsSquare (2 * (2 + t) : ZMod p) := by
    constructor
    · rintro ⟨α, hα⟩
      have hα2 : α ^ 2 = 2 + s := by rw [sq, ← hα]
      have hα_ne : α ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hα2; exact h2s_ne hα2.symm
      refine ⟨α + t / α, ?_⟩
      rw [← sq]
      have h1 : (2 + s) * (2 - s) = -2 := by linear_combination -hs
      have h2 : t ^ 2 / α ^ 2 = 2 - s := by
        rw [ht, hα2, div_eq_iff h2s_ne]
        linear_combination -h1
      calc
        2 * (2 + t) = (2 + s) + (2 - s) + 2 * t := by ring
        _ = α ^ 2 + t ^ 2 / α ^ 2 + 2 * (α * (t / α)) := by
          rw [h2, hα2, mul_div_cancel₀ _ hα_ne]
        _ = (α + t / α) ^ 2 := by field_simp [hα_ne]; ring
    · rintro ⟨γ, hγ⟩
      have hγ2 : γ ^ 2 = 2 * (2 + t) := by rw [sq, ← hγ]
      have hγ_ne : γ ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hγ2
        exact mul_ne_zero hp2 h2t_ne hγ2.symm
      refine ⟨(γ + 2 * s / γ) / 2, ?_⟩
      rw [← sq]
      have h1 : (2 * (2 + t)) * (2 * (2 - t)) = (2 * s) ^ 2 := by
        linear_combination -4 * ht - 4 * hs
      have h2 : (2 * s) ^ 2 / γ ^ 2 = 2 * (2 - t) := by
        rw [hγ2, div_eq_iff (mul_ne_zero hp2 h2t_ne)]
        linear_combination -h1
      calc
        2 + s = (2 * (2 + t) + 4 * s + 2 * (2 - t)) / 4 := by
          field_simp [hp4]; ring
        _ = (γ ^ 2 + 4 * s + (2 * s) ^ 2 / γ ^ 2) / 4 := by
          rw [h2, hγ2]
        _ = ((γ + 2 * s / γ) / 2) ^ 2 := by
          field_simp [hp2, hp4, hγ_ne]; ring
  have hcast_s : ((2 + s).val : ZMod p) = 2 + s := ZMod.natCast_zmod_val _
  have hcast_t : ((2 + t).val : ZMod p) = 2 + t := ZMod.natCast_zmod_val _
  have hleg2 : legendreSym p 2 = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact jacobi_two_of_mod24 hp24
  have h2t_cast : ((2 * (2 + t).val : ℤ) : ZMod p) = 2 * (2 + t) := by
    push_cast; rw [hcast_t]
  have hs_ne0 : ((2 + s).val : ZMod p) ≠ 0 := by rwa [hcast_s]
  by_cases hsq : IsSquare (2 + s : ZMod p)
  · have h1 : legendreSym p (2 + s).val = 1 :=
      (legendreSym.eq_one_iff p (by simpa using hs_ne0)).mpr (by simpa [hcast_s] using hsq)
    have hsq' : IsSquare (2 * (2 + t) : ZMod p) := hiff.mp hsq
    have h2 : legendreSym p (2 * (2 + t).val) = 1 := by
      refine (legendreSym.eq_one_iff p ?_).mpr ?_
      · simpa [h2t_cast] using mul_ne_zero hp2 h2t_ne
      · simpa [h2t_cast] using hsq'
    rw [legendreSym.mul, hleg2] at h2
    linarith
  · have h1 : legendreSym p (2 + s).val = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr (by simpa [hcast_s] using hsq)
    have hsq' : ¬ IsSquare (2 * (2 + t) : ZMod p) := mt hiff.mpr hsq
    have h2 : legendreSym p (2 * (2 + t).val) = -1 := by
      refine (legendreSym.eq_neg_one_iff p).mpr ?_
      simpa [h2t_cast] using hsq'
    rw [legendreSym.mul, hleg2] at h2
    linarith

private lemma chi8_shift_nat {a b : ℕ} (ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7)
    (hb : b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) :
    (if b % 4 = 1 then (1 : ℤ) else -1) *
      (if (a + 6 * b) % 8 = 1 ∨ (a + 6 * b) % 8 = 7 then 1 else -1) =
    (if a % 4 = 1 then 1 else -1) *
      (if a = 1 ∨ a = 7 then 1 else -1) := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> norm_num

private lemma odd_two_jacobi_shift {u w : ℕ} (hu : Odd u) (hw : Odd w) :
    (-1 : ℤ) ^ (w / 2) * J(2 | u + 6 * w) = (-1 : ℤ) ^ (u / 2) * J(2 | u) := by
  have hodd : Odd (u + 6 * w) := by
    obtain ⟨a, rfl⟩ := hu; exact ⟨a + 3 * w, by ring⟩
  rw [jacobiSym.at_two hodd, jacobiSym.at_two hu,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight]
  have hpow : ∀ n : ℕ, Odd n → (-1 : ℤ) ^ (n / 2) = if n % 4 = 1 then 1 else -1 := by
    intro n hn
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hn) with h | h
    · rw [if_pos h]
      exact Even.neg_one_pow ⟨n / 4, by omega⟩
    · rw [if_neg (by omega)]
      exact Odd.neg_one_pow ⟨n / 4, by omega⟩
  rw [hpow w hw, hpow u hu]
  have h1 : (u + 6 * w) % 2 ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
  have h2 : u % 2 ≠ 0 := by have := Nat.odd_iff.mp hu; omega
  rw [if_neg h1, if_neg h2]
  have hmod1 : (u + 6 * w) % 8 = (u % 8 + 6 * (w % 8)) % 8 := by omega
  have hmod2 : w % 4 = (w % 8) % 4 := by omega
  have hmod3 : u % 4 = (u % 8) % 4 := by omega
  rw [hmod1, hmod2, hmod3]
  have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by have := Nat.odd_iff.mp hu; omega
  have hw8 : w % 8 = 1 ∨ w % 8 = 3 ∨ w % 8 = 5 ∨ w % 8 = 7 := by have := Nat.odd_iff.mp hw; omega
  exact chi8_shift_nat hu8 hw8

private lemma neg_legendre_two_add_t_eq_jacobi_six_u {p u w : ℕ} [hp : Fact p.Prime]
    (hp24 : p % 24 = 19) (hu_pos : 0 < u) (hw_pos : 0 < w) (hu_odd : Odd u) (hw_odd : Odd w)
    (hp_eq : p = u ^ 2 + 18 * w ^ 2) :
    let t : ZMod p := (u : ZMod p) / (3 * w : ZMod p);
    - legendreSym p (2 + t).val = J(6 | u) := by
  intro t
  have hw_lt : w < p := by nlinarith
  have hu_lt : u < p := by nlinarith
  have h3_ne : (3 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 3) hp24 (by norm_num) (by norm_num)
  have hw_ne : (w : ZMod p) ≠ 0 := by
    intro h; have : p ∣ w := (ZMod.natCast_eq_zero_iff w p).mp h
    exact absurd (Nat.le_of_dvd hw_pos this) (not_le.mpr hw_lt)
  have h2t_eq : (2 + t : ZMod p) * (3 * w : ZMod p) = ((u + 6 * w : ℕ) : ZMod p) := by
    dsimp only [t]
    push_cast
    field_simp [h3_ne, hw_ne]
    ring
  have hleg_mul : legendreSym p (2 + t).val * legendreSym p (3 * w : ℕ) =
      legendreSym p (u + 6 * w : ℕ) := by
    rw [← legendreSym.mul]
    have hcast : (((2 + t).val * (3 * w : ℕ) : ℤ) : ZMod p) = ((u + 6 * w : ℕ) : ZMod p) := by
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      simpa using h2t_eq
    simpa only [legendreSym, Int.cast_natCast] using congrArg (quadraticChar (ZMod p)) hcast
  have hcop_uw : Nat.Coprime u w := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    set g := Nat.gcd u w
    have hgu : g ∣ u := Nat.gcd_dvd_left u w
    have hgw : g ∣ w := Nat.gcd_dvd_right u w
    have hgp : g ∣ p := by
      rw [hp_eq]
      exact dvd_add (dvd_pow hgu two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow hgw two_ne_zero) 18)
    rcases hp.out.eq_one_or_self_of_dvd g hgp with h1 | h2
    · exact h1
    · exfalso; exact absurd (Nat.le_of_dvd hw_pos (h2 ▸ hgw)) (not_le.mpr hw_lt)
  have hnot3u : ¬ 3 ∣ u := by
    intro h3u
    have h3p : 3 ∣ p := by
      rw [hp_eq]
      exact dvd_add (dvd_pow h3u two_ne_zero) (dvd_mul_of_dvd_left (by decide : 3 ∣ 18) _)
    omega
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hM_odd : Odd (u + 6 * w) := by
    obtain ⟨a, rfl⟩ := hu_odd; exact ⟨a + 3 * w, by ring⟩
  have hcop_3w_M : Int.gcd (3 * (w : ℤ)) (u + 6 * w) = 1 := by
    have h1 : Nat.Coprime (3 * w) (u + 6 * w) := by
      refine Nat.Coprime.mul_left ?_ ?_
      · refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr ?_
        intro h
        apply hnot3u
        have : 3 ∣ 6 * w := dvd_mul_of_dvd_left (by decide) w
        exact (Nat.dvd_add_left this).mp h
      · have : Nat.Coprime w u := hcop_uw.symm
        simpa [mul_comm 6 w] using (Nat.coprime_add_mul_left_right w u 6).mpr this
    exact_mod_cast h1
  have hleg_3w : legendreSym p (3 * w : ℕ) = - (-1 : ℤ) ^ (w / 2) := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    push_cast
    rw [jacobiSym.mul_left, jacobi_three_of_mod24 hp24]
    have hqr : J((w : ℕ) | p) = (-1 : ℤ) ^ (w / 2 * (p / 2)) * J((p : ℕ) | w) :=
      jacobiSym.quadratic_reciprocity hw_odd hp_odd
    have hp2_odd : Odd (p / 2) := ⟨p / 4, by omega⟩
    have hpow_w : (-1 : ℤ) ^ (w / 2 * (p / 2)) = (-1 : ℤ) ^ (w / 2) := by
      rw [mul_comm, pow_mul, hp2_odd.neg_one_pow]
    have hmod_w : J((p : ℕ) | w) = J((u : ℤ) ^ 2 | w) := by
      apply jacobiSym.mod_left'
      have : (p : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) * (18 * (w : ℤ)) := by
        exact_mod_cast (show p = u ^ 2 + w * (18 * w) by linarith)
      rw [this, Int.add_mul_emod_self_left]
    have hsq_w : J((u : ℤ) ^ 2 | w) = 1 := jacobiSym.sq_one' (by exact_mod_cast hcop_uw)
    rw [hqr, hpow_w, hmod_w, hsq_w]
    ring
  have hleg_M : legendreSym p (u + 6 * w : ℕ) =
      - (-1 : ℤ) ^ (u / 2) * J(2 | u + 6 * w) * J(3 | u + 6 * w) := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    set M := u + 6 * w
    have hqr : J((M : ℕ) | p) = (-1 : ℤ) ^ (M / 2 * (p / 2)) * J((p : ℕ) | M) :=
      jacobiSym.quadratic_reciprocity hM_odd hp_odd
    have hp2_odd : Odd (p / 2) := ⟨p / 4, by omega⟩
    have hM2 : M / 2 = u / 2 + 3 * w := by omega
    have hpow_M : (-1 : ℤ) ^ (M / 2 * (p / 2)) = - (-1 : ℤ) ^ (u / 2) := by
      rw [mul_comm, pow_mul, hp2_odd.neg_one_pow, hM2, pow_add]
      have h3w_odd : Odd (3 * w) := Odd.mul (by decide) hw_odd
      rw [h3w_odd.neg_one_pow]; ring
    have hmod_M : J((p : ℕ) | M) = J(6 * (3 * (w : ℤ)) ^ 2 | M) := by
      apply jacobiSym.mod_left'
      have : (p : ℤ) = 6 * (3 * (w : ℤ)) ^ 2 + (M : ℤ) * ((M : ℤ) - 12 * (w : ℤ)) := by
        have hMcast : (M : ℤ) = (u : ℤ) + 6 * (w : ℤ) := by exact_mod_cast rfl
        have hpcast : (p : ℤ) = (u : ℤ) ^ 2 + 18 * (w : ℤ) ^ 2 := by exact_mod_cast hp_eq
        rw [hMcast, hpcast]; ring
      rw [this, Int.add_mul_emod_self_left]
    have hJ6M : J(6 * (3 * (w : ℤ)) ^ 2 | M) = J(2 | M) * J(3 | M) := by
      rw [jacobiSym.mul_left, jacobiSym.sq_one' hcop_3w_M, mul_one,
          show (6 : ℤ) = 2 * 3 by norm_num, jacobiSym.mul_left]
    rw [hqr, hpow_M, hmod_M, hJ6M]
    ring
  have hJ3M : J(3 | u + 6 * w) = - (-1 : ℤ) ^ (u / 2) * J((u : ℕ) | 3) := by
    set M := u + 6 * w
    have hqr : J((3 : ℕ) | M) = (-1 : ℤ) ^ (3 / 2 * (M / 2)) * J((M : ℕ) | 3) :=
      jacobiSym.quadratic_reciprocity (by decide) hM_odd
    have hM2 : M / 2 = u / 2 + 3 * w := by omega
    have h3w_odd : Odd (3 * w) := Odd.mul (by decide) hw_odd
    have hpow : (-1 : ℤ) ^ (3 / 2 * (M / 2)) = - (-1 : ℤ) ^ (u / 2) := by
      rw [show (3 / 2 : ℕ) = 1 by norm_num, one_mul, hM2, pow_add, h3w_odd.neg_one_pow]; ring
    have hmod : J((M : ℕ) | 3) = J((u : ℕ) | 3) :=
      jacobiSym.mod_left' (by omega)
    rw [hpow, hmod] at hqr
    simpa [neg_mul] using hqr
  have hJ6u : J(6 | u) = (-1 : ℤ) ^ (u / 2) * J(2 | u) * J((u : ℕ) | 3) := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num, jacobiSym.mul_left]
    have hqr : J((3 : ℕ) | u) = (-1 : ℤ) ^ (3 / 2 * (u / 2)) * J((u : ℕ) | 3) :=
      jacobiSym.quadratic_reciprocity (by decide) hu_odd
    rw [show (3 / 2 : ℕ) = 1 by norm_num, one_mul] at hqr
    change J(2 | u) * J((3 : ℕ) | u) = _
    rw [hqr]; ring
  have hsq_u2 : (-1 : ℤ) ^ (u / 2) * (-1 : ℤ) ^ (u / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsq_w2 : (-1 : ℤ) ^ (w / 2) * (-1 : ℤ) ^ (w / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hshift := odd_two_jacobi_shift hu_odd hw_odd
  rw [hleg_3w, hleg_M, hJ3M] at hleg_mul
  have hstep : - legendreSym p (2 + t).val =
      (-1 : ℤ) ^ (w / 2) * J(2 | u + 6 * w) * J((u : ℕ) | 3) := by
    have h1 : legendreSym p (2 + t).val * (- (-1 : ℤ) ^ (w / 2)) =
        J(2 | u + 6 * w) * J((u : ℕ) | 3) := by
      rw [hleg_mul]
      calc -(-1 : ℤ) ^ (u / 2) * J(2 | u + 6 * w) * (-(-1 : ℤ) ^ (u / 2) * J((u : ℕ) | 3))
          = ((-1 : ℤ) ^ (u / 2) * (-1 : ℤ) ^ (u / 2)) * (J(2 | u + 6 * w) * J((u : ℕ) | 3)) := by ring
        _ = 1 * (J(2 | u + 6 * w) * J((u : ℕ) | 3)) := by rw [hsq_u2]
        _ = J(2 | u + 6 * w) * J((u : ℕ) | 3) := one_mul _
    calc - legendreSym p (2 + t).val
        = ((-1 : ℤ) ^ (w / 2) * (-1 : ℤ) ^ (w / 2)) * (- legendreSym p (2 + t).val) := by rw [hsq_w2, one_mul]
      _ = (-1 : ℤ) ^ (w / 2) * (legendreSym p (2 + t).val * (- (-1 : ℤ) ^ (w / 2))) := by ring
      _ = (-1 : ℤ) ^ (w / 2) * (J(2 | u + 6 * w) * J((u : ℕ) | 3)) := by rw [h1]
      _ = (-1 : ℤ) ^ (w / 2) * J(2 | u + 6 * w) * J((u : ℕ) | 3) := by ring
  rw [hstep, hshift, hJ6u]

private lemma jacobi_three_shift_neg {u x : ℕ} {ε : ℤ} (hu_odd : Odd u) (hnot3u : ¬ 3 ∣ u)
    (heps : ε = 1 ∨ ε = -1) (hnot3Z : ¬ (3 : ℤ) ∣ ((u : ℤ) + 4 * ε * (x : ℤ)))
    (h3B : (3 : ℤ) ∣ ((u : ℤ) - 4 * ε * (x : ℤ))) :
    J(3 | ((u : ℤ) + 4 * ε * (x : ℤ)).natAbs) = - J(3 | u) := by
  set Z : ℤ := (u : ℤ) + 4 * ε * (x : ℤ)
  set A : ℕ := Z.natAbs
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu_odd
  have hZodd : Z % 2 = 1 := by rcases heps with rfl | rfl <;> omega
  have hA_odd : Odd A := by
    rw [Nat.odd_iff]
    rcases le_or_gt 0 Z with hZ | hZ
    · have : (A : ℤ) = Z := Int.natAbs_of_nonneg hZ; omega
    · have : (A : ℤ) = -Z := Int.ofNat_natAbs_of_nonpos hZ.le; omega
  have hqrA : J((3 : ℕ) | A) = (-1 : ℤ) ^ (A / 2) * J((A : ℕ) | 3) := by
    have := jacobiSym.quadratic_reciprocity (a := 3) (b := A) (by decide) hA_odd
    simpa [show (3 / 2 : ℕ) = 1 by norm_num] using this
  have hqru : J((3 : ℕ) | u) = (-1 : ℤ) ^ (u / 2) * J((u : ℕ) | 3) := by
    have := jacobiSym.quadratic_reciprocity (a := 3) (b := u) (by decide) hu_odd
    simpa [show (3 / 2 : ℕ) = 1 by norm_num] using this
  have hpow : ∀ n : ℕ, Odd n → (-1 : ℤ) ^ (n / 2) = if n % 4 = 1 then 1 else -1 := by
    intro n hn
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hn) with h | h
    · rw [if_pos h]; exact Even.neg_one_pow ⟨n / 4, by omega⟩
    · rw [if_neg (by omega)]; exact Odd.neg_one_pow ⟨n / 4, by omega⟩
  change J((3 : ℕ) | A) = - J((3 : ℕ) | u)
  rw [hqrA, hqru, hpow A hA_odd, hpow u hu_odd]
  have hu3 : u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hu4 : u % 4 = 1 ∨ u % 4 = 3 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hu_odd)
  have hZ3 : Z % 3 = (2 * (u : ℤ)) % 3 := by
    rcases heps with rfl | rfl <;> omega
  have hJ23 : J(2 | 3) = -1 := by
    rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]; norm_num
  rcases le_or_gt 0 Z with hZ | hZ
  · have hAZ : (A : ℤ) = Z := Int.natAbs_of_nonneg hZ
    have hA4 : A % 4 = u % 4 := by rcases heps with rfl | rfl <;> omega
    have hA3 : A % 3 = (2 * u) % 3 := by omega
    rw [hA4]
    rcases hu3 with hu3 | hu3
    · have hJA3 : J((A : ℕ) | 3) = -1 := by
        rw [jacobiSym.mod_left' (a₂ := 2) (by omega)]; exact hJ23
      have hJu3 : J((u : ℕ) | 3) = 1 := by
        rw [jacobiSym.mod_left' (a₂ := 1) (by omega)]; exact jacobiSym.one_left 3
      rw [hJA3, hJu3]; ring
    · have hJA3 : J((A : ℕ) | 3) = 1 := by
        rw [jacobiSym.mod_left' (a₂ := 1) (by omega)]; exact jacobiSym.one_left 3
      have hJu3 : J((u : ℕ) | 3) = -1 := by
        rw [jacobiSym.mod_left' (a₂ := 2) (by omega)]; exact hJ23
      rw [hJA3, hJu3]; ring
  · have hAZ : (A : ℤ) = -Z := Int.ofNat_natAbs_of_nonpos hZ.le
    have hA3 : A % 3 = u % 3 := by omega
    have hJA3 : J((A : ℕ) | 3) = J((u : ℕ) | 3) := jacobiSym.mod_left' (by omega)
    rw [hJA3]
    rcases hu4 with hu4 | hu4
    · have hA4 : A % 4 = 3 := by rcases heps with rfl | rfl <;> omega
      simp [hu4, hA4]
    · have hA4 : A % 4 = 1 := by rcases heps with rfl | rfl <;> omega
      simp [hu4, hA4]

private lemma jacobi_two_shift_x {u x : ℕ} {ε : ℤ} (hu_odd : Odd u) (heps : ε = 1 ∨ ε = -1) :
    J(2 | ((u : ℤ) + 4 * ε * (x : ℤ)).natAbs) = (-1 : ℤ) ^ x * J(2 | u) := by
  set Z : ℤ := (u : ℤ) + 4 * ε * (x : ℤ)
  set A : ℕ := Z.natAbs
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu_odd
  have hZodd : Z % 2 = 1 := by rcases heps with rfl | rfl <;> omega
  have hA_odd : Odd A := by
    rw [Nat.odd_iff]
    rcases le_or_gt 0 Z with hZ | hZ
    · have : (A : ℤ) = Z := Int.natAbs_of_nonneg hZ; omega
    · have : (A : ℤ) = -Z := Int.ofNat_natAbs_of_nonpos hZ.le; omega
  rw [jacobiSym.at_two hA_odd, jacobiSym.at_two hu_odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight]
  have hA2 : A % 2 ≠ 0 := by have := Nat.odd_iff.mp hA_odd; omega
  have hu2' : u % 2 ≠ 0 := by omega
  rw [if_neg hA2, if_neg hu2']
  have hx_par : (-1 : ℤ) ^ x = if x % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [if_pos (by omega), show k + k = 2 * k by ring, pow_mul]; norm_num
    · rw [if_neg (by omega), pow_add, pow_mul]; norm_num
  rw [hx_par]
  have hZ8 : Z % 8 = ((u : ℤ) + 4 * (x : ℤ)) % 8 := by
    rcases heps with rfl | rfl <;> omega
  have hA8_cases : A % 8 = (u % 8 + 4 * (x % 2)) % 8 ∨
      A % 8 = (8 - (u % 8 + 4 * (x % 2)) % 8) % 8 := by
    rcases le_or_gt 0 Z with hZ | hZ
    · left; have : (A : ℤ) = Z := Int.natAbs_of_nonneg hZ; omega
    · right; have : (A : ℤ) = -Z := Int.ofNat_natAbs_of_nonpos hZ.le; omega
  have hfin1 : ∀ a b : ℕ, (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) → (b = 0 ∨ b = 1) →
      (if (a + 4 * b) % 8 = 1 ∨ (a + 4 * b) % 8 = 7 then (1 : ℤ) else -1) =
      (if b = 0 then 1 else -1) * (if a = 1 ∨ a = 7 then 1 else -1) := by
    intro a b ha hb; rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have hfin2 : ∀ a b : ℕ, (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) → (b = 0 ∨ b = 1) →
      (if (8 - (a + 4 * b) % 8) % 8 = 1 ∨ (8 - (a + 4 * b) % 8) % 8 = 7 then (1 : ℤ) else -1) =
      (if b = 0 then 1 else -1) * (if a = 1 ∨ a = 7 then 1 else -1) := by
    intro a b ha hb; rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  have hu8 : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hA8_cases with hA8 | hA8
  · rw [hA8]; exact hfin1 (u % 8) (x % 2) hu8 hx2
  · rw [hA8]; exact hfin2 (u % 8) (x % 2) hu8 hx2

private lemma jacobi_six_u_eq_neg_neg_one_pow_x {p u w x y : ℕ} [hp : Fact p.Prime]
    (hp24 : p % 24 = 19) (hu_pos : 0 < u) (hw_pos : 0 < w) (hu_odd : Odd u) (hw_odd : Odd w)
    (hx_pos : 0 < x) (hy_pos : 0 < y)
    (hpuw : p = u ^ 2 + 18 * w ^ 2) (hpxy : p = 16 * x ^ 2 + 3 * y ^ 2) :
    J(6 | u) = - (-1 : ℤ) ^ x := by
  have hnot3u : ¬ 3 ∣ u := by
    intro h3u
    have h3p : 3 ∣ p := by
      rw [hpuw]
      exact dvd_add (dvd_pow h3u two_ne_zero) (dvd_mul_of_dvd_left (by decide : 3 ∣ 18) _)
    omega
  have hnot3x : ¬ 3 ∣ x := by
    intro h3x
    have h3p : 3 ∣ p := by
      rw [hpxy]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_pow h3x two_ne_zero) 16) (dvd_mul_right 3 _)
    omega
  have hw_lt : w < p := by nlinarith
  -- Choose ε ∈ {1, -1} so that 3 ∤ (u + 4 * ε * x) and 3 ∣ (u - 4 * ε * x)
  have hex_eps : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ¬ (3 : ℤ) ∣ ((u : ℤ) + 4 * ε * (x : ℤ)) ∧
      (3 : ℤ) ∣ ((u : ℤ) - 4 * ε * (x : ℤ)) := by
    have hu3 : u % 3 = 1 ∨ u % 3 = 2 := by omega
    have hx3 : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hu3 with hu3 | hu3 <;> rcases hx3 with hx3 | hx3
    · exact ⟨1, Or.inl rfl, by omega, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega, by omega⟩
    · exact ⟨1, Or.inl rfl, by omega, by omega⟩
  obtain ⟨ε, heps, hnot3Z, h3B⟩ := hex_eps
  set Z : ℤ := (u : ℤ) + 4 * ε * (x : ℤ)
  obtain ⟨B, hB⟩ := h3B
  have hdiff : ((u : ℤ) + 4 * ε * (x : ℤ)) * ((u : ℤ) - 4 * ε * (x : ℤ)) =
      3 * ((y : ℤ) ^ 2 - 6 * (w : ℤ) ^ 2) := by
    have hε2 : ε ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
    have h1 : (u : ℤ) ^ 2 + 18 * (w : ℤ) ^ 2 = 16 * (x : ℤ) ^ 2 + 3 * (y : ℤ) ^ 2 := by
      exact_mod_cast (hpuw.symm.trans hpxy)
    linear_combination h1 - 16 * (x : ℤ) ^ 2 * hε2
  have hZB : Z * B = (y : ℤ) ^ 2 - 6 * (w : ℤ) ^ 2 := by
    have : 3 * (Z * B) = 3 * ((y : ℤ) ^ 2 - 6 * (w : ℤ) ^ 2) := by
      calc 3 * (Z * B) = Z * (3 * B) := by ring
        _ = Z * ((u : ℤ) - 4 * ε * (x : ℤ)) := by rw [← hB]
        _ = 3 * ((y : ℤ) ^ 2 - 6 * (w : ℤ) ^ 2) := hdiff
    linarith
  set A : ℕ := Z.natAbs
  have hA_odd : Odd A := by
    have hu2 : u % 2 = 1 := Nat.odd_iff.mp hu_odd
    have hZodd : Z % 2 = 1 := by
      rcases heps with rfl | rfl <;> omega
    rw [Nat.odd_iff]
    rcases le_or_gt 0 Z with hZ | hZ
    · have : (A : ℤ) = Z := Int.natAbs_of_nonneg hZ; omega
    · have : (A : ℤ) = -Z := Int.ofNat_natAbs_of_nonpos hZ.le; omega
  have hA_pos : 0 < A := hA_odd.pos
  have hnot3A : ¬ 3 ∣ A := by
    intro h
    apply hnot3Z
    have h1 : (3 : ℤ) ∣ (A : ℤ) := by exact_mod_cast h
    exact (Int.dvd_natAbs).mp h1
  -- Step 4d.1: Prove J(6 | A) = 1
  have hJA : J(6 | A) = 1 := by
    set g := Nat.gcd y w
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w hy_pos
    obtain ⟨y₁, hy₁⟩ := Nat.gcd_dvd_left y w
    obtain ⟨w₁, hw₁⟩ := Nat.gcd_dvd_right y w
    have hcop_yw : Nat.Coprime y₁ w₁ := by
      have h1 : Nat.gcd (g * y₁) (g * w₁) = g := by rw [← hy₁, ← hw₁]
      rw [Nat.gcd_mul_left] at h1
      exact Nat.coprime_iff_gcd_eq_one.mpr (by nlinarith)
    set d := Nat.gcd A g
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left g hA_pos
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right A g
    have hcop_Ad_k : Nat.Coprime (A / d) k := by
      have h1 : Nat.gcd (d * (A / d)) (d * k) = d := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left A g), ← hk]
      rw [Nat.gcd_mul_left] at h1
      exact Nat.coprime_iff_gcd_eq_one.mpr (by nlinarith)
    have hcop_d_B : Nat.Coprime d B.natAbs := by
      refine Nat.coprime_of_dvd fun q hqp hqd hqB => ?_
      have hqA : q ∣ A := dvd_trans hqd (Nat.gcd_dvd_left A g)
      have hqg : q ∣ g := dvd_trans hqd (Nat.gcd_dvd_right A g)
      have hqw : q ∣ w := dvd_trans hqg (Nat.gcd_dvd_right y w)
      have hqZ : (q : ℤ) ∣ Z := Int.dvd_natAbs.mp (by exact_mod_cast hqA)
      have hqB' : (q : ℤ) ∣ B := Int.dvd_natAbs.mp (by exact_mod_cast hqB)
      have hq2u : (q : ℤ) ∣ 2 * (u : ℤ) := by
        have : 2 * (u : ℤ) = Z + 3 * B := by
          have : (u : ℤ) - 4 * ε * (x : ℤ) = 3 * B := hB
          linarith
        rw [this]
        exact dvd_add hqZ (dvd_mul_of_dvd_right hqB' 3)
      have hq_ne2 : q ≠ 2 := hA_odd.ne_two_of_dvd_nat hqA
      have hqu : q ∣ u := by
        have hq2u' : q ∣ 2 * u := by exact_mod_cast hq2u
        exact (hqp.dvd_mul.mp hq2u').resolve_left (fun h => hq_ne2 (Nat.prime_two.eq_one_or_self_of_dvd q h |>.resolve_left hqp.ne_one))
      have hqp_dvd : q ∣ p := by
        rw [hpuw]
        exact dvd_add (dvd_pow hqu two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow hqw two_ne_zero) 18)
      rcases hp.out.eq_one_or_self_of_dvd q hqp_dvd with hq1 | hqp'
      · exact hqp.ne_one hq1
      · exact absurd (Nat.le_of_dvd hw_pos (hqp' ▸ hqw)) (not_le.mpr hw_lt)
    have hAB_eq : (A : ℤ) * B.natAbs = (g : ℤ) ^ 2 * ((y₁ : ℤ) ^ 2 - 6 * (w₁ : ℤ) ^ 2).natAbs := by
      have h1 : (Z * B).natAbs = ((y : ℤ) ^ 2 - 6 * (w : ℤ) ^ 2).natAbs := congrArg Int.natAbs hZB
      have h2 : (y : ℤ) ^ 2 - 6 * (w : ℤ) ^ 2 = (g : ℤ) ^ 2 * ((y₁ : ℤ) ^ 2 - 6 * (w₁ : ℤ) ^ 2) := by
        have hyc : (y : ℤ) = (g : ℤ) * (y₁ : ℤ) := by exact_mod_cast hy₁
        have hwc : (w : ℤ) = (g : ℤ) * (w₁ : ℤ) := by exact_mod_cast hw₁
        rw [hyc, hwc]; ring
      rw [Int.natAbs_mul, h2, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
      exact_mod_cast h1
    have hAB_nat : A * B.natAbs = g ^ 2 * ((y₁ : ℤ) ^ 2 - 6 * (w₁ : ℤ) ^ 2).natAbs := by
      exact_mod_cast hAB_eq
    have hd2_dvd_A : d ^ 2 ∣ A := by
      have h1 : d ^ 2 ∣ A * B.natAbs := by
        rw [hAB_nat]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right A g) 2) _
      exact (Nat.Coprime.pow_left 2 hcop_d_B).dvd_of_dvd_mul_right h1
    obtain ⟨M, hM⟩ := hd2_dvd_A
    have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hM; omega
    have hcop_M_k : Nat.Coprime M k := by
      have hAd : A / d = d * M := by
        rw [hM, sq, mul_assoc, Nat.mul_div_cancel_left _ hd_pos]
      rw [hAd] at hcop_Ad_k
      exact Nat.Coprime.coprime_mul_left hcop_Ad_k
    have hM_dvd : M ∣ ((y₁ : ℤ) ^ 2 - 6 * (w₁ : ℤ) ^ 2).natAbs := by
      have h1 : d ^ 2 * (M * B.natAbs) = d ^ 2 * (k ^ 2 * ((y₁ : ℤ) ^ 2 - 6 * (w₁ : ℤ) ^ 2).natAbs) := by
        have hstep1 : d ^ 2 * (M * B.natAbs) = A * B.natAbs := by rw [hM]; ring
        rw [hstep1, hAB_nat, hk]; ring
      have h2 : M * B.natAbs = k ^ 2 * ((y₁ : ℤ) ^ 2 - 6 * (w₁ : ℤ) ^ 2).natAbs :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hd_pos 2) h1
      have h3 : M ∣ k ^ 2 * ((y₁ : ℤ) ^ 2 - 6 * (w₁ : ℤ) ^ 2).natAbs := ⟨B.natAbs, h2.symm⟩
      exact (Nat.Coprime.pow_right 2 hcop_M_k).dvd_of_dvd_mul_left h3
    have hcop_6A : Int.gcd 6 A = 1 := by
      have h1 : Nat.Coprime 6 A := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num]
        exact Nat.Coprime.mul_left
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by intro h; have := Nat.odd_iff.mp hA_odd; omega))
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3A)
      exact_mod_cast h1
    have hcop_6d : Int.gcd 6 d = 1 := by
      have h1 : Nat.Coprime 6 d := Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left A g) (by exact_mod_cast hcop_6A)
      exact_mod_cast h1
    have hcop_6M : Int.gcd 6 M = 1 := by
      have h1 : Nat.Coprime 6 M := Nat.Coprime.coprime_dvd_right ⟨d ^ 2, by rw [mul_comm, ← hM]⟩ (by exact_mod_cast hcop_6A)
      exact_mod_cast h1
    have hJM : J(6 | M) = 1 := by
      rcases jacobiSym.eq_one_or_neg_one hcop_6M with h1 | hneg
      · exact h1
      · exfalso
        obtain ⟨q, hqp, hqM, hJq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hneg
        have : Fact q.Prime := ⟨hqp⟩
        have hq_dvd_int : (q : ℤ) ∣ (y₁ : ℤ) ^ 2 - 6 * (w₁ : ℤ) ^ 2 :=
          Int.dvd_natAbs.mp (by exact_mod_cast dvd_trans hqM hM_dvd)
        obtain ⟨hqy, hqw⟩ := jacobiSym.prime_dvd_of_eq_neg_one hJq hq_dvd_int
        have hqy' : q ∣ y₁ := by exact_mod_cast hqy
        have hqw' : q ∣ w₁ := by exact_mod_cast hqw
        have : q ∣ Nat.gcd y₁ w₁ := Nat.dvd_gcd hqy' hqw'
        rw [hcop_yw.gcd_eq_one] at this
        exact hqp.ne_one (Nat.eq_one_of_dvd_one this)
    rw [hM, jacobiSym.mul_right' 6 (pow_ne_zero 2 hd_pos.ne') hM_pos.ne',
        jacobiSym.pow_right, jacobiSym.sq_one hcop_6d, hJM, one_mul]
  -- Step 4d.2: Compute J(6 | A) = - (-1)^x * J(6 | u)
  have hJ2A : J(2 | A) = (-1 : ℤ) ^ x * J(2 | u) :=
    jacobi_two_shift_x hu_odd heps
  have hJ3A : J(3 | A) = - J(3 | u) :=
    jacobi_three_shift_neg hu_odd hnot3u heps hnot3Z ⟨B, hB⟩
  have hJ6A : J(6 | A) = - (-1 : ℤ) ^ x * J(6 | u) := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num, jacobiSym.mul_left, jacobiSym.mul_left, hJ2A, hJ3A]
    ring
  have hcop_6u : Int.gcd 6 u = 1 := by
    have h1 : Nat.Coprime 6 u := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_left
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by intro h; have := Nat.odd_iff.mp hu_odd; omega))
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3u)
    exact_mod_cast h1
  have hsq : J(6 | u) ^ 2 = 1 := jacobiSym.sq_one hcop_6u
  rw [hJA] at hJ6A
  linear_combination -J(6 | u) * hJ6A.symm - (-1 : ℤ) ^ x * hsq

private lemma legendre_two_add_s_eq_neg_pow_x {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19)
    {x y : ℤ} (hpxy : (p : ℤ) = (4 * x) ^ 2 + 3 * y ^ 2) {s : ZMod p} (hs : s ^ 2 = 6) :
    legendreSym p (2 + s).val = - (-1 : ℤ) ^ x.natAbs := by
  obtain ⟨u, w, hu_pos, hw_pos, hu_odd, hw_odd, hpuw⟩ := exists_u_w_rep hp24
  have hpxy_nat : p = 16 * x.natAbs ^ 2 + 3 * y.natAbs ^ 2 := by
    zify
    have : (p : ℤ) = 16 * x ^ 2 + 3 * y ^ 2 := by linear_combination hpxy
    simpa [sq_abs] using this
  have hx_pos : 0 < x.natAbs := by
    by_contra h0
    have : x.natAbs = 0 := by omega
    rw [this] at hpxy_nat
    omega
  have hy_pos : 0 < y.natAbs := by
    by_contra h0
    have : y.natAbs = 0 := by omega
    rw [this] at hpxy_nat
    omega
  let t : ZMod p := (u : ZMod p) / (3 * w : ZMod p)
  have hw_lt : w < p := by nlinarith
  have h3_ne : (3 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 3) hp24 (by norm_num) (by norm_num)
  have hw_ne : (w : ZMod p) ≠ 0 := by
    intro h; have : p ∣ w := (ZMod.natCast_eq_zero_iff w p).mp h
    exact absurd (Nat.le_of_dvd hw_pos this) (not_le.mpr hw_lt)
  have ht2 : t ^ 2 = -2 := by
    dsimp only [t]
    have hpuw' : (u : ZMod p) ^ 2 + 18 * (w : ZMod p) ^ 2 = 0 := by
      have : ((u ^ 2 + 18 * w ^ 2 : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast hpuw.symm
      rw [ZMod.natCast_self] at this
      simpa using this
    field_simp [h3_ne, hw_ne]
    linear_combination hpuw'
  rw [legendre_two_add_s_eq_neg_two_add_t hp24 hs ht2,
      neg_legendre_two_add_t_eq_jacobi_six_u hp24 hu_pos hw_pos hu_odd hw_odd hpuw,
      jacobi_six_u_eq_neg_neg_one_pow_x hp24 hu_pos hw_pos hu_odd hw_odd hx_pos hy_pos hpuw hpxy_nat]

/-! ### Section 4: Step 1 — Complex polynomial identities for `s p = ε * (ζ + ζ^2)` -/

private noncomputable def ζ₁₂ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12)

private lemma ζ₁₂_eq : ζ₁₂ = ((Real.sqrt 3 : ℂ) + Complex.I) / 2 := by
  unfold ζ₁₂
  rw [show (2 * Real.pi * Complex.I / 12 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast; ring

private lemma ζ₁₂_pow_two : ζ₁₂ ^ 2 = (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
  rw [ζ₁₂_eq]
  have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  linear_combination (1 / 4 : ℂ) * h3 + (1 / 4 : ℂ) * hI

private lemma ζ₁₂_pow_four : ζ₁₂ ^ 4 - ζ₁₂ ^ 2 + 1 = 0 := by
  have hsq : ζ₁₂ ^ 4 = (ζ₁₂ ^ 2) ^ 2 := by ring
  rw [hsq, ζ₁₂_pow_two]
  have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3I : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, hI, h3]; ring
  linear_combination (1 / 4 : ℂ) * h3I

private lemma ζ₁₂_pow_six : ζ₁₂ ^ 6 = -1 := by
  have h := ζ₁₂_pow_four
  linear_combination (ζ₁₂ ^ 2 + 1) * h

private lemma ζ₁₂_pow_twelve : ζ₁₂ ^ 12 = 1 := by
  rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, ζ₁₂_pow_six]; norm_num

private lemma ζ₁₂_pow_three : ζ₁₂ ^ 3 = Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, ζ₁₂_pow_two, ζ₁₂_eq]
  have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 / 4 : ℂ) * Complex.I * h3 + (1 / 4 : ℂ) * (Real.sqrt 3 : ℂ) * hI

private lemma ζ₁₂_add_sq :
    ζ₁₂ + ζ₁₂ ^ 2 = (1 + Complex.I) * (1 + (Real.sqrt 3 : ℂ)) / 2 := by
  rw [ζ₁₂_pow_two, ζ₁₂_eq]; ring

private lemma ζ₁₂_add_sq_sq :
    (ζ₁₂ + ζ₁₂ ^ 2) ^ 2 = Complex.I * (2 + (Real.sqrt 3 : ℂ)) := by
  rw [ζ₁₂_add_sq]
  have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by linear_combination hI
  have h2 : (1 + (Real.sqrt 3 : ℂ)) ^ 2 = 4 + 2 * (Real.sqrt 3 : ℂ) := by linear_combination h3
  rw [div_pow, mul_pow, h1, h2]; ring

private noncomputable def ζp (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

private lemma ζp_pow_nat (p n : ℕ) : (ζp p) ^ n = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) := by
  unfold ζp
  rw [← Complex.exp_nat_mul]
  congr 1; ring

private lemma ζp_pow_p {p : ℕ} (hp : p ≠ 0) : (ζp p) ^ p = 1 := by
  rw [ζp_pow_nat]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [mul_div_cancel_right₀ _ hpC]
  exact Complex.exp_two_pi_mul_I

private lemma ζp_pow_zmod_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    (ζp p) ^ (a + b).val = (ζp p) ^ a.val * (ζp p) ^ b.val := by
  have hp0 : p ≠ 0 := NeZero.ne p
  rw [← pow_add, ZMod.val_add]
  have h1 : (a.val + b.val) = p * ((a.val + b.val) / p) + (a.val + b.val) % p := (Nat.div_add_mod _ _).symm
  conv_rhs => rw [h1, pow_add, pow_mul, ζp_pow_p hp0, one_pow, one_mul]

private lemma ζp_pow_zmod_mul {p : ℕ} [NeZero p] (a : ℕ) (b : ZMod p) :
    (ζp p) ^ ((a : ZMod p) * b).val = ((ζp p) ^ b.val) ^ a := by
  have hp0 : p ≠ 0 := NeZero.ne p
  rw [← pow_mul]
  have hmod : ((a : ZMod p) * b).val = (a * b.val) % p := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [hmod]
  have h1 : b.val * a = p * ((b.val * a) / p) + (b.val * a) % p := (Nat.div_add_mod _ _).symm
  conv_rhs => rw [h1, pow_add, pow_mul, ζp_pow_p hp0, one_pow, one_mul]
  rw [mul_comm]

private lemma ζp_pow_zmod_neg {p : ℕ} [NeZero p] (a : ZMod p) :
    (ζp p) ^ (-a).val = ((ζp p) ^ a.val)⁻¹ := by
  have h := ζp_pow_zmod_add a (-a)
  rw [add_neg_cancel, ZMod.val_zero, pow_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma conj_ζp_pow {p : ℕ} [NeZero p] (a : ZMod p) :
    starRingEnd ℂ ((ζp p) ^ a.val) = (ζp p) ^ (-a).val := by
  rw [ζp_pow_zmod_neg, ζp_pow_nat]
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private lemma isPrimitiveRoot_ζp {p : ℕ} (hp : p ≠ 0) : IsPrimitiveRoot (ζp p) p := by
  unfold ζp
  exact Complex.isPrimitiveRoot_exp p hp

open Classical in
private noncomputable def QR (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun r => r ≠ 0 ∧ IsSquare r)

open Classical in
private noncomputable def NR (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun r => r ≠ 0 ∧ ¬ IsSquare r)

private noncomputable def Fp (p : ℕ) [NeZero p] (z : ℂ) : ℂ :=
  ∏ r ∈ QR p, (z - (ζp p) ^ r.val)

private noncomputable def Gp (p : ℕ) [NeZero p] (z : ℂ) : ℂ :=
  ∏ r ∈ NR p, (z - (ζp p) ^ r.val)

private lemma s_eq_Fp {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    OMA.S_mo_338876.s p = Fp p ζ₁₂ := by
  unfold OMA.S_mo_338876.s Fp ζ₁₂
  refine Finset.prod_bij (fun k _ => (k : ZMod p) ^ 2) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [QR, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ⟨(k : ZMod p), sq _⟩⟩
    intro h0
    have h1 : (k : ZMod p) = 0 := pow_eq_zero_iff two_ne_zero |>.mp h0
    have h2 : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h1
    have : k ≥ p := Nat.le_of_dvd (by omega) h2
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    have h1 : ((k₁ : ZMod p) - (k₂ : ZMod p)) * ((k₁ : ZMod p) + (k₂ : ZMod p)) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp h1 with hsub | hadd
    · have hcast : (k₁ : ZMod p) = (k₂ : ZMod p) := sub_eq_zero.mp hsub
      have hv1 : (k₁ : ZMod p).val = k₁ := ZMod.val_natCast_of_lt (by omega)
      have hv2 : (k₂ : ZMod p).val = k₂ := ZMod.val_natCast_of_lt (by omega)
      rw [← hv1, ← hv2, hcast]
    · have h2 : ((k₁ + k₂ : ℕ) : ZMod p) = 0 := by push_cast; exact hadd
      have h3 : p ∣ k₁ + k₂ := (ZMod.natCast_eq_zero_iff _ p).mp h2
      have : k₁ + k₂ ≥ p := Nat.le_of_dvd (by omega) h3
      omega
  · intro r hr
    rw [QR, Finset.mem_filter] at hr
    rcases hr.2.2 with ⟨a, ha⟩
    have ha_ne : a ≠ 0 := by intro h0; subst h0; simp at ha; exact hr.2.1 ha
    have hv_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha_ne (by rw [← ZMod.natCast_zmod_val a, h]; simp))
    have hv_lt : a.val < p := ZMod.val_lt a
    by_cases hle : a.val ≤ (p - 1) / 2
    · refine ⟨a.val, Finset.mem_Icc.mpr ⟨hv_pos, hle⟩, ?_⟩
      rw [ZMod.natCast_zmod_val, sq, ← ha]
    · refine ⟨p - a.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hneg : ((p - a.val : ℕ) : ZMod p) = -a := by
        rw [Nat.cast_sub hv_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hneg, neg_sq, sq, ← ha]
  · intro k _
    congr 1
    have hp0 : p ≠ 0 := hp.out.ne_zero
    rw [ζp_pow_nat]
    have hval : ((k : ZMod p) ^ 2).val = k ^ 2 % p := by
      rw [← Nat.cast_pow, ZMod.val_natCast]
    rw [hval]
    have hdiv : k ^ 2 = p * (k ^ 2 / p) + k ^ 2 % p := (Nat.div_add_mod _ _).symm
    have harg : 2 * Real.pi * Complex.I * ((k : ℂ) ^ 2) / (p : ℂ) =
        2 * Real.pi * Complex.I * ((k ^ 2 % p : ℕ) : ℂ) / (p : ℂ) +
        ((k ^ 2 / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hcast : ((k : ℂ) ^ 2) = (p : ℂ) * ((k ^ 2 / p : ℕ) : ℂ) + ((k ^ 2 % p : ℕ) : ℂ) := by
        exact_mod_cast hdiv
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      rw [hcast]; field_simp [hpC]; ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma card_QR {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    (QR p).card = (p - 1) / 2 := by
  have hbij : (Finset.Icc 1 ((p - 1) / 2)).card = (QR p).card := by
    refine Finset.card_bij (fun k _ => (k : ZMod p) ^ 2) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [QR, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ⟨(k : ZMod p), sq _⟩⟩
      intro h0
      have h1 : (k : ZMod p) = 0 := pow_eq_zero_iff two_ne_zero |>.mp h0
      have h2 : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h1
      have : k ≥ p := Nat.le_of_dvd (by omega) h2
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      have h1 : ((k₁ : ZMod p) - (k₂ : ZMod p)) * ((k₁ : ZMod p) + (k₂ : ZMod p)) = 0 := by
        linear_combination heq
      rcases mul_eq_zero.mp h1 with hsub | hadd
      · have hcast : (k₁ : ZMod p) = (k₂ : ZMod p) := sub_eq_zero.mp hsub
        have hv1 : (k₁ : ZMod p).val = k₁ := ZMod.val_natCast_of_lt (by omega)
        have hv2 : (k₂ : ZMod p).val = k₂ := ZMod.val_natCast_of_lt (by omega)
        rw [← hv1, ← hv2, hcast]
      · have h2 : ((k₁ + k₂ : ℕ) : ZMod p) = 0 := by push_cast; exact hadd
        have h3 : p ∣ k₁ + k₂ := (ZMod.natCast_eq_zero_iff _ p).mp h2
        have : k₁ + k₂ ≥ p := Nat.le_of_dvd (by omega) h3
        omega
    · intro r hr
      rw [QR, Finset.mem_filter] at hr
      rcases hr.2.2 with ⟨a, ha⟩
      have ha_ne : a ≠ 0 := by intro h0; subst h0; simp at ha; exact hr.2.1 ha
      have hv_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha_ne (by rw [← ZMod.natCast_zmod_val a, h]; simp))
      have hv_lt : a.val < p := ZMod.val_lt a
      by_cases hle : a.val ≤ (p - 1) / 2
      · refine ⟨a.val, Finset.mem_Icc.mpr ⟨hv_pos, hle⟩, ?_⟩
        rw [ZMod.natCast_zmod_val, sq, ← ha]
      · refine ⟨p - a.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        have hneg : ((p - a.val : ℕ) : ZMod p) = -a := by
          rw [Nat.cast_sub hv_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
        rw [hneg, neg_sq, sq, ← ha]
  rw [← hbij, Nat.card_Icc]; omega

private lemma sum_QR_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    ∑ r ∈ QR p, r = 0 := by
  have h4_ne : (4 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 4) hp24 (by norm_num) (by norm_num)
  have h3_ne : (3 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 3) hp24 (by norm_num) (by norm_num)
  have h4sq : IsSquare (4 : ZMod p) := ⟨2, by norm_num⟩
  have hsum : ∑ r ∈ QR p, (4 : ZMod p) * r = ∑ r ∈ QR p, r := by
    refine Finset.sum_bij (fun r _ => 4 * r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [QR, Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ _, mul_ne_zero h4_ne hr.2.1, h4sq.mul hr.2.2⟩
    · intro r₁ _ r₂ _ h; exact mul_left_cancel₀ h4_ne h
    · intro r hr
      rw [QR, Finset.mem_filter] at hr
      refine ⟨4⁻¹ * r, ?_, by field_simp [h4_ne]⟩
      rw [QR, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero h4_ne) hr.2.1, ?_⟩
      exact (isSquare_inv_iff.mpr h4sq).mul hr.2.2
    · intro r _; rfl
  rw [← Finset.mul_sum] at hsum
  have : (3 : ZMod p) * ∑ r ∈ QR p, r = 0 := by linear_combination hsum
  exact (mul_eq_zero.mp this).resolve_left h3_ne

private lemma prod_ζp_QR {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    ∏ r ∈ QR p, (ζp p) ^ r.val = 1 := by
  have h1 : ∏ r ∈ QR p, (ζp p) ^ r.val = (ζp p) ^ (∑ r ∈ QR p, r.val) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [h1]
  have hcast : ((∑ r ∈ QR p, r.val : ℕ) : ZMod p) = 0 := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    exact sum_QR_eq_zero hp24
  have hdvd : p ∣ ∑ r ∈ QR p, r.val := (ZMod.natCast_eq_zero_iff _ p).mp hcast
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, pow_mul, ζp_pow_p hp.out.ne_zero, one_pow]

private lemma sum_NR_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    ∑ r ∈ NR p, r = 0 := by
  have hneg : ¬ IsSquare (-1 : ZMod p) := not_isSquare_neg_one hp24
  have h1 : ∑ r ∈ NR p, r = ∑ r ∈ QR p, (-r) := by
    refine Finset.sum_bij (fun r _ => -r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [NR, Finset.mem_filter] at hr
      rw [QR, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, neg_ne_zero.mpr hr.2.1, ?_⟩
      rw [neg_eq_neg_one_mul]
      exact isSquare_mul_of_nonsquare (neg_ne_zero.mpr (by simpa using zmod_nat_ne_zero (k := 1) hp24 (by norm_num) (by norm_num))) hr.2.1 hneg hr.2.2
    · intro r₁ _ r₂ _ h; exact neg_injective h
    · intro r hr
      rw [QR, Finset.mem_filter] at hr
      refine ⟨-r, ?_, neg_neg r⟩
      rw [NR, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, neg_ne_zero.mpr hr.2.1, ?_⟩
      rw [neg_eq_neg_one_mul, mul_comm]
      exact not_isSquare_mul_of_square_nonsquare hr.2.1 hr.2.2 hneg
    · intro r _; simp
  rw [h1, Finset.sum_neg_distrib, sum_QR_eq_zero hp24, neg_zero]

private lemma prod_ζp_NR {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    ∏ r ∈ NR p, (ζp p) ^ r.val = 1 := by
  have h1 : ∏ r ∈ NR p, (ζp p) ^ r.val = (ζp p) ^ (∑ r ∈ NR p, r.val) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [h1]
  have hcast : ((∑ r ∈ NR p, r.val : ℕ) : ZMod p) = 0 := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    exact sum_NR_eq_zero hp24
  have hdvd : p ∣ ∑ r ∈ NR p, r.val := (ZMod.natCast_eq_zero_iff _ p).mp hcast
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, pow_mul, ζp_pow_p hp.out.ne_zero, one_pow]

private lemma Fp_mul_Gp {p : ℕ} [hp : Fact p.Prime] (z : ℂ) :
    (z - 1) * (Fp p z * Gp p z) = z ^ p - 1 := by
  have hdisj : Disjoint (QR p) (NR p) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [QR, Finset.mem_filter] at hr1
    rw [NR, Finset.mem_filter] at hr2
    exact hr2.2.2 hr1.2.2
  have hunion : QR p ∪ NR p = Finset.univ.erase 0 := by
    ext r
    simp only [QR, NR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    tauto
  have hprod : Fp p z * Gp p z = ∏ r ∈ Finset.univ.erase (0 : ZMod p), (z - (ζp p) ^ r.val) := by
    unfold Fp Gp
    rw [← Finset.prod_union hdisj, hunion]
  have hfull : (z - 1) * (Fp p z * Gp p z) = ∏ r : ZMod p, (z - (ζp p) ^ r.val) := by
    rw [hprod]
    have h0 : (z - 1) = (z - (ζp p) ^ (0 : ZMod p).val) := by simp
    rw [h0, Finset.mul_prod_erase (Finset.univ : Finset (ZMod p)) (fun r : ZMod p => z - (ζp p) ^ r.val) (Finset.mem_univ (0 : ZMod p))]
  rw [hfull]
  have hrange : ∏ r : ZMod p, (z - (ζp p) ^ r.val) = ∏ i ∈ Finset.range p, (z - (ζp p) ^ i) := by
    refine Finset.prod_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
    · intro r₁ _ r₂ _ h; exact ZMod.val_injective p h
    · intro i hi
      refine ⟨(i : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
    · intro r _; rfl
  rw [hrange]
  let P : ℂ[X] := X ^ p - 1
  let Q : ℂ[X] := ∏ i ∈ Finset.range p, (X - C ((ζp p) ^ i))
  have hP_monic : P.Monic := monic_X_pow_sub_C 1 hp.out.ne_zero
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hP_deg : P.natDegree = p := natDegree_X_pow_sub_C
  have hQ_deg : Q.natDegree = p := by
    dsimp only [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hPQ : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (P - Q).natDegree < p := by
      have hcoeff : (P - Q).coeff p = 0 := by
        rw [coeff_sub, ← hP_deg, hP_monic.coeff_natDegree, hP_deg, ← hQ_deg, hQ_monic.coeff_natDegree, sub_self]
      have hle : (P - Q).natDegree ≤ p := by
        refine le_trans (natDegree_sub_le P Q) ?_
        rw [hP_deg, hQ_deg]; exact max_le le_rfl le_rfl
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hlc : (P - Q).leadingCoeff = 0 := by rw [leadingCoeff, heq, hcoeff]
      exact hsub_ne (leadingCoeff_eq_zero.mp hlc)
    let S : Finset ℂ := (Finset.range p).image (fun i => (ζp p) ^ i)
    have hScard : S.card = p := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range p
      · intro a ha b hb hab
        exact (isPrimitiveRoot_ζp hp.out.ne_zero).injOn_pow ha hb hab
    have hSsub : S.val ⊆ (P - Q).roots := by
      intro w hw
      rw [Finset.mem_val, Finset.mem_image] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      refine (Polynomial.mem_roots hsub_ne).mpr ?_
      simp only [IsRoot, eval_sub, P, Q, eval_pow, eval_X, eval_one, eval_prod, eval_C]
      have h1 : ((ζp p) ^ i) ^ p = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, ζp_pow_p hp.out.ne_zero, one_pow]
      have h2 : ∏ j ∈ Finset.range p, ((ζp p) ^ i - (ζp p) ^ j) = 0 :=
        Finset.prod_eq_zero hi (sub_self _)
      rw [h1, sub_self, h2, sub_self]
    have hle1 : S.card ≤ (P - Q).roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hSsub)
    have hle2 : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
    omega
  have hev := congrArg (Polynomial.eval z) hPQ
  simpa [P, Q, Polynomial.eval_prod] using hev.symm

private lemma Fp_mul_Gp_at_ζ₁₂ {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    Fp p ζ₁₂ * Gp p ζ₁₂ = (ζ₁₂ + ζ₁₂ ^ 2) ^ 2 := by
  have h1 := Fp_mul_Gp (p := p) ζ₁₂
  have hζp : ζ₁₂ ^ p = -ζ₁₂ := by
    have hp_eq : p = 12 * (2 * ((p - 19) / 24) + 1) + 7 := by omega
    rw [hp_eq, pow_add, pow_mul, ζ₁₂_pow_twelve, one_pow, one_mul,
        show (7 : ℕ) = 6 + 1 by norm_num, pow_add, ζ₁₂_pow_six]; ring
  have hne : ζ₁₂ - 1 ≠ 0 := by
    intro h
    have h1 : ζ₁₂ = 1 := sub_eq_zero.mp h
    rw [ζ₁₂_eq] at h1
    have him := congrArg Complex.im h1
    simp at him
  have h2 : (ζ₁₂ - 1) * (ζ₁₂ + ζ₁₂ ^ 2) ^ 2 = -ζ₁₂ - 1 := by
    have h4 := ζ₁₂_pow_four
    linear_combination (ζ₁₂ + 1) * h4
  apply mul_left_cancel₀ hne
  rw [h1, hζp, h2]

private lemma Fp_inv {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) {z : ℂ} (hz : z ≠ 0) :
    Fp p z⁻¹ = - z⁻¹ ^ ((p - 1) / 2) * Gp p z := by
  unfold Fp Gp
  have hneg : ¬ IsSquare (-1 : ZMod p) := not_isSquare_neg_one hp24
  have h1 : ∏ r ∈ QR p, (z⁻¹ - (ζp p) ^ r.val) =
      ∏ r ∈ QR p, ((-z⁻¹ * (ζp p) ^ r.val) * (z - (ζp p) ^ (-r).val)) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [ζp_pow_zmod_neg]
    have hζ_ne : (ζp p) ^ r.val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    field_simp [hz, hζ_ne]
    ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, card_QR hp24,
      prod_ζp_QR hp24, mul_one]
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  have hnegpow : (-z⁻¹) ^ ((p - 1) / 2) = - z⁻¹ ^ ((p - 1) / 2) := by
    rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow]; ring
  rw [hnegpow]
  congr 1
  refine Finset.prod_bij (fun r _ => -r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [QR, Finset.mem_filter] at hr
    rw [NR, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, neg_ne_zero.mpr hr.2.1, ?_⟩
    rw [neg_eq_neg_one_mul, mul_comm]
    exact not_isSquare_mul_of_square_nonsquare hr.2.1 hr.2.2 hneg
  · intro r₁ _ r₂ _ h; exact neg_injective h
  · intro r hr
    rw [NR, Finset.mem_filter] at hr
    refine ⟨-r, ?_, neg_neg r⟩
    rw [QR, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, neg_ne_zero.mpr hr.2.1, ?_⟩
    rw [neg_eq_neg_one_mul]
    exact isSquare_mul_of_nonsquare (neg_ne_zero.mpr (by simpa using zmod_nat_ne_zero (k := 1) hp24 (by norm_num) (by norm_num))) hr.2.1 hneg hr.2.2
  · intro r _; rfl

private lemma Gp_inv {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) {z : ℂ} (hz : z ≠ 0) :
    Gp p z⁻¹ = - z⁻¹ ^ ((p - 1) / 2) * Fp p z := by
  have h := Fp_inv hp24 (inv_ne_zero hz)
  rw [inv_inv] at h
  have hpow_ne : z ^ ((p - 1) / 2) ≠ 0 := pow_ne_zero _ hz
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  have : - z⁻¹ ^ ((p - 1) / 2) * (- z ^ ((p - 1) / 2) * Gp p z⁻¹) = Gp p z⁻¹ := by
    rw [inv_pow]; field_simp [hpow_ne]
  rw [← this, ← h]

private lemma conj_Fp_ζ₁₂ {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    starRingEnd ℂ (Fp p ζ₁₂) = -Complex.I * Fp p ζ₁₂ := by
  unfold Fp
  rw [map_prod]
  have hconj_ζ : starRingEnd ℂ ζ₁₂ = ζ₁₂⁻¹ := by
    rw [ζ₁₂_eq]
    have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    apply eq_inv_of_mul_eq_one_left
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring_nf
    linear_combination (1 / 4 : ℂ) * h3 - (1 / 4 : ℂ) * hI
  have hζ_ne : ζ₁₂ ≠ 0 := Complex.exp_ne_zero _
  have h1 : ∏ r ∈ QR p, starRingEnd ℂ (ζ₁₂ - (ζp p) ^ r.val) =
      ∏ r ∈ QR p, ((-ζ₁₂⁻¹ * (ζp p) ^ (-r).val) * (ζ₁₂ - (ζp p) ^ r.val)) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_sub, hconj_ζ, conj_ζp_pow, ζp_pow_zmod_neg]
    have hζp_ne : (ζp p) ^ r.val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    field_simp [hζ_ne, hζp_ne]
    ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, card_QR hp24]
  have hprod_inv : ∏ r ∈ QR p, (ζp p) ^ (-r).val = 1 := by
    simp_rw [ζp_pow_zmod_neg]
    rw [Finset.prod_inv_distrib, prod_ζp_QR hp24, inv_one]
  rw [hprod_inv, mul_one]
  congr 1
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow, inv_pow]
  have hpow9 : ζ₁₂ ^ ((p - 1) / 2) = -Complex.I := by
    have hp_eq : (p - 1) / 2 = 12 * ((p - 19) / 24) + 9 := by omega
    rw [hp_eq, pow_add, pow_mul, ζ₁₂_pow_twelve, one_pow, one_mul,
        show (9 : ℕ) = 6 + 3 by norm_num, pow_add, ζ₁₂_pow_six, ζ₁₂_pow_three]; ring
  rw [hpow9]
  field_simp [Complex.I_ne_zero]
  simp [Complex.I_sq]

private lemma Fp_dup {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) (z : ℂ) :
    Fp p z * Fp p (-z) = - Gp p (z ^ 2) := by
  unfold Fp Gp
  rw [← Finset.prod_mul_distrib]
  have h1 : ∏ r ∈ QR p, (z - (ζp p) ^ r.val) * (-z - (ζp p) ^ r.val) =
      ∏ r ∈ QR p, ((-1 : ℂ) * (z ^ 2 - (ζp p) ^ ((2 : ZMod p) * r).val)) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    have h2r : (ζp p) ^ ((2 : ZMod p) * r).val = ((ζp p) ^ r.val) ^ 2 := by
      simpa using ζp_pow_zmod_mul 2 r
    rw [h2r]
    ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, card_QR hp24]
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  rw [hodd.neg_one_pow, neg_one_mul]
  congr 1
  have h2_ne : (2 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 2) hp24 (by norm_num) (by norm_num)
  have h2_nsq : ¬ IsSquare (2 : ZMod p) := not_isSquare_two hp24
  refine Finset.prod_bij (fun r _ => (2 : ZMod p) * r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [QR, Finset.mem_filter] at hr
    rw [NR, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, mul_ne_zero h2_ne hr.2.1, ?_⟩
    rw [mul_comm]
    exact not_isSquare_mul_of_square_nonsquare hr.2.1 hr.2.2 h2_nsq
  · intro r₁ _ r₂ _ h; exact mul_left_cancel₀ h2_ne h
  · intro r hr
    rw [NR, Finset.mem_filter] at hr
    refine ⟨(2 : ZMod p)⁻¹ * r, ?_, by field_simp [h2_ne]⟩
    rw [QR, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero h2_ne) hr.2.1, ?_⟩
    have h2inv_nsq : ¬ IsSquare ((2 : ZMod p)⁻¹) := fun h => h2_nsq (isSquare_inv_iff.mp h)
    exact isSquare_mul_of_nonsquare (inv_ne_zero h2_ne) hr.2.1 h2inv_nsq hr.2.2
  · intro r _; rfl

private lemma Gp_dup {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) (z : ℂ) :
    Gp p z * Gp p (-z) = - Fp p (z ^ 2) := by
  unfold Fp Gp
  rw [← Finset.prod_mul_distrib]
  have h1 : ∏ r ∈ NR p, (z - (ζp p) ^ r.val) * (-z - (ζp p) ^ r.val) =
      ∏ r ∈ NR p, ((-1 : ℂ) * (z ^ 2 - (ζp p) ^ ((2 : ZMod p) * r).val)) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    have h2r : (ζp p) ^ ((2 : ZMod p) * r).val = ((ζp p) ^ r.val) ^ 2 := by
      simpa using ζp_pow_zmod_mul 2 r
    rw [h2r]
    ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard_NR : (NR p).card = (p - 1) / 2 := by
    have hdisj : Disjoint (QR p) (NR p) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      rw [QR, Finset.mem_filter] at h1; rw [NR, Finset.mem_filter] at h2
      exact h2.2.2 h1.2.2
    have hunion : QR p ∪ NR p = Finset.univ.erase 0 := by
      ext r; simp only [QR, NR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card, card_QR hp24] at htot
    omega
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  rw [hcard_NR, hodd.neg_one_pow, neg_one_mul]
  congr 1
  have h2_ne : (2 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 2) hp24 (by norm_num) (by norm_num)
  have h2_nsq : ¬ IsSquare (2 : ZMod p) := not_isSquare_two hp24
  refine Finset.prod_bij (fun r _ => (2 : ZMod p) * r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [NR, Finset.mem_filter] at hr
    rw [QR, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, mul_ne_zero h2_ne hr.2.1, isSquare_mul_of_nonsquare h2_ne hr.2.1 h2_nsq hr.2.2⟩
  · intro r₁ _ r₂ _ h; exact mul_left_cancel₀ h2_ne h
  · intro r hr
    rw [QR, Finset.mem_filter] at hr
    refine ⟨(2 : ZMod p)⁻¹ * r, ?_, by field_simp [h2_ne]⟩
    rw [NR, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero h2_ne) hr.2.1, ?_⟩
    have h2inv_nsq : ¬ IsSquare ((2 : ZMod p)⁻¹) := fun h => h2_nsq (isSquare_inv_iff.mp h)
    rw [mul_comm]
    exact not_isSquare_mul_of_square_nonsquare hr.2.1 hr.2.2 h2inv_nsq
  · intro r _; rfl

private lemma Fp_trip {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) (z : ℂ) :
    Fp p z * Fp p (ζ₁₂ ^ 4 * z) * Fp p (ζ₁₂ ^ 8 * z) = Gp p (z ^ 3) := by
  unfold Fp Gp
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  let ω : ℂ := ζ₁₂ ^ 4
  have hω2 : ζ₁₂ ^ 8 = ω ^ 2 := by dsimp only [ω]; ring
  have hω3 : ω ^ 3 = 1 := by dsimp only [ω]; rw [← pow_mul, ζ₁₂_pow_twelve]
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    have h4 := ζ₁₂_pow_four
    dsimp only [ω]
    linear_combination (ζ₁₂ ^ 4 + ζ₁₂ ^ 2 + 1) * h4
  have h1 : ∏ r ∈ QR p, (z - (ζp p) ^ r.val) * (ζ₁₂ ^ 4 * z - (ζp p) ^ r.val) * (ζ₁₂ ^ 8 * z - (ζp p) ^ r.val) =
      ∏ r ∈ QR p, (z ^ 3 - (ζp p) ^ ((3 : ZMod p) * r).val) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    have h3r : (ζp p) ^ ((3 : ZMod p) * r).val = ((ζp p) ^ r.val) ^ 3 := by
      simpa using ζp_pow_zmod_mul 3 r
    rw [h3r, hω2]
    change (z - (ζp p) ^ r.val) * (ω * z - (ζp p) ^ r.val) * (ω ^ 2 * z - (ζp p) ^ r.val) = z ^ 3 - ((ζp p) ^ r.val) ^ 3
    linear_combination z ^ 3 * hω3 - z ^ 2 * ((ζp p) ^ r.val) * ω * hω_sum +
      z * ((ζp p) ^ r.val) ^ 2 * hω_sum
  rw [h1]
  have h3_ne : (3 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 3) hp24 (by norm_num) (by norm_num)
  have h3_nsq : ¬ IsSquare (3 : ZMod p) := not_isSquare_three hp24
  refine Finset.prod_bij (fun r _ => (3 : ZMod p) * r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [QR, Finset.mem_filter] at hr
    rw [NR, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, mul_ne_zero h3_ne hr.2.1, ?_⟩
    rw [mul_comm]
    exact not_isSquare_mul_of_square_nonsquare hr.2.1 hr.2.2 h3_nsq
  · intro r₁ _ r₂ _ h; exact mul_left_cancel₀ h3_ne h
  · intro r hr
    rw [NR, Finset.mem_filter] at hr
    refine ⟨(3 : ZMod p)⁻¹ * r, ?_, by field_simp [h3_ne]⟩
    rw [QR, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero h3_ne) hr.2.1, ?_⟩
    have h3inv_nsq : ¬ IsSquare ((3 : ZMod p)⁻¹) := fun h => h3_nsq (isSquare_inv_iff.mp h)
    exact isSquare_mul_of_nonsquare (inv_ne_zero h3_ne) hr.2.1 h3inv_nsq hr.2.2
  · intro r _; rfl

private lemma Gp_trip {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) (z : ℂ) :
    Gp p z * Gp p (ζ₁₂ ^ 4 * z) * Gp p (ζ₁₂ ^ 8 * z) = Fp p (z ^ 3) := by
  unfold Fp Gp
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  let ω : ℂ := ζ₁₂ ^ 4
  have hω2 : ζ₁₂ ^ 8 = ω ^ 2 := by dsimp only [ω]; ring
  have hω3 : ω ^ 3 = 1 := by dsimp only [ω]; rw [← pow_mul, ζ₁₂_pow_twelve]
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    have h4 := ζ₁₂_pow_four
    dsimp only [ω]
    linear_combination (ζ₁₂ ^ 4 + ζ₁₂ ^ 2 + 1) * h4
  have h1 : ∏ r ∈ NR p, (z - (ζp p) ^ r.val) * (ζ₁₂ ^ 4 * z - (ζp p) ^ r.val) * (ζ₁₂ ^ 8 * z - (ζp p) ^ r.val) =
      ∏ r ∈ NR p, (z ^ 3 - (ζp p) ^ ((3 : ZMod p) * r).val) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    have h3r : (ζp p) ^ ((3 : ZMod p) * r).val = ((ζp p) ^ r.val) ^ 3 := by
      simpa using ζp_pow_zmod_mul 3 r
    rw [h3r, hω2]
    change (z - (ζp p) ^ r.val) * (ω * z - (ζp p) ^ r.val) * (ω ^ 2 * z - (ζp p) ^ r.val) = z ^ 3 - ((ζp p) ^ r.val) ^ 3
    linear_combination z ^ 3 * hω3 - z ^ 2 * ((ζp p) ^ r.val) * ω * hω_sum +
      z * ((ζp p) ^ r.val) ^ 2 * hω_sum
  rw [h1]
  have h3_ne : (3 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 3) hp24 (by norm_num) (by norm_num)
  have h3_nsq : ¬ IsSquare (3 : ZMod p) := not_isSquare_three hp24
  refine Finset.prod_bij (fun r _ => (3 : ZMod p) * r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [NR, Finset.mem_filter] at hr
    rw [QR, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, mul_ne_zero h3_ne hr.2.1, isSquare_mul_of_nonsquare h3_ne hr.2.1 h3_nsq hr.2.2⟩
  · intro r₁ _ r₂ _ h; exact mul_left_cancel₀ h3_ne h
  · intro r hr
    rw [QR, Finset.mem_filter] at hr
    refine ⟨(3 : ZMod p)⁻¹ * r, ?_, by field_simp [h3_ne]⟩
    rw [NR, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero h3_ne) hr.2.1, ?_⟩
    have h3inv_nsq : ¬ IsSquare ((3 : ZMod p)⁻¹) := fun h => h3_nsq (isSquare_inv_iff.mp h)
    rw [mul_comm]
    exact not_isSquare_mul_of_square_nonsquare hr.2.1 hr.2.2 h3inv_nsq
  · intro r _; rfl

private lemma Fp_Gp_ne_zero_of_pow12 {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19)
    {z : ℂ} (hz : z ^ 12 = 1) : Fp p z ≠ 0 ∧ Gp p z ≠ 0 := by
  have hfactor : ∀ r : ZMod p, r ≠ 0 → z - (ζp p) ^ r.val ≠ 0 := by
    intro r hr h0
    have heq : z = (ζp p) ^ r.val := sub_eq_zero.mp h0
    have h12 : ((ζp p) ^ r.val) ^ 12 = 1 := by rw [← heq, hz]
    rw [← pow_mul] at h12
    have hdvd : p ∣ r.val * 12 := (isPrimitiveRoot_ζp hp.out.ne_zero).dvd_of_pow_eq_one _ h12
    rcases hp.out.dvd_mul.mp hdvd with h1 | h2
    · have : r.val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt r)
      exact hr (by rw [← ZMod.natCast_zmod_val r, this]; simp)
    · have : p ≤ 12 := Nat.le_of_dvd (by norm_num) h2
      omega
  constructor
  · exact Finset.prod_ne_zero_iff.mpr fun r hr => by
      rw [QR, Finset.mem_filter] at hr; exact hfactor r hr.2.1
  · exact Finset.prod_ne_zero_iff.mpr fun r hr => by
      rw [NR, Finset.mem_filter] at hr; exact hfactor r hr.2.1

private lemma Fp_eq_Gp_and_sign {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    Fp p ζ₁₂ = Gp p ζ₁₂ ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Fp p ζ₁₂ = (ε : ℂ) * (ζ₁₂ + ζ₁₂ ^ 2) := by
  let f : ℂ → ℂ := fun z => Fp p z / Gp p z
  have hpow12 : ∀ k : ℕ, (ζ₁₂ ^ k) ^ 12 = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, ζ₁₂_pow_twelve, one_pow]
  have hne : ∀ k : ℕ, Fp p (ζ₁₂ ^ k) ≠ 0 ∧ Gp p (ζ₁₂ ^ k) ≠ 0 :=
    fun k => Fp_Gp_ne_zero_of_pow12 hp24 (hpow12 k)
  have hf_ne : ∀ k : ℕ, f (ζ₁₂ ^ k) ≠ 0 := fun k => div_ne_zero (hne k).1 (hne k).2
  have hfinv : ∀ z : ℂ, z ≠ 0 → Fp p z ≠ 0 → Gp p z ≠ 0 → f z⁻¹ = (f z)⁻¹ := by
    intro z hz hF hG
    dsimp only [f]
    rw [Fp_inv hp24 hz, Gp_inv hp24 hz]
    have hpow_ne : - z⁻¹ ^ ((p - 1) / 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hz))
    field_simp [hpow_ne, hF, hG]
  have hfdup : ∀ z : ℂ, Gp p z ≠ 0 → Gp p (-z) ≠ 0 → Fp p (z ^ 2) ≠ 0 → Gp p (z ^ 2) ≠ 0 →
      f z * f (-z) = (f (z ^ 2))⁻¹ := by
    intro z hG1 hG2 hF2 hGsq
    dsimp only [f]
    have h1 := Fp_dup hp24 z
    have h2 := Gp_dup hp24 z
    rw [div_mul_div_comm, h1, h2]
    field_simp [hF2, hGsq]
  have hftrip : ∀ z : ℂ, Gp p z ≠ 0 → Gp p (ζ₁₂ ^ 4 * z) ≠ 0 → Gp p (ζ₁₂ ^ 8 * z) ≠ 0 →
      Fp p (z ^ 3) ≠ 0 → Gp p (z ^ 3) ≠ 0 →
      f z * f (ζ₁₂ ^ 4 * z) * f (ζ₁₂ ^ 8 * z) = (f (z ^ 3))⁻¹ := by
    intro z hG1 hG2 hG3 hF3 hG4
    dsimp only [f]
    have h1 := Fp_trip hp24 z
    have h2 := Gp_trip hp24 z
    have hprod : Fp p z / Gp p z * (Fp p (ζ₁₂ ^ 4 * z) / Gp p (ζ₁₂ ^ 4 * z)) *
        (Fp p (ζ₁₂ ^ 8 * z) / Gp p (ζ₁₂ ^ 8 * z)) =
        (Fp p z * Fp p (ζ₁₂ ^ 4 * z) * Fp p (ζ₁₂ ^ 8 * z)) /
        (Gp p z * Gp p (ζ₁₂ ^ 4 * z) * Gp p (ζ₁₂ ^ 8 * z)) := by ring
    rw [hprod, h1, h2]
    field_simp [hF3, hG4]
  have hζ_ne : ζ₁₂ ≠ 0 := Complex.exp_ne_zero _
  have hnegζ : -ζ₁₂ = ζ₁₂ ^ 7 := by
    rw [show (7 : ℕ) = 6 + 1 by norm_num, pow_add, ζ₁₂_pow_six]; ring
  have hinvζ : ζ₁₂⁻¹ = ζ₁₂ ^ 11 := by
    symm; apply eq_inv_of_mul_eq_one_right; rw [← pow_succ', ζ₁₂_pow_twelve]
  have hinvζ3 : (ζ₁₂ ^ 3)⁻¹ = ζ₁₂ ^ 9 := by
    symm; apply eq_inv_of_mul_eq_one_right; rw [← pow_add, ζ₁₂_pow_twelve]
  have hinvζ4 : (ζ₁₂ ^ 4)⁻¹ = ζ₁₂ ^ 8 := by
    symm; apply eq_inv_of_mul_eq_one_right; rw [← pow_add, ζ₁₂_pow_twelve]
  have hnegζ2 : -(ζ₁₂ ^ 2) = ζ₁₂ ^ 8 := by
    rw [show (8 : ℕ) = 6 + 2 by norm_num, pow_add, ζ₁₂_pow_six]; ring
  -- Triplication at z = ζ₁₂^3
  have ht3 : f (ζ₁₂ ^ 3) * f (ζ₁₂ ^ 7) * f (ζ₁₂ ^ 11) = (f (ζ₁₂ ^ 9))⁻¹ := by
    have := hftrip (ζ₁₂ ^ 3) (hne 3).2
      (by rw [← pow_add]; exact (hne 7).2)
      (by rw [← pow_add]; exact (hne 11).2)
      (by rw [← pow_mul]; exact (hne 9).1)
      (by rw [← pow_mul]; exact (hne 9).2)
    simpa only [← pow_add, ← pow_mul] using this
  have h9 : (f (ζ₁₂ ^ 9))⁻¹ = f (ζ₁₂ ^ 3) := by
    rw [← hinvζ3, hfinv (ζ₁₂ ^ 3) (pow_ne_zero 3 hζ_ne) (hne 3).1 (hne 3).2, inv_inv]
  rw [h9] at ht3
  have hf7_11 : f (ζ₁₂ ^ 7) * f (ζ₁₂ ^ 11) = 1 := by
    have hne3 := hf_ne 3
    have : f (ζ₁₂ ^ 3) * (f (ζ₁₂ ^ 7) * f (ζ₁₂ ^ 11)) = f (ζ₁₂ ^ 3) * 1 := by
      linear_combination ht3
    exact mul_left_cancel₀ hne3 this
  have hf11 : f (ζ₁₂ ^ 11) = (f ζ₁₂)⁻¹ := by
    rw [← hinvζ, hfinv ζ₁₂ hζ_ne (by simpa using (hne 1).1) (by simpa using (hne 1).2)]
  have hf_neg : f (-ζ₁₂) = f ζ₁₂ := by
    rw [hnegζ]
    rw [hf11] at hf7_11
    have hne1 : f ζ₁₂ ≠ 0 := by simpa using hf_ne 1
    exact (mul_inv_eq_one₀ hne1).mp hf7_11
  -- Duplication at z = ζ₁₂^2
  have hd2 : f (ζ₁₂ ^ 2) * f (-(ζ₁₂ ^ 2)) = (f (ζ₁₂ ^ 4))⁻¹ := by
    have := hfdup (ζ₁₂ ^ 2) (hne 2).2 (by rw [hnegζ2]; exact (hne 8).2)
      (by rw [← pow_mul]; exact (hne 4).1) (by rw [← pow_mul]; exact (hne 4).2)
    simpa only [← pow_mul] using this
  have hf8 : f (-(ζ₁₂ ^ 2)) = (f (ζ₁₂ ^ 4))⁻¹ := by
    rw [hnegζ2, ← hinvζ4, hfinv (ζ₁₂ ^ 4) (pow_ne_zero 4 hζ_ne) (hne 4).1 (hne 4).2]
  rw [hf8] at hd2
  have hf2 : f (ζ₁₂ ^ 2) = 1 := by
    have hne4 : (f (ζ₁₂ ^ 4))⁻¹ ≠ 0 := inv_ne_zero (hf_ne 4)
    have : f (ζ₁₂ ^ 2) * (f (ζ₁₂ ^ 4))⁻¹ = 1 * (f (ζ₁₂ ^ 4))⁻¹ := by simpa using hd2
    exact mul_right_cancel₀ hne4 this
  -- Duplication at z = ζ₁₂
  have hd1 : f ζ₁₂ * f (-ζ₁₂) = (f (ζ₁₂ ^ 2))⁻¹ := by
    exact hfdup ζ₁₂ (by simpa using (hne 1).2) (by rw [hnegζ]; exact (hne 7).2) (hne 2).1 (hne 2).2
  rw [hf_neg, hf2, inv_one] at hd1
  have hfsq : f ζ₁₂ = 1 ∨ f ζ₁₂ = -1 := sq_eq_one_iff.mp (by rw [sq]; exact hd1)
  have hf1 : f ζ₁₂ = 1 := by
    rcases hfsq with h1 | hneg1
    · exact h1
    · exfalso
      have hFG : Fp p ζ₁₂ = - Gp p ζ₁₂ := by
        dsimp only [f] at hneg1
        have hGne : Gp p ζ₁₂ ≠ 0 := by simpa using (hne 1).2
        linear_combination (div_eq_iff hGne).mp hneg1
      have hsq1 : (Fp p ζ₁₂) ^ 2 = - (ζ₁₂ + ζ₁₂ ^ 2) ^ 2 := by
        have hmul := Fp_mul_Gp_at_ζ₁₂ hp24
        rw [sq, ← hmul]
        linear_combination Fp p ζ₁₂ * hFG
      have hsq2 : (Fp p ζ₁₂) ^ 2 = Complex.I * ((Complex.normSq (Fp p ζ₁₂) : ℝ) : ℂ) := by
        have hc := conj_Fp_ζ₁₂ hp24
        have hns : (Fp p ζ₁₂) * starRingEnd ℂ (Fp p ζ₁₂) = ((Complex.normSq (Fp p ζ₁₂) : ℝ) : ℂ) :=
          Complex.mul_conj (Fp p ζ₁₂)
        rw [hc] at hns
        linear_combination Complex.I * hns + (Fp p ζ₁₂) ^ 2 * (Complex.I_sq + 1)
      rw [hsq1, ζ₁₂_add_sq_sq] at hsq2
      have hcancel : - ((2 + Real.sqrt 3 : ℝ) : ℂ) = ((Complex.normSq (Fp p ζ₁₂) : ℝ) : ℂ) := by
        apply mul_left_cancel₀ Complex.I_ne_zero
        push_cast at hsq2 ⊢
        linear_combination hsq2
      have hreal : -(2 + Real.sqrt 3) = Complex.normSq (Fp p ζ₁₂) := by
        have := congrArg Complex.re hcancel
        simpa using this
      have hpos1 : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
      have hpos2 : (0 : ℝ) ≤ Complex.normSq (Fp p ζ₁₂) := Complex.normSq_nonneg _
      linarith
  have hFeqG : Fp p ζ₁₂ = Gp p ζ₁₂ := by
    dsimp only [f] at hf1
    have hGne : Gp p ζ₁₂ ≠ 0 := by simpa using (hne 1).2
    simpa using (div_eq_iff hGne).mp hf1
  have hFsq : (Fp p ζ₁₂) ^ 2 = (ζ₁₂ + ζ₁₂ ^ 2) ^ 2 := by
    rw [sq, ← Fp_mul_Gp_at_ζ₁₂ hp24, hFeqG]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hFsq with hpos | hneg
  · exact ⟨hFeqG, 1, Or.inl rfl, by simpa using hpos⟩
  · exact ⟨hFeqG, -1, Or.inr rfl, by simpa using hneg⟩

/-! ### Section 5: Steps 2 & 3 — Reduction mod `p` in `ℤ[ζ₁₂]` and Hilbert 90 in `R_p` -/

private noncomputable def Φ₁₂Z : ℤ[X] := X ^ 4 - X ^ 2 + 1

private lemma Φ₁₂Z_monic : Φ₁₂Z.Monic := by
  unfold Φ₁₂Z
  have h1 : (X ^ 4 : ℤ[X]).Monic := monic_X_pow 4
  have hdeg : (-X ^ 2 + 1 : ℤ[X]).degree < (X ^ 4 : ℤ[X]).degree := by
    compute_degree!
  have : (X ^ 4 - X ^ 2 + 1 : ℤ[X]) = X ^ 4 + (-X ^ 2 + 1) := by ring
  rw [this]
  exact h1.add_of_left hdeg

private lemma Φ₁₂Z_natDegree : Φ₁₂Z.natDegree = 4 := by
  unfold Φ₁₂Z
  compute_degree!

private abbrev R12 := AdjoinRoot Φ₁₂Z

private noncomputable def z12 : R12 := AdjoinRoot.root Φ₁₂Z

private noncomputable def evalC : R12 →+* ℂ :=
  AdjoinRoot.lift (Int.castRingHom ℂ) ζ₁₂ (by
    simp only [Φ₁₂Z, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one,
      eq_intCast, Int.cast_one]
    exact ζ₁₂_pow_four)

private lemma irrational_sqrt3_lincomb {a b : ℤ} (h : (a : ℝ) + (b : ℝ) * Real.sqrt 3 = 0) :
    a = 0 ∧ b = 0 := by
  have hsq : a ^ 2 = 3 * b ^ 2 := by
    have h1 : ((a : ℝ)) ^ 2 = ((b : ℝ) * Real.sqrt 3) ^ 2 := by
      have : (a : ℝ) = -((b : ℝ) * Real.sqrt 3) := eq_neg_of_add_eq_zero_left h
      rw [this, neg_sq]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
    exact_mod_cast (show (a : ℝ) ^ 2 = 3 * (b : ℝ) ^ 2 by linarith)
  have hnat : a.natAbs ^ 2 = 3 * b.natAbs ^ 2 := by
    zify; simpa [sq_abs] using hsq
  have hzero : ∀ n : ℕ, ∀ m : ℕ, n ^ 2 = 3 * m ^ 2 → n = 0 ∧ m = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m hnm
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨rfl, by nlinarith⟩
      · have h3n2 : 3 ∣ n ^ 2 := ⟨m ^ 2, hnm⟩
        have h3n : 3 ∣ n := Nat.prime_three.dvd_of_dvd_pow h3n2
        obtain ⟨n', rfl⟩ := h3n
        have h3m2 : 3 ∣ m ^ 2 := ⟨n' ^ 2, by linarith⟩
        have h3m : 3 ∣ m := Nat.prime_three.dvd_of_dvd_pow h3m2
        obtain ⟨m', rfl⟩ := h3m
        have hlt : n' < 3 * n' := by omega
        have hsub : n' ^ 2 = 3 * m' ^ 2 := by linarith
        have ⟨hn', hm'⟩ := ih n' hlt m' hsub
        omega
  have ⟨ha, hb⟩ := hzero a.natAbs b.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp ha, Int.natAbs_eq_zero.mp hb⟩

private lemma evalC_injective : Function.Injective evalC := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective r
  let M := P %ₘ Φ₁₂Z
  have hmk_eq : AdjoinRoot.mk Φ₁₂Z P = AdjoinRoot.mk Φ₁₂Z M := by
    have hdiv := Polynomial.modByMonic_add_div P Φ₁₂Z
    have := congrArg (AdjoinRoot.mk Φ₁₂Z) hdiv
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at this
    exact this.symm
  rw [hmk_eq] at hr ⊢
  have hdeg : M.degree < 4 := by
    have h := Polynomial.degree_modByMonic_lt P Φ₁₂Z_monic
    rw [Polynomial.degree_eq_natDegree Φ₁₂Z_monic.ne_zero, Φ₁₂Z_natDegree] at h
    exact h
  have hM_expand : M = C (M.coeff 0) + C (M.coeff 1) * X + C (M.coeff 2) * X ^ 2 + C (M.coeff 3) * X ^ 3 := by
    ext n
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases h1 : n = 1
      · subst h1; simp
      · by_cases h2 : n = 2
        · subst h2; simp
        · by_cases h3 : n = 3
          · subst h3; simp
          · have hge : (4 : WithBot ℕ) ≤ n := by
              have : 4 ≤ n := by omega
              exact_mod_cast this
            have hlt : M.degree < n := lt_of_lt_of_le hdeg hge
            rw [Polynomial.coeff_eq_zero_of_degree_lt hlt]
            simp [h0, h1, h2, h3, Ne.symm h1]
  have heval_mk : ∀ Q : ℤ[X], evalC (AdjoinRoot.mk Φ₁₂Z Q) = eval₂ (Int.castRingHom ℂ) ζ₁₂ Q := by
    intro Q
    exact AdjoinRoot.lift_mk (f := Φ₁₂Z) (g := Q) (i := Int.castRingHom ℂ) (a := ζ₁₂) _
  set a := M.coeff 0
  set b := M.coeff 1
  set c := M.coeff 2
  set d := M.coeff 3
  rw [heval_mk, hM_expand] at hr
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow] at hr
  simp only [eq_intCast] at hr
  rw [ζ₁₂_pow_three, ζ₁₂_pow_two, ζ₁₂_eq] at hr
  have hre := congrArg Complex.re hr
  have him := congrArg Complex.im hr
  simp only [add_re, mul_re, div_ofNat_re, intCast_re, ofReal_re, I_re, intCast_im, ofReal_im,
    I_im, zero_re, add_im, mul_im, div_ofNat_im, zero_im, mul_zero, sub_zero, zero_mul, add_zero,
    zero_add, mul_one, one_re, one_im, sub_self, neg_zero] at hre him
  have hre' : ((2 * a + c : ℤ) : ℝ) + (b : ℝ) * Real.sqrt 3 = 0 := by
    push_cast; linear_combination 2 * hre
  have him' : ((b + 2 * d : ℤ) : ℝ) + (c : ℝ) * Real.sqrt 3 = 0 := by
    push_cast; linear_combination 2 * him
  have ⟨h2ac, hb0⟩ := irrational_sqrt3_lincomb hre'
  have ⟨hb2d, hc0⟩ := irrational_sqrt3_lincomb him'
  have ha0 : a = 0 := by omega
  have hd0 : d = 0 := by omega
  have hM0 : M = 0 := by rw [hM_expand]; simp [a, b, c, d, ha0, hb0, hc0, hd0]
  rw [hM0, map_zero]

private noncomputable def Φ₁₂Fp (p : ℕ) : (ZMod p)[X] := X ^ 4 - X ^ 2 + 1

private abbrev Rp (p : ℕ) := AdjoinRoot (Φ₁₂Fp p)

private noncomputable def zp (p : ℕ) : Rp p := AdjoinRoot.root (Φ₁₂Fp p)

private lemma zp_pow_four (p : ℕ) : zp p ^ 4 - zp p ^ 2 + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (Φ₁₂Fp p)
  rw [Φ₁₂Fp] at h
  simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, map_one] at h
  exact h

private noncomputable def redP (p : ℕ) : R12 →+* Rp p :=
  AdjoinRoot.lift ((AdjoinRoot.of (Φ₁₂Fp p)).comp (Int.castRingHom (ZMod p))) (zp p) (by
    rw [Φ₁₂Z]
    simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
    exact zp_pow_four p)

private lemma redP_z12 (p : ℕ) : redP p z12 = zp p :=
  AdjoinRoot.lift_root _

private lemma redP_intCast (p : ℕ) (n : ℤ) : redP p (n : R12) = (n : Rp p) := by
  exact map_intCast (redP p) n

private lemma Rp_two_ne_zero {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19) :
    (2 : Rp p) ≠ 0 := by
  intro h
  have hmk : AdjoinRoot.mk (Φ₁₂Fp p) (C (2 : ZMod p)) = 0 := by
    simpa [map_ofNat] using h
  have hdvd : Φ₁₂Fp p ∣ C (2 : ZMod p) := (AdjoinRoot.mk_eq_zero).mp hmk
  have h2ne : (2 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero (k := 2) hp24 (by norm_num) (by norm_num)
  have hdeg_le : (Φ₁₂Fp p).natDegree ≤ (C (2 : ZMod p)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd (C_ne_zero.mpr h2ne)
  have hdeg4 : (Φ₁₂Fp p).natDegree = 4 := by unfold Φ₁₂Fp; compute_degree!
  rw [hdeg4, natDegree_C] at hdeg_le
  omega

private lemma congruence_in_Rp {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19)
    {ε : ℤ} (hFeqG : Fp p ζ₁₂ = Gp p ζ₁₂) (hF : Fp p ζ₁₂ = (ε : ℂ) * (ζ₁₂ + ζ₁₂ ^ 2)) :
    (zp p - 1) ^ ((p - 1) / 2) = (ε : Rp p) * (zp p + zp p ^ 2) := by
  have : Nontrivial R12 := ⟨⟨0, 1, fun h => (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa using congrArg evalC h)⟩⟩
  let Q : R12[X] := (∏ r ∈ QR p, (C z12 - X ^ r.val)) - C ((ε : R12) * (z12 + z12 ^ 2))
  let Φp : R12[X] := ∑ j ∈ Finset.range p, X ^ j
  have hΦp_split : Φp = X ^ (p - 1) + ∑ j ∈ Finset.range (p - 1), X ^ j := by
    dsimp only [Φp]
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1]
    rw [Finset.sum_range_succ, add_comm]
  have hΦp_monic : Φp.Monic := by
    rw [hΦp_split]
    apply (monic_X_pow (p - 1)).add_of_left
    calc (∑ j ∈ Finset.range (p - 1), (X : R12[X]) ^ j).degree
        ≤ Finset.sup (Finset.range (p - 1)) (fun j => ((X : R12[X]) ^ j).degree) :=
          Polynomial.degree_sum_le _ _
      _ < ((X : R12[X]) ^ (p - 1)).degree := by
          rw [Finset.sup_lt_iff]
          · intro j hj
            rw [Finset.mem_range] at hj
            rw [degree_X_pow, degree_X_pow]
            exact_mod_cast hj
          · rw [degree_X_pow]; exact WithBot.bot_lt_coe _
  have hΦp_natDeg : Φp.natDegree = p - 1 := by
    rw [hΦp_split, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow (p - 1)
    · rw [natDegree_X_pow]
      refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j hj => ?_⟩
      rw [Finset.mem_range] at hj
      simp only [Function.comp_apply, natDegree_X_pow]
      exact hj
  let M : R12[X] := Q %ₘ Φp
  have hM_eq : M = 0 := by
    -- Show M.map evalC = 0 because it has degree < p - 1 and vanishes at all p - 1 roots ζp^a
    have hM_deg : (M.map evalC).degree < ((p - 1 : ℕ) : WithBot ℕ) := by
      have h1 : M.degree < Φp.degree := Polynomial.degree_modByMonic_lt Q hΦp_monic
      rw [Polynomial.degree_eq_natDegree hΦp_monic.ne_zero, hΦp_natDeg] at h1
      exact lt_of_le_of_lt Polynomial.degree_map_le h1
    have hM_roots : ∀ a ∈ Finset.Ico 1 p, (M.map evalC).IsRoot ((ζp p) ^ a) := by
      intro a ha
      rw [Finset.mem_Ico] at ha
      have hdiv := Polynomial.modByMonic_add_div Q Φp
      have hmap := congrArg (Polynomial.map evalC) hdiv
      rw [Polynomial.map_add, Polynomial.map_mul] at hmap
      have hev := congrArg (Polynomial.eval ((ζp p) ^ a)) hmap
      simp only [eval_add, eval_mul] at hev
      have hΦ_zero : (Φp.map evalC).eval ((ζp p) ^ a) = 0 := by
        dsimp only [Φp]
        rw [Polynomial.map_sum, eval_finsetSum]
        simp only [Polynomial.map_pow, map_X, eval_pow, eval_X]
        have hgeom : ((ζp p) ^ a - 1) * ∑ j ∈ Finset.range p, ((ζp p) ^ a) ^ j = ((ζp p) ^ a) ^ p - 1 := by
          rw [mul_comm, geom_sum_mul]
        have hpowp : ((ζp p) ^ a) ^ p = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, ζp_pow_p hp.out.ne_zero, one_pow]
        have hne1 : (ζp p) ^ a - 1 ≠ 0 := by
          intro h0
          have h1 : (ζp p) ^ a = 1 := sub_eq_zero.mp h0
          have hdvd := (isPrimitiveRoot_ζp hp.out.ne_zero).dvd_of_pow_eq_one a h1
          have := Nat.le_of_dvd ha.1 hdvd
          omega
        exact (mul_eq_zero.mp (by rw [hgeom, hpowp, sub_self])).resolve_left hne1
      have hQ_zero : (Q.map evalC).eval ((ζp p) ^ a) = 0 := by
        dsimp only [Q]
        rw [Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_C, eval_sub, eval_prod, eval_C]
        have heval_z12 : evalC z12 = ζ₁₂ := AdjoinRoot.lift_root _
        have hprod_eval : ∏ r ∈ QR p, eval ((ζp p) ^ a) ((C z12 - X ^ r.val).map evalC) =
            ∏ r ∈ QR p, (ζ₁₂ - (ζp p) ^ ((a : ZMod p) * r).val) := by
          refine Finset.prod_congr rfl fun r _ => ?_
          simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow, map_X, eval_sub,
            eval_C, eval_pow, eval_X, heval_z12]
          congr 1
          rw [← pow_mul, mul_comm a r.val, pow_mul, ← ζp_pow_zmod_mul]
        rw [hprod_eval, map_mul, map_add, map_pow, map_intCast, heval_z12]
        have ha_ne : (a : ZMod p) ≠ 0 := by
          intro h0
          have : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
          have := Nat.le_of_dvd ha.1 this; omega
        by_cases hsq : IsSquare (a : ZMod p)
        · have hperm : ∏ r ∈ QR p, (ζ₁₂ - (ζp p) ^ ((a : ZMod p) * r).val) = Fp p ζ₁₂ := by
            unfold Fp
            refine Finset.prod_bij (fun r _ => (a : ZMod p) * r) ?_ ?_ ?_ ?_
            · intro r hr
              rw [QR, Finset.mem_filter] at hr ⊢
              exact ⟨Finset.mem_univ _, mul_ne_zero ha_ne hr.2.1, hsq.mul hr.2.2⟩
            · intro r₁ _ r₂ _ h; exact mul_left_cancel₀ ha_ne h
            · intro r hr
              rw [QR, Finset.mem_filter] at hr
              refine ⟨(a : ZMod p)⁻¹ * r, ?_, by field_simp [ha_ne]⟩
              rw [QR, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero ha_ne) hr.2.1, ?_⟩
              exact (isSquare_inv_iff.mpr hsq).mul hr.2.2
            · intro r _; rfl
          rw [hperm, hF, sub_self]
        · have hperm : ∏ r ∈ QR p, (ζ₁₂ - (ζp p) ^ ((a : ZMod p) * r).val) = Gp p ζ₁₂ := by
            unfold Gp
            refine Finset.prod_bij (fun r _ => (a : ZMod p) * r) ?_ ?_ ?_ ?_
            · intro r hr
              rw [QR, Finset.mem_filter] at hr
              rw [NR, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, mul_ne_zero ha_ne hr.2.1, ?_⟩
              rw [mul_comm]
              exact not_isSquare_mul_of_square_nonsquare hr.2.1 hr.2.2 hsq
            · intro r₁ _ r₂ _ h; exact mul_left_cancel₀ ha_ne h
            · intro r hr
              rw [NR, Finset.mem_filter] at hr
              refine ⟨(a : ZMod p)⁻¹ * r, ?_, by field_simp [ha_ne]⟩
              rw [QR, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero ha_ne) hr.2.1, ?_⟩
              have hainv : ¬ IsSquare ((a : ZMod p)⁻¹) := fun h => hsq (isSquare_inv_iff.mp h)
              exact isSquare_mul_of_nonsquare (inv_ne_zero ha_ne) hr.2.1 hainv hr.2.2
            · intro r _; rfl
          rw [hperm, ← hFeqG, hF, sub_self]
      rw [hΦ_zero, zero_mul, add_zero, hQ_zero] at hev
      exact hev
    have hMmap0 : M.map evalC = 0 := by
      by_contra hne
      let S : Finset ℂ := (Finset.Ico 1 p).image (fun a => (ζp p) ^ a)
      have hScard : S.card = p - 1 := by
        rw [Finset.card_image_of_injOn]
        · exact Nat.card_Ico 1 p
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
          exact (isPrimitiveRoot_ζp hp.out.ne_zero).injOn_pow (Finset.mem_range.mpr ha.2) (Finset.mem_range.mpr hb.2) hab
      have hSsub : S.val ⊆ (M.map evalC).roots := by
        intro z hz
        rw [Finset.mem_val, Finset.mem_image] at hz
        obtain ⟨a, ha, rfl⟩ := hz
        exact (Polynomial.mem_roots hne).mpr (hM_roots a ha)
      have hle1 : S.card ≤ (M.map evalC).roots.card := by
        have hnd : S.val.Nodup := S.nodup
        exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hSsub)
      have hle2 : (M.map evalC).roots.card ≤ (M.map evalC).natDegree :=
        Polynomial.card_roots' (M.map evalC)
      have hlt : (M.map evalC).natDegree < p - 1 := by
        rw [Polynomial.degree_eq_natDegree hne] at hM_deg
        exact_mod_cast hM_deg
      omega
    ext n
    apply evalC_injective
    have := congrArg (fun f => f.coeff n) hMmap0
    simpa [Polynomial.coeff_map] using this
  have hQ_dvd : Q = Φp * (Q /ₘ Φp) := by
    have hdiv := Polynomial.modByMonic_add_div Q Φp
    rw [show Q %ₘ Φp = M from rfl, hM_eq, zero_add] at hdiv
    exact hdiv.symm
  have hev1 := congrArg (Polynomial.eval (1 : R12)) hQ_dvd
  have hΦp1 : Φp.eval (1 : R12) = (p : R12) := by
    dsimp only [Φp]
    rw [eval_finsetSum]
    simp
  have hQ1 : Q.eval (1 : R12) = (z12 - 1) ^ ((p - 1) / 2) - (ε : R12) * (z12 + z12 ^ 2) := by
    dsimp only [Q]
    rw [eval_sub, eval_prod, eval_C]
    simp only [eval_sub, eval_C, eval_pow, eval_X, one_pow, Finset.prod_const, card_QR hp24]
  rw [hQ1, eval_mul, hΦp1] at hev1
  have hred := congrArg (redP p) hev1
  simp only [map_sub, map_pow, map_mul, map_add, map_one, map_natCast, map_intCast, redP_z12] at hred
  have hp_zero : (p : Rp p) = 0 := by
    have : (p : Rp p) = (AdjoinRoot.of (Φ₁₂Fp p)) (p : ZMod p) :=
      (map_natCast (AdjoinRoot.of (Φ₁₂Fp p)) p).symm
    rw [this, ZMod.natCast_self, map_zero]
  rw [hp_zero, zero_mul] at hred
  exact sub_eq_zero.mp hred

private lemma hilbert90_in_Rp {p : ℕ} [hp : Fact p.Prime] (hp24 : p % 24 = 19)
    {ε : ℤ} (hε_pm : ε = 1 ∨ ε = -1)
    (hcong : (zp p - 1) ^ ((p - 1) / 2) = (ε : Rp p) * (zp p + zp p ^ 2))
    {s : ZMod p} (hs : s ^ 2 = 6) :
    - (-1 : ℤ) ^ ((p - 19) / 24) * ε = legendreSym p (2 + s).val := by
  let z : Rp p := zp p
  have hz4 : z ^ 4 - z ^ 2 + 1 = 0 := zp_pow_four p
  have hz6 : z ^ 6 = -1 := by linear_combination (z ^ 2 + 1) * hz4
  have hz12 : z ^ 12 = 1 := by rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, hz6]; norm_num
  let r3 : Rp p := 2 * z - z ^ 3
  have hr3_sq : r3 ^ 2 = 3 := by
    dsimp only [r3]; linear_combination (z ^ 2 - 3) * hz4
  -- Step 2b: reduce (z - 1)^((p-1)/2) to (2 - r3)^((p+1)/4)
  have hsq_z1 : (z - 1) ^ 2 = -(2 - r3) * z := by
    dsimp only [r3]; linear_combination hz4
  have hmul_z4 : (z - 1) * z ^ 4 = -(2 - r3) * (z + z ^ 2) := by
    dsimp only [r3]; linear_combination 2 * z * hz4
  let m := (p - 19) / 24
  have hhalf : (p - 1) / 2 = 1 + 2 * (6 * m + 4) := by omega
  have hquarter : (p + 1) / 4 = 1 + (6 * m + 4) := by omega
  have hlhs : (z - 1) ^ ((p - 1) / 2) =
      - ((-1 : Rp p) ^ m) * (z + z ^ 2) * (2 - r3) ^ ((p + 1) / 4) := by
    rw [hhalf, pow_add, pow_one, pow_mul, hsq_z1, mul_pow]
    have hev : Even (6 * m + 4) := ⟨3 * m + 2, by ring⟩
    have hneg_pow : (-(2 - r3)) ^ (6 * m + 4) = (2 - r3) ^ (6 * m + 4) := by
      rw [neg_eq_neg_one_mul, mul_pow, hev.neg_one_pow, one_mul]
    have hz_pow : z ^ (6 * m + 4) = (-1 : Rp p) ^ m * z ^ 4 := by
      rw [pow_add, pow_mul, hz6]
    rw [hneg_pow, hz_pow]
    calc (z - 1) * ((2 - r3) ^ (6 * m + 4) * ((-1 : Rp p) ^ m * z ^ 4))
        = (-1 : Rp p) ^ m * ((z - 1) * z ^ 4) * (2 - r3) ^ (6 * m + 4) := by ring
      _ = (-1 : Rp p) ^ m * (-(2 - r3) * (z + z ^ 2)) * (2 - r3) ^ (6 * m + 4) := by rw [hmul_z4]
      _ = - ((-1 : Rp p) ^ m) * (z + z ^ 2) * ((2 - r3) ^ 1 * (2 - r3) ^ (6 * m + 4)) := by ring
      _ = - ((-1 : Rp p) ^ m) * (z + z ^ 2) * (2 - r3) ^ ((p + 1) / 4) := by rw [← pow_add, ← hquarter]
  -- Cancel unit (z + z^2)
  have hunit : (z + z ^ 2) * (-(z ^ 3 - z ^ 2 + 1) * z ^ 4) = 1 := by
    linear_combination -(z ^ 5 + z ^ 2 + 1) * hz4
  have hstep2 : (2 - r3) ^ ((p + 1) / 4) = ((- (-1 : ℤ) ^ m * ε : ℤ) : Rp p) := by
    have heq : - ((-1 : Rp p) ^ m) * (z + z ^ 2) * (2 - r3) ^ ((p + 1) / 4) =
        (ε : Rp p) * (z + z ^ 2) := hlhs.symm.trans hcong
    have hmul := congrArg (fun a => a * (-(z ^ 3 - z ^ 2 + 1) * z ^ 4)) heq
    have h1 : - ((-1 : Rp p) ^ m) * (2 - r3) ^ ((p + 1) / 4) = (ε : Rp p) := by
      linear_combination hmul - (- ((-1 : Rp p) ^ m) * (2 - r3) ^ ((p + 1) / 4) - (ε : Rp p)) * hunit
    have hsq_m : (-1 : Rp p) ^ m * (-1 : Rp p) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    push_cast
    linear_combination (- ((-1 : Rp p) ^ m)) * h1 - (2 - r3) ^ ((p + 1) / 4) * hsq_m
  -- Step 3: Hilbert 90 in Rp
  have : CharP (Rp p) p := charP_of_injective_algebraMap (by
    -- algebraMap (ZMod p) (Rp p) is AdjoinRoot.of (Φ₁₂Fp p)
    intro a b hab
    have hsub : AdjoinRoot.mk (Φ₁₂Fp p) (C (a - b)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hdvd : Φ₁₂Fp p ∣ C (a - b) := AdjoinRoot.mk_eq_zero.mp hsub
    by_contra hne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd (C_ne_zero.mpr (sub_ne_zero.mpr hne))
    have hdeg4 : (Φ₁₂Fp p).natDegree = 4 := by unfold Φ₁₂Fp; compute_degree!
    rw [hdeg4, natDegree_C] at hdeg_le
    omega) p
  have hz_frob : z ^ p = -z := by
    have hp_eq : p = 12 * (2 * m + 1) + 7 := by omega
    calc z ^ p = z ^ (12 * (2 * m + 1) + 7) := congrArg (z ^ ·) hp_eq
      _ = (z ^ 12) ^ (2 * m + 1) * (z ^ 6 * z) := by rw [pow_add, pow_mul, show z ^ 7 = z ^ 6 * z by ring]
      _ = -z := by rw [hz12, one_pow, one_mul, hz6]; ring
  have hr3_frob : r3 ^ p = -r3 := by
    dsimp only [r3]
    rw [sub_pow_char, mul_pow, ← pow_mul, mul_comm 3 p, pow_mul, hz_frob]
    have h2p : (2 : Rp p) ^ p = 2 := by
      have h2eq : (2 : Rp p) = algebraMap (ZMod p) (Rp p) 2 := (map_ofNat (algebraMap (ZMod p) (Rp p)) 2).symm
      rw [h2eq, ← map_pow, ZMod.pow_card]
    rw [h2p]; ring
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hs
    exact (by simpa using zmod_nat_ne_zero (k := 6) hp24 (by norm_num) (by norm_num) : (6 : ZMod p) ≠ 0) hs.symm
  have h2s_ne : (2 + s : ZMod p) ≠ 0 := by
    intro h0
    have : (2 : ZMod p) = 0 := by linear_combination -hs + (s - 2) * h0
    exact (by simpa using zmod_nat_ne_zero (k := 2) hp24 (by norm_num) (by norm_num) : (2 : ZMod p) ≠ 0) this
  let ι : ZMod p →+* Rp p := algebraMap (ZMod p) (Rp p)
  let sR : Rp p := ι s
  let sInvR : Rp p := ι s⁻¹
  have hsR_sq : sR ^ 2 = 6 := by
    dsimp only [sR, ι]; rw [← map_pow, hs, map_ofNat]
  have hsR_mul : sR * sInvR = 1 := by
    dsimp only [sR, sInvR, ι]; rw [← map_mul, mul_inv_cancel₀ hs_ne, map_one]
  have hsInvR_frob : sInvR ^ p = sInvR := by
    dsimp only [sInvR, ι]; rw [← map_pow, ZMod.pow_card]
  let α : Rp p := (3 - r3) * sInvR
  have hα_sq : α ^ 2 = 2 - r3 := by
    dsimp only [α]
    have h6s : 6 * sInvR ^ 2 = 1 := by
      have : (sR * sInvR) ^ 2 = 1 := by rw [hsR_mul, one_pow]
      linear_combination this - sInvR ^ 2 * hsR_sq
    linear_combination sInvR ^ 2 * hr3_sq + (2 - r3) * h6s
  have hα_frob : α ^ p = (3 + r3) * sInvR := by
    dsimp only [α]
    rw [mul_pow, sub_pow_char, hr3_frob, hsInvR_frob]
    have h3p : (3 : Rp p) ^ p = 3 := by
      have h3eq : (3 : Rp p) = ι 3 := (map_ofNat ι 3).symm
      rw [h3eq, ← map_pow, ZMod.pow_card]
    rw [h3p]; ring
  have hα_norm : α * α ^ p = 1 := by
    rw [hα_frob]
    dsimp only [α]
    have h6s : 6 * sInvR ^ 2 = 1 := by
      have : (sR * sInvR) ^ 2 = 1 := by rw [hsR_mul, one_pow]
      linear_combination this - sInvR ^ 2 * hsR_sq
    linear_combination -sInvR ^ 2 * hr3_sq + h6s
  let β : Rp p := 1 + α
  have hβ_frob : β ^ p = α ^ p * β := by
    dsimp only [β]
    rw [add_pow_char, one_pow]
    linear_combination hα_norm.symm
  have hβ_norm : β * β ^ p = ι (2 + s) := by
    have hsum : α + α ^ p = sR := by
      rw [hα_frob]; dsimp only [α]
      have h6s : 6 * sInvR = sR := by
        linear_combination sR * hsR_mul - sInvR * hsR_sq
      linear_combination h6s
    have hι : ι (2 + s) = 2 + sR := by rw [map_add, map_ofNat]
    rw [hβ_frob, hι]
    calc β * (α ^ p * β) = (1 + α) * (α ^ p * (1 + α)) := rfl
      _ = (α * α ^ p) * (1 + α) + α ^ p + α * α ^ p := by ring
      _ = 1 * (1 + α) + α ^ p + 1 := by rw [hα_norm]
      _ = 2 + (α + α ^ p) := by ring
      _ = 2 + sR := by rw [hsum]
  have hα_β : α * ι (2 + s) = β ^ 2 := by
    rw [← hβ_norm, ← mul_assoc, mul_comm α β, mul_assoc, hβ_frob]
    linear_combination β ^ 2 * hα_norm
  have hpow_eq := congrArg (fun a => a ^ ((p + 1) / 2)) hα_β
  rw [mul_pow, ← pow_mul, show 2 * ((p + 1) / 2) = p + 1 by omega, pow_succ', hβ_norm] at hpow_eq
  have hpow_α : α ^ ((p + 1) / 2) = (2 - r3) ^ ((p + 1) / 4) := by
    rw [show (p + 1) / 2 = 2 * ((p + 1) / 4) by omega, pow_mul, hα_sq]
  have hpow_2s : (ι (2 + s)) ^ ((p + 1) / 2) = ι (2 + s) * (ι (2 + s)) ^ ((p - 1) / 2) := by
    rw [← pow_succ', show (p - 1) / 2 + 1 = (p + 1) / 2 by omega]
  rw [hpow_α, hpow_2s] at hpow_eq
  have hcancel : (2 - r3) ^ ((p + 1) / 4) * (ι (2 + s)) ^ ((p - 1) / 2) = 1 := by
    have hmul := congrArg (fun a => a * ι (2 + s)⁻¹) hpow_eq
    have hinv : ι (2 + s) * ι (2 + s)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h2s_ne, map_one]
    linear_combination hmul - ((2 - r3) ^ ((p + 1) / 4) * (ι (2 + s)) ^ ((p - 1) / 2) - 1) * hinv
  have heuler : (ι (2 + s)) ^ ((p - 1) / 2) = ((legendreSym p (2 + s).val : ℤ) : Rp p) := by
    rw [← map_pow]
    have hleg := legendreSym.eq_pow p ((2 + s).val : ℤ)
    have hdiv2 : p / 2 = (p - 1) / 2 := by omega
    rw [hdiv2] at hleg
    have hcast : (((2 + s).val : ℤ) : ZMod p) = 2 + s := by
      push_cast; exact ZMod.natCast_zmod_val _
    rw [hcast] at hleg
    rw [← hleg, map_intCast]
  rw [hstep2, heuler] at hcancel
  have hleg_sq : (legendreSym p (2 + s).val) ^ 2 = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    apply jacobiSym.sq_one
    have hne : ((2 + s).val : ZMod p) ≠ 0 := by rwa [ZMod.natCast_zmod_val]
    have hndvd : ¬ p ∣ (2 + s).val := fun h => hne ((ZMod.natCast_eq_zero_iff _ p).mpr h)
    have hcop : Nat.Coprime (2 + s).val p := (hp.out.coprime_iff_not_dvd.mpr hndvd).symm
    exact_mod_cast hcop
  have hdiff_zero : (((- (-1 : ℤ) ^ m * ε) - legendreSym p (2 + s).val : ℤ) : Rp p) = 0 := by
    have hsqR : ((legendreSym p (2 + s).val : ℤ) : Rp p) ^ 2 = 1 := by
      rw [← Int.cast_pow, hleg_sq, Int.cast_one]
    rw [Int.cast_sub]
    linear_combination ((legendreSym p (2 + s).val : ℤ) : Rp p) * hcancel
      - ((- (-1 : ℤ) ^ m * ε : ℤ) : Rp p) * hsqR
  -- Both sides are in {1, -1}, and 2 ≠ 0 in Rp p!
  have hleft_pm : (- (-1 : ℤ) ^ m * ε) = 1 ∨ (- (-1 : ℤ) ^ m * ε) = -1 := by
    rcases Nat.even_or_odd m with hm | hm
    · rcases hε_pm with rfl | rfl <;> [right; left] <;> simp [hm.neg_one_pow]
    · rcases hε_pm with rfl | rfl <;> [left; right] <;> simp [hm.neg_one_pow]
  have hright_pm : legendreSym p (2 + s).val = 1 ∨ legendreSym p (2 + s).val = -1 :=
    sq_eq_one_iff.mp hleg_sq
  have h2ne : (2 : Rp p) ≠ 0 := Rp_two_ne_zero hp24
  rcases hleft_pm with hl | hl <;> rcases hright_pm with hr | hr
  · rw [hl, hr]
  · exfalso; rw [hl, hr] at hdiff_zero; norm_num at hdiff_zero; exact h2ne hdiff_zero
  · exfalso; rw [hl, hr] at hdiff_zero; norm_num at hdiff_zero; exact h2ne hdiff_zero
  · rw [hl, hr]

end OMA.P_mo_338876

theorem OMA.solution : type_of% @OMA.S_mo_338876.main := by
  intro p hp hp24 x y hpxy
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hFeqG, ε, hε_pm, hF⟩ := OMA.P_mo_338876.Fp_eq_Gp_and_sign hp24
  have hcong := OMA.P_mo_338876.congruence_in_Rp hp24 hFeqG hF
  have hsq6 : IsSquare (6 : ZMod p) := by
    simpa using ZMod.isSquare_of_jacobiSym_eq_one (a := 6) (p := p) (OMA.P_mo_338876.jacobi_six_of_mod24 hp24)
  obtain ⟨s, hs⟩ := hsq6
  have hs2 : s ^ 2 = 6 := by rw [sq, ← hs]
  have h1 := OMA.P_mo_338876.hilbert90_in_Rp hp24 hε_pm hcong hs2
  have h2 := OMA.P_mo_338876.legendre_two_add_s_eq_neg_pow_x hp24 hpxy hs2
  have hε_eq : ε = (-1 : ℤ) ^ ((p - 19) / 24 + x.natAbs) := by
    have h3 : - (-1 : ℤ) ^ ((p - 19) / 24) * ε = - (-1 : ℤ) ^ x.natAbs := h1.trans h2
    have hsq_m : (-1 : ℤ) ^ ((p - 19) / 24) * (-1 : ℤ) ^ ((p - 19) / 24) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [pow_add]
    linear_combination - ((-1 : ℤ) ^ ((p - 19) / 24)) * h3 - ε * hsq_m
  rw [OMA.P_mo_338876.s_eq_Fp hp24, hF, hε_eq, OMA.P_mo_338876.ζ₁₂_add_sq]
  congr 1
  have hpow_zpow : ((-1 : ℂ) ^ (((((p - 19) / 24 : ℕ) : ℤ) + x))) =
      (((-1 : ℤ) ^ ((p - 19) / 24 + x.natAbs) : ℤ) : ℂ) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
    push_cast
    rw [pow_add]
    congr 1
    rcases Int.natAbs_eq x with hx | hx
    · conv_lhs => rw [hx, zpow_natCast]
    · conv_lhs => rw [hx, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  exact hpow_zpow.symm
