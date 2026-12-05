import OMAStatements.S_arxiv_1910_11989
import Mathlib

/-!
Proof of the `n = 2` theorem of arXiv:1910.11989 (Hou, Sze): for `p > 3`, `f_b(X) = X + (X^p - X + b)⁻¹`
permutes `𝔽_(p^2)` if and only if `Tr(b) = ±1`.

Write `y(x) = x^p - x + b` and `t = Tr(b) = b + b^p`. Then `y^p = t - y`, so `y ≠ 0`, and
`y(f(x)) = h(y(x))` with `h(y) = y + (y^p)⁻¹ - y⁻¹`. The values of `y` form the line
`b + 𝔽_p ω`, `ω = z^p - z` for any `z` outside `𝔽_p`.

* If `t^2 = 1` and `f(x₁) = f(x₂)`, then `h(y₁) = h(y₂)`. If `y₁ ≠ y₂` this forces
  `4 (y₁ - y₂)^2 = r^2` with `r = (2y₁ - t)(2y₂ - t) + 3`. Since `(y₁ - y₂)^p = -(y₁ - y₂)` and
  `r^p = r`, this gives `y₁ = y₂`, hence `x₁ = x₂`.
* If `f` is a permutation, `h` permutes the line, so `∑ h(y)^2 = ∑ y^2` over the line. On the line
  `y⁻¹ = (y^(p-1) + 1)/t` and `y⁻² = (t y^(p-2) + y^(p-1) + 1)/t^2`, and the power sums
  `∑ y^k` vanish for `k < p - 1` while `∑ y^(p-1) = 1`, so `∑ y⁻¹ = 1/t` and `∑ y⁻² = 1/t^2`.
  Expanding gives `∑ (h(y)^2 - y^2) = 2 - 2/t^2`, so `t^2 = 1`.
-/

namespace OMA.P_arxiv_1910_11989

section core

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [hpf : Fact p.Prime] [CharP K p]

lemma frob2 (hcard : Fintype.card K = p ^ 2) (x : K) : (x ^ p) ^ p = x := by
  rw [← pow_mul, ← sq, ← hcard]; exact FiniteField.pow_card x

lemma natCast_pow_p (n : ℕ) : ((n : K)) ^ p = n := by
  have := map_natCast (frobenius K p) n
  rwa [frobenius_def] at this

lemma two_ne (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_two).1 this)

/-- Sufficiency: if `t = b + b^p` satisfies `t^2 = 1` then `f_b` is injective. -/
theorem fwd (hcard : Fintype.card K = p ^ 2) (hp2 : p ≠ 2) (b t : K) (ht : b + b ^ p = t)
    (ht1 : t ^ 2 = 1) : Function.Injective (fun x : K => x + (x ^ p - x + b)⁻¹) := by
  have hp0 : p ≠ 0 := hpf.out.ne_zero
  have htp : t ^ p = t := by
    rw [← ht, add_pow_char, frob2 hcard]; ring
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht1
  have hy : ∀ x : K, (x ^ p - x + b) ^ p = t - (x ^ p - x + b) := by
    intro x; rw [add_pow_char, sub_pow_char, frob2 hcard]; linear_combination ht
  have hy0 : ∀ x : K, x ^ p - x + b ≠ 0 := by
    intro x h0; have := hy x; rw [h0, zero_pow hp0] at this
    exact ht0 (by linear_combination -this)
  have hyp0 : ∀ x : K, t - (x ^ p - x + b) ≠ 0 := by
    intro x; rw [← hy x]; exact pow_ne_zero _ (hy0 x)
  intro x1 x2 h
  simp only at h
  have hAp := hy x1
  have hBp := hy x2
  have hA0 := hy0 x1
  have hB0 := hy0 x2
  have hAt := hyp0 x1
  have hBt := hyp0 x2
  generalize hA : x1 ^ p - x1 + b = A at h hAp hA0 hAt
  generalize hB : x2 ^ p - x2 + b = B at h hBp hB0 hBt
  have hx : x1 - x2 = B⁻¹ - A⁻¹ := by linear_combination h
  have hxp : x1 ^ p - x2 ^ p = (t - B)⁻¹ - (t - A)⁻¹ := by
    have := congrArg (fun z => z ^ p) hx
    simp only [sub_pow_char, inv_pow, hAp, hBp] at this
    exact this
  have hE : A - B = (t - B)⁻¹ - (t - A)⁻¹ - B⁻¹ + A⁻¹ := by
    linear_combination -hA + hB - hx + hxp
  have hAB : A = B := by
    by_contra hne
    have hAi : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
    have hBi : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0
    have hPi : (t - A) * (t - A)⁻¹ = 1 := mul_inv_cancel₀ hAt
    have hQi : (t - B) * (t - B)⁻¹ = 1 := mul_inv_cancel₀ hBt
    have hbr0 : (A - B) * (A * B * (t - A) * (t - B) + A * B + (t - A) * (t - B)) = 0 := by
      linear_combination (A * B * (t - A) * (t - B)) * hE + (A * B * (t - A)) * hQi
        - (A * B * (t - B)) * hPi - (A * (t - A) * (t - B)) * hBi
        + (B * (t - A) * (t - B)) * hAi
    have hbr : A * B * (t - A) * (t - B) + A * B + (t - A) * (t - B) = 0 := by
      rcases mul_eq_zero.1 hbr0 with h' | h'
      · exact absurd (sub_eq_zero.1 h') hne
      · exact h'
    set r := (2 * A - t) * (2 * B - t) + 3 with hr
    have hkey : 4 * (A - B) ^ 2 = r ^ 2 := by
      linear_combination (-16) * hbr
        + (-4 * A ^ 2 + 4 * A * t - 4 * B ^ 2 + 4 * B * t - t ^ 2 + 9) * ht1
    have hep : (A - B) ^ p = -(A - B) := by
      rw [sub_pow_char, hAp, hBp]; ring
    have hrp : r ^ p = r := by
      have h2 : (2 : K) ^ p = 2 := by exact_mod_cast natCast_pow_p (K := K) (p := p) 2
      have h3 : (3 : K) ^ p = 3 := by exact_mod_cast natCast_pow_p (K := K) (p := p) 3
      rw [hr, add_pow_char, mul_pow, sub_pow_char, sub_pow_char, mul_pow, mul_pow, h2, h3,
        htp, hAp, hBp]
      ring
    have h2 := two_ne (K := K) hp2
    have hfac : (2 * (A - B) - r) * (2 * (A - B) + r) = 0 := by linear_combination hkey
    have hne' : A - B ≠ 0 := sub_ne_zero.2 hne
    have h2p : (2 : K) ^ p = 2 := by exact_mod_cast natCast_pow_p (K := K) (p := p) 2
    rcases mul_eq_zero.1 hfac with h' | h'
    · have e1 : 2 * (A - B) = r := by linear_combination h'
      have e2 := congrArg (fun z => z ^ p) e1
      rw [mul_pow, h2p, hep, hrp] at e2
      have : (2 : K) * 2 * (A - B) = 0 := by linear_combination e1 - e2
      exact hne' (by simpa [h2] using this)
    · have e1 : 2 * (A - B) = -r := by linear_combination h'
      have e2 := congrArg (fun z => z ^ p) e1
      rw [mul_pow, h2p, hep, neg_pow, hrp] at e2
      have hodd : Odd p := hpf.out.odd_of_ne_two hp2
      rw [hodd.neg_one_pow] at e2
      have : (2 : K) * 2 * (A - B) = 0 := by linear_combination e1 - e2
      exact hne' (by simpa [h2] using this)
  have : B⁻¹ - A⁻¹ = 0 := by rw [hAB]; ring
  rw [this] at hx
  exact sub_eq_zero.1 hx


/-- Necessity: if `f_b` is injective then `t^2 = 1`, by comparing `∑ h(y)^2` and `∑ y^2` over the
line `y ∈ b + 𝔽_p ω` on which `y ↦ h(y) = y + (y^p)⁻¹ - y⁻¹` is a permutation. -/
theorem bwd (hcard : Fintype.card K = p ^ 2) (hp3 : 3 < p) (b t : K) (ht : b + b ^ p = t)
    (ht0 : t ≠ 0) (hinj : Function.Injective (fun x : K => x + (x ^ p - x + b)⁻¹)) :
    t ^ 2 = 1 := by
  classical
  have hp0 : p ≠ 0 := hpf.out.ne_zero
  set ι : ZMod p →+* K := ZMod.castHom (dvd_refl p) K with hι
  have hιp : ∀ c : ZMod p, (ι c) ^ p = ι c := fun c => by rw [← map_pow, ZMod.pow_card]
  have htp : t ^ p = t := by rw [← ht, add_pow_char, frob2 hcard]; ring
  have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
  obtain ⟨z, hz⟩ : ∃ z : K, z ^ p ≠ z := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hsub : (Finset.univ : Finset K) ⊆
        ((Polynomial.X ^ p - Polynomial.X : Polynomial K).roots.toFinset) := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots
        (FiniteField.X_pow_card_sub_X_ne_zero K hpf.out.one_lt)]
      simp [hall x]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, hcard] at h1
    have h2 := (Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' (Polynomial.X ^ p - Polynomial.X : Polynomial K))
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq K hpf.out.one_lt] at h2
    have : p ^ 2 ≤ p := h1.trans h2
    nlinarith
  set ω := z ^ p - z with hω
  have hω0 : ω ≠ 0 := sub_ne_zero.2 hz
  have hωp : ω ^ p = -ω := by rw [hω, sub_pow_char, frob2 hcard]; ring
  have hωp1 : ω ^ (p - 1) = -1 := by
    have : ω * ω ^ (p - 1) = ω * (-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpf.out.one_lt.le, hωp]; ring
    exact mul_left_cancel₀ hω0 this
  -- the `𝔽_p`-coordinates `(c₁, c₂) ↦ c₁ + c₂ z`
  let Φ : ZMod p × ZMod p → K := fun c => ι c.1 + ι c.2 * z
  have hΦinj : Function.Injective Φ := by
    rintro ⟨c1, c2⟩ ⟨d1, d2⟩ h
    simp only [Φ] at h
    by_cases h2 : c2 = d2
    · subst h2
      have : ι c1 = ι d1 := by linear_combination h
      exact Prod.ext (ι.injective this) rfl
    · exfalso
      have hne : ι c2 - ι d2 ≠ 0 := by
        rw [← map_sub]; exact (map_ne_zero ι).2 (sub_ne_zero.2 h2)
      have hzv : z = ι ((d1 - c1) / (c2 - d2)) := by
        rw [map_div₀, map_sub, map_sub, eq_div_iff hne]; linear_combination h
      apply hz; rw [hzv, hιp]
  have hΦbij : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hΦinj, ?_⟩
    rw [Fintype.card_prod, ZMod.card, hcard, sq]
  have hy : ∀ x : K, (x ^ p - x + b) ^ p = t - (x ^ p - x + b) := by
    intro x; rw [add_pow_char, sub_pow_char, frob2 hcard]; linear_combination ht
  have hy0 : ∀ x : K, x ^ p - x + b ≠ 0 := by
    intro x h0; have := hy x; rw [h0, zero_pow hp0] at this
    exact ht0 (by linear_combination -this)
  let Y : ZMod p → K := fun c => ι c * ω + b
  have hYx : ∀ c, (ι c * z) ^ p - ι c * z + b = Y c := by
    intro c; simp only [Y, hω]; rw [mul_pow, hιp]; ring
  have hYp : ∀ c, (Y c) ^ p = t - Y c := by intro c; rw [← hYx]; exact hy _
  have hY0 : ∀ c, Y c ≠ 0 := fun c => by rw [← hYx]; exact hy0 _
  have hYinj : Function.Injective Y := by
    intro c d h; simp only [Y] at h
    have : ι c * ω = ι d * ω := by linear_combination h
    exact ι.injective (mul_right_cancel₀ hω0 this)
  let h : K → K := fun w => w + (w ^ p)⁻¹ - w⁻¹
  have hyf : ∀ x : K, (x + (x ^ p - x + b)⁻¹) ^ p - (x + (x ^ p - x + b)⁻¹) + b
      = h (x ^ p - x + b) := by
    intro x; simp only [h, add_pow_char, inv_pow]; ring
  have hφΦ : ∀ c, (Φ c) ^ p - Φ c + b = Y c.2 := by
    intro c; simp only [Φ, Y, hω, add_pow_char, mul_pow, hιp]; ring
  let Φe := Equiv.ofBijective Φ hΦbij
  let σ : ZMod p → ZMod p := fun c => (Φe.symm (ι c * z + ((ι c * z) ^ p - ι c * z + b)⁻¹)).2
  have hσ : ∀ c, h (Y c) = Y (σ c) := by
    intro c
    rw [← hYx, ← hyf]
    have : ι c * z + ((ι c * z) ^ p - ι c * z + b)⁻¹ =
        Φ (Φe.symm (ι c * z + ((ι c * z) ^ p - ι c * z + b)⁻¹)) :=
      (Φe.apply_symm_apply _).symm
    rw [this, hφΦ]
  have hσinj : Function.Injective σ := by
    intro c d hcd
    have hh : h (Y c) = h (Y d) := by rw [hσ, hσ, hcd]
    simp only [h] at hh
    have hx1 := hYx c
    have hy2 : (ι c * z + (Y c)⁻¹ - (Y d)⁻¹) ^ p - (ι c * z + (Y c)⁻¹ - (Y d)⁻¹) + b = Y d := by
      rw [sub_pow_char, add_pow_char, inv_pow, inv_pow]
      linear_combination hx1 + hh
    have hf : (ι c * z + (Y c)⁻¹ - (Y d)⁻¹) +
        ((ι c * z + (Y c)⁻¹ - (Y d)⁻¹) ^ p - (ι c * z + (Y c)⁻¹ - (Y d)⁻¹) + b)⁻¹ =
        (ι c * z) + ((ι c * z) ^ p - ι c * z + b)⁻¹ := by
      rw [hy2, hx1]; ring
    have h3 := hinj hf
    have : (Y c)⁻¹ = (Y d)⁻¹ := by linear_combination h3
    exact hYinj (inv_injective this)
  have hσbij : Function.Bijective σ := Finite.injective_iff_bijective.1 hσinj
  have hsum : ∑ c, (h (Y c)) ^ 2 = ∑ c, (Y c) ^ 2 := by
    simp_rw [hσ]
    exact Equiv.sum_comp (Equiv.ofBijective σ hσbij) (fun c => (Y c) ^ 2)
  -- power sums over `𝔽_p` and over the line
  have hsumpow : ∀ m : ℕ, m < p - 1 → ∑ c : ZMod p, (ι c) ^ m = 0 := by
    intro m hm
    simp_rw [← map_pow]
    rw [← map_sum, FiniteField.sum_pow_lt_card_sub_one _ _ (by rwa [ZMod.card]), map_zero]
  have hsumpow1 : ∑ c : ZMod p, (ι c) ^ (p - 1) = -1 := by
    simp_rw [← map_pow]
    rw [← map_sum]
    have hc : ∀ c : ZMod p, c ^ (p - 1) = 1 - if c = 0 then 1 else 0 := by
      intro c
      split_ifs with hc
      · rw [hc, zero_pow (by omega)]; ring
      · rw [ZMod.pow_card_sub_one_eq_one hc]; ring
    simp_rw [hc]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  have hPS : ∀ k, k ≤ p - 1 → ∑ c, (Y c) ^ k = if k = p - 1 then 1 else 0 := by
    intro k hk
    simp only [Y]
    simp_rw [add_pow, mul_pow]
    rw [Finset.sum_comm]
    have hm : ∀ m ∈ Finset.range (k + 1),
        ∑ c, (ι c) ^ m * ω ^ m * b ^ (k - m) * (k.choose m : K) =
        (∑ c, (ι c) ^ m) * (ω ^ m * b ^ (k - m) * (k.choose m : K)) := by
      intro m _; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun c _ => ?_); ring
    rw [Finset.sum_congr rfl hm]
    split_ifs with hk1
    · subst hk1
      rw [Finset.sum_eq_single (p - 1)]
      · rw [hsumpow1, hωp1]; simp
      · intro m hm hne
        rw [hsumpow m (by have := Finset.mem_range.1 hm; omega)]; ring
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · apply Finset.sum_eq_zero
      intro m hm
      rw [hsumpow m (by have := Finset.mem_range.1 hm; omega)]; ring
  have hone : ∑ _c : ZMod p, (1 : K) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hpK, zero_mul]
  -- `y⁻¹` and `y⁻²` as polynomials of degree `< p` on the line
  have hinv1 : ∀ c, (Y c)⁻¹ = ((Y c) ^ (p - 1) + 1) * t⁻¹ := by
    intro c
    have hpp : (Y c) ^ p = Y c * (Y c) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpf.out.one_lt.le]
    have key : Y c * ((Y c) ^ (p - 1) + 1) = t := by linear_combination hYp c - hpp
    calc (Y c)⁻¹ = (Y c)⁻¹ * (Y c * ((Y c) ^ (p - 1) + 1)) * t⁻¹ := by
          rw [key, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
      _ = ((Y c) ^ (p - 1) + 1) * t⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ (hY0 c), one_mul]
  have hinv2 : ∀ c, ((Y c)⁻¹) ^ 2 = (t * (Y c) ^ (p - 2) + (Y c) ^ (p - 1) + 1) * (t⁻¹) ^ 2 := by
    intro c
    have hpp1 : (Y c) ^ (p - 1) = Y c * (Y c) ^ (p - 2) := by
      rw [← pow_succ']; congr 1; omega
    have hpp2 : (Y c) ^ p = (Y c) ^ 2 * (Y c) ^ (p - 2) := by
      rw [← pow_add]; congr 1; omega
    have key : (Y c) ^ 2 * (t * (Y c) ^ (p - 2) + (Y c) ^ (p - 1) + 1) = t ^ 2 := by
      linear_combination (Y c) ^ 2 * hpp1 - (t + Y c) * hpp2 + (t + Y c) * hYp c
    have hY2 : (Y c) ^ 2 ≠ 0 := pow_ne_zero _ (hY0 c)
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero _ ht0
    rw [inv_pow, inv_pow, eq_mul_inv_iff_mul_eq₀ ht2, ← key, inv_mul_cancel_left₀ hY2]
  have hs1 : ∑ c, (Y c)⁻¹ = t⁻¹ := by
    simp_rw [hinv1]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, hPS (p - 1) le_rfl, hone]; simp
  have hs2 : ∑ c, ((Y c)⁻¹) ^ 2 = (t⁻¹) ^ 2 := by
    simp_rw [hinv2]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hPS (p - 2) (by omega), hPS (p - 1) le_rfl, hone, if_neg (by omega)]; simp
  -- the pointwise identity for `h(y)^2 - y^2`
  have hpt : ∀ c, (h (Y c)) ^ 2 - (Y c) ^ 2 = 2 * t * ((Y c)⁻¹) ^ p - 4
      + (((Y c)⁻¹) ^ 2) ^ p - 2 * t⁻¹ * (Y c)⁻¹ - 2 * t⁻¹ * ((Y c)⁻¹) ^ p + ((Y c)⁻¹) ^ 2 := by
    intro c
    have hYt : t - Y c ≠ 0 := by rw [← hYp]; exact pow_ne_zero _ (hY0 c)
    have hY := hY0 c
    simp only [h]
    rw [← pow_mul, mul_comm 2 p, pow_mul, inv_pow, hYp c]
    field_simp
    ring
  have htot := Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => hpt c)
  rw [Finset.sum_sub_distrib, hsum, sub_self] at htot
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_pow_char, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hpK,
    hs1, hs2] at htot
  rw [inv_pow, htp] at htot
  have : ((t⁻¹) ^ 2) ^ p = (t⁻¹) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, inv_pow, htp]
  rw [this] at htot
  have h2 := two_ne (K := K) (p := p) (by omega)
  field_simp at htot
  have : (2 : K) * (t ^ 2 - 1) = 0 := by linear_combination -htot
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' h2
  · linear_combination h'

end core

end OMA.P_arxiv_1910_11989

namespace OMA.P_arxiv_1910_11989

theorem main_proof : type_of% @OMA.S_arxiv_1910_11989.main := by
  intro p _ hp3 b hb
  classical
  let _ : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)]
  have htr : algebraMap (ZMod p) (GaloisField p 2) (Algebra.trace (ZMod p) (GaloisField p 2) b)
      = b + b ^ p := by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank p (by norm_num : (2 : ℕ) ≠ 0),
      Nat.card_zmod]
    simp [Finset.sum_range_succ]
  set τ := Algebra.trace (ZMod p) (GaloisField p 2) b with hτ
  set t := algebraMap (ZMod p) (GaloisField p 2) τ with ht
  have ht0 : t ≠ 0 := by rw [ht]; exact (map_ne_zero _).2 hb
  have hiff : t ^ 2 = 1 ↔ (τ = 1 ∨ τ = -1) := by
    have h1 : t ^ 2 = 1 ↔ τ ^ 2 = 1 := by
      rw [ht, ← map_pow, ← map_one (algebraMap (ZMod p) (GaloisField p 2))]
      exact (algebraMap (ZMod p) (GaloisField p 2)).injective.eq_iff
    rw [h1]
    constructor
    · intro h
      have : (τ - 1) * (τ + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · left; linear_combination h'
      · right; linear_combination h'
    · rintro (h | h) <;> rw [h] <;> ring
  constructor
  · intro hbij
    exact hiff.1 (bwd hcard hp3 b t htr.symm ht0 hbij.1)
  · intro h
    exact Finite.injective_iff_bijective.1 (fwd hcard (by omega) b t htr.symm (hiff.2 h))

end OMA.P_arxiv_1910_11989

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11989.main :=
  OMA.P_arxiv_1910_11989.main_proof
