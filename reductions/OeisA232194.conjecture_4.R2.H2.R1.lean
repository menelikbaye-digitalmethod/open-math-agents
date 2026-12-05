import OMAReductions.R_OeisA232194_conjecture_4_R2

/-!
# Parity Split via Prime-Density Bound for `OeisA232194.conjecture_4.R2.H2`

Reduces the `16 * |S n| ≤ 15 * |R n|` pair-counting bound to prime-density
bounds on the full interval `1 ≤ x < n` split by parity of `n`:
for `n > 8518`, each pair `z ∈ S n` maps injectively to a composite candidate
`x = ((4 * n * (z.1 * z.2 - n) + 1).sqrt + 1) / (2 * n)` in `R n`, disjoint
from the prime candidates `P n ⊆ R n`. Thus `|S n| + |P n| ≤ |R n|`, so
`|R n| ≤ 16 * |P n|` yields `16 * |S n| ≤ 15 * |R n|`.
-/

namespace OMA.R_OeisA232194_conjecture_4_R2_H2_R1

private lemma pair_map_spec {n : ℕ} (hn : 0 < n) {u : ℕ}
    (hlo : n ≤ u) (hhi : u < n ^ 3)
    (hsq : (4 * n * (u - n) + 1).sqrt ^ 2 = 4 * n * (u - n) + 1)
    (hdvd : 2 * n ∣ (4 * n * (u - n) + 1).sqrt + 1) :
    let x := ((4 * n * (u - n) + 1).sqrt + 1) / (2 * n)
    1 ≤ x ∧ x < n ∧ u = n * x ^ 2 + (n - x) := by
  let d := 4 * n * (u - n) + 1
  let x := (d.sqrt + 1) / (2 * n)
  have h2nx : 2 * n * x = d.sqrt + 1 := Nat.mul_div_cancel' hdvd
  have hd_pos : 0 < d.sqrt := Nat.sqrt_pos.mpr (by positivity)
  have hx1 : 1 ≤ x := Nat.pos_of_ne_zero fun hx0 => by
    simp only [hx0, mul_zero] at h2nx
    omega
  have hsq_z : ((2 * (n : ℤ) * x - 1) ^ 2) = 4 * (n : ℤ) * ((u : ℤ) - n) + 1 := by
    have h2nx_ge : 1 ≤ 2 * n * x := by nlinarith
    have hnat : (2 * n * x - 1) ^ 2 = 4 * n * (u - n) + 1 := by
      have heq : 2 * n * x - 1 = d.sqrt := by omega
      rw [heq]
      exact hsq
    have hz := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast [h2nx_ge, hlo] at hz
    exact hz
  have hx_lt : x < n := by
    by_contra! hnx
    have h1 : (0 : ℤ) ≤ 2 * (n : ℤ) * (x - n) := by nlinarith
    have h2 : (0 : ℤ) ≤ 2 * (n : ℤ) * x + 2 * (n : ℤ) ^ 2 - 2 := by nlinarith
    have h3 : (0 : ℤ) ≤ (2 * (n : ℤ) * (x - n)) * (2 * (n : ℤ) * x + 2 * (n : ℤ) ^ 2 - 2) :=
      mul_nonneg h1 h2
    have h4 : ((u : ℤ) : ℤ) < (n : ℤ) ^ 3 := by exact_mod_cast hhi
    nlinarith
  have hu_z : (u : ℤ) = (n : ℤ) * (x : ℤ) ^ 2 + ((n : ℤ) - x) := by
    have hmul : 4 * (n : ℤ) * (u : ℤ) =
        4 * (n : ℤ) * ((n : ℤ) * (x : ℤ) ^ 2 + ((n : ℤ) - x)) := by
      linarith [hsq_z]
    exact mul_left_cancel₀ (by positivity) hmul
  refine ⟨hx1, hx_lt, ?_⟩
  change u = n * x ^ 2 + (n - x)
  have hu_cast : (u : ℤ) = ((n * x ^ 2 + (n - x) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hx_lt.le]
    exact hu_z
  exact Int.ofNat.inj hu_cast

private lemma prime_pair_unique {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : p₁.Prime) (hq₁ : q₁.Prime) (hle₁ : p₁ ≤ q₁)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (hle₂ : p₂ ≤ q₂)
    (hmul : p₁ * q₁ = p₂ * q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hd₁ : p₁ = p₂ ∨ p₁ = q₂ := by
    have h := hp₁.dvd_mul.mp (hmul ▸ dvd_mul_right p₁ q₁)
    rcases h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp₁ hq₂).mp h)
  have hd₂ : p₂ = p₁ ∨ p₂ = q₁ := by
    have h := hp₂.dvd_mul.mp (hmul.symm ▸ dvd_mul_right p₂ q₂)
    rcases h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp₂ hq₁).mp h)
  have hp : p₁ = p₂ := by omega
  refine ⟨hp, Nat.mul_left_cancel hp₁.pos ?_⟩
  simpa [hp] using hmul

private lemma prime_pair_rough {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hnp : n ≤ p) (hnq : n ≤ q) :
    n ≤ (p * q).minFac ∧ ¬ (p * q).Prime := by
  have hne1 : p * q ≠ 1 := by
    have := hp.two_le
    have := hq.two_le
    nlinarith
  have hm := Nat.minFac_prime hne1
  have hdvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd (p * q)
  have hle : n ≤ (p * q).minFac := by
    rcases hm.dvd_mul.mp hdvd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hm hp).mp h]; exact hnp
    · rw [(Nat.prime_dvd_prime_iff_eq hm hq).mp h]; exact hnq
  have hnpq : ¬ (p * q).Prime := by
    intro hprime
    rcases hprime.eq_one_or_self_of_dvd p (dvd_mul_right p q) with h1 | hself
    · exact hp.ne_one h1
    · have : q = 1 := Nat.mul_left_cancel hp.pos (by simpa using hself.symm)
      exact hq.ne_one this
  exact ⟨hle, hnpq⟩

/-- Prime-density lower bound on the sifted interval for even `n > 8518`. -/
def H1 : Prop := ∀ n : ℕ, 8518 < n → n % 2 = 0 →
  ((Finset.Ico 1 n).filter fun x => n ≤ (n * x ^ 2 + (n - x)).minFac).card ≤
    16 * ((Finset.Ico 1 n).filter fun x => (n * x ^ 2 + (n - x)).Prime).card

/-- Prime-density lower bound on the sifted interval for odd `n > 8518`. -/
def H2 : Prop := ∀ n : ℕ, 8518 < n → n % 2 = 1 →
  ((Finset.Ico 1 n).filter fun x => n ≤ (n * x ^ 2 + (n - x)).minFac).card ≤
    16 * ((Finset.Ico 1 n).filter fun x => (n * x ^ 2 + (n - x)).Prime).card

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_4_R2.H2 := by
  intro h1 h2 n hn
  have hRP : ((Finset.Ico 1 n).filter fun x => n ≤ (n * x ^ 2 + (n - x)).minFac).card ≤
      16 * ((Finset.Ico 1 n).filter fun x => (n * x ^ 2 + (n - x)).Prime).card := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact h1 n hn h
    · exact h2 n hn h
  let R := (Finset.Ico 1 n).filter fun x => n ≤ (n * x ^ 2 + (n - x)).minFac
  let P := (Finset.Ico 1 n).filter fun x => (n * x ^ 2 + (n - x)).Prime
  let S := ((Finset.Ico n (n ^ 2)) ×ˢ (Finset.Ico n (n ^ 2))).filter fun z : ℕ × ℕ =>
      let u := z.1 * z.2
      let d := 4 * n * (u - n) + 1
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧
      n ≤ u ∧ u < n ^ 3 ∧ d.sqrt ^ 2 = d ∧ 2 * n ∣ d.sqrt + 1
  let f : ℕ × ℕ → ℕ := fun z => ((4 * n * (z.1 * z.2 - n) + 1).sqrt + 1) / (2 * n)
  have hS_spec : ∀ z ∈ S, 1 ≤ f z ∧ f z < n ∧ z.1 * z.2 = n * (f z) ^ 2 + (n - f z) ∧
      n ≤ (n * (f z) ^ 2 + (n - f z)).minFac ∧ ¬ (n * (f z) ^ 2 + (n - f z)).Prime := by
    intro z hz
    obtain ⟨hmem, hz1, hz2, _, hlo, hhi, hsq, hdvd⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz1m, hz2m⟩ := Finset.mem_product.mp hmem
    have hnp : n ≤ z.1 := (Finset.mem_Ico.mp hz1m).1
    have hnq : n ≤ z.2 := (Finset.mem_Ico.mp hz2m).1
    obtain ⟨hx1, hx_lt, hu⟩ := pair_map_spec (by omega) hlo hhi hsq hdvd
    obtain ⟨hmin, hnp_prime⟩ := prime_pair_rough hz1 hz2 hnp hnq
    refine ⟨hx1, hx_lt, hu, ?_, ?_⟩ <;> rwa [← hu]
  have hS_sub : S.image f ⊆ R := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hx1, hx_lt, _, hmin, _⟩ := hS_spec z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx1, hx_lt⟩, hmin⟩
  have hP_sub : P ⊆ R := by
    intro x hx
    obtain ⟨hxI, hp⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, _⟩ := Finset.mem_Ico.mp hxI
    refine Finset.mem_filter.mpr ⟨hxI, ?_⟩
    rw [hp.minFac_eq]
    have hx2 : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx1
    nlinarith
  have hdisj : Disjoint (S.image f) P := by
    rw [Finset.disjoint_left]
    intro x hxf hxP
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxf
    obtain ⟨_, _, _, _, hnp_prime⟩ := hS_spec z hz
    exact hnp_prime (Finset.mem_filter.mp hxP).2
  have hinj : Set.InjOn f ↑S := by
    intro z hz w hw hzw
    have hz' := Finset.mem_filter.mp hz
    have hw' := Finset.mem_filter.mp hw
    obtain ⟨_, _, huz, _, _⟩ := hS_spec z hz
    obtain ⟨_, _, huw, _, _⟩ := hS_spec w hw
    have hmul : z.1 * z.2 = w.1 * w.2 := by rw [huz, huw, hzw]
    obtain ⟨h1eq, h2eq⟩ := prime_pair_unique hz'.2.1 hz'.2.2.1 hz'.2.2.2.1
      hw'.2.1 hw'.2.2.1 hw'.2.2.2.1 hmul
    exact Prod.ext h1eq h2eq
  have hcard : S.card + P.card ≤ R.card := by
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hS_sub hP_sub)
  change R.card ≤ 16 * P.card at hRP
  change 16 * S.card ≤ 15 * R.card
  omega

end OMA.R_OeisA232194_conjecture_4_R2_H2_R1
