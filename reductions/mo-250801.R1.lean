import OMAStatements.S_mo_250801

/-!
# Removing norm factors from the entangled Diophantine equation

Source: https://mathoverflow.net/questions/250801/entangled-diophantine-equations
The equation is due to P.-S. Park.

The norm x² + k y² is multiplicative. A coefficient factor represented
by that norm can be removed by multiplying the two other norm terms.
In particular square factors can be removed. A factor common to all three
coefficients can also be removed by scaling all six variables. Finally,
a represented product of two coefficients solves the equation on its own.
-/

namespace OMA.R_mo_250801_R1

private def binaryNorm (k x y : ℤ) : ℤ := x ^ 2 + k * y ^ 2

private def IsNorm (k : ℤ) (a : ℕ) : Prop :=
  ∃ x y : ℤ, binaryNorm k x y = (a : ℤ)

private def Solves (k : ℤ) (a b c : ℕ) : Prop :=
  ∃ x₁ y₁ x₂ y₂ x₃ y₃ : ℤ,
    (a : ℤ) * binaryNorm k x₁ y₁ + (b : ℤ) * binaryNorm k x₂ y₂ +
      (c : ℤ) * binaryNorm k x₃ y₃ = (a : ℤ) * b * c

private def NormPrimitive (k : ℤ) (a : ℕ) : Prop :=
  ∀ d : ℕ, 1 < d → d ∣ a → ¬ IsNorm k d

private def NoCommonFactor (a b c : ℕ) : Prop :=
  ∀ d : ℕ, 1 < d → ¬ (d ∣ a ∧ d ∣ b ∧ d ∣ c)

private def NoNormPair (k : ℤ) (a b c : ℕ) : Prop :=
  ¬ IsNorm k (a * b) ∧ ¬ IsNorm k (b * c) ∧ ¬ IsNorm k (c * a)

private theorem norm_mul (k x y u v : ℤ) :
    binaryNorm k (x * u - k * y * v) (x * v + y * u) =
      binaryNorm k x y * binaryNorm k u v := by
  unfold binaryNorm
  ring

private theorem norm_square (k : ℤ) (d : ℕ) : IsNorm k (d * d) := by
  refine ⟨d, 0, ?_⟩
  simp [binaryNorm, pow_two]

private theorem first_of_product {k : ℤ} {a b c : ℕ} (h : IsNorm k (b * c)) :
    Solves k a b c := by
  obtain ⟨x, y, hx⟩ := h
  refine ⟨x, y, 0, 0, 0, 0, ?_⟩
  rw [hx, Nat.cast_mul]
  simp [binaryNorm, mul_assoc]

private theorem third_of_product {k : ℤ} {a b c : ℕ} (h : IsNorm k (a * b)) :
    Solves k a b c := by
  obtain ⟨x, y, hx⟩ := h
  refine ⟨0, 0, 0, 0, x, y, ?_⟩
  rw [hx, Nat.cast_mul]
  simp [binaryNorm]
  ring

private theorem rotate {k : ℤ} {a b c : ℕ} (h : Solves k a b c) : Solves k b c a := by
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx⟩ := h
  refine ⟨x₂, y₂, x₃, y₃, x₁, y₁, ?_⟩
  linear_combination hx

private theorem restore_norm_factor {k : ℤ} {d a b c : ℕ} (hd : IsNorm k d)
    (h : Solves k a b c) : Solves k (d * a) b c := by
  obtain ⟨u, v, hu⟩ := hd
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx⟩ := h
  refine ⟨x₁, y₁, u * x₂ - k * v * y₂, u * y₂ + v * x₂,
    u * x₃ - k * v * y₃, u * y₃ + v * x₃, ?_⟩
  rw [norm_mul, norm_mul, hu, Nat.cast_mul]
  linear_combination (d : ℤ) * hx

private theorem restore_common_factor {k : ℤ} {a b c : ℕ} (d : ℕ)
    (h : Solves k a b c) : Solves k (d * a) (d * b) (d * c) := by
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx⟩ := h
  refine ⟨(d : ℤ) * x₁, (d : ℤ) * y₁, (d : ℤ) * x₂, (d : ℤ) * y₂,
    (d : ℤ) * x₃, (d : ℤ) * y₃, ?_⟩
  push_cast
  unfold binaryNorm at hx ⊢
  linear_combination (d : ℤ) ^ 3 * hx

private theorem smaller_factor {a d r : ℕ} (ha : 0 < a)
    (hd : 1 < d) (h : a = d * r) : 0 < r ∧ r < a := by
  have hr : 0 < r := by
    by_contra! hz
    have hr0 : r = 0 := by omega
    simp [hr0] at h
    omega
  have hlt : 1 * r < d * r := Nat.mul_lt_mul_of_pos_right hd hr
  exact ⟨hr, by simpa [h] using hlt⟩

private theorem primitive_squarefree {k : ℤ} {a : ℕ} (h : NormPrimitive k a) :
    Squarefree a := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hp2 : 1 < p * p := by
    have hl := Nat.mul_lt_mul_of_pos_right hp.one_lt hp.pos
    exact hp.one_lt.trans (by simpa only [one_mul] using hl)
  exact h (p * p) hp2 hd (norm_square k p)

/-- The residual triples with a coefficient equal to 1. -/
def H1 : Prop :=
  ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ), ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c → (a = 1 ∨ b = 1 ∨ c = 1) →
    Squarefree a → Squarefree b → Squarefree c →
    NormPrimitive k a → NormPrimitive k b → NormPrimitive k c →
    NoNormPair k a b c → Solves k a b c

/-- The residual triples with all coefficients above 1 and no common factor. -/
def H2 : Prop :=
  ∀ k ∈ ({4, 5, 6, 7, 8, 10} : Finset ℤ), ∀ a b c : ℕ,
    1 < a → 1 < b → 1 < c →
    Squarefree a → Squarefree b → Squarefree c →
    NormPrimitive k a → NormPrimitive k b → NormPrimitive k c →
    NoCommonFactor a b c → NoNormPair k a b c → Solves k a b c

theorem main : H1 → H2 → type_of% @OMA.S_mo_250801.main := by
  intro h1 h2 k hk
  have aux : ∀ N a b c : ℕ, a + b + c = N → 0 < a → 0 < b → 0 < c →
      Solves k a b c := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b c hsum ha hb hc
      by_contra bad
      have primitive_first {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
          (hs : x + y + z = N) (hbad : ¬ Solves k x y z) : NormPrimitive k x := by
        rintro d hd ⟨r, hr⟩ hnorm
        obtain ⟨hrpos, hrlt⟩ := smaller_factor hx hd hr
        have small := ih (r + y + z) (by omega) r y z rfl hrpos hy hz
        apply hbad
        rw [hr]
        exact restore_norm_factor hnorm small
      have pa := primitive_first ha hb hc hsum bad
      have pb := primitive_first hb hc ha (by omega) (fun h => bad (rotate (rotate h)))
      have pc := primitive_first hc ha hb (by omega) (fun h => bad (rotate h))
      have common : NoCommonFactor a b c := by
        rintro d hd ⟨⟨a', hA⟩, ⟨b', hB⟩, ⟨c', hC⟩⟩
        obtain ⟨ha', haLt⟩ := smaller_factor ha hd hA
        obtain ⟨hb', hbLt⟩ := smaller_factor hb hd hB
        obtain ⟨hc', hcLt⟩ := smaller_factor hc hd hC
        have small := ih (a' + b' + c') (by omega) a' b' c' rfl ha' hb' hc'
        apply bad
        rw [hA, hB, hC]
        exact restore_common_factor d small
      have pairs : NoNormPair k a b c := by
        refine ⟨fun h => bad (third_of_product h), fun h => bad (first_of_product h), ?_⟩
        intro hn
        exact bad (rotate (third_of_product (a := c) (b := a) (c := b) hn))
      by_cases unit : a = 1 ∨ b = 1 ∨ c = 1
      · exact bad (h1 k hk a b c ha hb hc unit
          (primitive_squarefree pa) (primitive_squarefree pb) (primitive_squarefree pc)
          pa pb pc pairs)
      · exact bad (h2 k hk a b c (by omega) (by omega) (by omega)
          (primitive_squarefree pa) (primitive_squarefree pb) (primitive_squarefree pc)
          pa pb pc common pairs)
  intro a b c ha hb hc
  have hapos : 0 < a.toNat := by omega
  have hbpos : 0 < b.toNat := by omega
  have hcpos : 0 < c.toNat := by omega
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, hx⟩ :=
    aux (a.toNat + b.toNat + c.toNat) a.toNat b.toNat c.toNat rfl hapos hbpos hcpos
  refine ⟨![x₁, y₁, x₂, y₂, x₃, y₃], ?_⟩
  simpa [binaryNorm, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le,
    Int.toNat_of_nonneg hc.le] using hx

end OMA.R_mo_250801_R1