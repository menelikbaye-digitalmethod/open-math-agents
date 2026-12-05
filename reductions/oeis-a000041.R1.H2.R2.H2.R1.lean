import OMAReductions.R_oeis_a000041_R1_H2_R2

/-!
# Separate the two divisor ranges in the primitive-weight problem

The allowance for exceptions is the integer part of sqrt(e)/12. It becomes
positive at e = 144. Above that threshold the small-divisor question asks
for a supply of candidates, and the large-divisor question counts weights
arising from proper multiples of size less than twice e squared.
-/
namespace OMA.R_oeis_a000041_R1_H2_R2_H2_R1

/-- The initial bands before the allowance for exceptions becomes positive. -/
def H1 : Prop :=
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  let primitive := fun v : ℕ => weight v ∧ ∀ u, weight u → u < v → ¬ u ∣ v
  ∀ e : ℕ, 128 ≤ e → e < 144 → ∃ x y : ℕ,
    2^e ≤ x ∧ x < y ∧ y < 2^(e+1) ∧ primitive x ∧ primitive y

/-- Supply after excluding only the divisors strictly below the cut. -/
def H2 : Prop :=
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  ∀ e : ℕ, 144 ≤ e → ∃ s : Finset ℕ, Nat.sqrt e / 12 + 2 ≤ s.card ∧
    ∀ v ∈ s, 2^e ≤ v ∧ v < 2^(e+1) ∧ weight v ∧
      ∀ u, weight u → u < v → e^2*u < 2^e → ¬ u ∣ v

/-- A bound on large-divisor exceptions throughout the band, independent of the supply. -/
def H3 : Prop :=
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  ∀ e : ℕ, 144 ≤ e → ∃ bad : Finset ℕ, bad.card ≤ Nat.sqrt e / 12 ∧
    ∀ v, 2^e ≤ v → v < 2^(e+1) → weight v → ∀ u, weight u →
      u < v → 2^e ≤ e^2*u → u ∣ v → v ∈ bad

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000041_R1_H2_R2.H2 := by
  intro hstart hsupply hexceptions e he
  by_cases small : e < 144
  · exact hstart e he small
  obtain ⟨s, hcard, hs⟩ := hsupply e (by omega)
  obtain ⟨bad, hbad, hb⟩ := hexceptions e (by omega)
  have hdiff : 1 < (s \ bad).card := by
    have h := Finset.le_card_sdiff bad s
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hdiff
  have clean (v : ℕ) (hv : v ∈ s \ bad) :
      (∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧
      ∀ u, (∃ k : ℕ, 0 < k ∧ u = OMA.S_oeis_a000041.a k + 2) → u < v → ¬ u ∣ v := by
    obtain ⟨hvs, hno⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hl, hh, hw, havoid⟩ := hs v hvs
    refine ⟨hw, fun u hu huv hd => ?_⟩
    by_cases hcut : e^2*u < 2^e
    · exact havoid u hu huv hcut hd
    · exact hno (hb v hl hh hw u hu huv (by omega) hd)
  have xb := hs x (Finset.mem_sdiff.mp hx).1
  have yb := hs y (Finset.mem_sdiff.mp hy).1
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, xb.1, h, yb.2.1, clean x hx, clean y hy⟩
  · exact ⟨y, x, yb.1, h, xb.2.1, clean y hy, clean x hx⟩

end OMA.R_oeis_a000041_R1_H2_R2_H2_R1
