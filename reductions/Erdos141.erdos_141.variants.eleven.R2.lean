import FormalConjectures.ErdosProblems.«141»
import Mathlib.Algebra.Field.ZMod

/-!
# A congruence cover for eleven consecutive primes in arithmetic progression

Fix the common difference at 2310. One hypothesis supplies a composite
divisor at every intervening offset. The other asks for prime values of the
eleven linear forms after the proof checks that they are locally admissible.
This is a fixed-difference version of the classical route via Hypothesis H.

Credit: @BulletproofXXII. The conversion from prime-free gaps to consecutive
prime indices is adapted from @amp2600's accepted proof in #38461.
-/

namespace OMA.R_Erdos141_erdos_141_variants_eleven_R2

open Erdos141

private theorem count_step {p d k : ℕ} (hd : 0 < d)
    (hp : ∀ n < k, (p + n * d).Prime)
    (hg : ∀ n, n + 1 < k → ∀ m, p + n * d < m → m < p + (n + 1) * d → ¬ m.Prime) :
    ∀ n < k, Nat.count Nat.Prime (p + n * d) = Nat.count Nat.Prime p + n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have heq : p + (n + 1) * d = (p + n * d) + d := by ring
    rw [heq, Nat.count_add, h1,
      Nat.count_eq_card_filter_range (fun j => Nat.Prime (p + n * d + j)) d]
    have hfil : (Finset.range d).filter (fun j => Nat.Prime (p + n * d + j)) = {0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hpr⟩
        by_contra h0
        exact hg n hn (p + n * d + j) (by omega) (by rw [heq]; omega) hpr
      · rintro rfl
        exact ⟨hd, by simpa using hp n (by omega)⟩
    rw [hfil, Finset.card_singleton]
    ring

private theorem consecutive_ap {p d k : ℕ} (hd : 0 < d)
    (hp : ∀ n < k, (p + n * d).Prime)
    (hg : ∀ n, n + 1 < k → ∀ m, p + n * d < m → m < p + (n + 1) * d → ¬ m.Prime) :
    ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  classical
  let s : Set ℕ := {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), p + n • d = x}
  have hs : s = ↑((Finset.range k).image (fun n => p + n * d)) := by
    ext x
    simp only [s, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio, smul_eq_mul, Nat.cast_lt, exists_prop]
  have hinj : Function.Injective (fun n : ℕ => p + n * d) := by
    intro a b hab
    simp only at hab
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  have hcard : ENat.card s = k := by
    rw [hs, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
  refine ⟨s, ⟨p, d, hcard, rfl⟩, Nat.count Nat.Prime p, hcard, ?_⟩
  have hnth : ∀ n < k, Nat.nth Nat.Prime (Nat.count Nat.Prime p + n) = p + n * d := by
    intro n hn
    rw [← count_step hd hp hg n hn]
    exact Nat.nth_count (hp n hn)
  ext x
  simp only [s, Set.mem_ofPred_eq, smul_eq_mul, Nat.cast_lt, exists_prop]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, hnth n hn⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, (hnth n hn).symm⟩


private theorem local_admissibility {m r : ℕ} (hsmall : 2310 ∣ m)
    (hcop : ∀ i < 11, Nat.Coprime (r + i * 2310) m) :
    ∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < 11, ¬ q ∣ m * t + r + i * 2310 := by
  classical
  intro q hq
  by_cases hqm : q ∣ m
  · refine ⟨0, ?_⟩
    intro i hi hdiv
    have hj : q ∣ r + i * 2310 := by simpa using hdiv
    have hg : Nat.gcd (r + i * 2310) m = 1 := hcop i hi
    exact hq.not_dvd_one (hg ▸ Nat.dvd_gcd hj hqm)
  · have hqLarge : 11 < q := by
      by_contra! hlt
      have fact : ∀ n : Fin 12, n.val.Prime → n.val ∣ 2310 := by decide
      exact hqm ((fact ⟨q, by omega⟩ hq).trans hsmall)
    let _ : Fact q.Prime := ⟨hq⟩
    let _ : NeZero q := ⟨hq.ne_zero⟩
    have hm : (m : ZMod q) ≠ 0 := fun h => hqm ((ZMod.natCast_eq_zero_iff _ _).1 h)
    let bad : Finset (ZMod q) := (Finset.range 11).image fun i =>
      -((r + i * 2310 : ℕ) : ZMod q) / (m : ZMod q)
    have hbad : bad.card ≤ 11 := Finset.card_image_le.trans_eq (Finset.card_range 11)
    have hcard : bad.card < (Finset.univ : Finset (ZMod q)).card := by
      simpa only [Finset.card_univ, ZMod.card] using hbad.trans_lt hqLarge
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨w.val, ?_⟩
    intro i hi hdiv
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
    have hzero : (m : ZMod q) * w + ((r + i * 2310 : ℕ) : ZMod q) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_assoc] using hz
    have hEq : w = -((r + i * 2310 : ℕ) : ZMod q) / (m : ZMod q) := by
      apply (eq_div_iff hm).2
      linear_combination hzero
    exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hEq.symm⟩)

private theorem covered_gaps {m r t : ℕ} (hm : 0 < m) (ht : 2 ≤ t)
    (hcover : ∀ j ≤ 10 * 2310, j % 2310 ≠ 0 →
      ∃ d : ℕ, 1 < d ∧ d ∣ m ∧ d ∣ r + j) :
    ∀ i, i + 1 < 11 → ∀ u, m * t + r + i * 2310 < u →
      u < m * t + r + (i + 1) * 2310 → ¬ u.Prime := by
  intro i hi u hleft hright hprime
  let j := u - (m * t + r)
  have hjL : i * 2310 < j := by dsimp [j]; omega
  have hjR : j < (i + 1) * 2310 := by dsimp [j]; omega
  have hjb : j ≤ 10 * 2310 := by omega
  have hj : j % 2310 ≠ 0 := by
    intro h
    have he := Nat.mod_add_div j 2310
    rw [h, zero_add] at he
    omega
  obtain ⟨d, hd, hdm, hdr⟩ := hcover j hjb hj
  have hu : u = m * t + (r + j) := by dsimp [j]; omega
  have hdu : d ∣ u := by
    rw [hu]
    exact dvd_add (dvd_mul_of_dvd_left hdm _) hdr
  have hleb : d ≤ m := Nat.le_of_dvd hm hdm
  have hmt : m * 2 ≤ m * t := Nat.mul_le_mul_left _ ht
  have hpm : m < u := by omega
  exact (hprime.eq_one_or_self_of_dvd d hdu).elim (by omega) (by omega)

/-- A modulus and residue that cover the nonprogression offsets and avoid
divisibility at the eleven progression offsets. -/
def H1 : Prop :=
  ∃ m r : ℕ, 0 < m ∧ 2310 ∣ m ∧ r < m ∧
    (∀ i < 11, Nat.Coprime (r + i * 2310) m) ∧
    (∀ j ≤ 10 * 2310, j % 2310 ≠ 0 → ∃ d : ℕ, 1 < d ∧ d ∣ m ∧ d ∣ r + j)

/-- A restricted Dickson instance for admissible families of eleven linear forms
whose constant terms differ by 2310. -/
def H2 : Prop :=
  ∀ m r : ℕ, 0 < m → 2310 ∣ m → r < m →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < 11, ¬ q ∣ m * t + r + i * 2310) →
    ∃ t : ℕ, 2 ≤ t ∧ ∀ i < 11, (m * t + r + i * 2310).Prime

theorem main : H1 → H2 → type_of% @Erdos141.erdos_141.variants.eleven := by
  intro hcover hprime
  obtain ⟨m, r, hm, hsmall, hr, hcop, hC⟩ := hcover
  obtain ⟨t, ht, hp⟩ := hprime m r hm hsmall hr (local_admissibility hsmall hcop)
  exact consecutive_ap (d := 2310) (p := m * t + r) (k := 11) (by decide) hp (covered_gaps hm ht hC)

end OMA.R_Erdos141_erdos_141_variants_eleven_R2
