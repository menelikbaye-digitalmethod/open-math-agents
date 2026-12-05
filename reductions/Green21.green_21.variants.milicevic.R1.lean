import FormalConjectures.GreensOpenProblems.«21»

-- Reduction Green21.green_21.variants.milicevic.R1 of Ben Green's Open Problem 21 — milicevic
-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of Milićević's conjecture

The product coloring combines a coloring of odd parts with one controlling the
contribution of the lowest valuation block to a weighted sum.
-/

namespace OMA.R_Green21_green_21_variants_milicevic_R1

open Finset

private lemma subsetSum_not_dvd {k r m : ℕ} (a : Fin k → ZMod (2 ^ r))
    (hm : m ≤ r) (hd : Green21.maxDepth a < m) (I : Finset (Fin k)) (hI : I.Nonempty) :
    ¬ (2 ^ m : ℕ) ∣ ∑ i ∈ I, (a i).val := by
  intro h
  let : NeZero (2 ^ r : ℕ) := ⟨pow_ne_zero r (by decide)⟩
  have hval : (∑ i ∈ I, a i).val = (∑ i ∈ I, (a i).val) % (2 ^ r) := by
    rw [← ZMod.val_natCast]
    simp
  have hmod : (2 ^ m : ℕ) ∣ (∑ i ∈ I, a i).val := by
    rw [hval]
    exact (Nat.dvd_mod_iff (pow_dvd_pow 2 hm)).mpr h
  have hle : m ≤ Green21.maxDepth a := by
    unfold Green21.maxDepth
    exact le_csSup ⟨r, fun _ hd => hd.1⟩ ⟨hm, I, hI, hmod⟩
  exact (not_le_of_gt hd) hle

private lemma oddPart_spec {t n : ℕ} (ht : (2 ^ t : ℕ) ∣ n)
    (ht' : ¬ (2 ^ (t + 1) : ℕ) ∣ n) :
    Odd (n / 2 ^ n.factorization 2) ∧
      n = 2 ^ t * (n / 2 ^ n.factorization 2) := by
  have hn : n ≠ 0 := fun hn => ht' (hn ▸ dvd_zero _)
  have hlo : t ≤ n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp ht
  have hhi : ¬ t + 1 ≤ n.factorization 2 :=
    fun h => ht' ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h)
  have heq : n.factorization 2 = t := by omega
  rw [heq]
  have hmul : 2 ^ t * (n / 2 ^ t) = n := Nat.mul_div_cancel' ht
  refine ⟨Nat.not_even_iff_odd.mp ?_, hmul.symm⟩
  intro heven
  apply ht'
  rw [pow_succ, ← hmul]
  exact Nat.mul_dvd_mul_left _ heven.two_dvd

/-- An odd-input coloring that works simultaneously for all nonempty coefficient subfamilies. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ L : ℕ, ∀ m : ℕ, 0 < m → ∀ a : Fin k → ℕ,
    (∀ I : Finset (Fin k), I.Nonempty → ¬ (2 ^ m : ℕ) ∣ ∑ i ∈ I, a i) →
    ∃ col : ℕ → Fin L, ∀ (I : Finset (Fin k)) (u : Fin k → ℕ),
      I.Nonempty → (∀ i ∈ I, Odd (u i)) →
      (∀ i ∈ I, ∀ j ∈ I, col (u i) = col (u j)) →
      ¬ (2 ^ m : ℕ) ∣ ∑ i ∈ I, a i * u i

/-- On a monochromatic tuple, divisibility of the full sum descends to its lowest
valuation block. The color bound is independent of the valuation and the modulus. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ m : ℕ, 0 < m → ∀ a : Fin k → ℕ,
    (∀ I : Finset (Fin k), I.Nonempty → ¬ (2 ^ m : ℕ) ∣ ∑ i ∈ I, a i) →
    ∃ col : ℕ → Fin M, ∀ (x : Fin k → ℕ) (t : ℕ),
      (∀ i j, col (x i) = col (x j)) → (∀ i, (2 ^ t : ℕ) ∣ x i) →
      (2 ^ (t + m) : ℕ) ∣ (∑ i, a i * x i) →
      (2 ^ (t + m) : ℕ) ∣ ∑ i ∈ univ.filter (fun i => ¬ (2 ^ (t + 1) : ℕ) ∣ x i),
        a i * x i

theorem main : H1 → H2 → type_of% @Green21.green_21.variants.milicevic := by
  intro hOdd hBlock k
  obtain ⟨L, hL⟩ := hOdd k
  obtain ⟨M, hM⟩ := hBlock k
  refine ⟨L * M + 1, ?_⟩
  intro r _ a
  let d := Green21.maxDepth a
  by_cases hd : d < r
  · let m := d + 1
    let b : Fin k → ℕ := fun i => (a i).val
    have hcoeff : ∀ I : Finset (Fin k), I.Nonempty → ¬ (2 ^ m : ℕ) ∣ ∑ i ∈ I, b i :=
      subsetSum_not_dvd a hd (Nat.lt_succ_self d)
    obtain ⟨oddColor, hodd⟩ := hL m (Nat.succ_pos d) b hcoeff
    obtain ⟨blockColor, hblock⟩ := hM m (Nat.succ_pos d) b hcoeff
    let colors (n : ℕ) := (oddColor (n / 2 ^ n.factorization 2), blockColor n)
    refine ⟨fun z => (finProdFinEquiv (colors z.val)).castSucc, ?_⟩
    intro x hmono hsum
    let y : Fin k → ℕ := fun i => (x i).val
    have hcolors : ∀ i j, colors (y i) = colors (y j) := by
      intro i j
      exact finProdFinEquiv.injective (Fin.castSucc_injective _ (hmono i j))
    by_contra hgoal
    push Not at hgoal
    obtain ⟨j, hj⟩ := hgoal
    have hwitness : ∃ i, ¬ (2 ^ (r - d - 1 + 1) : ℕ) ∣ y i := ⟨j, by
      have he : r - d - 1 + 1 = r - d := by omega
      simpa only [he] using hj⟩
    have hex : ∃ s : ℕ, ∃ i, ¬ (2 ^ (s + 1) : ℕ) ∣ y i := ⟨r - d - 1, hwitness⟩
    let t := Nat.find hex
    have ht : t ≤ r - d - 1 := Nat.find_min' hex hwitness
    have hall : ∀ i, (2 ^ t : ℕ) ∣ y i := by
      intro i
      cases ht' : t with
      | zero => simp
      | succ s =>
        by_contra hn
        exact Nat.find_min hex (show s < t by omega) ⟨i, by simpa only [ht'] using hn⟩
    let I := univ.filter (fun i => ¬ (2 ^ (t + 1) : ℕ) ∣ y i)
    have hI : I.Nonempty := by
      obtain ⟨i, hi⟩ := Nat.find_spec hex
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hfull : (2 ^ r : ℕ) ∣ ∑ i, b i * y i := by
      let : NeZero (2 ^ r : ℕ) := ⟨pow_ne_zero r (by decide)⟩
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa [b, y] using hsum
    have hsmall : t + m ≤ r := by dsimp [m]; omega
    have hlead : (2 ^ (t + m) : ℕ) ∣ ∑ i ∈ I, b i * y i :=
      hblock y t (fun i j => congrArg Prod.snd (hcolors i j)) hall
        ((pow_dvd_pow 2 hsmall).trans hfull)
    let u : Fin k → ℕ := fun i => y i / 2 ^ (y i).factorization 2
    have hunit (i) (hi : i ∈ I) : Odd (u i) ∧ y i = 2 ^ t * u i :=
      oddPart_spec (hall i) (mem_filter.mp hi).2
    have hfactor : (∑ i ∈ I, b i * y i) = 2 ^ t * ∑ i ∈ I, b i * u i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [(hunit i hi).2, mul_left_comm]
    rw [pow_add, hfactor] at hlead
    exact hodd I u hI (fun i hi => (hunit i hi).1)
      (fun i _ j _ => congrArg Prod.fst (hcolors i j))
      (Nat.dvd_of_mul_dvd_mul_left (by positivity) hlead)
  · refine ⟨fun _ => 0, fun _ _ _ _ => ?_⟩
    have hzero : r - Green21.maxDepth a = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hd)
    simp [hzero]

end OMA.R_Green21_green_21_variants_milicevic_R1
