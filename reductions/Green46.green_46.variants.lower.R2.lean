import FormalConjectures.GreensOpenProblems.«46»
import Mathlib

-- Reduction Green46.green_46.variants.lower.R2 of Ben Green's Open Problem 46 — lower
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
This reduction composes the merged chain R1, R1.H1.R1, R1.H1.R1.H1.R1 (with its proved steps H2
and H3 inlined) and R1.H1.R1.H2.R1 into one deduction of the lower bound of Ford, Green, Konyagin,
Maynard and Tao (Long gaps between primes, JAMS 2018) from four statements:
H1 conditional integer-shift laws for a good small-prime sieve (FGKMT Theorem 4/5 input),
H2 Theorem 3 of FGKMT (probabilistic covering), derandomized,
H3 a random partition of the primes into rounds with prescribed degree shares,
H4 the smooth number estimate.
Credits for the composed pieces: chris01-dev (R1), ZedingZhang (R1.H1.R1), marcusbuffett
(R1.H1.R1.H1.R1), ivillar (its steps H2, H3), Abubakar2105 (R1.H1.R1.H2.R1).
-/

namespace OMA.R_Green46_green_46_variants_lower_R2

open Finset Filter Real
open scoped Classical

-- Conditional integer-shift laws for a good small-prime sieve (FGKMT Theorem 4, (4.30)-(4.32)).
def H1 : Prop :=
  ∃ c K : ℝ, 0<c ∧ 3≤K ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    let y := c*X*log X*log U/U
    let z := X^(log U/(4*U))
    let P := (Ioc (x/2) x).filter Nat.Prime
    ∃ a : ℕ → ℕ,
    let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
      ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
    ∃ (H : Finset ℕ) (T : ℕ → Finset ℤ) (μ : ℕ → ℤ → ℝ) (C : ℝ),
      let hit (p q : ℕ) (t : ℤ) := ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p
      let mass (p q : ℕ) := ∑ t ∈ (T p).filter (hit p q), μ p t
      40*c*X*U/log X ≤ Q.card ∧ (Q.card:ℝ) ≤ K*X*U/log X ∧
      (H.card:ℝ) ≤ √(log X) ∧ 3 ≤ C ∧ C ≤ K ∧
      (∀ p ∈ P, (∑ t ∈ T p, μ p t) = 1 ∧ ∀ t ∈ T p, 0 ≤ μ p t) ∧
      (∀ p ∈ P, ∀ q ∈ Q, mass p q ≤ X^(-3/5:ℝ)) ∧
      (((Q.filter (fun q => 1/U^2 < |(∑ p ∈ P, mass p q)-C|)).card:ℝ) ≤ X/log X)

-- Theorem 3 of FGKMT (probabilistic covering), derandomized and summed over single vertices.
def H2 : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (D r A κ δ : ℝ) (m : ℕ), 1 ≤ D → 1 ≤ r → 2*r*m+1 ≤ A →
    0 < κ → κ ≤ 1/2 → 0 < δ → δ ≤ (κ^A/(C₀*exp (A*D)))^(10^(m+2)) →
    ∀ (I : ℕ → Finset ℕ) (V : Finset ℕ) (E : ℕ → Finset (Finset ℕ))
      (w : ℕ → Finset ℕ → ℝ) (Pr : ℕ → ℕ → ℝ),
    (∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, j ≠ k → Disjoint (I j) (I k)) →
    (∀ j ∈ Icc 1 m, (I j).Nonempty) →
    (∀ j ∈ Icc 1 m, ∀ p ∈ I j, (∑ e ∈ E p, w p e) = 1 ∧
      ∀ e ∈ E p, 0 ≤ w p e ∧ e ⊆ V ∧ (e.card:ℝ) ≤ r) →
    (∀ j ∈ Icc 1 m, ∀ p ∈ I j, ∀ v ∈ V,
      (∑ e ∈ (E p).filter (v ∈ ·), w p e) ≤ δ/√((I j).card)) →
    (∀ j ∈ Icc 1 m, ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (∑ p ∈ I j, ∑ e ∈ (E p).filter (fun e => u ∈ e ∧ v ∈ e), w p e) ≤ δ) →
    (∀ v, Pr 0 v = 1) →
    (∀ j < m, ∀ v, Pr (j+1) v =
      Pr j v * exp (-(∑ p ∈ I (j+1), ∑ e ∈ (E p).filter (v ∈ ·), w p e) / Pr j v)) →
    (∀ j ∈ Icc 1 m, ∀ v ∈ V,
      (∑ p ∈ I j, ∑ e ∈ (E p).filter (v ∈ ·), w p e) ≤ D*Pr (j-1) v) →
    (∀ j ≤ m, ∀ v ∈ V, κ ≤ Pr j v) →
    ∃ f : ℕ → Finset ℕ, (∀ j ∈ Icc 1 m, ∀ p ∈ I j, f p = ∅ ∨ f p ∈ E p) ∧
      ((V \ ((Icc 1 m).biUnion I).biUnion f).card : ℝ) ≤
        (1+δ^((1:ℝ)/10^(m+1))) * ∑ v ∈ V, Pr m v

-- Random partition of the primes into rounds with prescribed degree shares.
def H3 : Prop :=
  ∀ K : ℝ, 3≤K → ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    ∀ (P V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ)
      (m : ℕ) (s : ℕ → ℝ),
      P.card ≤ x → 3≤C → C≤K →
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X)) →
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) →
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) →
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2) →
      (m:ℝ) ≤ U → (∀ j, 0 ≤ s j) → (∑ j ∈ Icc 1 m, s j) ≤ 1 →
      ∃ I : ℕ → Finset ℕ, (∀ j ∈ Icc 1 m, I j ⊆ P) ∧
        (∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, j ≠ k → Disjoint (I j) (I k)) ∧
        ∀ j ∈ Icc 1 m, ∀ q ∈ V,
          |(∑ p ∈ I j, ∑ e ∈ (E p).filter (q ∈ ·), w p e) -
            s j * ∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e| ≤ 1/U^2

-- Smooth numbers: at most x / log x positive integers up to x log x are z-smooth.
def H4 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) ∧
        ∀ p : ℕ, p.Prime → p ∣ n →
          (p : ℝ) ≤ (x : ℝ) ^
            (Real.log (Real.log (Real.log (x : ℝ))) / (4 * Real.log (Real.log (x : ℝ))))}.ncard : ℝ)
      ≤ (x : ℝ) / Real.log (x : ℝ)

namespace A

open Real Filter

-- Theorem 2 (sieving primes) of Ford, Green, Konyagin, Maynard, Tao: one residue class a p for
-- each prime p in (log^20 x, z] or (x/2, x] leaves O(x / log x) primes q in (x, y].
-- Smooth numbers: at most x / log x positive integers up to x log x have all their prime
-- factors at most z = x ^ (log_3 x / (4 log_2 x)).
lemma log_le_two_sqrt (t : ℝ) (ht : 0 < t) : log t ≤ 2 * √t := by
  have h1 : log (√t) = log t / 2 := Real.log_sqrt ht.le
  have h2 : log (√t) ≤ √t - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  linarith

lemma mul_log_le (A t : ℝ) (hA : 0 < A) (ht : (2 * A) ^ 2 ≤ t) : A * log t ≤ t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hs : 2 * A ≤ √t := Real.le_sqrt_of_sq_le ht
  have h1 := log_le_two_sqrt t ht0
  have h2 : √t * √t = t := Real.mul_self_sqrt ht0.le
  have h3 : 0 ≤ √t := Real.sqrt_nonneg t
  nlinarith

lemma covered_mono {x x' y : ℕ} (h : Green46.IsCoveredByResidues x y) (hx : x ≤ x') :
    Green46.IsCoveredByResidues x' y := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun m hm => ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := ha m hm
  exact ⟨p, hp.trans hx, h1, h2⟩

lemma covered_bdd (x : ℕ) : BddAbove {y | Green46.IsCoveredByResidues x y} := by
  classical
  set s : Finset ℕ := (Finset.range (x + 1)).filter Nat.Prime with hs
  refine ⟨2 * ∏ p ∈ s, p, ?_⟩
  rintro y ⟨a, ha⟩
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ∏ p ∈ s, p :=
    Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hcop : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime (fun p : ℕ => p)) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq
  have hne : ∀ p ∈ s, (fun p : ℕ => p) p ≠ 0 := fun p hp => (Finset.mem_filter.mp hp).2.ne_zero
  have hklt := Nat.chineseRemainderOfFinset_lt_prod (fun p : ℕ => a p + 1) (fun p : ℕ => p) hne hcop
  have hk := (Nat.chineseRemainderOfFinset (fun p : ℕ => a p + 1) (fun p : ℕ => p) s hne hcop).2
  set k : ℕ := (Nat.chineseRemainderOfFinset (fun p : ℕ => a p + 1) (fun p : ℕ => p) s hne hcop : ℕ)
    with hkdef
  have hm : k + ∏ p ∈ s, p ∈ Finset.Icc 1 y := by
    rw [Finset.mem_Icc]
    constructor
    · omega
    · have : k < ∏ p ∈ s, p := hklt
      omega
  obtain ⟨p, hpx, hp, hmod⟩ := ha _ hm
  have hps : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have h1 : k ≡ a p + 1 [MOD p] := hk p hps
  have h2 : k + ∏ p ∈ s, p ≡ k [MOD p] := by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun p : ℕ => p) hps
    rw [ht]
    exact Nat.add_mul_mod_self_left _ _ _
  have h3 : a p ≡ a p + 1 [MOD p] := (hmod.symm.trans h2).trans h1
  have h4 : p ∣ a p + 1 - a p := (Nat.modEq_iff_dvd' (Nat.le_succ (a p))).mp h3
  have h5 : p ∣ 1 := by simpa using h4
  exact hp.one_lt.ne' (Nat.dvd_one.mp h5)

lemma le_maxY (x y : ℕ) (h : Green46.IsCoveredByResidues x y) : (y : ℝ) ≤ Green46.maxY x := by
  unfold Green46.maxY
  exact_mod_cast le_csSup (covered_bdd x) h

lemma cover_step (x C : ℕ) (hC : 1 ≤ C) (y y' z B : ℝ) (a : ℕ → ℕ)
    (hy0 : 0 ≤ y) (hyy : y ≤ y') (hz : z ≤ x)
    (hM : ∀ m : ℕ, (m : ℝ) * x < 2 * y → (m : ℝ) ≤ B ∧ 2 * m ≤ x)
    (hcard : {q : ℕ | q.Prime ∧ x < q ∧ (q : ℝ) ≤ y ∧
        ∀ p : ℕ, p.Prime → (B < (p : ℝ) ∧ (p : ℝ) ≤ z ∨ x < 2 * p ∧ p ≤ x) →
          ¬ q ≡ a p [MOD p]}.ncard +
      {n : ℕ | 0 < n ∧ (n : ℝ) ≤ y' ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z}.ncard
        ≤ ((Finset.Ioc x (C * x)).filter Nat.Prime).card) :
    Green46.IsCoveredByResidues (C * x) (⌊y⌋₊ - x) := by
  classical
  set Q : Set ℕ := {q : ℕ | q.Prime ∧ x < q ∧ (q : ℝ) ≤ y ∧
        ∀ p : ℕ, p.Prime → (B < (p : ℝ) ∧ (p : ℝ) ≤ z ∨ x < 2 * p ∧ p ≤ x) →
          ¬ q ≡ a p [MOD p]} with hQ
  set R : Set ℕ := {n : ℕ | 0 < n ∧ (n : ℝ) ≤ y' ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z}
    with hR
  set a' : ℕ → ℕ := fun p =>
    if (B < (p : ℝ) ∧ (p : ℝ) ≤ z) ∨ (x < 2 * p ∧ p ≤ x) then a p else 0 with ha'
  set T : Set ℕ := {n : ℕ | x < n ∧ (n : ℝ) ≤ y ∧
    ∀ p : ℕ, p ≤ x → p.Prime → ¬ n ≡ a' p [MOD p]} with hT
  have hQfin : Q.Finite := (Set.finite_Iic ⌊y⌋₊).subset (fun q hq => Nat.le_floor hq.2.2.1)
  have hRfin : R.Finite := (Set.finite_Iic ⌊y'⌋₊).subset (fun n hn => Nat.le_floor hn.2.1)
  have hzero : ∀ n r : ℕ, n ∈ T → r.Prime → r ∣ n → r ≤ x →
      ¬ ((B < (r : ℝ) ∧ (r : ℝ) ≤ z) ∨ (x < 2 * r ∧ r ≤ x)) → False := by
    intro n r hn hr hrn hrx hcond
    have h1 := hn.2.2 r hrx hr
    have h2 : a' r = 0 := if_neg hcond
    rw [h2] at h1
    exact h1 ((Nat.modEq_zero_iff_dvd).mpr hrn)
  have hTsub : T ⊆ R ∪ Q := by
    intro n hn
    by_cases hsm : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z
    · left
      exact ⟨by have := hn.1; omega, hn.2.1.trans hyy, hsm⟩
    · right
      push Not at hsm
      obtain ⟨q, hq, hqn, hzq⟩ := hsm
      have hxq : x < 2 * q := by
        by_contra hcon
        push Not at hcon
        refine hzero n q hn hq hqn (by omega) ?_
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact absurd h2 (not_le.mpr hzq)
        · omega
      obtain ⟨m, rfl⟩ := hqn
      have hnpos : 0 < q * m := by have := hn.1; omega
      have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hnpos)
      have hmx : (m : ℝ) * x < 2 * y := by
        have h1 : ((q * m : ℕ) : ℝ) ≤ y := hn.2.1
        have h2 : (x : ℝ) < 2 * q := by exact_mod_cast hxq
        have h3 : (0 : ℝ) < m := by exact_mod_cast hmpos
        push_cast at h1
        nlinarith
      obtain ⟨hmB, hm2⟩ := hM m hmx
      have hm1 : m = 1 := by
        by_contra hne
        have hr := Nat.minFac_prime hne
        have hrm := Nat.minFac_le hmpos
        have hrd : m.minFac ∣ q * m := Dvd.dvd.mul_left (Nat.minFac_dvd m) q
        refine hzero _ m.minFac hn hr hrd (by omega) ?_
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · have : (m.minFac : ℝ) ≤ m := by exact_mod_cast hrm
          linarith
        · omega
      subst hm1
      rw [mul_one] at hn ⊢
      refine ⟨hq, hn.1, hn.2.1, ?_⟩
      intro p hp hcond
      have hpx : p ≤ x := by
        rcases hcond with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact_mod_cast h2.trans hz
        · exact h2
      have h7 := hn.2.2 p hpx hp
      rwa [show a' p = a p from if_pos hcond] at h7
  have hTfin : T.Finite := (hRfin.union hQfin).subset hTsub
  set Pr : Finset ℕ := (Finset.Ioc x (C * x)).filter Nat.Prime with hPr
  have hTcard : T.ncard ≤ Pr.card := by
    calc T.ncard ≤ (R ∪ Q).ncard := Set.ncard_le_ncard hTsub (hRfin.union hQfin)
      _ ≤ R.ncard + Q.ncard := Set.ncard_union_le R Q
      _ ≤ Pr.card := by omega
  obtain ⟨f, hfmaps, hfinj⟩ : ∃ f : ℕ → ℕ, T ⊆ f ⁻¹' (Pr : Set ℕ) ∧ Set.InjOn f T := by
    apply hTfin.exists_injOn_of_encard_le
    rw [← hTfin.cast_ncard_eq, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hTcard
  set g : ℕ → ℕ := fun p => if p ≤ x then a' p else
      (if h : ∃ n, n ∈ T ∧ f n = p then Classical.choose h else 0) with hg
  unfold Green46.IsCoveredByResidues
  refine ⟨fun p => g p + (p - 1) * x, ?_⟩
  intro m hm
  rw [Finset.mem_Icc] at hm
  have key : ∃ p ≤ C * x, p.Prime ∧ m + x ≡ g p [MOD p] := by
    by_cases hmT : m + x ∈ T
    · have hp : f (m + x) ∈ Pr := hfmaps hmT
      rw [hPr, Finset.mem_filter, Finset.mem_Ioc] at hp
      refine ⟨f (m + x), hp.1.2, hp.2, ?_⟩
      have hex : ∃ n, n ∈ T ∧ f n = f (m + x) := ⟨m + x, hmT, rfl⟩
      have hgp : g (f (m + x)) = m + x := by
        have hspec := Classical.choose_spec hex
        have hnle : ¬ f (m + x) ≤ x := by omega
        simp only [hg]
        rw [if_neg hnle, dif_pos hex]
        exact hfinj hspec.1 hmT hspec.2
      rw [hgp]
    · have hxn : x < m + x := by omega
      have hny : ((m + x : ℕ) : ℝ) ≤ y := by
        have h8 : m + x ≤ ⌊y⌋₊ := by omega
        exact (Nat.le_floor_iff hy0).mp h8
      have h9 : ¬ ∀ p : ℕ, p ≤ x → p.Prime → ¬ m + x ≡ a' p [MOD p] :=
        fun h => hmT ⟨hxn, hny, h⟩
      push Not at h9
      obtain ⟨p, hpx, hp, hmod⟩ := h9
      refine ⟨p, hpx.trans (Nat.le_mul_of_pos_left x (by omega)), hp, ?_⟩
      rw [show g p = a' p from if_pos hpx]
      exact hmod
  obtain ⟨p, hpC, hp, hmod⟩ := key
  refine ⟨p, hpC, hp, ?_⟩
  have h2 : g p + (p - 1) * x + x = g p + p * x := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.one_le; omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h3 : m + x ≡ g p + (p - 1) * x + x [MOD p] := by
    rw [h2]
    have h4 : (g p + p * x) % p = g p % p := Nat.add_mul_mod_self_left _ _ _
    exact hmod.trans h4.symm
  exact Nat.ModEq.add_right_cancel' x h3

lemma card_primes_Ioc (x n : ℕ) (h : x ≤ n) :
    ((Finset.Ioc x n).filter Nat.Prime).card + Nat.primeCounting x = Nat.primeCounting n := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_eq_filter_Ioc_zero,
    ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le x) h, Finset.filter_union, add_comm]
  refine (Finset.card_union_of_disjoint ?_).symm
  rw [Finset.disjoint_left]
  intro p hp hp'
  have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp').1).1
  omega

lemma exists_many_primes (K : ℝ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
    K * (x : ℝ) / log (x : ℝ) ≤ (((Finset.Ioc x (C * x)).filter Nat.Prime).card : ℝ) := by
  set C : ℕ := ⌈6 * (|K| + 3)⌉₊ + 1 with hCdef
  have hC6 : 6 * (|K| + 3) ≤ (C : ℝ) := by
    have h := Nat.le_ceil (6 * (|K| + 3))
    rw [hCdef]
    push_cast
    linarith
  have hC1 : 1 ≤ C := by omega
  refine ⟨C, hC1, ?_⟩
  have hup := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  filter_upwards [hup, eventually_ge_atTop (max C 64)] with x hx hxge
  have hxC : C ≤ x := (le_max_left _ _).trans hxge
  have hx64 : 64 ≤ x := (le_max_right _ _).trans hxge
  rw [Nat.floor_natCast] at hx
  have hxR : (64 : ℝ) ≤ x := by exact_mod_cast hx64
  have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  have hCx : (C : ℝ) ≤ x := by exact_mod_cast hxC
  have hlogx : 0 < log (x : ℝ) := Real.log_pos (by linarith)
  set u : ℝ := (x : ℝ) / log (x : ℝ) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hlogx.le
  have hul : u * log (x : ℝ) = x := div_mul_cancel₀ _ hlogx.ne'
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  -- upper bound for the primes up to x
  have hpix : (Nat.primeCounting x : ℝ) ≤ 2.4 * u := by
    have h1 : (log 4 + 1) * (x : ℝ) / log (x : ℝ) = (log 4 + 1) * u := by
      rw [hu, mul_div_assoc]
    rw [h1] at hx
    have h2 : (log 4 + 1) * u ≤ 2.4 * u := by
      apply mul_le_mul_of_nonneg_right _ hu0
      rw [hlog4]
      linarith
    linarith
  -- lower bound for the primes up to C x
  have hn : ((C * x : ℕ) : ℝ) = (C : ℝ) * x := by push_cast; ring
  have hnge : (64 : ℝ) ≤ (C : ℝ) * x := by nlinarith
  have hlogn : 0 < log ((C : ℝ) * x) := Real.log_pos (by linarith)
  have hlogn2 : log ((C : ℝ) * x) ≤ 2 * log (x : ℝ) := by
    rw [Real.log_mul (by linarith) (by linarith)]
    have := Real.log_le_log (by linarith) hCx
    linarith
  have hlog1 : log ((C : ℝ) * x + 1) ≤ ((C : ℝ) * x + 1) / 4 := by
    have := mul_log_le 4 ((C : ℝ) * x + 1) (by norm_num) (by norm_num; linarith)
    linarith
  have hpin : 0.17 * (C : ℝ) * u ≤ (Nat.primeCounting (C * x) : ℝ) := by
    have h1 := Chebyshev.pi_ge (C * x)
    rw [hn] at h1
    refine le_trans ?_ h1
    rw [le_div_iff₀ hlogn]
    have h2 : 0.17 * (C : ℝ) * u * log ((C : ℝ) * x) ≤ 0.17 * (C : ℝ) * u * (2 * log (x : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogn2 (by positivity)
    have h3 : 0.17 * (C : ℝ) * u * (2 * log (x : ℝ)) = 0.34 * ((C : ℝ) * (u * log (x : ℝ))) := by
      ring
    rw [hul] at h3
    nlinarith
  have hcardeq := card_primes_Ioc x (C * x) (Nat.le_mul_of_pos_left x (by omega))
  have hcardR : (((Finset.Ioc x (C * x)).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting (C * x) : ℝ) - (Nat.primeCounting x : ℝ) := by
    have : (((Finset.Ioc x (C * x)).filter Nat.Prime).card : ℝ) + (Nat.primeCounting x : ℝ) =
        (Nat.primeCounting (C * x) : ℝ) := by exact_mod_cast hcardeq
    linarith
  rw [hcardR, mul_div_assoc, ← hu]
  have hK : K ≤ |K| := le_abs_self K
  have h5 : (K + 2.4) * u ≤ 0.17 * (C : ℝ) * u := by
    apply mul_le_mul_of_nonneg_right _ hu0
    have : 0 ≤ |K| := abs_nonneg K
    linarith
  linarith

lemma ev_log (B : ℝ) : ∀ᶠ x : ℕ in atTop, B ≤ log (x : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B

lemma ev_log2 (B : ℝ) : ∀ᶠ x : ℕ in atTop, B ≤ log (log (x : ℝ)) :=
  (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop B

lemma ev_log3 (B : ℝ) : ∀ᶠ x : ℕ in atTop, B ≤ log (log (log (x : ℝ))) :=
  (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually_ge_atTop B

lemma f_compare (x X D : ℝ) (hD : 1 ≤ D) (hxX : x ≤ X) (hXD : X ≤ D * x) (hx0 : 0 < x)
    (hL : 2 ≤ log x) (hLD : log D ≤ log x) (hL3 : 1 ≤ log (log (log x))) :
    0 ≤ X * log X * log (log (log X)) / log (log X) ∧
    X * log X * log (log (log X)) / log (log X) ≤
      4 * D * (x * log x * log (log (log x)) / log (log x)) := by
  have hX0 : 0 < X := hx0.trans_le hxX
  have h1 : log x ≤ log X := Real.log_le_log hx0 hxX
  have h2 : log X ≤ 2 * log x := by
    calc log X ≤ log (D * x) := Real.log_le_log hX0 hXD
      _ = log D + log x := Real.log_mul (by linarith) hx0.ne'
      _ ≤ 2 * log x := by linarith
  have hlx : 0 < log x := by linarith
  have h3 : log (log x) ≤ log (log X) := Real.log_le_log hlx h1
  have hl2 : log 2 ≤ log (log x) := Real.log_le_log (by norm_num) hL
  have hlog2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have h4 : log (log X) ≤ 2 * log (log x) := by
    calc log (log X) ≤ log (2 * log x) := Real.log_le_log (by linarith) h2
      _ = log 2 + log (log x) := Real.log_mul (by norm_num) hlx.ne'
      _ ≤ 2 * log (log x) := by linarith
  have hl2x : 0 < log (log x) := by linarith
  have h5 : log (log (log x)) ≤ log (log (log X)) := Real.log_le_log hl2x h3
  have hlog2' : log (2 : ℝ) ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h6 : log (log (log X)) ≤ 2 * log (log (log x)) := by
    calc log (log (log X)) ≤ log (2 * log (log x)) := Real.log_le_log (by linarith) h4
      _ = log 2 + log (log (log x)) := Real.log_mul (by norm_num) hl2x.ne'
      _ ≤ 2 * log (log (log x)) := by linarith
  have hl2X : 0 < log (log X) := by linarith
  have hnum : 0 ≤ X * log X * log (log (log X)) :=
    mul_nonneg (mul_nonneg hX0.le (by linarith)) (by linarith)
  refine ⟨div_nonneg hnum hl2X.le, ?_⟩
  rw [div_le_iff₀ hl2X]
  have a1 : X * log X ≤ (D * x) * (2 * log x) :=
    mul_le_mul hXD h2 (by linarith) (mul_nonneg (by linarith) hx0.le)
  have a2 : X * log X * log (log (log X)) ≤ (D * x) * (2 * log x) * (2 * log (log (log x))) :=
    mul_le_mul a1 h6 (by linarith) (mul_nonneg (mul_nonneg (by linarith) hx0.le) (by linarith))
  have a3 : (D * x) * (2 * log x) * (2 * log (log (log x))) =
      4 * D * (x * log x * log (log (log x)) / log (log x)) * log (log x) := by
    field_simp
    ring
  have a4 : 0 ≤ 4 * D * (x * log x * log (log (log x)) / log (log x)) :=
    mul_nonneg (by linarith)
      (div_nonneg (mul_nonneg (mul_nonneg hx0.le hlx.le) (by linarith)) hl2x.le)
  have a5 := mul_le_mul_of_nonneg_left h3 a4
  linarith

theorem r1_main : (∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ᶠ x : ℕ in atTop, ∃ a : ℕ → ℕ,
    ({q : ℕ | q.Prime ∧ x < q ∧
        (q : ℝ) ≤ c * (x : ℝ) * Real.log (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ))) /
          Real.log (Real.log (x : ℝ)) ∧
        ∀ p : ℕ, p.Prime →
          (Real.log (x : ℝ) ^ 20 < (p : ℝ) ∧
              (p : ℝ) ≤ (x : ℝ) ^
                (Real.log (Real.log (Real.log (x : ℝ))) / (4 * Real.log (Real.log (x : ℝ)))) ∨
            x < 2 * p ∧ p ≤ x) →
          ¬ q ≡ a p [MOD p]}.ncard : ℝ) ≤ K * (x : ℝ) / Real.log (x : ℝ)) →
    (∀ᶠ x : ℕ in atTop,
    ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) ∧
        ∀ p : ℕ, p.Prime → p ∣ n →
          (p : ℝ) ≤ (x : ℝ) ^
            (Real.log (Real.log (Real.log (x : ℝ))) / (4 * Real.log (Real.log (x : ℝ))))}.ncard : ℝ)
      ≤ (x : ℝ) / Real.log (x : ℝ)) → type_of% @Green46.green_46.variants.lower := by
  rintro ⟨c, hc, K, hH1⟩ hH2
  obtain ⟨C, hC, hPr⟩ := exists_many_primes (K + 1)
  have hcov : ∀ᶠ x : ℕ in atTop, Green46.IsCoveredByResidues (C * x)
      (⌊c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ))⌋₊ - x) := by
    filter_upwards [hH1, hH2, hPr, ev_log 2, ev_log2 (max 1 ((2 * c) ^ 2)), ev_log3 0,
      eventually_ge_atTop 100] with x h1 h2 h3 hL hL2 hL3 hx100
    obtain ⟨a, ha⟩ := h1
    have hxR : (100 : ℝ) ≤ x := by exact_mod_cast hx100
    have hxpos : (0 : ℝ) < x := by linarith
    have hL2pos : 0 < log (log (x : ℝ)) := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hL2)
    have hcL3 : c * log (log (log (x : ℝ))) ≤ log (log (x : ℝ)) :=
      mul_log_le c _ hc ((le_max_right _ _).trans hL2)
    have hxL : 0 ≤ (x : ℝ) * log (x : ℝ) := mul_nonneg hxpos.le (by linarith)
    have hy : c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ)) ≤
        (x : ℝ) * log (x : ℝ) := by
      rw [div_le_iff₀ hL2pos]
      have := mul_le_mul_of_nonneg_left hcL3 hxL
      nlinarith
    have hy0 : 0 ≤ c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ)) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc.le hxpos.le) (by linarith)) hL3)
        hL2pos.le
    have hL3le : log (log (log (x : ℝ))) ≤ 4 * log (log (x : ℝ)) := by
      have := Real.log_le_sub_one_of_pos hL2pos
      linarith
    have hz : (x : ℝ) ^ (log (log (log (x : ℝ))) / (4 * log (log (x : ℝ)))) ≤ x := by
      calc (x : ℝ) ^ (log (log (log (x : ℝ))) / (4 * log (log (x : ℝ))))
          ≤ (x : ℝ) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            rw [div_le_one (by linarith)]
            exact hL3le
        _ = x := Real.rpow_one _
    have h4log : 4 * log (x : ℝ) < x := by
      have := mul_log_le 5 (x : ℝ) (by norm_num) (by norm_num; linarith)
      linarith
    have hM : ∀ m : ℕ, (m : ℝ) * x <
        2 * (c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ))) →
        (m : ℝ) ≤ log (x : ℝ) ^ 20 ∧ 2 * m ≤ x := by
      intro m hm
      have hm2 : (m : ℝ) < 2 * log (x : ℝ) := by
        have h5 : (m : ℝ) * x < 2 * log (x : ℝ) * x := by nlinarith
        exact lt_of_mul_lt_mul_right h5 hxpos.le
      constructor
      · have h6 : log (x : ℝ) ^ 2 ≤ log (x : ℝ) ^ 20 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith
      · have h7 : (2 * m : ℝ) < x := by linarith
        exact_mod_cast h7.le
    refine cover_step x C hC _ _ _ _ a hy0 hy hz hM ?_
    have h8 : ((K + 1) * (x : ℝ) / log (x : ℝ)) =
        K * (x : ℝ) / log (x : ℝ) + (x : ℝ) / log (x : ℝ) := by ring
    rw [h8] at h3
    have h9 := (add_le_add ha h2).trans h3
    exact_mod_cast h9
  have hfin : ∀ᶠ x : ℕ in atTop, Green46.IsCoveredByResidues (C * x)
      (⌊c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ))⌋₊ - x) ∧
      1 ≤ x ∧ 2 ≤ log (x : ℝ) ∧ log (2 * (C : ℝ)) ≤ log (x : ℝ) ∧
      1 ≤ log (log (log (x : ℝ))) ∧ 4 / c * log (log (x : ℝ)) ≤ log (x : ℝ) := by
    filter_upwards [hcov, eventually_ge_atTop 1,
      ev_log (max 2 (max (log (2 * (C : ℝ))) ((2 * (4 / c)) ^ 2))), ev_log3 1]
      with x h1 h2 h3 h4
    refine ⟨h1, h2, (le_max_left _ _).trans h3,
      ((le_max_left _ _).trans (le_max_right _ _)).trans h3, h4, ?_⟩
    exact mul_log_le (4 / c) _ (by positivity)
      (((le_max_right _ _).trans (le_max_right _ _)).trans h3)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfin
  refine Asymptotics.IsBigO.of_bound (16 * C / c) ?_
  filter_upwards [eventually_ge_atTop (N * C)] with X hX
  have hxN : N ≤ X / C := (Nat.le_div_iff_mul_le hC).mpr hX
  obtain ⟨hcv, hx1, hL, hLD, hL3, hLL2⟩ := hN (X / C) hxN
  set x : ℕ := X / C with hxdef
  have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hmax := le_maxY _ _ (covered_mono hcv (Nat.mul_div_le X C))
  have hXle : X ≤ 2 * C * x := by
    have h1 : X < C * (X / C + 1) := Nat.lt_mul_div_succ X hC
    have h2 : C ≤ C * x := Nat.le_mul_of_pos_right C hx1
    rw [← hxdef, Nat.mul_succ] at h1
    nlinarith
  have hXleR : (X : ℝ) ≤ 2 * C * x := by exact_mod_cast hXle
  have hxX : (x : ℝ) ≤ X := by
    have : x ≤ X := Nat.div_le_self X C
    exact_mod_cast this
  obtain ⟨hf0, hfle⟩ := f_compare (x : ℝ) (X : ℝ) (2 * C) (by linarith) hxX hXleR (by linarith)
    hL hLD hL3
  have hlx : 0 < log (x : ℝ) := by linarith
  have hl2x : 0 < log (log (x : ℝ)) := by
    have h1 : log (2 : ℝ) ≤ log (log (x : ℝ)) := Real.log_le_log (by norm_num) hL
    have h2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
    linarith
  -- c f(x) is at least 4 x
  have hcf : 4 * (x : ℝ) ≤
      c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ)) := by
    rw [le_div_iff₀ hl2x]
    have h1 : 4 * log (log (x : ℝ)) ≤ c * log (x : ℝ) := by
      have := mul_le_mul_of_nonneg_left hLL2 hc.le
      rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
      exact this
    have h2 : c * (x : ℝ) * log (x : ℝ) ≤ c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) :=
      le_mul_of_one_le_right (by positivity) hL3
    nlinarith
  have hfloor : c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ)) - 1 - x ≤
      Green46.maxY X := by
    refine le_trans ?_ hmax
    have h1 := Nat.lt_floor_add_one
      (c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ)))
    have h2 : ⌊c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ))⌋₊ ≤
        ⌊c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ))⌋₊ - x + x := by
      omega
    have h3 : ((⌊c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ))⌋₊ : ℕ) : ℝ)
        ≤ ((⌊c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ))⌋₊ - x : ℕ) : ℝ)
          + x := by exact_mod_cast h2
    linarith
  have hmaxnn : 0 ≤ Green46.maxY X := by
    unfold Green46.maxY
    exact Nat.cast_nonneg _
  have hbl : Green46.bestLower X =
      (X : ℝ) * log (X : ℝ) * log (log (log (X : ℝ))) / log (log (X : ℝ)) := rfl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hmaxnn, hbl, abs_of_nonneg hf0]
  -- with F = f(x): f(X) ≤ 8 C F and c F - 1 - x ≤ maxY X and 4 x ≤ c F
  have hF : c * (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ)) =
      c * ((x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ))) := by ring
  rw [hF] at hcf hfloor
  set F : ℝ := (x : ℝ) * log (x : ℝ) * log (log (log (x : ℝ))) / log (log (x : ℝ)) with hFdef
  have h10 : c * F / 2 ≤ Green46.maxY X := by linarith
  have h11 : 4 * (2 * (C : ℝ)) * F ≤ 16 * C / c * Green46.maxY X := by
    have h12 : 16 * (C : ℝ) / c * (c * F / 2) ≤ 16 * C / c * Green46.maxY X :=
      mul_le_mul_of_nonneg_left h10 (by positivity)
    have h13 : 16 * (C : ℝ) / c * (c * F / 2) = 4 * (2 * (C : ℝ)) * F := by
      field_simp
      ring
    linarith
  linarith


end A

namespace B

open Finset Filter Real
open scoped Classical

private lemma one_large_prime {x q r p s : ℕ} (qr : q < r) (short : 4*r < x*x)
    (pp : p.Prime) (sp : s.Prime) (lp : x < 2*p) (ls : x < 2*s)
    (dp : q ≡ r [MOD p]) (ds : q ≡ r [MOD s]) : p = s := by
  by_contra different
  have cp := (Nat.coprime_primes pp sp).mpr different
  have prod := cp.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' qr.le).mp dp)
    ((Nat.modEq_iff_dvd' qr.le).mp ds)
  have bound := (Nat.le_of_dvd (Nat.sub_pos_of_lt qr) prod).trans (Nat.sub_le r q)
  have hx : x*x < (2*p)*(2*s) := lt_of_le_of_lt
    (Nat.mul_le_mul_right x lp.le) (Nat.mul_lt_mul_of_pos_left ls (by omega))
  nlinarith

private lemma pair_weight (P : Finset ℕ) (E : ℕ → Finset (Finset ℕ))
    (w : ℕ → Finset ℕ → ℝ) {x q r : ℕ} (qr : q < r) (short : 4*r < x*x)
    (large : ∀ p ∈ P, p.Prime ∧ x < 2*p)
    (labels : ∀ p ∈ P, ∀ e ∈ E p, ∃ a : ℕ, ∀ v ∈ e, v ≡ a [MOD p])
    (pos : ∀ p ∈ P, ∀ e ∈ E p, 0 ≤ w p e)
    {ε : ℝ} (hε : 0 ≤ ε)
    (sparse : ∀ p ∈ P, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ ε) :
    (∑ p ∈ P, ∑ e ∈ (E p).filter (fun e => q ∈ e ∧ r ∈ e), w p e) ≤ ε := by
  classical
  let J (p : ℕ) := (E p).filter (fun e => q ∈ e ∧ r ∈ e)
  change (∑ p ∈ P, ∑ e ∈ J p, w p e) ≤ ε
  have empty (p : ℕ) (hp : p ∈ P) (incompatible : ¬ q ≡ r [MOD p]) : J p = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he both
    obtain ⟨a, ha⟩ := labels p hp e he
    exact incompatible ((ha q both.1).trans (ha r both.2).symm)
  by_cases ex : ∃ p ∈ P, q ≡ r [MOD p]
  · obtain ⟨p, hp, hmod⟩ := ex
    have only : (∑ s ∈ P, ∑ e ∈ J s, w s e) = ∑ e ∈ J p, w p e := by
      apply Finset.sum_eq_single p
      · intro s hs hne
        have no : ¬ q ≡ r [MOD s] := fun h =>
          hne (one_large_prime qr short (large s hs).1 (large p hp).1
            (large s hs).2 (large p hp).2 h hmod)
        simp [empty s hs no]
      · intro h
        exact (h hp).elim
    rw [only]
    apply le_trans _ (sparse p hp)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      obtain ⟨he', hq, _⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨he', hq⟩
    · intro e he _
      exact pos p hp e (Finset.mem_filter.mp he).1
  · have zero : (∑ p ∈ P, ∑ e ∈ J p, w p e) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have no : ¬ q ≡ r [MOD p] := fun h => ex ⟨p, hp, h⟩
      simp [empty p hp no]
    simpa only [zero] using hε

theorem b_main : (∃ c K : ℝ, 0<c ∧ 3≤K ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    let y := c*X*log X*log U/U
    let z := X^(log U/(4*U))
    let P := (Ioc (x/2) x).filter Nat.Prime
    ∃ a : ℕ → ℕ,
    let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
      ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
    ∃ (V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ),
      V ⊆ Q ∧ (∀ r ∈ V, 4*r < x*x) ∧ U^3 ≤ V.card ∧ (V.card:ℝ) ≤ K*X*U/log X ∧
      ((Q\V).card:ℝ) ≤ K*X/log X ∧ 3≤C ∧ C≤K ∧
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X) ∧
        ∃ b : ℕ, ∀ q ∈ e, q ≡ b [MOD p]) ∧
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) ∧
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) ∧
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2)) →
    (∀ K : ℝ, 3≤K → ∃ D : ℝ, 0<D ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    ∀ (P V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ),
      P.card ≤ x → U^3 ≤ V.card → 3≤C → C≤K →
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X)) →
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) →
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) →
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2) →
      (∀ q ∈ V, ∀ r ∈ V, q<r →
        (∑ p ∈ P, ∑ e ∈ (E p).filter (fun e => q ∈ e ∧ r ∈ e), w p e) ≤ X^(-3/5:ℝ)) →
      ∃ f : ℕ → Finset ℕ, (∀ p ∈ P, f p = ∅ ∨ f p ∈ E p) ∧
        ((V\P.biUnion f).card:ℝ) ≤ D*V.card/U) →
    (∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ᶠ x : ℕ in atTop, ∃ a : ℕ → ℕ,
    ({q : ℕ | q.Prime ∧ x < q ∧
        (q : ℝ) ≤ c * (x : ℝ) * Real.log (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ))) /
          Real.log (Real.log (x : ℝ)) ∧
        ∀ p : ℕ, p.Prime →
          (Real.log (x : ℝ) ^ 20 < (p : ℝ) ∧
              (p : ℝ) ≤ (x : ℝ) ^
                (Real.log (Real.log (Real.log (x : ℝ))) / (4 * Real.log (Real.log (x : ℝ)))) ∨
            x < 2 * p ∧ p ≤ x) →
          ¬ q ≡ a p [MOD p]}.ncard : ℝ) ≤ K * (x : ℝ) / Real.log (x : ℝ)) := by
  classical
  intro model rounding
  obtain ⟨c, K, hc, hK, good⟩ := model
  obtain ⟨D, hD, round⟩ := rounding K hK
  refine ⟨c, hc, K+D*K, ?_⟩
  filter_upwards [good, round, OMA.R_Green46_green_46_variants_lower_R2.A.ev_log 1,
    OMA.R_Green46_green_46_variants_lower_R2.A.ev_log2 1] with x hg hr hlog hlog₂
  let X : ℝ := x
  let U := log (log X)
  let y := c*X*log X*log U/U
  let z := X^(log U/(4*U))
  let P := (Ioc (x/2) x).filter Nat.Prime
  obtain ⟨a, V, E, w, C, _, small, big, vupper, exceptional, hC, hCK, edges, prob, sparse, degrees⟩ := hg
  let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
    ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
  have large (p : ℕ) (hp : p ∈ P) : p.Prime ∧ x < 2*p := by
    obtain ⟨hm, pr⟩ := Finset.mem_filter.mp hp
    have lower := (Finset.mem_Ioc.mp hm).1
    exact ⟨pr, by omega⟩
  have psize : P.card ≤ x := by
    have le := Finset.card_le_card (Finset.filter_subset Nat.Prime (Ioc (x/2) x))
    simpa [P] using le.trans (show (Ioc (x/2) x).card ≤ x by simp)
  obtain ⟨f, choices, leftover⟩ := hr P V E w C psize big hC hCK
    (fun p hp e he => ⟨(edges p hp e he).1, (edges p hp e he).2.1⟩) prob sparse degrees
    (fun q hq r hr' qr => pair_weight P E w qr (small r hr') large
      (fun p hp e he => (edges p hp e he).2.2) (fun p hp => (prob p hp).2)
      (Real.rpow_nonneg (Nat.cast_nonneg x) _) (fun p hp => sparse p hp q hq))
  let b (p : ℕ) : ℕ := if hp : p ∈ P then
    if he : f p ∈ E p then Classical.choose ((edges p hp (f p) he).2.2) else 0 else a p
  have chosen (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ f p) : q ≡ b p [MOD p] := by
    rcases choices p hp with hem | he
    · simp [hem] at hq
    · simpa only [b, dif_pos hp, dif_pos he] using
        (Classical.choose_spec ((edges p hp (f p) he).2.2)) q hq
  refine ⟨b, ?_⟩
  let T : Set ℕ := {q | q.Prime ∧ x < q ∧ (q:ℝ) ≤ y ∧ ∀ p : ℕ, p.Prime →
    (log X^20 < p ∧ (p:ℝ) ≤ z ∨ x < 2*p ∧ p ≤ x) → ¬q ≡ b p [MOD p]}
  change (T.ncard:ℝ) ≤ (K+D*K)*X/log X
  have contained : T ⊆ (↑((Q\V) ∪ (V\P.biUnion f)) : Set ℕ) := by
    intro q hq
    obtain ⟨prime, low, high, missed⟩ := hq
    have inQ : q ∈ Q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨low, Nat.le_floor high⟩, prime, ?_⟩
      intro p pp hp lo hi hit
      apply missed p pp (Or.inl ⟨lo,hi⟩)
      simpa only [b, dif_neg hp] using hit
    by_cases hv : q ∈ V
    · refine Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hv, ?_⟩))
      intro hu
      obtain ⟨p, hp, inc⟩ := Finset.mem_biUnion.mp hu
      have endp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      exact missed p (large p hp).1 (Or.inr ⟨(large p hp).2, endp⟩) (chosen p hp q inc)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨inQ,hv⟩))
  have count : T.ncard ≤ (Q\V).card + (V\P.biUnion f).card := by
    have le := Set.ncard_le_ncard contained (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at le
    exact le.trans (Finset.card_union_le _ _)
  have countR : (T.ncard:ℝ) ≤ ((Q\V).card:ℝ) + ((V\P.biUnion f).card:ℝ) := by exact_mod_cast count
  change ((Q\V).card:ℝ) ≤ K*X/log X at exceptional
  change (V.card:ℝ) ≤ K*X*U/log X at vupper
  change ((V\P.biUnion f).card:ℝ) ≤ D*V.card/U at leftover
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one hlog₂
  have lx : 0 < log X := lt_of_lt_of_le zero_lt_one hlog
  calc
    (T.ncard:ℝ) ≤ K*X/log X + D*V.card/U := countR.trans (add_le_add exceptional leftover)
    _ ≤ K*X/log X + D*(K*X*U/log X)/U := by gcongr
    _ = (K+D*K)*X/log X := by field_simp


end B

namespace C
theorem c_h2 : (∀ (P V H : Finset ℕ) (T : ℕ → Finset ℤ) (μ : ℕ → ℤ → ℝ),
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, (∑ t ∈ T p, μ p t) = 1 ∧ ∀ t ∈ T p, 0 ≤ μ p t) →
    ∃ (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ),
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ e.card ≤ H.card ∧
        ∃ b : ℕ, ∀ q ∈ e, q ≡ b [MOD p]) ∧
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0 ≤ w p e) ∧
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) =
        ∑ t ∈ (T p).filter (fun t => ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p), μ p t)) := by
  intro P V H T μ hP hμ
  let edge : ℕ → ℤ → Finset ℕ := fun p t => V.filter (fun q => ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p)
  let w : ℕ → Finset ℕ → ℝ := fun p e => ∑ t ∈ (T p).filter (fun t => edge p t = e), μ p t
  have hfib : ∀ p (g : ℤ → ℝ), (∑ e ∈ (T p).image (edge p),
      ∑ t ∈ (T p).filter (fun t => edge p t = e), g t) = ∑ t ∈ T p, g t :=
    fun p g => Finset.sum_fiberwise_of_maps_to (fun t ht => Finset.mem_image_of_mem _ ht) g
  refine ⟨fun p => (T p).image (edge p), w, ?_, ?_, ?_⟩
  · intro p hp e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · have hsub : edge p t ⊆ H.image (fun h : ℕ => (t + (h:ℤ)*p).toNat) := by
        intro q hq
        obtain ⟨-, h, hh, hq⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_image.mpr ⟨h, hh, by rw [← hq]; simp⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    · refine ⟨(t % (p:ℤ)).toNat, fun q hq => ?_⟩
      obtain ⟨-, h, hh, hq⟩ := Finset.mem_filter.mp hq
      have hp0 : (0:ℤ) < p := by exact_mod_cast hP p hp
      rw [← Int.natCast_modEq_iff]
      have e1 : (((t % (p:ℤ)).toNat : ℕ) : ℤ) = t % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
      rw [e1, hq]
      unfold Int.ModEq
      rw [Int.add_mul_emod_self_right, Int.emod_emod]
  · intro p hp
    refine ⟨?_, ?_⟩
    · simp only [w]
      rw [hfib p (μ p)]
      exact (hμ p hp).1
    · intro e he
      exact Finset.sum_nonneg fun t ht => (hμ p hp).2 t (Finset.mem_filter.mp ht).1
  · intro p hp q hq
    calc ∑ e ∈ ((T p).image (edge p)).filter (q ∈ ·), w p e
        = ∑ e ∈ (T p).image (edge p), ∑ t ∈ (T p).filter (fun t => edge p t = e),
            (if q ∈ edge p t then μ p t else 0) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs with hqe
          · apply Finset.sum_congr rfl
            intro t ht
            rw [(Finset.mem_filter.mp ht).2, if_pos hqe]
          · symm
            apply Finset.sum_eq_zero
            intro t ht
            rw [(Finset.mem_filter.mp ht).2, if_neg hqe]
      _ = ∑ t ∈ T p, (if q ∈ edge p t then μ p t else 0) := hfib p _
      _ = _ := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          apply Finset.filter_congr
          intro t _
          simp [edge, hq]


theorem c_h3 : (∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    4*(c*X*log X*log U/U) < X*X ∧
      U^3 + X/log X ≤ 40*c*X*U/log X) := by
  intro c hc
  have hR : ∀ᶠ X : ℝ in atTop, 4*(c*X*log X*log (log (log X))/log (log X)) < X*X ∧
      (log (log X))^3 + X/log X ≤ 40*c*X*log (log X)/log X := by
    have h1 : ∀ᶠ X : ℝ in atTop, log X ^ 4 ≤ X := by
      filter_upwards [(isLittleO_pow_log_id_atTop (n := 4)).bound one_pos, eventually_ge_atTop (1:ℝ)]
        with X hX hX1
      have h0 : 0 ≤ log X := log_nonneg hX1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 4), id,
        abs_of_nonneg (by linarith), one_mul] at hX
      exact hX
    have h2 : ∀ᶠ X : ℝ in atTop, log X ≤ 1/(8*c) * X := by
      filter_upwards [isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/(8*c) by positivity),
        eventually_ge_atTop (1:ℝ)] with X hX hX1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hX1), id,
        abs_of_nonneg (by linarith)] at hX
      exact hX
    have hll : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_log_atTop
    filter_upwards [h1, h2, hll.eventually_ge_atTop (1/(20*c)), hll.eventually_ge_atTop 1,
      eventually_gt_atTop (1:ℝ)] with X h1 h2 h3 h4 hX
    have hL : 0 < log X := log_pos hX
    have hX0 : 0 < X := by linarith
    set L := log X with hLdef
    set U := log L with hUdef
    have hU0 : 0 < U := by linarith
    have hUL : U ≤ L := by
      have := Real.log_le_sub_one_of_pos hL
      linarith
    constructor
    · have hlogU : log U / U < 1 := by
        rw [div_lt_one hU0]
        have := Real.log_le_sub_one_of_pos hU0
        linarith
      have hpos : 0 < c*X*L := by positivity
      calc 4*(c*X*L*log U/U) = 4*(c*X*L)*(log U/U) := by ring
        _ ≤ 4*(c*X*L)*1 := by
          apply mul_le_mul_of_nonneg_left hlogU.le (by positivity)
        _ < X*X := by
          have : 8*c*L ≤ X := by
            have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 8*c by positivity)
            rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
            linarith
          nlinarith
    · have hU3 : U^3 ≤ X/L := by
        rw [le_div_iff₀ hL]
        calc U^3 * L ≤ L^3 * L := by
              apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU0.le hUL 3) hL.le
          _ = L^4 := by ring
          _ ≤ X := h1
      have h40 : 2 ≤ 40*c*U := by
        have := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 40*c by positivity)
        rw [show 40*c*(1/(20*c)) = 2 by field_simp; norm_num] at this
        linarith
      have hXL : 0 ≤ X/L := by positivity
      calc U^3 + X/L ≤ 2*(X/L) := by linarith
        _ ≤ (40*c*U)*(X/L) := mul_le_mul_of_nonneg_right h40 hXL
        _ = 40*c*X*U/L := by ring
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hR] with x hx
  exact hx


open Finset Filter Real
open scoped Classical

theorem c_main : (∃ c K : ℝ, 0<c ∧ 3≤K ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    let y := c*X*log X*log U/U
    let z := X^(log U/(4*U))
    let P := (Ioc (x/2) x).filter Nat.Prime
    ∃ a : ℕ → ℕ,
    let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
      ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
    ∃ (H : Finset ℕ) (T : ℕ → Finset ℤ) (μ : ℕ → ℤ → ℝ) (C : ℝ),
      let hit (p q : ℕ) (t : ℤ) := ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p
      let mass (p q : ℕ) := ∑ t ∈ (T p).filter (hit p q), μ p t
      40*c*X*U/log X ≤ Q.card ∧ (Q.card:ℝ) ≤ K*X*U/log X ∧
      (H.card:ℝ) ≤ √(log X) ∧ 3 ≤ C ∧ C ≤ K ∧
      (∀ p ∈ P, (∑ t ∈ T p, μ p t) = 1 ∧ ∀ t ∈ T p, 0 ≤ μ p t) ∧
      (∀ p ∈ P, ∀ q ∈ Q, mass p q ≤ X^(-3/5:ℝ)) ∧
      (((Q.filter (fun q => 1/U^2 < |(∑ p ∈ P, mass p q)-C|)).card:ℝ) ≤ X/log X)) →
    (∀ (P V H : Finset ℕ) (T : ℕ → Finset ℤ) (μ : ℕ → ℤ → ℝ),
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, (∑ t ∈ T p, μ p t) = 1 ∧ ∀ t ∈ T p, 0 ≤ μ p t) →
    ∃ (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ),
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ e.card ≤ H.card ∧
        ∃ b : ℕ, ∀ q ∈ e, q ≡ b [MOD p]) ∧
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0 ≤ w p e) ∧
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) =
        ∑ t ∈ (T p).filter (fun t => ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p), μ p t)) →
    (∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    4*(c*X*log X*log U/U) < X*X ∧
      U^3 + X/log X ≤ 40*c*X*U/log X) →
    (∃ c K : ℝ, 0<c ∧ 3≤K ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    let y := c*X*log X*log U/U
    let z := X^(log U/(4*U))
    let P := (Ioc (x/2) x).filter Nat.Prime
    ∃ a : ℕ → ℕ,
    let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
      ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
    ∃ (V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ),
      V ⊆ Q ∧ (∀ r ∈ V, 4*r < x*x) ∧ U^3 ≤ V.card ∧ (V.card:ℝ) ≤ K*X*U/log X ∧
      ((Q\V).card:ℝ) ≤ K*X/log X ∧ 3≤C ∧ C≤K ∧
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X) ∧
        ∃ b : ℕ, ∀ q ∈ e, q ≡ b [MOD p]) ∧
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) ∧
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) ∧
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2)) := by
  classical
  intro model push growth
  obtain ⟨c,K,hc,hK,model⟩ := model
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [model, growth c hc, OMA.R_Green46_green_46_variants_lower_R2.A.ev_log 1] with x hx hg hlog
  let X : ℝ := x
  let U := log (log X)
  let y := c*X*log X*log U/U
  let z := X^(log U/(4*U))
  let P := (Ioc (x/2) x).filter Nat.Prime
  obtain ⟨a,H,T,μ,C,ql,qu,hs,cmin,cmax,law,sparse,exc⟩ := hx
  refine ⟨a,?_⟩
  let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
    ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
  let mass (p q : ℕ) := ∑ t ∈ (T p).filter (fun t => ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p), μ p t
  let B := Q.filter (fun q => 1/U^2 < |(∑ p ∈ P, mass p q)-C|)
  let V := Q \ B
  have vsub : V ⊆ Q := sdiff_subset
  have bsub : B ⊆ Q := filter_subset _ _
  have partition : V.card + B.card = Q.card := card_sdiff_add_card_eq_card bsub
  have partR : (V.card : ℝ) + B.card = Q.card := by exact_mod_cast partition
  have short (q : ℕ) (hq : q ∈ V) : 4*q < x*x := by
    have hy : 0 ≤ y := by
      by_contra! h
      have upper := (mem_Ioc.mp (mem_filter.mp (vsub hq)).1).2
      change q ≤ ⌊y⌋₊ at upper
      rw [Nat.floor_of_nonpos h.le] at upper
      have lower := (mem_Ioc.mp (mem_filter.mp (vsub hq)).1).1
      omega
    have bound : (q:ℝ) ≤ y := (Nat.le_floor_iff hy).mp (mem_Ioc.mp (mem_filter.mp (vsub hq)).1).2
    have shortR : 4*(q:ℝ) < (x:ℝ)*x := (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 4)).trans_lt hg.1
    exact_mod_cast shortR
  have ids : Q \ V = B := Finset.sdiff_sdiff_eq_self bsub
  change (B.card : ℝ) ≤ X/log X at exc
  change 40*c*X*U/log X ≤ Q.card at ql
  have large := hg.2
  change U^3 + X/log X ≤ 40*c*X*U/log X at large
  obtain ⟨E,w,edge,prob,hit⟩ := push P V H T μ
    (fun p hp => (mem_filter.mp hp).2.pos) law
  refine ⟨V,E,w,C,vsub,short,by linarith,
    (Nat.cast_le.mpr (card_le_card vsub)).trans qu,?_,cmin,cmax,?_,prob,?_,?_⟩
  · rw [ids]
    have h : 0 ≤ X/log X := div_nonneg (Nat.cast_nonneg _) (by linarith)
    exact exc.trans (by calc
      X/log X ≤ K*(X/log X) := le_mul_of_one_le_left h (by linarith)
      _ = K*X/log X := by ring)
  · intro p hp e he
    obtain ⟨sub,card,label⟩ := edge p hp e he
    exact ⟨sub,(Nat.cast_le.mpr card).trans hs,label⟩
  · intro p hp q hq
    rw [hit p hp q hq]
    exact sparse p hp q (vsub hq)
  · intro q hq
    have outside := (mem_sdiff.mp hq).2
    have good : |(∑ p ∈ P, mass p q)-C| ≤ 1/U^2 := by
      by_contra! bad
      exact outside (mem_filter.mpr ⟨vsub hq,bad⟩)
    have eq : (∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e) = ∑ p ∈ P, mass p q :=
      Finset.sum_congr rfl (fun p hp => hit p hp q hq)
    change |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2
    rwa [eq]


end C

namespace D

open Finset Filter Real
open scoped Classical

private lemma log5_le : log 5 ≤ 33/20 := by
  have h : log 5 = 2 * log 2 + log (5/4) := by
    rw [show (5:ℝ) = 2*2*(5/4) by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]; norm_num; ring
  have h1 := Real.log_two_lt_d9
  have h2 : log (5/4:ℝ) ≤ 5/4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

private lemma one_le_log5 : 1 ≤ log 5 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

private lemma step_bound {l ν μ : ℝ} (hl : |l| ≤ 1/10) (hν : |ν| ≤ μ) :
    |log 5 + l - log 5*(1+ν)*exp (-l)| ≤ 3*|l| + 2*μ := by
  set L := log 5 with hLdef
  have hL1 := one_le_log5; have hL2 := log5_le
  set r := exp (-l) - 1 - (-l) with hr
  have hr1 : |r| ≤ (-l)^2 := Real.abs_exp_sub_one_sub_id_le (by rw [abs_neg]; linarith)
  have hl2 : (-l)^2 ≤ |l|/10 := by
    rw [neg_sq, ← sq_abs]; nlinarith [abs_nonneg l]
  have he : exp (-l) = 1 - l + r := by rw [hr]; ring
  have hE : exp (-l) ≤ 6/5 := by
    rw [he]; have := (abs_le.mp hl).1; have := (abs_le.mp hr1).2; linarith
  have hνe : |ν * exp (-l)| ≤ μ * (6/5) := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul hν hE (exp_pos _).le ((abs_nonneg _).trans hν)
  have hexp : log 5 + l - log 5*(1+ν)*exp (-l) = (1+L)*l - L*r - L*(ν*exp (-l)) := by
    rw [he]; ring
  rw [hexp]
  have a1 : |(1+L)*l| = (1+L)*|l| := by rw [abs_mul, abs_of_pos (by linarith)]
  have a2 : |L*r| = L*|r| := by rw [abs_mul, abs_of_pos (by linarith)]
  have a3 : |L*(ν*exp (-l))| = L*|ν*exp (-l)| := by rw [abs_mul, abs_of_pos (by linarith)]
  have t1 := abs_sub ((1+L)*l - L*r) (L*(ν*exp (-l)))
  have t2 := abs_sub ((1+L)*l) (L*r)
  have b1 : (1+L)*|l| ≤ (53/20)*|l| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have b2 : L*|r| ≤ (33/20)*(|l|/10) := mul_le_mul hL2 (hr1.trans hl2) (abs_nonneg _) (by norm_num)
  have b3 : L*|ν*exp (-l)| ≤ (33/20)*(μ*(6/5)) := mul_le_mul hL2 hνe (abs_nonneg _) (by norm_num)
  have := (abs_nonneg ν).trans hν
  have := abs_nonneg l
  linarith

private lemma rec_bound (dd Pr : ℕ → ℝ) (m : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) (hsmall : 2*4^m*μ ≤ 1/10)
    (h0 : Pr 0 = 1) (hrec : ∀ j < m, Pr (j+1) = Pr j * exp (-dd (j+1) / Pr j))
    (hd : ∀ j < m, |dd (j+1) - (1/5)^j*log 5| ≤ μ*((1/5)^j*log 5)) :
    ∀ j ≤ m, ∃ l, |l| ≤ 2*4^j*μ ∧ Pr j = (1/5)^j * exp l := by
  intro j
  induction j with
  | zero => intro _; exact ⟨0, by simp; positivity, by simp [h0]⟩
  | succ j ih =>
    intro hj
    obtain ⟨l, hl, hP⟩ := ih (by omega)
    have hjm : j < m := by omega
    set a := (1/5:ℝ)^j*log 5 with ha
    have hL1 := one_le_log5
    have hapos : 0 < a := by positivity
    set ν := (dd (j+1) - a)/a with hν
    have hdd : dd (j+1) = a*(1+ν) := by rw [hν]; field_simp; ring
    have hνb : |ν| ≤ μ := by
      rw [hν, abs_div, abs_of_pos hapos, div_le_iff₀ hapos]; exact hd j hjm
    have h4 : (4:ℝ)^j ≤ 4^m := pow_le_pow_right₀ (by norm_num) hjm.le
    have hl' : |l| ≤ 1/10 := by nlinarith
    refine ⟨log 5 + l - log 5*(1+ν)*exp (-l), ?_, ?_⟩
    · have := step_bound hl' hνb
      have h1 : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
      rw [pow_succ]; nlinarith
    · rw [hrec j hjm, hP, hdd, ha]
      have hel := exp_pos l
      have h5 : (0:ℝ) < (1/5)^j := by positivity
      have key : -((1/5)^j*log 5*(1+ν)) / ((1/5)^j*exp l) = -(log 5*(1+ν)*exp (-l)) := by
        rw [exp_neg]; field_simp
      rw [key, show log 5 + l - log 5*(1+ν)*exp (-l) = (log 5 + l) + -(log 5*(1+ν)*exp (-l)) by ring,
        exp_add, exp_add, exp_log (by norm_num)]
      ring

private lemma ev (C₀ : ℝ) (hC : 1 ≤ C₀) : ∀ᶠ x : ℕ in atTop,
    (5:ℝ)^18 ≤ log (log (x:ℝ)) ∧ 1000*(21+C₀)*log (log (x:ℝ))^4 ≤ √(log (x:ℝ)) ∧
    1 ≤ log (x:ℝ) := by
  have hX : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun x : ℕ => log (x:ℝ)) atTop atTop := tendsto_log_atTop.comp hX
  have hU : Tendsto (fun x : ℕ => log (log (x:ℝ))) atTop atTop := tendsto_log_atTop.comp hL
  have hc : (0:ℝ) < 1/(1000*(21+C₀)) := by positivity
  have hb := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ) < 1/2)).bound hc
  have hb' : ∀ᶠ L : ℝ in atTop, 1000*(21+C₀)*log L^4 ≤ √L := by
    filter_upwards [hb, eventually_ge_atTop 1] with L h1 h2
    have hl : 0 ≤ log L := log_nonneg h2
    rw [norm_of_nonneg (rpow_nonneg hl _), norm_of_nonneg (rpow_nonneg (by linarith) _),
      show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast, ← sqrt_eq_rpow] at h1
    calc 1000*(21+C₀)*log L^4 = (1000*(21+C₀)) * log L^4 := rfl
      _ ≤ (1000*(21+C₀)) * (1/(1000*(21+C₀))*√L) := by gcongr
      _ = √L := by field_simp
  filter_upwards [hU.eventually_ge_atTop ((5:ℝ)^18), hL.eventually hb',
    hL.eventually_ge_atTop 1] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩

private lemma sum_geom_eq (m : ℕ) : (∑ j ∈ Icc 1 m, (1/5:ℝ)^(j-1)) = 5/4*(1-(1/5)^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, pow_succ]; ring

private lemma sum_geom (m : ℕ) : (∑ j ∈ Icc 1 m, (1/5:ℝ)^(j-1)) ≤ 5/4 := by
  rw [sum_geom_eq]; have : (0:ℝ) ≤ (1/5)^m := by positivity
  linarith

private lemma pow_cmp (m : ℕ) (hm : 17 ≤ m) : 40*(4:ℝ)^m ≤ 5^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ, pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 4) n]

private lemma small (C₀ L U X : ℝ) (m : ℕ) (hC : 1 ≤ C₀) (hU : 1 ≤ U) (hL : 1 ≤ L) (hX : 0 < X)
    (hLX : log X = L) (hmU : (m:ℝ) ≤ U) (h5 : (5:ℝ)^m ≤ U)
    (hs : 1000*(21+C₀)*U^4 ≤ √L) :
    X^(-1/10:ℝ) ≤ ((1/(2*5^m))^(2*√L*m+1)/(C₀*exp ((2*√L*m+1)*4)))^(10^(m+2)) := by
  set A := 2*√L*m+1 with hA
  set κ : ℝ := 1/(2*5^m) with hκ
  have hκ0 : 0 < κ := by positivity
  have hC0 : 0 < C₀ := by linarith
  have hB : κ^A/(C₀*exp (A*4)) = exp (A*log κ - log C₀ - A*4) := by
    rw [rpow_def_of_pos hκ0, exp_sub, exp_sub, exp_log hC0]; ring_nf
  rw [hB, ← Real.exp_nat_mul, rpow_def_of_pos hX, hLX, exp_le_exp]
  have hlogκ : -log κ ≤ 2*U+1 := by
    have : log κ = -(log 2 + m*log 5) := by
      rw [hκ, log_div (by norm_num) (by positivity), log_one, log_mul (by norm_num) (by positivity),
        log_pow]; ring
    rw [this]
    have := log5_le; have := Real.log_two_lt_d9
    nlinarith
  have hsL : 1 ≤ √L := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt hL
  have hA1 : A ≤ 3*√L*U := by rw [hA]; nlinarith
  have hA0 : 0 ≤ A := by positivity
  have hlogC : log C₀ ≤ C₀ := (log_le_sub_one_of_pos hC0).trans (by linarith)
  have hn : ((10^(m+2) : ℕ):ℝ) ≤ 100*U^2 := by
    push_cast
    have : (10:ℝ)^m ≤ ((5:ℝ)^m)^2 := by
      rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h52 : ((5:ℝ)^m)^2 ≤ U^2 := pow_le_pow_left₀ (by positivity) h5 2
    rw [pow_add]; nlinarith
  have hinner : A*(-log κ) + log C₀ + A*4 ≤ (21+C₀)*√L*U^2 := by
    have e1 : A*(-log κ) + A*4 ≤ (3*√L*U)*(2*U+5) := by
      have : A*(-log κ + 4) ≤ (3*√L*U)*(2*U+5) := mul_le_mul hA1 (by linarith)
        (by nlinarith [log_le_sub_one_of_pos hκ0, show κ ≤ 1 by rw [hκ]; rw [div_le_one (by positivity)]; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n := m)]])
        (by positivity)
      linarith
    have e2 : (3*√L*U)*(2*U+5) ≤ 21*√L*U^2 := by nlinarith
    have e3 : C₀ ≤ C₀*√L*U^2 := by
      have : 1 ≤ √L*U^2 := by nlinarith
      nlinarith
    nlinarith
  have hinner0 : 0 ≤ A*(-log κ) + log C₀ + A*4 := by
    have : 0 ≤ -log κ := by
      rw [neg_nonneg]; apply log_nonpos hκ0.le
      rw [hκ, div_le_one (by positivity)]; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n := m)]
    have := log_nonneg hC; positivity
  have hsq : √L*√L = L := mul_self_sqrt (by linarith)
  have key : ((10^(m+2) : ℕ):ℝ) * (A*(-log κ) + log C₀ + A*4) ≤ L/10 := by
    calc ((10^(m+2) : ℕ):ℝ) * (A*(-log κ) + log C₀ + A*4)
        ≤ (100*U^2) * ((21+C₀)*√L*U^2) := mul_le_mul hn hinner hinner0 (by positivity)
      _ = (1000*(21+C₀)*U^4) * √L / 10 := by ring
      _ ≤ √L * √L / 10 := by gcongr
      _ = L/10 := by rw [hsq]
  have : ((10^(m+2) : ℕ):ℝ) * (A*log κ - log C₀ - A*4) = -(((10^(m+2) : ℕ):ℝ) * (A*(-log κ) + log C₀ + A*4)) := by ring
  rw [this]; linarith

private lemma err_bound (a s C deg dd U : ℝ) (hU1 : 1 ≤ U) (hC3 : 3 ≤ C) (hs0 : 0 ≤ s)
    (hsa : s*C = a) (haU : 1/U ≤ a) (h1 : |dd - s*deg| ≤ 1/U^2) (h2 : |deg - C| ≤ 1/U^2) :
    |dd - a| ≤ (2/U)*a := by
  have hU0 : 0 < U := by linarith
  have hC0 : 0 < C := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) haU
  have hsplit : dd - a = (dd - s * deg) + s * (deg - C) := by rw [← hsa]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hs0]
  have haU' : 1 ≤ a*U := by rwa [div_le_iff₀ hU0] at haU
  have e1 : 1/U^2 ≤ a/U := by
    rw [div_le_div_iff₀ (by positivity) hU0]
    nlinarith [mul_le_mul_of_nonneg_right haU' hU0.le]
  have hsj : s = a / C := by rw [← hsa]; field_simp
  have e2 : s * |deg - C| ≤ a/U := by
    rw [hsj]
    calc a / C * |deg - C| ≤ a / C * (1/U^2) := by gcongr
      _ ≤ a / U := by
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) hU0]
        have hUC : U ≤ C*U^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hUC ha0]
  have : a/U + a/U = 2/U*a := by ring
  linarith

private lemma final_arith (N S δ' q U : ℝ) (hU0 : 0 < U) (hN : 0 ≤ N) (hS0 : 0 ≤ S)
    (hS : S ≤ N*((6/5)*q)) (hδ0 : 0 ≤ δ') (hδ : δ' ≤ 1) (hq : q ≤ 5/U) :
    (1+δ')*S ≤ 12*N/U := by
  have h2 : (1+δ')*S ≤ 2*(N*((6/5)*q)) := by nlinarith
  have h3 : 2*(N*((6/5)*q)) ≤ 12*N/U := by
    have := mul_le_mul_of_nonneg_left hq hN
    have h5 : N*(5/U) = 5*N/U := by ring
    have : 12*N/U = (12/5)*(5*N/U) := by ring
    nlinarith
  linarith

private lemma deg_arith (d q el μ : ℝ) (h1 : d - q*log 5 ≤ μ*(q*log 5)) (hq : 0 < q)
    (hel : 9/10 ≤ el) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1/10) : d ≤ 4*(q*el) := by
  have hl5 := log5_le
  have hl1 := one_le_log5
  have hql : 0 ≤ q*log 5 := by positivity
  have e1 : μ*(q*log 5) ≤ (1/10)*(q*log 5) := mul_le_mul_of_nonneg_right hμ hql
  have e2 : q*log 5 ≤ q*(33/20) := mul_le_mul_of_nonneg_left hl5 hq.le
  have e3 : q*(9/10) ≤ q*el := mul_le_mul_of_nonneg_left hel hq.le
  linarith

set_option maxHeartbeats 1600000 in
theorem d_main : (∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (D r A κ δ : ℝ) (m : ℕ), 1 ≤ D → 1 ≤ r → 2*r*m+1 ≤ A →
    0 < κ → κ ≤ 1/2 → 0 < δ → δ ≤ (κ^A/(C₀*exp (A*D)))^(10^(m+2)) →
    ∀ (I : ℕ → Finset ℕ) (V : Finset ℕ) (E : ℕ → Finset (Finset ℕ))
      (w : ℕ → Finset ℕ → ℝ) (Pr : ℕ → ℕ → ℝ),
    (∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, j ≠ k → Disjoint (I j) (I k)) →
    (∀ j ∈ Icc 1 m, (I j).Nonempty) →
    (∀ j ∈ Icc 1 m, ∀ p ∈ I j, (∑ e ∈ E p, w p e) = 1 ∧
      ∀ e ∈ E p, 0 ≤ w p e ∧ e ⊆ V ∧ (e.card:ℝ) ≤ r) →
    (∀ j ∈ Icc 1 m, ∀ p ∈ I j, ∀ v ∈ V,
      (∑ e ∈ (E p).filter (v ∈ ·), w p e) ≤ δ/√((I j).card)) →
    (∀ j ∈ Icc 1 m, ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      (∑ p ∈ I j, ∑ e ∈ (E p).filter (fun e => u ∈ e ∧ v ∈ e), w p e) ≤ δ) →
    (∀ v, Pr 0 v = 1) →
    (∀ j < m, ∀ v, Pr (j+1) v =
      Pr j v * exp (-(∑ p ∈ I (j+1), ∑ e ∈ (E p).filter (v ∈ ·), w p e) / Pr j v)) →
    (∀ j ∈ Icc 1 m, ∀ v ∈ V,
      (∑ p ∈ I j, ∑ e ∈ (E p).filter (v ∈ ·), w p e) ≤ D*Pr (j-1) v) →
    (∀ j ≤ m, ∀ v ∈ V, κ ≤ Pr j v) →
    ∃ f : ℕ → Finset ℕ, (∀ j ∈ Icc 1 m, ∀ p ∈ I j, f p = ∅ ∨ f p ∈ E p) ∧
      ((V \ ((Icc 1 m).biUnion I).biUnion f).card : ℝ) ≤
        (1+δ^((1:ℝ)/10^(m+1))) * ∑ v ∈ V, Pr m v) →
    (∀ K : ℝ, 3≤K → ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    ∀ (P V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ)
      (m : ℕ) (s : ℕ → ℝ),
      P.card ≤ x → 3≤C → C≤K →
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X)) →
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) →
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) →
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2) →
      (m:ℝ) ≤ U → (∀ j, 0 ≤ s j) → (∑ j ∈ Icc 1 m, s j) ≤ 1 →
      ∃ I : ℕ → Finset ℕ, (∀ j ∈ Icc 1 m, I j ⊆ P) ∧
        (∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, j ≠ k → Disjoint (I j) (I k)) ∧
        ∀ j ∈ Icc 1 m, ∀ q ∈ V,
          |(∑ p ∈ I j, ∑ e ∈ (E p).filter (q ∈ ·), w p e) -
            s j * ∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e| ≤ 1/U^2) →
    (∀ K : ℝ, 3≤K → ∃ D : ℝ, 0<D ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    ∀ (P V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ),
      P.card ≤ x → U^3 ≤ V.card → 3≤C → C≤K →
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X)) →
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) →
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) →
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2) →
      (∀ q ∈ V, ∀ r ∈ V, q<r →
        (∑ p ∈ P, ∑ e ∈ (E p).filter (fun e => q ∈ e ∧ r ∈ e), w p e) ≤ X^(-3/5:ℝ)) →
      ∃ f : ℕ → Finset ℕ, (∀ p ∈ P, f p = ∅ ∨ f p ∈ E p) ∧
        ((V\P.biUnion f).card:ℝ) ≤ D*V.card/U) := by
  classical
  rintro ⟨C₀, hC₀, cover⟩ part K hK
  refine ⟨12, by norm_num, ?_⟩
  filter_upwards [part K hK, ev C₀ hC₀, eventually_gt_atTop 1] with x hpart hev hx1
  dsimp only at hpart ⊢
  have hX1 : (1:ℝ) < x := by exact_mod_cast hx1
  have hX0 : (0:ℝ) < x := by linarith
  set L := log (x:ℝ) with hLdef
  set U := log L with hUdef
  obtain ⟨hU18, hsm, hL1⟩ := hev
  intro P V E w C hP hV hC3 hCK hE hw hmass hdeg hcod
  have hU1 : (1:ℝ) ≤ U := le_trans (by norm_num) hU18
  have hU0 : (0:ℝ) < U := by linarith
  have hl5 := one_le_log5
  have hl5' := log5_le
  set m : ℕ := ⌊log U / log 5⌋₊ with hm
  have hmle : (m:ℝ) ≤ log U / log 5 := Nat.floor_le (div_nonneg (log_nonneg hU1) (by linarith))
  have hmlt : log U / log 5 < m + 1 := Nat.lt_floor_add_one _
  have h5m : (5:ℝ)^m ≤ U := by
    have : (m:ℝ)*log 5 ≤ log U := by rwa [le_div_iff₀ (by linarith)] at hmle
    rw [← log_le_log_iff (by positivity) hU0, log_pow]; exact this
  have h5m1 : U < (5:ℝ)^(m+1) := by
    have : log U < ((m+1:ℕ):ℝ)*log 5 := by push_cast; rwa [div_lt_iff₀ (by linarith)] at hmlt
    rw [← log_lt_log_iff hU0 (by positivity), log_pow]; exact this
  have hmU : (m:ℝ) ≤ U := hmle.trans ((div_le_self (log_nonneg hU1) hl5).trans
    ((log_le_sub_one_of_pos hU0).trans (by linarith)))
  have hm17 : 17 ≤ m := by
    have : (17:ℝ) ≤ log U / log 5 := by
      rw [le_div_iff₀ (by linarith)]
      have : log ((5:ℝ)^18) ≤ log U := log_le_log (by positivity) hU18
      rw [log_pow] at this; push_cast at this; linarith
    exact Nat.le_floor (by exact_mod_cast this)
  have h4m : 40*(4:ℝ)^m ≤ U := (pow_cmp m hm17).trans h5m
  have hinv : (1/5:ℝ)^m ≤ 5/U := by
    rw [one_div_pow, div_le_div_iff₀ (by positivity) hU0]; rw [pow_succ] at h5m1; linarith
  have hinv2 : 1/U ≤ (1/5:ℝ)^m := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) h5m
  have hC0 : (0:ℝ) < C := by linarith
  -- shares
  set s : ℕ → ℝ := fun j => (1/5:ℝ)^(j-1)*log 5/C with hs
  have hs0 : ∀ j, 0 ≤ s j := fun j => by simp only [hs]; positivity
  have hssum : (∑ j ∈ Icc 1 m, s j) ≤ 1 := by
    simp only [hs]
    rw [← Finset.sum_div, ← Finset.sum_mul, div_le_one hC0]
    have := sum_geom m
    nlinarith
  obtain ⟨I, hIP, hdisj, hdev⟩ := hpart P V E w C m s hP hC3 hCK hE hw hmass hdeg hmU hs0 hssum
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ → ℕ → ℝ, ∀ j v,
      dd j v = ∑ p ∈ I j, ∑ e ∈ (E p).filter (v ∈ ·), w p e := ⟨_, fun _ _ => rfl⟩
  have herr : ∀ j ∈ Icc 1 m, ∀ v ∈ V,
      |dd j v - (1/5:ℝ)^(j-1)*log 5| ≤ (2/U)*((1/5:ℝ)^(j-1)*log 5) := by
    intro j hj v hv
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    have hsa : s j * C = (1/5:ℝ)^(j-1)*log 5 := by
      show (1/5:ℝ)^(j-1)*log 5/C*C = _
      field_simp
    have h1 := hdev j hj v hv
    rw [← hdd] at h1
    have hapow : (1/5:ℝ)^m ≤ (1/5)^(j-1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact err_bound _ _ _ _ _ _ hU1 hC3 (hs0 j) hsa (by nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/5) (j-1)]) h1 (hdeg v hv)
  obtain ⟨Pr, hPr0, hPrrec⟩ : ∃ Pr : ℕ → ℕ → ℝ, (∀ v, Pr 0 v = 1) ∧
      ∀ j v, Pr (j+1) v = Pr j v * exp (-dd (j+1) v / Pr j v) :=
    ⟨fun j v => Nat.rec (motive := fun _ => ℝ) 1 (fun j pj => pj * exp (-dd (j+1) v / pj)) j,
      fun _ => rfl, fun _ _ => rfl⟩
  have hμ : 2*4^m*(2/U) ≤ 1/10 := by
    rw [show 2*4^m*(2/U) = 4*4^m/U by ring, div_le_iff₀ hU0]; linarith
  have hbound : ∀ v ∈ V, ∀ j ≤ m, ∃ l : ℝ, |l| ≤ 1/10 ∧ Pr j v = (1/5)^j * exp l := by
    intro v hv j hj
    obtain ⟨l, hl, hPl⟩ := rec_bound (fun j => dd j v) (fun j => Pr j v) m (2/U) (by positivity)
      hμ (hPr0 v) (fun j _ => hPrrec j v)
      (fun j hj => by
        have := herr (j+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) v hv
        simpa using this) j hj
    refine ⟨l, ?_, hPl⟩
    have h4 : (4:ℝ)^j ≤ 4^m := pow_le_pow_right₀ (by norm_num) hj
    calc |l| ≤ 2*4^j*(2/U) := hl
      _ ≤ 2*4^m*(2/U) := by gcongr
      _ ≤ 1/10 := hμ
  have hexp_lo : ∀ l : ℝ, |l| ≤ 1/10 → 9/10 ≤ exp l := fun l hl => by
    have := add_one_le_exp l; have := (abs_le.mp hl).1; linarith
  have hexp_hi : ∀ l : ℝ, |l| ≤ 1/10 → exp l ≤ 6/5 := fun l hl => by
    have := Real.abs_exp_sub_one_le (show |l| ≤ 1 by linarith)
    have := (abs_le.mp this).2; linarith
  have hVne : V.Nonempty := by
    rw [← Finset.card_pos]; have : (0:ℝ) < U^3 := by positivity
    exact_mod_cast this.trans_le hV
  have hsL : 1 ≤ √L := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt hL1
  have hδ0 : (0:ℝ) < (x:ℝ)^(-1/10:ℝ) := rpow_pos_of_pos hX0 _
  have hδ1 : (x:ℝ)^(-1/10:ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hX1.le (by norm_num)
  have hmono : (x:ℝ)^(-3/5:ℝ) ≤ (x:ℝ)^(-1/10:ℝ) :=
    rpow_le_rpow_of_exponent_le hX1.le (by norm_num)
  have hinner0 : ∀ p ∈ P, ∀ (S : Finset (Finset ℕ)), S ⊆ E p → 0 ≤ ∑ e ∈ S, w p e :=
    fun p hp S hS => Finset.sum_nonneg (fun e he => (hw p hp).2 e (hS he))
  obtain ⟨f, hf, hcount⟩ := cover 4 (√L) (2*√L*m+1) (1/(2*5^m)) ((x:ℝ)^(-1/10:ℝ)) m
    (by norm_num) hsL le_rfl (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n := m)])
    hδ0 (small C₀ L U (x:ℝ) m hC₀ hU1 hL1 hX0 rfl hmU h5m hsm) I V E w Pr hdisj
    (by
      intro j hj
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨v, hv⟩ := hVne
      have := herr j hj v hv
      rw [hdd, hne, Finset.sum_empty, zero_sub, abs_neg] at this
      have ha : 0 < (1/5:ℝ)^(j-1)*log 5 := by positivity
      rw [abs_of_pos ha] at this
      have : 2/U < 1 := by rw [div_lt_one hU0]; linarith
      nlinarith)
    (fun j hj p hp => by
      have hp' := hIP j hj hp
      exact ⟨(hw p hp').1, fun e he => ⟨(hw p hp').2 e he, (hE p hp' e he).1, (hE p hp' e he).2⟩⟩)
    (by
      intro j hj p hp v hv
      have hp' := hIP j hj hp
      have hc0 : (0:ℝ) < ((I j).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
      have hcx : ((I j).card : ℝ) ≤ x := by
        exact_mod_cast (Finset.card_le_card (hIP j hj)).trans hP
      rw [le_div_iff₀ (sqrt_pos.mpr hc0)]
      have hsq : √((I j).card : ℝ) ≤ √(x:ℝ) := sqrt_le_sqrt hcx
      have hid : (x:ℝ)^(-3/5:ℝ) * √(x:ℝ) = (x:ℝ)^(-1/10:ℝ) := by
        rw [sqrt_eq_rpow, ← rpow_add hX0]; norm_num
      rw [← hid]
      exact mul_le_mul (hmass p hp' v hv) hsq (sqrt_nonneg _) (by positivity))
    (by
      intro j hj u hu v hv huv
      have hsub : ∀ a b : ℕ, (∑ p ∈ I j, ∑ e ∈ (E p).filter (fun e => a ∈ e ∧ b ∈ e), w p e) ≤
          ∑ p ∈ P, ∑ e ∈ (E p).filter (fun e => a ∈ e ∧ b ∈ e), w p e :=
        fun a b => Finset.sum_le_sum_of_subset_of_nonneg (hIP j hj)
          (fun p hp _ => hinner0 p hp _ (Finset.filter_subset _ _))
      rcases lt_or_gt_of_ne huv with h | h
      · exact (hsub u v).trans ((hcod u hu v hv h).trans hmono)
      · have hsw : (∑ p ∈ I j, ∑ e ∈ (E p).filter (fun e => u ∈ e ∧ v ∈ e), w p e) =
            ∑ p ∈ I j, ∑ e ∈ (E p).filter (fun e => v ∈ e ∧ u ∈ e), w p e :=
          Finset.sum_congr rfl (fun p _ => by
            rw [Finset.filter_congr (fun e _ => and_comm)])
        rw [hsw]; exact (hsub v u).trans ((hcod v hv u hu h).trans hmono))
    hPr0
    (fun j _ v => by rw [hPrrec, hdd])
    (by
      intro j hj v hv
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      rw [← hdd]
      have h1 := (abs_le.mp (herr j hj v hv)).2
      obtain ⟨l, hl, hPl⟩ := hbound v hv (j-1) (by omega)
      rw [hPl]
      have : 2/U ≤ 1/10 := by rw [div_le_iff₀ hU0]; linarith
      exact deg_arith _ _ _ _ h1 (by positivity) (hexp_lo l hl) (by positivity) this)
    (by
      intro j hj v hv
      obtain ⟨l, hl, hPl⟩ := hbound v hv j hj
      rw [hPl]
      have := hexp_lo l hl
      have hpj : (1/5:ℝ)^m ≤ (1/5)^j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      have : 1/(2*(5:ℝ)^m) = (1/2)*(1/5)^m := by rw [one_div_pow]; field_simp
      rw [this]
      have : (0:ℝ) ≤ (1/5)^m := by positivity
      nlinarith)
  refine ⟨fun p => if p ∈ (Icc 1 m).biUnion I then f p else ∅, ?_, ?_⟩
  · intro p hp
    dsimp only
    split_ifs with h
    · obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp h
      exact hf j hj p hpj
    · left; rfl
  · have hsub : V \ P.biUnion (fun p => if p ∈ (Icc 1 m).biUnion I then f p else ∅) ⊆
        V \ ((Icc 1 m).biUnion I).biUnion f := by
      intro q hq
      rw [Finset.mem_sdiff] at hq ⊢
      refine ⟨hq.1, fun hq2 => hq.2 ?_⟩
      obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq2
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨p, hIP j hj hpj, by rw [if_pos hp]; exact hqp⟩
    have hc1 : ((V \ P.biUnion (fun p => if p ∈ (Icc 1 m).biUnion I then f p else ∅)).card : ℝ) ≤
        ((V \ ((Icc 1 m).biUnion I).biUnion f).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hPrm : ∀ v ∈ V, 0 ≤ Pr m v ∧ Pr m v ≤ (6/5)*(1/5:ℝ)^m := by
      intro v hv
      obtain ⟨l, hl, hPl⟩ := hbound v hv m le_rfl
      rw [hPl]
      have := hexp_hi l hl
      have : (0:ℝ) < (1/5)^m := by positivity
      constructor
      · positivity
      · nlinarith
    have hsum0 : 0 ≤ ∑ v ∈ V, Pr m v := Finset.sum_nonneg (fun v hv => (hPrm v hv).1)
    have hsum1 : (∑ v ∈ V, Pr m v) ≤ V.card * ((6/5)*(1/5:ℝ)^m) := by
      have := Finset.sum_le_sum (fun v hv => (hPrm v hv).2)
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have hδ' : ((x:ℝ)^(-1/10:ℝ))^((1:ℝ)/10^(m+1)) ≤ 1 :=
      rpow_le_one hδ0.le hδ1 (by positivity)
    have hVc : (0:ℝ) ≤ V.card := by positivity
    exact hc1.trans (hcount.trans (final_arith _ _ _ _ _ hU0 hVc hsum0 hsum1 (by positivity) hδ' hinv))


end D

theorem main : H1 → H2 → H3 → H4 → type_of% @Green46.green_46.variants.lower := by
  intro h1 h2 h3 h4
  exact A.r1_main (B.b_main (C.c_main h1 C.c_h2 C.c_h3) (D.d_main h2 h3)) h4

end OMA.R_Green46_green_46_variants_lower_R2
