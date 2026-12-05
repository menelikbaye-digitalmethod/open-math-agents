import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R3
import Mathlib

/-!
The interval argument starts from the consecutive-gap observation in SulkBash's
PR #101206. Pair sums are preserved and reflected on any translated interval
whose width is less than half the modulus. This gives an equivalence for all
progression lengths at least two and a family of counterexamples at equality.
The subadditivity argument is from Dolcruz's merged reduction #69887.
-/

namespace OMA.IntervalProgressions

noncomputable def residues (p : ℕ) (S : Finset ℕ) : Finset (ZMod p) :=
  S.image (fun x : ℕ => (x : ZMod p))

def NatAP (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def CyclicAP (p k : ℕ) (E : Finset (ZMod p)) : Prop :=
  ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Reduction modulo p reflects equality of two-term sums on a translated interval
whose width is less than half the modulus. Its left endpoint may exceed p. -/
theorem pair_sum_iff {L w p a b c d : ℕ} (hp : 2 * w < p)
    (ha : a ∈ Finset.Icc L (L + w)) (hb : b ∈ Finset.Icc L (L + w))
    (hc : c ∈ Finset.Icc L (L + w)) (hd : d ∈ Finset.Icc L (L + w)) :
    ((a : ZMod p) + b = c + d) ↔ a + b = c + d := by
  constructor
  · intro h
    have hz : ((((a : ℤ) + b - ((c : ℤ) + d) : ℤ) : ZMod p)) = 0 := by
      push_cast
      exact sub_eq_zero.mpr h
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
    obtain ⟨a₀, a₁⟩ := Finset.mem_Icc.mp ha
    obtain ⟨b₀, b₁⟩ := Finset.mem_Icc.mp hb
    obtain ⟨c₀, c₁⟩ := Finset.mem_Icc.mp hc
    obtain ⟨d₀, d₁⟩ := Finset.mem_Icc.mp hd
    have habs : |(a : ℤ) + b - ((c : ℤ) + d)| < (p : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have hz' := Int.eq_zero_of_abs_lt_dvd hdiv habs
    omega
  · intro h
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) h

theorem card_residues {L w p : ℕ} (hp : 2 * w < p) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc L (L + w)) : (residues p S).card = S.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  change (x : ZMod p) = y at hxy
  have h := (pair_sum_iff hp (hS hx) (hS hx) (hS hx) (hS hy)).mp (by rw [hxy])
  omega

/-- On an interval of width w with 2w < p, reduction both preserves and reflects
the existence of a nonconstant progression, for every length at least two. -/
theorem cyclic_iff_nat {L w p k : ℕ} (hp : 2 * w < p) (hk : 2 ≤ k) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc L (L + w)) : CyclicAP p k (residues p S) ↔ NatAP k S := by
  classical
  have : NeZero p := ⟨by omega⟩
  constructor
  · rintro ⟨a, d, hd, hm⟩
    have liftTerm (i : ℕ) (hi : i < k) : ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d :=
      Finset.mem_image.mp (hm i hi)
    choose! x hx hval using liftTerm
    have gap (i : ℕ) (hi : i + 1 < k) : x (i + 1) + x 0 = x i + x 1 := by
      apply (pair_sum_iff hp (hS (hx _ hi)) (hS (hx 0 (by omega)))
          (hS (hx i (by omega))) (hS (hx 1 (by omega)))).mp
      rw [hval _ hi, hval 0 (by omega), hval i (by omega), hval 1 (by omega)]
      push_cast
      ring
    have hne : x 1 ≠ x 0 := by
      intro eq
      have hh := hval 1 (by omega)
      rw [eq, hval 0 (by omega)] at hh
      exact hd (by simpa using hh.symm)
    rcases lt_or_gt_of_ne hne with down | up
    · let u := x 0 - x 1
      have hu : 0 < u := Nat.sub_pos_of_lt down
      have back (i : ℕ) (hi : i < k) : x i + i * u = x 0 := by
        induction i with
        | zero => simp
        | succ i ih =>
          have g := gap i hi
          have h := ih (by omega)
          rw [Nat.succ_mul]
          dsimp only [u] at *
          omega
      refine ⟨x (k - 1), u, hu, ?_⟩
      intro i hi
      have h₁ := back (k - 1) (by omega)
      have h₂ := back (k - 1 - i) (by omega)
      have split : (k - 1 - i) * u + i * u = (k - 1) * u := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have eq : x (k - 1) + i * u = x (k - 1 - i) := by omega
      rw [eq]
      exact hx (k - 1 - i) (by omega)
    · let u := x 1 - x 0
      have hu : 0 < u := Nat.sub_pos_of_lt up
      have forward (i : ℕ) (hi : i < k) : x 0 + i * u = x i := by
        induction i with
        | zero => simp
        | succ i ih =>
          have g := gap i hi
          have h := ih (by omega)
          rw [Nat.succ_mul]
          dsimp only [u] at *
          omega
      refine ⟨x 0, u, hu, ?_⟩
      intro i hi
      rw [forward i hi]
      exact hx i hi
  · rintro ⟨a, d, hd, hm⟩
    have h₀ : a ∈ Finset.Icc L (L + w) := hS (by simpa using hm 0 (by omega))
    have h₁ : a + d ∈ Finset.Icc L (L + w) := hS (by simpa using hm 1 (by omega))
    have lo := (Finset.mem_Icc.mp h₀).1
    have hi := (Finset.mem_Icc.mp h₁).2
    have hdp : d < p := by omega
    have hn : (d : ZMod p) ≠ 0 := by
      intro h
      have hv := ZMod.val_cast_of_lt hdp
      rw [h, ZMod.val_zero] at hv
      omega
    refine ⟨(a : ZMod p), (d : ZMod p), hn, ?_⟩
    intro i h
    exact Finset.mem_image.mpr ⟨a + i * d, hm i h, by simp⟩

/-- At p = 2w the two endpoints already give the cyclic progression 0, w, 0. -/
theorem boundary_example (w : ℕ) (hw : 0 < w) :
    ¬ NatAP 3 {0, w} ∧ CyclicAP (2 * w) 3 (residues (2 * w) {0, w}) := by
  constructor
  · rintro ⟨a, d, hd, hm⟩
    have h₀ := hm 0 (by decide)
    have h₁ := hm 1 (by decide)
    have h₂ := hm 2 (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.zero_mul, Nat.one_mul,
      Nat.add_zero] at h₀ h₁ h₂
    omega
  · have : NeZero (2 * w) := ⟨by omega⟩
    have hn : (w : ZMod (2 * w)) ≠ 0 := by
      intro h
      have hv := ZMod.val_cast_of_lt (show w < 2 * w by omega)
      rw [h, ZMod.val_zero] at hv
      omega
    have twice : (2 : ZMod (2 * w)) * w = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2 * w)
    have h₀ : (0 : ZMod (2 * w)) ∈ residues (2 * w) {0, w} := by simp [residues]
    have h₁ : (w : ZMod (2 * w)) ∈ residues (2 * w) {0, w} := by simp [residues]
    refine ⟨0, (w : ZMod (2 * w)), hn, ?_⟩
    intro i hi
    interval_cases i <;> simp_all

open Erdos142 Filter Real Finset

private lemma apFree_subset {s t : Set ℕ} {l : ℕ∞} (h : t ⊆ s) (hs : s.IsAPOfLengthFree l) :
    t.IsAPOfLengthFree l :=
  fun u hu hap => hs u (hu.trans h) hap

private lemma apFree_translate {s : Set ℕ} {l : ℕ∞} (M : ℕ) (hs : s.IsAPOfLengthFree l) :
    {x | x + M ∈ s}.IsAPOfLengthFree l := by
  intro u hu hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply hs ((fun x => x + M) '' u)
  · rintro _ ⟨x, hx, rfl⟩
    exact hu hx
  · refine ⟨a + M, d, ?_, ?_⟩
    · rw [← hcard]
      exact (add_left_injective M).injOn.encard_image
    · rw [heq]
      ext y
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩

private lemma r_bddAbove (k N : ℕ) :
    BddAbove {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
      S.card = x} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, _, rfl⟩
  have h := Finset.card_le_card hS
  rw [Nat.card_Icc] at h
  omega

theorem r_subadd (k M N : ℕ) : r k (M + N) ≤ r k M + r k N := by
  classical
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨S, hS, hfree, rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ M)
  have h1 : (S.filter (fun x => x ≤ M)).card ≤
      sSup {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 M), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
        S.card = x} := by
    apply le_csSup (r_bddAbove k M)
    refine ⟨S.filter (fun x => x ≤ M), ?_, ?_, rfl⟩
    · intro x hx
      obtain ⟨hxS, hxle⟩ := Finset.mem_filter.mp hx
      have h1x := (Finset.mem_Icc.mp (hS hxS)).1
      exact Finset.mem_Icc.mpr ⟨h1x, hxle⟩
    · exact apFree_subset (Finset.coe_subset.mpr (Finset.filter_subset _ S)) hfree
  let S2 : Finset ℕ := (S.filter (fun x => ¬ x ≤ M)).image (fun x => x - M)
  have hS2_card : S2.card = (S.filter (fun x => ¬ x ≤ M)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    have hxM : M < x := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
    have hyM : M < y := Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2
    omega
  have h2 : S2.card ≤
      sSup {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
        S.card = x} := by
    apply le_csSup (r_bddAbove k N)
    refine ⟨S2, ?_, ?_, rfl⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
      have hxle := (Finset.mem_Icc.mp (hS hxS)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · refine apFree_subset ?_ (apFree_translate M hfree)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
      have hadd : x - M + M = x := by omega
      simpa [hadd] using Finset.mem_coe.mpr hxS
  omega


/-- Every modulus satisfying the sharp width bound admits a progression-free set
of the extremal size for the integer interval, for every length k ≥ 2. -/
theorem extremal_modulus (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * (N - 1) < p) :
    ∃ E : Finset (ZMod p), E.card = Erdos142.r k N ∧ ¬ CyclicAP p k E := by
  obtain ⟨S, hS, hfree, hcard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.extremizer (k := k) (by omega) N
  have noNat : ¬ NatAP k S :=
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.no_positive_step (by omega) hfree
  have bounds : S ⊆ Finset.Icc 1 (1 + (N - 1)) := by
    intro x hx
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_Icc.mpr ⟨lo, by omega⟩
  exact ⟨residues p S, (card_residues hp S bounds).trans hcard,
    fun h => noNat ((cyclic_iff_nat hp hk S bounds).mp h)⟩

end OMA.IntervalProgressions

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R3.H1 := by
  constructor
  · exact OMA.IntervalProgressions.r_subadd 5
  · intro N hN
    obtain ⟨p, hprime, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (3 * N) (by omega)
    exact ⟨p, hprime, hlo, by omega,
      OMA.IntervalProgressions.extremal_modulus 5 N p (by decide) (by omega)⟩
