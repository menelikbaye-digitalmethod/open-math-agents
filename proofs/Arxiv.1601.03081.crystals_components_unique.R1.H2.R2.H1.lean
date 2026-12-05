import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2
import Mathlib

/-!
For the unique crystal components conjecture in Abrate, Barbero, Cerruti and Murru,
arXiv:1601.03081. The squarefree part of the shifted product determines the sorted
components. For any fixed n we bound their multiplicity and recover the parameter
from a divisor of n+1. We also classify crystals with three prime factors in their
half-successor and certify two specific decompositions beyond 10^32.
-/
-- Credit: @Cameron-Lyons

/- Integral parameter bounds for sorted crystal components. -/

namespace CrystalClasses

open Arxiv.«1601.03081»

-- uses note #1071933
/-- Guria's partner-divisor identity, obtained by subtracting a multiple of b+1. -/
private lemma partner_dvd {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    b+1 ∣ (a-1)^2 := by
  obtain ⟨_,ha,_,_,q,hq⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have he : ((a:ℤ)+b)^2 = ((a+1)*(b+1))*q := by exact_mod_cast hq
  apply Int.natCast_dvd_natCast.mp
  push_cast [Nat.cast_sub (show 1 ≤ a by omega)]
  refine ⟨((a:ℤ)+1)*q - 2*(a+b) + b+1, ?_⟩
  linear_combination he

theorem parameter_bounds {n a b : ℕ} (h : IsCrystalWithComponents n a b) (hab : a ≤ b) :
    let w := (a+b)^2 / ((a+1)*(b+1))
    0 < w ∧ w ≤ a ∧ w^2 ≤ n := by
  let w := (a+b)^2 / ((a+1)*(b+1))
  change 0 < w ∧ w ≤ a ∧ w^2 ≤ n
  obtain ⟨_,ha,_,hn,hd⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have hq : w * ((a+1)*(b+1)) = (a+b)^2 := Nat.div_mul_cancel hd
  have hpos : 0 < w := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hsum : 0 < (a+b)^2 := by positivity
    rw [hz, zero_mul] at hq
    exact hsum.ne' hq.symm
  have hb₁ := Nat.le_of_dvd (pow_pos (by omega : 0 < a-1) 2) (partner_dvd h)
  have hb₂ := Nat.pow_le_pow_left (show a-1 ≤ a by omega) 2
  have hb : b ≤ a^2 := by omega
  have hstrict : (a+b)^2 < (a+1) * ((a+1)*(b+1)) := by
    nlinarith [Nat.mul_le_mul_left b hb]
  have hwa : w ≤ a := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 hstrict)
  exact ⟨hpos, hwa, by rw [pow_two, hn]; exact Nat.mul_le_mul hwa (hwa.trans hab)⟩

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

/-- Integrality excludes the endpoint just below the smaller component. -/
theorem parameter_gap {n a b : ℕ} (h : IsCrystalWithComponents n a b) (hab : a ≤ b) :
    let w := (a+b)^2 / ((a+1)*(b+1))
    w+2 ≤ a ∧ (w+2)^2 ≤ n := by
  let w := (a+b)^2 / ((a+1)*(b+1))
  change w+2 ≤ a ∧ (w+2)^2 ≤ n
  obtain ⟨_,ha,hb,hn,hd⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have hq : w * ((a+1)*(b+1)) = (a+b)^2 := Nat.div_mul_cancel hd
  have hpartner := Nat.le_of_dvd (pow_pos (by omega : 0 < a-1) 2) (partner_dvd h)
  have hdiff : b + 2*a ≤ a^2 := by
    zify [show 1 ≤ a by omega] at hpartner ⊢
    nlinarith
  have hstrict : (a+b)^2 < a * ((a+1)*(b+1)) := by
    nlinarith [Nat.mul_le_mul_right b hdiff]
  have hwa : w < a := (Nat.div_lt_iff_lt_mul (by positivity)).2 hstrict
  have hgap : w+2 ≤ a := by
    by_contra! hh
    have eq : w+1 = a := by omega
    have hcz : (w : ℤ) + 1 = a := by exact_mod_cast eq
    have he : (w:ℤ)*((a+1)*(b+1)) = ((a:ℤ)+b)^2 := by exact_mod_cast hq
    rw [show (w:ℤ)=(a:ℤ)-1 by omega] at he
    have db : (b : ℤ) ∣ (1 : ℤ) :=
      ⟨(a:ℤ)^2-2*a-b-1, by linear_combination -he⟩
    have nd : b ∣ 1 := by exact_mod_cast db
    have := Nat.eq_one_of_dvd_one nd
    omega
  exact ⟨hgap, by rw [pow_two, hn]; exact Nat.mul_le_mul hgap (hgap.trans hab)⟩

end CrystalClasses

namespace CrystalClasses

theorem squarefree_factor_of_square {d u x m : ℕ} (hd : Squarefree d)
    (hu : 0 < u) (hs : x ^ 2 = (d * u ^ 2) * m) : ∃ R : ℕ, m = d * R ^ 2 := by
  have hu2 : u ^ 2 ∣ x ^ 2 := ⟨d*m, by rw [hs]; ring⟩
  obtain ⟨y, rfl⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hu2
  have hy : y ^ 2 = d * m := Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) (by
    calc
      u ^ 2 * y ^ 2 = (u * y) ^ 2 := (mul_pow _ _ _).symm
      _ = (d * u ^ 2) * m := hs
      _ = u ^ 2 * (d * m) := by ring)
  obtain ⟨R, rfl⟩ := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (show d ∣ y ^ 2 from ⟨m,hy⟩)
  refine ⟨R, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.ne_zero) ?_⟩
  calc
    d*m = (d*R)^2 := hy.symm
    _ = d*(d*R^2) := by ring

end CrystalClasses

namespace CrystalClasses

/-- The interval from 4(n+1) through 4(n+1)+sqrt(n) contains at most
one square times a fixed positive d. Zero is a permissible offset. -/
theorem square_spacing {n d w v r s : ℕ} (hd : 0 < d)
    (hw : w ^ 2 ≤ n) (hv : v ^ 2 ≤ n)
    (hr : w + 4*(n+1) = d*r^2) (hs : v + 4*(n+1) = d*s^2) : w = v := by
  have go {w v r s : ℕ} (hw : w^2 ≤ n) (hr : w+4*(n+1) = d*r^2)
      (hs : v+4*(n+1) = d*s^2) (h : v < w) : False := by
    have hsr : s < r := by
      by_contra! hh
      have hpow := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hh 2)
      omega
    have hlarge : w < d*s := by
      by_contra! hh
      have sq := Nat.pow_le_pow_left hh 2
      have aux : d*s^2 ≤ (d*s)^2 := calc
        _ ≤ d*(d*s^2) := Nat.le_mul_of_pos_left _ hd
        _ = _ := by ring
      omega
    have gap := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show s+1 ≤ r by omega) 2)
    have he : d*(s+1)^2 = d*s^2 + 2*(d*s) + d := by ring
    omega
  rcases lt_trichotomy w v with h | h | h
  · exact (go hv hs hr h).elim
  · exact h
  · exact (go hw hr hs h).elim

theorem base_class_excluded {n d w r : ℕ} (hd : 0 < d) (hw : 0 < w)
    (hb : w^2 ≤ n) (hr : w+4*(n+1)=d*r^2) : ¬ ∃ t : ℕ, n+1=d*t^2 := by
  rintro ⟨t,ht⟩
  have hz : 0+4*(n+1)=d*(2*t)^2 := by rw [ht]; ring
  exact hw.ne' (square_spacing hd hb (by simp) hr hz)
end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

theorem parameter_decomposition {w : ℕ} (hw : 0 < w) :
    ∃ d u : ℕ, Squarefree d ∧ 0 < u ∧ w = d*u^2 := by
  obtain ⟨d, u, _, hu, he, hd⟩ := Nat.sq_mul_squarefree_of_pos hw
  exact ⟨d, u, hd, hu, by rw [← he, mul_comm]⟩

theorem parameter_class_data {n a b w d u : ℕ} (h : IsCrystalWithComponents n a b)
    (hab : a ≤ b) (hw : w = (a+b)^2 / ((a+1)*(b+1))) (hd : Squarefree d)
    (hwdu : w = d*u^2) : (∃ r : ℕ, w+4*(n+1) = d*r^2) ∧ d ∣ 4*(n+1) := by
  obtain ⟨hwp, hwa, _⟩ := parameter_bounds h hab
  rw [← hw] at hwp hwa
  have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp [hwdu] at hwp)
  obtain ⟨_,_,_,hn,hdiv⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have hq : w * ((a+1)*(b+1)) = (a+b)^2 := hw.symm ▸ Nat.div_mul_cancel hdiv
  have hs : w ≤ 2*(a+b) := by omega
  have he : (2*(a+b)-w)^2 = w * (w+4*(n+1)) := by
    zify [hs] at hq hn ⊢
    rw [hn]
    linear_combination -4*hq
  have hm := squarefree_factor_of_square hd hu (he.trans (by rw [← hwdu]))
  obtain ⟨r, hr⟩ := hm
  exact ⟨⟨r, hr⟩, (Nat.dvd_add_right (show d ∣ w from ⟨u^2, hwdu⟩)).mp ⟨r^2, hr⟩⟩

/-- For an odd crystal product the squarefree class divides the unscaled successor. -/
theorem parameter_class_dvd {n a b w d u : ℕ} (h : IsCrystalWithComponents n a b)
    (hab : a ≤ b) (hw : w = (a+b)^2 / ((a+1)*(b+1))) (hd : Squarefree d)
    (hwdu : w = d*u^2) : d ∣ n+1 := by
  have hh := (parameter_class_data h hab hw hd hwdu).2
  obtain ⟨k, hk⟩ := h.1
  have eq : n+1 = 2*(k+1) := by omega
  apply (hd.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
  exact hh.trans ⟨(k+1)^2, by rw [eq]; ring⟩

end CrystalClasses

namespace CrystalClasses
open Arxiv.«1601.03081»

/-- For fixed n the squarefree part of the crystal parameter determines even
the sorted components themselves. -/
theorem same_class_components {n a b c e d u v : ℕ}
    (h : IsCrystalWithComponents n a b) (h' : IsCrystalWithComponents n c e)
    (hab : a ≤ b) (hce : c ≤ e) (hd : Squarefree d)
    (hu : (a+b)^2 / ((a+1)*(b+1)) = d*u^2)
    (hv : (c+e)^2 / ((c+1)*(e+1)) = d*v^2) : a=c ∧ b=e := by
  let w := (a+b)^2 / ((a+1)*(b+1))
  let z := (c+e)^2 / ((c+1)*(e+1))
  obtain ⟨r, hr⟩ := (parameter_class_data h hab rfl hd hu).1
  obtain ⟨s, hs⟩ := (parameter_class_data h' hce rfl hd hv).1
  have same : w = z := square_spacing (Nat.pos_of_ne_zero hd.ne_zero)
    (parameter_bounds h hab).2.2 (parameter_bounds h' hce).2.2 hr hs
  obtain ⟨_, _, _, hn, hdiv⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  obtain ⟨_, _, _, hn', hdiv'⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h'
  have hw : (a+b)^2 = w*((a+1)*(b+1)) := (Nat.div_mul_cancel hdiv).symm
  have hz : (c+e)^2 = z*((c+1)*(e+1)) := (Nat.div_mul_cancel hdiv').symm
  have pairs := OMA.R_Arxiv_1601_03081_crystals_components_unique_R1.crystal_same_parameter
    hn hn' hw (same.symm ▸ hz)
  have ac : a=c ∨ a=e := by
    have hmem : a ∈ ({c,e} : Finset ℕ) := pairs ▸ Finset.mem_insert_self _ _
    simpa using hmem
  have ca : c=a ∨ c=b := by
    have hmem : c ∈ ({a,b} : Finset ℕ) := pairs.symm ▸ Finset.mem_insert_self _ _
    simpa using hmem
  have eq : a=c := by omega
  subst c
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0<a) (hn.symm.trans hn')⟩

/-- The square of a single integer detects equality of two component pairs
without separately finding their parameters or squarefree parts. -/
theorem recover_shifted {n a b c e t : ℕ}
    (h : IsCrystalWithComponents n a b) (h' : IsCrystalWithComponents n c e)
    (hab : a ≤ b) (hce : c ≤ e)
    (ht : ((a+1)*(b+1))*((c+1)*(e+1)) = t^2) : a=c ∧ b=e := by
  obtain ⟨d,u,hd,hu,hD⟩ := parameter_decomposition
    (show 0 < (a+1)*(b+1) by positivity)
  obtain ⟨v,hE⟩ := squarefree_factor_of_square hd hu (ht.symm.trans (by rw [hD]))
  have hv : 0 < v := by by_contra! h0; simp [show v=0 by omega] at hE
  have lift {x y m : ℕ} (q : IsCrystalWithComponents n x y)
      (hm : 0 < m) (he : (x+1)*(y+1)=d*m^2) :
      ∃ j, (x+y)^2 / ((x+1)*(y+1))=d*j^2 := by
    have dv := ((isCrystalWithComponents_iff_sum_sq_dvd ..).mp q).2.2.2.2
    apply squarefree_factor_of_square hd hm (x := x+y)
    rw [← he, Nat.mul_div_cancel' dv]
  obtain ⟨j,hj⟩ := lift h hu hD
  obtain ⟨l,hl⟩ := lift h' hv hE
  exact same_class_components h h' hab hce hd hj hl

end CrystalClasses

namespace CrystalClasses

/-- The positive root of a square class is the first integer strictly above
the square root of the scaled lower endpoint, independently of the crystal pair. -/
theorem class_root {n d w r : ℕ} (hd : 0 < d) (hdiv : d ∣ n + 1)
    (hw : 0 < w) (hb : w ^ 2 ≤ n) (hr : w + 4*(n+1) = d*r^2) :
    r = Nat.sqrt (4*((n+1)/d)) + 1 := by
  obtain ⟨q, hq⟩ := hdiv
  rw [hq, Nat.mul_div_cancel_left _ hd]
  have hwr : w < d*r := by
    by_contra! hn
    have h₁ := Nat.pow_le_pow_left hn 2
    have h₂ : d*r^2 ≤ (d*r)^2 := calc
      _ ≤ d*(d*r^2) := Nat.le_mul_of_pos_left _ hd
      _ = _ := by ring
    omega
  cases r with
  | zero => simp at hwr
  | succ s =>
    have he : d*(s+1)^2 = d*(4*q)+w := by rw [← hr, hq]; ring
    have hs : d*s^2 + d*(s+1) ≤ d*(s+1)^2 := by
      simpa only [Nat.mul_add, Nat.add_mul] using
        Nat.mul_le_mul_left d (show s^2 + (s+1) ≤ (s+1)^2 by nlinarith)
    have lower : s^2 ≤ 4*q := Nat.le_of_mul_le_mul_left (by omega : d*s^2 ≤ d*(4*q)) hd
    have upper : 4*q < (s+1)^2 := Nat.lt_of_mul_lt_mul_left
      (by omega : d*(4*q) < d*(s+1)^2)
    have lo := Nat.le_sqrt'.mpr lower
    have hi := Nat.sqrt_lt'.mpr upper
    omega

/-- Compute the only admissible parameter from the label d and the product n. -/
theorem predicted_parameter {n d w r : ℕ} (hd : 0 < d) (hdiv : d ∣ n + 1)
    (hw : 0 < w) (hb : w ^ 2 ≤ n) (hr : w + 4*(n+1) = d*r^2) :
    w = d * (Nat.sqrt (4*((n+1)/d))+1)^2 - 4*(n+1) := by
  rw [← class_root hd hdiv hw hb hr, ← hr, Nat.add_sub_cancel]

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

/-- Distinct squarefree divisor labels, with one squarefree divisor excluded. -/
theorem card_le_of_squarefree_tags {α : Type*} (S : Finset α) {N base : ℕ}
    (hN : N ≠ 0) (hb : Squarefree base) (hbN : base ∣ N) (tag : α → ℕ)
    (htags : ∀ a ∈ S, Squarefree (tag a) ∧ tag a ∣ N ∧ tag a ≠ base)
    (hinj : Set.InjOn tag S) : S.card ≤ 2 ^ N.primeFactors.card - 1 := by
  classical
  have recover {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
      (he : a.primeFactors = b.primeFactors) : a = b := by
    rw [← Nat.prod_primeFactors_of_squarefree ha, ← Nat.prod_primeFactors_of_squarefree hb, he]
  have hbase : base.primeFactors ∈ N.primeFactors.powerset :=
    Finset.mem_powerset.mpr (Nat.primeFactors_mono hbN hN)
  rw [← Finset.card_powerset, ← Finset.card_erase_of_mem hbase]
  apply Finset.card_le_card_of_injOn (fun a => (tag a).primeFactors)
  · intro a ha
    obtain ⟨hs, hd, hn⟩ := htags a ha
    exact Finset.mem_erase.mpr ⟨fun he => hn (recover hs hb he),
      Finset.mem_powerset.mpr (Nat.primeFactors_mono hd hN)⟩
  · intro a ha b hc he
    exact hinj ha hc (recover (htags a ha).1 (htags b hc).1 he)

/-- Each ordered crystal factorization a≤b has the unique parameter a with b=n/a. -/
noncomputable def componentStarts (n : ℕ) : Finset ℕ := by
  classical
  exact n.divisors.filter (fun a => a ≤ n/a ∧ IsCrystalWithComponents n a (n/a))

/-- Count sorted crystals by an injective relation with squarefree divisors of n+1,
excluding one prescribed squarefree divisor. The relation may have several witnesses. -/
theorem crystal_multiplicity_of_classes {n base : ℕ} (hb : Squarefree base)
    (hbN : base ∣ n+1) (P : ℕ → ℕ → Prop)
    (hex : ∀ a, IsCrystalWithComponents n a (n/a) → a ≤ n/a →
      ∃ d, Squarefree d ∧ d ∣ n+1 ∧ d ≠ base ∧ P a d)
    (hsep : ∀ a c d, IsCrystalWithComponents n a (n/a) → a ≤ n/a →
      IsCrystalWithComponents n c (n/c) → c ≤ n/c → P a d → P c d → a = c) :
    (componentStarts n).card ≤ 2 ^ (n+1).primeFactors.card - 1 := by
  classical
  have ex (a : ℕ) (ha : a ∈ componentStarts n) :
      ∃ d, Squarefree d ∧ d ∣ n+1 ∧ d ≠ base ∧ P a d := by
    obtain ⟨_,hab,hc⟩ := Finset.mem_filter.mp ha
    exact hex a hc hab
  let tag (a : ℕ) : ℕ := if ha : a ∈ componentStarts n then (ex a ha).choose else 0
  have spec (a : ℕ) (ha : a ∈ componentStarts n) :
      Squarefree (tag a) ∧ tag a ∣ n+1 ∧ tag a ≠ base ∧ P a (tag a) := by
    simpa only [tag, dif_pos ha] using (ex a ha).choose_spec
  apply card_le_of_squarefree_tags _ (Nat.succ_ne_zero _) hb hbN tag
  · intro a ha
    exact ⟨(spec a ha).1, (spec a ha).2.1, (spec a ha).2.2.1⟩
  · intro a ha c hc he
    obtain ⟨_,hab,hca⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,hcd,hcc⟩ := Finset.mem_filter.mp hc
    exact hsep a c (tag c) hca hab hcc hcd (he ▸ (spec a ha).2.2.2) (spec c hc).2.2.2

end CrystalClasses

namespace CrystalClasses
open Arxiv.«1601.03081»

/-- Global bound on unordered crystal decompositions at a fixed product. -/
theorem crystal_multiplicity (n : ℕ) :
    (componentStarts n).card ≤ 2^(n+1).primeFactors.card-1 := by
  obtain ⟨base,t,hbase,_,heq⟩ := parameter_decomposition (Nat.succ_pos n)
  have hdv : base ∣ n+1 := ⟨t^2,heq⟩
  apply crystal_multiplicity_of_classes hbase hdv
    (fun a d => Squarefree d ∧ ∃ u, (a+n/a)^2 / ((a+1)*(n/a+1)) = d*u^2)
  · intro a h hab
    obtain ⟨hw,_,hb⟩ := parameter_bounds h hab
    obtain ⟨d,u,hd,_,hu⟩ := parameter_decomposition hw
    obtain ⟨r,hr⟩ := (parameter_class_data h hab rfl hd hu).1
    refine ⟨d,hd,parameter_class_dvd h hab rfl hd hu,?_,hd,u,hu⟩
    rintro rfl
    exact (base_class_excluded (Nat.pos_of_ne_zero hd.ne_zero) hw hb hr) ⟨t,heq⟩
  · rintro a c d h ha h' hc ⟨hd,u,hu⟩ ⟨_,v,hv⟩
    exact (same_class_components h h' ha hc hd hu hv).1
end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

/-- Dividing the two component successors by two yields coprime, nontrivial divisors
whose product divides the square of the half-successor of the crystal. -/
theorem half_component_divisors {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    let x := (a+1)/2
    let y := (b+1)/2
    1 < x ∧ 1 < y ∧ Nat.Coprime x y ∧ x*y ∣ ((n+1)/2)^2 := by
  obtain ⟨ho,ha,hb,hn,hs⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have hm := ((isCrystalWithComponents_iff_mul_sq_dvd ..).mp h).2.2.2.2
  rw [← hn] at hm
  have hab : Odd (a*b) := hn ▸ ho
  obtain ⟨i,hi⟩ := (Nat.odd_mul.mp hab).1
  obtain ⟨j,hj⟩ := (Nat.odd_mul.mp hab).2
  obtain ⟨t,ht⟩ := ho
  let x := (a+1)/2
  let y := (b+1)/2
  change 1 < x ∧ 1 < y ∧ Nat.Coprime x y ∧ x*y ∣ ((n+1)/2)^2
  have hx : a+1 = 2*x := by dsimp [x]; omega
  have hy : b+1 = 2*y := by dsimp [y]; omega
  have hn2 : n+1 = 2*((n+1)/2) := by omega
  have hcancel {s : ℕ} (z : (a+1)*(b+1) ∣ (2*s)^2) : x*y ∣ s^2 := by
    rw [hx, hy] at z
    have z' : 4*(x*y) ∣ 4*s^2 := by convert z using 1 <;> ring
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp z'
  have hx1 : 1<x := by omega
  have hy1 : 1<y := by omega
  have sum : a+b = 2*(x+y-1) := by omega
  rw [sum] at hs
  refine ⟨hx1,hy1,?_,hcancel (hn2 ▸ hm)⟩
  let g := Nat.gcd x y
  have gd : g^2 ∣ x*y := by
    simpa only [pow_two] using Nat.mul_dvd_mul (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
  have gw : g ∣ x+y-1 :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      (gd.trans (hcancel hs))
  have gs : g ∣ (x+y-1)+1 := by
    rw [show x+y-1+1 = x+y by omega]
    exact dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right gw).mpr gs)

/-- The half-successor has at least two distinct prime divisors. -/
theorem half_successor_two_primes {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ (n+1)/2 ∧ q ∣ (n+1)/2 := by
  let x := (a+1)/2
  let y := (b+1)/2
  obtain ⟨hx,hy,hcop,hxy⟩ := half_component_divisors h
  have hp := Nat.minFac_prime (show x ≠ 1 by change (a+1)/2 ≠ 1; omega)
  have hq := Nat.minFac_prime (show y ≠ 1 by change (b+1)/2 ≠ 1; omega)
  have hpx := Nat.minFac_dvd x
  have hqy := Nat.minFac_dvd y
  refine ⟨x.minFac,y.minFac,hp,hq,?_,
    hp.dvd_of_dvd_pow ((hpx.trans (dvd_mul_right x y)).trans hxy),
    hq.dvd_of_dvd_pow ((hqy.trans (dvd_mul_left y x)).trans hxy)⟩
  intro eq
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpx (eq ▸ hqy)) hcop

/-- The successor of an odd crystal cannot be twice a prime power. -/
theorem no_crystal_twice_prime_power {p k a b : ℕ} (hp : Nat.Prime p) :
    ¬ IsCrystalWithComponents (2*p^k-1) a b := by
  intro h
  obtain ⟨hx,hy,hcop,hxy⟩ := half_component_divisors h
  have hpos := pow_pos hp.pos k
  rw [show (2*p^k-1+1)/2 = p^k by omega, ← pow_mul] at hxy
  have large {u : ℕ} (hu : 1<u) (hd : u ∣ p^(k*2)) : p ∣ u := by
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    cases i with
    | zero => simp at hu
    | succ i => exact dvd_pow_self p (Nat.succ_ne_zero i)
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt
    (large hx ((dvd_mul_right _ _).trans hxy))
    (large hy ((dvd_mul_left _ _).trans hxy))) hcop

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081» ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The product of the two component halves is strictly below the half-successor. -/
theorem half_product_lt {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    ((a+1)/2)*((b+1)/2) < (n+1)/2 := by
  obtain ⟨odd,ha,hb,hn,_⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have hab : Odd (a*b) := hn ▸ odd
  obtain ⟨i,hi⟩ := (Nat.odd_mul.mp hab).1
  obtain ⟨j,hj⟩ := (Nat.odd_mul.mp hab).2
  have hi' : 0 < i := by omega
  have hj' : 0 < j := by omega
  have hab2 : n+1 = (2*i*j+i+j+1)*2 := by rw [hn,hi,hj]; ring
  rw [show (a+1)/2 = i+1 by omega, show (b+1)/2 = j+1 by omega, hab2,
    Nat.mul_div_cancel _ (by decide : 0<2)]
  nlinarith [Nat.mul_pos hi' hj']

/-- Every crystal has a half-successor equal to two distinct primes times a
further nontrivial integer. -/
theorem half_successor_factorization {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 < t ∧ (n+1)/2 = p*q*t := by
  let x := (a+1)/2
  let y := (b+1)/2
  obtain ⟨hx,hy,hcop,hxy⟩ := half_component_divisors h
  have hp := Nat.minFac_prime (show x ≠ 1 by change (a+1)/2 ≠ 1; omega)
  have hq := Nat.minFac_prime (show y ≠ 1 by change (b+1)/2 ≠ 1; omega)
  have hpx := Nat.minFac_dvd x
  have hqy := Nat.minFac_dvd y
  have hne : x.minFac ≠ y.minFac := fun eq =>
    (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpx (eq ▸ hqy)) hcop
  have hpd := hp.dvd_of_dvd_pow ((hpx.trans (dvd_mul_right x y)).trans hxy)
  have hqd := hq.dvd_of_dvd_pow ((hqy.trans (dvd_mul_left y x)).trans hxy)
  obtain ⟨t,ht⟩ := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpd hqd
  have lt : x.minFac*y.minFac < (n+1)/2 :=
    (Nat.mul_le_mul (Nat.le_of_dvd (by change 0<(a+1)/2; omega) hpx)
      (Nat.le_of_dvd (by change 0<(b+1)/2; omega) hqy)).trans_lt (half_product_lt h)
  refine ⟨_,_,t,hp,hq,hne,?_,ht⟩
  rw [ht] at lt
  by_contra! ht'
  interval_cases t <;> simp at lt

theorem half_successor_cardFactors {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    3 ≤ Ω ((n+1)/2) := by
  obtain ⟨p,q,t,hp,hq,_,ht,hn⟩ := half_successor_factorization h
  rw [hn, cardFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) (by omega),
    cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_eq_one_iff_prime.mpr hp,
    cardFactors_eq_one_iff_prime.mpr hq]
  have := cardFactors_pos_iff_one_lt.mpr ht
  omega

theorem no_crystal_twice_semiprime {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ¬ IsCrystalWithComponents (2*p*q-1) a b := by
  intro h
  have hΩ := half_successor_cardFactors h
  have hpos : 0<p*q := Nat.mul_pos hp.pos hq.pos
  rw [show (2*p*q-1+1)/2 = p*q by rw [Nat.mul_assoc]; omega,
    cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_eq_one_iff_prime.mpr hp,
    cardFactors_eq_one_iff_prime.mpr hq] at hΩ
  omega

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081» ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- After dividing the component halves by distinct prime factors, their product
is smaller than the third prime factor and must divide the product of the first two. -/
private theorem small_component_powers {p q t x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : t.Prime) (hx : 1<x) (hy : 1<y) (hcop : Nat.Coprime x y) (hpx : p ∣ x)
    (hqy : q ∣ y) (hd : x*y ∣ (p*q*t)^2) (hlt : x*y < p*q*t) :
    (x=p ∨ x=p^2) ∧ (y=q ∨ y=q^2) := by
  obtain ⟨X,rfl⟩ := hpx
  obtain ⟨Y,rfl⟩ := hqy
  have hX : 0<X := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hx
  have hY : 0<Y := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hy
  have hnorm : p*X*(q*Y) = (p*q)*(X*Y) := by ring
  rw [hnorm] at hlt hd
  have s : X*Y<t := Nat.lt_of_mul_lt_mul_left hlt
  have c : Nat.Coprime (X*Y) t := (ht.coprime_iff_not_dvd.mpr (fun h =>
    (not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos hX hY) h)) s)).symm
  have dv : X*Y ∣ p*q*t^2 := by
    rw [show (p*q*t)^2 = (p*q)*(p*q*t^2) by ring] at hd
    exact (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hp.pos hq.pos)).mp hd
  have divpq : X*Y ∣ p*q := (c.pow_right 2).dvd_mul_right.mp dv
  have cp : Nat.Coprime X q := hcop.of_dvd (dvd_mul_left X p) (dvd_mul_right q Y)
  have cq : Nat.Coprime Y p := hcop.symm.of_dvd (dvd_mul_left Y q) (dvd_mul_right p X)
  have divp : X ∣ p := cp.dvd_mul_right.mp ((dvd_mul_right X Y).trans divpq)
  have divq : Y ∣ q := cq.dvd_mul_left.mp ((dvd_mul_left Y X).trans divpq)
  constructor
  · rcases (Nat.dvd_prime hp).mp divp with rfl | rfl <;> simp [pow_two]
  · rcases (Nat.dvd_prime hq).mp divq with rfl | rfl <;> simp [pow_two]

/-- If the half-successor has exactly three prime factors with multiplicity,
the component halves are primes or squares of primes with distinct bases. -/
theorem half_powers_of_three {n a b : ℕ} (h : IsCrystalWithComponents n a b)
    (count : Ω ((n+1)/2) = 3) :
    let x := (a+1)/2
    let y := (b+1)/2
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ (x=p ∨ x=p^2) ∧ (y=q ∨ y=q^2) := by
  let x := (a+1)/2
  let y := (b+1)/2
  let N := (n+1)/2
  change ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ (x=p ∨ x=p^2) ∧ (y=q ∨ y=q^2)
  change Ω N = 3 at count
  obtain ⟨hx,hy,hcop,hxy⟩ := half_component_divisors h
  have hp := Nat.minFac_prime (show x ≠ 1 by change (a+1)/2 ≠ 1; omega)
  have hq := Nat.minFac_prime (show y ≠ 1 by change (b+1)/2 ≠ 1; omega)
  have hpx := Nat.minFac_dvd x
  have hqy := Nat.minFac_dvd y
  have hne : x.minFac ≠ y.minFac := fun eq =>
    (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpx (eq ▸ hqy)) hcop
  have hpd : x.minFac ∣ N := hp.dvd_of_dvd_pow ((hpx.trans (dvd_mul_right x y)).trans hxy)
  have hqd : y.minFac ∣ N := hq.dvd_of_dvd_pow ((hqy.trans (dvd_mul_left y x)).trans hxy)
  obtain ⟨t, ht⟩ := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpd hqd
  have lt : x*y < N := half_product_lt h
  have ht0 : t ≠ 0 := by rintro rfl; simp [ht] at lt
  rw [ht, cardFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) ht0,
    cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_eq_one_iff_prime.mpr hp,
    cardFactors_eq_one_iff_prime.mpr hq] at count
  have prime_t : t.Prime := cardFactors_eq_one_iff_prime.mp (by omega)
  refine ⟨_,_,hp,hq,hne,small_component_powers hp hq prime_t hx hy hcop hpx hqy ?_ ?_⟩
  · change x*y ∣ N^2 at hxy
    rw [← ht]; exact hxy
  · rwa [← ht]

/-- The original square divisibility condition, expressed in component halves. -/
theorem half_sum_sq_dvd {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    let x := (a+1)/2
    let y := (b+1)/2
    x*y ∣ (x+y-1)^2 := by
  obtain ⟨odd,ha,hb,hn,hd⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have hab : Odd (a*b) := hn ▸ odd
  obtain ⟨i, hi⟩ := (Nat.odd_mul.mp hab).1
  obtain ⟨j, hj⟩ := (Nat.odd_mul.mp hab).2
  let x := (a+1)/2
  let y := (b+1)/2
  change x*y ∣ (x+y-1)^2
  have hx : a+1 = 2*x := by dsimp [x]; omega
  have hy : b+1 = 2*y := by dsimp [y]; omega
  rw [hx,hy,show a+b=2*(x+y-1) by omega] at hd
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp
  convert hd using 1 <;> ring

end CrystalClasses
namespace CrystalClasses

/-- If the coprime half-successors are first or second powers of two distinct
primes, the divisibility condition leaves just the smaller prime 2 and larger prime 3. -/
theorem small_prime_factor_pairs {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hx : x = p ∨ x = p^2) (hy : y = q ∨ y = q^2) (hd : x*y ∣ (x+y-1)^2) :
    (p = 2 ∧ q = 3) ∧ ((x = 4 ∧ y = 3) ∨ (x = 4 ∧ y = 9)) := by
  have hp₂ := hp.two_le
  have hx₀ : 0 < x := by rcases hx with rfl | rfl <;> positivity
  have hqy : q ∣ y := by rcases hy with rfl | rfl; exact dvd_rfl; exact dvd_pow_self _ (by decide)
  have hsum : q ∣ (x-1) + y := by
    rw [show x-1+y = x+y-1 by omega]
    exact hq.dvd_of_dvd_pow (hqy.trans ((dvd_mul_left y x).trans hd))
  have hqx : q ∣ x-1 := (Nat.dvd_add_left hqy).mp hsum
  have hnot : ¬q ∣ p-1 := fun h => by
    have hle := Nat.le_of_dvd (by omega : 0 < p-1) h
    omega
  have hx₂ : x = p^2 := hx.resolve_left (fun he => hnot (he ▸ hqx))
  have he : (p-1)*(p+1) = p^2-1 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    have h : (t+1)^2 = t*(t+1+1)+1 := by ring
    omega
  have hqq : q ∣ p+1 := (hq.dvd_mul.mp (show q ∣ (p-1)*(p+1) by rwa [he, ← hx₂])).resolve_left hnot
  have hqstep : q = p+1 := by have := Nat.le_of_dvd (by omega : 0 < p+1) hqq; omega
  have hpval : p = 2 := by
    rcases hp.eq_two_or_odd with h | h
    · exact h
    · rcases hq.eq_two_or_odd with h' | h' <;> omega
  have hqval : q = 3 := by omega
  refine ⟨⟨hpval,hqval⟩, ?_⟩
  simpa [hx₂, hpval, hqval] using hy

end CrystalClasses
namespace CrystalClasses

open Arxiv.«1601.03081» ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Among half-successors with exactly three prime factors, the unique crystal
is 35, with component pair 5,7 up to order. -/
theorem three_factor_classification {n a b : ℕ} :
    (IsCrystalWithComponents n a b ∧ Ω ((n+1)/2) = 3) ↔
    n = 35 ∧ ((a=5 ∧ b=7) ∨ (a=7 ∧ b=5)) := by
  constructor
  · rintro ⟨h,count⟩
    let x := (a+1)/2
    let y := (b+1)/2
    obtain ⟨p,q,hp,hq,hne,hx,hy⟩ := half_powers_of_three h count
    have hd : x*y ∣ (x+y-1)^2 := half_sum_sq_dvd h
    have cases_xy : ((x=4 ∧ y=3) ∨ (x=4 ∧ y=9)) ∨ ((y=4 ∧ x=3) ∨ (y=4 ∧ x=9)) := by
      rcases lt_or_gt_of_ne hne with lt | gt
      · exact Or.inl (small_prime_factor_pairs hp hq lt hx hy hd).2
      · have hd' : y*x ∣ (y+x-1)^2 := by simpa only [mul_comm y x, add_comm y x] using hd
        exact Or.inr (small_prime_factor_pairs hq hp gt hy hx hd').2
    obtain ⟨odd,_,_,hn,_⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
    have hab : Odd (a*b) := hn ▸ odd
    obtain ⟨i,hi⟩ := (Nat.odd_mul.mp hab).1
    obtain ⟨j,hj⟩ := (Nat.odd_mul.mp hab).2
    have ax : 2*x = a+1 := by dsimp [x]; omega
    have byy : 2*y = b+1 := by dsimp [y]; omega
    have cases_ab : (a=7 ∧ b=5) ∨ (a=7 ∧ b=17) ∨ (a=5 ∧ b=7) ∨ (a=17 ∧ b=7) := by
      rcases cases_xy with ((⟨_,_⟩|⟨_,_⟩)|(⟨_,_⟩|⟨_,_⟩)) <;> omega
    have not119 : n ≠ 119 := by
      rintro rfl
      exact (by decide +kernel : Ω ((119+1)/2) ≠ 3) count
    rcases cases_ab with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> subst n <;> norm_num at *
  · rintro ⟨rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact ⟨isCrystalWithComponents_35_5_7, by decide +kernel⟩
    · exact ⟨by norm_num [IsCrystalWithComponents], by decide +kernel⟩

end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

/-- Check every possible squarefree class by enumerating subsets of a known
superset of the prime divisors of n+1. -/
def checkParameterClasses (n : ℕ) (S : Finset ℕ) (w₀ : ℕ) (extra : ℕ → Bool) : Bool :=
  decide (∀ T ∈ S.powerset,
    let d := T.prod id
    let w := d * (Nat.sqrt (4*((n+1)/d))+1)^2 - 4*(n+1)
    0 < w → w^2 ≤ n → w = d*(Nat.sqrt (w/d))^2 → extra w = true → w = w₀)

/-- Any sorted crystal pair has the common parameter certified by the finite test. -/
theorem parameter_of_filtered_certificate {n a b w₀ : ℕ} {S : Finset ℕ} {extra : ℕ → Bool}
    (support : (n+1).primeFactors ⊆ S)
    (hc : checkParameterClasses n S w₀ extra = true)
    (h : IsCrystalWithComponents n a b) (hab : a ≤ b)
    (hextra : extra ((a+b)^2 / ((a+1)*(b+1))) = true) :
    (a+b)^2 / ((a+1)*(b+1)) = w₀ := by
  let w := (a+b)^2 / ((a+1)*(b+1))
  obtain ⟨hw, _, hbound⟩ := parameter_bounds h hab
  obtain ⟨d,u,hd,_,hwu⟩ := parameter_decomposition hw
  have hdpos := Nat.pos_of_ne_zero hd.ne_zero
  have hdN := parameter_class_dvd h hab rfl hd hwu
  obtain ⟨⟨r,hr⟩, _⟩ := parameter_class_data h hab rfl hd hwu
  have hpred := predicted_parameter hdpos hdN hw hbound hr
  have hS : d.primeFactors ∈ S.powerset :=
    Finset.mem_powerset.mpr ((Nat.primeFactors_mono hdN (Nat.succ_ne_zero _)).trans support)
  have hcert := of_decide_eq_true hc d.primeFactors hS
  have hprod : d.primeFactors.prod id = d := Nat.prod_primeFactors_of_squarefree hd
  dsimp only at hcert
  rw [hprod, ← hpred] at hcert
  refine hcert hw hbound ?_ hextra
  rw [hwu, Nat.mul_div_cancel_left _ hdpos, Nat.sqrt_eq']

def passesParameterCertificate (n : ℕ) (S : Finset ℕ) (w₀ : ℕ) : Bool :=
  checkParameterClasses n S w₀ (fun _ => true)

theorem parameter_of_certificate {n a b w₀ : ℕ} {S : Finset ℕ}
    (support : (n+1).primeFactors ⊆ S) (hc : passesParameterCertificate n S w₀ = true)
    (h : IsCrystalWithComponents n a b) (hab : a ≤ b) :
    (a+b)^2 / ((a+1)*(b+1)) = w₀ :=
  parameter_of_filtered_certificate (extra := fun _ => true) support hc h hab rfl

/-- The sum recovered from the parameter must give a square discriminant
for the monic quadratic with roots a and b. -/
def passesDiscriminant (n w : ℕ) : Bool :=
  let s := (w + Nat.sqrt (w*(w+4*(n+1)))) / 2
  decide (4*n ≤ s^2 ∧ (Nat.sqrt (s^2-4*n))^2 = s^2-4*n)

theorem component_discriminant {n a b : ℕ} (h : IsCrystalWithComponents n a b)
    (hab : a ≤ b) : passesDiscriminant n ((a+b)^2 / ((a+1)*(b+1))) = true := by
  let w := (a+b)^2 / ((a+1)*(b+1))
  change passesDiscriminant n w = true
  obtain ⟨_, ha, _, hn, hdiv⟩ := (isCrystalWithComponents_iff_sum_sq_dvd ..).mp h
  have hw : w * ((a+1)*(b+1)) = (a+b)^2 := Nat.div_mul_cancel hdiv
  obtain ⟨_, hwa, _⟩ := parameter_bounds h hab
  change w ≤ a at hwa
  have hs : w ≤ 2*(a+b) := by omega
  have he : (2*(a+b)-w)^2 = w*(w+4*(n+1)) := by
    zify [hs] at hw hn ⊢
    rw [hn]
    linear_combination -4*hw
  have hsum : (w + Nat.sqrt (w*(w+4*(n+1)))) / 2 = a+b := by
    rw [← he, Nat.sqrt_eq']
    omega
  have hdisc : (b-a)^2 + 4*n = (a+b)^2 := by
    rw [hn]
    zify [hab]
    ring
  have hroot : (a+b)^2-4*n = (b-a)^2 := by omega
  unfold passesDiscriminant
  apply decide_eq_true
  rw [hsum]
  exact ⟨by omega, by rw [hroot, Nat.sqrt_eq']⟩

def passesPairCertificate (n : ℕ) (S : Finset ℕ) (w₀ : ℕ) : Bool :=
  checkParameterClasses n S w₀ (passesDiscriminant n)

theorem parameter_of_pair_certificate {n a b w₀ : ℕ} {S : Finset ℕ}
    (support : (n+1).primeFactors ⊆ S) (hc : passesPairCertificate n S w₀ = true)
    (h : IsCrystalWithComponents n a b) (hab : a ≤ b) :
    (a+b)^2 / ((a+1)*(b+1)) = w₀ :=
  parameter_of_filtered_certificate support hc h hab (component_discriminant h hab)

end CrystalClasses

namespace CrystalClasses
open Arxiv.«1601.03081»

/-- A certificate identifying the single admissible parameter gives uniqueness
with both possible orders, once a concrete component pair is known. -/
theorem unique_from_parameter {n a b w : ℕ}
    (known : IsCrystalWithComponents n a b) (hs : a ≤ b)
    (hw : (a+b)^2 / ((a+1)*(b+1)) = w)
    (allw : ∀ {x y}, IsCrystalWithComponents n x y → x ≤ y →
      (x+y)^2 / ((x+1)*(y+1)) = w) {c e : ℕ} (h : IsCrystalWithComponents n c e) :
    (c=a ∧ e=b) ∨ (c=b ∧ e=a) := by
  obtain ⟨d,u,hd,_,hu⟩ := parameter_decomposition (hw ▸ (parameter_bounds known hs).1)
  by_cases hce : c ≤ e
  · exact Or.inl (same_class_components h known hce hs hd ((allw h hce).trans hu) (hw.trans hu))
  · have hec : e ≤ c := by omega
    have sw : IsCrystalWithComponents n e c := by
      rw [isCrystalWithComponents_iff_sum_sq_dvd] at h ⊢
      simpa [mul_comm, add_comm, and_left_comm, and_comm, and_assoc] using h
    obtain ⟨h1,h2⟩ := same_class_components sw known hec hs hd ((allw sw hec).trans hu) (hw.trans hu)
    exact Or.inr ⟨h2,h1⟩
end CrystalClasses

namespace CrystalClasses

open Arxiv.«1601.03081»

/-- The successor's exact prime support for the k=37 crystal. -/
theorem large37_prime_support :
    (10384593717107434188923674942242815+1 : ℕ).primeFactors ⊆
      {2,3,1777,174763,524287,25781083} := by
  rw [show 10384593717107434188923674942242815+1 =
      2^38*3^2*1777*174763*524287*25781083 by decide +kernel]
  have h2 := Nat.prime_two
  have h3 := Nat.prime_three
  have h1777 : Nat.Prime 1777 := by norm_num1
  have h174763 : Nat.Prime 174763 := by norm_num1
  have h524287 : Nat.Prime 524287 := by norm_num1
  have h25781083 : Nat.Prime 25781083 := by norm_num1
  simp (disch := decide +kernel) only [Nat.primeFactors_mul, Nat.primeFactors_pow,
    h2.primeFactors, h3.primeFactors, h1777.primeFactors, h174763.primeFactors,
    h524287.primeFactors, h25781083.primeFactors]
  decide +kernel

theorem large37_isCrystal :
    IsCrystalWithComponents 10384593717107434188923674942242815
      274877906945 37778931862957161709567 := by
  rw [isCrystalWithComponents_iff_sum_sq_dvd]
  norm_num

/-- The successor's prime support for the crystal with j=71018671. -/
theorem large71018671_prime_support :
    (101753689949215461205157749531327+1 : ℕ).primeFactors ⊆
      {2,43,2909,5861,6229,47491,1651597,4438667} := by
  rw [show 101753689949215461205157749531327+1 =
      2^6*43*2909*5861*6229*47491*1651597*4438667 by decide +kernel]
  have h2 : Nat.Prime 2 := by norm_num1
  have h43 : Nat.Prime 43 := by norm_num1
  have h2909 : Nat.Prime 2909 := by norm_num1
  have h5861 : Nat.Prime 5861 := by norm_num1
  have h6229 : Nat.Prime 6229 := by norm_num1
  have h47491 : Nat.Prime 47491 := by norm_num1
  have h1651597 : Nat.Prime 1651597 := by norm_num1
  have h4438667 : Nat.Prime 4438667 := by norm_num1
  simp (disch := decide +kernel) only [Nat.primeFactors_mul, Nat.primeFactors_pow,
      h2.primeFactors, h43.primeFactors, h2909.primeFactors, h5861.primeFactors, h6229.primeFactors, h47491.primeFactors, h1651597.primeFactors, h4438667.primeFactors]
  decide +kernel

theorem large71018671_isCrystal :
    IsCrystalWithComponents 101753689949215461205157749531327
      10087303261212481 10087303545287167 := by
  rw [isCrystalWithComponents_iff_sum_sq_dvd]
  norm_num

end CrystalClasses

namespace CrystalClasses

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem large37_certificate : passesPairCertificate 10384593717107434188923674942242815
    {2, 3, 1777, 174763, 524287, 25781083} 137438953473 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem large_parabolic_certificate : passesParameterCertificate 101753689949215461205157749531327
    {2, 43, 2909, 5861, 6229, 47491, 1651597, 4438667} 4 = true := by
  decide +kernel

end CrystalClasses

namespace CrystalClasses
open Arxiv.«1601.03081»

/-- The discriminant check separates three possible parameters for this product. -/
theorem large37_unique {a b : ℕ}
    (h : IsCrystalWithComponents 10384593717107434188923674942242815 a b) :
    (a = 274877906945 ∧ b = 37778931862957161709567) ∨
    (a = 37778931862957161709567 ∧ b = 274877906945) := by
  apply unique_from_parameter (w := 137438953473) large37_isCrystal (by decide) (by decide) _ h
  exact fun h' hab => parameter_of_pair_certificate large37_prime_support large37_certificate h' hab

/-- The square-class check alone isolates w=4 for this product. -/
theorem large_parabolic_unique {a b : ℕ}
    (h : IsCrystalWithComponents 101753689949215461205157749531327 a b) :
    (a = 10087303261212481 ∧ b = 10087303545287167) ∨
    (a = 10087303545287167 ∧ b = 10087303261212481) := by
  apply unique_from_parameter (w := 4) large71018671_isCrystal (by decide) (by decide) _ h
  exact fun h' hab => parameter_of_certificate large71018671_prime_support large_parabolic_certificate h' hab

end CrystalClasses

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2.H1 := by
  rintro n a b c e h h' hab hce ⟨t,ht⟩
  exact CrystalClasses.recover_shifted h h' hab hce ht
