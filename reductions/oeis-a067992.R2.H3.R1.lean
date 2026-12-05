import OMAReductions.R_oeis_a067992_R2
import Mathlib

/-!
# Prime divisors of a first failed descending edge
Credit: @csjune

Write the edge as du → dv with u,v coprime and 1 < v < u. If every prime of u
already divides d, the full period and neighbor counts force d = 2 or 3.
In this case the source is a power of that same prime.
Thus all other failures require a prime in the source that disappears entirely
from the destination. Counting numbers coprime to 3 and 6 excludes the case d = 6.
-/

namespace OMA.R_oeis_a067992_R2_H3_R1

open Finset OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2

/-- The neighbor count from @cruxial-x's merged sibling
`oeis-a067992.R2.H2.R1` applies in both directions. Included here because
an independently checked reduction can import only its own parent. -/
private theorem refined_count {a : ℕ → ℕ}
    (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d u v : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))))
    (hd : 1 < d) (hu : 0 < u) (hv : 0 < v)
    (hcur : a n = d*u) (hnxt : a (n+1) = d*v) :
    ((range (d*v)).filter (Nat.Coprime (d*u))).card <
      2 * ((range v).filter (Nat.Coprime u)).card +
        2 * ((range v).filter (Nat.Coprime (d*u))).card := by
  have hbu : u < d*u := lt_mul_of_one_lt_left hu hd
  have hb : 1 < d*u := lt_of_le_of_lt (Nat.succ_le_of_lt hu) hbu
  have hfr : ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio v u := by
    intro k hk hkn
    rw [← ratio_scale d v u (by omega)]
    simpa [hnxt,hcur] using (g.2 (n+1) (by omega)).2.1 k hk (by omega : k < n+1)
  -- arrivals and departures at a value x
  have req : (range (d*v)).filter (Nat.Coprime (d*u)) ⊆
      ((range (n+1)).filter (fun k => 0 < k ∧ a k = d*u)).image (fun k => a (k-1)) ∪
      ((range n).filter (fun k => a k = d*u)).image (fun k => a (k+1)) := by
    intro j hj
    obtain ⟨hjlt,hcop⟩ := mem_filter.mp hj
    have hlt := mem_range.mp hjlt
    have hjpos : 0 < j := by
      by_contra! hh
      have hj0 : j = 0 := by omega
      simp [hj0] at hcop
      omega
    obtain ⟨k,hk,hkn,coll⟩ := collision ((g.2 (n+1) (by omega)).2.2 j hjpos (by omega))
    exact seen_neighbor g prim (by omega) hjpos hcop.symm hk (by omega) (by simpa [hcur] using coll)
  have less : (range n).filter (fun k => a k = d*u) ⊂
      (range (n+1)).filter (fun k => 0 < k ∧ a k = d*u) := by
    refine (Finset.ssubset_iff_of_subset ?_).2 ?_
    · intro k h
      obtain ⟨hk,he⟩ := mem_filter.mp h
      have hlt := mem_range.mp hk
      have hk0 : k ≠ 0 := by intro h0; rw [h0,g.1] at he; omega
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,he⟩
    · refine ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),?_,hcur⟩,?_⟩
      · by_contra! hh
        have : n = 0 := by omega
        rw [this,g.1] at hcur
        omega
      · simp
  -- successors of u lie below v
  have hylt : ∀ k, k < n → a k = u → a (k+1) < v := by
    intro k hkn he
    by_contra! hh
    rcases lt_or_eq_of_le hh with hl | heq
    · apply (g.2 (k+1) (by omega)).2.2 v hv hl
      intro l hl hlk
      simpa [he] using hfr l hl (by omega)
    · apply hfr (k+1) (by omega) (by omega)
      simp [he,heq]
  -- the refined lift: arrivals at du inject into predecessors of u and
  -- successors of u coprime to d
  have lift : ((range (n+1)).filter (fun k => 0 < k ∧ a k = d*u)).card ≤
      (((range (n+1)).filter (fun k => 0 < k ∧ a k = u)).image (fun k => a (k-1)) ∪
        (((range n).filter (fun k => a k = u)).image (fun k => a (k+1))).filter
          (Nat.Coprime d)).card := by
    apply card_le_card_of_injOn (fun k => a (k-1))
    · intro k hk
      obtain ⟨hkn,hkpos,he⟩ := mem_filter.mp hk
      have hkn' := mem_range.mp hkn
      have hcop := (prim k hkpos (by omega)).symm
      rw [he] at hcop
      have hc := hcop.coprime_dvd_right (dvd_mul_left u d)
      have hcd : Nat.Coprime d (a (k-1)) := (hcop.coprime_dvd_right (dvd_mul_right d u)).symm
      obtain ⟨l,hl,hlk,hcoll⟩ := collision ((g.2 k hkpos).2.2 u hu (by omega))
      have hmem := seen_neighbor g prim hu (positive g _) hc hl (by omega)
        (hcoll.trans (ratio_symm _ _))
      rcases mem_union.mp hmem with h1 | h2
      · exact mem_union_left _ h1
      · exact mem_union_right _ (mem_filter.mpr ⟨h2, hcd⟩)
    · intro i hi j hj h
      obtain ⟨_, hip, hix⟩ := mem_filter.mp hi
      obtain ⟨_, hjp, hjx⟩ := mem_filter.mp hj
      exact arrival_injective g hip hjp (hix.trans hjx.symm) h
  have inc : (range (n+1)).filter (fun k => 0 < k ∧ a k = u) ⊆
      (range n).filter (fun k => a k = u) := by
    intro k hk
    obtain ⟨hk',_,he⟩ := mem_filter.mp hk
    have hkn := mem_range.mp hk'
    have hne : k ≠ n := by intro h; rw [h,hcur] at he; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
  have down : ((range n).filter (fun k => a k = u)).card ≤
      ((range v).filter (Nat.Coprime u)).card := by
    apply card_le_card_of_injOn (fun k => a (k+1))
    · intro k hk
      obtain ⟨hkr,he⟩ := mem_filter.mp hk
      have hkn := mem_range.mp hkr
      have hc := (prim (k+1) (by omega) (by omega)).symm
      simp only [Nat.add_one_sub_one,he] at hc
      exact mem_filter.mpr ⟨mem_range.mpr (hylt k hkn he),hc⟩
    · intro i hi j hj heq
      have hij := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hh : i+1 = j+1 := arrival_injective g (by omega) (by omega) heq (by simpa using hij)
      omega
  have succd : (((range n).filter (fun k => a k = u)).image (fun k => a (k+1))).filter
      (Nat.Coprime d) ⊆ (range v).filter (Nat.Coprime (d*u)) := by
    intro y hy
    obtain ⟨hy1, hyd⟩ := mem_filter.mp hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy1
    obtain ⟨hkr, he⟩ := mem_filter.mp hk
    have hkn := mem_range.mp hkr
    have hc := (prim (k+1) (by omega) (by omega)).symm
    simp only [Nat.add_one_sub_one,he] at hc
    exact mem_filter.mpr ⟨mem_range.mpr (hylt k hkn he), Nat.Coprime.mul_left hyd hc⟩
  have h1 := card_le_card req
  have h2 := neighbor_bound a n (d*u)
  dsimp only at h2
  have h3 := card_lt_card less
  have h4 := card_union_le
    (((range (n+1)).filter (fun k => 0 < k ∧ a k = u)).image (fun k => a (k-1)))
    ((((range n).filter (fun k => a k = u)).image (fun k => a (k+1))).filter (Nat.Coprime d))
  have h4a := card_image_le (s := (range (n+1)).filter (fun k => 0 < k ∧ a k = u))
    (f := fun k => a (k-1))
  have h5 := card_le_card inc
  have h6 := card_le_card succd
  omega

/-- The arithmetic restriction when every prime in the source cofactor divides the gcd. -/
def H1 : Prop := ∀ d u v : ℕ, 1 < d → 1 < u → 0 < v →
  (∀ p : ℕ, p.Prime → p ∣ u → p ∣ d) →
  ((range (d*v)).filter (Nat.Coprime (d*u))).card <
    2 * ((range v).filter (Nat.Coprime u)).card + 2 * ((range v).filter (Nat.Coprime (d*u))).card →
  d = 2 ∨ d = 3

/-- In this case the source is a power of 2 or 3 and the gcd with the destination is exactly p. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n p k v : ℕ), a 0 = 1 →
    (∀ i, 0 < i → 0 < a i ∧ Admissible a i (a i) ∧
      ∀ m, 0 < m → m < a i → ¬ Admissible a i m) →
    (∀ i, 0 < i → i ≤ n → Nat.Coprime (a i) (a (i-1))) →
    (p = 2 ∨ p = 3) → 1 < v → v < p^k → Nat.Coprime (p^k) v →
    a n = p^(k+1) → a (n+1) ≠ p*v

/-- Exclude an edge for which some prime dividing the source is absent from the destination. -/
def H3 : Prop :=
  ∀ (a : ℕ → ℕ) (n d u v : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    1 < d → 1 < v → v < u → Nat.Coprime u v →
    (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ p ∣ d) →
    a n = d*u → a (n+1) ≠ d*v

/-- When the prime divisors are retained, a failed edge must start at a power of 2 or 3,
and its gcd is precisely that prime. The prefix supplies both neighbor counts. -/
theorem retained_cofactor (hc : H1) {a : ℕ → ℕ} {n d u v : ℕ}
    (g : a 0 = 1 ∧ ∀ i, 0 < i → 0 < a i ∧ Admissible a i (a i) ∧
      ∀ m, 0 < m → m < a i → ¬ Admissible a i m)
    (hprim : ∀ i, 0 < i → i ≤ n → Nat.Coprime (a i) (a (i-1)))
    (hd : 1 < d) (hu : 1 < u) (hv : 0 < v) (hx : a n = d*u) (hy : a (n+1) = d*v)
    (hs : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ d) : (d = 2 ∨ d = 3) ∧ ∃ k, u = d^k := by
  have bound := refined_count g hprim hd (by omega) hv hx hy
  have small := hc d u v hd hu hv hs bound
  have hp : d.Prime := small.elim (fun e ↦ e.symm ▸ Nat.prime_two) (fun e ↦ e.symm ▸ Nat.prime_three)
  exact ⟨small, u.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega : u ≠ 0)
    (fun {q} hq hqu ↦ (Nat.prime_dvd_prime_iff_eq hq hp).mp (hs q hq hqu))⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067992_R2.H3 := by
  intro hcount hsame hmissing a n ha hg hprim hdown hnd _ _
  let d := (a n).gcd (a (n+1))
  let u := a n / d
  let v := a (n+1) / d
  have hx : a n = d*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hy : a (n+1) = d*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hpos := positive ⟨ha, hg⟩ (n+1)
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ hpos
  have hvpos : 0 < v := Nat.pos_of_mul_pos_left (hy ▸ hpos)
  have hv : 1 < v := by
    by_contra! he
    have hv1 : v = 1 := by omega
    have hy' : a (n+1) = d := by simpa [hv1] using hy
    apply hnd
    rw [hy']
    exact Nat.gcd_dvd_left _ _
  have hvu : v < u := Nat.lt_of_mul_lt_mul_left
    (show d*v < d*u by simpa only [← hx, ← hy] using hdown)
  have hc : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hdpos
  by_contra hbad
  have hd : 1 < d := by change d ≠ 1 at hbad; omega
  by_cases allp : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ d
  · obtain ⟨small, k, hpow⟩ := retained_cofactor hcount ⟨ha, hg⟩ hprim hd
      (hv.trans hvu) hvpos hx hy allp
    have hxpow : a n = d^(k+1) :=
      hx.trans ((congrArg (d * ·) hpow).trans (pow_succ' d k).symm)
    exact hsame a n d k v ha hg hprim small hv (hvu.trans_eq hpow) (hpow ▸ hc) hxpow hy
  · push Not at allp
    exact hmissing a n d u v ha hg hprim hd hv hvu hc allp hx hy

end OMA.R_oeis_a067992_R2_H3_R1
