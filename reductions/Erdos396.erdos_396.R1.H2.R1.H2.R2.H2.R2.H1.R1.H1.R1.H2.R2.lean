import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R2 of step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2
-- Credit: @muhuuh

/-!
# Two-digit sites: smooth-number part and carry part

At a site `t = p * v` with `p` the greatest prime factor of `t` and `p^2 ≤ t`, the cofactor
`v` has at least two base-`p` digits. Split the step into:

* `H1` (no binomials): a fixed fraction of the windows have no qualifying site
  (`p > 17`, `N < p^k`) with three or more digits, that is every such site has `t < p^3`.
* `H2` (explicit digits): among those windows, a fixed fraction passes the two-digit carry
  test `p ≤ 2 * (v % p) ∨ p ≤ 2 * (v / p)` at every qualifying site with `p^2 ≤ t`.

`main` turns the digit test into Kummer's divisibility `p ∣ C(2v, v)` with Lucas's theorem
(`two_digit_kummer`, valid for `v < p^2`) and chains the two fractions: `D = D1 * D2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2

open Finset

/-- A fixed fraction of the windows have every qualifying site (greatest prime factor
p > 17 above the cutoff N < p^k) with at most two base-p digits: t < p^3. -/
def H1 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ J : ℕ, ∀ N ≥ J,
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    S.card ≤ D * (S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)).card

/-- Among the windows of `H1`, a fixed fraction passes the explicit two-digit carry test
at every qualifying site with p^2 ≤ t: a digit of v = t/p is at least p/2. -/
def H2 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ J : ℕ, ∀ N ≥ J,
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    let T := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
    T.card ≤ D * (T.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ t →
        p ≤ 2 * (t/p % p) ∨ p ≤ 2 * (t/p/p))).card

/-- Kummer's test for a cofactor with two base-p digits, via Lucas's theorem: if the low
digit or the high digit of v is at least p/2, doubling v carries. -/
theorem two_digit_kummer {p v : ℕ} (hp : p.Prime) (hv : v < p^2)
    (h : p ≤ 2 * (v % p) ∨ p ≤ 2 * (v / p)) : p ∣ v.centralBinom := by
  have := Fact.mk hp
  have hp0 := hp.pos
  have hb : v % p < p := Nat.mod_lt v hp0
  have hvp : v / p < p := by
    rw [Nat.div_lt_iff_lt_mul hp0]
    rw [pow_two] at hv
    exact hv
  have e : 2*v = 2*(v % p) + p*(2*(v / p)) := by
    conv_lhs => rw [← Nat.div_add_mod v p]
    ring
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2*v) (k := v) (p := p)
  rw [Nat.centralBinom_eq_two_mul_choose]
  apply (Nat.modEq_zero_iff_dvd).mp
  refine hL.trans ?_
  apply (Nat.modEq_zero_iff_dvd).mpr
  rcases Nat.lt_or_ge (2 * (v % p)) p with hlow | hlow
  · have hdiv : (2*v) / p = 2 * (v / p) := by
      rw [e, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hlow, zero_add]
    have hhi : p ≤ 2 * (v / p) := by omega
    rw [hdiv]
    apply Dvd.dvd.mul_left
    rw [two_mul]
    exact hp.dvd_choose_add hvp hvp (by omega)
  · have hmod : (2*v) % p < v % p := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_sub_mod hlow,
        Nat.mod_eq_of_lt (show 2 * (v % p) - p < p by omega)]
      omega
    rw [Nat.choose_eq_zero_of_lt hmod, zero_mul]
    exact dvd_zero p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨D1, hD1⟩ ⟨D2, hD2⟩
  refine ⟨D1 * D2, fun k hk => ?_⟩
  obtain ⟨J1, hJ1⟩ := hD1 k hk
  obtain ⟨J2, hJ2⟩ := hD2 k hk
  refine ⟨max J1 J2, fun N hN => ?_⟩
  let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
  let T := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
  let G := T.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ t →
        p ≤ 2 * (t/p % p) ∨ p ≤ 2 * (t/p/p))
  let K := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ t → p ∣ (t/p).centralBinom)
  have h1 := hJ1 N (le_trans (le_max_left J1 J2) hN)
  change S.card ≤ D1 * T.card at h1
  have h2 := hJ2 N (le_trans (le_max_right J1 J2) hN)
  change T.card ≤ D2 * G.card at h2
  change S.card ≤ (D1 * D2) * K.card
  have sub : G ⊆ K := by
    intro m hm
    obtain ⟨hmT, hdig⟩ := mem_filter.mp hm
    obtain ⟨hmS, hthree⟩ := mem_filter.mp hmT
    refine mem_filter.mpr ⟨hmS, ?_⟩
    intro t ht p hp hpt h17 hcut hmax hsq
    have h3 := hthree t ht p hp hpt h17 hcut hmax
    have hd := hdig t ht p hp hpt h17 hcut hmax hsq
    apply two_digit_kummer hp _ hd
    obtain ⟨v, rfl⟩ := hpt
    rw [Nat.mul_div_cancel_left v hp.pos]
    have : p * v < p * p^2 := by
      calc p * v < p^3 := h3
        _ = p * p^2 := by ring
    exact (Nat.mul_lt_mul_left hp.pos).mp this
  calc S.card ≤ D1 * T.card := h1
    _ ≤ D1 * (D2 * G.card) := Nat.mul_le_mul_left D1 h2
    _ ≤ D1 * (D2 * K.card) :=
        Nat.mul_le_mul_left D1 (Nat.mul_le_mul_left D2 (card_le_card sub))
    _ = (D1 * D2) * K.card := by ring

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2
