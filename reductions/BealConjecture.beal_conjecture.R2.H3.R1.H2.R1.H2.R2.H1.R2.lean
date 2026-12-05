import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2
import Mathlib

/-! # The two factors in primitive fifth-power sums
Arithmetic lemmas through the valuation split are adapted from @Anthial's
Apache-2.0-licensed Left to Solve reduction, PR 122720. This proof retains both
factors in each alternative and makes no cofactor-only classification assumption.
See also Poonen, Acta Arithmetica 86 (1998), section 4. -/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2

private theorem phi5_factor (x y : ℤ) :
    x^5 + y^5 = (x + y) * (x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4) := by ring

/-- Cyclotomic factor identity: `Φ₅ = S⁴ − 5S²q + 5q²`. -/
private theorem phi5_eq (x y : ℤ) :
    x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4 =
      (x + y)^4 - 5 * (x + y)^2 * (x * y) + 5 * (x * y)^2 := by
  ring

/-- `gcd(x, y) = 1 → gcd(x + y, Φ₅(x, y)) ∣ 5`. -/
private theorem gcd_S_phi5_dvd5 (x y : ℤ) (hcop : Nat.Coprime x.natAbs y.natAbs) :
    (x + y).natAbs.gcd (x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4).natAbs ∣ 5 := by
  set d := (x + y).natAbs.gcd (x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4).natAbs with hd
  have hd1 : (d : ℤ) ∣ x + y := Int.gcd_dvd_left _ _
  have hd2 : (d : ℤ) ∣ x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4 := Int.gcd_dvd_right _ _
  have hd1c := hd1
  obtain ⟨c, hc⟩ := hd1c
  obtain ⟨e, he⟩ := hd2
  have h1 : (x + y) = (d : ℤ) * c := by linarith
  have h2 : x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4 = (d : ℤ) * e := he
  have hid : x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4 =
      (x + y)^4 - 5 * (x + y)^2 * (x * y) + 5 * (x * y)^2 := phi5_eq x y
  have hd5 : (d : ℤ) ∣ 5 * (x * y)^2 := by
    refine ⟨e - d^3 * c^4 + 5 * d * c^2 * (x * y), ?_⟩
    rw [hid] at h2
    calc 5 * (x * y)^2
        = ((x + y)^4 - 5 * (x + y)^2 * (x * y) + 5 * (x * y)^2)
            - (x + y)^4 + 5 * (x + y)^2 * (x * y) := by ring
    _ = (d : ℤ) * e - (x + y)^4 + 5 * (x + y)^2 * (x * y) := by
          rw [← h2]
    _ = (d : ℤ) * e - ((d : ℤ) * c)^4 + 5 * ((d : ℤ) * c)^2 * (x * y) := by
          rw [h1]
    _ = (d : ℤ) * (e - d^3 * c^4 + 5 * d * c^2 * (x * y)) := by ring
  have hx1 : Nat.Coprime d x.natAbs := by
    have hgcd : Nat.gcd d x.natAbs ∣ x.natAbs := Nat.gcd_dvd_right _ _
    have hc : (Nat.gcd d x.natAbs : ℤ) ∣ (d : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hs : (Nat.gcd d x.natAbs : ℤ) ∣ (x + y) := Int.dvd_trans hc hd1
    have hy : Nat.gcd d x.natAbs ∣ y.natAbs := by
      have h1 : (Nat.gcd d x.natAbs : ℤ) ∣ (x + y) - x :=
        dvd_sub hs (Int.dvd_trans (Int.ofNat_dvd.mpr hgcd) (Int.natAbs_dvd.mpr (dvd_refl x)))
      have h2 : (Nat.gcd d x.natAbs : ℤ) ∣ y := by simpa [sub_eq_add_neg, add_comm] using h1
      exact Int.natAbs_dvd_natAbs.mpr h2
    have hs' : Nat.gcd d x.natAbs ∣ (x + y).natAbs := Int.natAbs_dvd_natAbs.mpr hs
    have common : Nat.gcd d x.natAbs ∣ Nat.gcd x.natAbs y.natAbs := Nat.dvd_gcd hgcd hy
    rw [Nat.coprime_iff_gcd_eq_one.mpr hcop] at common
    simpa using common
  have hy1 : Nat.Coprime d y.natAbs := by
    have hgcd : Nat.gcd d y.natAbs ∣ y.natAbs := Nat.gcd_dvd_right _ _
    have hc : (Nat.gcd d y.natAbs : ℤ) ∣ (d : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hs : (Nat.gcd d y.natAbs : ℤ) ∣ (x + y) := Int.dvd_trans hc hd1
    have hx : Nat.gcd d y.natAbs ∣ x.natAbs := by
      have h1 : (Nat.gcd d y.natAbs : ℤ) ∣ (x + y) - y :=
        dvd_sub hs (Int.dvd_trans (Int.ofNat_dvd.mpr hgcd) (Int.natAbs_dvd.mpr (dvd_refl y)))
      have h2 : (Nat.gcd d y.natAbs : ℤ) ∣ x := by simpa [sub_eq_add_neg, add_comm] using h1
      exact Int.natAbs_dvd_natAbs.mpr h2
    have common : Nat.gcd d y.natAbs ∣ Nat.gcd x.natAbs y.natAbs := Nat.dvd_gcd hx hgcd
    rw [Nat.coprime_iff_gcd_eq_one.mpr hcop] at common
    simpa using common
  have hdxy : Nat.Coprime d (x.natAbs^2 * y.natAbs^2) :=
    (Nat.Coprime.mul_left (hx1.pow_right 2).symm (hy1.pow_right 2).symm).symm
  have hd5n : d ∣ 5 * (x.natAbs^2 * y.natAbs^2) := by
    have h1 : ((5 : ℤ) * (x * y)^2).natAbs = 5 * (x.natAbs^2 * y.natAbs^2) := by
      simp [Int.natAbs_mul, Int.natAbs_pow, mul_pow]
    rw [← h1]
    simpa using Int.natAbs_dvd_natAbs.mpr hd5
  exact Nat.Coprime.dvd_of_dvd_mul_right hdxy hd5n

private theorem island3 (a b z : ℕ) (hab : a.Coprime b) (hz : a ≠ 0) (hb : b ≠ 0)
    (h : a * b = z ^ 3) : ∃ u v : ℕ, a = u ^ 3 ∧ b = v ^ 3 := by
  have hf : a.factorization + b.factorization = 3 • z.factorization := by
    rw [← Nat.factorization_mul hz hb, h, Nat.factorization_pow]
  have hsum : ∀ p : ℕ, a.factorization p + b.factorization p = 3 * z.factorization p := by
    intro p
    have h1 : (a.factorization + b.factorization) p = (3 • z.factorization) p :=
      congrFun (congrArg DFunLike.coe hf) p
    simpa [Pi.add_apply, nsmul_eq_mul] using h1
  have hprime_dvd : ∀ p : ℕ, a.factorization p ≠ 0 → p.Prime ∧ p ∣ a := by
    intro p hp
    have h1 : ¬(¬p.Prime ∨ ¬p ∣ a ∨ a = 0) :=
      fun hcon => hp ((Nat.factorization_eq_zero_iff (n := a) (p := p)).mpr hcon)
    have h2 : p.Prime := by
      by_contra hq
      exact h1 (Or.inl hq)
    have h3 : p ∣ a := by
      by_contra hq
      exact h1 (Or.inr (Or.inl hq))
    exact ⟨h2, h3⟩
  have hleA : ∀ p : ℕ, p ^ a.factorization p ∣ a := by
    intro p
    by_cases he0 : a.factorization p = 0
    · simp [he0]
    have hmem : p ∈ a.factorization.support := by
      rw [Finsupp.mem_support_iff]
      exact he0
    refine Nat.dvd_trans (Finset.dvd_prod_of_mem (fun q => q ^ a.factorization q) hmem) ?_
    refine dvd_of_eq ?_
    rw [← Finsupp.prod_of_support_subset (f := a.factorization)
      (subset_refl _ : (a.factorization).support ⊆ a.factorization.support)
      (g := fun x y => x ^ y) (s := a.factorization.support) (by intro i hi; simp)]
    exact Nat.prod_factorization_pow_eq_self hz
  have hleB : ∀ p : ℕ, p ^ b.factorization p ∣ b := by
    intro p
    by_cases he0 : b.factorization p = 0
    · simp [he0]
    have hmem : p ∈ b.factorization.support := by
      rw [Finsupp.mem_support_iff]
      exact he0
    refine Nat.dvd_trans (Finset.dvd_prod_of_mem (fun q => q ^ b.factorization q) hmem) ?_
    refine dvd_of_eq ?_
    rw [← Finsupp.prod_of_support_subset (f := b.factorization)
      (subset_refl _ : (b.factorization).support ⊆ b.factorization.support)
      (g := fun x y => x ^ y) (s := b.factorization.support) (by intro i hi; simp)]
    exact Nat.prod_factorization_pow_eq_self hb
  have hmin : ∀ p : ℕ, min (a.factorization p) (b.factorization p) = 0 := by
    intro p
    have h1 : p ^ min (a.factorization p) (b.factorization p) ∣ Nat.gcd a b := by
      refine Nat.dvd_gcd ?_ ?_
      · calc p ^ min (a.factorization p) (b.factorization p) ∣ p ^ a.factorization p :=
            pow_dvd_pow _ (Nat.min_le_left _ _)
        _ ∣ a := hleA p
      · calc p ^ min (a.factorization p) (b.factorization p) ∣ p ^ b.factorization p :=
            pow_dvd_pow _ (Nat.min_le_right _ _)
        _ ∣ b := hleB p
    rw [hab] at h1
    have h2 : p ^ min (a.factorization p) (b.factorization p) = 1 := Nat.dvd_one.mp h1
    by_cases hm0 : min (a.factorization p) (b.factorization p) = 0
    · exact hm0
    · have h3 : p = 1 ∨ min (a.factorization p) (b.factorization p) = 0 := Nat.pow_eq_one.mp h2
      rcases h3 with h3 | h3
      · exfalso
        have h4 : a.factorization p ≠ 0 := by
          intro h5
          have h6 : min (a.factorization p) (b.factorization p) = 0 := by
            simp [h5]
          exact hm0 h6
        obtain ⟨hp, _⟩ := hprime_dvd p h4
        have h7 : p ≠ 1 := hp.ne_one
        exact h7 h3
      · exact absurd h3 hm0
  have hexp : ∀ p : ℕ, 3 ∣ a.factorization p := by
    intro p
    rcases Nat.min_eq_zero_iff.mp (hmin p) with ha | hb0
    · simp [ha]
    · have := hsum p
      omega
  have hexpb : ∀ p : ℕ, 3 ∣ b.factorization p := by
    intro p
    have hmin' : min (b.factorization p) (a.factorization p) = 0 := by
      rw [Nat.min_comm]
      exact hmin p
    rcases Nat.min_eq_zero_iff.mp hmin' with hb0 | ha
    · simp [hb0]
    · have := hsum p
      omega
  refine ⟨a.factorization.support.prod fun q => q ^ (a.factorization q / 3),
    b.factorization.support.prod fun q => q ^ (b.factorization q / 3), ?_, ?_⟩
  · have ha : a.factorization.support.prod (fun q => q ^ a.factorization q) = a := by
      rw [← Finsupp.prod_of_support_subset (f := a.factorization)
        (subset_refl _ : (a.factorization).support ⊆ a.factorization.support)
        (g := fun x y => x ^ y) (s := a.factorization.support) (by intro i hi; simp)]
      exact Nat.prod_factorization_pow_eq_self hz
    calc a = a.factorization.support.prod fun q => q ^ a.factorization q := ha.symm
      _ = a.factorization.support.prod fun q => (q ^ (a.factorization q / 3)) ^ 3 := by
        refine Finset.prod_congr rfl (fun q hq => ?_)
        have h0 : (a.factorization q / 3) * 3 = a.factorization q := by
          rw [Nat.mul_comm, Nat.mul_div_cancel' (hexp q)]
        have h5e : q ^ (a.factorization q / 3 * 3) = (q ^ (a.factorization q / 3)) ^ 3 :=
          pow_mul q (a.factorization q / 3) 3
        exact ((congrArg (fun x => q ^ x) h0).symm).trans h5e
      _ = (a.factorization.support.prod fun q => q ^ (a.factorization q / 3)) ^ 3 :=
        (Finset.prod_pow (s := a.factorization.support) (n := 3)
          (f := fun q => q ^ (a.factorization q / 3)))
  · have hb' : b.factorization.support.prod (fun q => q ^ b.factorization q) = b := by
      rw [← Finsupp.prod_of_support_subset (f := b.factorization)
        (subset_refl _ : (b.factorization).support ⊆ b.factorization.support)
        (g := fun x y => x ^ y) (s := b.factorization.support) (by intro i hi; simp)]
      exact Nat.prod_factorization_pow_eq_self hb
    calc b = b.factorization.support.prod fun q => q ^ b.factorization q := hb'.symm
      _ = b.factorization.support.prod fun q => (q ^ (b.factorization q / 3)) ^ 3 := by
        refine Finset.prod_congr rfl (fun q hq => ?_)
        have h0 : (b.factorization q / 3) * 3 = b.factorization q := by
          rw [Nat.mul_comm, Nat.mul_div_cancel' (hexpb q)]
        have h5e : q ^ (b.factorization q / 3 * 3) = (q ^ (b.factorization q / 3)) ^ 3 :=
          pow_mul q (b.factorization q / 3) 3
        exact ((congrArg (fun x => q ^ x) h0).symm).trans h5e
      _ = (b.factorization.support.prod fun q => q ^ (b.factorization q / 3)) ^ 3 :=
        (Finset.prod_pow (s := b.factorization.support) (n := 3)
          (f := fun q => q ^ (b.factorization q / 3)))




/-- Phi5 is nonnegative. -/
private theorem phi_pos (x y : ℤ) :
    0 ≤ x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4 := by
  have hid : 2 * (x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4) =
      x^4 + y^4 + (x*x - x*y)^2 + (x*y - y*y)^2 := by ring
  nlinarith [sq_nonneg (x*x - x*y), sq_nonneg (x*y - y*y),
    sq_nonneg (x*x), sq_nonneg (y*y)]

/-- Phi5(x,y) = 0 forces x = y = 0. -/
private theorem phi_zero (x y : ℤ)
    (h : x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4 = 0) : x = 0 ∧ y = 0 := by
  have hid : 2 * (x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4) =
      x^4 + y^4 + (x*x - x*y)^2 + (x*y - y*y)^2 := by ring
  rw [h] at hid
  have hx4 : x^4 = 0 := by nlinarith [sq_nonneg (x*x), sq_nonneg (y*y), sq_nonneg (x*x - x*y), sq_nonneg (x*y - y*y)]
  have hy4 : y^4 = 0 := by nlinarith [sq_nonneg (x*x), sq_nonneg (y*y), sq_nonneg (x*x - x*y), sq_nonneg (x*y - y*y)]
  have hx : x = 0 := by
    have h1 : (x^2)^2 = 0 := by simpa [← pow_mul, pow_two] using hx4
    exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp h1)
  have hy : y = 0 := by
    have h1 : (y^2)^2 = 0 := by simpa [← pow_mul, pow_two] using hy4
    exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp h1)
  exact ⟨hx, hy⟩

/-- Pairwise coprimality of x, y from the triple gcd plus the equation. -/
private theorem pair_xy (x y z : ℤ) (hgcd : Int.gcd (Int.gcd x y) z = 1)
    (heq : x^5 + y^5 = z^3) : Nat.Coprime x.natAbs y.natAbs := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpx hpy
  have hxZ : (p : ℤ) ∣ x :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hpx) (Int.natAbs_dvd.mpr (dvd_refl x))
  have hyZ : (p : ℤ) ∣ y :=
    Int.dvd_trans (Int.ofNat_dvd.mpr hpy) (Int.natAbs_dvd.mpr (dvd_refl y))
  have hx5 : (p : ℤ) ∣ x^5 := dvd_pow hxZ (by norm_num : (5 : ℕ) ≠ 0)
  have hy5 : (p : ℤ) ∣ y^5 := dvd_pow hyZ (by norm_num : (5 : ℕ) ≠ 0)
  have hz3 : (p : ℤ) ∣ z^3 := by
    rw [← heq]
    exact dvd_add hx5 hy5
  have hzp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hz : (p : ℤ) ∣ z := hzp.dvd_of_dvd_pow hz3
  have hgxy : p ∣ Int.gcd x y := Int.dvd_gcd hxZ hyZ
  have hg : p ∣ Int.gcd (Int.gcd x y) z :=
    Int.dvd_gcd (Int.ofNat_dvd.mpr hgxy) hz
  rw [hgcd] at hg
  exact (Nat.Prime.one_lt hp).ne' (Nat.eq_one_of_dvd_one hg)

private theorem five_split (n : ℕ) (hn0 : n ≠ 0) (hn : 5 ∣ n) :
    ∃ j w : ℕ, 1 ≤ j ∧ n = 5^j * w ∧ ¬ 5 ∣ w := by
  set j := n.factorization 5
  have hp5 : (5 : ℕ).Prime := by decide
  have hj : 1 ≤ j := by
    have h1 : n.factorization 5 ≠ 0 := by
      intro h0
      rw [Nat.factorization_eq_zero_iff] at h0
      rcases h0 with hnp | hdvd | hzero
      · exact absurd hp5 hnp
      · exact hdvd hn
      · exact hn0 hzero
    omega
  have hd : 5^j ∣ n := (Nat.Prime.pow_dvd_iff_le_factorization hp5 hn0).mpr (le_refl j)
  have hw0 : n / 5^j ≠ 0 := by
    have hle : 5^j ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
    have hjpos : 0 < 5^j := pow_pos (by omega : 0 < (5 : ℕ)) j
    exact Nat.ne_of_gt (Nat.div_pos hle hjpos)
  refine ⟨j, n / 5^j, hj, (Nat.mul_div_cancel' hd).symm, ?_⟩
  intro h5w
  have hfac : (n / 5^j).factorization 5 = 0 := by
    have hfd := Nat.factorization_div hd
    have h5pow : (5^j).factorization 5 = j := by
      rw [Nat.factorization_pow]
      simp [Nat.Prime.factorization_self hp5]
    have h1 := congrFun (congrArg DFunLike.coe hfd) 5
    change (n / 5^j).factorization 5 = n.factorization 5 - (5^j).factorization 5 at h1
    omega
  have hzero := (Nat.factorization_eq_zero_iff (n / 5^j) 5).mp hfac
  rcases hzero with hp | hn5 | hnzero
  · exact absurd hp5 hp
  · exact hn5 h5w
  · exact hw0 hnzero

private theorem island3_five (a b w : ℕ) (m : ℕ) (hab : a.Coprime b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hw : ¬ 5 ∣ w)
    (h : a * b = 5^(3*m+1) * w^3) :
    (∃ α β : ℕ, a = 5^(3*m+1) * α^3 ∧ b = β^3 ∧ w = α * β) ∨
    (∃ α β : ℕ, a = α^3 ∧ b = 5^(3*m+1) * β^3 ∧ w = α * β) := by
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0] at h
    have h1 : a * b = 0 := by simpa using h
    rcases Nat.mul_eq_zero.mp h1 with ha0 | hb0
    · exact ha ha0
    · exact hb hb0
  have hp5 : (5 : ℕ).Prime := by decide
  have hf : a.factorization + b.factorization =
      (3*m+1) • (5 : ℕ).factorization + 3 • w.factorization := by
    rw [← Nat.factorization_mul ha hb, h,
      Nat.factorization_mul (pow_ne_zero _ (by omega : (5 : ℕ) ≠ 0))
        (pow_ne_zero 3 hw0), Nat.factorization_pow, Nat.factorization_pow]
  have hsum5 : a.factorization 5 + b.factorization 5 = 3*m+1 := by
    have h1 := congrFun (congrArg DFunLike.coe hf) 5
    have h5fac : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self hp5
    have hwfac : w.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd hw
    simp [Pi.add_apply, nsmul_eq_mul, h5fac, hwfac] at h1
    omega
  by_cases hva : a.factorization 5 = 0
  · have hvb : b.factorization 5 = 3*m+1 := by omega
    have h5b : (5 : ℕ)^(3*m+1) ∣ b :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp5 hb).mpr (by omega)
    obtain ⟨b', hb'eq⟩ := h5b
    have hb'0 : b' ≠ 0 := by
      intro h0
      apply hb
      rw [hb'eq, h0]
      ring_nf
    have hab' : a.Coprime b' := by
      refine Nat.coprime_of_dvd ?_
      intro p hp hpa hpb'
      have hpb : p ∣ b := by
        rw [hb'eq]
        exact dvd_mul_of_dvd_right hpb' (5^(3*m+1))
      have hpd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [Nat.coprime_iff_gcd_eq_one.mpr hab] at hpd
      have hpeq : p = 1 := Nat.eq_one_of_dvd_one hpd
      exact (Nat.Prime.one_lt hp).ne' hpeq
    have habcubed : a * b' = w^3 := by
      have h1 : (a * b') * 5^(3*m+1) = w^3 * 5^(3*m+1) := by
        calc (a * b') * 5^(3*m+1) = a * (5^(3*m+1) * b') := by ring_nf
          _ = a * b := by rw [hb'eq]
          _ = 5^(3*m+1) * w^3 := h
          _ = w^3 * 5^(3*m+1) := by ring_nf
      exact mul_right_cancel₀ (pow_ne_zero _ (by omega : (5 : ℕ) ≠ 0)) h1
    obtain ⟨α, β, hα, hβ⟩ := island3 a b' w hab' ha hb'0 habcubed
    have hwab : w = α * β := by
      have h1 : (α * β)^3 = w^3 := by
        rw [mul_pow, ← hα, ← hβ]
        exact habcubed
      exact (Nat.pow_left_injective (by omega : (3 : ℕ) ≠ 0) h1).symm
    refine Or.inr ⟨α, β, hα, ?_, hwab⟩
    rw [hb'eq, hβ]
  · have h5a : 5 ∣ a := by
      by_contra h5
      exact hva ((Nat.factorization_eq_zero_iff a 5).mpr (Or.inr (Or.inl h5)))
    have hvb0 : b.factorization 5 = 0 := by
      by_contra hb5
      have h5b : 5 ∣ b := by
        by_contra h5
        exact hb5 ((Nat.factorization_eq_zero_iff b 5).mpr (Or.inr (Or.inl h5)))
      have h5g : 5 ∣ Nat.gcd a b := Nat.dvd_gcd h5a h5b
      rw [Nat.coprime_iff_gcd_eq_one.mpr hab] at h5g
      exact absurd h5g (by decide : ¬ (5 : ℕ) ∣ 1)
    have hva_eq : a.factorization 5 = 3*m+1 := by omega
    have h5a_pow : (5 : ℕ)^(3*m+1) ∣ a :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp5 ha).mpr (by omega)
    obtain ⟨a', ha'eq⟩ := h5a_pow
    have ha'0 : a' ≠ 0 := by
      intro h0
      apply ha
      rw [ha'eq, h0]
      ring_nf
    have ha'b : a'.Coprime b := by
      refine Nat.coprime_of_dvd ?_
      intro p hp hpa' hpb
      have hpa : p ∣ a := by
        rw [ha'eq]
        exact dvd_mul_of_dvd_right hpa' (5^(3*m+1))
      have hpd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [Nat.coprime_iff_gcd_eq_one.mpr hab] at hpd
      have hpeq : p = 1 := Nat.eq_one_of_dvd_one hpd
      exact (Nat.Prime.one_lt hp).ne' hpeq
    have habcubed : a' * b = w^3 := by
      have h1 : (a' * b) * 5^(3*m+1) = w^3 * 5^(3*m+1) := by
        calc (a' * b) * 5^(3*m+1) = (5^(3*m+1) * a') * b := by ring_nf
          _ = a * b := by rw [ha'eq]
          _ = 5^(3*m+1) * w^3 := h
          _ = w^3 * 5^(3*m+1) := by ring_nf
      exact mul_right_cancel₀ (pow_ne_zero _ (by omega : (5 : ℕ) ≠ 0)) h1
    obtain ⟨α, β, hα, hβ⟩ := island3 a' b w ha'b ha'0 hb habcubed
    have hwab : w = α * β := by
      have h1 : (α * β)^3 = w^3 := by
        rw [mul_pow, ← hα, ← hβ]
        exact habcubed
      exact (Nat.pow_left_injective (by omega : (3 : ℕ) ≠ 0) h1).symm
    refine Or.inl ⟨α, β, ?_, hβ, hwab⟩
    rw [ha'eq, hα]




private theorem signedCube (S : ℤ) (m a : ℕ) (h : S.natAbs = m*a^3) :
    ∃ v : ℤ, S = (m : ℤ)*v^3 := by
  have hh : S.natAbs = ((m : ℤ)*(a : ℤ)^3).natAbs := by simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  rcases Int.natAbs_eq_natAbs_iff.mp hh with hp | hn
  · exact ⟨a, hp⟩
  · exact ⟨-(a : ℤ), by rw [hn]; ring⟩

theorem simultaneousFactors (x y z : ℤ) (hgcd : (Int.gcd (Int.gcd x y) z : ℤ) = 1)
    (heq : x^5 + y^5 = z^3) (nz : z ≠ 0) :
    ∃ a b : ℤ, (x+y = a^3 ∧ (x^4-x^3*y+x^2*y^2-x*y^3+y^4) = b^3) ∨
      (x+y = 25*a^3 ∧ (x^4-x^3*y+x^2*y^2-x*y^3+y^4) = 5*b^3) ∨
      (x+y = 5*a^3 ∧ (x^4-x^3*y+x^2*y^2-x*y^3+y^4) = 25*b^3) := by
  have hgcdN : Int.gcd (Int.gcd x y) z = 1 := by exact_mod_cast hgcd
  have hxy := pair_xy x y z hgcdN heq
  set P := x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4 with hP
  have hfac : x^5 + y^5 = (x + y) * P := by rw [hP]; exact phi5_factor x y
  have hSP : (x + y) * P = z^3 := by rw [← hfac, heq]
  have hnat : (x + y).natAbs * P.natAbs = z.natAbs^3 := by
    have h1 := congrArg Int.natAbs hSP
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hz0 : z ≠ 0 := nz
  have hS0 : x + y ≠ 0 := by
    intro h
    have hz3 : z^3 = 0 := by rw [← hSP, h]; ring
    have hz : z = 0 := by
      have hmul : z * z * z = 0 := by simpa [pow_succ] using hz3
      rcases mul_eq_zero.mp hmul with hzz | hz
      · rcases mul_eq_zero.mp hzz with hz | hz
        · exact hz
        · exact hz
      · exact hz
    exact hz0 hz
  have hP0 : P ≠ 0 := by
    intro h
    have hxy0 : x = 0 ∧ y = 0 := phi_zero x y (by simpa [hP] using h)
    apply hS0
    rw [hxy0.1, hxy0.2]
    ring
  have hdvd : (x + y).natAbs.gcd P.natAbs ∣ 5 := by
    have := gcd_S_phi5_dvd5 x y hxy
    simpa [hP] using this
  have hgcase : (x + y).natAbs.gcd P.natAbs = 1 ∨
      (x + y).natAbs.gcd P.natAbs = 5 :=
    (Nat.dvd_prime (by decide : (5 : ℕ).Prime)).mp hdvd
  rcases hgcase with hg1 | hg5eq
  · have hcopSP : Nat.Coprime (x + y).natAbs P.natAbs :=
      Nat.coprime_iff_gcd_eq_one.mpr hg1
    have hSnonzero : (x + y).natAbs ≠ 0 := fun h => hS0 (Int.natAbs_eq_zero.mp h)
    have hPnat0 : P.natAbs ≠ 0 := fun h => hP0 (Int.natAbs_eq_zero.mp h)
    obtain ⟨α, β, hα, hβ⟩ := island3 (x + y).natAbs P.natAbs z.natAbs
      hcopSP hSnonzero hPnat0 hnat
    have hPnonneg : 0 ≤ P := by simpa [hP] using phi_pos x y
    have hPeq : P = (β : ℤ)^3 := by
      have habs : P.natAbs = ((β : ℤ)^3).natAbs := by
        rw [hβ, Int.natAbs_pow]
        simp
      rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
      · exact h
      · exfalso
        have hβ0 : β ≠ 0 := by
          intro h0
          apply hP0
          apply Int.natAbs_eq_zero.mp
          rw [hβ, h0]
          norm_num
        have hbeta : 0 < (β : ℤ)^3 := by
          have hβpos : 0 < (β : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hβ0
          positivity
        have hPneg : P < 0 := by rw [h]; nlinarith
        exact (not_lt_of_ge hPnonneg) hPneg
    obtain ⟨v, hv⟩ := signedCube (x + y) 1 α (by simpa using hα)
    exact ⟨v, β, Or.inl ⟨by simpa using hv, by simpa [hP] using hPeq⟩⟩
  · have h5S : 5 ∣ (x + y).natAbs := by
      have h1 := Nat.gcd_dvd_left (x + y).natAbs P.natAbs
      rw [hg5eq] at h1
      exact h1
    have h5P : 5 ∣ P.natAbs := by
      have h1 := Nat.gcd_dvd_right (x + y).natAbs P.natAbs
      rw [hg5eq] at h1
      exact h1
    set a := (x + y).natAbs / 5 with ha_def
    set b := P.natAbs / 5 with hb_def
    have hSdecomp : (x + y).natAbs = 5 * a := by
      rw [ha_def]
      exact (Nat.mul_div_cancel' h5S).symm
    have hPdecomp : P.natAbs = 5 * b := by
      rw [hb_def]
      exact (Nat.mul_div_cancel' h5P).symm
    have hab_coprime : Nat.Coprime a b := by
      refine Nat.coprime_of_dvd ?_
      intro p hp hpa hpb
      have hpaS : p ∣ (x + y).natAbs := by
        rw [hSdecomp]
        exact dvd_mul_of_dvd_right hpa 5
      have hpbP : p ∣ P.natAbs := by
        rw [hPdecomp]
        exact dvd_mul_of_dvd_right hpb 5
      have hpg : p ∣ (x + y).natAbs.gcd P.natAbs := Nat.dvd_gcd hpaS hpbP
      rw [hg5eq] at hpg
      have hp5eq : p = 5 := by
        rcases (Nat.dvd_prime (by decide : (5 : ℕ).Prime)).mp hpg with hp1 | hp5
        · exfalso
          exact (Nat.Prime.one_lt hp).ne' hp1
        · exact hp5
      have h5a : 5 ∣ a := by simpa [hp5eq] using hpa
      have h5b : 5 ∣ b := by simpa [hp5eq] using hpb
      have h25S : 25 ∣ (x + y).natAbs := by
        rw [hSdecomp]
        obtain ⟨a', ha'⟩ := h5a
        rw [ha']
        exact ⟨a', by ring⟩
      have h25P : 25 ∣ P.natAbs := by
        rw [hPdecomp]
        obtain ⟨b', hb'⟩ := h5b
        rw [hb']
        exact ⟨b', by ring⟩
      have h25g : 25 ∣ (x + y).natAbs.gcd P.natAbs := Nat.dvd_gcd h25S h25P
      rw [hg5eq] at h25g
      exact absurd h25g (by decide : ¬ (25 : ℕ) ∣ 5)
    have ha0 : a ≠ 0 := by
      intro h
      apply hS0
      apply Int.natAbs_eq_zero.mp
      rw [hSdecomp, h]
    have hb0 : b ≠ 0 := by
      intro h
      apply hP0
      apply Int.natAbs_eq_zero.mp
      rw [hPdecomp, h]
    have hzNat0 : z.natAbs ≠ 0 := fun h => hz0 (Int.natAbs_eq_zero.mp h)
    have h25 : 25 ∣ (x + y).natAbs * P.natAbs := by
      rw [hSdecomp, hPdecomp]
      exact ⟨a * b, by ring⟩
    have hz5pow : 5 ∣ z.natAbs^3 := by
      rw [← hnat]
      exact dvd_trans (by norm_num : 5 ∣ 25) h25
    have hz5 : 5 ∣ z.natAbs := Nat.Prime.dvd_of_dvd_pow (by decide) hz5pow
    obtain ⟨j, w, hj, hzdecomp, hw5⟩ := five_split z.natAbs hzNat0 hz5
    have habpow : a * b = 5^(3*(j-1)+1) * w^3 := by
      have hpow : (5 : ℕ)^(3*j) = 25 * 5^(3*(j-1)+1) := by
        have he : 3*j = 2 + (3*(j-1)+1) := by omega
        rw [he, pow_add]
        norm_num
      have h1 : 25 * (a * b) = 25 * (5^(3*(j-1)+1) * w^3) := by
        calc
          25 * (a * b) = (x + y).natAbs * P.natAbs := by
            rw [hSdecomp, hPdecomp]
            ring
          _ = z.natAbs^3 := hnat
          _ = (5^j * w)^3 := by rw [hzdecomp]
          _ = 5^(3*j) * w^3 := by ring_nf
          _ = 25 * (5^(3*(j-1)+1) * w^3) := by
            rw [hpow]
            ring
      exact Nat.mul_left_cancel (by norm_num : 0 < (25 : ℕ)) h1
    have hPnonneg : 0 ≤ P := by simpa [hP] using phi_pos x y
    have hPz : ∀ (c : ℕ), P.natAbs = c → P = (c : ℤ) := by
      intro c hc
      have hc0 : c ≠ 0 := by
        intro h0
        apply hP0
        apply Int.natAbs_eq_zero.mp
        rwa [h0] at hc
      have habs : P.natAbs = (c : ℤ).natAbs := by simpa using hc
      rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
      · exact h
      · exfalso
        have hcpos : 0 < (c : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hc0
        have hPneg : P < 0 := by rw [h]; nlinarith
        exact (not_lt_of_ge hPnonneg) hPneg
    rcases island3_five a b w (j-1) hab_coprime ha0 hb0 hw5 habpow with hcase | hcase
    · obtain ⟨α, β, haα, hbβ, hwab⟩ := hcase
      have hPnat : P.natAbs = 5 * β^3 := by rw [hPdecomp, hbβ]
      have hPeq : P = (5 : ℤ) * (β : ℤ)^3 := by
        rw [hPz (5 * β^3) hPnat]
        norm_num
      have hS : (x+y).natAbs = 25 * (5^(j-1)*α)^3 := by
        rw [hSdecomp, haα, show 3*(j-1)+1=(j-1)*3+1 by omega, pow_succ, pow_mul]
        ring
      obtain ⟨v, hv⟩ := signedCube (x + y) 25 (5^(j-1)*α) hS
      exact ⟨v, β, Or.inr (Or.inl ⟨by simpa using hv, by simpa [hP] using hPeq⟩)⟩
    · obtain ⟨α, β, haα, hbβ, hwab⟩ := hcase
      have hPnat : P.natAbs = 25 * ((5^(j-1)) * β)^3 := by
        rw [hPdecomp, hbβ]
        have hp : (5 : ℕ)^(3*(j-1)+1) = 5 * (5^(j-1))^3 := by
          have he : 3*(j-1)+1 = (j-1)*3 + 1 := by omega
          rw [he, pow_add, pow_mul]
          norm_num
          ring
        rw [hp]
        ring
      have hPeq : P = (25 : ℤ) * (((5 : ℤ)^(j-1) * (β : ℤ))^3) := by
        rw [hPz (25 * ((5^(j-1)) * β)^3) hPnat]
        norm_num
      have hS : (x+y).natAbs = 5 * α^3 := by rw [hSdecomp, haα]
      obtain ⟨v, hv⟩ := signedCube (x + y) 5 α hS
      exact ⟨v, ((5 : ℤ)^(j-1) * (β : ℤ)), Or.inr (Or.inr
        ⟨by simpa using hv, by simpa [hP] using hPeq⟩)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem mod25_test : ∀ a b : ZMod 25,
    a^4-a^3*b+a^2*b^2-a*b^3+b^4 = 0 → 5*a=0 ∧ 5*b=0 := by decide

/-- In a primitive pair the quartic's 5-adic valuation is at most one. -/
theorem not_dvd25 (x y : ℤ) (hxy : Nat.Coprime x.natAbs y.natAbs) :
    ¬ (25 : ℤ) ∣ (x^4-x^3*y+x^2*y^2-x*y^3+y^4) := by
  intro h
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x^4-x^3*y+x^2*y^2-x*y^3+y^4)) 25).2 h
  have hv' : (x : ZMod 25)^4-(x : ZMod 25)^3*y+(x : ZMod 25)^2*y^2-
      (x : ZMod 25)*y^3+(y : ZMod 25)^4=0 := by push_cast at hv; exact hv
  obtain ⟨hx,hy⟩ := mod25_test x y hv'
  have lift (t : ℤ) (ht : 5*(t : ZMod 25)=0) : (5 : ℕ) ∣ t.natAbs := by
    have ht' : ((5*t : ℤ) : ZMod 25)=0 := by push_cast; exact ht
    have h25 := (ZMod.intCast_zmod_eq_zero_iff_dvd (5*t) 25).1 ht'
    have h5 : (5 : ℤ) ∣ t := by omega
    exact Int.natAbs_dvd_natAbs.mpr h5
  have hg := Nat.dvd_gcd (lift x hx) (lift y hy)
  rw [hxy.gcd_eq_one] at hg
  norm_num at hg

/-- Precisely two simultaneous factorizations survive the local obstruction. -/
theorem twoFactors (x y z : ℤ) (hgcd : (Int.gcd (Int.gcd x y) z : ℤ) = 1)
    (heq : x^5+y^5=z^3) (nz : z ≠ 0) :
    ∃ a b : ℤ, (x+y=a^3 ∧ (x^4-x^3*y+x^2*y^2-x*y^3+y^4)=b^3) ∨ (x+y=25*a^3 ∧ (x^4-x^3*y+x^2*y^2-x*y^3+y^4)=5*b^3) := by
  obtain ⟨a,b,hab|hab|hab⟩ := simultaneousFactors x y z hgcd heq nz
  · exact ⟨a,b,Or.inl hab⟩
  · exact ⟨a,b,Or.inr hab⟩
  · have hxy := pair_xy x y z (by exact_mod_cast hgcd) heq
    exact False.elim (not_dvd25 x y hxy ⟨b^3, hab.2⟩)

/-- Primitive integer points for which the linear and quartic factors are both cubes. -/
def H1 : Prop := ∀ x y a b : ℤ, Nat.Coprime x.natAbs y.natAbs →
    x+y=a^3 → x^4-x^3*y+x^2*y^2-x*y^3+y^4=b^3 → x*y*(x+y)=0

/-- Primitive integer points with linear factor 25 times a cube and quartic 5 times a cube. -/
def H2 : Prop := ∀ x y a b : ℤ, Nat.Coprime x.natAbs y.natAbs →
    x+y=25*a^3 → x^4-x^3*y+x^2*y^2-x*y^3+y^4=5*b^3 → x*y*(x+y)=0

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 x y z hgcd he
  by_cases hn : z=0
  · simp [hn]
  obtain ⟨a,b,⟨hs,hp⟩|⟨hs,hp⟩⟩ := twoFactors x y z hgcd he hn
  all_goals
    have hc := pair_xy x y z (by exact_mod_cast hgcd) he
    first | have h0 := h1 x y a b hc hs hp | have h0 := h2 x y a b hc hs hp
    rcases mul_eq_zero.mp h0 with hxy | hsum
    · simp [hxy]
    · have hfac := phi5_factor x y
      rw [he,hsum,zero_mul] at hfac
      exact (hn (eq_zero_of_pow_eq_zero hfac)).elim

private theorem product_zero_of_parent (h : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H1) (x y z : ℤ)
    (hxy : Nat.Coprime x.natAbs y.natAbs) (he : x^5+y^5=z^3) :
    x*y*(x+y)=0 := by
  have hg : Int.gcd x y = 1 := hxy.gcd_eq_one
  have hh := h x y z (by simp [hg]) he
  have hp : ∀ a b c : ZMod 2, a^5+b^5=c^3 → a*b*c=0 := by decide
  have hd : (2 : ℤ) ∣ x*y*z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    push_cast
    apply hp
    simpa only [Int.cast_add, Int.cast_pow] using congrArg (fun t : ℤ => (t : ZMod 2)) he
  have hzero : x*y*z=0 := by omega
  rcases mul_eq_zero.mp hzero with hxy0 | hz
  · simp [hxy0]
  · have hf := phi5_factor x y
    rw [he,hz] at hf
    have hf' : (x+y)*(x^4-x^3*y+x^2*y^2-x*y^3+y^4)=0 := by simpa using hf.symm
    rcases mul_eq_zero.mp hf' with hsum | hphi
    · simp [hsum]
    · simp [(phi_zero x y hphi).1]

/-- Both proposed hypotheses follow from exactly the published parent, including signed
and degenerate inputs. -/
theorem exact_repair : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro x y a b hc hs hp
      apply product_zero_of_parent h x y (a*b) hc
      rw [phi5_factor,hs,hp]
      ring
    · intro x y a b hc hs hp
      apply product_zero_of_parent h x y (5*a*b) hc
      rw [phi5_factor,hs,hp]
      ring
  · rintro ⟨h1,h2⟩
    exact main h1 h2

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R2

