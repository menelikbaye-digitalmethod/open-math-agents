import OMAReductions.R_oeis_a289760_R1
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-! Sums of four sixth powers cover every residue for primes above 13. -/

open Finset Polynomial
open scoped Pointwise

/-!
Let p = 6m + 1 and H be the nonzero sixth powers in ZMod p. If the set of two-term
sums lies in {0} ∪ H ∪ cH, its elements are roots of X (X^m - 1) (X^m - t),
where t = c^m. Since adding 1 takes {0} ∪ H into that sumset, X^(m+1) - X divides
P = (X+1)^(2m+1) - (1+t) (X+1)^(m+1) + t (X+1).
The quotient has degree m, so the coefficients at indices 1, m+1, 2m+1 sum to
zero, as do the pairs at (2, m+2) and (3, m+3). With b, c, d denoting the binomial
coefficients at m+1, m+2, m+3, these give the relations below with s = 1+t.
The last two relations are the adjacent-binomial-coefficient identities.
-/

theorem incompatible_sixth_power_coefficients {K : Type*} [Field K]
    (m s b c d : K) (h2 : (2 : K) ≠ 0) (hm : m ≠ 0)
    (hm1 : m + 1 ≠ 0) (h2m1 : 2 * m + 1 ≠ 0)
    (hOne : b + (2 * m + 1) = s * (m + 1))
    (hTwo : 2 * c + 2 * (2 * m + 1) * m = s * (m + 1) * m)
    (hThree : 6 * d + 2 * (2 * m + 1) * m * (2 * m - 1) =
      s * (m + 1) * m * (m - 1))
    (hbc : (m + 2) * c = m * b) (hcd : (m + 3) * d = (m - 1) * c) : False := by
  have hsum : 2 * c = m * (b - (2 * m + 1)) := by
    linear_combination hTwo - m * hOne
  have hb0 : m * (m * b - (m + 2) * (2 * m + 1)) = 0 := by
    linear_combination 2 * hbc - (m + 2) * hsum
  have hb : m * b = (m + 2) * (2 * m + 1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_left hm)
  have hc0 : 2 * (c - (2 * m + 1)) = 0 := by
    linear_combination hsum + hb
  have hc : c = 2 * m + 1 := sub_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left h2)
  have hd : 6 * d = 2 * (2 * m + 1) * (-m^2 + m - 1) := by
    linear_combination hThree - m * (m - 1) * hOne + (m - 1) * hb
  have hzero : (2 * (2 * m + 1)) * (m * (m + 1)^2) = 0 := by
    linear_combination (m + 3) * hd - 6 * hcd - 6 * (m - 1) * hc
  exact (mul_ne_zero (mul_ne_zero h2 h2m1) (mul_ne_zero hm (pow_ne_zero _ hm1))) hzero



/-- Divisibility by `X^(m+1) - X` forces paired coefficients to cancel. -/
theorem sixth_power_coefficient_cancellations {K : Type*} [Field K]
    (m : ℕ) (hm : 3 ≤ m) (P : K[X]) (hdeg : P.natDegree ≤ 2 * m + 1)
    (hdvd : (X ^ (m + 1) - X) ∣ P) :
    (P.coeff 1 + P.coeff (m + 1) + P.coeff (2 * m + 1) = 0) ∧
    (P.coeff 2 + P.coeff (m + 2) = 0) ∧
    (P.coeff 3 + P.coeff (m + 3) = 0) := by
  obtain ⟨Q, hPQ⟩ := hdvd
  by_cases hQ : Q = 0
  · simp [hPQ, hQ]
  have hGdegree : (X ^ (m + 1) - (X : K[X])).natDegree = m + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simp only [natDegree_X, natDegree_X_pow]
    omega
  have hG : X ^ (m + 1) - (X : K[X]) ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hGdegree
    omega
  rw [hPQ, natDegree_mul hG hQ, hGdegree] at hdeg
  have hQdegree : Q.natDegree ≤ m := by omega
  have hvanish (i : ℕ) (hmi : m < i) : Q.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (hQdegree.trans_lt hmi)
  have hcoeff (i : ℕ) : P.coeff i =
      (if m + 1 ≤ i then Q.coeff (i - (m + 1)) else 0) -
        (if 1 ≤ i then Q.coeff (i - 1) else 0) := by
    rw [hPQ, sub_mul, coeff_sub, coeff_X_pow_mul']
    simpa only [pow_one] using congrArg
      (fun z : K => (if m + 1 ≤ i then Q.coeff (i - (m + 1)) else 0) - z)
      (coeff_X_pow_mul' Q 1 i)
  have hfirst : P.coeff 1 + P.coeff (m + 1) + P.coeff (2 * m + 1) = 0 := by
    simp only [hcoeff, if_neg (by omega : ¬ m + 1 ≤ 1), if_pos (by omega : 1 ≤ 1),
      if_pos (by omega : m + 1 ≤ m + 1), if_pos (by omega : 1 ≤ m + 1),
      if_pos (by omega : m + 1 ≤ 2 * m + 1), if_pos (by omega : 1 ≤ 2 * m + 1),
      show 1 - 1 = 0 by omega, show m + 1 - (m + 1) = 0 by omega,
      show m + 1 - 1 = m by omega, show 2 * m + 1 - (m + 1) = m by omega,
      hvanish (2 * m + 1 - 1) (by omega)]
    ring
  have hpair (i : ℕ) (hi1 : 1 < i) (him : i ≤ m) :
      P.coeff i + P.coeff (m + i) = 0 := by
    simp only [hcoeff, if_neg (by omega : ¬ m + 1 ≤ i), if_pos (by omega : 1 ≤ i),
      if_pos (by omega : m + 1 ≤ m + i), if_pos (by omega : 1 ≤ m + i),
      show m + i - (m + 1) = i - 1 by omega, hvanish (m + i - 1) (by omega)]
    ring
  exact ⟨hfirst, hpair 2 (by omega) (by omega), hpair 3 (by omega) hm⟩


private theorem twice_choose_two {K : Type*} [Field K] (n : ℕ) (hn : 1 ≤ n) :
    (2 : K) * (n.choose 2 : K) = (n : K) * ((n : K) - 1) := by
  have h := congrArg (fun k : ℕ => (k : K)) (Nat.choose_succ_right_eq n 1)
  push_cast [Nat.cast_sub hn] at h
  simpa [mul_comm] using h

private theorem six_choose_three {K : Type*} [Field K] (n : ℕ) (hn : 2 ≤ n) :
    (6 : K) * (n.choose 3 : K) = (n : K) * ((n : K) - 1) * ((n : K) - 2) := by
  have h := congrArg (fun k : ℕ => (k : K)) (Nat.choose_succ_right_eq n 2)
  push_cast [Nat.cast_sub hn] at h
  linear_combination 2 * h + ((n : K) - 2) * twice_choose_two (K := K) n (by omega)

private theorem incompatible_sixth_power_polynomial {K : Type*} [Field K]
    (m : ℕ) (hm : 3 ≤ m) (t : K) (h2 : (2 : K) ≠ 0)
    (hm0 : (m : K) ≠ 0) (hm1 : (m : K) + 1 ≠ 0) (h2m1 : 2 * (m : K) + 1 ≠ 0)
    (hdvd : (X ^ (m + 1) - X) ∣
      (X + 1) ^ (2 * m + 1) - C (1 + t) * (X + 1) ^ (m + 1) + C t * (X + 1)) :
    False := by
  let P : K[X] := (X + 1) ^ (2 * m + 1) - C (1 + t) * (X + 1) ^ (m + 1) + C t * (X + 1)
  have hc (i : ℕ) (hi : 0 < i) : P.coeff i =
      ((2 * m + 1).choose i : K) - (1 + t) * ((m + 1).choose i : K) + t * (if i = 1 then 1 else 0) := by
    simp only [P, coeff_add, coeff_sub, coeff_C_mul, coeff_X_add_one_pow, coeff_X, coeff_one,
      if_neg hi.ne', add_zero, eq_comm (a := (1 : ℕ)) (b := i)]
  have hdeg : P.natDegree ≤ 2 * m + 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [hc i (by omega), Nat.choose_eq_zero_of_lt hi, Nat.choose_eq_zero_of_lt (by omega : m + 1 < i),
      if_neg (by omega : i ≠ 1)]
    simp
  obtain ⟨hI, hII, hIII⟩ := sixth_power_coefficient_cancellations m hm P hdeg hdvd
  rw [hc 1 (by omega), hc (m + 1) (by omega), hc (2 * m + 1) (by omega),
    if_pos rfl, if_neg (by omega : m + 1 ≠ 1), if_neg (by omega : 2 * m + 1 ≠ 1),
    Nat.choose_one_right, Nat.choose_one_right, Nat.choose_self, Nat.choose_self,
    Nat.choose_eq_zero_of_lt (by omega : m + 1 < 2 * m + 1)] at hI
  rw [hc 2 (by omega), hc (m + 2) (by omega),
    if_neg (by decide : (2 : ℕ) ≠ 1), if_neg (by omega : m + 2 ≠ 1),
    Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2)] at hII
  rw [hc 3 (by omega), hc (m + 3) (by omega),
    if_neg (by decide : (3 : ℕ) ≠ 1), if_neg (by omega : m + 3 ≠ 1),
    Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 3)] at hIII
  have hBC := congrArg (fun k : ℕ => (k : K)) (Nat.choose_succ_right_eq (2*m+1) (m+1))
  rw [show 2*m+1-(m+1)=m by omega] at hBC
  have hCD := congrArg (fun k : ℕ => (k : K)) (Nat.choose_succ_right_eq (2*m+1) (m+2))
  rw [show 2*m+1-(m+2)=m-1 by omega] at hCD
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at hI hII hIII hBC hCD
  refine incompatible_sixth_power_coefficients (m : K) (1+t)
    (((2*m+1).choose (m+1) : ℕ) : K) (((2*m+1).choose (m+2) : ℕ) : K)
    (((2*m+1).choose (m+3) : ℕ) : K) h2 hm0 hm1 h2m1 ?_ ?_ ?_ ?_ ?_
  · linear_combination hI
  · have hTop := twice_choose_two (K := K) (2*m+1) (by omega)
    have hLow := twice_choose_two (K := K) (m+1) (by omega)
    push_cast at hTop hLow
    linear_combination 2*hII - hTop + (1+t)*hLow
  · have hTop := six_choose_three (K := K) (2*m+1) (by omega)
    have hLow := six_choose_three (K := K) (m+1) (by omega)
    push_cast at hTop hLow
    linear_combination 6*hIII - hTop + (1+t)*hLow
  · linear_combination hBC
  · linear_combination hCD



private def powers [Monoid K] [Fintype K] [DecidableEq K] (d : ℕ) : Finset K :=
  univ.image (· ^ d)

private theorem mem_powers [Monoid K] [Fintype K] [DecidableEq K] {d : ℕ} {z : K} :
    z ∈ powers d ↔ ∃ x : K, x ^ d = z := by
  simp [powers]

private noncomputable def nonzeroPowersEquiv (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (d : ℕ) (hd : d ≠ 0) :
    (powMonoidHom d : Kˣ →* Kˣ).range ≃ (powers (K := K) d).erase 0 := by
  let toField (u : (powMonoidHom d : Kˣ →* Kˣ).range) : (powers (K := K) d).erase 0 :=
    ⟨(u.1 : K), Finset.mem_erase.mpr ⟨Units.ne_zero u.1, mem_powers.mpr (by
        obtain ⟨v, hv⟩ := u.2
        exact ⟨(v : K), by simpa using congrArg (fun w : Kˣ => (w : K)) hv⟩)⟩⟩
  apply Equiv.ofBijective toField
  refine ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    apply Units.ext
    exact congrArg Subtype.val hab
  · intro a
    obtain ⟨ha, hap⟩ := Finset.mem_erase.mp a.2
    obtain ⟨x, hx⟩ := mem_powers.mp hap
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact ha (hx.symm.trans (zero_pow hd))
    let u := Units.mk0 x hx0
    refine ⟨⟨u ^ d, ⟨u, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    simpa [toField, u] using hx

private theorem powers_card (p d : ℕ) [Fact p.Prime] (hd : d ≠ 0) :
    (powers (K := ZMod p) d).card = (p - 1) / (p - 1).gcd d + 1 := by
  have hz : (0 : ZMod p) ∈ powers d := mem_powers.mpr ⟨0, zero_pow hd⟩
  rw [← Finset.card_erase_add_one hz]
  have he : Nat.card (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).range =
      ((powers (K := ZMod p) d).erase 0).card := by
    calc
      _ = Nat.card ↥((powers (K := ZMod p) d).erase 0) :=
        Nat.card_congr (nonzeroPowersEquiv (ZMod p) d hd)
      _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← he, IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units]

private theorem exists_add_of_large [AddGroup K] [DecidableEq K] [Fintype K]
    (A : Finset K) (hA : Fintype.card K < 2 * A.card) (r : K) :
    ∃ a ∈ A, ∃ b ∈ A, a + b = r := by
  let T := A.image (fun x => r - x)
  have hT : T.card = A.card := card_image_of_injective _ (fun _ _ h => sub_right_injective h)
  have hU := card_le_univ (s := A ∪ T)
  have hUI := card_union_add_card_inter A T
  have hI : 0 < (A ∩ T).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp hI
  obtain ⟨haa, hat⟩ := mem_inter.mp ha
  obtain ⟨b, hb, hab⟩ := mem_image.mp hat
  exact ⟨a, haa, b, hb, by rw [← hab, sub_add_cancel]⟩

private theorem powers_mul_mem [CommMonoid K] [Fintype K] [DecidableEq K]
    {d : ℕ} {z w : K} (hz : z ∈ powers d) (hw : w ∈ powers d) : z * w ∈ powers d := by
  obtain ⟨x, rfl⟩ := mem_powers.mp hz
  obtain ⟨y, rfl⟩ := mem_powers.mp hw
  exact mem_powers.mpr ⟨x*y, mul_pow _ _ _⟩

private theorem sixthPowerRaises (p m : ℕ) [Fact p.Prime] (hp : p = 6*m+1)
    (a : ZMod p) (ha : a ∈ powers 6) (ha0 : a ≠ 0) : a^m = 1 := by
  obtain ⟨x, rfl⟩ := mem_powers.mp ha
  rw [← pow_mul, show 6*m=p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one (fun hx => ha0 (by simp [hx]))

private theorem sixthPowerRoots (p m : ℕ) [Fact p.Prime] (hp : p = 6*m+1) (hm : 3 ≤ m) :
    let A := powers (K := ZMod p) 6
    A.card = m + 1 ∧ (X^(m+1) - X : (ZMod p)[X]).roots = A.val := by
  dsimp only
  let A := powers (K := ZMod p) 6
  let G : (ZMod p)[X] := X^(m+1) - X
  have hg : (p-1).gcd 6 = 6 := Nat.gcd_eq_right (by
    rw [show p-1=m*6 by omega]
    exact dvd_mul_left _ _)
  have hA : A.card = m+1 := by
    simpa [A, hg, show p-1=m*6 by omega, Nat.mul_div_left _ (by decide : 0 < 6)] using
      powers_card p 6 (by decide)
  have hGdeg : G.natDegree = m+1 := FiniteField.X_pow_card_sub_X_natDegree_eq _ (by omega)
  have hG0 : G ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ (by omega)
  have hGA : ∀ a ∈ A, G.eval a = 0 := by
    intro a ha
    by_cases ha0 : a = 0
    · simp [G, ha0]
    · simp [G, pow_succ, sixthPowerRaises p m hp a ha ha0]
  exact ⟨hA, roots_eq_of_natDegree_le_card_of_ne_zero hGA (by rw [hGdeg,hA]) hG0⟩

private theorem pairwise_sixth_power_values (p m : ℕ) [Fact p.Prime]
    (hp : p = 6*m+1) (hm : 3 ≤ m) :
    let A := powers (K := ZMod p) 6
    let B := A + A
    p < 2 * B.card ∨ ∃ t : ZMod p, ∀ u ∈ B, u * (u^m - 1) * (u^m - t) = 0 := by
  dsimp only
  let A := powers (K := ZMod p) 6
  let B := A + A
  change p < 2 * B.card ∨ ∃ t : ZMod p, ∀ u ∈ B, u * (u^m - 1) * (u^m - t) = 0
  by_cases hB : p < 2 * B.card
  · exact Or.inl hB
  obtain ⟨hA, hroots⟩ := sixthPowerRoots p m hp hm
  change A.card = m + 1 at hA
  have h0 : 0 ∈ A := mem_powers.mpr ⟨0, by simp⟩
  have h1 : 1 ∈ A := mem_powers.mpr ⟨1, by simp⟩
  have hAB : A ⊆ B := by
    intro a ha
    exact Finset.mem_add.mpr ⟨a, ha, 0, h0, add_zero _⟩
  have hB0 := hAB h0
  have hB1 := hAB h1
  have hCD := ZMod.cauchy_davenport (Fact.out : p.Prime) (s := A) (t := A) ⟨0,h0⟩ ⟨0,h0⟩
  change min p (A.card + A.card - 1) ≤ B.card at hCD
  rw [hA, min_eq_right (by omega)] at hCD
  have hABstrict : A.card < B.card := by omega
  obtain ⟨c, hc, hcnA⟩ : ∃ c ∈ B, c ∉ A := by
    by_contra! hn
    exact hABstrict.not_ge (card_mono hn)
  have hc0 : c ≠ 0 := fun h => hcnA (h.symm ▸ h0)
  let G : (ZMod p)[X] := X^(m+1) - X
  have hG0 : G ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ (by omega)
  have hpow := sixthPowerRaises p m hp
  have hc1 : c^m ≠ 1 := by
    intro h
    apply hcnA
    have hroot : c ∈ G.roots := (mem_roots hG0).mpr (by simp [G, IsRoot, pow_succ, h])
    simpa [G, hroots] using hroot
  let F (v : ZMod p) := (B.erase 0).filter (fun y => y^m = v)
  have hfcard (x : ZMod p) (hx : x ∈ B) (hx0 : x ≠ 0) : m ≤ (F (x^m)).card := by
    have hImg : ((A.erase 0).image (x * ·)).card = m := by
      rw [card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hx0 h)]
      have he := card_erase_add_one h0
      omega
    refine hImg.ge.trans (card_mono ?_)
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨ha0, haA⟩ := mem_erase.mp ha
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.mem_add.mp hx
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero hx0 ha0, ?_⟩, ?_⟩
    · exact Finset.mem_add.mpr ⟨b*a, powers_mul_mem hb haA, d*a, powers_mul_mem hd haA,
        by rw [← add_mul, hbd]⟩
    · rw [mul_pow, hpow a haA ha0, mul_one]
  have hF1 : m ≤ (F 1).card := by simpa using hfcard 1 hB1 one_ne_zero
  have hFc := hfcard c hc hc0
  have hdis (v w : ZMod p) (hne : v ≠ w) : Disjoint (F v) (F w) := by
    refine disjoint_left.mpr ?_
    intro y hy hz
    exact hne ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2)
  right
  refine ⟨c^m, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hx1 : x^m = 1
  · simp [hx1]
  by_cases hxc : x^m = c^m
  · simp [hxc]
  exfalso
  have hFx := hfcard x hx hx0
  have hunion := card_union_of_disjoint (hdis 1 (c^m) hc1.symm)
  have hdisjoint : Disjoint (F 1 ∪ F (c^m)) (F (x^m)) :=
    disjoint_union_left.mpr ⟨hdis 1 (x^m) (fun h => hx1 h.symm), hdis (c^m) (x^m) (fun h => hxc h.symm)⟩
  have hunion3 := card_union_of_disjoint hdisjoint
  have hsubset : (F 1 ∪ F (c^m)) ∪ F (x^m) ⊆ B.erase 0 :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hbound := card_mono hsubset
  have hB0card := card_erase_add_one hB0
  omega


private theorem sixth_power_sumset_large (p m : ℕ) [Fact p.Prime]
    (hp : p = 6 * m + 1) (hm : 3 ≤ m) :
    let A := powers (K := ZMod p) 6
    p < 2 * (A + A).card := by
  rcases pairwise_sixth_power_values p m hp hm with h | ⟨t, ht⟩
  · exact h
  exfalso
  let A := powers (K := ZMod p) 6
  let G : (ZMod p)[X] := X ^ (m+1) - X
  let P : (ZMod p)[X] := (X+1) ^ (2*m+1) - C (1+t) * (X+1) ^ (m+1) + C t * (X+1)
  obtain ⟨hA, hroots⟩ := sixthPowerRoots p m hp hm
  change A.card = m + 1 at hA
  change G.roots = A.val at hroots
  have hgdeg : G.natDegree = m + 1 := FiniteField.X_pow_card_sub_X_natDegree_eq _ (by omega)
  have hgmonic : G.Monic := by
    refine (monic_X_pow (m+1) : (X^(m+1) : (ZMod p)[X]).Monic).sub_of_left ?_
    rw [degree_X, degree_X_pow]
    exact_mod_cast (show 1 < m+1 by omega)
  have hpEval : ∀ a ∈ A, P.eval a = 0 := by
    intro a ha
    have h1 : (1 : ZMod p) ∈ A := mem_powers.mpr ⟨1, by simp⟩
    have hz := ht (a+1) (Finset.mem_add.mpr ⟨a, ha, 1, h1, rfl⟩)
    simp only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C]
    rw [show 2*m+1=m+m+1 by omega, pow_succ, pow_add, pow_succ]
    linear_combination hz
  have hdiv : G ∣ P := by
    by_cases hp0 : P = 0
    · simp [hp0]
    have hle : A.val ≤ P.roots := Finset.val_le_iff_val_subset.mpr (fun a ha =>
      (mem_roots hp0).mpr (hpEval a ha))
    rw [← hroots] at hle
    have hd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp0 G.roots).mpr hle
    rwa [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hgmonic
      (by rw [hroots, ← Finset.card_def, hA, hgdeg])] at hd
  have hne (n : ℕ) (h0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := by
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt h0 hn) ((ZMod.natCast_eq_zero_iff n p).mp hz)
  apply incompatible_sixth_power_polynomial m hm t
  · exact hne 2 (by omega) (by omega)
  · exact hne m (by omega) (by omega)
  · exact_mod_cast hne (m+1) (by omega) (by omega)
  · exact_mod_cast hne (2*m+1) (by omega) (by omega)
  · exact hdiv

private theorem four_sixth_powers (p : ℕ) [Fact p.Prime] (hp13 : 13 < p) (r : ZMod p) :
    ∃ a b c d : ZMod p, a^6 + b^6 + c^6 + d^6 = r := by
  let A := powers (K := ZMod p) 6
  have hp : p.Prime := Fact.out
  have hp2 : ¬ 2 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have hp3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hcases : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hcases with hmod | hmod
  · let m := p / 6
    have hpm : p = 6 * m + 1 := by dsimp [m]; omega
    have hm : 3 ≤ m := by omega
    have hsize := sixth_power_sumset_large p m hpm hm
    change p < 2 * (A + A).card at hsize
    have hlarge : Fintype.card (ZMod p) < 2 * (A + A).card := (ZMod.card p).trans_lt hsize
    obtain ⟨a, ha, b, hb, hab⟩ := exists_add_of_large (A+A) hlarge r
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp ha
    obtain ⟨z, hz, w, hw, hzw⟩ := Finset.mem_add.mp hb
    obtain ⟨x, rfl⟩ := mem_powers.mp hx
    obtain ⟨y, rfl⟩ := mem_powers.mp hy
    obtain ⟨z, rfl⟩ := mem_powers.mp hz
    obtain ⟨w, rfl⟩ := mem_powers.mp hw
    refine ⟨x,y,z,w, ?_⟩
    rw [add_assoc (x^6 + y^6), hxy, hzw, hab]
  · have hmod4 : (p-1) % 6 = 4 := by omega
    have hgcd : (p-1).gcd 6 = 2 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, hmod4]
      decide
    have hsize : A.card = (p - 1) / 2 + 1 := by
      simpa [A, hgcd] using powers_card p 6 (by decide)
    have hlarge : Fintype.card (ZMod p) < 2 * A.card := by
      rw [ZMod.card, hsize]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := exists_add_of_large A hlarge r
    obtain ⟨x, rfl⟩ := mem_powers.mp ha
    obtain ⟨y, rfl⟩ := mem_powers.mp hb
    exact ⟨x,y,0,0, by simpa using hab⟩

theorem OMA.solution : OMA.R_oeis_a289760_R1.H2 := by
  rintro p ⟨hp, ⟨r, hr⟩⟩
  by_contra! hp13
  let _ : Fact p.Prime := ⟨hp⟩
  exact hr (four_sixth_powers p hp13 r)
