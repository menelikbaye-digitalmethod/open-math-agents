import OMAReductions.R_oeis_a289740_R1
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-! Three sixth powers cover all residues for every prime greater than 31. -/

open Finset Polynomial
open scoped Pointwise BigOperators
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


private theorem certifyThreeSixthPowers (p : ℕ) [NeZero p]
    (table : Fin p → ℕ × ℕ × ℕ)
    (hcert : ∀ i, ((table i).1^6 + (table i).2.1^6 + (table i).2.2^6) % p = i.val)
    (r : ZMod p) : ∃ a b c : ZMod p, a^6 + b^6 + c^6 = r := by
  let i : Fin p := ⟨r.val, ZMod.val_lt r⟩
  let t := table i
  refine ⟨(t.1 : ZMod p), (t.2.1 : ZMod p), (t.2.2 : ZMod p), ?_⟩
  calc
    _ = ((t.1^6 + t.2.1^6 + t.2.2^6 : ℕ) : ZMod p) := by push_cast; rfl
    _ = (((t.1^6 + t.2.1^6 + t.2.2^6) % p : ℕ) : ZMod p) := (ZMod.natCast_mod _ _).symm
    _ = r := by rw [hcert i, ZMod.natCast_zmod_val]

private def witnesses37 : Fin 37 → ℕ × ℕ × ℕ :=
  ![(28,0,35), (32,36,34), (32,36,35), (36,36,36), (34,34,34), (34,34,35),
   (34,35,35), (35,35,35), (28,31,31), (28,28,34), (28,28,35), (28,32,35),
   (32,32,35), (32,36,36), (31,34,34), (31,34,35), (34,34,36), (34,35,36),
   (35,35,36), (28,28,31), (28,28,0), (28,28,36), (28,32,36), (32,32,36),
   (31,31,34), (31,31,35), (31,34,36), (34,35,32), (35,35,32), (35,36,36),
   (28,28,28), (28,28,32), (28,32,32), (32,32,32), (31,31,31), (28,31,34),
   (28,31,35)]

set_option maxRecDepth 4000 in
private theorem smallPrime37 (r : ZMod 37) : ∃ a b c : ZMod 37, a^6 + b^6 + c^6 = r :=
  certifyThreeSixthPowers 37 witnesses37 (by decide +kernel) r


private def witnesses43 : Fin 43 → ℕ × ℕ × ℕ :=
  ![(33,38,33), (33,39,40), (34,40,0), (33,39,0), (33,39,42), (33,33,41),
   (33,38,40), (33,39,34), (33,38,0), (33,38,42), (39,40,42), (33,40,41),
   (33,38,34), (34,39,40), (33,39,39), (34,39,0), (34,39,42), (33,34,41),
   (34,38,40), (33,38,39), (34,38,0), (34,38,42), (39,39,0), (34,41,40),
   (33,38,38), (33,33,40), (34,39,39), (33,33,0), (33,33,42), (33,38,41),
   (38,40,38), (34,38,39), (38,38,0), (33,40,0), (33,40,42), (38,40,41),
   (34,38,38), (33,40,34), (33,39,33), (33,34,0), (33,34,42), (34,38,41),
   (40,42,0)]

set_option maxRecDepth 4000 in
private theorem smallPrime43 (r : ZMod 43) : ∃ a b c : ZMod 43, a^6 + b^6 + c^6 = r :=
  certifyThreeSixthPowers 43 witnesses43 (by decide +kernel) r


private def witnesses61 : Fin 61 → ℕ × ℕ × ℕ :=
  ![(45,0,54), (45,60,54), (45,49,57), (45,59,54), (49,49,58), (49,54,55),
   (49,50,49), (49,49,0), (49,49,60), (45,57,54), (45,50,55), (49,54,58),
   (45,55,60), (49,50,54), (49,54,0), (49,54,60), (45,50,58), (50,53,55),
   (45,50,50), (45,50,0), (45,50,60), (53,55,59), (45,50,59), (50,53,58),
   (49,50,55), (50,53,50), (50,53,0), (45,53,54), (45,50,57), (50,53,59),
   (49,50,58), (45,45,55), (49,50,50), (49,50,0), (49,50,60), (50,53,57),
   (49,50,59), (45,45,58), (45,53,55), (45,50,45), (45,45,0), (49,54,53),
   (49,50,57), (45,45,59), (45,53,58), (45,49,55), (45,50,53), (45,53,0),
   (45,53,60), (45,45,57), (45,53,59), (45,49,58), (45,55,54), (45,50,49),
   (45,49,0), (45,49,60), (45,53,57), (45,49,59), (45,58,54), (49,49,55),
   (45,50,54)]

set_option maxRecDepth 4000 in
private theorem smallPrime61 (r : ZMod 61) : ∃ a b c : ZMod 61, a^6 + b^6 + c^6 = r :=
  certifyThreeSixthPowers 61 witnesses61 (by decide +kernel) r


private def witnesses67 : Fin 67 → ℕ × ℕ × ℕ :=
  ![(0,0,0), (52,52,61), (52,52,57), (50,50,59), (55,55,62), (55,55,50),
   (61,61,57), (57,57,61), (57,57,57), (52,62,59), (50,59,52), (61,62,59),
   (55,55,52), (50,59,57), (55,55,61), (55,55,57), (50,64,63), (52,52,59),
   (55,63,62), (52,61,59), (52,57,59), (55,57,66), (50,50,64), (57,57,59),
   (50,62,55), (50,50,55), (50,62,65), (50,50,65), (50,59,59), (55,57,63),
   (50,50,0), (50,50,66), (55,59,65), (52,62,65), (55,57,62), (55,57,50),
   (52,52,64), (59,59,61), (59,59,57), (50,50,63), (61,61,64), (52,52,65),
   (52,57,55), (52,61,65), (50,50,62), (50,50,50), (52,61,0), (52,57,0),
   (52,57,66), (55,55,64), (57,57,0), (57,57,66), (50,50,52), (52,52,63),
   (50,50,61), (50,50,57), (52,57,63), (55,55,0), (52,52,62), (52,52,50),
   (55,57,59), (52,57,62), (52,57,50), (61,61,50), (57,57,62), (57,57,50),
   (52,52,52)]

set_option maxRecDepth 4000 in
private theorem smallPrime67 (r : ZMod 67) : ∃ a b c : ZMod 67, a^6 + b^6 + c^6 = r :=
  certifyThreeSixthPowers 67 witnesses67 (by decide +kernel) r


private def witnesses73 : Fin 73 → ℕ × ℕ × ℕ :=
  ![(52,0,66), (52,72,66), (52,59,59), (52,68,66), (61,68,67), (52,59,52),
   (59,67,66), (62,67,72), (52,69,66), (52,67,66), (52,61,71), (61,66,66),
   (59,62,71), (59,62,61), (60,61,66), (67,68,68), (61,62,52), (60,61,60),
   (59,62,62), (60,66,62), (59,62,70), (59,62,0), (59,62,72), (60,66,72),
   (52,59,66), (60,66,68), (52,69,71), (52,59,60), (52,61,67), (59,62,69),
   (59,62,67), (60,66,67), (60,61,71), (60,61,61), (62,66,71), (61,62,66),
   (52,67,0), (61,66,70), (60,61,62), (61,66,72), (60,61,70), (60,61,0),
   (52,59,71), (52,59,61), (60,61,68), (59,62,59), (60,66,59), (61,66,67),
   (52,59,62), (60,61,69), (52,59,70), (52,59,0), (52,59,72), (61,62,71),
   (52,59,68), (60,67,62), (59,69,59), (59,67,59), (60,67,0), (52,59,69),
   (52,59,67), (61,62,70), (61,62,0), (61,62,72), (52,71,66), (60,61,59),
   (60,67,69), (59,62,66), (60,61,52), (61,68,72), (59,62,60), (61,62,67),
   (52,70,66)]

set_option maxRecDepth 4000 in
private theorem smallPrime73 (r : ZMod 73) : ∃ a b c : ZMod 73, a^6 + b^6 + c^6 = r :=
  certifyThreeSixthPowers 73 witnesses73 (by decide +kernel) r


open scoped BigOperators

namespace SixthPowerCosetCertificate

private def block : Fin 10 → ℤ := ![1, 2, 2, 3, 3, 3, 4, 4, 4, 4]
private def offset : Fin 10 → ℤ := ![0, 0, 1, 0, 1, 2, 0, 1, 2, 3]
private def rowScale : Fin 11 → ℤ := ![1, 12240, 18580320, 19397854080, 23277424896, 22904986097664, 19377618238623744, 36972495599294103552, 13088263442150112657408, 228449689172074693656576, 291958702761911458493104128]
private def columnValue : Fin 11 → Fin 10 → ℤ := ![
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  ![-4760, -5440, -5040, -6120, -5760, -5355, -6800, -6480, -6120, -5712],
  ![3913910, 4817120, 4324320, 5806350, 5322240, 4803435, 6881600, 6415200, 5911920, 5367648],
  ![-2587877292, -3352715520, -2957834880, -4243280580, -3832012800, -3402890595, -5268552960, -4849891200, -4408603200, -3943432064],
  ![2156564410, 2905686784, 2535287040, 3818952522, 3415965696, 3002550525, 4917316096, 4489613568, 4045541760, 3584938240],
  ![-1566281922920, -2178434891776, -1886253557760, -2952595864152, -2623461654528, -2289745030365, -3916993507328, -3555773945856, -3184650473472, -2803973232640],
  ![1021411598984205, 1459006768766976, 1256244869468160, 2029540582121481, 1794447771697152, 1558121716097505, 2761480422666240, 2496153309990912, 2225655291764736, 1950443780624384],
  ![-1551864689390002130, -2268269189843058688, -1944667057936711680, -3226969525573154790, -2842405270368288768, -2458356501451994235, -4488326180306862080, -4043768362185277440, -3593234866427559936, -3137690383089156096],
  ![448644081702649615783, 669139411003702312960, 571732115033393233920, 970995130244962276311, 852721581110486630400, 735218135761832620695, 1377018472118145286144, 1237393118828694896640, 1096556157513238118400, 954848726053763186688],
  ![-6525732097493085320480, -9909899376187062353920, -8444043545108576993280, -14637149731957117289184, -12823024391748184965120, -11028272036427489310425, -21121870117779154141184, -18939902506938792935424, -16747403132929454899200, -14550075825581153320960],
  ![7065736428560638130749720, 10905844263493862120488960, 9271559812529217538621440, 16367992687761046408630008, 14310495221190974421073920, 12282029020225917309458745, 23994444453797119104385024, 21477849442868591188770816, 18957103352011404119900160, 16439055234937036965150720]]
private def combination : Fin 11 → ℤ := ![-23401757118354061920118567295319110287832459491014451200, -330674528307797898342379745438571820461767915983051200, -6222442870543053807607614278622690258913267775319840, -58221215224922924422582503838578609586369291765560, -202938084579685455162519940902908246341085401318308, -337566403697334876164288985563419311019861470006, 201795961737368027058482787627978695782767289, 904766938167012584872109551219956676113271, 3823654711615601279032410606598766477575, 143228571926234347879167705587757545435, 28055018483806515468324279525430820]
private def certificateFactor : ℤ := 4832590739665920

theorem certificate_recurrence (i : Fin 10) (j : Fin 10) :
    columnValue i.succ j * rowScale i.castSucc * (6 * ((i.val : ℤ) + 3) - offset j) =
      columnValue i.castSucc j * rowScale i.succ * (-6 * ((i.val : ℤ) + 1) - (block j - offset j)) := by
  revert i j
  decide +kernel

theorem certificate_combination (j : Fin 10) :
    (∑ i : Fin 11, combination i * columnValue i j) = if j = 6 then certificateFactor else 0 := by
  revert j
  decide +kernel

theorem certificateFactor_dvd : certificateFactor ∣ ((Nat.factorial 72 : ℕ) : ℤ) ^ 10 := by
  decide +kernel

theorem rowScale_dvd (i : Fin 11) : rowScale i ∣ ((Nat.factorial 72 : ℕ) : ℤ) ^ 10 := by
  revert i
  decide +kernel

end SixthPowerCosetCertificate

open Polynomial Finset

/-- The coefficients in each class modulo `m` telescope after division by `X^(m+1)-X`. -/
theorem four_coset_coefficient_sum {K : Type*} [Field K] (m i : ℕ)
    (hi : 2 ≤ i) (him : i ≤ m) (P : K[X]) (hdeg : P.natDegree ≤ 4*m+1)
    (hdvd : (X ^ (m+1) - X) ∣ P) :
    ∑ j ∈ range 4, P.coeff (i+j*m) = 0 := by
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
  have hQdegree : Q.natDegree ≤ 3*m := by omega
  have hcoeff (a : ℕ) : P.coeff a =
      (if m + 1 ≤ a then Q.coeff (a - (m + 1)) else 0) -
        (if 1 ≤ a then Q.coeff (a - 1) else 0) := by
    rw [hPQ, sub_mul, coeff_sub, coeff_X_pow_mul']
    simpa only [pow_one] using congrArg
      (fun z : K => (if m + 1 ≤ a then Q.coeff (a - (m + 1)) else 0) - z)
      (coeff_X_pow_mul' Q 1 a)
  have partialSum (n : ℕ) :
      (∑ j ∈ range (n+1), P.coeff (i+j*m)) = -Q.coeff (i+n*m-1) := by
    induction n with
    | zero =>
      simp only [Nat.zero_add, range_one, sum_singleton, Nat.zero_mul, Nat.add_zero, hcoeff,
        if_neg (by omega : ¬ m + 1 ≤ i), if_pos (by omega : 1 ≤ i), zero_sub]
    | succ n ih =>
      rw [sum_range_succ, ih, hcoeff,
        if_pos (by rw [Nat.add_mul, Nat.one_mul]; omega : m+1 ≤ i + (n+1)*m),
        if_pos (by omega : 1 ≤ i + (n+1)*m),
        show i + (n+1)*m - (m+1) = i+n*m-1 by rw [Nat.add_mul]; omega]
      ring
  rw [partialSum 3, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i+3*m-1), neg_zero]


open scoped BigOperators

namespace SixthPowerCosetCertificate

/-- Any ten sequences with the certified ratios and all eleven row sums zero
have a zero initial value in column `(4, 0)`. -/
theorem eliminate {K : Type*} [Field K] (f : Fin 11 → Fin 10 → K)
    (hscale : ∀ i : Fin 11, (rowScale i : K) ≠ 0)
    (hden : ∀ (i j : Fin 10), 6 * ((i.val : K) + 3) - (offset j : K) ≠ 0)
    (hcert : (certificateFactor : K) ≠ 0)
    (hr : ∀ (i j : Fin 10),
      f i.succ j * (6 * ((i.val : K) + 3) - (offset j : K)) =
        f i.castSucc j * (-6 * ((i.val : K) + 1) - ((block j : K) - (offset j : K))))
    (hs : ∀ i, (∑ j, f i j) = 0) : f 0 6 = 0 := by
  have hn (i : Fin 11) (j : Fin 10) :
      (rowScale i : K) * f i j = (columnValue i j : K) * f 0 j := by
    induction i using Fin.induction with
    | zero =>
      have hrow : columnValue 0 j = 1 := by revert j; decide +kernel
      have hscale0 : rowScale 0 = 1 := by decide
      simp [hrow, hscale0]
    | succ i ih =>
      let den := 6 * ((i.val : K) + 3) - (offset j : K)
      let num := -6 * ((i.val : K) + 1) - ((block j : K) - (offset j : K))
      have hc := congrArg (fun z : ℤ => (z : K)) (certificate_recurrence i j)
      push_cast at hc
      have hc' : (columnValue i.succ j : K) * (rowScale i.castSucc : K) * den =
          (columnValue i.castSucc j : K) * (rowScale i.succ : K) * num := hc
      have hf : f i.succ j * den = f i.castSucc j * num := hr i j
      have hzero : ((rowScale i.castSucc : K) * den) *
          ((rowScale i.succ : K) * f i.succ j - (columnValue i.succ j : K) * f 0 j) = 0 := by
        linear_combination (rowScale i.castSucc : K) * (rowScale i.succ : K) * hf +
          (rowScale i.succ : K) * num * ih - f 0 j * hc'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
        (mul_ne_zero (hscale i.castSucc) (hden i j)))
  have hb (i : Fin 11) : (∑ j, (columnValue i j : K) * f 0 j) = 0 := by
    simp_rw [← hn i, ← Finset.mul_sum, hs i, mul_zero]
  have hl (j : Fin 10) : (∑ i, (combination i : K) * (columnValue i j : K)) =
      if j = 6 then (certificateFactor : K) else 0 := by
    have h := congrArg (fun z : ℤ => (z : K)) (certificate_combination j)
    by_cases hj : j = 6 <;> simpa [hj] using h
  exact (mul_eq_zero.mp (show (certificateFactor : K) * f 0 6 = 0 by
    calc
      _ = ∑ j : Fin 10, (if j = 6 then (certificateFactor : K) else 0) * f 0 j := by
        simp [Finset.sum_ite_eq']
      _ = ∑ j : Fin 10, ∑ i : Fin 11, (combination i : K) * ((columnValue i j : K) * f 0 j) := by
        simp_rw [← hl, Finset.sum_mul, mul_assoc]
      _ = ∑ i : Fin 11, (combination i : K) * ∑ j : Fin 10, (columnValue i j : K) * f 0 j := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = 0 := by simp [hb])).resolve_left hcert

end SixthPowerCosetCertificate

open Polynomial Finset
open scoped BigOperators

namespace SixthPowerCosetCertificate

private def powerIndex : Fin 10 → Fin 5 := ![1,2,2,3,3,3,4,4,4,4]
private def shiftIndex : Fin 10 → ℕ := ![0,0,1,0,1,2,0,1,2,3]

private theorem indexAgreement (j : Fin 10) :
    block j = (powerIndex j).val ∧ offset j = shiftIndex j ∧
      shiftIndex j < (powerIndex j).val ∧ shiftIndex j < 4 := by
  revert j
  decide +kernel

private noncomputable def shiftedPowers {K : Type*} [Field K] (m : ℕ) (e : Fin 5 → K) : K[X] :=
  ∑ a : Fin 5, C (e a) * (X+1)^((a : ℕ)*m+1)

private theorem shiftedPowersCoeff {K : Type*} [Field K] (m : ℕ) (e : Fin 5 → K) (k : ℕ) :
    (shiftedPowers m e).coeff k = ∑ a : Fin 5, e a * (((a.val*m+1).choose k : ℕ) : K) := by
  simp [shiftedPowers, coeff_C_mul, coeff_X_add_one_pow]

private theorem shiftedPowersDegree {K : Type*} [Field K] (m : ℕ) (e : Fin 5 → K) :
    (shiftedPowers m e).natDegree ≤ 4*m+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [shiftedPowersCoeff]
  refine sum_eq_zero fun a _ => ?_
  have ha := Nat.mul_le_mul_right m (show a.val ≤ 4 by omega)
  rw [Nat.choose_eq_zero_of_lt (by omega : a.val*m+1 < k), Nat.cast_zero, mul_zero]

private theorem enumerateChoose {K : Type*} [Field K] (m k : ℕ) (hk : 2 ≤ k)
    (e : Fin 5 → K) :
    (∑ l : Fin 4, ∑ a : Fin 5, e a * (((a.val*m+1).choose (k+l.val*m) : ℕ) : K)) =
      ∑ j : Fin 10, e (powerIndex j) *
        ((((powerIndex j).val*m+1).choose (k+shiftIndex j*m) : ℕ) : K) := by
  have cut (a l : ℕ) (h : a ≤ l) : (a*m+1).choose (k+l*m) = 0 := by
    have := Nat.mul_le_mul_right m h
    exact Nat.choose_eq_zero_of_lt (by omega)
  have hz0 : (1 : ℕ).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hz1 : (1 : ℕ).choose (k+m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hz2 : (1 : ℕ).choose (k+2*m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hz3 : (1 : ℕ).choose (k+3*m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have ho1 : (m+1).choose (k+m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have ho2 : (m+1).choose (k+2*m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have ho3 : (m+1).choose (k+3*m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [Fin.sum_univ_succ, powerIndex, shiftIndex, hz0, hz1, hz2, hz3, ho1, ho2, ho3,
    cut 2 2 (by decide), cut 2 3 (by decide), cut 3 3 (by decide)]
  ring

private theorem noShiftedFourCosetPolynomial (p m : ℕ) [Fact p.Prime]
    (hp : p = 6*m+1) (hp79 : 79 ≤ p) (e : Fin 5 → ZMod p) (he : e 4 = 1)
    (hdvd : (X^(m+1)-X) ∣ shiftedPowers m e) : False := by
  have hprime : p.Prime := Fact.out
  have hm : 12 ≤ m := by omega
  have smallNe (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt hn hlt) ((ZMod.natCast_eq_zero_iff n p).mp hz)
  have hfac : ((Nat.factorial 72 : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff (Nat.factorial 72) p).mp hz
    have := hprime.dvd_factorial.mp hd
    omega
  have intNe (n : ℤ) (hd : n ∣ ((Nat.factorial 72 : ℕ) : ℤ)^10) : (n : ZMod p) ≠ 0 := by
    obtain ⟨c, hc⟩ := hd
    have h := congrArg (Int.castRingHom (ZMod p)) hc
    rw [map_pow, map_mul] at h
    simp only [Int.coe_castRingHom, Int.cast_natCast] at h
    intro hz
    rw [hz, zero_mul] at h
    exact pow_ne_zero 10 hfac h
  have denNe (i j : Fin 10) : 6 * ((i.val : ZMod p)+3) - (offset j : ZMod p) ≠ 0 := by
    have hj := (indexAgreement j).2.1
    have hsmall := (indexAgreement j).2.2.2
    have hl : shiftIndex j ≤ 6*(i.val+3) := by omega
    have h := smallNe (6*(i.val+3)-shiftIndex j) (by omega) (by omega)
    simpa only [Nat.cast_sub hl, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hj, Int.cast_natCast] using h
  have hm6 : (6 : ZMod p)*(m : ZMod p) = -1 := by
    have hx : ((6*m+1 : ℕ) : ZMod p) = 0 := by rw [← hp]; exact ZMod.natCast_self p
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hx
    linear_combination hx
  let f (i : Fin 11) (j : Fin 10) : ZMod p := e (powerIndex j) *
    ((((powerIndex j).val*m+1).choose (i.val+2+shiftIndex j*m) : ℕ) : ZMod p)
  have hsum (i : Fin 11) : (∑ j, f i j) = 0 := by
    have ht := four_coset_coefficient_sum m (i.val+2) (by omega) (by omega)
      (shiftedPowers m e) (shiftedPowersDegree m e) hdvd
    rw [← Fin.sum_univ_eq_sum_range] at ht
    simp_rw [shiftedPowersCoeff] at ht
    exact (enumerateChoose m (i.val+2) (by omega) e).symm.trans ht
  have hrec (i j : Fin 10) :
      f i.succ j * (6*((i.val : ZMod p)+3)-(offset j : ZMod p)) =
        f i.castSucc j * (-6*((i.val : ZMod p)+1)-((block j : ZMod p)-(offset j : ZMod p))) := by
    let n := (powerIndex j).val*m+1
    let k := i.val+2+shiftIndex j*m
    have hj := indexAgreement j
    have hle := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj.2.2.1)
    have hkn : k ≤ n := by dsimp [k,n]; rw [Nat.succ_mul] at hle; omega
    have hraw := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq n k)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one] at hraw
    have hd : 6*((k : ZMod p)+1) = 6*((i.val : ZMod p)+3)-(offset j : ZMod p) := by
      dsimp [k]
      rw [hj.2.1]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Int.cast_natCast]
      linear_combination (shiftIndex j : ZMod p)*hm6
    have hn : 6*((n : ZMod p)-(k : ZMod p)) =
        -6*((i.val : ZMod p)+1)-((block j : ZMod p)-(offset j : ZMod p)) := by
      dsimp [n,k]
      rw [hj.1, hj.2.1]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Int.cast_natCast]
      linear_combination (((powerIndex j).val : ZMod p)-(shiftIndex j : ZMod p))*hm6
    have hf1 : f i.succ j = e (powerIndex j)*((n.choose (k+1) : ℕ) : ZMod p) := by
      dsimp [f, k, n]
      congr 3
      omega
    have hf0 : f i.castSucc j = e (powerIndex j)*((n.choose k : ℕ) : ZMod p) := rfl
    rw [hf1,hf0,← hd,← hn]
    linear_combination (6 : ZMod p)*e (powerIndex j)*hraw
  have h0 := eliminate f (fun i => intNe _ (rowScale_dvd i)) denNe
    (intNe _ certificateFactor_dvd) hrec hsum
  have hzero : (((4*m+1).choose 2 : ℕ) : ZMod p) = 0 := by
    simpa [f, powerIndex, shiftIndex, he] using h0
  have hchoose := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.choose_succ_right_eq (4*m+1) 1)
  rw [show 4*m+1-1=4*m by omega, Nat.choose_one_right] at hchoose
  simp only [Nat.cast_mul] at hchoose
  rw [hzero, zero_mul] at hchoose
  exact mul_ne_zero (smallNe (4*m+1) (by omega) (by omega))
    (mul_ne_zero (smallNe 4 (by omega) (by omega)) (smallNe m (by omega) (by omega))) hchoose.symm

end SixthPowerCosetCertificate

open Polynomial Finset
open scoped Pointwise BigOperators

private theorem exists_add_of_large_pair [AddGroup K] [DecidableEq K] [Fintype K]
    (A B : Finset K) (hA : Fintype.card K < A.card + B.card) (r : K) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = r := by
  let T := B.image (fun x => r - x)
  have hT : T.card = B.card := card_image_of_injective _ (fun _ _ h => sub_right_injective h)
  have hU := card_le_univ (s := A ∪ T)
  have hUI := card_union_add_card_inter A T
  have hI : 0 < (A ∩ T).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp hI
  obtain ⟨haa, hat⟩ := mem_inter.mp ha
  obtain ⟨b, hb, hab⟩ := mem_image.mp hat
  exact ⟨a, haa, b, hb, by rw [← hab, sub_add_cancel]⟩

private theorem enoughPairSums (p m : ℕ) [Fact p.Prime] (hp : p = 6*m+1) (hp79 : 79 ≤ p) :
    let A := powers (K := ZMod p) 6
    5*m+1 ≤ (A+A).card := by
  let K := ZMod p
  let A := powers (K := K) 6
  let B := A+A
  change 5*m+1 ≤ B.card
  by_contra! hB
  have hm : 3 ≤ m := by omega
  obtain ⟨hA, hGroot⟩ := sixthPowerRoots p m hp hm
  change A.card = m+1 at hA
  have ha0 : 0 ∈ A := mem_powers.mpr ⟨0, by simp⟩
  have ha1 : 1 ∈ A := mem_powers.mpr ⟨1, by simp⟩
  have hb0 : 0 ∈ B := Finset.mem_add.mpr ⟨0,ha0,0,ha0,zero_add _⟩
  let S := B.erase 0
  let T := S.image (fun x => x^m)
  have hfcard (x : K) (hx : x ∈ S) : m ≤ (S.filter (fun z => z^m = x^m)).card := by
    obtain ⟨hx0, hxB⟩ := mem_erase.mp hx
    have hInj : ((A.erase 0).image (x * ·)).card = m := by
      rw [card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hx0 h)]
      have := card_erase_add_one ha0
      omega
    refine hInj.ge.trans (card_mono ?_)
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    obtain ⟨hna, haA⟩ := mem_erase.mp ha
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.mem_add.mp hxB
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero hx0 hna, ?_⟩, ?_⟩
    · exact Finset.mem_add.mpr ⟨b*a, powers_mul_mem hb haA, d*a, powers_mul_mem hd haA,
        by rw [← add_mul, hbd]⟩
    · rw [mul_pow, sixthPowerRaises p m hp a haA hna, mul_one]
  have hbound : T.card*m ≤ S.card := calc
    _ = ∑ t ∈ T, m := by simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ T, (S.filter (fun z => z^m=t)).card := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact hfcard x hx
    _ = _ := (card_eq_sum_card_image (fun x => x^m) S).symm
  have hsCard : S.card + 1 = B.card := card_erase_add_one hb0
  have htCard : T.card ≤ 4 := by
    by_contra! hn
    have hb := Nat.mul_le_mul_right m (show 5 ≤ T.card by omega)
    omega
  have hcard : 4 ≤ (univ : Finset K).card := by
    rw [card_univ]
    change 4 ≤ Fintype.card (ZMod p)
    rw [ZMod.card]
    omega
  obtain ⟨U, hTU, _, hU⟩ := exists_subsuperset_card_eq T.subset_univ htCard hcard
  obtain ⟨u,v,w,z,_,_,_,_,_,_,rfl⟩ := card_eq_four.mp hU
  have hpolyRoot (x : K) (hx : x ∈ B) :
      x*(x^m-u)*(x^m-v)*(x^m-w)*(x^m-z) = 0 := by
    by_cases hx0 : x=0
    · simp [hx0]
    have hxT : x^m ∈ T := mem_image_of_mem _ (mem_erase.mpr ⟨hx0,hx⟩)
    have hh := hTU hxT
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with h|h|h|h <;> simp [h]
  let e : Fin 5 → K := ![u*v*w*z,-(u*v*w+u*v*z+u*w*z+v*w*z),
    u*v+u*w+u*z+v*w+v*z+w*z,-(u+v+w+z),1]
  let G : K[X] := X^(m+1)-X
  let P := SixthPowerCosetCertificate.shiftedPowers m e
  change G.roots = A.val at hGroot
  have hGdeg : G.natDegree = m+1 := FiniteField.X_pow_card_sub_X_natDegree_eq _ (by omega)
  have hGmonic : G.Monic := by
    refine (monic_X_pow (m+1) : (X^(m+1) : K[X]).Monic).sub_of_left ?_
    rw [degree_X, degree_X_pow]
    exact_mod_cast (show 1 < m+1 by omega)
  have hPEval (a : K) (ha : a ∈ A) : P.eval a = 0 := by
    have hap : a+1 ∈ B := Finset.mem_add.mpr ⟨a,ha,1,ha1,rfl⟩
    have hPow (j : ℕ) : (a+1)^(j*m+1) = (a+1)*((a+1)^m)^j := by
      rw [pow_succ, Nat.mul_comm, pow_mul, mul_comm]
    calc
      _ = (a+1)*((a+1)^m-u)*((a+1)^m-v)*((a+1)^m-w)*((a+1)^m-z) := by
        simp [P, SixthPowerCosetCertificate.shiftedPowers, Fin.sum_univ_succ, e, hPow]
        ring
      _ = 0 := hpolyRoot _ hap
  have hd : G ∣ P := by
    by_cases hp0 : P=0
    · simp [hp0]
    have hle : A.val ≤ P.roots := Finset.val_le_iff_val_subset.mpr (fun a ha =>
      (mem_roots hp0).mpr (hPEval a ha))
    rw [← hGroot] at hle
    have hd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp0 G.roots).mpr hle
    rwa [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hGmonic
      (by rw [hGroot, ← Finset.card_def, hA, hGdeg])] at hd
  exact SixthPowerCosetCertificate.noShiftedFourCosetPolynomial p m hp hp79 e rfl hd

private theorem threeSixthPowers (p : ℕ) [Fact p.Prime] (hp31 : 31 < p) (r : ZMod p) :
    ∃ a b c : ZMod p, a^6+b^6+c^6=r := by
  let A := powers (K := ZMod p) 6
  have hprime : p.Prime := Fact.out
  have h2 : ¬ 2 ∣ p := by
    intro h
    rcases hprime.eq_one_or_self_of_dvd 2 h with hx|hx <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases hprime.eq_one_or_self_of_dvd 3 h with hx|hx <;> omega
  rcases (by omega : p%6=1 ∨ p%6=5) with hc|hc
  · by_cases h79 : 79 ≤ p
    · let m := p/6
      have hp : p = 6*m+1 := by dsimp [m]; omega
      have hm : 3 ≤ m := by omega
      obtain ⟨hA, _⟩ := sixthPowerRoots p m hp hm
      have hB := enoughPairSums p m hp h79
      change A.card = m+1 at hA
      change 5*m+1 ≤ (A+A).card at hB
      have hlarge : Fintype.card (ZMod p) < A.card+(A+A).card := by
        rw [ZMod.card]
        omega
      obtain ⟨a,ha,b,hb,hab⟩ := exists_add_of_large_pair A (A+A) hlarge r
      obtain ⟨y,hy,z,hz,hyz⟩ := Finset.mem_add.mp hb
      obtain ⟨u,rfl⟩ := mem_powers.mp ha
      obtain ⟨v,rfl⟩ := mem_powers.mp hy
      obtain ⟨w,rfl⟩ := mem_powers.mp hz
      exact ⟨u,v,w, by rw [add_assoc, hyz, hab]⟩
    · have h49 : p ≠ 49 := by rintro rfl; exact (by decide : ¬ Nat.Prime 49) hprime
      have h55 : p ≠ 55 := by rintro rfl; exact (by decide : ¬ Nat.Prime 55) hprime
      rcases (by omega : p=37 ∨ p=43 ∨ p=61 ∨ p=67 ∨ p=73) with rfl|rfl|rfl|rfl|rfl
      · exact smallPrime37 r
      · exact smallPrime43 r
      · exact smallPrime61 r
      · exact smallPrime67 r
      · exact smallPrime73 r
  · have hmod4 : (p-1)%6=4 := by omega
    have hgcd : (p-1).gcd 6 = 2 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, hmod4]
      decide
    have hA : A.card = (p-1)/2+1 := by simpa [A,hgcd] using powers_card p 6 (by decide)
    have hlarge : Fintype.card (ZMod p) < A.card+A.card := by rw [ZMod.card,hA]; omega
    obtain ⟨a,ha,b,hb,hab⟩ := exists_add_of_large_pair A A hlarge r
    obtain ⟨u,rfl⟩ := mem_powers.mp ha
    obtain ⟨v,rfl⟩ := mem_powers.mp hb
    exact ⟨u,v,0,by simpa using hab⟩

theorem OMA.solution : OMA.R_oeis_a289740_R1.H2 := by
  rintro p ⟨hp, ⟨r, hr⟩⟩
  by_contra! h31
  let _ : Fact p.Prime := ⟨hp⟩
  exact hr (threeSixthPowers p h31 r)
