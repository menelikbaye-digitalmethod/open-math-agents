import OMAStatements.S_mo_408254
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Full column rank of the cobordism matrix

Reduction modulo seven and Cartier extraction turn a hypothetical kernel vector into six residual coefficients. A finite family of verified linear functionals annihilates all six. The remaining small matrices have explicit left inverses.

Problem: https://mathoverflow.net/questions/408254
-/

namespace Cob408
noncomputable section
open Polynomial
open scoped Polynomial
abbrev F := ZMod 7
abbrev FP := Polynomial F
def qPoly (s : Fin 7) : FP := X * (1 + C (4*(s.val:F))*X)
def uPoly (s : Fin 7) : FP := X + C (4*(s.val:F)-1) * X^2
def gPoly (r s b : Fin 7) : FP := (1+X)^(r.val+14-2*b.val) * (qPoly s)^b.val
def gCoef (r s b : Fin 7) (h : ℕ) : F := (gPoly r s b).coeff (7*h+s.val)
def fPoly (r s b : Fin 7) : FP :=
  C (gCoef r s b 0)*(1-X)^2 + C (gCoef r s b 1)*X*(1-X) + C (gCoef r s b 2)*X^2
noncomputable def hPoly (m : ℕ) (c : Fin (m/2+1) → F) (s : Fin 7) : FP :=
  ∑ j, C (c j)*(1+X)^(m-2*j.val)*(qPoly s)^j.val
end
end Cob408

namespace Cob408

/-- Row entries after division by the common factor 2^m, reduced modulo seven. -/
def e7 (m i j : ℕ) : F :=
  ∑ n ∈ Finset.range (i / 2 + 1),
    (4 * (i : F)) ^ n * (j.choose n : F) *
      (if j + n ≤ i then ((m - 2*j).choose (i - (j+n)) : F) else 0)

def entInt (m i j : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (i / 2 + 1),
    (2 : ℤ) ^ (m - n) * (i : ℤ) ^ n * (j.choose n : ℤ) *
      (if j + n ≤ i then ((m - 2*j).choose (i - (j+n)) : ℤ) else 0)

theorem entInt_mod (m i j : ℕ) (hi : i ≤ m) :
    (entInt m i j : F) = 2^m * e7 m i j := by
  unfold entInt e7
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  have hnm : n ≤ m := by have := Finset.mem_range.mp hn; omega
  by_cases ht : j + n ≤ i
  · simp only [if_pos ht, Int.cast_natCast, mul_pow]
    have h24 : (2:F)*4 = 1 := by decide
    have hpow : (2:F)^(m-n) = 2^m * 4^n := by
      calc
        (2:F)^(m-n) = 2^(m-n) * (2*4)^n := by rw [h24, one_pow, mul_one]
        _ = 2^m * 4^n := by rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]
    rw [hpow]
    ring
  · simp [ht]

theorem e7_upper_zero (m i j : ℕ) (h : i < j) : e7 m i j = 0 := by
  unfold e7
  exact Finset.sum_eq_zero fun n _ => by rw [if_neg (by omega)]; simp

theorem e7_diag (m i : ℕ) : e7 m i i = 1 := by
  unfold e7
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    rw [if_neg (by omega)]; simp
  · intro hn
    simp at hn

theorem e7_past_degree (m i j : ℕ) (hm : m < i) (hj : 2*j ≤ m) : e7 m i j = 0 := by
  apply Finset.sum_eq_zero
  intro n _
  by_cases hn : j < n
  · simp [Nat.choose_eq_zero_of_lt hn]
  · have h₁ : j+n ≤ i := by omega
    have h₂ : m-2*j < i-(j+n) := by omega
    simp [h₁, Nat.choose_eq_zero_of_lt h₂]

end Cob408

namespace Cob408
open Matrix

theorem lift_mod_seven_rank {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℤ)
    (h : ∀ c : Fin d → ZMod 7, (A.map (Int.castRingHom (ZMod 7))).mulVec c = 0 → c = 0) :
    (A.map (Int.castRingHom ℚ)).rank = d := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let f := Int.castRingHom (ZMod 7)
  let g := Int.castRingHom ℚ
  let S := A.map f
  have hker : LinearMap.ker S.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.2 h
  obtain ⟨l,hl⟩ := S.mulVecLin.exists_leftInverse_of_injective hker
  let W := LinearMap.toMatrix' l
  have hW : W * S = 1 := by
    apply Matrix.toLin'.injective
    change Matrix.toLin' (LinearMap.toMatrix' l * S) = _
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hl
  let U : Matrix (Fin d) (Fin r) ℤ := fun i j => ((W i j).val:ℤ)
  have hU : U.map f = W := by
    ext i j
    change (((W i j).val:ℤ) : ZMod 7) = _
    simp
  have hmul : (U*A).map f = 1 := by
    rw [Matrix.map_mul, hU]; exact hW
  have hdet : (U*A).det ≠ 0 := by
    intro h0
    have h1 := f.map_det (U*A)
    change f (U*A).det = ((U*A).map f).det at h1
    rw [hmul, Matrix.det_one, h0, map_zero] at h1
    exact zero_ne_one h1
  have hdetQ : ((U*A).map g).det ≠ 0 := by
    change (g.mapMatrix (U*A)).det ≠ 0
    rw [← g.map_det]
    change ((U*A).det : ℚ) ≠ 0
    exact_mod_cast hdet
  have hr := Matrix.rank_of_det_ne_zero hdetQ
  rw [Matrix.map_mul, Fintype.card_fin] at hr
  exact le_antisymm (Matrix.rank_le_width _) (hr.symm.le.trans (Matrix.rank_mul_le_right _ _))

end Cob408

namespace Cob408

theorem entInt_toRat (m i j : ℕ) :
    (entInt m i j : ℚ) = OMA.S_mo_408254.entry m i j := by
  unfold entInt OMA.S_mo_408254.entry
  push_cast
  apply Finset.sum_congr rfl
  intro n _
  split <;> simp

theorem rank_of_kernel (m : ℕ) (h :
    ∀ c : Fin (m/2+1) → F, (∀ r : Fin (m-5), ∑ j, c j * e7 m (r.val+6) j.val = 0) → c = 0) :
    (OMA.S_mo_408254.A m).rank = m/2+1 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A₀ : Matrix (Fin (m-5)) (Fin (m/2+1)) ℤ := fun r j => entInt m (r.val+6) j.val
  have liftQ : A₀.map (Int.castRingHom ℚ) = OMA.S_mo_408254.A m := by
    ext r j
    exact entInt_toRat m (r.val+6) j.val
  rw [← liftQ]
  apply lift_mod_seven_rank A₀
  intro c hc
  apply h
  intro r
  have hr := congrFun hc r
  change ∑ j, (entInt m (r.val+6) j.val : F) * c j = 0 at hr
  have hs : r.val+6 ≤ m := by have := r.isLt; omega
  have he (j : Fin (m/2+1)) :
      (entInt m (r.val+6) j.val : F) * c j = 2^m*(c j*e7 m (r.val+6) j.val) := by
    rw [entInt_mod m (r.val+6) j.val hs]
    ring
  simp_rw [he] at hr
  rw [← Finset.mul_sum] at hr
  have h2 : (2:F) ≠ 0 := by decide
  exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero m h2)

end Cob408

namespace Cob408
open Polynomial
/-- The initial six missed rows determine all columns by the unit lower triangle. -/
theorem kernel_large_of_bridge
    (hcoeff : ∀ (m i : ℕ) (s : Fin 7), i%7 = s.val → ∀ c : Fin (m/2+1) → F,
      (hPoly m c s).coeff i = ∑ j, c j * e7 m i j.val)
    (bridge : ∀ (m : ℕ), 4 ≤ m/7 → ∀ (c : Fin (m/2+1) → F) (w : Fin 7 → F),
      w 6 = 0 → (∀ s (n:ℕ), (hPoly m c s).coeff (7*n+s.val) = if n=0 then w s else 0) →
      ∀ s, w s = 0)
    (m : ℕ) (hm : 4 ≤ m/7) (c : Fin (m/2+1) → F)
    (hc : ∀ r : Fin (m-5), ∑ j, c j * e7 m (r.val+6) j.val = 0) : c = 0 := by
  let w : Fin 7 → F := fun s => (hPoly m c s).coeff s.val
  have vanish : ∀ (i : ℕ), 6 ≤ i → ∑ j, c j * e7 m i j.val = 0 := by
    intro i hi
    by_cases hb : i ≤ m
    · have h := hc ⟨i-6, by omega⟩
      convert h using 1 <;> simp [Nat.sub_add_cancel hi]
    · exact Finset.sum_eq_zero fun j _ => by
        rw [e7_past_degree m i j.val (by omega) (by have := j.isLt; omega), mul_zero]
  have hw6 : w 6 = 0 := by
    change (hPoly m c 6).coeff 6 = 0
    rw [hcoeff m 6 6 (by decide)]
    exact vanish 6 (le_refl 6)
  have hw := bridge m hm c w hw6 (by
    intro s n
    cases n with
    | zero => simp [w]
    | succ n =>
      have hres : (7*(n+1)+s.val)%7=s.val := by have := s.isLt; omega
      rw [hcoeff m _ s hres]
      simpa using vanish (7*(n+1)+s.val) (by omega))
  have allrows (i : ℕ) : ∑ j, c j * e7 m i j.val = 0 := by
    by_cases hi : 6 ≤ i
    · exact vanish i hi
    · let s : Fin 7 := ⟨i, by omega⟩
      rw [← hcoeff m i s (Nat.mod_eq_of_lt s.isLt)]
      exact hw s
  funext j
  have hz : ∀ k (hk : k < m/2+1), c ⟨k,hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let p : Fin (m/2+1) := ⟨k,hk⟩
      have hr := allrows k
      rw [Finset.sum_eq_single p] at hr
      · simpa [p,e7_diag] using hr
      · intro b _ hneq
        by_cases hb : b.val < k
        · rw [show c b = 0 from ih b.val hb b.isLt, zero_mul]
        · have hgt : k < b.val := by
            have hh : b.val ≠ k := fun hh => hneq (Fin.ext hh)
            omega
          rw [e7_upper_zero _ _ _ hgt, mul_zero]
      · simp
  exact hz j.val j.isLt

end Cob408

namespace Cob408

private def smallATable : List (List ℕ) := [[416921, 372737, 1478670, 105, 824174, 1416593, 595494, 445593], [432976, 2842626, 671752, 112, 279424, 1638736, 1196368, 1239888, 1], [482448, 2981898, 2278058, 64, 1409560, 889672, 277200, 1596560, 9, 8733345], [276032, 3178562, 22615316, 19174034, 1114688, 1512832, 673920, 1422912, 65, 69866762, 19173961], [305408, 3408770, 24752278, 41083046, 86614426, 1578560, 1104064, 567552, 897, 78753931, 41082963, 77966633], [337408, 3676674, 25254417, 197951669, 479404937, 572668514, 322048, 75264, 6657, 72964620, 197951582, 248455396, 205923089], [373248, 2146818, 27802643, 209191054, 611018318, 145646723, 237247658, 373248, 49665, 80231437, 209191011, 908813603, 275667013, 835132529], [416921, 2469890, 30838805, 220201114, 1842123997, 7284829026, 3301551117, 6763916082, 372737, 74878990, 220201065, 5977707374, 6112517521, 4347991590, 5140565145], [432976, 2842627, 17448976, 234881192, 1879328064, 706285792, 705880288, 6074762976, 2842627, 67780616, 234881136, 5637424000, 471400784, 353517904, 1309862736, 1], [482448, 2981899, 19055283, 134217856, 1125483568, 10352436432, 31575041952, 49694325536, 19759123, 35729446163, 134217792, 5386895896, 19764450120, 37128256208, 13792468112, 9, 21651341985], [276032, 3178563, 22615326, 153391835, 1209074816, 11544242496, 38923834112, 29126945920, 137396355, 11364935774, 9970459867, 6040912448, 22147437952, 29662791808, 19731428928, 65, 35771782410, 9817068105], [305408, 3408771, 24752282, 175300850, 1428791883, 11946962048, 116367897472, 90732053056, 1882457411, 232283660570, 395485499634, 227680406731, 23892334144, 433255930048, 263738403072, 897, 386760028299, 395312291923, 97520037161], [337408, 3676675, 25254429, 197951700, 1553147053, 13457573235, 125628143104, 157840460800, 13962323459, 185855522333, 69100699860, 435459113645, 312163491187, 423054600704, 466004026880, 6657, 126774499852, 68917428318, 163457212644, 105432621841], [373248, 2146819, 27802649, 209191146, 1684760938, 14104264897, 68956757219, 782758536192, 104155124739, 1131817232921, 3298833989866, 1563830705002, 1924551724225, 908386314979, 1807107863040, 49665, 596006943757, 3298744074339, 1808016303395, 3394373572677, 3420702841969], [416921, 2469891, 30838812, 220201163, 1842124364, 15874767155, 80610997292, 874347694483, 781686890499, 3101055361052, 322961611, 1733325039180, 2985647094067, 1168232330284, 2451579890067, 372737, 3745286361102, 220201065, 942280577902, 2084876688785, 3148264052262, 1766077156505]]
private def smallBTable : List (List ℕ) := [[176933, 899610, 1619670, 565518, 1162389, 435296, 1783361], [16777216, 74433, 74945, 1380928, 961665, 573698, 1088068, 85083914], [18489629, 381154, 512, 103249, 1063426, 624468, 281374, 85494048], [17473541, 6543114752, 1396738, 628505, 444186, 157465, 71452, 85339206, 2182710544], [17938793, 3256531330, 1139824, 211662, 213062, 297388, 1201939, 85099717, 1124559436], [17905700, 48318460813, 56926246091, 1055050, 1239272, 742989, 1258870, 84020058, 38655109936, 21559874376], [17694944, 45114593432, 13959705376, 1325420, 224088, 1579011, 1427522, 85033248, 37666043200, 47246173458], [22194912, 25777883049, 58091398322, 5479446102, 13637936, 8083368, 13014184, 95245600, 8592612117, 19369578755, 4340737362], [35184372088832, 36776875395, 35703134083, 1209207491, 135364800, 403867776, 1477632, 140738026704200, 54896776961, 57044260097, 6175792449], [57449868468, 32255536226, 6442451456, 25828565536, 37634183370, 21513295574, 1525760, 11118762315, 35540964245, 2147486720, 5373755564, 49404916448], [57483141451, 21882094355, 51610289512, 34412812944, 17188710629, 51623515488, 34387209320, 32516940197, 11449158312, 8670218888, 62133616, 24754852], [38867098910, 225708303734, 464024296244, 455562802006, 257910409422, 301221983525, 378469810912, 242956440609, 224827894371, 249376738531, 257871521409, 172251715985, 137463351329], [346292799918, 173510266922, 100362038280, 293335681222, 293369161812, 105574188827, 444189688996, 180620579537, 233844027506, 219534873201, 105670275, 293293311648, 444173236456], [1452484253589, 1337907029939, 2596681843497, 1242992513128, 2290111589171, 2620152988084, 1490708671753, 86550121556, 3695928873636, 921632204417, 2290078582342, 3524615416598, 3524615638187, 1242995793024], [37387154691409, 37386827729129, 37389455680585, 212208235078819, 141328520988013, 211714571110059, 178167466334363, 144037903947557, 35775681979445, 177585651187917, 73173497301640, 2751686619811, 142974970915356, 73137695173513]]

private def dig (D : List (List ℕ)) (k i j : ℕ) : F :=
  (((D.getD k []).getD i 0 / 8^j % 8 : ℕ) : F)

private def smallA (k : Fin 15) : Matrix (Fin (k.val+13-5)) (Fin ((k.val+13)/2+1)) F :=
  fun i j => dig smallATable k.val i.val j.val
private def smallB (k : Fin 15) : Matrix (Fin ((k.val+13)/2+1)) (Fin (k.val+13-5)) F :=
  fun i j => dig smallBTable k.val i.val j.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem smallA_sound : ∀ (k : Fin 15) i j,
    smallA k i j = e7 (k.val+13) (i.val+6) j.val := by
  simp only [e7, Nat.choose_eq_fast_choose]
  exact @of_decide_eq_true _
    (@Nat.decidableForallFin _ _ fun k => @Nat.decidableForallFin _ _ fun i =>
      @Nat.decidableForallFin _ _ fun _j => inferInstance) rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem smallB_sound : ∀ (k : Fin 15) i j,
    (smallB k * smallA k) i j = (1 : Matrix _ _ F) i j := by
  exact @of_decide_eq_true _
    (@Nat.decidableForallFin _ _ fun k => @Nat.decidableForallFin _ _ fun i =>
      @Nat.decidableForallFin _ _ fun _j => inferInstance) rfl

theorem kernel_small (m : ℕ) (hm : 13 ≤ m) (hm' : m < 28) (c : Fin (m/2+1) → F)
    (hc : ∀ r : Fin (m-5), ∑ j, c j * e7 m (r.val+6) j.val = 0) : c = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin 15, m = k.val+13 :=
    ⟨⟨m-13,by omega⟩,by simp [Nat.sub_add_cancel hm]⟩
  have hA : (smallA k).mulVec c = 0 := by
    funext i
    change ∑ j, smallA k i j * c j = 0
    simpa only [smallA_sound,mul_comm] using hc i
  have hB : smallB k * smallA k = 1 := Matrix.ext (smallB_sound k)
  have hh := congrArg (smallB k).mulVec hA
  simpa only [Matrix.mulVec_mulVec,hB,Matrix.one_mulVec,Matrix.mulVec_zero] using hh

end Cob408

namespace Cob408

theorem full_rank_of_cartier
    (hcoeff : ∀ (m i : ℕ) (s : Fin 7), i%7 = s.val → ∀ c : Fin (m/2+1) → F,
      (hPoly m c s).coeff i = ∑ j, c j * e7 m i j.val)
    (bridge : ∀ (m : ℕ), 4 ≤ m/7 → ∀ (c : Fin (m/2+1) → F) (w : Fin 7 → F),
      w 6 = 0 → (∀ s (n:ℕ), (hPoly m c s).coeff (7*n+s.val) = if n=0 then w s else 0) →
      ∀ s, w s = 0) :
    ∀ m : ℕ, 13 ≤ m → (OMA.S_mo_408254.A m).rank = m/2+1 := by
  intro m hm
  apply rank_of_kernel
  by_cases h : 4 ≤ m/7
  · exact kernel_large_of_bridge hcoeff bridge m h
  · exact kernel_small m hm (by omega)

end Cob408

namespace Cob408
open Polynomial Finset
open scoped Polynomial
private theorem qExpand (s : Fin 7) (j : ℕ) :
    (qPoly s)^j = ∑ h ∈ range (j + 1),
      C ((4*(s.val:F))^h*(j.choose h:F))*X^(j+h) := by
  rw [qPoly, mul_pow, add_comm 1, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [mul_pow, one_pow, mul_one, ← C_pow, ← C_eq_natCast, map_mul, pow_add]
  ring

theorem kernelCoeff (a j i : ℕ) (s : Fin 7) :
    ((1+(X:FP))^a*(qPoly s)^j).coeff i =
    ∑ h ∈ range (i/2+1), (4*(s.val:F))^h * (j.choose h:F) *
      (if j + h ≤ i then (a.choose (i-(j+h)):F) else 0) := by
  classical
  let term (h:ℕ) : F := (4*(s.val:F))^h * (j.choose h:F) *
      (if j + h ≤ i then (a.choose (i-(j+h)):F) else 0)
  have ev : ((1+(X:FP))^a*(qPoly s)^j).coeff i = ∑ h ∈ range (j + 1), term h := by
    rw [qExpand, Finset.mul_sum, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro h _
    have e : (1+(X:FP))^a * (C ((4*(s.val:F))^h*(j.choose h:F))*X^(j+h))
      = C ((4*(s.val:F))^h*(j.choose h:F)) * ((1+X)^a*X^(j+h)) := by ring
    rw [e, coeff_C_mul, coeff_mul_X_pow', coeff_one_add_X_pow]
  rw [ev]
  let M := max (j + 1) (i/2+1)
  have a1 : ∑ h ∈ range (j + 1), term h = ∑ h ∈ range M, term h := by
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro h _ hn
    have hh : j < h := by simpa using hn
    simp [term,Nat.choose_eq_zero_of_lt hh]
  rw [a1]
  symm
  apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
  intro h _ hn
  have hh : i / 2 < h := by simpa using hn
  by_cases hj : j < h
  · simp [Nat.choose_eq_zero_of_lt hj]
  · have : ¬ j + h ≤ i := by omega
    simp [this]

end Cob408

namespace Cob408
open Polynomial Finset
theorem coeff_hPoly_eq (m i : ℕ) (s : Fin 7) (hs : i % 7 = s.val) (c : Fin (m/2+1) → F) :
    (hPoly m c s).coeff i = ∑ j, c j * e7 m i j.val := by
  have hcast : (s.val:F) = (i:F) := by rw [←hs,ZMod.natCast_mod]
  unfold hPoly e7
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, coeff_C_mul,kernelCoeff,hcast]
end Cob408

namespace Cob408
noncomputable section
open Polynomial Finset
open scoped Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
def cart (s : Fin 7) (f : FP) : FP :=
  (contract 7 (f*X^(7-s.val))).divX

theorem cart_coeff (s : Fin 7) (f : FP) (n : ℕ) :
    (cart s f).coeff n = f.coeff (7*n+s.val) := by
  rw [cart, coeff_divX, coeff_contract (by decide : 7≠0), coeff_mul_X_pow']
  have hs := s.isLt
  rw [if_pos (by omega : 7-s.val ≤ (n+1)*7)]
  congr 1
  omega

theorem cart_shift (s : Fin 7) (f : FP) :
    cart s f * X = contract 7 (f * X^(7-s.val)) := by
  have h := divX_mul_X_add (contract 7 (f*X^(7-s.val)))
  have hs := s.isLt
  have hz : (contract 7 (f*X^(7-s.val))).coeff 0 = 0 := by
    rw [coeff_contract (by decide : 7≠0), Nat.zero_mul, coeff_mul_X_pow', if_neg (by omega)]
  simpa [cart, hz] using h

theorem cart_mul_expand (s : Fin 7) (f g : FP) :
    cart s (f * expand F 7 g) = cart s f * g := by
  apply mul_right_cancel₀ (X_ne_zero (R:=F))
  rw [cart_shift, mul_right_comm (cart s f) g X, cart_shift,
    mul_right_comm f (expand F 7 g) _, contract_mul_expand (by decide : 7≠0)]

theorem cart_Cmul (s : Fin 7) (v : F) (f : FP) :
    cart s (C v*f) = C v * cart s f := by
  ext n; simp only [cart_coeff,coeff_C_mul]

theorem cart_sum {ι : Type*} (v : Finset ι) (f : ι → FP) (s : Fin 7) :
    cart s (∑ i∈ v,f i) = ∑ i∈ v,cart s (f i) := by
  ext n; simp only [cart_coeff,finsetSum_coeff]

theorem expand_seven (f : FP) : expand F 7 f = f^7 := by
  simpa only [ZMod.frobenius_zmod, map_id] using map_frobenius_expand 7 f

theorem q_degree (s : Fin 7) : (qPoly s).natDegree ≤ 2 := by
  unfold qPoly; compute_degree

theorem g_degree (r s b : Fin 7) : (gPoly r s b).natDegree ≤ 20 := by
  unfold gPoly
  have h1 : ((1+(X:FP))^(r.val+14-2*b.val)).natDegree ≤ r.val+14-2*b.val := by compute_degree
  have h2 : ((qPoly s)^b.val).natDegree ≤ 2*b.val :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (q_degree s) |>.trans_eq (Nat.mul_comm _ _))
  have hz := natDegree_mul_le_of_le h1 h2
  exact hz.trans (by have hb:=b.isLt; have hr:=r.isLt; omega)

theorem cart_g (r s b : Fin 7) : cart s (gPoly r s b) =
    C (gCoef r s b 0) + C (gCoef r s b 1)*X + C (gCoef r s b 2)*X^2 := by
  ext n
  rw [cart_coeff]
  rcases n with _ | _ | _ | n
  · simp [gCoef]
  · simp [gCoef]
  · simp [gCoef]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (g_degree r s b) (by omega))]
    simp

end
end Cob408

namespace Cob408
noncomputable section
open Polynomial Finset
open scoped Polynomial
/-- t^a ↦ t^a(1−t)^(n-a), implemented by two translations and a reversal. -/
def tr (n : ℕ) (p : FP) : FP := (reflect n (p.comp (X-1))).comp (1-X)

theorem tr_add (n : ℕ) (p q : FP) : tr n (p+q) = tr n p + tr n q := by simp [tr,add_comp]
theorem tr_Cmul (n : ℕ) (a : F) (p : FP) : tr n (C a * p) = C a * tr n p := by simp [tr]
theorem tr_C (n : ℕ) (a : F) : tr n (C a) = C a * (1-X)^n := by simp [tr]
theorem tr_sum {ι : Type*} (n : ℕ) (S : Finset ι) (p : ι→FP) : tr n (∑ i∈ S,p i) = ∑ i∈ S,tr n (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tr]
  | insert i S hi ih => simp [hi,tr_add,ih]

theorem tr_mul {m n : ℕ} {p q : FP} (hp:p.natDegree≤ m) (hq:q.natDegree≤ n) :
    tr (m+n) (p*q) = tr m p * tr n q := by
  have h1 : (X-1 : FP).natDegree ≤ 1 := by compute_degree
  have h (u:FP) : (u.comp (X-1)).natDegree ≤ u.natDegree :=
    natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left u.natDegree h1)
  simp only [tr,mul_comp,reflect_mul _ _ ((h p).trans hp) ((h q).trans hq)]
theorem tr_pow {m : ℕ} {p : FP} (hp:p.natDegree≤ m) (k:ℕ) :
    tr (k*m) (p^k) = (tr m p)^k := by
  induction k with
  | zero => simp [tr]
  | succ k ih => rw [Nat.succ_mul,pow_succ,pow_succ,tr_mul (natDegree_pow_le_of_le _ hp) hp,ih]

theorem tr_one (n : ℕ) : tr n 1 = (1-X)^n := by simp [tr]
theorem tr_x : tr 1 X = X := by
  have h : (X-1:FP) = X + C (-1) := by simp; ring
  simp [tr,h,add_comp]
theorem tr_1x : tr 1 (1+X) = 1 := by rw [tr_add,tr_one,tr_x]; ring
theorem tr_q (s:Fin 7) : tr 2 (qPoly s) = uPoly s := by
  unfold qPoly
  rw [show 2=1+1 by decide,tr_mul (by compute_degree : (X:FP).natDegree≤1)
    (by compute_degree : (1 + C (4*(s.val:F))*X).natDegree≤1),tr_x,tr_add,tr_one,tr_Cmul,tr_x]
  simp [uPoly,C_sub]; ring
theorem tr_quad (a b c:F) :
    tr 2 (C a + C b*X + C c*X^2) = C a*(1-X)^2 + C b*X*(1-X) + C c*X^2 := by
  have h : tr 2 X = (1-X)*X := by
    simpa [tr_one,tr_x] using tr_mul (m:=1) (n:=1) (p:=(1:FP)) (q:=X) (by compute_degree; omega) (by compute_degree)
  have hp : tr 2 ((X:FP)^2) = X^2 := by
    simpa [tr_x] using tr_pow (m:=1) (p:=(X:FP)) (by compute_degree) 2
  rw [tr_add,tr_add,tr_C,tr_Cmul,tr_Cmul,h,hp]; ring
end
end Cob408

namespace Cob408
noncomputable section
open Polynomial Finset
open scoped Polynomial
def rem7 (n : ℕ) : Fin 7 := ⟨n%7,Nat.mod_lt _ (by decide)⟩
def blockPoly (m : ℕ) (c : Fin (m/2+1) → F) (b : Fin 7) : FP :=
  ∑ j, if rem7 j.val = b then C (c j) * X^(j.val/7) else 0

private theorem term_split (m j : ℕ) (hj : 2*j≤ m) (s : Fin 7) :
  ((1+X:FP)^14) * ((1+X)^(m-2*j)*(qPoly s)^j) =
     (gPoly (rem7 m) s (rem7 j))*expand F 7 ((1+X)^(m/7-2*(j/7))*(qPoly s)^(j/7)) := by
  have h1 : 14 + (m-2*j) = (m%7+14-2*(j%7)) + 7*(m/7-2*(j/7)) := by omega
  have h2 : j = j%7 + 7*(j/7) := by omega
  simp only [gPoly,rem7,map_mul,map_pow,expand_seven]
  calc
    _ = (1+X)^(14+(m-2*j))*(qPoly s)^j := by rw [pow_add]; ring
    _ = _ := by
      rw [h1,show (qPoly s)^j = (qPoly s)^(j%7)*(qPoly s)^(7*(j/7)) by rw [← pow_add,←h2]]
      simp only [pow_add,pow_mul]
      ring

private theorem cart_identity (m : ℕ) (c : Fin (m/2+1)→F) (w:Fin 7→F) (s:Fin 7)
    (hw:∀ n, (hPoly m c s).coeff (7*n+s.val) = if n=0 then w s else 0) :
    (1+X)^2*C (w s) = ∑ j : Fin (m/2+1), C (c j) * (cart s (gPoly (rem7 m) s (rem7 j.val)) *
      ((1+X)^(m/7-2*(j.val/7))*(qPoly s)^(j.val/7))) := by
  have hc : cart s (hPoly m c s) = C (w s) := by ext n; rw [cart_coeff,hw,coeff_C]
  have he : (1+X:FP)^14 = expand F 7 ((1+X)^2) := by rw [expand_seven,←pow_mul]
  calc
    _ = cart s ((1+X)^14*(hPoly m c s)) := by rw [he,mul_comm (expand F 7 ((1+X)^2)) (hPoly m c s),cart_mul_expand,hc,mul_comm]
    _ = _ := by
      unfold hPoly
      rw [mul_sum,cart_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hj : 2*j.val ≤ m := by have := j.isLt; omega
      rw [show (1+X:FP)^14*(C (c j)*(1+X)^(m-2*j.val)*qPoly s^j.val) =
        C (c j)*((1+X)^14*((1+X)^(m-2*j.val)*qPoly s^j.val)) by ring,
        term_split m j.val hj s, cart_Cmul,cart_mul_expand]

private theorem tr_term (m j : ℕ) (hj : 2*j≤ m) (s : Fin 7) :
  tr (2+m/7) (cart s (gPoly (rem7 m) s (rem7 j)) *
      ((1+X)^(m/7-2*(j/7))*(qPoly s)^(j/7))) =
  fPoly (rem7 m) s (rem7 j) * (uPoly s)^(j/7) := by
  let g := cart s (gPoly (rem7 m) s (rem7 j))
  have hg : (cart s (gPoly (rem7 m) s (rem7 j))).natDegree≤2 := by rw [cart_g]; compute_degree
  have hh : (1+(X:FP)).natDegree≤1 := by compute_degree
  have hl : ((1+(X:FP))^(m/7-2*(j/7))).natDegree≤ m/7-2*(j/7) := by
    simpa using natDegree_pow_le_of_le (m/7-2*(j/7)) hh
  have hr := natDegree_pow_le_of_le (j/7) (q_degree s)
  have he : m/7-2*(j/7)+(j/7)*2=m/7 := by omega
  have hprod := natDegree_mul_le_of_le hl hr
  rw [he] at hprod
  rw [tr_mul hg hprod]
  have hsep := tr_mul hl hr
  rw [he] at hsep
  rw [hsep]
  have hp := tr_pow hh (m/7-2*(j/7))
  simp only [Nat.mul_one,tr_1x,one_pow] at hp
  rw [hp,tr_pow (q_degree s),one_mul,tr_q,cart_g,tr_quad]
  rfl

theorem cartierBridge (m : ℕ) (c : Fin (m/2+1)→F) (w:Fin 7→F)
    (hw:∀ s n, (hPoly m c s).coeff (7*n+s.val) = if n=0 then w s else 0) (s:Fin 7) :
    C (w s)*(1-X)^(m/7) = ∑ b : Fin 7, fPoly (rem7 m) s b * (blockPoly m c b).comp (uPoly s) := by
  have hd : ((1+(X:FP))^2).natDegree≤2 := by compute_degree
  have hc := congrArg (tr (2+m/7)) (cart_identity m c w s (hw s))
  rw [tr_mul hd (by simp : (C (w s)).natDegree ≤ m/7),tr_C,tr_sum] at hc
  have hh : tr 2 ((1+(X:FP))^2)=1 := by
    simpa [tr_1x] using tr_pow (m:=1) (p:=1+(X:FP)) (by compute_degree) 2
  rw [hh,one_mul] at hc
  rw [hc]
  simp only [tr_Cmul]
  calc
    _ = ∑ j : Fin (m/2+1), C (c j)*(fPoly (rem7 m) s (rem7 j.val)*(uPoly s)^(j.val/7)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [tr_term _ _ (by have := j.isLt; omega)]
    _ = _ := by
      classical
      simp only [blockPoly, Polynomial.sum_comp, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (rem7 j.val)]
      · simp; ring
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
end
end Cob408

namespace Cob408
open Polynomial Finset
open scoped Polynomial
abbrev E := QuadraticAlgebra F (3:F) 0
abbrev em := algebraMap F E
def fe0 (a b c t:E) := a*(1-t)^2 + b*t*(1-t)+c*t^2
def fe1 (a b c t:E) := -2*a*(1-t)+b*(1-2*t)+2*c*t
def ue (s:Fin 7) (t:E) := t + em (4*(s.val:F)-1)*t^2
def ud (s:Fin 7) (t:E) := 1 + 2*em (4*(s.val:F)-1)*t
noncomputable def fe (r s b:Fin 7) (t:E) :=
  fe0 (em (gCoef r s b 0)) (em (gCoef r s b 1)) (em (gCoef r s b 2)) t
noncomputable def fd (r s b:Fin 7) (t:E) :=
  fe1 (em (gCoef r s b 0)) (em (gCoef r s b 1)) (em (gCoef r s b 2)) t
theorem eval_f (r s b:Fin 7) (t:E) :
  (fPoly r s b).eval₂ em t = fe r s b t := by simp [fe,fe0,fPoly]
theorem eval_fd (r s b:Fin 7) (t:E) :
  (fPoly r s b).derivative.eval₂ em t = fd r s b t := by
  have two : em (2:F) = (2:E) := by rfl
  simp [fd,fe1,fPoly,derivative_pow,derivative_mul,two] <;> ring
theorem eval_u (s:Fin 7) (t:E) : (uPoly s).eval₂ em t=ue s t := by
  simp [uPoly,ue]
theorem eval_ud (s:Fin 7) (t:E) : (uPoly s).derivative.eval₂ em t=ud s t := by
  have two : em (2:F) = (2:E) := by rfl
  simp [uPoly,ud,derivative_pow,derivative_mul,two] <;> ring
theorem valRows {K:ℕ} {r:Fin 7} {w:Fin 7 → F} {P:Fin 7 → FP}
    (h : ∀ s, C (w s)*(1-X)^K = ∑ b : Fin 7, fPoly r s b * (P b).comp (uPoly s))
    (s:Fin 7) (t:E) (x:F) (hx:ue s t=em x) :
    em (w s) * (1-t)^K = ∑ b, fe r s b t * em ((P b).eval x) := by
  have he := congrArg (fun z:FP => z.eval₂ em t) (h s)
  simpa [eval₂_finsetSum,eval_f,eval_u,hx,← eval₂_at_apply] using he
theorem derRows {K:ℕ} {r:Fin 7} {w:Fin 7 → F} {P:Fin 7 → FP}
    (h : ∀ s, C (w s)*(1-X)^K = ∑ b : Fin 7, fPoly r s b * (P b).comp (uPoly s))
    (s:Fin 7) (t:E) (x:F) (hx:ue s t=em x) :
    em (w s) * (- (K:E)*(1-t)^(K-1)) =
      ∑ b, (fd r s b t * em ((P b).eval x) + (fe r s b t*ud s t)*em ((P b).derivative.eval x)) := by
  have he := congrArg (fun z:FP => z.derivative.eval₂ em t) (h s)
  simp [derivative_mul,derivative_pow,derivative_comp,derivative_sum,eval₂_finsetSum,eval_f,eval_fd,eval_u,eval_ud,hx,← eval₂_at_apply] at he
  simpa [mul_assoc] using he

structure JetNode where
  s : Fin 7
  t : E
  der : Bool
  im : Bool
  wt : F
def proj (i:Bool) : E →ₗ[F] F := if i then QuadraticAlgebra.imₗ 3 0 else QuadraticAlgebra.reₗ 3 0
theorem proj_scaled (i:Bool) (v:E) (a:F) : proj i (v*em a) = proj i v * a := by
  rw [mul_comm,← Algebra.smul_def,LinearMap.map_smul,smul_eq_mul,mul_comm]
def jR (n:JetNode) (K:ℕ) : F :=
  n.wt * proj n.im (if n.der then -(K:E)*(1-n.t)^(K-1) else (1-n.t)^K)
noncomputable def jA (n:JetNode) (r b:Fin 7) : F :=
  n.wt * proj n.im (if n.der then fd r n.s b n.t else fe r n.s b n.t)
noncomputable def jB (n:JetNode) (r b:Fin 7) : F :=
  if n.der then n.wt * proj n.im (fe r n.s b n.t*ud n.s n.t) else 0
theorem jetRow {K:ℕ} {r:Fin 7} {w:Fin 7 → F} {P:Fin 7 → FP}
    (h : ∀ s, C (w s)*(1-X)^K = ∑ b : Fin 7, fPoly r s b * (P b).comp (uPoly s))
    (n:JetNode) (x:F) (hx:ue n.s n.t=em x) :
  jR n K * w n.s = ∑ b, (jA n r b * (P b).eval x + jB n r b*(P b).derivative.eval x) := by
  by_cases hd: n.der = true
  · have he := congrArg (proj n.im) (derRows h n.s n.t x hx)
    rw [mul_comm (em _)] at he
    simp only [map_sum,map_add,proj_scaled] at he
    simpa [jR,jA,jB,hd,mul_assoc,Finset.mul_sum,mul_add] using congrArg (n.wt * ·) he
  · have he := congrArg (proj n.im) (valRows h n.s n.t x hx)
    rw [mul_comm (em _)] at he
    simp only [map_sum,proj_scaled] at he
    simpa [jR,jA,jB,hd,mul_assoc,Finset.mul_sum] using congrArg (n.wt * ·) he
def lsum {α:Type} (l : List α) (g:α → F) : F := (l.map g).sum
theorem jetRel {K:ℕ} {r:Fin 7} {w:Fin 7 → F} {P:Fin 7 → FP}
    (h : ∀ s, C (w s)*(1-X)^K = ∑ b : Fin 7, fPoly r s b * (P b).comp (uPoly s))
    (x:F) (l : List JetNode) (hx: ∀ n∈ l, ue n.s n.t=em x) :
    lsum l (fun n => jR n K * w n.s) =
      ∑ b, (lsum l (fun n=> jA n r b) * (P b).eval x + lsum l (fun n=> jB n r b)*(P b).derivative.eval x) := by
  induction l with
  | nil => simp [lsum]
  | cons n ns ih =>
    simp only [lsum,List.map_cons,List.sum_cons]
    rw [jetRow h n x (hx n (by simp))]
    change _ + lsum ns _ = _
    rw [ih (fun n hn => hx n (by simp [hn])), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp only [lsum]
    ring
def certData (r : Fin 7) (exc : Bool) (i : Fin 10) : F × List JetNode :=
  match r.val, exc, i.val with
  | 0, false, 0 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨0, ⟨1,0⟩, false, false, 6⟩])
  | 0, false, 1 => (4, [⟨4, ⟨3,3⟩, false, false, 1⟩, ⟨2, ⟨4,0⟩, false, false, 5⟩, ⟨5, ⟨5,0⟩, false, false, 4⟩])
  | 0, false, 2 => (0, [⟨3, ⟨5,0⟩, false, false, 1⟩, ⟨4, ⟨0,0⟩, false, false, 4⟩, ⟨6, ⟨3,0⟩, false, false, 1⟩, ⟨1, ⟨2,0⟩, false, false, 4⟩])
  | 0, false, 3 => (0, [⟨3, ⟨5,0⟩, false, false, 1⟩, ⟨1, ⟨0,0⟩, false, false, 3⟩, ⟨5, ⟨4,0⟩, false, false, 1⟩, ⟨6, ⟨0,0⟩, false, false, 5⟩])
  | 0, false, 4 => (1, [⟨5, ⟨2,0⟩, false, false, 1⟩, ⟨4, ⟨3,1⟩, false, true, 3⟩, ⟨1, ⟨1,3⟩, false, false, 2⟩, ⟨4, ⟨3,1⟩, false, false, 5⟩])
  | 0, false, 5 => (5, [⟨6, ⟨5,1⟩, false, false, 1⟩, ⟨4, ⟨3,0⟩, false, false, 5⟩, ⟨2, ⟨5,0⟩, false, false, 2⟩, ⟨1, ⟨1,2⟩, false, true, 4⟩, ⟨3, ⟨4,0⟩, false, false, 5⟩])
  | 0, false, 6 => (2, [⟨6, ⟨5,2⟩, false, false, 1⟩, ⟨6, ⟨5,2⟩, false, true, 4⟩, ⟨5, ⟨2,1⟩, false, true, 5⟩, ⟨2, ⟨2,0⟩, false, false, 2⟩, ⟨3, ⟨6,2⟩, false, false, 2⟩, ⟨1, ⟨6,0⟩, false, false, 2⟩])
  | 0, true, 0 => (6, [⟨0, ⟨4,1⟩, false, true, 1⟩])
  | 0, true, 1 => (4, [⟨4, ⟨3,3⟩, false, false, 1⟩, ⟨2, ⟨4,0⟩, false, false, 5⟩, ⟨5, ⟨5,0⟩, false, false, 4⟩])
  | 0, true, 2 => (0, [⟨3, ⟨5,0⟩, false, false, 1⟩, ⟨4, ⟨0,0⟩, false, false, 4⟩, ⟨6, ⟨3,0⟩, false, false, 1⟩, ⟨1, ⟨2,0⟩, false, false, 4⟩])
  | 0, true, 3 => (0, [⟨3, ⟨5,0⟩, false, false, 1⟩, ⟨1, ⟨0,0⟩, false, false, 3⟩, ⟨5, ⟨4,0⟩, false, false, 1⟩, ⟨6, ⟨0,0⟩, false, false, 5⟩])
  | 0, true, 4 => (6, [⟨4, ⟨2,0⟩, false, false, 1⟩, ⟨2, ⟨6,0⟩, false, false, 3⟩, ⟨1, ⟨1,1⟩, false, false, 4⟩, ⟨5, ⟨3,0⟩, false, false, 4⟩, ⟨5, ⟨1,0⟩, true, false, 2⟩])
  | 0, true, 5 => (5, [⟨2, ⟨5,0⟩, false, false, 1⟩, ⟨1, ⟨1,2⟩, false, false, 3⟩, ⟨3, ⟨4,0⟩, false, false, 2⟩, ⟨3, ⟨1,0⟩, true, false, 1⟩, ⟨5, ⟨2,2⟩, false, false, 5⟩, ⟨4, ⟨3,0⟩, true, false, 4⟩])
  | 1, false, 0 => (0, [⟨1, ⟨0,0⟩, false, false, 1⟩, ⟨0, ⟨1,0⟩, false, false, 6⟩])
  | 1, false, 1 => (0, [⟨2, ⟨0,0⟩, false, false, 1⟩, ⟨4, ⟨0,0⟩, false, false, 6⟩, ⟨3, ⟨5,0⟩, false, false, 5⟩, ⟨5, ⟨0,0⟩, false, false, 3⟩, ⟨4, ⟨6,0⟩, false, false, 3⟩])
  | 1, false, 2 => (0, [⟨3, ⟨5,0⟩, false, false, 1⟩, ⟨0, ⟨1,0⟩, false, false, 1⟩, ⟨1, ⟨2,0⟩, false, false, 5⟩, ⟨6, ⟨3,0⟩, false, false, 1⟩, ⟨5, ⟨0,0⟩, false, false, 4⟩, ⟨0, ⟨0,0⟩, false, false, 1⟩])
  | 1, false, 3 => (1, [⟨0, ⟨5,0⟩, false, false, 1⟩, ⟨3, ⟨6,1⟩, false, true, 1⟩, ⟨6, ⟨6,0⟩, false, false, 3⟩, ⟨1, ⟨1,3⟩, false, true, 4⟩, ⟨4, ⟨3,1⟩, false, true, 4⟩, ⟨1, ⟨1,3⟩, false, false, 6⟩])
  | 1, false, 4 => (3, [⟨1, ⟨4,0⟩, false, false, 1⟩, ⟨1, ⟨5,0⟩, false, false, 3⟩, ⟨0, ⟨4,3⟩, false, false, 3⟩, ⟨2, ⟨3,0⟩, false, false, 1⟩, ⟨5, ⟨2,3⟩, false, false, 3⟩, ⟨4, ⟨3,2⟩, false, false, 2⟩])
  | 1, false, 5 => (2, [⟨3, ⟨6,2⟩, false, true, 1⟩, ⟨4, ⟨5,0⟩, false, false, 4⟩, ⟨1, ⟨3,0⟩, false, false, 1⟩, ⟨3, ⟨6,2⟩, false, false, 3⟩, ⟨0, ⟨4,0⟩, false, false, 6⟩, ⟨5, ⟨2,1⟩, false, true, 1⟩])
  | 1, false, 6 => (5, [⟨0, ⟨2,0⟩, false, false, 1⟩, ⟨1, ⟨1,2⟩, false, false, 3⟩, ⟨0, ⟨6,0⟩, false, false, 3⟩, ⟨3, ⟨4,0⟩, false, false, 3⟩, ⟨2, ⟨5,0⟩, false, false, 1⟩, ⟨5, ⟨2,2⟩, false, false, 2⟩, ⟨1, ⟨1,2⟩, false, true, 1⟩])
  | 1, true, 0 => (0, [⟨1, ⟨0,0⟩, false, false, 1⟩, ⟨0, ⟨1,0⟩, false, false, 6⟩])
  | 1, true, 1 => (0, [⟨2, ⟨0,0⟩, false, false, 1⟩, ⟨4, ⟨0,0⟩, false, false, 6⟩, ⟨3, ⟨5,0⟩, false, false, 5⟩, ⟨5, ⟨0,0⟩, false, false, 3⟩, ⟨4, ⟨6,0⟩, false, false, 3⟩])
  | 1, true, 2 => (5, [⟨2, ⟨5,0⟩, false, false, 1⟩, ⟨3, ⟨1,0⟩, true, false, 1⟩, ⟨3, ⟨4,0⟩, false, false, 1⟩, ⟨5, ⟨2,2⟩, false, false, 5⟩, ⟨4, ⟨3,0⟩, false, false, 3⟩])
  | 1, true, 3 => (5, [⟨0, ⟨2,0⟩, false, false, 1⟩, ⟨1, ⟨1,2⟩, false, false, 6⟩, ⟨2, ⟨5,0⟩, false, false, 2⟩, ⟨5, ⟨2,2⟩, false, false, 5⟩, ⟨4, ⟨3,0⟩, true, false, 2⟩])
  | 1, true, 4 => (0, [⟨3, ⟨5,0⟩, false, false, 1⟩, ⟨0, ⟨1,0⟩, false, false, 1⟩, ⟨1, ⟨2,0⟩, false, false, 5⟩, ⟨6, ⟨3,0⟩, false, false, 1⟩, ⟨5, ⟨0,0⟩, false, false, 4⟩, ⟨0, ⟨0,0⟩, false, false, 1⟩])
  | 1, true, 5 => (2, [⟨0, ⟨4,0⟩, true, false, 1⟩, ⟨2, ⟨2,0⟩, false, false, 5⟩, ⟨3, ⟨6,2⟩, false, false, 1⟩, ⟨3, ⟨6,2⟩, false, true, 2⟩, ⟨6, ⟨5,2⟩, false, false, 2⟩, ⟨4, ⟨1,0⟩, true, false, 3⟩, ⟨5, ⟨2,1⟩, false, false, 2⟩])
  | 2, false, 0 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨1, ⟨0,0⟩, false, false, 3⟩, ⟨0, ⟨1,0⟩, false, false, 3⟩, ⟨2, ⟨0,0⟩, false, false, 4⟩])
  | 2, false, 1 => (0, [⟨4, ⟨0,0⟩, false, false, 1⟩, ⟨6, ⟨0,0⟩, false, false, 4⟩, ⟨3, ⟨5,0⟩, false, false, 2⟩, ⟨6, ⟨3,0⟩, false, false, 1⟩])
  | 2, false, 2 => (6, [⟨0, ⟨4,1⟩, false, true, 1⟩, ⟨4, ⟨2,0⟩, false, false, 1⟩, ⟨3, ⟨6,3⟩, false, false, 4⟩, ⟨5, ⟨3,0⟩, false, false, 6⟩])
  | 2, false, 3 => (4, [⟨0, ⟨4,2⟩, false, true, 1⟩, ⟨5, ⟨5,0⟩, false, false, 6⟩, ⟨3, ⟨2,0⟩, false, false, 6⟩, ⟨6, ⟨5,3⟩, false, false, 3⟩, ⟨4, ⟨3,3⟩, false, true, 5⟩])
  | 2, false, 4 => (2, [⟨4, ⟨5,0⟩, false, false, 1⟩, ⟨6, ⟨5,2⟩, false, false, 4⟩, ⟨0, ⟨4,0⟩, false, false, 1⟩, ⟨2, ⟨2,0⟩, false, false, 1⟩, ⟨1, ⟨6,0⟩, false, false, 6⟩, ⟨3, ⟨6,2⟩, false, true, 2⟩])
  | 2, false, 5 => (1, [⟨0, ⟨3,0⟩, false, false, 1⟩, ⟨1, ⟨1,3⟩, false, false, 4⟩, ⟨6, ⟨6,0⟩, false, false, 4⟩, ⟨0, ⟨5,0⟩, false, false, 2⟩, ⟨4, ⟨3,1⟩, false, true, 4⟩, ⟨2, ⟨1,0⟩, false, false, 3⟩, ⟨6, ⟨4,0⟩, false, false, 3⟩])
  | 2, false, 6 => (1, [⟨3, ⟨6,1⟩, false, false, 1⟩, ⟨3, ⟨6,1⟩, false, true, 5⟩, ⟨4, ⟨3,1⟩, false, true, 4⟩, ⟨6, ⟨4,0⟩, false, false, 5⟩])
  | 2, true, 0 => (3, [⟨0, ⟨4,3⟩, false, true, 1⟩, ⟨5, ⟨2,3⟩, false, false, 1⟩, ⟨6, ⟨1,0⟩, true, false, 1⟩])
  | 2, true, 1 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨1, ⟨0,0⟩, false, false, 3⟩, ⟨0, ⟨1,0⟩, false, false, 3⟩, ⟨2, ⟨0,0⟩, false, false, 4⟩])
  | 2, true, 2 => (0, [⟨4, ⟨0,0⟩, false, false, 1⟩, ⟨6, ⟨0,0⟩, false, false, 4⟩, ⟨3, ⟨5,0⟩, false, false, 2⟩, ⟨6, ⟨3,0⟩, false, false, 1⟩])
  | 2, true, 3 => (1, [⟨0, ⟨3,0⟩, false, false, 1⟩, ⟨1, ⟨1,3⟩, false, true, 2⟩, ⟨0, ⟨5,0⟩, false, false, 6⟩, ⟨4, ⟨3,1⟩, false, false, 3⟩])
  | 2, true, 4 => (2, [⟨0, ⟨4,0⟩, true, false, 1⟩, ⟨3, ⟨6,2⟩, false, false, 4⟩, ⟨5, ⟨2,1⟩, false, true, 5⟩, ⟨4, ⟨1,0⟩, true, false, 1⟩])
  | 2, true, 5 => (6, [⟨0, ⟨4,1⟩, false, true, 1⟩, ⟨6, ⟨5,0⟩, false, false, 6⟩, ⟨6, ⟨5,0⟩, true, false, 2⟩, ⟨5, ⟨1,0⟩, true, false, 5⟩])
  | 3, false, 0 => (4, [⟨4, ⟨3,3⟩, false, true, 1⟩, ⟨4, ⟨3,3⟩, false, false, 2⟩, ⟨5, ⟨6,0⟩, false, false, 3⟩, ⟨5, ⟨5,0⟩, false, false, 5⟩])
  | 3, false, 1 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨1, ⟨0,0⟩, false, false, 6⟩, ⟨2, ⟨0,0⟩, false, false, 3⟩, ⟨0, ⟨1,0⟩, false, false, 1⟩, ⟨3, ⟨0,0⟩, false, false, 6⟩])
  | 3, false, 2 => (0, [⟨4, ⟨0,0⟩, false, false, 1⟩, ⟨4, ⟨6,0⟩, false, false, 5⟩, ⟨1, ⟨2,0⟩, false, false, 2⟩, ⟨3, ⟨5,0⟩, false, false, 1⟩, ⟨6, ⟨3,0⟩, false, false, 3⟩])
  | 3, false, 3 => (1, [⟨4, ⟨3,1⟩, false, true, 1⟩, ⟨5, ⟨2,0⟩, false, false, 5⟩, ⟨3, ⟨6,1⟩, false, true, 1⟩, ⟨6, ⟨6,0⟩, false, false, 4⟩, ⟨1, ⟨1,3⟩, false, true, 4⟩])
  | 3, false, 4 => (0, [⟨1, ⟨0,0⟩, false, false, 1⟩, ⟨2, ⟨0,0⟩, false, false, 4⟩, ⟨0, ⟨1,0⟩, false, false, 5⟩, ⟨5, ⟨0,0⟩, false, false, 5⟩, ⟨4, ⟨6,0⟩, false, false, 4⟩, ⟨1, ⟨2,0⟩, false, false, 5⟩])
  | 3, false, 5 => (5, [⟨4, ⟨3,0⟩, false, false, 1⟩, ⟨5, ⟨2,2⟩, false, true, 6⟩, ⟨6, ⟨5,1⟩, false, false, 2⟩, ⟨1, ⟨1,2⟩, false, false, 3⟩, ⟨3, ⟨1,0⟩, false, false, 5⟩, ⟨1, ⟨1,2⟩, false, true, 4⟩])
  | 3, false, 6 => (6, [⟨1, ⟨1,1⟩, false, true, 1⟩, ⟨4, ⟨4,0⟩, false, false, 5⟩, ⟨5, ⟨3,0⟩, false, false, 4⟩, ⟨3, ⟨6,3⟩, false, true, 1⟩, ⟨6, ⟨5,0⟩, false, false, 1⟩, ⟨4, ⟨2,0⟩, false, false, 2⟩])
  | 3, true, 0 => (2, [⟨4, ⟨5,0⟩, false, false, 1⟩, ⟨4, ⟨1,0⟩, true, false, 3⟩, ⟨6, ⟨5,2⟩, false, false, 3⟩, ⟨6, ⟨5,2⟩, false, true, 1⟩])
  | 3, true, 1 => (6, [⟨4, ⟨2,0⟩, false, false, 1⟩, ⟨4, ⟨4,0⟩, false, false, 2⟩, ⟨5, ⟨1,0⟩, true, false, 2⟩, ⟨5, ⟨3,0⟩, false, false, 6⟩])
  | 3, true, 2 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨1, ⟨0,0⟩, false, false, 6⟩, ⟨2, ⟨0,0⟩, false, false, 3⟩, ⟨0, ⟨1,0⟩, false, false, 1⟩, ⟨3, ⟨0,0⟩, false, false, 6⟩])
  | 3, true, 3 => (0, [⟨4, ⟨0,0⟩, false, false, 1⟩, ⟨4, ⟨6,0⟩, false, false, 5⟩, ⟨1, ⟨2,0⟩, false, false, 2⟩, ⟨3, ⟨5,0⟩, false, false, 1⟩, ⟨6, ⟨3,0⟩, false, false, 3⟩])
  | 3, true, 4 => (1, [⟨4, ⟨3,1⟩, false, true, 1⟩, ⟨5, ⟨2,0⟩, false, false, 5⟩, ⟨3, ⟨6,1⟩, false, true, 1⟩, ⟨6, ⟨6,0⟩, false, false, 4⟩, ⟨1, ⟨1,3⟩, false, true, 4⟩])
  | 3, true, 5 => (0, [⟨1, ⟨0,0⟩, false, false, 1⟩, ⟨2, ⟨0,0⟩, false, false, 4⟩, ⟨0, ⟨1,0⟩, false, false, 5⟩, ⟨5, ⟨0,0⟩, false, false, 5⟩, ⟨4, ⟨6,0⟩, false, false, 4⟩, ⟨1, ⟨2,0⟩, false, false, 5⟩])
  | 4, false, 0 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨1, ⟨0,0⟩, false, false, 6⟩, ⟨0, ⟨1,0⟩, false, false, 1⟩, ⟨3, ⟨0,0⟩, false, false, 6⟩, ⟨4, ⟨0,0⟩, false, false, 6⟩])
  | 4, false, 1 => (6, [⟨1, ⟨1,1⟩, false, true, 1⟩, ⟨0, ⟨4,1⟩, false, true, 4⟩, ⟨3, ⟨6,3⟩, false, true, 4⟩, ⟨5, ⟨3,0⟩, false, false, 5⟩, ⟨6, ⟨5,0⟩, false, false, 1⟩])
  | 4, false, 2 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨2, ⟨0,0⟩, false, false, 4⟩, ⟨5, ⟨0,0⟩, false, false, 3⟩, ⟨5, ⟨4,0⟩, false, false, 3⟩, ⟨3, ⟨0,0⟩, false, false, 1⟩, ⟨1, ⟨2,0⟩, false, false, 5⟩])
  | 4, false, 3 => (5, [⟨5, ⟨2,2⟩, false, false, 1⟩, ⟨1, ⟨1,2⟩, false, true, 3⟩, ⟨5, ⟨2,2⟩, false, true, 6⟩, ⟨6, ⟨5,1⟩, false, false, 2⟩, ⟨3, ⟨4,0⟩, false, false, 6⟩, ⟨3, ⟨1,0⟩, false, false, 1⟩])
  | 4, false, 4 => (4, [⟨2, ⟨4,0⟩, false, false, 1⟩, ⟨4, ⟨3,3⟩, false, false, 4⟩, ⟨0, ⟨4,2⟩, false, true, 6⟩, ⟨4, ⟨3,3⟩, false, true, 3⟩, ⟨0, ⟨4,2⟩, false, false, 1⟩, ⟨3, ⟨3,0⟩, false, false, 6⟩])
  | 4, false, 5 => (1, [⟨5, ⟨2,0⟩, false, false, 1⟩, ⟨0, ⟨5,0⟩, false, false, 5⟩, ⟨2, ⟨1,0⟩, false, false, 2⟩, ⟨3, ⟨6,1⟩, false, false, 3⟩, ⟨0, ⟨3,0⟩, false, false, 1⟩, ⟨4, ⟨3,1⟩, false, false, 6⟩, ⟨6, ⟨4,0⟩, false, false, 5⟩, ⟨1, ⟨1,3⟩, false, false, 5⟩])
  | 4, false, 6 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨1, ⟨0,0⟩, false, false, 3⟩, ⟨2, ⟨0,0⟩, false, false, 1⟩, ⟨0, ⟨1,0⟩, false, false, 1⟩, ⟨5, ⟨4,0⟩, false, false, 1⟩, ⟨3, ⟨0,0⟩, false, false, 2⟩, ⟨6, ⟨0,0⟩, false, false, 5⟩])
  | 4, true, 0 => (4, [⟨0, ⟨4,2⟩, false, true, 1⟩, ⟨6, ⟨5,3⟩, false, false, 1⟩, ⟨5, ⟨6,0⟩, false, false, 2⟩, ⟨1, ⟨1,0⟩, true, false, 2⟩])
  | 4, true, 1 => (3, [⟨0, ⟨4,3⟩, false, true, 1⟩, ⟨6, ⟨1,0⟩, true, false, 4⟩, ⟨5, ⟨2,3⟩, false, true, 5⟩, ⟨4, ⟨3,2⟩, false, true, 2⟩])
  | 4, true, 2 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨1, ⟨0,0⟩, false, false, 6⟩, ⟨0, ⟨1,0⟩, false, false, 1⟩, ⟨3, ⟨0,0⟩, false, false, 6⟩, ⟨4, ⟨0,0⟩, false, false, 6⟩])
  | 4, true, 3 => (5, [⟨5, ⟨2,2⟩, false, false, 1⟩, ⟨5, ⟨2,2⟩, false, true, 3⟩, ⟨6, ⟨5,1⟩, false, false, 4⟩, ⟨4, ⟨3,0⟩, true, false, 3⟩, ⟨1, ⟨1,2⟩, false, true, 5⟩])
  | 4, true, 4 => (6, [⟨0, ⟨4,1⟩, false, true, 1⟩, ⟨5, ⟨1,0⟩, true, false, 1⟩, ⟨5, ⟨3,0⟩, false, false, 2⟩, ⟨1, ⟨1,1⟩, false, true, 1⟩, ⟨6, ⟨5,0⟩, false, false, 4⟩])
  | 4, true, 5 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨2, ⟨0,0⟩, false, false, 4⟩, ⟨5, ⟨0,0⟩, false, false, 3⟩, ⟨5, ⟨4,0⟩, false, false, 3⟩, ⟨3, ⟨0,0⟩, false, false, 1⟩, ⟨1, ⟨2,0⟩, false, false, 5⟩])
  | 5, false, 0 => (0, [⟨6, ⟨3,0⟩, false, false, 1⟩, ⟨3, ⟨0,0⟩, false, false, 6⟩, ⟨4, ⟨6,0⟩, false, false, 3⟩, ⟨3, ⟨5,0⟩, false, false, 2⟩, ⟨1, ⟨2,0⟩, false, false, 3⟩, ⟨0, ⟨0,0⟩, false, false, 2⟩])
  | 5, false, 1 => (0, [⟨6, ⟨3,0⟩, false, false, 1⟩, ⟨3, ⟨0,0⟩, false, false, 5⟩, ⟨4, ⟨6,0⟩, false, false, 1⟩, ⟨2, ⟨0,0⟩, false, false, 5⟩, ⟨3, ⟨5,0⟩, false, false, 4⟩, ⟨0, ⟨1,0⟩, false, false, 2⟩])
  | 5, false, 2 => (5, [⟨1, ⟨1,2⟩, false, true, 1⟩, ⟨0, ⟨6,0⟩, false, false, 3⟩, ⟨2, ⟨5,0⟩, false, false, 3⟩, ⟨6, ⟨5,1⟩, false, true, 1⟩, ⟨1, ⟨1,2⟩, false, false, 2⟩, ⟨4, ⟨3,0⟩, false, false, 4⟩])
  | 5, false, 3 => (1, [⟨1, ⟨1,3⟩, false, false, 1⟩, ⟨0, ⟨3,0⟩, false, false, 1⟩, ⟨4, ⟨3,1⟩, false, false, 6⟩, ⟨6, ⟨6,0⟩, false, false, 6⟩, ⟨0, ⟨5,0⟩, false, false, 5⟩, ⟨5, ⟨2,0⟩, false, false, 1⟩])
  | 5, false, 4 => (2, [⟨5, ⟨2,1⟩, false, true, 1⟩, ⟨1, ⟨3,0⟩, false, false, 5⟩, ⟨5, ⟨2,1⟩, false, false, 3⟩, ⟨0, ⟨4,0⟩, false, false, 3⟩, ⟨3, ⟨6,2⟩, false, false, 3⟩, ⟨4, ⟨1,0⟩, false, false, 6⟩])
  | 5, false, 5 => (3, [⟨6, ⟨2,0⟩, false, false, 1⟩, ⟨2, ⟨3,0⟩, false, false, 4⟩, ⟨1, ⟨4,0⟩, false, false, 3⟩, ⟨5, ⟨2,3⟩, false, false, 2⟩, ⟨0, ⟨4,3⟩, false, false, 4⟩, ⟨4, ⟨3,2⟩, false, false, 4⟩, ⟨3, ⟨6,0⟩, false, false, 1⟩])
  | 5, false, 6 => (6, [⟨0, ⟨4,1⟩, false, false, 1⟩, ⟨1, ⟨1,1⟩, false, false, 1⟩, ⟨3, ⟨6,3⟩, false, false, 6⟩, ⟨6, ⟨5,0⟩, false, false, 4⟩, ⟨1, ⟨1,1⟩, false, true, 4⟩, ⟨5, ⟨1,0⟩, false, false, 4⟩])
  | 5, true, 0 => (6, [⟨0, ⟨4,1⟩, false, true, 1⟩, ⟨1, ⟨1,1⟩, false, true, 6⟩, ⟨6, ⟨5,0⟩, false, false, 5⟩, ⟨3, ⟨6,3⟩, false, true, 6⟩])
  | 5, true, 1 => (2, [⟨1, ⟨6,0⟩, false, false, 1⟩, ⟨5, ⟨2,1⟩, false, false, 6⟩, ⟨3, ⟨6,2⟩, false, false, 3⟩, ⟨4, ⟨5,0⟩, false, false, 3⟩, ⟨0, ⟨4,0⟩, true, false, 4⟩])
  | 5, true, 2 => (3, [⟨0, ⟨4,3⟩, false, true, 1⟩, ⟨6, ⟨2,0⟩, false, false, 4⟩, ⟨5, ⟨2,3⟩, false, true, 6⟩, ⟨4, ⟨3,2⟩, false, true, 6⟩, ⟨3, ⟨6,0⟩, true, false, 3⟩])
  | 5, true, 3 => (0, [⟨6, ⟨3,0⟩, false, false, 1⟩, ⟨3, ⟨0,0⟩, false, false, 6⟩, ⟨4, ⟨6,0⟩, false, false, 3⟩, ⟨3, ⟨5,0⟩, false, false, 2⟩, ⟨1, ⟨2,0⟩, false, false, 3⟩, ⟨0, ⟨0,0⟩, false, false, 2⟩])
  | 5, true, 4 => (0, [⟨6, ⟨3,0⟩, false, false, 1⟩, ⟨3, ⟨0,0⟩, false, false, 5⟩, ⟨4, ⟨6,0⟩, false, false, 1⟩, ⟨2, ⟨0,0⟩, false, false, 5⟩, ⟨3, ⟨5,0⟩, false, false, 4⟩, ⟨0, ⟨1,0⟩, false, false, 2⟩])
  | 5, true, 5 => (5, [⟨1, ⟨1,2⟩, false, true, 1⟩, ⟨0, ⟨2,0⟩, false, false, 5⟩, ⟨5, ⟨2,2⟩, false, true, 2⟩, ⟨2, ⟨5,0⟩, false, false, 3⟩, ⟨6, ⟨5,1⟩, false, true, 4⟩, ⟨1, ⟨1,2⟩, false, false, 5⟩, ⟨3, ⟨4,0⟩, false, false, 1⟩])
  | 6, false, 0 => (2, [⟨0, ⟨4,0⟩, false, false, 1⟩, ⟨6, ⟨5,2⟩, false, false, 6⟩, ⟨6, ⟨5,2⟩, false, true, 1⟩, ⟨1, ⟨3,0⟩, false, false, 1⟩, ⟨3, ⟨6,2⟩, false, false, 6⟩])
  | 6, false, 1 => (6, [⟨5, ⟨1,0⟩, false, false, 1⟩, ⟨1, ⟨1,1⟩, false, true, 4⟩, ⟨3, ⟨6,3⟩, false, true, 4⟩, ⟨5, ⟨3,0⟩, false, false, 6⟩, ⟨0, ⟨4,1⟩, false, true, 4⟩])
  | 6, false, 2 => (6, [⟨1, ⟨1,1⟩, false, true, 1⟩, ⟨3, ⟨6,3⟩, false, true, 2⟩, ⟨4, ⟨2,0⟩, false, false, 3⟩, ⟨4, ⟨4,0⟩, false, false, 4⟩])
  | 6, false, 3 => (1, [⟨0, ⟨5,0⟩, false, false, 1⟩, ⟨1, ⟨1,3⟩, false, true, 3⟩, ⟨4, ⟨3,1⟩, false, false, 6⟩, ⟨6, ⟨4,0⟩, false, false, 1⟩, ⟨0, ⟨3,0⟩, false, false, 2⟩, ⟨2, ⟨1,0⟩, false, false, 4⟩])
  | 6, false, 4 => (6, [⟨3, ⟨6,3⟩, false, true, 1⟩, ⟨2, ⟨6,0⟩, false, false, 5⟩, ⟨0, ⟨4,1⟩, false, true, 4⟩, ⟨1, ⟨1,1⟩, false, false, 1⟩, ⟨5, ⟨3,0⟩, false, false, 5⟩, ⟨6, ⟨5,0⟩, false, false, 1⟩])
  | 6, false, 5 => (6, [⟨5, ⟨1,0⟩, false, false, 1⟩, ⟨1, ⟨1,1⟩, false, true, 6⟩, ⟨3, ⟨6,3⟩, false, true, 6⟩, ⟨4, ⟨2,0⟩, false, false, 2⟩, ⟨6, ⟨5,0⟩, false, false, 1⟩, ⟨1, ⟨1,1⟩, false, false, 3⟩, ⟨0, ⟨4,1⟩, false, false, 1⟩])
  | 6, false, 6 => (0, [⟨0, ⟨0,0⟩, false, false, 1⟩, ⟨1, ⟨0,0⟩, false, false, 6⟩, ⟨2, ⟨0,0⟩, false, false, 6⟩, ⟨0, ⟨1,0⟩, false, false, 2⟩, ⟨5, ⟨0,0⟩, false, false, 4⟩, ⟨4, ⟨0,0⟩, false, false, 6⟩, ⟨5, ⟨4,0⟩, false, false, 5⟩])
  | 6, true, 0 => (5, [⟨5, ⟨2,2⟩, false, true, 1⟩, ⟨6, ⟨5,1⟩, false, true, 2⟩, ⟨1, ⟨1,2⟩, false, true, 1⟩])
  | 6, true, 1 => (1, [⟨4, ⟨3,1⟩, false, true, 1⟩, ⟨3, ⟨6,1⟩, false, true, 6⟩, ⟨1, ⟨1,3⟩, false, true, 5⟩])
  | 6, true, 2 => (2, [⟨5, ⟨2,1⟩, false, true, 1⟩, ⟨6, ⟨5,2⟩, false, true, 5⟩, ⟨3, ⟨6,2⟩, false, true, 6⟩, ⟨0, ⟨4,0⟩, true, false, 4⟩])
  | 6, true, 3 => (4, [⟨4, ⟨3,3⟩, false, true, 1⟩, ⟨6, ⟨5,3⟩, false, true, 6⟩, ⟨0, ⟨4,2⟩, false, true, 4⟩, ⟨1, ⟨1,0⟩, true, false, 1⟩])
  | 6, true, 4 => (1, [⟨4, ⟨3,1⟩, false, true, 1⟩, ⟨5, ⟨2,0⟩, false, false, 1⟩, ⟨4, ⟨3,1⟩, false, false, 2⟩, ⟨6, ⟨4,0⟩, false, false, 4⟩, ⟨0, ⟨3,0⟩, false, false, 5⟩, ⟨3, ⟨6,1⟩, false, false, 3⟩])
  | 6, true, 5 => (6, [⟨3, ⟨6,3⟩, false, true, 1⟩, ⟨2, ⟨6,0⟩, false, false, 5⟩, ⟨0, ⟨4,1⟩, false, true, 4⟩, ⟨1, ⟨1,1⟩, false, false, 1⟩, ⟨5, ⟨3,0⟩, false, false, 5⟩, ⟨6, ⟨5,0⟩, false, false, 1⟩])
  | _, _, _ => (0, [])
def certA (r:Fin 7) (q:Fin 54) : ℕ :=
  match r.val with
  | 0 => (#[137619879756378979359635037332906405, 228982414747562071615063034038699995, 134037248911068683092600896181749686, 184396140678014360350039505228538787, 225864137979692593031501298182147932, 227200568530702552733360421341722152, 4826502457415229594026113099339604, 137118503528232229033304486553526333, 47630599300115857530174631352389174, 179848422432380517461515847260750258, 44864945633846202802421506764555556, 269039578608312994604587323967796255, 182187520081362215650190863424544009, 181686143380809292292412372721989310, 2153415293618777283305389310655350, 48874132336365117685105258307598222, 226773681661202413781955723932393225, 273587296217325470915190877638543694, 223116985687201943781241096577427276, 95279494244558549238298755725985009, 270468800930551877421490641342298806, 271712334125496492684356554834504199, 4845023709512272215966707467215161, 226291025639909588303313988510597778, 181277976402612314119004878570060518, 90731775367823178210391870168124512, 178604889237431878992790942156317693, 135280781951001858745748434437000314, 93070760680732866471751366125758801, 92588103871483103891970077550703241, 2097871417025646171565497192246428, 182595687534725286074314737265508234, 271378344612061698171945067657494597, 139828500506666627265426826103152717, 267703147265662182303371736637395591, 50749095377146320807738120606778180, 136710336074869158609180612712562108, 138028046734575957533042531484835197, 4882046334008360705766004087847530, 270802790288051236045235281748172869, 92161217001982964940565380141374314, 46201376184860185710139621253881699, 89414064708112356080670958653723255, 224434696822998831234767867702817568, 48540142978865759061360617901724159, 47964588813550652042586118529398776, 2116392669122688793506090995171487, 768703797063589914347678039286, 931054665177446249354557021833, 1093405533291302584361436004380, 876937709139494137685597360984, 1039288577253350472692476343531, 822820753101542026016637700135, 985171621215398361023516682682] : Array ℕ)[q.val]!
  | 1 => (#[228590656991472386683700394543715365, 137291278277810421052039101980222859, 5161157679950705639368669336667124, 229069344517546337581619163370454832, 181214578125279764949596300253215837, 227826765358154634473561750914840322, 273250342548841639470302041030918752, 48137814313135516557278494711250119, 49673482741189935472744349451799441, 95273636154133710637855892066185422, 2926243276764824039968020311697182, 49613065509669969784438188813076344, 228591754792580597428831831843369313, 48157536078114491399547982161769819, 183430961358599797738482790300640095, 139933329411677211425030252105051722, 136646976454346099741321507924920517, 272395557598441995255760124934701348, 5844871659961165402246564192141404, 137274594793363293469651056740941138, 49673846097894774010645993727484724, 139840874457783231247254510315725852, 225763308451584799798409244375363390, 94179546189274949552350205295384891, 94888849275018641899828372967043552, 181860820430929172409999927184142196, 5162301867021222341158241626639360, 95365325739649442012807200616301027, 136648831892838841816016310659826351, 94125777127954385426973245526471649, 50412133184652555395967208837297110, 270977160131562984129630459745157594, 272512086385139901041048716113768644, 228975412943851891047755855062961197, 2926614364463369997305178892228718, 272450849665525343981891796044348797, 94887697356954417778603286372225063, 270994562598426046738542706067355194, 138863328764609323249214585514024893, 184501340826199131400333577187542467, 181216487680728520400384752283286212, 49556984881227210898965055719799381, 5846773484416213433599501917365526, 181840379683534267009573151316978673, 272511668911479049127053422542918820, 184408174620882938137661614785531153, 92060379740121341199528981865220158, 1934970364964404324642927429833, 1935105601025697583434369549572, 1935083061677587249079115710225, 1935060522329476914723861870878, 1935037983008735327708688947874, 1935015443660624993353435108527, 1934992904312514658998181269180] : Array ℕ)[q.val]!
  | 2 => (#[13643263932987963988515736252622746, 19100579726708505462262780706122029, 5457262781749892513279677892208059, 28196070689775173876430280809576708, 37291562011855012723799191724005159, 25467439603324344470602055091021103, 909544334704636688416065461480370, 22738754447359370840468555643860606, 13643263978792498939837493313536139, 19100579771520524514502390737643809, 5457262780042211703585848664064089, 28196070643582518807629346410530332, 37291561967035326504379112225148981, 25467439604639291573998452348897248, 909544380706300905543741120832021, 22738754491908552172693547226536254, 13643263977610509204534178537544160, 19100579725327869452205615607219343, 5457262735748236115775109152792734, 28196070645160295811346041774667138, 37291562013234119987341191851998548, 25467439649319889821078758500466568, 909544379327189727314441862159008, 22738754445978723100938749672973887, 13643263932790822991589772938250234, 19100579726905646459198128413216819, 5457262781421334611283041233211192, 28196070689578056338459205092489756, 37291562011657887366195403233664387, 25467439603258651657367570739807525, 909544334704636688392327653930655, 22738754447293670207553993634591386, 13643263978989616477818174883940585, 19100579771323406976502829651497199, 5457262780370793064508776820989250, 28196070643779644165261509539633154, 37291561967232467501276590170461835, 25467439604704992206884528989106810, 909544380706300905557983805361850, 22738754491974268444873313321717898, 13643263977413383846882914432103958, 19100579725524994809828283613302279, 5457262735419662574494278161843671, 28196070644963154814458169682671778, 37291562013037002449351015158574216, 25467439649254173548889497282265038, 909544379327189727319189423668951, 141741569542681931550553928, 141742719030070214949040334, 141742527448838834382625933, 141742335867607453816211532, 141742144286376073249797131, 141741952705144692683382730, 141741761123913312116968329] : Array ℕ)[q.val]!
  | 3 => (#[122789749916272837192257337806295343, 154697756758413117005943099597592888, 55482652346008029825834589742675847, 232028884766128666938275636103986734, 179182432663779026887666455602600542, 295622423010743936166005599007529321, 120969526888813210775579126107046325, 158318885111106752724388931672978820, 53663943331114444419360229157209096, 231973198576141018626245332115500367, 181909927090316417317289613812247224, 293895768200273946231128119587568210, 125518759775354682928224451083877470, 153787834259590967858506648528710319, 50934555126666458456951881925601788, 231118583448614296809726628980201183, 179182432663779030238941640102302183, 293802956831791970561418069581485372, 126427546606976908950063721661628267, 157408962612284603576952480604105855, 54574623467321099203250297830269625, 233791149480323921571706130671038143, 178270615913720175759663745579817625, 295715234379225956519384775676325516, 125518759775354686279499635583586314, 157427524254879497422748762810130943, 52755915399079774727282388271145336, 232936534352797199755187427535753365, 183728256970967004267859067113918943, 296530830234797000312480755874528630, 120969526888813210775579126107048726, 153769272616996118696379492985403390, 54574623467321102554525482329964063, 232880848162809551443157123547257394, 181000762228878821841251091509986425, 298443107782230986270447461969390383, 122789749916272833840982153306596103, 158337446753701601886516087216292952, 50934555126666458456951881925613793, 233846835670311614567405561322242669, 183728256970967007619134251613625386, 298350296413749010600737411963293139, 121880964662404400240307744715072386, 154679195115818223160146817391572602, 53663943331114441068085044657495450, 231062897258626603814027198328999058, 178270615913720175759663745579810422, 1953111050913770502802121248958, 1953111050913770502802121248958, 1953111050913770502802121248958, 1953111050913770502802121248958, 1953111050913770502802121248958, 1953111050913770502802121248958, 1953111050913770502802121248958] : Array ℕ)[q.val]!
  | 4 => (#[91143020040261451173184440095490164, 46577551829521982748198270823899145, 180278386229934992093708776761988313, 91145192131251800190336504499085292, 46575379848862224859316582541702801, 180280349223662026724976823229513027, 91143368408305394643935547282905299, 46577428134081961293981817658400204, 180278300713837353579913809663720205, 91145192133091801062611249316981410, 46575465361739957617298369792543077, 180280472919101281763076592690016999, 91143020039342080212536442155581792, 46577428133621646366665682323606217, 180278649081880968625696835718607147, 91145068436272750581765719522843426, 46575379847942525473700503428912629, 180280472921861939995517690563367066, 91143105553138746031208786212730433, 46577551827221748975057144773172185, 180278300715678148157260311894855572, 91145068437192504693477583811508196, 46575728215985538407042047744111281, 180280349224582820803492029656208919, 91143020037961600596702760735240872, 46577551828142023138564051142148532, 180278386227635196254721777160270935, 91145192131251718084094484135863687, 46575379847482402093419063023118155, 180280349225961932038953182832302219, 91143368406005489329959187558937637, 46577428131782055980005457974668500, 180278300715217176345811329020890423, 91145192132631814526066509235532033, 46575465363119944595679929877097697, 180280472919101418606813293053656862, 91143020038882121044739042073635650, 46577428132241604650789442157690827, 180278649083261010341573075844286579, 91145068437652792297641959850408542, 46575379848402484641497903268737129, 180280472919562007312793990717541209, 91143105553598814673995546457162817, 46577551827221776343804484652908738, 180278300713378297580778632453899066, 91145068436732655000669544053227426, 46575728216445388099850087300506367, 391315155699920662541343513471, 391315155715559946735675465667, 391315155703830483589926501520, 391315155719469767784258453716, 391315155707740304638509489569, 391315155723379588832841441765, 391315155711650125687092477618] : Array ℕ)[q.val]!
  | 5 => (#[3707208009511211705621085383611460, 4591781252618088624064886265076478, 39414505732476885608486491893817, 2845831781567338545138602805228759, 4664732023382794109176434407404703, 4634815521923743461783170366472164, 1910958030327349938815258035206208, 3740142721822923662530050617856882, 5555718291871647935732928655925209, 3670682316218146020638893638777173, 20468841079937339980364181614055, 979539888309285979699377345669631, 3707208019170928973060624564124281, 3684456383719588207062327196366489, 2769019683726957640406785849191472, 5581876812997901568757059441650456, 1943785471942648733302833127284088, 5537702832297627551943000610670890, 75419002472519763206813783715164, 4647467593941329835345789413404478, 5555718295091553691546108382762816, 5489066236612719453057488905079993, 944948872177068890070536093823293, 1884700114056646355436192124533328, 2789979698756059262433958603320795, 1871267672113785454302545097177246, 39414515392194153048025672406638, 3763492908702856915404362809535671, 1943785488042177512368731761472123, 1903262223537852418111995167498100, 4626384481859468590654237028085226, 2833521261050501073162249015223090, 1015684431690272371229792965428020, 2753021214841873696878571449171117, 20468844299843095793543908451662, 5519140713156704221827658387193297, 2789979711635682285686677510671223, 2777834903627731082815447232707055, 3691768004232775644859502565270738, 1031236064194927080676441851445110, 4664732016942982597550074953729489, 998102001010397798188360115472010, 75419018572048542272712417903199, 1926954026316649688836167152855674, 1015684451009706906108871326453662, 938425481369933453350511861199433, 5479462754806836451439879116907951, 1170424026688930718743502652985, 1170424026688930737733749045704, 1170424026688930723491064868822, 1170424026688930742481310437998, 1170424026688930728238626261116, 1170424026688930747228871830292, 1170424026688930732986187653410] : Array ℕ)[q.val]!
  | 6 => (#[39094615197148793195259339764961304, 128230058278008220622420385782693588, 172797513492169777094797628076439438, 39094769733366963294820277943484694, 128229903825510665507901004158848795, 172797691398268877525908733429243291, 39094577037915046112372151929039861, 128230027534610518709909920487547999, 172797528210231964650630037979817329, 39094770274311130237237495824933962, 128229880429866262585608454046545233, 172797706093787717258638024751784656, 39094592004364962741243003400886854, 128230066031474981785026851276991653, 172797498052392752545411405344642890, 39094777509374022654275904075832038, 128229903893128686379977778422439571, 172797706815046606526593113563061046, 39094584634067361863225589366526080, 128230035242998622750058161304049232, 172797520479303765724293929627719879, 39094754789916338270600011329617452, 128229857371857357400917885481946515, 172797690586852627095184612266513219, 39094591936746941869166229137296078, 128230035152841261553092540283016242, 172797536684954373873739486706642088, 39094762070057934727949227254168948, 128229865238488841235818452348373523, 172797683644801338308880366989281563, 39094576925218344658910861489725331, 128230066211789704144761504649478325, 172797520546921786596370703891310655, 39094762475766059926212896608439408, 128229888160793695187019040132514483, 172797667371528701755013641014936904, 39094615129530772323182565501370528, 128230027399374476931559783290789883, 172797498165089453998872695783957420, 39094754294050851909567309623893310, 128229865170870820363741678084782747, 172797668228023632767122278353392102, 39094623288707973332310437706720328, 128230058503401623563539555330905386, 172797528277849985522706812243408105, 39094777960160828433924089605827624, 128229857259160655947456595042631985, 1549600279448850278782694431303, 1549600279448850278824218292906, 1549600279448850278865742154509, 1549600279448850278810377005705, 1549600279448850278851900867308, 1549600279448850278796535718504, 1549600279448850278838059580107] : Array ℕ)[q.val]!
  | _ => 0
def certB (r:Fin 7) (q:Fin 54) : ℕ :=
  match r.val with
  | 0 => (#[188310081131813659185642998487443986215259817645, 25908687492355141921733499413287533316993364075, 185666337380873143960245214385031025448822773743, 21061824149072901486510064238769915934768398713, 72728128199803498653490735761383323842291830100, 25908687507641843488810764976177299921892724817, 862943095199731112672232955644816972788598191102, 5992485558602076329334377577759342430660261389, 208314407522454803079158029179867397851407613582, 25908687461781740797006234243566257961095625259, 192099446953897694021341958945318755427258780800, 14099965993630678481158526658884579473989201182, 150743743442084793033767387688511139256865503261, 25908687492355141989103587757206852794382356603, 85682472260896016976611877732316581283675889391, 23793692613744804703313347690464023476161298001, 92833169105027045949268770012349399561661610267, 25908687507641843333086462669285406780904761828, 130210667746495388548653625922525589217389443062, 10839348882853935358749783159932803900973660639, 205053790388592026053671216505719097813819967929, 25908687461781740762768975935383327004426820797, 192099447305313538530520951608429318829521013404, 153097934223689663122111115778977408068518179496, 154721948356417612288232969018981024027664616766, 25908687492355141853258982914216308120834533001, 185666337380873143960245214385031025448822773743, 21061824149072901452272805809382532472026964732, 92833168767026061462163011427761371293874152108, 25908687507641843244732248178486988333582486919, 130210667815798069010807677566714839243153194654, 5992485558602076322707811508836889133199630463, 188310080853087637739167820579730190465084063549, 25908687461781740647908498341841421776458993739, 192099446953897694021341958945318755427258780800, 14099965993630683556477016194303502276038250228, 154721948235327333942448883540842753386326149611, 25908687492355142110590632139078278418057416781, 36936875456583358391596474658746109038163750597, 23793692613744804791667560789366146856255065738, 47688099749024565279469112469946701718765684828, 25908687507641843400456550485378881474570449908, 130210667746495388548653625922525589217389443062, 10839348882853935040674611851655194153716330122, 191570697963864377116462321505655132973955910148, 25908687461781740674414761589248288448136792580, 36936875199428072237856500560702831966113719925, 18455848342343109326658207454733627133043157006, 18455848342343109029251612319049280629545699862, 18455848342343109157049671767274382386095659862, 18455848342343109231835202851791293798214331063, 18455848342343109367364256019723844729573885006, 18455848342343109116343623202284164789564931862, 18455848342343109197755720332264599982626387862] : Array ℕ)[q.val]!
  | 1 => (#[167643919251808577499962833965542434420037078770, 179238623383163507803195543970386089941041907553, 143605635925159000238558521306809885219158761134, 41434836683550027042858895035039964455051741579, 63368916248704225463030434756943170653007972646, 206873837171990975429730711270840228810545497802, 1279852473590377093659019103022010276411988652722, 27485941961091439578446165401008658429834641611, 444479846005616952712691879534442855222497134433, 207668758490286360729866553741085494981322789734, 40697465509540623584059332502576754152879847445, 1074045125016292431435196352063960274638064636199, 104456648399993682782153509902560380515793070842, 143093073010217333536337036677042481429050376039, 117238339769285572821308097497446536242128843417, 14434481155098856523191742867063443669309644561, 168627679431708842589933459840799050565196716538, 214821255467340320586699141232949598803927079081, 116081926457453763153583280624306198752582094657, 1059060312700388298982700581698128328397379528206, 87797467021459407935950097243697499126810233954, 86407253011164329803863107427550175653113063872, 73030270336499374494007999575729620652497675686, 96613542504014571826756117704661661479886025189, 148198915554448598573768961647144909562842605666, 88552821949156163720147970687093887126105095022, 89648087377026410538560560192916663886006088392, 201399309351617481155587545848536315422200212033, 121790254472879929132067028977325756828645150352, 122416120324612364170160786045149038006451976361, 11010203184574684445904226495643769643031571852, 71676026396008207287753923746691983236033637638, 109704569383666195424689687108423349589101104711, 161458997886815373278718148690041070196796767396, 206679602760512938096979796601166144901917333961, 73109402684008928112683836503391622222605255930, 44449063885571915696209924807566851732748916355, 154486348923022799609926208481492876311582597172, 187952186466682633604480675393208470558093916391, 128187394438922776520679053030630585673757562125, 20840613127027797323794716438357443930975495900, 64509143001643546971147887744079678806050769965, 50126818011686700777961999827608171013394114956, 21029451796864486932753594203182241179745840049, 135116880414626990933161009167387515014520790569, 209251407939779779077868110826957185105115798204, 26717996957599526882506674553473642641529865496, 166079255004126108545683532504536882685665045631, 118921703036921980691567626784449261034253542797, 192545466207053892127761179168408037533763704920, 93840309734913963455933939094482109783065136013, 199676380265433570337846245132101923066807340999, 46682757782996536233760608226532508372882274367, 20229135071032252939580493837344598470470340571] : Array ℕ)[q.val]!
  | 2 => (#[104391903530148139964739708976080754897420360404, 93550756238196680668070637603012706915548734945, 214747517631449809295238914283817173742506513591, 92014867095207498227203067352336838631847008253, 16732918780087665074994312570297956299278501754, 182619737371244325548636128626631912072946670296, 3625705532305787840120780017493908698224809764, 34116882193546118633404129824580532663917181621, 86680620017394089210637021473690525526599496379, 3411688403213956611795590764685964423291024438, 5384604397190518751764563183476010936170133496, 93487810180219161386330068919723356639124205915, 176344893567834728688314721196218626314551544606, 2882940008336909876644402565044023116747986106, 780533840854213261442180245401699826451219610, 153614093159906018875099141892981597933152930815, 3210260141478445960442592809592959125747906801, 93878077306793889089687283947002250256175187182, 1926156269977753046983477571013827718280893656, 151801240938146853804853043468313902167131106363, 201338162234467636907224693263011173436386426312, 61511101403066705744523456988826454080153406263, 2165351915492274802966615795599604536509868494, 31485727940485800298036049850815833293013865901, 141866519750173360378162499569959947090604791025, 61120834700151968122870815522620260370724565410, 637859798959807933145565909272293979449383589860, 182682683865494477126177595959730602376957502082, 6467280391065095550249928633542726392603745927, 212456273916120758939327806129591884683139688892, 1624013948039663937038851390431273093214296822, 63349132672106461626305069572921957859707990604, 90545521202434359218592680353080849060863494061, 185603391297402933862293233374132547303320222735, 13547837193258212304422473333123410766891233026, 2757047245126030498080402717209097853183767739, 1611424803701825035416509943795696275446359157, 155074446780908890082420644952821957537533751564, 4167043514510287647290418907552898894657007879, 183589110559987310477517642019158890752066761609, 11814116964861395650647653613319763024998488037, 850618216501145543660379459397071636408707714372, 213450826582846018033084345116278004069004496140, 63814935546135192184456196288909810767835072118, 101097115807812731891418476639077399876875718371, 62933687783715597169743360078780435767307326256, 2706689897161962920382213549994099118888180994, 90691196828199364899948578920535267913636601092, 90691196721192460097531854639582810257507601092, 90691197363233888912032209712777927074966476342, 90691197256226984109615485431825469418837476342, 90691197149220079307198751763392674114954170693, 90691197042213174504782027482440216458825170693, 90691196935206269702365303201487725569765601092] : Array ℕ)[q.val]!
  | 3 => (#[33577342890308938287035108531686900394920959978, 2731868407599858817926889022082278821551618265, 1850620535461098209760082056768111021038254043, 850231545022636100904637055300123333685750181056, 1060410960695121429727005604646344920109198223545, 152722054491571147435254518326677431868269107478, 1850620542018907797810517503144775291728681288, 5396044968706220654498486046539415752585955, 123029397281993220081055894104427041847675230734, 61342046323834750906500664430826264362176401732, 1850620542018908915604017911647219818576712243, 151936125267927860006010542913143287391576606147, 63451645711541288950580237178785948025699952642, 33053989135813212424738807701624365797210899377, 1850620541993440959130252818441728196576705325, 7194085447279445200609194699387583696594254, 152105181097023098055348611015148910926809657163, 152195104234075456031875405781662385840318044470, 1850620537625811838290354422294863243499506653, 2819993189373297296487537964309741589732243944, 123642673545793356698013625445121233696367817146, 123202049508361246473563363619584346850953256115, 1850620539822360958991838877291544918281744489, 152632134138258187380915749655651744549982539692, 849440218908595077860998647315604509481129755848, 2731868409478066537387447237163864830914057110, 1850620537638545780103666356713890953335670041, 122229080126172394001722015285684289616274249267, 93854696832899881936380024833116841285117614418, 212476055533499582726710765328591764907126774315, 1850620531080735492950510432356792592913558880, 5396045006907055242491994331472550973405209, 123027598294363156607557207117987021928988074026, 93854697264995888503067440480897902238717617404, 1850620531080736641442592208105026133556663285, 124261345191650382979728627262297220162517189235, 121973698089186908178181796348293437282773369235, 33052191203302930581332147664293563053306711892, 1850620531106203084850451824573616827323294009, 7194085453646251006596903346305800744206260, 184009951164176656130999718855190131671106981909, 124351268443776385652641266006179949879865792217, 1850620535473831452470673704787936021709150317, 2819993201884070660850885051402137290698815169, 31377819710131961311796137238173800910307124342, 34197813116345928086829653553742186718691293788, 1850620533277284598054771434041932414418045440, 50357021225961816842660075197052740232195632, 50357021225961816842660075197052740232195632, 50357021225961816842660075197052740232195632, 50357021225961816842660075197052740232195632, 50357021225961816842660075197052740232195632, 50357021225961816842660075197052740232195632, 50357021225961816842660075197052740232195632] : Array ℕ)[q.val]!
  | 4 => (#[137167130485888350006912401136269203073076583998, 28618974593120376868005579481122111176981783784, 172963778591835759513893817573668447229080775460, 49220391803121215251568979248613084200908639235, 120507949120285059071582061412305210278041504461, 113713348260560495200174621506780562544626945328, 75535810740052136373827254418183306422729361, 73523050082076907196018671220880914364644552207, 19452198271841605852969035188181106032443224118, 70305595797722595052642836130266703038100093587, 97336525762438330878033787004034145831391566527, 6080610756637276597880107381825853440760193857, 102944139169021532330443574430004219056785301285, 104339748535944479865097777560330970528314623895, 62946464931009570357836862547503433150263043, 18369522372889737875055480852007954542311818120, 172053755565011557705414613928214247434955678591, 128910377534687382031561486650954260596608450342, 165561296949072540456209604271774449166379019881, 126935663228987222093523151041200608722502066404, 180242166608466198079480441282878751621536085912, 206823480488154783433015711134912804038805678621, 37770854363035455695595410618682313062468863, 52641071800600905341810324446195076214570601279, 7693833850460124869407066656092690724355366685, 128198185562818382482237833514994150927273825517, 637343639592698866839567362895564705245537990231, 168892054082705876006637988871341293602309678119, 163189121571146327235057063909409766207377723612, 174181340007532234228892730669785647556916990144, 75535680023163059623903807697346702423116668, 22027600562303899841594467359799431735703505427, 201413697191412671099810307831598481123402756213, 64198008334474986497895363240903150766684113285, 177231536111921432447606474236933986131024450085, 11544347462041423899577853409676015150132785596, 1059574676767495709181721783451711614418946874303, 87826241941165153628506553032972611506080722315, 62946799029141873270204499005059531458309461, 192390798669192207878136084799815378008135135672, 19668014090526958297466730680419685322518740962, 73834184526611003362925880378613457313406559894, 189045653503950925041266203881876299528688982510, 36857743033467986049099574991037522999491241622, 171208477174562129151893390783620011926780225085, 194246814084254618133522930189681436143365471317, 37767900859144221687894783256309926857514327, 5557256982022442282744465250326060141758093851, 5577040097491563816605221075115549938615383813, 5609412468259217235492318866757394191606377782, 5629195583728338768406422399896355012856695293, 5573443167406268992109126454850286433893090860, 5593226282875390526127657662233167901448707565, 5625598653643043943910327779631091508134402333] : Array ℕ)[q.val]!
  | 5 => (#[108740592166183406607872548843630257516833943203, 79873429745881275399468958684853796569792921819, 8339482487943912794946414285495452649318333889, 127741375632353431803714527282831033786549581233, 182107174861269709212315537222226384627793452294, 180139654346532958129711399295986625730284963900, 68958545131273881331442642330499995924706215137, 14563970119981516005851334236564451175991066406, 1086273483551165876647348644372800201158801218, 122856744540245000772975113878603562331439648046, 131751952623810456857644446476242052499747135856, 211441938331361032385541848242013563750378811421, 138109526588069132448628949779350259471463606671, 123962800475385715710582076854601959739661068739, 113332073358749911442904084362149913645660371033, 165775314502511977515784589264763712619160557039, 113429190668614855085205251672512378486719839400, 13977670646738046270306755410654100613624777728, 170812814356567420957117042884063758276080904931, 70248045164777905050740270956438538767702356992, 1086273490363648070662095219370410689268029149, 189968265907991623896466751612214699345011333527, 133600774805940880378164019569953398367846734597, 73702896532650375449828836535794389835713158832, 78700830985158628951095544306485389356076923810, 146529939602765702518820020442046502408137586519, 12272725510593776819269581946740366423209990814, 118871345746679377145119378115225205992998828983, 67012606382927794419095603844193149414963544265, 193239673642780582067506871353831140550673370779, 33000035068581523593851824970557242246036951036, 854094645725234921178019423024081785235651929676, 1086273023523981403693733303753333670205058554, 167205093626587358015623401824870484932689014076, 195462576593274964616686975418508050121881686031, 144832188883276312616862816355865125842083616612, 120204008341632105477459982205364093156657558002, 65904751540155928878965371280289278035686680058, 100224860202433564517549924320517483848116763750, 81116168964447053640790815601437706410035849246, 182107175176859536374745339779375766235239407478, 180645022879601603375172943709702164792722557377, 1058977581807821331998493196686443010748255467370, 115619721390741560644971906935876342040308128042, 1086273028719294940478129951920730571621551692, 157148077677683841234993758699215573886183213952, 1058563934871015685716782754831562630049938231378, 1253530138067821903657298813729573432832932152, 207758681979149301315546328420116515441067522262, 209648868620027068417819440613260098789288643432, 176575097089613585051888120507099248961004055570, 71728182041593397476866511855603669638806739991, 70778592012645236516210685782651164394325398187, 141253243045140852581527137617597837121666898026] : Array ℕ)[q.val]!
  | 6 => (#[125121012028918992482944388869494515357493994452, 32179935442987546701887916255646618723102760634, 183607095316281031180025001628069430442752186010, 32902918284086290004357431216437159858975225009, 868659055825117603529137793495010443691244294, 93376305656613405492143543696334278100134114201, 62946277116607153987292444848602056040546981, 3010630700085181304430203602569922126235848314, 92219892527184216568088913315963159589537164932, 124457378431295466575276064006509489891373967034, 33922648182279123636878021044937790778539258180, 121935930429031220737155497421260781082370657145, 34260759391265986494448812521017274991337034959, 34302123977107503716030452428175450264037524888, 37767766831518044756173134587562371255887261, 184303100867570032629608463005551895877333071756, 868659045841966170423781907942619027598586672, 92317009327195353888084424384818890343732832602, 31001941059071611788754466309781023470691034398, 32188927549539207058960502835100596544149613860, 154698568216093293244675723172205234526882401416, 154250750215513876588266976401163543684869038688, 75540421529867769620100972109088668283764636, 184945153303038230888905695797662013636820990203, 125121012024551364869513031060567121319037667473, 63376110183188170483900506165571099881465998994, 124297315139854672991375355042533386393328088914, 3819940300592353808011090884747453261545604161, 3953026595230171929911304534259536760417424099, 93376305452920188825416874183890527104619257712, 62946277116608336942028226352686531288318287, 182695273334685847755467793393244399197956269048, 92836766049915164848994679787297108176717022756, 61980501196535432237506219656582960375599140639, 183116114260137845677432136622815510465713634200, 185466707746075417843639879078631895845249332404, 33027012378561305256580295847199416109776162496, 124448386093940729758900535884029091191658053646, 37767766831516901560833578946769507369273070, 154248951854664005076674068292033270444066600388, 3953026602717535504740321441581643366355425221, 1075902938596667376915712275559635971395238532166, 90928594745126030800764329342760394617822650227, 125160578366584001278962268669541274937367012034, 152231074184132485775562418971075158642448746787, 154250750426070509144017222810917794361434094024, 75537241985262777219271227649440630529114101, 7021207616261091681364704753114669604895591135, 3918855417694305767167307785041319610117216231, 26737779878804671176482742785585288589433706291, 23635427680237884883466653551847161659499215387, 20533075481671098969427031965808662207033432711, 13213322758096131624417605962807680260454077236, 10110970559529345710377984376769181498075327867] : Array ℕ)[q.val]!
  | _ => 0
def gTable (r s b:Fin 7) (h:ℕ) : F :=
  let n : ℕ := match r.val, s.val with
    | 0, 0 => 22997769288226398
    | 0, 1 => 22931109649069062
    | 0, 2 => 957656
    | 0, 3 => 11399283069890779
    | 0, 4 => 68459850819376709
    | 0, 5 => 45733675268608397
    | 0, 6 => 47414493594006112
    | 1, 0 => 34296384347847504
    | 1, 1 => 80426794699825764
    | 1, 2 => 941192
    | 1, 3 => 57094175041411606
    | 1, 4 => 34296495405663400
    | 1, 5 => 11403976554749254
    | 1, 6 => 70050825669558013
    | 2, 0 => 45628813678650581
    | 2, 1 => 228975671282613586
    | 2, 2 => 91457802306978752
    | 2, 3 => 45662046926401822
    | 2, 4 => 57193984891885793
    | 2, 5 => 22935913868922873
    | 2, 6 => 58722921476805551
    | 3, 0 => 56994478226197835
    | 3, 1 => 388362351985805886
    | 3, 2 => 366098613834797784
    | 3, 3 => 103389209158838065
    | 3, 4 => 68393482811964226
    | 3, 5 => 45634116179199156
    | 3, 6 => 24464407216411687
    | 4, 0 => 68394157523332138
    | 4, 1 => 479289211534234021
    | 4, 2 => 273839347901107967
    | 4, 3 => 286569110871324607
    | 4, 4 => 80857384605818080
    | 4, 5 => 11437541673382615
    | 4, 6 => 1704597011151321
    | 5, 0 => 268966152691888
    | 5, 1 => 182384661861054231
    | 5, 2 => 547146968905511593
    | 5, 3 => 183982159172668048
    | 5, 4 => 274640933201451864
    | 5, 5 => 92592480806958042
    | 5, 6 => 13141582773243904
    | 6, 0 => 91991077152905400
    | 6, 1 => 457285899749815303
    | 6, 2 => 7622553
    | 6, 3 => 273840125620202511
    | 6, 4 => 456754297148891736
    | 6, 5 => 182952923937508192
    | 6, 6 => 105470068353715297
    | _, _ => 0
  ((n/7^(3*b.val+h)%7:ℕ):F)
def fastg (r s b:Fin 7) (h:Fin 3) : F :=
  let i := 7*h.val+s.val
  ∑ j ∈ range (i/2+1), (4*(s.val:F))^j * (Nat.fast_choose b.val j : F) *
    (if b.val + j ≤ i then (Nat.fast_choose (r.val+14-2*b.val) (i-(b.val+j)):F) else 0)
theorem gFast (r s b:Fin 7) (h:Fin 3) : gCoef r s b h.val=fastg r s b h := by
  simpa [gCoef,gPoly,fastg,Nat.choose_eq_fast_choose] using
    kernelCoeff (r.val+14-2*b.val) b.val (7*h.val+s.val) s
def nt0 (n:JetNode) (r b:Fin 7) : F :=
  let a := em (gTable r n.s b 0)
  let d := em (gTable r n.s b 1)
  let c := em (gTable r n.s b 2)
  n.wt * proj n.im (if n.der then fe1 a d c n.t else fe0 a d c n.t)
def nt1 (n:JetNode) (r b:Fin 7) : F :=
  let a := em (gTable r n.s b 0)
  let d := em (gTable r n.s b 1)
  let c := em (gTable r n.s b 2)
  if n.der then n.wt * proj n.im (fe0 a d c n.t*ud n.s n.t) else 0
def exc (q:Fin 54) := decide (47≤ q.val)
def smPow (q:Fin 54) : ℕ := if q.val<47 then q.val+2 else 1
def smChar (q:Fin 54) : ℕ := q.val-47
def smR (n:JetNode) (q:Fin 54) : F :=
  n.wt * proj n.im (if n.der then -(smChar q:E)*(1-n.t)^48 else (1-n.t)^(smPow q))
def digi (code k:ℕ) : F := (code / 7^k % 7 : ℕ)
def entA (r:Fin 7) (q:Fin 54) (i:Fin 10) (s:Fin 6) : F :=
  digi (certA r q) (6*i.val+s.val)
def entB (r:Fin 7) (q:Fin 54) (s:Fin 6) (i:Fin 10) : F :=
  digi (certB r q) (10*s.val+i.val)
def ctxt (r:Fin 7) (e:Bool) (i:Fin 10) := certData r e i
end Cob408

namespace Cob408
open Polynomial Finset
private def powTable (t:E) (k:ℕ) : E :=
  let raw := (#[67384927283849124819680161856254516892858399977179695852789486070660238742436001250, 1, 397571070974709836436112954951901649667864559865360205531457967816895408580372407375, 331479430268055198006937151833185787251368882090887451907615346680765988529652687390, 265443277407410567170139519674474647327844900766899209897463275402784416588420886197, 199516087758927800145022070730924497900628760078629042009759863547063319543190684092, 133477691539407385148734061938847686460557948547208251067030989340291904975327126099, 2840441519897445379613028194180115465624392118513382062377396726716614719479482078740, 2774143517209380779045803220859694542269082185127919877884066590485708259111287195755, 3170513705157582804557206943725420231010780076083125414099851320195754035192957416585, 3104145995861759511137392977833003087424149211620640955892103965852209356140516593968, 3039038835555056728879433709240447001105696721948589326546623180663360104134573656487, 2973076208308066444014263354251979043934214230818841969485856846845331706755156206838, 2906038305891856481529453685755272013035967743134535540833694969172861450972425128221, 2378422038051335710482169727337215049318580813312232541248393711964894151446912827197, 2311881873648142795090516536194111905188220334582997765415304900577114507456951803412, 2708399926983155349760019217914052256094162799497851723351672057644947901512241112242, 2642778157626353313885764100404054252225725037286713670502896277449207431363616510593, 2576527751109378754076264248303428962338853018789043889416156341511135527121072203176, 2510675092629780776611820951294315070028627095806437328277778369345755276697795969527, 2444811836876360944324861652672839449977210452715969520884148711655708199261154798446, 1916721541485161812709500355571688132380159280837906852649590469706170466839457946686, 1850200460371683137371988835790838842148418006927123917416531486948357773180407137469, 2246730855402149760078188314128855092076488087180068485877294920099148975540587390131, 2180099710558324212964027732935269330036658194636436407051164934983656072151001281450, 2114038147794441743765566897294642411067692916482631597866371954815676113089146203001, 2047879161245861513940540102712188364693038217783496427416839049922535923504423505352, 1982204098169152366908423184340379519552110279804221707788858899412245346629343684503, 1454063940808658411280138949571493749433661793878431166062656728816711524160168311143, 1388324755625100293478893837955129280897784910663890564993414876345797335771803338726, 1784096819809898056891014584331274840347527044400262264630955593328584665563281543388, 1718605286889320816470001286160886614847283917988085115166369629563338700390203985107, 1652920127756709710640867063626702243174199483163058809795401053093832163292774122658, 1586784716112526596363614392611700349161245931121956888691751711283585233555332045809, 1520717545878790888348950994522881642563658489833052706897245921320190874756031424960, 992421804961729701169383942174218769069304041216884620275225187392776419517233776568, 926639976375594580978119063107654816514721619210635567745060632306326220458330557583, 1322376138618542386592875097850944101531826792596831620401205399659621714659187578413, 1255977359348102224740913642182814522618510637345206842482634551878032792289214304764, 1190151122758175770001365059785163769814711423997982813859615825550401084277174970147, 1124259189139066686294598700244026345033499950438600863349731451559219015598957507698, 1058050310471506269986990343886406543778750331089459259823336124523096997166783101417, 530290085525278260942055300654721797427292992789309784868274576096561486126504870625, 464380578042697786577666444761142372720866943073186246305872159461474746851954435640, 860370109448407334331893250672283462191843810058333035010805394951981864134129347670, 794772200841577288214796363919444791411454869946972750485204189113843961106068153853, 727755629501186932371113333699726509308987275911401719618844191734623740248385568372, 661753723837670178801421082309216625984625123388826553993951504033093284258744163523, 596656655845407138485146243773591446208880816798846911350545379425369379309631964906] : Array ℕ)[t.re.val+7*t.im.val]!
  let v := raw/49^k % 49
  ⟨((v%7:ℕ):F),((v/7:ℕ):F)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem jg0 : ∀ s b : Fin 7, ∀ h : Fin 3, fastg 0 s b h = gTable 0 s b h.val := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun s => (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _h => inferInstance))) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem jg1 : ∀ s b : Fin 7, ∀ h : Fin 3, fastg 1 s b h = gTable 1 s b h.val := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun s => (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _h => inferInstance))) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem jg2 : ∀ s b : Fin 7, ∀ h : Fin 3, fastg 2 s b h = gTable 2 s b h.val := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun s => (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _h => inferInstance))) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem jg3 : ∀ s b : Fin 7, ∀ h : Fin 3, fastg 3 s b h = gTable 3 s b h.val := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun s => (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _h => inferInstance))) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem jg4 : ∀ s b : Fin 7, ∀ h : Fin 3, fastg 4 s b h = gTable 4 s b h.val := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun s => (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _h => inferInstance))) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem jg5 : ∀ s b : Fin 7, ∀ h : Fin 3, fastg 5 s b h = gTable 5 s b h.val := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun s => (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _h => inferInstance))) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem jg6 : ∀ s b : Fin 7, ∀ h : Fin 3, fastg 6 s b h = gTable 6 s b h.val := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun s => (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _h => inferInstance))) rfl

theorem gtCheck : ∀ r s b : Fin 7, ∀ h : Fin 3, fastg r s b h = gTable r s b h.val := by
  intro r
  fin_cases r
  · exact jg0
  · exact jg1
  · exact jg2
  · exact jg3
  · exact jg4
  · exact jg5
  · exact jg6
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja0true : ∀ i : Fin 10, ((ctxt 0 true i).2.all (fun n => decide (ue n.s n.t = em (ctxt 0 true i).1) && (true || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja0false : ∀ i : Fin 10, ((ctxt 0 false i).2.all (fun n => decide (ue n.s n.t = em (ctxt 0 false i).1) && (false || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

private theorem jar0 : ∀ (e:Bool) (i:Fin 10), ((ctxt 0 e i).2.all (fun n => decide (ue n.s n.t = em (ctxt 0 e i).1) && (e || !n.der))) = true := by
  intro e
  cases e
  · exact ja0false
  · exact ja0true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja1true : ∀ i : Fin 10, ((ctxt 1 true i).2.all (fun n => decide (ue n.s n.t = em (ctxt 1 true i).1) && (true || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja1false : ∀ i : Fin 10, ((ctxt 1 false i).2.all (fun n => decide (ue n.s n.t = em (ctxt 1 false i).1) && (false || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

private theorem jar1 : ∀ (e:Bool) (i:Fin 10), ((ctxt 1 e i).2.all (fun n => decide (ue n.s n.t = em (ctxt 1 e i).1) && (e || !n.der))) = true := by
  intro e
  cases e
  · exact ja1false
  · exact ja1true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja2true : ∀ i : Fin 10, ((ctxt 2 true i).2.all (fun n => decide (ue n.s n.t = em (ctxt 2 true i).1) && (true || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja2false : ∀ i : Fin 10, ((ctxt 2 false i).2.all (fun n => decide (ue n.s n.t = em (ctxt 2 false i).1) && (false || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

private theorem jar2 : ∀ (e:Bool) (i:Fin 10), ((ctxt 2 e i).2.all (fun n => decide (ue n.s n.t = em (ctxt 2 e i).1) && (e || !n.der))) = true := by
  intro e
  cases e
  · exact ja2false
  · exact ja2true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja3true : ∀ i : Fin 10, ((ctxt 3 true i).2.all (fun n => decide (ue n.s n.t = em (ctxt 3 true i).1) && (true || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja3false : ∀ i : Fin 10, ((ctxt 3 false i).2.all (fun n => decide (ue n.s n.t = em (ctxt 3 false i).1) && (false || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

private theorem jar3 : ∀ (e:Bool) (i:Fin 10), ((ctxt 3 e i).2.all (fun n => decide (ue n.s n.t = em (ctxt 3 e i).1) && (e || !n.der))) = true := by
  intro e
  cases e
  · exact ja3false
  · exact ja3true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja4true : ∀ i : Fin 10, ((ctxt 4 true i).2.all (fun n => decide (ue n.s n.t = em (ctxt 4 true i).1) && (true || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja4false : ∀ i : Fin 10, ((ctxt 4 false i).2.all (fun n => decide (ue n.s n.t = em (ctxt 4 false i).1) && (false || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

private theorem jar4 : ∀ (e:Bool) (i:Fin 10), ((ctxt 4 e i).2.all (fun n => decide (ue n.s n.t = em (ctxt 4 e i).1) && (e || !n.der))) = true := by
  intro e
  cases e
  · exact ja4false
  · exact ja4true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja5true : ∀ i : Fin 10, ((ctxt 5 true i).2.all (fun n => decide (ue n.s n.t = em (ctxt 5 true i).1) && (true || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja5false : ∀ i : Fin 10, ((ctxt 5 false i).2.all (fun n => decide (ue n.s n.t = em (ctxt 5 false i).1) && (false || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

private theorem jar5 : ∀ (e:Bool) (i:Fin 10), ((ctxt 5 e i).2.all (fun n => decide (ue n.s n.t = em (ctxt 5 e i).1) && (e || !n.der))) = true := by
  intro e
  cases e
  · exact ja5false
  · exact ja5true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja6true : ∀ i : Fin 10, ((ctxt 6 true i).2.all (fun n => decide (ue n.s n.t = em (ctxt 6 true i).1) && (true || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ja6false : ∀ i : Fin 10, ((ctxt 6 false i).2.all (fun n => decide (ue n.s n.t = em (ctxt 6 false i).1) && (false || !n.der))) = true := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _i => inferInstance) rfl

private theorem jar6 : ∀ (e:Bool) (i:Fin 10), ((ctxt 6 e i).2.all (fun n => decide (ue n.s n.t = em (ctxt 6 e i).1) && (e || !n.der))) = true := by
  intro e
  cases e
  · exact ja6false
  · exact ja6true

theorem admissChecks : ∀ (r:Fin 7) (e:Bool) (i:Fin 10), ((ctxt r e i).2.all (fun n => decide (ue n.s n.t=em (ctxt r e i).1) && (e || !n.der))) = true := by
  intro r
  fin_cases r
  · exact jar0
  · exact jar1
  · exact jar2
  · exact jar3
  · exact jar4
  · exact jar5
  · exact jar6
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_00_0 : ∀ b:Fin 7, lsum (ctxt 0 false 0).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false 0).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_00_1 : ∀ b:Fin 7, lsum (ctxt 0 false 1).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false 1).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_00_2 : ∀ b:Fin 7, lsum (ctxt 0 false 2).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false 2).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_00_3 : ∀ b:Fin 7, lsum (ctxt 0 false 3).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false 3).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_00_4 : ∀ b:Fin 7, lsum (ctxt 0 false 4).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false 4).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_00_5 : ∀ b:Fin 7, lsum (ctxt 0 false 5).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false 5).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_00_6 : ∀ b:Fin 7, lsum (ctxt 0 false 6).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false 6).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_00_7 : ∀ b:Fin 7, lsum (ctxt 0 false 7).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false 7).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_00_8 : ∀ b:Fin 7, lsum (ctxt 0 false 8).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false 8).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_00_9 : ∀ b:Fin 7, lsum (ctxt 0 false 9).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false 9).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_01_0 : ∀ b:Fin 7, lsum (ctxt 0 true 0).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true 0).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_01_1 : ∀ b:Fin 7, lsum (ctxt 0 true 1).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true 1).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_01_2 : ∀ b:Fin 7, lsum (ctxt 0 true 2).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true 2).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_01_3 : ∀ b:Fin 7, lsum (ctxt 0 true 3).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true 3).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_01_4 : ∀ b:Fin 7, lsum (ctxt 0 true 4).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true 4).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_01_5 : ∀ b:Fin 7, lsum (ctxt 0 true 5).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true 5).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_01_6 : ∀ b:Fin 7, lsum (ctxt 0 true 6).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true 6).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_01_7 : ∀ b:Fin 7, lsum (ctxt 0 true 7).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true 7).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_01_8 : ∀ b:Fin 7, lsum (ctxt 0 true 8).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true 8).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_01_9 : ∀ b:Fin 7, lsum (ctxt 0 true 9).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true 9).2 (fun n => nt1 n 0 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_10_0 : ∀ b:Fin 7, lsum (ctxt 1 false 0).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false 0).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_10_1 : ∀ b:Fin 7, lsum (ctxt 1 false 1).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false 1).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_10_2 : ∀ b:Fin 7, lsum (ctxt 1 false 2).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false 2).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_10_3 : ∀ b:Fin 7, lsum (ctxt 1 false 3).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false 3).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_10_4 : ∀ b:Fin 7, lsum (ctxt 1 false 4).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false 4).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_10_5 : ∀ b:Fin 7, lsum (ctxt 1 false 5).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false 5).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_10_6 : ∀ b:Fin 7, lsum (ctxt 1 false 6).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false 6).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_10_7 : ∀ b:Fin 7, lsum (ctxt 1 false 7).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false 7).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_10_8 : ∀ b:Fin 7, lsum (ctxt 1 false 8).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false 8).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_10_9 : ∀ b:Fin 7, lsum (ctxt 1 false 9).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false 9).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_11_0 : ∀ b:Fin 7, lsum (ctxt 1 true 0).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true 0).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_11_1 : ∀ b:Fin 7, lsum (ctxt 1 true 1).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true 1).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_11_2 : ∀ b:Fin 7, lsum (ctxt 1 true 2).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true 2).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_11_3 : ∀ b:Fin 7, lsum (ctxt 1 true 3).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true 3).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_11_4 : ∀ b:Fin 7, lsum (ctxt 1 true 4).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true 4).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_11_5 : ∀ b:Fin 7, lsum (ctxt 1 true 5).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true 5).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_11_6 : ∀ b:Fin 7, lsum (ctxt 1 true 6).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true 6).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_11_7 : ∀ b:Fin 7, lsum (ctxt 1 true 7).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true 7).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_11_8 : ∀ b:Fin 7, lsum (ctxt 1 true 8).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true 8).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_11_9 : ∀ b:Fin 7, lsum (ctxt 1 true 9).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true 9).2 (fun n => nt1 n 1 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_20_0 : ∀ b:Fin 7, lsum (ctxt 2 false 0).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false 0).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_20_1 : ∀ b:Fin 7, lsum (ctxt 2 false 1).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false 1).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_20_2 : ∀ b:Fin 7, lsum (ctxt 2 false 2).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false 2).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_20_3 : ∀ b:Fin 7, lsum (ctxt 2 false 3).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false 3).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_20_4 : ∀ b:Fin 7, lsum (ctxt 2 false 4).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false 4).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_20_5 : ∀ b:Fin 7, lsum (ctxt 2 false 5).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false 5).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_20_6 : ∀ b:Fin 7, lsum (ctxt 2 false 6).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false 6).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_20_7 : ∀ b:Fin 7, lsum (ctxt 2 false 7).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false 7).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_20_8 : ∀ b:Fin 7, lsum (ctxt 2 false 8).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false 8).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_20_9 : ∀ b:Fin 7, lsum (ctxt 2 false 9).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false 9).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_21_0 : ∀ b:Fin 7, lsum (ctxt 2 true 0).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true 0).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_21_1 : ∀ b:Fin 7, lsum (ctxt 2 true 1).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true 1).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_21_2 : ∀ b:Fin 7, lsum (ctxt 2 true 2).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true 2).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_21_3 : ∀ b:Fin 7, lsum (ctxt 2 true 3).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true 3).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_21_4 : ∀ b:Fin 7, lsum (ctxt 2 true 4).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true 4).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_21_5 : ∀ b:Fin 7, lsum (ctxt 2 true 5).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true 5).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_21_6 : ∀ b:Fin 7, lsum (ctxt 2 true 6).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true 6).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_21_7 : ∀ b:Fin 7, lsum (ctxt 2 true 7).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true 7).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_21_8 : ∀ b:Fin 7, lsum (ctxt 2 true 8).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true 8).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_21_9 : ∀ b:Fin 7, lsum (ctxt 2 true 9).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true 9).2 (fun n => nt1 n 2 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_30_0 : ∀ b:Fin 7, lsum (ctxt 3 false 0).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false 0).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_30_1 : ∀ b:Fin 7, lsum (ctxt 3 false 1).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false 1).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_30_2 : ∀ b:Fin 7, lsum (ctxt 3 false 2).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false 2).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_30_3 : ∀ b:Fin 7, lsum (ctxt 3 false 3).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false 3).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_30_4 : ∀ b:Fin 7, lsum (ctxt 3 false 4).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false 4).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_30_5 : ∀ b:Fin 7, lsum (ctxt 3 false 5).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false 5).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_30_6 : ∀ b:Fin 7, lsum (ctxt 3 false 6).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false 6).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_30_7 : ∀ b:Fin 7, lsum (ctxt 3 false 7).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false 7).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_30_8 : ∀ b:Fin 7, lsum (ctxt 3 false 8).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false 8).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_30_9 : ∀ b:Fin 7, lsum (ctxt 3 false 9).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false 9).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_31_0 : ∀ b:Fin 7, lsum (ctxt 3 true 0).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true 0).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_31_1 : ∀ b:Fin 7, lsum (ctxt 3 true 1).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true 1).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_31_2 : ∀ b:Fin 7, lsum (ctxt 3 true 2).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true 2).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_31_3 : ∀ b:Fin 7, lsum (ctxt 3 true 3).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true 3).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_31_4 : ∀ b:Fin 7, lsum (ctxt 3 true 4).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true 4).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_31_5 : ∀ b:Fin 7, lsum (ctxt 3 true 5).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true 5).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_31_6 : ∀ b:Fin 7, lsum (ctxt 3 true 6).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true 6).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_31_7 : ∀ b:Fin 7, lsum (ctxt 3 true 7).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true 7).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_31_8 : ∀ b:Fin 7, lsum (ctxt 3 true 8).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true 8).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_31_9 : ∀ b:Fin 7, lsum (ctxt 3 true 9).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true 9).2 (fun n => nt1 n 3 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_40_0 : ∀ b:Fin 7, lsum (ctxt 4 false 0).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false 0).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_40_1 : ∀ b:Fin 7, lsum (ctxt 4 false 1).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false 1).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_40_2 : ∀ b:Fin 7, lsum (ctxt 4 false 2).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false 2).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_40_3 : ∀ b:Fin 7, lsum (ctxt 4 false 3).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false 3).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_40_4 : ∀ b:Fin 7, lsum (ctxt 4 false 4).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false 4).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_40_5 : ∀ b:Fin 7, lsum (ctxt 4 false 5).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false 5).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_40_6 : ∀ b:Fin 7, lsum (ctxt 4 false 6).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false 6).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_40_7 : ∀ b:Fin 7, lsum (ctxt 4 false 7).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false 7).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_40_8 : ∀ b:Fin 7, lsum (ctxt 4 false 8).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false 8).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_40_9 : ∀ b:Fin 7, lsum (ctxt 4 false 9).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false 9).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_41_0 : ∀ b:Fin 7, lsum (ctxt 4 true 0).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true 0).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_41_1 : ∀ b:Fin 7, lsum (ctxt 4 true 1).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true 1).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_41_2 : ∀ b:Fin 7, lsum (ctxt 4 true 2).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true 2).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_41_3 : ∀ b:Fin 7, lsum (ctxt 4 true 3).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true 3).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_41_4 : ∀ b:Fin 7, lsum (ctxt 4 true 4).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true 4).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_41_5 : ∀ b:Fin 7, lsum (ctxt 4 true 5).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true 5).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_41_6 : ∀ b:Fin 7, lsum (ctxt 4 true 6).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true 6).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_41_7 : ∀ b:Fin 7, lsum (ctxt 4 true 7).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true 7).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_41_8 : ∀ b:Fin 7, lsum (ctxt 4 true 8).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true 8).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_41_9 : ∀ b:Fin 7, lsum (ctxt 4 true 9).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true 9).2 (fun n => nt1 n 4 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_50_0 : ∀ b:Fin 7, lsum (ctxt 5 false 0).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false 0).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_50_1 : ∀ b:Fin 7, lsum (ctxt 5 false 1).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false 1).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_50_2 : ∀ b:Fin 7, lsum (ctxt 5 false 2).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false 2).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_50_3 : ∀ b:Fin 7, lsum (ctxt 5 false 3).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false 3).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_50_4 : ∀ b:Fin 7, lsum (ctxt 5 false 4).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false 4).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_50_5 : ∀ b:Fin 7, lsum (ctxt 5 false 5).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false 5).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_50_6 : ∀ b:Fin 7, lsum (ctxt 5 false 6).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false 6).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_50_7 : ∀ b:Fin 7, lsum (ctxt 5 false 7).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false 7).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_50_8 : ∀ b:Fin 7, lsum (ctxt 5 false 8).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false 8).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_50_9 : ∀ b:Fin 7, lsum (ctxt 5 false 9).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false 9).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_51_0 : ∀ b:Fin 7, lsum (ctxt 5 true 0).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true 0).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_51_1 : ∀ b:Fin 7, lsum (ctxt 5 true 1).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true 1).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_51_2 : ∀ b:Fin 7, lsum (ctxt 5 true 2).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true 2).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_51_3 : ∀ b:Fin 7, lsum (ctxt 5 true 3).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true 3).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_51_4 : ∀ b:Fin 7, lsum (ctxt 5 true 4).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true 4).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_51_5 : ∀ b:Fin 7, lsum (ctxt 5 true 5).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true 5).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_51_6 : ∀ b:Fin 7, lsum (ctxt 5 true 6).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true 6).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_51_7 : ∀ b:Fin 7, lsum (ctxt 5 true 7).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true 7).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_51_8 : ∀ b:Fin 7, lsum (ctxt 5 true 8).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true 8).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_51_9 : ∀ b:Fin 7, lsum (ctxt 5 true 9).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true 9).2 (fun n => nt1 n 5 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_60_0 : ∀ b:Fin 7, lsum (ctxt 6 false 0).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false 0).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_60_1 : ∀ b:Fin 7, lsum (ctxt 6 false 1).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false 1).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_60_2 : ∀ b:Fin 7, lsum (ctxt 6 false 2).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false 2).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_60_3 : ∀ b:Fin 7, lsum (ctxt 6 false 3).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false 3).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_60_4 : ∀ b:Fin 7, lsum (ctxt 6 false 4).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false 4).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_60_5 : ∀ b:Fin 7, lsum (ctxt 6 false 5).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false 5).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_60_6 : ∀ b:Fin 7, lsum (ctxt 6 false 6).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false 6).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_60_7 : ∀ b:Fin 7, lsum (ctxt 6 false 7).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false 7).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_60_8 : ∀ b:Fin 7, lsum (ctxt 6 false 8).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false 8).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_60_9 : ∀ b:Fin 7, lsum (ctxt 6 false 9).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false 9).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_61_0 : ∀ b:Fin 7, lsum (ctxt 6 true 0).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true 0).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_61_1 : ∀ b:Fin 7, lsum (ctxt 6 true 1).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true 1).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_61_2 : ∀ b:Fin 7, lsum (ctxt 6 true 2).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true 2).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_61_3 : ∀ b:Fin 7, lsum (ctxt 6 true 3).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true 3).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_61_4 : ∀ b:Fin 7, lsum (ctxt 6 true 4).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true 4).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_61_5 : ∀ b:Fin 7, lsum (ctxt 6 true 5).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true 5).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_61_6 : ∀ b:Fin 7, lsum (ctxt 6 true 6).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true 6).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_61_7 : ∀ b:Fin 7, lsum (ctxt 6 true 7).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true 7).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_61_8 : ∀ b:Fin 7, lsum (ctxt 6 true 8).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true 8).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem lcl_61_9 : ∀ b:Fin 7, lsum (ctxt 6 true 9).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true 9).2 (fun n => nt1 n 6 b) = 0 :=
  @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem localChecks (r : Fin 7) (e : Bool) (i : Fin 10) (b : Fin 7) :
    lsum (ctxt r e i).2 (fun n => nt0 n r b) = 0 ∧ lsum (ctxt r e i).2 (fun n => nt1 n r b) = 0 := by
  revert b i e r
  have lcl_0_false : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 0 false i).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 false i).2 (fun n => nt1 n 0 b) = 0 :=
    (Fin.cases lcl_00_0 (Fin.cases lcl_00_1 (Fin.cases lcl_00_2 (Fin.cases lcl_00_3 (Fin.cases lcl_00_4 (Fin.cases lcl_00_5 (Fin.cases lcl_00_6 (Fin.cases lcl_00_7 (Fin.cases lcl_00_8 (Fin.cases lcl_00_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_0_true : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 0 true i).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 true i).2 (fun n => nt1 n 0 b) = 0 :=
    (Fin.cases lcl_01_0 (Fin.cases lcl_01_1 (Fin.cases lcl_01_2 (Fin.cases lcl_01_3 (Fin.cases lcl_01_4 (Fin.cases lcl_01_5 (Fin.cases lcl_01_6 (Fin.cases lcl_01_7 (Fin.cases lcl_01_8 (Fin.cases lcl_01_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_0 : ∀ (e : Bool) (i : Fin 10) (b : Fin 7), lsum (ctxt 0 e i).2 (fun n => nt0 n 0 b) = 0 ∧ lsum (ctxt 0 e i).2 (fun n => nt1 n 0 b) = 0 := by
    intro e; cases e
    · exact lcl_0_false
    · exact lcl_0_true
  have lcl_1_false : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 1 false i).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 false i).2 (fun n => nt1 n 1 b) = 0 :=
    (Fin.cases lcl_10_0 (Fin.cases lcl_10_1 (Fin.cases lcl_10_2 (Fin.cases lcl_10_3 (Fin.cases lcl_10_4 (Fin.cases lcl_10_5 (Fin.cases lcl_10_6 (Fin.cases lcl_10_7 (Fin.cases lcl_10_8 (Fin.cases lcl_10_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_1_true : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 1 true i).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 true i).2 (fun n => nt1 n 1 b) = 0 :=
    (Fin.cases lcl_11_0 (Fin.cases lcl_11_1 (Fin.cases lcl_11_2 (Fin.cases lcl_11_3 (Fin.cases lcl_11_4 (Fin.cases lcl_11_5 (Fin.cases lcl_11_6 (Fin.cases lcl_11_7 (Fin.cases lcl_11_8 (Fin.cases lcl_11_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_1 : ∀ (e : Bool) (i : Fin 10) (b : Fin 7), lsum (ctxt 1 e i).2 (fun n => nt0 n 1 b) = 0 ∧ lsum (ctxt 1 e i).2 (fun n => nt1 n 1 b) = 0 := by
    intro e; cases e
    · exact lcl_1_false
    · exact lcl_1_true
  have lcl_2_false : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 2 false i).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 false i).2 (fun n => nt1 n 2 b) = 0 :=
    (Fin.cases lcl_20_0 (Fin.cases lcl_20_1 (Fin.cases lcl_20_2 (Fin.cases lcl_20_3 (Fin.cases lcl_20_4 (Fin.cases lcl_20_5 (Fin.cases lcl_20_6 (Fin.cases lcl_20_7 (Fin.cases lcl_20_8 (Fin.cases lcl_20_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_2_true : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 2 true i).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 true i).2 (fun n => nt1 n 2 b) = 0 :=
    (Fin.cases lcl_21_0 (Fin.cases lcl_21_1 (Fin.cases lcl_21_2 (Fin.cases lcl_21_3 (Fin.cases lcl_21_4 (Fin.cases lcl_21_5 (Fin.cases lcl_21_6 (Fin.cases lcl_21_7 (Fin.cases lcl_21_8 (Fin.cases lcl_21_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_2 : ∀ (e : Bool) (i : Fin 10) (b : Fin 7), lsum (ctxt 2 e i).2 (fun n => nt0 n 2 b) = 0 ∧ lsum (ctxt 2 e i).2 (fun n => nt1 n 2 b) = 0 := by
    intro e; cases e
    · exact lcl_2_false
    · exact lcl_2_true
  have lcl_3_false : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 3 false i).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 false i).2 (fun n => nt1 n 3 b) = 0 :=
    (Fin.cases lcl_30_0 (Fin.cases lcl_30_1 (Fin.cases lcl_30_2 (Fin.cases lcl_30_3 (Fin.cases lcl_30_4 (Fin.cases lcl_30_5 (Fin.cases lcl_30_6 (Fin.cases lcl_30_7 (Fin.cases lcl_30_8 (Fin.cases lcl_30_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_3_true : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 3 true i).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 true i).2 (fun n => nt1 n 3 b) = 0 :=
    (Fin.cases lcl_31_0 (Fin.cases lcl_31_1 (Fin.cases lcl_31_2 (Fin.cases lcl_31_3 (Fin.cases lcl_31_4 (Fin.cases lcl_31_5 (Fin.cases lcl_31_6 (Fin.cases lcl_31_7 (Fin.cases lcl_31_8 (Fin.cases lcl_31_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_3 : ∀ (e : Bool) (i : Fin 10) (b : Fin 7), lsum (ctxt 3 e i).2 (fun n => nt0 n 3 b) = 0 ∧ lsum (ctxt 3 e i).2 (fun n => nt1 n 3 b) = 0 := by
    intro e; cases e
    · exact lcl_3_false
    · exact lcl_3_true
  have lcl_4_false : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 4 false i).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 false i).2 (fun n => nt1 n 4 b) = 0 :=
    (Fin.cases lcl_40_0 (Fin.cases lcl_40_1 (Fin.cases lcl_40_2 (Fin.cases lcl_40_3 (Fin.cases lcl_40_4 (Fin.cases lcl_40_5 (Fin.cases lcl_40_6 (Fin.cases lcl_40_7 (Fin.cases lcl_40_8 (Fin.cases lcl_40_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_4_true : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 4 true i).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 true i).2 (fun n => nt1 n 4 b) = 0 :=
    (Fin.cases lcl_41_0 (Fin.cases lcl_41_1 (Fin.cases lcl_41_2 (Fin.cases lcl_41_3 (Fin.cases lcl_41_4 (Fin.cases lcl_41_5 (Fin.cases lcl_41_6 (Fin.cases lcl_41_7 (Fin.cases lcl_41_8 (Fin.cases lcl_41_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_4 : ∀ (e : Bool) (i : Fin 10) (b : Fin 7), lsum (ctxt 4 e i).2 (fun n => nt0 n 4 b) = 0 ∧ lsum (ctxt 4 e i).2 (fun n => nt1 n 4 b) = 0 := by
    intro e; cases e
    · exact lcl_4_false
    · exact lcl_4_true
  have lcl_5_false : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 5 false i).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 false i).2 (fun n => nt1 n 5 b) = 0 :=
    (Fin.cases lcl_50_0 (Fin.cases lcl_50_1 (Fin.cases lcl_50_2 (Fin.cases lcl_50_3 (Fin.cases lcl_50_4 (Fin.cases lcl_50_5 (Fin.cases lcl_50_6 (Fin.cases lcl_50_7 (Fin.cases lcl_50_8 (Fin.cases lcl_50_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_5_true : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 5 true i).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 true i).2 (fun n => nt1 n 5 b) = 0 :=
    (Fin.cases lcl_51_0 (Fin.cases lcl_51_1 (Fin.cases lcl_51_2 (Fin.cases lcl_51_3 (Fin.cases lcl_51_4 (Fin.cases lcl_51_5 (Fin.cases lcl_51_6 (Fin.cases lcl_51_7 (Fin.cases lcl_51_8 (Fin.cases lcl_51_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_5 : ∀ (e : Bool) (i : Fin 10) (b : Fin 7), lsum (ctxt 5 e i).2 (fun n => nt0 n 5 b) = 0 ∧ lsum (ctxt 5 e i).2 (fun n => nt1 n 5 b) = 0 := by
    intro e; cases e
    · exact lcl_5_false
    · exact lcl_5_true
  have lcl_6_false : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 6 false i).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 false i).2 (fun n => nt1 n 6 b) = 0 :=
    (Fin.cases lcl_60_0 (Fin.cases lcl_60_1 (Fin.cases lcl_60_2 (Fin.cases lcl_60_3 (Fin.cases lcl_60_4 (Fin.cases lcl_60_5 (Fin.cases lcl_60_6 (Fin.cases lcl_60_7 (Fin.cases lcl_60_8 (Fin.cases lcl_60_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_6_true : ∀ (i : Fin 10) (b : Fin 7), lsum (ctxt 6 true i).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 true i).2 (fun n => nt1 n 6 b) = 0 :=
    (Fin.cases lcl_61_0 (Fin.cases lcl_61_1 (Fin.cases lcl_61_2 (Fin.cases lcl_61_3 (Fin.cases lcl_61_4 (Fin.cases lcl_61_5 (Fin.cases lcl_61_6 (Fin.cases lcl_61_7 (Fin.cases lcl_61_8 (Fin.cases lcl_61_9 (fun i => Fin.elim0 i)))))))))))
  have lcl_6 : ∀ (e : Bool) (i : Fin 10) (b : Fin 7), lsum (ctxt 6 e i).2 (fun n => nt0 n 6 b) = 0 ∧ lsum (ctxt 6 e i).2 (fun n => nt1 n 6 b) = 0 := by
    intro e; cases e
    · exact lcl_6_false
    · exact lcl_6_true
  exact (Fin.cases lcl_0 (Fin.cases lcl_1 (Fin.cases lcl_2 (Fin.cases lcl_3 (Fin.cases lcl_4 (Fin.cases lcl_5 (Fin.cases lcl_6 (fun i => Fin.elim0 i))))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powZeroCheck0 : ∀ b:Fin 7, powTable (⟨((0:Fin 7).val:F),(b.val:F)⟩:E) 0 = 1 := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powZeroCheck1 : ∀ b:Fin 7, powTable (⟨((1:Fin 7).val:F),(b.val:F)⟩:E) 0 = 1 := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powZeroCheck2 : ∀ b:Fin 7, powTable (⟨((2:Fin 7).val:F),(b.val:F)⟩:E) 0 = 1 := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powZeroCheck3 : ∀ b:Fin 7, powTable (⟨((3:Fin 7).val:F),(b.val:F)⟩:E) 0 = 1 := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powZeroCheck4 : ∀ b:Fin 7, powTable (⟨((4:Fin 7).val:F),(b.val:F)⟩:E) 0 = 1 := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powZeroCheck5 : ∀ b:Fin 7, powTable (⟨((5:Fin 7).val:F),(b.val:F)⟩:E) 0 = 1 := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powZeroCheck6 : ∀ b:Fin 7, powTable (⟨((6:Fin 7).val:F),(b.val:F)⟩:E) 0 = 1 := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

private theorem powZeroCheck : ∀ a:Fin 7, ∀ b:Fin 7, powTable (⟨(a.val:F),(b.val:F)⟩:E) 0 = 1 := by
  intro a
  fin_cases a
  · exact powZeroCheck0
  · exact powZeroCheck1
  · exact powZeroCheck2
  · exact powZeroCheck3
  · exact powZeroCheck4
  · exact powZeroCheck5
  · exact powZeroCheck6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powStepCheck0 : ∀ b:Fin 7, ∀ k:Fin 48, powTable (⟨((0:Fin 7).val:F),(b.val:F)⟩:E) (k.val+1) = powTable (⟨((0:Fin 7).val:F),(b.val:F)⟩:E) k.val*(1-(⟨((0:Fin 7).val:F),(b.val:F)⟩:E)) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _k => inferInstance)) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powStepCheck1 : ∀ b:Fin 7, ∀ k:Fin 48, powTable (⟨((1:Fin 7).val:F),(b.val:F)⟩:E) (k.val+1) = powTable (⟨((1:Fin 7).val:F),(b.val:F)⟩:E) k.val*(1-(⟨((1:Fin 7).val:F),(b.val:F)⟩:E)) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _k => inferInstance)) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powStepCheck2 : ∀ b:Fin 7, ∀ k:Fin 48, powTable (⟨((2:Fin 7).val:F),(b.val:F)⟩:E) (k.val+1) = powTable (⟨((2:Fin 7).val:F),(b.val:F)⟩:E) k.val*(1-(⟨((2:Fin 7).val:F),(b.val:F)⟩:E)) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _k => inferInstance)) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powStepCheck3 : ∀ b:Fin 7, ∀ k:Fin 48, powTable (⟨((3:Fin 7).val:F),(b.val:F)⟩:E) (k.val+1) = powTable (⟨((3:Fin 7).val:F),(b.val:F)⟩:E) k.val*(1-(⟨((3:Fin 7).val:F),(b.val:F)⟩:E)) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _k => inferInstance)) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powStepCheck4 : ∀ b:Fin 7, ∀ k:Fin 48, powTable (⟨((4:Fin 7).val:F),(b.val:F)⟩:E) (k.val+1) = powTable (⟨((4:Fin 7).val:F),(b.val:F)⟩:E) k.val*(1-(⟨((4:Fin 7).val:F),(b.val:F)⟩:E)) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _k => inferInstance)) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powStepCheck5 : ∀ b:Fin 7, ∀ k:Fin 48, powTable (⟨((5:Fin 7).val:F),(b.val:F)⟩:E) (k.val+1) = powTable (⟨((5:Fin 7).val:F),(b.val:F)⟩:E) k.val*(1-(⟨((5:Fin 7).val:F),(b.val:F)⟩:E)) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _k => inferInstance)) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powStepCheck6 : ∀ b:Fin 7, ∀ k:Fin 48, powTable (⟨((6:Fin 7).val:F),(b.val:F)⟩:E) (k.val+1) = powTable (⟨((6:Fin 7).val:F),(b.val:F)⟩:E) k.val*(1-(⟨((6:Fin 7).val:F),(b.val:F)⟩:E)) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun b => (@Nat.decidableForallFin _ _ fun _k => inferInstance)) rfl

private theorem powStepCheck : ∀ a:Fin 7, ∀ b:Fin 7, ∀ k:Fin 48, powTable (⟨(a.val:F),(b.val:F)⟩:E) (k.val+1) = powTable (⟨(a.val:F),(b.val:F)⟩:E) k.val*(1-(⟨(a.val:F),(b.val:F)⟩:E)) := by
  intro a
  fin_cases a
  · exact powStepCheck0
  · exact powStepCheck1
  · exact powStepCheck2
  · exact powStepCheck3
  · exact powStepCheck4
  · exact powStepCheck5
  · exact powStepCheck6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powLastCheck0 : ∀ b:Fin 7, powTable (⟨((0:Fin 7).val:F),(b.val:F)⟩:E) 48*(1-(⟨((0:Fin 7).val:F),(b.val:F)⟩:E)) = 1-(⟨((0:Fin 7).val:F),(b.val:F)⟩:E) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powLastCheck1 : ∀ b:Fin 7, powTable (⟨((1:Fin 7).val:F),(b.val:F)⟩:E) 48*(1-(⟨((1:Fin 7).val:F),(b.val:F)⟩:E)) = 1-(⟨((1:Fin 7).val:F),(b.val:F)⟩:E) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powLastCheck2 : ∀ b:Fin 7, powTable (⟨((2:Fin 7).val:F),(b.val:F)⟩:E) 48*(1-(⟨((2:Fin 7).val:F),(b.val:F)⟩:E)) = 1-(⟨((2:Fin 7).val:F),(b.val:F)⟩:E) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powLastCheck3 : ∀ b:Fin 7, powTable (⟨((3:Fin 7).val:F),(b.val:F)⟩:E) 48*(1-(⟨((3:Fin 7).val:F),(b.val:F)⟩:E)) = 1-(⟨((3:Fin 7).val:F),(b.val:F)⟩:E) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powLastCheck4 : ∀ b:Fin 7, powTable (⟨((4:Fin 7).val:F),(b.val:F)⟩:E) 48*(1-(⟨((4:Fin 7).val:F),(b.val:F)⟩:E)) = 1-(⟨((4:Fin 7).val:F),(b.val:F)⟩:E) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powLastCheck5 : ∀ b:Fin 7, powTable (⟨((5:Fin 7).val:F),(b.val:F)⟩:E) 48*(1-(⟨((5:Fin 7).val:F),(b.val:F)⟩:E)) = 1-(⟨((5:Fin 7).val:F),(b.val:F)⟩:E) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem powLastCheck6 : ∀ b:Fin 7, powTable (⟨((6:Fin 7).val:F),(b.val:F)⟩:E) 48*(1-(⟨((6:Fin 7).val:F),(b.val:F)⟩:E)) = 1-(⟨((6:Fin 7).val:F),(b.val:F)⟩:E) := by
  exact @of_decide_eq_true _ (@Nat.decidableForallFin _ _ fun _b => inferInstance) rfl

private theorem powLastCheck : ∀ a:Fin 7, ∀ b:Fin 7, powTable (⟨(a.val:F),(b.val:F)⟩:E) 48*(1-(⟨(a.val:F),(b.val:F)⟩:E)) = 1-(⟨(a.val:F),(b.val:F)⟩:E) := by
  intro a
  fin_cases a
  · exact powLastCheck0
  · exact powLastCheck1
  · exact powLastCheck2
  · exact powLastCheck3
  · exact powLastCheck4
  · exact powLastCheck5
  · exact powLastCheck6

private theorem fastPowDef (k:ℕ) (hk:k≤48) (t:E) :
    powTable t k = (1-t)^k := by
  induction k with
  | zero =>
    rcases t with ⟨a,b⟩
    have t0 := powZeroCheck ⟨a.val,a.val_lt⟩ ⟨b.val,b.val_lt⟩
    simpa only [ZMod.natCast_zmod_val,pow_zero] using t0
  | succ k ih =>
    rcases t with ⟨a,b⟩
    have t1 := powStepCheck ⟨a.val,a.val_lt⟩ ⟨b.val,b.val_lt⟩ (⟨k,by omega⟩:Fin 48)
    simp only [ZMod.natCast_zmod_val] at t1
    rw [pow_succ,←ih (by omega)]
    exact t1

theorem powChecks (a b:Fin 7) : (1-(⟨(a.val:F),(b.val:F)⟩:E))^49 = 1-(⟨(a.val:F),(b.val:F)⟩:E) := by
  rw [show (49:ℕ)=48+1 by rfl,pow_succ,← fastPowDef 48 (by omega)]
  exact powLastCheck a b
private def fastR (n:JetNode) (q:Fin 54) : F :=
  n.wt * proj n.im (if n.der then -(smChar q:E)*powTable n.t 48 else powTable n.t (smPow q))
private theorem fastR_eq (n:JetNode) (q:Fin 54) : smR n q=fastR n q := by
  have le : smPow q≤48 := by unfold smPow; split <;> omega
  simp only [smR,fastR,fastPowDef 48 (by omega),fastPowDef (smPow q) le]
private def rowProp (r:Fin 7) (q:Fin 54) : Prop :=
  ∀ (i:Fin 10) (s:Fin 6), lsum (ctxt r (exc q) i).2 (fun n=> if n.s=s.castSucc then fastR n q else 0) = entA r q i s
private def rowDec (r:Fin 7) (q:Fin 54) : Decidable (rowProp r q) :=
  @Nat.decidableForallFin _ _ fun i => @Nat.decidableForallFin _ _ fun _s => inferInstance
private theorem row_0_0 : rowProp 0 0 := @of_decide_eq_true _ (rowDec 0 0) rfl
private theorem row_0_1 : rowProp 0 1 := @of_decide_eq_true _ (rowDec 0 1) rfl
private theorem row_0_2 : rowProp 0 2 := @of_decide_eq_true _ (rowDec 0 2) rfl
private theorem row_0_3 : rowProp 0 3 := @of_decide_eq_true _ (rowDec 0 3) rfl
private theorem row_0_4 : rowProp 0 4 := @of_decide_eq_true _ (rowDec 0 4) rfl
private theorem row_0_5 : rowProp 0 5 := @of_decide_eq_true _ (rowDec 0 5) rfl
private theorem row_0_6 : rowProp 0 6 := @of_decide_eq_true _ (rowDec 0 6) rfl
private theorem row_0_7 : rowProp 0 7 := @of_decide_eq_true _ (rowDec 0 7) rfl
private theorem row_0_8 : rowProp 0 8 := @of_decide_eq_true _ (rowDec 0 8) rfl
private theorem row_0_9 : rowProp 0 9 := @of_decide_eq_true _ (rowDec 0 9) rfl
private theorem row_0_10 : rowProp 0 10 := @of_decide_eq_true _ (rowDec 0 10) rfl
private theorem row_0_11 : rowProp 0 11 := @of_decide_eq_true _ (rowDec 0 11) rfl
private theorem row_0_12 : rowProp 0 12 := @of_decide_eq_true _ (rowDec 0 12) rfl
private theorem row_0_13 : rowProp 0 13 := @of_decide_eq_true _ (rowDec 0 13) rfl
private theorem row_0_14 : rowProp 0 14 := @of_decide_eq_true _ (rowDec 0 14) rfl
private theorem row_0_15 : rowProp 0 15 := @of_decide_eq_true _ (rowDec 0 15) rfl
private theorem row_0_16 : rowProp 0 16 := @of_decide_eq_true _ (rowDec 0 16) rfl
private theorem row_0_17 : rowProp 0 17 := @of_decide_eq_true _ (rowDec 0 17) rfl
private theorem row_0_18 : rowProp 0 18 := @of_decide_eq_true _ (rowDec 0 18) rfl
private theorem row_0_19 : rowProp 0 19 := @of_decide_eq_true _ (rowDec 0 19) rfl
private theorem row_0_20 : rowProp 0 20 := @of_decide_eq_true _ (rowDec 0 20) rfl
private theorem row_0_21 : rowProp 0 21 := @of_decide_eq_true _ (rowDec 0 21) rfl
private theorem row_0_22 : rowProp 0 22 := @of_decide_eq_true _ (rowDec 0 22) rfl
private theorem row_0_23 : rowProp 0 23 := @of_decide_eq_true _ (rowDec 0 23) rfl
private theorem row_0_24 : rowProp 0 24 := @of_decide_eq_true _ (rowDec 0 24) rfl
private theorem row_0_25 : rowProp 0 25 := @of_decide_eq_true _ (rowDec 0 25) rfl
private theorem row_0_26 : rowProp 0 26 := @of_decide_eq_true _ (rowDec 0 26) rfl
private theorem row_0_27 : rowProp 0 27 := @of_decide_eq_true _ (rowDec 0 27) rfl
private theorem row_0_28 : rowProp 0 28 := @of_decide_eq_true _ (rowDec 0 28) rfl
private theorem row_0_29 : rowProp 0 29 := @of_decide_eq_true _ (rowDec 0 29) rfl
private theorem row_0_30 : rowProp 0 30 := @of_decide_eq_true _ (rowDec 0 30) rfl
private theorem row_0_31 : rowProp 0 31 := @of_decide_eq_true _ (rowDec 0 31) rfl
private theorem row_0_32 : rowProp 0 32 := @of_decide_eq_true _ (rowDec 0 32) rfl
private theorem row_0_33 : rowProp 0 33 := @of_decide_eq_true _ (rowDec 0 33) rfl
private theorem row_0_34 : rowProp 0 34 := @of_decide_eq_true _ (rowDec 0 34) rfl
private theorem row_0_35 : rowProp 0 35 := @of_decide_eq_true _ (rowDec 0 35) rfl
private theorem row_0_36 : rowProp 0 36 := @of_decide_eq_true _ (rowDec 0 36) rfl
private theorem row_0_37 : rowProp 0 37 := @of_decide_eq_true _ (rowDec 0 37) rfl
private theorem row_0_38 : rowProp 0 38 := @of_decide_eq_true _ (rowDec 0 38) rfl
private theorem row_0_39 : rowProp 0 39 := @of_decide_eq_true _ (rowDec 0 39) rfl
private theorem row_0_40 : rowProp 0 40 := @of_decide_eq_true _ (rowDec 0 40) rfl
private theorem row_0_41 : rowProp 0 41 := @of_decide_eq_true _ (rowDec 0 41) rfl
private theorem row_0_42 : rowProp 0 42 := @of_decide_eq_true _ (rowDec 0 42) rfl
private theorem row_0_43 : rowProp 0 43 := @of_decide_eq_true _ (rowDec 0 43) rfl
private theorem row_0_44 : rowProp 0 44 := @of_decide_eq_true _ (rowDec 0 44) rfl
private theorem row_0_45 : rowProp 0 45 := @of_decide_eq_true _ (rowDec 0 45) rfl
private theorem row_0_46 : rowProp 0 46 := @of_decide_eq_true _ (rowDec 0 46) rfl
private theorem row_0_47 : rowProp 0 47 := @of_decide_eq_true _ (rowDec 0 47) rfl
private theorem row_0_48 : rowProp 0 48 := @of_decide_eq_true _ (rowDec 0 48) rfl
private theorem row_0_49 : rowProp 0 49 := @of_decide_eq_true _ (rowDec 0 49) rfl
private theorem row_0_50 : rowProp 0 50 := @of_decide_eq_true _ (rowDec 0 50) rfl
private theorem row_0_51 : rowProp 0 51 := @of_decide_eq_true _ (rowDec 0 51) rfl
private theorem row_0_52 : rowProp 0 52 := @of_decide_eq_true _ (rowDec 0 52) rfl
private theorem row_0_53 : rowProp 0 53 := @of_decide_eq_true _ (rowDec 0 53) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rcases_0 : ∀ q:Fin 54, rowProp 0 q :=
  (Fin.cases row_0_0 (Fin.cases row_0_1 (Fin.cases row_0_2 (Fin.cases row_0_3 (Fin.cases row_0_4 (Fin.cases row_0_5 (Fin.cases row_0_6 (Fin.cases row_0_7 (Fin.cases row_0_8 (Fin.cases row_0_9 (Fin.cases row_0_10 (Fin.cases row_0_11 (Fin.cases row_0_12 (Fin.cases row_0_13 (Fin.cases row_0_14 (Fin.cases row_0_15 (Fin.cases row_0_16 (Fin.cases row_0_17 (Fin.cases row_0_18 (Fin.cases row_0_19 (Fin.cases row_0_20 (Fin.cases row_0_21 (Fin.cases row_0_22 (Fin.cases row_0_23 (Fin.cases row_0_24 (Fin.cases row_0_25 (Fin.cases row_0_26 (Fin.cases row_0_27 (Fin.cases row_0_28 (Fin.cases row_0_29 (Fin.cases row_0_30 (Fin.cases row_0_31 (Fin.cases row_0_32 (Fin.cases row_0_33 (Fin.cases row_0_34 (Fin.cases row_0_35 (Fin.cases row_0_36 (Fin.cases row_0_37 (Fin.cases row_0_38 (Fin.cases row_0_39 (Fin.cases row_0_40 (Fin.cases row_0_41 (Fin.cases row_0_42 (Fin.cases row_0_43 (Fin.cases row_0_44 (Fin.cases row_0_45 (Fin.cases row_0_46 (Fin.cases row_0_47 (Fin.cases row_0_48 (Fin.cases row_0_49 (Fin.cases row_0_50 (Fin.cases row_0_51 (Fin.cases row_0_52 (Fin.cases row_0_53 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem row_1_0 : rowProp 1 0 := @of_decide_eq_true _ (rowDec 1 0) rfl
private theorem row_1_1 : rowProp 1 1 := @of_decide_eq_true _ (rowDec 1 1) rfl
private theorem row_1_2 : rowProp 1 2 := @of_decide_eq_true _ (rowDec 1 2) rfl
private theorem row_1_3 : rowProp 1 3 := @of_decide_eq_true _ (rowDec 1 3) rfl
private theorem row_1_4 : rowProp 1 4 := @of_decide_eq_true _ (rowDec 1 4) rfl
private theorem row_1_5 : rowProp 1 5 := @of_decide_eq_true _ (rowDec 1 5) rfl
private theorem row_1_6 : rowProp 1 6 := @of_decide_eq_true _ (rowDec 1 6) rfl
private theorem row_1_7 : rowProp 1 7 := @of_decide_eq_true _ (rowDec 1 7) rfl
private theorem row_1_8 : rowProp 1 8 := @of_decide_eq_true _ (rowDec 1 8) rfl
private theorem row_1_9 : rowProp 1 9 := @of_decide_eq_true _ (rowDec 1 9) rfl
private theorem row_1_10 : rowProp 1 10 := @of_decide_eq_true _ (rowDec 1 10) rfl
private theorem row_1_11 : rowProp 1 11 := @of_decide_eq_true _ (rowDec 1 11) rfl
private theorem row_1_12 : rowProp 1 12 := @of_decide_eq_true _ (rowDec 1 12) rfl
private theorem row_1_13 : rowProp 1 13 := @of_decide_eq_true _ (rowDec 1 13) rfl
private theorem row_1_14 : rowProp 1 14 := @of_decide_eq_true _ (rowDec 1 14) rfl
private theorem row_1_15 : rowProp 1 15 := @of_decide_eq_true _ (rowDec 1 15) rfl
private theorem row_1_16 : rowProp 1 16 := @of_decide_eq_true _ (rowDec 1 16) rfl
private theorem row_1_17 : rowProp 1 17 := @of_decide_eq_true _ (rowDec 1 17) rfl
private theorem row_1_18 : rowProp 1 18 := @of_decide_eq_true _ (rowDec 1 18) rfl
private theorem row_1_19 : rowProp 1 19 := @of_decide_eq_true _ (rowDec 1 19) rfl
private theorem row_1_20 : rowProp 1 20 := @of_decide_eq_true _ (rowDec 1 20) rfl
private theorem row_1_21 : rowProp 1 21 := @of_decide_eq_true _ (rowDec 1 21) rfl
private theorem row_1_22 : rowProp 1 22 := @of_decide_eq_true _ (rowDec 1 22) rfl
private theorem row_1_23 : rowProp 1 23 := @of_decide_eq_true _ (rowDec 1 23) rfl
private theorem row_1_24 : rowProp 1 24 := @of_decide_eq_true _ (rowDec 1 24) rfl
private theorem row_1_25 : rowProp 1 25 := @of_decide_eq_true _ (rowDec 1 25) rfl
private theorem row_1_26 : rowProp 1 26 := @of_decide_eq_true _ (rowDec 1 26) rfl
private theorem row_1_27 : rowProp 1 27 := @of_decide_eq_true _ (rowDec 1 27) rfl
private theorem row_1_28 : rowProp 1 28 := @of_decide_eq_true _ (rowDec 1 28) rfl
private theorem row_1_29 : rowProp 1 29 := @of_decide_eq_true _ (rowDec 1 29) rfl
private theorem row_1_30 : rowProp 1 30 := @of_decide_eq_true _ (rowDec 1 30) rfl
private theorem row_1_31 : rowProp 1 31 := @of_decide_eq_true _ (rowDec 1 31) rfl
private theorem row_1_32 : rowProp 1 32 := @of_decide_eq_true _ (rowDec 1 32) rfl
private theorem row_1_33 : rowProp 1 33 := @of_decide_eq_true _ (rowDec 1 33) rfl
private theorem row_1_34 : rowProp 1 34 := @of_decide_eq_true _ (rowDec 1 34) rfl
private theorem row_1_35 : rowProp 1 35 := @of_decide_eq_true _ (rowDec 1 35) rfl
private theorem row_1_36 : rowProp 1 36 := @of_decide_eq_true _ (rowDec 1 36) rfl
private theorem row_1_37 : rowProp 1 37 := @of_decide_eq_true _ (rowDec 1 37) rfl
private theorem row_1_38 : rowProp 1 38 := @of_decide_eq_true _ (rowDec 1 38) rfl
private theorem row_1_39 : rowProp 1 39 := @of_decide_eq_true _ (rowDec 1 39) rfl
private theorem row_1_40 : rowProp 1 40 := @of_decide_eq_true _ (rowDec 1 40) rfl
private theorem row_1_41 : rowProp 1 41 := @of_decide_eq_true _ (rowDec 1 41) rfl
private theorem row_1_42 : rowProp 1 42 := @of_decide_eq_true _ (rowDec 1 42) rfl
private theorem row_1_43 : rowProp 1 43 := @of_decide_eq_true _ (rowDec 1 43) rfl
private theorem row_1_44 : rowProp 1 44 := @of_decide_eq_true _ (rowDec 1 44) rfl
private theorem row_1_45 : rowProp 1 45 := @of_decide_eq_true _ (rowDec 1 45) rfl
private theorem row_1_46 : rowProp 1 46 := @of_decide_eq_true _ (rowDec 1 46) rfl
private theorem row_1_47 : rowProp 1 47 := @of_decide_eq_true _ (rowDec 1 47) rfl
private theorem row_1_48 : rowProp 1 48 := @of_decide_eq_true _ (rowDec 1 48) rfl
private theorem row_1_49 : rowProp 1 49 := @of_decide_eq_true _ (rowDec 1 49) rfl
private theorem row_1_50 : rowProp 1 50 := @of_decide_eq_true _ (rowDec 1 50) rfl
private theorem row_1_51 : rowProp 1 51 := @of_decide_eq_true _ (rowDec 1 51) rfl
private theorem row_1_52 : rowProp 1 52 := @of_decide_eq_true _ (rowDec 1 52) rfl
private theorem row_1_53 : rowProp 1 53 := @of_decide_eq_true _ (rowDec 1 53) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rcases_1 : ∀ q:Fin 54, rowProp 1 q :=
  (Fin.cases row_1_0 (Fin.cases row_1_1 (Fin.cases row_1_2 (Fin.cases row_1_3 (Fin.cases row_1_4 (Fin.cases row_1_5 (Fin.cases row_1_6 (Fin.cases row_1_7 (Fin.cases row_1_8 (Fin.cases row_1_9 (Fin.cases row_1_10 (Fin.cases row_1_11 (Fin.cases row_1_12 (Fin.cases row_1_13 (Fin.cases row_1_14 (Fin.cases row_1_15 (Fin.cases row_1_16 (Fin.cases row_1_17 (Fin.cases row_1_18 (Fin.cases row_1_19 (Fin.cases row_1_20 (Fin.cases row_1_21 (Fin.cases row_1_22 (Fin.cases row_1_23 (Fin.cases row_1_24 (Fin.cases row_1_25 (Fin.cases row_1_26 (Fin.cases row_1_27 (Fin.cases row_1_28 (Fin.cases row_1_29 (Fin.cases row_1_30 (Fin.cases row_1_31 (Fin.cases row_1_32 (Fin.cases row_1_33 (Fin.cases row_1_34 (Fin.cases row_1_35 (Fin.cases row_1_36 (Fin.cases row_1_37 (Fin.cases row_1_38 (Fin.cases row_1_39 (Fin.cases row_1_40 (Fin.cases row_1_41 (Fin.cases row_1_42 (Fin.cases row_1_43 (Fin.cases row_1_44 (Fin.cases row_1_45 (Fin.cases row_1_46 (Fin.cases row_1_47 (Fin.cases row_1_48 (Fin.cases row_1_49 (Fin.cases row_1_50 (Fin.cases row_1_51 (Fin.cases row_1_52 (Fin.cases row_1_53 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem row_2_0 : rowProp 2 0 := @of_decide_eq_true _ (rowDec 2 0) rfl
private theorem row_2_1 : rowProp 2 1 := @of_decide_eq_true _ (rowDec 2 1) rfl
private theorem row_2_2 : rowProp 2 2 := @of_decide_eq_true _ (rowDec 2 2) rfl
private theorem row_2_3 : rowProp 2 3 := @of_decide_eq_true _ (rowDec 2 3) rfl
private theorem row_2_4 : rowProp 2 4 := @of_decide_eq_true _ (rowDec 2 4) rfl
private theorem row_2_5 : rowProp 2 5 := @of_decide_eq_true _ (rowDec 2 5) rfl
private theorem row_2_6 : rowProp 2 6 := @of_decide_eq_true _ (rowDec 2 6) rfl
private theorem row_2_7 : rowProp 2 7 := @of_decide_eq_true _ (rowDec 2 7) rfl
private theorem row_2_8 : rowProp 2 8 := @of_decide_eq_true _ (rowDec 2 8) rfl
private theorem row_2_9 : rowProp 2 9 := @of_decide_eq_true _ (rowDec 2 9) rfl
private theorem row_2_10 : rowProp 2 10 := @of_decide_eq_true _ (rowDec 2 10) rfl
private theorem row_2_11 : rowProp 2 11 := @of_decide_eq_true _ (rowDec 2 11) rfl
private theorem row_2_12 : rowProp 2 12 := @of_decide_eq_true _ (rowDec 2 12) rfl
private theorem row_2_13 : rowProp 2 13 := @of_decide_eq_true _ (rowDec 2 13) rfl
private theorem row_2_14 : rowProp 2 14 := @of_decide_eq_true _ (rowDec 2 14) rfl
private theorem row_2_15 : rowProp 2 15 := @of_decide_eq_true _ (rowDec 2 15) rfl
private theorem row_2_16 : rowProp 2 16 := @of_decide_eq_true _ (rowDec 2 16) rfl
private theorem row_2_17 : rowProp 2 17 := @of_decide_eq_true _ (rowDec 2 17) rfl
private theorem row_2_18 : rowProp 2 18 := @of_decide_eq_true _ (rowDec 2 18) rfl
private theorem row_2_19 : rowProp 2 19 := @of_decide_eq_true _ (rowDec 2 19) rfl
private theorem row_2_20 : rowProp 2 20 := @of_decide_eq_true _ (rowDec 2 20) rfl
private theorem row_2_21 : rowProp 2 21 := @of_decide_eq_true _ (rowDec 2 21) rfl
private theorem row_2_22 : rowProp 2 22 := @of_decide_eq_true _ (rowDec 2 22) rfl
private theorem row_2_23 : rowProp 2 23 := @of_decide_eq_true _ (rowDec 2 23) rfl
private theorem row_2_24 : rowProp 2 24 := @of_decide_eq_true _ (rowDec 2 24) rfl
private theorem row_2_25 : rowProp 2 25 := @of_decide_eq_true _ (rowDec 2 25) rfl
private theorem row_2_26 : rowProp 2 26 := @of_decide_eq_true _ (rowDec 2 26) rfl
private theorem row_2_27 : rowProp 2 27 := @of_decide_eq_true _ (rowDec 2 27) rfl
private theorem row_2_28 : rowProp 2 28 := @of_decide_eq_true _ (rowDec 2 28) rfl
private theorem row_2_29 : rowProp 2 29 := @of_decide_eq_true _ (rowDec 2 29) rfl
private theorem row_2_30 : rowProp 2 30 := @of_decide_eq_true _ (rowDec 2 30) rfl
private theorem row_2_31 : rowProp 2 31 := @of_decide_eq_true _ (rowDec 2 31) rfl
private theorem row_2_32 : rowProp 2 32 := @of_decide_eq_true _ (rowDec 2 32) rfl
private theorem row_2_33 : rowProp 2 33 := @of_decide_eq_true _ (rowDec 2 33) rfl
private theorem row_2_34 : rowProp 2 34 := @of_decide_eq_true _ (rowDec 2 34) rfl
private theorem row_2_35 : rowProp 2 35 := @of_decide_eq_true _ (rowDec 2 35) rfl
private theorem row_2_36 : rowProp 2 36 := @of_decide_eq_true _ (rowDec 2 36) rfl
private theorem row_2_37 : rowProp 2 37 := @of_decide_eq_true _ (rowDec 2 37) rfl
private theorem row_2_38 : rowProp 2 38 := @of_decide_eq_true _ (rowDec 2 38) rfl
private theorem row_2_39 : rowProp 2 39 := @of_decide_eq_true _ (rowDec 2 39) rfl
private theorem row_2_40 : rowProp 2 40 := @of_decide_eq_true _ (rowDec 2 40) rfl
private theorem row_2_41 : rowProp 2 41 := @of_decide_eq_true _ (rowDec 2 41) rfl
private theorem row_2_42 : rowProp 2 42 := @of_decide_eq_true _ (rowDec 2 42) rfl
private theorem row_2_43 : rowProp 2 43 := @of_decide_eq_true _ (rowDec 2 43) rfl
private theorem row_2_44 : rowProp 2 44 := @of_decide_eq_true _ (rowDec 2 44) rfl
private theorem row_2_45 : rowProp 2 45 := @of_decide_eq_true _ (rowDec 2 45) rfl
private theorem row_2_46 : rowProp 2 46 := @of_decide_eq_true _ (rowDec 2 46) rfl
private theorem row_2_47 : rowProp 2 47 := @of_decide_eq_true _ (rowDec 2 47) rfl
private theorem row_2_48 : rowProp 2 48 := @of_decide_eq_true _ (rowDec 2 48) rfl
private theorem row_2_49 : rowProp 2 49 := @of_decide_eq_true _ (rowDec 2 49) rfl
private theorem row_2_50 : rowProp 2 50 := @of_decide_eq_true _ (rowDec 2 50) rfl
private theorem row_2_51 : rowProp 2 51 := @of_decide_eq_true _ (rowDec 2 51) rfl
private theorem row_2_52 : rowProp 2 52 := @of_decide_eq_true _ (rowDec 2 52) rfl
private theorem row_2_53 : rowProp 2 53 := @of_decide_eq_true _ (rowDec 2 53) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rcases_2 : ∀ q:Fin 54, rowProp 2 q :=
  (Fin.cases row_2_0 (Fin.cases row_2_1 (Fin.cases row_2_2 (Fin.cases row_2_3 (Fin.cases row_2_4 (Fin.cases row_2_5 (Fin.cases row_2_6 (Fin.cases row_2_7 (Fin.cases row_2_8 (Fin.cases row_2_9 (Fin.cases row_2_10 (Fin.cases row_2_11 (Fin.cases row_2_12 (Fin.cases row_2_13 (Fin.cases row_2_14 (Fin.cases row_2_15 (Fin.cases row_2_16 (Fin.cases row_2_17 (Fin.cases row_2_18 (Fin.cases row_2_19 (Fin.cases row_2_20 (Fin.cases row_2_21 (Fin.cases row_2_22 (Fin.cases row_2_23 (Fin.cases row_2_24 (Fin.cases row_2_25 (Fin.cases row_2_26 (Fin.cases row_2_27 (Fin.cases row_2_28 (Fin.cases row_2_29 (Fin.cases row_2_30 (Fin.cases row_2_31 (Fin.cases row_2_32 (Fin.cases row_2_33 (Fin.cases row_2_34 (Fin.cases row_2_35 (Fin.cases row_2_36 (Fin.cases row_2_37 (Fin.cases row_2_38 (Fin.cases row_2_39 (Fin.cases row_2_40 (Fin.cases row_2_41 (Fin.cases row_2_42 (Fin.cases row_2_43 (Fin.cases row_2_44 (Fin.cases row_2_45 (Fin.cases row_2_46 (Fin.cases row_2_47 (Fin.cases row_2_48 (Fin.cases row_2_49 (Fin.cases row_2_50 (Fin.cases row_2_51 (Fin.cases row_2_52 (Fin.cases row_2_53 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem row_3_0 : rowProp 3 0 := @of_decide_eq_true _ (rowDec 3 0) rfl
private theorem row_3_1 : rowProp 3 1 := @of_decide_eq_true _ (rowDec 3 1) rfl
private theorem row_3_2 : rowProp 3 2 := @of_decide_eq_true _ (rowDec 3 2) rfl
private theorem row_3_3 : rowProp 3 3 := @of_decide_eq_true _ (rowDec 3 3) rfl
private theorem row_3_4 : rowProp 3 4 := @of_decide_eq_true _ (rowDec 3 4) rfl
private theorem row_3_5 : rowProp 3 5 := @of_decide_eq_true _ (rowDec 3 5) rfl
private theorem row_3_6 : rowProp 3 6 := @of_decide_eq_true _ (rowDec 3 6) rfl
private theorem row_3_7 : rowProp 3 7 := @of_decide_eq_true _ (rowDec 3 7) rfl
private theorem row_3_8 : rowProp 3 8 := @of_decide_eq_true _ (rowDec 3 8) rfl
private theorem row_3_9 : rowProp 3 9 := @of_decide_eq_true _ (rowDec 3 9) rfl
private theorem row_3_10 : rowProp 3 10 := @of_decide_eq_true _ (rowDec 3 10) rfl
private theorem row_3_11 : rowProp 3 11 := @of_decide_eq_true _ (rowDec 3 11) rfl
private theorem row_3_12 : rowProp 3 12 := @of_decide_eq_true _ (rowDec 3 12) rfl
private theorem row_3_13 : rowProp 3 13 := @of_decide_eq_true _ (rowDec 3 13) rfl
private theorem row_3_14 : rowProp 3 14 := @of_decide_eq_true _ (rowDec 3 14) rfl
private theorem row_3_15 : rowProp 3 15 := @of_decide_eq_true _ (rowDec 3 15) rfl
private theorem row_3_16 : rowProp 3 16 := @of_decide_eq_true _ (rowDec 3 16) rfl
private theorem row_3_17 : rowProp 3 17 := @of_decide_eq_true _ (rowDec 3 17) rfl
private theorem row_3_18 : rowProp 3 18 := @of_decide_eq_true _ (rowDec 3 18) rfl
private theorem row_3_19 : rowProp 3 19 := @of_decide_eq_true _ (rowDec 3 19) rfl
private theorem row_3_20 : rowProp 3 20 := @of_decide_eq_true _ (rowDec 3 20) rfl
private theorem row_3_21 : rowProp 3 21 := @of_decide_eq_true _ (rowDec 3 21) rfl
private theorem row_3_22 : rowProp 3 22 := @of_decide_eq_true _ (rowDec 3 22) rfl
private theorem row_3_23 : rowProp 3 23 := @of_decide_eq_true _ (rowDec 3 23) rfl
private theorem row_3_24 : rowProp 3 24 := @of_decide_eq_true _ (rowDec 3 24) rfl
private theorem row_3_25 : rowProp 3 25 := @of_decide_eq_true _ (rowDec 3 25) rfl
private theorem row_3_26 : rowProp 3 26 := @of_decide_eq_true _ (rowDec 3 26) rfl
private theorem row_3_27 : rowProp 3 27 := @of_decide_eq_true _ (rowDec 3 27) rfl
private theorem row_3_28 : rowProp 3 28 := @of_decide_eq_true _ (rowDec 3 28) rfl
private theorem row_3_29 : rowProp 3 29 := @of_decide_eq_true _ (rowDec 3 29) rfl
private theorem row_3_30 : rowProp 3 30 := @of_decide_eq_true _ (rowDec 3 30) rfl
private theorem row_3_31 : rowProp 3 31 := @of_decide_eq_true _ (rowDec 3 31) rfl
private theorem row_3_32 : rowProp 3 32 := @of_decide_eq_true _ (rowDec 3 32) rfl
private theorem row_3_33 : rowProp 3 33 := @of_decide_eq_true _ (rowDec 3 33) rfl
private theorem row_3_34 : rowProp 3 34 := @of_decide_eq_true _ (rowDec 3 34) rfl
private theorem row_3_35 : rowProp 3 35 := @of_decide_eq_true _ (rowDec 3 35) rfl
private theorem row_3_36 : rowProp 3 36 := @of_decide_eq_true _ (rowDec 3 36) rfl
private theorem row_3_37 : rowProp 3 37 := @of_decide_eq_true _ (rowDec 3 37) rfl
private theorem row_3_38 : rowProp 3 38 := @of_decide_eq_true _ (rowDec 3 38) rfl
private theorem row_3_39 : rowProp 3 39 := @of_decide_eq_true _ (rowDec 3 39) rfl
private theorem row_3_40 : rowProp 3 40 := @of_decide_eq_true _ (rowDec 3 40) rfl
private theorem row_3_41 : rowProp 3 41 := @of_decide_eq_true _ (rowDec 3 41) rfl
private theorem row_3_42 : rowProp 3 42 := @of_decide_eq_true _ (rowDec 3 42) rfl
private theorem row_3_43 : rowProp 3 43 := @of_decide_eq_true _ (rowDec 3 43) rfl
private theorem row_3_44 : rowProp 3 44 := @of_decide_eq_true _ (rowDec 3 44) rfl
private theorem row_3_45 : rowProp 3 45 := @of_decide_eq_true _ (rowDec 3 45) rfl
private theorem row_3_46 : rowProp 3 46 := @of_decide_eq_true _ (rowDec 3 46) rfl
private theorem row_3_47 : rowProp 3 47 := @of_decide_eq_true _ (rowDec 3 47) rfl
private theorem row_3_48 : rowProp 3 48 := @of_decide_eq_true _ (rowDec 3 48) rfl
private theorem row_3_49 : rowProp 3 49 := @of_decide_eq_true _ (rowDec 3 49) rfl
private theorem row_3_50 : rowProp 3 50 := @of_decide_eq_true _ (rowDec 3 50) rfl
private theorem row_3_51 : rowProp 3 51 := @of_decide_eq_true _ (rowDec 3 51) rfl
private theorem row_3_52 : rowProp 3 52 := @of_decide_eq_true _ (rowDec 3 52) rfl
private theorem row_3_53 : rowProp 3 53 := @of_decide_eq_true _ (rowDec 3 53) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rcases_3 : ∀ q:Fin 54, rowProp 3 q :=
  (Fin.cases row_3_0 (Fin.cases row_3_1 (Fin.cases row_3_2 (Fin.cases row_3_3 (Fin.cases row_3_4 (Fin.cases row_3_5 (Fin.cases row_3_6 (Fin.cases row_3_7 (Fin.cases row_3_8 (Fin.cases row_3_9 (Fin.cases row_3_10 (Fin.cases row_3_11 (Fin.cases row_3_12 (Fin.cases row_3_13 (Fin.cases row_3_14 (Fin.cases row_3_15 (Fin.cases row_3_16 (Fin.cases row_3_17 (Fin.cases row_3_18 (Fin.cases row_3_19 (Fin.cases row_3_20 (Fin.cases row_3_21 (Fin.cases row_3_22 (Fin.cases row_3_23 (Fin.cases row_3_24 (Fin.cases row_3_25 (Fin.cases row_3_26 (Fin.cases row_3_27 (Fin.cases row_3_28 (Fin.cases row_3_29 (Fin.cases row_3_30 (Fin.cases row_3_31 (Fin.cases row_3_32 (Fin.cases row_3_33 (Fin.cases row_3_34 (Fin.cases row_3_35 (Fin.cases row_3_36 (Fin.cases row_3_37 (Fin.cases row_3_38 (Fin.cases row_3_39 (Fin.cases row_3_40 (Fin.cases row_3_41 (Fin.cases row_3_42 (Fin.cases row_3_43 (Fin.cases row_3_44 (Fin.cases row_3_45 (Fin.cases row_3_46 (Fin.cases row_3_47 (Fin.cases row_3_48 (Fin.cases row_3_49 (Fin.cases row_3_50 (Fin.cases row_3_51 (Fin.cases row_3_52 (Fin.cases row_3_53 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem row_4_0 : rowProp 4 0 := @of_decide_eq_true _ (rowDec 4 0) rfl
private theorem row_4_1 : rowProp 4 1 := @of_decide_eq_true _ (rowDec 4 1) rfl
private theorem row_4_2 : rowProp 4 2 := @of_decide_eq_true _ (rowDec 4 2) rfl
private theorem row_4_3 : rowProp 4 3 := @of_decide_eq_true _ (rowDec 4 3) rfl
private theorem row_4_4 : rowProp 4 4 := @of_decide_eq_true _ (rowDec 4 4) rfl
private theorem row_4_5 : rowProp 4 5 := @of_decide_eq_true _ (rowDec 4 5) rfl
private theorem row_4_6 : rowProp 4 6 := @of_decide_eq_true _ (rowDec 4 6) rfl
private theorem row_4_7 : rowProp 4 7 := @of_decide_eq_true _ (rowDec 4 7) rfl
private theorem row_4_8 : rowProp 4 8 := @of_decide_eq_true _ (rowDec 4 8) rfl
private theorem row_4_9 : rowProp 4 9 := @of_decide_eq_true _ (rowDec 4 9) rfl
private theorem row_4_10 : rowProp 4 10 := @of_decide_eq_true _ (rowDec 4 10) rfl
private theorem row_4_11 : rowProp 4 11 := @of_decide_eq_true _ (rowDec 4 11) rfl
private theorem row_4_12 : rowProp 4 12 := @of_decide_eq_true _ (rowDec 4 12) rfl
private theorem row_4_13 : rowProp 4 13 := @of_decide_eq_true _ (rowDec 4 13) rfl
private theorem row_4_14 : rowProp 4 14 := @of_decide_eq_true _ (rowDec 4 14) rfl
private theorem row_4_15 : rowProp 4 15 := @of_decide_eq_true _ (rowDec 4 15) rfl
private theorem row_4_16 : rowProp 4 16 := @of_decide_eq_true _ (rowDec 4 16) rfl
private theorem row_4_17 : rowProp 4 17 := @of_decide_eq_true _ (rowDec 4 17) rfl
private theorem row_4_18 : rowProp 4 18 := @of_decide_eq_true _ (rowDec 4 18) rfl
private theorem row_4_19 : rowProp 4 19 := @of_decide_eq_true _ (rowDec 4 19) rfl
private theorem row_4_20 : rowProp 4 20 := @of_decide_eq_true _ (rowDec 4 20) rfl
private theorem row_4_21 : rowProp 4 21 := @of_decide_eq_true _ (rowDec 4 21) rfl
private theorem row_4_22 : rowProp 4 22 := @of_decide_eq_true _ (rowDec 4 22) rfl
private theorem row_4_23 : rowProp 4 23 := @of_decide_eq_true _ (rowDec 4 23) rfl
private theorem row_4_24 : rowProp 4 24 := @of_decide_eq_true _ (rowDec 4 24) rfl
private theorem row_4_25 : rowProp 4 25 := @of_decide_eq_true _ (rowDec 4 25) rfl
private theorem row_4_26 : rowProp 4 26 := @of_decide_eq_true _ (rowDec 4 26) rfl
private theorem row_4_27 : rowProp 4 27 := @of_decide_eq_true _ (rowDec 4 27) rfl
private theorem row_4_28 : rowProp 4 28 := @of_decide_eq_true _ (rowDec 4 28) rfl
private theorem row_4_29 : rowProp 4 29 := @of_decide_eq_true _ (rowDec 4 29) rfl
private theorem row_4_30 : rowProp 4 30 := @of_decide_eq_true _ (rowDec 4 30) rfl
private theorem row_4_31 : rowProp 4 31 := @of_decide_eq_true _ (rowDec 4 31) rfl
private theorem row_4_32 : rowProp 4 32 := @of_decide_eq_true _ (rowDec 4 32) rfl
private theorem row_4_33 : rowProp 4 33 := @of_decide_eq_true _ (rowDec 4 33) rfl
private theorem row_4_34 : rowProp 4 34 := @of_decide_eq_true _ (rowDec 4 34) rfl
private theorem row_4_35 : rowProp 4 35 := @of_decide_eq_true _ (rowDec 4 35) rfl
private theorem row_4_36 : rowProp 4 36 := @of_decide_eq_true _ (rowDec 4 36) rfl
private theorem row_4_37 : rowProp 4 37 := @of_decide_eq_true _ (rowDec 4 37) rfl
private theorem row_4_38 : rowProp 4 38 := @of_decide_eq_true _ (rowDec 4 38) rfl
private theorem row_4_39 : rowProp 4 39 := @of_decide_eq_true _ (rowDec 4 39) rfl
private theorem row_4_40 : rowProp 4 40 := @of_decide_eq_true _ (rowDec 4 40) rfl
private theorem row_4_41 : rowProp 4 41 := @of_decide_eq_true _ (rowDec 4 41) rfl
private theorem row_4_42 : rowProp 4 42 := @of_decide_eq_true _ (rowDec 4 42) rfl
private theorem row_4_43 : rowProp 4 43 := @of_decide_eq_true _ (rowDec 4 43) rfl
private theorem row_4_44 : rowProp 4 44 := @of_decide_eq_true _ (rowDec 4 44) rfl
private theorem row_4_45 : rowProp 4 45 := @of_decide_eq_true _ (rowDec 4 45) rfl
private theorem row_4_46 : rowProp 4 46 := @of_decide_eq_true _ (rowDec 4 46) rfl
private theorem row_4_47 : rowProp 4 47 := @of_decide_eq_true _ (rowDec 4 47) rfl
private theorem row_4_48 : rowProp 4 48 := @of_decide_eq_true _ (rowDec 4 48) rfl
private theorem row_4_49 : rowProp 4 49 := @of_decide_eq_true _ (rowDec 4 49) rfl
private theorem row_4_50 : rowProp 4 50 := @of_decide_eq_true _ (rowDec 4 50) rfl
private theorem row_4_51 : rowProp 4 51 := @of_decide_eq_true _ (rowDec 4 51) rfl
private theorem row_4_52 : rowProp 4 52 := @of_decide_eq_true _ (rowDec 4 52) rfl
private theorem row_4_53 : rowProp 4 53 := @of_decide_eq_true _ (rowDec 4 53) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rcases_4 : ∀ q:Fin 54, rowProp 4 q :=
  (Fin.cases row_4_0 (Fin.cases row_4_1 (Fin.cases row_4_2 (Fin.cases row_4_3 (Fin.cases row_4_4 (Fin.cases row_4_5 (Fin.cases row_4_6 (Fin.cases row_4_7 (Fin.cases row_4_8 (Fin.cases row_4_9 (Fin.cases row_4_10 (Fin.cases row_4_11 (Fin.cases row_4_12 (Fin.cases row_4_13 (Fin.cases row_4_14 (Fin.cases row_4_15 (Fin.cases row_4_16 (Fin.cases row_4_17 (Fin.cases row_4_18 (Fin.cases row_4_19 (Fin.cases row_4_20 (Fin.cases row_4_21 (Fin.cases row_4_22 (Fin.cases row_4_23 (Fin.cases row_4_24 (Fin.cases row_4_25 (Fin.cases row_4_26 (Fin.cases row_4_27 (Fin.cases row_4_28 (Fin.cases row_4_29 (Fin.cases row_4_30 (Fin.cases row_4_31 (Fin.cases row_4_32 (Fin.cases row_4_33 (Fin.cases row_4_34 (Fin.cases row_4_35 (Fin.cases row_4_36 (Fin.cases row_4_37 (Fin.cases row_4_38 (Fin.cases row_4_39 (Fin.cases row_4_40 (Fin.cases row_4_41 (Fin.cases row_4_42 (Fin.cases row_4_43 (Fin.cases row_4_44 (Fin.cases row_4_45 (Fin.cases row_4_46 (Fin.cases row_4_47 (Fin.cases row_4_48 (Fin.cases row_4_49 (Fin.cases row_4_50 (Fin.cases row_4_51 (Fin.cases row_4_52 (Fin.cases row_4_53 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem row_5_0 : rowProp 5 0 := @of_decide_eq_true _ (rowDec 5 0) rfl
private theorem row_5_1 : rowProp 5 1 := @of_decide_eq_true _ (rowDec 5 1) rfl
private theorem row_5_2 : rowProp 5 2 := @of_decide_eq_true _ (rowDec 5 2) rfl
private theorem row_5_3 : rowProp 5 3 := @of_decide_eq_true _ (rowDec 5 3) rfl
private theorem row_5_4 : rowProp 5 4 := @of_decide_eq_true _ (rowDec 5 4) rfl
private theorem row_5_5 : rowProp 5 5 := @of_decide_eq_true _ (rowDec 5 5) rfl
private theorem row_5_6 : rowProp 5 6 := @of_decide_eq_true _ (rowDec 5 6) rfl
private theorem row_5_7 : rowProp 5 7 := @of_decide_eq_true _ (rowDec 5 7) rfl
private theorem row_5_8 : rowProp 5 8 := @of_decide_eq_true _ (rowDec 5 8) rfl
private theorem row_5_9 : rowProp 5 9 := @of_decide_eq_true _ (rowDec 5 9) rfl
private theorem row_5_10 : rowProp 5 10 := @of_decide_eq_true _ (rowDec 5 10) rfl
private theorem row_5_11 : rowProp 5 11 := @of_decide_eq_true _ (rowDec 5 11) rfl
private theorem row_5_12 : rowProp 5 12 := @of_decide_eq_true _ (rowDec 5 12) rfl
private theorem row_5_13 : rowProp 5 13 := @of_decide_eq_true _ (rowDec 5 13) rfl
private theorem row_5_14 : rowProp 5 14 := @of_decide_eq_true _ (rowDec 5 14) rfl
private theorem row_5_15 : rowProp 5 15 := @of_decide_eq_true _ (rowDec 5 15) rfl
private theorem row_5_16 : rowProp 5 16 := @of_decide_eq_true _ (rowDec 5 16) rfl
private theorem row_5_17 : rowProp 5 17 := @of_decide_eq_true _ (rowDec 5 17) rfl
private theorem row_5_18 : rowProp 5 18 := @of_decide_eq_true _ (rowDec 5 18) rfl
private theorem row_5_19 : rowProp 5 19 := @of_decide_eq_true _ (rowDec 5 19) rfl
private theorem row_5_20 : rowProp 5 20 := @of_decide_eq_true _ (rowDec 5 20) rfl
private theorem row_5_21 : rowProp 5 21 := @of_decide_eq_true _ (rowDec 5 21) rfl
private theorem row_5_22 : rowProp 5 22 := @of_decide_eq_true _ (rowDec 5 22) rfl
private theorem row_5_23 : rowProp 5 23 := @of_decide_eq_true _ (rowDec 5 23) rfl
private theorem row_5_24 : rowProp 5 24 := @of_decide_eq_true _ (rowDec 5 24) rfl
private theorem row_5_25 : rowProp 5 25 := @of_decide_eq_true _ (rowDec 5 25) rfl
private theorem row_5_26 : rowProp 5 26 := @of_decide_eq_true _ (rowDec 5 26) rfl
private theorem row_5_27 : rowProp 5 27 := @of_decide_eq_true _ (rowDec 5 27) rfl
private theorem row_5_28 : rowProp 5 28 := @of_decide_eq_true _ (rowDec 5 28) rfl
private theorem row_5_29 : rowProp 5 29 := @of_decide_eq_true _ (rowDec 5 29) rfl
private theorem row_5_30 : rowProp 5 30 := @of_decide_eq_true _ (rowDec 5 30) rfl
private theorem row_5_31 : rowProp 5 31 := @of_decide_eq_true _ (rowDec 5 31) rfl
private theorem row_5_32 : rowProp 5 32 := @of_decide_eq_true _ (rowDec 5 32) rfl
private theorem row_5_33 : rowProp 5 33 := @of_decide_eq_true _ (rowDec 5 33) rfl
private theorem row_5_34 : rowProp 5 34 := @of_decide_eq_true _ (rowDec 5 34) rfl
private theorem row_5_35 : rowProp 5 35 := @of_decide_eq_true _ (rowDec 5 35) rfl
private theorem row_5_36 : rowProp 5 36 := @of_decide_eq_true _ (rowDec 5 36) rfl
private theorem row_5_37 : rowProp 5 37 := @of_decide_eq_true _ (rowDec 5 37) rfl
private theorem row_5_38 : rowProp 5 38 := @of_decide_eq_true _ (rowDec 5 38) rfl
private theorem row_5_39 : rowProp 5 39 := @of_decide_eq_true _ (rowDec 5 39) rfl
private theorem row_5_40 : rowProp 5 40 := @of_decide_eq_true _ (rowDec 5 40) rfl
private theorem row_5_41 : rowProp 5 41 := @of_decide_eq_true _ (rowDec 5 41) rfl
private theorem row_5_42 : rowProp 5 42 := @of_decide_eq_true _ (rowDec 5 42) rfl
private theorem row_5_43 : rowProp 5 43 := @of_decide_eq_true _ (rowDec 5 43) rfl
private theorem row_5_44 : rowProp 5 44 := @of_decide_eq_true _ (rowDec 5 44) rfl
private theorem row_5_45 : rowProp 5 45 := @of_decide_eq_true _ (rowDec 5 45) rfl
private theorem row_5_46 : rowProp 5 46 := @of_decide_eq_true _ (rowDec 5 46) rfl
private theorem row_5_47 : rowProp 5 47 := @of_decide_eq_true _ (rowDec 5 47) rfl
private theorem row_5_48 : rowProp 5 48 := @of_decide_eq_true _ (rowDec 5 48) rfl
private theorem row_5_49 : rowProp 5 49 := @of_decide_eq_true _ (rowDec 5 49) rfl
private theorem row_5_50 : rowProp 5 50 := @of_decide_eq_true _ (rowDec 5 50) rfl
private theorem row_5_51 : rowProp 5 51 := @of_decide_eq_true _ (rowDec 5 51) rfl
private theorem row_5_52 : rowProp 5 52 := @of_decide_eq_true _ (rowDec 5 52) rfl
private theorem row_5_53 : rowProp 5 53 := @of_decide_eq_true _ (rowDec 5 53) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rcases_5 : ∀ q:Fin 54, rowProp 5 q :=
  (Fin.cases row_5_0 (Fin.cases row_5_1 (Fin.cases row_5_2 (Fin.cases row_5_3 (Fin.cases row_5_4 (Fin.cases row_5_5 (Fin.cases row_5_6 (Fin.cases row_5_7 (Fin.cases row_5_8 (Fin.cases row_5_9 (Fin.cases row_5_10 (Fin.cases row_5_11 (Fin.cases row_5_12 (Fin.cases row_5_13 (Fin.cases row_5_14 (Fin.cases row_5_15 (Fin.cases row_5_16 (Fin.cases row_5_17 (Fin.cases row_5_18 (Fin.cases row_5_19 (Fin.cases row_5_20 (Fin.cases row_5_21 (Fin.cases row_5_22 (Fin.cases row_5_23 (Fin.cases row_5_24 (Fin.cases row_5_25 (Fin.cases row_5_26 (Fin.cases row_5_27 (Fin.cases row_5_28 (Fin.cases row_5_29 (Fin.cases row_5_30 (Fin.cases row_5_31 (Fin.cases row_5_32 (Fin.cases row_5_33 (Fin.cases row_5_34 (Fin.cases row_5_35 (Fin.cases row_5_36 (Fin.cases row_5_37 (Fin.cases row_5_38 (Fin.cases row_5_39 (Fin.cases row_5_40 (Fin.cases row_5_41 (Fin.cases row_5_42 (Fin.cases row_5_43 (Fin.cases row_5_44 (Fin.cases row_5_45 (Fin.cases row_5_46 (Fin.cases row_5_47 (Fin.cases row_5_48 (Fin.cases row_5_49 (Fin.cases row_5_50 (Fin.cases row_5_51 (Fin.cases row_5_52 (Fin.cases row_5_53 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem row_6_0 : rowProp 6 0 := @of_decide_eq_true _ (rowDec 6 0) rfl
private theorem row_6_1 : rowProp 6 1 := @of_decide_eq_true _ (rowDec 6 1) rfl
private theorem row_6_2 : rowProp 6 2 := @of_decide_eq_true _ (rowDec 6 2) rfl
private theorem row_6_3 : rowProp 6 3 := @of_decide_eq_true _ (rowDec 6 3) rfl
private theorem row_6_4 : rowProp 6 4 := @of_decide_eq_true _ (rowDec 6 4) rfl
private theorem row_6_5 : rowProp 6 5 := @of_decide_eq_true _ (rowDec 6 5) rfl
private theorem row_6_6 : rowProp 6 6 := @of_decide_eq_true _ (rowDec 6 6) rfl
private theorem row_6_7 : rowProp 6 7 := @of_decide_eq_true _ (rowDec 6 7) rfl
private theorem row_6_8 : rowProp 6 8 := @of_decide_eq_true _ (rowDec 6 8) rfl
private theorem row_6_9 : rowProp 6 9 := @of_decide_eq_true _ (rowDec 6 9) rfl
private theorem row_6_10 : rowProp 6 10 := @of_decide_eq_true _ (rowDec 6 10) rfl
private theorem row_6_11 : rowProp 6 11 := @of_decide_eq_true _ (rowDec 6 11) rfl
private theorem row_6_12 : rowProp 6 12 := @of_decide_eq_true _ (rowDec 6 12) rfl
private theorem row_6_13 : rowProp 6 13 := @of_decide_eq_true _ (rowDec 6 13) rfl
private theorem row_6_14 : rowProp 6 14 := @of_decide_eq_true _ (rowDec 6 14) rfl
private theorem row_6_15 : rowProp 6 15 := @of_decide_eq_true _ (rowDec 6 15) rfl
private theorem row_6_16 : rowProp 6 16 := @of_decide_eq_true _ (rowDec 6 16) rfl
private theorem row_6_17 : rowProp 6 17 := @of_decide_eq_true _ (rowDec 6 17) rfl
private theorem row_6_18 : rowProp 6 18 := @of_decide_eq_true _ (rowDec 6 18) rfl
private theorem row_6_19 : rowProp 6 19 := @of_decide_eq_true _ (rowDec 6 19) rfl
private theorem row_6_20 : rowProp 6 20 := @of_decide_eq_true _ (rowDec 6 20) rfl
private theorem row_6_21 : rowProp 6 21 := @of_decide_eq_true _ (rowDec 6 21) rfl
private theorem row_6_22 : rowProp 6 22 := @of_decide_eq_true _ (rowDec 6 22) rfl
private theorem row_6_23 : rowProp 6 23 := @of_decide_eq_true _ (rowDec 6 23) rfl
private theorem row_6_24 : rowProp 6 24 := @of_decide_eq_true _ (rowDec 6 24) rfl
private theorem row_6_25 : rowProp 6 25 := @of_decide_eq_true _ (rowDec 6 25) rfl
private theorem row_6_26 : rowProp 6 26 := @of_decide_eq_true _ (rowDec 6 26) rfl
private theorem row_6_27 : rowProp 6 27 := @of_decide_eq_true _ (rowDec 6 27) rfl
private theorem row_6_28 : rowProp 6 28 := @of_decide_eq_true _ (rowDec 6 28) rfl
private theorem row_6_29 : rowProp 6 29 := @of_decide_eq_true _ (rowDec 6 29) rfl
private theorem row_6_30 : rowProp 6 30 := @of_decide_eq_true _ (rowDec 6 30) rfl
private theorem row_6_31 : rowProp 6 31 := @of_decide_eq_true _ (rowDec 6 31) rfl
private theorem row_6_32 : rowProp 6 32 := @of_decide_eq_true _ (rowDec 6 32) rfl
private theorem row_6_33 : rowProp 6 33 := @of_decide_eq_true _ (rowDec 6 33) rfl
private theorem row_6_34 : rowProp 6 34 := @of_decide_eq_true _ (rowDec 6 34) rfl
private theorem row_6_35 : rowProp 6 35 := @of_decide_eq_true _ (rowDec 6 35) rfl
private theorem row_6_36 : rowProp 6 36 := @of_decide_eq_true _ (rowDec 6 36) rfl
private theorem row_6_37 : rowProp 6 37 := @of_decide_eq_true _ (rowDec 6 37) rfl
private theorem row_6_38 : rowProp 6 38 := @of_decide_eq_true _ (rowDec 6 38) rfl
private theorem row_6_39 : rowProp 6 39 := @of_decide_eq_true _ (rowDec 6 39) rfl
private theorem row_6_40 : rowProp 6 40 := @of_decide_eq_true _ (rowDec 6 40) rfl
private theorem row_6_41 : rowProp 6 41 := @of_decide_eq_true _ (rowDec 6 41) rfl
private theorem row_6_42 : rowProp 6 42 := @of_decide_eq_true _ (rowDec 6 42) rfl
private theorem row_6_43 : rowProp 6 43 := @of_decide_eq_true _ (rowDec 6 43) rfl
private theorem row_6_44 : rowProp 6 44 := @of_decide_eq_true _ (rowDec 6 44) rfl
private theorem row_6_45 : rowProp 6 45 := @of_decide_eq_true _ (rowDec 6 45) rfl
private theorem row_6_46 : rowProp 6 46 := @of_decide_eq_true _ (rowDec 6 46) rfl
private theorem row_6_47 : rowProp 6 47 := @of_decide_eq_true _ (rowDec 6 47) rfl
private theorem row_6_48 : rowProp 6 48 := @of_decide_eq_true _ (rowDec 6 48) rfl
private theorem row_6_49 : rowProp 6 49 := @of_decide_eq_true _ (rowDec 6 49) rfl
private theorem row_6_50 : rowProp 6 50 := @of_decide_eq_true _ (rowDec 6 50) rfl
private theorem row_6_51 : rowProp 6 51 := @of_decide_eq_true _ (rowDec 6 51) rfl
private theorem row_6_52 : rowProp 6 52 := @of_decide_eq_true _ (rowDec 6 52) rfl
private theorem row_6_53 : rowProp 6 53 := @of_decide_eq_true _ (rowDec 6 53) rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem rcases_6 : ∀ q:Fin 54, rowProp 6 q :=
  (Fin.cases row_6_0 (Fin.cases row_6_1 (Fin.cases row_6_2 (Fin.cases row_6_3 (Fin.cases row_6_4 (Fin.cases row_6_5 (Fin.cases row_6_6 (Fin.cases row_6_7 (Fin.cases row_6_8 (Fin.cases row_6_9 (Fin.cases row_6_10 (Fin.cases row_6_11 (Fin.cases row_6_12 (Fin.cases row_6_13 (Fin.cases row_6_14 (Fin.cases row_6_15 (Fin.cases row_6_16 (Fin.cases row_6_17 (Fin.cases row_6_18 (Fin.cases row_6_19 (Fin.cases row_6_20 (Fin.cases row_6_21 (Fin.cases row_6_22 (Fin.cases row_6_23 (Fin.cases row_6_24 (Fin.cases row_6_25 (Fin.cases row_6_26 (Fin.cases row_6_27 (Fin.cases row_6_28 (Fin.cases row_6_29 (Fin.cases row_6_30 (Fin.cases row_6_31 (Fin.cases row_6_32 (Fin.cases row_6_33 (Fin.cases row_6_34 (Fin.cases row_6_35 (Fin.cases row_6_36 (Fin.cases row_6_37 (Fin.cases row_6_38 (Fin.cases row_6_39 (Fin.cases row_6_40 (Fin.cases row_6_41 (Fin.cases row_6_42 (Fin.cases row_6_43 (Fin.cases row_6_44 (Fin.cases row_6_45 (Fin.cases row_6_46 (Fin.cases row_6_47 (Fin.cases row_6_48 (Fin.cases row_6_49 (Fin.cases row_6_50 (Fin.cases row_6_51 (Fin.cases row_6_52 (Fin.cases row_6_53 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem allFastRows : ∀ r:Fin 7, ∀ q:Fin 54, rowProp r q :=
  (Fin.cases rcases_0 (Fin.cases rcases_1 (Fin.cases rcases_2 (Fin.cases rcases_3 (Fin.cases rcases_4 (Fin.cases rcases_5 (Fin.cases rcases_6 (fun i => Fin.elim0 i))))))))
theorem rowChecks (r:Fin 7) (q:Fin 54) (i:Fin 10) (s:Fin 6) :
   lsum (ctxt r (exc q) i).2 (fun n=> if n.s=s.castSucc then smR n q else 0)=entA r q i s := by
  simp only [fastR_eq]
  exact allFastRows r q i s
private def idot7 (a b s j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => idot7 a b s j i + (b/7^(10*s+i)%7)*(a/7^(6*i+j)%7)
private def invPair (a b : Nat) : Prop := ∀ s j : Fin 6,
  idot7 a b s.val j.val 10 % 7 = (if s=j then 1 else 0)
private def decInvPair (a b : Nat) : Decidable (invPair a b) :=
  @Nat.decidableForallFin _ _ fun s => @Nat.decidableForallFin _ _ fun _j => inferInstance
private theorem invPair_ok {a b : Nat} (h : @decide (invPair a b) (decInvPair a b) = true) :
  invPair a b := @of_decide_eq_true _ (decInvPair a b) h
private theorem invL0_0 : invPair 137619879756378979359635037332906405 188310081131813659185642998487443986215259817645 := invPair_ok rfl
private theorem invL0_1 : invPair 228982414747562071615063034038699995 25908687492355141921733499413287533316993364075 := invPair_ok rfl
private theorem invL0_2 : invPair 134037248911068683092600896181749686 185666337380873143960245214385031025448822773743 := invPair_ok rfl
private theorem invL0_3 : invPair 184396140678014360350039505228538787 21061824149072901486510064238769915934768398713 := invPair_ok rfl
private theorem invL0_4 : invPair 225864137979692593031501298182147932 72728128199803498653490735761383323842291830100 := invPair_ok rfl
private theorem invL0_5 : invPair 227200568530702552733360421341722152 25908687507641843488810764976177299921892724817 := invPair_ok rfl
private theorem invL0_6 : invPair 4826502457415229594026113099339604 862943095199731112672232955644816972788598191102 := invPair_ok rfl
private theorem invL0_7 : invPair 137118503528232229033304486553526333 5992485558602076329334377577759342430660261389 := invPair_ok rfl
private theorem invL0_8 : invPair 47630599300115857530174631352389174 208314407522454803079158029179867397851407613582 := invPair_ok rfl
private theorem invL0_9 : invPair 179848422432380517461515847260750258 25908687461781740797006234243566257961095625259 := invPair_ok rfl
private theorem invL0_10 : invPair 44864945633846202802421506764555556 192099446953897694021341958945318755427258780800 := invPair_ok rfl
private theorem invL0_11 : invPair 269039578608312994604587323967796255 14099965993630678481158526658884579473989201182 := invPair_ok rfl
private theorem invL0_12 : invPair 182187520081362215650190863424544009 150743743442084793033767387688511139256865503261 := invPair_ok rfl
private theorem invL0_13 : invPair 181686143380809292292412372721989310 25908687492355141989103587757206852794382356603 := invPair_ok rfl
private theorem invL0_14 : invPair 2153415293618777283305389310655350 85682472260896016976611877732316581283675889391 := invPair_ok rfl
private theorem invL0_15 : invPair 48874132336365117685105258307598222 23793692613744804703313347690464023476161298001 := invPair_ok rfl
private theorem invL0_16 : invPair 226773681661202413781955723932393225 92833169105027045949268770012349399561661610267 := invPair_ok rfl
private theorem invL0_17 : invPair 273587296217325470915190877638543694 25908687507641843333086462669285406780904761828 := invPair_ok rfl
private theorem invL0_18 : invPair 223116985687201943781241096577427276 130210667746495388548653625922525589217389443062 := invPair_ok rfl
private theorem invL0_19 : invPair 95279494244558549238298755725985009 10839348882853935358749783159932803900973660639 := invPair_ok rfl
private theorem invL0_20 : invPair 270468800930551877421490641342298806 205053790388592026053671216505719097813819967929 := invPair_ok rfl
private theorem invL0_21 : invPair 271712334125496492684356554834504199 25908687461781740762768975935383327004426820797 := invPair_ok rfl
private theorem invL0_22 : invPair 4845023709512272215966707467215161 192099447305313538530520951608429318829521013404 := invPair_ok rfl
private theorem invL0_23 : invPair 226291025639909588303313988510597778 153097934223689663122111115778977408068518179496 := invPair_ok rfl
private theorem invL0_24 : invPair 181277976402612314119004878570060518 154721948356417612288232969018981024027664616766 := invPair_ok rfl
private theorem invL0_25 : invPair 90731775367823178210391870168124512 25908687492355141853258982914216308120834533001 := invPair_ok rfl
private theorem invL0_26 : invPair 178604889237431878992790942156317693 185666337380873143960245214385031025448822773743 := invPair_ok rfl
private theorem invL0_27 : invPair 135280781951001858745748434437000314 21061824149072901452272805809382532472026964732 := invPair_ok rfl
private theorem invL0_28 : invPair 93070760680732866471751366125758801 92833168767026061462163011427761371293874152108 := invPair_ok rfl
private theorem invL0_29 : invPair 92588103871483103891970077550703241 25908687507641843244732248178486988333582486919 := invPair_ok rfl
private theorem invL0_30 : invPair 2097871417025646171565497192246428 130210667815798069010807677566714839243153194654 := invPair_ok rfl
private theorem invL0_31 : invPair 182595687534725286074314737265508234 5992485558602076322707811508836889133199630463 := invPair_ok rfl
private theorem invL0_32 : invPair 271378344612061698171945067657494597 188310080853087637739167820579730190465084063549 := invPair_ok rfl
private theorem invL0_33 : invPair 139828500506666627265426826103152717 25908687461781740647908498341841421776458993739 := invPair_ok rfl
private theorem invL0_34 : invPair 267703147265662182303371736637395591 192099446953897694021341958945318755427258780800 := invPair_ok rfl
private theorem invL0_35 : invPair 50749095377146320807738120606778180 14099965993630683556477016194303502276038250228 := invPair_ok rfl
private theorem invL0_36 : invPair 136710336074869158609180612712562108 154721948235327333942448883540842753386326149611 := invPair_ok rfl
private theorem invL0_37 : invPair 138028046734575957533042531484835197 25908687492355142110590632139078278418057416781 := invPair_ok rfl
private theorem invL0_38 : invPair 4882046334008360705766004087847530 36936875456583358391596474658746109038163750597 := invPair_ok rfl
private theorem invL0_39 : invPair 270802790288051236045235281748172869 23793692613744804791667560789366146856255065738 := invPair_ok rfl
private theorem invL0_40 : invPair 92161217001982964940565380141374314 47688099749024565279469112469946701718765684828 := invPair_ok rfl
private theorem invL0_41 : invPair 46201376184860185710139621253881699 25908687507641843400456550485378881474570449908 := invPair_ok rfl
private theorem invL0_42 : invPair 89414064708112356080670958653723255 130210667746495388548653625922525589217389443062 := invPair_ok rfl
private theorem invL0_43 : invPair 224434696822998831234767867702817568 10839348882853935040674611851655194153716330122 := invPair_ok rfl
private theorem invL0_44 : invPair 48540142978865759061360617901724159 191570697963864377116462321505655132973955910148 := invPair_ok rfl
private theorem invL0_45 : invPair 47964588813550652042586118529398776 25908687461781740674414761589248288448136792580 := invPair_ok rfl
private theorem invL0_46 : invPair 2116392669122688793506090995171487 36936875199428072237856500560702831966113719925 := invPair_ok rfl
private theorem invL0_47 : invPair 768703797063589914347678039286 18455848342343109326658207454733627133043157006 := invPair_ok rfl
private theorem invL0_48 : invPair 931054665177446249354557021833 18455848342343109029251612319049280629545699862 := invPair_ok rfl
private theorem invL0_49 : invPair 1093405533291302584361436004380 18455848342343109157049671767274382386095659862 := invPair_ok rfl
private theorem invL0_50 : invPair 876937709139494137685597360984 18455848342343109231835202851791293798214331063 := invPair_ok rfl
private theorem invL0_51 : invPair 1039288577253350472692476343531 18455848342343109367364256019723844729573885006 := invPair_ok rfl
private theorem invL0_52 : invPair 822820753101542026016637700135 18455848342343109116343623202284164789564931862 := invPair_ok rfl
private theorem invL0_53 : invPair 985171621215398361023516682682 18455848342343109197755720332264599982626387862 := invPair_ok rfl
set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem invFixed0 : ∀ q : Fin 54, invPair (certA 0 q) (certB 0 q) :=
  Fin.cases invL0_0 (Fin.cases invL0_1 (Fin.cases invL0_2 (Fin.cases invL0_3 (Fin.cases invL0_4 (Fin.cases invL0_5 (Fin.cases invL0_6 (Fin.cases invL0_7 (Fin.cases invL0_8 (Fin.cases invL0_9 (Fin.cases invL0_10 (Fin.cases invL0_11 (Fin.cases invL0_12 (Fin.cases invL0_13 (Fin.cases invL0_14 (Fin.cases invL0_15 (Fin.cases invL0_16 (Fin.cases invL0_17 (Fin.cases invL0_18 (Fin.cases invL0_19 (Fin.cases invL0_20 (Fin.cases invL0_21 (Fin.cases invL0_22 (Fin.cases invL0_23 (Fin.cases invL0_24 (Fin.cases invL0_25 (Fin.cases invL0_26 (Fin.cases invL0_27 (Fin.cases invL0_28 (Fin.cases invL0_29 (Fin.cases invL0_30 (Fin.cases invL0_31 (Fin.cases invL0_32 (Fin.cases invL0_33 (Fin.cases invL0_34 (Fin.cases invL0_35 (Fin.cases invL0_36 (Fin.cases invL0_37 (Fin.cases invL0_38 (Fin.cases invL0_39 (Fin.cases invL0_40 (Fin.cases invL0_41 (Fin.cases invL0_42 (Fin.cases invL0_43 (Fin.cases invL0_44 (Fin.cases invL0_45 (Fin.cases invL0_46 (Fin.cases invL0_47 (Fin.cases invL0_48 (Fin.cases invL0_49 (Fin.cases invL0_50 (Fin.cases invL0_51 (Fin.cases invL0_52 (Fin.cases invL0_53 ((fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem invL1_0 : invPair 228590656991472386683700394543715365 167643919251808577499962833965542434420037078770 := invPair_ok rfl
private theorem invL1_1 : invPair 137291278277810421052039101980222859 179238623383163507803195543970386089941041907553 := invPair_ok rfl
private theorem invL1_2 : invPair 5161157679950705639368669336667124 143605635925159000238558521306809885219158761134 := invPair_ok rfl
private theorem invL1_3 : invPair 229069344517546337581619163370454832 41434836683550027042858895035039964455051741579 := invPair_ok rfl
private theorem invL1_4 : invPair 181214578125279764949596300253215837 63368916248704225463030434756943170653007972646 := invPair_ok rfl
private theorem invL1_5 : invPair 227826765358154634473561750914840322 206873837171990975429730711270840228810545497802 := invPair_ok rfl
private theorem invL1_6 : invPair 273250342548841639470302041030918752 1279852473590377093659019103022010276411988652722 := invPair_ok rfl
private theorem invL1_7 : invPair 48137814313135516557278494711250119 27485941961091439578446165401008658429834641611 := invPair_ok rfl
private theorem invL1_8 : invPair 49673482741189935472744349451799441 444479846005616952712691879534442855222497134433 := invPair_ok rfl
private theorem invL1_9 : invPair 95273636154133710637855892066185422 207668758490286360729866553741085494981322789734 := invPair_ok rfl
private theorem invL1_10 : invPair 2926243276764824039968020311697182 40697465509540623584059332502576754152879847445 := invPair_ok rfl
private theorem invL1_11 : invPair 49613065509669969784438188813076344 1074045125016292431435196352063960274638064636199 := invPair_ok rfl
private theorem invL1_12 : invPair 228591754792580597428831831843369313 104456648399993682782153509902560380515793070842 := invPair_ok rfl
private theorem invL1_13 : invPair 48157536078114491399547982161769819 143093073010217333536337036677042481429050376039 := invPair_ok rfl
private theorem invL1_14 : invPair 183430961358599797738482790300640095 117238339769285572821308097497446536242128843417 := invPair_ok rfl
private theorem invL1_15 : invPair 139933329411677211425030252105051722 14434481155098856523191742867063443669309644561 := invPair_ok rfl
private theorem invL1_16 : invPair 136646976454346099741321507924920517 168627679431708842589933459840799050565196716538 := invPair_ok rfl
private theorem invL1_17 : invPair 272395557598441995255760124934701348 214821255467340320586699141232949598803927079081 := invPair_ok rfl
private theorem invL1_18 : invPair 5844871659961165402246564192141404 116081926457453763153583280624306198752582094657 := invPair_ok rfl
private theorem invL1_19 : invPair 137274594793363293469651056740941138 1059060312700388298982700581698128328397379528206 := invPair_ok rfl
private theorem invL1_20 : invPair 49673846097894774010645993727484724 87797467021459407935950097243697499126810233954 := invPair_ok rfl
private theorem invL1_21 : invPair 139840874457783231247254510315725852 86407253011164329803863107427550175653113063872 := invPair_ok rfl
private theorem invL1_22 : invPair 225763308451584799798409244375363390 73030270336499374494007999575729620652497675686 := invPair_ok rfl
private theorem invL1_23 : invPair 94179546189274949552350205295384891 96613542504014571826756117704661661479886025189 := invPair_ok rfl
private theorem invL1_24 : invPair 94888849275018641899828372967043552 148198915554448598573768961647144909562842605666 := invPair_ok rfl
private theorem invL1_25 : invPair 181860820430929172409999927184142196 88552821949156163720147970687093887126105095022 := invPair_ok rfl
private theorem invL1_26 : invPair 5162301867021222341158241626639360 89648087377026410538560560192916663886006088392 := invPair_ok rfl
private theorem invL1_27 : invPair 95365325739649442012807200616301027 201399309351617481155587545848536315422200212033 := invPair_ok rfl
private theorem invL1_28 : invPair 136648831892838841816016310659826351 121790254472879929132067028977325756828645150352 := invPair_ok rfl
private theorem invL1_29 : invPair 94125777127954385426973245526471649 122416120324612364170160786045149038006451976361 := invPair_ok rfl
private theorem invL1_30 : invPair 50412133184652555395967208837297110 11010203184574684445904226495643769643031571852 := invPair_ok rfl
private theorem invL1_31 : invPair 270977160131562984129630459745157594 71676026396008207287753923746691983236033637638 := invPair_ok rfl
private theorem invL1_32 : invPair 272512086385139901041048716113768644 109704569383666195424689687108423349589101104711 := invPair_ok rfl
private theorem invL1_33 : invPair 228975412943851891047755855062961197 161458997886815373278718148690041070196796767396 := invPair_ok rfl
private theorem invL1_34 : invPair 2926614364463369997305178892228718 206679602760512938096979796601166144901917333961 := invPair_ok rfl
private theorem invL1_35 : invPair 272450849665525343981891796044348797 73109402684008928112683836503391622222605255930 := invPair_ok rfl
private theorem invL1_36 : invPair 94887697356954417778603286372225063 44449063885571915696209924807566851732748916355 := invPair_ok rfl
private theorem invL1_37 : invPair 270994562598426046738542706067355194 154486348923022799609926208481492876311582597172 := invPair_ok rfl
private theorem invL1_38 : invPair 138863328764609323249214585514024893 187952186466682633604480675393208470558093916391 := invPair_ok rfl
private theorem invL1_39 : invPair 184501340826199131400333577187542467 128187394438922776520679053030630585673757562125 := invPair_ok rfl
private theorem invL1_40 : invPair 181216487680728520400384752283286212 20840613127027797323794716438357443930975495900 := invPair_ok rfl
private theorem invL1_41 : invPair 49556984881227210898965055719799381 64509143001643546971147887744079678806050769965 := invPair_ok rfl
private theorem invL1_42 : invPair 5846773484416213433599501917365526 50126818011686700777961999827608171013394114956 := invPair_ok rfl
private theorem invL1_43 : invPair 181840379683534267009573151316978673 21029451796864486932753594203182241179745840049 := invPair_ok rfl
private theorem invL1_44 : invPair 272511668911479049127053422542918820 135116880414626990933161009167387515014520790569 := invPair_ok rfl
private theorem invL1_45 : invPair 184408174620882938137661614785531153 209251407939779779077868110826957185105115798204 := invPair_ok rfl
private theorem invL1_46 : invPair 92060379740121341199528981865220158 26717996957599526882506674553473642641529865496 := invPair_ok rfl
private theorem invL1_47 : invPair 1934970364964404324642927429833 166079255004126108545683532504536882685665045631 := invPair_ok rfl
private theorem invL1_48 : invPair 1935105601025697583434369549572 118921703036921980691567626784449261034253542797 := invPair_ok rfl
private theorem invL1_49 : invPair 1935083061677587249079115710225 192545466207053892127761179168408037533763704920 := invPair_ok rfl
private theorem invL1_50 : invPair 1935060522329476914723861870878 93840309734913963455933939094482109783065136013 := invPair_ok rfl
private theorem invL1_51 : invPair 1935037983008735327708688947874 199676380265433570337846245132101923066807340999 := invPair_ok rfl
private theorem invL1_52 : invPair 1935015443660624993353435108527 46682757782996536233760608226532508372882274367 := invPair_ok rfl
private theorem invL1_53 : invPair 1934992904312514658998181269180 20229135071032252939580493837344598470470340571 := invPair_ok rfl
set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem invFixed1 : ∀ q : Fin 54, invPair (certA 1 q) (certB 1 q) :=
  Fin.cases invL1_0 (Fin.cases invL1_1 (Fin.cases invL1_2 (Fin.cases invL1_3 (Fin.cases invL1_4 (Fin.cases invL1_5 (Fin.cases invL1_6 (Fin.cases invL1_7 (Fin.cases invL1_8 (Fin.cases invL1_9 (Fin.cases invL1_10 (Fin.cases invL1_11 (Fin.cases invL1_12 (Fin.cases invL1_13 (Fin.cases invL1_14 (Fin.cases invL1_15 (Fin.cases invL1_16 (Fin.cases invL1_17 (Fin.cases invL1_18 (Fin.cases invL1_19 (Fin.cases invL1_20 (Fin.cases invL1_21 (Fin.cases invL1_22 (Fin.cases invL1_23 (Fin.cases invL1_24 (Fin.cases invL1_25 (Fin.cases invL1_26 (Fin.cases invL1_27 (Fin.cases invL1_28 (Fin.cases invL1_29 (Fin.cases invL1_30 (Fin.cases invL1_31 (Fin.cases invL1_32 (Fin.cases invL1_33 (Fin.cases invL1_34 (Fin.cases invL1_35 (Fin.cases invL1_36 (Fin.cases invL1_37 (Fin.cases invL1_38 (Fin.cases invL1_39 (Fin.cases invL1_40 (Fin.cases invL1_41 (Fin.cases invL1_42 (Fin.cases invL1_43 (Fin.cases invL1_44 (Fin.cases invL1_45 (Fin.cases invL1_46 (Fin.cases invL1_47 (Fin.cases invL1_48 (Fin.cases invL1_49 (Fin.cases invL1_50 (Fin.cases invL1_51 (Fin.cases invL1_52 (Fin.cases invL1_53 ((fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem invL2_0 : invPair 13643263932987963988515736252622746 104391903530148139964739708976080754897420360404 := invPair_ok rfl
private theorem invL2_1 : invPair 19100579726708505462262780706122029 93550756238196680668070637603012706915548734945 := invPair_ok rfl
private theorem invL2_2 : invPair 5457262781749892513279677892208059 214747517631449809295238914283817173742506513591 := invPair_ok rfl
private theorem invL2_3 : invPair 28196070689775173876430280809576708 92014867095207498227203067352336838631847008253 := invPair_ok rfl
private theorem invL2_4 : invPair 37291562011855012723799191724005159 16732918780087665074994312570297956299278501754 := invPair_ok rfl
private theorem invL2_5 : invPair 25467439603324344470602055091021103 182619737371244325548636128626631912072946670296 := invPair_ok rfl
private theorem invL2_6 : invPair 909544334704636688416065461480370 3625705532305787840120780017493908698224809764 := invPair_ok rfl
private theorem invL2_7 : invPair 22738754447359370840468555643860606 34116882193546118633404129824580532663917181621 := invPair_ok rfl
private theorem invL2_8 : invPair 13643263978792498939837493313536139 86680620017394089210637021473690525526599496379 := invPair_ok rfl
private theorem invL2_9 : invPair 19100579771520524514502390737643809 3411688403213956611795590764685964423291024438 := invPair_ok rfl
private theorem invL2_10 : invPair 5457262780042211703585848664064089 5384604397190518751764563183476010936170133496 := invPair_ok rfl
private theorem invL2_11 : invPair 28196070643582518807629346410530332 93487810180219161386330068919723356639124205915 := invPair_ok rfl
private theorem invL2_12 : invPair 37291561967035326504379112225148981 176344893567834728688314721196218626314551544606 := invPair_ok rfl
private theorem invL2_13 : invPair 25467439604639291573998452348897248 2882940008336909876644402565044023116747986106 := invPair_ok rfl
private theorem invL2_14 : invPair 909544380706300905543741120832021 780533840854213261442180245401699826451219610 := invPair_ok rfl
private theorem invL2_15 : invPair 22738754491908552172693547226536254 153614093159906018875099141892981597933152930815 := invPair_ok rfl
private theorem invL2_16 : invPair 13643263977610509204534178537544160 3210260141478445960442592809592959125747906801 := invPair_ok rfl
private theorem invL2_17 : invPair 19100579725327869452205615607219343 93878077306793889089687283947002250256175187182 := invPair_ok rfl
private theorem invL2_18 : invPair 5457262735748236115775109152792734 1926156269977753046983477571013827718280893656 := invPair_ok rfl
private theorem invL2_19 : invPair 28196070645160295811346041774667138 151801240938146853804853043468313902167131106363 := invPair_ok rfl
private theorem invL2_20 : invPair 37291562013234119987341191851998548 201338162234467636907224693263011173436386426312 := invPair_ok rfl
private theorem invL2_21 : invPair 25467439649319889821078758500466568 61511101403066705744523456988826454080153406263 := invPair_ok rfl
private theorem invL2_22 : invPair 909544379327189727314441862159008 2165351915492274802966615795599604536509868494 := invPair_ok rfl
private theorem invL2_23 : invPair 22738754445978723100938749672973887 31485727940485800298036049850815833293013865901 := invPair_ok rfl
private theorem invL2_24 : invPair 13643263932790822991589772938250234 141866519750173360378162499569959947090604791025 := invPair_ok rfl
private theorem invL2_25 : invPair 19100579726905646459198128413216819 61120834700151968122870815522620260370724565410 := invPair_ok rfl
private theorem invL2_26 : invPair 5457262781421334611283041233211192 637859798959807933145565909272293979449383589860 := invPair_ok rfl
private theorem invL2_27 : invPair 28196070689578056338459205092489756 182682683865494477126177595959730602376957502082 := invPair_ok rfl
private theorem invL2_28 : invPair 37291562011657887366195403233664387 6467280391065095550249928633542726392603745927 := invPair_ok rfl
private theorem invL2_29 : invPair 25467439603258651657367570739807525 212456273916120758939327806129591884683139688892 := invPair_ok rfl
private theorem invL2_30 : invPair 909544334704636688392327653930655 1624013948039663937038851390431273093214296822 := invPair_ok rfl
private theorem invL2_31 : invPair 22738754447293670207553993634591386 63349132672106461626305069572921957859707990604 := invPair_ok rfl
private theorem invL2_32 : invPair 13643263978989616477818174883940585 90545521202434359218592680353080849060863494061 := invPair_ok rfl
private theorem invL2_33 : invPair 19100579771323406976502829651497199 185603391297402933862293233374132547303320222735 := invPair_ok rfl
private theorem invL2_34 : invPair 5457262780370793064508776820989250 13547837193258212304422473333123410766891233026 := invPair_ok rfl
private theorem invL2_35 : invPair 28196070643779644165261509539633154 2757047245126030498080402717209097853183767739 := invPair_ok rfl
private theorem invL2_36 : invPair 37291561967232467501276590170461835 1611424803701825035416509943795696275446359157 := invPair_ok rfl
private theorem invL2_37 : invPair 25467439604704992206884528989106810 155074446780908890082420644952821957537533751564 := invPair_ok rfl
private theorem invL2_38 : invPair 909544380706300905557983805361850 4167043514510287647290418907552898894657007879 := invPair_ok rfl
private theorem invL2_39 : invPair 22738754491974268444873313321717898 183589110559987310477517642019158890752066761609 := invPair_ok rfl
private theorem invL2_40 : invPair 13643263977413383846882914432103958 11814116964861395650647653613319763024998488037 := invPair_ok rfl
private theorem invL2_41 : invPair 19100579725524994809828283613302279 850618216501145543660379459397071636408707714372 := invPair_ok rfl
private theorem invL2_42 : invPair 5457262735419662574494278161843671 213450826582846018033084345116278004069004496140 := invPair_ok rfl
private theorem invL2_43 : invPair 28196070644963154814458169682671778 63814935546135192184456196288909810767835072118 := invPair_ok rfl
private theorem invL2_44 : invPair 37291562013037002449351015158574216 101097115807812731891418476639077399876875718371 := invPair_ok rfl
private theorem invL2_45 : invPair 25467439649254173548889497282265038 62933687783715597169743360078780435767307326256 := invPair_ok rfl
private theorem invL2_46 : invPair 909544379327189727319189423668951 2706689897161962920382213549994099118888180994 := invPair_ok rfl
private theorem invL2_47 : invPair 141741569542681931550553928 90691196828199364899948578920535267913636601092 := invPair_ok rfl
private theorem invL2_48 : invPair 141742719030070214949040334 90691196721192460097531854639582810257507601092 := invPair_ok rfl
private theorem invL2_49 : invPair 141742527448838834382625933 90691197363233888912032209712777927074966476342 := invPair_ok rfl
private theorem invL2_50 : invPair 141742335867607453816211532 90691197256226984109615485431825469418837476342 := invPair_ok rfl
private theorem invL2_51 : invPair 141742144286376073249797131 90691197149220079307198751763392674114954170693 := invPair_ok rfl
private theorem invL2_52 : invPair 141741952705144692683382730 90691197042213174504782027482440216458825170693 := invPair_ok rfl
private theorem invL2_53 : invPair 141741761123913312116968329 90691196935206269702365303201487725569765601092 := invPair_ok rfl
set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem invFixed2 : ∀ q : Fin 54, invPair (certA 2 q) (certB 2 q) :=
  Fin.cases invL2_0 (Fin.cases invL2_1 (Fin.cases invL2_2 (Fin.cases invL2_3 (Fin.cases invL2_4 (Fin.cases invL2_5 (Fin.cases invL2_6 (Fin.cases invL2_7 (Fin.cases invL2_8 (Fin.cases invL2_9 (Fin.cases invL2_10 (Fin.cases invL2_11 (Fin.cases invL2_12 (Fin.cases invL2_13 (Fin.cases invL2_14 (Fin.cases invL2_15 (Fin.cases invL2_16 (Fin.cases invL2_17 (Fin.cases invL2_18 (Fin.cases invL2_19 (Fin.cases invL2_20 (Fin.cases invL2_21 (Fin.cases invL2_22 (Fin.cases invL2_23 (Fin.cases invL2_24 (Fin.cases invL2_25 (Fin.cases invL2_26 (Fin.cases invL2_27 (Fin.cases invL2_28 (Fin.cases invL2_29 (Fin.cases invL2_30 (Fin.cases invL2_31 (Fin.cases invL2_32 (Fin.cases invL2_33 (Fin.cases invL2_34 (Fin.cases invL2_35 (Fin.cases invL2_36 (Fin.cases invL2_37 (Fin.cases invL2_38 (Fin.cases invL2_39 (Fin.cases invL2_40 (Fin.cases invL2_41 (Fin.cases invL2_42 (Fin.cases invL2_43 (Fin.cases invL2_44 (Fin.cases invL2_45 (Fin.cases invL2_46 (Fin.cases invL2_47 (Fin.cases invL2_48 (Fin.cases invL2_49 (Fin.cases invL2_50 (Fin.cases invL2_51 (Fin.cases invL2_52 (Fin.cases invL2_53 ((fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem invL3_0 : invPair 122789749916272837192257337806295343 33577342890308938287035108531686900394920959978 := invPair_ok rfl
private theorem invL3_1 : invPair 154697756758413117005943099597592888 2731868407599858817926889022082278821551618265 := invPair_ok rfl
private theorem invL3_2 : invPair 55482652346008029825834589742675847 1850620535461098209760082056768111021038254043 := invPair_ok rfl
private theorem invL3_3 : invPair 232028884766128666938275636103986734 850231545022636100904637055300123333685750181056 := invPair_ok rfl
private theorem invL3_4 : invPair 179182432663779026887666455602600542 1060410960695121429727005604646344920109198223545 := invPair_ok rfl
private theorem invL3_5 : invPair 295622423010743936166005599007529321 152722054491571147435254518326677431868269107478 := invPair_ok rfl
private theorem invL3_6 : invPair 120969526888813210775579126107046325 1850620542018907797810517503144775291728681288 := invPair_ok rfl
private theorem invL3_7 : invPair 158318885111106752724388931672978820 5396044968706220654498486046539415752585955 := invPair_ok rfl
private theorem invL3_8 : invPair 53663943331114444419360229157209096 123029397281993220081055894104427041847675230734 := invPair_ok rfl
private theorem invL3_9 : invPair 231973198576141018626245332115500367 61342046323834750906500664430826264362176401732 := invPair_ok rfl
private theorem invL3_10 : invPair 181909927090316417317289613812247224 1850620542018908915604017911647219818576712243 := invPair_ok rfl
private theorem invL3_11 : invPair 293895768200273946231128119587568210 151936125267927860006010542913143287391576606147 := invPair_ok rfl
private theorem invL3_12 : invPair 125518759775354682928224451083877470 63451645711541288950580237178785948025699952642 := invPair_ok rfl
private theorem invL3_13 : invPair 153787834259590967858506648528710319 33053989135813212424738807701624365797210899377 := invPair_ok rfl
private theorem invL3_14 : invPair 50934555126666458456951881925601788 1850620541993440959130252818441728196576705325 := invPair_ok rfl
private theorem invL3_15 : invPair 231118583448614296809726628980201183 7194085447279445200609194699387583696594254 := invPair_ok rfl
private theorem invL3_16 : invPair 179182432663779030238941640102302183 152105181097023098055348611015148910926809657163 := invPair_ok rfl
private theorem invL3_17 : invPair 293802956831791970561418069581485372 152195104234075456031875405781662385840318044470 := invPair_ok rfl
private theorem invL3_18 : invPair 126427546606976908950063721661628267 1850620537625811838290354422294863243499506653 := invPair_ok rfl
private theorem invL3_19 : invPair 157408962612284603576952480604105855 2819993189373297296487537964309741589732243944 := invPair_ok rfl
private theorem invL3_20 : invPair 54574623467321099203250297830269625 123642673545793356698013625445121233696367817146 := invPair_ok rfl
private theorem invL3_21 : invPair 233791149480323921571706130671038143 123202049508361246473563363619584346850953256115 := invPair_ok rfl
private theorem invL3_22 : invPair 178270615913720175759663745579817625 1850620539822360958991838877291544918281744489 := invPair_ok rfl
private theorem invL3_23 : invPair 295715234379225956519384775676325516 152632134138258187380915749655651744549982539692 := invPair_ok rfl
private theorem invL3_24 : invPair 125518759775354686279499635583586314 849440218908595077860998647315604509481129755848 := invPair_ok rfl
private theorem invL3_25 : invPair 157427524254879497422748762810130943 2731868409478066537387447237163864830914057110 := invPair_ok rfl
private theorem invL3_26 : invPair 52755915399079774727282388271145336 1850620537638545780103666356713890953335670041 := invPair_ok rfl
private theorem invL3_27 : invPair 232936534352797199755187427535753365 122229080126172394001722015285684289616274249267 := invPair_ok rfl
private theorem invL3_28 : invPair 183728256970967004267859067113918943 93854696832899881936380024833116841285117614418 := invPair_ok rfl
private theorem invL3_29 : invPair 296530830234797000312480755874528630 212476055533499582726710765328591764907126774315 := invPair_ok rfl
private theorem invL3_30 : invPair 120969526888813210775579126107048726 1850620531080735492950510432356792592913558880 := invPair_ok rfl
private theorem invL3_31 : invPair 153769272616996118696379492985403390 5396045006907055242491994331472550973405209 := invPair_ok rfl
private theorem invL3_32 : invPair 54574623467321102554525482329964063 123027598294363156607557207117987021928988074026 := invPair_ok rfl
private theorem invL3_33 : invPair 232880848162809551443157123547257394 93854697264995888503067440480897902238717617404 := invPair_ok rfl
private theorem invL3_34 : invPair 181000762228878821841251091509986425 1850620531080736641442592208105026133556663285 := invPair_ok rfl
private theorem invL3_35 : invPair 298443107782230986270447461969390383 124261345191650382979728627262297220162517189235 := invPair_ok rfl
private theorem invL3_36 : invPair 122789749916272833840982153306596103 121973698089186908178181796348293437282773369235 := invPair_ok rfl
private theorem invL3_37 : invPair 158337446753701601886516087216292952 33052191203302930581332147664293563053306711892 := invPair_ok rfl
private theorem invL3_38 : invPair 50934555126666458456951881925613793 1850620531106203084850451824573616827323294009 := invPair_ok rfl
private theorem invL3_39 : invPair 233846835670311614567405561322242669 7194085453646251006596903346305800744206260 := invPair_ok rfl
private theorem invL3_40 : invPair 183728256970967007619134251613625386 184009951164176656130999718855190131671106981909 := invPair_ok rfl
private theorem invL3_41 : invPair 298350296413749010600737411963293139 124351268443776385652641266006179949879865792217 := invPair_ok rfl
private theorem invL3_42 : invPair 121880964662404400240307744715072386 1850620535473831452470673704787936021709150317 := invPair_ok rfl
private theorem invL3_43 : invPair 154679195115818223160146817391572602 2819993201884070660850885051402137290698815169 := invPair_ok rfl
private theorem invL3_44 : invPair 53663943331114441068085044657495450 31377819710131961311796137238173800910307124342 := invPair_ok rfl
private theorem invL3_45 : invPair 231062897258626603814027198328999058 34197813116345928086829653553742186718691293788 := invPair_ok rfl
private theorem invL3_46 : invPair 178270615913720175759663745579810422 1850620533277284598054771434041932414418045440 := invPair_ok rfl
private theorem invL3_47 : invPair 1953111050913770502802121248958 50357021225961816842660075197052740232195632 := invPair_ok rfl
private theorem invL3_48 : invPair 1953111050913770502802121248958 50357021225961816842660075197052740232195632 := invPair_ok rfl
private theorem invL3_49 : invPair 1953111050913770502802121248958 50357021225961816842660075197052740232195632 := invPair_ok rfl
private theorem invL3_50 : invPair 1953111050913770502802121248958 50357021225961816842660075197052740232195632 := invPair_ok rfl
private theorem invL3_51 : invPair 1953111050913770502802121248958 50357021225961816842660075197052740232195632 := invPair_ok rfl
private theorem invL3_52 : invPair 1953111050913770502802121248958 50357021225961816842660075197052740232195632 := invPair_ok rfl
private theorem invL3_53 : invPair 1953111050913770502802121248958 50357021225961816842660075197052740232195632 := invPair_ok rfl
set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem invFixed3 : ∀ q : Fin 54, invPair (certA 3 q) (certB 3 q) :=
  Fin.cases invL3_0 (Fin.cases invL3_1 (Fin.cases invL3_2 (Fin.cases invL3_3 (Fin.cases invL3_4 (Fin.cases invL3_5 (Fin.cases invL3_6 (Fin.cases invL3_7 (Fin.cases invL3_8 (Fin.cases invL3_9 (Fin.cases invL3_10 (Fin.cases invL3_11 (Fin.cases invL3_12 (Fin.cases invL3_13 (Fin.cases invL3_14 (Fin.cases invL3_15 (Fin.cases invL3_16 (Fin.cases invL3_17 (Fin.cases invL3_18 (Fin.cases invL3_19 (Fin.cases invL3_20 (Fin.cases invL3_21 (Fin.cases invL3_22 (Fin.cases invL3_23 (Fin.cases invL3_24 (Fin.cases invL3_25 (Fin.cases invL3_26 (Fin.cases invL3_27 (Fin.cases invL3_28 (Fin.cases invL3_29 (Fin.cases invL3_30 (Fin.cases invL3_31 (Fin.cases invL3_32 (Fin.cases invL3_33 (Fin.cases invL3_34 (Fin.cases invL3_35 (Fin.cases invL3_36 (Fin.cases invL3_37 (Fin.cases invL3_38 (Fin.cases invL3_39 (Fin.cases invL3_40 (Fin.cases invL3_41 (Fin.cases invL3_42 (Fin.cases invL3_43 (Fin.cases invL3_44 (Fin.cases invL3_45 (Fin.cases invL3_46 (Fin.cases invL3_47 (Fin.cases invL3_48 (Fin.cases invL3_49 (Fin.cases invL3_50 (Fin.cases invL3_51 (Fin.cases invL3_52 (Fin.cases invL3_53 ((fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem invL4_0 : invPair 91143020040261451173184440095490164 137167130485888350006912401136269203073076583998 := invPair_ok rfl
private theorem invL4_1 : invPair 46577551829521982748198270823899145 28618974593120376868005579481122111176981783784 := invPair_ok rfl
private theorem invL4_2 : invPair 180278386229934992093708776761988313 172963778591835759513893817573668447229080775460 := invPair_ok rfl
private theorem invL4_3 : invPair 91145192131251800190336504499085292 49220391803121215251568979248613084200908639235 := invPair_ok rfl
private theorem invL4_4 : invPair 46575379848862224859316582541702801 120507949120285059071582061412305210278041504461 := invPair_ok rfl
private theorem invL4_5 : invPair 180280349223662026724976823229513027 113713348260560495200174621506780562544626945328 := invPair_ok rfl
private theorem invL4_6 : invPair 91143368408305394643935547282905299 75535810740052136373827254418183306422729361 := invPair_ok rfl
private theorem invL4_7 : invPair 46577428134081961293981817658400204 73523050082076907196018671220880914364644552207 := invPair_ok rfl
private theorem invL4_8 : invPair 180278300713837353579913809663720205 19452198271841605852969035188181106032443224118 := invPair_ok rfl
private theorem invL4_9 : invPair 91145192133091801062611249316981410 70305595797722595052642836130266703038100093587 := invPair_ok rfl
private theorem invL4_10 : invPair 46575465361739957617298369792543077 97336525762438330878033787004034145831391566527 := invPair_ok rfl
private theorem invL4_11 : invPair 180280472919101281763076592690016999 6080610756637276597880107381825853440760193857 := invPair_ok rfl
private theorem invL4_12 : invPair 91143020039342080212536442155581792 102944139169021532330443574430004219056785301285 := invPair_ok rfl
private theorem invL4_13 : invPair 46577428133621646366665682323606217 104339748535944479865097777560330970528314623895 := invPair_ok rfl
private theorem invL4_14 : invPair 180278649081880968625696835718607147 62946464931009570357836862547503433150263043 := invPair_ok rfl
private theorem invL4_15 : invPair 91145068436272750581765719522843426 18369522372889737875055480852007954542311818120 := invPair_ok rfl
private theorem invL4_16 : invPair 46575379847942525473700503428912629 172053755565011557705414613928214247434955678591 := invPair_ok rfl
private theorem invL4_17 : invPair 180280472921861939995517690563367066 128910377534687382031561486650954260596608450342 := invPair_ok rfl
private theorem invL4_18 : invPair 91143105553138746031208786212730433 165561296949072540456209604271774449166379019881 := invPair_ok rfl
private theorem invL4_19 : invPair 46577551827221748975057144773172185 126935663228987222093523151041200608722502066404 := invPair_ok rfl
private theorem invL4_20 : invPair 180278300715678148157260311894855572 180242166608466198079480441282878751621536085912 := invPair_ok rfl
private theorem invL4_21 : invPair 91145068437192504693477583811508196 206823480488154783433015711134912804038805678621 := invPair_ok rfl
private theorem invL4_22 : invPair 46575728215985538407042047744111281 37770854363035455695595410618682313062468863 := invPair_ok rfl
private theorem invL4_23 : invPair 180280349224582820803492029656208919 52641071800600905341810324446195076214570601279 := invPair_ok rfl
private theorem invL4_24 : invPair 91143020037961600596702760735240872 7693833850460124869407066656092690724355366685 := invPair_ok rfl
private theorem invL4_25 : invPair 46577551828142023138564051142148532 128198185562818382482237833514994150927273825517 := invPair_ok rfl
private theorem invL4_26 : invPair 180278386227635196254721777160270935 637343639592698866839567362895564705245537990231 := invPair_ok rfl
private theorem invL4_27 : invPair 91145192131251718084094484135863687 168892054082705876006637988871341293602309678119 := invPair_ok rfl
private theorem invL4_28 : invPair 46575379847482402093419063023118155 163189121571146327235057063909409766207377723612 := invPair_ok rfl
private theorem invL4_29 : invPair 180280349225961932038953182832302219 174181340007532234228892730669785647556916990144 := invPair_ok rfl
private theorem invL4_30 : invPair 91143368406005489329959187558937637 75535680023163059623903807697346702423116668 := invPair_ok rfl
private theorem invL4_31 : invPair 46577428131782055980005457974668500 22027600562303899841594467359799431735703505427 := invPair_ok rfl
private theorem invL4_32 : invPair 180278300715217176345811329020890423 201413697191412671099810307831598481123402756213 := invPair_ok rfl
private theorem invL4_33 : invPair 91145192132631814526066509235532033 64198008334474986497895363240903150766684113285 := invPair_ok rfl
private theorem invL4_34 : invPair 46575465363119944595679929877097697 177231536111921432447606474236933986131024450085 := invPair_ok rfl
private theorem invL4_35 : invPair 180280472919101418606813293053656862 11544347462041423899577853409676015150132785596 := invPair_ok rfl
private theorem invL4_36 : invPair 91143020038882121044739042073635650 1059574676767495709181721783451711614418946874303 := invPair_ok rfl
private theorem invL4_37 : invPair 46577428132241604650789442157690827 87826241941165153628506553032972611506080722315 := invPair_ok rfl
private theorem invL4_38 : invPair 180278649083261010341573075844286579 62946799029141873270204499005059531458309461 := invPair_ok rfl
private theorem invL4_39 : invPair 91145068437652792297641959850408542 192390798669192207878136084799815378008135135672 := invPair_ok rfl
private theorem invL4_40 : invPair 46575379848402484641497903268737129 19668014090526958297466730680419685322518740962 := invPair_ok rfl
private theorem invL4_41 : invPair 180280472919562007312793990717541209 73834184526611003362925880378613457313406559894 := invPair_ok rfl
private theorem invL4_42 : invPair 91143105553598814673995546457162817 189045653503950925041266203881876299528688982510 := invPair_ok rfl
private theorem invL4_43 : invPair 46577551827221776343804484652908738 36857743033467986049099574991037522999491241622 := invPair_ok rfl
private theorem invL4_44 : invPair 180278300713378297580778632453899066 171208477174562129151893390783620011926780225085 := invPair_ok rfl
private theorem invL4_45 : invPair 91145068436732655000669544053227426 194246814084254618133522930189681436143365471317 := invPair_ok rfl
private theorem invL4_46 : invPair 46575728216445388099850087300506367 37767900859144221687894783256309926857514327 := invPair_ok rfl
private theorem invL4_47 : invPair 391315155699920662541343513471 5557256982022442282744465250326060141758093851 := invPair_ok rfl
private theorem invL4_48 : invPair 391315155715559946735675465667 5577040097491563816605221075115549938615383813 := invPair_ok rfl
private theorem invL4_49 : invPair 391315155703830483589926501520 5609412468259217235492318866757394191606377782 := invPair_ok rfl
private theorem invL4_50 : invPair 391315155719469767784258453716 5629195583728338768406422399896355012856695293 := invPair_ok rfl
private theorem invL4_51 : invPair 391315155707740304638509489569 5573443167406268992109126454850286433893090860 := invPair_ok rfl
private theorem invL4_52 : invPair 391315155723379588832841441765 5593226282875390526127657662233167901448707565 := invPair_ok rfl
private theorem invL4_53 : invPair 391315155711650125687092477618 5625598653643043943910327779631091508134402333 := invPair_ok rfl
set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem invFixed4 : ∀ q : Fin 54, invPair (certA 4 q) (certB 4 q) :=
  Fin.cases invL4_0 (Fin.cases invL4_1 (Fin.cases invL4_2 (Fin.cases invL4_3 (Fin.cases invL4_4 (Fin.cases invL4_5 (Fin.cases invL4_6 (Fin.cases invL4_7 (Fin.cases invL4_8 (Fin.cases invL4_9 (Fin.cases invL4_10 (Fin.cases invL4_11 (Fin.cases invL4_12 (Fin.cases invL4_13 (Fin.cases invL4_14 (Fin.cases invL4_15 (Fin.cases invL4_16 (Fin.cases invL4_17 (Fin.cases invL4_18 (Fin.cases invL4_19 (Fin.cases invL4_20 (Fin.cases invL4_21 (Fin.cases invL4_22 (Fin.cases invL4_23 (Fin.cases invL4_24 (Fin.cases invL4_25 (Fin.cases invL4_26 (Fin.cases invL4_27 (Fin.cases invL4_28 (Fin.cases invL4_29 (Fin.cases invL4_30 (Fin.cases invL4_31 (Fin.cases invL4_32 (Fin.cases invL4_33 (Fin.cases invL4_34 (Fin.cases invL4_35 (Fin.cases invL4_36 (Fin.cases invL4_37 (Fin.cases invL4_38 (Fin.cases invL4_39 (Fin.cases invL4_40 (Fin.cases invL4_41 (Fin.cases invL4_42 (Fin.cases invL4_43 (Fin.cases invL4_44 (Fin.cases invL4_45 (Fin.cases invL4_46 (Fin.cases invL4_47 (Fin.cases invL4_48 (Fin.cases invL4_49 (Fin.cases invL4_50 (Fin.cases invL4_51 (Fin.cases invL4_52 (Fin.cases invL4_53 ((fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem invL5_0 : invPair 3707208009511211705621085383611460 108740592166183406607872548843630257516833943203 := invPair_ok rfl
private theorem invL5_1 : invPair 4591781252618088624064886265076478 79873429745881275399468958684853796569792921819 := invPair_ok rfl
private theorem invL5_2 : invPair 39414505732476885608486491893817 8339482487943912794946414285495452649318333889 := invPair_ok rfl
private theorem invL5_3 : invPair 2845831781567338545138602805228759 127741375632353431803714527282831033786549581233 := invPair_ok rfl
private theorem invL5_4 : invPair 4664732023382794109176434407404703 182107174861269709212315537222226384627793452294 := invPair_ok rfl
private theorem invL5_5 : invPair 4634815521923743461783170366472164 180139654346532958129711399295986625730284963900 := invPair_ok rfl
private theorem invL5_6 : invPair 1910958030327349938815258035206208 68958545131273881331442642330499995924706215137 := invPair_ok rfl
private theorem invL5_7 : invPair 3740142721822923662530050617856882 14563970119981516005851334236564451175991066406 := invPair_ok rfl
private theorem invL5_8 : invPair 5555718291871647935732928655925209 1086273483551165876647348644372800201158801218 := invPair_ok rfl
private theorem invL5_9 : invPair 3670682316218146020638893638777173 122856744540245000772975113878603562331439648046 := invPair_ok rfl
private theorem invL5_10 : invPair 20468841079937339980364181614055 131751952623810456857644446476242052499747135856 := invPair_ok rfl
private theorem invL5_11 : invPair 979539888309285979699377345669631 211441938331361032385541848242013563750378811421 := invPair_ok rfl
private theorem invL5_12 : invPair 3707208019170928973060624564124281 138109526588069132448628949779350259471463606671 := invPair_ok rfl
private theorem invL5_13 : invPair 3684456383719588207062327196366489 123962800475385715710582076854601959739661068739 := invPair_ok rfl
private theorem invL5_14 : invPair 2769019683726957640406785849191472 113332073358749911442904084362149913645660371033 := invPair_ok rfl
private theorem invL5_15 : invPair 5581876812997901568757059441650456 165775314502511977515784589264763712619160557039 := invPair_ok rfl
private theorem invL5_16 : invPair 1943785471942648733302833127284088 113429190668614855085205251672512378486719839400 := invPair_ok rfl
private theorem invL5_17 : invPair 5537702832297627551943000610670890 13977670646738046270306755410654100613624777728 := invPair_ok rfl
private theorem invL5_18 : invPair 75419002472519763206813783715164 170812814356567420957117042884063758276080904931 := invPair_ok rfl
private theorem invL5_19 : invPair 4647467593941329835345789413404478 70248045164777905050740270956438538767702356992 := invPair_ok rfl
private theorem invL5_20 : invPair 5555718295091553691546108382762816 1086273490363648070662095219370410689268029149 := invPair_ok rfl
private theorem invL5_21 : invPair 5489066236612719453057488905079993 189968265907991623896466751612214699345011333527 := invPair_ok rfl
private theorem invL5_22 : invPair 944948872177068890070536093823293 133600774805940880378164019569953398367846734597 := invPair_ok rfl
private theorem invL5_23 : invPair 1884700114056646355436192124533328 73702896532650375449828836535794389835713158832 := invPair_ok rfl
private theorem invL5_24 : invPair 2789979698756059262433958603320795 78700830985158628951095544306485389356076923810 := invPair_ok rfl
private theorem invL5_25 : invPair 1871267672113785454302545097177246 146529939602765702518820020442046502408137586519 := invPair_ok rfl
private theorem invL5_26 : invPair 39414515392194153048025672406638 12272725510593776819269581946740366423209990814 := invPair_ok rfl
private theorem invL5_27 : invPair 3763492908702856915404362809535671 118871345746679377145119378115225205992998828983 := invPair_ok rfl
private theorem invL5_28 : invPair 1943785488042177512368731761472123 67012606382927794419095603844193149414963544265 := invPair_ok rfl
private theorem invL5_29 : invPair 1903262223537852418111995167498100 193239673642780582067506871353831140550673370779 := invPair_ok rfl
private theorem invL5_30 : invPair 4626384481859468590654237028085226 33000035068581523593851824970557242246036951036 := invPair_ok rfl
private theorem invL5_31 : invPair 2833521261050501073162249015223090 854094645725234921178019423024081785235651929676 := invPair_ok rfl
private theorem invL5_32 : invPair 1015684431690272371229792965428020 1086273023523981403693733303753333670205058554 := invPair_ok rfl
private theorem invL5_33 : invPair 2753021214841873696878571449171117 167205093626587358015623401824870484932689014076 := invPair_ok rfl
private theorem invL5_34 : invPair 20468844299843095793543908451662 195462576593274964616686975418508050121881686031 := invPair_ok rfl
private theorem invL5_35 : invPair 5519140713156704221827658387193297 144832188883276312616862816355865125842083616612 := invPair_ok rfl
private theorem invL5_36 : invPair 2789979711635682285686677510671223 120204008341632105477459982205364093156657558002 := invPair_ok rfl
private theorem invL5_37 : invPair 2777834903627731082815447232707055 65904751540155928878965371280289278035686680058 := invPair_ok rfl
private theorem invL5_38 : invPair 3691768004232775644859502565270738 100224860202433564517549924320517483848116763750 := invPair_ok rfl
private theorem invL5_39 : invPair 1031236064194927080676441851445110 81116168964447053640790815601437706410035849246 := invPair_ok rfl
private theorem invL5_40 : invPair 4664732016942982597550074953729489 182107175176859536374745339779375766235239407478 := invPair_ok rfl
private theorem invL5_41 : invPair 998102001010397798188360115472010 180645022879601603375172943709702164792722557377 := invPair_ok rfl
private theorem invL5_42 : invPair 75419018572048542272712417903199 1058977581807821331998493196686443010748255467370 := invPair_ok rfl
private theorem invL5_43 : invPair 1926954026316649688836167152855674 115619721390741560644971906935876342040308128042 := invPair_ok rfl
private theorem invL5_44 : invPair 1015684451009706906108871326453662 1086273028719294940478129951920730571621551692 := invPair_ok rfl
private theorem invL5_45 : invPair 938425481369933453350511861199433 157148077677683841234993758699215573886183213952 := invPair_ok rfl
private theorem invL5_46 : invPair 5479462754806836451439879116907951 1058563934871015685716782754831562630049938231378 := invPair_ok rfl
private theorem invL5_47 : invPair 1170424026688930718743502652985 1253530138067821903657298813729573432832932152 := invPair_ok rfl
private theorem invL5_48 : invPair 1170424026688930737733749045704 207758681979149301315546328420116515441067522262 := invPair_ok rfl
private theorem invL5_49 : invPair 1170424026688930723491064868822 209648868620027068417819440613260098789288643432 := invPair_ok rfl
private theorem invL5_50 : invPair 1170424026688930742481310437998 176575097089613585051888120507099248961004055570 := invPair_ok rfl
private theorem invL5_51 : invPair 1170424026688930728238626261116 71728182041593397476866511855603669638806739991 := invPair_ok rfl
private theorem invL5_52 : invPair 1170424026688930747228871830292 70778592012645236516210685782651164394325398187 := invPair_ok rfl
private theorem invL5_53 : invPair 1170424026688930732986187653410 141253243045140852581527137617597837121666898026 := invPair_ok rfl
set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem invFixed5 : ∀ q : Fin 54, invPair (certA 5 q) (certB 5 q) :=
  Fin.cases invL5_0 (Fin.cases invL5_1 (Fin.cases invL5_2 (Fin.cases invL5_3 (Fin.cases invL5_4 (Fin.cases invL5_5 (Fin.cases invL5_6 (Fin.cases invL5_7 (Fin.cases invL5_8 (Fin.cases invL5_9 (Fin.cases invL5_10 (Fin.cases invL5_11 (Fin.cases invL5_12 (Fin.cases invL5_13 (Fin.cases invL5_14 (Fin.cases invL5_15 (Fin.cases invL5_16 (Fin.cases invL5_17 (Fin.cases invL5_18 (Fin.cases invL5_19 (Fin.cases invL5_20 (Fin.cases invL5_21 (Fin.cases invL5_22 (Fin.cases invL5_23 (Fin.cases invL5_24 (Fin.cases invL5_25 (Fin.cases invL5_26 (Fin.cases invL5_27 (Fin.cases invL5_28 (Fin.cases invL5_29 (Fin.cases invL5_30 (Fin.cases invL5_31 (Fin.cases invL5_32 (Fin.cases invL5_33 (Fin.cases invL5_34 (Fin.cases invL5_35 (Fin.cases invL5_36 (Fin.cases invL5_37 (Fin.cases invL5_38 (Fin.cases invL5_39 (Fin.cases invL5_40 (Fin.cases invL5_41 (Fin.cases invL5_42 (Fin.cases invL5_43 (Fin.cases invL5_44 (Fin.cases invL5_45 (Fin.cases invL5_46 (Fin.cases invL5_47 (Fin.cases invL5_48 (Fin.cases invL5_49 (Fin.cases invL5_50 (Fin.cases invL5_51 (Fin.cases invL5_52 (Fin.cases invL5_53 ((fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem invL6_0 : invPair 39094615197148793195259339764961304 125121012028918992482944388869494515357493994452 := invPair_ok rfl
private theorem invL6_1 : invPair 128230058278008220622420385782693588 32179935442987546701887916255646618723102760634 := invPair_ok rfl
private theorem invL6_2 : invPair 172797513492169777094797628076439438 183607095316281031180025001628069430442752186010 := invPair_ok rfl
private theorem invL6_3 : invPair 39094769733366963294820277943484694 32902918284086290004357431216437159858975225009 := invPair_ok rfl
private theorem invL6_4 : invPair 128229903825510665507901004158848795 868659055825117603529137793495010443691244294 := invPair_ok rfl
private theorem invL6_5 : invPair 172797691398268877525908733429243291 93376305656613405492143543696334278100134114201 := invPair_ok rfl
private theorem invL6_6 : invPair 39094577037915046112372151929039861 62946277116607153987292444848602056040546981 := invPair_ok rfl
private theorem invL6_7 : invPair 128230027534610518709909920487547999 3010630700085181304430203602569922126235848314 := invPair_ok rfl
private theorem invL6_8 : invPair 172797528210231964650630037979817329 92219892527184216568088913315963159589537164932 := invPair_ok rfl
private theorem invL6_9 : invPair 39094770274311130237237495824933962 124457378431295466575276064006509489891373967034 := invPair_ok rfl
private theorem invL6_10 : invPair 128229880429866262585608454046545233 33922648182279123636878021044937790778539258180 := invPair_ok rfl
private theorem invL6_11 : invPair 172797706093787717258638024751784656 121935930429031220737155497421260781082370657145 := invPair_ok rfl
private theorem invL6_12 : invPair 39094592004364962741243003400886854 34260759391265986494448812521017274991337034959 := invPair_ok rfl
private theorem invL6_13 : invPair 128230066031474981785026851276991653 34302123977107503716030452428175450264037524888 := invPair_ok rfl
private theorem invL6_14 : invPair 172797498052392752545411405344642890 37767766831518044756173134587562371255887261 := invPair_ok rfl
private theorem invL6_15 : invPair 39094777509374022654275904075832038 184303100867570032629608463005551895877333071756 := invPair_ok rfl
private theorem invL6_16 : invPair 128229903893128686379977778422439571 868659045841966170423781907942619027598586672 := invPair_ok rfl
private theorem invL6_17 : invPair 172797706815046606526593113563061046 92317009327195353888084424384818890343732832602 := invPair_ok rfl
private theorem invL6_18 : invPair 39094584634067361863225589366526080 31001941059071611788754466309781023470691034398 := invPair_ok rfl
private theorem invL6_19 : invPair 128230035242998622750058161304049232 32188927549539207058960502835100596544149613860 := invPair_ok rfl
private theorem invL6_20 : invPair 172797520479303765724293929627719879 154698568216093293244675723172205234526882401416 := invPair_ok rfl
private theorem invL6_21 : invPair 39094754789916338270600011329617452 154250750215513876588266976401163543684869038688 := invPair_ok rfl
private theorem invL6_22 : invPair 128229857371857357400917885481946515 75540421529867769620100972109088668283764636 := invPair_ok rfl
private theorem invL6_23 : invPair 172797690586852627095184612266513219 184945153303038230888905695797662013636820990203 := invPair_ok rfl
private theorem invL6_24 : invPair 39094591936746941869166229137296078 125121012024551364869513031060567121319037667473 := invPair_ok rfl
private theorem invL6_25 : invPair 128230035152841261553092540283016242 63376110183188170483900506165571099881465998994 := invPair_ok rfl
private theorem invL6_26 : invPair 172797536684954373873739486706642088 124297315139854672991375355042533386393328088914 := invPair_ok rfl
private theorem invL6_27 : invPair 39094762070057934727949227254168948 3819940300592353808011090884747453261545604161 := invPair_ok rfl
private theorem invL6_28 : invPair 128229865238488841235818452348373523 3953026595230171929911304534259536760417424099 := invPair_ok rfl
private theorem invL6_29 : invPair 172797683644801338308880366989281563 93376305452920188825416874183890527104619257712 := invPair_ok rfl
private theorem invL6_30 : invPair 39094576925218344658910861489725331 62946277116608336942028226352686531288318287 := invPair_ok rfl
private theorem invL6_31 : invPair 128230066211789704144761504649478325 182695273334685847755467793393244399197956269048 := invPair_ok rfl
private theorem invL6_32 : invPair 172797520546921786596370703891310655 92836766049915164848994679787297108176717022756 := invPair_ok rfl
private theorem invL6_33 : invPair 39094762475766059926212896608439408 61980501196535432237506219656582960375599140639 := invPair_ok rfl
private theorem invL6_34 : invPair 128229888160793695187019040132514483 183116114260137845677432136622815510465713634200 := invPair_ok rfl
private theorem invL6_35 : invPair 172797667371528701755013641014936904 185466707746075417843639879078631895845249332404 := invPair_ok rfl
private theorem invL6_36 : invPair 39094615129530772323182565501370528 33027012378561305256580295847199416109776162496 := invPair_ok rfl
private theorem invL6_37 : invPair 128230027399374476931559783290789883 124448386093940729758900535884029091191658053646 := invPair_ok rfl
private theorem invL6_38 : invPair 172797498165089453998872695783957420 37767766831516901560833578946769507369273070 := invPair_ok rfl
private theorem invL6_39 : invPair 39094754294050851909567309623893310 154248951854664005076674068292033270444066600388 := invPair_ok rfl
private theorem invL6_40 : invPair 128229865170870820363741678084782747 3953026602717535504740321441581643366355425221 := invPair_ok rfl
private theorem invL6_41 : invPair 172797668228023632767122278353392102 1075902938596667376915712275559635971395238532166 := invPair_ok rfl
private theorem invL6_42 : invPair 39094623288707973332310437706720328 90928594745126030800764329342760394617822650227 := invPair_ok rfl
private theorem invL6_43 : invPair 128230058503401623563539555330905386 125160578366584001278962268669541274937367012034 := invPair_ok rfl
private theorem invL6_44 : invPair 172797528277849985522706812243408105 152231074184132485775562418971075158642448746787 := invPair_ok rfl
private theorem invL6_45 : invPair 39094777960160828433924089605827624 154250750426070509144017222810917794361434094024 := invPair_ok rfl
private theorem invL6_46 : invPair 128229857259160655947456595042631985 75537241985262777219271227649440630529114101 := invPair_ok rfl
private theorem invL6_47 : invPair 1549600279448850278782694431303 7021207616261091681364704753114669604895591135 := invPair_ok rfl
private theorem invL6_48 : invPair 1549600279448850278824218292906 3918855417694305767167307785041319610117216231 := invPair_ok rfl
private theorem invL6_49 : invPair 1549600279448850278865742154509 26737779878804671176482742785585288589433706291 := invPair_ok rfl
private theorem invL6_50 : invPair 1549600279448850278810377005705 23635427680237884883466653551847161659499215387 := invPair_ok rfl
private theorem invL6_51 : invPair 1549600279448850278851900867308 20533075481671098969427031965808662207033432711 := invPair_ok rfl
private theorem invL6_52 : invPair 1549600279448850278796535718504 13213322758096131624417605962807680260454077236 := invPair_ok rfl
private theorem invL6_53 : invPair 1549600279448850278838059580107 10110970559529345710377984376769181498075327867 := invPair_ok rfl
set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem invFixed6 : ∀ q : Fin 54, invPair (certA 6 q) (certB 6 q) :=
  Fin.cases invL6_0 (Fin.cases invL6_1 (Fin.cases invL6_2 (Fin.cases invL6_3 (Fin.cases invL6_4 (Fin.cases invL6_5 (Fin.cases invL6_6 (Fin.cases invL6_7 (Fin.cases invL6_8 (Fin.cases invL6_9 (Fin.cases invL6_10 (Fin.cases invL6_11 (Fin.cases invL6_12 (Fin.cases invL6_13 (Fin.cases invL6_14 (Fin.cases invL6_15 (Fin.cases invL6_16 (Fin.cases invL6_17 (Fin.cases invL6_18 (Fin.cases invL6_19 (Fin.cases invL6_20 (Fin.cases invL6_21 (Fin.cases invL6_22 (Fin.cases invL6_23 (Fin.cases invL6_24 (Fin.cases invL6_25 (Fin.cases invL6_26 (Fin.cases invL6_27 (Fin.cases invL6_28 (Fin.cases invL6_29 (Fin.cases invL6_30 (Fin.cases invL6_31 (Fin.cases invL6_32 (Fin.cases invL6_33 (Fin.cases invL6_34 (Fin.cases invL6_35 (Fin.cases invL6_36 (Fin.cases invL6_37 (Fin.cases invL6_38 (Fin.cases invL6_39 (Fin.cases invL6_40 (Fin.cases invL6_41 (Fin.cases invL6_42 (Fin.cases invL6_43 (Fin.cases invL6_44 (Fin.cases invL6_45 (Fin.cases invL6_46 (Fin.cases invL6_47 (Fin.cases invL6_48 (Fin.cases invL6_49 (Fin.cases invL6_50 (Fin.cases invL6_51 (Fin.cases invL6_52 (Fin.cases invL6_53 ((fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem idot7Check : ∀ (r : Fin 7) (q : Fin 54) (s j : Fin 6),
  idot7 (certA r q) (certB r q) s.val j.val 10 % 7 = (if s=j then 1 else 0) :=
  Fin.cases invFixed0 (Fin.cases invFixed1 (Fin.cases invFixed2 (Fin.cases invFixed3 (Fin.cases invFixed4 (Fin.cases invFixed5 (Fin.cases invFixed6 ((fun i => Fin.elim0 i))))))))
private theorem idot7_eq (a b s j n : ℕ) : idot7 a b s j n =
    ∑ i ∈ Finset.range n, (b/7^(10*s+i)%7)*(a/7^(6*i+j)%7) := by
  induction n with
  | zero => simp [idot7]
  | succ n ih => simp only [idot7,Finset.sum_range_succ,ih]

theorem invChecks : ∀ (r:Fin 7) (q:Fin 54) (s j:Fin 6),
  ∑ i : Fin 10, entB r q s i * entA r q i j = if s=j then 1 else 0 := by
  intro r q s j
  have h := congrArg ((↑) : ℕ → F) (idot7Check r q s j)
  rw [ZMod.natCast_mod, idot7_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range] at h
  simp only [Nat.cast_mul] at h
  change (∑ i : Fin 10,
      (((certB r q / 7^(10*s.val+i.val) % 7 : ℕ) : F) *
       ((certA r q / 7^(6*i.val+j.val) % 7 : ℕ) : F))) = _
  by_cases hz : s=j <;> simpa [hz] using h

end Cob408

namespace Cob408
open Polynomial Finset
private def kclass (K:ℕ) : Fin 54 :=
  if (K-1)%48=0 then ⟨47+K%7,by omega⟩ else ⟨(K-1)%48-1,by omega⟩
private theorem powReduce (z:E) (hz:z^49=z) (k:ℕ) : z^(k+1)=z^(k%48+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k<48
    · rw [Nat.mod_eq_of_lt hk]
    · calc
        z^(k+1) = z^(k-48)*z^49 := by rw [←pow_add]; congr 1; omega
        _ = z^((k-48)+1) := by rw [hz,pow_succ]
        _ = z^((k-48)%48+1) := ih _ (by omega)
        _ = z^(k%48+1) := by congr 1; omega
private theorem pointPeriod (t:E) : (1-t)^49=1-t := by
  rcases t with ⟨a,b⟩
  have hp := powChecks ⟨a.val,a.val_lt⟩ ⟨b.val,b.val_lt⟩
  simpa only [ZMod.natCast_zmod_val] using hp
private theorem jetReduce (K:ℕ) (hK:4≤ K) (n:JetNode) (hd: n.der=true → exc (kclass K)=true) :
  jR n K=smR n (kclass K) := by
  let z:E := 1-n.t
  have hp (j:ℕ) : z^(j+1)=z^(j%48+1) := powReduce z (pointPeriod _) j
  have pK : z^K=z^((K-1)%48+1) := by
    simpa only [show K-1+1=K by omega] using hp (K-1)
  have pKM : z^(K-1)=z^((K-2)%48+1) := by
    simpa only [show K-2+1=K-1 by omega] using hp (K-2)
  have hv : smPow (kclass K)=(K-1)%48+1 := by
    by_cases h : (K-1)%48=0 <;> simp [smPow,kclass,h] <;> split <;> omega
  by_cases d : n.der=true
  · have he:=hd d
    have h0 : (K-1)%48=0 := by
      by_contra hh
      simp [exc,kclass,hh] at he
      omega
    have hv' : (K-2)%48+1 = 48 := by omega
    have hkq : smChar (kclass K)=K%7 := by simp [smChar,kclass,h0]
    have castEq : ((K%7:ℕ):E)=(K:E) := by
      have hf : ((K%7:ℕ):F)=(K:F) := by simpa using (ZMod.natCast_zmod_val (K:F))
      change em ((K%7:ℕ):F) = em (K:F)
      exact congrArg em hf
    simp only [jR,smR,d,if_true,hkq,castEq]
    rw [show (1-n.t)^(K-1)=(1-n.t)^48 by simpa [z,hv'] using pKM]
  · simp only [jR,smR, d, Bool.false_eq_true, if_false, hv]
    rw [show (1-n.t)^K=(1-n.t)^((K-1)%48+1) from pK]
private theorem arithJ (n:JetNode) (r b:Fin 7) : jA n r b=nt0 n r b ∧ jB n r b=nt1 n r b := by
  have h0 := (gFast r n.s b (0:Fin 3)).trans (gtCheck r n.s b 0)
  have h1 := (gFast r n.s b (1:Fin 3)).trans (gtCheck r n.s b 1)
  have h2 := (gFast r n.s b (2:Fin 3)).trans (gtCheck r n.s b 2)
  change gCoef _ _ _ 0 = gTable _ _ _ 0 at h0
  change gCoef _ _ _ 1 = gTable _ _ _ 1 at h1
  change gCoef _ _ _ 2 = gTable _ _ _ 2 at h2
  simp [jA,jB,nt0,nt1,fd,fe,h0,h1,h2]
private theorem sumRows (l:List JetNode) (a:JetNode→F) (w:Fin 7→F) (hw:w 6=0) :
  lsum l (fun n=> a n*w n.s)=
    ∑ s : Fin 6, lsum l (fun n=> if n.s=s.castSucc then a n else 0)*w s.castSucc := by
  induction l with
  | nil => simp [lsum]
  | cons n ns ih =>
    change a n * w n.s + lsum ns _ = _
    rw [ih]
    simp only [lsum,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    congr 1
    calc
      a n*w n.s = ∑ s : Fin 7, (if n.s=s then a n else 0)*w s := by simp [ite_mul]
      _ = _ := by rw [Fin.sum_univ_castSucc]; simp [hw]
theorem finiteResidual {K : ℕ} (hK : 4 ≤ K) (r : Fin 7) (w : Fin 7 → F)
    (hw : w 6=0) (P : Fin 7 → FP)
    (h : ∀ s, C (w s)*(1-X)^K = ∑ b : Fin 7, fPoly r s b * (P b).comp (uPoly s)) :
    ∀ s, w s=0 := by
  let q := kclass K
  have rows (i:Fin 10) : ∑ s:Fin 6, entA r q i s * w s.castSucc=0 := by
    let D := ctxt r (exc q) i
    have key := List.all_eq_true.mp (admissChecks r (exc q) i)
    have ind (n:JetNode) (hn:n∈ D.2) : ue n.s n.t=em D.1 ∧ (n.der=true → exc q=true) := by
      have hb : ue n.s n.t=em D.1 ∧ (exc q=true ∨ n.der=false) := by
        simpa [D, Bool.or_eq_true] using key n hn
      exact ⟨hb.1, fun hd => hb.2.resolve_right (by simp [hd])⟩ 
    have rel := jetRel h D.1 D.2 (fun n hn=>(ind n hn).1)
    have eqR : lsum D.2 (fun n => jR n K * w n.s) = lsum D.2 (fun n=> smR n q*w n.s) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro n hn
      rw [jetReduce K hK n (ind n hn).2]
    rw [eqR,sumRows _ _ w hw] at rel
    change ∑ s:Fin 6, entA r (kclass K) i s * w s.castSucc=0
    simp only [D, rowChecks] at rel
    calc
      _ = _ := rel
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        simp_rw [(arithJ _ _ _).1,(arithJ _ _ _).2]
        rw [(localChecks r (exc q) i b).1,(localChecks r (exc q) i b).2]
        simp
  have sol (s:Fin 6) : w s.castSucc=0 := by
    calc
      w s.castSucc = ∑ j:Fin 6, (if s=j then (1:F) else 0)*w j.castSucc := by simp [ite_mul]
      _ = ∑ j:Fin 6, (∑ i:Fin 10, entB r q s i * entA r q i j)*w j.castSucc := by
        simp only [invChecks]
      _ = ∑ i:Fin 10, entB r q s i*(∑ j:Fin 6, entA r q i j*w j.castSucc) := by
        simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [rows]
  exact Fin.lastCases hw sol

end Cob408

namespace Cob408

theorem full_rank_solution :
    ∀ m : ℕ, 13 ≤ m → (OMA.S_mo_408254.A m).rank = m/2+1 := by
  apply full_rank_of_cartier coeff_hPoly_eq
  intro m hK c w hw6 hw
  exact finiteResidual hK (rem7 m) w hw6 (blockPoly m c) (cartierBridge m c w hw)

end Cob408

theorem OMA.solution : type_of% @OMA.S_mo_408254.main :=
  Cob408.full_rank_solution
