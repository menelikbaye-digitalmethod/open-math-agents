import OMAStatements.S_mo_74175

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace MO74175

open OMA.S_mo_74175

/-! ### Section 1: Elementary properties of `f n` -/

lemma f_symm : ∀ (n : ℕ) (x : ℝ), f n (1 - x) = f n x
  | 0, x => by simp only [f]; ring
  | n + 1, x => by simp only [f]; rw [sub_sub_cancel]; ring

lemma f_nonneg : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ f n x
  | 0, x, hx0, hx1 => by simp only [f]; nlinarith
  | n + 1, x, hx0, hx1 => by
    simp only [f]
    have h1 : 0 ≤ f n (x ^ 2) := f_nonneg n (sq_nonneg x) (by nlinarith)
    have h2 : 0 ≤ f n ((1 - x) ^ 2) := f_nonneg n (sq_nonneg (1 - x)) (by nlinarith)
    linarith

lemma f_le_self : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 → f n x ≤ x
  | 0, x, hx0, hx1 => by simp only [f]; nlinarith
  | n + 1, x, hx0, hx1 => by
    simp only [f]
    have h1 : f n (x ^ 2) ≤ x ^ 2 := f_le_self n (sq_nonneg x) (by nlinarith)
    have h2 : f n ((1 - x) ^ 2) ≤ 1 - (1 - x) ^ 2 := by
      rw [← f_symm]
      exact f_le_self n (by nlinarith) (by nlinarith)
    linarith

lemma f_le_one_sub (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : f n x ≤ 1 - x := by
  rw [← f_symm]
  exact f_le_self n (by linarith) (by linarith)

lemma f_lipschitz : ∀ (n : ℕ) {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    |f n x - f n y| ≤ |x - y|
  | 0, x, y, hx0, hx1, hy0, hy1 => by
    simp only [f]
    have heq : x * (1 - x) - y * (1 - y) = (x - y) * (1 - x - y) := by ring
    rw [heq, abs_mul]
    have h1 : |1 - x - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (x - y)]
  | n + 1, x, y, hx0, hx1, hy0, hy1 => by
    simp only [f]
    have h1 := f_lipschitz n (sq_nonneg x) (by nlinarith : x ^ 2 ≤ 1)
      (sq_nonneg y) (by nlinarith : y ^ 2 ≤ 1)
    have h2 := f_lipschitz n (sq_nonneg (1 - x)) (by nlinarith : (1 - x) ^ 2 ≤ 1)
      (sq_nonneg (1 - y)) (by nlinarith : (1 - y) ^ 2 ≤ 1)
    have ha : |x ^ 2 - y ^ 2| = |x - y| * (x + y) := by
      rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ x + y by linarith)]
    have hb : |(1 - x) ^ 2 - (1 - y) ^ 2| = |x - y| * (2 - x - y) := by
      rw [show (1 - x) ^ 2 - (1 - y) ^ 2 = -(x - y) * (2 - x - y) by ring, abs_mul, abs_neg,
        abs_of_nonneg (show 0 ≤ 2 - x - y by linarith)]
    have htri : |(f n (x ^ 2) + f n ((1 - x) ^ 2)) / 2 - (f n (y ^ 2) + f n ((1 - y) ^ 2)) / 2| ≤
        (|f n (x ^ 2) - f n (y ^ 2)| + |f n ((1 - x) ^ 2) - f n ((1 - y) ^ 2)|) / 2 := by
      rw [show (f n (x ^ 2) + f n ((1 - x) ^ 2)) / 2 - (f n (y ^ 2) + f n ((1 - y) ^ 2)) / 2 =
        ((f n (x ^ 2) - f n (y ^ 2)) + (f n ((1 - x) ^ 2) - f n ((1 - y) ^ 2))) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (f n (x ^ 2) - f n (y ^ 2)) (f n ((1 - x) ^ 2) - f n ((1 - y) ^ 2))]
    linarith

/-! ### Section 2: Chebyshev polynomials and algebraic identities -/

noncomputable def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

lemma chebT_cos : ∀ (n : ℕ) (θ : ℝ), chebT n (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebT]
  | 1, θ => by simp [chebT]
  | n + 2, θ => by
    rw [chebT, chebT_cos (n + 1) θ, chebT_cos n θ]
    have h1 : Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ + θ) := by push_cast; ring_nf
    have h2 : Real.cos ((n : ℝ) * θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ - θ) := by push_cast; ring_nf
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

lemma abs_chebT_le_one (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |chebT n x| ≤ 1 := by
  have hx' := abs_le.mp hx
  rw [← Real.cos_arccos hx'.1 hx'.2, chebT_cos]
  exact Real.abs_cos_le_one _

lemma chebT_neg : ∀ (n : ℕ) (x : ℝ), chebT n (-x) = (-1 : ℝ) ^ n * chebT n x
  | 0, x => by simp [chebT]
  | 1, x => by simp [chebT]
  | n + 2, x => by
    rw [chebT, chebT, chebT_neg (n + 1) x, chebT_neg n x]
    ring

lemma chebT_two_mul (n : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    chebT (2 * n) u = chebT n (2 * u ^ 2 - 1) := by
  have hu' := abs_le.mp hu
  set θ := Real.arccos u
  have hcos : Real.cos θ = u := Real.cos_arccos hu'.1 hu'.2
  have h2 : Real.cos (2 * θ) = 2 * u ^ 2 - 1 := by rw [Real.cos_two_mul, hcos]
  rw [← h2, ← hcos, chebT_cos, chebT_cos]
  congr 1; push_cast; ring

lemma chebT_mul_one : ∀ (k : ℕ) (u : ℝ),
    2 * u * chebT k u = chebT (k + 1) u + chebT (if k = 0 then 1 else k - 1) u
  | 0, u => by simp [chebT]; ring
  | k + 1, u => by simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [chebT]; ring

lemma chebT_mul_two : ∀ (k : ℕ) (u : ℝ),
    2 * (2 * u ^ 2 - 1) * chebT k u =
      chebT (k + 2) u + chebT (if k = 0 then 2 else if k = 1 then 1 else k - 2) u
  | 0, u => by simp [chebT]; ring
  | 1, u => by simp [chebT]; ring
  | k + 2, u => by
    have h1 := chebT_mul_one (k + 2) u
    have h2 := chebT_mul_one (k + 3) u
    have h3 := chebT_mul_one (k + 1) u
    simp only [if_neg (show k + 2 ≠ 0 by omega), if_neg (show k + 2 ≠ 1 by omega),
      if_neg (show k + 3 ≠ 0 by omega), if_neg (show k + 1 ≠ 0 by omega),
      show k + 2 - 1 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
      show k + 1 - 1 = k by omega, show k + 2 - 2 = k by omega,
      show k + 2 + 1 = k + 3 by omega, show k + 3 + 1 = k + 4 by omega,
      show k + 1 + 1 = k + 2 by omega] at h1 h2 h3 ⊢
    linear_combination 2 * u * h1 + h2 + h3

lemma abs_sin_nat_mul_le : ∀ (n : ℕ) (θ : ℝ), |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ|
  | 0, θ => by simp
  | n + 1, θ => by
    have heq : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
    rw [heq, Real.sin_add]
    have h1 := abs_sin_nat_mul_le n θ
    have htri := abs_add_le (Real.sin ((n : ℝ) * θ) * Real.cos θ)
      (Real.cos ((n : ℝ) * θ) * Real.sin θ)
    rw [abs_mul, abs_mul] at htri
    have hc1 := Real.abs_cos_le_one θ
    have hc2 := Real.abs_cos_le_one ((n : ℝ) * θ)
    have hmul1 : |Real.sin ((n : ℝ) * θ)| * |Real.cos θ| ≤ |Real.sin ((n : ℝ) * θ)| :=
      mul_le_of_le_one_right (abs_nonneg _) hc1
    have hmul2 : |Real.cos ((n : ℝ) * θ)| * |Real.sin θ| ≤ |Real.sin θ| :=
      mul_le_of_le_one_left (abs_nonneg _) hc2
    push_cast
    linarith

lemma chebT_lipschitz (n : ℕ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |chebT n a - chebT n b| ≤ (n : ℝ) ^ 2 * |a - b| := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  set α := Real.arccos a
  set β := Real.arccos b
  have hca : Real.cos α = a := Real.cos_arccos ha'.1 ha'.2
  have hcb : Real.cos β = b := Real.cos_arccos hb'.1 hb'.2
  rw [← hca, ← hcb, chebT_cos, chebT_cos, Real.cos_sub_cos, Real.cos_sub_cos]
  have h1 : (((n : ℝ) * α + (n : ℝ) * β) / 2) = (n : ℝ) * ((α + β) / 2) := by ring
  have h2 : (((n : ℝ) * α - (n : ℝ) * β) / 2) = (n : ℝ) * ((α - β) / 2) := by ring
  rw [h1, h2]
  simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs1 := abs_sin_nat_mul_le n ((α + β) / 2)
  have hs2 := abs_sin_nat_mul_le n ((α - β) / 2)
  have hprod : |Real.sin ((n : ℝ) * ((α + β) / 2))| * |Real.sin ((n : ℝ) * ((α - β) / 2))| ≤
      ((n : ℝ) * |Real.sin ((α + β) / 2)|) * ((n : ℝ) * |Real.sin ((α - β) / 2)|) :=
    mul_le_mul hs1 hs2 (abs_nonneg _) (by positivity)
  linarith

/-! ### Section 3: Computable Chebyshev operator (Part 1) and soundness -/

def scaleS : Nat := 1152921504606846976  -- 2^60
def biasB : Nat := 115292150460684697600000  -- 100000 * 2^60
def threshInt : Nat := 576460752

def addList : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

def sub16List : List Int → List Int → List Int
  | [], ys => ys.map (fun y => -16 * y)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - 16 * y) :: sub16List xs ys

def mul8q (v : List Int) : List Int :=
  let a0 := v.headD 0
  let a1 := (v.drop 1).headD 0
  let t0 := v.map (fun x => -2 * x)
  let t1 := 0 :: v.map (fun x => 4 * x)
  let t2 := addList [0, 4 * a0] ((v.drop 1).map (fun x => 4 * x))
  let t3 := 0 :: 0 :: v
  let t4 := addList [0, a1, a0] (v.drop 2)
  addList (addList t0 t1) (addList t2 (addList t3 t4))

def evenElems : List Int → List Int
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: evenElems rest

def buildWEven (maxM : Nat) : List (List Int) :=
  let rec go : Nat → List Int → List Int → List (List Int) → List (List Int)
    | 0, _, _, acc => acc.reverse
    | n + 1, wPrev2, wPrev1, acc =>
      let wOdd := sub16List (mul8q wPrev1) wPrev2
      let wEven := sub16List (mul8q wOdd) wPrev1
      go n wOdd wEven (evenElems wEven :: acc)
  match maxM with
  | 0 => [[1]]
  | m + 1 =>
    let w0 : List Int := [1]
    let w1 : List Int := [-1, 4, 1]
    let w2 := sub16List (mul8q w1) w0
    go m w1 w2 [evenElems w2, [1]]

def addScaledTdiv (cj : Int) (den : Int) : List Int → List Int → List Int × Nat
  | acc, [] => (acc, 0)
  | [], v :: vs =>
    let (rest, cnt) := addScaledTdiv cj den [] vs
    (Int.tdiv (cj * v) den :: rest, cnt + 1)
  | a :: as, v :: vs =>
    let (rest, cnt) := addScaledTdiv cj den as vs
    ((a + Int.tdiv (cj * v) den) :: rest, cnt + 1)

def applyT (wEven : List (List Int)) (cs : List Int) : List Int × Nat :=
  let rec go : List Int → List (List Int) → Int → List Int → Nat → List Int × Nat
    | [], _, _, acc, err => (acc, err)
    | _, [], _, acc, err => (acc, err)
    | cj :: cs', wj :: ws', den, acc, err =>
      let (acc', cnt) := addScaledTdiv cj den acc wj
      go cs' ws' (den * 16) acc' (err + cnt)
  go cs wEven 1 [] 0

def sumAbs : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + sumAbs xs

def stepT (wEven : List (List Int)) (mOut : Nat) (st : List Int × Nat) : List Int × Nat :=
  let (cs, eps) := st
  let (full, rErr) := applyT wEven cs
  let kept := full.take (mOut + 1)
  let tailErr := sumAbs (full.drop (mOut + 1))
  (kept, eps + tailErr + rErr)

def computeP11Aux (wEven : List (List Int)) : List Int × Nat :=
  ([3, 5, 9, 13, 19, 26, 36, 50, 69, 95, 118] : List Nat).foldl
    (fun st mOut => stepT wEven mOut st) ([144115188075855872, -144115188075855872], 0)

def computeP11 : List Int × Nat := computeP11Aux (buildWEven 95)

def c11Cert : List Int := [
  16596705225237956, -13537398058152538, -1681629615853132, -562873663994509,
  -264607410900401, -146898143681778, -94587253234635, -62291140646656,
  -46152288451138, -32347912302014, -27009040359220, -17864591451704,
  -14906517640758, -14037077522550, -10300182030381, -4768650754009,
  -8847357168750, -7423571039816, -5477331915873, -4353114365518,
  -4589565419134, -3752726923773, -4497853332276, -1768937344274,
  -2385983552824, -2157217437244, -1760567727987, -1216161335956,
  -2070111399412, -2257554537689, -1722736601927, -1615345155954,
  -1674718752246, -1333740369474, -1105363173585, -912521512111,
  -838146390500, -780418767083, -645878218864, -447223074077,
  -299900998487, -237853238558, -244481814419, -272522679197,
  -312060366805, -367346681779, -429900801692, -490578268779,
  -542278784132, -581205469990, -607642188728, -624290060262,
  -634329098729, -639881478215, -641324788589, -637735700097,
  -628032314518, -611834592420, -589623906301, -562445855261,
  -531537930666, -498088416266, -463145070992, -427607604812,
  -392245903245, -357705568654, -324500992908, -293007441504,
  -263469496005, -236014268984, -210678055101, -187429469003,
  -166196403089, -146883761171, -129386198067, -113591360531,
  -99389751934, -86672293723, -75332277003, -65261945664,
  -56358748760, -48521349399, -41650380516, -35651821312,
  -30435707452, -25916375485, -22014554822, -18658243784,
  -15779043206, -13316541898, -11216784355, -9430609035,
  -7914888457, -6631729066, -5547603252, -4633356532,
  -3864591561, -3218014804, -2676567755, -2222946555,
  -1843401379, -1527493730, -1263560067, -1043990719,
  -861531317, -710318316, -584378997, -480859526,
  -394551708, -323773764, -265074220, -216886293,
  -177010588, -144665695, -117610973, -95812307,
  -77609867, -63285042, -50861085
]

noncomputable def evalChebFrom (k : ℕ) : List Int → ℝ → ℝ
  | [], _ => 0
  | a :: as, u => (a : ℝ) * chebT k u + evalChebFrom (k + 1) as u

noncomputable def evalEvenFrom (j : ℕ) : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, u => (c : ℝ) * chebT (2 * j) u + evalEvenFrom (j + 1) cs u

lemma evalChebFrom_addList : ∀ (k : ℕ) (xs ys : List Int) (u : ℝ),
    evalChebFrom k (addList xs ys) u = evalChebFrom k xs u + evalChebFrom k ys u
  | _, [], ys, _ => by simp [addList, evalChebFrom]
  | _, x :: xs, [], _ => by simp [addList, evalChebFrom]
  | k, x :: xs, y :: ys, u => by
    simp only [addList, evalChebFrom, Int.cast_add]
    rw [evalChebFrom_addList (k + 1) xs ys u]; ring

lemma evalChebFrom_map_mul (m : Int) : ∀ (k : ℕ) (xs : List Int) (u : ℝ),
    evalChebFrom k (xs.map (fun x => m * x)) u = (m : ℝ) * evalChebFrom k xs u
  | _, [], _ => by simp [evalChebFrom]
  | k, x :: xs, u => by
    simp only [List.map_cons, evalChebFrom, Int.cast_mul]
    rw [evalChebFrom_map_mul m (k + 1) xs u]; ring

lemma evalChebFrom_sub16List : ∀ (k : ℕ) (xs ys : List Int) (u : ℝ),
    evalChebFrom k (sub16List xs ys) u = evalChebFrom k xs u - 16 * evalChebFrom k ys u
  | k, [], ys, u => by
    simp only [sub16List, evalChebFrom, zero_sub]
    rw [evalChebFrom_map_mul (-16) k ys u]; push_cast; ring
  | _, x :: xs, [], _ => by simp [sub16List, evalChebFrom]
  | k, x :: xs, y :: ys, u => by
    simp only [sub16List, evalChebFrom, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [evalChebFrom_sub16List (k + 1) xs ys u]; ring

lemma evalChebFrom_shift1 (k : ℕ) (xs : List Int) (u : ℝ) :
    2 * u * evalChebFrom (k + 1) xs u =
      evalChebFrom (k + 2) xs u + evalChebFrom k xs u := by
  induction xs generalizing k with
  | nil => simp [evalChebFrom]
  | cons x xs ih =>
    simp only [evalChebFrom]
    have hm := chebT_mul_one (k + 1) u
    simp only [if_neg (show k + 1 ≠ 0 by omega), show k + 1 - 1 = k by omega,
      show k + 1 + 1 = k + 2 by omega] at hm
    have hih := ih (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 2 + 1 by omega] at hih
    rw [show k + 1 + 1 = k + 2 by omega]
    linear_combination (x : ℝ) * hm + hih

lemma evalChebFrom_shift2 (k : ℕ) (xs : List Int) (u : ℝ) :
    2 * (2 * u ^ 2 - 1) * evalChebFrom (k + 2) xs u =
      evalChebFrom (k + 4) xs u + evalChebFrom k xs u := by
  induction xs generalizing k with
  | nil => simp [evalChebFrom]
  | cons x xs ih =>
    simp only [evalChebFrom]
    have hm := chebT_mul_two (k + 2) u
    simp only [if_neg (show k + 2 ≠ 0 by omega), if_neg (show k + 2 ≠ 1 by omega),
      show k + 2 - 2 = k by omega, show k + 2 + 2 = k + 4 by omega] at hm
    have hih := ih (k + 1)
    rw [show k + 1 + 2 = k + 2 + 1 by omega, show k + 1 + 4 = k + 4 + 1 by omega] at hih
    linear_combination (x : ℝ) * hm + hih

lemma evalCheb_mul8q (v : List Int) (u : ℝ) :
    evalChebFrom 0 (mul8q v) u = 4 * (u ^ 2 + 2 * u - 1) * evalChebFrom 0 v u := by
  unfold mul8q
  simp only [evalChebFrom_addList, evalChebFrom_map_mul]
  cases v with
  | nil => simp [evalChebFrom]
  | cons a0 rest =>
    cases rest with
    | nil =>
      simp [evalChebFrom, chebT]
      ring
    | cons a1 rest2 =>
      have hs1 := evalChebFrom_shift1 0 (a1 :: rest2) u
      have hs2 := evalChebFrom_shift2 0 rest2 u
      simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, evalChebFrom,
        evalChebFrom_map_mul, Int.cast_zero, zero_mul, zero_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_neg, chebT] at hs1 hs2 ⊢
      linarith

lemma evalCheb_evenElems : ∀ (k : ℕ) (v : List Int) (u : ℝ),
    (evalChebFrom (2 * k) v u + evalChebFrom (2 * k) v (-u)) / 2 =
      evalEvenFrom k (evenElems v) u
  | _, [], _ => by simp [evalChebFrom, evalEvenFrom, evenElems]
  | k, [x], u => by
    simp only [evalChebFrom, evalEvenFrom, evenElems, add_zero, chebT_neg]
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hpow]; ring
  | k, x :: y :: rest, u => by
    simp only [evalChebFrom, evalEvenFrom, evenElems]
    have ih := evalCheb_evenElems (k + 1) rest u
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    rw [chebT_neg (2 * k), chebT_neg (2 * k + 1)]
    have hpe : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hpo : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hpe]; ring
    rw [hpe, hpo]
    linarith

lemma buildWEven_go_spec : ∀ (n m : ℕ) (wPrev2 wPrev1 : List Int) (acc : List (List Int)),
    (∀ u, evalChebFrom 0 wPrev2 u = (4 : ℝ) ^ (2 * m - 1) * chebT (2 * m - 1) ((u ^ 2 + 2 * u - 1) / 2)) →
    (∀ u, evalChebFrom 0 wPrev1 u = (4 : ℝ) ^ (2 * m) * chebT (2 * m) ((u ^ 2 + 2 * u - 1) / 2)) →
    m ≥ 1 →
    acc.length = m + 1 →
    (∀ j (hj : j < acc.length) (u : ℝ),
      evalEvenFrom 0 (acc.reverse[j]'(by simpa using hj)) u =
        (4 : ℝ) ^ (2 * j) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
          chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2)) →
    let res := buildWEven.go n wPrev2 wPrev1 acc
    res.length = m + 1 + n ∧
    ∀ j (hj : j < res.length) (u : ℝ),
      evalEvenFrom 0 (res[j]'hj) u =
        (4 : ℝ) ^ (2 * j) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
          chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2)
  | 0, m, _, _, acc, _, _, _, hlen, hacc => by
    simp only [buildWEven.go, Nat.add_zero]
    exact ⟨by simpa using hlen, fun j hj u => hacc j (by simpa using hj) u⟩
  | n + 1, m, wPrev2, wPrev1, acc, h2, h1, hm, hlen, hacc => by
    simp only [buildWEven.go]
    set wOdd := sub16List (mul8q wPrev1) wPrev2
    set wEven := sub16List (mul8q wOdd) wPrev1
    have hOdd : ∀ u, evalChebFrom 0 wOdd u =
        (4 : ℝ) ^ (2 * m + 1) * chebT (2 * m + 1) ((u ^ 2 + 2 * u - 1) / 2) := by
      intro u
      simp only [wOdd, evalChebFrom_sub16List, evalCheb_mul8q, h1 u, h2 u]
      have hsub : 2 * m - 1 + 2 = 2 * m + 1 := by omega
      have hsub1 : 2 * m - 1 + 1 = 2 * m := by omega
      have hch : chebT (2 * m + 1) ((u ^ 2 + 2 * u - 1) / 2) =
          2 * ((u ^ 2 + 2 * u - 1) / 2) * chebT (2 * m) ((u ^ 2 + 2 * u - 1) / 2) -
          chebT (2 * m - 1) ((u ^ 2 + 2 * u - 1) / 2) := by
        rw [← hsub, chebT, hsub1]
      rw [hch]
      have hp1 : (4 : ℝ) ^ (2 * m) = 4 * (4 : ℝ) ^ (2 * m - 1) := by
        conv_lhs => rw [← hsub1, pow_succ]
        ring
      have hp2 : (4 : ℝ) ^ (2 * m + 1) = 16 * (4 : ℝ) ^ (2 * m - 1) := by
        conv_lhs => rw [← hsub, pow_succ, pow_succ]
        ring
      rw [hp2, hp1]; ring
    have hEv : ∀ u, evalChebFrom 0 wEven u =
        (4 : ℝ) ^ (2 * (m + 1)) * chebT (2 * (m + 1)) ((u ^ 2 + 2 * u - 1) / 2) := by
      intro u
      simp only [wEven, evalChebFrom_sub16List, evalCheb_mul8q, hOdd u, h1 u]
      have hch : chebT (2 * (m + 1)) ((u ^ 2 + 2 * u - 1) / 2) =
          2 * ((u ^ 2 + 2 * u - 1) / 2) * chebT (2 * m + 1) ((u ^ 2 + 2 * u - 1) / 2) -
          chebT (2 * m) ((u ^ 2 + 2 * u - 1) / 2) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, chebT]
      rw [hch, show 2 * (m + 1) = (2 * m) + 2 by omega, pow_add, pow_add]
      ring
    have hlen' : (evenElems wEven :: acc).length = (m + 1) + 1 := by simp [hlen]
    have hacc' : ∀ j (hj : j < (evenElems wEven :: acc).length) (u : ℝ),
        evalEvenFrom 0 ((evenElems wEven :: acc).reverse[j]'(by simpa using hj)) u =
          (4 : ℝ) ^ (2 * j) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
            chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2) := by
      intro j hj u
      simp only [List.reverse_cons]
      by_cases hjm : j < acc.reverse.length
      · rw [List.getElem_append_left hjm]
        exact hacc j (by simpa using hjm) u
      · have hj_eq : j = m + 1 := by
          simp only [List.length_cons, List.length_reverse] at hj hjm
          omega
        subst hj_eq
        have hidx : (acc.reverse ++ [evenElems wEven])[m + 1]'(by simp [hlen]) =
            evenElems wEven := by
          rw [List.getElem_append_right (by simp [hlen])]
          simp [hlen]
        rw [hidx, ← evalCheb_evenElems 0 wEven u, hEv u, hEv (-u)]
        have hneg : ((-u) ^ 2 + 2 * -u - 1) / 2 = (u ^ 2 - 2 * u - 1) / 2 := by ring
        rw [hneg]; ring
    have hrec := buildWEven_go_spec n (m + 1) wOdd wEven (evenElems wEven :: acc)
      (by simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using hOdd)
      hEv (by omega) hlen' hacc'
    refine ⟨?_, hrec.2⟩
    linarith [hrec.1]

lemma buildWEven_spec (maxM : ℕ) :
    (buildWEven maxM).length = maxM + 1 ∧
    ∀ j (hj : j < (buildWEven maxM).length) (u : ℝ),
      evalEvenFrom 0 ((buildWEven maxM)[j]'hj) u =
        (4 : ℝ) ^ (2 * j) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
          chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2) := by
  cases maxM with
  | zero =>
    refine ⟨rfl, fun j hj u => ?_⟩
    have hj0 : j = 0 := by simpa [buildWEven] using hj
    subst hj0
    simp [buildWEven, evalEvenFrom, chebT]
  | succ m =>
    simp only [buildWEven]
    set w0 : List Int := [1]
    set w1 : List Int := [-1, 4, 1]
    set w2 := sub16List (mul8q w1) w0
    have hw0 : ∀ u, evalChebFrom 0 w0 u = (4 : ℝ) ^ 0 * chebT 0 ((u ^ 2 + 2 * u - 1) / 2) := by
      intro u; simp [w0, evalChebFrom, chebT]
    have hw1 : ∀ u, evalChebFrom 0 w1 u = (4 : ℝ) ^ 1 * chebT 1 ((u ^ 2 + 2 * u - 1) / 2) := by
      intro u; simp [w1, evalChebFrom, chebT]; ring
    have hw2 : ∀ u, evalChebFrom 0 w2 u = (4 : ℝ) ^ 2 * chebT 2 ((u ^ 2 + 2 * u - 1) / 2) := by
      intro u; simp [w2, evalChebFrom_sub16List, evalCheb_mul8q, hw1 u, hw0 u, chebT]; ring
    have hacc : ∀ j (hj : j < ([evenElems w2, [1]] : List (List Int)).length) (u : ℝ),
        evalEvenFrom 0 (([evenElems w2, [1]] : List (List Int)).reverse[j]'(by simpa using hj)) u =
          (4 : ℝ) ^ (2 * j) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
            chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2) := by
      intro j hj u
      have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases hj2 with rfl | rfl
      · simp [evalEvenFrom, chebT]
      · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.getElem_cons_succ, List.getElem_cons_zero]
        rw [← evalCheb_evenElems 0 w2 u, hw2 u, hw2 (-u)]
        have hneg : ((-u) ^ 2 + 2 * -u - 1) / 2 = (u ^ 2 - 2 * u - 1) / 2 := by ring
        rw [hneg]; ring
    have hres := buildWEven_go_spec m 1 w1 w2 [evenElems w2, [1]] hw1 hw2 (le_refl 1) rfl hacc
    have hlen_go : (buildWEven.go m w1 w2 [evenElems w2, [1]]).length = 1 + 1 + m := hres.1
    refine ⟨by rw [hlen_go]; omega, hres.2⟩

lemma abs_int_tdiv_sub (a d : Int) (hd : 0 < d) :
    |(Int.tdiv a d : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  cases d with
  | negSucc _ => omega
  | ofNat m =>
    have hm : 0 < m := by
      cases m with
      | zero => exact absurd hd (by decide)
      | succ k => exact Nat.succ_pos k
    have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    cases a with
    | ofNat n =>
      change |((n / m : ℕ) : ℝ) - (n : ℝ) / (m : ℝ)| ≤ 1
      have h1 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
      have h2 : n < (n / m + 1) * m := by
        have := Nat.div_add_mod n m
        have := Nat.mod_lt n hm
        nlinarith
      have h1r : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      have h2r : (n : ℝ) < (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h2
      have hlo : (n : ℝ) / (m : ℝ) - 1 ≤ ((n / m : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hmr]; linarith
      have hhi : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmr]; exact h1r
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | negSucc n =>
      have ht : Int.tdiv (Int.negSucc n) (Int.ofNat m) = -(((n + 1) / m : ℕ) : Int) := rfl
      have ha : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by simp
      rw [ht, ha, Int.cast_neg, Int.cast_natCast]
      have h1 : ((n + 1) / m) * m ≤ n + 1 := Nat.div_mul_le_self (n + 1) m
      have h2 : n + 1 < ((n + 1) / m + 1) * m := by
        have := Nat.div_add_mod (n + 1) m
        have := Nat.mod_lt (n + 1) hm
        nlinarith
      have h1r : (((n + 1) / m : ℕ) : ℝ) * (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h2r : ((n + 1 : ℕ) : ℝ) < ((((n + 1) / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h2
      have hlo : ((n + 1 : ℕ) : ℝ) / (m : ℝ) - 1 ≤ (((n + 1) / m : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hmr]; linarith
      have hhi : (((n + 1) / m : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmr]; exact h1r
      have hcast : ((Int.ofNat m : Int) : ℝ) = (m : ℝ) := by simp
      rw [hcast, neg_div]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma addScaledTdiv_spec (cj den : Int) (hden : 0 < den) :
    ∀ (k : ℕ) (acc w : List Int) (u : ℝ) (_ : |u| ≤ 1),
      let (res, cnt) := addScaledTdiv cj den acc w
      |evalEvenFrom k res u - (evalEvenFrom k acc u + (cj : ℝ) * evalEvenFrom k w u / (den : ℝ))| ≤
        (cnt : ℝ)
  | k, acc, [], u, _ => by simp [addScaledTdiv, evalEvenFrom]
  | k, [], v :: vs, u, hu => by
    simp only [addScaledTdiv]
    have ih := addScaledTdiv_spec cj den hden (k + 1) [] vs u hu
    set p := addScaledTdiv cj den [] vs
    simp only [evalEvenFrom] at ih ⊢
    have h1 := abs_int_tdiv_sub (cj * v) den hden
    have hc := abs_chebT_le_one (2 * k) hu
    have hterm : |(Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
        (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ)| ≤ 1 := by
      have heq : (Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
          (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ) =
          ((Int.tdiv (cj * v) den : ℝ) - ((cj * v : Int) : ℝ) / (den : ℝ)) * chebT (2 * k) u := by
        push_cast; ring
      rw [heq, abs_mul]
      exact mul_le_one₀ h1 (abs_nonneg _) hc
    have heq2 : ((Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u + evalEvenFrom (k + 1) p.1 u) -
        (0 + (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u + evalEvenFrom (k + 1) vs u) / (den : ℝ)) =
        ((Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
          (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ)) +
        (evalEvenFrom (k + 1) p.1 u - (0 + (cj : ℝ) * evalEvenFrom (k + 1) vs u / (den : ℝ))) := by
      ring
    rw [heq2]; push_cast
    linarith [abs_add_le
      ((Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
        (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ))
      (evalEvenFrom (k + 1) p.1 u - (0 + (cj : ℝ) * evalEvenFrom (k + 1) vs u / (den : ℝ)))]
  | k, a :: as, v :: vs, u, hu => by
    simp only [addScaledTdiv]
    have ih := addScaledTdiv_spec cj den hden (k + 1) as vs u hu
    set p := addScaledTdiv cj den as vs
    simp only [evalEvenFrom] at ih ⊢
    have h1 := abs_int_tdiv_sub (cj * v) den hden
    have hc := abs_chebT_le_one (2 * k) hu
    have hterm : |(Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
        (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ)| ≤ 1 := by
      have heq : (Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
          (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ) =
          ((Int.tdiv (cj * v) den : ℝ) - ((cj * v : Int) : ℝ) / (den : ℝ)) * chebT (2 * k) u := by
        push_cast; ring
      rw [heq, abs_mul]
      exact mul_le_one₀ h1 (abs_nonneg _) hc
    have heq2 : (((a + Int.tdiv (cj * v) den : Int) : ℝ) * chebT (2 * k) u +
        evalEvenFrom (k + 1) p.1 u) -
        (((a : ℝ) * chebT (2 * k) u + evalEvenFrom (k + 1) as u) +
          (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u + evalEvenFrom (k + 1) vs u) / (den : ℝ)) =
        ((Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
          (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ)) +
        (evalEvenFrom (k + 1) p.1 u -
          (evalEvenFrom (k + 1) as u + (cj : ℝ) * evalEvenFrom (k + 1) vs u / (den : ℝ))) := by
      push_cast; ring
    rw [heq2]; push_cast
    linarith [abs_add_le
      ((Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
        (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ))
      (evalEvenFrom (k + 1) p.1 u -
        (evalEvenFrom (k + 1) as u + (cj : ℝ) * evalEvenFrom (k + 1) vs u / (den : ℝ)))]

lemma applyT_go_spec : ∀ (cs : List Int) (ws : List (List Int)) (j : ℕ) (acc : List Int)
    (err : ℕ) (u : ℝ) (_ : |u| ≤ 1),
    cs.length ≤ ws.length →
    (∀ i (hi : i < ws.length),
      evalEvenFrom 0 (ws[i]'hi) u =
        (4 : ℝ) ^ (2 * (j + i)) * ((chebT (2 * (j + i)) ((u ^ 2 + 2 * u - 1) / 2) +
          chebT (2 * (j + i)) ((u ^ 2 - 2 * u - 1) / 2)) / 2)) →
    let (res, err') := applyT.go cs ws ((16 : Int) ^ j) acc err
    |evalEvenFrom 0 res u -
      (evalEvenFrom 0 acc u +
        (evalEvenFrom j cs ((u ^ 2 + 2 * u - 1) / 2) +
         evalEvenFrom j cs ((u ^ 2 - 2 * u - 1) / 2)) / 2)| ≤
      ((err' - err : ℕ) : ℝ) ∧ err ≤ err'
  | [], _, _, acc, err, _, _, _, _ => by
    simp [applyT.go, evalEvenFrom]
  | _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen
  | cj :: cs', wj :: ws', j, acc, err, u, hu, hlen, hws => by
    simp only [applyT.go]
    have hden_pos : (0 : Int) < (16 : Int) ^ j := by positivity
    have hstep := addScaledTdiv_spec cj ((16 : Int) ^ j) hden_pos 0 acc wj u hu
    set p := addScaledTdiv cj ((16 : Int) ^ j) acc wj
    have hws' : ∀ i (hi : i < ws'.length),
        evalEvenFrom 0 (ws'[i]'hi) u =
          (4 : ℝ) ^ (2 * (j + 1 + i)) * ((chebT (2 * (j + 1 + i)) ((u ^ 2 + 2 * u - 1) / 2) +
            chebT (2 * (j + 1 + i)) ((u ^ 2 - 2 * u - 1) / 2)) / 2) := by
      intro i hi
      have h := hws (i + 1) (by simpa using Nat.succ_lt_succ hi)
      simpa [show j + (i + 1) = j + 1 + i by omega] using h
    have hpow_eq : (16 : Int) ^ j * 16 = (16 : Int) ^ (j + 1) := by rw [pow_succ]
    rw [hpow_eq]
    have ih := applyT_go_spec cs' ws' (j + 1) p.1 (err + p.2) u hu
      (by simp at hlen; omega) hws'
    set q := applyT.go cs' ws' ((16 : Int) ^ (j + 1)) p.1 (err + p.2)
    have hwj0 := hws 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hwj0
    have hden_eq : (((16 : Int) ^ j : Int) : ℝ) = (4 : ℝ) ^ (2 * j) := by
      push_cast; rw [pow_mul]; norm_num
    have hden_ne : (4 : ℝ) ^ (2 * j) ≠ 0 := by positivity
    have hterm : (cj : ℝ) * evalEvenFrom 0 wj u / (((16 : Int) ^ j : Int) : ℝ) =
        (cj : ℝ) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
          chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2) := by
      rw [hwj0, hden_eq]; field_simp [hden_ne]
    have hle2 : err + p.2 ≤ q.2 := ih.2
    refine ⟨?_, by omega⟩
    have hsub : ((q.2 - err : ℕ) : ℝ) = ((q.2 - (err + p.2) : ℕ) : ℝ) + (p.2 : ℝ) := by
      have : q.2 - err = q.2 - (err + p.2) + p.2 := by omega
      rw [this]; push_cast; ring
    rw [hsub]
    simp only [evalEvenFrom]
    have hsplit : evalEvenFrom 0 q.1 u -
        (evalEvenFrom 0 acc u +
          (((cj : ℝ) * chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
            evalEvenFrom (j + 1) cs' ((u ^ 2 + 2 * u - 1) / 2)) +
           ((cj : ℝ) * chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2) +
            evalEvenFrom (j + 1) cs' ((u ^ 2 - 2 * u - 1) / 2))) / 2) =
        (evalEvenFrom 0 q.1 u -
          (evalEvenFrom 0 p.1 u +
            (evalEvenFrom (j + 1) cs' ((u ^ 2 + 2 * u - 1) / 2) +
             evalEvenFrom (j + 1) cs' ((u ^ 2 - 2 * u - 1) / 2)) / 2)) +
        (evalEvenFrom 0 p.1 u -
          (evalEvenFrom 0 acc u + (cj : ℝ) * evalEvenFrom 0 wj u / (((16 : Int) ^ j : Int) : ℝ))) := by
      rw [hterm]; ring
    rw [hsplit]
    linarith [abs_add_le
      (evalEvenFrom 0 q.1 u -
        (evalEvenFrom 0 p.1 u +
          (evalEvenFrom (j + 1) cs' ((u ^ 2 + 2 * u - 1) / 2) +
           evalEvenFrom (j + 1) cs' ((u ^ 2 - 2 * u - 1) / 2)) / 2))
      (evalEvenFrom 0 p.1 u -
        (evalEvenFrom 0 acc u + (cj : ℝ) * evalEvenFrom 0 wj u / (((16 : Int) ^ j : Int) : ℝ))),
      ih.1, hstep]

lemma evalEvenFrom_take_drop : ∀ (k m : ℕ) (xs : List Int) (u : ℝ),
    evalEvenFrom k xs u =
      evalEvenFrom k (xs.take m) u + evalEvenFrom (k + m) (xs.drop m) u
  | k, 0, xs, u => by simp [evalEvenFrom]
  | k, m + 1, [], u => by simp [evalEvenFrom]
  | k, m + 1, x :: xs, u => by
    simp only [List.take_succ_cons, List.drop_succ_cons, evalEvenFrom]
    rw [evalEvenFrom_take_drop (k + 1) m xs u, show k + 1 + m = k + (m + 1) by omega]
    ring

lemma abs_evalEvenFrom_le_sumAbs : ∀ (k : ℕ) (xs : List Int) (u : ℝ),
    |u| ≤ 1 → |evalEvenFrom k xs u| ≤ (sumAbs xs : ℝ)
  | _, [], _, _ => by simp [evalEvenFrom, sumAbs]
  | k, x :: xs, u, hu => by
    simp only [evalEvenFrom, sumAbs, Nat.cast_add]
    have ih := abs_evalEvenFrom_le_sumAbs (k + 1) xs u hu
    have hc := abs_chebT_le_one (2 * k) hu
    have hx : |(x : ℝ) * chebT (2 * k) u| ≤ (x.natAbs : ℝ) := by
      rw [abs_mul, show |(x : ℝ)| = (x.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hc
    linarith [abs_add_le ((x : ℝ) * chebT (2 * k) u) (evalEvenFrom (k + 1) xs u)]

lemma stepT_spec (maxM k mOut : ℕ) (cs : List Int) (eps : ℕ)
    (hlen : cs.length ≤ maxM + 1)
    (happrox : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |f k x - evalEvenFrom 0 cs (2 * x - 1) / (scaleS : ℝ)| ≤ (eps : ℝ) / (scaleS : ℝ)) :
    (stepT (buildWEven maxM) mOut (cs, eps)).1.length ≤ mOut + 1 ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |f (k + 1) x - evalEvenFrom 0 (stepT (buildWEven maxM) mOut (cs, eps)).1 (2 * x - 1) / (scaleS : ℝ)| ≤
        ((stepT (buildWEven maxM) mOut (cs, eps)).2 : ℝ) / (scaleS : ℝ) := by
  simp only [stepT]
  set wEven := buildWEven maxM
  set p := applyT wEven cs
  refine ⟨List.length_take_le (mOut + 1) p.1, fun x hx0 hx1 => ?_⟩
  have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
  set u := 2 * x - 1
  have hu : |u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq1 : (u ^ 2 + 2 * u - 1) / 2 = 2 * x ^ 2 - 1 := by simp only [u]; ring
  have hq2 : (u ^ 2 - 2 * u - 1) / 2 = 2 * (1 - x) ^ 2 - 1 := by simp only [u]; ring
  have hw := buildWEven_spec maxM
  have happ := applyT_go_spec cs wEven 0 [] 0 u hu (by rw [hw.1]; exact hlen)
    (by intro i hi; simpa using hw.2 i hi u)
  simp only [Nat.sub_zero, evalEvenFrom, zero_add, hq1, hq2, pow_zero] at happ
  have htail := abs_evalEvenFrom_le_sumAbs (mOut + 1) (p.1.drop (mOut + 1)) u hu
  have hsplit := evalEvenFrom_take_drop 0 (mOut + 1) p.1 u
  simp only [zero_add] at hsplit
  have hf1 := happrox (x ^ 2) (sq_nonneg x) (by nlinarith)
  have hf2 := happrox ((1 - x) ^ 2) (sq_nonneg (1 - x)) (by nlinarith)
  have hT : |f (k + 1) x -
      ((evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (scaleS : ℝ)| ≤
      (eps : ℝ) / (scaleS : ℝ) := by
    simp only [f]
    have heq : (f k (x ^ 2) + f k ((1 - x) ^ 2)) / 2 -
        (evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2 / (scaleS : ℝ) =
        ((f k (x ^ 2) - evalEvenFrom 0 cs (2 * x ^ 2 - 1) / (scaleS : ℝ)) +
         (f k ((1 - x) ^ 2) - evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1) / (scaleS : ℝ))) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le
      (f k (x ^ 2) - evalEvenFrom 0 cs (2 * x ^ 2 - 1) / (scaleS : ℝ))
      (f k ((1 - x) ^ 2) - evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1) / (scaleS : ℝ))]
  have hdiv : |evalEvenFrom 0 p.1 u / (scaleS : ℝ) -
      ((evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (scaleS : ℝ)| ≤
      (p.2 : ℝ) / (scaleS : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right happ.1 (le_of_lt hS)
  have htrunc : |evalEvenFrom 0 (p.1.take (mOut + 1)) u / (scaleS : ℝ) -
      evalEvenFrom 0 p.1 u / (scaleS : ℝ)| ≤ (sumAbs (p.1.drop (mOut + 1)) : ℝ) / (scaleS : ℝ) := by
    rw [hsplit, show evalEvenFrom 0 (p.1.take (mOut + 1)) u / (scaleS : ℝ) -
      (evalEvenFrom 0 (p.1.take (mOut + 1)) u + evalEvenFrom (mOut + 1) (p.1.drop (mOut + 1)) u) / (scaleS : ℝ) =
      -(evalEvenFrom (mOut + 1) (p.1.drop (mOut + 1)) u / (scaleS : ℝ)) by ring,
      abs_neg, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right htail (le_of_lt hS)
  have htri : |f (k + 1) x - evalEvenFrom 0 (p.1.take (mOut + 1)) u / (scaleS : ℝ)| ≤
      |f (k + 1) x - ((evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (scaleS : ℝ)| +
      |evalEvenFrom 0 p.1 u / (scaleS : ℝ) - ((evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (scaleS : ℝ)| +
      |evalEvenFrom 0 (p.1.take (mOut + 1)) u / (scaleS : ℝ) - evalEvenFrom 0 p.1 u / (scaleS : ℝ)| := by
    have heq : f (k + 1) x - evalEvenFrom 0 (p.1.take (mOut + 1)) u / (scaleS : ℝ) =
      (f (k + 1) x - ((evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (scaleS : ℝ)) -
      (evalEvenFrom 0 p.1 u / (scaleS : ℝ) - ((evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (scaleS : ℝ)) -
      (evalEvenFrom 0 (p.1.take (mOut + 1)) u / (scaleS : ℝ) - evalEvenFrom 0 p.1 u / (scaleS : ℝ)) := by ring
    rw [heq]
    have := abs_sub
      ((f (k + 1) x - ((evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (scaleS : ℝ)) -
       (evalEvenFrom 0 p.1 u / (scaleS : ℝ) - ((evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (scaleS : ℝ)))
      (evalEvenFrom 0 (p.1.take (mOut + 1)) u / (scaleS : ℝ) - evalEvenFrom 0 p.1 u / (scaleS : ℝ))
    have := abs_sub
      (f (k + 1) x - ((evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (scaleS : ℝ))
      (evalEvenFrom 0 p.1 u / (scaleS : ℝ) - ((evalEvenFrom 0 cs (2 * x ^ 2 - 1) + evalEvenFrom 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (scaleS : ℝ))
    linarith
  have hsum : ((eps + sumAbs (p.1.drop (mOut + 1)) + p.2 : ℕ) : ℝ) / (scaleS : ℝ) =
      (eps : ℝ) / (scaleS : ℝ) + (sumAbs (p.1.drop (mOut + 1)) : ℝ) / (scaleS : ℝ) +
      (p.2 : ℝ) / (scaleS : ℝ) := by push_cast; ring
  linarith

lemma part1_cert : computeP11 = (c11Cert, 216933545) := by
  decide +kernel

lemma foldl_stepT_spec (maxM : ℕ) (wEven : List (List Int)) (hw : wEven = buildWEven maxM) :
    ∀ (sched : List ℕ) (k : ℕ) (cs : List Int) (eps : ℕ),
      cs.length ≤ maxM + 1 →
      (∀ m ∈ sched.dropLast, m ≤ maxM) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        |f k x - evalEvenFrom 0 cs (2 * x - 1) / (scaleS : ℝ)| ≤ (eps : ℝ) / (scaleS : ℝ)) →
      let res := sched.foldl (fun st mOut => stepT wEven mOut st) (cs, eps)
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        |f (k + sched.length) x - evalEvenFrom 0 res.1 (2 * x - 1) / (scaleS : ℝ)| ≤
          (res.2 : ℝ) / (scaleS : ℝ)
  | [], k, cs, eps, _, _, happrox => by simpa using happrox
  | m :: ms, k, cs, eps, hlen, hsched, happrox => by
    simp only [List.foldl_cons, List.length_cons]
    have hstep := stepT_spec maxM k m cs eps hlen happrox
    rw [← hw] at hstep
    set st' := stepT wEven m (cs, eps)
    cases ms with
    | nil =>
      exact hstep.2
    | cons m' ms' =>
      have hm : m ≤ maxM := hsched m (by simp)
      have hms : ∀ a ∈ (m' :: ms').dropLast, a ≤ maxM := by
        intro a ha
        exact hsched a (by simp [List.dropLast_cons_of_ne_nil, ha])
      have hst1 : st'.1.length ≤ m + 1 := hstep.1
      have ih := foldl_stepT_spec maxM wEven hw (m' :: ms') (k + 1) st'.1 st'.2
        (by omega) hms hstep.2
      intro x hx0 hx1
      have h := ih x hx0 hx1
      rw [show k + ((m' :: ms').length + 1) = k + 1 + (m' :: ms').length by omega]
      exact h

lemma f11_approx (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |f 11 x - evalEvenFrom 0 c11Cert (2 * x - 1) / (scaleS : ℝ)| ≤
      (216933545 : ℝ) / (scaleS : ℝ) := by
  have h0 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      |f 0 y - evalEvenFrom 0 [144115188075855872, -144115188075855872] (2 * y - 1) / (scaleS : ℝ)| ≤
        ((0 : ℕ) : ℝ) / (scaleS : ℝ) := by
    intro y _ _
    simp only [f, evalEvenFrom, chebT, scaleS]
    norm_num
    ring
  have hgen : ∀ (wEven : List (List Int)), wEven = buildWEven 95 →
      ∀ (res : List Int × Nat), computeP11Aux wEven = res →
      |f 11 x - evalEvenFrom 0 res.1 (2 * x - 1) / (scaleS : ℝ)| ≤
        (res.2 : ℝ) / (scaleS : ℝ) := by
    intro wEven hw res hres
    rw [← hres]
    exact foldl_stepT_spec 95 wEven hw
      [3, 5, 9, 13, 19, 26, 36, 50, 69, 95, 118] 0
      [144115188075855872, -144115188075855872] 0
      (by decide) (by decide) h0 x hx0 hx1
  exact hgen (buildWEven 95) rfl (c11Cert, 216933545) part1_cert

/-! ### Section 4: Pure-Nat Clenshaw evaluation and pruned tree bounds (Part 2) -/

def mkCNat : List Int → List Nat
  | [] => []
  | c0 :: rest => (rest.map (fun c => (c + 4 * (biasB : Int)).toNat)).reverse ++
      [(c0 + 3 * (biasB : Int)).toNat]

def c11Nat : List Nat := mkCNat c11Cert

def epsLeaf : Nat := 216933665

def clenshawNatGo (u twoU twoBuS : Nat) : List Nat → Nat → Nat → Bool → Nat × Bool
  | [], y1, _, ok => (y1, ok)
  | [c0], y1, y2, ok =>
    let lhs := c0 + (u * y1) / scaleS
    let rhs := y1 + (biasB * u) / scaleS + y2
    (lhs - rhs, ok && decide (rhs ≤ lhs))
  | c :: rest, y1, y2, ok =>
    let lhs := c + (twoU * y1) / scaleS
    let rhs := y1 + y1 + twoBuS + y2
    clenshawNatGo u twoU twoBuS rest (lhs - rhs) y1 (ok && decide (rhs ≤ lhs))

def clenshawNat (cNat : List Nat) (xi : Nat) : Nat × Bool :=
  let d := if 2 * xi ≥ scaleS then 2 * xi - scaleS else scaleS - 2 * xi
  let u := (2 * d * d) / scaleS
  let twoU := 2 * u
  let twoBuS := (2 * biasB * u) / scaleS
  clenshawNatGo u twoU twoBuS cNat biasB biasB true

def treeLo (cNat : List Nat) : Nat → Nat → Nat → Nat × Bool
  | 0, xi, xerr =>
    let m := if xi ≤ scaleS - xi then xi else scaleS - xi
    if m < threshInt then
      (biasB, true)
    else
      let (v, ok) := clenshawNat cNat xi
      let tote := xerr + epsLeaf
      (v - tote, ok && decide (tote ≤ v))
  | d' + 1, xi, xerr =>
    let m := if xi ≤ scaleS - xi then xi else scaleS - xi
    if m < threshInt then
      (biasB * (2 ^ (d' + 1)), true)
    else
      let x1 := (xi * xi) / scaleS
      let x2 := ((scaleS - xi) * (scaleS - xi)) / scaleS
      let en := 2 * xerr + 1
      let (lo1, ok1) := treeLo cNat d' x1 en
      let (lo2, ok2) := treeLo cNat d' x2 en
      (lo1 + lo2, ok1 && ok2)

def treeHi (cNat : List Nat) : Nat → Nat → Nat → Nat × Bool
  | 0, xi, xerr =>
    let m := if xi ≤ scaleS - xi then xi else scaleS - xi
    if m < threshInt then
      (biasB + m + xerr, true)
    else
      let (v, ok) := clenshawNat cNat xi
      let tote := xerr + epsLeaf
      (v + tote, ok)
  | d' + 1, xi, xerr =>
    let m := if xi ≤ scaleS - xi then xi else scaleS - xi
    if m < threshInt then
      ((biasB + m + xerr) * (2 ^ (d' + 1)), true)
    else
      let x1 := (xi * xi) / scaleS
      let x2 := ((scaleS - xi) * (scaleS - xi)) / scaleS
      let en := 2 * xerr + 1
      let (hi1, ok1) := treeHi cNat d' x1 en
      let (hi2, ok2) := treeHi cNat d' x2 en
      (hi1 + hi2, ok1 && ok2)

lemma nat_div_bounds (a : ℕ) :
    (a : ℝ) / (scaleS : ℝ) - 1 ≤ ((a / scaleS : ℕ) : ℝ) ∧
    ((a / scaleS : ℕ) : ℝ) ≤ (a : ℝ) / (scaleS : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
  have h1 : (a / scaleS) * scaleS ≤ a := Nat.div_mul_le_self a scaleS
  have h2 : a < (a / scaleS + 1) * scaleS := by
    have := Nat.div_add_mod a scaleS
    have hlt := Nat.mod_lt a (by decide : 0 < scaleS)
    nlinarith
  have h1r : ((a / scaleS : ℕ) : ℝ) * (scaleS : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have h2r : (a : ℝ) < (((a / scaleS : ℕ) : ℝ) + 1) * (scaleS : ℝ) := by exact_mod_cast h2
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hS]; linarith
  · rw [le_div_iff₀ hS]; exact h1r

noncomputable def evalChebRev : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, r => (c : ℝ) * chebT cs.length r + evalChebRev cs r

noncomputable def evalChebStd (k : ℕ) : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, r => (c : ℝ) * chebT k r + evalChebStd (k + 1) cs r

lemma evalEvenFrom_eq_evalChebStd : ∀ (j : ℕ) (cs : List Int) (u : ℝ),
    |u| ≤ 1 → evalEvenFrom j cs u = evalChebStd j cs (2 * u ^ 2 - 1)
  | _, [], _, _ => by simp [evalEvenFrom, evalChebStd]
  | j, c :: cs, u, hu => by
    simp only [evalEvenFrom, evalChebStd, chebT_two_mul j hu]
    rw [evalEvenFrom_eq_evalChebStd (j + 1) cs u hu]

lemma evalChebStd_append : ∀ (k : ℕ) (xs ys : List Int) (r : ℝ),
    evalChebStd k (xs ++ ys) r = evalChebStd k xs r + evalChebStd (k + xs.length) ys r
  | _, [], ys, _ => by simp [evalChebStd]
  | k, x :: xs, ys, r => by
    simp only [List.cons_append, evalChebStd, List.length_cons]
    rw [evalChebStd_append (k + 1) xs ys r, show k + 1 + xs.length = k + (xs.length + 1) by omega]
    ring

lemma evalChebRev_reverse (cs : List Int) (r : ℝ) :
    evalChebRev cs.reverse r = evalChebStd 0 cs r := by
  induction cs using List.reverseRecOn with
  | nil => simp [evalChebRev, evalChebStd]
  | append_singleton xs x ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, evalChebRev,
      List.length_reverse, ih, evalChebStd_append, evalChebStd, evalChebStd]
    simp only [zero_add, add_zero]
    ring

def IsShifted : List Nat → List Int → Prop
  | [], [] => True
  | [n0], [c0] => (n0 : ℝ) = (c0 : ℝ) + 3 * (biasB : ℝ)
  | n :: ns, c :: cs => ns ≠ [] ∧ (n : ℝ) = (c : ℝ) + 4 * (biasB : ℝ) ∧ IsShifted ns cs
  | _, _ => False

lemma isShifted_mkCNat_aux : ∀ (xs : List Int),
    (∀ c ∈ xs, -4 * (biasB : Int) ≤ c) →
    ∀ (c0 : Int), -3 * (biasB : Int) ≤ c0 →
    IsShifted ((xs.map (fun c => (c + 4 * (biasB : Int)).toNat)) ++ [(c0 + 3 * (biasB : Int)).toNat])
      (xs ++ [c0])
  | [], _, c0, hc0 => by
    simp only [List.map_nil, List.nil_append, IsShifted]
    have hnn : 0 ≤ c0 + 3 * (biasB : Int) := by omega
    have hcast : (((c0 + 3 * (biasB : Int)).toNat : Int) : ℝ) = ((c0 + 3 * (biasB : Int) : Int) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [← Int.cast_natCast, hcast]; push_cast; ring
  | c :: cs, hcs, c0, hc0 => by
    simp only [List.map_cons, List.cons_append]
    have hc : 0 ≤ c + 4 * (biasB : Int) := by
      have := hcs c List.mem_cons_self
      omega
    have hrest := isShifted_mkCNat_aux cs (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) c0 hc0
    cases cs with
    | nil =>
      simp only [List.map_nil, List.nil_append, IsShifted] at hrest ⊢
      refine ⟨List.cons_ne_nil _ _, ?_, hrest⟩
      have hcast : (((c + 4 * (biasB : Int)).toNat : Int) : ℝ) = ((c + 4 * (biasB : Int) : Int) : ℝ) := by
        rw [Int.toNat_of_nonneg hc]
      rw [← Int.cast_natCast, hcast]; push_cast; ring
    | cons c' cs' =>
      simp only [List.map_cons, List.cons_append, IsShifted] at hrest ⊢
      refine ⟨List.cons_ne_nil _ _, ?_, hrest⟩
      have hcast : (((c + 4 * (biasB : Int)).toNat : Int) : ℝ) = ((c + 4 * (biasB : Int) : Int) : ℝ) := by
        rw [Int.toNat_of_nonneg hc]
      rw [← Int.cast_natCast, hcast]; push_cast; ring

lemma isShifted_mkCNat (c0 : Int) (rest : List Int)
    (h0 : -3 * (biasB : Int) ≤ c0) (hr : ∀ c ∈ rest, -4 * (biasB : Int) ≤ c) :
    IsShifted (mkCNat (c0 :: rest)) (c0 :: rest).reverse := by
  simp only [mkCNat, List.reverse_cons, ← List.map_reverse]
  exact isShifted_mkCNat_aux rest.reverse
    (fun c hc => hr c (List.mem_reverse.mp hc)) c0 h0

lemma clenshawNatGo_spec (u : ℕ) (hu : u ≤ 2 * scaleS) :
    ∀ (ns : List Nat) (cs : List Int) (y1 y2 : ℕ) (okIn : Bool),
      IsShifted ns cs →
      ns ≠ [] →
      let r : ℝ := (u : ℝ) / (scaleS : ℝ) - 1
      let (res, okOut) := clenshawNatGo u (2 * u) ((2 * biasB * u) / scaleS) ns y1 y2 okIn
      okOut = true →
      okIn = true ∧
      |((res : ℝ) - (biasB : ℝ)) -
        (evalChebRev cs r + ((y1 : ℝ) - (biasB : ℝ)) * chebT ns.length r -
          ((y2 : ℝ) - (biasB : ℝ)) * chebT (ns.length - 1) r)| ≤ (ns.length : ℝ)
  | [], _, _, _, _, _, hne => absurd rfl hne
  | [n0], [], _, _, _, hsh, _ => by simp [IsShifted] at hsh
  | [n0], _ :: _ :: _, _, _, _, hsh, _ => by simp [IsShifted] at hsh
  | [n0], [c0], y1, y2, okIn, hsh, _ => by
    simp only [clenshawNatGo, Bool.and_eq_true, decide_eq_true_eq]
    intro ⟨hok, hle⟩
    refine ⟨hok, ?_⟩
    simp only [IsShifted] at hsh
    simp only [List.length_singleton, Nat.sub_self, evalChebRev, List.length_nil, chebT,
      mul_one, add_zero, Nat.cast_one]
    have hsub : (((n0 + u * y1 / scaleS - (y1 + biasB * u / scaleS + y2) : ℕ) : ℝ)) =
        (n0 : ℝ) + ((u * y1 / scaleS : ℕ) : ℝ) -
        ((y1 : ℝ) + ((biasB * u / scaleS : ℕ) : ℝ) + (y2 : ℝ)) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hsub, hsh]
    have hd1 := nat_div_bounds (u * y1)
    have hd2 := nat_div_bounds (biasB * u)
    push_cast at hd1 hd2
    have hdiff : ((c0 : ℝ) + 3 * (biasB : ℝ) + ((u * y1 / scaleS : ℕ) : ℝ) -
        ((y1 : ℝ) + ((biasB * u / scaleS : ℕ) : ℝ) + (y2 : ℝ)) - (biasB : ℝ)) -
        ((c0 : ℝ) + ((y1 : ℝ) - (biasB : ℝ)) * ((u : ℝ) / (scaleS : ℝ) - 1) -
          ((y2 : ℝ) - (biasB : ℝ))) =
        (((u * y1 / scaleS : ℕ) : ℝ) - (u : ℝ) * (y1 : ℝ) / (scaleS : ℝ)) -
        (((biasB * u / scaleS : ℕ) : ℝ) - (biasB : ℝ) * (u : ℝ) / (scaleS : ℝ)) := by ring
    rw [hdiff]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | n :: n' :: ns, [], _, _, _, hsh, _ => by simp [IsShifted] at hsh
  | n :: n' :: ns, [c], _, _, _, hsh, _ => by simp [IsShifted] at hsh
  | n :: n' :: ns, c :: c' :: cs, y1, y2, okIn, hsh, _ => by
    simp only [clenshawNatGo]
    set lhs := n + 2 * u * y1 / scaleS
    set rhs := y1 + y1 + 2 * biasB * u / scaleS + y2
    have ih := clenshawNatGo_spec u hu (n' :: ns) (c' :: cs) (lhs - rhs) y1
      (okIn && decide (rhs ≤ lhs)) hsh.2.2 (List.cons_ne_nil _ _)
    intro hokOut
    obtain ⟨hokMid, hbound⟩ := ih hokOut
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hokMid
    refine ⟨hokMid.1, ?_⟩
    set r : ℝ := (u : ℝ) / (scaleS : ℝ) - 1
    have hr : |r| ≤ 1 := by
      have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
      have hu' : (u : ℝ) ≤ 2 * (scaleS : ℝ) := by exact_mod_cast hu
      have h0 : 0 ≤ (u : ℝ) / (scaleS : ℝ) := by positivity
      have h2 : (u : ℝ) / (scaleS : ℝ) ≤ 2 := by rw [div_le_iff₀ hS]; exact hu'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsub : ((lhs - rhs : ℕ) : ℝ) = (lhs : ℝ) - (rhs : ℝ) := Nat.cast_sub hokMid.2
    have hd1 := nat_div_bounds (2 * u * y1)
    have hd2 := nat_div_bounds (2 * biasB * u)
    push_cast at hd1 hd2
    set δ : ℝ := (((lhs - rhs : ℕ) : ℝ) - (biasB : ℝ)) -
      ((c : ℝ) + 2 * r * ((y1 : ℝ) - (biasB : ℝ)) - ((y2 : ℝ) - (biasB : ℝ)))
    have hδ_eq : δ =
        (((2 * u * y1 / scaleS : ℕ) : ℝ) - 2 * (u : ℝ) * (y1 : ℝ) / (scaleS : ℝ)) -
        (((2 * biasB * u / scaleS : ℕ) : ℝ) - 2 * (biasB : ℝ) * (u : ℝ) / (scaleS : ℝ)) := by
      simp only [δ, r, hsub, lhs, rhs]
      push_cast
      rw [hsh.2.1]; ring
    have hδ : |δ| ≤ 1 := by rw [hδ_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlen_eq : (c' :: cs).length = (n' :: ns).length := by
      clear ih hbound hokOut hokMid
      have aux : ∀ a b, IsShifted a b → a.length = b.length := by
        intro a
        induction a with
        | nil => intro b h; cases b <;> simp_all [IsShifted]
        | cons x xs ihx =>
          intro b h
          cases xs with
          | nil =>
            cases b with
            | nil => simp [IsShifted] at h
            | cons y ys => cases ys with | nil => rfl | cons _ _ => simp [IsShifted] at h
          | cons x2 xs2 =>
            cases b with
            | nil => simp [IsShifted] at h
            | cons y ys =>
              cases ys with
              | nil => simp [IsShifted] at h
              | cons y2 ys2 => simp [ihx (y2 :: ys2) h.2.2]
      exact (aux (n' :: ns) (c' :: cs) hsh.2.2).symm
    set m := (n' :: ns).length
    have hm_pos : 1 ≤ m := by simp [m]
    have hcheb_rec : chebT (m + 1) r = 2 * r * chebT m r - chebT (m - 1) r := by
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk, show k + 1 + 1 = k + 2 by omega, Nat.add_sub_cancel, chebT]
    have hcheb_le := abs_chebT_le_one m hr
    have hsplit : evalChebRev (c' :: cs) r + (((lhs - rhs : ℕ) : ℝ) - (biasB : ℝ)) * chebT m r -
        ((y1 : ℝ) - (biasB : ℝ)) * chebT (m - 1) r =
        (evalChebRev (c :: c' :: cs) r + ((y1 : ℝ) - (biasB : ℝ)) * chebT (m + 1) r -
          ((y2 : ℝ) - (biasB : ℝ)) * chebT m r) + δ * chebT m r := by
      simp only [evalChebRev, hlen_eq, hcheb_rec]
      have : ((lhs - rhs : ℕ) : ℝ) - (biasB : ℝ) =
          (c : ℝ) + 2 * r * ((y1 : ℝ) - (biasB : ℝ)) - ((y2 : ℝ) - (biasB : ℝ)) + δ := by
        simp only [δ]; ring
      rw [this]; ring
    simp only [List.length_cons, Nat.add_sub_cancel] at hbound ⊢
    change |((clenshawNatGo u (2 * u) (2 * biasB * u / scaleS) (n' :: ns) (lhs - rhs) y1
      (okIn && decide (rhs ≤ lhs))).1 : ℝ) - (biasB : ℝ) -
      (evalChebRev (c :: c' :: cs) r + ((y1 : ℝ) - (biasB : ℝ)) * chebT (m + 1) r -
        ((y2 : ℝ) - (biasB : ℝ)) * chebT m r)| ≤ ((m + 1 : ℕ) : ℝ)
    have hrew : ((clenshawNatGo u (2 * u) (2 * biasB * u / scaleS) (n' :: ns) (lhs - rhs) y1
        (okIn && decide (rhs ≤ lhs))).1 : ℝ) - (biasB : ℝ) -
        (evalChebRev (c :: c' :: cs) r + ((y1 : ℝ) - (biasB : ℝ)) * chebT (m + 1) r -
          ((y2 : ℝ) - (biasB : ℝ)) * chebT m r) =
        (((clenshawNatGo u (2 * u) (2 * biasB * u / scaleS) (n' :: ns) (lhs - rhs) y1
          (okIn && decide (rhs ≤ lhs))).1 : ℝ) - (biasB : ℝ) -
          (evalChebRev (c' :: cs) r + (((lhs - rhs : ℕ) : ℝ) - (biasB : ℝ)) * chebT m r -
            ((y1 : ℝ) - (biasB : ℝ)) * chebT (m - 1) r)) + δ * chebT m r := by
      rw [hsplit]; ring
    rw [hrew]
    have hδc : |δ * chebT m r| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ hδ (abs_nonneg _) hcheb_le
    push_cast
    linarith [abs_add_le
      (((clenshawNatGo u (2 * u) (2 * biasB * u / scaleS) (n' :: ns) (lhs - rhs) y1
          (okIn && decide (rhs ≤ lhs))).1 : ℝ) - (biasB : ℝ) -
        (evalChebRev (c' :: cs) r + (((lhs - rhs : ℕ) : ℝ) - (biasB : ℝ)) * chebT m r -
          ((y1 : ℝ) - (biasB : ℝ)) * chebT (m - 1) r))
      (δ * chebT m r)]

def sumAbsSq (k : ℕ) : List Int → ℕ
  | [] => 0
  | c :: cs => c.natAbs * k * k + sumAbsSq (k + 1) cs

lemma evalChebStd_lipschitz : ∀ (k : ℕ) (cs : List Int) {a b : ℝ},
    |a| ≤ 1 → |b| ≤ 1 →
    |evalChebStd k cs a - evalChebStd k cs b| ≤ (sumAbsSq k cs : ℝ) * |a - b|
  | _, [], _, _, _, _ => by simp [evalChebStd, sumAbsSq]
  | k, c :: cs, a, b, ha, hb => by
    simp only [evalChebStd, sumAbsSq, Nat.cast_add, Nat.cast_mul]
    have ih := evalChebStd_lipschitz (k + 1) cs ha hb
    have hlip := chebT_lipschitz k ha hb
    have h1 : |(c : ℝ) * chebT k a - (c : ℝ) * chebT k b| ≤
        (c.natAbs : ℝ) * (k : ℝ) * (k : ℝ) * |a - b| := by
      rw [← mul_sub, abs_mul,
        show |(c : ℝ)| = (c.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      have : (c.natAbs : ℝ) * |chebT k a - chebT k b| ≤ (c.natAbs : ℝ) * ((k : ℝ) ^ 2 * |a - b|) :=
        mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg _)
      linarith
    have hrew : ((c : ℝ) * chebT k a + evalChebStd (k + 1) cs a) -
        ((c : ℝ) * chebT k b + evalChebStd (k + 1) cs b) =
        ((c : ℝ) * chebT k a - (c : ℝ) * chebT k b) +
        (evalChebStd (k + 1) cs a - evalChebStd (k + 1) cs b) := by ring
    rw [hrew]
    linarith [abs_add_le
      ((c : ℝ) * chebT k a - (c : ℝ) * chebT k b)
      (evalChebStd (k + 1) cs a - evalChebStd (k + 1) cs b)]

lemma c11Nat_isShifted : IsShifted c11Nat c11Cert.reverse := by
  unfold c11Nat
  have hcheck : c11Cert.all (fun c => decide (-3 * (biasB : Int) ≤ c)) = true := by decide +kernel
  cases hc : c11Cert with
  | nil => simp [c11Cert] at hc
  | cons c0 rest =>
    rw [hc] at hcheck
    simp only [List.all_cons, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact isShifted_mkCNat c0 rest hcheck.1 (fun c hmem => by have := hcheck.2 c hmem; omega)

lemma c11Cert_sumAbsSq : sumAbsSq 0 c11Cert ≤ scaleS := by decide +kernel

lemma clenshawNat_gen_spec (cNat : List Nat) (cInt : List Int)
    (hsh : IsShifted cNat cInt.reverse) (hne : cNat ≠ []) (hlen : cNat.length = 119)
    (hsq : sumAbsSq 0 cInt ≤ scaleS)
    (hf11 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |f 11 x - evalEvenFrom 0 cInt (2 * x - 1) / (scaleS : ℝ)| ≤
        (216933545 : ℝ) / (scaleS : ℝ))
    (xi : ℕ) (hxi : xi ≤ scaleS) :
    (clenshawNat cNat xi).2 = true →
    |f 11 ((xi : ℝ) / (scaleS : ℝ)) - (((clenshawNat cNat xi).1 : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)| ≤
      (epsLeaf : ℝ) / (scaleS : ℝ) := by
  simp only [clenshawNat]
  intro hok
  have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
  set d := if 2 * xi ≥ scaleS then 2 * xi - scaleS else scaleS - 2 * xi
  have hd_le : d ≤ scaleS := by
    simp only [d]; split_ifs <;> omega
  set u := 2 * d * d / scaleS
  have hu_le : u ≤ 2 * scaleS := by
    have : 2 * d * d ≤ (2 * scaleS) * scaleS := by nlinarith
    exact Nat.div_le_of_le_mul this
  have hgo := clenshawNatGo_spec u hu_le cNat cInt.reverse biasB biasB true
    hsh hne hok
  set v := (clenshawNatGo u (2 * u) (2 * biasB * u / scaleS) cNat biasB biasB true).1
  have hclen : |((v : ℝ) - (biasB : ℝ)) - evalChebStd 0 cInt ((u : ℝ) / (scaleS : ℝ) - 1)| ≤ 119 := by
    have h := hgo.2
    rw [hlen, sub_self, zero_mul, zero_mul, add_zero, sub_zero, evalChebRev_reverse] at h
    exact_mod_cast h
  set x : ℝ := (xi : ℝ) / (scaleS : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [div_le_one hS]; exact_mod_cast hxi
  have hf11x := hf11 x hx0 hx1
  have hu_true : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [evalEvenFrom_eq_evalChebStd 0 cInt (2 * x - 1) hu_true] at hf11x
  set rTrue : ℝ := 2 * (2 * x - 1) ^ 2 - 1
  set rApp : ℝ := (u : ℝ) / (scaleS : ℝ) - 1
  have hrTrue_abs : |rTrue| ≤ 1 := by
    have hsq1 : (2 * x - 1) ^ 2 ≤ 1 := by nlinarith
    have hsq0 : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrApp_abs : |rApp| ≤ 1 := by
    have hu' : (u : ℝ) ≤ 2 * (scaleS : ℝ) := by exact_mod_cast hu_le
    have h0 : 0 ≤ (u : ℝ) / (scaleS : ℝ) := by positivity
    have h2 : (u : ℝ) / (scaleS : ℝ) ≤ 2 := by rw [div_le_iff₀ hS]; exact hu'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd_eq : (d : ℝ) ^ 2 = (2 * (xi : ℝ) - (scaleS : ℝ)) ^ 2 := by
    simp only [d]
    split_ifs with h
    · rw [Nat.cast_sub h]; push_cast; ring
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hr_diff : |rTrue - rApp| ≤ 1 / (scaleS : ℝ) := by
    have hdiv := nat_div_bounds (2 * d * d)
    have h2dd : ((2 * d * d : ℕ) : ℝ) / (scaleS : ℝ) / (scaleS : ℝ) = 2 * (2 * x - 1) ^ 2 := by
      have : ((2 * d * d : ℕ) : ℝ) = 2 * (d : ℝ) ^ 2 := by push_cast; ring
      rw [this, hd_eq]; simp only [x]; field_simp [ne_of_gt hS]
    have h1 : (2 * (2 * x - 1) ^ 2) - 1 / (scaleS : ℝ) ≤ (u : ℝ) / (scaleS : ℝ) := by
      have := div_le_div_of_nonneg_right hdiv.1 (le_of_lt hS)
      rw [sub_div, h2dd] at this
      exact this
    have h2 : (u : ℝ) / (scaleS : ℝ) ≤ 2 * (2 * x - 1) ^ 2 := by
      have := div_le_div_of_nonneg_right hdiv.2 (le_of_lt hS)
      rw [h2dd] at this
      exact this
    simp only [rTrue, rApp]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlip := evalChebStd_lipschitz 0 cInt hrTrue_abs hrApp_abs
  have hsq_le : (sumAbsSq 0 cInt : ℝ) ≤ (scaleS : ℝ) := by exact_mod_cast hsq
  have hlip2 : |evalChebStd 0 cInt rTrue - evalChebStd 0 cInt rApp| ≤ 1 := by
    have h1 : (sumAbsSq 0 cInt : ℝ) * |rTrue - rApp| ≤ (scaleS : ℝ) * (1 / (scaleS : ℝ)) :=
      mul_le_mul hsq_le hr_diff (abs_nonneg _) (le_of_lt hS)
    rw [mul_one_div_cancel (ne_of_gt hS)] at h1
    exact le_trans hlip h1
  have hlip3 : |evalChebStd 0 cInt rTrue / (scaleS : ℝ) -
      evalChebStd 0 cInt rApp / (scaleS : ℝ)| ≤ 1 / (scaleS : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right hlip2 (le_of_lt hS)
  have hclen2 : |evalChebStd 0 cInt rApp / (scaleS : ℝ) - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)| ≤
      119 / (scaleS : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hS, abs_sub_comm]
    exact div_le_div_of_nonneg_right hclen (le_of_lt hS)
  have htri : |f 11 x - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)| ≤
      |f 11 x - evalChebStd 0 cInt rTrue / (scaleS : ℝ)| +
      |evalChebStd 0 cInt rTrue / (scaleS : ℝ) - evalChebStd 0 cInt rApp / (scaleS : ℝ)| +
      |evalChebStd 0 cInt rApp / (scaleS : ℝ) - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)| := by
    have heq : f 11 x - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ) =
      (f 11 x - evalChebStd 0 cInt rTrue / (scaleS : ℝ)) +
      ((evalChebStd 0 cInt rTrue / (scaleS : ℝ) - evalChebStd 0 cInt rApp / (scaleS : ℝ)) +
       (evalChebStd 0 cInt rApp / (scaleS : ℝ) - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ))) := by ring
    rw [heq]
    have := abs_add_le (f 11 x - evalChebStd 0 cInt rTrue / (scaleS : ℝ))
      ((evalChebStd 0 cInt rTrue / (scaleS : ℝ) - evalChebStd 0 cInt rApp / (scaleS : ℝ)) +
       (evalChebStd 0 cInt rApp / (scaleS : ℝ) - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)))
    have := abs_add_le
      (evalChebStd 0 cInt rTrue / (scaleS : ℝ) - evalChebStd 0 cInt rApp / (scaleS : ℝ))
      (evalChebStd 0 cInt rApp / (scaleS : ℝ) - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ))
    linarith
  have heps : (epsLeaf : ℝ) / (scaleS : ℝ) =
      (216933545 : ℝ) / (scaleS : ℝ) + 1 / (scaleS : ℝ) + 119 / (scaleS : ℝ) := by
    norm_num [epsLeaf]; ring
  linarith

lemma c11Nat_ne_nil : c11Nat ≠ [] := by decide +kernel
lemma c11Nat_length : c11Nat.length = 119 := by decide +kernel

lemma clenshawNat_c11_spec (xi : ℕ) (hxi : xi ≤ scaleS) :
    (clenshawNat c11Nat xi).2 = true →
    |f 11 ((xi : ℝ) / (scaleS : ℝ)) - (((clenshawNat c11Nat xi).1 : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)| ≤
      (epsLeaf : ℝ) / (scaleS : ℝ) :=
  clenshawNat_gen_spec c11Nat c11Cert c11Nat_isShifted c11Nat_ne_nil c11Nat_length
    c11Cert_sumAbsSq f11_approx xi hxi

lemma step_sq_err {x : ℝ} {xi xerr : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxi : xi ≤ scaleS)
    (herr : |x - (xi : ℝ) / (scaleS : ℝ)| ≤ (xerr : ℝ) / (scaleS : ℝ)) :
    (xi * xi) / scaleS ≤ scaleS ∧
    |x ^ 2 - (((xi * xi / scaleS : ℕ) : ℝ) / (scaleS : ℝ))| ≤
      ((2 * xerr + 1 : ℕ) : ℝ) / (scaleS : ℝ) := by
  have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
  refine ⟨Nat.div_le_of_le_mul (Nat.mul_le_mul hxi hxi), ?_⟩
  have h1 : |x ^ 2 - ((xi : ℝ) / (scaleS : ℝ)) ^ 2| ≤ 2 * |x - (xi : ℝ) / (scaleS : ℝ)| := by
    have hx_le : (xi : ℝ) / (scaleS : ℝ) ≤ 1 := by rw [div_le_one hS]; exact_mod_cast hxi
    have hx_ge : 0 ≤ (xi : ℝ) / (scaleS : ℝ) := by positivity
    rw [show x ^ 2 - ((xi : ℝ) / (scaleS : ℝ)) ^ 2 =
      (x - (xi : ℝ) / (scaleS : ℝ)) * (x + (xi : ℝ) / (scaleS : ℝ)) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ x + (xi : ℝ) / (scaleS : ℝ) by linarith)]
    nlinarith [abs_nonneg (x - (xi : ℝ) / (scaleS : ℝ))]
  have hdiv := nat_div_bounds (xi * xi)
  have h2 : |((xi : ℝ) / (scaleS : ℝ)) ^ 2 - ((xi * xi / scaleS : ℕ) : ℝ) / (scaleS : ℝ)| ≤
      1 / (scaleS : ℝ) := by
    have hsq : ((xi * xi : ℕ) : ℝ) / (scaleS : ℝ) / (scaleS : ℝ) = ((xi : ℝ) / (scaleS : ℝ)) ^ 2 := by
      push_cast; ring
    have ha := div_le_div_of_nonneg_right hdiv.1 (le_of_lt hS)
    have hb := div_le_div_of_nonneg_right hdiv.2 (le_of_lt hS)
    rw [sub_div, hsq] at ha; rw [hsq] at hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htri := abs_add_le
    (x ^ 2 - ((xi : ℝ) / (scaleS : ℝ)) ^ 2)
    (((xi : ℝ) / (scaleS : ℝ)) ^ 2 - ((xi * xi / scaleS : ℕ) : ℝ) / (scaleS : ℝ))
  have heq : x ^ 2 - ((xi * xi / scaleS : ℕ) : ℝ) / (scaleS : ℝ) =
    (x ^ 2 - ((xi : ℝ) / (scaleS : ℝ)) ^ 2) +
    (((xi : ℝ) / (scaleS : ℝ)) ^ 2 - ((xi * xi / scaleS : ℕ) : ℝ) / (scaleS : ℝ)) := by ring
  rw [heq]; push_cast
  linarith [show ((2 : ℝ) * (xerr : ℝ) + 1) / (scaleS : ℝ) =
    2 * ((xerr : ℝ) / (scaleS : ℝ)) + 1 / (scaleS : ℝ) by ring]

lemma treeLo_spec (k0 : ℕ) (cNat : List Nat)
    (hclen : ∀ xi : ℕ, xi ≤ scaleS → (clenshawNat cNat xi).2 = true →
      |f k0 ((xi : ℝ) / (scaleS : ℝ)) - (((clenshawNat cNat xi).1 : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)| ≤
        (epsLeaf : ℝ) / (scaleS : ℝ)) :
    ∀ (d : ℕ) (x : ℝ) (xi xerr : ℕ),
    0 ≤ x → x ≤ 1 → xi ≤ scaleS →
    |x - (xi : ℝ) / (scaleS : ℝ)| ≤ (xerr : ℝ) / (scaleS : ℝ) →
    (treeLo cNat d xi xerr).2 = true →
    ((treeLo cNat d xi xerr).1 : ℝ) ≤ (f (k0 + d) x * (scaleS : ℝ) + (biasB : ℝ)) * (2 : ℝ) ^ d := by
  intro d
  induction d with
  | zero =>
    intro x xi xerr hx0 hx1 hxi herr
    simp only [treeLo, Nat.add_zero, pow_zero, mul_one]
    have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
    by_cases hm : (if xi ≤ scaleS - xi then xi else scaleS - xi) < threshInt
    · simp only [hm, ↓reduceIte]
      intro _
      have hf := f_nonneg k0 hx0 hx1
      have hfS : 0 ≤ f k0 x * (scaleS : ℝ) := mul_nonneg hf (le_of_lt hS)
      linarith
    · simp only [hm, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨hok, hle⟩
      have hcl := hclen xi hxi hok
      set v := (clenshawNat cNat xi).1
      have hxi0 : 0 ≤ (xi : ℝ) / (scaleS : ℝ) := by positivity
      have hxi1 : (xi : ℝ) / (scaleS : ℝ) ≤ 1 := by rw [div_le_one hS]; exact_mod_cast hxi
      have hlip := f_lipschitz k0 hx0 hx1 hxi0 hxi1
      have hdiff : |f k0 x - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)| ≤
          ((xerr + epsLeaf : ℕ) : ℝ) / (scaleS : ℝ) := by
        have heq : f k0 x - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ) =
          (f k0 x - f k0 ((xi : ℝ) / (scaleS : ℝ))) +
          (f k0 ((xi : ℝ) / (scaleS : ℝ)) - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)) := by ring
        rw [heq]; push_cast
        linarith [abs_add_le (f k0 x - f k0 ((xi : ℝ) / (scaleS : ℝ)))
          (f k0 ((xi : ℝ) / (scaleS : ℝ)) - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)),
          show ((xerr : ℝ) + (epsLeaf : ℝ)) / (scaleS : ℝ) =
            (xerr : ℝ) / (scaleS : ℝ) + (epsLeaf : ℝ) / (scaleS : ℝ) by ring]
      have h1 := (abs_le.mp hdiff).1
      rw [Nat.cast_sub hle]
      have hmul : -((xerr + epsLeaf : ℕ) : ℝ) ≤
          f k0 x * (scaleS : ℝ) - ((v : ℝ) - (biasB : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hS)
        rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hS), sub_mul, div_mul_cancel₀ _ (ne_of_gt hS)] at this
        exact this
      push_cast at hmul ⊢; linarith
  | succ d' ih =>
    intro x xi xerr hx0 hx1 hxi herr
    simp only [treeLo]
    have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
    by_cases hm : (if xi ≤ scaleS - xi then xi else scaleS - xi) < threshInt
    · simp only [hm, ↓reduceIte]
      intro _
      push_cast
      have hf := f_nonneg (k0 + (d' + 1)) hx0 hx1
      have hfS : 0 ≤ f (k0 + (d' + 1)) x * (scaleS : ℝ) := mul_nonneg hf (le_of_lt hS)
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (d' + 1) := by positivity
      nlinarith
    · simp only [hm, ↓reduceIte, Bool.and_eq_true]
      intro ⟨hok1, hok2⟩
      have hs1 := step_sq_err hx0 hx1 hxi herr
      have h1sub : |(1 - x) - ((scaleS - xi : ℕ) : ℝ) / (scaleS : ℝ)| ≤ (xerr : ℝ) / (scaleS : ℝ) := by
        rw [Nat.cast_sub hxi, sub_div, div_self (ne_of_gt hS)]
        rw [show (1 - x) - (1 - (xi : ℝ) / (scaleS : ℝ)) = -(x - (xi : ℝ) / (scaleS : ℝ)) by ring,
          abs_neg]
        exact herr
      have hs2 := step_sq_err (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1)
        (Nat.sub_le scaleS xi) h1sub
      have ih1 := ih (x ^ 2) (xi * xi / scaleS) (2 * xerr + 1)
        (sq_nonneg x) (by nlinarith) hs1.1 hs1.2 hok1
      have ih2 := ih ((1 - x) ^ 2) ((scaleS - xi) * (scaleS - xi) / scaleS) (2 * xerr + 1)
        (sq_nonneg (1 - x)) (by nlinarith) hs2.1 hs2.2 hok2
      rw [Nat.cast_add, show k0 + (d' + 1) = (k0 + d') + 1 by omega, f, pow_succ]
      linarith

lemma treeHi_spec (k0 : ℕ) (cNat : List Nat)
    (hclen : ∀ xi : ℕ, xi ≤ scaleS → (clenshawNat cNat xi).2 = true →
      |f k0 ((xi : ℝ) / (scaleS : ℝ)) - (((clenshawNat cNat xi).1 : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)| ≤
        (epsLeaf : ℝ) / (scaleS : ℝ)) :
    ∀ (d : ℕ) (x : ℝ) (xi xerr : ℕ),
    0 ≤ x → x ≤ 1 → xi ≤ scaleS →
    |x - (xi : ℝ) / (scaleS : ℝ)| ≤ (xerr : ℝ) / (scaleS : ℝ) →
    (treeHi cNat d xi xerr).2 = true →
    (f (k0 + d) x * (scaleS : ℝ) + (biasB : ℝ)) * (2 : ℝ) ^ d ≤ ((treeHi cNat d xi xerr).1 : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro x xi xerr hx0 hx1 hxi herr
    simp only [treeHi, Nat.add_zero, pow_zero, mul_one]
    have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
    by_cases hm : (if xi ≤ scaleS - xi then xi else scaleS - xi) < threshInt
    · simp only [hm, ↓reduceIte]
      intro _
      set m := if xi ≤ scaleS - xi then xi else scaleS - xi
      have hfm : f k0 x ≤ ((m : ℝ) + (xerr : ℝ)) / (scaleS : ℝ) := by
        have hle := abs_le.mp herr
        by_cases hc : xi ≤ scaleS - xi
        · have hm_eq : m = xi := if_pos hc
          rw [hm_eq]
          have hf1 := f_le_self k0 hx0 hx1
          linarith [show ((xi : ℝ) + (xerr : ℝ)) / (scaleS : ℝ) =
            (xi : ℝ) / (scaleS : ℝ) + (xerr : ℝ) / (scaleS : ℝ) by ring]
        · have hm_eq : m = scaleS - xi := if_neg hc
          rw [hm_eq, Nat.cast_sub hxi]
          have hf2 := f_le_one_sub k0 hx0 hx1
          have : ((scaleS : ℝ) - (xi : ℝ) + (xerr : ℝ)) / (scaleS : ℝ) =
            1 - (xi : ℝ) / (scaleS : ℝ) + (xerr : ℝ) / (scaleS : ℝ) := by
            field_simp [ne_of_gt hS]
          linarith
      have hmul : f k0 x * (scaleS : ℝ) ≤ (m : ℝ) + (xerr : ℝ) := by
        have := mul_le_mul_of_nonneg_right hfm (le_of_lt hS)
        rwa [div_mul_cancel₀ _ (ne_of_gt hS)] at this
      push_cast; linarith
    · simp only [hm, ↓reduceIte]
      intro hok
      have hcl := hclen xi hxi hok
      set v := (clenshawNat cNat xi).1
      have hxi0 : 0 ≤ (xi : ℝ) / (scaleS : ℝ) := by positivity
      have hxi1 : (xi : ℝ) / (scaleS : ℝ) ≤ 1 := by rw [div_le_one hS]; exact_mod_cast hxi
      have hlip := f_lipschitz k0 hx0 hx1 hxi0 hxi1
      have hdiff : |f k0 x - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)| ≤
          ((xerr + epsLeaf : ℕ) : ℝ) / (scaleS : ℝ) := by
        have heq : f k0 x - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ) =
          (f k0 x - f k0 ((xi : ℝ) / (scaleS : ℝ))) +
          (f k0 ((xi : ℝ) / (scaleS : ℝ)) - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)) := by ring
        rw [heq]; push_cast
        linarith [abs_add_le (f k0 x - f k0 ((xi : ℝ) / (scaleS : ℝ)))
          (f k0 ((xi : ℝ) / (scaleS : ℝ)) - ((v : ℝ) - (biasB : ℝ)) / (scaleS : ℝ)),
          show ((xerr : ℝ) + (epsLeaf : ℝ)) / (scaleS : ℝ) =
            (xerr : ℝ) / (scaleS : ℝ) + (epsLeaf : ℝ) / (scaleS : ℝ) by ring]
      have h2 := (abs_le.mp hdiff).2
      have hmul : f k0 x * (scaleS : ℝ) - ((v : ℝ) - (biasB : ℝ)) ≤ ((xerr + epsLeaf : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right h2 (le_of_lt hS)
        rw [div_mul_cancel₀ _ (ne_of_gt hS), sub_mul, div_mul_cancel₀ _ (ne_of_gt hS)] at this
        exact this
      push_cast at hmul ⊢; linarith
  | succ d' ih =>
    intro x xi xerr hx0 hx1 hxi herr
    simp only [treeHi]
    have hS : (0 : ℝ) < (scaleS : ℝ) := by norm_num [scaleS]
    by_cases hm : (if xi ≤ scaleS - xi then xi else scaleS - xi) < threshInt
    · simp only [hm, ↓reduceIte]
      intro _
      set m := if xi ≤ scaleS - xi then xi else scaleS - xi
      have hfm : f (k0 + (d' + 1)) x ≤ ((m : ℝ) + (xerr : ℝ)) / (scaleS : ℝ) := by
        have hle := abs_le.mp herr
        by_cases hc : xi ≤ scaleS - xi
        · have hm_eq : m = xi := if_pos hc
          rw [hm_eq]
          have hf1 := f_le_self (k0 + (d' + 1)) hx0 hx1
          linarith [show ((xi : ℝ) + (xerr : ℝ)) / (scaleS : ℝ) =
            (xi : ℝ) / (scaleS : ℝ) + (xerr : ℝ) / (scaleS : ℝ) by ring]
        · have hm_eq : m = scaleS - xi := if_neg hc
          rw [hm_eq, Nat.cast_sub hxi]
          have hf2 := f_le_one_sub (k0 + (d' + 1)) hx0 hx1
          have : ((scaleS : ℝ) - (xi : ℝ) + (xerr : ℝ)) / (scaleS : ℝ) =
            1 - (xi : ℝ) / (scaleS : ℝ) + (xerr : ℝ) / (scaleS : ℝ) := by
            field_simp [ne_of_gt hS]
          linarith
      have hmul : f (k0 + (d' + 1)) x * (scaleS : ℝ) ≤ (m : ℝ) + (xerr : ℝ) := by
        have := mul_le_mul_of_nonneg_right hfm (le_of_lt hS)
        rwa [div_mul_cancel₀ _ (ne_of_gt hS)] at this
      push_cast
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (d' + 1) := by positivity
      nlinarith
    · simp only [hm, ↓reduceIte, Bool.and_eq_true]
      intro ⟨hok1, hok2⟩
      have hs1 := step_sq_err hx0 hx1 hxi herr
      have h1sub : |(1 - x) - ((scaleS - xi : ℕ) : ℝ) / (scaleS : ℝ)| ≤ (xerr : ℝ) / (scaleS : ℝ) := by
        rw [Nat.cast_sub hxi, sub_div, div_self (ne_of_gt hS)]
        rw [show (1 - x) - (1 - (xi : ℝ) / (scaleS : ℝ)) = -(x - (xi : ℝ) / (scaleS : ℝ)) by ring,
          abs_neg]
        exact herr
      have hs2 := step_sq_err (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1)
        (Nat.sub_le scaleS xi) h1sub
      have ih1 := ih (x ^ 2) (xi * xi / scaleS) (2 * xerr + 1)
        (sq_nonneg x) (by nlinarith) hs1.1 hs1.2 hok1
      have ih2 := ih ((1 - x) ^ 2) ((scaleS - xi) * (scaleS - xi) / scaleS) (2 * xerr + 1)
        (sq_nonneg (1 - x)) (by nlinarith) hs2.1 hs2.2 hok2
      rw [Nat.cast_add, show k0 + (d' + 1) = (k0 + d') + 1 by omega, f, pow_succ]
      linarith

/-! ### Section 5: Final kernel certificates and counterexample at n = 24 -/

lemma cert_lo_L : treeLo c11Nat 12 287105575756496896 0 = (472236658059367498620206514, true) := by
  decide +kernel

lemma cert_lo_R : treeLo c11Nat 12 289357375570182144 0 = (472236658093272114384835989, true) := by
  decide +kernel

lemma cert_hi_H : treeHi c11Nat 12 288230376151711744 0 = (472236658076317477949212938, true) := by
  decide +kernel

lemma treeLo_apply (d xi xerr lo : ℕ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxi : xi ≤ scaleS)
    (herr : |x - (xi : ℝ) / (scaleS : ℝ)| ≤ (xerr : ℝ) / (scaleS : ℝ))
    (hcert : treeLo c11Nat d xi xerr = (lo, true)) :
    (lo : ℝ) ≤ (f (11 + d) x * (scaleS : ℝ) + (biasB : ℝ)) * (2 : ℝ) ^ d := by
  have h := treeLo_spec 11 c11Nat clenshawNat_c11_spec d x xi xerr hx0 hx1 hxi herr
  rw [hcert] at h
  exact h rfl

lemma treeHi_apply (d xi xerr hi : ℕ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxi : xi ≤ scaleS)
    (herr : |x - (xi : ℝ) / (scaleS : ℝ)| ≤ (xerr : ℝ) / (scaleS : ℝ))
    (hcert : treeHi c11Nat d xi xerr = (hi, true)) :
    (f (11 + d) x * (scaleS : ℝ) + (biasB : ℝ)) * (2 : ℝ) ^ d ≤ (hi : ℝ) := by
  have h := treeHi_spec 11 c11Nat clenshawNat_c11_spec d x xi xerr hx0 hx1 hxi herr
  rw [hcert] at h
  exact h rfl

lemma f24_counterexample : f 24 (1 / 2 : ℝ) < f 24 (511 / 1024 : ℝ) := by
  have hL' := treeLo_apply 12 287105575756496896 0 472236658059367498620206514
    (261121 / 1048576 : ℝ) (by norm_num) (by norm_num) (by decide)
    (by norm_num [scaleS]) cert_lo_L
  have hR' := treeLo_apply 12 289357375570182144 0 472236658093272114384835989
    (263169 / 1048576 : ℝ) (by norm_num) (by norm_num) (by decide)
    (by norm_num [scaleS]) cert_lo_R
  have hH' := treeHi_apply 12 288230376151711744 0 472236658076317477949212938
    (1 / 4 : ℝ) (by norm_num) (by norm_num) (by decide)
    (by norm_num [scaleS]) cert_hi_H
  have hf24_x0 : f 24 (511 / 1024 : ℝ) =
      (f 23 (261121 / 1048576 : ℝ) + f 23 (263169 / 1048576 : ℝ)) / 2 := by
    rw [show f 24 (511 / 1024 : ℝ) =
      (f 23 ((511 / 1024 : ℝ) ^ 2) + f 23 ((1 - 511 / 1024 : ℝ) ^ 2)) / 2 from rfl]
    rw [show (511 / 1024 : ℝ) ^ 2 = 261121 / 1048576 by norm_num,
      show (1 - 511 / 1024 : ℝ) ^ 2 = 263169 / 1048576 by norm_num]
  have hf24_half : f 24 (1 / 2 : ℝ) = f 23 (1 / 4 : ℝ) := by
    rw [show f 24 (1 / 2 : ℝ) = (f 23 ((1 / 2 : ℝ) ^ 2) + f 23 ((1 - 1 / 2 : ℝ) ^ 2)) / 2 from rfl]
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, show (1 - 1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    ring
  rw [show (11 + 12 : ℕ) = 23 from rfl] at hL' hR' hH'
  generalize f 23 (261121 / 1048576 : ℝ) = yL at hL' hf24_x0
  generalize f 23 (263169 / 1048576 : ℝ) = yR at hR' hf24_x0
  generalize f 23 (1 / 4 : ℝ) = yH at hH' hf24_half
  rw [hf24_x0, hf24_half]
  norm_num [scaleS, biasB] at hL' hR' hH'
  linarith

end MO74175

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74175.main) := by
  intro hmain
  have h24 := (hmain 24).1
  have hle : OMA.S_mo_74175.f 24 (511 / 1024 : ℝ) ≤ OMA.S_mo_74175.f 24 (1 / 2 : ℝ) :=
    h24 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact not_le_of_gt MO74175.f24_counterexample hle
