import OMAStatements.S_oeis_a320498

namespace A320498Proof

open OMA.S_oeis_a320498

/-!
## Part 1: Lattice Equivalence, Residue Data, and Closed-Form Distance
-/

def bCoord (p : Point) : ℤ := p.2 / 4

def aCoord (p : Point) : ℤ := (p.1 - 2 * bCoord p) / 14

def rxNat (p : Point) : ℕ := ((p.1 - 2 * bCoord p) % 14).toNat

def ryNat (p : Point) : ℕ := (p.2 % 4).toNat

lemma rxNat_lt (p : Point) : rxNat p < 14 := by
  have h0 : 0 ≤ (p.1 - 2 * bCoord p) % 14 := Int.emod_nonneg _ (by decide)
  have h1 : (p.1 - 2 * bCoord p) % 14 < 14 := Int.emod_lt_of_pos _ (by decide)
  dsimp [rxNat]
  omega

lemma ryNat_lt (p : Point) : ryNat p < 4 := by
  have h0 : 0 ≤ p.2 % 4 := Int.emod_nonneg _ (by decide)
  have h1 : p.2 % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  dsimp [ryNat]
  omega

def resIdx (p : Point) : Fin 56 :=
  ⟨4 * rxNat p + ryNat p, by
    have h1 := rxNat_lt p
    have h2 := ryNat_lt p
    omega⟩

def rxOf (r : Fin 56) : ℤ := ↑(r.1 / 4)

def ryOf (r : Fin 56) : ℤ := ↑(r.1 % 4)

lemma rxOf_bounds (r : Fin 56) : 0 ≤ rxOf r ∧ rxOf r < 14 := by
  dsimp [rxOf]
  have := r.isLt
  omega

lemma ryOf_bounds (r : Fin 56) : 0 ≤ ryOf r ∧ ryOf r < 4 := by
  dsimp [ryOf]
  have := r.isLt
  omega

def fromLat (a b : ℤ) (r : Fin 56) : Point :=
  (rxOf r + 14 * a + 2 * b, ryOf r + 4 * b)

lemma fromLat_toLat (p : Point) : fromLat (aCoord p) (bCoord p) (resIdx p) = p := by
  have hx0 : 0 ≤ (p.1 - 2 * bCoord p) % 14 := Int.emod_nonneg _ (by decide)
  have hx1 : (p.1 - 2 * bCoord p) % 14 < 14 := Int.emod_lt_of_pos _ (by decide)
  have hy0 : 0 ≤ p.2 % 4 := Int.emod_nonneg _ (by decide)
  have hy1 : p.2 % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  have hdx := Int.mul_ediv_add_emod (p.1 - 2 * bCoord p) 14
  have hdy := Int.mul_ediv_add_emod p.2 4
  have h1 : rxOf (resIdx p) = (p.1 - 2 * bCoord p) % 14 := by
    dsimp [rxOf, resIdx, rxNat, ryNat]
    omega
  have h2 : ryOf (resIdx p) = p.2 % 4 := by
    dsimp [ryOf, resIdx, rxNat, ryNat]
    omega
  ext <;> dsimp [fromLat]
  · rw [h1]
    dsimp [aCoord]
    omega
  · rw [h2]
    dsimp [bCoord]
    omega

lemma bCoord_fromLat (a b : ℤ) (r : Fin 56) : bCoord (fromLat a b r) = b := by
  dsimp [bCoord, fromLat]
  have hry := ryOf_bounds r
  rw [Int.add_mul_ediv_left _ _ (by decide)]
  have hr : ryOf r / 4 = 0 := Int.ediv_eq_zero_of_lt hry.1 hry.2
  omega

lemma aCoord_fromLat (a b : ℤ) (r : Fin 56) : aCoord (fromLat a b r) = a := by
  dsimp [aCoord]
  rw [bCoord_fromLat]
  dsimp [fromLat]
  have hrx := rxOf_bounds r
  rw [show rxOf r + 14 * a + 2 * b - 2 * b = rxOf r + 14 * a by ring,
    Int.add_mul_ediv_left _ _ (by decide)]
  have hr : rxOf r / 14 = 0 := Int.ediv_eq_zero_of_lt hrx.1 hrx.2
  omega

lemma resIdx_fromLat (a b : ℤ) (r : Fin 56) : resIdx (fromLat a b r) = r := by
  apply Fin.ext
  have hb := bCoord_fromLat a b r
  have hr_lt := r.isLt
  have hrx := rxOf_bounds r
  have hry := ryOf_bounds r
  dsimp [resIdx, rxNat, ryNat]
  rw [hb]
  dsimp [fromLat]
  have hy : (ryOf r + 4 * b) % 4 = ryOf r := by
    rw [Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hry.1 hry.2
  have hx : (rxOf r + 14 * a + 2 * b - 2 * b) % 14 = rxOf r := by
    rw [show rxOf r + 14 * a + 2 * b - 2 * b = rxOf r + 14 * a by ring,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hrx.1 hrx.2
  rw [hx, hy]
  dsimp [rxOf, ryOf]
  omega

lemma cell_eq (p : Point) : cell p = (rxOf (resIdx p), ryOf (resIdx p)) := by
  have hp := fromLat_toLat p
  have hrx := rxOf_bounds (resIdx p)
  have hry := ryOf_bounds (resIdx p)
  conv_lhs => rw [← hp]
  dsimp [cell, fromLat]
  have hb : (ryOf (resIdx p) + 4 * bCoord p) / 4 = bCoord p := by
    rw [Int.add_mul_ediv_left _ _ (by decide)]
    have : ryOf (resIdx p) / 4 = 0 := Int.ediv_eq_zero_of_lt hry.1 hry.2
    omega
  have hy : (ryOf (resIdx p) + 4 * bCoord p) % 4 = ryOf (resIdx p) := by
    rw [Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hry.1 hry.2
  rw [hb, hy]
  rw [show rxOf (resIdx p) + 14 * aCoord p + 2 * bCoord p - 2 * bCoord p =
      rxOf (resIdx p) + 14 * aCoord p by ring,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt hrx.1 hrx.2]

def isHexRes (r : Fin 56) : Bool :=
  decide (r.1 / 4 % 2 = 1 ∧ r.1 % 4 % 2 = 1)

def validRes (r : Fin 56) : Bool := !isHexRes r

lemma isHex_iff (p : Point) : isHexagonCenter p ↔ isHexRes (resIdx p) = true := by
  have hp := fromLat_toLat p
  have hr_lt := (resIdx p).isLt
  conv_lhs => rw [← hp]
  dsimp [isHexagonCenter, isHexRes, fromLat]
  have hx : (rxOf (resIdx p) + 14 * aCoord p + 2 * bCoord p) % 2 = rxOf (resIdx p) % 2 := by
    rw [show rxOf (resIdx p) + 14 * aCoord p + 2 * bCoord p =
      rxOf (resIdx p) + 2 * (7 * aCoord p + bCoord p) by ring, Int.add_mul_emod_self_left]
  have hy : (ryOf (resIdx p) + 4 * bCoord p) % 2 = ryOf (resIdx p) % 2 := by
    rw [show ryOf (resIdx p) + 4 * bCoord p =
      ryOf (resIdx p) + 2 * (2 * bCoord p) by ring, Int.add_mul_emod_self_left]
  rw [hx, hy]
  dsimp [rxOf, ryOf]
  simp only [decide_eq_true_eq]
  omega

def dirVec (k : Fin 6) : Point :=
  match k.1 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

def oppDir (k : Fin 6) : Fin 6 :=
  ⟨(k.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩

lemma dirVec_opp (k : Fin 6) : dirVec (oppDir k) = -dirVec k := by
  fin_cases k <;> rfl

def stepLat (r : Fin 56) (k : Fin 6) : ℤ × ℤ × Fin 56 :=
  let q := fromLat 0 0 r + dirVec k
  (aCoord q, bCoord q, resIdx q)

lemma toLat_add_dir (p : Point) (k : Fin 6) :
    aCoord (p + dirVec k) = aCoord p + (stepLat (resIdx p) k).1 ∧
    bCoord (p + dirVec k) = bCoord p + (stepLat (resIdx p) k).2.1 ∧
    resIdx (p + dirVec k) = (stepLat (resIdx p) k).2.2 := by
  set a := aCoord p
  set b := bCoord p
  set r := resIdx p
  have hp : p = fromLat a b r := (fromLat_toLat p).symm
  set a' := (stepLat r k).1
  set b' := (stepLat r k).2.1
  set r' := (stepLat r k).2.2
  have h0 : fromLat 0 0 r + dirVec k = fromLat a' b' r' := (fromLat_toLat _).symm
  have hsum : p + dirVec k = fromLat (a + a') (b + b') r' := by
    rw [hp]
    ext <;> dsimp [fromLat]
    · have hx0 := congrArg Prod.fst h0
      dsimp [fromLat] at hx0
      linarith
    · have hy0 := congrArg Prod.snd h0
      dsimp [fromLat] at hy0
      linarith
  rw [hsum]
  exact ⟨aCoord_fromLat _ _ _, bCoord_fromLat _ _ _, resIdx_fromLat _ _ _⟩

def forbiddenRes (r : Fin 56) (k : Fin 6) : Bool :=
  decide (((rxOf r, ryOf r), dirVec k) ∈ ([((1, 0), (1, 0)), ((2, 0), (0, 1)), ((2, 1), (-1, 1)),
    ((1, 2), (-1, 0)), ((0, 2), (0, -1)), ((0, 1), (1, -1)),
    ((6, 0), (1, 0)), ((9, 2), (1, 0)), ((10, 2), (0, 1)),
    ((10, 3), (-1, 1)), ((9, 2), (-1, 1)), ((8, 3), (0, 1))] : List (Point × Point)))

lemma forbidden_iff (p : Point) (k : Fin 6) :
    forbidden p (dirVec k) ↔ forbiddenRes (resIdx p) k = true := by
  dsimp [forbidden, forbiddenRes]
  rw [cell_eq p]
  simp

def adjDir (r : Fin 56) (k : Fin 6) : Bool :=
  validRes r && validRes (stepLat r k).2.2 &&
    !forbiddenRes r k && !forbiddenRes (stepLat r k).2.2 (oppDir k)

lemma adj_iff (u v : Point) :
    packingGraph.Adj u v ↔ ∃ k : Fin 6, v = u + dirVec k ∧ adjDir (resIdx u) k = true := by
  dsimp [packingGraph]
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hrel | hrel⟩
    · rcases hrel with ⟨hd, hu, hv, hfu, hfv⟩
      have hk : ∃ k : Fin 6, v - u = dirVec k := by
        rcases List.mem_cons.mp hd with h0 | hrest
        · exact ⟨0, h0⟩
        rcases List.mem_cons.mp hrest with h1 | hrest
        · exact ⟨1, h1⟩
        rcases List.mem_cons.mp hrest with h2 | hrest
        · exact ⟨2, h2⟩
        rcases List.mem_cons.mp hrest with h3 | hrest
        · exact ⟨3, h3⟩
        rcases List.mem_cons.mp hrest with h4 | hrest
        · exact ⟨4, h4⟩
        · exact ⟨5, List.mem_singleton.mp hrest⟩
      rcases hk with ⟨k, hk⟩
      have hv_eq : v = u + dirVec k := eq_add_of_sub_eq' hk
      refine ⟨k, hv_eq, ?_⟩
      have hr := (toLat_add_dir u k).2.2
      rw [← hv_eq] at hr
      dsimp [adjDir, validRes]
      rw [← hr]
      have h1 : isHexRes (resIdx u) = false := Bool.eq_false_iff.mpr (mt (isHex_iff u).mpr hu)
      have h2 : isHexRes (resIdx v) = false := Bool.eq_false_iff.mpr (mt (isHex_iff v).mpr hv)
      have h3 : forbiddenRes (resIdx u) k = false :=
        Bool.eq_false_iff.mpr (mt (fun h => (forbidden_iff u k).mpr h) (by rw [← hk]; exact hfu))
      have h4 : forbiddenRes (resIdx v) (oppDir k) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        apply hfv
        have hh := (forbidden_iff v (oppDir k)).mpr h
        rw [dirVec_opp, ← hk] at hh
        exact hh
      simp [h1, h2, h3, h4]
    · rcases hrel with ⟨hd, hv, hu, hfv, hfu⟩
      have hk : ∃ k : Fin 6, u - v = dirVec k := by
        rcases List.mem_cons.mp hd with h0 | hrest
        · exact ⟨0, h0⟩
        rcases List.mem_cons.mp hrest with h1 | hrest
        · exact ⟨1, h1⟩
        rcases List.mem_cons.mp hrest with h2 | hrest
        · exact ⟨2, h2⟩
        rcases List.mem_cons.mp hrest with h3 | hrest
        · exact ⟨3, h3⟩
        rcases List.mem_cons.mp hrest with h4 | hrest
        · exact ⟨4, h4⟩
        · exact ⟨5, List.mem_singleton.mp hrest⟩
      rcases hk with ⟨k, hk⟩
      have hv_eq : v = u + dirVec (oppDir k) := by
        rw [dirVec_opp, ← hk]
        abel
      refine ⟨oppDir k, hv_eq, ?_⟩
      have hr := (toLat_add_dir u (oppDir k)).2.2
      rw [← hv_eq] at hr
      dsimp [adjDir, validRes]
      rw [← hr]
      have h1 : isHexRes (resIdx u) = false := Bool.eq_false_iff.mpr (mt (isHex_iff u).mpr hu)
      have h2 : isHexRes (resIdx v) = false := Bool.eq_false_iff.mpr (mt (isHex_iff v).mpr hv)
      have h3 : forbiddenRes (resIdx u) (oppDir k) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        apply hfu
        have hh := (forbidden_iff u (oppDir k)).mpr h
        rw [dirVec_opp, ← hk] at hh
        exact hh
      have h4 : forbiddenRes (resIdx v) (oppDir (oppDir k)) = false := by
        have hopp : oppDir (oppDir k) = k := by fin_cases k <;> rfl
        rw [hopp]
        exact Bool.eq_false_iff.mpr (mt (fun h => (forbidden_iff v k).mpr h) (by rw [← hk]; exact hfv))
      simp [h1, h2, h3, h4]
  · rintro ⟨k, rfl, hadj⟩
    have hne : u ≠ u + dirVec k := by
      intro heq
      have hzero : u + dirVec k - u = 0 := sub_eq_zero.mpr heq.symm
      rw [add_sub_cancel_left] at hzero
      fin_cases k <;> simp [dirVec, Prod.ext_iff] at hzero
    refine ⟨hne, Or.inl ?_⟩
    have hadj' := hadj
    dsimp [adjDir, validRes] at hadj'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hadj'
    rcases hadj' with ⟨⟨⟨hu_h, hv_h⟩, hfu⟩, hfv⟩
    have hr := (toLat_add_dir u k).2.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [add_sub_cancel_left]
      fin_cases k <;> decide
    · rw [isHex_iff]
      simp [hu_h]
    · rw [isHex_iff, hr]
      simp [hv_h]
    · simp only [add_sub_cancel_left]
      rw [forbidden_iff]
      simp [hfu]
    · simp only [add_sub_cancel_left]
      rw [← dirVec_opp, forbidden_iff, hr]
      simp [hfv]

/-!
## Part 2: Explicit Linear Forms, Offset Tables, and Closed-Form Distance D
-/

def linearForms (i : Fin 12) : ℤ × ℤ :=
  if i.1 == 0 then (16, 6)
  else if i.1 == 1 then (16, 4)
  else if i.1 == 2 then (13, 1)
  else if i.1 == 3 then (6, -2)
  else if i.1 == 4 then (-3, -5)
  else if i.1 == 5 then (-10, -6)
  else if i.1 == 6 then (-16, -6)
  else if i.1 == 7 then (-16, -4)
  else if i.1 == 8 then (-13, -1)
  else if i.1 == 9 then (-6, 2)
  else if i.1 == 10 then (3, 5)
  else (10, 6)

def listAt {α : Type} (d : α) : ℕ → List α → α
  | _, [] => d
  | 0, x :: _ => x
  | k + 1, _ :: xs => listAt d k xs

def cRowChunk0 (k : ℕ) : List ℤ :=
  match k with
  | 0 => [1, 1, 1, 0, 0, 0, -1, -1, -1, 0, 0, 1]
  | 1 => [2, 2, 0, -1, -1, -1, -1, 0, 0, 1, 1, 2]
  | 2 => [3, 2, 0, -1, -3, -3, -3, -2, 1, 3, 3, 4]
  | 3 => [4, 3, 0, -2, -4, -4, -4, -3, 0, 2, 4, 5]
  | 4 => [2, 2, 2, 1, 1, 1, -2, -2, -2, -1, 0, 2]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [5, 4, 1, -1, -3, -3, -5, -4, -1, 1, 4, 6]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def cRowChunk1 (k : ℕ) : List ℤ :=
  match k with
  | 0 => [4, 4, 4, 3, 0, -1, -4, -4, -3, -1, 0, 2]
  | 1 => [6, 6, 3, 1, -2, -3, -5, -4, -3, -1, 2, 4]
  | 2 => [6, 5, 2, 0, -3, -4, -6, -5, -2, 0, 3, 5]
  | 3 => [7, 5, 2, -1, -4, -5, -6, -5, -2, 1, 4, 6]
  | 4 => [5, 5, 4, 2, -1, -2, -5, -5, -4, -2, 1, 3]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [7, 6, 3, 0, -3, -4, -7, -6, -3, 0, 3, 6]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def cRowChunk2 (k : ℕ) : List ℤ :=
  match k with
  | 0 => [6, 6, 5, 2, -1, -3, -6, -6, -4, -2, 1, 4]
  | 1 => [7, 7, 4, 1, -2, -4, -7, -6, -4, -1, 2, 5]
  | 2 => [8, 7, 4, 1, -3, -5, -8, -7, -4, 0, 3, 6]
  | 3 => [9, 7, 4, 0, -4, -6, -9, -7, -4, 0, 4, 7]
  | 4 => [7, 7, 5, 2, -1, -4, -7, -7, -5, -2, 1, 5]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [9, 8, 5, 1, -3, -6, -9, -8, -5, -1, 4, 7]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def cRowChunk3 (k : ℕ) : List ℤ :=
  match k with
  | 0 => [8, 8, 6, 3, -2, -5, -8, -8, -5, -1, 2, 6]
  | 1 => [9, 9, 6, 2, -3, -6, -9, -9, -6, -2, 3, 7]
  | 2 => [10, 9, 6, 2, -4, -7, -10, -9, -6, -1, 4, 8]
  | 3 => [11, 10, 6, 1, -5, -8, -11, -9, -6, -1, 5, 9]
  | 4 => [10, 10, 7, 3, -2, -5, -10, -10, -7, -3, 3, 8]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [11, 10, 7, 2, -4, -7, -11, -10, -7, -2, 4, 9]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def cRowChunk4 (k : ℕ) : List ℤ :=
  match k with
  | 0 => [11, 11, 8, 4, -2, -6, -11, -11, -8, -4, 2, 7]
  | 1 => [12, 11, 8, 3, -3, -7, -11, -11, -8, -3, 3, 8]
  | 2 => [12, 11, 8, 2, -4, -8, -12, -11, -8, -2, 4, 9]
  | 3 => [13, 12, 7, 1, -5, -9, -12, -10, -7, -1, 5, 10]
  | 4 => [12, 12, 9, 4, -2, -6, -12, -12, -9, -4, 2, 8]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [13, 12, 9, 3, -3, -7, -13, -12, -9, -3, 4, 10]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def cRowChunk5 (k : ℕ) : List ℤ :=
  match k with
  | 0 => [13, 13, 10, 5, -2, -7, -13, -13, -10, -4, 2, 8]
  | 1 => [14, 13, 10, 4, -3, -8, -14, -13, -10, -4, 3, 9]
  | 2 => [15, 14, 11, 5, -4, -9, -15, -14, -10, -3, 4, 10]
  | 3 => [17, 16, 10, 3, -6, -11, -16, -14, -10, -3, 6, 12]
  | 4 => [14, 14, 11, 5, -2, -8, -14, -14, -11, -5, 3, 9]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [16, 15, 11, 4, -5, -10, -16, -15, -11, -4, 5, 11]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def cRowChunk6 (k : ℕ) : List ℤ :=
  match k with
  | 0 => [15, 15, 12, 6, -3, -9, -15, -15, -12, -5, 3, 10]
  | 1 => [16, 16, 12, 5, -4, -10, -16, -15, -12, -5, 4, 11]
  | 2 => [17, 16, 12, 4, -5, -11, -17, -16, -11, -4, 5, 12]
  | 3 => [18, 17, 11, 3, -6, -12, -18, -16, -11, -3, 6, 13]
  | 4 => [16, 16, 13, 6, -3, -9, -16, -16, -13, -6, 3, 11]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [18, 17, 12, 4, -5, -12, -18, -17, -12, -4, 5, 13]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def cRow (idx : ℕ) : List ℤ :=
  match idx / 8 with
  | 0 => cRowChunk0 (idx % 8)
  | 1 => cRowChunk1 (idx % 8)
  | 2 => cRowChunk2 (idx % 8)
  | 3 => cRowChunk3 (idx % 8)
  | 4 => cRowChunk4 (idx % 8)
  | 5 => cRowChunk5 (idx % 8)
  | 6 => cRowChunk6 (idx % 8)
  | _ => []

def cVal (r : Fin 56) (i : Fin 12) : ℤ :=
  listAt 0 i.1 (cRow r.1)

def formVal (a b : ℤ) (r : Fin 56) (i : Fin 12) : ℤ :=
  (linearForms i).1 * a + (linearForms i).2 * b + cVal r i

def fin12 (k : ℕ) : Fin 12 := ⟨k % 12, Nat.mod_lt _ (by decide)⟩

def baseUpTo (a b : ℤ) (r : Fin 56) : ℕ → ℤ
  | 0 => formVal a b r 0
  | k + 1 => max (baseUpTo a b r k) (formVal a b r (fin12 (k + 1)))

def baseInt (a b : ℤ) (r : Fin 56) : ℤ := baseUpTo a b r 11

lemma formVal_le_baseUpTo (a b : ℤ) (r : Fin 56) (k : ℕ) (hk : k < 12) :
    ∀ j : Fin 12, j.1 ≤ k → formVal a b r j ≤ baseUpTo a b r k := by
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    exact le_rfl
  | succ k ih =>
    intro j hj
    dsimp [baseUpTo]
    by_cases hjk : j.1 ≤ k
    · exact (ih (by omega) j hjk).trans (le_max_left _ _)
    · have hjeq : j = fin12 (k + 1) := by
        ext
        dsimp [fin12]
        rw [Nat.mod_eq_of_lt hk]
        omega
      rw [hjeq]
      exact le_max_right _ _

lemma formVal_le_baseInt (a b : ℤ) (r : Fin 56) (i : Fin 12) :
    formVal a b r i ≤ baseInt a b r :=
  formVal_le_baseUpTo a b r 11 (by decide) i (by have := i.isLt; omega)

lemma exists_formVal_eq_baseUpTo (a b : ℤ) (r : Fin 56) (k : ℕ) (hk : k < 12) :
    ∃ i : Fin 12, i.1 ≤ k ∧ formVal a b r i = baseUpTo a b r k := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi_le, hi_eq⟩ := ih (by omega)
    dsimp [baseUpTo]
    rcases le_total (baseUpTo a b r k) (formVal a b r (fin12 (k + 1))) with h | h
    · refine ⟨fin12 (k + 1), ?_, (max_eq_right h).symm⟩
      dsimp [fin12]
      rw [Nat.mod_eq_of_lt hk]
    · exact ⟨i, by omega, hi_eq.trans (max_eq_left h).symm⟩

lemma exists_formVal_eq_baseInt (a b : ℤ) (r : Fin 56) :
    ∃ i : Fin 12, formVal a b r i = baseInt a b r := by
  obtain ⟨i, _, hi⟩ := exists_formVal_eq_baseUpTo a b r 11 (by decide)
  exact ⟨i, hi⟩

def firstMaxAux (a b : ℤ) (r : Fin 56) (m : ℤ) : List (Fin 12) → Fin 12
  | [] => 11
  | [x] => x
  | x :: xs => if formVal a b r x = m then x else firstMaxAux a b r m xs

def firstMax (a b : ℤ) (r : Fin 56) : Fin 12 :=
  firstMaxAux a b r (baseInt a b r) (List.finRange 12)

lemma firstMaxAux_spec (a b : ℤ) (r : Fin 56) (m : ℤ) :
    ∀ l : List (Fin 12), l ≠ [] → l.Pairwise (· < ·) → (∃ x ∈ l, formVal a b r x = m) →
      formVal a b r (firstMaxAux a b r m l) = m ∧
      ∀ j ∈ l, j < firstMaxAux a b r m l → formVal a b r j ≠ m := by
  intro l hl hpair hmem
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      rcases hmem with ⟨y, hy, hy_eq⟩
      simp only [List.mem_singleton] at hy
      subst hy
      dsimp [firstMaxAux]
      refine ⟨hy_eq, fun z hz hlt => ?_⟩
      simp only [List.mem_singleton] at hz
      subst hz
      exact (lt_irrefl _ hlt).elim
    | cons y ys =>
      dsimp [firstMaxAux]
      by_cases hx : formVal a b r x = m
      · rw [if_pos hx]
        refine ⟨hx, fun z hz hlt => ?_⟩
        rw [List.pairwise_cons] at hpair
        rcases List.mem_cons.mp hz with rfl | hmem_tail
        · exact (lt_irrefl _ hlt).elim
        · exact absurd (lt_trans hlt (hpair.1 z hmem_tail)) (lt_irrefl _)
      · rw [if_neg hx]
        rw [List.pairwise_cons] at hpair
        have hmem_tail : ∃ z ∈ y :: ys, formVal a b r z = m := by
          rcases hmem with ⟨z, hz, hz_eq⟩
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact absurd hz_eq hx
          · exact ⟨z, hzt, hz_eq⟩
        have ih_res := ih (List.cons_ne_nil y ys) hpair.2 hmem_tail
        refine ⟨ih_res.1, fun z hz hlt => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact hx
        · exact ih_res.2 z hzt hlt

lemma firstMax_spec (a b : ℤ) (r : Fin 56) :
    formVal a b r (firstMax a b r) = baseInt a b r ∧
    ∀ j : Fin 12, j < firstMax a b r → formVal a b r j < baseInt a b r := by
  have hpair : (List.finRange 12).Pairwise (· < ·) := by decide
  have hmem : ∃ x ∈ List.finRange 12, formVal a b r x = baseInt a b r := by
    obtain ⟨i, hi⟩ := exists_formVal_eq_baseInt a b r
    exact ⟨i, List.mem_finRange i, hi⟩
  have hspec := firstMaxAux_spec a b r (baseInt a b r) (List.finRange 12) (by decide) hpair hmem
  refine ⟨hspec.1, fun j hj => ?_⟩
  exact lt_of_le_of_ne (formVal_le_baseInt a b r j) (hspec.2 j (List.mem_finRange j) hj)

def shadPosRes (r : Fin 56) : Bool :=
  r.1 == 0 || r.1 == 4 || r.1 == 1 || r.1 == 10 || r.1 == 14 || r.1 == 11

def shadZeroRes (r : Fin 56) : Bool :=
  r.1 == 10 || r.1 == 14 || r.1 == 11

def shadowVal (a b : ℤ) (r : Fin 56) : ℤ :=
  if a = 0 then
    if 1 ≤ b && shadPosRes r then 1
    else if b = 0 && shadZeroRes r then 1
    else 0
  else 0

lemma shadowVal_eq_zero_or_one (a b : ℤ) (r : Fin 56) :
    shadowVal a b r = 0 ∨ shadowVal a b r = 1 := by
  dsimp [shadowVal]
  split_ifs <;> simp

lemma shadowVal_eq_one_iff (a b : ℤ) (r : Fin 56) :
    shadowVal a b r = 1 ↔
      a = 0 ∧ ((1 ≤ b ∧ shadPosRes r = true) ∨ (b = 0 ∧ shadZeroRes r = true)) := by
  dsimp [shadowVal]
  split_ifs <;> simp_all

lemma shadZero_imp_shadPos : ∀ r : Fin 56, shadZeroRes r = true → shadPosRes r = true := by
  decide

lemma shadZero_false_of_shadPos_false : ∀ r : Fin 56, shadPosRes r = false → shadZeroRes r = false := by
  decide

def DInt (p : Point) : ℤ :=
  if p = (-1, 0) then 0
  else baseInt (aCoord p) (bCoord p) (resIdx p) + shadowVal (aCoord p) (bCoord p) (resIdx p)

def D (p : Point) : ℕ := (DInt p).toNat

/-!
## Part 3: Fast Finite Checker & Bounding Box Bounds
-/

def checkFin56 (f : Fin 56 → Bool) : Bool :=
  List.all (List.finRange 56) f

lemma checkFin56_spec {f : Fin 56 → Bool} (h : checkFin56 f = true) :
    ∀ r : Fin 56, f r = true := by
  intro r
  dsimp [checkFin56] at h
  rw [List.all_eq_true] at h
  exact h r (List.mem_finRange r)

def checkB (a : ℤ) (bLo : ℤ) : ℕ → (ℤ → ℤ → Fin 56 → Bool) → Bool
  | 0, _ => true
  | k + 1, f => checkFin56 (f a bLo) && checkB a (bLo + 1) k f

lemma checkB_spec {a b bLo : ℤ} {nb : ℕ} {f : ℤ → ℤ → Fin 56 → Bool}
    (h : checkB a bLo nb f = true) (hb1 : bLo ≤ b) (hb2 : b < bLo + ↑nb) (r : Fin 56) :
    f a b r = true := by
  induction nb generalizing bLo with
  | zero => omega
  | succ k ih =>
    dsimp [checkB] at h
    rw [Bool.and_eq_true] at h
    by_cases hbeq : b = bLo
    · subst hbeq
      exact checkFin56_spec h.1 r
    · exact ih h.2 (by omega) (by omega)

def checkBox (aLo : ℤ) : ℕ → ℤ → ℕ → (ℤ → ℤ → Fin 56 → Bool) → Bool
  | 0, _, _, _ => true
  | na + 1, bLo, nb, f => checkB aLo bLo nb f && checkBox (aLo + 1) na bLo nb f

lemma checkBox_spec {aLo bLo : ℤ} {na nb : ℕ} {f : ℤ → ℤ → Fin 56 → Bool}
    (h : checkBox aLo na bLo nb f = true) {a b : ℤ}
    (ha1 : aLo ≤ a) (ha2 : a < aLo + ↑na) (hb1 : bLo ≤ b) (hb2 : b < bLo + ↑nb) (r : Fin 56) :
    f a b r = true := by
  induction na generalizing aLo with
  | zero => omega
  | succ k ih =>
    dsimp [checkBox] at h
    rw [Bool.and_eq_true] at h
    by_cases haeq : a = aLo
    · subst haeq
      exact checkB_spec h.1 hb1 hb2 r
    · exact ih h.2 (by omega) (by omega)

lemma cVal_ge_neg18 (r : Fin 56) (i : Fin 12) : -18 ≤ cVal r i := by
  revert r i
  decide

lemma lat_bounds_of_baseInt {a b M : ℤ} {r : Fin 56} (h : baseInt a b r ≤ M) :
    -(3 * (M + 18)) ≤ 28 * a ∧ 28 * a ≤ 3 * (M + 18) ∧
    -(19 * (M + 18)) ≤ 62 * b ∧ 62 * b ≤ 19 * (M + 18) := by
  have h1 := (formVal_le_baseInt a b r 1).trans h
  have h7 := (formVal_le_baseInt a b r 7).trans h
  have h3 := (formVal_le_baseInt a b r 3).trans h
  have h9 := (formVal_le_baseInt a b r 9).trans h
  have h0 := (formVal_le_baseInt a b r 0).trans h
  have h6 := (formVal_le_baseInt a b r 6).trans h
  have h10 := (formVal_le_baseInt a b r 10).trans h
  have h4 := (formVal_le_baseInt a b r 4).trans h
  have hc1 := cVal_ge_neg18 r 1
  have hc7 := cVal_ge_neg18 r 7
  have hc3 := cVal_ge_neg18 r 3
  have hc9 := cVal_ge_neg18 r 9
  have hc0 := cVal_ge_neg18 r 0
  have hc6 := cVal_ge_neg18 r 6
  have hc10 := cVal_ge_neg18 r 10
  have hc4 := cVal_ge_neg18 r 4
  simp [formVal, linearForms] at h1 h7 h3 h9 h0 h6 h10 h4
  refine ⟨by omega, by omega, by omega, by omega⟩

lemma box20_ring :
    checkBox (-3) 7 (-11) 23 (fun a b r =>
      decide ((-2 ≤ a ∧ a ≤ 2 ∧ -5 ≤ b ∧ b ≤ 5) ∨ !validRes r ∨ 20 ≤ baseInt a b r)) = true := by
  decide

lemma box20_of_baseInt_lt {a b : ℤ} {r : Fin 56} (hv : validRes r = true) (h : baseInt a b r < 20) :
    -2 ≤ a ∧ a ≤ 2 ∧ -5 ≤ b ∧ b ≤ 5 := by
  have hb := lat_bounds_of_baseInt (show baseInt a b r ≤ 19 by omega)
  have ha3 : -3 ≤ a ∧ a ≤ 3 := by omega
  have hb11 : -11 ≤ b ∧ b ≤ 11 := by omega
  have hc := checkBox_spec box20_ring ha3.1 (by omega) hb11.1 (by omega) r
  simp only [decide_eq_true_eq, hv, Bool.not_true, Bool.false_eq_true, false_or] at hc
  omega

lemma baseInt_pos_box :
    checkBox (-2) 5 (-5) 11 (fun a b r =>
      decide (!validRes r ∨ fromLat a b r = (-1, 0) ∨ 1 ≤ baseInt a b r + shadowVal a b r)) = true := by
  decide

lemma DInt_pos {p : Point} (hhex : ¬ isHexagonCenter p) (hne : p ≠ (-1, 0)) :
    1 ≤ DInt p := by
  dsimp [DInt]
  rw [if_neg hne]
  set a := aCoord p
  set b := bCoord p
  set r := resIdx p
  have hv : validRes r = true := by
    dsimp [validRes]
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (mt (isHex_iff p).mpr hhex)
  by_cases h20 : baseInt a b r < 20
  · have hbox := box20_of_baseInt_lt hv h20
    have hc := checkBox_spec baseInt_pos_box hbox.1 (by omega) hbox.2.2.1 (by omega) r
    have hlat : fromLat a b r ≠ (-1, 0) := by rw [fromLat_toLat]; exact hne
    simp only [decide_eq_true_eq, hv, Bool.not_true, Bool.false_eq_true, hlat, false_or] at hc
    exact hc
  · have hsh : 0 ≤ shadowVal a b r := by
      dsimp [shadowVal]
      split_ifs <;> omega
    omega

/-!
## Part 4: 1-Lipschitz Property of D
-/

lemma edge_formVal_step :
    ∀ r : Fin 56, ∀ k : Fin 6, ∀ i : Fin 12,
      adjDir r k = true →
        formVal (stepLat r k).1 (stepLat r k).2.1 (stepLat r k).2.2 i - formVal 0 0 r i ≤ 1 := by
  decide

lemma baseInt_adj_le {u v : Point} (hadj : packingGraph.Adj u v) :
    baseInt (aCoord v) (bCoord v) (resIdx v) ≤ baseInt (aCoord u) (bCoord u) (resIdx u) + 1 := by
  obtain ⟨k, rfl, hdir⟩ := (adj_iff u v).mp hadj
  obtain ⟨ha, hb, hr⟩ := toLat_add_dir u k
  rw [ha, hb, hr]
  obtain ⟨i, hi⟩ := exists_formVal_eq_baseInt
    (aCoord u + (stepLat (resIdx u) k).1) (bCoord u + (stepLat (resIdx u) k).2.1) (stepLat (resIdx u) k).2.2
  rw [← hi]
  have hstep := edge_formVal_step (resIdx u) k i hdir
  have hle := formVal_le_baseInt (aCoord u) (bCoord u) (resIdx u) i
  have hlin : formVal (aCoord u + (stepLat (resIdx u) k).1) (bCoord u + (stepLat (resIdx u) k).2.1)
      (stepLat (resIdx u) k).2.2 i - formVal (aCoord u) (bCoord u) (resIdx u) i =
      formVal (stepLat (resIdx u) k).1 (stepLat (resIdx u) k).2.1 (stepLat (resIdx u) k).2.2 i -
      formVal 0 0 (resIdx u) i := by
    dsimp [formVal]
    ring
  omega

lemma D_origin_adj :
    ∀ k : Fin 6, adjDir (resIdx (-1, 0)) k = true → D ((-1, 0) + dirVec k) ≤ 1 := by
  decide

lemma baseInt_pos_b7_check :
    ∀ aq ∈ ([-1, 0, 1] : List ℤ), ∀ bq ∈ ([6, 7, 8] : List ℤ), ∀ r : Fin 56, ∀ i : Fin 12,
      validRes r = true → formVal aq bq r i ≤ max (formVal aq bq r 0) (formVal aq bq r 11) := by
  decide

lemma baseInt_pos_b_ge6 {aq : ℤ} (haq : aq = -1 ∨ aq = 0 ∨ aq = 1) {bq : ℤ} (hbq : 6 ≤ bq)
    {r : Fin 56} (hv : validRes r = true) :
    baseInt aq bq r = max (formVal aq bq r 0) (formVal aq bq r 11) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_formVal_eq_baseInt aq bq r
    rw [← hi]
    have hmem : aq ∈ ([-1, 0, 1] : List ℤ) := by rcases haq with rfl | rfl | rfl <;> simp
    have h6 := baseInt_pos_b7_check aq hmem 6 (by simp) r i hv
    have hfy : (linearForms i).2 ≤ 6 := by fin_cases i <;> decide
    have h6' : formVal aq 6 r i ≤ formVal aq 6 r 0 ∨ formVal aq 6 r i ≤ formVal aq 6 r 11 :=
      le_max_iff.mp h6
    have h0y : (linearForms 0).2 = 6 := by decide
    have h11y : (linearForms 11).2 = 6 := by decide
    dsimp [formVal] at h6' ⊢
    rw [h0y, h11y] at h6' ⊢
    rcases h6' with h | h
    · refine le_trans ?_ (le_max_left _ _); nlinarith
    · refine le_trans ?_ (le_max_right _ _); nlinarith
  · have h0 := formVal_le_baseInt aq bq r 0
    have h11 := formVal_le_baseInt aq bq r 11
    omega

lemma shadow_lip_ge7_check :
    ∀ r : Fin 56, ∀ k : Fin 6,
      adjDir r k = true →
      shadPosRes (stepLat r k).2.2 = true →
      (stepLat r k).1 = -1 ∨ (stepLat r k).1 = 0 ∨ (stepLat r k).1 = 1 →
      6 * (stepLat r k).2.1 + max (cVal (stepLat r k).2.2 0) (cVal (stepLat r k).2.2 11) + 1 ≤
        max (formVal (-(stepLat r k).1) 0 r 0) (formVal (-(stepLat r k).1) 0 r 11) +
        (if (stepLat r k).1 = 0 ∧ shadPosRes r then 1 else 0) + 1 := by
  decide

lemma stepLat_bounds :
    ∀ r : Fin 56, ∀ k : Fin 6,
      ((stepLat r k).1 = -1 ∨ (stepLat r k).1 = 0 ∨ (stepLat r k).1 = 1) ∧
      ((stepLat r k).2.1 = -1 ∨ (stepLat r k).2.1 = 0 ∨ (stepLat r k).2.1 = 1) := by
  decide

def DIntLat (a b : ℤ) (r : Fin 56) : ℤ :=
  if a = -1 ∧ b = 0 ∧ r.1 = 52 then 0 else baseInt a b r + shadowVal a b r

lemma DInt_fromLat (a b : ℤ) (r : Fin 56) : DInt (fromLat a b r) = DIntLat a b r := by
  have hlat : fromLat a b r = (-1, 0) ↔ a = -1 ∧ b = 0 ∧ r.1 = 52 := by
    have ha_o : aCoord (-1, 0) = -1 := by decide
    have hb_o : bCoord (-1, 0) = 0 := by decide
    have hr_o : (resIdx (-1, 0)).1 = 52 := by decide
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · rw [← aCoord_fromLat a b r, h, ha_o]
      · rw [← bCoord_fromLat a b r, h, hb_o]
      · rw [← resIdx_fromLat a b r, h, hr_o]
    · rintro ⟨rfl, rfl, hr52⟩
      have hrf : r = ⟨52, by decide⟩ := Fin.ext hr52
      rw [hrf]
      decide
  dsimp [DInt, DIntLat]
  rw [aCoord_fromLat, bCoord_fromLat, resIdx_fromLat]
  by_cases h1 : fromLat a b r = (-1, 0) <;> by_cases h2 : a = -1 ∧ b = 0 ∧ r.1 = 52 <;> simp_all

lemma shadow_lip_small_box :
    checkBox (-1) 3 (-1) 9 (fun a b r =>
      if !validRes r then true
      else
        List.all (List.finRange 6) (fun k =>
          let sl := stepLat r k
          if adjDir r k && decide (a + sl.1 = 0 ∧ 0 ≤ b + sl.2.1 ∧ b + sl.2.1 ≤ 6) then
            decide (DIntLat (a + sl.1) (b + sl.2.1) sl.2.2 ≤ DIntLat a b r + 1)
          else true)) = true := by
  decide

lemma D_lipschitz {u v : Point} (hadj : packingGraph.Adj u v) : D v ≤ D u + 1 := by
  by_cases hu : u = (-1, 0)
  · subst hu
    obtain ⟨k, rfl, hdir⟩ := (adj_iff (-1, 0) v).mp hadj
    simpa [show D (-1, 0) = 0 from by decide] using D_origin_adj k hdir
  by_cases hv : v = (-1, 0)
  · subst hv
    have : D (-1, 0) = 0 := by decide
    omega
  have hbase := baseInt_adj_le hadj
  dsimp [D, DInt]
  rw [if_neg hu, if_neg hv]
  have hhex_u : ¬ isHexagonCenter u := by
    dsimp [packingGraph] at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact h.2.1
    · exact h.2.2.1
  have hhex_v : ¬ isHexagonCenter v := by
    dsimp [packingGraph] at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact h.2.2.1
    · exact h.2.1
  have hDu := DInt_pos hhex_u hu
  have hDv := DInt_pos hhex_v hv
  by_cases hsh : shadowVal (aCoord v) (bCoord v) (resIdx v) ≤ shadowVal (aCoord u) (bCoord u) (resIdx u)
  · omega
  have hshv1 : shadowVal (aCoord v) (bCoord v) (resIdx v) = 1 := by
    rcases shadowVal_eq_zero_or_one (aCoord v) (bCoord v) (resIdx v) with h0 | h1
    · have := shadowVal_eq_zero_or_one (aCoord u) (bCoord u) (resIdx u)
      omega
    · exact h1
  have hshv_spec := (shadowVal_eq_one_iff (aCoord v) (bCoord v) (resIdx v)).mp hshv1
  have hav0 : aCoord v = 0 := hshv_spec.1
  obtain ⟨k, rfl, hdir⟩ := (adj_iff u v).mp hadj
  obtain ⟨ha, hb, hr⟩ := toLat_add_dir u k
  have hsb := stepLat_bounds (resIdx u) k
  have hau : aCoord u = -(stepLat (resIdx u) k).1 := by linarith
  by_cases hbv_le : bCoord (u + dirVec k) ≤ 6
  · have hbu_lo : -1 ≤ bCoord u := by
      have hbv0 : 0 ≤ bCoord (u + dirVec k) := by
        rcases hshv_spec.2 with ⟨h1, _⟩ | ⟨h0, _⟩ <;> omega
      omega
    have hbu_hi : bCoord u ≤ 7 := by omega
    have hau_b : -1 ≤ aCoord u ∧ aCoord u ≤ 1 := by
      rcases hsb.1 with h | h | h <;> omega
    have hc := checkBox_spec shadow_lip_small_box hau_b.1 (by omega) hbu_lo (by omega) (resIdx u)
    have hvu_pos : validRes (resIdx u) = true := by
      dsimp [adjDir] at hdir
      simp only [Bool.and_eq_true] at hdir
      exact hdir.1.1.1
    rw [if_neg (by simp [hvu_pos])] at hc
    rw [List.all_eq_true] at hc
    have hk := hc k (List.mem_finRange k)
    have hbv0 : 0 ≤ bCoord (u + dirVec k) := by
      rcases hshv_spec.2 with ⟨h1, _⟩ | ⟨h0, _⟩ <;> omega
    have hcond : (adjDir (resIdx u) k &&
        decide (aCoord u + (stepLat (resIdx u) k).1 = 0 ∧
          0 ≤ bCoord u + (stepLat (resIdx u) k).2.1 ∧
          bCoord u + (stepLat (resIdx u) k).2.1 ≤ 6)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hdir, by omega, by omega, by omega⟩
    rw [if_pos hcond] at hk
    simp only [decide_eq_true_eq] at hk
    rw [← DInt_fromLat, ← DInt_fromLat] at hk
    have hu_lat : fromLat (aCoord u) (bCoord u) (resIdx u) = u := fromLat_toLat u
    have hv_lat : fromLat (aCoord u + (stepLat (resIdx u) k).1)
        (bCoord u + (stepLat (resIdx u) k).2.1) (stepLat (resIdx u) k).2.2 = u + dirVec k := by
      rw [← ha, ← hb, ← hr, fromLat_toLat]
    rw [hu_lat, hv_lat] at hk
    dsimp [DInt] at hk
    rw [if_neg hu, if_neg hv] at hk
    omega
  · have hbv7 : 7 ≤ bCoord (u + dirVec k) := by omega
    have hbu6 : 6 ≤ bCoord u := by omega
    have hrv_pos : shadPosRes (resIdx (u + dirVec k)) = true := by
      rcases hshv_spec.2 with ⟨_, hpos⟩ | ⟨hb0, _⟩
      · exact hpos
      · omega
    have hvu_pos : validRes (resIdx u) = true := by
      dsimp [adjDir] at hdir
      simp only [Bool.and_eq_true] at hdir
      exact hdir.1.1.1
    have hvv_pos : validRes (resIdx (u + dirVec k)) = true := by
      rw [hr]
      dsimp [adjDir] at hdir
      simp only [Bool.and_eq_true] at hdir
      exact hdir.1.1.2
    have hbv_eq := baseInt_pos_b_ge6 (Or.inr (Or.inl hav0)) (by omega : 6 ≤ bCoord (u + dirVec k)) hvv_pos
    have hau_opts : aCoord u = -1 ∨ aCoord u = 0 ∨ aCoord u = 1 := by
      rcases hsb.1 with h | h | h <;> simp [hau, h]
    have hbu_eq := baseInt_pos_b_ge6 hau_opts (by omega : 6 ≤ bCoord u) hvu_pos
    rw [hbv_eq, hbu_eq]
    rw [hr] at hrv_pos
    have hstep := shadow_lip_ge7_check (resIdx u) k hdir hrv_pos hsb.1
    have hsh_u : shadowVal (aCoord u) (bCoord u) (resIdx u) =
        (if (stepLat (resIdx u) k).1 = 0 ∧ shadPosRes (resIdx u) then 1 else 0) := by
      by_cases hz : (stepLat (resIdx u) k).1 = 0 <;> by_cases hsp : shadPosRes (resIdx u) = true
      · have hau0 : aCoord u = 0 := by omega
        have h1 : shadowVal (aCoord u) (bCoord u) (resIdx u) = 1 :=
          (shadowVal_eq_one_iff _ _ _).mpr ⟨hau0, Or.inl ⟨by omega, hsp⟩⟩
        simp [h1, hz, hsp]
      · have hne1 : shadowVal (aCoord u) (bCoord u) (resIdx u) ≠ 1 := by
          intro h1
          have hs1 := (shadowVal_eq_one_iff _ _ _).mp h1
          rcases hs1.2 with ⟨_, hbad⟩ | ⟨hb0, _⟩
          · exact hsp hbad
          · omega
        rcases shadowVal_eq_zero_or_one (aCoord u) (bCoord u) (resIdx u) with h0 | h1
        · simp [h0, hsp]
        · exact absurd h1 hne1
      · have hau_ne : aCoord u ≠ 0 := by omega
        have h0 : shadowVal (aCoord u) (bCoord u) (resIdx u) = 0 := by
          dsimp [shadowVal]; rw [if_neg hau_ne]
        simp [h0, hz]
      · have hau_ne : aCoord u ≠ 0 := by omega
        have h0 : shadowVal (aCoord u) (bCoord u) (resIdx u) = 0 := by
          dsimp [shadowVal]; rw [if_neg hau_ne]
        simp [h0, hz]
    rw [hshv1, hsh_u]
    have h0v : formVal (aCoord (u + dirVec k)) (bCoord (u + dirVec k)) (resIdx (u + dirVec k)) 0 =
        6 * (bCoord u + (stepLat (resIdx u) k).2.1) + cVal (stepLat (resIdx u) k).2.2 0 := by
      rw [hav0, hb, hr]
      simp [formVal, linearForms]
    have h11v : formVal (aCoord (u + dirVec k)) (bCoord (u + dirVec k)) (resIdx (u + dirVec k)) 11 =
        6 * (bCoord u + (stepLat (resIdx u) k).2.1) + cVal (stepLat (resIdx u) k).2.2 11 := by
      rw [hav0, hb, hr]
      simp [formVal, linearForms]
    have h0u : formVal (aCoord u) (bCoord u) (resIdx u) 0 =
        6 * bCoord u + formVal (-(stepLat (resIdx u) k).1) 0 (resIdx u) 0 := by
      rw [hau]
      simp [formVal, linearForms]
      ring
    have h11u : formVal (aCoord u) (bCoord u) (resIdx u) 11 =
        6 * bCoord u + formVal (-(stepLat (resIdx u) k).1) 0 (resIdx u) 11 := by
      rw [hau]
      simp [formVal, linearForms]
      ring
    rw [h0v, h11v, h0u, h11u]
    omega

/-!
## Part 5: Predecessor Existence for D
-/

def dirConeRowChunk0 (k : ℕ) : List ℕ :=
  match k with
  | 0 => [3, 3, 1, 1, 1, 1, 0, 0, 0, 4, 4, 4]
  | 1 => [4, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4]
  | 2 => [3, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3]
  | 3 => [4, 2, 2, 2, 1, 1, 1, 5, 5, 5, 4, 4]
  | 4 => [3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 3]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def dirConeRowChunk1 (k : ℕ) : List ℕ :=
  match k with
  | 0 => [4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 4]
  | 1 => [5, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5]
  | 2 => [3, 3, 3, 1, 1, 1, 0, 0, 4, 4, 4, 4]
  | 3 => [2, 2, 2, 1, 1, 1, 1, 5, 5, 4, 4, 4]
  | 4 => [3, 3, 2, 2, 2, 0, 0, 0, 5, 5, 3, 3]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [3, 2, 2, 2, 2, 0, 0, 0, 5, 5, 5, 3]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def dirConeRowChunk2 (k : ℕ) : List ℕ :=
  match k with
  | 0 => [3, 3, 1, 1, 1, 0, 0, 0, 4, 4, 4, 3]
  | 1 => [4, 2, 2, 2, 1, 1, 1, 1, 5, 4, 4, 4]
  | 2 => [3, 3, 3, 1, 1, 0, 0, 0, 0, 4, 4, 4]
  | 3 => [2, 2, 2, 2, 1, 1, 1, 5, 5, 5, 4, 4]
  | 4 => [3, 3, 2, 2, 0, 0, 0, 0, 5, 5, 5, 3]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [3, 2, 2, 2, 0, 0, 0, 0, 5, 5, 3, 3]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def dirConeRowChunk3 (k : ℕ) : List ℕ :=
  match k with
  | 0 => [3, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3]
  | 1 => [4, 2, 2, 2, 1, 1, 5, 5, 5, 5, 4, 4]
  | 2 => [3, 3, 3, 1, 1, 1, 0, 0, 0, 0, 4, 3]
  | 3 => [4, 2, 2, 1, 1, 1, 1, 5, 5, 5, 4, 4]
  | 4 => [2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [3, 3, 2, 2, 2, 0, 0, 0, 5, 5, 5, 3]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def dirConeRowChunk4 (k : ℕ) : List ℕ :=
  match k with
  | 0 => [3, 3, 3, 1, 1, 1, 0, 0, 4, 4, 4, 4]
  | 1 => [2, 2, 2, 1, 1, 1, 5, 5, 5, 4, 4, 4]
  | 2 => [3, 3, 1, 1, 1, 1, 0, 0, 0, 4, 4, 4]
  | 3 => [4, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4]
  | 4 => [3, 2, 2, 2, 2, 0, 0, 0, 5, 5, 5, 3]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 3]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def dirConeRowChunk5 (k : ℕ) : List ℕ :=
  match k with
  | 0 => [3, 3, 3, 1, 1, 0, 0, 0, 0, 4, 4, 4]
  | 1 => [2, 2, 2, 2, 1, 1, 1, 5, 5, 5, 4, 4]
  | 2 => [4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 4]
  | 3 => [5, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5]
  | 4 => [3, 2, 2, 2, 0, 0, 0, 0, 5, 5, 3, 3]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [3, 3, 2, 2, 2, 0, 0, 0, 5, 5, 3, 3]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def dirConeRowChunk6 (k : ℕ) : List ℕ :=
  match k with
  | 0 => [3, 3, 3, 1, 1, 1, 0, 0, 0, 0, 4, 3]
  | 1 => [4, 2, 2, 1, 1, 1, 1, 5, 5, 5, 4, 4]
  | 2 => [3, 3, 1, 1, 1, 0, 0, 0, 4, 4, 4, 3]
  | 3 => [4, 2, 2, 2, 1, 1, 1, 1, 5, 4, 4, 4]
  | 4 => [3, 3, 2, 2, 2, 0, 0, 0, 5, 5, 5, 3]
  | 5 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [3, 3, 2, 2, 0, 0, 0, 0, 5, 5, 5, 3]
  | 7 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def dirConeRow (idx : ℕ) : List ℕ :=
  match idx / 8 with
  | 0 => dirConeRowChunk0 (idx % 8)
  | 1 => dirConeRowChunk1 (idx % 8)
  | 2 => dirConeRowChunk2 (idx % 8)
  | 3 => dirConeRowChunk3 (idx % 8)
  | 4 => dirConeRowChunk4 (idx % 8)
  | 5 => dirConeRowChunk5 (idx % 8)
  | 6 => dirConeRowChunk6 (idx % 8)
  | _ => []

def dirCone (r : Fin 56) (i : Fin 12) : Fin 6 :=
  ⟨listAt 0 i.1 (dirConeRow r.1) % 6, Nat.mod_lt _ (by decide)⟩

def dirZPosValChunk0 (k : ℕ) : ℕ :=
  match k with
  | 0 => 3
  | 1 => 4
  | 2 => 3
  | 3 => 4
  | 4 => 3
  | 5 => 0
  | 6 => 2
  | 7 => 0
  | _ => 0

def dirZPosValChunk1 (k : ℕ) : ℕ :=
  match k with
  | 0 => 4
  | 1 => 5
  | 2 => 3
  | 3 => 2
  | 4 => 3
  | 5 => 0
  | 6 => 3
  | 7 => 0
  | _ => 0

def dirZPosValChunk2 (k : ℕ) : ℕ :=
  match k with
  | 0 => 3
  | 1 => 4
  | 2 => 4
  | 3 => 4
  | 4 => 3
  | 5 => 0
  | 6 => 3
  | 7 => 0
  | _ => 0

def dirZPosValChunk3 (k : ℕ) : ℕ :=
  match k with
  | 0 => 3
  | 1 => 4
  | 2 => 3
  | 3 => 4
  | 4 => 2
  | 5 => 0
  | 6 => 3
  | 7 => 0
  | _ => 0

def dirZPosValChunk4 (k : ℕ) : ℕ :=
  match k with
  | 0 => 3
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 3
  | 5 => 0
  | 6 => 3
  | 7 => 0
  | _ => 0

def dirZPosValChunk5 (k : ℕ) : ℕ :=
  match k with
  | 0 => 3
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 3
  | 5 => 0
  | 6 => 3
  | 7 => 0
  | _ => 0

def dirZPosValChunk6 (k : ℕ) : ℕ :=
  match k with
  | 0 => 3
  | 1 => 4
  | 2 => 3
  | 3 => 4
  | 4 => 3
  | 5 => 0
  | 6 => 3
  | 7 => 0
  | _ => 0

def dirZPosVal (idx : ℕ) : ℕ :=
  match idx / 8 with
  | 0 => dirZPosValChunk0 (idx % 8)
  | 1 => dirZPosValChunk1 (idx % 8)
  | 2 => dirZPosValChunk2 (idx % 8)
  | 3 => dirZPosValChunk3 (idx % 8)
  | 4 => dirZPosValChunk4 (idx % 8)
  | 5 => dirZPosValChunk5 (idx % 8)
  | 6 => dirZPosValChunk6 (idx % 8)
  | _ => 0

def dirZPos (r : Fin 56) : Fin 6 :=
  ⟨dirZPosVal r.1 % 6, Nat.mod_lt _ (by decide)⟩

def dirZNegValChunk0 (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def dirZNegValChunk1 (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def dirZNegValChunk2 (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def dirZNegValChunk3 (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def dirZNegValChunk4 (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 0
  | 5 => 0
  | 6 => 3
  | 7 => 0
  | _ => 0

def dirZNegValChunk5 (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def dirZNegValChunk6 (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => 0

def dirZNegVal (idx : ℕ) : ℕ :=
  match idx / 8 with
  | 0 => dirZNegValChunk0 (idx % 8)
  | 1 => dirZNegValChunk1 (idx % 8)
  | 2 => dirZNegValChunk2 (idx % 8)
  | 3 => dirZNegValChunk3 (idx % 8)
  | 4 => dirZNegValChunk4 (idx % 8)
  | 5 => dirZNegValChunk5 (idx % 8)
  | 6 => dirZNegValChunk6 (idx % 8)
  | _ => 0

def dirZNeg (r : Fin 56) : Fin 6 :=
  ⟨dirZNegVal r.1 % 6, Nat.mod_lt _ (by decide)⟩

lemma zpos_adj_and_eq :
    ∀ r : Fin 56, validRes r = true →
      adjDir r (dirZPos r) = true ∧
      ((stepLat r (dirZPos r)).1 = -1 ∨ (stepLat r (dirZPos r)).1 = 0 ∨ (stepLat r (dirZPos r)).1 = 1) ∧
      6 * (stepLat r (dirZPos r)).2.1 +
        max (formVal (stepLat r (dirZPos r)).1 0 (stepLat r (dirZPos r)).2.2 0)
            (formVal (stepLat r (dirZPos r)).1 0 (stepLat r (dirZPos r)).2.2 11) +
        (if (stepLat r (dirZPos r)).1 = 0 ∧ shadPosRes (stepLat r (dirZPos r)).2.2 then 1 else 0) + 1 =
      max (cVal r 0) (cVal r 11) + (if shadPosRes r then 1 else 0) := by
  decide

lemma zneg_adj_and_eq :
    ∀ r : Fin 56, validRes r = true →
      adjDir r (dirZNeg r) = true ∧
      ((stepLat r (dirZNeg r)).1 = -1 ∨ (stepLat r (dirZNeg r)).1 = 0 ∨ (stepLat r (dirZNeg r)).1 = 1) ∧
      -6 * (stepLat r (dirZNeg r)).2.1 +
        max (formVal (stepLat r (dirZNeg r)).1 0 (stepLat r (dirZNeg r)).2.2 5)
            (formVal (stepLat r (dirZNeg r)).1 0 (stepLat r (dirZNeg r)).2.2 6) + 1 =
      max (cVal r 5) (cVal r 6) := by
  decide

lemma baseInt_neg_b14_check :
    ∀ aq ∈ ([-1, 0, 1] : List ℤ), ∀ bq ∈ ([-16, -15, -14] : List ℤ), ∀ r : Fin 56, ∀ i : Fin 12,
      validRes r = true → formVal aq bq r i ≤ max (formVal aq bq r 5) (formVal aq bq r 6) := by
  decide

lemma baseInt_neg_b_le14 {aq : ℤ} (haq : aq = -1 ∨ aq = 0 ∨ aq = 1) {bq : ℤ} (hbq : bq ≤ -14)
    {r : Fin 56} (hv : validRes r = true) :
    baseInt aq bq r = max (formVal aq bq r 5) (formVal aq bq r 6) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_formVal_eq_baseInt aq bq r
    rw [← hi]
    have hmem : aq ∈ ([-1, 0, 1] : List ℤ) := by rcases haq with rfl | rfl | rfl <;> simp
    have h14 := baseInt_neg_b14_check aq hmem (-14) (by simp) r i hv
    have hfy : -6 ≤ (linearForms i).2 := by fin_cases i <;> decide
    have h14' : formVal aq (-14) r i ≤ formVal aq (-14) r 5 ∨ formVal aq (-14) r i ≤ formVal aq (-14) r 6 :=
      le_max_iff.mp h14
    have h5y : (linearForms 5).2 = -6 := by decide
    have h6y : (linearForms 6).2 = -6 := by decide
    dsimp [formVal] at h14' ⊢
    rw [h5y, h6y] at h14' ⊢
    rcases h14' with h | h
    · refine le_trans ?_ (le_max_left _ _); nlinarith
    · refine le_trans ?_ (le_max_right _ _); nlinarith
  · have h5 := formVal_le_baseInt aq bq r 5
    have h6 := formVal_le_baseInt aq bq r 6
    omega

lemma opp_adj_iff (p : Point) (k : Fin 6) :
    packingGraph.Adj (p + dirVec k) p ↔ adjDir (resIdx p) k = true := by
  rw [SimpleGraph.adj_comm, adj_iff]
  constructor
  · rintro ⟨k', heq, hdir⟩
    have hd : dirVec k' = dirVec k := by
      have h1 := congrArg (fun x => x - p) heq
      simp only [add_sub_cancel_left] at h1
      exact h1.symm
    have hk : k' = k := by fin_cases k <;> fin_cases k' <;> simp_all [dirVec]
    rw [hk] at hdir
    exact hdir
  · intro hdir
    exact ⟨k, rfl, hdir⟩

def p1CertRow (idx : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℤ) :=
  match idx with
  | 0 => [(1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (16, 0, 31, 3, 0, 0), (4, 4, 13, 1, 0, 0), (2, 1, 5, 2, 0, 0), (2, 6, 9, 1, 0, 0), (1, 0, 0, 2, 0, 0), (2, 8, 7, 1, 0, 0), (2, 7, 4, 1, 0, 0), (4, 12, 5, 1, 0, 0), (14, 25, 1, 2, 0, 0), (1, 0, 0, 0, 6, 1)]
  | 1 => [(1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0), (4, 2, 8, 1, 0, 0), (4, 14, 20, 1, 0, 0), (2, 10, 12, 1, 0, 0), (2, 16, 16, 1, 0, 0), (1, 0, 0, 2, 0, 0), (2, 18, 14, 1, 0, 0), (1, 4, 2, 1, 0, 0), (4, 22, 12, 1, 0, 0), (8, 14, 0, 3, 0, 0)]
  | 2 => [(10, 19, 2, 1, 0, 0), (1, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (16, 0, 31, 3, 0, 0), (4, 4, 13, 1, 0, 0), (2, 1, 5, 2, 0, 0), (2, 6, 9, 1, 0, 0), (1, 0, 0, 2, 0, 0), (2, 8, 7, 1, 0, 0), (2, 7, 4, 1, 0, 0), (4, 12, 5, 1, 0, 0)]
  | 3 => [(4, 22, 12, 1, 0, 0), (8, 14, 0, 3, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0), (3, 6, 10, 0, 0, 0), (3, 15, 19, 0, 0, 0), (2, 10, 12, 1, 0, 0), (2, 16, 16, 1, 0, 0), (1, 0, 0, 2, 0, 0), (2, 18, 14, 1, 0, 0), (1, 4, 2, 1, 0, 0)]
  | 4 => [(2, 7, 4, 1, 0, 0), (4, 12, 5, 1, 0, 0), (10, 19, 2, 1, 0, 0), (1, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (2, 1, 5, 0, 0, 0), (3, 5, 12, 0, 0, 0), (2, 1, 5, 2, 0, 0), (2, 6, 9, 1, 0, 0), (1, 0, 0, 2, 0, 0), (2, 8, 7, 1, 0, 0)]
  | 5 => [(3, 18, 13, 3, 0, 0), (1, 4, 2, 1, 0, 0), (5, 23, 11, 2, 0, 0), (8, 14, 0, 3, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0), (4, 2, 8, 1, 0, 0), (6, 12, 22, 3, 0, 0), (3, 6, 10, 3, 0, 0), (3, 15, 16, 3, 0, 0), (1, 0, 0, 2, 0, 0)]
  | 6 => [(1, 0, 0, 2, 0, 0), (2, 8, 7, 1, 0, 0), (2, 7, 4, 1, 0, 0), (3, 11, 6, 0, 0, 0), (6, 13, 3, 0, 0, 0), (1, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0), (16, 0, 31, 3, 0, 0), (4, 4, 13, 1, 0, 0), (2, 1, 5, 2, 0, 0), (2, 6, 9, 1, 0, 0)]
  | 7 => [(2, 16, 16, 1, 0, 0), (1, 0, 0, 2, 0, 0), (2, 18, 14, 1, 0, 0), (1, 4, 2, 1, 0, 0), (4, 22, 12, 1, 0, 0), (8, 14, 0, 3, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0), (4, 2, 8, 1, 0, 0), (4, 14, 20, 1, 0, 0), (2, 10, 12, 1, 0, 0)]
  | 8 => [(2, 1, 5, 2, 0, 0), (2, 6, 9, 1, 0, 0), (1, 0, 0, 2, 0, 0), (2, 8, 7, 1, 0, 0), (2, 7, 4, 1, 0, 0), (4, 12, 5, 1, 0, 0), (10, 19, 2, 1, 0, 0), (1, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (16, 0, 31, 3, 0, 0), (4, 4, 13, 1, 0, 0)]
  | 9 => [(5, 13, 21, 2, 0, 0), (2, 10, 12, 1, 0, 0), (2, 16, 16, 1, 0, 0), (1, 0, 0, 2, 0, 0), (2, 18, 14, 1, 0, 0), (1, 4, 2, 1, 0, 0), (4, 22, 12, 1, 0, 0), (8, 14, 0, 3, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0), (4, 2, 8, 1, 0, 0)]
  | 10 => [(2, 1, 5, 0, 0, 0), (3, 5, 12, 0, 0, 0), (2, 1, 5, 2, 0, 0), (2, 6, 9, 1, 0, 0), (1, 0, 0, 2, 0, 0), (2, 8, 7, 1, 0, 0), (2, 7, 4, 1, 0, 0), (3, 11, 6, 0, 0, 0), (10, 19, 2, 1, 0, 0), (1, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0)]
  | 11 => [(1, 0, 0, 0, 6, -1), (4, 2, 8, 1, 0, 0), (4, 14, 20, 1, 0, 0), (2, 10, 12, 1, 0, 0), (2, 16, 16, 1, 0, 0), (1, 0, 0, 2, 0, 0), (2, 18, 14, 1, 0, 0), (1, 4, 2, 1, 0, 0), (4, 22, 12, 1, 0, 0), (8, 14, 0, 3, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0)]
  | _ => []

def p1Cert (i0 j : Fin 12) : ℕ × ℕ × ℕ × ℕ × ℕ × ℤ :=
  listAt (1, 0, 0, 0, 0, 0) j.1 (p1CertRow i0.1)

def modPrev (i : Fin 12) : Fin 12 := ⟨(i.1 + 11) % 12, Nat.mod_lt _ (by decide)⟩
def modNext (i : Fin 12) : Fin 12 := ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by decide)⟩

def p1CertOk (r : Fin 56) (i0 j : Fin 12) : Bool :=
  let k := dirCone r i0
  let sl := stepLat r k
  let dj := (linearForms j).1 * sl.1 + (linearForms j).2 * sl.2.1 + cVal sl.2.2 j - cVal r j
  if !validRes r then true
  else if decide (dj < 0) || (dj == 0 && decide (j < i0)) then true
  else
    let cert := p1Cert i0 j
    let m := (cert.1 : ℤ)
    let w1 := (cert.2.1 : ℤ)
    let w2 := (cert.2.2.1 : ℤ)
    let w0 := (cert.2.2.2.1 : ℤ)
    let wa := (cert.2.2.2.2.1 : ℤ)
    let sa := cert.2.2.2.2.2
    let k1 := modPrev i0
    let k2 := modNext i0
    let fx0 := (linearForms i0).1
    let fy0 := (linearForms i0).2
    let fxj := (linearForms j).1
    let fyj := (linearForms j).2
    let fx1 := (linearForms k1).1
    let fy1 := (linearForms k1).2
    let fx2 := (linearForms k2).1
    let fy2 := (linearForms k2).2
    let gd : ℤ := Int.gcd (fx0 - fxj) (fy0 - fyj)
    let rem := (dj - (cVal r i0 - cVal r j)) % gd
    let target := dj - rem + 1
    let s1 : ℤ := if k1 < i0 then 1 else 0
    let s2 : ℤ := if k2 < i0 then 1 else 0
    let c0 := cVal r i0
    let cj := cVal r j
    let c1 := cVal r k1
    let c2 := cVal r k2
    decide (0 < m ∧
      (sa = 0 ∨ (sa = 1 ∧ i0 = 0 ∧ cVal r 0 - cVal r 11 < 6) ∨
        (sa = -1 ∧ i0 = 11 ∧ cVal r 11 - cVal r 0 < 6)) ∧
      m * (fx0 - fxj) = w1 * (fx0 - fx1) + w2 * (fx0 - fx2) + w0 * fx0 + wa * sa ∧
      m * (fy0 - fyj) = w1 * (fy0 - fy1) + w2 * (fy0 - fy2) + w0 * fy0 ∧
      w1 * (c0 - c1 - s1) + w2 * (c0 - c2 - s2) ≤ m * (c0 - cj - target) + w0 * (20 - c0) + wa * |sa|)

lemma p1_all_ok :
    ∀ r : Fin 56, ∀ i0 j : Fin 12, p1CertOk r i0 j = true := by
  decide

lemma dirCone_adj_and_neg1 :
    ∀ r : Fin 56, ∀ i0 : Fin 12, validRes r = true →
      adjDir r (dirCone r i0) = true ∧
      (linearForms i0).1 * (stepLat r (dirCone r i0)).1 +
        (linearForms i0).2 * (stepLat r (dirCone r i0)).2.1 +
        cVal (stepLat r (dirCone r i0)).2.2 i0 - cVal r i0 = -1 := by
  decide

lemma cone_shadow_risk_check :
    ∀ r : Fin 56, ∀ i0 : Fin 12, validRes r = true →
      let sl := stepLat r (dirCone r i0)
      !shadPosRes sl.2.2 || sl.1 = 0 ||
        ((sl.1 = 1 ∧ (linearForms i0).2 < 6 ∧
          (10 - (linearForms i0).1 + cVal r i0 - cVal r 11) < (6 - (linearForms i0).2) * (-sl.2.1)) ∨
          (r.1 = 52 ∧ i0 = 5 ∧ sl.2.1 = 0 ∧
            baseInt (-1) 0 r < 20 ∧ cVal r 5 - cVal r 11 < 12)) := by
  decide

lemma mod_gcd_tighten {dx dy c0 cj dj u : ℤ} (hpos : 0 < (Int.gcd dx dy : ℤ))
    (hdiv_x : (Int.gcd dx dy : ℤ) ∣ dx) (hdiv_y : (Int.gcd dx dy : ℤ) ∣ dy)
    {a b : ℤ} (hval : u = dx * a + dy * b + (c0 - cj))
    (hge : dj - (dj - (c0 - cj)) % (Int.gcd dx dy : ℤ) + 1 ≤ u) :
    dj + 1 ≤ u := by
  set gd : ℤ := (Int.gcd dx dy : ℤ)
  rcases hdiv_x with ⟨qx, hqx⟩
  rcases hdiv_y with ⟨qy, hqy⟩
  have hu : u - (c0 - cj) = gd * (qx * a + qy * b) := by
    rw [hval, hqx, hqy]
    ring
  set q := qx * a + qy * b
  set rem := (dj - (c0 - cj)) % gd
  have hdiv : dj - (c0 - cj) = gd * ((dj - (c0 - cj)) / gd) + rem :=
    (Int.mul_ediv_add_emod _ _).symm
  have hrem0 : 0 ≤ rem := Int.emod_nonneg _ hpos.ne'
  have hrem_lt : rem < gd := Int.emod_lt_of_pos _ hpos
  have hq_gt : (dj - (c0 - cj)) / gd < q := by
    have h1 : dj - (c0 - cj) - rem + 1 ≤ gd * q := by omega
    rw [hdiv] at h1
    nlinarith
  have hq_ge : (dj - (c0 - cj)) / gd + 1 ≤ q := by omega
  nlinarith

lemma linearForms_inj {i j : Fin 12}
    (h1 : (linearForms i).1 - (linearForms j).1 = 0)
    (h2 : (linearForms i).2 - (linearForms j).2 = 0) : i = j := by
  revert i j
  decide

lemma form_linear_comb {a b fx0 fy0 fxj fyj fx1 fy1 fx2 fy2 c0 cj c1 c2 s1 s2 m w1 w2 w0 wa sa : ℤ}
    (hx : m * (fx0 - fxj) = w1 * (fx0 - fx1) + w2 * (fx0 - fx2) + w0 * fx0 + wa * sa)
    (hy : m * (fy0 - fyj) = w1 * (fy0 - fy1) + w2 * (fy0 - fy2) + w0 * fy0) :
    let f0 := fx0 * a + fy0 * b + c0
    let fj := fxj * a + fyj * b + cj
    let f1 := fx1 * a + fy1 * b + c1
    let f2 := fx2 * a + fy2 * b + c2
    m * (f0 - fj) = w1 * (f0 - f1 - s1) + w2 * (f0 - f2 - s2) +
      w0 * (f0 - 20) + wa * (sa * a - |sa|) +
      (m * (c0 - cj) - w1 * (c0 - c1 - s1) - w2 * (c0 - c2 - s2) + w0 * (20 - c0) + wa * |sa|) := by
  dsimp only
  linear_combination a * hx + b * hy

lemma p1_step_bound {a c0 cj c1 c2 target f0 f1 f2 fj : ℤ}
    {m w1 w2 w0 wa sa s1 s2 : ℤ}
    (hm : 0 < m) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw0 : 0 ≤ w0)
    (hf0 : 20 ≤ f0) (hk1 : 0 ≤ f0 - f1 - s1) (hk2 : 0 ≤ f0 - f2 - s2)
    (hsa : 0 ≤ wa * (sa * a - |sa|))
    (hid : m * (f0 - fj) = w1 * (f0 - f1 - s1) + w2 * (f0 - f2 - s2) +
      w0 * (f0 - 20) + wa * (sa * a - |sa|) +
      (m * (c0 - cj) - w1 * (c0 - c1 - s1) - w2 * (c0 - c2 - s2) + w0 * (20 - c0) + wa * |sa|))
    (hc : w1 * (c0 - c1 - s1) + w2 * (c0 - c2 - s2) ≤ m * (c0 - cj - target) + w0 * (20 - c0) + wa * |sa|) :
    target ≤ f0 - fj := by
  have hcomb : 0 ≤ w1 * (f0 - f1 - s1) + w2 * (f0 - f2 - s2) + w0 * (f0 - 20) + wa * (sa * a - |sa|) := by
    nlinarith
  have hmul : m * target ≤ m * (f0 - fj) := by linarith
  nlinarith

lemma baseInt_pred_of_cone {a b : ℤ} {r : Fin 56} (hv : validRes r = true)
    (ha_ne : a ≠ 0) (hge20 : 20 ≤ baseInt a b r) :
    let i0 := firstMax a b r
    let k := dirCone r i0
    let sl := stepLat r k
    baseInt (a + sl.1) (b + sl.2.1) sl.2.2 + 1 = baseInt a b r ∧
    shadowVal (a + sl.1) (b + sl.2.1) sl.2.2 = 0 := by
  intro i0 k sl
  have hfm := firstMax_spec a b r
  have hfm1 := hfm.1
  have hcone := dirCone_adj_and_neg1 r i0 hv
  have hsh : shadowVal (a + sl.1) (b + sl.2.1) sl.2.2 = 0 := by
    by_cases hzero : a + sl.1 = 0
    · have hrisk := cone_shadow_risk_check r i0 hv
      dsimp only at hrisk
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrisk
      rcases hrisk with ((hns | hsl0) | (⟨hsl1, hfy, hneg⟩ | ⟨hr52, hi5, hslb, hbase52, hc5⟩))
      · dsimp only [sl, k, i0] at hzero hns
        have hnz := shadZero_false_of_shadPos_false _ hns
        dsimp [shadowVal]
        dsimp only [sl, k, i0]
        rw [if_pos hzero, if_neg (by simp [hns]), if_neg (by simp [hnz])]
      · dsimp only [sl, k, i0] at hzero hsl0
        omega
      · dsimp only [sl, k, i0] at hzero hsl1 hfy hneg
        have ha1 : a = -1 := by omega
        subst ha1
        have h11 := formVal_le_baseInt (-1) b r 11
        rw [← hfm1] at h11
        have h11x : (linearForms 11).1 = 10 := by decide
        have h11y : (linearForms 11).2 = 6 := by decide
        dsimp [formVal] at h11
        rw [h11x, h11y] at h11
        have hbn : b + (stepLat r (dirCone r (firstMax (-1) b r))).2.1 < 0 := by nlinarith
        dsimp [shadowVal]
        dsimp only [sl, k, i0]
        have h1' : ¬ (1 ≤ b + (stepLat r (dirCone r (firstMax (-1) b r))).2.1) := by omega
        have h2' : b + (stepLat r (dirCone r (firstMax (-1) b r))).2.1 ≠ 0 := by omega
        rw [if_pos hzero, if_neg (by simp [h1']), if_neg (by simp [h2'])]
      · dsimp only [sl, k, i0] at hzero hr52 hi5 hslb hbase52 hc5
        have hrf : r = ⟨52, by decide⟩ := Fin.ext hr52
        have hsl1_52 : (stepLat r (dirCone r 5)).1 = 1 := by rw [hrf]; decide
        have hsl2_52 : (stepLat r (dirCone r 5)).2.1 = 0 := by rw [hrf]; decide
        have hzero' : a + (stepLat r (dirCone r 5)).1 = 0 := by
          rwa [hi5] at hzero
        have ha1 : a = -1 := by omega
        subst ha1
        have hge5 : 20 ≤ formVal (-1) b r 5 := by
          have hfm_eq : formVal (-1) b r 5 = baseInt (-1) b r := by
            have := hfm1
            rwa [hi5] at this
          omega
        have h50 := formVal_le_baseInt (-1) 0 r 5
        have h5x : (linearForms 5).1 = -10 := by decide
        have h5y : (linearForms 5).2 = -6 := by decide
        dsimp [formVal] at hge5 h50
        rw [h5x, h5y] at hge5 h50
        have hb_neg : b < 0 := by omega
        dsimp [shadowVal]
        dsimp only [sl, k, i0]
        have h1' : ¬ (1 ≤ b + (stepLat r (dirCone r (firstMax (-1) b r))).2.1) := by
          rw [hi5, hsl2_52]; omega
        have h2' : b + (stepLat r (dirCone r (firstMax (-1) b r))).2.1 ≠ 0 := by
          rw [hi5, hsl2_52]; omega
        rw [if_pos hzero, if_neg (by simp [h1']), if_neg (by simp [h2'])]
    · dsimp [shadowVal]
      rw [if_neg hzero]
  refine ⟨?_, hsh⟩
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_formVal_eq_baseInt (a + sl.1) (b + sl.2.1) sl.2.2
    rw [← hj]
    set dj := (linearForms j).1 * sl.1 + (linearForms j).2 * sl.2.1 + cVal sl.2.2 j - cVal r j
    have hstep_j : formVal (a + sl.1) (b + sl.2.1) sl.2.2 j = formVal a b r j + dj := by
      dsimp [formVal]
      ring
    rw [hstep_j]
    by_cases hlt0 : dj < 0
    · have hle := formVal_le_baseInt a b r j
      omega
    by_cases heq0 : dj = 0 ∧ j < i0
    · have hlt := hfm.2 j heq0.2
      omega
    have hok := p1_all_ok r i0 j
    dsimp only [p1CertOk] at hok
    have hcond1 : (!validRes r) = false := by simp [hv]
    have hcond2 : (decide (dj < 0) || (dj == 0 && decide (j < i0))) = false := by
      by_cases hd0 : dj = 0
      · have hjlt : ¬ (j < i0) := fun h => heq0 ⟨hd0, h⟩
        simp [hd0, hjlt]
      · simp [hlt0, hd0]
    rw [if_neg (by rw [hcond1]; decide), if_neg (by rw [hcond2]; decide)] at hok
    simp only [decide_eq_true_eq] at hok
    rcases hok with ⟨hm_pos, hsa_cases, hmx, hmy, hc_ineq⟩
    set cert := p1Cert i0 j
    set m : ℤ := ↑cert.1
    set w1 : ℤ := ↑cert.2.1
    set w2 : ℤ := ↑cert.2.2.1
    set w0 : ℤ := ↑cert.2.2.2.1
    set wa : ℤ := ↑cert.2.2.2.2.1
    set sa : ℤ := cert.2.2.2.2.2
    set k1 := modPrev i0
    set k2 := modNext i0
    set s1 : ℤ := if k1 < i0 then 1 else 0
    set s2 : ℤ := if k2 < i0 then 1 else 0
    have hk1 : formVal a b r i0 - formVal a b r k1 - s1 ≥ 0 := by
      by_cases h : k1 < i0
      · have hlt := hfm.2 k1 h; dsimp only [i0, s1] at *; rw [if_pos h]; omega
      · have hle := formVal_le_baseInt a b r k1; dsimp only [i0, s1] at *; rw [if_neg h]; omega
    have hk2 : formVal a b r i0 - formVal a b r k2 - s2 ≥ 0 := by
      by_cases h : k2 < i0
      · have hlt := hfm.2 k2 h; dsimp only [i0, s2] at *; rw [if_pos h]; omega
      · have hle := formVal_le_baseInt a b r k2; dsimp only [i0, s2] at *; rw [if_neg h]; omega
    have hsa_ineq : wa * (sa * a - |sa|) ≥ 0 := by
      have hwa0 : 0 ≤ wa := Int.natCast_nonneg _
      rcases hsa_cases with hsa0 | ⟨hsa1, hi0, hhi⟩ | ⟨hsa1, hi11, hhi⟩
      · simp [hsa0]
      · dsimp only [i0] at hi0
        have h11 := formVal_le_baseInt a b r 11
        rw [← hfm1, hi0] at h11
        simp [formVal, linearForms] at h11
        have ha1 : 1 ≤ a := by omega
        rw [hsa1]
        norm_num
        nlinarith
      · dsimp only [i0] at hi11
        have h0 := hfm.2 0 (by rw [hi11]; decide)
        rw [← hfm1, hi11] at h0
        simp [formVal, linearForms] at h0
        have ha1 : a ≤ -1 := by omega
        rw [hsa1]
        norm_num
        nlinarith
    have hid := form_linear_comb (a := a) (b := b) (c0 := cVal r i0) (cj := cVal r j)
      (c1 := cVal r k1) (c2 := cVal r k2) (s1 := s1) (s2 := s2) hmx hmy
    dsimp only at hid
    set gd : ℤ := ↑(Int.gcd ((linearForms i0).1 - (linearForms j).1) ((linearForms i0).2 - (linearForms j).2))
    set target : ℤ := dj - (dj - (cVal r i0 - cVal r j)) % gd + 1
    have htarget : target ≤ formVal a b r i0 - formVal a b r j :=
      p1_step_bound hm_pos (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by rw [show formVal a b r i0 = baseInt a b r from hfm1]; exact hge20)
        hk1 hk2 hsa_ineq hid hc_ineq
    have hgd_pos : 0 < gd := by
      by_cases hz : (linearForms i0).1 - (linearForms j).1 = 0 ∧ (linearForms i0).2 - (linearForms j).2 = 0
      · have hij := linearForms_inj hz.1 hz.2
        exfalso
        subst hij
        dsimp only [dj, sl, k, i0] at hlt0
        have hc2 := hcone.2
        dsimp only [i0] at hc2
        omega
      · exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero (fun h => hz (Int.gcd_eq_zero_iff.mp h)))
    have hdvd_x : gd ∣ (linearForms i0).1 - (linearForms j).1 := Int.gcd_dvd_left _ _
    have hdvd_y : gd ∣ (linearForms i0).2 - (linearForms j).2 := Int.gcd_dvd_right _ _
    have hval_diff : formVal a b r i0 - formVal a b r j =
        ((linearForms i0).1 - (linearForms j).1) * a +
        ((linearForms i0).2 - (linearForms j).2) * b + (cVal r i0 - cVal r j) := by
      dsimp [formVal]; ring
    have htight := mod_gcd_tighten hgd_pos hdvd_x hdvd_y hval_diff htarget
    dsimp only [i0] at htight
    rw [hfm1] at htight
    omega
  · have hle := formVal_le_baseInt (a + sl.1) (b + sl.2.1) sl.2.2 i0
    have hstep_i0 : formVal (a + sl.1) (b + sl.2.1) sl.2.2 i0 = formVal a b r i0 - 1 := by
      have h2 := hcone.2
      dsimp [formVal] at h2 ⊢
      linarith
    dsimp only [i0] at hstep_i0 hle
    rw [hfm1] at hstep_i0
    omega

lemma pred_small_a0 :
    checkB 0 (-14) 21 (fun a b r =>
      if !validRes r then true
      else
        let da := DIntLat a b r
        List.any (List.finRange 6) (fun k =>
          let sl := stepLat r k
          adjDir r k && decide (DIntLat (a + sl.1) (b + sl.2.1) sl.2.2 + 1 = da))) = true := by
  decide

lemma pred_small_ane :
    checkBox (-2) 5 (-5) 11 (fun a b r =>
      if !validRes r || a == 0 || (a == -1 && b == 0 && r.1 == 52) then true
      else
        let da := DIntLat a b r
        if !(da < 20) then true
        else List.any (List.finRange 6) (fun k =>
          let sl := stepLat r k
          adjDir r k && decide (DIntLat (a + sl.1) (b + sl.2.1) sl.2.2 + 1 = da))) = true := by
  decide

lemma D_predecessor {p : Point} (hhex : ¬ isHexagonCenter p) (hne : p ≠ (-1, 0)) :
    ∃ q : Point, packingGraph.Adj q p ∧ D q + 1 = D p := by
  set a := aCoord p
  set b := bCoord p
  set r := resIdx p
  have ha_rfl : aCoord p = a := rfl
  have hb_rfl : bCoord p = b := rfl
  have hr_rfl : resIdx p = r := rfl
  have hp : p = fromLat a b r := (fromLat_toLat p).symm
  have hlat_ne : ¬ (a = -1 ∧ b = 0 ∧ r.1 = 52) := by
    rintro ⟨ha_eq, hb_eq, hr52⟩
    apply hne
    have hrf : r = ⟨52, by decide⟩ := Fin.ext hr52
    rw [hp, ha_eq, hb_eq, hrf]
    decide
  have hv : validRes r = true := by
    dsimp [validRes]
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (mt (isHex_iff p).mpr hhex)
  by_cases ha0 : a = 0
  · by_cases hb7 : 7 ≤ b
    · refine ⟨p + dirVec (dirZPos r), ?_, ?_⟩
      · rw [opp_adj_iff, hr_rfl]
        exact (zpos_adj_and_eq r hv).1
      · have hz := zpos_adj_and_eq r hv
        have hstep : aCoord (p + dirVec (dirZPos r)) = a + (stepLat r (dirZPos r)).1 ∧
            bCoord (p + dirVec (dirZPos r)) = b + (stepLat r (dirZPos r)).2.1 ∧
            resIdx (p + dirVec (dirZPos r)) = (stepLat r (dirZPos r)).2.2 :=
          toLat_add_dir p (dirZPos r)
        have hq_ne : p + dirVec (dirZPos r) ≠ (-1, 0) := by
          intro hq
          have hb1 := congrArg bCoord hq
          have hb_step := hstep.2.1
          have hsb := (stepLat_bounds r (dirZPos r)).2
          have hb_or : bCoord (-1, 0) = 0 := by decide
          rw [hb1, hb_or] at hb_step
          omega
        have haq : aCoord (p + dirVec (dirZPos r)) = (stepLat r (dirZPos r)).1 := by
          rw [hstep.1, ha0, zero_add]
        have hbq : 6 ≤ bCoord (p + dirVec (dirZPos r)) := by
          have hsb := (stepLat_bounds r (dirZPos r)).2
          omega
        have hvv : validRes (resIdx (p + dirVec (dirZPos r))) = true := by
          rw [hstep.2.2]
          have ha_adj := hz.1
          dsimp [adjDir] at ha_adj
          simp only [Bool.and_eq_true] at ha_adj
          exact ha_adj.1.1.2
        have hbase_q := baseInt_pos_b_ge6 hz.2.1 hbq hvv
        have hbase_p := baseInt_pos_b_ge6 (Or.inr (Or.inl ha0)) (by omega : 6 ≤ b) hv
        have hD_p : 1 ≤ DInt p := DInt_pos hhex hne
        have hD_q : 1 ≤ DInt (p + dirVec (dirZPos r)) := by
          apply DInt_pos
          · rw [isHex_iff]; dsimp [validRes] at hvv; simp only [Bool.not_eq_true'] at hvv; simp [hvv]
          · exact hq_ne
        have hD_p_nn : 1 ≤ max (formVal a b r 0) (formVal a b r 11) + shadowVal a b r := by
          dsimp [DInt] at hD_p
          rwa [if_neg hne, ha_rfl, hb_rfl, hr_rfl, hbase_p] at hD_p
        have hD_q_nn : 1 ≤ max (formVal (stepLat r (dirZPos r)).1 (b + (stepLat r (dirZPos r)).2.1) (stepLat r (dirZPos r)).2.2 0)
            (formVal (stepLat r (dirZPos r)).1 (b + (stepLat r (dirZPos r)).2.1) (stepLat r (dirZPos r)).2.2 11) +
            shadowVal (stepLat r (dirZPos r)).1 (b + (stepLat r (dirZPos r)).2.1) (stepLat r (dirZPos r)).2.2 := by
          dsimp [DInt] at hD_q
          rwa [if_neg hq_ne, haq, hbase_q, hstep.2.1, hstep.2.2] at hD_q
        dsimp [D, DInt]
        rw [if_neg hq_ne, if_neg hne, haq, hbase_q, ha_rfl, hb_rfl, hr_rfl, hbase_p, hstep.2.1, hstep.2.2]
        have h0p : formVal a b r 0 = 6 * b + cVal r 0 := by rw [ha0]; simp [formVal, linearForms]
        have h11p : formVal a b r 11 = 6 * b + cVal r 11 := by rw [ha0]; simp [formVal, linearForms]
        have h0q : formVal (stepLat r (dirZPos r)).1 (b + (stepLat r (dirZPos r)).2.1) (stepLat r (dirZPos r)).2.2 0 =
            6 * b + 6 * (stepLat r (dirZPos r)).2.1 + formVal (stepLat r (dirZPos r)).1 0 (stepLat r (dirZPos r)).2.2 0 := by
          simp [formVal, linearForms]; ring
        have h11q : formVal (stepLat r (dirZPos r)).1 (b + (stepLat r (dirZPos r)).2.1) (stepLat r (dirZPos r)).2.2 11 =
            6 * b + 6 * (stepLat r (dirZPos r)).2.1 + formVal (stepLat r (dirZPos r)).1 0 (stepLat r (dirZPos r)).2.2 11 := by
          simp [formVal, linearForms]; ring
        have hshp : shadowVal a b r = (if shadPosRes r then 1 else 0) := by
          by_cases hsp : shadPosRes r = true
          · have h1 := (shadowVal_eq_one_iff a b r).mpr ⟨ha0, Or.inl ⟨by omega, hsp⟩⟩
            simp [h1, hsp]
          · have h0 : shadowVal a b r = 0 := by dsimp [shadowVal]; simp [ha0, hsp, show b ≠ 0 by omega]
            simp [h0, hsp]
        have hshq : shadowVal (stepLat r (dirZPos r)).1 (b + (stepLat r (dirZPos r)).2.1) (stepLat r (dirZPos r)).2.2 =
            (if (stepLat r (dirZPos r)).1 = 0 ∧ shadPosRes (stepLat r (dirZPos r)).2.2 then 1 else 0) := by
          have hsb := (stepLat_bounds r (dirZPos r)).2
          by_cases hss : (stepLat r (dirZPos r)).1 = 0 <;> by_cases hsp : shadPosRes (stepLat r (dirZPos r)).2.2 = true
          · have h1 := (shadowVal_eq_one_iff (stepLat r (dirZPos r)).1 (b + (stepLat r (dirZPos r)).2.1)
                (stepLat r (dirZPos r)).2.2).mpr ⟨hss, Or.inl ⟨by omega, hsp⟩⟩
            rw [h1]
            simp [hss, hsp]
          · have h0 : shadowVal (stepLat r (dirZPos r)).1 (b + (stepLat r (dirZPos r)).2.1) (stepLat r (dirZPos r)).2.2 = 0 := by
              dsimp [shadowVal]; simp [hss, hsp, show b + (stepLat r (dirZPos r)).2.1 ≠ 0 by omega]
            simp [h0, hsp]
          · have h0 : shadowVal (stepLat r (dirZPos r)).1 (b + (stepLat r (dirZPos r)).2.1) (stepLat r (dirZPos r)).2.2 = 0 := by
              dsimp [shadowVal]; rw [if_neg hss]
            simp [h0, hss]
          · have h0 : shadowVal (stepLat r (dirZPos r)).1 (b + (stepLat r (dirZPos r)).2.1) (stepLat r (dirZPos r)).2.2 = 0 := by
              dsimp [shadowVal]; rw [if_neg hss]
            simp [h0, hss]
        rw [h0p, h11p, hshp] at hD_p_nn ⊢
        rw [h0q, h11q, hshq] at hD_q_nn ⊢
        omega
    by_cases hb15 : b ≤ -15
    · refine ⟨p + dirVec (dirZNeg r), ?_, ?_⟩
      · rw [opp_adj_iff, hr_rfl]
        exact (zneg_adj_and_eq r hv).1
      · have hz := zneg_adj_and_eq r hv
        have hstep : aCoord (p + dirVec (dirZNeg r)) = a + (stepLat r (dirZNeg r)).1 ∧
            bCoord (p + dirVec (dirZNeg r)) = b + (stepLat r (dirZNeg r)).2.1 ∧
            resIdx (p + dirVec (dirZNeg r)) = (stepLat r (dirZNeg r)).2.2 :=
          toLat_add_dir p (dirZNeg r)
        have hq_ne : p + dirVec (dirZNeg r) ≠ (-1, 0) := by
          intro hq
          have hb1 := congrArg bCoord hq
          have hb_step := hstep.2.1
          have hsb := (stepLat_bounds r (dirZNeg r)).2
          have hb_or : bCoord (-1, 0) = 0 := by decide
          rw [hb1, hb_or] at hb_step
          omega
        have haq : aCoord (p + dirVec (dirZNeg r)) = (stepLat r (dirZNeg r)).1 := by
          rw [hstep.1, ha0, zero_add]
        have hbq : bCoord (p + dirVec (dirZNeg r)) ≤ -14 := by
          have hsb := (stepLat_bounds r (dirZNeg r)).2
          omega
        have hvv : validRes (resIdx (p + dirVec (dirZNeg r))) = true := by
          rw [hstep.2.2]
          have ha_adj := hz.1
          dsimp [adjDir] at ha_adj
          simp only [Bool.and_eq_true] at ha_adj
          exact ha_adj.1.1.2
        have hbase_q := baseInt_neg_b_le14 hz.2.1 hbq hvv
        have hbase_p := baseInt_neg_b_le14 (Or.inr (Or.inl ha0)) (by omega : b ≤ -14) hv
        have hD_p : 1 ≤ DInt p := DInt_pos hhex hne
        have hD_q : 1 ≤ DInt (p + dirVec (dirZNeg r)) := by
          apply DInt_pos
          · rw [isHex_iff]; dsimp [validRes] at hvv; simp only [Bool.not_eq_true'] at hvv; simp [hvv]
          · exact hq_ne
        have hD_p_nn : 1 ≤ max (formVal a b r 5) (formVal a b r 6) + shadowVal a b r := by
          dsimp [DInt] at hD_p
          rwa [if_neg hne, ha_rfl, hb_rfl, hr_rfl, hbase_p] at hD_p
        have hD_q_nn : 1 ≤ max (formVal (stepLat r (dirZNeg r)).1 (b + (stepLat r (dirZNeg r)).2.1) (stepLat r (dirZNeg r)).2.2 5)
            (formVal (stepLat r (dirZNeg r)).1 (b + (stepLat r (dirZNeg r)).2.1) (stepLat r (dirZNeg r)).2.2 6) +
            shadowVal (stepLat r (dirZNeg r)).1 (b + (stepLat r (dirZNeg r)).2.1) (stepLat r (dirZNeg r)).2.2 := by
          dsimp [DInt] at hD_q
          rwa [if_neg hq_ne, haq, hbase_q, hstep.2.1, hstep.2.2] at hD_q
        dsimp [D, DInt]
        rw [if_neg hq_ne, if_neg hne, haq, hbase_q, ha_rfl, hb_rfl, hr_rfl, hbase_p, hstep.2.1, hstep.2.2]
        have h5p : formVal a b r 5 = -6 * b + cVal r 5 := by rw [ha0]; simp [formVal, linearForms]
        have h6p : formVal a b r 6 = -6 * b + cVal r 6 := by rw [ha0]; simp [formVal, linearForms]
        have h5q : formVal (stepLat r (dirZNeg r)).1 (b + (stepLat r (dirZNeg r)).2.1) (stepLat r (dirZNeg r)).2.2 5 =
            -6 * b - 6 * (stepLat r (dirZNeg r)).2.1 + formVal (stepLat r (dirZNeg r)).1 0 (stepLat r (dirZNeg r)).2.2 5 := by
          simp [formVal, linearForms]; ring
        have h6q : formVal (stepLat r (dirZNeg r)).1 (b + (stepLat r (dirZNeg r)).2.1) (stepLat r (dirZNeg r)).2.2 6 =
            -6 * b - 6 * (stepLat r (dirZNeg r)).2.1 + formVal (stepLat r (dirZNeg r)).1 0 (stepLat r (dirZNeg r)).2.2 6 := by
          simp [formVal, linearForms]; ring
        have hshp : shadowVal a b r = 0 := by
          dsimp [shadowVal]; simp [ha0, show ¬ (1 ≤ b) by omega, show b ≠ 0 by omega]
        have hshq : shadowVal (stepLat r (dirZNeg r)).1 (b + (stepLat r (dirZNeg r)).2.1) (stepLat r (dirZNeg r)).2.2 = 0 := by
          have hsb := (stepLat_bounds r (dirZNeg r)).2
          have h1' : ¬ (1 ≤ b + (stepLat r (dirZNeg r)).2.1) := by omega
          have h2' : b + (stepLat r (dirZNeg r)).2.1 ≠ 0 := by omega
          dsimp [shadowVal]
          by_cases hss : (stepLat r (dirZNeg r)).1 = 0
          · simp [hss, h1', h2']
          · simp [hss]
        rw [h5p, h6p, hshp] at hD_p_nn ⊢
        rw [h5q, h6q, hshq] at hD_q_nn ⊢
        omega
    · have hb_range : -14 ≤ b ∧ b ≤ 6 := by omega
      have hbox := checkB_spec pred_small_a0 hb_range.1 (by omega) r
      rw [if_neg (by simp [hv])] at hbox
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_finRange, true_and] at hbox
      rcases hbox with ⟨k, hdir, hDeq⟩
      refine ⟨p + dirVec k, ?_, ?_⟩
      · rw [opp_adj_iff, hr_rfl]; exact hdir
      · have hstep : aCoord (p + dirVec k) = a + (stepLat r k).1 ∧
            bCoord (p + dirVec k) = b + (stepLat r k).2.1 ∧
            resIdx (p + dirVec k) = (stepLat r k).2.2 := toLat_add_dir p k
        have ha_q : aCoord (p + dirVec k) = 0 + (stepLat r k).1 := by rw [hstep.1, ha0]
        rw [← DInt_fromLat, ← DInt_fromLat, ← ha_q, ← hstep.2.1, ← hstep.2.2, fromLat_toLat, ← ha0, ← hp] at hDeq
        have hDp : 1 ≤ DInt p := DInt_pos hhex hne
        by_cases hq_ne : p + dirVec k = (-1, 0)
        · rw [hq_ne] at hDeq ⊢
          have h0_dint : DInt (-1, 0) = 0 := by decide
          have h0_d : D (-1, 0) = 0 := by decide
          rw [h0_dint] at hDeq
          rw [h0_d]
          dsimp [D]
          omega
        · have hDq : 1 ≤ DInt (p + dirVec k) := by
            apply DInt_pos
            · rw [isHex_iff, hstep.2.2]
              dsimp [adjDir, validRes] at hdir
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdir
              simp [hdir.1.1.2]
            · exact hq_ne
          dsimp [D]
          omega
  · by_cases hge20 : 20 ≤ DInt p
    · have hsh_p : shadowVal a b r = 0 := by dsimp [shadowVal]; simp [ha0]
      have hbase20 : 20 ≤ baseInt a b r := by
        dsimp [DInt] at hge20
        rw [if_neg hne, ha_rfl, hb_rfl, hr_rfl] at hge20
        omega
      set i0 := firstMax a b r
      set k := dirCone r i0
      have hcone := baseInt_pred_of_cone hv ha0 hbase20
      have hcone1 : baseInt (a + (stepLat r k).1) (b + (stepLat r k).2.1) (stepLat r k).2.2 + 1 = baseInt a b r := hcone.1
      have hcone2 : shadowVal (a + (stepLat r k).1) (b + (stepLat r k).2.1) (stepLat r k).2.2 = 0 := hcone.2
      have hadj : adjDir r k = true := (dirCone_adj_and_neg1 r i0 hv).1
      have hstep : aCoord (p + dirVec k) = a + (stepLat r k).1 ∧
          bCoord (p + dirVec k) = b + (stepLat r k).2.1 ∧
          resIdx (p + dirVec k) = (stepLat r k).2.2 := toLat_add_dir p k
      refine ⟨p + dirVec k, ?_, ?_⟩
      · rw [opp_adj_iff, hr_rfl]; exact hadj
      · have hq_ne : p + dirVec k ≠ (-1, 0) := by
          intro hq
          rw [hq] at hstep
          have h1 : aCoord (-1, 0) = -1 := by decide
          have h2 : bCoord (-1, 0) = 0 := by decide
          have h3 : resIdx (-1, 0) = ⟨52, by decide⟩ := by decide
          have hbase_m10 : baseInt (-1) 0 ⟨52, by decide⟩ = 1 := by decide
          have hb_eq : baseInt (a + (stepLat r k).1) (b + (stepLat r k).2.1) (stepLat r k).2.2 = 1 := by
            rw [← hstep.1, ← hstep.2.1, ← hstep.2.2, h1, h2, h3, hbase_m10]
          omega
        have hvr : validRes (stepLat r k).2.2 = true := by
          have ha_adj := hadj
          dsimp [adjDir] at ha_adj
          simp only [Bool.and_eq_true] at ha_adj
          exact ha_adj.1.1.2
        have hDq : 1 ≤ DInt (p + dirVec k) := by
          apply DInt_pos
          · rw [isHex_iff, hstep.2.2]
            dsimp [validRes] at hvr
            simp only [Bool.not_eq_true'] at hvr
            simp [hvr]
          · exact hq_ne
        have hDp : 1 ≤ DInt p := DInt_pos hhex hne
        have hD_p_nn : 1 ≤ baseInt a b r + shadowVal a b r := by
          dsimp [DInt] at hDp
          rwa [if_neg hne, ha_rfl, hb_rfl, hr_rfl] at hDp
        have hD_q_nn : 1 ≤ baseInt (a + (stepLat r k).1) (b + (stepLat r k).2.1) (stepLat r k).2.2 +
            shadowVal (a + (stepLat r k).1) (b + (stepLat r k).2.1) (stepLat r k).2.2 := by
          dsimp [DInt] at hDq
          rwa [if_neg hq_ne, hstep.1, hstep.2.1, hstep.2.2] at hDq
        dsimp [D, DInt]
        rw [if_neg hq_ne, if_neg hne, hstep.1, hstep.2.1, hstep.2.2, ha_rfl, hb_rfl, hr_rfl]
        rw [hsh_p] at hD_p_nn ⊢
        rw [hcone2] at hD_q_nn ⊢
        omega
    · have hsh_p : shadowVal a b r = 0 := by dsimp [shadowVal]; simp [ha0]
      have hbase_lt : baseInt a b r < 20 := by
        dsimp [DInt] at hge20
        rw [if_neg hne, ha_rfl, hb_rfl, hr_rfl] at hge20
        omega
      have hbox_ab := box20_of_baseInt_lt hv hbase_lt
      have hbox := checkBox_spec pred_small_ane hbox_ab.1 (by omega) hbox_ab.2.2.1 (by omega) r
      have hcond1 : (!validRes r || a == 0 || (a == -1 && b == 0 && r.1 == 52)) = false := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne, ne_eq,
          Bool.and_eq_false_iff]
        refine ⟨⟨hv, ha0⟩, ?_⟩
        by_cases hm : a = -1
        · by_cases hb0 : b = 0
          · right; exact fun h52 => hlat_ne ⟨hm, hb0, h52⟩
          · left; right; exact hb0
        · left; left; exact hm
      have hcond2 : (!(DIntLat a b r < 20)) = false := by
        have hda : DIntLat a b r < 20 := by
          rw [← DInt_fromLat, ← hp]
          omega
        simp [hda]
      rw [if_neg (by rw [hcond1]; decide), if_neg (by rw [hcond2]; decide)] at hbox
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_finRange, true_and] at hbox
      rcases hbox with ⟨k, hdir, hDeq⟩
      refine ⟨p + dirVec k, ?_, ?_⟩
      · rw [opp_adj_iff, hr_rfl]; exact hdir
      · have hstep : aCoord (p + dirVec k) = a + (stepLat r k).1 ∧
            bCoord (p + dirVec k) = b + (stepLat r k).2.1 ∧
            resIdx (p + dirVec k) = (stepLat r k).2.2 := toLat_add_dir p k
        rw [← DInt_fromLat, ← DInt_fromLat, ← hp, ← hstep.1, ← hstep.2.1, ← hstep.2.2, fromLat_toLat] at hDeq
        have hDp : 1 ≤ DInt p := DInt_pos hhex hne
        by_cases hq_ne : p + dirVec k = (-1, 0)
        · rw [hq_ne] at hDeq ⊢
          have h0_dint : DInt (-1, 0) = 0 := by decide
          have h0_d : D (-1, 0) = 0 := by decide
          rw [h0_dint] at hDeq
          rw [h0_d]
          dsimp [D]
          omega
        · have hDq : 1 ≤ DInt (p + dirVec k) := by
            apply DInt_pos
            · rw [isHex_iff, hstep.2.2]
              dsimp [adjDir, validRes] at hdir
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdir
              simp [hdir.1.1.2]
            · exact hq_ne
          dsimp [D]
          omega

lemma edist_eq_D {p : Point} (hhex : ¬ isHexagonCenter p) :
    packingGraph.edist (-1, 0) p = (D p : ℕ∞) := by
  apply le_antisymm
  · suffices h : ∀ n : ℕ, ∀ q : Point, ¬ isHexagonCenter q → D q = n →
        packingGraph.edist (-1, 0) q ≤ (n : ℕ∞) from h (D p) p hhex rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hq_hex hDq
      by_cases hq0 : q = (-1, 0)
      · subst hq0
        rw [SimpleGraph.edist_self]
        exact bot_le
      · obtain ⟨u, hadj, hu_eq⟩ := D_predecessor hq_hex hq0
        have hu_hex : ¬ isHexagonCenter u := by
          dsimp [packingGraph] at hadj
          rw [SimpleGraph.fromRel_adj] at hadj
          rcases hadj.2 with h | h
          · exact h.2.1
          · exact h.2.2.1
        have hDu_lt : D u < n := by omega
        have h1 := ih (D u) hDu_lt u hu_hex rfl
        have h2 : packingGraph.edist u q ≤ (1 : ℕ∞) := by
          simpa using SimpleGraph.edist_le hadj.toWalk
        calc
          packingGraph.edist (-1, 0) q ≤ packingGraph.edist (-1, 0) u + packingGraph.edist u q :=
            SimpleGraph.edist_triangle
          _ ≤ (D u : ℕ∞) + (1 : ℕ∞) := add_le_add h1 h2
          _ = (n : ℕ∞) := by norm_cast; omega
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro d ⟨w, rfl⟩
    have hwalk : ∀ {u v : Point}, ∀ (w : packingGraph.Walk u v), D v ≤ D u + w.length := by
      intro u v w
      induction w with
      | nil => omega
      | cons hadj _ ih =>
        have hstep := D_lipschitz hadj
        simp only [SimpleGraph.Walk.length_cons]
        omega
    have h := hwalk w
    have h0 : D (-1, 0) = 0 := by decide
    rw [h0, zero_add] at h
    exact Nat.cast_le.mpr h

lemma walk_not_hex {q p : Point} (w : packingGraph.Walk q p) (hq : ¬ isHexagonCenter q) :
    ¬ isHexagonCenter p := by
  induction w with
  | nil => exact hq
  | cons hadj _ ih =>
    apply ih
    dsimp [packingGraph] at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact h.2.2.1
    · exact h.2.1

lemma edist_eq_top_of_hex {p : Point} (hhex : isHexagonCenter p) :
    packingGraph.edist (-1, 0) p = ⊤ := by
  apply SimpleGraph.edist_eq_top_of_not_reachable
  rintro ⟨w⟩
  have hnot : ¬ isHexagonCenter (-1, 0) := by
    dsimp [isHexagonCenter]
    norm_num
  exact (walk_not_hex w hnot) hhex

/-!
## Part 6: Finite Evaluation (n = 0..19)
-/

noncomputable def boxFinset (n : ℕ) : Finset Point :=
  ((Finset.Icc (-(n : ℤ) - 18) ((n : ℤ) + 18)) ×ˢ
   (Finset.Icc (-(n : ℤ) - 18) ((n : ℤ) + 18)) ×ˢ
   (Finset.univ : Finset (Fin 56))).image
    (fun t : ℤ × ℤ × Fin 56 => fromLat t.1 t.2.1 t.2.2)

lemma mem_boxFinset_of_D {p : Point} {n : ℕ} (hhex : ¬ isHexagonCenter p) (hD : D p = n) :
    p ∈ boxFinset n := by
  dsimp [boxFinset]
  rw [Finset.mem_image]
  refine ⟨(aCoord p, bCoord p, resIdx p), ?_, fromLat_toLat p⟩
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  by_cases h0 : p = (-1, 0)
  · subst h0
    have : aCoord (-1, 0) = -1 ∧ bCoord (-1, 0) = 0 := by decide
    omega
  · have hpos := DInt_pos hhex h0
    have hDInt : DInt p = ↑n := by dsimp [D] at hD; omega
    have hsh : 0 ≤ shadowVal (aCoord p) (bCoord p) (resIdx p) := by
      dsimp [shadowVal]; split_ifs <;> omega
    have hbase : baseInt (aCoord p) (bCoord p) (resIdx p) ≤ ↑n := by
      dsimp [DInt] at hDInt
      rw [if_neg h0] at hDInt
      omega
    have hb := lat_bounds_of_baseInt hbase
    omega

lemma a_eq_card_box (n : ℕ) :
    a n = ↑((boxFinset n).filter (fun p => validRes (resIdx p) && D p == n)).card := by
  dsimp [a]
  have hset : {p : Point | packingGraph.edist (-1, 0) p = n} =
      ↑((boxFinset n).filter (fun p => validRes (resIdx p) && D p == n)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro he
      by_cases hhex : isHexagonCenter p
      · rw [edist_eq_top_of_hex hhex] at he
        cases he
      · rw [edist_eq_D hhex] at he
        have hDn : D p = n := Nat.cast_injective he
        have hv : validRes (resIdx p) = true := by
          dsimp [validRes]; rw [Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr (mt (isHex_iff p).mpr hhex)
        exact ⟨mem_boxFinset_of_D hhex hDn, hv, hDn⟩
    · rintro ⟨_, hv, hDn⟩
      have hhex : ¬ isHexagonCenter p := by
        rw [isHex_iff]
        dsimp [validRes] at hv
        simp only [Bool.not_eq_true'] at hv
        simp [hv]
      rw [edist_eq_D hhex, hDn]
  rw [hset, Set.ncard_coe_finset]

lemma a_eq_sumRange_19 {n : ℕ} (hn : n ≤ 19) :
    a n =
      ∑ a ∈ Finset.Icc (-2 : ℤ) 2,
        ∑ b ∈ Finset.Icc (-5 : ℤ) 5,
          ∑ r : Fin 56,
            (if validRes r && D (fromLat a b r) == n then (1 : ℤ) else 0) := by
  rw [a_eq_card_box]
  set S1 := (boxFinset n).filter (fun p => validRes (resIdx p) && D p == n)
  set S2 := ((Finset.Icc (-2 : ℤ) 2) ×ˢ (Finset.Icc (-5 : ℤ) 5) ×ˢ (Finset.univ : Finset (Fin 56))).filter
    (fun t : ℤ × ℤ × Fin 56 => validRes t.2.2 && D (fromLat t.1 t.2.1 t.2.2) == n)
  have hcard : S1.card = S2.card := by
    apply Finset.card_bij (fun p _ => (aCoord p, bCoord p, resIdx p))
    · intro p hp
      simp only [S1, S2, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_univ, and_true] at hp ⊢
      rcases hp with ⟨_, hv, hDn⟩
      refine ⟨?_, hv, by rwa [fromLat_toLat]⟩
      by_cases hp0 : p = (-1, 0)
      · subst hp0
        have : aCoord (-1, 0) = -1 ∧ bCoord (-1, 0) = 0 := by decide
        omega
      · have hhex : ¬ isHexagonCenter p := by
          rw [isHex_iff]; dsimp [validRes] at hv; simp only [Bool.not_eq_true'] at hv; simp [hv]
        have hpos := DInt_pos hhex hp0
        have hDInt : DInt p = ↑n := by dsimp [D] at hDn; omega
        have hsh : 0 ≤ shadowVal (aCoord p) (bCoord p) (resIdx p) := by
          dsimp [shadowVal]; split_ifs <;> omega
        have hbase : baseInt (aCoord p) (bCoord p) (resIdx p) < 20 := by
          dsimp [DInt] at hDInt; rw [if_neg hp0] at hDInt; omega
        have hb := box20_of_baseInt_lt hv hbase
        omega
    · intro p₁ _ p₂ _ heq
      have ha := congrArg Prod.fst heq
      have hb := congrArg (fun x => x.2.1) heq
      have hr := congrArg (fun x => x.2.2) heq
      dsimp only at ha hb hr
      rw [← fromLat_toLat p₁, ← fromLat_toLat p₂, ha, hb, hr]
    · intro t ht
      simp only [S1, S2, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_univ, and_true] at ht ⊢
      rcases ht with ⟨_, hv, hDn⟩
      refine ⟨fromLat t.1 t.2.1 t.2.2, ⟨?_, ?_, ?_⟩, ?_⟩
      · have hhex : ¬ isHexagonCenter (fromLat t.1 t.2.1 t.2.2) := by
          rw [isHex_iff, resIdx_fromLat]
          dsimp [validRes] at hv; simp only [Bool.not_eq_true'] at hv; simp [hv]
        exact mem_boxFinset_of_D hhex hDn
      · rw [resIdx_fromLat]; exact hv
      · exact hDn
      · exact Prod.ext (aCoord_fromLat _ _ _) (Prod.ext (bCoord_fromLat _ _ _) (resIdx_fromLat _ _ _))
  rw [hcard]
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]

def countRes (a b : ℤ) (n : ℕ) : ℤ :=
  (List.finRange 56).foldl (fun acc r =>
    if validRes r && (DIntLat a b r).toNat == n then acc + 1 else acc) 0

lemma countRes_eq (a b : ℤ) (n : ℕ) :
    (∑ r : Fin 56, (if validRes r && D (fromLat a b r) == n then (1 : ℤ) else 0)) =
      countRes a b n := by
  have hD_eq : ∀ r : Fin 56, D (fromLat a b r) = (DIntLat a b r).toNat := by
    intro r
    dsimp [D]
    rw [DInt_fromLat]
  simp_rw [hD_eq]
  dsimp [countRes]
  have hfold : ∀ (l : List (Fin 56)) (init : ℤ),
      l.foldl (fun acc r => if validRes r && (DIntLat a b r).toNat == n then acc + 1 else acc) init =
      init + (l.map (fun r => if validRes r && (DIntLat a b r).toNat == n then (1 : ℤ) else 0)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      split_ifs <;> omega
  rw [hfold, zero_add]
  have hu : (Finset.univ : Finset (Fin 56)) = (List.finRange 56).toFinset := by
    ext x; simp
  rw [hu]
  exact List.sum_toFinset _ (List.nodup_finRange 56)

def sumNatRange (lo : ℤ) (k : ℕ) (f : ℤ → ℤ) : ℤ :=
  match k with
  | 0 => 0
  | k + 1 => f lo + sumNatRange (lo + 1) k f

lemma sum_Icc_eq_sumNatRange (lo : ℤ) (k : ℕ) (f : ℤ → ℤ) :
    ∑ x ∈ Finset.Icc lo (lo + ↑k - 1), f x = sumNatRange lo k f := by
  induction k generalizing lo with
  | zero =>
    have : lo + ↑(0 : ℕ) - 1 < lo := by omega
    rw [Finset.Icc_eq_empty_of_lt this, Finset.sum_empty]
    rfl
  | succ k ih =>
    have hsplit : Finset.Icc lo (lo + ↑(k + 1) - 1) =
        insert lo (Finset.Icc (lo + 1) ((lo + 1) + ↑k - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : lo ∉ Finset.Icc (lo + 1) ((lo + 1) + ↑k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, ih (lo + 1)]
    rfl

def fastCount19 (n : ℕ) : ℤ :=
  sumNatRange (-2) 5 (fun a => sumNatRange (-5) 11 (fun b => countRes a b n))

lemma a_eq_fastCount19 {n : ℕ} (hn : n ≤ 19) : a n = fastCount19 n := by
  rw [a_eq_sumRange_19 hn]
  simp_rw [countRes_eq]
  have hinner : ∀ x : ℤ, ∑ b ∈ Finset.Icc (-5 : ℤ) 5, countRes x b n =
      sumNatRange (-5) 11 (fun b => countRes x b n) := by
    intro x
    have h := sum_Icc_eq_sumNatRange (-5) 11 (fun b => countRes x b n)
    norm_num at h
    exact h
  simp_rw [hinner]
  have h := sum_Icc_eq_sumNatRange (-2) 5 (fun a => sumNatRange (-5) 11 (fun b => countRes a b n))
  norm_num at h
  exact h

def init0_19 (idx : ℕ) : ℤ :=
  match idx with
  | 0 => 1
  | 1 => 4
  | 2 => 8
  | 3 => 12
  | 4 => 13
  | 5 => 17
  | 6 => 23
  | 7 => 28
  | 8 => 32
  | 9 => 35
  | 10 => 37
  | 11 => 42
  | 12 => 48
  | 13 => 52
  | 14 => 53
  | 15 => 57
  | 16 => 62
  | 17 => 69
  | 18 => 72
  | 19 => 74
  | _ => 0

lemma fastCount19_eq_init :
    ∀ n : Fin 20, fastCount19 n.1 = init0_19 n.1 := by
  decide +kernel

lemma a_lt20 {n : ℕ} (hn : n ≤ 19) : a n = init0_19 n := by
  rw [a_eq_fastCount19 hn]
  exact fastCount19_eq_init ⟨n, by omega⟩

/-!
## Part 7: Sector Decomposition & Quasi-Polynomial Recurrence (n ≥ 20)
-/

def p2CertRow (idx : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  match idx with
  | 0 => [(1, 0, 0, 0), (1, 0, 0, 0), (16, 0, 31, 3), (4, 4, 13, 1), (2, 1, 5, 2), (2, 6, 9, 1), (1, 0, 0, 2), (2, 8, 7, 1), (2, 7, 4, 1), (4, 12, 5, 1), (10, 19, 2, 1), (1, 0, 0, 0)]
  | 1 => [(1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (4, 2, 8, 1), (4, 14, 20, 1), (2, 10, 12, 1), (2, 16, 16, 1), (1, 0, 0, 2), (2, 18, 14, 1), (1, 4, 2, 1), (4, 22, 12, 1), (1, 4, 2, 0)]
  | 2 => [(6, 13, 3, 0), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (16, 0, 31, 3), (4, 4, 13, 1), (2, 1, 5, 2), (2, 6, 9, 1), (1, 0, 0, 2), (2, 8, 7, 1), (2, 7, 4, 1), (3, 11, 6, 0)]
  | 3 => [(4, 22, 12, 1), (1, 4, 2, 0), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (4, 2, 8, 1), (4, 14, 20, 1), (2, 10, 12, 1), (2, 16, 16, 1), (1, 0, 0, 2), (2, 18, 14, 1), (1, 4, 2, 1)]
  | 4 => [(2, 7, 4, 1), (4, 12, 5, 1), (6, 13, 3, 0), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (2, 1, 5, 0), (3, 5, 12, 0), (2, 1, 5, 2), (2, 6, 9, 1), (1, 0, 0, 2), (2, 8, 7, 1)]
  | 5 => [(3, 18, 13, 3), (1, 4, 2, 1), (5, 23, 11, 2), (8, 14, 0, 3), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (4, 2, 8, 1), (5, 13, 21, 2), (3, 6, 10, 3), (3, 15, 16, 3), (1, 0, 0, 2)]
  | 6 => [(1, 0, 0, 2), (2, 8, 7, 1), (2, 7, 4, 1), (3, 11, 6, 0), (6, 13, 3, 0), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (16, 0, 31, 3), (4, 4, 13, 1), (2, 1, 5, 2), (2, 6, 9, 1)]
  | 7 => [(2, 16, 16, 1), (1, 0, 0, 2), (2, 18, 14, 1), (1, 4, 2, 1), (3, 21, 13, 0), (1, 4, 2, 0), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (4, 2, 8, 1), (4, 14, 20, 1), (2, 10, 12, 1)]
  | 8 => [(2, 1, 5, 2), (2, 6, 9, 1), (1, 0, 0, 2), (2, 8, 7, 1), (2, 7, 4, 1), (4, 12, 5, 1), (10, 19, 2, 1), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (16, 0, 31, 3), (4, 4, 13, 1)]
  | 9 => [(5, 13, 21, 2), (2, 10, 12, 1), (2, 16, 16, 1), (1, 0, 0, 2), (2, 18, 14, 1), (1, 4, 2, 1), (4, 22, 12, 1), (1, 4, 2, 0), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (4, 2, 8, 1)]
  | 10 => [(16, 0, 31, 3), (4, 4, 13, 1), (2, 1, 5, 2), (2, 6, 9, 1), (1, 0, 0, 2), (2, 8, 7, 1), (2, 7, 4, 1), (3, 11, 6, 0), (6, 13, 3, 0), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0)]
  | 11 => [(1, 0, 0, 0), (4, 2, 8, 1), (4, 14, 20, 1), (2, 10, 12, 1), (2, 16, 16, 1), (1, 0, 0, 2), (2, 18, 14, 1), (1, 4, 2, 1), (4, 22, 12, 1), (1, 4, 2, 0), (1, 0, 0, 0), (1, 0, 0, 0)]
  | _ => []

def p2Cert (i0 k : Fin 12) : ℕ × ℕ × ℕ × ℕ :=
  listAt (1, 0, 0, 0) k.1 (p2CertRow i0.1)

def inSector (r : Fin 56) (i : Fin 12) (a b : ℤ) : Prop :=
  let k1 := modPrev i
  let k2 := modNext i
  (if k1 < i then formVal a b r k1 + 1 ≤ formVal a b r i else formVal a b r k1 ≤ formVal a b r i) ∧
  (if k2 < i then formVal a b r k2 + 1 ≤ formVal a b r i else formVal a b r k2 ≤ formVal a b r i)

def p2CertOk (r : Fin 56) (i0 k : Fin 12) : Bool :=
  if !validRes r then true
  else if k == i0 || k == modPrev i0 || k == modNext i0 then true
  else
    let cert := p2Cert i0 k
    let m : ℤ := cert.1
    let w1 : ℤ := cert.2.1
    let w2 : ℤ := cert.2.2.1
    let w0 : ℤ := cert.2.2.2
    let k1 := modPrev i0
    let k2 := modNext i0
    let fx0 := (linearForms i0).1
    let fy0 := (linearForms i0).2
    let fxk := (linearForms k).1
    let fyk := (linearForms k).2
    let fx1 := (linearForms k1).1
    let fy1 := (linearForms k1).2
    let fx2 := (linearForms k2).1
    let fy2 := (linearForms k2).2
    let sk : ℤ := if k < i0 then 1 else 0
    let s1 : ℤ := if k1 < i0 then 1 else 0
    let s2 : ℤ := if k2 < i0 then 1 else 0
    let c0 := cVal r i0
    let ck := cVal r k
    let c1 := cVal r k1
    let c2 := cVal r k2
    decide (0 < m ∧
      m * (fx0 - fxk) = w1 * (fx0 - fx1) + w2 * (fx0 - fx2) + w0 * fx0 ∧
      m * (fy0 - fyk) = w1 * (fy0 - fy1) + w2 * (fy0 - fy2) + w0 * fy0 ∧
      w1 * (c0 - c1 - s1) + w2 * (c0 - c2 - s2) ≤ m * (c0 - ck - sk) + w0 * (20 - c0))

lemma p2_all_ok :
    ∀ r : Fin 56, ∀ i0 k : Fin 12, p2CertOk r i0 k = true := by
  decide

lemma form_linear_comb2 {a b fx0 fy0 fxj fyj fx1 fy1 fx2 fy2 c0 cj c1 c2 s1 s2 m w1 w2 w0 : ℤ}
    (hx : m * (fx0 - fxj) = w1 * (fx0 - fx1) + w2 * (fx0 - fx2) + w0 * fx0)
    (hy : m * (fy0 - fyj) = w1 * (fy0 - fy1) + w2 * (fy0 - fy2) + w0 * fy0) :
    let f0 := fx0 * a + fy0 * b + c0
    let fj := fxj * a + fyj * b + cj
    let f1 := fx1 * a + fy1 * b + c1
    let f2 := fx2 * a + fy2 * b + c2
    m * (f0 - fj) = w1 * (f0 - f1 - s1) + w2 * (f0 - f2 - s2) + w0 * (f0 - 20) +
      (m * (c0 - cj) - w1 * (c0 - c1 - s1) - w2 * (c0 - c2 - s2) + w0 * (20 - c0)) := by
  dsimp only
  linear_combination a * hx + b * hy

lemma p2_step_bound {c0 ck c1 c2 sk f0 f1 f2 fk : ℤ} {m w1 w2 w0 s1 s2 : ℤ}
    (hm : 0 < m) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw0 : 0 ≤ w0)
    (hf0 : 20 ≤ f0) (hk1 : 0 ≤ f0 - f1 - s1) (hk2 : 0 ≤ f0 - f2 - s2)
    (hid : m * (f0 - fk) = w1 * (f0 - f1 - s1) + w2 * (f0 - f2 - s2) + w0 * (f0 - 20) +
      (m * (c0 - ck) - w1 * (c0 - c1 - s1) - w2 * (c0 - c2 - s2) + w0 * (20 - c0)))
    (hc : w1 * (c0 - c1 - s1) + w2 * (c0 - c2 - s2) ≤ m * (c0 - ck - sk) + w0 * (20 - c0)) :
    sk ≤ f0 - fk := by
  have hcomb : 0 ≤ w1 * (f0 - f1 - s1) + w2 * (f0 - f2 - s2) + w0 * (f0 - 20) := by
    nlinarith
  have hmul : m * sk ≤ m * (f0 - fk) := by linarith
  nlinarith

lemma inSector_iff_firstMax {a b : ℤ} {r : Fin 56} (hv : validRes r = true) {i : Fin 12}
    (h20 : 20 ≤ formVal a b r i) :
    inSector r i a b ↔ firstMax a b r = i := by
  constructor
  · intro hsec
    have hge : ∀ k : Fin 12, formVal a b r k + (if k < i then 1 else 0) ≤ formVal a b r i := by
      intro k
      by_cases hki : k = i
      · subst hki; simp
      by_cases hk1 : k = modPrev i
      · subst hk1; have := hsec.1; split_ifs at this ⊢ <;> omega
      by_cases hk2 : k = modNext i
      · subst hk2; have := hsec.2; split_ifs at this ⊢ <;> omega
      have hok := p2_all_ok r i k
      dsimp only [p2CertOk] at hok
      have hne_k : (k == i || k == modPrev i || k == modNext i) = false := by
        simp [hki, hk1, hk2]
      rw [if_neg (by simp [hv]), if_neg (by rw [hne_k]; decide)] at hok
      simp only [decide_eq_true_eq] at hok
      rcases hok with ⟨hm_pos, hmx, hmy, hc_ineq⟩
      set cert := p2Cert i k
      set m : ℤ := ↑cert.1
      set w1 : ℤ := ↑cert.2.1
      set w2 : ℤ := ↑cert.2.2.1
      set w0 : ℤ := ↑cert.2.2.2
      set k1 := modPrev i
      set k2 := modNext i
      set s1 : ℤ := if k1 < i then 1 else 0
      set s2 : ℤ := if k2 < i then 1 else 0
      set sk : ℤ := if k < i then 1 else 0
      have hsec1 := hsec.1
      have hsec2 := hsec.2
      have h1 : 0 ≤ formVal a b r i - formVal a b r k1 - s1 := by
        dsimp only [k1, s1] at hsec1 ⊢; split_ifs at hsec1 ⊢ <;> omega
      have h2 : 0 ≤ formVal a b r i - formVal a b r k2 - s2 := by
        dsimp only [k2, s2] at hsec2 ⊢; split_ifs at hsec2 ⊢ <;> omega
      have hid := form_linear_comb2 (a := a) (b := b) (c0 := cVal r i) (cj := cVal r k)
        (c1 := cVal r k1) (c2 := cVal r k2) (s1 := s1) (s2 := s2) hmx hmy
      have hle : sk ≤ formVal a b r i - formVal a b r k :=
        p2_step_bound hm_pos (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (Int.natCast_nonneg _) h20 h1 h2 hid hc_ineq
      dsimp only [sk] at hle
      omega
    have hbase_eq : baseInt a b r = formVal a b r i := by
      apply le_antisymm
      · obtain ⟨k, hk⟩ := exists_formVal_eq_baseInt a b r
        rw [← hk]
        have := hge k
        split_ifs at this <;> omega
      · exact formVal_le_baseInt a b r i
    have hfm := firstMax_spec a b r
    have hfm1 := hfm.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hge (firstMax a b r)
      rw [if_pos hlt, hfm1, hbase_eq] at this
      omega
    · have := hfm.2 i hgt
      rw [hbase_eq] at this
      omega
  · rintro rfl
    have hfm := firstMax_spec a b r
    have hfm1 := hfm.1
    dsimp [inSector]
    constructor <;> split_ifs with h
    · have := hfm.2 _ h; omega
    · have := formVal_le_baseInt a b r (modPrev (firstMax a b r)); omega
    · have := hfm.2 _ h; omega
    · have := formVal_le_baseInt a b r (modNext (firstMax a b r)); omega

def sectorParam (i : Fin 12) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  if i.1 == 0 then (2, -1, 3, 3, -8, 1)
  else if i.1 == 1 then (4, 0, 1, 1, -4, 1)
  else if i.1 == 2 then (1, 0, 1, 1, -13, 1)
  else if i.1 == 3 then (2, 0, 1, -1, 3, -1)
  else if i.1 == 4 then (1, -2, 5, 1, -3, -1)
  else if i.1 == 5 then (2, 1, -3, -2, 5, 1)
  else if i.1 == 6 then (2, 1, 3, -3, -8, -1)
  else if i.1 == 7 then (4, 0, 1, -1, -4, -1)
  else if i.1 == 8 then (1, 0, 1, -1, -13, -1)
  else if i.1 == 9 then (2, 0, 1, 1, 3, 1)
  else if i.1 == 10 then (1, 2, 5, -1, -3, 1)
  else (2, -1, -3, 2, 5, -1)

def secLoHi (r : Fin 56) (i : Fin 12) (n : ℤ) : ℤ × ℤ :=
  let sp := sectorParam i
  let g := sp.1
  let aq := sp.2.1
  let atc := sp.2.2.1
  let bq := sp.2.2.2.1
  let bt := sp.2.2.2.2.1
  let q := (n - cVal r i) / g
  let bound (j : Fin 12) : ℤ × ℤ :=
    let fxj := (linearForms j).1
    let fyj := (linearForms j).2
    let ct := fxj * atc + fyj * bt
    let sj : ℤ := if j < i then 1 else 0
    let rhs := n - sj - cVal r j - (fxj * aq + fyj * bq) * q
    (ct, rhs)
  let b1 := bound (modPrev i)
  let b2 := bound (modNext i)
  let lo := if b1.1 < 0 then (-b1.1 - 1 - b1.2) / (-b1.1) else (-b2.1 - 1 - b2.2) / (-b2.1)
  let hi := if 0 < b1.1 then b1.2 / b1.1 else b2.2 / b2.1
  (lo, hi)

def sectorTerm (r : Fin 56) (i : Fin 12) (n : ℤ) : ℤ :=
  let g := (sectorParam i).1
  if (n - cVal r i) % g = 0 then
    let lh := secLoHi r i n
    max 0 (lh.2 - lh.1 + 1)
  else 0

def shadOutCount (n : ℤ) : ℤ :=
  (List.finRange 56).foldl (fun acc r =>
    if shadPosRes r && ((n - cVal r 0) % 6 == 0) then acc + 1 else acc) 0

def shadInCount (n : ℤ) : ℤ :=
  (List.finRange 56).foldl (fun acc r =>
    if shadPosRes r && ((n - 1 - cVal r 0) % 6 == 0) then acc + 1 else acc) 0

def sectorCount (n : ℤ) : ℤ :=
  (∑ r : Fin 56, if validRes r then ∑ i : Fin 12, sectorTerm r i n else 0) -
    shadOutCount n + shadInCount n

lemma sectorParam_ok (i : Fin 12) :
    let sp := sectorParam i
    let fx := (linearForms i).1
    let fy := (linearForms i).2
    let ct1 := (linearForms (modPrev i)).1 * sp.2.2.1 + (linearForms (modPrev i)).2 * sp.2.2.2.2.1
    let ct2 := (linearForms (modNext i)).1 * sp.2.2.1 + (linearForms (modNext i)).2 * sp.2.2.2.2.1
    0 < sp.1 ∧ sp.1 ∣ 96 ∧
    fx * sp.2.1 + fy * sp.2.2.2.1 = sp.1 ∧
    fx * sp.2.2.1 + fy * sp.2.2.2.2.1 = 0 ∧
    (sp.2.2.2.1 * sp.2.2.1 - sp.2.1 * sp.2.2.2.2.1) * sp.2.2.2.2.2 = 1 ∧
    ((ct1 < 0 ∧ 0 < ct2) ∨ (0 < ct1 ∧ ct2 < 0)) := by
  fin_cases i <;> decide

lemma sector_bij_equiv (r : Fin 56) (i : Fin 12) (n : ℤ) (a b : ℤ) :
    (formVal a b r i = n ∧ inSector r i a b) ↔
      ((n - cVal r i) % (sectorParam i).1 = 0 ∧
       let sp := sectorParam i
       let q := (n - cVal r i) / sp.1
       let t := sp.2.2.2.2.2 * (sp.2.2.2.1 * a - sp.2.1 * b)
       a = sp.2.1 * q + sp.2.2.1 * t ∧
       b = sp.2.2.2.1 * q + sp.2.2.2.2.1 * t ∧
       (secLoHi r i n).1 ≤ t ∧ t ≤ (secLoHi r i n).2) := by
  set sp := sectorParam i
  set g := sp.1
  set aq := sp.2.1
  set atc := sp.2.2.1
  set bq := sp.2.2.2.1
  set bt := sp.2.2.2.2.1
  set det := sp.2.2.2.2.2
  have hpok := sectorParam_ok i
  dsimp only at hpok
  have ha_eq : ∀ q t : ℤ,
      ((linearForms i).1 * (aq * q + atc * t) + (linearForms i).2 * (bq * q + bt * t) = g * q) := by
    intro q t
    calc
      (linearForms i).1 * (aq * q + atc * t) + (linearForms i).2 * (bq * q + bt * t)
          = ((linearForms i).1 * aq + (linearForms i).2 * bq) * q +
            ((linearForms i).1 * atc + (linearForms i).2 * bt) * t := by ring
      _ = g * q + 0 * t := by rw [hpok.2.2.1, hpok.2.2.2.1]
      _ = g * q := by ring
  have hinv : ∀ a b q t : ℤ,
      (linearForms i).1 * a + (linearForms i).2 * b = g * q →
      t = det * (bq * a - aq * b) →
      a = aq * q + atc * t ∧ b = bq * q + bt * t := by
    intro a' b' q' t' hlin ht
    dsimp only [sp, g, aq, atc, bq, bt, det] at hlin ht ⊢
    fin_cases i <;> simp [linearForms, sectorParam] at hlin ht ⊢ <;> omega
  have hiff : ∀ a b q t n0 : ℤ, ∀ j : Fin 12,
      a = aq * q + atc * t → b = bq * q + bt * t →
      ((if j < i then formVal a b r j + 1 ≤ n0 else formVal a b r j ≤ n0) ↔
        ((linearForms j).1 * atc + (linearForms j).2 * bt) * t ≤
          n0 - (if j < i then (1 : ℤ) else 0) - cVal r j - ((linearForms j).1 * aq + (linearForms j).2 * bq) * q) := by
    intro a' b' q' t' n0 j ha' hb'
    dsimp [formVal]
    rw [ha', hb']
    have heq : (linearForms j).1 * (aq * q' + atc * t') + (linearForms j).2 * (bq * q' + bt * t') =
        ((linearForms j).1 * aq + (linearForms j).2 * bq) * q' +
        ((linearForms j).1 * atc + (linearForms j).2 * bt) * t' := by ring
    rw [heq]
    split_ifs <;> constructor <;> intro h <;> omega
  constructor
  · rintro ⟨hform, hsec⟩
    have hlin : (linearForms i).1 * a + (linearForms i).2 * b = n - cVal r i := by
      dsimp [formVal] at hform; omega
    have hmod : (n - cVal r i) % g = 0 := by
      rw [← hlin]
      have hdiv : g ∣ (linearForms i).1 * a + (linearForms i).2 * b := by
        dsimp only [g, sp]
        fin_cases i <;> [exact ⟨8*a + 3*b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨4*a + b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨13*a + b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨3*a - b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨-3*a - 5*b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨-5*a - 3*b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨-8*a - 3*b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨-4*a - b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨-13*a - b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨-3*a + b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨3*a + 5*b, by simp [linearForms, sectorParam]; try ring⟩;
          exact ⟨5*a + 3*b, by simp [linearForms, sectorParam]; try ring⟩]
      exact Int.dvd_iff_emod_eq_zero.mp hdiv
    refine ⟨hmod, ?_⟩
    set q := (n - cVal r i) / g
    set t := det * (bq * a - aq * b)
    have hgq : g * q = n - cVal r i := by
      have := Int.mul_ediv_add_emod (n - cVal r i) g
      rw [hmod, add_zero] at this; exact this
    have hab := hinv a b q t (by rw [hlin, hgq]) rfl
    refine ⟨hab.1, hab.2, ?_⟩
    have hbound : ∀ (j : Fin 12),
        let fxj := (linearForms j).1
        let fyj := (linearForms j).2
        let ct := fxj * atc + fyj * bt
        let sj : ℤ := if j < i then 1 else 0
        let rhs := n - sj - cVal r j - (fxj * aq + fyj * bq) * q
        (if j < i then formVal a b r j + 1 ≤ formVal a b r i else formVal a b r j ≤ formVal a b r i) ↔
          ct * t ≤ rhs := by
      intro j
      rw [hform]
      exact hiff a b q t n j hab.1 hab.2
    have hp1 := (hbound (modPrev i)).mp hsec.1
    have hp2 := (hbound (modNext i)).mp hsec.2
    dsimp only [sp, g, aq, atc, bq, bt, det, q, t] at hp1 hp2
    dsimp [secLoHi]
    have hneg_mul : ∀ x y rhs : ℤ, x * y ≤ rhs → -x - 1 - rhs < y * (-x) + (-x) := fun x y rhs h => by nlinarith
    have hpos_mul : ∀ x y rhs : ℤ, x * y ≤ rhs → y * x ≤ rhs := fun x y rhs h => by nlinarith
    have hpok_ct := hpok.2.2.2.2.2
    rcases hpok_ct with ⟨hct1, hct2⟩ | ⟨hct1, hct2⟩
    · rw [if_pos hct1, if_neg (lt_asymm hct1)]
      have hpos2 : 0 < (linearForms (modNext i)).1 * (sectorParam i).2.2.1 +
          (linearForms (modNext i)).2 * (sectorParam i).2.2.2.2.1 := hct2
      have hpos1 : 0 < -((linearForms (modPrev i)).1 * (sectorParam i).2.2.1 +
          (linearForms (modPrev i)).2 * (sectorParam i).2.2.2.2.1) := by omega
      constructor
      · rw [Int.ediv_le_iff_le_mul hpos1]; exact hneg_mul _ _ _ hp1
      · rw [Int.le_ediv_iff_mul_le hpos2]; exact hpos_mul _ _ _ hp2
    · rw [if_neg (lt_asymm hct1), if_pos hct1]
      have hpos1 : 0 < (linearForms (modPrev i)).1 * (sectorParam i).2.2.1 +
          (linearForms (modPrev i)).2 * (sectorParam i).2.2.2.2.1 := hct1
      have hpos2 : 0 < -((linearForms (modNext i)).1 * (sectorParam i).2.2.1 +
          (linearForms (modNext i)).2 * (sectorParam i).2.2.2.2.1) := by omega
      constructor
      · rw [Int.ediv_le_iff_le_mul hpos2]; exact hneg_mul _ _ _ hp2
      · rw [Int.le_ediv_iff_mul_le hpos1]; exact hpos_mul _ _ _ hp1
  · rintro ⟨hmod, ha, hb, hlo, hhi⟩
    set q := (n - cVal r i) / g
    set t := det * (bq * a - aq * b)
    have hgq : g * q = n - cVal r i := by
      have := Int.mul_ediv_add_emod (n - cVal r i) g
      rw [hmod, add_zero] at this; exact this
    have hform : formVal a b r i = n := by
      dsimp [formVal]; rw [ha, hb, ha_eq q t, hgq]; omega
    have ha' : a = aq * q + atc * t := ha
    have hb' : b = bq * q + bt * t := hb
    have hbound : ∀ (j : Fin 12),
        let fxj := (linearForms j).1
        let fyj := (linearForms j).2
        let ct := fxj * atc + fyj * bt
        let sj : ℤ := if j < i then 1 else 0
        let rhs := n - sj - cVal r j - (fxj * aq + fyj * bq) * q
        ct * t ≤ rhs →
          (if j < i then formVal a b r j + 1 ≤ formVal a b r i else formVal a b r j ≤ formVal a b r i) := by
      intro j fxj fyj ct sj rhs hle
      rw [hform]
      exact (hiff a b q t n j ha' hb').mpr hle
    dsimp [secLoHi] at hlo hhi
    dsimp [inSector]
    have hneg_mul_rev : ∀ x y rhs : ℤ, -x - 1 - rhs < y * (-x) + (-x) → x * y ≤ rhs := fun x y rhs h => by nlinarith
    have hpos_mul_rev : ∀ x y rhs : ℤ, y * x ≤ rhs → x * y ≤ rhs := fun x y rhs h => by nlinarith
    have hpok_ct := hpok.2.2.2.2.2
    rcases hpok_ct with ⟨hct1, hct2⟩ | ⟨hct1, hct2⟩
    · rw [if_pos hct1] at hlo
      rw [if_neg (lt_asymm hct1)] at hhi
      have hpos2 : 0 < (linearForms (modNext i)).1 * (sectorParam i).2.2.1 +
          (linearForms (modNext i)).2 * (sectorParam i).2.2.2.2.1 := hct2
      have hpos1 : 0 < -((linearForms (modPrev i)).1 * (sectorParam i).2.2.1 +
          (linearForms (modPrev i)).2 * (sectorParam i).2.2.2.2.1) := by omega
      rw [Int.ediv_le_iff_le_mul hpos1] at hlo
      rw [Int.le_ediv_iff_mul_le hpos2] at hhi
      exact ⟨hform, hbound (modPrev i) (by dsimp only [sp, g, aq, atc, bq, bt, det, q, t]; exact hneg_mul_rev _ _ _ hlo),
        hbound (modNext i) (by dsimp only [sp, g, aq, atc, bq, bt, det, q, t]; exact hpos_mul_rev _ _ _ hhi)⟩
    · rw [if_neg (lt_asymm hct1)] at hlo
      rw [if_pos hct1] at hhi
      have hpos1 : 0 < (linearForms (modPrev i)).1 * (sectorParam i).2.2.1 +
          (linearForms (modPrev i)).2 * (sectorParam i).2.2.2.2.1 := hct1
      have hpos2 : 0 < -((linearForms (modNext i)).1 * (sectorParam i).2.2.1 +
          (linearForms (modNext i)).2 * (sectorParam i).2.2.2.2.1) := by omega
      rw [Int.ediv_le_iff_le_mul hpos2] at hlo
      rw [Int.le_ediv_iff_mul_le hpos1] at hhi
      exact ⟨hform, hbound (modPrev i) (by dsimp only [sp, g, aq, atc, bq, bt, det, q, t]; exact hpos_mul_rev _ _ _ hhi),
        hbound (modNext i) (by dsimp only [sp, g, aq, atc, bq, bt, det, q, t]; exact hneg_mul_rev _ _ _ hlo)⟩

lemma toT_fromT (i : Fin 12) (q t : ℤ) :
    let sp := sectorParam i
    sp.2.2.2.2.2 * (sp.2.2.2.1 * (sp.2.1 * q + sp.2.2.1 * t) - sp.2.1 * (sp.2.2.2.1 * q + sp.2.2.2.2.1 * t)) = t := by
  fin_cases i <;> simp [sectorParam] <;> ring

lemma shad_b2_firstMax :
    ∀ r : Fin 56, shadPosRes r = true →
      ∀ b ≥ (2 : ℤ), firstMax 0 b r = 0 ∧ 13 ≤ formVal 0 b r 0 := by
  intro r hr b hb
  have hcheck : ∀ r : Fin 56, shadPosRes r = true →
      (∀ i : Fin 12, formVal 0 2 r i ≤ formVal 0 2 r 0) ∧ 13 ≤ formVal 0 2 r 0 := by
    decide
  have h2 := hcheck r hr
  have hfm : firstMax 0 b r = 0 := by
    have h0 : formVal 0 b r 0 = baseInt 0 b r := by
      apply le_antisymm (formVal_le_baseInt 0 b r 0)
      obtain ⟨i, hi⟩ := exists_formVal_eq_baseInt 0 b r
      rw [← hi]
      have hfy : (linearForms i).2 ≤ 6 := by fin_cases i <;> decide
      have h2i := h2.1 i
      have h0y : (linearForms 0).2 = 6 := by decide
      dsimp [formVal] at h2i ⊢
      simp only [mul_zero, zero_add] at h2i ⊢
      rw [h0y] at h2i ⊢
      nlinarith
    have hfm_spec := firstMax_spec 0 b r
    by_contra hne
    have hpos : 0 < firstMax 0 b r := Fin.pos_iff_ne_zero.mpr hne
    have hlt := hfm_spec.2 0 hpos
    omega
  refine ⟨hfm, ?_⟩
  have := h2.2
  simp [formVal, linearForms] at this ⊢
  omega

lemma shad_cVal0_le7 (r : Fin 56) (hr : shadPosRes r = true) : cVal r 0 ≤ 7 := by
  revert r hr
  decide

lemma shad_out_ge20_b2 {n : ℤ} (hn : 20 ≤ n) {r : Fin 56} (hr : shadPosRes r = true) {b : ℤ}
    (hb : 6 * b + cVal r 0 = n) : 2 ≤ b := by
  have hc : cVal r 0 ≤ 7 := shad_cVal0_le7 r hr
  omega

lemma shad_in_ge20_b2 {n : ℤ} (hn : 20 ≤ n) {r : Fin 56} (hr : shadPosRes r = true) {b : ℤ}
    (hb : 6 * b + cVal r 0 + 1 = n) : 2 ≤ b := by
  have hc : cVal r 0 ≤ 7 := shad_cVal0_le7 r hr
  omega

lemma shad_lt20_bound :
    ∀ r : Fin 56, shadPosRes r = true →
      baseInt 0 0 r < 20 ∧ DInt (fromLat 0 0 r) < 20 ∧
      baseInt 0 1 r < 20 ∧ DInt (fromLat 0 1 r) < 20 := by
  decide

lemma shad_valid : ∀ r : Fin 56, shadPosRes r = true → validRes r = true := by
  decide

lemma card_finset_eq_of_equiv {α β : Type*} (s : Finset α) (t : Finset β) (e : s ≃ t) :
    s.card = t.card := by
  rw [← Fintype.card_coe s, ← Fintype.card_coe t]
  exact Fintype.card_congr e

lemma a_eq_sectorCount {n : ℕ} (hn : 20 ≤ n) : a n = sectorCount ↑n := by
  rw [a_eq_card_box]
  set B := boxFinset n
  have hB_mem : ∀ a b : ℤ, ∀ r : Fin 56, validRes r = true →
      (baseInt a b r = ↑n ∨ D (fromLat a b r) = n) → fromLat a b r ∈ B := by
    intro a b r hv hcond
    rcases hcond with hbase | hD
    · dsimp [B, boxFinset]
      rw [Finset.mem_image]
      refine ⟨(a, b, r), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      have hbd := lat_bounds_of_baseInt (le_of_eq hbase)
      omega
    · apply mem_boxFinset_of_D
      · rw [isHex_iff, resIdx_fromLat]
        dsimp [validRes] at hv; simp only [Bool.not_eq_true'] at hv; simp [hv]
      · exact hD
  set S_D := B.filter (fun p => validRes (resIdx p) && D p == n)
  set S_base := B.filter (fun p => validRes (resIdx p) && decide (baseInt (aCoord p) (bCoord p) (resIdx p) = ↑n))
  set S_out := (Finset.univ : Finset (Fin 56)).filter (fun r => shadPosRes r && ((↑n - cVal r 0) % 6 == 0))
  set S_in := (Finset.univ : Finset (Fin 56)).filter (fun r => shadPosRes r && ((↑n - 1 - cVal r 0) % 6 == 0))
  have hS_out_card : (S_out.card : ℤ) = shadOutCount ↑n := by
    rw [Finset.card_filter]; push_cast; dsimp [shadOutCount]
    have hfold : ∀ (l : List (Fin 56)) (init : ℤ),
        l.foldl (fun acc r => if shadPosRes r && ((↑n - cVal r 0) % 6 == 0) then acc + 1 else acc) init =
        init + (l.map (fun r => if shadPosRes r && ((↑n - cVal r 0) % 6 == 0) then (1 : ℤ) else 0)).sum := by
      intro l; induction l with
      | nil => intro init; simp
      | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; split_ifs <;> omega
    have hu : (Finset.univ : Finset (Fin 56)) = (List.finRange 56).toFinset := by ext x; simp
    rw [hfold, zero_add, hu, List.sum_toFinset _ (List.nodup_finRange 56)]
  have hS_in_card : (S_in.card : ℤ) = shadInCount ↑n := by
    rw [Finset.card_filter]; push_cast; dsimp [shadInCount]
    have hfold : ∀ (l : List (Fin 56)) (init : ℤ),
        l.foldl (fun acc r => if shadPosRes r && ((↑n - 1 - cVal r 0) % 6 == 0) then acc + 1 else acc) init =
        init + (l.map (fun r => if shadPosRes r && ((↑n - 1 - cVal r 0) % 6 == 0) then (1 : ℤ) else 0)).sum := by
      intro l; induction l with
      | nil => intro init; simp
      | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; split_ifs <;> omega
    have hu : (Finset.univ : Finset (Fin 56)) = (List.finRange 56).toFinset := by ext x; simp
    rw [hfold, zero_add, hu, List.sum_toFinset _ (List.nodup_finRange 56)]
  have hD_sub : ↥(S_D \ S_base) ≃ ↥S_in := {
    toFun := fun ⟨p, hp⟩ => ⟨resIdx p, by
      simp only [S_D, S_base, Finset.mem_sdiff, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hp
      rcases hp with ⟨⟨hpB, hv, hDn⟩, hnot⟩
      have hne0 : p ≠ (-1, 0) := by
        rintro rfl
        have : D (-1, 0) = 0 := by decide
        omega
      have hhex : ¬ isHexagonCenter p := by
        rw [isHex_iff]; dsimp [validRes] at hv; simp only [Bool.not_eq_true'] at hv; simp [hv]
      have hpos := DInt_pos hhex hne0
      have hDInt_p : DInt p = ↑n := by dsimp [D] at hDn; omega
      have hDInt := hDInt_p
      dsimp [DInt] at hDInt
      rw [if_neg hne0] at hDInt
      have hsh_one : shadowVal (aCoord p) (bCoord p) (resIdx p) = 1 := by
        rcases shadowVal_eq_zero_or_one (aCoord p) (bCoord p) (resIdx p) with h0 | h1
        · exfalso; apply hnot; refine ⟨hpB, hv, ?_⟩; omega
        · exact h1
      have hsp := (shadowVal_eq_one_iff _ _ _).mp hsh_one
      have ha0 : aCoord p = 0 := hsp.1
      have hr_shad : shadPosRes (resIdx p) = true := by
        rcases hsp.2 with ⟨_, hp1⟩ | ⟨_, hz1⟩
        · exact hp1
        · exact shadZero_imp_shadPos _ hz1
      have hb2 : 2 ≤ bCoord p := by
        by_contra hlt2
        have hb1 : bCoord p = 0 ∨ bCoord p = 1 := by
          rcases hsp.2 with ⟨_, _⟩ | ⟨hb0, _⟩ <;> omega
        have hlt20 := shad_lt20_bound (resIdx p) hr_shad
        have hpp : p = fromLat 0 (bCoord p) (resIdx p) := by
          conv_lhs => rw [← fromLat_toLat p, ha0]
        rcases hb1 with h0 | h1
        · rw [hpp, h0] at hDInt_p; have := hlt20.2.1; omega
        · rw [hpp, h1] at hDInt_p; have := hlt20.2.2.2; omega
      have hfm0 := (shad_b2_firstMax (resIdx p) hr_shad (bCoord p) hb2).1
      have hbase_eq : baseInt 0 (bCoord p) (resIdx p) = 6 * bCoord p + cVal (resIdx p) 0 := by
        have := (firstMax_spec 0 (bCoord p) (resIdx p)).1
        rw [hfm0] at this; dsimp [formVal, linearForms] at this; omega
      rw [hsh_one, ha0, hbase_eq] at hDInt
      simp only [S_in, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, beq_iff_eq, true_and]
      exact ⟨hr_shad, Int.dvd_iff_emod_eq_zero.mp ⟨bCoord p, by omega⟩⟩⟩
    invFun := fun ⟨r, hr⟩ => ⟨fromLat 0 ((↑n - 1 - cVal r 0) / 6) r, by
      simp only [S_in, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, beq_iff_eq, true_and] at hr
      rcases hr with ⟨hr_shad, hmod⟩
      set b := (↑n - 1 - cVal r 0) / 6
      have hb6 : 6 * b + cVal r 0 + 1 = ↑n := by
        have := Int.mul_ediv_add_emod (↑n - 1 - cVal r 0) 6
        rw [hmod, add_zero] at this; omega
      have hb2 : 2 ≤ b := shad_in_ge20_b2 (by omega) hr_shad hb6
      have hfm0 := (shad_b2_firstMax r hr_shad b hb2).1
      have hbase_eq : baseInt 0 b r = ↑n - 1 := by
        have := (firstMax_spec 0 b r).1
        rw [hfm0] at this; dsimp [formVal, linearForms] at this; omega
      have hsh1 : shadowVal 0 b r = 1 :=
        (shadowVal_eq_one_iff 0 b r).mpr ⟨rfl, Or.inl ⟨by omega, hr_shad⟩⟩
      have hne0 : fromLat 0 b r ≠ (-1, 0) := by
        intro h; have := congrArg bCoord h; rw [bCoord_fromLat] at this
        have : bCoord (-1, 0) = 0 := by decide
        omega
      have hDInt : DInt (fromLat 0 b r) = ↑n := by
        dsimp [DInt]; rw [if_neg hne0, aCoord_fromLat, bCoord_fromLat, resIdx_fromLat, hbase_eq, hsh1]; omega
      have hDn : D (fromLat 0 b r) = n := by dsimp [D]; omega
      have hv := shad_valid r hr_shad
      simp only [S_D, S_base, Finset.mem_sdiff, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      refine ⟨⟨hB_mem 0 b r hv (Or.inr hDn), ?_, hDn⟩, ?_⟩
      · rw [resIdx_fromLat]; exact hv
      · intro hcon
        have hbad := hcon.2.2
        rw [aCoord_fromLat, bCoord_fromLat, resIdx_fromLat, hbase_eq] at hbad
        omega⟩
    left_inv := fun ⟨p, hp⟩ => by
      apply Subtype.ext
      dsimp only
      simp only [S_D, S_base, Finset.mem_sdiff, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hp
      rcases hp with ⟨⟨hpB, hv, hDn⟩, hnot⟩
      have hne0 : p ≠ (-1, 0) := by
        rintro rfl
        have : D (-1, 0) = 0 := by decide
        omega
      have hhex : ¬ isHexagonCenter p := by
        rw [isHex_iff]; dsimp [validRes] at hv; simp only [Bool.not_eq_true'] at hv; simp [hv]
      have hpos := DInt_pos hhex hne0
      have hDInt_p : DInt p = ↑n := by dsimp [D] at hDn; omega
      have hDInt := hDInt_p
      dsimp [DInt] at hDInt; rw [if_neg hne0] at hDInt
      have hsh_one : shadowVal (aCoord p) (bCoord p) (resIdx p) = 1 := by
        rcases shadowVal_eq_zero_or_one (aCoord p) (bCoord p) (resIdx p) with h0 | h1
        · exfalso; apply hnot; exact ⟨hpB, hv, by omega⟩
        · exact h1
      have hsp := (shadowVal_eq_one_iff _ _ _).mp hsh_one
      have ha0 : aCoord p = 0 := hsp.1
      have hr_shad : shadPosRes (resIdx p) = true := by
        rcases hsp.2 with ⟨_, hp1⟩ | ⟨_, hz1⟩
        · exact hp1
        · exact shadZero_imp_shadPos _ hz1
      have hb2 : 2 ≤ bCoord p := by
        by_contra hlt2
        have hb1 : bCoord p = 0 ∨ bCoord p = 1 := by
          rcases hsp.2 with ⟨_, _⟩ | ⟨hb0, _⟩ <;> omega
        have hlt20 := shad_lt20_bound (resIdx p) hr_shad
        have hpp : p = fromLat 0 (bCoord p) (resIdx p) := by
          conv_lhs => rw [← fromLat_toLat p, ha0]
        rcases hb1 with h0 | h1
        · rw [hpp, h0] at hDInt_p; have := hlt20.2.1; omega
        · rw [hpp, h1] at hDInt_p; have := hlt20.2.2.2; omega
      have hfm0 := (shad_b2_firstMax (resIdx p) hr_shad (bCoord p) hb2).1
      have hbase_eq : baseInt 0 (bCoord p) (resIdx p) = 6 * bCoord p + cVal (resIdx p) 0 := by
        have := (firstMax_spec 0 (bCoord p) (resIdx p)).1
        rw [hfm0] at this; dsimp [formVal, linearForms] at this; omega
      rw [hsh_one, ha0, hbase_eq] at hDInt
      have hbq : (↑n - 1 - cVal (resIdx p) 0) / 6 = bCoord p := by
        have : ↑n - 1 - cVal (resIdx p) 0 = 6 * bCoord p := by omega
        rw [this, Int.mul_ediv_cancel_left _ (by decide)]
      rw [hbq, ← ha0, fromLat_toLat]
    right_inv := fun ⟨r, hr⟩ => by apply Subtype.ext; exact resIdx_fromLat _ _ _
  }
  have hD_sub2 : ↥(S_base \ S_D) ≃ ↥S_out := {
    toFun := fun ⟨p, hp⟩ => ⟨resIdx p, by
      simp only [S_D, S_base, Finset.mem_sdiff, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hp
      rcases hp with ⟨⟨hpB, hv, hbase⟩, hnot⟩
      have hne0 : p ≠ (-1, 0) := by
        rintro rfl
        have : baseInt (aCoord (-1, 0)) (bCoord (-1, 0)) (resIdx (-1, 0)) = 1 := by decide
        omega
      have hsh_one : shadowVal (aCoord p) (bCoord p) (resIdx p) = 1 := by
        rcases shadowVal_eq_zero_or_one (aCoord p) (bCoord p) (resIdx p) with h0 | h1
        · exfalso; apply hnot; refine ⟨hpB, hv, ?_⟩
          have hDInt : DInt p = ↑n := by dsimp [DInt]; rw [if_neg hne0, hbase, h0, add_zero]
          dsimp [D]; omega
        · exact h1
      have hsp := (shadowVal_eq_one_iff _ _ _).mp hsh_one
      have ha0 : aCoord p = 0 := hsp.1
      have hr_shad : shadPosRes (resIdx p) = true := by
        rcases hsp.2 with ⟨_, hp1⟩ | ⟨_, hz1⟩
        · exact hp1
        · exact shadZero_imp_shadPos _ hz1
      have hb2 : 2 ≤ bCoord p := by
        by_contra hlt2
        have hb1 : bCoord p = 0 ∨ bCoord p = 1 := by
          rcases hsp.2 with ⟨_, _⟩ | ⟨hb0, _⟩ <;> omega
        have hlt20 := shad_lt20_bound (resIdx p) hr_shad
        rcases hb1 with h0 | h1
        · rw [ha0, h0] at hbase; have := hlt20.1; omega
        · rw [ha0, h1] at hbase; have := hlt20.2.2.1; omega
      have hfm0 := (shad_b2_firstMax (resIdx p) hr_shad (bCoord p) hb2).1
      have hbase_eq : baseInt 0 (bCoord p) (resIdx p) = 6 * bCoord p + cVal (resIdx p) 0 := by
        have := (firstMax_spec 0 (bCoord p) (resIdx p)).1
        rw [hfm0] at this; dsimp [formVal, linearForms] at this; omega
      rw [ha0, hbase_eq] at hbase
      simp only [S_out, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, beq_iff_eq, true_and]
      exact ⟨hr_shad, Int.dvd_iff_emod_eq_zero.mp ⟨bCoord p, by omega⟩⟩⟩
    invFun := fun ⟨r, hr⟩ => ⟨fromLat 0 ((↑n - cVal r 0) / 6) r, by
      simp only [S_out, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, beq_iff_eq, true_and] at hr
      rcases hr with ⟨hr_shad, hmod⟩
      set b := (↑n - cVal r 0) / 6
      have hb6 : 6 * b + cVal r 0 = ↑n := by
        have := Int.mul_ediv_add_emod (↑n - cVal r 0) 6
        rw [hmod, add_zero] at this; omega
      have hb2 : 2 ≤ b := shad_out_ge20_b2 (by omega) hr_shad hb6
      have hfm0 := (shad_b2_firstMax r hr_shad b hb2).1
      have hbase_eq : baseInt 0 b r = ↑n := by
        have := (firstMax_spec 0 b r).1
        rw [hfm0] at this; dsimp [formVal, linearForms] at this; omega
      have hsh1 : shadowVal 0 b r = 1 :=
        (shadowVal_eq_one_iff 0 b r).mpr ⟨rfl, Or.inl ⟨by omega, hr_shad⟩⟩
      have hne0 : fromLat 0 b r ≠ (-1, 0) := by
        intro h; have := congrArg bCoord h; rw [bCoord_fromLat] at this
        have : bCoord (-1, 0) = 0 := by decide
        omega
      have hDInt : DInt (fromLat 0 b r) = ↑n + 1 := by
        dsimp [DInt]; rw [if_neg hne0, aCoord_fromLat, bCoord_fromLat, resIdx_fromLat, hbase_eq, hsh1]
      have hDn : D (fromLat 0 b r) ≠ n := by dsimp [D]; omega
      have hv := shad_valid r hr_shad
      simp only [S_D, S_base, Finset.mem_sdiff, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      refine ⟨⟨hB_mem 0 b r hv (Or.inl hbase_eq), ?_, ?_⟩, ?_⟩
      · rw [resIdx_fromLat]; exact hv
      · rw [aCoord_fromLat, bCoord_fromLat, resIdx_fromLat]; exact hbase_eq
      · intro hcon; exact hDn hcon.2.2⟩
    left_inv := fun ⟨p, hp⟩ => by
      apply Subtype.ext
      dsimp only
      simp only [S_D, S_base, Finset.mem_sdiff, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hp
      rcases hp with ⟨⟨hpB, hv, hbase⟩, hnot⟩
      have hne0 : p ≠ (-1, 0) := by
        rintro rfl
        have : baseInt (aCoord (-1, 0)) (bCoord (-1, 0)) (resIdx (-1, 0)) = 1 := by decide
        omega
      have hsh_one : shadowVal (aCoord p) (bCoord p) (resIdx p) = 1 := by
        rcases shadowVal_eq_zero_or_one (aCoord p) (bCoord p) (resIdx p) with h0 | h1
        · exfalso; apply hnot; refine ⟨hpB, hv, ?_⟩
          have : DInt p = ↑n := by dsimp [DInt]; rw [if_neg hne0, hbase, h0, add_zero]
          dsimp [D]; omega
        · exact h1
      have hsp := (shadowVal_eq_one_iff _ _ _).mp hsh_one
      have ha0 : aCoord p = 0 := hsp.1
      have hr_shad : shadPosRes (resIdx p) = true := by
        rcases hsp.2 with ⟨_, hp1⟩ | ⟨_, hz1⟩
        · exact hp1
        · exact shadZero_imp_shadPos _ hz1
      have hb2 : 2 ≤ bCoord p := by
        by_contra hlt2
        have hb1 : bCoord p = 0 ∨ bCoord p = 1 := by
          rcases hsp.2 with ⟨_, _⟩ | ⟨hb0, _⟩ <;> omega
        have hlt20 := shad_lt20_bound (resIdx p) hr_shad
        rcases hb1 with h0 | h1
        · rw [ha0, h0] at hbase; have := hlt20.1; omega
        · rw [ha0, h1] at hbase; have := hlt20.2.2.1; omega
      have hfm0 := (shad_b2_firstMax (resIdx p) hr_shad (bCoord p) hb2).1
      have hbase_eq : baseInt 0 (bCoord p) (resIdx p) = 6 * bCoord p + cVal (resIdx p) 0 := by
        have := (firstMax_spec 0 (bCoord p) (resIdx p)).1
        rw [hfm0] at this; dsimp [formVal, linearForms] at this; omega
      rw [ha0, hbase_eq] at hbase
      have hbq : (↑n - cVal (resIdx p) 0) / 6 = bCoord p := by
        have : ↑n - cVal (resIdx p) 0 = 6 * bCoord p := by omega
        rw [this, Int.mul_ediv_cancel_left _ (by decide)]
      rw [hbq, ← ha0, fromLat_toLat]
    right_inv := fun ⟨r, hr⟩ => by apply Subtype.ext; exact resIdx_fromLat _ _ _
  }
  have hc_in := card_finset_eq_of_equiv _ _ hD_sub
  have hc_out := card_finset_eq_of_equiv _ _ hD_sub2
  have hs1 : (S_D \ S_base).card + (S_D ∩ S_base).card = S_D.card :=
    Finset.card_sdiff_add_card_inter S_D S_base
  have hs2 : (S_base \ S_D).card + (S_base ∩ S_D).card = S_base.card :=
    Finset.card_sdiff_add_card_inter S_base S_D
  have hinter : (S_D ∩ S_base).card = (S_base ∩ S_D).card := by rw [Finset.inter_comm]
  have hS_D_eq : (S_D.card : ℤ) = (S_base.card : ℤ) - shadOutCount ↑n + shadInCount ↑n := by
    omega
  rw [hS_D_eq]
  -- Now relate S_base.card to ∑ r, ∑ i, sectorTerm r i ↑n!
  set validF : Finset (Fin 56) := Finset.univ.filter (fun r => validRes r = true)
  let secSlice (r : Fin 56) (i : Fin 12) : Finset ℤ :=
    if (↑n - cVal r i) % (sectorParam i).1 = 0 then Finset.Icc (secLoHi r i ↑n).1 (secLoHi r i ↑n).2 else ∅
  set T_all := validF.sigma (fun r => (Finset.univ : Finset (Fin 12)).sigma (fun i => secSlice r i))
  have hS_base_eqv : ↥S_base ≃ ↥T_all := {
    toFun := fun ⟨p, hp⟩ => ⟨⟨resIdx p, ⟨firstMax (aCoord p) (bCoord p) (resIdx p),
        let sp := sectorParam (firstMax (aCoord p) (bCoord p) (resIdx p))
        sp.2.2.2.2.2 * (sp.2.2.2.1 * aCoord p - sp.2.1 * bCoord p)⟩⟩, by
      simp only [S_base, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ⟨_, hv, hbase⟩
      have hfm := (firstMax_spec (aCoord p) (bCoord p) (resIdx p)).1
      rw [hbase] at hfm
      have h20 : 20 ≤ formVal (aCoord p) (bCoord p) (resIdx p) (firstMax (aCoord p) (bCoord p) (resIdx p)) := by omega
      have hsec := (inSector_iff_firstMax hv h20).mpr rfl
      have hbij := (sector_bij_equiv (resIdx p) (firstMax (aCoord p) (bCoord p) (resIdx p)) ↑n (aCoord p) (bCoord p)).mp ⟨hfm, hsec⟩
      simp only [T_all, Finset.mem_sigma, validF, Finset.mem_filter, Finset.mem_univ, true_and,
        secSlice]
      refine ⟨hv, ?_⟩
      rw [if_pos hbij.1, Finset.mem_Icc]
      exact hbij.2.2.2⟩
    invFun := fun ⟨⟨r, ⟨i, t⟩⟩, ht⟩ =>
      let sp := sectorParam i
      let q := (↑n - cVal r i) / sp.1
      ⟨fromLat (sp.2.1 * q + sp.2.2.1 * t) (sp.2.2.2.1 * q + sp.2.2.2.2.1 * t) r, by
      simp only [T_all, Finset.mem_sigma, validF, Finset.mem_filter, Finset.mem_univ, true_and,
        secSlice] at ht
      rcases ht with ⟨hv, hts⟩
      split_ifs at hts with hmod
      · rw [Finset.mem_Icc] at hts
        set sp := sectorParam i
        set q := (↑n - cVal r i) / sp.1
        set a' := sp.2.1 * q + sp.2.2.1 * t
        set b' := sp.2.2.2.1 * q + sp.2.2.2.2.1 * t
        have hteq : sp.2.2.2.2.2 * (sp.2.2.2.1 * a' - sp.2.1 * b') = t := toT_fromT i q t
        have hbij := (sector_bij_equiv r i ↑n a' b').mpr ⟨hmod, by
          dsimp only [sp, q, a', b']; rw [hteq]; exact ⟨rfl, rfl, hts⟩⟩
        have h20 : 20 ≤ formVal a' b' r i := by have := hbij.1; omega
        have hfm := (inSector_iff_firstMax hv h20).mp hbij.2
        have hbase_eq : baseInt a' b' r = ↑n := by
          have := (firstMax_spec a' b' r).1
          rw [hfm] at this; omega
        simp only [S_base, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hB_mem a' b' r hv (Or.inl hbase_eq), ?_, ?_⟩
        · rw [resIdx_fromLat]; exact hv
        · rw [aCoord_fromLat, bCoord_fromLat, resIdx_fromLat]; exact hbase_eq
      · simp at hts⟩
    left_inv := fun ⟨p, hp⟩ => by
      apply Subtype.ext
      dsimp only
      simp only [S_base, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ⟨_, hv, hbase⟩
      have hfm := (firstMax_spec (aCoord p) (bCoord p) (resIdx p)).1
      rw [hbase] at hfm
      have h20 : 20 ≤ formVal (aCoord p) (bCoord p) (resIdx p) (firstMax (aCoord p) (bCoord p) (resIdx p)) := by omega
      have hsec := (inSector_iff_firstMax hv h20).mpr rfl
      have hbij := (sector_bij_equiv (resIdx p) (firstMax (aCoord p) (bCoord p) (resIdx p)) ↑n (aCoord p) (bCoord p)).mp ⟨hfm, hsec⟩
      rw [← hbij.2.1, ← hbij.2.2.1, fromLat_toLat]
    right_inv := fun ⟨⟨r, ⟨i, t⟩⟩, ht⟩ => by
      simp only [T_all, Finset.mem_sigma, validF, Finset.mem_filter, Finset.mem_univ, true_and,
        secSlice] at ht
      rcases ht with ⟨hv, hts⟩
      split_ifs at hts with hmod
      · rw [Finset.mem_Icc] at hts
        set sp := sectorParam i
        set q := (↑n - cVal r i) / sp.1
        set a' := sp.2.1 * q + sp.2.2.1 * t
        set b' := sp.2.2.2.1 * q + sp.2.2.2.2.1 * t
        have hteq : sp.2.2.2.2.2 * (sp.2.2.2.1 * a' - sp.2.1 * b') = t := toT_fromT i q t
        have hbij := (sector_bij_equiv r i ↑n a' b').mpr ⟨hmod, by
          dsimp only [sp, q, a', b']; rw [hteq]; exact ⟨rfl, rfl, hts⟩⟩
        have h20 : 20 ≤ formVal a' b' r i := by have := hbij.1; omega
        have hfm := (inSector_iff_firstMax hv h20).mp hbij.2
        apply Subtype.ext
        dsimp only
        refine Sigma.ext (resIdx_fromLat _ _ _) (heq_of_eq ?_)
        rw [aCoord_fromLat, bCoord_fromLat, resIdx_fromLat, hfm]
        exact Sigma.ext rfl (heq_of_eq hteq)
      · simp at hts
  }
  have hS_base_card := card_finset_eq_of_equiv _ _ hS_base_eqv
  rw [hS_base_card]
  have hT_card : (T_all.card : ℤ) = ∑ r : Fin 56, if validRes r then ∑ i : Fin 12, sectorTerm r i ↑n else 0 := by
    dsimp [T_all]
    rw [Finset.card_sigma]
    push_cast
    rw [Finset.sum_filter]
    congr 1; ext r
    split_ifs with hv
    · rw [Finset.card_sigma]
      push_cast
      congr 1; ext i
      dsimp [secSlice, sectorTerm]
      split_ifs with hmod
      · rw [Int.card_Icc]
        omega
      · simp
    · rfl
  rw [hT_card]
  rfl

/-!
## Part 8: +96 Periodicity, Recurrence, and PowerSeries Identity
-/

def deltaHiLo (i : Fin 12) : ℤ :=
  let sp := sectorParam i
  let g := sp.1
  let aq := sp.2.1
  let atc := sp.2.2.1
  let bq := sp.2.2.2.1
  let bt := sp.2.2.2.2.1
  let stepJ (j : Fin 12) : ℤ :=
    let fxj := (linearForms j).1
    let fyj := (linearForms j).2
    let ct := fxj * atc + fyj * bt
    let drhs := 96 - (fxj * aq + fyj * bq) * (96 / g)
    drhs / ct
  let s1 := stepJ (modPrev i)
  let s2 := stepJ (modNext i)
  let ct1 := (linearForms (modPrev i)).1 * atc + (linearForms (modPrev i)).2 * bt
  let dlo := if ct1 < 0 then s1 else s2
  let dhi := if 0 < ct1 then s1 else s2
  dhi - dlo

lemma sector_coeff_t_dvd96 (i : Fin 12) :
    let sp := sectorParam i
    let ct1 := (linearForms (modPrev i)).1 * sp.2.2.1 + (linearForms (modPrev i)).2 * sp.2.2.2.2.1
    let ct2 := (linearForms (modNext i)).1 * sp.2.2.1 + (linearForms (modNext i)).2 * sp.2.2.2.2.1
    ct1 ∣ (96 - ((linearForms (modPrev i)).1 * sp.2.1 + (linearForms (modPrev i)).2 * sp.2.2.2.1) * (96 / sp.1)) ∧
    ct2 ∣ (96 - ((linearForms (modNext i)).1 * sp.2.1 + (linearForms (modNext i)).2 * sp.2.2.2.1) * (96 / sp.1)) := by
  fin_cases i <;> decide

lemma secLoHi_add96 (r : Fin 56) (i : Fin 12) (n : ℤ) :
    (secLoHi r i (n + 96)).2 - (secLoHi r i (n + 96)).1 =
      (secLoHi r i n).2 - (secLoHi r i n).1 + deltaHiLo i := by
  have hpok := sectorParam_ok i
  have hdvd := sector_coeff_t_dvd96 i
  dsimp only at hpok hdvd
  set sp := sectorParam i
  set g := sp.1
  set aq := sp.2.1
  set atc := sp.2.2.1
  set bq := sp.2.2.2.1
  set bt := sp.2.2.2.2.1
  have hq : (n + 96 - cVal r i) / g = (n - cVal r i) / g + 96 / g := by
    have hg_nz : g ≠ 0 := hpok.1.ne'
    have h96 : n + 96 - cVal r i = (n - cVal r i) + g * (96 / g) := by
      have := Int.mul_ediv_add_emod 96 g
      rw [Int.dvd_iff_emod_eq_zero.mp hpok.2.1, add_zero] at this
      omega
    rw [h96, Int.add_mul_ediv_left _ _ hg_nz]
  have hbound : ∀ (j : Fin 12) (ct : ℤ),
      ct = (linearForms j).1 * atc + (linearForms j).2 * bt →
      ct ∣ (96 - ((linearForms j).1 * aq + (linearForms j).2 * bq) * (96 / g)) →
      let sj : ℤ := if j < i then 1 else 0
      let rhs96 := (n + 96) - sj - cVal r j - ((linearForms j).1 * aq + (linearForms j).2 * bq) * ((n + 96 - cVal r i) / g)
      let rhs := n - sj - cVal r j - ((linearForms j).1 * aq + (linearForms j).2 * bq) * ((n - cVal r i) / g)
      (0 < ct → rhs96 / ct = rhs / ct + (96 - ((linearForms j).1 * aq + (linearForms j).2 * bq) * (96 / g)) / ct) ∧
      (ct < 0 → (-ct - 1 - rhs96) / (-ct) = (-ct - 1 - rhs) / (-ct) + (96 - ((linearForms j).1 * aq + (linearForms j).2 * bq) * (96 / g)) / ct) := by
    intro j ct hct hd
    dsimp only
    rw [hq]
    set drhs := 96 - ((linearForms j).1 * aq + (linearForms j).2 * bq) * (96 / g)
    set rhs := n - (if j < i then (1 : ℤ) else 0) - cVal r j - ((linearForms j).1 * aq + (linearForms j).2 * bq) * ((n - cVal r i) / g)
    have hrhs : n + 96 - (if j < i then (1 : ℤ) else 0) - cVal r j -
        ((linearForms j).1 * aq + (linearForms j).2 * bq) * ((n - cVal r i) / g + 96 / g) = rhs + drhs := by
      dsimp [rhs, drhs]; ring
    rw [hrhs]
    rcases hd with ⟨k, hk⟩
    constructor
    · intro hpos
      rw [hk, Int.add_mul_ediv_left _ _ hpos.ne', Int.mul_ediv_cancel_left _ hpos.ne']
    · intro hneg
      have hneg' : -ct ≠ 0 := by omega
      have h1 : -ct - 1 - (rhs + drhs) = (-ct - 1 - rhs) + (-ct) * k := by
        rw [hk]; ring
      rw [h1, Int.add_mul_ediv_left _ _ hneg']
      have hk2 : ct * k / ct = k := Int.mul_ediv_cancel_left _ hneg.ne
      rw [hk, hk2]
  have hb1 := hbound (modPrev i) _ rfl hdvd.1
  have hb2 := hbound (modNext i) _ rfl hdvd.2
  dsimp only [sp, g, aq, atc, bq, bt] at hb1 hb2
  dsimp only [secLoHi, deltaHiLo]
  rcases hpok.2.2.2.2.2 with ⟨hct1, hct2⟩ | ⟨hct1, hct2⟩
  · repeat rw [if_pos hct1]
    repeat rw [if_neg (lt_asymm hct1)]
    rw [hb1.2 hct1, hb2.1 hct2]
    ring
  · repeat rw [if_neg (lt_asymm hct1)]
    repeat rw [if_pos hct1]
    rw [hb1.1 hct1, hb2.2 hct2]
    ring

def checkSecInitChunk (off : ℕ) : Bool :=
  (List.range 16).all fun dn =>
    (List.finRange 56).all fun r =>
      if !validRes r then true
      else (List.finRange 12).all fun i =>
        let n' : ℤ := ↑(off + dn) + 20
        if (n' - cVal r i) % (sectorParam i).1 != 0 then true
        else decide (0 ≤ (secLoHi r i n').2 - (secLoHi r i n').1 + 1)

lemma checkSecInitChunk_0 : checkSecInitChunk 0 = true := by decide +kernel
lemma checkSecInitChunk_16 : checkSecInitChunk 16 = true := by decide +kernel
lemma checkSecInitChunk_32 : checkSecInitChunk 32 = true := by decide +kernel
lemma checkSecInitChunk_48 : checkSecInitChunk 48 = true := by decide +kernel
lemma checkSecInitChunk_64 : checkSecInitChunk 64 = true := by decide +kernel
lemma checkSecInitChunk_80 : checkSecInitChunk 80 = true := by decide +kernel

lemma checkSecInitChunk_spec {off : ℕ} (hok : checkSecInitChunk off = true)
    {dn : ℕ} (hdn : dn < 16) {r : Fin 56} (hv : validRes r = true) {i : Fin 12}
    (hmod : ((↑(off + dn) + 20 : ℤ) - cVal r i) % (sectorParam i).1 = 0) :
    0 ≤ (secLoHi r i (↑(off + dn) + 20)).2 - (secLoHi r i (↑(off + dn) + 20)).1 + 1 := by
  dsimp [checkSecInitChunk] at hok
  rw [List.all_eq_true] at hok
  have h1 := hok dn (List.mem_range.mpr hdn)
  rw [List.all_eq_true] at h1
  have h2 := h1 r (List.mem_finRange r)
  rw [if_neg (by simp [hv]), List.all_eq_true] at h2
  have h3 := h2 i (List.mem_finRange i)
  rw [if_neg (by simp only [Nat.cast_add] at hmod ⊢; rw [hmod]; decide), decide_eq_true_eq] at h3
  exact h3

lemma sectorTerm_nonneg_init :
    ∀ n : Fin 96, ∀ r : Fin 56, ∀ i : Fin 12,
      let n' : ℤ := ↑n.1 + 20
      validRes r = true → (n' - cVal r i) % (sectorParam i).1 = 0 →
        0 ≤ (secLoHi r i n').2 - (secLoHi r i n').1 + 1 := by
  intro n r i n' hv hmod
  dsimp only [n'] at hmod ⊢
  have hdn : n.1 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hlt := n.isLt
  have hdiv : n.1 / 16 < 6 := by omega
  rcases (show n.1 / 16 = 0 ∨ n.1 / 16 = 1 ∨ n.1 / 16 = 2 ∨ n.1 / 16 = 3 ∨ n.1 / 16 = 4 ∨ n.1 / 16 = 5 by omega) with
    h | h | h | h | h | h
  · have hq : n.1 = 0 + n.1 % 16 := by omega
    rw [hq]; exact checkSecInitChunk_spec checkSecInitChunk_0 hdn hv (by rw [← hq]; exact hmod)
  · have hq : n.1 = 16 + n.1 % 16 := by omega
    rw [hq]; exact checkSecInitChunk_spec checkSecInitChunk_16 hdn hv (by rw [← hq]; exact hmod)
  · have hq : n.1 = 32 + n.1 % 16 := by omega
    rw [hq]; exact checkSecInitChunk_spec checkSecInitChunk_32 hdn hv (by rw [← hq]; exact hmod)
  · have hq : n.1 = 48 + n.1 % 16 := by omega
    rw [hq]; exact checkSecInitChunk_spec checkSecInitChunk_48 hdn hv (by rw [← hq]; exact hmod)
  · have hq : n.1 = 64 + n.1 % 16 := by omega
    rw [hq]; exact checkSecInitChunk_spec checkSecInitChunk_64 hdn hv (by rw [← hq]; exact hmod)
  · have hq : n.1 = 80 + n.1 % 16 := by omega
    rw [hq]; exact checkSecInitChunk_spec checkSecInitChunk_80 hdn hv (by rw [← hq]; exact hmod)

lemma deltaHiLo_nonneg : ∀ i : Fin 12, 0 ≤ deltaHiLo i := by
  decide

lemma sectorTerm_nonneg_ge20 {n : ℤ} (hn : 20 ≤ n) {r : Fin 56} (hv : validRes r = true) (i : Fin 12)
    (hmod : (n - cVal r i) % (sectorParam i).1 = 0) :
    0 ≤ (secLoHi r i n).2 - (secLoHi r i n).1 + 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 20 + 96 * ↑k + (n - 20) % 96 := by
    refine ⟨((n - 20) / 96).toNat, ?_⟩
    have h0 : 0 ≤ (n - 20) / 96 := Int.ediv_nonneg (by omega) (by decide)
    have hdiv := Int.mul_ediv_add_emod (n - 20) 96
    omega
  set rem := (n - 20) % 96
  have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by decide)
  have hrem96 : rem < 96 := Int.emod_lt_of_pos _ (by decide)
  have hpok := sectorParam_ok i
  have hmod_base : ((↑rem.toNat + 20 : ℤ) - cVal r i) % (sectorParam i).1 = 0 := by
    have hrem_eq : (↑rem.toNat + 20 : ℤ) = 20 + rem := by omega
    rw [hrem_eq]
    have hdiff : n - cVal r i = (20 + rem - cVal r i) + (sectorParam i).1 * ((96 / (sectorParam i).1) * ↑k) := by
      have hd := Int.mul_ediv_add_emod 96 (sectorParam i).1
      rw [Int.dvd_iff_emod_eq_zero.mp hpok.2.1, add_zero] at hd
      have hk_hd : (sectorParam i).1 * ((96 / (sectorParam i).1) * ↑k) = 96 * ↑k := by
        calc
          (sectorParam i).1 * ((96 / (sectorParam i).1) * ↑k)
              = ((sectorParam i).1 * (96 / (sectorParam i).1)) * ↑k := by ring
          _ = 96 * ↑k := by rw [hd]
      rw [hk, hk_hd]
      ring
    rw [hdiff, Int.add_mul_emod_self_left] at hmod
    exact hmod
  have hinit := sectorTerm_nonneg_init ⟨rem.toNat, by omega⟩ r i hv hmod_base
  have hrem_eq : (↑rem.toNat + 20 : ℤ) = 20 + rem := by omega
  rw [hrem_eq] at hinit
  have hstep : ∀ m : ℕ, 0 ≤ (secLoHi r i (20 + rem + 96 * ↑m)).2 - (secLoHi r i (20 + rem + 96 * ↑m)).1 + 1 := by
    intro m
    induction m with
    | zero => simpa using hinit
    | succ m ih =>
      have heq : 20 + rem + 96 * ↑(m + 1) = (20 + rem + 96 * ↑m) + 96 := by push_cast; ring
      rw [heq, secLoHi_add96]
      have hd := deltaHiLo_nonneg i
      omega
  have hk_eq : n = 20 + rem + 96 * ↑k := by omega
  rw [hk_eq]
  exact hstep k

def sumFin56 (f : Fin 56 → ℤ) : ℤ :=
  (List.finRange 56).foldl (fun acc r => acc + f r) 0

def sumFin12 (f : Fin 12 → ℤ) : ℤ :=
  (List.finRange 12).foldl (fun acc i => acc + f i) 0

lemma sum_fin56_eq (f : Fin 56 → ℤ) : (∑ r : Fin 56, f r) = sumFin56 f := by
  dsimp [sumFin56]
  have hfold : ∀ (l : List (Fin 56)) (init : ℤ),
      l.foldl (fun acc r => acc + f r) init = init + (l.map f).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring
  have hu : (Finset.univ : Finset (Fin 56)) = (List.finRange 56).toFinset := by ext x; simp
  rw [hfold, zero_add, hu, List.sum_toFinset _ (List.nodup_finRange 56)]

lemma sum_fin12_eq (f : Fin 12 → ℤ) : (∑ i : Fin 12, f i) = sumFin12 f := by
  dsimp [sumFin12]
  have hfold : ∀ (l : List (Fin 12)) (init : ℤ),
      l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring
  have hu : (Finset.univ : Finset (Fin 12)) = (List.finRange 12).toFinset := by ext x; simp
  rw [hfold, zero_add, hu, List.sum_toFinset _ (List.nodup_finRange 12)]

def fastSectorCount (n : ℤ) : ℤ :=
  sumFin56 (fun r => if validRes r then sumFin12 (fun i => sectorTerm r i n) else 0) -
    shadOutCount n + shadInCount n

lemma sectorCount_eq_fast (n : ℤ) : sectorCount n = fastSectorCount n := by
  dsimp [sectorCount, fastSectorCount]
  rw [sum_fin56_eq]
  congr 2
  congr 1
  ext r
  split_ifs
  · exact sum_fin12_eq _
  · rfl

lemma sum_deltaHiLo_eq_378_fast :
    ∀ rem : Fin 4,
      sumFin56 (fun r => if validRes r then
        sumFin12 (fun i => if ((↑rem.1 : ℤ) - cVal r i) % (sectorParam i).1 = 0 then deltaHiLo i else 0)
      else 0) = 378 := by
  decide

lemma sum_deltaHiLo_eq_378 :
    ∀ rem ∈ ([0, 1, 2, 3] : List ℤ),
      (∑ r : Fin 56, if validRes r then
        ∑ i : Fin 12, if (rem - cVal r i) % (sectorParam i).1 = 0 then deltaHiLo i else 0
      else 0) = 378 := by
  intro rem hrem
  rw [sum_fin56_eq]
  have h12 : ∀ r : Fin 56,
      (∑ i : Fin 12, if (rem - cVal r i) % (sectorParam i).1 = 0 then deltaHiLo i else 0) =
      sumFin12 (fun i => if (rem - cVal r i) % (sectorParam i).1 = 0 then deltaHiLo i else 0) :=
    fun r => sum_fin12_eq _
  simp_rw [h12]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
  rcases hrem with rfl | rfl | rfl | rfl
  · exact sum_deltaHiLo_eq_378_fast ⟨0, by decide⟩
  · exact sum_deltaHiLo_eq_378_fast ⟨1, by decide⟩
  · exact sum_deltaHiLo_eq_378_fast ⟨2, by decide⟩
  · exact sum_deltaHiLo_eq_378_fast ⟨3, by decide⟩

lemma sectorCount_add96 {n : ℤ} (hn : 20 ≤ n) :
    sectorCount (n + 96) = sectorCount n + 378 := by
  have hshad_out : shadOutCount (n + 96) = shadOutCount n := by
    dsimp [shadOutCount]
    have h96 : ∀ r : Fin 56, (n + 96 - cVal r 0) % 6 = (n - cVal r 0) % 6 := by
      intro r
      have : n + 96 - cVal r 0 = (n - cVal r 0) + 6 * 16 := by ring
      rw [this, Int.add_mul_emod_self_left]
    simp_rw [h96]
  have hshad_in : shadInCount (n + 96) = shadInCount n := by
    dsimp [shadInCount]
    have h96 : ∀ r : Fin 56, (n + 96 - 1 - cVal r 0) % 6 = (n - 1 - cVal r 0) % 6 := by
      intro r
      have : n + 96 - 1 - cVal r 0 = (n - 1 - cVal r 0) + 6 * 16 := by ring
      rw [this, Int.add_mul_emod_self_left]
    simp_rw [h96]
  have hterm : ∀ r : Fin 56, validRes r = true → ∀ i : Fin 12,
      sectorTerm r i (n + 96) = sectorTerm r i n +
        (if (n % 4 - cVal r i) % (sectorParam i).1 = 0 then deltaHiLo i else 0) := by
    intro r hv i
    have hpok := sectorParam_ok i
    have hmod96 : (n + 96 - cVal r i) % (sectorParam i).1 = (n - cVal r i) % (sectorParam i).1 := by
      have hd := Int.mul_ediv_add_emod 96 (sectorParam i).1
      rw [Int.dvd_iff_emod_eq_zero.mp hpok.2.1, add_zero] at hd
      have : n + 96 - cVal r i = (n - cVal r i) + (sectorParam i).1 * (96 / (sectorParam i).1) := by
        rw [hd]; ring
      rw [this, Int.add_mul_emod_self_left]
    have hmod4 : (n - cVal r i) % (sectorParam i).1 = (n % 4 - cVal r i) % (sectorParam i).1 := by
      have hg4 : (sectorParam i).1 ∣ 4 := by fin_cases i <;> decide
      rcases hg4 with ⟨q, hq⟩
      have hdiv := Int.mul_ediv_add_emod n 4
      have h4q : (sectorParam i).1 * (q * (n / 4)) = 4 * (n / 4) := by
        calc
          (sectorParam i).1 * (q * (n / 4)) = ((sectorParam i).1 * q) * (n / 4) := by ring
          _ = 4 * (n / 4) := by rw [← hq]
      have : n - cVal r i = (n % 4 - cVal r i) + (sectorParam i).1 * (q * (n / 4)) := by
        rw [h4q]; linarith
      rw [this, Int.add_mul_emod_self_left]
    dsimp [sectorTerm]
    rw [hmod96]
    by_cases hm : (n - cVal r i) % (sectorParam i).1 = 0
    · rw [if_pos hm, if_pos hm, if_pos (hmod4 ▸ hm)]
      have hn1 := sectorTerm_nonneg_ge20 hn hv i hm
      have hn2 := sectorTerm_nonneg_ge20 (by omega) hv i (hmod96 ▸ hm)
      rw [secLoHi_add96] at hn2 ⊢
      omega
    · rw [if_neg hm, if_neg hm, if_neg (hmod4 ▸ hm), add_zero]
  dsimp [sectorCount]
  rw [hshad_out, hshad_in]
  have hsum_eq : (∑ r : Fin 56, if validRes r then ∑ i : Fin 12, sectorTerm r i (n + 96) else 0) =
      (∑ r : Fin 56, if validRes r then ∑ i : Fin 12, sectorTerm r i n else 0) +
      (∑ r : Fin 56, if validRes r then ∑ i : Fin 12, if (n % 4 - cVal r i) % (sectorParam i).1 = 0 then deltaHiLo i else 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext r
    split_ifs with hv
    · rw [← Finset.sum_add_distrib]
      congr 1; ext i
      exact hterm r hv i
    · simp
  have hm4 : n % 4 ∈ ([0, 1, 2, 3] : List ℤ) := by
    have := Int.emod_nonneg n (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 4)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [hsum_eq, sum_deltaHiLo_eq_378 (n % 4) hm4]
  omega

def init20_136ValChunk0 (k : ℕ) : ℤ :=
  match k with
  | 0 => 75
  | 1 => 81
  | 2 => 87
  | 3 => 93
  | 4 => 95
  | 5 => 95
  | 6 => 99
  | 7 => 106
  | _ => 0

def init20_136ValChunk1 (k : ℕ) : ℤ :=
  match k with
  | 0 => 112
  | 1 => 117
  | 2 => 116
  | 3 => 117
  | 4 => 124
  | 5 => 133
  | 6 => 136
  | 7 => 139
  | _ => 0

def init20_136ValChunk2 (k : ℕ) : ℤ :=
  match k with
  | 0 => 138
  | 1 => 141
  | 2 => 149
  | 3 => 157
  | 4 => 159
  | 5 => 160
  | 6 => 162
  | 7 => 166
  | _ => 0

def init20_136ValChunk3 (k : ℕ) : ℤ :=
  match k with
  | 0 => 174
  | 1 => 181
  | 2 => 180
  | 3 => 182
  | 4 => 187
  | 5 => 193
  | 6 => 198
  | 7 => 203
  | _ => 0

def init20_136ValChunk4 (k : ℕ) : ℤ :=
  match k with
  | 0 => 202
  | 1 => 206
  | 2 => 212
  | 3 => 217
  | 4 => 221
  | 5 => 224
  | 6 => 226
  | 7 => 231
  | _ => 0

def init20_136ValChunk5 (k : ℕ) : ℤ :=
  match k with
  | 0 => 237
  | 1 => 241
  | 2 => 242
  | 3 => 246
  | 4 => 251
  | 5 => 258
  | 6 => 261
  | 7 => 263
  | _ => 0

def init20_136ValChunk6 (k : ℕ) : ℤ :=
  match k with
  | 0 => 264
  | 1 => 270
  | 2 => 276
  | 3 => 282
  | 4 => 284
  | 5 => 284
  | 6 => 288
  | 7 => 295
  | _ => 0

def init20_136ValChunk7 (k : ℕ) : ℤ :=
  match k with
  | 0 => 301
  | 1 => 306
  | 2 => 305
  | 3 => 306
  | 4 => 313
  | 5 => 322
  | 6 => 325
  | 7 => 328
  | _ => 0

def init20_136ValChunk8 (k : ℕ) : ℤ :=
  match k with
  | 0 => 327
  | 1 => 330
  | 2 => 338
  | 3 => 346
  | 4 => 348
  | 5 => 349
  | 6 => 351
  | 7 => 355
  | _ => 0

def init20_136ValChunk9 (k : ℕ) : ℤ :=
  match k with
  | 0 => 363
  | 1 => 370
  | 2 => 369
  | 3 => 371
  | 4 => 376
  | 5 => 382
  | 6 => 387
  | 7 => 392
  | _ => 0

def init20_136ValChunk10 (k : ℕ) : ℤ :=
  match k with
  | 0 => 391
  | 1 => 395
  | 2 => 401
  | 3 => 406
  | 4 => 410
  | 5 => 413
  | 6 => 415
  | 7 => 420
  | _ => 0

def init20_136ValChunk11 (k : ℕ) : ℤ :=
  match k with
  | 0 => 426
  | 1 => 430
  | 2 => 431
  | 3 => 435
  | 4 => 440
  | 5 => 447
  | 6 => 450
  | 7 => 452
  | _ => 0

def init20_136ValChunk12 (k : ℕ) : ℤ :=
  match k with
  | 0 => 453
  | 1 => 459
  | 2 => 465
  | 3 => 471
  | 4 => 473
  | 5 => 473
  | 6 => 477
  | 7 => 484
  | _ => 0

def init20_136ValChunk13 (k : ℕ) : ℤ :=
  match k with
  | 0 => 490
  | 1 => 495
  | 2 => 494
  | 3 => 495
  | 4 => 502
  | 5 => 511
  | 6 => 514
  | 7 => 517
  | _ => 0

def init20_136ValChunk14 (k : ℕ) : ℤ :=
  match k with
  | 0 => 516
  | 1 => 519
  | 2 => 527
  | 3 => 535
  | 4 => 537
  | _ => 0

def init20_136Val (idx : ℕ) : ℤ :=
  match idx / 8 with
  | 0 => init20_136ValChunk0 (idx % 8)
  | 1 => init20_136ValChunk1 (idx % 8)
  | 2 => init20_136ValChunk2 (idx % 8)
  | 3 => init20_136ValChunk3 (idx % 8)
  | 4 => init20_136ValChunk4 (idx % 8)
  | 5 => init20_136ValChunk5 (idx % 8)
  | 6 => init20_136ValChunk6 (idx % 8)
  | 7 => init20_136ValChunk7 (idx % 8)
  | 8 => init20_136ValChunk8 (idx % 8)
  | 9 => init20_136ValChunk9 (idx % 8)
  | 10 => init20_136ValChunk10 (idx % 8)
  | 11 => init20_136ValChunk11 (idx % 8)
  | 12 => init20_136ValChunk12 (idx % 8)
  | 13 => init20_136ValChunk13 (idx % 8)
  | 14 => init20_136ValChunk14 (idx % 8)
  | _ => 0

def seqApprox (n : ℕ) : ℤ :=
  if n < 20 then init0_19 n else sectorCount n

def fastSeqApprox (n : ℕ) : ℤ :=
  if n < 20 then init0_19 n else init20_136Val (n - 20)

lemma fastSectorCount_20_39 : ∀ k : Fin 20, fastSectorCount (↑k.1 + 20) = init20_136Val k.1 := by decide +kernel
lemma fastSectorCount_40_59 : ∀ k : Fin 20, fastSectorCount (↑k.1 + 40) = init20_136Val (k.1 + 20) := by decide +kernel
lemma fastSectorCount_60_79 : ∀ k : Fin 20, fastSectorCount (↑k.1 + 60) = init20_136Val (k.1 + 40) := by decide +kernel
lemma fastSectorCount_80_99 : ∀ k : Fin 20, fastSectorCount (↑k.1 + 80) = init20_136Val (k.1 + 60) := by decide +kernel
lemma fastSectorCount_100_119 : ∀ k : Fin 20, fastSectorCount (↑k.1 + 100) = init20_136Val (k.1 + 80) := by decide +kernel
lemma fastSectorCount_120_136 : ∀ k : Fin 17, fastSectorCount (↑k.1 + 120) = init20_136Val (k.1 + 100) := by decide +kernel

lemma fastSectorCount_20_136 {m : ℕ} (hm : m ≤ 116) :
    fastSectorCount (↑m + 20) = init20_136Val m := by
  by_cases h1 : m < 20
  · exact fastSectorCount_20_39 ⟨m, h1⟩
  by_cases h2 : m < 40
  · have h := fastSectorCount_40_59 ⟨m - 20, by omega⟩
    rw [show (↑(m - 20) : ℤ) + 40 = ↑m + 20 by omega, show m - 20 + 20 = m by omega] at h
    exact h
  by_cases h3 : m < 60
  · have h := fastSectorCount_60_79 ⟨m - 40, by omega⟩
    rw [show (↑(m - 40) : ℤ) + 60 = ↑m + 20 by omega, show m - 40 + 40 = m by omega] at h
    exact h
  by_cases h4 : m < 80
  · have h := fastSectorCount_80_99 ⟨m - 60, by omega⟩
    rw [show (↑(m - 60) : ℤ) + 80 = ↑m + 20 by omega, show m - 60 + 60 = m by omega] at h
    exact h
  by_cases h5 : m < 100
  · have h := fastSectorCount_100_119 ⟨m - 80, by omega⟩
    rw [show (↑(m - 80) : ℤ) + 100 = ↑m + 20 by omega, show m - 80 + 80 = m by omega] at h
    exact h
  · have h := fastSectorCount_120_136 ⟨m - 100, by omega⟩
    rw [show (↑(m - 100) : ℤ) + 120 = ↑m + 20 by omega, show m - 100 + 100 = m by omega] at h
    exact h

lemma seqApprox_eq_fast {n : ℕ} (hn : n ≤ 136) : seqApprox n = fastSeqApprox n := by
  dsimp [seqApprox, fastSeqApprox]
  split_ifs with h
  · rfl
  · rw [sectorCount_eq_fast]
    have hsub := fastSectorCount_20_136 (show n - 20 ≤ 116 by omega)
    rw [show (↑(n - 20) : ℤ) + 20 = ↑n by omega] at hsub
    exact hsub

lemma a_eq_seqApprox (n : ℕ) : a n = seqApprox n := by
  dsimp [seqApprox]
  split_ifs with h
  · exact a_lt20 (by omega)
  · exact a_eq_sectorCount (by omega)

lemma fastSeqApprox_rec_base :
    ∀ k : Fin 112,
      let n := 25 + k.1
      fastSeqApprox n = fastSeqApprox (n - 1) - fastSeqApprox (n - 2) + fastSeqApprox (n - 3) -
        fastSeqApprox (n - 4) + fastSeqApprox (n - 5) + fastSeqApprox (n - 16) - fastSeqApprox (n - 17) +
        fastSeqApprox (n - 18) - fastSeqApprox (n - 19) + fastSeqApprox (n - 20) - fastSeqApprox (n - 21) := by
  decide

lemma seqApprox_add96 {n : ℕ} (hn : 20 ≤ n) :
    seqApprox (n + 96) = seqApprox n + 378 := by
  have h1 : ¬ (n + 96 < 20) := by omega
  have h2 : ¬ (n < 20) := by omega
  dsimp [seqApprox]
  rw [if_neg h1, if_neg h2]
  exact sectorCount_add96 (by omega)

lemma a_rec :
    ∀ n : ℕ, 24 < n →
      a n = a (n - 1) - a (n - 2) + a (n - 3) -
        a (n - 4) + a (n - 5) + a (n - 16) - a (n - 17) +
        a (n - 18) - a (n - 19) + a (n - 20) - a (n - 21) := by
  intro n hn
  simp_rw [a_eq_seqApprox]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hle : n ≤ 136
    · have hk := fastSeqApprox_rec_base ⟨n - 25, by omega⟩
      dsimp only at hk
      have hn_eq : 25 + (n - 25) = n := by omega
      rw [hn_eq] at hk
      rw [seqApprox_eq_fast hle, seqApprox_eq_fast (by omega), seqApprox_eq_fast (by omega),
        seqApprox_eq_fast (by omega), seqApprox_eq_fast (by omega), seqApprox_eq_fast (by omega),
        seqApprox_eq_fast (by omega), seqApprox_eq_fast (by omega), seqApprox_eq_fast (by omega),
        seqApprox_eq_fast (by omega), seqApprox_eq_fast (by omega), seqApprox_eq_fast (by omega)]
      exact hk
    · have hm : 24 < n - 96 := by omega
      have hih := ih (n - 96) (by omega) hm
      have hstep : ∀ j ≤ 21, 20 ≤ n - 96 - j ∧ n - j = (n - 96 - j) + 96 := by
        intro j hj
        omega
      have hs0 := seqApprox_add96 (hstep 0 (by omega)).1
      have hs1 := seqApprox_add96 (hstep 1 (by omega)).1
      have hs2 := seqApprox_add96 (hstep 2 (by omega)).1
      have hs3 := seqApprox_add96 (hstep 3 (by omega)).1
      have hs4 := seqApprox_add96 (hstep 4 (by omega)).1
      have hs5 := seqApprox_add96 (hstep 5 (by omega)).1
      have hs16 := seqApprox_add96 (hstep 16 (by omega)).1
      have hs17 := seqApprox_add96 (hstep 17 (by omega)).1
      have hs18 := seqApprox_add96 (hstep 18 (by omega)).1
      have hs19 := seqApprox_add96 (hstep 19 (by omega)).1
      have hs20 := seqApprox_add96 (hstep 20 (by omega)).1
      have hs21 := seqApprox_add96 (hstep 21 (by omega)).1
      rw [← (hstep 0 (by omega)).2] at hs0
      rw [← (hstep 1 (by omega)).2] at hs1
      rw [← (hstep 2 (by omega)).2] at hs2
      rw [← (hstep 3 (by omega)).2] at hs3
      rw [← (hstep 4 (by omega)).2] at hs4
      rw [← (hstep 5 (by omega)).2] at hs5
      rw [← (hstep 16 (by omega)).2] at hs16
      rw [← (hstep 17 (by omega)).2] at hs17
      rw [← (hstep 18 (by omega)).2] at hs18
      rw [← (hstep 19 (by omega)).2] at hs19
      rw [← (hstep 20 (by omega)).2] at hs20
      rw [← (hstep 21 (by omega)).2] at hs21
      simp only [Nat.sub_zero] at hs0 hih ⊢
      omega

def lhsCoeff (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n
  - (if 1 ≤ n then f (n - 1) else 0)
  + (if 2 ≤ n then f (n - 2) else 0)
  - (if 3 ≤ n then f (n - 3) else 0)
  + (if 4 ≤ n then f (n - 4) else 0)
  - (if 5 ≤ n then f (n - 5) else 0)
  - (if 16 ≤ n then f (n - 16) else 0)
  + (if 17 ≤ n then f (n - 17) else 0)
  - (if 18 ≤ n then f (n - 18) else 0)
  + (if 19 ≤ n then f (n - 19) else 0)
  - (if 20 ≤ n then f (n - 20) else 0)
  + (if 21 ≤ n then f (n - 21) else 0)

def rhsVal (n : ℕ) : ℤ :=
  if n == 0 then 1 else if n == 1 then 3 else if n == 2 then 5 else if n == 3 then 7
  else if n == 4 then 6 else if n == 5 then 11 else if n == 6 then 11 else if n == 7 then 13
  else if n == 8 then 11 else if n == 9 then 12 else if n == 10 then 12 else if n == 11 then 13
  else if n == 12 then 12 else if n == 13 then 12 else if n == 14 then 9 else if n == 15 then 13
  else if n == 16 then 11 else if n == 17 then 12 else if n == 18 then 4 else if n == 19 then 6
  else if n == 20 then 3 else if n == 21 then 4 else if n == 22 then -1 else if n == 23 then 1
  else if n == 24 then -2 else 0

lemma lhsCoeff_fast_init :
    ∀ n : Fin 25, lhsCoeff fastSeqApprox n.1 = rhsVal n.1 := by
  decide

lemma lhsCoeff_init {n : ℕ} (hn : n ≤ 24) :
    lhsCoeff seqApprox n = rhsVal n := by
  have h1 := lhsCoeff_fast_init ⟨n, by omega⟩
  dsimp [lhsCoeff] at h1 ⊢
  rw [seqApprox_eq_fast (by omega)]
  have hs : ∀ k : ℕ, n - k ≤ 136 := fun k => by omega
  simp only [seqApprox_eq_fast (hs 1), seqApprox_eq_fast (hs 2), seqApprox_eq_fast (hs 3),
    seqApprox_eq_fast (hs 4), seqApprox_eq_fast (hs 5), seqApprox_eq_fast (hs 16),
    seqApprox_eq_fast (hs 17), seqApprox_eq_fast (hs 18), seqApprox_eq_fast (hs 19),
    seqApprox_eq_fast (hs 20), seqApprox_eq_fast (hs 21)]
  exact h1

lemma coeff_X_pow_mul_apply {R : Type*} [Semiring R] (p : PowerSeries R) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * p) = if k ≤ n then PowerSeries.coeff (n - k) p else 0 := by
  exact PowerSeries.coeff_X_pow_mul' p k n

lemma gf_eq :
    (let x : PowerSeries ℤ := PowerSeries.X
     (1 - x + x^2 - x^3 + x^4 - x^5 - x^16 + x^17 - x^18 + x^19 - x^20 + x^21) *
       PowerSeries.mk a =
       1 + 3*x + 5*x^2 + 7*x^3 + 6*x^4 + 11*x^5 + 11*x^6 + 13*x^7 +
       11*x^8 + 12*x^9 + 12*x^10 + 13*x^11 + 12*x^12 + 12*x^13 + 9*x^14 +
       13*x^15 + 11*x^16 + 12*x^17 + 4*x^18 + 6*x^19 + 3*x^20 + 4*x^21 -
       x^22 + x^23 - 2*x^24) := by
  dsimp only
  apply PowerSeries.ext
  intro n
  have hlhs : PowerSeries.coeff n
      ((1 - PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 + PowerSeries.X ^ 4 -
        PowerSeries.X ^ 5 - PowerSeries.X ^ 16 + PowerSeries.X ^ 17 - PowerSeries.X ^ 18 +
        PowerSeries.X ^ 19 - PowerSeries.X ^ 20 + PowerSeries.X ^ 21) * PowerSeries.mk a) =
      lhsCoeff a n := by
    simp only [sub_mul, add_mul, one_mul, map_sub, map_add,
      show PowerSeries.X * PowerSeries.mk a = PowerSeries.X ^ 1 * PowerSeries.mk a by simp,
      coeff_X_pow_mul_apply, PowerSeries.coeff_mk, lhsCoeff]
  rw [hlhs]
  have ha_seq : lhsCoeff a n = lhsCoeff seqApprox n := by
    dsimp [lhsCoeff]
    simp_rw [a_eq_seqApprox]
  have hrhs : PowerSeries.coeff n
      (1 + 3 * PowerSeries.X + 5 * PowerSeries.X ^ 2 + 7 * PowerSeries.X ^ 3 +
        6 * PowerSeries.X ^ 4 + 11 * PowerSeries.X ^ 5 + 11 * PowerSeries.X ^ 6 +
        13 * PowerSeries.X ^ 7 + 11 * PowerSeries.X ^ 8 + 12 * PowerSeries.X ^ 9 +
        12 * PowerSeries.X ^ 10 + 13 * PowerSeries.X ^ 11 + 12 * PowerSeries.X ^ 12 +
        12 * PowerSeries.X ^ 13 + 9 * PowerSeries.X ^ 14 + 13 * PowerSeries.X ^ 15 +
        11 * PowerSeries.X ^ 16 + 12 * PowerSeries.X ^ 17 + 4 * PowerSeries.X ^ 18 +
        6 * PowerSeries.X ^ 19 + 3 * PowerSeries.X ^ 20 + 4 * PowerSeries.X ^ 21 -
        PowerSeries.X ^ 22 + PowerSeries.X ^ 23 - 2 * PowerSeries.X ^ 24 : PowerSeries ℤ) =
      rhsVal n := by
    have hcm : ∀ (c : ℕ) [c.AtLeastTwo] (k : ℕ),
        PowerSeries.coeff n ((OfNat.ofNat c : PowerSeries ℤ) * PowerSeries.X ^ k) =
          if n = k then (OfNat.ofNat c : ℤ) else 0 := by
      intro c hc k
      rw [(map_ofNat (PowerSeries.C : ℤ →+* PowerSeries ℤ) c).symm,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    have hcx : ∀ (c : ℕ) [c.AtLeastTwo],
        PowerSeries.coeff n ((OfNat.ofNat c : PowerSeries ℤ) * PowerSeries.X) =
          if n = 1 then (OfNat.ofNat c : ℤ) else 0 := by
      intro c hc
      rw [show (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 by simp]
      exact hcm c 1
    simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, hcm, hcx]
    by_cases hn24 : n ≤ 24
    · interval_cases n <;> decide
    · have hne : ∀ k ≤ 24, n ≠ k := fun k hk => by omega
      simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
        hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega),
        hne 8 (by omega), hne 9 (by omega), hne 10 (by omega), hne 11 (by omega),
        hne 12 (by omega), hne 13 (by omega), hne 14 (by omega), hne 15 (by omega),
        hne 16 (by omega), hne 17 (by omega), hne 18 (by omega), hne 19 (by omega),
        hne 20 (by omega), hne 21 (by omega), hne 22 (by omega), hne 23 (by omega),
        hne 24 (by omega), ↓reduceIte, rhsVal, beq_iff_eq]
      norm_num
  rw [hrhs]
  by_cases hn24 : n ≤ 24
  · rw [ha_seq]
    exact lhsCoeff_init hn24
  · have hgt : 24 < n := by omega
    have hrec := a_rec n hgt
    dsimp [lhsCoeff]
    have hr0 : rhsVal n = 0 := by
      dsimp [rhsVal]
      simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
        show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega,
        show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega,
        show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 13 by omega, show n ≠ 14 by omega,
        show n ≠ 15 by omega, show n ≠ 16 by omega, show n ≠ 17 by omega, show n ≠ 18 by omega,
        show n ≠ 19 by omega, show n ≠ 20 by omega, show n ≠ 21 by omega, show n ≠ 22 by omega,
        show n ≠ 23 by omega, show n ≠ 24 by omega, beq_iff_eq, ↓reduceIte]
    rw [hr0]
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 5 ≤ n by omega, show 16 ≤ n by omega, show 17 ≤ n by omega, show 18 ≤ n by omega,
      show 19 ≤ n by omega, show 20 ≤ n by omega, show 21 ≤ n by omega, if_true]
    omega

theorem prove_main :
    (let x : PowerSeries ℤ := PowerSeries.X
     (1 - x + x^2 - x^3 + x^4 - x^5 - x^16 + x^17 - x^18 + x^19 - x^20 + x^21) *
       PowerSeries.mk a =
       1 + 3*x + 5*x^2 + 7*x^3 + 6*x^4 + 11*x^5 + 11*x^6 + 13*x^7 +
       11*x^8 + 12*x^9 + 12*x^10 + 13*x^11 + 12*x^12 + 12*x^13 + 9*x^14 +
       13*x^15 + 11*x^16 + 12*x^17 + 4*x^18 + 6*x^19 + 3*x^20 + 4*x^21 -
       x^22 + x^23 - 2*x^24) ∧
    (∀ n : ℕ, 24 < n → a n = a (n - 1) - a (n - 2) + a (n - 3) -
      a (n - 4) + a (n - 5) + a (n - 16) - a (n - 17) +
      a (n - 18) - a (n - 19) + a (n - 20) - a (n - 21)) :=
  ⟨gf_eq, a_rec⟩

end A320498Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a320498.main := A320498Proof.prove_main
