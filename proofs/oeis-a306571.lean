import OMAStatements.S_oeis_a306571

namespace OMA.S_oeis_a306571

/-! ## The statement -/


/-- The condition counted by `a n`, for the quadruple `(w, x, y, z)`. -/
def IsSol (n w x y z : ℕ) : Prop :=
  n = w * (w + 1) + (x + 3).choose 4 + (y + 5).choose 6 + (z + 7).choose 8

/-! ## Closed forms of the binomial coefficients -/

def c4 (x : ℕ) : ℕ := x * (x + 1) * (x + 2) * (x + 3) / 24

def c6 (y : ℕ) : ℕ := y * (y + 1) * (y + 2) * (y + 3) * (y + 4) * (y + 5) / 720

def c8 (z : ℕ) : ℕ :=
  z * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) * (z + 6) * (z + 7) / 40320

theorem choose4 (x : ℕ) : (x + 3).choose 4 = c4 x := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (x + 3) 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h
  rw [c4, show x * (x + 1) * (x + 2) * (x + 3) = 24 * (x + 3).choose 4 by
    rw [show x + 3 - 3 = x by omega, show x + 3 - 2 = x + 1 by omega,
      show x + 3 - 1 = x + 2 by omega, Nat.sub_zero] at h
    linarith]
  omega

theorem choose6 (y : ℕ) : (y + 5).choose 6 = c6 y := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (y + 5) 6
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h
  rw [c6, show y * (y + 1) * (y + 2) * (y + 3) * (y + 4) * (y + 5) = 720 * (y + 5).choose 6 by
    rw [show y + 5 - 5 = y by omega, show y + 5 - 4 = y + 1 by omega,
      show y + 5 - 3 = y + 2 by omega, show y + 5 - 2 = y + 3 by omega,
      show y + 5 - 1 = y + 4 by omega, Nat.sub_zero] at h
    linarith]
  omega

theorem choose8 (z : ℕ) : (z + 7).choose 8 = c8 z := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (z + 7) 8
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h
  rw [c8, show z * (z + 1) * (z + 2) * (z + 3) * (z + 4) * (z + 5) * (z + 6) * (z + 7) =
      40320 * (z + 7).choose 8 by
    rw [show z + 7 - 7 = z by omega, show z + 7 - 6 = z + 1 by omega,
      show z + 7 - 5 = z + 2 by omega, show z + 7 - 4 = z + 3 by omega,
      show z + 7 - 3 = z + 4 by omega, show z + 7 - 2 = z + 5 by omega,
      show z + 7 - 1 = z + 6 by omega, Nat.sub_zero] at h
    linarith]
  omega

theorem c4_mono {x x' : ℕ} (h : x ≤ x') : c4 x ≤ c4 x' := by
  rw [← choose4, ← choose4]; exact Nat.choose_le_choose 4 (by omega)

theorem c6_mono {y y' : ℕ} (h : y ≤ y') : c6 y ≤ c6 y' := by
  rw [← choose6, ← choose6]; exact Nat.choose_le_choose 6 (by omega)

theorem c8_mono {z z' : ℕ} (h : z ≤ z') : c8 z ≤ c8 z' := by
  rw [← choose8, ← choose8]; exact Nat.choose_le_choose 8 (by omega)

theorem isSol_iff (n w x y z : ℕ) :
    IsSol n w x y z ↔ c8 z + c6 y + c4 x ≤ n ∧ w * (w + 1) = n - (c8 z + c6 y + c4 x) := by
  rw [IsSol, choose4, choose6, choose8]
  omega

/-! ## Pronic numbers -/

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hc) h

/-- Bit `r` is set for every square residue `r` modulo `45045 = 9 * 5 * 7 * 11 * 13`. -/
def QRM : ℕ := 0x4000000000000080100000004020000000000000800100000800000000000000004000400100100002000800000020000100000800000000000400000020800110020000000080000000000000000000000100000000000000004000820000800080000020080800004000000010020000010004100000000100000000000000000000004000800000800000810000400020000000000000402100000800000020000000100120000000000000100002000000100000020000000000000804000000004000020000800000000000000820004000000080400000120800004000000000000000010100000800100000900000006000000004000000000800080400020000020000100000000020002000804000020880100000100000000000400000000002000000000000000100000004800000000004100000000010080000000100000004004000000100400100800000000020000000000000000000c000000008000100000040100040008100001000040000200000000001140200000200000008008000000201000000000000020040000040000000040000000200000800020000000200100001001000000000208004000000000008040000001000008020000800000200040000000040000000000060000008000100a4000020000000800000000800000400000000004020080000000000400800004800100100000000000000000004000010804100000000000100000004110000000020000100000880020800000400000000004000020000000800000000000000024000002004000000000000002000000000000080120000000800804000800000000000010080000010100000000004002004000002100020800000004000000000020000100000000000000100000104020000004000000000800080000000100020014000000020020000800804000000000400000100000000000800000000100800000020000004000000000806004000000000800000010000400020100000804000000000000000120800100000000100000000800000000400000000900000004000030004000020000800000000400100800004000080000020000000804084000000020000000000100000820004000900000000000000100000000000000004010000000800000100020080420100000004000020000100080000000980000000104002000000002000000000000000000810000020020080020000000000000000100030000004000080000000000000004000800000000100000000000000004400000000002000000020100000000100084000020000000000080020800100000000000000020820000000100400000000400004000022004000004000000100800000100000000020100000000010000800000000000010880000020100000800000002004800002000000000000000020004000800000000004000020100010000104000000020000000000104000400100000000010000004820000000000000802000000400000020000010024000000100100000100020000020002110000800020000004000800400800080020100000000004000000000004000000000100000000002000000800010000000000000000800004000000000002800000004000800100100000004010000000000000000800100000000000000020004100000000400000100400800020020000000100000080000800000100800000000000000420000020004000004000000080000000100000000100002010800006000000104000000000800084000000000820010000000000000100000800000024080000000020400100000000100000000000100020000000402000000804000020000100020000010080000004000800004000000010000000120000004000800400000100000100000c00004000100010004004010104500800000800000000022000000000010000000000000000800000020000100000000800002000080000000000000000004020000000802000800000000020100010000000020000002000000004004000000120080000000080000820004000100000000000820100000000000010004000000100800800100000010020002020000004020000100000000400800000020100000000000800000000104000020000000004020000000800004010000000000100120000080020000000000010000804000080100000900000004000000004000002004000000020000000000000000004000020000000c000000008000000000000100840208000000000000000000008000001000200008000044000040000020001000000000001020000040040000000000001000008000200000000008020100000000000004008200000000040200040000000001000800000000801000000040200000204000108009060000000000000000000000008000000000000048000000200000000200000000040004000000008001000200000000001000008040200000040020000008000000000061000000048000000000000800208000000040100200000000040000008800000001008000040200000040008000008040048000000008000000000000000220000008040000000000001800200001800000000000020008000020200200000001000000040004200001000000000000000000041000300040000000000000000000000000000000200800000000000008001044021000000000040001000008000000000044000000008200000000200100000020000000000008801000001004001000000000040000020000800000200005000000040000000200240000000000000200000000000200000840000000000001008000000008000040001000000000004001040008000000000000000241000108000000000000020000200001100200001200000008100000008000000001000000000040000040000200000000844000001808000041000200100200020100000000000000000000000000000000200000009000000800008300000000000000000000200020008008000000a0000020100000000004000000000402000000100000080100000000000800000800100000020010800004000000000020804000004000400100100400004020000000000000000800000800000000800000004000000000000000004000000020020080000004100000000000002100800000020080100000000000004000c000000008000000000008100001000000048020040000001000000001000000000000000008040000000000004021000009000200200000000004000000008000001008200100000000300000008200000000040004200001000041000000000000000008000040000001004000000000020048000020008000000000000000000000020000000240000001001008001000000804000000000000000204000000008020008000000200041000000008000000004060000200000000800000200800208040000008000000001100000000000a0004000800000004084000100100800000000000010020000000000100000000020100000004010000800000000100800880000000100000000000000004020000100800000000000400024100020000000020000000100000000000000080120000000800004000800004000100010000000020100000800000002004000000100800800000004000000000020000104000800120000000000002020080000000000000800000400100000020004000004020000000800004000020000000000120000010020800000000000000000000000000000100000006004000004000000000000080420004080000800000000000000000000800100000000020000000000000000c000000000000100000040200000000200008000040004000000000041100a0000000000000004104000000020000000000000000800004000800400800000020100000022000000004030000000000000100000080000000100000004020000100000000000900000000000002000000004000800102000000000810004020000080020800000004000000000030800000020000000000000400904000400000000100000000000000004400000004800000020020000020004000004000020000100004000000800100400110000004020000000000800400000080c00000000020010000000010000100000000000000080002100000800000000000100000000800180020020000000800000000000000000100020000000000000004000822000000000000020000100004004000000020000000000100000420100000000010000004000004400800000802000000000000020000010020000000100000800000020800000000100000802000000104000000000000080420000100000004800000000004000020000000020000002000020404000000000000000100800084000020004000000000000000800100000800000010080000024000000800100000000020000020000100000800420000000c008000208201000001000100800040000000000000000000000004001000000040000200000001800000000800000000000000100008040000001000001000000000040200000000020140000000000000008108000000240800000000004001040008000200000000001040200000000020000008020000201001000200000000040000040000008040000200000000001000000040200000000001004000000208000040000020108040000101004008000000000000200260000000040000000000000801008000000200001200000008000020008000000008000000040000000000000020108000040000001000000001000000800000000008041000000000000800000001000000200040021000008000008000000000200000000000200000008028000000000100200001100040000000001000000000000000000001040000000008040008000004000200000000000000220000008040100040000001001208000800000000000020100001000000000000009004000040000000040000000008000000000001000200040000000004200001008040000008000000801000100000008200000009000000000000000041000000008000044000000008000001000000000201020008040000008001000001008009000000001000000020000000040000005008000000000000200040000200000000800000001000000040040000000204000008000060000200000000000000000808200040008000000000000100000000100000000040000020000000001000208000200000000108000200001000000000008000000001040000000040100000000000800000001000200100200000200000000008004000000004000040000200000008020000040048000000000000040000000000060000008000000800000201000000001000008000204020000000000208801000000000000000048200001000000000000000000040000300040000240000001000004001100000000200800000008000008000044000000008000000201000008200040000040000000000000000000000000000020100000040000801200000004001040000000000000000000840000001001000000040020040200020000008000000000000000000200000800200000000001000001000200000040001000008000000000041008020008000000200200000008040000000004020001000001000000001000800008100000000000004008000000040040000000008200000000004000201000000040000200000000000008001000000001000000000001000000200000009000008000000300000000200000000000004021008000000000800000200001200040040000000000000000001000000a0104000000000004000000104000000000800004010020000820000000000080402100000c000000200000000000000109000000001000000000000020000000000000000048000004200201800200000000000000000000000040000000805000001000000040008200000001020000000008000040000000000020040000041008000001000800000200000000000040008001000020008008000200201000000004000000044000000000200000000040200000008000001000000000201001004000100200000000000000008840000201004000000000020048200060000000040000000200000800000000000240100001000008001000008000200000000000040204001000000020008000000201001000000008020000004040000208001100a4000000080000004000000000000000110000000020000004000800400804080000100000800004000000010024000010004100000000000000000000010000000020000000800800000800000400000000004000800002100000000000000000000100020000000004000000002000000100000000000000000000804000000004000100000880000000000000820004000000000400000820800000004000000000000000100000800100000110000006020080004000000000804080400000000020010000000000020000000804000020080000000120000000000000000000000800100020000000002100000804000000004100000000810080000004100000004000000000000000120800000000000020000000000000000c00000000900010004004010004000800000800004000020000800000110020000020000000804000000000100000000000102000000004000000000000000020000000002000000000030000100000000000020000400100020004004000000100080000000080000020004000000000000000800106000000000010084000020000800800000004000000000020000004020080000000000400800000800100000100000000000000004000000004002000020000100000004110000000020000100000080020800000400010000004000020000000900000000000800004000002014000000000004000800000000000080020100000800004000800000000000010180020000100000000000002004800002100020000000004000004000022000100004000000100100004104020000020000000000800000000000000000010080000020000400800004002000020400000000000000000000000000100800000020000020000010000806000000000000800000000000400100100000004800000000000000020800100004000000000020804010000000000000100000004020020004002000000800000800000100800004000080000020000002804000000000020000000004100000800000000100800000020000100000000000004004810000000800000000000000420100000004000024000000180000000180000000100002010800002000000000000100000800000020000000020000000000000000100830000000000080000000020000004000800020080100000100000000004402000000006000000100100000000000084000020000800000000020010000000000000000020800000000100c0010000040000400000200000000400000050080000080000002002410000000001000000000000002000008000000012000000080000200080000000010000000000002000400080001000000400002010081000010000000002200000000010400000012000000001000000082000000010000080200000010000002000001000442000010080200010002001002010213

def qrCheck : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k => Nat.testBit QRM (k * k % 45045) && qrCheck n (k + 1)

theorem qrCheck_spec : ∀ n k, qrCheck n k = true →
    ∀ j, k ≤ j → j < k + n → Nat.testBit QRM (j * j % 45045) = true := by
  intro n
  induction n with
  | zero => intro k _ j h1 h2; omega
  | succ n ih =>
    intro k h j h1 h2
    simp only [qrCheck, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (k + 1) h.2 j (by omega) (by omega)

theorem QRM_spec : ∀ k, k < 45045 → Nat.testBit QRM (k * k % 45045) = true :=
  fun k hk => qrCheck_spec 45045 0 (by decide +kernel) k (Nat.zero_le _) (by omega)

def isqF : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | fuel + 1, v, g => cond (Nat.blt ((g + v / g) / 2) g) (isqF fuel v ((g + v / g) / 2)) g

/-- A square root guess (Newton from `2 ^ 23`); `wList` checks it. -/
def isq (v : ℕ) : ℕ := isqF 40 v 8388608

/-- The `w` with `w(w+1) = r`: `4r + 1` must be a square; a residue filter, then the guess,
checked, with a slow search if the guess is not the square root. -/
def wList (r : ℕ) : List ℕ :=
  cond (Nat.testBit QRM ((4 * r + 1) % 45045))
    (cond (Nat.beq (isq (4 * r + 1) * isq (4 * r + 1)) (4 * r + 1)) [(isq (4 * r + 1) - 1) / 2]
      (cond (Nat.ble (isq (4 * r + 1) * isq (4 * r + 1)) (4 * r + 1) &&
          Nat.blt (4 * r + 1) ((isq (4 * r + 1) + 1) * (isq (4 * r + 1) + 1))) []
        ((List.range (r + 1)).filter (fun w => Nat.beq (w * (w + 1)) r))))
    []

theorem pronic_sq {w r : ℕ} (h : w * (w + 1) = r) : (2 * w + 1) * (2 * w + 1) = 4 * r + 1 := by
  rw [← h]; ring

theorem mem_wList (r w : ℕ) : w ∈ wList r ↔ w * (w + 1) = r := by
  unfold wList
  by_cases hq : Nat.testBit QRM ((4 * r + 1) % 45045) = true
  · rw [hq, cond_true]
    set s := isq (4 * r + 1) with hs
    by_cases h1 : s * s = 4 * r + 1
    · rw [show Nat.beq (s * s) (4 * r + 1) = true from Nat.beq_eq.mpr h1, cond_true,
        List.mem_singleton]
      have hodd : s % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one s with h | h
        · have : s * s % 2 = 0 := by rw [Nat.mul_mod, h]
          omega
        · exact h
      constructor
      · rintro rfl
        obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
        rw [hk] at h1
        rw [hk, show (2 * k + 1 - 1) / 2 = k by omega]
        nlinarith
      · intro hw
        have h2 := pronic_sq hw
        have : s = 2 * w + 1 := by
          rw [← h2] at h1
          exact Nat.mul_self_inj.mp h1
        omega
    · rw [beq_false_of_ne h1, cond_false]
      by_cases h2 : (Nat.ble (s * s) (4 * r + 1) && Nat.blt (4 * r + 1) ((s + 1) * (s + 1))) = true
      · rw [h2, cond_true]
        simp only [List.not_mem_nil, false_iff]
        intro hw
        have h3 := pronic_sq hw
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h2
        obtain ⟨hlo, hhi⟩ := h2
        rw [← h3] at hlo hhi
        have := Nat.mul_self_le_mul_self_iff.mp hlo
        have := Nat.mul_self_lt_mul_self_iff.mp hhi
        exact h1 (by rw [← h3, show s = 2 * w + 1 by omega])
      · rw [Bool.eq_false_iff.mpr h2, cond_false]
        simp only [List.mem_filter, List.mem_range, Nat.beq_eq]
        constructor
        · exact fun h => h.2
        · intro hw
          exact ⟨by nlinarith, hw⟩
  · rw [Bool.eq_false_iff.mpr hq, cond_false]
    simp only [List.not_mem_nil, false_iff]
    intro hw
    apply hq
    rw [← pronic_sq hw, Nat.mul_mod]
    exact QRM_spec _ (Nat.mod_lt _ (by norm_num))

/-! ## The search -/

abbrev Hit := ℕ × ℕ × ℕ × ℕ × ℕ

/-- For the targets `ns` at `(x, y, z)` with `S = C(z+7,8) + C(y+5,6) + C(x+3,4)`. -/
def leafs (S x y z : ℕ) : List ℕ → List Hit
  | [] => []
  | n :: ns => cond (Nat.ble S n) ((wList (n - S)).map (fun w => (n, w, x, y, z))) [] ++
      leafs S x y z ns

theorem mem_leafs (x y z : ℕ) (t : Hit) : ∀ ns, t ∈ leafs (c8 z + c6 y + c4 x) x y z ns ↔
    ∃ n ∈ ns, ∃ w, t = (n, w, x, y, z) ∧ IsSol n w x y z := by
  intro ns
  induction ns with
  | nil => simp [leafs]
  | cons n ns ih =>
    rw [leafs, List.mem_append, ih]
    have hn : t ∈ cond (Nat.ble (c8 z + c6 y + c4 x) n)
        ((wList (n - (c8 z + c6 y + c4 x))).map (fun w => (n, w, x, y, z))) [] ↔
        ∃ w, t = (n, w, x, y, z) ∧ IsSol n w x y z := by
      by_cases hS : c8 z + c6 y + c4 x ≤ n
      · rw [show Nat.ble (c8 z + c6 y + c4 x) n = true from Nat.ble_eq.mpr hS, cond_true,
          List.mem_map]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w, rfl, (isSol_iff n w x y z).mpr ⟨hS, (mem_wList _ w).mp hw⟩⟩
        · rintro ⟨w, rfl, hsol⟩
          exact ⟨w, (mem_wList _ w).mpr ((isSol_iff n w x y z).mp hsol).2, rfl⟩
      · have hb : Nat.ble (c8 z + c6 y + c4 x) n = false := by
          cases hc : Nat.ble (c8 z + c6 y + c4 x) n
          · rfl
          · exact absurd (Nat.ble_eq.mp hc) hS
        rw [hb, cond_false]
        simp only [List.not_mem_nil, false_iff, not_exists, not_and]
        intro w _ hsol
        exact hS ((isSol_iff n w x y z).mp hsol).1
    rw [hn]
    constructor
    · rintro (⟨w, h⟩ | ⟨m, hm, w, h⟩)
      · exact ⟨n, List.mem_cons_self, w, h⟩
      · exact ⟨m, List.mem_cons_of_mem _ hm, w, h⟩
    · rintro ⟨m, hm, w, h⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl ⟨w, h⟩
      · exact Or.inr ⟨m, hm, w, h⟩

def xLoop (ns : List ℕ) (N y z : ℕ) : ℕ → ℕ → List Hit
  | 0, _ => []
  | fuel + 1, x => cond (Nat.blt N (c8 z + c6 y + c4 x)) []
      (leafs (c8 z + c6 y + c4 x) x y z ns ++ xLoop ns N y z fuel (x + 1))

/-- No solution for a target `n ≤ N` once `C(z+7,8) + C(y+5,6) + C(x+3,4) > N`. -/
theorem no_sol_above {ns : List ℕ} {N : ℕ} (hN : ∀ n ∈ ns, n ≤ N) {n w x y z : ℕ} (hn : n ∈ ns)
    (hsol : IsSol n w x y z) : c8 z + c6 y + c4 x ≤ N := by
  have := ((isSol_iff n w x y z).mp hsol).1
  have := hN n hn
  omega

theorem mem_xLoop {ns : List ℕ} {N y z : ℕ} (hN : ∀ n ∈ ns, n ≤ N) (t : Hit) : ∀ fuel x,
    N < c8 z + c6 y + c4 (x + fuel) →
      (t ∈ xLoop ns N y z fuel x ↔ ∃ n ∈ ns, ∃ w x', x ≤ x' ∧ t = (n, w, x', y, z) ∧
        IsSol n w x' y z) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hf
    simp only [xLoop, List.not_mem_nil, false_iff, not_exists, not_and]
    intro n hn w x' hx' _ hsol
    have := no_sol_above hN hn hsol
    have := c4_mono hx'
    rw [Nat.add_zero] at hf
    omega
  | succ fuel ih =>
    intro x hf
    by_cases hS : N < c8 z + c6 y + c4 x
    · rw [xLoop, show Nat.blt N (c8 z + c6 y + c4 x) = true from Nat.blt_eq.mpr hS, cond_true]
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro n hn w x' hx' _ hsol
      have := no_sol_above hN hn hsol
      have := c4_mono hx'
      omega
    · have hb : Nat.blt N (c8 z + c6 y + c4 x) = false := by
        cases hc : Nat.blt N (c8 z + c6 y + c4 x)
        · rfl
        · exact absurd (Nat.blt_eq.mp hc) hS
      rw [xLoop, hb, cond_false, List.mem_append, mem_leafs,
        ih (x + 1) (by rw [show x + 1 + fuel = x + (fuel + 1) by ring]; exact hf)]
      constructor
      · rintro (⟨n, hn, w, rfl, hsol⟩ | ⟨n, hn, w, x', hx', rfl, hsol⟩)
        · exact ⟨n, hn, w, x, le_rfl, rfl, hsol⟩
        · exact ⟨n, hn, w, x', by omega, rfl, hsol⟩
      · rintro ⟨n, hn, w, x', hx', rfl, hsol⟩
        rcases Nat.eq_or_lt_of_le hx' with rfl | hlt
        · exact Or.inl ⟨n, hn, w, rfl, hsol⟩
        · exact Or.inr ⟨n, hn, w, x', hlt, rfl, hsol⟩

def yLoop (ns : List ℕ) (N z : ℕ) : ℕ → ℕ → List Hit
  | 0, _ => []
  | fuel + 1, y => cond (Nat.blt N (c8 z + c6 y)) []
      (xLoop ns N y z 200 0 ++ yLoop ns N z fuel (y + 1))

theorem mem_yLoop {ns : List ℕ} {N z : ℕ} (hN : ∀ n ∈ ns, n ≤ N) (hx : N < c4 200) (t : Hit) :
    ∀ fuel y, N < c8 z + c6 (y + fuel) →
      (t ∈ yLoop ns N z fuel y ↔ ∃ n ∈ ns, ∃ w x y', y ≤ y' ∧ t = (n, w, x, y', z) ∧
        IsSol n w x y' z) := by
  intro fuel
  induction fuel with
  | zero =>
    intro y hf
    simp only [yLoop, List.not_mem_nil, false_iff, not_exists, not_and]
    intro n hn w x y' hy' _ hsol
    have := no_sol_above hN hn hsol
    have := c6_mono hy'
    rw [Nat.add_zero] at hf
    omega
  | succ fuel ih =>
    intro y hf
    by_cases hS : N < c8 z + c6 y
    · rw [yLoop, show Nat.blt N (c8 z + c6 y) = true from Nat.blt_eq.mpr hS, cond_true]
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro n hn w x y' hy' _ hsol
      have := no_sol_above hN hn hsol
      have := c6_mono hy'
      omega
    · have hb : Nat.blt N (c8 z + c6 y) = false := by
        cases hc : Nat.blt N (c8 z + c6 y)
        · rfl
        · exact absurd (Nat.blt_eq.mp hc) hS
      rw [yLoop, hb, cond_false, List.mem_append,
        mem_xLoop hN t 200 0 (by rw [Nat.zero_add]; omega),
        ih (y + 1) (by rw [show y + 1 + fuel = y + (fuel + 1) by ring]; exact hf)]
      constructor
      · rintro (⟨n, hn, w, x, -, rfl, hsol⟩ | ⟨n, hn, w, x, y', hy', rfl, hsol⟩)
        · exact ⟨n, hn, w, x, y, le_rfl, rfl, hsol⟩
        · exact ⟨n, hn, w, x, y', by omega, rfl, hsol⟩
      · rintro ⟨n, hn, w, x, y', hy', rfl, hsol⟩
        rcases Nat.eq_or_lt_of_le hy' with rfl | hlt
        · exact Or.inl ⟨n, hn, w, x, Nat.zero_le _, rfl, hsol⟩
        · exact Or.inr ⟨n, hn, w, x, y', hlt, rfl, hsol⟩

/-- A hit for `z`: a solution for a target in `ns` with this `z`. -/
def IsHitZ (ns : List ℕ) (z : ℕ) (t : Hit) : Prop :=
  ∃ n ∈ ns, ∃ w x y, t = (n, w, x, y, z) ∧ IsSol n w x y z

theorem mem_yLoop0 {ns : List ℕ} {N z : ℕ} (hN : ∀ n ∈ ns, n ≤ N) (hx : N < c4 200)
    (hy : N < c6 100) (t : Hit) : t ∈ yLoop ns N z 100 0 ↔ IsHitZ ns z t := by
  rw [mem_yLoop hN hx t 100 0 (by rw [Nat.zero_add]; omega)]
  constructor
  · rintro ⟨n, hn, w, x, y, -, rfl, hsol⟩
    exact ⟨n, hn, w, x, y, rfl, hsol⟩
  · rintro ⟨n, hn, w, x, y, rfl, hsol⟩
    exact ⟨n, hn, w, x, y, Nat.zero_le _, rfl, hsol⟩

/-- After the values `z' < z`, `acc` lists every hit. -/
def Inv (ns : List ℕ) (z : ℕ) (acc : List Hit) : Prop :=
  ∀ t, t ∈ acc ↔ ∃ z', z' < z ∧ IsHitZ ns z' t

theorem inv_zero (ns : List ℕ) : Inv ns 0 [] := by
  intro t; simp only [List.not_mem_nil, false_iff]; omega

theorem inv_step {ns : List ℕ} {N z : ℕ} {acc L acc' : List Hit} (hN : ∀ n ∈ ns, n ≤ N)
    (hx : N < c4 200) (hy : N < c6 100) (h : Inv ns z acc) (hs : yLoop ns N z 100 0 = L)
    (hacc : acc ++ L = acc') : Inv ns (z + 1) acc' := by
  intro t
  rw [← hacc, List.mem_append, h t, ← hs, mem_yLoop0 hN hx hy t]
  constructor
  · rintro (⟨z', h1, ht⟩ | ht)
    · exact ⟨z', by omega, ht⟩
    · exact ⟨z, by omega, ht⟩
  · rintro ⟨z', h1, ht⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h2 | rfl
    · exact Or.inl ⟨z', h2, ht⟩
    · exact Or.inr ht

theorem sol_iff {ns : List ℕ} {N Z : ℕ} {acc : List Hit} (hN : ∀ n ∈ ns, n ≤ N)
    (hInv : Inv ns Z acc) (hZ : N < c8 Z) :
    ∀ n ∈ ns, ∀ w x y z, IsSol n w x y z ↔ (n, w, x, y, z) ∈ acc := by
  intro n hn w x y z
  rw [hInv]
  constructor
  · intro hsol
    have h1 := no_sol_above hN hn hsol
    have hz : z < Z := by
      by_contra hc
      have := c8_mono (show Z ≤ z by omega)
      omega
    exact ⟨z, hz, n, hn, w, x, y, rfl, hsol⟩
  · rintro ⟨z', -, m, hm, w', x', y', ht, hsol⟩
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht
    exact hsol

theorem a_eq_length {ns : List ℕ} {N Z : ℕ} {acc : List Hit} (hN : ∀ n ∈ ns, n ≤ N)
    (hInv : Inv ns Z acc) (hZ : N < c8 Z) {n : ℕ} (hn : n ∈ ns)
    (hnd : ((acc.filter (fun t => t.1 = n)).map (fun t => t.2)).Nodup) :
    a n = ((acc.filter (fun t => t.1 = n)).map (fun t => t.2)).length := by
  have hset : {q : ℕ × ℕ × ℕ × ℕ | n = q.1 * (q.1 + 1) + (q.2.1 + 3).choose 4 +
      (q.2.2.1 + 5).choose 6 + (q.2.2.2 + 7).choose 8} =
      ↑((acc.filter (fun t => t.1 = n)).map (fun t => t.2)).toFinset := by
    ext ⟨w, x, y, z⟩
    simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    rw [show (n = w * (w + 1) + (x + 3).choose 4 + (y + 5).choose 6 + (z + 7).choose 8) =
      IsSol n w x y z from rfl, sol_iff hN hInv hZ n hn]
    constructor
    · intro h
      exact ⟨(n, w, x, y, z), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨m, t⟩, ⟨ht, rfl⟩, rfl⟩
      exact ht
  rw [a, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]


/-! ## Certificate -/

def nsM : List ℕ := [41215717, 41215718, 41215719]

theorem nsM_le : ∀ n ∈ nsM, n ≤ 41215719 := by decide

theorem hxM : 41215719 < c4 200 := by decide

theorem hyM : 41215719 < c6 100 := by decide

theorem hZM : 41215719 < c8 31 := by decide

def ACCM_25 : List Hit := [(41215719, 6346, 28, 27, 0), (41215717, 2924, 45, 51, 1), (41215717, 5080, 137, 17, 2), (41215719, 4834, 142, 20, 2), (41215719, 6324, 72, 7, 3), (41215719, 5283, 69, 43, 3), (41215719, 3683, 159, 6, 4), (41215719, 6004, 104, 7, 4), (41215717, 5333, 111, 38, 4), (41215719, 383, 102, 52, 4), (41215717, 3496, 4, 50, 5), (41215719, 1250, 171, 33, 6), (41215719, 4313, 135, 40, 6), (41215719, 1488, 123, 50, 6), (41215719, 2219, 0, 52, 6), (41215719, 6415, 32, 8, 7), (41215719, 6360, 25, 26, 7), (41215719, 6206, 53, 32, 7), (41215719, 4769, 56, 46, 7), (41215719, 2824, 64, 51, 7), (41215717, 3030, 165, 2, 9), (41215719, 4320, 151, 9, 9), (41215719, 6064, 71, 34, 10), (41215719, 3686, 137, 43, 10), (41215719, 1592, 173, 10, 11), (41215717, 372, 59, 53, 11), (41215719, 5605, 122, 14, 12), (41215719, 6310, 36, 28, 14), (41215717, 6321, 59, 23, 15), (41215719, 6081, 71, 33, 15), (41215717, 6041, 59, 35, 15), (41215719, 4045, 154, 0, 16), (41215719, 6250, 75, 21, 16), (41215719, 5683, 104, 34, 16), (41215717, 3426, 153, 37, 16), (41215719, 5655, 60, 40, 16), (41215717, 6330, 33, 2, 18), (41215719, 4913, 134, 31, 18), (41215719, 5278, 5, 43, 18), (41215719, 5277, 21, 43, 18), (41215719, 6052, 53, 28, 21), (41215719, 3600, 138, 41, 21), (41215717, 6073, 29, 5, 22), (41215719, 5398, 63, 39, 22), (41215717, 3671, 80, 46, 24), (41215719, 5492, 58, 11, 25), (41215717, 5391, 18, 30, 25), (41215717, 152, 161, 30, 25), (41215719, 4403, 116, 0, 26), (41215719, 5137, 28, 27, 26), (41215719, 1427, 151, 33, 26), (41215719, 4502, 2, 39, 26), (41215719, 4544, 36, 32, 27), (41215719, 1194, 139, 13, 28), (41215717, 2384, 26, 37, 29), (41215719, 447, 24, 42, 29), (41215719, 222, 87, 9, 30), (41215719, 1496, 52, 14, 30), (41215719, 1272, 36, 27, 30)]

def ACCM_0 : List Hit := []
def ACCM_1 : List Hit := ACCM_25.take 1
def ACCM_2 : List Hit := ACCM_25.take 2
def ACCM_3 : List Hit := ACCM_25.take 4
def ACCM_4 : List Hit := ACCM_25.take 6
def ACCM_5 : List Hit := ACCM_25.take 10
def ACCM_6 : List Hit := ACCM_25.take 11
def ACCM_7 : List Hit := ACCM_25.take 15
def ACCM_8 : List Hit := ACCM_25.take 20
def ACCM_9 : List Hit := ACCM_25.take 22
def ACCM_10 : List Hit := ACCM_25.take 24
def ACCM_11 : List Hit := ACCM_25.take 26
def ACCM_12 : List Hit := ACCM_25.take 27
def ACCM_13 : List Hit := ACCM_25.take 28
def ACCM_14 : List Hit := ACCM_25.take 31
def ACCM_15 : List Hit := ACCM_25.take 36
def ACCM_16 : List Hit := ACCM_25.take 40
def ACCM_17 : List Hit := ACCM_25.take 42
def ACCM_18 : List Hit := ACCM_25.take 44
def ACCM_19 : List Hit := ACCM_25.take 45
def ACCM_20 : List Hit := ACCM_25.take 48
def ACCM_21 : List Hit := ACCM_25.take 52
def ACCM_22 : List Hit := ACCM_25.take 53
def ACCM_23 : List Hit := ACCM_25.take 54
def ACCM_24 : List Hit := ACCM_25.take 56

set_option maxHeartbeats 0 in
theorem scanM : Inv nsM 31 ACCM_25 := by
  have h0 : Inv nsM 0 ACCM_0 := inv_zero nsM
  have c0 : yLoop nsM 41215719 0 100 0 = [(41215719, 6346, 28, 27, 0)] := by decide +kernel
  have h1 : Inv nsM 1 ACCM_1 :=
    inv_step nsM_le hxM hyM h0 c0 (by decide +kernel)
  have c1 : yLoop nsM 41215719 1 100 0 = [(41215717, 2924, 45, 51, 1)] := by decide +kernel
  have h2 : Inv nsM 2 ACCM_2 :=
    inv_step nsM_le hxM hyM h1 c1 (by decide +kernel)
  have c2 : yLoop nsM 41215719 2 100 0 = [(41215717, 5080, 137, 17, 2), (41215719, 4834, 142, 20, 2)] := by decide +kernel
  have h3 : Inv nsM 3 ACCM_3 :=
    inv_step nsM_le hxM hyM h2 c2 (by decide +kernel)
  have c3 : yLoop nsM 41215719 3 100 0 = [(41215719, 6324, 72, 7, 3), (41215719, 5283, 69, 43, 3)] := by decide +kernel
  have h4 : Inv nsM 4 ACCM_4 :=
    inv_step nsM_le hxM hyM h3 c3 (by decide +kernel)
  have c4 : yLoop nsM 41215719 4 100 0 = [(41215719, 3683, 159, 6, 4), (41215719, 6004, 104, 7, 4), (41215717, 5333, 111, 38, 4), (41215719, 383, 102, 52, 4)] := by decide +kernel
  have h5 : Inv nsM 5 ACCM_5 :=
    inv_step nsM_le hxM hyM h4 c4 (by decide +kernel)
  have c5 : yLoop nsM 41215719 5 100 0 = [(41215717, 3496, 4, 50, 5)] := by decide +kernel
  have h6 : Inv nsM 6 ACCM_6 :=
    inv_step nsM_le hxM hyM h5 c5 (by decide +kernel)
  have c6 : yLoop nsM 41215719 6 100 0 = [(41215719, 1250, 171, 33, 6), (41215719, 4313, 135, 40, 6), (41215719, 1488, 123, 50, 6), (41215719, 2219, 0, 52, 6)] := by decide +kernel
  have h7 : Inv nsM 7 ACCM_7 :=
    inv_step nsM_le hxM hyM h6 c6 (by decide +kernel)
  have c7 : yLoop nsM 41215719 7 100 0 = [(41215719, 6415, 32, 8, 7), (41215719, 6360, 25, 26, 7), (41215719, 6206, 53, 32, 7), (41215719, 4769, 56, 46, 7), (41215719, 2824, 64, 51, 7)] := by decide +kernel
  have h8 : Inv nsM 8 ACCM_8 :=
    inv_step nsM_le hxM hyM h7 c7 (by decide +kernel)
  have c8 : yLoop nsM 41215719 8 100 0 = [] := by decide +kernel
  have h9 : Inv nsM 9 ACCM_8 :=
    inv_step nsM_le hxM hyM h8 c8 (by decide +kernel)
  have c9 : yLoop nsM 41215719 9 100 0 = [(41215717, 3030, 165, 2, 9), (41215719, 4320, 151, 9, 9)] := by decide +kernel
  have h10 : Inv nsM 10 ACCM_9 :=
    inv_step nsM_le hxM hyM h9 c9 (by decide +kernel)
  have c10 : yLoop nsM 41215719 10 100 0 = [(41215719, 6064, 71, 34, 10), (41215719, 3686, 137, 43, 10)] := by decide +kernel
  have h11 : Inv nsM 11 ACCM_10 :=
    inv_step nsM_le hxM hyM h10 c10 (by decide +kernel)
  have c11 : yLoop nsM 41215719 11 100 0 = [(41215719, 1592, 173, 10, 11), (41215717, 372, 59, 53, 11)] := by decide +kernel
  have h12 : Inv nsM 12 ACCM_11 :=
    inv_step nsM_le hxM hyM h11 c11 (by decide +kernel)
  have c12 : yLoop nsM 41215719 12 100 0 = [(41215719, 5605, 122, 14, 12)] := by decide +kernel
  have h13 : Inv nsM 13 ACCM_12 :=
    inv_step nsM_le hxM hyM h12 c12 (by decide +kernel)
  have c13 : yLoop nsM 41215719 13 100 0 = [] := by decide +kernel
  have h14 : Inv nsM 14 ACCM_12 :=
    inv_step nsM_le hxM hyM h13 c13 (by decide +kernel)
  have c14 : yLoop nsM 41215719 14 100 0 = [(41215719, 6310, 36, 28, 14)] := by decide +kernel
  have h15 : Inv nsM 15 ACCM_13 :=
    inv_step nsM_le hxM hyM h14 c14 (by decide +kernel)
  have c15 : yLoop nsM 41215719 15 100 0 = [(41215717, 6321, 59, 23, 15), (41215719, 6081, 71, 33, 15), (41215717, 6041, 59, 35, 15)] := by decide +kernel
  have h16 : Inv nsM 16 ACCM_14 :=
    inv_step nsM_le hxM hyM h15 c15 (by decide +kernel)
  have c16 : yLoop nsM 41215719 16 100 0 = [(41215719, 4045, 154, 0, 16), (41215719, 6250, 75, 21, 16), (41215719, 5683, 104, 34, 16), (41215717, 3426, 153, 37, 16), (41215719, 5655, 60, 40, 16)] := by decide +kernel
  have h17 : Inv nsM 17 ACCM_15 :=
    inv_step nsM_le hxM hyM h16 c16 (by decide +kernel)
  have c17 : yLoop nsM 41215719 17 100 0 = [] := by decide +kernel
  have h18 : Inv nsM 18 ACCM_15 :=
    inv_step nsM_le hxM hyM h17 c17 (by decide +kernel)
  have c18 : yLoop nsM 41215719 18 100 0 = [(41215717, 6330, 33, 2, 18), (41215719, 4913, 134, 31, 18), (41215719, 5278, 5, 43, 18), (41215719, 5277, 21, 43, 18)] := by decide +kernel
  have h19 : Inv nsM 19 ACCM_16 :=
    inv_step nsM_le hxM hyM h18 c18 (by decide +kernel)
  have c19 : yLoop nsM 41215719 19 100 0 = [] := by decide +kernel
  have h20 : Inv nsM 20 ACCM_16 :=
    inv_step nsM_le hxM hyM h19 c19 (by decide +kernel)
  have c20 : yLoop nsM 41215719 20 100 0 = [] := by decide +kernel
  have h21 : Inv nsM 21 ACCM_16 :=
    inv_step nsM_le hxM hyM h20 c20 (by decide +kernel)
  have c21 : yLoop nsM 41215719 21 100 0 = [(41215719, 6052, 53, 28, 21), (41215719, 3600, 138, 41, 21)] := by decide +kernel
  have h22 : Inv nsM 22 ACCM_17 :=
    inv_step nsM_le hxM hyM h21 c21 (by decide +kernel)
  have c22 : yLoop nsM 41215719 22 100 0 = [(41215717, 6073, 29, 5, 22), (41215719, 5398, 63, 39, 22)] := by decide +kernel
  have h23 : Inv nsM 23 ACCM_18 :=
    inv_step nsM_le hxM hyM h22 c22 (by decide +kernel)
  have c23 : yLoop nsM 41215719 23 100 0 = [] := by decide +kernel
  have h24 : Inv nsM 24 ACCM_18 :=
    inv_step nsM_le hxM hyM h23 c23 (by decide +kernel)
  have c24 : yLoop nsM 41215719 24 100 0 = [(41215717, 3671, 80, 46, 24)] := by decide +kernel
  have h25 : Inv nsM 25 ACCM_19 :=
    inv_step nsM_le hxM hyM h24 c24 (by decide +kernel)
  have c25 : yLoop nsM 41215719 25 100 0 = [(41215719, 5492, 58, 11, 25), (41215717, 5391, 18, 30, 25), (41215717, 152, 161, 30, 25)] := by decide +kernel
  have h26 : Inv nsM 26 ACCM_20 :=
    inv_step nsM_le hxM hyM h25 c25 (by decide +kernel)
  have c26 : yLoop nsM 41215719 26 100 0 = [(41215719, 4403, 116, 0, 26), (41215719, 5137, 28, 27, 26), (41215719, 1427, 151, 33, 26), (41215719, 4502, 2, 39, 26)] := by decide +kernel
  have h27 : Inv nsM 27 ACCM_21 :=
    inv_step nsM_le hxM hyM h26 c26 (by decide +kernel)
  have c27 : yLoop nsM 41215719 27 100 0 = [(41215719, 4544, 36, 32, 27)] := by decide +kernel
  have h28 : Inv nsM 28 ACCM_22 :=
    inv_step nsM_le hxM hyM h27 c27 (by decide +kernel)
  have c28 : yLoop nsM 41215719 28 100 0 = [(41215719, 1194, 139, 13, 28)] := by decide +kernel
  have h29 : Inv nsM 29 ACCM_23 :=
    inv_step nsM_le hxM hyM h28 c28 (by decide +kernel)
  have c29 : yLoop nsM 41215719 29 100 0 = [(41215717, 2384, 26, 37, 29), (41215719, 447, 24, 42, 29)] := by decide +kernel
  have h30 : Inv nsM 30 ACCM_24 :=
    inv_step nsM_le hxM hyM h29 c29 (by decide +kernel)
  have c30 : yLoop nsM 41215719 30 100 0 = [(41215719, 222, 87, 9, 30), (41215719, 1496, 52, 14, 30), (41215719, 1272, 36, 27, 30)] := by decide +kernel
  have h31 : Inv nsM 31 ACCM_25 :=
    inv_step nsM_le hxM hyM h30 c30 (by decide +kernel)
  exact h31

theorem a_41215718 : a 41215718 = 0 := by
  have h : a 41215718 = (((ACCM_25).filter (fun t => t.1 = 41215718)).map (fun t => t.2)).length :=
    a_eq_length nsM_le scanM hZM (by decide) (by decide +kernel)
  rw [h]
  decide +kernel

/-- Sun's conjecture `a n > 0` for every `n ≥ 0` is false. -/
theorem not_conjecture : ¬ ∀ n : ℕ, 0 < a n := by
  intro h
  have := h 41215718
  rw [a_41215718] at this
  exact lt_irrefl 0 this

end OMA.S_oeis_a306571

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a306571.main) :=
  OMA.S_oeis_a306571.not_conjecture
