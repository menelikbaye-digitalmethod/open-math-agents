import OMAStatements.S_mse_2645263

/- The 2018 question asks whether these integer parts are all squares. Tito Piezas III
   identified the third exponent. The certificate below encloses its positive
   square root between k + 1/2 and k + 1 for an integer k at least one. -/

namespace MSE2645263

def binaryBlock (u v : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, j => (u, v * 2 ^ 256 * (j + 1), u)
  | d + 1, j =>
    let a := binaryBlock u v d j
    let b := binaryBlock u v d (j + 2 ^ d)
    (a.1 * b.1, a.2.1 * b.2.1, a.2.2 * b.2.1 + a.1 * b.2.2)

def binaryLoAt (s u v d : ℕ) : ℕ :=
  let b := binaryBlock u v d 0
  s * (b.2.1 + b.2.2) / b.2.1

def binaryLo : ℕ := binaryLoAt (2 ^ 5590000) 111546435 29 15

def squareBounds (bits steps low high : ℕ) : ℕ × ℕ :=
  Nat.rec (low, high) (fun _ ab =>
    ((ab.1 * ab.1) >>> bits, ((ab.2 * ab.2) >>> bits) + 1)) steps

def endCheck (bits : ℕ) (ab : ℕ × ℕ) : Bool :=
  let k := ab.1 >>> bits
  decide (0 < k ∧ k = ab.2 >>> bits ∧ 2 ^ bits < 2 * (ab.1 % 2 ^ bits))

/- A proposed numeral for each block is separately verified by the kernel.
   Interior nodes use the previously verified child bounds as exact values. -/

def seedJoin (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1*b.1, a.2.1*b.2.1, a.2.2*b.2.1 + a.1*b.2.2)

theorem seedJoin_link {d j : ℕ} {a b c : ℕ × ℕ × ℕ}
    (ha : a = binaryBlock 111546435 29 d j)
    (hb : b = binaryBlock 111546435 29 d (j + 2^d))
    (hc : c = seedJoin a b) :
    c = binaryBlock 111546435 29 (d+1) j := by
  rw [hc, ha, hb]
  rfl

def seedBlock11_0 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 0

theorem seedBlock11_0_eq : seedBlock11_0 = binaryBlock 111546435 29 11 0 :=
  by decide +kernel

def seedBlock11_1 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 2048

theorem seedBlock11_1_eq : seedBlock11_1 = binaryBlock 111546435 29 11 2048 :=
  by decide +kernel

def seedBlock11_2 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 4096

theorem seedBlock11_2_eq : seedBlock11_2 = binaryBlock 111546435 29 11 4096 :=
  by decide +kernel

def seedBlock11_3 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 6144

theorem seedBlock11_3_eq : seedBlock11_3 = binaryBlock 111546435 29 11 6144 :=
  by decide +kernel

def seedBlock11_4 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 8192

theorem seedBlock11_4_eq : seedBlock11_4 = binaryBlock 111546435 29 11 8192 :=
  by decide +kernel

def seedBlock11_5 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 10240

theorem seedBlock11_5_eq : seedBlock11_5 = binaryBlock 111546435 29 11 10240 :=
  by decide +kernel

def seedBlock11_6 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 12288

theorem seedBlock11_6_eq : seedBlock11_6 = binaryBlock 111546435 29 11 12288 :=
  by decide +kernel

def seedBlock11_7 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 14336

theorem seedBlock11_7_eq : seedBlock11_7 = binaryBlock 111546435 29 11 14336 :=
  by decide +kernel

def seedBlock11_8 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 16384

theorem seedBlock11_8_eq : seedBlock11_8 = binaryBlock 111546435 29 11 16384 :=
  by decide +kernel

def seedBlock11_9 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 18432

theorem seedBlock11_9_eq : seedBlock11_9 = binaryBlock 111546435 29 11 18432 :=
  by decide +kernel

def seedBlock11_10 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 20480

theorem seedBlock11_10_eq : seedBlock11_10 = binaryBlock 111546435 29 11 20480 :=
  by decide +kernel

def seedBlock11_11 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 22528

theorem seedBlock11_11_eq : seedBlock11_11 = binaryBlock 111546435 29 11 22528 :=
  by decide +kernel

def seedBlock11_12 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 24576

theorem seedBlock11_12_eq : seedBlock11_12 = binaryBlock 111546435 29 11 24576 :=
  by decide +kernel

def seedBlock11_13 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 26624

theorem seedBlock11_13_eq : seedBlock11_13 = binaryBlock 111546435 29 11 26624 :=
  by decide +kernel

def seedBlock11_14 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 28672

theorem seedBlock11_14_eq : seedBlock11_14 = binaryBlock 111546435 29 11 28672 :=
  by decide +kernel

def seedBlock11_15 : ℕ × ℕ × ℕ := eval% binaryBlock 111546435 29 11 30720

theorem seedBlock11_15_eq : seedBlock11_15 = binaryBlock 111546435 29 11 30720 :=
  by decide +kernel

def seedBlock12_0 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock11_0 seedBlock11_1

theorem seedBlock12_0_eq : seedBlock12_0 = binaryBlock 111546435 29 12 0 :=
  seedJoin_link (d := 11) (j := 0) seedBlock11_0_eq seedBlock11_1_eq (by decide +kernel)

def seedBlock12_1 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock11_2 seedBlock11_3

theorem seedBlock12_1_eq : seedBlock12_1 = binaryBlock 111546435 29 12 4096 :=
  seedJoin_link (d := 11) (j := 4096) seedBlock11_2_eq seedBlock11_3_eq (by decide +kernel)

def seedBlock12_2 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock11_4 seedBlock11_5

theorem seedBlock12_2_eq : seedBlock12_2 = binaryBlock 111546435 29 12 8192 :=
  seedJoin_link (d := 11) (j := 8192) seedBlock11_4_eq seedBlock11_5_eq (by decide +kernel)

def seedBlock12_3 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock11_6 seedBlock11_7

theorem seedBlock12_3_eq : seedBlock12_3 = binaryBlock 111546435 29 12 12288 :=
  seedJoin_link (d := 11) (j := 12288) seedBlock11_6_eq seedBlock11_7_eq (by decide +kernel)

def seedBlock12_4 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock11_8 seedBlock11_9

theorem seedBlock12_4_eq : seedBlock12_4 = binaryBlock 111546435 29 12 16384 :=
  seedJoin_link (d := 11) (j := 16384) seedBlock11_8_eq seedBlock11_9_eq (by decide +kernel)

def seedBlock12_5 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock11_10 seedBlock11_11

theorem seedBlock12_5_eq : seedBlock12_5 = binaryBlock 111546435 29 12 20480 :=
  seedJoin_link (d := 11) (j := 20480) seedBlock11_10_eq seedBlock11_11_eq (by decide +kernel)

def seedBlock12_6 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock11_12 seedBlock11_13

theorem seedBlock12_6_eq : seedBlock12_6 = binaryBlock 111546435 29 12 24576 :=
  seedJoin_link (d := 11) (j := 24576) seedBlock11_12_eq seedBlock11_13_eq (by decide +kernel)

def seedBlock12_7 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock11_14 seedBlock11_15

theorem seedBlock12_7_eq : seedBlock12_7 = binaryBlock 111546435 29 12 28672 :=
  seedJoin_link (d := 11) (j := 28672) seedBlock11_14_eq seedBlock11_15_eq (by decide +kernel)

def seedBlock13_0 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock12_0 seedBlock12_1

theorem seedBlock13_0_eq : seedBlock13_0 = binaryBlock 111546435 29 13 0 :=
  seedJoin_link (d := 12) (j := 0) seedBlock12_0_eq seedBlock12_1_eq (by decide +kernel)

def seedBlock13_1 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock12_2 seedBlock12_3

theorem seedBlock13_1_eq : seedBlock13_1 = binaryBlock 111546435 29 13 8192 :=
  seedJoin_link (d := 12) (j := 8192) seedBlock12_2_eq seedBlock12_3_eq (by decide +kernel)

def seedBlock13_2 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock12_4 seedBlock12_5

theorem seedBlock13_2_eq : seedBlock13_2 = binaryBlock 111546435 29 13 16384 :=
  seedJoin_link (d := 12) (j := 16384) seedBlock12_4_eq seedBlock12_5_eq (by decide +kernel)

def seedBlock13_3 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock12_6 seedBlock12_7

theorem seedBlock13_3_eq : seedBlock13_3 = binaryBlock 111546435 29 13 24576 :=
  seedJoin_link (d := 12) (j := 24576) seedBlock12_6_eq seedBlock12_7_eq (by decide +kernel)

def seedBlock14_0 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock13_0 seedBlock13_1

theorem seedBlock14_0_eq : seedBlock14_0 = binaryBlock 111546435 29 14 0 :=
  seedJoin_link (d := 13) (j := 0) seedBlock13_0_eq seedBlock13_1_eq (by decide +kernel)

def seedBlock14_1 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock13_2 seedBlock13_3

theorem seedBlock14_1_eq : seedBlock14_1 = binaryBlock 111546435 29 14 16384 :=
  seedJoin_link (d := 13) (j := 16384) seedBlock13_2_eq seedBlock13_3_eq (by decide +kernel)

def seedBlock15_0 : ℕ × ℕ × ℕ := eval% seedJoin seedBlock14_0 seedBlock14_1

theorem seedBlock15_0_eq : seedBlock15_0 = binaryBlock 111546435 29 15 0 :=
  seedJoin_link (d := 14) (j := 0) seedBlock14_0_eq seedBlock14_1_eq (by decide +kernel)


def scaledSeed (ab : ℕ × ℕ × ℕ) : ℕ := (2 ^ 5590000 * (ab.2.1 + ab.2.2)) / ab.2.1

def certifiedLo : ℕ := eval% scaledSeed seedBlock15_0

theorem certifiedLo_eq : certifiedLo = binaryLo :=
  (show certifiedLo = scaledSeed seedBlock15_0 by decide +kernel).trans
    (congrArg scaledSeed seedBlock15_0_eq)

theorem squareBounds_append (bits firstSteps nextSteps low high : ℕ) :
    squareBounds bits (firstSteps + nextSteps) low high =
      squareBounds bits nextSteps (squareBounds bits firstSteps low high).1
        (squareBounds bits firstSteps low high).2 := by
  induction nextSteps with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun ab : ℕ × ℕ =>
      ((ab.1 * ab.1) >>> bits, ((ab.2 * ab.2) >>> bits) + 1)) ih

theorem squareBounds_link {bits firstSteps nextSteps low high : ℕ} {a b : ℕ × ℕ}
    (h : squareBounds bits firstSteps low high = a)
    (h' : squareBounds bits nextSteps a.1 a.2 = b) :
    squareBounds bits (firstSteps + nextSteps) low high = b := by
  rw [squareBounds_append, h, h']

def checkpoint0 : ℕ × ℕ := (certifiedLo, certifiedLo + 2)

def checkpoint1 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint0.1 checkpoint0.2

theorem checkpoint1_eq : squareBounds 5590000 8 checkpoint0.1 checkpoint0.2 = checkpoint1 := by decide +kernel

def checkpoint2 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint1.1 checkpoint1.2

theorem checkpoint2_eq : squareBounds 5590000 8 checkpoint1.1 checkpoint1.2 = checkpoint2 := by decide +kernel

def checkpoint3 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint2.1 checkpoint2.2

theorem checkpoint3_eq : squareBounds 5590000 8 checkpoint2.1 checkpoint2.2 = checkpoint3 := by decide +kernel

def checkpoint4 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint3.1 checkpoint3.2

theorem checkpoint4_eq : squareBounds 5590000 8 checkpoint3.1 checkpoint3.2 = checkpoint4 := by decide +kernel

def checkpoint5 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint4.1 checkpoint4.2

theorem checkpoint5_eq : squareBounds 5590000 8 checkpoint4.1 checkpoint4.2 = checkpoint5 := by decide +kernel

def checkpoint6 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint5.1 checkpoint5.2

theorem checkpoint6_eq : squareBounds 5590000 8 checkpoint5.1 checkpoint5.2 = checkpoint6 := by decide +kernel

def checkpoint7 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint6.1 checkpoint6.2

theorem checkpoint7_eq : squareBounds 5590000 8 checkpoint6.1 checkpoint6.2 = checkpoint7 := by decide +kernel

def checkpoint8 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint7.1 checkpoint7.2

theorem checkpoint8_eq : squareBounds 5590000 8 checkpoint7.1 checkpoint7.2 = checkpoint8 := by decide +kernel

def checkpoint9 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint8.1 checkpoint8.2

theorem checkpoint9_eq : squareBounds 5590000 8 checkpoint8.1 checkpoint8.2 = checkpoint9 := by decide +kernel

def checkpoint10 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint9.1 checkpoint9.2

theorem checkpoint10_eq : squareBounds 5590000 8 checkpoint9.1 checkpoint9.2 = checkpoint10 := by decide +kernel

def checkpoint11 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint10.1 checkpoint10.2

theorem checkpoint11_eq : squareBounds 5590000 8 checkpoint10.1 checkpoint10.2 = checkpoint11 := by decide +kernel

def checkpoint12 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint11.1 checkpoint11.2

theorem checkpoint12_eq : squareBounds 5590000 8 checkpoint11.1 checkpoint11.2 = checkpoint12 := by decide +kernel

def checkpoint13 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint12.1 checkpoint12.2

theorem checkpoint13_eq : squareBounds 5590000 8 checkpoint12.1 checkpoint12.2 = checkpoint13 := by decide +kernel

def checkpoint14 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint13.1 checkpoint13.2

theorem checkpoint14_eq : squareBounds 5590000 8 checkpoint13.1 checkpoint13.2 = checkpoint14 := by decide +kernel

def checkpoint15 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint14.1 checkpoint14.2

theorem checkpoint15_eq : squareBounds 5590000 8 checkpoint14.1 checkpoint14.2 = checkpoint15 := by decide +kernel

def checkpoint16 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint15.1 checkpoint15.2

theorem checkpoint16_eq : squareBounds 5590000 8 checkpoint15.1 checkpoint15.2 = checkpoint16 := by decide +kernel

def checkpoint17 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint16.1 checkpoint16.2

theorem checkpoint17_eq : squareBounds 5590000 8 checkpoint16.1 checkpoint16.2 = checkpoint17 := by decide +kernel

def checkpoint18 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint17.1 checkpoint17.2

theorem checkpoint18_eq : squareBounds 5590000 8 checkpoint17.1 checkpoint17.2 = checkpoint18 := by decide +kernel

def checkpoint19 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint18.1 checkpoint18.2

theorem checkpoint19_eq : squareBounds 5590000 8 checkpoint18.1 checkpoint18.2 = checkpoint19 := by decide +kernel

def checkpoint20 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint19.1 checkpoint19.2

theorem checkpoint20_eq : squareBounds 5590000 8 checkpoint19.1 checkpoint19.2 = checkpoint20 := by decide +kernel

def checkpoint21 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint20.1 checkpoint20.2

theorem checkpoint21_eq : squareBounds 5590000 8 checkpoint20.1 checkpoint20.2 = checkpoint21 := by decide +kernel

def checkpoint22 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint21.1 checkpoint21.2

theorem checkpoint22_eq : squareBounds 5590000 8 checkpoint21.1 checkpoint21.2 = checkpoint22 := by decide +kernel

def checkpoint23 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint22.1 checkpoint22.2

theorem checkpoint23_eq : squareBounds 5590000 8 checkpoint22.1 checkpoint22.2 = checkpoint23 := by decide +kernel

def checkpoint24 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint23.1 checkpoint23.2

theorem checkpoint24_eq : squareBounds 5590000 8 checkpoint23.1 checkpoint23.2 = checkpoint24 := by decide +kernel

def checkpoint25 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint24.1 checkpoint24.2

theorem checkpoint25_eq : squareBounds 5590000 8 checkpoint24.1 checkpoint24.2 = checkpoint25 := by decide +kernel

def checkpoint26 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint25.1 checkpoint25.2

theorem checkpoint26_eq : squareBounds 5590000 8 checkpoint25.1 checkpoint25.2 = checkpoint26 := by decide +kernel

def checkpoint27 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint26.1 checkpoint26.2

theorem checkpoint27_eq : squareBounds 5590000 8 checkpoint26.1 checkpoint26.2 = checkpoint27 := by decide +kernel

def checkpoint28 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint27.1 checkpoint27.2

theorem checkpoint28_eq : squareBounds 5590000 8 checkpoint27.1 checkpoint27.2 = checkpoint28 := by decide +kernel

def checkpoint29 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint28.1 checkpoint28.2

theorem checkpoint29_eq : squareBounds 5590000 8 checkpoint28.1 checkpoint28.2 = checkpoint29 := by decide +kernel

def checkpoint30 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint29.1 checkpoint29.2

theorem checkpoint30_eq : squareBounds 5590000 8 checkpoint29.1 checkpoint29.2 = checkpoint30 := by decide +kernel

def checkpoint31 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint30.1 checkpoint30.2

theorem checkpoint31_eq : squareBounds 5590000 8 checkpoint30.1 checkpoint30.2 = checkpoint31 := by decide +kernel

def checkpoint32 : ℕ × ℕ := eval% squareBounds 5590000 8 checkpoint31.1 checkpoint31.2

theorem checkpoint32_eq : squareBounds 5590000 8 checkpoint31.1 checkpoint31.2 = checkpoint32 := by decide +kernel

theorem checkpoint_final : endCheck 5590000 checkpoint32 = true := by decide +kernel

theorem checkedEndpoints :
    endCheck 5590000 (squareBounds 5590000 256 binaryLo (binaryLo + 2)) = true := by
  have h0 : squareBounds 5590000 0 binaryLo (binaryLo + 2) = checkpoint0 := by
    rw [← certifiedLo_eq]
    rfl
  have h1 := squareBounds_link h0 checkpoint1_eq
  have h2 := squareBounds_link h1 checkpoint2_eq
  have h3 := squareBounds_link h2 checkpoint3_eq
  have h4 := squareBounds_link h3 checkpoint4_eq
  have h5 := squareBounds_link h4 checkpoint5_eq
  have h6 := squareBounds_link h5 checkpoint6_eq
  have h7 := squareBounds_link h6 checkpoint7_eq
  have h8 := squareBounds_link h7 checkpoint8_eq
  have h9 := squareBounds_link h8 checkpoint9_eq
  have h10 := squareBounds_link h9 checkpoint10_eq
  have h11 := squareBounds_link h10 checkpoint11_eq
  have h12 := squareBounds_link h11 checkpoint12_eq
  have h13 := squareBounds_link h12 checkpoint13_eq
  have h14 := squareBounds_link h13 checkpoint14_eq
  have h15 := squareBounds_link h14 checkpoint15_eq
  have h16 := squareBounds_link h15 checkpoint16_eq
  have h17 := squareBounds_link h16 checkpoint17_eq
  have h18 := squareBounds_link h17 checkpoint18_eq
  have h19 := squareBounds_link h18 checkpoint19_eq
  have h20 := squareBounds_link h19 checkpoint20_eq
  have h21 := squareBounds_link h20 checkpoint21_eq
  have h22 := squareBounds_link h21 checkpoint22_eq
  have h23 := squareBounds_link h22 checkpoint23_eq
  have h24 := squareBounds_link h23 checkpoint24_eq
  have h25 := squareBounds_link h24 checkpoint25_eq
  have h26 := squareBounds_link h25 checkpoint26_eq
  have h27 := squareBounds_link h26 checkpoint27_eq
  have h28 := squareBounds_link h27 checkpoint28_eq
  have h29 := squareBounds_link h28 checkpoint29_eq
  have h30 := squareBounds_link h29 checkpoint30_eq
  have h31 := squareBounds_link h30 checkpoint31_eq
  have h32 := squareBounds_link h31 checkpoint32_eq
  exact (congrArg (endCheck 5590000) h32).trans checkpoint_final

theorem binaryBlock_den_pos {u v : ℕ} (hv : 0 < v) (d j : ℕ) :
    0 < (binaryBlock u v d j).2.1 := by
  induction d generalizing j with
  | zero => change 0 < v * 2 ^ 256 * (j + 1); positivity
  | succ d ih => exact Nat.mul_pos (ih _) (ih _)

theorem binaryBlock_spec {u v : ℕ} (f : ℕ → ℝ)
    (hf : ∀ j, f j * u = f (j + 1) * ((v * 2 ^ 256 * (j + 1) : ℕ) : ℝ))
    (d j : ℕ) :
    f j * (binaryBlock u v d j).1 =
        f (j + 2 ^ d) * (binaryBlock u v d j).2.1 ∧
    f j * (binaryBlock u v d j).2.2 =
        (∑ k ∈ Finset.range (2 ^ d), f (j + k + 1)) * (binaryBlock u v d j).2.1 := by
  induction d generalizing j with
  | zero => simpa only [binaryBlock, pow_zero, Finset.sum_range_one, Nat.add_zero] using
      And.intro (hf j) (hf j)
  | succ d ih =>
    have h₁ := ih j
    have h₂ := ih (j + 2 ^ d)
    let a := binaryBlock u v d j
    let b := binaryBlock u v d (j + 2 ^ d)
    change f j * ((a.1 * b.1 : ℕ) : ℝ) = f (j + 2 ^ (d + 1)) * ((a.2.1 * b.2.1 : ℕ) : ℝ) ∧
      f j * ((a.2.2 * b.2.1 + a.1 * b.2.2 : ℕ) : ℝ) =
      (∑ k ∈ Finset.range (2 ^ (d+1)), f (j+k+1)) * ((a.2.1 * b.2.1 : ℕ) : ℝ)
    rw [pow_succ', two_mul, Finset.sum_range_add]
    push_cast
    change f j * a.1 = _ ∧ f j * a.2.2 = _ at h₁
    change f (j + 2 ^ d) * b.1 = _ ∧ f (j + 2 ^ d) * b.2.2 = _ at h₂
    simp only [← Nat.add_assoc]
    constructor
    · linear_combination (b.1 : ℝ) * h₁.1 + (a.2.1 : ℝ) * h₂.1
    · linear_combination (b.2.1 : ℝ) * h₁.2 + (b.2.2 : ℝ) * h₁.1 + (a.2.1 : ℝ) * h₂.2

theorem binaryBlock_taylor (u v d : ℕ) (hv : 0 < v) :
    let b := binaryBlock u v d 0
    ((b.2.1 + b.2.2 : ℕ) : ℝ) / b.2.1 =
        ∑ k ∈ Finset.range (2 ^ d + 1), ((u : ℝ) / (v * (2 : ℝ)^256)) ^ k / k.factorial := by
  let f (k : ℕ) := ((u : ℝ) / (v * (2 : ℝ)^256)) ^ k / k.factorial
  let b := binaryBlock u v d 0
  have hf (j : ℕ) : f j * u = f (j+1) * ((v * 2 ^ 256 * (j+1) : ℕ) : ℝ) := by
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    simp only [f, Nat.factorial_succ, pow_succ _ j, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    field_simp
  have h := (binaryBlock_spec f hf d 0).2
  change _ * (b.2.2 : ℝ) = _ * (b.2.1 : ℝ) at h
  have hzero : f 0 = 1 := by simp [f]
  simp only [hzero, one_mul, Nat.zero_add] at h
  change ((b.2.1 + b.2.2 : ℕ) : ℝ) / b.2.1 = ∑ k ∈ Finset.range (2 ^ d + 1), f k
  rw [Finset.sum_range_succ', hzero]
  have hpos : 0 < (b.2.1 : ℝ) := by exact_mod_cast binaryBlock_den_pos (u := u) hv d 0
  apply (div_eq_iff hpos.ne').mpr
  push_cast
  linear_combination h

theorem binaryLoAt_partial (s u v d : ℕ) (hv : 0 < v) :
    let x := (u : ℝ) / (v * (2 : ℝ)^256)
    let z := (s : ℝ) * ∑ k ∈ Finset.range (2 ^ d + 1), x ^ k / k.factorial
    (binaryLoAt s u v d : ℝ) ≤ z ∧ z ≤ (binaryLoAt s u v d : ℝ) + 1 := by
  let b := binaryBlock u v d 0
  let a := s * (b.2.1 + b.2.2)
  have ht := binaryBlock_taylor u v d hv
  dsimp only at ht ⊢
  rw [← ht]
  change ((a / b.2.1 : ℕ) : ℝ) ≤ (s : ℝ) * (((b.2.1 + b.2.2 : ℕ) : ℝ) / b.2.1) ∧
      (s : ℝ) * (((b.2.1 + b.2.2 : ℕ) : ℝ) / b.2.1) ≤ ((a / b.2.1 : ℕ) : ℝ) + 1
  rw [← mul_div_assoc, ← Nat.cast_mul]
  have hb := binaryBlock_den_pos (u := u) hv d 0
  have hb' : 0 < (b.2.1 : ℝ) := by exact_mod_cast hb
  refine ⟨Nat.cast_div_le, (div_le_iff₀ hb').mpr ?_⟩
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le.trans_eq (Nat.mul_comm _ _)

theorem binary_partial_exp_le (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (n : ℕ) (hn : 0 < n) :
    Real.exp x ≤ (∑ j ∈ Finset.range n, x^j / j.factorial) + 2 * x^n := by
  apply (Real.exp_bound' hx hx' hn).trans
  refine add_le_add le_rfl ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hden : (n : ℝ) ≤ (n.factorial : ℝ) * n := by
    simpa using mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg n)
  apply (div_le_iff₀ (mul_pos (by positivity) (by positivity : (0 : ℝ) < n))).mpr
  have h := mul_le_mul_of_nonneg_left (show (n : ℝ) + 1 ≤ 2 * ((n.factorial : ℝ) * n)
    by linarith) (pow_nonneg hx n)
  linarith only [h]

theorem binaryLoAt_exp (s u v d : ℕ) (hv : 0 < v) :
    let x := (u : ℝ) / (v * (2 : ℝ)^256)
    x ≤ 1 → (s : ℝ) * (2 * x ^ (2 ^ d + 1)) ≤ 1 →
    (binaryLoAt s u v d : ℝ) ≤ (s : ℝ) * Real.exp x ∧
    (s : ℝ) * Real.exp x ≤ (binaryLoAt s u v d : ℝ) + 2 := by
  intro x hx ht
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hn : 0 < 2^d + 1 := Nat.zero_lt_succ _
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hp := binaryLoAt_partial s u v d hv
  let z := (s : ℝ) * ∑ k ∈ Finset.range (2 ^ d + 1), x ^ k / k.factorial
  change (binaryLoAt s u v d : ℝ) ≤ z ∧ z ≤ (binaryLoAt s u v d : ℝ) + 1 at hp
  have hlo := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx₀ (2^d+1)) hs
  have hhi := mul_le_mul_of_nonneg_left (binary_partial_exp_le x hx₀ hx _ hn) hs
  rw [mul_add] at hhi
  exact ⟨hp.1.trans hlo, hhi.trans ((add_le_add hp.2 ht).trans_eq (by ring))⟩

theorem binary_bounds :
    (binaryLo : ℝ) ≤ (2 : ℝ) ^ 5590000 * Real.exp (111546435 / (29 * (2 : ℝ)^256)) ∧
        (2 : ℝ) ^ 5590000 * Real.exp (111546435 / (29 * (2 : ℝ)^256)) ≤
          (binaryLo : ℝ) + 2 := by
  let x : ℝ := 111546435 / (29 * (2 : ℝ)^256)
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hx₁ : x ≤ 1 := by norm_num [x]
  have hx : x ≤ ((2 : ℝ)^234)⁻¹ := by norm_num [x]
  have hpow := pow_le_pow_left₀ hx₀ hx (2^15+1 : ℕ)
  rw [inv_pow, ← pow_mul] at hpow
  have hexp : (5590000 : ℕ) + 1 ≤ 234 * (2^15+1) := by decide
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  have htail : (2 : ℝ)^5590000 * (2*x^(2^15+1 : ℕ)) ≤ 1 := by
    calc
      _ = (2 : ℝ)^(5590000+1) * x^(2^15+1 : ℕ) := by rw [pow_succ (2:ℝ) 5590000, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one (by positivity)).mpr h
  have hb := binaryLoAt_exp (2^5590000) 111546435 29 15 (by decide)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hb
  exact hb hx₁ htail

end MSE2645263

namespace MSE2645263



theorem rounded_square (bits a b : ℕ) (y : ℝ) (hy : 0 ≤ y)
    (ha : (a : ℝ) ≤ ((2 ^ bits : ℕ) : ℝ) * y)
    (hb : ((2 ^ bits : ℕ) : ℝ) * y ≤ b) :
    ((((a * a) >>> bits : ℕ) : ℝ) ≤ ((2 ^ bits : ℕ) : ℝ) * y ^ 2) ∧
    (((2 ^ bits : ℕ) : ℝ) * y ^ 2 ≤ (((b * b) >>> bits) + 1 : ℕ)) := by
  simp only [Nat.shiftRight_eq_div_pow]
  let S : ℕ := 2 ^ bits
  have hs : 0 < S := by dsimp [S]; positivity
  have hsr : 0 < (S : ℝ) := by exact_mod_cast hs
  change (a : ℝ) ≤ (S : ℝ) * y at ha
  change (S : ℝ) * y ≤ b at hb
  change (((a * a / S : ℕ) : ℝ) ≤ (S : ℝ) * y ^ 2) ∧
    ((S : ℝ) * y ^ 2 ≤ (((b * b) / S + 1 : ℕ) : ℝ))
  have low : ((a * a / S : ℕ) : ℝ) * (S : ℝ) ≤ (a : ℝ) * a := by
    exact_mod_cast Nat.div_mul_le_self (a*a) S
  have upper : b * b ≤ (b * b / S + 1) * S :=
    (Nat.lt_mul_div_succ (b*b) hs).le.trans_eq (Nat.mul_comm _ _)
  have high : (b : ℝ) * b ≤ (((b * b) / S + 1 : ℕ) : ℝ) * (S : ℝ) := by
    exact_mod_cast upper
  constructor
  · apply le_of_mul_le_mul_right (a := (S : ℝ))
    · nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (a : ℝ)) ha 2]
    · exact hsr
  · apply le_of_mul_le_mul_right (a := (S : ℝ))
    · nlinarith [pow_le_pow_left₀ (mul_nonneg hsr.le hy) hb 2]
    · exact hsr

theorem squareBounds_enclose (bits steps low high : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hl : (low : ℝ) ≤ ((2 ^ bits : ℕ) : ℝ) * x)
    (hu : ((2 ^ bits : ℕ) : ℝ) * x ≤ high) :
    ((squareBounds bits steps low high).1 : ℝ) ≤ ((2 ^ bits : ℕ) : ℝ) * x ^ (2 ^ steps) ∧
    ((2 ^ bits : ℕ) : ℝ) * x ^ (2 ^ steps) ≤ ((squareBounds bits steps low high).2 : ℝ) := by
  induction steps with
  | zero => simpa [squareBounds] using And.intro hl hu
  | succ n ih =>
    simpa only [squareBounds, Nat.rec_add_one, pow_succ (2 : ℕ), pow_mul] using
      rounded_square bits (squareBounds bits n low high).1 (squareBounds bits n low high).2
        (x ^ (2 ^ n)) (pow_nonneg hx _) ih.1 ih.2

theorem endCheck_encloses (bits : ℕ) (ab : ℕ × ℕ) (y : ℝ)
    (hl : (ab.1 : ℝ) ≤ ((2 ^ bits : ℕ) : ℝ) * y)
    (hu : ((2 ^ bits : ℕ) : ℝ) * y ≤ (ab.2 : ℝ))
    (he : endCheck bits ab = true) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) + 1 / 2 < y ∧ y < (k : ℝ) + 1 := by
  let S : ℕ := 2 ^ bits
  have hs : 0 < S := by dsimp [S]; positivity
  have hsr : 0 < (S : ℝ) := by exact_mod_cast hs
  simp only [endCheck, decide_eq_true_eq, Nat.shiftRight_eq_div_pow] at he
  let k := ab.1 / S
  obtain ⟨hk, hk', hf⟩ := he
  change k = ab.2 / S at hk'
  have h1 : S * (2 * k + 1) < 2 * ab.1 := by
    have ha : ab.1 % S + S * k = ab.1 := Nat.mod_add_div _ _
    change S < 2 * (ab.1 % S) at hf
    calc
      S * (2 * k + 1) = 2 * (S * k) + S := by ring
      _ < 2 * (S * k) + 2 * (ab.1 % S) := by omega
      _ = 2 * ab.1 := by omega
  have h2 : ab.2 < S * (k + 1) := by
    have ha := Nat.mod_add_div ab.2 S
    have hb := Nat.mod_lt ab.2 hs
    rw [← hk'] at ha
    rw [Nat.mul_add_one]
    omega
  have h1' : (S : ℝ) * (2 * (k : ℝ) + 1) < 2 * (ab.1 : ℝ) := by exact_mod_cast h1
  have h2' : (ab.2 : ℝ) < (S : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h2
  change (ab.1 : ℝ) ≤ (S : ℝ) * y at hl
  change (S : ℝ) * y ≤ (ab.2 : ℝ) at hu
  refine ⟨k, hk, ?_, ?_⟩
  · apply (mul_lt_mul_iff_right₀ hsr).mp
    nlinarith
  · exact (mul_lt_mul_iff_right₀ hsr).mp (hu.trans_lt h2')

theorem square_floor_not_square {k : ℕ} {y : ℝ}
    (hk : 1 ≤ k) (hlo : (k : ℝ) + 1 / 2 < y) (hhi : y < (k : ℝ) + 1) :
    ¬ IsSquare ⌊y ^ 2⌋ := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy : 0 ≤ y := by linarith
  have hlow : (k : ℤ) ^ 2 + 1 ≤ ⌊y ^ 2⌋ := by
    apply Int.le_floor.mpr
    push_cast
    nlinarith [(sq_lt_sq₀ (by positivity : (0 : ℝ) ≤ k + 1/2) hy).mpr hlo]
  have hhigh : ⌊y ^ 2⌋ < ((k : ℤ) + 1) ^ 2 := by
    apply Int.floor_lt.mpr
    push_cast
    exact (sq_lt_sq₀ hy (by positivity)).mpr hhi
  rintro ⟨r, hr⟩
  have hr' : ⌊y ^ 2⌋ = |r| ^ 2 := by rw [sq_abs]; simpa only [pow_two] using hr
  rw [hr'] at hlow hhigh
  have hleft : (k : ℤ) < |r| := (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mp (by omega)
  have hright : |r| < (k : ℤ) + 1 :=
    (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hhigh
  omega

open OMA.S_mse_2645263

def firstTen (i : ℕ) : ℕ := ([0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ)[i]?.getD 0

theorem prime_values (i : ℕ) (hi : i ∈ Finset.Icc 1 10) : p i = firstTen i := by
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hi
  have hprime : (firstTen i).Prime := by interval_cases i <;> decide
  have hc : Nat.count Nat.Prime (firstTen i) = i-1 := by interval_cases i <;> decide
  rw [p, ← hc, Nat.nth_count hprime]

theorem primorial_nine : OMA.S_mse_2645263.primorial 9 = 223092870 := by
  unfold OMA.S_mse_2645263.primorial
  calc
    _ = ∏ i ∈ Finset.Icc 1 9, firstTen i := Finset.prod_congr rfl fun i hi =>
      prime_values i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩)
    _ = _ := by decide

theorem disprove_from_bounds {bits steps lo hi : ℕ}
    (hl : (lo : ℝ) ≤ ((2 ^ bits : ℕ) : ℝ) * Real.exp (111546435 / (29 * (2 : ℝ) ^ steps)))
    (hu : ((2 ^ bits : ℕ) : ℝ) * Real.exp (111546435 / (29 * (2 : ℝ) ^ steps)) ≤ hi)
    (he : endCheck bits (squareBounds bits steps lo hi) = true) :
    ¬ (∀ n : ℕ, 1 ≤ n → IsSquare ⌊Real.exp ((OMA.S_mse_2645263.primorial (n ^ 2) : ℝ) / p (n ^ 2 + 1))⌋) := by
  let x : ℝ := 111546435 / (29 * (2 : ℝ) ^ steps)
  obtain ⟨h1, h2⟩ := squareBounds_enclose bits steps lo hi (Real.exp x) (Real.exp_pos _).le hl hu
  obtain ⟨k, hk, hlo, hhi⟩ := endCheck_encloses bits _ _ h1 h2 he
  have hy : (Real.exp x) ^ (2 ^ steps) = Real.exp (111546435 / 29) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [x]
    push_cast
    field_simp
  rw [hy] at hlo hhi
  have hn := square_floor_not_square hk hlo hhi
  have heq : Real.exp (223092870 / 29) = Real.exp (111546435 / 29) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hten : p 10 = 29 := (prime_values 10 (by decide)).trans (by decide)
  intro h
  apply hn
  have h3 := h 3 (by decide)
  change IsSquare ⌊Real.exp ((OMA.S_mse_2645263.primorial 9 : ℝ) / p 10)⌋ at h3
  simpa only [primorial_nine, hten, Nat.cast_ofNat, heq] using h3

end MSE2645263


theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2645263.main) := by
  apply MSE2645263.disprove_from_bounds (bits := 5590000) (steps := 256)
    (lo := MSE2645263.binaryLo) (hi := MSE2645263.binaryLo + 2)
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using MSE2645263.binary_bounds.1
  · simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] using MSE2645263.binary_bounds.2
  · exact MSE2645263.checkedEndpoints
