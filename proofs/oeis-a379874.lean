import OMAStatements.S_oeis_a379874

/-!
# Surjectivity of A377091 / A379874

We prove `OMA.S_oeis_a379874.main` by an elementary frontier/hole-filling induction at the
half-square milestones `M k = k * k / 2` for `k ≥ 29`, after verifying the initial 854 steps.
-/

namespace A379874Proof

open OMA.S_oeis_a379874

/-- Bijection from `ℤ` to `ℕ` matching the ordering of `decode`. -/
def encode (z : ℤ) : ℕ :=
  if 0 < z then 2 * z.natAbs - 1 else 2 * z.natAbs

/-- Signed integer at side `s` (`true` for positive, `false` for negative) and magnitude `x`. -/
def pt (s : Bool) (x : ℕ) : ℤ :=
  if s then (x : ℤ) else -(x : ℤ)

/-- Last element of `walk n`. -/
noncomputable def walkLast (n : ℕ) : ℤ :=
  (walk n).getLast?.getD 0

/-- Half-square milestone `⌊k^2 / 2⌋`. -/
def M (k : ℕ) : ℕ := k * k / 2

lemma decode_encode (z : ℤ) : decode (encode z) = z := by
  unfold decode encode
  split_ifs with h1 h2 h3 <;> omega

lemma encode_decode (k : ℕ) : encode (decode k) = k := by
  unfold decode encode
  split_ifs with h1 h2 h3 <;> omega

lemma decode_injective : Function.Injective decode := by
  intro a b h
  have := congrArg encode h
  simpa [encode_decode] using this

lemma encode_injective : Function.Injective encode := by
  intro a b h
  have := congrArg decode h
  simpa [decode_encode] using this

lemma encode_pt_true {x : ℕ} (hx : 0 < x) : encode (pt true x) = 2 * x - 1 := by
  unfold encode pt
  simp only [↓reduceIte]
  split_ifs <;> omega

lemma encode_pt_false (x : ℕ) : encode (pt false x) = 2 * x := by
  unfold encode pt
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

lemma encode_pt_lt_pt {s₁ s₂ : Bool} {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hlt : x₁ < x₂) : encode (pt s₁ x₁) < encode (pt s₂ x₂) := by
  cases s₁ <;> cases s₂ <;> simp [encode_pt_true, encode_pt_false, hx₁, hx₂] <;> omega

lemma pt_inj {s : Bool} {x y : ℕ} (h : pt s x = pt s y) : x = y := by
  cases s <;> simp [pt] at h <;> omega

lemma pt_ne_zero {s : Bool} {x : ℕ} (hx : 0 < x) : pt s x ≠ 0 := by
  cases s <;> simp [pt] <;> omega

lemma pt_ne_opp {s : Bool} {x y : ℕ} (hx : 0 < x) (_hy : 0 < y) :
    pt s x ≠ pt (!s) y := by
  cases s <;> simp [pt] <;> omega

lemma pt_sub_opp_abs (s : Bool) (x y : ℕ) :
    |pt s x - pt (!s) y| = (x : ℤ) + (y : ℤ) := by
  cases s <;> simp [pt]
  · rw [abs_of_nonpos (by omega)]; omega
  · positivity

lemma pt_sub_same_abs (s : Bool) (x y : ℕ) :
    |pt s x - pt s y| = |(x : ℤ) - (y : ℤ)| := by
  cases s <;> simp [pt]
  rw [show -(x : ℤ) + (y : ℤ) = -((x : ℤ) - (y : ℤ)) by omega, abs_neg]

lemma M_sq (k : ℕ) : k * k = 2 * M k + k % 2 := by
  unfold M
  have h1 := Nat.div_add_mod (k * k) 2
  have h2 : k * k % 2 = k % 2 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  omega

lemma M_step (k : ℕ) : 2 * M (k + 1) + (k + 1) % 2 = (k + 1) * (k + 1) :=
  (M_sq (k + 1)).symm

lemma M_diff_ge {k : ℕ} (_hk : 1 ≤ k) : M (k + 1) ≥ M k + k := by
  have h1 := M_sq k
  have h2 := M_sq (k + 1)
  have h3 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
  omega

lemma walk_succ (n : ℕ) :
    walk (n + 1) = walk n ++ [decode (sInf {k | decode k ∉ walk n ∧
      ∃ c : ℕ, 0 < c ∧ |walkLast n - decode k| = (c : ℤ) ^ 2})] := rfl

lemma walkLast_zero : walkLast 0 = 0 := rfl

lemma walkLast_succ (n : ℕ) :
    walkLast (n + 1) = decode (sInf {k | decode k ∉ walk n ∧
      ∃ c : ℕ, 0 < c ∧ |walkLast n - decode k| = (c : ℤ) ^ 2}) := by
  simp [walkLast, walk_succ]

lemma walk_step_eq_of_lt {n : ℕ} {z : ℤ}
    (hz_not : z ∉ walk n)
    (hz_sq : ∃ c : ℕ, 0 < c ∧ |walkLast n - z| = (c : ℤ) ^ 2)
    (hmin : ∀ w : ℤ, encode w < encode z →
      (∃ c : ℕ, 0 < c ∧ |walkLast n - w| = (c : ℤ) ^ 2) → w ∈ walk n) :
    walk (n + 1) = walk n ++ [z] ∧ walkLast (n + 1) = z := by
  let S : Set ℕ := {k | decode k ∉ walk n ∧
    ∃ c : ℕ, 0 < c ∧ |walkLast n - decode k| = (c : ℤ) ^ 2}
  have hmem : encode z ∈ S := by
    refine ⟨?_, ?_⟩
    · simpa [decode_encode] using hz_not
    · simpa [decode_encode] using hz_sq
  have hle : sInf S ≤ encode z := Nat.sInf_le hmem
  have hge : encode z ≤ sInf S := by
    apply le_csInf ⟨encode z, hmem⟩
    intro k hk
    by_contra hlt
    have hklt : k < encode z := Nat.lt_of_not_le hlt
    have hmemw : decode k ∈ walk n := by
      apply hmin (decode k)
      · simpa [encode_decode] using hklt
      · exact hk.2
    exact hk.1 hmemw
  have hs : sInf S = encode z := le_antisymm hle hge
  have hdec : decode (sInf S) = z := by rw [hs, decode_encode]
  constructor
  · rw [walk_succ, hdec]
  · rw [walkLast_succ, hdec]

/-- Milestone invariant at half-square `M k`. -/
def Good (k n : ℕ) : Prop :=
  ∃ (s : Bool) (P_act st L_pas mask : ℕ),
    M k + 10 ≤ P_act ∧ P_act ≤ M k + 13 ∧
    st ≤ 2 ∧
    M k - 1 ≤ L_pas ∧ L_pas ≤ M k + 5 ∧
    mask ≤ 4 ∧
    walkLast n = pt s (P_act - st) ∧
    (0 : ℤ) ∈ walk n ∧
    (∀ x : ℕ, 1 ≤ x → (pt s x ∈ walk n ↔ x ≤ P_act)) ∧
    (∀ y : ℕ, 1 ≤ y → (pt (!s) y ∈ walk n ↔
      y ≤ L_pas ∨ (L_pas + 2 ≤ y ∧ y ≤ L_pas + 4 ∧ mask.testBit (y - L_pas - 2) = true)))

/-! ### Base Case `Good 29 854` via Binary Certificate Tree -/

def checkSmaller (mask : ℕ) (prev : ℤ) (k : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 =>
    let sq : ℤ := ((c + 1) * (c + 1) : ℕ)
    let e1 := encode (prev + sq)
    let e2 := encode (prev - sq)
    let ok1 := !(e1 < k) || mask.testBit e1
    let ok2 := !(e2 < k) || mask.testBit e2
    ok1 && ok2 && checkSmaller mask prev k c

def checkStep (mask : ℕ) (prev : ℤ) (k c cmax : ℕ) : Bool :=
  let z := decode k
  !(mask.testBit k) &&
  (0 < c) &&
  ((prev - z).natAbs == c * c) &&
  (prev.natAbs + (k + 1) / 2 < cmax * cmax) &&
  checkSmaller mask prev k cmax

inductive CertTree
  | leaf (k c cm : ℕ)
  | node (l r : CertTree)

def CertTree.size : CertTree → ℕ
  | .leaf _ _ _ => 1
  | .node l r => l.size + r.size

def checkTree : ℕ → ℤ → CertTree → Option (ℕ × ℤ)
  | mask, prev, .leaf k c cm =>
    if checkStep mask prev k c cm then
      some (mask ||| (1 <<< k), decode k)
    else none
  | mask, prev, .node l r =>
    match checkTree mask prev l with
    | none => none
    | some (m1, p1) => checkTree m1 p1 r

def Represents (n mask : ℕ) (prev : ℤ) : Prop :=
  walkLast n = prev ∧ ∀ k : ℕ, decode k ∈ walk n ↔ mask.testBit k = true

lemma testBit_one_ne_zero {m : ℕ} (hm : m ≠ 0) : (1 : ℕ).testBit m = false :=
  Bool.eq_false_iff.mpr fun h => hm (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)

lemma represents_zero : Represents 0 1 0 := by
  refine ⟨walkLast_zero, ?_⟩
  intro k
  simp only [walk, List.mem_singleton]
  constructor
  · intro hk
    have : k = 0 := decode_injective (by simpa [decode] using hk)
    subst this
    decide
  · intro hk
    by_cases h0 : k = 0
    · subst h0; simp [decode]
    · rw [testBit_one_ne_zero h0] at hk
      exact Bool.noConfusion hk

lemma checkSmaller_sound {mask : ℕ} {prev : ℤ} {k : ℕ} :
    ∀ m : ℕ, checkSmaller mask prev k m = true →
      ∀ c : ℕ, 1 ≤ c → c ≤ m →
        (encode (prev + ((c * c : ℕ) : ℤ)) < k →
          mask.testBit (encode (prev + ((c * c : ℕ) : ℤ))) = true) ∧
        (encode (prev - ((c * c : ℕ) : ℤ)) < k →
          mask.testBit (encode (prev - ((c * c : ℕ) : ℤ))) = true)
  | 0, _, c, hc1, hc0 => by omega
  | m + 1, hchk, c, hc1, hcm => by
    simp only [checkSmaller, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hchk
    rcases hchk with ⟨⟨h1, h2⟩, hrest⟩
    by_cases htop : c = m + 1
    · subst htop
      constructor <;> intro hlt
      · cases h1 with
        | inl h => exact absurd hlt h
        | inr h => exact h
      · cases h2 with
        | inl h => exact absurd hlt h
        | inr h => exact h
    · exact checkSmaller_sound m hrest c hc1 (by omega)

lemma encode_abs_bound (w : ℤ) : w.natAbs ≤ (encode w + 1) / 2 := by
  unfold encode
  split_ifs <;> omega

lemma checkStep_sound {n mask : ℕ} {prev : ℤ} {k c cm : ℕ}
    (hrep : Represents n mask prev)
    (hchk : checkStep mask prev k c cm = true) :
    Represents (n + 1) (mask ||| (1 <<< k)) (decode k) := by
  simp only [checkStep, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hbit, hc0⟩, hsq⟩, hcm⟩, hsmall⟩
  have hnot : decode k ∉ walk n := by
    rw [hrep.2 k]
    simp [hbit]
  have hsq_ex : ∃ c' : ℕ, 0 < c' ∧ |walkLast n - decode k| = (c' : ℤ) ^ 2 := by
    refine ⟨c, hc0, ?_⟩
    rw [hrep.1]
    have h1 : |prev - decode k| = ((prev - decode k).natAbs : ℤ) :=
      (Int.natCast_natAbs _).symm
    rw [h1, hsq]
    push_cast
    ring
  have hmin : ∀ w : ℤ, encode w < encode (decode k) →
      (∃ c' : ℕ, 0 < c' ∧ |walkLast n - w| = (c' : ℤ) ^ 2) → w ∈ walk n := by
    intro w hlt ⟨c', hc'0, hc'sq⟩
    rw [encode_decode] at hlt
    rw [hrep.1] at hc'sq
    have hw_abs : w.natAbs ≤ (encode w + 1) / 2 := encode_abs_bound w
    have hdiff_le : (c' : ℤ) ^ 2 ≤ (prev.natAbs : ℤ) + (w.natAbs : ℤ) := by
      rw [← hc'sq]
      have h1 : |prev - w| ≤ |prev| + |w| := abs_sub _ _
      have h2 : |prev| = (prev.natAbs : ℤ) := (Int.natCast_natAbs _).symm
      have h3 : |w| = (w.natAbs : ℤ) := (Int.natCast_natAbs _).symm
      omega
    have hcmz : (prev.natAbs : ℤ) + ((k + 1) / 2 : ℕ) < (cm : ℤ) ^ 2 := by
      have : prev.natAbs + (k + 1) / 2 < cm * cm := hcm
      have hcast : ((cm * cm : ℕ) : ℤ) = (cm : ℤ) ^ 2 := by push_cast; ring
      rw [← hcast]
      exact_mod_cast this
    have hc'sq_lt : (c' : ℤ) ^ 2 < (cm : ℤ) ^ 2 := by
      have : (w.natAbs : ℤ) ≤ ((k + 1) / 2 : ℕ) := by exact_mod_cast (show w.natAbs ≤ (k + 1) / 2 by omega)
      omega
    have hc'le : c' ≤ cm := by nlinarith
    have hcases : w = prev + ((c' * c' : ℕ) : ℤ) ∨ w = prev - ((c' * c' : ℕ) : ℤ) := by
      have h2 : ((c' * c' : ℕ) : ℤ) = (c' : ℤ) ^ 2 := by push_cast; ring
      rw [h2]
      cases le_total prev w with
      | inl hle =>
        rw [abs_of_nonpos (by omega)] at hc'sq
        left; omega
      | inr hge =>
        rw [abs_of_nonneg (by omega)] at hc'sq
        right; omega
    have hsm := checkSmaller_sound cm hsmall c' hc'0 hc'le
    have hmem_bit : mask.testBit (encode w) = true := by
      rcases hcases with hw | hw
      · rw [hw]; exact hsm.1 (hw ▸ hlt)
      · rw [hw]; exact hsm.2 (hw ▸ hlt)
    rw [← decode_encode w]
    exact (hrep.2 (encode w)).2 hmem_bit
  obtain ⟨hwalk, hlast⟩ := walk_step_eq_of_lt hnot hsq_ex hmin
  refine ⟨hlast, ?_⟩
  intro j
  rw [hwalk, List.mem_append, List.mem_singleton, hrep.2 j]
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
  by_cases hj : j = k
  · subst hj
    simp [Bool.or_true]
  · have hdec_ne : decode j ≠ decode k := fun h => hj (decode_injective h)
    simp only [hdec_ne, or_false]
    by_cases hkj : k ≤ j
    · simp [hkj, testBit_one_ne_zero (by omega : j - k ≠ 0)]
    · simp [hkj]

lemma checkTree_sound :
    ∀ (t : CertTree) {n mask : ℕ} {prev : ℤ} {m' : ℕ} {p' : ℤ},
      Represents n mask prev →
      checkTree mask prev t = some (m', p') →
      Represents (n + t.size) m' p'
  | .leaf k c cm, n, mask, prev, m', p', hrep, hchk => by
    simp only [checkTree] at hchk
    split_ifs at hchk with hs
    cases hchk
    simpa [CertTree.size] using checkStep_sound hrep hs
  | .node l r, n, mask, prev, m', p', hrep, hchk => by
    simp only [checkTree] at hchk
    cases hl : checkTree mask prev l with
    | none => simp [hl] at hchk
    | some mp =>
      rcases mp with ⟨m1, p1⟩
      simp only [hl] at hchk
      have h1 := checkTree_sound l hrep hl
      have h2 := checkTree_sound r h1 hchk
      simpa [CertTree.size, Nat.add_assoc] using h2

def targetMask : ℕ := 164004285834148578139423992443857547442401464238449187400569445219125261140016767021010782710243101003548829239533985573418821221655289045449300344007735385688466598280127907424679605769323655925865443023211804647369086807485182071307470237577772749627097874431

def certTree : CertTree := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1 1 2) (.node (.leaf 3 1 3) (.leaf 4 2 3))) (.node (.leaf 2 1 3) (.node (.leaf 5 2 3) (.leaf 7 1 3)))) (.node (.node (.leaf 9 1 4) (.node (.leaf 8 3 4) (.leaf 6 1 3))) (.node (.node (.leaf 11 3 4) (.leaf 13 1 4)) (.node (.leaf 15 1 5) (.leaf 16 4 5))))) (.node (.node (.node (.leaf 14 1 5) (.node (.leaf 12 1 4) (.leaf 10 1 4))) (.node (.leaf 18 2 4) (.node (.leaf 20 1 5) (.leaf 22 1 5)))) (.node (.node (.leaf 24 1 5) (.node (.leaf 25 5 6) (.leaf 17 2 5))) (.node (.node (.leaf 19 1 5) (.leaf 21 1 5)) (.node (.leaf 23 1 5) (.leaf 26 5 6)))))) (.node (.node (.node (.node (.leaf 28 1 6) (.node (.leaf 30 1 6) (.leaf 32 1 6))) (.node (.leaf 34 1 6) (.node (.leaf 36 1 7) (.leaf 35 6 7)))) (.node (.node (.leaf 27 2 6) (.node (.leaf 29 1 6) (.leaf 31 1 6))) (.node (.node (.leaf 33 1 6) (.leaf 38 6 7)) (.node (.leaf 40 1 7) (.leaf 42 1 7))))) (.node (.node (.node (.leaf 44 1 7) (.node (.leaf 46 1 7) (.leaf 48 1 7))) (.node (.node (.leaf 49 7 8) (.leaf 41 2 7)) (.node (.leaf 39 1 7) (.leaf 37 1 7)))) (.node (.node (.leaf 45 2 7) (.node (.leaf 43 1 7) (.leaf 51 2 8))) (.node (.node (.leaf 53 1 8) (.leaf 55 1 8)) (.node (.leaf 47 2 8) (.leaf 50 7 8))))))) (.node (.node (.node (.node (.node (.leaf 52 1 8) (.node (.leaf 54 1 8) (.leaf 56 1 8))) (.node (.leaf 58 1 8) (.node (.leaf 60 1 8) (.leaf 62 1 8)))) (.node (.node (.leaf 64 1 9) (.node (.leaf 63 8 9) (.leaf 61 1 9))) (.node (.node (.leaf 59 1 8) (.leaf 57 1 8)) (.node (.leaf 65 2 8) (.leaf 67 1 9))))) (.node (.node (.node (.leaf 69 1 9) (.node (.leaf 71 1 9) (.leaf 73 1 9))) (.node (.leaf 75 1 9) (.node (.leaf 77 1 9) (.leaf 79 1 9)))) (.node (.node (.leaf 81 1 10) (.node (.leaf 80 9 10) (.leaf 72 2 9))) (.node (.node (.leaf 70 1 9) (.leaf 68 1 9)) (.node (.leaf 66 1 9) (.leaf 74 2 9)))))) (.node (.node (.node (.node (.leaf 76 1 9) (.node (.leaf 78 1 9) (.leaf 83 9 10))) (.node (.leaf 85 1 10) (.node (.leaf 87 1 10) (.leaf 89 1 10)))) (.node (.node (.leaf 91 1 10) (.node (.leaf 93 1 10) (.leaf 95 1 10))) (.node (.node (.leaf 97 1 10) (.leaf 99 1 11)) (.node (.leaf 100 10 11) (.leaf 82 3 10))))) (.node (.node (.node (.leaf 84 1 10) (.node (.leaf 86 1 10) (.leaf 88 1 10))) (.node (.node (.leaf 90 1 10) (.leaf 92 1 10)) (.node (.leaf 94 1 10) (.leaf 96 1 10)))) (.node (.node (.leaf 98 1 10) (.node (.leaf 101 10 11) (.leaf 103 1 11))) (.node (.node (.leaf 105 1 11) (.leaf 107 1 11)) (.node (.leaf 109 1 11) (.leaf 111 1 11)))))))) (.node (.node (.node (.node (.node (.node (.leaf 113 1 11) (.node (.leaf 115 1 11) (.leaf 117 1 11))) (.node (.leaf 119 1 11) (.node (.leaf 121 1 12) (.leaf 120 11 12)))) (.node (.node (.leaf 102 3 11) (.node (.leaf 104 1 11) (.leaf 106 1 11))) (.node (.node (.leaf 108 1 11) (.leaf 110 1 11)) (.node (.leaf 112 1 11) (.leaf 114 1 11))))) (.node (.node (.node (.leaf 116 1 11) (.node (.leaf 118 1 11) (.leaf 123 11 12))) (.node (.leaf 125 1 12) (.node (.leaf 127 1 12) (.leaf 129 1 12)))) (.node (.node (.leaf 131 1 12) (.node (.leaf 133 1 12) (.leaf 135 1 12))) (.node (.node (.leaf 137 1 12) (.leaf 139 1 12)) (.node (.leaf 141 1 12) (.leaf 143 1 13)))))) (.node (.node (.node (.node (.leaf 144 12 13) (.node (.leaf 126 3 12) (.leaf 124 1 12))) (.node (.leaf 122 1 12) (.node (.leaf 130 2 12) (.leaf 128 1 12)))) (.node (.node (.leaf 136 2 12) (.node (.leaf 134 1 12) (.leaf 132 1 12))) (.node (.node (.leaf 140 2 12) (.leaf 138 1 12)) (.node (.leaf 146 2 12) (.leaf 148 1 13))))) (.node (.node (.node (.leaf 150 1 13) (.node (.leaf 142 2 13) (.leaf 145 12 13))) (.node (.node (.leaf 147 1 13) (.leaf 149 1 13)) (.node (.leaf 151 1 13) (.leaf 153 1 13)))) (.node (.node (.leaf 155 1 13) (.node (.leaf 157 1 13) (.leaf 159 1 13))) (.node (.node (.leaf 161 1 13) (.leaf 163 1 13)) (.node (.leaf 165 1 13) (.leaf 167 1 13))))))) (.node (.node (.node (.node (.node (.leaf 169 1 14) (.node (.leaf 168 13 14) (.leaf 160 2 13))) (.node (.leaf 152 2 13) (.node (.leaf 154 1 13) (.leaf 156 1 13)))) (.node (.node (.leaf 158 1 13) (.node (.leaf 166 2 13) (.leaf 164 1 13))) (.node (.node (.leaf 162 1 13) (.leaf 170 2 13)) (.node (.leaf 172 1 14) (.leaf 174 1 14))))) (.node (.node (.node (.leaf 176 1 14) (.node (.leaf 178 1 14) (.leaf 180 1 14))) (.node (.node (.leaf 182 1 14) (.leaf 184 1 14)) (.node (.leaf 186 1 14) (.leaf 188 1 14)))) (.node (.node (.leaf 190 1 14) (.node (.leaf 192 1 14) (.leaf 194 1 14))) (.node (.node (.leaf 196 1 15) (.leaf 195 14 15)) (.node (.leaf 177 3 14) (.leaf 175 1 14)))))) (.node (.node (.node (.node (.leaf 173 1 14) (.node (.leaf 171 1 14) (.leaf 179 2 14))) (.node (.leaf 181 1 14) (.node (.leaf 183 1 14) (.leaf 185 1 14)))) (.node (.node (.leaf 187 1 14) (.node (.leaf 189 1 14) (.leaf 191 1 14))) (.node (.node (.leaf 193 1 14) (.leaf 198 14 15)) (.node (.leaf 200 1 15) (.leaf 202 1 15))))) (.node (.node (.node (.leaf 204 1 15) (.node (.leaf 206 1 15) (.leaf 208 1 15))) (.node (.node (.leaf 210 1 15) (.leaf 212 1 15)) (.node (.leaf 214 1 15) (.leaf 216 1 15)))) (.node (.node (.leaf 218 1 15) (.node (.leaf 220 1 15) (.leaf 222 1 15))) (.node (.node (.leaf 224 1 15) (.leaf 225 15 16)) (.node (.leaf 207 3 15) (.leaf 199 2 15))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 197 1 15) (.node (.leaf 205 2 15) (.leaf 203 1 15))) (.node (.leaf 201 1 15) (.node (.leaf 209 2 15) (.leaf 211 1 15)))) (.node (.node (.leaf 213 1 15) (.node (.leaf 215 1 15) (.leaf 217 1 15))) (.node (.node (.leaf 219 1 15) (.leaf 221 1 15)) (.node (.leaf 223 1 15) (.leaf 226 15 16))))) (.node (.node (.node (.leaf 228 1 16) (.node (.leaf 230 1 16) (.leaf 232 1 16))) (.node (.leaf 234 1 16) (.node (.leaf 236 1 16) (.leaf 238 1 16)))) (.node (.node (.leaf 240 1 16) (.node (.leaf 242 1 16) (.leaf 244 1 16))) (.node (.node (.leaf 246 1 16) (.leaf 248 1 16)) (.node (.leaf 250 1 16) (.leaf 252 1 16)))))) (.node (.node (.node (.node (.leaf 254 1 16) (.node (.leaf 256 1 17) (.leaf 255 16 17))) (.node (.leaf 237 3 16) (.node (.leaf 229 2 16) (.leaf 227 1 16)))) (.node (.node (.leaf 235 2 16) (.node (.leaf 233 1 16) (.leaf 231 1 16))) (.node (.node (.leaf 239 2 16) (.leaf 241 1 16)) (.node (.leaf 243 1 16) (.leaf 245 1 16))))) (.node (.node (.node (.leaf 247 1 16) (.node (.leaf 249 1 16) (.leaf 251 1 16))) (.node (.node (.leaf 253 1 16) (.leaf 258 16 17)) (.node (.leaf 260 1 17) (.leaf 262 1 17)))) (.node (.node (.leaf 264 1 17) (.node (.leaf 266 1 17) (.leaf 268 1 17))) (.node (.node (.leaf 270 1 17) (.leaf 272 1 17)) (.node (.leaf 274 1 17) (.leaf 276 1 17))))))) (.node (.node (.node (.node (.node (.leaf 278 1 17) (.node (.leaf 280 1 17) (.leaf 282 1 17))) (.node (.leaf 284 1 17) (.node (.leaf 286 1 17) (.leaf 288 1 17)))) (.node (.node (.leaf 289 17 18) (.node (.leaf 257 4 17) (.leaf 259 1 17))) (.node (.node (.leaf 261 1 17) (.leaf 263 1 17)) (.node (.leaf 265 1 17) (.leaf 267 1 17))))) (.node (.node (.node (.leaf 269 1 17) (.node (.leaf 271 1 17) (.leaf 273 1 17))) (.node (.node (.leaf 275 1 17) (.leaf 277 1 17)) (.node (.leaf 279 1 17) (.leaf 281 1 17)))) (.node (.node (.leaf 283 1 17) (.node (.leaf 285 1 17) (.leaf 287 1 17))) (.node (.node (.leaf 290 17 18) (.leaf 292 1 18)) (.node (.leaf 294 1 18) (.leaf 296 1 18)))))) (.node (.node (.node (.node (.leaf 298 1 18) (.node (.leaf 300 1 18) (.leaf 302 1 18))) (.node (.leaf 304 1 18) (.node (.leaf 306 1 18) (.leaf 308 1 18)))) (.node (.node (.leaf 310 1 18) (.node (.leaf 312 1 18) (.leaf 314 1 18))) (.node (.node (.leaf 316 1 18) (.leaf 318 1 18)) (.node (.leaf 320 1 18) (.leaf 322 1 18))))) (.node (.node (.node (.leaf 324 1 19) (.node (.leaf 323 18 19) (.leaf 291 4 18))) (.node (.node (.leaf 293 1 18) (.leaf 295 1 18)) (.node (.leaf 297 1 18) (.leaf 299 1 18)))) (.node (.node (.leaf 301 1 18) (.node (.leaf 303 1 18) (.leaf 305 1 18))) (.node (.node (.leaf 307 1 18) (.leaf 309 1 18)) (.node (.leaf 311 1 18) (.leaf 313 1 18)))))))) (.node (.node (.node (.node (.node (.node (.leaf 315 1 18) (.node (.leaf 317 1 18) (.leaf 319 1 18))) (.node (.leaf 321 1 18) (.node (.leaf 326 18 19) (.leaf 328 1 19)))) (.node (.node (.leaf 330 1 19) (.node (.leaf 332 1 19) (.leaf 334 1 19))) (.node (.node (.leaf 336 1 19) (.leaf 338 1 19)) (.node (.leaf 340 1 19) (.leaf 342 1 19))))) (.node (.node (.node (.leaf 344 1 19) (.node (.leaf 346 1 19) (.leaf 348 1 19))) (.node (.leaf 350 1 19) (.node (.leaf 352 1 19) (.leaf 354 1 19)))) (.node (.node (.leaf 356 1 19) (.node (.leaf 358 1 19) (.leaf 360 1 19))) (.node (.node (.leaf 361 19 20) (.leaf 329 4 19)) (.node (.leaf 327 1 19) (.leaf 325 1 19)))))) (.node (.node (.node (.node (.leaf 333 2 19) (.node (.leaf 331 1 19) (.leaf 339 2 19))) (.node (.leaf 337 1 19) (.node (.leaf 335 1 19) (.leaf 343 2 19)))) (.node (.node (.leaf 341 1 19) (.node (.leaf 349 2 19) (.leaf 347 1 19))) (.node (.node (.leaf 345 1 19) (.leaf 353 2 19)) (.node (.leaf 351 1 19) (.leaf 359 2 19))))) (.node (.node (.node (.leaf 357 1 19) (.node (.leaf 355 1 19) (.leaf 363 2 20))) (.node (.node (.leaf 365 1 20) (.leaf 367 1 20)) (.node (.leaf 369 1 20) (.leaf 371 1 20)))) (.node (.node (.leaf 373 1 20) (.node (.leaf 375 1 20) (.leaf 377 1 20))) (.node (.node (.leaf 379 1 20) (.leaf 381 1 20)) (.node (.leaf 383 1 20) (.leaf 385 1 20))))))) (.node (.node (.node (.node (.node (.leaf 387 1 20) (.node (.leaf 389 1 20) (.leaf 391 1 20))) (.node (.leaf 393 1 20) (.node (.leaf 395 1 20) (.leaf 397 1 20)))) (.node (.node (.leaf 399 1 21) (.node (.leaf 400 20 21) (.leaf 368 4 20))) (.node (.node (.leaf 366 1 20) (.leaf 364 1 20)) (.node (.leaf 362 1 20) (.leaf 370 2 20))))) (.node (.node (.node (.leaf 372 1 20) (.node (.leaf 374 1 20) (.leaf 376 1 20))) (.node (.node (.leaf 378 1 20) (.leaf 380 1 20)) (.node (.leaf 382 1 20) (.leaf 384 1 20)))) (.node (.node (.leaf 386 1 20) (.node (.leaf 388 1 20) (.leaf 390 1 20))) (.node (.node (.leaf 392 1 20) (.leaf 394 1 20)) (.node (.leaf 396 1 20) (.leaf 398 1 20)))))) (.node (.node (.node (.node (.leaf 401 20 21) (.node (.leaf 403 1 21) (.leaf 405 1 21))) (.node (.leaf 407 1 21) (.node (.leaf 409 1 21) (.leaf 411 1 21)))) (.node (.node (.leaf 413 1 21) (.node (.leaf 415 1 21) (.leaf 417 1 21))) (.node (.node (.leaf 419 1 21) (.leaf 421 1 21)) (.node (.leaf 423 1 21) (.leaf 425 1 21))))) (.node (.node (.node (.leaf 427 1 21) (.node (.leaf 429 1 21) (.leaf 431 1 21))) (.node (.node (.leaf 433 1 21) (.leaf 435 1 21)) (.node (.leaf 437 1 21) (.leaf 439 1 21)))) (.node (.node (.leaf 441 1 22) (.node (.leaf 440 21 22) (.leaf 408 4 21))) (.node (.node (.leaf 406 1 21) (.leaf 404 1 21)) (.node (.leaf 402 1 21) (.leaf 410 2 21)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 412 1 21) (.node (.leaf 414 1 21) (.leaf 416 1 21))) (.node (.leaf 418 1 21) (.node (.leaf 420 1 21) (.leaf 422 1 21)))) (.node (.node (.leaf 424 1 21) (.node (.leaf 426 1 21) (.leaf 428 1 21))) (.node (.node (.leaf 430 1 21) (.leaf 432 1 21)) (.node (.leaf 434 1 21) (.leaf 436 1 21))))) (.node (.node (.node (.leaf 438 1 21) (.node (.leaf 443 21 22) (.leaf 445 1 22))) (.node (.leaf 447 1 22) (.node (.leaf 449 1 22) (.leaf 451 1 22)))) (.node (.node (.leaf 453 1 22) (.node (.leaf 455 1 22) (.leaf 457 1 22))) (.node (.node (.leaf 459 1 22) (.leaf 461 1 22)) (.node (.leaf 463 1 22) (.leaf 465 1 22)))))) (.node (.node (.node (.node (.leaf 467 1 22) (.node (.leaf 469 1 22) (.leaf 471 1 22))) (.node (.leaf 473 1 22) (.node (.leaf 475 1 22) (.leaf 477 1 22)))) (.node (.node (.leaf 479 1 22) (.node (.leaf 481 1 22) (.leaf 483 1 23))) (.node (.node (.leaf 484 22 23) (.leaf 452 4 22)) (.node (.leaf 444 2 22) (.leaf 442 1 22))))) (.node (.node (.node (.leaf 450 2 22) (.node (.leaf 448 1 22) (.leaf 446 1 22))) (.node (.node (.leaf 454 2 22) (.leaf 456 1 22)) (.node (.leaf 458 1 22) (.leaf 460 1 22)))) (.node (.node (.leaf 462 1 22) (.node (.leaf 464 1 22) (.leaf 466 1 22))) (.node (.node (.leaf 468 1 22) (.leaf 470 1 22)) (.node (.leaf 472 1 22) (.leaf 474 1 22))))))) (.node (.node (.node (.node (.node (.leaf 476 1 22) (.node (.leaf 478 1 22) (.leaf 480 1 22))) (.node (.leaf 482 1 22) (.node (.leaf 485 22 23) (.leaf 487 1 23)))) (.node (.node (.leaf 489 1 23) (.node (.leaf 491 1 23) (.leaf 493 1 23))) (.node (.node (.leaf 495 1 23) (.leaf 497 1 23)) (.node (.leaf 499 1 23) (.leaf 501 1 23))))) (.node (.node (.node (.leaf 503 1 23) (.node (.leaf 505 1 23) (.leaf 507 1 23))) (.node (.leaf 509 1 23) (.node (.leaf 511 1 23) (.leaf 513 1 23)))) (.node (.node (.leaf 515 1 23) (.node (.leaf 517 1 23) (.leaf 519 1 23))) (.node (.node (.leaf 521 1 23) (.leaf 523 1 23)) (.node (.leaf 525 1 23) (.leaf 527 1 23)))))) (.node (.node (.node (.node (.leaf 529 1 24) (.node (.leaf 528 23 24) (.leaf 496 4 23))) (.node (.leaf 488 2 23) (.node (.leaf 486 1 23) (.leaf 494 2 23)))) (.node (.node (.leaf 492 1 23) (.node (.leaf 490 1 23) (.leaf 498 2 23))) (.node (.node (.leaf 500 1 23) (.leaf 502 1 23)) (.node (.leaf 504 1 23) (.leaf 506 1 23))))) (.node (.node (.node (.leaf 508 1 23) (.node (.leaf 510 1 23) (.leaf 512 1 23))) (.node (.node (.leaf 514 1 23) (.leaf 516 1 23)) (.node (.leaf 518 1 23) (.leaf 520 1 23)))) (.node (.node (.leaf 522 1 23) (.node (.leaf 524 1 23) (.leaf 526 1 23))) (.node (.node (.leaf 531 23 24) (.leaf 533 1 24)) (.node (.leaf 535 1 24) (.leaf 537 1 24)))))))) (.node (.node (.node (.node (.node (.node (.leaf 539 1 24) (.node (.leaf 541 1 24) (.leaf 543 1 24))) (.node (.leaf 545 1 24) (.node (.leaf 547 1 24) (.leaf 549 1 24)))) (.node (.node (.leaf 551 1 24) (.node (.leaf 553 1 24) (.leaf 555 1 24))) (.node (.node (.leaf 557 1 24) (.leaf 559 1 24)) (.node (.leaf 561 1 24) (.leaf 563 1 24))))) (.node (.node (.node (.leaf 565 1 24) (.node (.leaf 567 1 24) (.leaf 569 1 24))) (.node (.leaf 571 1 24) (.node (.leaf 573 1 24) (.leaf 575 1 25)))) (.node (.node (.leaf 576 24 25) (.node (.leaf 544 4 24) (.leaf 536 2 24))) (.node (.node (.leaf 534 1 24) (.leaf 532 1 24)) (.node (.leaf 530 1 24) (.leaf 538 2 24)))))) (.node (.node (.node (.node (.leaf 540 1 24) (.node (.leaf 542 1 24) (.leaf 550 2 24))) (.node (.leaf 548 1 24) (.node (.leaf 546 1 24) (.leaf 554 2 24)))) (.node (.node (.leaf 552 1 24) (.node (.leaf 560 2 24) (.leaf 558 1 24))) (.node (.node (.leaf 556 1 24) (.leaf 564 2 24)) (.node (.leaf 562 1 24) (.leaf 570 2 24))))) (.node (.node (.node (.leaf 568 1 24) (.node (.leaf 566 1 24) (.leaf 574 2 24))) (.node (.node (.leaf 572 1 24) (.leaf 579 24 25)) (.node (.leaf 577 1 25) (.leaf 585 2 25)))) (.node (.node (.leaf 583 1 25) (.node (.leaf 581 1 25) (.leaf 589 2 25))) (.node (.node (.leaf 587 1 25) (.leaf 595 2 25)) (.node (.leaf 593 1 25) (.leaf 591 1 25))))))) (.node (.node (.node (.node (.node (.leaf 599 2 25) (.node (.leaf 597 1 25) (.leaf 605 2 25))) (.node (.leaf 603 1 25) (.node (.leaf 601 1 25) (.leaf 609 2 25)))) (.node (.node (.leaf 607 1 25) (.node (.leaf 615 2 25) (.leaf 613 1 25))) (.node (.node (.leaf 611 1 25) (.leaf 619 2 25)) (.node (.leaf 617 1 25) (.leaf 625 2 25))))) (.node (.node (.node (.leaf 623 1 26) (.node (.leaf 621 1 25) (.leaf 628 25 26))) (.node (.node (.leaf 578 5 25) (.leaf 580 1 25)) (.node (.leaf 582 1 25) (.leaf 584 1 25)))) (.node (.node (.leaf 586 1 25) (.node (.leaf 588 1 25) (.leaf 590 1 25))) (.node (.node (.leaf 592 1 25) (.leaf 594 1 25)) (.node (.leaf 596 1 25) (.leaf 598 1 25)))))) (.node (.node (.node (.node (.leaf 600 1 25) (.node (.leaf 602 1 25) (.leaf 604 1 25))) (.node (.leaf 606 1 25) (.node (.leaf 608 1 25) (.leaf 610 1 25)))) (.node (.node (.leaf 612 1 25) (.node (.leaf 614 1 25) (.leaf 616 1 25))) (.node (.node (.leaf 618 1 25) (.leaf 620 1 25)) (.node (.leaf 622 1 25) (.leaf 624 1 25))))) (.node (.node (.node (.leaf 626 1 26) (.node (.leaf 634 2 26) (.leaf 632 1 26))) (.node (.node (.leaf 630 1 26) (.leaf 638 2 26)) (.node (.leaf 636 1 26) (.leaf 644 2 26)))) (.node (.node (.leaf 642 1 26) (.node (.leaf 640 1 26) (.leaf 648 2 26))) (.node (.node (.leaf 646 1 26) (.leaf 654 2 26)) (.node (.leaf 652 1 26) (.leaf 650 1 26))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 658 2 26) (.node (.leaf 656 1 26) (.leaf 664 2 26))) (.node (.leaf 662 1 26) (.node (.leaf 660 1 26) (.leaf 668 2 26)))) (.node (.node (.leaf 666 1 26) (.node (.leaf 674 2 26) (.leaf 672 1 26))) (.node (.node (.leaf 670 1 26) (.leaf 678 2 26)) (.node (.leaf 673 26 27) (.leaf 641 4 26))))) (.node (.node (.node (.leaf 633 2 26) (.node (.leaf 631 1 26) (.leaf 629 1 26))) (.node (.leaf 627 1 26) (.node (.leaf 635 2 26) (.leaf 637 1 26)))) (.node (.node (.leaf 639 1 26) (.node (.leaf 647 2 26) (.leaf 645 1 26))) (.node (.node (.leaf 643 1 26) (.leaf 651 2 26)) (.node (.leaf 649 1 26) (.leaf 657 2 26)))))) (.node (.node (.node (.node (.leaf 655 1 26) (.node (.leaf 653 1 26) (.leaf 661 2 26))) (.node (.leaf 659 1 26) (.node (.leaf 667 2 26) (.leaf 665 1 26)))) (.node (.node (.leaf 663 1 26) (.node (.leaf 671 2 26) (.leaf 669 1 26))) (.node (.node (.leaf 677 2 26) (.leaf 675 1 27)) (.node (.leaf 676 26 27) (.leaf 684 2 27))))) (.node (.node (.node (.leaf 682 1 27) (.node (.leaf 680 1 27) (.leaf 688 2 27))) (.node (.node (.leaf 686 1 27) (.leaf 694 2 27)) (.node (.leaf 692 1 27) (.leaf 690 1 27)))) (.node (.node (.leaf 698 2 27) (.node (.leaf 696 1 27) (.leaf 704 2 27))) (.node (.node (.leaf 702 1 27) (.leaf 700 1 27)) (.node (.leaf 708 2 27) (.leaf 706 1 27))))))) (.node (.node (.node (.node (.node (.leaf 714 2 27) (.node (.leaf 712 1 27) (.leaf 710 1 27))) (.node (.leaf 718 2 27) (.node (.leaf 716 1 27) (.leaf 724 2 27)))) (.node (.node (.leaf 722 1 27) (.node (.leaf 720 1 27) (.leaf 728 2 27))) (.node (.node (.leaf 726 1 27) (.leaf 731 27 28)) (.node (.leaf 681 5 27) (.leaf 679 1 27))))) (.node (.node (.node (.leaf 687 2 27) (.node (.leaf 685 1 27) (.leaf 683 1 27))) (.node (.node (.leaf 691 2 27) (.leaf 689 1 27)) (.node (.leaf 697 2 27) (.leaf 695 1 27)))) (.node (.node (.leaf 693 1 27) (.node (.leaf 701 2 27) (.leaf 699 1 27))) (.node (.node (.leaf 707 2 27) (.leaf 705 1 27)) (.node (.leaf 703 1 27) (.leaf 711 2 27)))))) (.node (.node (.node (.node (.leaf 709 1 27) (.node (.leaf 717 2 27) (.leaf 715 1 27))) (.node (.leaf 713 1 27) (.node (.leaf 721 2 27) (.leaf 719 1 27)))) (.node (.node (.leaf 727 2 27) (.node (.leaf 725 1 27) (.leaf 723 1 27))) (.node (.node (.leaf 734 27 28) (.leaf 732 1 28)) (.node (.leaf 730 1 28) (.leaf 738 2 28))))) (.node (.node (.node (.leaf 736 1 28) (.node (.leaf 744 2 28) (.leaf 742 1 28))) (.node (.node (.leaf 740 1 28) (.leaf 748 2 28)) (.node (.leaf 746 1 28) (.leaf 754 2 28)))) (.node (.node (.leaf 752 1 28) (.node (.leaf 750 1 28) (.leaf 758 2 28))) (.node (.node (.leaf 756 1 28) (.leaf 764 2 28)) (.node (.leaf 762 1 28) (.leaf 760 1 28)))))))) (.node (.node (.node (.node (.node (.node (.leaf 768 2 28) (.node (.leaf 766 1 28) (.leaf 774 2 28))) (.node (.leaf 772 1 28) (.node (.leaf 770 1 28) (.leaf 778 2 28)))) (.node (.node (.leaf 776 1 28) (.node (.leaf 784 2 28) (.leaf 782 1 29))) (.node (.node (.leaf 780 1 28) (.leaf 787 28 29)) (.node (.leaf 737 5 28) (.leaf 729 2 28))))) (.node (.node (.node (.leaf 747 3 28) (.node (.leaf 739 2 28) (.leaf 741 1 28))) (.node (.leaf 733 2 28) (.node (.leaf 735 1 28) (.leaf 743 2 28)))) (.node (.node (.leaf 745 1 28) (.node (.leaf 753 2 28) (.leaf 751 1 28))) (.node (.node (.leaf 749 1 28) (.leaf 757 2 28)) (.node (.leaf 755 1 28) (.leaf 763 2 28)))))) (.node (.node (.node (.node (.leaf 761 1 28) (.node (.leaf 759 1 28) (.leaf 767 2 28))) (.node (.leaf 765 1 28) (.node (.leaf 773 2 28) (.leaf 771 1 28)))) (.node (.node (.leaf 769 1 28) (.node (.leaf 777 2 28) (.leaf 775 1 28))) (.node (.node (.leaf 783 2 28) (.leaf 781 1 29)) (.node (.leaf 779 1 28) (.leaf 788 28 29))))) (.node (.node (.node (.leaf 786 1 29) (.node (.leaf 794 2 29) (.leaf 792 1 29))) (.node (.node (.leaf 790 1 29) (.leaf 798 2 29)) (.node (.leaf 796 1 29) (.leaf 804 2 29)))) (.node (.node (.leaf 802 1 29) (.node (.leaf 800 1 29) (.leaf 808 2 29))) (.node (.node (.leaf 806 1 29) (.leaf 814 2 29)) (.node (.leaf 812 1 29) (.leaf 810 1 29))))))) (.node (.node (.node (.node (.node (.leaf 818 2 29) (.node (.leaf 816 1 29) (.leaf 824 2 29))) (.node (.leaf 822 1 29) (.node (.leaf 820 1 29) (.leaf 828 2 29)))) (.node (.node (.leaf 826 1 29) (.node (.leaf 834 2 29) (.leaf 832 1 29))) (.node (.node (.leaf 830 1 29) (.leaf 838 2 29)) (.node (.leaf 836 1 29) (.leaf 844 2 30))))) (.node (.node (.node (.leaf 837 29 30) (.node (.leaf 805 4 29) (.leaf 797 2 29))) (.node (.node (.leaf 789 2 29) (.leaf 791 1 29)) (.node (.leaf 793 1 29) (.leaf 785 2 29)))) (.node (.node (.leaf 803 3 29) (.node (.leaf 795 2 29) (.leaf 813 3 29))) (.node (.node (.leaf 811 1 29) (.leaf 809 1 29)) (.node (.leaf 801 2 29) (.leaf 799 1 29)))))) (.node (.node (.node (.node (.leaf 807 2 29) (.node (.leaf 815 2 29) (.leaf 817 1 29))) (.node (.leaf 819 1 29) (.node (.leaf 821 1 29) (.leaf 823 1 29)))) (.node (.node (.leaf 825 1 29) (.node (.leaf 827 1 29) (.leaf 829 1 29))) (.node (.node (.leaf 831 1 29) (.leaf 833 1 29)) (.node (.leaf 835 1 29) (.leaf 843 2 30))))) (.node (.node (.node (.leaf 841 1 30) (.node (.leaf 839 1 30) (.leaf 842 29 30))) (.node (.node (.leaf 840 1 30) (.leaf 848 2 30)) (.node (.leaf 846 1 30) (.leaf 854 2 30)))) (.node (.node (.leaf 852 1 30) (.node (.leaf 850 1 30) (.leaf 858 2 30))) (.node (.node (.leaf 856 1 30) (.leaf 864 2 30)) (.node (.leaf 862 1 30) (.leaf 860 1 30)))))))))))


theorem cert_ok : checkTree 1 0 certTree = some (targetMask, -430) := by decide

theorem cert_size : certTree.size = 854 := by decide

def expectedBase (k : ℕ) : Bool :=
  let z := decode k
  decide (-432 ≤ z) && decide (z ≤ 422)

def checkBaseTree (lo : ℕ) : ℕ → Bool
  | 0 => targetMask.testBit lo == expectedBase lo
  | d + 1 => checkBaseTree lo d && checkBaseTree (lo + 2 ^ d) d

theorem targetMask_shr : targetMask >>> 865 = 0 := by decide

theorem base_bits_ok : checkBaseTree 0 10 = true := by decide

lemma checkBaseTree_sound :
    ∀ d lo, checkBaseTree lo d = true →
      ∀ k, lo ≤ k → k < lo + 2 ^ d → targetMask.testBit k = expectedBase k
  | 0, lo, hchk, k, hk1, hk2 => by
    have : k = lo := by omega
    subst this
    simpa [checkBaseTree] using hchk
  | d + 1, lo, hchk, k, hk1, hk2 => by
    simp only [checkBaseTree, Bool.and_eq_true] at hchk
    by_cases hmid : k < lo + 2 ^ d
    · exact checkBaseTree_sound d lo hchk.1 k hk1 hmid
    · exact checkBaseTree_sound d (lo + 2 ^ d) hchk.2 k (by omega)
        (by rw [Nat.pow_succ] at hk2; omega)

lemma targetMask_bit_eq (k : ℕ) : targetMask.testBit k = expectedBase k := by
  by_cases h0 : k < 1024
  · exact checkBaseTree_sound 10 0 base_bits_ok k (by omega) h0
  · have hge : 865 ≤ k := by omega
    have hbit : targetMask.testBit k = false := by
      have := congrArg (fun m => Nat.testBit m (k - 865)) targetMask_shr
      rw [Nat.testBit_shiftRight, Nat.zero_testBit] at this
      rwa [show 865 + (k - 865) = k by omega] at this
    have hexp : expectedBase k = false := by
      unfold expectedBase decode
      split_ifs <;> simp <;> omega
    rw [hbit, hexp]

lemma good_base : Good 29 854 := by
  have hrep : Represents 854 targetMask (-430) := by
    have h := checkTree_sound certTree represents_zero cert_ok
    simpa [cert_size] using h
  have hmem : ∀ z : ℤ, z ∈ walk 854 ↔ -432 ≤ z ∧ z ≤ 422 := by
    intro z
    rw [← decode_encode z, hrep.2 (encode z), targetMask_bit_eq (encode z)]
    unfold expectedBase
    rw [decode_encode]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨false, 432, 2, 422, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold M; omega
  · unfold M; omega
  · omega
  · unfold M; omega
  · unfold M; omega
  · omega
  · simpa [pt] using hrep.1
  · exact (hmem 0).2 ⟨by omega, by omega⟩
  · intro x hx
    rw [hmem (pt false x)]
    simp only [pt, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro y hy
    rw [hmem (pt (!false) y)]
    simp only [Bool.not_false, pt, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true,
      and_false, or_false]
    omega

/-! ### Clean Frontier Marching (`march_clean` and `march_to_window`) -/

lemma int_cases_pt (w : ℤ) : w = 0 ∨ ∃ (s : Bool) (x : ℕ), 1 ≤ x ∧ w = pt s x := by
  rcases lt_trichotomy w 0 with hneg | rfl | hpos
  · right; refine ⟨false, w.natAbs, by omega, ?_⟩
    simp only [pt, Bool.false_eq_true, ↓reduceIte]
    rw [Int.natCast_natAbs, abs_of_neg hneg]; omega
  · left; rfl
  · right; refine ⟨true, w.natAbs, by omega, ?_⟩
    simp only [pt, ↓reduceIte]
    rw [Int.natCast_natAbs, abs_of_pos hpos]

lemma encode_pt_same_lt {s : Bool} {x v : ℕ} (hx : 1 ≤ x) (hv : 1 ≤ v)
    (hlt : encode (pt s x) < encode (pt s v)) : x < v := by
  cases s
  · simp only [encode_pt_false] at hlt; omega
  · rw [encode_pt_true hx, encode_pt_true hv] at hlt; omega

lemma encode_pt_le_of_le {s : Bool} {x y : ℕ} (hx : 1 ≤ x) (hle : x ≤ y) :
    encode (pt s x) ≤ encode (pt s y) := by
  cases s
  · simp only [encode_pt_false]; omega
  · rw [encode_pt_true hx, encode_pt_true (by omega)]; omega

lemma not_sq_two_or_three {d : ℤ} (hd : d = 2 ∨ d = 3) :
    ¬ ∃ c : ℕ, 0 < c ∧ d = (c : ℤ) ^ 2 := by
  rintro ⟨c, hc0, hcsq⟩
  have hc_ge2 : 2 ≤ c ∨ c = 1 := by omega
  rcases hc_ge2 with hc2 | rfl
  · have : (4 : ℤ) ≤ (c : ℤ) ^ 2 := by nlinarith
    omega
  · simp at hcsq; omega

lemma march_step_aux {m u v R : ℕ} {s : Bool}
    (hR : 5 ≤ R)
    (hzero : (0 : ℤ) ∈ walk m)
    (hlast : walkLast m = pt s u)
    (hv_not : pt s v ∉ walk m)
    (hv_lo : R + 1 ≤ v) (hv_hi : v ≤ R + 3)
    (hsq : ∃ c : ℕ, 0 < c ∧ |(u : ℤ) - (v : ℤ)| = (c : ℤ) ^ 2)
    (hsame : ∀ x : ℕ, 1 ≤ x → x < v → pt s x ∉ walk m →
      |(u : ℤ) - (x : ℤ)| = 2 ∨ |(u : ℤ) - (x : ℤ)| = 3)
    (hopp : ∀ y : ℕ, 1 ≤ y → pt (!s) y ∉ walk m →
      encode (pt (!s) y) < encode (pt s (R + 4)) →
      ¬ ∃ c : ℕ, 0 < c ∧ |pt s u - pt (!s) y| = (c : ℤ) ^ 2) :
    walk (m + 1) = walk m ++ [pt s v] ∧ walkLast (m + 1) = pt s v := by
  apply walk_step_eq_of_lt hv_not
  · rw [hlast, pt_sub_same_abs]; exact hsq
  · intro w hwlt ⟨c, hc0, hcsq⟩
    rw [hlast] at hcsq
    rcases int_cases_pt w with rfl | ⟨s', x, hx1, rfl⟩
    · exact hzero
    · by_cases hs : s' = s
      · subst s'
        have hxv : x < v := encode_pt_same_lt hx1 (by omega) hwlt
        by_contra hnot
        have h23 := hsame x hx1 hxv hnot
        rw [pt_sub_same_abs] at hcsq
        exact not_sq_two_or_three h23 ⟨c, hc0, hcsq⟩
      · have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
        subst hs'
        by_contra hnot
        have hlt4 : encode (pt (!s) x) < encode (pt s (R + 4)) :=
          lt_of_lt_of_le hwlt (encode_pt_le_of_le (by omega) (by omega))
        exact hopp x hx1 hnot hlt4 ⟨c, hc0, hcsq⟩

lemma march_clean {n R T st : ℕ} {s : Bool}
    (hR : 5 ≤ R) (hRT : R + 4 ≤ T) (hst : st ≤ 2)
    (hzero : (0 : ℤ) ∈ walk n)
    (hlast : walkLast n = pt s (R - st))
    (hside : ∀ x : ℕ, 1 ≤ x → x ≤ T → (pt s x ∈ walk n ↔ x ≤ R))
    (hdecouple : ∀ u, R - 2 ≤ u → u ≤ R + 3 → ∀ y : ℕ, 1 ≤ y → pt (!s) y ∉ walk n →
      encode (pt (!s) y) < encode (pt s (R + 4)) →
      ¬ ∃ c : ℕ, 0 < c ∧ |pt s u - pt (!s) y| = (c : ℤ) ^ 2) :
    ∃ d R' st', 1 ≤ d ∧ d ≤ 3 ∧ R' = R + d ∧ st' ≤ 2 ∧
      walkLast (n + d) = pt s (R' - st') ∧
      (0 : ℤ) ∈ walk (n + d) ∧
      (∀ z : ℤ, z ∈ walk (n + d) ↔ z ∈ walk n ∨ ∃ x, R < x ∧ x ≤ R' ∧ z = pt s x) := by
  have hmem_iff : ∀ x, 1 ≤ x → x ≤ T → (pt s x ∈ walk n ↔ x ≤ R) := hside
  have hn_ge : ∀ {m : ℕ} {v : ℕ}, walk m.succ = walk m ++ [pt s v] →
      (0 : ℤ) ∈ walk m → (0 : ℤ) ∈ walk m.succ := fun hm h0 => by
    rw [hm]; exact List.mem_append.2 (Or.inl h0)
  rcases Nat.le_iff_lt_or_eq.1 hst with hst_lt | rfl
  · rcases Nat.le_iff_lt_or_eq.1 (Nat.lt_succ_iff.1 hst_lt) with h0 | rfl
    · -- st = 0: R -> R + 1
      have hst0 : st = 0 := by omega
      subst hst0
      have h1 : walk (n + 1) = walk n ++ [pt s (R + 1)] ∧ walkLast (n + 1) = pt s (R + 1) := by
        apply march_step_aux hR hzero (by simpa using hlast)
        · rw [hside (R + 1) (by omega) (by omega)]; omega
        · omega
        · omega
        · refine ⟨1, by omega, ?_⟩; rw [abs_of_nonpos (by omega)]; omega
        · intro x hx1 hxv hnot
          exfalso; apply hnot
          rw [hside x hx1 (by omega)]; omega
        · exact hdecouple R (by omega) (by omega)
      refine ⟨1, R + 1, 0, by omega, by omega, rfl, by omega, ?_, ?_, ?_⟩
      · simpa using h1.2
      · rw [h1.1]; exact List.mem_append.2 (Or.inl hzero)
      · intro z
        rw [h1.1, List.mem_append, List.mem_singleton]
        constructor
        · rintro (hz | rfl)
          · exact Or.inl hz
          · exact Or.inr ⟨R + 1, by omega, by omega, rfl⟩
        · rintro (hz | ⟨x, hx1, hx2, rfl⟩)
          · exact Or.inl hz
          · right; congr 1; omega
    · -- st = 1: R - 1 -> R + 3 -> R + 2 -> R + 1
      have h1 : walk (n + 1) = walk n ++ [pt s (R + 3)] ∧ walkLast (n + 1) = pt s (R + 3) := by
        apply march_step_aux hR hzero hlast
        · rw [hside (R + 3) (by omega) (by omega)]; omega
        · omega
        · omega
        · refine ⟨2, by omega, ?_⟩; rw [abs_of_nonpos (by omega)]; omega
        · intro x hx1 hxv hnot
          have hx_gt : R < x := by
            by_contra hle
            exact hnot ((hside x hx1 (by omega)).2 (by omega))
          rw [abs_of_nonpos (by omega)]; omega
        · exact hdecouple (R - 1) (by omega) (by omega)
      have hz1 : (0 : ℤ) ∈ walk (n + 1) := hn_ge h1.1 hzero
      have h2 : walk (n + 2) = walk (n + 1) ++ [pt s (R + 2)] ∧ walkLast (n + 2) = pt s (R + 2) := by
        apply march_step_aux hR hz1 h1.2
        · rw [h1.1, List.mem_append, List.mem_singleton, hside (R + 2) (by omega) (by omega)]
          rintro (h | h)
          · omega
          · have := pt_inj h; omega
        · omega
        · omega
        · refine ⟨1, by omega, ?_⟩; rw [abs_of_nonneg (by omega)]; omega
        · intro x hx1 hxv hnot
          have hx_gt : R < x := by
            by_contra hle
            apply hnot
            rw [h1.1, List.mem_append]
            exact Or.inl ((hside x hx1 (by omega)).2 (by omega))
          left; rw [abs_of_nonneg (by omega)]; omega
        · intro y hy1 hynot hlt
          exact hdecouple (R + 3) (by omega) (by omega) y hy1
            (fun h => hynot (by rw [h1.1]; exact List.mem_append.2 (Or.inl h))) hlt
      have hz2 : (0 : ℤ) ∈ walk (n + 2) := hn_ge h2.1 hz1
      have h3 : walk (n + 3) = walk (n + 2) ++ [pt s (R + 1)] ∧ walkLast (n + 3) = pt s (R + 1) := by
        apply march_step_aux hR hz2 h2.2
        · rw [h2.1, h1.1, List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton,
            hside (R + 1) (by omega) (by omega)]
          rintro ((h | h) | h)
          · omega
          · have := pt_inj h; omega
          · have := pt_inj h; omega
        · omega
        · omega
        · refine ⟨1, by omega, ?_⟩; rw [abs_of_nonneg (by omega)]; omega
        · intro x hx1 hxv hnot
          exfalso; apply hnot
          rw [h2.1, h1.1, List.mem_append, List.mem_append]
          exact Or.inl (Or.inl ((hside x hx1 (by omega)).2 (by omega)))
        · intro y hy1 hynot hlt
          exact hdecouple (R + 2) (by omega) (by omega) y hy1
            (fun h => hynot (by rw [h2.1, h1.1]; exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl h))))) hlt
      refine ⟨3, R + 3, 2, by omega, by omega, rfl, by omega, ?_, ?_, ?_⟩
      · simpa [show R + 3 - 2 = R + 1 by omega] using h3.2
      · exact hn_ge h3.1 hz2
      · intro z
        rw [h3.1, h2.1, h1.1]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (((hz | rfl) | rfl) | rfl)
          · exact Or.inl hz
          · exact Or.inr ⟨R + 3, by omega, by omega, rfl⟩
          · exact Or.inr ⟨R + 2, by omega, by omega, rfl⟩
          · exact Or.inr ⟨R + 1, by omega, by omega, rfl⟩
        · rintro (hz | ⟨x, hx1, hx2, rfl⟩)
          · exact Or.inl (Or.inl (Or.inl hz))
          · have : x = R + 1 ∨ x = R + 2 ∨ x = R + 3 := by omega
            rcases this with rfl | rfl | rfl <;> tauto
  · -- st = 2: R - 2 -> R + 2 -> R + 1
    have h1 : walk (n + 1) = walk n ++ [pt s (R + 2)] ∧ walkLast (n + 1) = pt s (R + 2) := by
      apply march_step_aux hR hzero hlast
      · rw [hside (R + 2) (by omega) (by omega)]; omega
      · omega
      · omega
      · refine ⟨2, by omega, ?_⟩; rw [abs_of_nonpos (by omega)]; omega
      · intro x hx1 hxv hnot
        have hx_gt : R < x := by
          by_contra hle
          exact hnot ((hside x hx1 (by omega)).2 (by omega))
        rw [abs_of_nonpos (by omega)]; omega
      · exact hdecouple (R - 2) (by omega) (by omega)
    have hz1 : (0 : ℤ) ∈ walk (n + 1) := hn_ge h1.1 hzero
    have h2 : walk (n + 2) = walk (n + 1) ++ [pt s (R + 1)] ∧ walkLast (n + 2) = pt s (R + 1) := by
      apply march_step_aux hR hz1 h1.2
      · rw [h1.1, List.mem_append, List.mem_singleton, hside (R + 1) (by omega) (by omega)]
        rintro (h | h)
        · omega
        · have := pt_inj h; omega
      · omega
      · omega
      · refine ⟨1, by omega, ?_⟩; rw [abs_of_nonneg (by omega)]; omega
      · intro x hx1 hxv hnot
        exfalso; apply hnot
        rw [h1.1, List.mem_append]
        exact Or.inl ((hside x hx1 (by omega)).2 (by omega))
      · intro y hy1 hynot hlt
        exact hdecouple (R + 2) (by omega) (by omega) y hy1
          (fun h => hynot (by rw [h1.1]; exact List.mem_append.2 (Or.inl h))) hlt
    refine ⟨2, R + 2, 1, by omega, by omega, rfl, by omega, ?_, ?_, ?_⟩
    · simpa [show R + 2 - 1 = R + 1 by omega] using h2.2
    · exact hn_ge h2.1 hz1
    · intro z
      rw [h2.1, h1.1]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ((hz | rfl) | rfl)
        · exact Or.inl hz
        · exact Or.inr ⟨R + 2, by omega, by omega, rfl⟩
        · exact Or.inr ⟨R + 1, by omega, by omega, rfl⟩
      · rintro (hz | ⟨x, hx1, hx2, rfl⟩)
        · exact Or.inl (Or.inl hz)
        · have : x = R + 1 ∨ x = R + 2 := by omega
          rcases this with rfl | rfl <;> tauto

lemma march_to_window (target_lo T : ℕ) (s : Bool) :
    ∀ (gap : ℕ) (n R st : ℕ),
      R ≤ target_lo + 2 → target_lo - R ≤ gap →
      5 ≤ R → target_lo + 6 ≤ T → st ≤ 2 →
      (0 : ℤ) ∈ walk n →
      walkLast n = pt s (R - st) →
      (∀ x : ℕ, 1 ≤ x → x ≤ T → (pt s x ∈ walk n ↔ x ≤ R)) →
      (∀ u, R - 2 ≤ u → u ≤ target_lo + 3 → ∀ y : ℕ, 1 ≤ y → pt (!s) y ∉ walk n →
        encode (pt (!s) y) < encode (pt s (target_lo + 4)) →
        ¬ ∃ c : ℕ, 0 < c ∧ |pt s u - pt (!s) y| = (c : ℤ) ^ 2) →
      ∃ n' R' st',
        R ≤ R' ∧ target_lo ≤ R' ∧ R' ≤ target_lo + 2 ∧ st' ≤ 2 ∧
        walkLast n' = pt s (R' - st') ∧
        (0 : ℤ) ∈ walk n' ∧
        (∀ z : ℤ, z ∈ walk n' ↔ z ∈ walk n ∨ ∃ x, R < x ∧ x ≤ R' ∧ z = pt s x)
  | 0, n, R, st, hR_hi, hgap, hR5, hT, hst, hzero, hlast, hside, _hdec => by
    have hR_lo : target_lo ≤ R := by omega
    refine ⟨n, R, st, le_refl R, hR_lo, hR_hi, hst, hlast, hzero, ?_⟩
    intro z; constructor
    · exact Or.inl
    · rintro (hz | ⟨x, hx1, hx2, _⟩); exact hz; omega
  | gap + 1, n, R, st, hR_hi, hgap, hR5, hT, hst, hzero, hlast, hside, hdec => by
    by_cases hdone : target_lo ≤ R
    · refine ⟨n, R, st, le_refl R, hdone, hR_hi, hst, hlast, hzero, ?_⟩
      intro z; constructor
      · exact Or.inl
      · rintro (hz | ⟨x, hx1, hx2, _⟩); exact hz; omega
    · have hR_lt : R < target_lo := Nat.lt_of_not_le hdone
      have hdec_step : ∀ u, R - 2 ≤ u → u ≤ R + 3 → ∀ y : ℕ, 1 ≤ y → pt (!s) y ∉ walk n →
          encode (pt (!s) y) < encode (pt s (R + 4)) →
          ¬ ∃ c : ℕ, 0 < c ∧ |pt s u - pt (!s) y| = (c : ℤ) ^ 2 := by
        intro u hu1 hu2 y hy1 hynot hlt
        apply hdec u hu1 (by omega) y hy1 hynot
        exact lt_of_lt_of_le hlt (encode_pt_le_of_le (by omega) (by omega))
      obtain ⟨d, R1, st1, hd1, hd3, hR1eq, hst1, hlast1, hz1, hmem1⟩ :=
        march_clean hR5 (by omega : R + 4 ≤ T) hst hzero hlast hside hdec_step
      have hside1 : ∀ x : ℕ, 1 ≤ x → x ≤ T → (pt s x ∈ walk (n + d) ↔ x ≤ R1) := by
        intro x hx1 hxT
        rw [hmem1, hside x hx1 hxT]
        constructor
        · rintro (hxR | ⟨x', hx'1, hx'2, heq⟩)
          · omega
          · have := pt_inj heq; subst this; omega
        · intro hxR1
          by_cases hxR : x ≤ R
          · exact Or.inl hxR
          · exact Or.inr ⟨x, by omega, hxR1, rfl⟩
      have hdec1 : ∀ u, R1 - 2 ≤ u → u ≤ target_lo + 3 → ∀ y : ℕ, 1 ≤ y →
          pt (!s) y ∉ walk (n + d) →
          encode (pt (!s) y) < encode (pt s (target_lo + 4)) →
          ¬ ∃ c : ℕ, 0 < c ∧ |pt s u - pt (!s) y| = (c : ℤ) ^ 2 := by
        intro u hu1 hu2 y hy1 hynot hlt
        have hynot0 : pt (!s) y ∉ walk n := fun h => hynot ((hmem1 _).2 (Or.inl h))
        exact hdec u (by omega) hu2 y hy1 hynot0 hlt
      obtain ⟨n', R', st', hRR', hlo', hhi', hst', hlast', hz', hmem'⟩ :=
        march_to_window target_lo T s gap (n + d) R1 st1
          (by omega) (by omega) (by omega) hT hst1 hz1 hlast1 hside1 hdec1
      refine ⟨n', R', st', by omega, hlo', hhi', hst', hlast', hz', ?_⟩
      intro z
      rw [hmem', hmem1]
      constructor
      · rintro ((hz | ⟨x, hx1, hx2, rfl⟩) | ⟨x, hx1, hx2, rfl⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨x, hx1, by omega, rfl⟩
        · exact Or.inr ⟨x, by omega, hx2, rfl⟩
      · rintro (hz | ⟨x, hx1, hx2, rfl⟩)
        · exact Or.inl (Or.inl hz)
        · by_cases hxR1 : x ≤ R1
          · exact Or.inl (Or.inr ⟨x, hx1, hxR1, rfl⟩)
          · exact Or.inr ⟨x, by omega, hx2, rfl⟩

/-! ### Engine A: Single-Side Relative-Window Simulator -/

def natDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

lemma natDiff_eq_int_abs (a b : ℕ) : (natDiff a b : ℤ) = |(a : ℤ) - (b : ℤ)| := by
  unfold natDiff
  split_ifs with h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

lemma natDiff_le_of_le {a b W : ℕ} (ha : a ≤ W) (hb : b ≤ W) : natDiff a b ≤ W := by
  unfold natDiff
  split_ifs <;> omega

def isSmallSq30 : ℕ → Bool
  | 1 | 4 | 9 | 16 | 25 => true
  | _ => false

lemma isSmallSq30_iff {d : ℕ} (hd : d ≤ 35) :
    isSmallSq30 d = true ↔ ∃ c : ℕ, 0 < c ∧ d = c * c := by
  constructor
  · intro h
    rcases (by omega : d = 1 ∨ d = 4 ∨ d = 9 ∨ d = 16 ∨ d = 25 ∨
        (d ≠ 1 ∧ d ≠ 4 ∧ d ≠ 9 ∧ d ≠ 16 ∧ d ≠ 25)) with
      rfl | rfl | rfl | rfl | rfl | hne
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨5, by omega, rfl⟩
    · exfalso
      rcases hne with ⟨h1, h4, h9, h16, h25⟩
      revert h; unfold isSmallSq30
      split <;> simp_all
  · rintro ⟨c, hc0, rfl⟩
    have hc_le : c ≤ 5 := by nlinarith
    rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) with
      rfl | rfl | rfl | rfl | rfl <;> decide

def cleanBits1 (R : ℕ) : ℕ := ((1 <<< R) - 1) <<< 1

lemma testBit_cleanBits1 (R j : ℕ) :
    (cleanBits1 R).testBit j = true ↔ 1 ≤ j ∧ j ≤ R := by
  unfold cleanBits1
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  omega

def findNextOne (mask cur : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | lo, fuel + 1 =>
    if !(mask.testBit lo) && isSmallSq30 (natDiff cur lo) then some lo
    else findNextOne mask cur (lo + 1) fuel

lemma findNextOne_spec (mask cur : ℕ) :
    ∀ fuel lo v : ℕ,
      findNextOne mask cur lo fuel = some v →
      lo ≤ v ∧ v < lo + fuel ∧
      mask.testBit v = false ∧
      isSmallSq30 (natDiff cur v) = true ∧
      ∀ j : ℕ, lo ≤ j → j < v →
        mask.testBit j = true ∨ isSmallSq30 (natDiff cur j) = false
  | 0, lo, v, h => by simp [findNextOne] at h
  | fuel + 1, lo, v, h => by
    unfold findNextOne at h
    split_ifs at h with hcond
    · cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      refine ⟨le_refl lo, by omega, hcond.1, hcond.2, fun j hj1 hj2 => by omega⟩
    · obtain ⟨hlo, hhi, hbit, hsq, hmin⟩ := findNextOne_spec mask cur fuel (lo + 1) v h
      refine ⟨by omega, by omega, hbit, hsq, fun j hj1 hj2 => ?_⟩
      rcases eq_or_lt_of_le hj1 with rfl | hjgt
      · by_cases hb : mask.testBit lo = true
        · exact Or.inl hb
        · right
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          have hb0 : mask.testBit lo = false := Bool.eq_false_iff.2 hb
          by_contra hsq_ne
          exact hcond ⟨hb0, Bool.eq_true_of_not_eq_false hsq_ne⟩
      · exact hmin j (by omega) hj2

def checkCleanOne (mask cur : ℕ) : Option (ℕ × ℕ) :=
  if mask == cleanBits1 cur then some (cur, 0)
  else if mask == cleanBits1 (cur + 1) then some (cur + 1, 1)
  else if mask == cleanBits1 (cur + 2) then some (cur + 2, 2)
  else none

lemma checkCleanOne_spec {mask cur R st : ℕ}
    (h : checkCleanOne mask cur = some (R, st)) :
    cur ≤ R ∧ R ≤ cur + 2 ∧ st = R - cur ∧ st ≤ 2 ∧ mask = cleanBits1 R := by
  unfold checkCleanOne at h
  split_ifs at h with h0 h1 h2
  · cases h; simp only [beq_iff_eq] at h0; exact ⟨by omega, by omega, by omega, by omega, h0⟩
  · cases h; simp only [beq_iff_eq] at h1; exact ⟨by omega, by omega, by omega, by omega, h1⟩
  · cases h; simp only [beq_iff_eq] at h2; exact ⟨by omega, by omega, by omega, by omega, h2⟩

def simOneRun (W : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | fuel, mask, cur =>
    match checkCleanOne mask cur with
    | some (R, st) => if R ≤ W then some (0, R, st) else none
    | none =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match findNextOne mask cur 1 W with
        | none => none
        | some v =>
          match simOneRun W fuel' (mask ||| (1 <<< v)) v with
          | none => none
          | some (steps, R_off, st) => some (steps + 1, R_off, st)

lemma simOneRun_bit_le {W : ℕ} :
    ∀ fuel mask cur steps R_off st,
      simOneRun W fuel mask cur = some (steps, R_off, st) →
      ∀ j : ℕ, mask.testBit j = true → 1 ≤ j ∧ j ≤ R_off
  | fuel, mask, cur, steps, R_off, st, h => by
    unfold simOneRun at h
    cases hc : checkCleanOne mask cur with
    | some p =>
      rw [hc] at h
      rcases p with ⟨R, st'⟩
      simp only at h
      split_ifs at h with hRW
      cases h
      obtain ⟨_, _, _, _, rfl⟩ := checkCleanOne_spec hc
      intro j hj
      exact (testBit_cleanBits1 R_off j).1 hj
    | none =>
      rw [hc] at h
      cases fuel with
      | zero => simp at h
      | succ fuel' =>
        simp only at h
        cases hf : findNextOne mask cur 1 W with
        | none => simp [hf] at h
        | some v =>
          rw [hf] at h
          simp only at h
          cases hs : simOneRun W fuel' (mask ||| (1 <<< v)) v with
          | none => simp [hs] at h
          | some res =>
            rcases res with ⟨steps', R', st'⟩
            rw [hs] at h
            cases h
            intro j hj
            apply simOneRun_bit_le fuel' (mask ||| (1 <<< v)) v steps' R_off st hs j
            simp [Nat.testBit_or, hj]

def OneSideState (B W : ℕ) (s : Bool) (n mask cur : ℕ) : Prop :=
  1 ≤ B ∧ W ≤ 30 ∧ cur ≤ W ∧
  (0 : ℤ) ∈ walk n ∧
  walkLast n = pt s (B + cur) ∧
  (∀ x : ℕ, 1 ≤ x → x ≤ B → pt s x ∈ walk n) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ W → (pt s (B + j) ∈ walk n ↔ mask.testBit j = true))

lemma simOneStep_sound {B W : ℕ} {s : Bool} {n mask cur v : ℕ}
    (hst : OneSideState B W s n mask cur)
    (hopp : ∀ y : ℕ, 1 ≤ y → y ≤ B + W → pt (!s) y ∈ walk n)
    (hf : findNextOne mask cur 1 W = some v) :
    OneSideState B W s (n + 1) (mask ||| (1 <<< v)) v ∧
    walk (n + 1) = walk n ++ [pt s (B + v)] := by
  rcases hst with ⟨hB, hW, hcur, hzero, hlast, hbelow, hwin⟩
  obtain ⟨hv1, hvW', hbitv, hsqv, hminv⟩ := findNextOne_spec mask cur W 1 v hf
  have hvW : v ≤ W := by omega
  have hnot : pt s (B + v) ∉ walk n := by
    rw [hwin v hv1 hvW]; simp [hbitv]
  have hsq_ex : ∃ c : ℕ, 0 < c ∧ |walkLast n - pt s (B + v)| = (c : ℤ) ^ 2 := by
    rw [hlast, pt_sub_same_abs]
    have hdiff : |(B + cur : ℤ) - (B + v : ℤ)| = (natDiff cur v : ℤ) := by
      rw [show (B + cur : ℤ) - (B + v : ℤ) = (cur : ℤ) - (v : ℤ) by omega]
      exact (natDiff_eq_int_abs cur v).symm
    obtain ⟨c, hc0, hcc⟩ := (isSmallSq30_iff (le_trans (natDiff_le_of_le hcur hvW)
      (by omega : W ≤ 35))).1 hsqv
    refine ⟨c, hc0, ?_⟩
    push_cast at hdiff ⊢
    rw [hdiff, hcc]
    push_cast; ring
  have hmin : ∀ w : ℤ, encode w < encode (pt s (B + v)) →
      (∃ c : ℕ, 0 < c ∧ |walkLast n - w| = (c : ℤ) ^ 2) → w ∈ walk n := by
    intro w hwlt ⟨c, hc0, hcsq⟩
    rw [hlast] at hcsq
    rcases int_cases_pt w with rfl | ⟨s', x, hx1, rfl⟩
    · exact hzero
    · by_cases hs : s' = s
      · subst s'
        have hxv : x < B + v := encode_pt_same_lt hx1 (by omega) hwlt
        by_cases hxB : x ≤ B
        · exact hbelow x hx1 hxB
        · set j := x - B
          have hj1 : 1 ≤ j := by omega
          have hjv : j < v := by omega
          have hjW : j ≤ W := by omega
          have hdiff : (natDiff cur j : ℤ) = (c : ℤ) ^ 2 := by
            rw [natDiff_eq_int_abs]
            rw [pt_sub_same_abs] at hcsq
            rw [show (cur : ℤ) - (j : ℤ) = ((B + cur : ℕ) : ℤ) - (x : ℤ) by omega]
            exact hcsq
          have hnat : natDiff cur j = c * c := by
            have : (natDiff cur j : ℤ) = ((c * c : ℕ) : ℤ) := by rw [hdiff]; push_cast; ring
            exact_mod_cast this
          have hsqj : isSmallSq30 (natDiff cur j) = true :=
            (isSmallSq30_iff (le_trans (natDiff_le_of_le hcur hjW) (by omega : W ≤ 35))).2
              ⟨c, hc0, hnat⟩
          rcases hminv j hj1 hjv with hbitj | hfalse
          · have hx_eq : B + j = x := by omega
            rw [← hx_eq, hwin j hj1 hjW]
            exact hbitj
          · rw [hfalse] at hsqj; exact Bool.noConfusion hsqj
      · have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
        subst hs'
        have hy_le : x ≤ B + v := by
          by_contra hgt
          have hlt := encode_pt_lt_pt (s₁ := s) (s₂ := !s) (by omega : 0 < B + v)
            (by omega : 0 < x) (by omega : B + v < x)
          omega
        exact hopp x hx1 (by omega)
  obtain ⟨hwalk, hlast1⟩ := walk_step_eq_of_lt hnot hsq_ex hmin
  refine ⟨⟨hB, hW, hvW, ?_, hlast1, ?_, ?_⟩, hwalk⟩
  · rw [hwalk]; exact List.mem_append.2 (Or.inl hzero)
  · intro x hx1 hxB
    rw [hwalk]; exact List.mem_append.2 (Or.inl (hbelow x hx1 hxB))
  · intro j hj1 hjW
    rw [hwalk, List.mem_append, List.mem_singleton, hwin j hj1 hjW]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
    by_cases hjv : j = v
    · subst hjv; simp [Bool.or_true]
    · have hpt_ne : pt s (B + j) ≠ pt s (B + v) := fun h => hjv (by have := pt_inj h; omega)
      simp only [hpt_ne, or_false]
      by_cases hvj : v ≤ j
      · simp [hvj, testBit_one_ne_zero (by omega : j - v ≠ 0)]
      · simp [hvj]

lemma simOneRun_sound {B W : ℕ} {s : Bool} :
    ∀ fuel n mask cur steps R_off st,
      OneSideState B W s n mask cur →
      (∀ y : ℕ, 1 ≤ y → y ≤ B + W → pt (!s) y ∈ walk n) →
      simOneRun W fuel mask cur = some (steps, R_off, st) →
      R_off ≤ W ∧ st ≤ 2 ∧
      walkLast (n + steps) = pt s (B + R_off - st) ∧
      (0 : ℤ) ∈ walk (n + steps) ∧
      (∀ z : ℤ, z ∈ walk (n + steps) ↔
        z ∈ walk n ∨ ∃ x : ℕ, B < x ∧ x ≤ B + R_off ∧ z = pt s x)
  | fuel, n, mask, cur, steps, R_off, st, hst, hopp, h => by
    unfold simOneRun at h
    cases hc : checkCleanOne mask cur with
    | some p =>
      rw [hc] at h
      rcases p with ⟨R, st'⟩
      simp only at h
      split_ifs at h with hRW
      cases h
      obtain ⟨hcurR, _, hsteq, hst2, hmask⟩ := checkCleanOne_spec hc
      rcases hst with ⟨hB, hW, _, hzero, hlast, _, hwin⟩
      refine ⟨hRW, hst2, ?_, ?_, ?_⟩
      · simpa [hsteq, show B + R_off - (R_off - cur) = B + cur by omega] using hlast
      · simpa using hzero
      · intro z
        simp only [Nat.add_zero]
        constructor
        · exact Or.inl
        · rintro (hz | ⟨x, hx1, hx2, rfl⟩)
          · exact hz
          · set j := x - B
            have hj1 : 1 ≤ j := by omega
            have hjR : j ≤ R_off := by omega
            have hjW : j ≤ W := by omega
            have hx_eq : B + j = x := by omega
            rw [← hx_eq, hwin j hj1 hjW, hmask]
            exact (testBit_cleanBits1 R_off j).2 ⟨hj1, hjR⟩
    | none =>
      rw [hc] at h
      cases fuel with
      | zero => simp at h
      | succ fuel' =>
        simp only at h
        cases hf : findNextOne mask cur 1 W with
        | none => simp [hf] at h
        | some v =>
          rw [hf] at h
          simp only at h
          cases hs : simOneRun W fuel' (mask ||| (1 <<< v)) v with
          | none => simp [hs] at h
          | some res =>
            rcases res with ⟨steps', R', st'⟩
            rw [hs] at h
            cases h
            obtain ⟨hst1, hwalk1⟩ := simOneStep_sound hst hopp hf
            have hopp1 : ∀ y : ℕ, 1 ≤ y → y ≤ B + W → pt (!s) y ∈ walk (n + 1) := by
              intro y hy1 hyW
              rw [hwalk1]; exact List.mem_append.2 (Or.inl (hopp y hy1 hyW))
            obtain ⟨hRW, hst2, hlast', hzero', hmem'⟩ :=
              simOneRun_sound fuel' (n + 1) (mask ||| (1 <<< v)) v steps' R_off st hst1 hopp1 hs
            have hv_le : 1 ≤ v ∧ v ≤ R_off := by
              apply simOneRun_bit_le fuel' (mask ||| (1 <<< v)) v steps' R_off st hs v
              simp
            have hB := hst.1
            refine ⟨hRW, hst2, ?_, ?_, ?_⟩
            · simpa [Nat.add_assoc, Nat.add_comm 1 steps'] using hlast'
            · simpa [Nat.add_assoc, Nat.add_comm 1 steps'] using hzero'
            · intro z
              have hadd : n + (steps' + 1) = (n + 1) + steps' := by omega
              rw [hadd, hmem', hwalk1, List.mem_append, List.mem_singleton]
              constructor
              · rintro ((hz | rfl) | ⟨x, hx1, hx2, rfl⟩)
                · exact Or.inl hz
                · exact Or.inr ⟨B + v, by omega, by omega, rfl⟩
                · exact Or.inr ⟨x, hx1, hx2, rfl⟩
              · rintro (hz | ⟨x, hx1, hx2, rfl⟩)
                · exact Or.inl (Or.inl hz)
                · exact Or.inr ⟨x, hx1, hx2, rfl⟩

def targetR4a (mask d : ℕ) : ℕ :=
  match simOneRun 30 35 ((mask <<< 2) ||| (1 <<< d)) d with
  | some (_, R, _) => R
  | none => 0

def greedyBack4aAux (mask prev_d : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 =>
    let cc := (c + 1) * (c + 1)
    if cc < prev_d then
      let d := prev_d - cc
      if 2 ≤ d && d ≤ 4 && mask.testBit (d - 2) then greedyBack4aAux mask prev_d c
      else d
    else greedyBack4aAux mask prev_d c

def greedyBack4a (mask prev_d : ℕ) : ℕ := greedyBack4aAux mask prev_d 6

def checkAll4a (mask : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
    let cur := d + 1
    let ok :=
      if 2 ≤ cur && cur ≤ 4 && mask.testBit (cur - 2) then true
      else
        let init := (mask <<< 2) ||| (1 <<< cur)
        match simOneRun 30 35 init cur with
        | some (_, R, _) =>
          (1 ≤ R) && (R ≤ 30) &&
          match simOneRun R 35 init cur with
          | some (_, R', _) => R' == R
          | none => false
        | none => false
    ok && checkAll4a mask d

def checkAll4aMasks : ℕ → Bool
  | 0 => true
  | m + 1 => checkAll4a m 19 && checkAll4aMasks m

theorem phase4a_all_ok : checkAll4aMasks 5 = true := by decide

def checkTight4a (mask : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let prev_d := 20 + i
    let d := greedyBack4a mask prev_d
    let R := targetR4a mask d
    let ok := (1 ≤ d) && (d ≤ 19) && (R + 3 ≤ prev_d) &&
      (!(22 ≤ prev_d) || (R + 6 ≤ prev_d))
    ok && checkTight4a mask i

def checkTight4aMasks : ℕ → Bool
  | 0 => true
  | m + 1 => checkTight4a m 16 && checkTight4aMasks m

theorem phase4a_tight_ok : checkTight4aMasks 5 = true := by decide

def targetR4b (gap st : ℕ) : ℕ :=
  match simOneRun 25 25 (cleanBits1 2 ||| (1 <<< (2 + gap))) (2 - st) with
  | some (_, R, _) => R
  | none => 0

def check4bRow (gap : ℕ) : ℕ → Bool
  | 0 => true
  | st + 1 =>
    let init := cleanBits1 2 ||| (1 <<< (2 + gap))
    let ok :=
      match simOneRun 25 25 init (2 - st) with
      | some (_, R, _) =>
        (2 + gap ≤ R) && (R ≤ 2 + gap + 13) &&
        match simOneRun R 25 init (2 - st) with
        | some (_, R', _) => R' == R
        | none => false
      | none => false
    ok && check4bRow gap st

def check4bAll : ℕ → Bool
  | 0 => true
  | g + 1 => check4bRow (g + 1) 3 && check4bAll g

theorem phase4b_ok : check4bAll 7 = true := by decide

/-! ### Phase 3 + Phase 4a + Phase 4b: Descent and Climbing -/

lemma testBit_lt_of_le_four {mask i : ℕ} (hm : mask ≤ 4) (hi : 3 ≤ i) :
    mask.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  have : 8 ≤ 2 ^ i := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  omega

lemma checkAll4a_sound :
    ∀ n mask d, checkAll4a mask n = true → 1 ≤ d → d ≤ n →
      ¬(2 ≤ d ∧ d ≤ 4 ∧ mask.testBit (d - 2) = true) →
      let R := targetR4a mask d
      1 ≤ R ∧ R ≤ 30 ∧
      ∃ steps st, simOneRun R 35 ((mask <<< 2) ||| (1 <<< d)) d = some (steps, R, st)
  | 0, _, d, _, hd1, hd0, _ => by omega
  | n + 1, mask, d, hchk, hd1, hdn, hnot => by
    unfold checkAll4a at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases htop : d = n + 1
    · subst htop
      have h1 := hchk.1
      rw [if_neg (by rintro ⟨⟨h2, h4⟩, hb⟩; exact hnot ⟨by simpa using h2, by simpa using h4, hb⟩)] at h1
      unfold targetR4a
      cases hs : simOneRun 30 35 ((mask <<< 2) ||| (1 <<< (n + 1))) (n + 1) with
      | none => rw [hs] at h1; simp at h1
      | some res =>
        rcases res with ⟨steps0, R, st0⟩
        rw [hs] at h1
        dsimp only at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        rcases h1 with ⟨⟨hR1, hR30⟩, hsub⟩
        refine ⟨hR1, hR30, ?_⟩
        cases hs2 : simOneRun R 35 ((mask <<< 2) ||| (1 <<< (n + 1))) (n + 1) with
        | none => rw [hs2] at hsub; simp at hsub
        | some res2 =>
          rcases res2 with ⟨steps, R', st⟩
          rw [hs2] at hsub
          simp only [beq_iff_eq] at hsub
          subst R'
          exact ⟨steps, st, rfl⟩
    · exact checkAll4a_sound n mask d hchk.2 hd1 (by omega) hnot

lemma checkAll4aMasks_sound :
    ∀ k mask, checkAll4aMasks k = true → mask < k → checkAll4a mask 19 = true
  | 0, mask, _, hlt => by omega
  | k + 1, mask, hchk, hlt => by
    unfold checkAll4aMasks at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases heq : mask = k
    · subst heq; exact hchk.1
    · exact checkAll4aMasks_sound k mask hchk.2 (by omega)

lemma phase4a_spec {mask d : ℕ} (hm : mask ≤ 4) (hd1 : 1 ≤ d) (hd19 : d ≤ 19)
    (hnot : ¬(2 ≤ d ∧ d ≤ 4 ∧ mask.testBit (d - 2) = true)) :
    1 ≤ targetR4a mask d ∧ targetR4a mask d ≤ 30 ∧
    ∃ steps st, simOneRun (targetR4a mask d) 35 ((mask <<< 2) ||| (1 <<< d)) d =
      some (steps, targetR4a mask d, st) :=
  checkAll4a_sound 19 mask d (checkAll4aMasks_sound 5 mask phase4a_all_ok (by omega)) hd1 hd19 hnot

lemma checkTight4a_sound :
    ∀ n mask prev_d, checkTight4a mask n = true → 20 ≤ prev_d → prev_d < 20 + n →
      let d := greedyBack4a mask prev_d
      let R := targetR4a mask d
      1 ≤ d ∧ d ≤ 19 ∧ R + 3 ≤ prev_d ∧ (22 ≤ prev_d → R + 6 ≤ prev_d)
  | 0, _, _, _, h1, h2 => by omega
  | i + 1, mask, prev_d, hchk, hlo, hhi => by
    unfold checkTight4a at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases htop : prev_d = 20 + i
    · subst htop
      have h1 := hchk.1
      simp only [Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at h1
      rcases h1 with ⟨⟨⟨hd1, hd19⟩, hR3⟩, hR6⟩
      refine ⟨hd1, hd19, hR3, fun h22 => ?_⟩
      rcases hR6 with hnot22 | h6
      · exact absurd h22 hnot22
      · exact h6
    · exact checkTight4a_sound i mask prev_d hchk.2 hlo (by omega)

lemma checkTight4aMasks_sound :
    ∀ k mask, checkTight4aMasks k = true → mask < k → checkTight4a mask 16 = true
  | 0, _, _, hlt => by omega
  | k + 1, mask, hchk, hlt => by
    unfold checkTight4aMasks at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases heq : mask = k
    · subst heq; exact hchk.1
    · exact checkTight4aMasks_sound k mask hchk.2 (by omega)

lemma phase4a_tight_spec {mask prev_d : ℕ} (hm : mask ≤ 4) (h20 : 20 ≤ prev_d) (h35 : prev_d ≤ 35) :
    let d := greedyBack4a mask prev_d
    let R := targetR4a mask d
    1 ≤ d ∧ d ≤ 19 ∧ R + 3 ≤ prev_d ∧ (22 ≤ prev_d → R + 6 ≤ prev_d) :=
  checkTight4a_sound 16 mask prev_d (checkTight4aMasks_sound 5 mask phase4a_tight_ok (by omega))
    h20 (by omega)

lemma greedyBack4aAux_eq (mask prev_d c : ℕ) (hc0 : 0 < c)
    (hd1 : c * c < prev_d)
    (hnot : ¬(2 ≤ prev_d - c * c ∧ prev_d - c * c ≤ 4 ∧ mask.testBit (prev_d - c * c - 2) = true))
    (hmax : ∀ c' : ℕ, c < c' → prev_d ≤ c' * c' ∨
      (2 ≤ prev_d - c' * c' ∧ prev_d - c' * c' ≤ 4 ∧ mask.testBit (prev_d - c' * c' - 2) = true)) :
    ∀ m : ℕ, c ≤ m → greedyBack4aAux mask prev_d m = prev_d - c * c
  | 0, hcm => by omega
  | m + 1, hcm => by
    unfold greedyBack4aAux
    dsimp only
    by_cases heq : c = m + 1
    · subst heq
      rw [if_pos hd1]
      have hblk : (2 ≤ prev_d - (m + 1) * (m + 1) && prev_d - (m + 1) * (m + 1) ≤ 4 &&
          mask.testBit (prev_d - (m + 1) * (m + 1) - 2)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h2 : 2 ≤ prev_d - (m + 1) * (m + 1)
        · by_cases h4 : prev_d - (m + 1) * (m + 1) ≤ 4
          · right; exact Bool.eq_false_iff.2 fun hb => hnot ⟨h2, h4, hb⟩
          · left; right; exact h4
        · left; left; exact h2
      rw [hblk]; simp
    · have hcm' : c ≤ m := by omega
      rcases hmax (m + 1) (by omega) with hge | hblk
      · have hnotlt : ¬((m + 1) * (m + 1) < prev_d) := by omega
        rw [if_neg hnotlt]
        exact greedyBack4aAux_eq mask prev_d c hc0 hd1 hnot hmax m hcm'
      · by_cases hlt : (m + 1) * (m + 1) < prev_d
        · rw [if_pos hlt]
          have hblk_true : (2 ≤ prev_d - (m + 1) * (m + 1) &&
              prev_d - (m + 1) * (m + 1) ≤ 4 &&
              mask.testBit (prev_d - (m + 1) * (m + 1) - 2)) = true := by
            simp [hblk]
          rw [if_pos hblk_true]
          exact greedyBack4aAux_eq mask prev_d c hc0 hd1 hnot hmax m hcm'
        · rw [if_neg hlt]
          exact greedyBack4aAux_eq mask prev_d c hc0 hd1 hnot hmax m hcm'

lemma check4bRow_sound :
    ∀ n gap st, check4bRow gap n = true → st < n →
      2 + gap ≤ targetR4b gap st ∧ targetR4b gap st ≤ 2 + gap + 13 ∧
      ∃ steps st', simOneRun (targetR4b gap st) 25 (cleanBits1 2 ||| (1 <<< (2 + gap))) (2 - st) =
        some (steps, targetR4b gap st, st')
  | 0, _, _, _, hlt => by omega
  | n + 1, gap, st, hchk, hlt => by
    unfold check4bRow at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases heq : st = n
    · subst heq
      have h1 := hchk.1
      unfold targetR4b
      cases hs : simOneRun 25 25 (cleanBits1 2 ||| (1 <<< (2 + gap))) (2 - st) with
      | none => rw [hs] at h1; simp at h1
      | some res =>
        rcases res with ⟨steps0, R, st0⟩
        rw [hs] at h1
        dsimp only at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        rcases h1 with ⟨⟨hlo, hhi⟩, hsub⟩
        refine ⟨hlo, hhi, ?_⟩
        cases hs2 : simOneRun R 25 (cleanBits1 2 ||| (1 <<< (2 + gap))) (2 - st) with
        | none => rw [hs2] at hsub; simp at hsub
        | some res2 =>
          rcases res2 with ⟨steps, R', st'⟩
          rw [hs2] at hsub
          simp only [beq_iff_eq] at hsub
          subst R'
          exact ⟨steps, st', rfl⟩
    · exact check4bRow_sound n gap st hchk.2 (by omega)

lemma check4bAll_sound :
    ∀ n gap, check4bAll n = true → 1 ≤ gap → gap ≤ n → check4bRow gap 3 = true
  | 0, _, _, hg1, hg0 => by omega
  | n + 1, gap, hchk, hg1, hgn => by
    unfold check4bAll at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases heq : gap = n + 1
    · subst heq; exact hchk.1
    · exact check4bAll_sound n gap hchk.2 hg1 (by omega)

lemma phase4b_spec {gap st : ℕ} (hg1 : 1 ≤ gap) (hg7 : gap ≤ 7) (hst : st ≤ 2) :
    ∃ W steps st', 2 + gap ≤ W ∧ W ≤ 2 + gap + 13 ∧
      simOneRun W 25 (cleanBits1 2 ||| (1 <<< (2 + gap))) (2 - st) =
        some (steps, W, st') := by
  have h := check4bRow_sound 3 gap st (check4bAll_sound 7 gap phase4b_ok hg1 hg7) (by omega)
  exact ⟨targetR4b gap st, h.2.2.choose, h.2.2.choose_spec.choose, h.1, h.2.1,
    h.2.2.choose_spec.choose_spec⟩

lemma phase4a_fill {k L_pas mask n y y' c : ℕ} {s : Bool}
    (hL_pos : 419 ≤ L_pas) (hmask : mask ≤ 4)
    (hyL : L_pas + 20 ≤ y) (hyM : y ≤ M (k + 1) + 2) (hMdiff : L_pas + 24 ≤ M (k + 1))
    (hy'_ge : L_pas + 1 ≤ y') (hy'_19 : y' ≤ L_pas + 19)
    (hy'_eq : y' = y - c * c) (hc0 : 0 < c) (hc_sq_lt : c * c < y - L_pas)
    (hy'_not_blk : ¬(2 ≤ y' - L_pas ∧ y' - L_pas ≤ 4 ∧ mask.testBit (y' - L_pas - 2) = true))
    (hc_max : ∀ c' : ℕ, c < c' → y - L_pas ≤ c' * c' ∨
      (2 ≤ y - L_pas - c' * c' ∧ y - L_pas - c' * c' ≤ 4 ∧
        mask.testBit (y - L_pas - c' * c' - 2) = true))
    (hzero1 : (0 : ℤ) ∈ walk (n + 1)) (hlast1 : walkLast (n + 1) = pt (!s) y')
    (hstep1 : walk (n + 1) = walk n ++ [pt (!s) y'])
    (hside_s1 : ∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 2 → pt s x ∈ walk (n + 1))
    (hside_opp : ∀ z : ℕ, 1 ≤ z → z ≤ y → (pt (!s) z ∈ walk n ↔
      z ≤ L_pas ∨ (L_pas + 2 ≤ z ∧ z ≤ L_pas + 4 ∧ mask.testBit (z - L_pas - 2) = true) ∨ z = y)) :
    ∃ n' R st,
      L_pas + 1 ≤ R ∧ R + 3 ≤ y ∧ (L_pas + 22 ≤ y → R + 6 ≤ y) ∧ st ≤ 2 ∧
      walkLast n' = pt (!s) (R - st) ∧
      (0 : ℤ) ∈ walk n' ∧
      (∀ z : ℕ, L_pas + 2 ≤ z → z ≤ L_pas + 4 → mask.testBit (z - L_pas - 2) = true → z ≤ R) ∧
      (∀ w : ℤ, w ∈ walk n' ↔ w ∈ walk n ∨ ∃ x : ℕ, L_pas < x ∧ x ≤ R ∧ w = pt (!s) x) := by
  set d := y' - L_pas
  have hd1 : 1 ≤ d := by omega
  have hd19 : d ≤ 19 := by omega
  obtain ⟨hR1, hR30, steps, st, hsim⟩ := phase4a_spec hmask hd1 hd19 hy'_not_blk
  rcases (⟨targetR4a mask d, rfl⟩ : ∃ R_off, R_off = targetR4a mask d) with ⟨R_off, hR_off_eq⟩
  rw [← hR_off_eq] at hR1 hR30 hsim
  have hR_tight : R_off + 3 ≤ y - L_pas ∧ (22 ≤ y - L_pas → R_off + 6 ≤ y - L_pas) := by
    by_cases hy35 : y - L_pas ≤ 35
    · have hc_le6 : c ≤ 6 := by nlinarith
      have hgb : d = greedyBack4a mask (y - L_pas) := by
        unfold greedyBack4a
        rw [greedyBack4aAux_eq mask (y - L_pas) c hc0 hc_sq_lt
          (by
            intro ⟨h2, h4, hb⟩; apply hy'_not_blk
            have hd_eq : d = y - L_pas - c * c := by omega
            rw [hd_eq]; exact ⟨h2, h4, hb⟩)
          hc_max 6 hc_le6]
        omega
      have hspec := phase4a_tight_spec hmask (by omega : 20 ≤ y - L_pas) hy35
      dsimp only at hspec
      rw [← hgb, ← hR_off_eq] at hspec
      exact ⟨hspec.2.2.1, hspec.2.2.2⟩
    · constructor <;> omega
  clear hR_off_eq
  have hBM : L_pas + R_off ≤ M (k + 1) - 2 := by
    by_cases hyM1 : y ≤ M (k + 1) - 1
    · omega
    · have h22 : 22 ≤ y - L_pas := by omega
      have := hR_tight.2 h22
      omega
  have hwin_init : ∀ j : ℕ, 1 ≤ j → j ≤ R_off →
      (pt (!s) (L_pas + j) ∈ walk (n + 1) ↔ ((mask <<< 2) ||| (1 <<< d)).testBit j = true) := by
    intro j hj1 hjR
    have hlt_y : L_pas + j < y := by omega
    rw [hstep1, List.mem_append, List.mem_singleton, hside_opp (L_pas + j) (by omega) (by omega)]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
    constructor
    · rintro ((h1 | ⟨h2, h4, hb⟩ | h3) | heq)
      · omega
      · rw [Bool.or_eq_true]; left
        have hj2 : 2 ≤ j := by omega
        simp only [hj2, decide_true, Bool.true_and]
        simpa [show L_pas + j - L_pas - 2 = j - 2 by omega] using hb
      · omega
      · have : j = d := by have := pt_inj heq; omega
        subst this; simp [Bool.or_true]
    · intro hbit
      rw [Bool.or_eq_true] at hbit
      rcases hbit with hleft | hright
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hleft
        rcases hleft with ⟨hj2, hb⟩
        have hj4 : j ≤ 4 := by
          by_contra hgt4
          have := testBit_lt_of_le_four hmask (by omega : 3 ≤ j - 2)
          rw [hb] at this; exact Bool.noConfusion this
        left; right; left
        exact ⟨by omega, by omega, by simpa [show L_pas + j - L_pas - 2 = j - 2 by omega] using hb⟩
      · have hjd : j = d := by
          by_contra hne
          by_cases hdj : d ≤ j
          · simp [hdj, testBit_one_ne_zero (by omega : j - d ≠ 0)] at hright
          · simp [hdj] at hright
        right; subst hjd; congr 1; omega
  have hstate : OneSideState L_pas R_off (!s) (n + 1) ((mask <<< 2) ||| (1 <<< d)) d := by
    refine ⟨by omega, by omega, ?_, hzero1, ?_, ?_, hwin_init⟩
    · exact (simOneRun_bit_le 35 ((mask <<< 2) ||| (1 <<< d)) d steps R_off st hsim d (by simp)).2
    · simpa [d, show L_pas + (y' - L_pas) = y' by omega] using hlast1
    · intro x hx1 hxL
      rw [hstep1]; apply List.mem_append.2; left
      exact (hside_opp x hx1 (by omega)).2 (Or.inl hxL)
  have hopp : ∀ x : ℕ, 1 ≤ x → x ≤ L_pas + R_off → pt (!(!s)) x ∈ walk (n + 1) := by
    intro x hx1 hxhi
    simpa using hside_s1 x hx1 (by omega)
  obtain ⟨_, hst2, hlast', hzero', hmem'⟩ :=
    simOneRun_sound 35 (n + 1) ((mask <<< 2) ||| (1 <<< d)) d steps R_off st hstate hopp hsim
  refine ⟨n + 1 + steps, L_pas + R_off, st, by omega, by omega, fun h22 => by have := hR_tight.2 (by omega); omega,
    hst2, ?_, hzero', ?_, ?_⟩
  · simpa using hlast'
  · intro z hz2 hz4 hb
    have hbit : ((mask <<< 2) ||| (1 <<< d)).testBit (z - L_pas) = true := by
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      rw [Bool.or_eq_true]; left
      simp only [show 2 ≤ z - L_pas by omega, decide_true, Bool.true_and]
      simpa using hb
    have hle := (simOneRun_bit_le 35 ((mask <<< 2) ||| (1 <<< d)) d steps R_off st hsim (z - L_pas) hbit).2
    omega
  · intro w
    rw [hmem', hstep1, List.mem_append, List.mem_singleton]
    have hd_le : d ≤ R_off :=
      (simOneRun_bit_le 35 ((mask <<< 2) ||| (1 <<< d)) d steps R_off st hsim d (by simp)).2
    constructor
    · rintro ((hw | rfl) | ⟨x, hx1, hx2, rfl⟩)
      · exact Or.inl hw
      · exact Or.inr ⟨y', by omega, by omega, rfl⟩
      · exact Or.inr ⟨x, hx1, hx2, rfl⟩
    · rintro (hw | ⟨x, hx1, hx2, rfl⟩)
      · exact Or.inl (Or.inl hw)
      · exact Or.inr ⟨x, hx1, hx2, rfl⟩

lemma phase4b_swallow {k L_pas mask n n1 R1 st1 y y' : ℕ} {s : Bool}
    (hL_pos : 419 ≤ L_pas) (hy'20 : L_pas + 20 ≤ y') (hy'64 : y' + 64 ≤ y) (hyM : y ≤ M (k + 1) + 2)
    (hR1_lo : L_pas + 1 ≤ R1) (hR1_hi : R1 + 3 ≤ y') (hst1 : st1 ≤ 2)
    (hlast1 : walkLast n1 = pt (!s) (R1 - st1)) (hz1 : (0 : ℤ) ∈ walk n1)
    (hstep1 : walk (n + 1) = walk n ++ [pt (!s) y'])
    (hside_s1 : ∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 2 → pt s x ∈ walk (n + 1))
    (hside_opp1 : ∀ z : ℕ, 1 ≤ z → z ≤ y - 1 → (pt (!s) z ∈ walk (n + 1) ↔
      z ≤ L_pas ∨ (L_pas + 2 ≤ z ∧ z ≤ L_pas + 4 ∧ mask.testBit (z - L_pas - 2) = true) ∨ z = y'))
    (hmask1 : ∀ z : ℕ, L_pas + 2 ≤ z → z ≤ L_pas + 4 → mask.testBit (z - L_pas - 2) = true → z ≤ R1)
    (hmem1 : ∀ w : ℤ, w ∈ walk n1 ↔ w ∈ walk (n + 1) ∨ ∃ x : ℕ, L_pas < x ∧ x ≤ R1 ∧ w = pt (!s) x) :
    ∃ n' R st,
      L_pas + 1 ≤ R ∧ R + 3 ≤ y ∧ (L_pas + 22 ≤ y → R + 6 ≤ y) ∧ st ≤ 2 ∧
      walkLast n' = pt (!s) (R - st) ∧
      (0 : ℤ) ∈ walk n' ∧
      (∀ z : ℕ, L_pas + 2 ≤ z → z ≤ L_pas + 4 → mask.testBit (z - L_pas - 2) = true → z ≤ R) ∧
      (∀ w : ℤ, w ∈ walk n' ↔ w ∈ walk n ∨ ∃ x : ℕ, L_pas < x ∧ x ≤ R ∧ w = pt (!s) x) := by
  have hside1_below : ∀ x : ℕ, 1 ≤ x → x ≤ y' - 1 → (pt (!s) x ∈ walk n1 ↔ x ≤ R1) := by
    intro x hx1 hxy'
    rw [hmem1, hside_opp1 x hx1 (by omega)]
    constructor
    · rintro ((hxL | ⟨h2, h4, hb⟩ | rfl) | ⟨x', hx'1, hx'2, heq⟩)
      · omega
      · exact hmask1 x h2 h4 hb
      · omega
      · have := pt_inj heq; subst this; omega
    · intro hxR1
      by_cases hxL : x ≤ L_pas
      · exact Or.inl (Or.inl hxL)
      · exact Or.inr ⟨x, by omega, hxR1, rfl⟩
  have hex_win : ∃ n2 R2 st2,
      y' - 7 ≤ R2 ∧ R2 ≤ y' - 3 ∧ L_pas + 13 ≤ R2 ∧ st2 ≤ 2 ∧
      walkLast n2 = pt (!s) (R2 - st2) ∧
      (0 : ℤ) ∈ walk n2 ∧
      (∀ w : ℤ, w ∈ walk n2 ↔ w ∈ walk (n + 1) ∨ ∃ x : ℕ, L_pas < x ∧ x ≤ R2 ∧ w = pt (!s) x) := by
    by_cases hR1_small : R1 ≤ y' - 5
    · have hdec_m : ∀ u, R1 - 2 ≤ u → u ≤ (y' - 7) + 3 → ∀ x : ℕ, 1 ≤ x → pt (!(!s)) x ∉ walk n1 →
          encode (pt (!(!s)) x) < encode (pt (!s) ((y' - 7) + 4)) →
          ¬ ∃ c'' : ℕ, 0 < c'' ∧ |pt (!s) u - pt (!(!s)) x| = (c'' : ℤ) ^ 2 := by
        intro u _ _ x hx1 hxnot hlt _
        apply hxnot
        have hx_le : x ≤ y' - 3 := by
          by_contra hgt
          have := encode_pt_lt_pt (s₁ := !s) (s₂ := s) (by omega : 0 < (y' - 7) + 4)
            (by omega : 0 < x) (by omega : (y' - 7) + 4 < x)
          simp only [Bool.not_not] at hlt
          omega
        have hmem_s1 : pt s x ∈ walk (n + 1) := hside_s1 x hx1 (by omega)
        simpa using (hmem1 (pt s x)).2 (Or.inl hmem_s1)
      obtain ⟨n2, R2, st2, _, hlo2, hhi2, hst2, hlast2, hz2, hmem2⟩ :=
        march_to_window (y' - 7) (y' - 1) (!s) (y' - 7) n1 R1 st1
          (by omega) (by omega) (by omega) (by omega) hst1 hz1 hlast1 hside1_below hdec_m
      refine ⟨n2, R2, st2, hlo2, by omega, by omega, hst2, hlast2, hz2, ?_⟩
      intro w
      rw [hmem2, hmem1]
      constructor
      · rintro ((hw | ⟨x, hx1, hx2, rfl⟩) | ⟨x, hx1, hx2, rfl⟩)
        · exact Or.inl hw
        · exact Or.inr ⟨x, hx1, by omega, rfl⟩
        · exact Or.inr ⟨x, by omega, hx2, rfl⟩
      · rintro (hw | ⟨x, hx1, hx2, rfl⟩)
        · exact Or.inl (Or.inl hw)
        · by_cases hxR1 : x ≤ R1
          · exact Or.inl (Or.inr ⟨x, hx1, hxR1, rfl⟩)
          · exact Or.inr ⟨x, by omega, hx2, rfl⟩
    · refine ⟨n1, R1, st1, by omega, by omega, by omega, hst1, hlast1, hz1, hmem1⟩
  obtain ⟨n2, R2, st2, hR2_lo, hR2_hi, hR2_L, hst2, hlast2, hz2, hmem2⟩ := hex_win
  set B := R2 - 2
  set gap := y' - R2
  have hgap_hi : gap ≤ 7 := by omega
  obtain ⟨W, steps, st', hR4b_lo, hR4b_hi, hsim4b⟩ := phase4b_spec (by omega : 1 ≤ gap) hgap_hi hst2
  have hBW_lt_y : B + W < y := by omega
  have hBW_le_M : B + W ≤ M (k + 1) - 2 := by omega
  have hwin_4b : ∀ j : ℕ, 1 ≤ j → j ≤ W →
      (pt (!s) (B + j) ∈ walk n2 ↔ (cleanBits1 2 ||| (1 <<< (2 + gap))).testBit j = true) := by
    intro j hj1 hjW
    rw [hmem2, hside_opp1 (B + j) (by omega) (by omega)]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
    constructor
    · rintro ((h1 | ⟨h2, h4, _⟩ | heq) | ⟨x, hx1, hx2, heq⟩)
      · omega
      · omega
      · rw [Bool.or_eq_true]; right
        have hj_eq : j = 2 + gap := by omega
        subst hj_eq; simp
      · have hx_eq : x = B + j := (pt_inj heq).symm
        rw [Bool.or_eq_true]; left
        rw [testBit_cleanBits1]
        exact ⟨hj1, by omega⟩
    · intro hbit
      rw [Bool.or_eq_true] at hbit
      rcases hbit with hleft | hright
      · rw [testBit_cleanBits1] at hleft
        right; exact ⟨B + j, by omega, by omega, rfl⟩
      · have hjeq : j = 2 + gap := by
          by_contra hne
          by_cases hle : 2 + gap ≤ j
          · simp [hle, testBit_one_ne_zero (by omega : j - (2 + gap) ≠ 0)] at hright
          · simp [hle] at hright
        left; right; right; omega
  have hstate4b : OneSideState B W (!s) n2 (cleanBits1 2 ||| (1 <<< (2 + gap))) (2 - st2) := by
    refine ⟨by omega, by omega, by omega, hz2, ?_, ?_, hwin_4b⟩
    · simpa [B, show B + (2 - st2) = R2 - st2 by omega] using hlast2
    · intro x hx1 hxB
      rw [hmem2]
      by_cases hxL : x ≤ L_pas
      · left; exact (hside_opp1 x hx1 (by omega)).2 (Or.inl hxL)
      · right; exact ⟨x, by omega, by omega, rfl⟩
  have hopp4b : ∀ x : ℕ, 1 ≤ x → x ≤ B + W → pt (!(!s)) x ∈ walk n2 := by
    intro x hx1 hxhi
    have hmem_s1 : pt s x ∈ walk (n + 1) := hside_s1 x hx1 (by omega)
    simpa using (hmem2 (pt s x)).2 (Or.inl hmem_s1)
  obtain ⟨_, hst', hlast', hzero', hmem'⟩ :=
    simOneRun_sound 25 n2 (cleanBits1 2 ||| (1 <<< (2 + gap))) (2 - st2) steps W st' hstate4b hopp4b hsim4b
  refine ⟨n2 + steps, B + W, st', by omega, by omega, fun _ => by omega, hst', ?_, hzero', ?_, ?_⟩
  · simpa using hlast'
  · intro z hz2' hz4' _; omega
  · intro w
    rw [hmem', hmem2, hstep1, List.mem_append, List.mem_singleton]
    constructor
    · rintro (((hw | rfl) | ⟨x, hx1, hx2, rfl⟩) | ⟨x, hx1, hx2, rfl⟩)
      · exact Or.inl hw
      · exact Or.inr ⟨y', by omega, by omega, rfl⟩
      · exact Or.inr ⟨x, hx1, by omega, rfl⟩
      · exact Or.inr ⟨x, by omega, hx2, rfl⟩
    · rintro (hw | ⟨x, hx1, hx2, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl hw))
      · by_cases hxB : x ≤ B
        · by_cases hxR2 : x ≤ R2
          · exact Or.inl (Or.inr ⟨x, hx1, hxR2, rfl⟩)
          · omega
        · exact Or.inr ⟨x, by omega, hx2, rfl⟩

lemma descend_and_climb (k : ℕ) (hk : 29 ≤ k) (s : Bool) (L_pas mask : ℕ)
    (hL1 : M k - 1 ≤ L_pas) (hL2 : L_pas ≤ M k + 5) (hmask : mask ≤ 4) :
    ∀ fuel n y : ℕ,
      y - L_pas ≤ fuel →
      L_pas + 20 ≤ y → y ≤ M (k + 1) + 2 →
      (0 : ℤ) ∈ walk n →
      walkLast n = pt (!s) y →
      (∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 2 → pt s x ∈ walk n) →
      (∀ z : ℕ, 1 ≤ z → z ≤ y → (pt (!s) z ∈ walk n ↔
        z ≤ L_pas ∨ (L_pas + 2 ≤ z ∧ z ≤ L_pas + 4 ∧ mask.testBit (z - L_pas - 2) = true) ∨ z = y)) →
      ∃ n' R st,
        L_pas + 1 ≤ R ∧ R + 3 ≤ y ∧ (L_pas + 22 ≤ y → R + 6 ≤ y) ∧ st ≤ 2 ∧
        walkLast n' = pt (!s) (R - st) ∧
        (0 : ℤ) ∈ walk n' ∧
        (∀ z : ℕ, L_pas + 2 ≤ z → z ≤ L_pas + 4 → mask.testBit (z - L_pas - 2) = true → z ≤ R) ∧
        (∀ w : ℤ, w ∈ walk n' ↔ w ∈ walk n ∨ ∃ x : ℕ, L_pas < x ∧ x ≤ R ∧ w = pt (!s) x)
  | 0, n, y, hfuel, hyL, _, _, _, _, _ => by omega
  | fuel + 1, n, y, hfuel, hyL, hyM, hzero, hlast, hside_s, hside_opp => by
    have hMk : 420 ≤ M k := by
      unfold M
      have : 29 * 29 ≤ k * k := Nat.mul_le_mul hk hk
      omega
    have hMdiff : M k + 29 ≤ M (k + 1) := by
      have := M_diff_ge (by omega : 1 ≤ k)
      omega
    have hL_pos : 419 ≤ L_pas := by omega
    set c0 := Nat.sqrt (y - L_pas - 1)
    have hc0_ge4 : 4 ≤ c0 := by
      by_contra hc0_lt
      have h1 : c0.succ ≤ 4 := by omega
      have h2 : c0.succ * c0.succ ≤ 16 := Nat.mul_le_mul h1 h1
      have h3 : y - L_pas - 1 < c0.succ * c0.succ := Nat.lt_succ_sqrt (y - L_pas - 1)
      omega
    have hc0_sq_le : c0 * c0 ≤ y - L_pas - 1 := Nat.sqrt_le (y - L_pas - 1)
    have hc0_sq_gt : y - L_pas - 1 < (c0 + 1) * (c0 + 1) := Nat.lt_succ_sqrt (y - L_pas - 1)
    let c := if pt (!s) (y - c0 * c0) ∈ walk n then c0 - 1 else c0
    set y' := y - c * c
    have hc_ge3 : 3 ≤ c := by dsimp [c]; split_ifs <;> omega
    have hy'_ge : L_pas + 1 ≤ y' := by
      dsimp [y', c]
      split_ifs with hmem0
      · have : (c0 - 1) * (c0 - 1) ≤ c0 * c0 := Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
    have hy'_lt : y' < y := by
      have : 9 ≤ c * c := Nat.mul_le_mul hc_ge3 hc_ge3
      omega
    have hc_sq_lt : c * c < y - L_pas := by
      dsimp [c]
      split_ifs
      · have : (c0 - 1) * (c0 - 1) ≤ c0 * c0 := Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
    have hy'_not : pt (!s) y' ∉ walk n := by
      dsimp [y', c]
      split_ifs with hmem0
      · have hmem_cond := (hside_opp (y - c0 * c0) (by omega) (by omega)).1 hmem0
        have hle4 : y - c0 * c0 ≤ L_pas + 4 := by
          have : 16 ≤ c0 * c0 := Nat.mul_le_mul hc0_ge4 hc0_ge4
          rcases hmem_cond with h1 | ⟨_, h2, _⟩ | h3 <;> omega
        have hdiff_c : (c0 - 1) * (c0 - 1) + 7 ≤ c0 * c0 := by
          have : (c0 - 1) * (c0 - 1) + (2 * c0 - 1) = c0 * c0 := by
            have h1 : 1 ≤ c0 := by omega
            have h2 : 1 ≤ 2 * c0 := by omega
            zify [h1, h2]; ring
          omega
        have hy_next_ge : L_pas + 5 ≤ y - (c0 - 1) * (c0 - 1) := by omega
        intro hmem1
        have hmem1_cond := (hside_opp (y - (c0 - 1) * (c0 - 1)) (by omega) (by omega)).1 hmem1
        have : 9 ≤ (c0 - 1) * (c0 - 1) := by
          have : 3 ≤ c0 - 1 := by omega
          exact Nat.mul_le_mul this this
        rcases hmem1_cond with h1 | ⟨_, h2, _⟩ | h3 <;> omega
      · exact hmem0
    have hy'_not_blk : ¬(2 ≤ y' - L_pas ∧ y' - L_pas ≤ 4 ∧ mask.testBit (y' - L_pas - 2) = true) := by
      intro ⟨h2, h4, hb⟩
      apply hy'_not
      exact (hside_opp y' (by omega) (by omega)).2 (Or.inr (Or.inl ⟨by omega, by omega, hb⟩))
    have hc_max : ∀ c' : ℕ, c < c' → y - L_pas ≤ c' * c' ∨
        (2 ≤ y - L_pas - c' * c' ∧ y - L_pas - c' * c' ≤ 4 ∧
          mask.testBit (y - L_pas - c' * c' - 2) = true) := by
      intro c' hc'
      dsimp [c] at hc'
      split_ifs at hc' with hmem0
      · by_cases heqc0 : c' = c0
        · subst heqc0
          right
          have hmem_cond := (hside_opp (y - c0 * c0) (by omega) (by omega)).1 hmem0
          have : 16 ≤ c0 * c0 := Nat.mul_le_mul hc0_ge4 hc0_ge4
          rcases hmem_cond with h1 | ⟨h2, h4, hb⟩ | h3
          · omega
          · exact ⟨by omega, by omega, by simpa [show y - c0 * c0 - L_pas - 2 = y - L_pas - c0 * c0 - 2 by omega] using hb⟩
          · omega
        · left
          have hge : c0 + 1 ≤ c' := by omega
          have : (c0 + 1) * (c0 + 1) ≤ c' * c' := Nat.mul_le_mul hge hge
          omega
      · left
        have hge : c0 + 1 ≤ c' := by omega
        have : (c0 + 1) * (c0 + 1) ≤ c' * c' := Nat.mul_le_mul hge hge
        omega
    have hstep1 : walk (n + 1) = walk n ++ [pt (!s) y'] ∧ walkLast (n + 1) = pt (!s) y' := by
      apply walk_step_eq_of_lt hy'_not
      · refine ⟨c, by omega, ?_⟩
        rw [hlast, pt_sub_same_abs, abs_of_nonneg (by omega)]
        have : ((y : ℤ) - (y' : ℤ)) = (c : ℤ) ^ 2 := by
          have : y - y' = c * c := by omega
          zify [show y' ≤ y by omega] at this ⊢
          rw [this]; ring
        exact this
      · intro w hwlt ⟨c', hc'0, hcsq⟩
        rw [hlast] at hcsq
        rcases int_cases_pt w with rfl | ⟨s', x, hx1, rfl⟩
        · exact hzero
        · by_cases hs' : s' = !s
          · subst s'
            have hxy' : x < y' := encode_pt_same_lt hx1 (by omega) hwlt
            by_cases hxL : x ≤ L_pas
            · exact (hside_opp x hx1 (by omega)).2 (Or.inl hxL)
            · rw [pt_sub_same_abs, abs_of_nonneg (by omega)] at hcsq
              have hnat : y - x = c' * c' := by
                have : (y : ℤ) - (x : ℤ) = ((c' * c' : ℕ) : ℤ) := by
                  rw [hcsq]; push_cast; ring
                omega
              have hc_lt_c' : c < c' := by
                by_contra hle
                have hc'le : c' ≤ c := by omega
                have : c' * c' ≤ c * c := Nat.mul_le_mul hc'le hc'le
                omega
              rcases hc_max c' hc_lt_c' with hge | ⟨h2, h4, hb⟩
              · omega
              · apply (hside_opp x hx1 (by omega)).2
                right; left
                have hx_eq : x - L_pas = y - L_pas - c' * c' := by omega
                exact ⟨by omega, by omega, by simpa [show x - L_pas - 2 = y - L_pas - c' * c' - 2 by omega] using hb⟩
          · have hs'' : s' = s := by cases s <;> cases s' <;> simp_all
            subst s'
            have hx_le : x ≤ y' := by
              by_contra hgt
              have := encode_pt_lt_pt (s₁ := !s) (s₂ := s) (by omega : 0 < y')
                (by omega : 0 < x) (by omega : y' < x)
              omega
            have h9 : 9 ≤ c * c := Nat.mul_le_mul hc_ge3 hc_ge3
            exact hside_s x hx1 (by omega)
    have hzero1 : (0 : ℤ) ∈ walk (n + 1) := by
      rw [hstep1.1]; exact List.mem_append.2 (Or.inl hzero)
    have hside_s1 : ∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 2 → pt s x ∈ walk (n + 1) := by
      intro x hx1 hxM
      rw [hstep1.1]; exact List.mem_append.2 (Or.inl (hside_s x hx1 hxM))
    by_cases hbase : y' ≤ L_pas + 19
    · exact phase4a_fill hL_pos hmask hyL hyM (by omega) hy'_ge hbase rfl (by omega)
        hc_sq_lt hy'_not_blk hc_max hzero1 hstep1.2 hstep1.1 hside_s1 hside_opp
    · have hy'_20 : L_pas + 20 ≤ y' := by omega
      have hc_ge8 : 8 ≤ c := by
        by_contra hc_lt
        have hc7 : c ≤ 7 := by omega
        have hnext_gt : L_pas + 5 ≤ y - (c + 1) * (c + 1) := by
          have : (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
          omega
        rcases hc_max (c + 1) (by omega) with hge | ⟨h2, h4, hb⟩
        · omega
        · omega
      have hc_sq64 : 64 ≤ c * c := Nat.mul_le_mul hc_ge8 hc_ge8
      have hside_opp1_full : ∀ z : ℕ, 1 ≤ z → z ≤ y - 1 → (pt (!s) z ∈ walk (n + 1) ↔
          z ≤ L_pas ∨ (L_pas + 2 ≤ z ∧ z ≤ L_pas + 4 ∧ mask.testBit (z - L_pas - 2) = true) ∨ z = y') := by
        intro z hz1 hzy
        rw [hstep1.1, List.mem_append, List.mem_singleton, hside_opp z hz1 (by omega)]
        constructor
        · rintro ((h1 | h2 | h3) | heq)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · omega
          · exact Or.inr (Or.inr (pt_inj heq))
        · rintro (h1 | h2 | rfl)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (Or.inl h2))
          · exact Or.inr rfl
      obtain ⟨n1, R1, st1, hR1_lo, hR1_hi, _, hst1, hlast1, hz1, hmask1, hmem1⟩ :=
        descend_and_climb k hk s L_pas mask hL1 hL2 hmask fuel (n + 1) y' (by omega) hy'_20 (by omega)
          hzero1 hstep1.2 hside_s1 (fun z hz1 hzy' => hside_opp1_full z hz1 (by omega))
      exact phase4b_swallow hL_pos hy'_20 (by omega) hyM hR1_lo hR1_hi hst1 hlast1 hz1
        hstep1.1 hside_s1 hside_opp1_full hmask1 hmem1

/-! ### Engine B: Two-Side Crossing Window Simulator -/

def W2 : ℕ := 28

def cleanBits0 (R : ℕ) : ℕ := (1 <<< (R + 1)) - 1

lemma testBit_cleanBits0 (R j : ℕ) :
    (cleanBits0 R).testBit j = true ↔ j ≤ R := by
  unfold cleanBits0
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq]
  omega

def relCode (s : Bool) (v : ℕ) : ℕ :=
  if s then 2 * v + 1 else 2 * v + 2

lemma relCode_lt_iff {base v₁ v₂ : ℕ} {s₁ s₂ : Bool} (hb : 1 ≤ base) :
    encode (pt s₁ (base + v₁)) < encode (pt s₂ (base + v₂)) ↔
      relCode s₁ v₁ < relCode s₂ v₂ := by
  cases s₁ <;> cases s₂
  · simp only [encode_pt_false, relCode, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [encode_pt_false, encode_pt_true (by omega)]
    simp only [relCode, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [encode_pt_true (by omega), encode_pt_false]
    simp only [relCode, ↓reduceIte, Bool.false_eq_true]; omega
  · rw [encode_pt_true (by omega), encode_pt_true (by omega)]
    simp only [relCode, ↓reduceIte]; omega

lemma findNextOne_exists (mask cur : ℕ) :
    ∀ fuel lo j : ℕ,
      lo ≤ j → j < lo + fuel →
      mask.testBit j = false →
      isSmallSq30 (natDiff cur j) = true →
      ∃ v, findNextOne mask cur lo fuel = some v ∧ v ≤ j
  | 0, lo, j, h1, h2, _, _ => by omega
  | fuel + 1, lo, j, h1, h2, hb, hsq => by
    unfold findNextOne
    by_cases hcond : !(mask.testBit lo) && isSmallSq30 (natDiff cur lo)
    · rw [if_pos hcond]
      exact ⟨lo, rfl, h1⟩
    · rw [if_neg hcond]
      have hne : lo ≠ j := by
        intro heq; subst heq
        simp [hb, hsq] at hcond
      exact findNextOne_exists mask cur fuel (lo + 1) j (by omega) (by omega) hb hsq

def simTwoStep (p : ℕ) (s_cur : Bool) (cur maskT maskF : ℕ) :
    Option (Bool × ℕ × ℕ × ℕ) :=
  let maskSame := if s_cur then maskT else maskF
  let maskOpp := if s_cur then maskF else maskT
  let candSame := findNextOne maskSame cur 1 W2
  let candOpp :=
    if cur ≤ 24 + p then
      let ov := 24 + p - cur
      if ov ≤ W2 && !(maskOpp.testBit ov) then some ov else none
    else none
  let chosen : Option (Bool × ℕ) :=
    match candSame, candOpp with
    | none, none => none
    | some sv, none => some (s_cur, sv)
    | none, some ov => some (!s_cur, ov)
    | some sv, some ov =>
      if relCode s_cur sv < relCode (!s_cur) ov then some (s_cur, sv)
      else some (!s_cur, ov)
  match chosen with
  | none => none
  | some (ns, nv) =>
    if ns then some (true, nv, maskT ||| (1 <<< nv), maskF)
    else some (false, nv, maskT, maskF ||| (1 <<< nv))

lemma simTwoStep_spec {p : ℕ} {s_cur : Bool} {cur maskT maskF : ℕ}
    {ns : Bool} {nv mT' mF' : ℕ}
    (hstep : simTwoStep p s_cur cur maskT maskF = some (ns, nv, mT', mF')) :
    let maskSame := if s_cur then maskT else maskF
    let maskOpp := if s_cur then maskF else maskT
    nv ≤ W2 ∧
    (ns = s_cur → 1 ≤ nv ∧ maskSame.testBit nv = false ∧
      isSmallSq30 (natDiff cur nv) = true ∧
      (∀ sv, findNextOne maskSame cur 1 W2 = some sv → relCode ns nv ≤ relCode s_cur sv)) ∧
    (ns = !s_cur → cur ≤ 24 + p ∧ nv = 24 + p - cur ∧ maskOpp.testBit nv = false ∧
      (∀ sv, findNextOne maskSame cur 1 W2 = some sv → relCode ns nv ≤ relCode s_cur sv)) ∧
    (∀ sv, findNextOne maskSame cur 1 W2 = some sv → relCode ns nv ≤ relCode s_cur sv) ∧
    (cur ≤ 24 + p → 24 + p - cur ≤ W2 → maskOpp.testBit (24 + p - cur) = false →
      relCode ns nv ≤ relCode (!s_cur) (24 + p - cur)) ∧
    (mT' = if ns then maskT ||| (1 <<< nv) else maskT) ∧
    (mF' = if ns then maskF else maskF ||| (1 <<< nv)) := by
  unfold simTwoStep at hstep
  dsimp only at hstep
  set maskSame := if s_cur then maskT else maskF
  set maskOpp := if s_cur then maskF else maskT
  set candSame := findNextOne maskSame cur 1 W2
  set candOpp := if cur ≤ 24 + p then
    let ov := 24 + p - cur
    if ov ≤ W2 && !(maskOpp.testBit ov) then some ov else none else none
  have hcandS : ∀ sv, candSame = some sv → 1 ≤ sv ∧ sv ≤ W2 ∧
      maskSame.testBit sv = false ∧ isSmallSq30 (natDiff cur sv) = true := by
    intro sv hsv
    obtain ⟨h1, h2, h3, h4, _⟩ := findNextOne_spec maskSame cur W2 1 sv hsv
    exact ⟨h1, by omega, h3, h4⟩
  have hcandO : ∀ ov, candOpp = some ov → cur ≤ 24 + p ∧ ov = 24 + p - cur ∧
      ov ≤ W2 ∧ maskOpp.testBit ov = false := by
    intro ov hov
    dsimp only [candOpp] at hov
    split_ifs at hov with h1 h2
    cases hov
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    exact ⟨h1, rfl, h2.1, h2.2⟩
  have hcandO_ex : cur ≤ 24 + p → 24 + p - cur ≤ W2 →
      maskOpp.testBit (24 + p - cur) = false → candOpp = some (24 + p - cur) := by
    intro h1 h2 h3
    dsimp only [candOpp]
    rw [if_pos h1]
    have h4 : (24 + p - cur ≤ W2 && !(maskOpp.testBit (24 + p - cur))) = true := by
      simp [h2, h3]
    rw [if_pos h4]
  cases hcs : candSame with
  | none =>
    cases hco : candOpp with
    | none => simp [hcs, hco] at hstep
    | some ov =>
      simp only [hcs, hco] at hstep
      obtain ⟨hcurp, hov_eq, hovW, hbitO⟩ := hcandO ov hco
      have hne : (!s_cur) ≠ s_cur := by cases s_cur <;> decide
      have hfin : ns = !s_cur ∧ nv = ov ∧
          mT' = (if ns then maskT ||| (1 <<< nv) else maskT) ∧
          mF' = (if ns then maskF else maskF ||| (1 <<< nv)) := by
        cases hns : !s_cur <;> simp only [hns] at hstep <;> cases hstep <;> simp
      rcases hfin with ⟨rfl, rfl, hmT, hmF⟩
      dsimp only
      refine ⟨hovW, fun h => absurd h hne, ?_, ?_, ?_, hmT, hmF⟩
      · intro _
        refine ⟨hcurp, hov_eq, hbitO, fun sv hsv => ?_⟩
        dsimp only [candSame] at hcs; rw [hsv] at hcs; cases hcs
      · intro sv hsv
        dsimp only [candSame] at hcs; rw [hsv] at hcs; cases hcs
      · intro h1 h2 h3
        rw [hcandO_ex h1 h2 h3] at hco; cases hco; exact le_rfl
  | some sv =>
    cases hco : candOpp with
    | none =>
      simp only [hcs, hco] at hstep
      obtain ⟨hsv1, hsvW, hbitS, hsqS⟩ := hcandS sv hcs
      have hne : s_cur ≠ !s_cur := by cases s_cur <;> decide
      have hfin : ns = s_cur ∧ nv = sv ∧
          mT' = (if ns then maskT ||| (1 <<< nv) else maskT) ∧
          mF' = (if ns then maskF else maskF ||| (1 <<< nv)) := by
        cases hns : s_cur <;> simp only [hns] at hstep <;> cases hstep <;> simp
      rcases hfin with ⟨rfl, rfl, hmT, hmF⟩
      refine ⟨hsvW, fun _ => ⟨hsv1, hbitS, hsqS, fun sv' hsv' => by dsimp only [candSame] at hcs; rw [hsv'] at hcs; cases hcs; exact le_rfl⟩,
        fun h => absurd h hne, fun sv' hsv' => by dsimp only [candSame] at hcs; rw [hsv'] at hcs; cases hcs; exact le_rfl,
        (fun h1 h2 h3 => by rw [hcandO_ex h1 h2 h3] at hco; cases hco), hmT, hmF⟩
    | some ov =>
      simp only [hcs, hco] at hstep
      obtain ⟨hsv1, hsvW, hbitS, hsqS⟩ := hcandS sv hcs
      obtain ⟨hcurp, hov_eq, hovW, hbitO⟩ := hcandO ov hco
      by_cases hlt : relCode s_cur sv < relCode (!s_cur) ov
      · rw [if_pos hlt] at hstep
        have hne : s_cur ≠ !s_cur := by cases s_cur <;> decide
        have hfin : ns = s_cur ∧ nv = sv ∧
            mT' = (if ns then maskT ||| (1 <<< nv) else maskT) ∧
            mF' = (if ns then maskF else maskF ||| (1 <<< nv)) := by
          cases hns : s_cur <;> simp only [hns] at hstep <;> cases hstep <;> simp
        rcases hfin with ⟨rfl, rfl, hmT, hmF⟩
        refine ⟨hsvW, fun _ => ⟨hsv1, hbitS, hsqS, fun sv' hsv' => by dsimp only [candSame] at hcs; rw [hsv'] at hcs; cases hcs; exact le_rfl⟩,
          fun h => absurd h hne, fun sv' hsv' => by dsimp only [candSame] at hcs; rw [hsv'] at hcs; cases hcs; exact le_rfl,
          (fun h1 h2 h3 => by rw [hcandO_ex h1 h2 h3] at hco; cases hco; omega), hmT, hmF⟩
      · rw [if_neg hlt] at hstep
        have hne : (!s_cur) ≠ s_cur := by cases s_cur <;> decide
        have hfin : ns = !s_cur ∧ nv = ov ∧
            mT' = (if ns then maskT ||| (1 <<< nv) else maskT) ∧
            mF' = (if ns then maskF else maskF ||| (1 <<< nv)) := by
          cases hns : !s_cur <;> simp only [hns] at hstep <;> cases hstep <;> simp
        rcases hfin with ⟨rfl, rfl, hmT, hmF⟩
        refine ⟨hovW, fun h => absurd h hne,
          fun _ => ⟨hcurp, hov_eq, hbitO, fun sv' hsv' => by dsimp only [candSame] at hcs; rw [hsv'] at hcs; cases hcs; omega⟩,
          fun sv' hsv' => by dsimp only [candSame] at hcs; rw [hsv'] at hcs; cases hcs; omega,
          (fun h1 h2 h3 => by rw [hcandO_ex h1 h2 h3] at hco; cases hco; exact le_rfl), hmT, hmF⟩

lemma simTwoStep_sound {k n : ℕ} {s_cur : Bool} {cur maskT maskF : ℕ}
    {ns : Bool} {nv mT' mF' : ℕ}
    (hk : 29 ≤ k)
    (hcur : cur ≤ W2)
    (hzero : (0 : ℤ) ∈ walk n)
    (hlast : walkLast n = pt s_cur (M (k + 1) - 12 + cur))
    (hbelow : ∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 12 → pt s_cur x ∈ walk n)
    (hwinT : ∀ j : ℕ, j ≤ W2 → (pt true (M (k + 1) - 12 + j) ∈ walk n ↔ maskT.testBit j = true))
    (hwinF : ∀ j : ℕ, j ≤ W2 → (pt false (M (k + 1) - 12 + j) ∈ walk n ↔ maskF.testBit j = true))
    (hMk_opp : ∀ y : ℕ, 1 ≤ y → pt (!s_cur) y ∉ walk n → M k ≤ y)
    (hbelow_opp : cur ≤ 24 + (k + 1) % 2 ∨
      ∀ y : ℕ, 1 ≤ y → y ≤ M (k + 1) - 12 → pt (!s_cur) y ∈ walk n)
    (hstep : simTwoStep ((k + 1) % 2) s_cur cur maskT maskF = some (ns, nv, mT', mF')) :
    let base := M (k + 1) - 12
    walk (n + 1) = walk n ++ [pt ns (base + nv)] ∧
    walkLast (n + 1) = pt ns (base + nv) ∧
    nv ≤ W2 ∧
    (∀ j : ℕ, j ≤ W2 → (pt true (base + j) ∈ walk (n + 1) ↔ mT'.testBit j = true)) ∧
    (∀ j : ℕ, j ≤ W2 → (pt false (base + j) ∈ walk (n + 1) ↔ mF'.testBit j = true)) := by
  set M' := M (k + 1)
  set base := M' - 12
  set p := (k + 1) % 2
  have hMk : 420 ≤ M k := by
    unfold M
    have : 29 * 29 ≤ k * k := Nat.mul_le_mul hk hk
    omega
  have hMdiff : M k + 29 ≤ M' := by
    have := M_diff_ge (by omega : 1 ≤ k)
    omega
  have hbase : 437 ≤ base := by omega
  have hM_sq : k * k = 2 * M k + k % 2 := M_sq k
  have hM'_sq : 2 * M' + p = (k + 1) * (k + 1) := M_step k
  obtain ⟨hnvW, hsame_br, hopp_br, hminS, hminO, hmT', hmF'⟩ := simTwoStep_spec hstep
  have hwinSame : ∀ j : ℕ, j ≤ W2 →
      (pt s_cur (base + j) ∈ walk n ↔ (if s_cur then maskT else maskF).testBit j = true) := by
    cases s_cur
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwinF
    · simp only [↓reduceIte]; exact hwinT
  have hwinOpp : ∀ j : ℕ, j ≤ W2 →
      (pt (!s_cur) (base + j) ∈ walk n ↔ (if s_cur then maskF else maskT).testBit j = true) := by
    cases s_cur
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact hwinT
    · simp only [Bool.not_true, ↓reduceIte]; exact hwinF
  have hwinTarget : ∀ j : ℕ, j ≤ W2 →
      (pt ns (base + j) ∈ walk n ↔ (if ns then maskT else maskF).testBit j = true) := by
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwinF
    · simp only [↓reduceIte]; exact hwinT
  have hz_not : pt ns (base + nv) ∉ walk n := by
    by_cases hns : ns = s_cur
    · subst ns
      obtain ⟨_, hbit, _, _⟩ := hsame_br rfl
      rw [hwinSame nv hnvW]; simp [hbit]
    · have hns' : ns = !s_cur := by cases s_cur <;> cases ns <;> simp_all
      subst ns
      obtain ⟨_, _, hbit, _⟩ := hopp_br rfl
      rw [hwinOpp nv hnvW]; simp [hbit]
  have hz_sq : ∃ c : ℕ, 0 < c ∧ |walkLast n - pt ns (base + nv)| = (c : ℤ) ^ 2 := by
    rw [hlast]
    by_cases hns : ns = s_cur
    · subst ns
      obtain ⟨hnv1, _, hsq, _⟩ := hsame_br rfl
      have hle35 : natDiff cur nv ≤ 35 := le_trans (natDiff_le_of_le hcur hnvW) (by decide)
      obtain ⟨c, hc0, hnat⟩ := (isSmallSq30_iff hle35).1 hsq
      refine ⟨c, hc0, ?_⟩
      rw [pt_sub_same_abs, show ((base + cur : ℕ) : ℤ) - ((base + nv : ℕ) : ℤ) =
        (cur : ℤ) - (nv : ℤ) by omega, ← natDiff_eq_int_abs, hnat]
      push_cast; ring
    · have hns' : ns = !s_cur := by cases s_cur <;> cases ns <;> simp_all
      subst ns
      obtain ⟨hcurp, hnv_eq, _, _⟩ := hopp_br rfl
      refine ⟨k + 1, by omega, ?_⟩
      rw [pt_sub_opp_abs]
      have hsum : (base + cur) + (base + nv) = (k + 1) * (k + 1) := by omega
      have hsumz : ((base + cur : ℕ) : ℤ) + ((base + nv : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) ^ 2 := by
        exact_mod_cast (show (base + cur) + (base + nv) = (k + 1) ^ 2 by rw [sq]; exact hsum)
      exact hsumz
  have hmin : ∀ w : ℤ, encode w < encode (pt ns (base + nv)) →
      (∃ c : ℕ, 0 < c ∧ |walkLast n - w| = (c : ℤ) ^ 2) → w ∈ walk n := by
    intro w hwlt ⟨c, hc0, hcsq⟩
    rw [hlast] at hcsq
    rcases int_cases_pt w with rfl | ⟨s', x, hx1, rfl⟩
    · exact hzero
    · by_cases hs' : s' = s_cur
      · subst s'
        have hx_le : x ≤ base + W2 := by
          by_contra hgt
          have hlt := encode_pt_lt_pt (s₁ := ns) (s₂ := s_cur) (by omega : 0 < base + nv)
            (by omega : 0 < x) (by omega : base + nv < x)
          omega
        by_cases hxB : x ≤ base
        · exact hbelow x hx1 hxB
        · set j := x - base
          have hj1 : 1 ≤ j := by omega
          have hjW : j ≤ W2 := by omega
          have hnat : natDiff cur j = c * c := by
            have h1 : (natDiff cur j : ℤ) = (c : ℤ) ^ 2 := by
              rw [natDiff_eq_int_abs, pt_sub_same_abs] at *
              rw [show (cur : ℤ) - (j : ℤ) = ((base + cur : ℕ) : ℤ) - (x : ℤ) by omega]
              exact hcsq
            have : (natDiff cur j : ℤ) = ((c * c : ℕ) : ℤ) := by rw [h1]; push_cast; ring
            exact_mod_cast this
          have hsqj : isSmallSq30 (natDiff cur j) = true :=
            (isSmallSq30_iff (le_trans (natDiff_le_of_le hcur hjW) (by decide))).2 ⟨c, hc0, hnat⟩
          by_contra hnot_mem
          have hx_eq : base + j = x := by omega
          have hbit_false : (if s_cur then maskT else maskF).testBit j = false := by
            apply Bool.eq_false_iff.2; intro htr
            apply hnot_mem; rw [← hx_eq, hwinSame j hjW]; exact htr
          obtain ⟨sv, hsv, hsv_le⟩ :=
            findNextOne_exists (if s_cur then maskT else maskF) cur W2 1 j hj1 (by omega) hbit_false hsqj
          have hrc1 : relCode ns nv ≤ relCode s_cur sv := hminS sv hsv
          have hrc2 : relCode s_cur sv ≤ relCode s_cur j := by
            cases s_cur <;> simp [relCode] <;> omega
          have hrc3 : relCode s_cur j < relCode ns nv := by
            rw [← relCode_lt_iff (by omega : 1 ≤ base), hx_eq]
            exact hwlt
          omega
      · have hs'' : s' = !s_cur := by cases s_cur <;> cases s' <;> simp_all
        subst s'
        have hx_le : x ≤ base + nv := by
          by_contra hgt
          have hlt := encode_pt_lt_pt (s₁ := ns) (s₂ := !s_cur) (by omega : 0 < base + nv)
            (by omega : 0 < x) (by omega : base + nv < x)
          omega
        by_contra hnot_mem
        have hx_Mk : M k ≤ x := hMk_opp x hx1 hnot_mem
        rw [pt_sub_opp_abs] at hcsq
        have hsum : (base + cur) + x = c * c := by
          have : ((base + cur : ℕ) : ℤ) + (x : ℤ) = ((c * c : ℕ) : ℤ) := by
            rw [hcsq]; push_cast; ring
          exact_mod_cast this
        have hc_lo : k * k < c * c := by omega
        have hc_ge : k + 1 ≤ c := by
          by_contra hlt
          have h1 : c ≤ k := by omega
          have h2 : c * c ≤ k * k := Nat.mul_le_mul h1 h1
          omega
        have hc_hi : c * c < (k + 2) * (k + 2) := by
          have h1 : (k + 2) * (k + 2) = (k + 1) * (k + 1) + 2 * k + 3 := by ring
          have h2 : W2 = 28 := rfl
          omega
        have hc_le : c ≤ k + 1 := by
          by_contra hgt
          have h1 : k + 2 ≤ c := by omega
          have h2 : (k + 2) * (k + 2) ≤ c * c := Nat.mul_le_mul h1 h1
          omega
        have hc_eq : c = k + 1 := by omega
        rw [hc_eq, ← hM'_sq] at hsum
        by_cases hcurp : cur ≤ 24 + p
        · set ov := 24 + p - cur
          have hovW : ov ≤ W2 := by
            have : W2 = 28 := rfl
            have : p ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt (k + 1) (by norm_num : 0 < 2))
            omega
          have hx_eq : x = base + ov := by omega
          have hbit_false : (if s_cur then maskF else maskT).testBit ov = false := by
            apply Bool.eq_false_iff.2; intro htr
            apply hnot_mem; rw [hx_eq, hwinOpp ov hovW]; exact htr
          have hrc1 : relCode ns nv ≤ relCode (!s_cur) ov := hminO hcurp hovW hbit_false
          have hrc2 : relCode (!s_cur) ov < relCode ns nv := by
            rw [← relCode_lt_iff (by omega : 1 ≤ base), ← hx_eq]
            exact hwlt
          omega
        · have hall_opp := hbelow_opp.resolve_left hcurp
          have hx_le_base : x ≤ base := by omega
          exact hnot_mem (hall_opp x hx1 hx_le_base)
  obtain ⟨hwalk, hlast1⟩ := walk_step_eq_of_lt hz_not hz_sq hmin
  refine ⟨hwalk, hlast1, hnvW, ?_, ?_⟩
  · intro j hjW
    rw [hwalk, List.mem_append, List.mem_singleton, hwinT j hjW, hmT']
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : pt true (base + j) ≠ pt false (base + nv) :=
        pt_ne_opp (s := true) (by omega) (by omega)
      simp [hne]
    · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases hj : j = nv
      · subst hj; simp [Bool.or_true]
      · have hne : pt true (base + j) ≠ pt true (base + nv) := fun h => hj (by have := pt_inj h; omega)
        simp only [hne, or_false]
        by_cases hnvj : nv ≤ j
        · simp [hnvj, testBit_one_ne_zero (by omega : j - nv ≠ 0)]
        · simp [hnvj]
  · intro j hjW
    rw [hwalk, List.mem_append, List.mem_singleton, hwinF j hjW, hmF']
    cases ns
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
      by_cases hj : j = nv
      · subst hj; simp [Bool.or_true]
      · have hne : pt false (base + j) ≠ pt false (base + nv) := fun h => hj (by have := pt_inj h; omega)
        simp only [hne, or_false]
        by_cases hnvj : nv ≤ j
        · simp [hnvj, testBit_one_ne_zero (by omega : j - nv ≠ 0)]
        · simp [hnvj]
    · simp only [↓reduceIte]
      have hne : pt false (base + j) ≠ pt true (base + nv) :=
        pt_ne_opp (s := false) (by omega) (by omega)
      simp [hne]

def simTwoP2 (p : ℕ) (s_orig : Bool) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, cur, maskT, maskF =>
    match simTwoStep p s_orig cur maskT maskF with
    | none => none
    | some (ns, nv, mT', mF') =>
      if ns != s_orig then
        some (1, nv, if s_orig then mT' else mF')
      else if nv ≤ 24 + p then
        match simTwoP2 p s_orig fuel nv mT' mF' with
        | none => none
        | some (steps, y0_off, m_end) => some (steps + 1, y0_off, m_end)
      else none

lemma simTwoP2_sound {k : ℕ} (hk : 29 ≤ k) (s_orig : Bool) :
    ∀ fuel n cur maskT maskF steps y0_off m_end,
      cur ≤ 24 + (k + 1) % 2 → cur ≤ W2 →
      (0 : ℤ) ∈ walk n →
      walkLast n = pt s_orig (M (k + 1) - 12 + cur) →
      (∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 12 → pt s_orig x ∈ walk n) →
      (∀ j : ℕ, j ≤ W2 → (pt true (M (k + 1) - 12 + j) ∈ walk n ↔ maskT.testBit j = true)) →
      (∀ j : ℕ, j ≤ W2 → (pt false (M (k + 1) - 12 + j) ∈ walk n ↔ maskF.testBit j = true)) →
      (∀ y : ℕ, 1 ≤ y → pt (!s_orig) y ∉ walk n → M k ≤ y) →
      simTwoP2 ((k + 1) % 2) s_orig fuel cur maskT maskF = some (steps, y0_off, m_end) →
      y0_off ≤ W2 ∧
      walkLast (n + steps) = pt (!s_orig) (M (k + 1) - 12 + y0_off) ∧
      (0 : ℤ) ∈ walk (n + steps) ∧
      (∀ j : ℕ, j ≤ W2 → (pt s_orig (M (k + 1) - 12 + j) ∈ walk (n + steps) ↔ m_end.testBit j = true)) ∧
      (∀ w : ℤ, w ∈ walk (n + steps) ↔ w ∈ walk n ∨
        w = pt (!s_orig) (M (k + 1) - 12 + y0_off) ∨
        ∃ j : ℕ, j ≤ W2 ∧ (m_end.testBit j = true) ∧ w = pt s_orig (M (k + 1) - 12 + j))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [simTwoP2] at h
  | fuel + 1, n, cur, maskT, maskF, steps, y0_off, m_end,
      hcurp, hcurW, hzero, hlast, hbelow, hwinT, hwinF, hMk_opp, h => by
    unfold simTwoP2 at h
    cases hs : simTwoStep ((k + 1) % 2) s_orig cur maskT maskF with
    | none => rw [hs] at h; simp at h
    | some res =>
      rcases res with ⟨ns, nv, mT', mF'⟩
      rw [hs] at h
      dsimp only at h
      obtain ⟨hwalk1, hlast1, hnvW, hwinT1, hwinF1⟩ :=
        simTwoStep_sound hk hcurW hzero hlast hbelow hwinT hwinF hMk_opp (Or.inl hcurp) hs
      have hzero1 : (0 : ℤ) ∈ walk (n + 1) := by
        rw [hwalk1]; exact List.mem_append.2 (Or.inl hzero)
      by_cases hcross : ns != s_orig
      · rw [if_pos hcross] at h
        cases h
        have hns_opp : ns = !s_orig := by cases s_orig <;> cases ns <;> simp_all
        subst ns
        have hwinEnd : ∀ j : ℕ, j ≤ W2 →
            (pt s_orig (M (k + 1) - 12 + j) ∈ walk (n + 1) ↔
              (if s_orig then mT' else mF').testBit j = true) := by
          cases s_orig
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwinF1
          · simp only [↓reduceIte]; exact hwinT1
        refine ⟨hnvW, hlast1, hzero1, hwinEnd, ?_⟩
        intro w
        rw [hwalk1, List.mem_append, List.mem_singleton]
        constructor
        · rintro (hw | rfl)
          · exact Or.inl hw
          · exact Or.inr (Or.inl rfl)
        · rintro (hw | rfl | ⟨j, hjW, hbit, rfl⟩)
          · exact Or.inl hw
          · exact Or.inr rfl
          · have hm := (hwinEnd j hjW).2 hbit
            rw [hwalk1, List.mem_append, List.mem_singleton] at hm
            exact hm
      · rw [if_neg hcross] at h
        have hns_eq : ns = s_orig := by cases s_orig <;> cases ns <;> simp_all
        subst ns
        split_ifs at h with hnvp
        cases hrec : simTwoP2 ((k + 1) % 2) s_orig fuel nv mT' mF' with
        | none => rw [hrec] at h; simp at h
        | some res2 =>
          rcases res2 with ⟨steps', y0', m'⟩
          rw [hrec] at h
          cases h
          have hbelow1 : ∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 12 → pt s_orig x ∈ walk (n + 1) := by
            intro x hx1 hxB
            rw [hwalk1]; exact List.mem_append.2 (Or.inl (hbelow x hx1 hxB))
          have hMk_opp1 : ∀ y : ℕ, 1 ≤ y → pt (!s_orig) y ∉ walk (n + 1) → M k ≤ y := by
            intro y hy1 hynot
            exact hMk_opp y hy1 (fun hm => hynot (by rw [hwalk1]; exact List.mem_append.2 (Or.inl hm)))
          obtain ⟨hy0W, hlast', hzero', hwinEnd', hmem'⟩ :=
            simTwoP2_sound hk s_orig fuel (n + 1) nv mT' mF' steps' y0_off m_end
              hnvp hnvW hzero1 hlast1 hbelow1 hwinT1 hwinF1 hMk_opp1 hrec
          have hadd : n + (steps' + 1) = (n + 1) + steps' := by omega
          refine ⟨hy0W, ?_, ?_, ?_, ?_⟩
          · simpa [hadd] using hlast'
          · simpa [hadd] using hzero'
          · simpa [hadd] using hwinEnd'
          · intro w
            rw [hadd, hmem', hwalk1, List.mem_append, List.mem_singleton]
            have hspec := (simTwoStep_spec hs).2.1 rfl
            have hbit_nv : m_end.testBit nv = true := by
              rw [← hwinEnd' nv hnvW, hmem']
              left; rw [hwalk1, List.mem_append, List.mem_singleton]; right; rfl
            constructor
            · rintro ((hw | rfl) | rfl | ⟨j, hjW, hbit, rfl⟩)
              · exact Or.inl hw
              · exact Or.inr (Or.inr ⟨nv, hnvW, hbit_nv, rfl⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨j, hjW, hbit, rfl⟩)
            · rintro (hw | rfl | ⟨j, hjW, hbit, rfl⟩)
              · exact Or.inl (Or.inl hw)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨j, hjW, hbit, rfl⟩)

def checkP2Case (p : ℕ) (s : Bool) (r_idx st : ℕ) : Bool :=
  let R_off := 8 + r_idx
  let m_s := cleanBits0 R_off
  let mT := if s then m_s else 0
  let mF := if s then 0 else m_s
  match simTwoP2 p s 10 (R_off - st) mT mF with
  | some (_, y0_off, m_s_end) =>
    (10 ≤ y0_off) && (y0_off ≤ 14) &&
    ((m_s_end &&& cleanBits0 10) == cleanBits0 10) &&
    ((m_s_end >>> 15) == 0)
  | none => false

def checkP2All : Bool :=
  ([false, true].all fun s =>
    [0, 1].all fun p =>
      [0, 1, 2].all fun r_idx =>
        [0, 1, 2].all fun st =>
          checkP2Case p s r_idx st)

theorem phase2_ok : checkP2All = true := by decide

def checkGoodPasAux (mPas : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | _, 0 => none
  | L_off, n + 1 =>
    let m := mPas >>> (L_off + 2)
    if m ≤ 4 && mPas == (cleanBits0 L_off ||| (m <<< (L_off + 2))) then
      some (L_off, m)
    else checkGoodPasAux mPas (L_off + 1) n

def checkGoodPas (mPas : ℕ) : Option (ℕ × ℕ) := checkGoodPasAux mPas 11 7

lemma checkGoodPasAux_spec (mPas : ℕ) :
    ∀ lo len L_off mask_new,
      checkGoodPasAux mPas lo len = some (L_off, mask_new) →
      lo ≤ L_off ∧ L_off < lo + len ∧ mask_new ≤ 4 ∧
      mPas = (cleanBits0 L_off ||| (mask_new <<< (L_off + 2)))
  | _, 0, _, _, h => by simp [checkGoodPasAux] at h
  | lo, len + 1, L_off, mask_new, h => by
    unfold checkGoodPasAux at h
    dsimp only at h
    split_ifs at h with hcond
    · cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      exact ⟨le_refl lo, by omega, hcond.1, hcond.2⟩
    · obtain ⟨h1, h2, h3, h4⟩ := checkGoodPasAux_spec mPas (lo + 1) len L_off mask_new h
      exact ⟨by omega, by omega, h3, h4⟩

def checkGoodRel (s_cur : Bool) (cur maskT maskF : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let mAct := if s_cur then maskT else maskF
  let mPas := if s_cur then maskF else maskT
  let pCand :=
    if 22 ≤ cur && cur ≤ 25 && mAct == cleanBits0 cur then some (cur, 0)
    else if 22 ≤ cur + 1 && cur + 1 ≤ 25 && mAct == cleanBits0 (cur + 1) then some (cur + 1, 1)
    else if 22 ≤ cur + 2 && cur + 2 ≤ 25 && mAct == cleanBits0 (cur + 2) then some (cur + 2, 2)
    else none
  match pCand with
  | none => none
  | some (P_off, st) =>
    match checkGoodPas mPas with
    | none => none
    | some (L_off, mask_new) => some (P_off, st, L_off, mask_new)

lemma checkGoodRel_spec {s_cur : Bool} {cur maskT maskF P_off st L_off mask_new : ℕ}
    (h : checkGoodRel s_cur cur maskT maskF = some (P_off, st, L_off, mask_new)) :
    22 ≤ P_off ∧ P_off ≤ 25 ∧ st ≤ 2 ∧ cur = P_off - st ∧
    11 ≤ L_off ∧ L_off ≤ 17 ∧ mask_new ≤ 4 ∧
    (if s_cur then maskT else maskF) = cleanBits0 P_off ∧
    (if s_cur then maskF else maskT) = (cleanBits0 L_off ||| (mask_new <<< (L_off + 2))) := by
  unfold checkGoodRel at h
  dsimp only at h
  set mAct := if s_cur then maskT else maskF
  set mPas := if s_cur then maskF else maskT
  have hp : (if 22 ≤ cur && cur ≤ 25 && mAct == cleanBits0 cur then some (cur, 0)
      else if 22 ≤ cur + 1 && cur + 1 ≤ 25 && mAct == cleanBits0 (cur + 1) then some (cur + 1, 1)
      else if 22 ≤ cur + 2 && cur + 2 ≤ 25 && mAct == cleanBits0 (cur + 2) then some (cur + 2, 2)
      else none) = some (P_off, st) ∧
      checkGoodPas mPas = some (L_off, mask_new) := by
    cases hp1 : (if 22 ≤ cur && cur ≤ 25 && mAct == cleanBits0 cur then some (cur, 0)
      else if 22 ≤ cur + 1 && cur + 1 ≤ 25 && mAct == cleanBits0 (cur + 1) then some (cur + 1, 1)
      else if 22 ≤ cur + 2 && cur + 2 ≤ 25 && mAct == cleanBits0 (cur + 2) then some (cur + 2, 2)
      else none) with
    | none => rw [hp1] at h; simp at h
    | some p1 =>
      rw [hp1] at h
      cases hg : checkGoodPas mPas with
      | none => rw [hg] at h; simp at h
      | some g1 =>
        rw [hg] at h; simp only at h; cases h
        exact ⟨rfl, rfl⟩
  obtain ⟨hP1, hP2⟩ := hp
  obtain ⟨hL1, hL2, hm4, hmPas⟩ := checkGoodPasAux_spec mPas 11 7 L_off mask_new hP2
  have hact_props : 22 ≤ P_off ∧ P_off ≤ 25 ∧ st ≤ 2 ∧ cur = P_off - st ∧ mAct = cleanBits0 P_off := by
    split_ifs at hP1 with h0 h1 h2
    · cases hP1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
      exact ⟨h0.1.1, h0.1.2, by omega, by omega, h0.2⟩
    · cases hP1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      exact ⟨h1.1.1, h1.1.2, by omega, by omega, h1.2⟩
    · cases hP1
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      exact ⟨h2.1.1, h2.1.2, by omega, by omega, h2.2⟩
  exact ⟨hact_props.1, hact_props.2.1, hact_props.2.2.1, hact_props.2.2.2.1,
    hL1, by omega, hm4, hact_props.2.2.2.2, hmPas⟩

def simTwoP5 (p : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → Option (ℕ × Bool × ℕ × ℕ × ℕ × ℕ)
  | fuel, s_cur, cur, maskT, maskF =>
    match checkGoodRel s_cur cur maskT maskF with
    | some (P_off, st, L_off, mask_new) => some (0, s_cur, P_off, st, L_off, mask_new)
    | none =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match simTwoStep p s_cur cur maskT maskF with
        | none => none
        | some (ns, nv, mT', mF') =>
          match simTwoP5 p fuel' ns nv mT' mF' with
          | none => none
          | some (steps, s_fin, P_off, st, L_off, mask_new) =>
            some (steps + 1, s_fin, P_off, st, L_off, mask_new)

lemma simTwoP5_sound {k : ℕ} (hk : 29 ≤ k) :
    ∀ fuel n s_cur cur maskT maskF steps s_fin P_off st L_off mask_new,
      cur ≤ W2 →
      (0 : ℤ) ∈ walk n →
      walkLast n = pt s_cur (M (k + 1) - 12 + cur) →
      (∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 12 → pt true x ∈ walk n) →
      (∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 12 → pt false x ∈ walk n) →
      (∀ j : ℕ, j ≤ W2 → (pt true (M (k + 1) - 12 + j) ∈ walk n ↔ maskT.testBit j = true)) →
      (∀ j : ℕ, j ≤ W2 → (pt false (M (k + 1) - 12 + j) ∈ walk n ↔ maskF.testBit j = true)) →
      (∀ x : ℕ, M (k + 1) - 12 + W2 < x → pt true x ∉ walk n) →
      (∀ x : ℕ, M (k + 1) - 12 + W2 < x → pt false x ∉ walk n) →
      simTwoP5 ((k + 1) % 2) fuel s_cur cur maskT maskF =
        some (steps, s_fin, P_off, st, L_off, mask_new) →
      Good (k + 1) (n + steps)
  | fuel, n, s_cur, cur, maskT, maskF, steps, s_fin, P_off, st, L_off, mask_new,
      hcurW, hzero, hlast, hbelT, hbelF, hwinT, hwinF, habvT, habvF, h => by
    unfold simTwoP5 at h
    cases hc : checkGoodRel s_cur cur maskT maskF with
    | some res =>
      rw [hc] at h
      rcases res with ⟨P', st', L', m'⟩
      simp only at h
      cases h
      obtain ⟨hP1, hP2, hst2, hcur_eq, hL1, hL2, hm4, hmAct, hmPas⟩ := checkGoodRel_spec hc
      set M' := M (k + 1)
      set base := M' - 12
      have hMk : 420 ≤ M k := by
        unfold M
        have : 29 * 29 ≤ k * k := Nat.mul_le_mul hk hk
        omega
      have hMdiff : M k + 29 ≤ M' := by
        have := M_diff_ge (by omega : 1 ≤ k)
        omega
      have hbase : 437 ≤ base := by omega
      have hM'_eq : base + 12 = M' := by omega
      have hbelAct : ∀ x : ℕ, 1 ≤ x → x ≤ base → pt s_cur x ∈ walk n := by
        cases s_cur
        · exact hbelF
        · exact hbelT
      have hbelPas : ∀ y : ℕ, 1 ≤ y → y ≤ base → pt (!s_cur) y ∈ walk n := by
        cases s_cur
        · simp only [Bool.not_false]; exact hbelT
        · simp only [Bool.not_true]; exact hbelF
      have hwinAct : ∀ j : ℕ, j ≤ W2 →
          (pt s_cur (base + j) ∈ walk n ↔ (if s_cur then maskT else maskF).testBit j = true) := by
        cases s_cur
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwinF
        · simp only [↓reduceIte]; exact hwinT
      have hwinPas : ∀ j : ℕ, j ≤ W2 →
          (pt (!s_cur) (base + j) ∈ walk n ↔ (if s_cur then maskF else maskT).testBit j = true) := by
        cases s_cur
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact hwinT
        · simp only [Bool.not_true, ↓reduceIte]; exact hwinF
      have habvAct : ∀ x : ℕ, base + W2 < x → pt s_cur x ∉ walk n := by
        cases s_cur
        · exact habvF
        · exact habvT
      have habvPas : ∀ y : ℕ, base + W2 < y → pt (!s_cur) y ∉ walk n := by
        cases s_cur
        · simp only [Bool.not_false]; exact habvT
        · simp only [Bool.not_true]; exact habvF
      simp only [Nat.add_zero]
      refine ⟨s_cur, base + P_off, st, base + L_off, mask_new,
        by omega, by omega, hst2, by omega, by omega, hm4, ?_, hzero, ?_, ?_⟩
      · simpa [show base + P_off - st = base + cur by omega] using hlast
      · intro x hx1
        by_cases hxB : x ≤ base
        · constructor
          · intro _; omega
          · intro _; exact hbelAct x hx1 hxB
        · by_cases hxW : x ≤ base + W2
          · set j := x - base
            have hjW : j ≤ W2 := by omega
            have hxeq : base + j = x := by omega
            rw [← hxeq, hwinAct j hjW, hmAct, testBit_cleanBits0]
            omega
          · constructor
            · intro hmem; exact absurd hmem (habvAct x (by omega))
            · intro hle; exfalso; have : W2 = 28 := rfl; omega
      · intro y hy1
        by_cases hyB : y ≤ base
        · constructor
          · intro _; left; omega
          · intro _; exact hbelPas y hy1 hyB
        · by_cases hyW : y ≤ base + W2
          · set j := y - base
            have hjW : j ≤ W2 := by omega
            have hyeq : base + j = y := by omega
            rw [← hyeq, hwinPas j hjW, hmPas]
            simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
            rw [Bool.or_eq_true, testBit_cleanBits0, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro (hjL | ⟨hL2j, hbit⟩)
              · left; omega
              · right
                have hj4 : j ≤ L_off + 4 := by
                  by_contra hgt4
                  have := testBit_lt_of_le_four hm4 (by omega : 3 ≤ j - (L_off + 2))
                  rw [hbit] at this; exact Bool.noConfusion this
                refine ⟨by omega, by omega, ?_⟩
                simpa [show base + L_off + 2 = base + (L_off + 2) by omega,
                  show base + j - (base + L_off) - 2 = j - (L_off + 2) by omega] using hbit
            · rintro (hyL | ⟨h1, h2, hbit⟩)
              · left; omega
              · right; refine ⟨by omega, ?_⟩
                simpa [show j - (L_off + 2) = base + j - (base + L_off) - 2 by omega] using hbit
          · constructor
            · intro hmem; exact absurd hmem (habvPas y (by omega))
            · rintro (h1 | ⟨h2, h3, _⟩) <;> exfalso <;> have : W2 = 28 := rfl <;> omega
    | none =>
      rw [hc] at h
      cases fuel with
      | zero => simp at h
      | succ fuel' =>
        simp only at h
        cases hs : simTwoStep ((k + 1) % 2) s_cur cur maskT maskF with
        | none => rw [hs] at h; simp at h
        | some res2 =>
          rcases res2 with ⟨ns, nv, mT', mF'⟩
          rw [hs] at h
          dsimp only at h
          cases hrec : simTwoP5 ((k + 1) % 2) fuel' ns nv mT' mF' with
          | none => rw [hrec] at h; simp at h
          | some res3 =>
            rcases res3 with ⟨steps', s_fin', P', st', L', m'⟩
            rw [hrec] at h
            cases h
            have hMk : 420 ≤ M k := by
              unfold M
              have : 29 * 29 ≤ k * k := Nat.mul_le_mul hk hk
              omega
            have hMdiff : M k + 29 ≤ M (k + 1) := by
              have := M_diff_ge (by omega : 1 ≤ k)
              omega
            have hbel_cur : ∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 12 → pt s_cur x ∈ walk n := by
              cases s_cur
              · exact hbelF
              · exact hbelT
            have hbel_opp : ∀ y : ℕ, 1 ≤ y → y ≤ M (k + 1) - 12 → pt (!s_cur) y ∈ walk n := by
              cases s_cur
              · simp only [Bool.not_false]; exact hbelT
              · simp only [Bool.not_true]; exact hbelF
            have hMk_opp : ∀ y : ℕ, 1 ≤ y → pt (!s_cur) y ∉ walk n → M k ≤ y := by
              intro y hy1 hynot
              by_contra hlt
              exact hynot (hbel_opp y hy1 (by omega))
            obtain ⟨hwalk1, hlast1, hnvW, hwinT1, hwinF1⟩ :=
              simTwoStep_sound hk hcurW hzero hlast hbel_cur hwinT hwinF hMk_opp (Or.inr hbel_opp) hs
            have hzero1 : (0 : ℤ) ∈ walk (n + 1) := by
              rw [hwalk1]; exact List.mem_append.2 (Or.inl hzero)
            have hbelT1 : ∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 12 → pt true x ∈ walk (n + 1) := by
              intro x hx1 hxB; rw [hwalk1]; exact List.mem_append.2 (Or.inl (hbelT x hx1 hxB))
            have hbelF1 : ∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 12 → pt false x ∈ walk (n + 1) := by
              intro x hx1 hxB; rw [hwalk1]; exact List.mem_append.2 (Or.inl (hbelF x hx1 hxB))
            have habvT1 : ∀ x : ℕ, M (k + 1) - 12 + W2 < x → pt true x ∉ walk (n + 1) := by
              intro x hxW hmem
              rw [hwalk1, List.mem_append, List.mem_singleton] at hmem
              rcases hmem with hmem0 | heq
              · exact habvT x hxW hmem0
              · cases ns
                · exact pt_ne_opp (s := true) (by omega) (by omega) heq
                · have := pt_inj heq; omega
            have habvF1 : ∀ x : ℕ, M (k + 1) - 12 + W2 < x → pt false x ∉ walk (n + 1) := by
              intro x hxW hmem
              rw [hwalk1, List.mem_append, List.mem_singleton] at hmem
              rcases hmem with hmem0 | heq
              · exact habvF x hxW hmem0
              · cases ns
                · have := pt_inj heq; omega
                · exact pt_ne_opp (s := false) (by omega) (by omega) heq
            have hg := simTwoP5_sound hk fuel' (n + 1) ns nv mT' mF' steps' s_fin P_off st L_off mask_new
              hnvW hzero1 hlast1 hbelT1 hbelF1 hwinT1 hwinF1 habvT1 habvF1 hrec
            simpa [Nat.add_assoc, Nat.add_comm 1 steps'] using hg

def checkP5Case (p : ℕ) (s : Bool) (r_idx st d2_idx st2 : ℕ) : Bool :=
  let R_off := 8 + r_idx
  let m_s := cleanBits0 R_off
  let mT0 := if s then m_s else 0
  let mF0 := if s then 0 else m_s
  match simTwoP2 p s 10 (R_off - st) mT0 mF0 with
  | some (_, y0_off, m_s_end) =>
    let R2_off := y0_off - 8 + d2_idx
    let m_opp := cleanBits0 R2_off ||| (1 <<< y0_off)
    let mT := if s then m_s_end else m_opp
    let mF := if s then m_opp else m_s_end
    (simTwoP5 p 30 (!s) (R2_off - st2) mT mF).isSome
  | none => false

def checkP5Group (p : ℕ) (s : Bool) : Bool :=
  [0, 1, 2].all fun r_idx =>
    [0, 1, 2].all fun st =>
      [0, 1, 2].all fun d2_idx =>
        [0, 1, 2].all fun st2 =>
          checkP5Case p s r_idx st d2_idx st2

theorem phase5_ok_ff : checkP5Group 0 false = true := by decide
theorem phase5_ok_ft : checkP5Group 0 true = true := by decide
theorem phase5_ok_tf : checkP5Group 1 false = true := by decide
theorem phase5_ok_tt : checkP5Group 1 true = true := by decide

/-! ### Epoch Induction and Main Theorem -/

lemma phase2_spec {p : ℕ} (hp : p ≤ 1) (s : Bool) {r_idx st : ℕ}
    (hr : r_idx ≤ 2) (hst : st ≤ 2) :
    let R_off := 8 + r_idx
    let m_s := cleanBits0 R_off
    let mT := if s then m_s else 0
    let mF := if s then 0 else m_s
    ∃ steps y0_off m_s_end,
      simTwoP2 p s 10 (R_off - st) mT mF = some (steps, y0_off, m_s_end) ∧
      10 ≤ y0_off ∧ y0_off ≤ 14 ∧
      (∀ j : ℕ, j ≤ 10 → m_s_end.testBit j = true) ∧
      (∀ j : ℕ, 15 ≤ j → m_s_end.testBit j = false) := by
  have h := phase2_ok
  unfold checkP2All at h
  simp only [List.all_eq_true, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  have hcase : checkP2Case p s r_idx st = true :=
    h s (by cases s <;> simp) p (by omega) r_idx (by omega) st (by omega)
  unfold checkP2Case at hcase
  dsimp only at hcase
  cases hs2 : simTwoP2 p s 10 (8 + r_idx - st) (if s then cleanBits0 (8 + r_idx) else 0)
      (if s then 0 else cleanBits0 (8 + r_idx)) with
  | none => rw [hs2] at hcase; simp at hcase
  | some res =>
    rcases res with ⟨steps, y0_off, m_s_end⟩
    rw [hs2] at hcase
    dsimp only at hcase
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcase
    rcases hcase with ⟨⟨⟨h10, h14⟩, hand⟩, hshr⟩
    refine ⟨steps, y0_off, m_s_end, hs2, h10, h14, ?_, ?_⟩
    · intro j hj10
      have h1 : (m_s_end &&& cleanBits0 10).testBit j = (cleanBits0 10).testBit j :=
        congrArg (fun m => m.testBit j) hand
      rw [Nat.testBit_and, (testBit_cleanBits0 10 j).2 hj10, Bool.and_true] at h1
      exact h1
    · intro j hj15
      have h1 := congrArg (fun m => m.testBit (j - 15)) hshr
      rw [Nat.testBit_shiftRight, Nat.zero_testBit] at h1
      rwa [show 15 + (j - 15) = j by omega] at h1

lemma phase5_spec {p : ℕ} (hp : p ≤ 1) (s : Bool) {r_idx st d2_idx st2 : ℕ}
    (hr : r_idx ≤ 2) (hst : st ≤ 2) (hd2 : d2_idx ≤ 2) (hst2 : st2 ≤ 2)
    {steps2 y0_off m_s_end : ℕ}
    (hp2 : simTwoP2 p s 10 (8 + r_idx - st) (if s then cleanBits0 (8 + r_idx) else 0)
      (if s then 0 else cleanBits0 (8 + r_idx)) = some (steps2, y0_off, m_s_end)) :
    let R2_off := y0_off - 8 + d2_idx
    let m_opp := cleanBits0 R2_off ||| (1 <<< y0_off)
    let mT := if s then m_s_end else m_opp
    let mF := if s then m_opp else m_s_end
    ∃ steps5 s_fin P_off st5 L_off mask5,
      simTwoP5 p 30 (!s) (R2_off - st2) mT mF = some (steps5, s_fin, P_off, st5, L_off, mask5) := by
  have hgrp : checkP5Group p s = true := by
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> cases s
    · exact phase5_ok_ff
    · exact phase5_ok_ft
    · exact phase5_ok_tf
    · exact phase5_ok_tt
  unfold checkP5Group at hgrp
  simp only [List.all_eq_true, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hgrp
  have hcase := hgrp r_idx (by omega) st (by omega) d2_idx (by omega) st2 (by omega)
  unfold checkP5Case at hcase
  dsimp only at hcase
  rw [hp2] at hcase
  dsimp only at hcase
  cases hs5 : simTwoP5 p 30 (!s) (y0_off - 8 + d2_idx - st2)
      (if s then m_s_end else cleanBits0 (y0_off - 8 + d2_idx) ||| (1 <<< y0_off))
      (if s then cleanBits0 (y0_off - 8 + d2_idx) ||| (1 <<< y0_off) else m_s_end) with
  | none => rw [hs5] at hcase; simp at hcase
  | some res =>
    rcases res with ⟨steps5, s_fin, P_off, st5, L_off, mask5⟩
    exact ⟨steps5, s_fin, P_off, st5, L_off, mask5, hs5⟩

lemma epoch_phase12 {k n : ℕ} (hk : 29 ≤ k) (hg : Good k n) :
    ∃ s L_pas mask n2 r_idx st1 steps2 y0_off m_s_end,
      M k - 1 ≤ L_pas ∧ L_pas ≤ M k + 5 ∧ mask ≤ 4 ∧
      r_idx ≤ 2 ∧ st1 ≤ 2 ∧ 10 ≤ y0_off ∧ y0_off ≤ 14 ∧
      (0 : ℤ) ∈ walk n2 ∧
      walkLast n2 = pt (!s) (M (k + 1) - 12 + y0_off) ∧
      simTwoP2 ((k + 1) % 2) s 10 (8 + r_idx - st1)
        (if s then cleanBits0 (8 + r_idx) else 0)
        (if s then 0 else cleanBits0 (8 + r_idx)) = some (steps2, y0_off, m_s_end) ∧
      (∀ j : ℕ, j ≤ 10 → m_s_end.testBit j = true) ∧
      (∀ j : ℕ, 15 ≤ j → m_s_end.testBit j = false) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 2 → pt s x ∈ walk n2) ∧
      (∀ x : ℕ, M (k + 1) + 2 < x → pt s x ∉ walk n2) ∧
      (∀ j : ℕ, j ≤ W2 → (pt s (M (k + 1) - 12 + j) ∈ walk n2 ↔ m_s_end.testBit j = true)) ∧
      (∀ z : ℕ, 1 ≤ z → z ≤ M (k + 1) - 12 + y0_off → (pt (!s) z ∈ walk n2 ↔
        z ≤ L_pas ∨ (L_pas + 2 ≤ z ∧ z ≤ L_pas + 4 ∧ mask.testBit (z - L_pas - 2) = true) ∨
        z = M (k + 1) - 12 + y0_off)) ∧
      (∀ z : ℕ, M (k + 1) - 12 + y0_off < z → pt (!s) z ∉ walk n2) := by
  rcases hg with ⟨s, P_act, st, L_pas, mask, hP1, hP2, hst, hL1, hL2, hmask, hlast, hzero, hside_s, hside_opp⟩
  set M' := M (k + 1)
  set base := M' - 12
  set p := (k + 1) % 2
  have hMk : 420 ≤ M k := by
    unfold M
    have : 29 * 29 ≤ k * k := Nat.mul_le_mul hk hk
    omega
  have hMdiff : M k + 29 ≤ M' := by
    have := M_diff_ge (by omega : 1 ≤ k)
    omega
  have hbase : 437 ≤ base := by omega
  have hM_sq : k * k = 2 * M k + k % 2 := M_sq k
  have hM'_sq : 2 * M' + p = (k + 1) * (k + 1) := M_step k
  -- Phase 1: march active side s to [M' - 4, M' - 2]
  have hdec1 : ∀ u, P_act - 2 ≤ u → u ≤ (M' - 4) + 3 → ∀ y : ℕ, 1 ≤ y → pt (!s) y ∉ walk n →
      encode (pt (!s) y) < encode (pt s ((M' - 4) + 4)) →
      ¬ ∃ c : ℕ, 0 < c ∧ |pt s u - pt (!s) y| = (c : ℤ) ^ 2 := by
    intro u hu1 hu2 y hy1 hynot hlt ⟨c, hc0, hcsq⟩
    have hy_gt_L : L_pas < y := by
      by_contra hle
      exact hynot ((hside_opp y hy1).2 (Or.inl (by omega)))
    have hy_le_M' : y ≤ M' := by
      by_contra hgt
      have := encode_pt_lt_pt (s₁ := s) (s₂ := !s) (by omega : 0 < (M' - 4) + 4)
        (by omega : 0 < y) (by omega : (M' - 4) + 4 < y)
      omega
    rw [pt_sub_opp_abs] at hcsq
    have hsum : u + y = c * c := by
      have : (u : ℤ) + (y : ℤ) = ((c * c : ℕ) : ℤ) := by rw [hcsq]; push_cast; ring
      exact_mod_cast this
    have hc_lo : k * k < c * c := by omega
    have hc_ge : k + 1 ≤ c := by
      by_contra hltc
      have h1 : c ≤ k := by omega
      have h2 : c * c ≤ k * k := Nat.mul_le_mul h1 h1
      omega
    have hc_hi : c * c < (k + 1) * (k + 1) := by omega
    have hc_le : c ≤ k := by
      by_contra hgtc
      have h1 : k + 1 ≤ c := by omega
      have h2 : (k + 1) * (k + 1) ≤ c * c := Nat.mul_le_mul h1 h1
      omega
    omega
  obtain ⟨n1, R1, st1, _, hR1_lo, hR1_hi, hst1, hlast1, hz1, hmem1⟩ :=
    march_to_window (M' - 4) (M' + 10) s (M' - 4) n P_act st
      (by omega) (by omega) (by omega) (by omega) hst hzero hlast
      (fun x hx1 _ => hside_s x hx1) hdec1
  -- Phase 2: cross to !s
  set r_idx := R1 - (base + 8)
  have hr_idx : r_idx ≤ 2 := by omega
  have hp_le : p ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt (k + 1) (by norm_num : 0 < 2))
  obtain ⟨steps2, y0_off, m_s_end, hp2, hy0_10, hy0_14, hbit_lo, hbit_hi⟩ :=
    phase2_spec hp_le s hr_idx hst1
  have hcurp : 8 + r_idx - st1 ≤ 24 + p := by omega
  have hcurW : 8 + r_idx - st1 ≤ W2 := by have : W2 = 28 := rfl; omega
  have hlast1' : walkLast n1 = pt s (base + (8 + r_idx - st1)) := by
    simpa [show base + (8 + r_idx - st1) = R1 - st1 by omega] using hlast1
  have hbelow1 : ∀ x : ℕ, 1 ≤ x → x ≤ base → pt s x ∈ walk n1 := by
    intro x hx1 hxB
    rw [hmem1]
    by_cases hxP : x ≤ P_act
    · left; exact (hside_s x hx1).2 hxP
    · right; exact ⟨x, by omega, by omega, rfl⟩
  have hwin1_s : ∀ j : ℕ, j ≤ W2 → (pt s (base + j) ∈ walk n1 ↔ (cleanBits0 (8 + r_idx)).testBit j = true) := by
    intro j hjW
    rw [hmem1, hside_s (base + j) (by omega), testBit_cleanBits0]
    constructor
    · rintro (hxP | ⟨x, hx1, hx2, heq⟩)
      · omega
      · have := pt_inj heq; omega
    · intro hjr
      by_cases hxp : base + j ≤ P_act
      · left; exact hxp
      · right; exact ⟨base + j, by omega, by omega, rfl⟩
  have hwin1_opp : ∀ j : ℕ, j ≤ W2 → (pt (!s) (base + j) ∈ walk n1 ↔ (0 : ℕ).testBit j = true) := by
    intro j hjW
    rw [hmem1, hside_opp (base + j) (by omega)]
    simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false]
    rintro ((h1 | ⟨h2, h4, _⟩) | ⟨x, hx1, _, heq⟩)
    · omega
    · omega
    · exact absurd heq (by simpa [Bool.not_not] using pt_ne_opp (s := !s) (by omega : 1 ≤ base + j) (by omega : 1 ≤ x))
  have hwin1T : ∀ j : ℕ, j ≤ W2 →
      (pt true (base + j) ∈ walk n1 ↔ (if s then cleanBits0 (8 + r_idx) else 0).testBit j = true) := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwin1_opp
    · simp only [↓reduceIte]; exact hwin1_s
  have hwin1F : ∀ j : ℕ, j ≤ W2 →
      (pt false (base + j) ∈ walk n1 ↔ (if s then 0 else cleanBits0 (8 + r_idx)).testBit j = true) := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hwin1_s
    · simp only [Bool.not_true, ↓reduceIte] at hwin1_opp; simp only [↓reduceIte]; exact hwin1_opp
  have hMk_opp1 : ∀ y : ℕ, 1 ≤ y → pt (!s) y ∉ walk n1 → M k ≤ y := by
    intro y hy1 hynot
    by_contra hlt
    apply hynot
    rw [hmem1]
    left; exact (hside_opp y hy1).2 (Or.inl (by omega))
  obtain ⟨hy0W, hlast2, hz2, hwin2_s, hmem2⟩ :=
    simTwoP2_sound hk s 10 n1 (8 + r_idx - st1)
      (if s then cleanBits0 (8 + r_idx) else 0) (if s then 0 else cleanBits0 (8 + r_idx))
      steps2 y0_off m_s_end hcurp hcurW hz1 hlast1' hbelow1 hwin1T hwin1F hMk_opp1 hp2
  set n2 := n1 + steps2
  refine ⟨s, L_pas, mask, n2, r_idx, st1, steps2, y0_off, m_s_end,
    hL1, hL2, hmask, hr_idx, hst1, hy0_10, hy0_14, hz2, hlast2, hp2, hbit_lo, hbit_hi, ?_, ?_, hwin2_s, ?_, ?_⟩
  · intro x hx1 hxM2
    by_cases hxB : x ≤ base
    · rw [hmem2]; left; exact hbelow1 x hx1 hxB
    · set j := x - base
      have hj10 : j ≤ 10 := by omega
      have hjW : j ≤ W2 := by have : W2 = 28 := rfl; omega
      have hxeq : base + j = x := by omega
      rw [← hxeq, hwin2_s j hjW]
      exact hbit_lo j hj10
  · intro x hxM2 hmemx
    rw [hmem2, hmem1, hside_s x (by omega)] at hmemx
    rcases hmemx with ((hxP | ⟨x', hx'1, hx'2, heq⟩) | heq | ⟨j, hjW, hbit, heq⟩)
    · omega
    · have := pt_inj heq; omega
    · exact pt_ne_opp (s := s) (by omega) (by omega) heq
    · have hjeq : x = base + j := pt_inj heq
      have hj15 : 15 ≤ j := by omega
      have := hbit_hi j hj15
      rw [hbit] at this; exact Bool.noConfusion this
  · intro z hz1' hzy0
    rw [hmem2, hmem1, hside_opp z hz1']
    constructor
    · rintro ((h_opp | ⟨x, hx1, hx2, heq⟩) | heq | ⟨j, hjW, _, heq⟩)
      · rcases h_opp with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact absurd heq (by simpa [Bool.not_not] using pt_ne_opp (s := !s) (by omega : 1 ≤ z) (by omega : 1 ≤ x))
      · right; right; exact pt_inj heq
      · exact absurd heq (by simpa [Bool.not_not] using pt_ne_opp (s := !s) (by omega : 1 ≤ z) (by omega : 1 ≤ M (k + 1) - 12 + j))
    · rintro (h_opp | h_mask | h_eq)
      · left; left; exact Or.inl h_opp
      · left; left; exact Or.inr h_mask
      · right; left; subst h_eq; rfl
  · intro z hzy0 hmemz
    rw [hmem2, hmem1, hside_opp z (by omega)] at hmemz
    rcases hmemz with ((h_opp | ⟨x, hx1, _, heq⟩) | heq | ⟨j, _, _, heq⟩)
    · rcases h_opp with h1 | ⟨h2, h4, _⟩ <;> omega
    · exact absurd heq (by simpa [Bool.not_not] using pt_ne_opp (s := !s) (by omega : 1 ≤ z) (by omega : 1 ≤ x))
    · have := pt_inj heq; omega
    · exact absurd heq (by simpa [Bool.not_not] using pt_ne_opp (s := !s) (by omega : 1 ≤ z) (by omega : 1 ≤ M (k + 1) - 12 + j))

lemma epoch_phase45 {k : ℕ} (hk : 29 ≤ k)
    {s : Bool} {L_pas mask n2 r_idx st1 steps2 y0_off m_s_end : ℕ}
    (hL1 : M k - 1 ≤ L_pas) (hL2 : L_pas ≤ M k + 5) (hmask : mask ≤ 4)
    (hr_idx : r_idx ≤ 2) (hst1 : st1 ≤ 2) (hy0_10 : 10 ≤ y0_off) (hy0_14 : y0_off ≤ 14)
    (hz2 : (0 : ℤ) ∈ walk n2)
    (hlast2 : walkLast n2 = pt (!s) (M (k + 1) - 12 + y0_off))
    (hp2 : simTwoP2 ((k + 1) % 2) s 10 (8 + r_idx - st1)
      (if s then cleanBits0 (8 + r_idx) else 0)
      (if s then 0 else cleanBits0 (8 + r_idx)) = some (steps2, y0_off, m_s_end))
    (hbit_hi : ∀ j : ℕ, 15 ≤ j → m_s_end.testBit j = false)
    (hbel_s : ∀ x : ℕ, 1 ≤ x → x ≤ M (k + 1) - 2 → pt s x ∈ walk n2)
    (habv_s : ∀ x : ℕ, M (k + 1) + 2 < x → pt s x ∉ walk n2)
    (hwin_s : ∀ j : ℕ, j ≤ W2 → (pt s (M (k + 1) - 12 + j) ∈ walk n2 ↔ m_s_end.testBit j = true))
    (hside_opp2 : ∀ z : ℕ, 1 ≤ z → z ≤ M (k + 1) - 12 + y0_off → (pt (!s) z ∈ walk n2 ↔
      z ≤ L_pas ∨ (L_pas + 2 ≤ z ∧ z ≤ L_pas + 4 ∧ mask.testBit (z - L_pas - 2) = true) ∨
      z = M (k + 1) - 12 + y0_off))
    (habv_opp2 : ∀ z : ℕ, M (k + 1) - 12 + y0_off < z → pt (!s) z ∉ walk n2) :
    ∃ n', Good (k + 1) n' := by
  set M' := M (k + 1)
  set base := M' - 12
  set p := (k + 1) % 2
  set y0 := base + y0_off
  have hMk : 420 ≤ M k := by
    unfold M
    have : 29 * 29 ≤ k * k := Nat.mul_le_mul hk hk
    omega
  have hMdiff : M k + 29 ≤ M' := by
    have := M_diff_ge (by omega : 1 ≤ k)
    omega
  have hbase : 437 ≤ base := by omega
  have hy0_lo : M' - 2 ≤ y0 := by omega
  have hy0_hi : y0 ≤ M' + 2 := by omega
  -- Phases 3 + 4a + 4b: descend and climb on side !s
  obtain ⟨n3, R3, st3, hR3_lo, _, hR3_6, hst3, hlast3, hz3, hmask3, hmem3⟩ :=
    descend_and_climb k hk s L_pas mask hL1 hL2 hmask (y0 - L_pas) n2 y0
      (le_refl _) (by omega) hy0_hi hz2 hlast2 hbel_s hside_opp2
  have hR3_hi6 : R3 + 6 ≤ y0 := hR3_6 (by omega)
  -- Phase 4c: march !s to [y0 - 8, y0 - 6]
  have hside3_opp : ∀ x : ℕ, 1 ≤ x → x ≤ y0 - 1 → (pt (!s) x ∈ walk n3 ↔ x ≤ R3) := by
    intro x hx1 hxy0
    rw [hmem3, hside_opp2 x hx1 (by omega)]
    constructor
    · rintro ((hxL | ⟨h2, h4, hb⟩ | rfl) | ⟨x', hx'1, hx'2, heq⟩)
      · omega
      · exact hmask3 x h2 h4 hb
      · omega
      · have := pt_inj heq; omega
    · intro hxR3
      by_cases hxL : x ≤ L_pas
      · left; exact Or.inl hxL
      · right; exact ⟨x, by omega, hxR3, rfl⟩
  have hdec3 : ∀ u, R3 - 2 ≤ u → u ≤ (y0 - 8) + 3 → ∀ x : ℕ, 1 ≤ x → pt (!(!s)) x ∉ walk n3 →
      encode (pt (!(!s)) x) < encode (pt (!s) ((y0 - 8) + 4)) →
      ¬ ∃ c : ℕ, 0 < c ∧ |pt (!s) u - pt (!(!s)) x| = (c : ℤ) ^ 2 := by
    intro u _ _ x hx1 hxnot hlt _
    apply hxnot
    have hx_le : x ≤ y0 - 4 := by
      by_contra hgt
      have := encode_pt_lt_pt (s₁ := !s) (s₂ := s) (by omega : 0 < (y0 - 8) + 4)
        (by omega : 0 < x) (by omega : (y0 - 8) + 4 < x)
      simp only [Bool.not_not] at hlt
      omega
    have hx_mem2 : pt s x ∈ walk n2 := hbel_s x hx1 (by omega)
    simpa using (hmem3 (pt s x)).2 (Or.inl hx_mem2)
  obtain ⟨n4, R4, st4, _, hR4_lo, hR4_hi, hst4, hlast4, hz4, hmem4⟩ :=
    march_to_window (y0 - 8) (y0 - 1) (!s) (y0 - 8) n3 R3 st3
      (by omega) (by omega) (by omega) (by omega) hst3 hz3 hlast3 hside3_opp hdec3
  -- Phase 5: two-side window finishing
  set d2_idx := R4 - (y0 - 8)
  have hd2_idx : d2_idx ≤ 2 := by omega
  have hp_le : p ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt (k + 1) (by norm_num : 0 < 2))
  obtain ⟨steps5, s_fin, P_off, st5, L_off, mask5, hp5⟩ :=
    phase5_spec hp_le s hr_idx hst1 hd2_idx hst4 hp2
  set R2_off := y0_off - 8 + d2_idx
  set m_opp := cleanBits0 R2_off ||| (1 <<< y0_off)
  set mT := if s then m_s_end else m_opp
  set mF := if s then m_opp else m_s_end
  have hcurW : R2_off - st4 ≤ W2 := by have : W2 = 28 := rfl; omega
  have hlast4' : walkLast n4 = pt (!s) (base + (R2_off - st4)) := by
    simpa [show base + (R2_off - st4) = R4 - st4 by omega] using hlast4
  have hmem4_s_iff : ∀ z : ℕ, 1 ≤ z → (pt s z ∈ walk n4 ↔ pt s z ∈ walk n2) := by
    intro z hz1
    rw [hmem4, hmem3]
    constructor
    · rintro ((hz | ⟨x, _, _, heq⟩) | ⟨x, _, _, heq⟩)
      · exact hz
      · exact absurd heq (pt_ne_opp (s := s) (by omega) (by omega))
      · exact absurd heq (pt_ne_opp (s := s) (by omega) (by omega))
    · intro hz; exact Or.inl (Or.inl hz)
  have hmem4_opp_iff : ∀ z : ℕ, 1 ≤ z → (pt (!s) z ∈ walk n4 ↔
      z ≤ R4 ∨ z = y0) := by
    intro z hz1
    rw [hmem4, hmem3]
    constructor
    · rintro ((hz | ⟨x, hx1, hx2, heq⟩) | ⟨x, hx1, hx2, heq⟩)
      · by_cases hzy0 : z ≤ y0
        · rw [hside_opp2 z hz1 hzy0] at hz
          rcases hz with hzL | ⟨h2, h4, hb⟩ | rfl
          · left; omega
          · left; have := hmask3 z h2 h4 hb; omega
          · right; rfl
        · exact absurd hz (habv_opp2 z (by omega))
      · left; have := pt_inj heq; omega
      · left; have := pt_inj heq; omega
    · rintro (hzR4 | rfl)
      · by_cases hzR3 : z ≤ R3
        · left; rw [← hmem3]; exact (hside3_opp z hz1 (by omega)).2 hzR3
        · right; exact ⟨z, by omega, hzR4, rfl⟩
      · left; left; exact (hside_opp2 y0 (by omega) (le_refl _)).2 (Or.inr (Or.inr rfl))
  have hbel4_s : ∀ x : ℕ, 1 ≤ x → x ≤ base → pt s x ∈ walk n4 := by
    intro x hx1 hxB
    rw [hmem4_s_iff x hx1]; exact hbel_s x hx1 (by omega)
  have hbel4_opp : ∀ x : ℕ, 1 ≤ x → x ≤ base → pt (!s) x ∈ walk n4 := by
    intro x hx1 hxB
    rw [hmem4_opp_iff x hx1]; left; omega
  have hbel4T : ∀ x : ℕ, 1 ≤ x → x ≤ base → pt true x ∈ walk n4 := by
    cases s
    · simp only [Bool.not_false] at hbel4_opp; exact hbel4_opp
    · exact hbel4_s
  have hbel4F : ∀ x : ℕ, 1 ≤ x → x ≤ base → pt false x ∈ walk n4 := by
    cases s
    · exact hbel4_s
    · simp only [Bool.not_true] at hbel4_opp; exact hbel4_opp
  have hwin4_s : ∀ j : ℕ, j ≤ W2 → (pt s (base + j) ∈ walk n4 ↔ m_s_end.testBit j = true) := by
    intro j hjW
    rw [hmem4_s_iff (base + j) (by omega)]; exact hwin_s j hjW
  have hwin4_opp : ∀ j : ℕ, j ≤ W2 → (pt (!s) (base + j) ∈ walk n4 ↔ m_opp.testBit j = true) := by
    intro j hjW
    rw [hmem4_opp_iff (base + j) (by omega)]
    simp only [m_opp, Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le, Bool.or_eq_true, testBit_cleanBits0]
    constructor
    · rintro (hR4 | hy0eq)
      · left; omega
      · right; have hj_eq : j = y0_off := by omega
        subst hj_eq; simp
    · rintro (hjR2 | hbit)
      · left; omega
      · right
        have hj_eq : j = y0_off := by
          by_contra hne
          by_cases hle : y0_off ≤ j
          · simp [hle, testBit_one_ne_zero (by omega : j - y0_off ≠ 0)] at hbit
          · simp [hle] at hbit
        omega
  have hwin4T : ∀ j : ℕ, j ≤ W2 → (pt true (base + j) ∈ walk n4 ↔ mT.testBit j = true) := by
    cases s
    · simp only [mT, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.not_false] at hwin4_opp; exact hwin4_opp
    · simp only [mT, ↓reduceIte]; exact hwin4_s
  have hwin4F : ∀ j : ℕ, j ≤ W2 → (pt false (base + j) ∈ walk n4 ↔ mF.testBit j = true) := by
    cases s
    · simp only [mF, Bool.false_eq_true, ↓reduceIte]; exact hwin4_s
    · simp only [mF, ↓reduceIte]; simp only [Bool.not_true] at hwin4_opp; exact hwin4_opp
  have habv4_s : ∀ x : ℕ, base + W2 < x → pt s x ∉ walk n4 := by
    intro x hxW
    rw [hmem4_s_iff x (by omega)]; apply habv_s x; have : W2 = 28 := rfl; omega
  have habv4_opp : ∀ x : ℕ, base + W2 < x → pt (!s) x ∉ walk n4 := by
    intro x hxW
    rw [hmem4_opp_iff x (by omega)]
    rintro (h1 | h2) <;> have : W2 = 28 := rfl <;> omega
  have habv4T : ∀ x : ℕ, base + W2 < x → pt true x ∉ walk n4 := by
    cases s
    · simp only [Bool.not_false] at habv4_opp; exact habv4_opp
    · exact habv4_s
  have habv4F : ∀ x : ℕ, base + W2 < x → pt false x ∉ walk n4 := by
    cases s
    · exact habv4_s
    · simp only [Bool.not_true] at habv4_opp; exact habv4_opp
  exact ⟨n4 + steps5, simTwoP5_sound hk 30 n4 (!s) (R2_off - st4) mT mF
    steps5 s_fin P_off st5 L_off mask5 hcurW hz4 hlast4' hbel4T hbel4F hwin4T hwin4F habv4T habv4F hp5⟩

lemma epoch_step {k n : ℕ} (hk : 29 ≤ k) (hg : Good k n) : ∃ n', Good (k + 1) n' := by
  obtain ⟨s, L_pas, mask, n2, r_idx, st1, steps2, y0_off, m_s_end,
    hL1, hL2, hmask, hr_idx, hst1, hy0_10, hy0_14, hz2, hlast2, hp2,
    _, hbit_hi, hbel_s, habv_s, hwin_s, hside_opp2, habv_opp2⟩ := epoch_phase12 hk hg
  exact epoch_phase45 hk hL1 hL2 hmask hr_idx hst1 hy0_10 hy0_14 hz2 hlast2 hp2
    hbit_hi hbel_s habv_s hwin_s hside_opp2 habv_opp2

lemma good_forall_aux : ∀ d : ℕ, ∃ n : ℕ, Good (29 + d) n
  | 0 => ⟨854, good_base⟩
  | d + 1 => by
    obtain ⟨n, hg⟩ := good_forall_aux d
    obtain ⟨n', hg'⟩ := epoch_step (by omega : 29 ≤ 29 + d) hg
    simpa [Nat.add_assoc] using ⟨n', hg'⟩

lemma good_forall (k : ℕ) (hk : 29 ≤ k) : ∃ n : ℕ, Good k n := by
  obtain ⟨n, hg⟩ := good_forall_aux (k - 29)
  rw [show 29 + (k - 29) = k by omega] at hg
  exact ⟨n, hg⟩

lemma main_proof : ∀ m : ℕ, ∃ n : ℕ, -(m : ℤ) ∈ walk n := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, by simp [walk]⟩
  · set k := max 29 (m + 2)
    have hk29 : 29 ≤ k := le_max_left _ _
    have hm_le_Mk : m ≤ M k - 1 := by
      have hk_ge : m + 2 ≤ k := le_max_right _ _
      have h1 : (m + 2) * (m + 2) ≤ k * k := Nat.mul_le_mul hk_ge hk_ge
      unfold M
      have h2 : 2 * (m + 1) ≤ (m + 2) * (m + 2) := by nlinarith
      omega
    obtain ⟨n, s, P_act, st, L_pas, mask, hP1, _, _, hL1, _, _, _, _, hside_s, hside_opp⟩ :=
      good_forall k hk29
    refine ⟨n, ?_⟩
    have hpt : -(m : ℤ) = pt false m := rfl
    rw [hpt]
    cases s
    · exact (hside_s m hm).2 (by omega)
    · exact (hside_opp m hm).2 (Or.inl (by omega))

end A379874Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a379874.main := A379874Proof.main_proof
