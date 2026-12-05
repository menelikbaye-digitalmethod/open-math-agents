import OMAStatements.S_mo_469713

/-!
# MO 469713: a loopless multigraph with no nonempty 6-regular subgraph

The modular seed uses the exponent-six case of Gao, Geroldinger, Wang and Zeng,
arXiv:2611.24775v3, Section 3 (Lemma 3.1 and the proof of Theorem 1.1).
The graph construction has one forcing path for each row of the modular instance.
Coordinate paths of multiplicity five cancel in the difference of the two vertex
class degree sums. It is therefore enough to rule out a nonempty zero selection
of rows modulo six.
-/

open scoped BigOperators

namespace C6Seed469713


abbrev WRow := (Fin 3 × Fin 5) ⊕ Fin 4
abbrev SeedRow := (Fin 3 × WRow) ⊕ ((Fin 2 × Fin 4) ⊕ ((Fin 3 × Fin 2) ⊕ ((Fin 2 × Fin 2) ⊕ Unit)))
abbrev SeedCol := (Fin 3 × Fin 4) ⊕ (Fin 2 ⊕ Unit)

def wEntry (r : WRow) (c : Fin 4) : ℕ :=
  match r with
  | .inl (j, p) => if c.val = 3 then (if 2 ≤ p.val then 1 else 0)
    else if c.val = j.val then 1 else 0
  | .inr p => if p.val = 3 then (if c.val = 3 then 4 else 1)
    else if c.val = 3 then 1 else 0

def leafEntry (l : Fin 2) (c : Fin 4) : ℕ :=
  if c.val = 3 ∨ c.val = l.val then 5 else if c.val = l.val + 1 then 1 else 0

def up (i : Fin 2) : Fin 3 := ⟨i.val, by have := i.isLt; omega⟩

def seedEntry (r : SeedRow) (c : SeedCol) : ℕ :=
  match r, c with
  | .inl (i, w), .inl (j, t) => if i = j then wEntry w t else 0
  | .inr (.inl (i, _)), .inr (.inl j) => if i = j then 1 else 0
  | .inr (.inr (.inl (i, l))), .inl (j, t) => if i = j then leafEntry l t else 0
  | .inr (.inr (.inl (i, _))), .inr (.inl j) => if i = up j then 3 else 0
  | .inr (.inr (.inl _)), .inr (.inr _) => 1
  | .inr (.inr (.inr (.inl (i, _)))), .inr (.inl j) => if i = j then 2 else 0
  | .inr (.inr (.inr (.inl _))), .inr (.inr _) => 1
  | .inr (.inr (.inr (.inr _))), .inl (_, t) => if t.val = 3 then 5 else 0
  | .inr (.inr (.inr (.inr _))), .inr (.inl _) => 5
  | .inr (.inr (.inr (.inr _))), .inr (.inr _) => 1
  | _, _ => 0

theorem row_size : Fintype.card SeedRow = 76 := by decide
theorem col_size : Fintype.card SeedCol = 15 := by decide

def aCount (w : WRow → ℕ) (j : Fin 3) : ℕ := w (.inl (j, 0)) + w (.inl (j, 1))
def bCount (w : WRow → ℕ) (j : Fin 3) : ℕ := w (.inl (j, 2)) + w (.inl (j, 3)) + w (.inl (j, 4))
def fCount (w : WRow → ℕ) : ℕ := w (.inr 0) + w (.inr 1) + w (.inr 2)
def zCount (w : WRow → ℕ) : ℕ := w (.inr 3)

theorem aCount_le (w : WRow → ℕ) (h : ∀ i, w i ≤ 1) (j : Fin 3) :
    aCount w j ≤ 2 := by
  have h0 := h (.inl (j, 0))
  have h1 := h (.inl (j, 1))
  unfold aCount
  omega

theorem bCount_le (w : WRow → ℕ) (h : ∀ i, w i ≤ 1) (j : Fin 3) :
    bCount w j ≤ 3 := by
  have h0 := h (.inl (j, 2))
  have h1 := h (.inl (j, 3))
  have h2 := h (.inl (j, 4))
  unfold bCount
  omega

theorem fCount_le (w : WRow → ℕ) (h : ∀ i, w i ≤ 1) : fCount w ≤ 3 := by
  have h0 := h (.inr 0)
  have h1 := h (.inr 1)
  have h2 := h (.inr 2)
  unfold fCount
  omega

theorem wsum_zero (w : WRow → ℕ)
    (hz : zCount w = 0) (hf : fCount w = 0)
    (ha : ∀ i, aCount w i = 0) (hb : ∀ i, bCount w i = 0) : ∀ r, w r = 0 := by
  intro r
  rcases r with ⟨i, j⟩ | j
  · have h₁ := ha i
    have h₂ := hb i
    unfold aCount at h₁
    unfold bCount at h₂
    fin_cases j <;> first
    | (change w (.inl (i, 0)) = 0; omega)
    | (change w (.inl (i, 1)) = 0; omega)
    | (change w (.inl (i, 2)) = 0; omega)
    | (change w (.inl (i, 3)) = 0; omega)
    | (change w (.inl (i, 4)) = 0; omega)
  · unfold fCount at hf
    unfold zCount at hz
    fin_cases j <;> first
    | (change w (.inr 0) = 0; omega)
    | (change w (.inr 1) = 0; omega)
    | (change w (.inr 2) = 0; omega)
    | (change w (.inr 3) = 0; omega)

theorem wCoord0 (w : WRow → ℕ) :
    ∑ r : WRow, w r * wEntry r 0 = zCount w + aCount w 0 + bCount w 0 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, wEntry,
    zCount, aCount, bCount]
  omega

theorem wCoord1 (w : WRow → ℕ) :
    ∑ r : WRow, w r * wEntry r 1 = zCount w + aCount w 1 + bCount w 1 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, wEntry,
    zCount, aCount, bCount]
  omega

theorem wCoord2 (w : WRow → ℕ) :
    ∑ r : WRow, w r * wEntry r 2 = zCount w + aCount w 2 + bCount w 2 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, wEntry,
    zCount, aCount, bCount]
  omega

theorem wCoord3 (w : WRow → ℕ) :
    ∑ r : WRow, w r * wEntry r 3 =
      4 * zCount w + bCount w 0 + bCount w 1 + bCount w 2 + fCount w := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, wEntry,
    zCount, fCount, bCount]
  omega

theorem unmod (t r : ℕ) (ht : t ≤ 5) (_hr : r ≤ 7) (h : (t+r) % 6 = 0) :
    t = (6-r%6)%6 := by omega

set_option maxHeartbeats 1000000 in
theorem w_core (w : WRow → ℕ) (hw : ∀ r, w r ≤ 1)
    (x l₀ l₁ : ℕ) (hx : x ≤ 1) (hl₀ : l₀ ≤ 1) (hl₁ : l₁ ≤ 1)
    (h₀ : (zCount w + aCount w 0 + bCount w 0 + 5*l₀) % 6 = 0)
    (h₁ : (zCount w + aCount w 1 + bCount w 1 + l₀ + 5*l₁) % 6 = 0)
    (h₂ : (zCount w + aCount w 2 + bCount w 2 + l₁) % 6 = 0)
    (h₃ : (4*zCount w + bCount w 0 + bCount w 1 + bCount w 2 + fCount w +
      5*(x+l₀+l₁)) % 6 = 0) :
    x+l₀+l₁ ≠ 2 ∧ (x+l₀+l₁ = 0 → ∀ r, w r = 0) := by
  have hz : zCount w ≤ 1 := hw (.inr 3)
  have hf := fCount_le w hw
  have ha₀ := aCount_le w hw 0
  have ha₁ := aCount_le w hw 1
  have ha₂ := aCount_le w hw 2
  have hb₀ := bCount_le w hw 0
  have hb₁ := bCount_le w hw 1
  have hb₂ := bCount_le w hw 2
  have zz : zCount w = 0 ∨ zCount w = 1 := by omega
  have rr₀ := unmod (aCount w 0+bCount w 0) (zCount w+5*l₀)
    (by omega) (by omega) (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h₀)
  have rr₁ := unmod (aCount w 1+bCount w 1) (zCount w+l₀+5*l₁)
    (by omega) (by omega) (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h₁)
  have rr₂ := unmod (aCount w 2+bCount w 2) (zCount w+l₁)
    (by omega) (by omega) (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h₂)
  clear h₀ h₁ h₂
  constructor
  · intro hh
    have hp : (l₀=0 ∧ l₁=1) ∨ (l₀=1 ∧ l₁=0) ∨ (l₀=1 ∧ l₁=1) := by omega
    rcases zz with zz | zz <;>
      rcases hp with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;>
      simp [zz,p,q] at rr₀ rr₁ rr₂ h₃ <;> omega
  · intro hh
    have h₀ : l₀ = 0 := by omega
    have h₁ : l₁ = 0 := by omega
    have hzs : zCount w = 0 := by
      rcases zz with zz | zz
      · exact zz
      · simp [zz,h₀,h₁] at rr₀ rr₁ rr₂ h₃
        omega
    simp [hzs,h₀,h₁] at rr₀ rr₁ rr₂ h₃
    apply wsum_zero w hzs (by omega)
    · intro i
      fin_cases i <;> first
      | (change aCount w 0 = 0; omega)
      | (change aCount w 1 = 0; omega)
      | (change aCount w 2 = 0; omega)
    · intro i
      fin_cases i <;> first
      | (change bCount w 0 = 0; omega)
      | (change bCount w 1 = 0; omega)
      | (change bCount w 2 = 0; omega)

theorem extras (x a b f : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hf : f ≤ 4)
    (hW : x+b ≠ 2) (hF : (f + 5*x + 3*b + 2*a) % 6 = 0) :
    (x = 0 → a+b ≤ 2) ∧ (x = 1 → (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2)) := by
  constructor
  · intro hx
    by_contra! hh
    have ba : b = 1 ∧ a = 2 := by omega
    omega
  · intro hx
    have hb' : b = 0 ∨ b = 2 := by omega
    refine ⟨?_, hb'⟩
    rcases hb' with hb' | hb' <;> omega

set_option maxHeartbeats 1000000 in
theorem all_counts_zero (x a₀ a₁ b₀ b₁ b₂ f₀ f₁ : ℕ)
    (hx : x ≤ 1) (ha₀ : a₀ ≤ 2) (ha₁ : a₁ ≤ 2)
    (hb₀ : b₀ ≤ 2) (hb₁ : b₁ ≤ 2) (hb₂ : b₂ ≤ 2)
    (hf₀ : f₀ ≤ 4) (hf₁ : f₁ ≤ 4)
    (hw₀ : x+b₀ ≠ 2) (hw₁ : x+b₁ ≠ 2) (hw₂ : x+b₂ ≠ 2)
    (hF₀ : (f₀+5*x+3*b₀+2*a₀) % 6 = 0)
    (hF₁ : (f₁+5*x+3*b₁+2*a₁) % 6 = 0)
    (hU : (x+a₀+a₁+b₀+b₁+b₂) % 6 = 0) :
    x+a₀+a₁+b₀+b₁+b₂+f₀+f₁ = 0 := by
  obtain ⟨h₀,h₀'⟩ := extras x a₀ b₀ f₀ ha₀ hb₀ hf₀ hw₀ hF₀
  obtain ⟨h₁,h₁'⟩ := extras x a₁ b₁ f₁ ha₁ hb₁ hf₁ hw₁ hF₁
  by_cases hx0 : x = 0
  · have hx₀ := h₀ hx0
    have hx₁ := h₁ hx0
    have hb₂' : b₂ ≤ 1 := by omega
    have ht : x+a₀+a₁+b₀+b₁+b₂ = 0 := by omega
    have ea₀ : a₀ = 0 := by omega
    have ea₁ : a₁ = 0 := by omega
    have eb₀ : b₀ = 0 := by omega
    have eb₁ : b₁ = 0 := by omega
    simp [hx0,ea₀,ea₁,eb₀,eb₁] at hF₀ hF₁
    have ef₀ : f₀ = 0 := by omega
    have ef₁ : f₁ = 0 := by omega
    omega
  · have hx1 : x = 1 := by omega
    obtain ⟨a0,b0⟩ := h₀' hx1
    obtain ⟨a1,b1⟩ := h₁' hx1
    have hb₂' : b₂ = 0 ∨ b₂ = 2 := by omega
    have ha₀' : a₀ % 2 = 0 := by omega
    have ha₁' : a₁ % 2 = 0 := by omega
    have hb₀' : b₀ % 2 = 0 := by omega
    have hb₁' : b₁ % 2 = 0 := by omega
    have hb₂'' : b₂ % 2 = 0 := by omega
    omega



theorem sum_pick {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (a : A) (f : A → B → ℕ) :
    (∑ i, ∑ j, if i = a then f i j else 0) = ∑ j, f a j := by
  calc
    _ = ∑ i, if i = a then (∑ j, f i j) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = a <;> simp [h]
    _ = _ := by simp

theorem sum_pick_left {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (a : A) (f : A → B → ℕ) :
    (∑ i, ∑ j, if a = i then f i j else 0) = ∑ j, f a j := by
  calc
    _ = ∑ i, if a = i then (∑ j, f i j) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : a = i <;> simp [h]
    _ = _ := by simp

def pre (m : SeedRow → ℕ) (g : Fin 3) (r : WRow) := m (.inl (g, r))
def center (m : SeedRow → ℕ) := m (.inr (.inr (.inr (.inr PUnit.unit))))
def spike (m : SeedRow → ℕ) (g : Fin 3) (l : Fin 2) := m (.inr (.inr (.inl (g, l))))
def extra (m : SeedRow → ℕ) (g : Fin 2) (l : Fin 2) := m (.inr (.inr (.inr (.inl (g, l)))))
def filler (m : SeedRow → ℕ) (g : Fin 2) (l : Fin 4) := m (.inr (.inl (g,l)))

def sc (m : SeedRow → ℕ) (g : Fin 3) := spike m g 0 + spike m g 1
def ec (m : SeedRow → ℕ) (g : Fin 2) := extra m g 0 + extra m g 1
def fc (m : SeedRow → ℕ) (g : Fin 2) :=
  filler m g 0 + filler m g 1 + filler m g 2 + filler m g 3

theorem colP (m : SeedRow → ℕ) (g : Fin 3) (j : Fin 4) :
    ∑ r : SeedRow, m r * seedEntry r (.inl (g, j)) =
      (∑ r : WRow, pre m g r * wEntry r j) +
      (∑ l : Fin 2, spike m g l * leafEntry l j) +
      center m * (if j.val = 3 then 5 else 0) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, seedEntry, mul_ite,
    pre, spike, center, Nat.add_assoc]

theorem colP0 (m : SeedRow → ℕ) (g : Fin 3) :
    ∑ r : SeedRow, m r * seedEntry r (.inl (g, 0)) =
      zCount (pre m g) + aCount (pre m g) 0 + bCount (pre m g) 0 + 5*spike m g 0 := by
  rw [colP, wCoord0]
  simp [Fin.sum_univ_two, leafEntry, Nat.mul_comm]

theorem colP1 (m : SeedRow → ℕ) (g : Fin 3) :
    ∑ r : SeedRow, m r * seedEntry r (.inl (g, 1)) =
      zCount (pre m g) + aCount (pre m g) 1 + bCount (pre m g) 1 +
        spike m g 0 + 5*spike m g 1 := by
  rw [colP, wCoord1]
  simp [Fin.sum_univ_two, leafEntry, Nat.mul_comm, Nat.add_assoc]

theorem colP2 (m : SeedRow → ℕ) (g : Fin 3) :
    ∑ r : SeedRow, m r * seedEntry r (.inl (g, 2)) =
      zCount (pre m g) + aCount (pre m g) 2 + bCount (pre m g) 2 + spike m g 1 := by
  rw [colP, wCoord2]
  simp [Fin.sum_univ_two, leafEntry]

theorem colP3 (m : SeedRow → ℕ) (g : Fin 3) :
    ∑ r : SeedRow, m r * seedEntry r (.inl (g, 3)) =
      4*zCount (pre m g) + bCount (pre m g) 0 + bCount (pre m g) 1 + bCount (pre m g) 2 +
        fCount (pre m g) + 5*(center m+spike m g 0+spike m g 1) := by
  rw [colP, wCoord3]
  simp [Fin.sum_univ_two, leafEntry]
  omega

theorem colF (m : SeedRow → ℕ) (g : Fin 2) :
    ∑ r : SeedRow, m r * seedEntry r (.inr (.inl g)) =
      fc m g + 5*center m + 3*sc m (up g) + 2*ec m g := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, seedEntry, mul_ite, mul_zero,
    mul_one, Finset.sum_const_zero, zero_add, Fintype.sum_unique]
  simp only [sum_pick]
  simp [Fin.sum_univ_succ, fc, sc, ec, filler, spike, extra, center]
  omega

theorem colU (m : SeedRow → ℕ) :
    ∑ r : SeedRow, m r * seedEntry r (.inr (.inr ())) =
      center m + ec m 0 + ec m 1 + sc m 0 + sc m 1 + sc m 2 := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, seedEntry, Fin.sum_univ_succ,
    sc, ec, spike, extra, center]
  omega

theorem ec_le (m : SeedRow → ℕ) (h : ∀ r, m r ≤ 1) (g : Fin 2) : ec m g ≤ 2 := by
  have h₀ := h (.inr (.inr (.inr (.inl (g, 0)))))
  have h₁ := h (.inr (.inr (.inr (.inl (g, 1)))))
  unfold ec extra
  omega

theorem sc_le (m : SeedRow → ℕ) (h : ∀ r, m r ≤ 1) (g : Fin 3) : sc m g ≤ 2 := by
  have h₀ := h (.inr (.inr (.inl (g, 0))))
  have h₁ := h (.inr (.inr (.inl (g, 1))))
  unfold sc spike
  omega

theorem fc_le (m : SeedRow → ℕ) (h : ∀ r, m r ≤ 1) (g : Fin 2) : fc m g ≤ 4 := by
  have h₀ := h (.inr (.inl (g, 0)))
  have h₁ := h (.inr (.inl (g, 1)))
  have h₂ := h (.inr (.inl (g, 2)))
  have h₃ := h (.inr (.inl (g, 3)))
  unfold fc filler
  omega

theorem seed_zero (m : SeedRow → ℕ) (hb : ∀ r, m r ≤ 1)
    (hz : ∀ j : SeedCol, 6 ∣ ∑ r : SeedRow, m r * seedEntry r j) :
    ∀ r, m r = 0 := by
  have hp (j : SeedCol) := Nat.dvd_iff_mod_eq_zero.mp (hz j)
  have hc : center m ≤ 1 := hb _
  have hs (i : Fin 3) (j : Fin 2) : spike m i j ≤ 1 := hb _
  have hw (i : Fin 3) :
      center m + spike m i 0 + spike m i 1 ≠ 2 ∧
      (center m + spike m i 0 + spike m i 1 = 0 → ∀ r, pre m i r = 0) := by
    apply w_core (pre m i) (fun r => hb (.inl (i,r))) (center m) (spike m i 0) (spike m i 1)
      hc (hs i 0) (hs i 1)
    · rw [← colP0]; exact hp _
    · rw [← colP1]; exact hp _
    · rw [← colP2]; exact hp _
    · rw [← colP3]; exact hp _
  have hw' (i : Fin 3) : center m + sc m i ≠ 2 := by
    have hh := (hw i).1
    unfold sc
    omega
  have F0 := hp (.inr (.inl 0))
  have F1 := hp (.inr (.inl 1))
  have U := hp (.inr (.inr ()))
  rw [colF] at F0 F1
  change (fc m 0 + 5*center m + 3*sc m 0 + 2*ec m 0) % 6 = 0 at F0
  change (fc m 1 + 5*center m + 3*sc m 1 + 2*ec m 1) % 6 = 0 at F1
  rw [colU] at U
  have total := all_counts_zero (center m) (ec m 0) (ec m 1)
    (sc m 0) (sc m 1) (sc m 2) (fc m 0) (fc m 1)
    hc (ec_le m hb 0) (ec_le m hb 1) (sc_le m hb 0) (sc_le m hb 1) (sc_le m hb 2)
    (fc_le m hb 0) (fc_le m hb 1) (hw' _) (hw' _) (hw' _) F0 F1 U
  clear F0 F1 U
  have cz : center m = 0 := by omega
  have sz₀ : sc m 0 = 0 := by omega
  have sz₁ : sc m 1 = 0 := by omega
  have sz₂ : sc m 2 = 0 := by omega
  have sz (i : Fin 3) : sc m i = 0 := by
    fin_cases i <;> first | exact sz₀ | exact sz₁ | exact sz₂
  have ez₀ : ec m 0 = 0 := by omega
  have ez₁ : ec m 1 = 0 := by omega
  have ez (i : Fin 2) : ec m i = 0 := by
    fin_cases i <;> first | exact ez₀ | exact ez₁
  have fz₀ : fc m 0 = 0 := by omega
  have fz₁ : fc m 1 = 0 := by omega
  have fz (i : Fin 2) : fc m i = 0 := by
    fin_cases i <;> first | exact fz₀ | exact fz₁
  intro r
  rcases r with ⟨g,w⟩ | (⟨g,l⟩ | (⟨g,l⟩ | (⟨g,l⟩ | ⟨⟩)))
  · have hh := sz g
    unfold sc at hh
    exact (hw g).2 (by omega) w
  · have hh := fz g
    unfold fc at hh
    fin_cases l <;> first
    | (change filler m g 0 = 0; omega)
    | (change filler m g 1 = 0; omega)
    | (change filler m g 2 = 0; omega)
    | (change filler m g 3 = 0; omega)
  · have hh := sz g
    unfold sc at hh
    fin_cases l <;> first
    | (change spike m g 0 = 0; omega)
    | (change spike m g 1 = 0; omega)
  · have hh := ez g
    unfold ec at hh
    fin_cases l <;> first
    | (change extra m g 0 = 0; omega)
    | (change extra m g 1 = 0; omega)
  · exact cz

theorem seed_mass (r : SeedRow) : ∑ j, seedEntry r j ≤ 26 := by
  rcases r with ⟨g,w⟩ | (⟨g,_⟩ | (⟨g,l⟩ | (⟨g,_⟩ | ⟨⟩)))
  · have hw (t : Fin 4) : wEntry w t ≤ 4 := by
      rcases w with ⟨i,p⟩ | p <;> simp only [wEntry] <;> split <;> split <;> decide
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, seedEntry, Finset.sum_const_zero,
      add_zero, sum_pick_left]
    have h₀ := hw 0
    have h₁ := hw 1
    have h₂ := hw 2
    have h₃ := hw 3
    simp [Fin.sum_univ_succ]
    omega
  · simp [Fintype.sum_sum_type, seedEntry]
  · have hl : l = 0 ∨ l = 1 := by
      fin_cases l
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hL : (∑ t : Fin 4, leafEntry l t) ≤ 11 := by
      rcases hl with rfl | rfl <;> decide
    have hF : (∑ j : Fin 2, if g = up j then 3 else 0) ≤ 6 := by
      rw [Fin.sum_univ_two]
      split <;> split <;> decide
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, seedEntry, Fintype.sum_unique, sum_pick_left]
    omega
  · simp [Fintype.sum_sum_type, seedEntry]
  · simp [Fintype.sum_sum_type, Fintype.sum_prod_type, seedEntry, Fin.sum_univ_succ]

abbrev AllRows := Fin 6 × SeedRow
abbrev AllCols := (Fin 6 × SeedCol) ⊕ Unit

def bigEntry (r : AllRows) (c : AllCols) : ℕ :=
  match c with
  | .inl (g,j) => if g = r.1 then seedEntry r.2 j else 0
  | .inr _ => 26 - ∑ j, seedEntry r.2 j

theorem big_mass (r : AllRows) : ∑ c, bigEntry r c = 26 := by
  rw [Fintype.sum_sum_type]
  have hl : (∑ p : Fin 6 × SeedCol, bigEntry r (.inl p)) = ∑ j : SeedCol, seedEntry r.2 j := by
    rw [Fintype.sum_prod_type]
    simp only [bigEntry]
    exact sum_pick r.1 (fun _ j => seedEntry r.2 j)
  have hr : (∑ u : Unit, bigEntry r (.inr u)) = 26 - ∑ j : SeedCol, seedEntry r.2 j := by
    simp only [Fintype.sum_unique, bigEntry]
  rw [hl, hr]
  exact Nat.add_sub_of_le (seed_mass _)

theorem big_proj (m : AllRows → ℕ) (g : Fin 6) (j : SeedCol) :
    ∑ r, m r * bigEntry r (.inl (g,j)) = ∑ r : SeedRow, m (g,r) * seedEntry r j := by
  simp only [Fintype.sum_prod_type, bigEntry, mul_ite, mul_zero, sum_pick_left]

theorem big_zero (m : AllRows → ℕ) (hb : ∀ r, m r ≤ 1)
    (hz : ∀ j : AllCols, 6 ∣ ∑ r : AllRows, m r * bigEntry r j) :
    ∀ r, m r = 0 := by
  intro r
  apply seed_zero (fun p => m (r.1,p)) (fun p => hb (r.1,p)) _ r.2
  intro c
  rw [← big_proj]
  exact hz (.inl (r.1,c))

noncomputable def enumRows : AllRows ≃ Fin 456 :=
  Fintype.equivFinOfCardEq (by simp [AllRows, row_size])

noncomputable def enumCols : AllCols ≃ Fin 91 :=
  Fintype.equivFinOfCardEq (by simp [AllCols, col_size])

noncomputable def finalEntry (r : Fin 456) (c : Fin 91) : ℕ :=
  bigEntry (enumRows.symm r) (enumCols.symm c)

theorem final_mass (r : Fin 456) : ∑ c, finalEntry r c = 26 := by
  change ∑ c, (bigEntry (enumRows.symm r)) (enumCols.symm c) = 26
  rw [enumCols.symm.sum_comp]
  exact big_mass _

theorem final_zero (s : Finset (Fin 456))
    (hz : ∀ c : Fin 91, 6 ∣ ∑ r ∈ s, finalEntry r c) : s = ∅ := by
  classical
  let m (r : AllRows) : ℕ := if enumRows r ∈ s then 1 else 0
  have hb (r) : m r ≤ 1 := by
    unfold m
    split <;> omega
  have hbig (c : AllCols) : 6 ∣ ∑ r : AllRows, m r * bigEntry r c := by
    let f (i : Fin 456) : ℕ := if i ∈ s then finalEntry i (enumCols c) else 0
    have heq : (∑ r : AllRows, m r * bigEntry r c) = ∑ i, f i := by
      apply Fintype.sum_equiv enumRows
      intro r
      simp [m, f, finalEntry, ite_mul]
    have hfilter : (Finset.univ.filter (fun i : Fin 456 => i ∈ s)) = s := by
      ext i
      simp
    rw [heq]
    unfold f
    rw [← Finset.sum_filter, hfilter]
    exact hz (enumCols c)
  have hall := big_zero m hb hbig
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have he := hall (enumRows.symm i)
  simp [m, hi] at he


end C6Seed469713

open scoped BigOperators

namespace SixReg

structure Net (V E : Type) where
  src : E → V
  dst : E → V
  loopfree : ∀ e, src e ≠ dst e
  simple : ∀ e f, (src e = src f ∧ dst e = dst f) ∨
    (src e = dst f ∧ dst e = src f) → e = f

section Network
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Net V E)

def joins (e : E) (x y : V) : Prop :=
  (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)

noncomputable def adj (w : E → ℕ) (x y : V) : ℕ :=
  ∑ e, if (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)
    then w e else 0

def deg (M : V → V → ℕ) (x : V) : ℕ := ∑ y, M x y

omit [Fintype V] in
lemma adj_symm (w : E → ℕ) (x y : V) : adj G w x y = adj G w y x := by
  simp only [adj, or_comm]

omit [Fintype V] in
lemma adj_diag (w : E → ℕ) (x : V) : adj G w x x = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  have h : ¬ (G.src e = x ∧ G.dst e = x) := fun h => G.loopfree e (h.1.trans h.2.symm)
  simp [h]

omit [Fintype V] in
lemma adj_at (w : E → ℕ) (e : E) : adj G w (G.src e) (G.dst e) = w e := by
  classical
  unfold adj
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp
  · intro f _ hfe
    exact if_neg (fun h => hfe (G.simple f e h))

omit [Fintype V] in
lemma adj_zero (w : E → ℕ) (x y : V) (h : ¬ ∃ e, joins G e x y) :
    adj G w x y = 0 := by
  unfold adj
  apply Finset.sum_eq_zero
  intro e _
  exact if_neg (fun he => h ⟨e, he⟩)

omit [Fintype V] in
lemma adj_le (u w : E → ℕ) (h : ∀ e, u e ≤ w e) (x y : V) :
    adj G u x y ≤ adj G w x y := by
  apply Finset.sum_le_sum
  intro e _
  split <;> simp [h]

omit [Fintype V] in
lemma lift_weights (w : E → ℕ) (m : V → V → ℕ)
    (hs : ∀ x y, m x y = m y x) (hl : ∀ x y, m x y ≤ adj G w x y) :
    ∃ u : E → ℕ, (∀ e, u e ≤ w e) ∧ m = adj G u := by
  classical
  let u : E → ℕ := fun e => m (G.src e) (G.dst e)
  refine ⟨u, ?_, ?_⟩
  · intro e
    simpa [u, adj_at] using hl (G.src e) (G.dst e)
  · funext x y
    by_cases h : ∃ e, joins G e x y
    · obtain ⟨e, he⟩ := h
      rcases he with he | he
      · rw [← he.1, ← he.2, adj_at]
      · rw [← he.2, ← he.1, adj_symm G u, adj_at, hs]
    · have hh := hl x y
      rw [adj_zero G w x y h] at hh
      rw [adj_zero G u x y h]
      exact Nat.eq_zero_of_le_zero hh

omit [Fintype V] [Fintype E] in
lemma edge_indicators (w : E → ℕ) (e : E) (x y : V) :
    (if (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)
      then w e else 0) =
    (if G.src e = x ∧ G.dst e = y then w e else 0) +
    (if G.src e = y ∧ G.dst e = x then w e else 0) := by
  by_cases ha : G.src e = x ∧ G.dst e = y
  · have hb : ¬ (G.src e = y ∧ G.dst e = x) :=
      fun h => G.loopfree e (ha.1.trans h.2.symm)
    rw [if_pos (Or.inl ha), if_pos ha, if_neg hb, add_zero]
  · simp [ha]

lemma deg_inc (w : E → ℕ) (x : V) :
    deg (adj G w) x = ∑ e, ((if G.src e = x then w e else 0) +
      (if G.dst e = x then w e else 0)) := by
  classical
  unfold deg adj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [edge_indicators G w e x]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases h : G.src e = x
    · simp only [h, true_and, if_true, Fintype.sum_ite_eq]
    · simp [h]
  · by_cases h : G.dst e = x
    · simp only [h, and_true, if_true, Fintype.sum_ite_eq]
    · simp [h]

lemma sum_deg_on (w : E → ℕ) (P : V → Prop) [DecidablePred P] :
    (∑ x, if P x then deg (adj G w) x else 0) =
      ∑ e, ((if P (G.src e) then w e else 0) +
        (if P (G.dst e) then w e else 0)) := by
  classical
  simp_rw [deg_inc G]
  calc
    _ = ∑ x, ∑ e, ((if P x ∧ G.src e = x then w e else 0) +
          (if P x ∧ G.dst e = x then w e else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : P x <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single_of_mem (G.src e) (Finset.mem_univ _)]
        · simp
        · intro x _ hx
          exact if_neg (fun h => hx h.2.symm)
      · rw [Finset.sum_eq_single_of_mem (G.dst e) (Finset.mem_univ _)]
        · simp
        · intro x _ hx
          exact if_neg (fun h => hx h.2.symm)

lemma sum_deg (w : E → ℕ) :
    (∑ x, deg (adj G w) x) = 2 * ∑ e, w e := by
  have h := sum_deg_on G w (fun _ => True)
  simp only [if_true, Finset.sum_add_distrib] at h
  simpa only [two_mul] using h

lemma selected_row (w u : E → ℕ) (hu : ∀ e, u e ≤ w e) {x : V}
    (heq : deg (adj G u) x = deg (adj G w) x) :
    ∀ y, adj G u x y = adj G w x y := by
  intro y
  apply le_antisymm (adj_le G u w hu x y)
  by_contra hn
  have hlt : adj G u x y < adj G w x y := Nat.lt_of_not_ge hn
  have H := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (fun z _ => adj_le G u w hu x z) ⟨y, Finset.mem_univ y, hlt⟩
  exact (Nat.ne_of_lt H) heq

lemma incident_selected (u : E → ℕ) {x : V} {e : E}
    (h : G.src e = x ∨ G.dst e = x) (hp : 0 < u e) :
    0 < deg (adj G u) x := by
  rw [deg_inc]
  have hh := Finset.single_le_sum
    (fun f (_ : f ∈ (Finset.univ : Finset E)) => Nat.zero_le
      ((if G.src f = x then u f else 0) + (if G.dst f = x then u f else 0)))
    (Finset.mem_univ e)
  rcases h with h | h
  · simp only [h, if_true] at hh
    omega
  · simp only [h, if_true] at hh
    omega

lemma incident_saturated (w u : E → ℕ) (hu : ∀ e, u e ≤ w e)
    {x : V} {e : E} (h : G.src e = x ∨ G.dst e = x)
    (heq : deg (adj G u) x = deg (adj G w) x) : u e = w e := by
  rcases h with h | h
  · simpa only [← h, adj_at] using selected_row G w u hu heq (G.dst e)
  · have hh := selected_row G w u hu heq (G.src e)
    rw [← h] at hh
    simpa only [adj_symm G u (G.dst e) (G.src e),
      adj_symm G w (G.dst e) (G.src e), adj_at] using hh
end Network

end SixReg


open scoped BigOperators

namespace SixReg

abbrev Port (k : ℕ) := (Fin k × Fin 4) ⊕ Fin 2
abbrev Slots (N k : ℕ) := N * (4*k+2)
abbrev Vertex (N R k : ℕ) :=
  (Fin N × Fin k) ⊕ ((Fin R × Fin (Slots N k + 1)) ⊕ (Fin R × Fin (Slots N k)))
abbrev Edge (N R k : ℕ) :=
  (Fin N × Fin (k-1)) ⊕ ((Fin R × Fin (Slots N k) × Fin 2) ⊕ (Fin N × Port k))

def tv {N R k} (i : Fin N) (x : Fin k) : Vertex N R k := .inl (i,x)
def hv {N R k} (j : Fin R) (x : Fin (Slots N k+1)) : Vertex N R k := .inr (.inl (j,x))
def rv {N R k} (j : Fin R) (x : Fin (Slots N k)) : Vertex N R k := .inr (.inr (j,x))

def tEdge {N R k} (i : Fin N) (a : Fin (k-1)) : Edge N R k := .inl (i,a)
def hEdge {N R k} (j : Fin R) (a : Fin (Slots N k)) (b : Fin 2) : Edge N R k :=
  .inr (.inl (j,a,b))
def pEdge {N R k} (i : Fin N) (p : Port k) : Edge N R k := .inr (.inr (i,p))

def first {k : ℕ} (hk : 0 < k) : Fin k := ⟨0,hk⟩
def last {k : ℕ} (hk : 0 < k) : Fin k := ⟨k-1,by omega⟩
def ltNode {k : ℕ} (a : Fin (k-1)) : Fin k := ⟨a.val,by have := a.isLt; omega⟩
def rtNode {k : ℕ} (a : Fin (k-1)) : Fin k := ⟨a.val+1,by have := a.isLt; omega⟩
def holdNode {C : ℕ} (a : Fin C) (b : Fin 2) : Fin (C+1) :=
  ⟨a.val+b.val,by have := a.isLt; have := b.isLt; omega⟩

@[simp] lemma first_val {k} (hk : 0 < k) : (first hk).val = 0 := rfl
@[simp] lemma last_val {k} (hk : 0 < k) : (last hk).val = k-1 := rfl
@[simp] lemma ltNode_val {k} (a : Fin (k-1)) : (ltNode a).val = a.val := rfl
@[simp] lemma rtNode_val {k} (a : Fin (k-1)) : (rtNode a).val = a.val+1 := rfl
@[simp] lemma holdNode_val {C} (a : Fin C) (b : Fin 2) :
    (holdNode a b).val = a.val + b.val := rfl

def host {k : ℕ} (hk : 0 < k) : Port k → Fin k
  | .inl (x,_) => x
  | .inr b => if b.val = 0 then first hk else last hk

noncomputable def slot (N k : ℕ) : (Fin N × Port k) ≃ Fin (Slots N k) :=
  Fintype.equivFinOfCardEq (by simp [Port,Slots,Nat.mul_comm])

noncomputable def portEquiv {N R k : ℕ} (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) (i : Fin N) :
    Port k ≃ (Σ j : Fin R, Fin (v i j)) :=
  Fintype.equivOfCardEq (by simpa [Port,Fintype.card_sigma,Nat.mul_comm] using (hp i).symm)

noncomputable def dest {N R k : ℕ} (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) (i : Fin N) (p : Port k) : Fin R :=
  (portEquiv v hp i p).1

noncomputable def bSrc {N R k : ℕ} (hk : 0 < k) : Edge N R k → Vertex N R k
  | .inl (i,a) => tv i (ltNode a)
  | .inr (.inl (j,a,b)) => hv j (holdNode a b)
  | .inr (.inr (i,p)) => tv i (host hk p)

noncomputable def bDst {N R k : ℕ} (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) : Edge N R k → Vertex N R k
  | .inl (i,a) => tv i (rtNode a)
  | .inr (.inl (j,a,_)) => rv j a
  | .inr (.inr (i,p)) => hv (dest v hp i p) ((slot N k (i,p)).castSucc)

def cap {N R k : ℕ} : Edge N R k → ℕ
  | .inr (.inl _) => 5
  | _ => 1

lemma bLoop {N R k} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) (e : Edge N R k) :
    bSrc hk e ≠ bDst v hp e := by
  rcases e with ⟨i,a⟩ | (⟨j,r,b⟩ | ⟨i,p⟩)
  · simp [bSrc,bDst,tv,Fin.ext_iff]
  · simp [bSrc,bDst,hv,rv]
  · simp [bSrc,bDst,tv,hv]

lemma bSimple {N R k} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) (e f : Edge N R k)
    (h : (bSrc hk e = bSrc hk f ∧ bDst v hp e = bDst v hp f) ∨
      (bSrc hk e = bDst v hp f ∧ bDst v hp e = bSrc hk f)) : e = f := by
  rcases e with ⟨i,a⟩ | (⟨j,r,b⟩ | ⟨i,p⟩) <;>
    rcases f with ⟨i',a'⟩ | (⟨j',r',b'⟩ | ⟨i',p'⟩) <;>
    simp only [bSrc,bDst,tv,hv,rv,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,Prod.mk.injEq, false_and, and_false, or_false] at h ⊢
  · rcases h with h | h
    · have ha : a.val = a'.val := congrArg (fun x : Fin k => x.val) h.1.2
      exact ⟨h.1.1,Fin.ext ha⟩
    · have h1 := congrArg (fun x : Fin k => x.val) h.1.2
      have h2 := congrArg (fun x : Fin k => x.val) h.2.2
      simp only [ltNode_val, rtNode_val] at h1 h2
      omega
  · refine ⟨h.1.1,h.2.2,Fin.ext ?_⟩
    have hh := congrArg (fun x : Fin (Slots N k+1) => x.val) h.1.2
    simp only [holdNode_val,h.2.2] at hh
    omega
  · have hs := congrArg (fun x : Fin (Slots N k+1) => x.val) h.2.2
    have hh : slot N k (i,p) = slot N k (i',p') := Fin.ext hs
    exact Prod.mk.inj ((slot N k).injective hh)

noncomputable def net {N R k} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) : Net (Vertex N R k) (Edge N R k) :=
  ⟨bSrc hk,bDst v hp,bLoop hk v hp,fun e f => bSimple hk v hp e f⟩

lemma card_vertex (N R k : ℕ) :
    Fintype.card (Vertex N R k) = N*k + R*(Slots N k+1) + R*Slots N k := by
  simp [Vertex, Nat.add_assoc]

lemma sum_cap (N R k : ℕ) :
    (∑ e : Edge N R k, cap e) =
      N*(k-1) + R*(Slots N k)*2*5 + N*(4*k+2) := by
  simp [Edge,cap,Fintype.sum_sum_type,Port,
    Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc,Nat.add_assoc]

lemma degree_total {N R k : ℕ} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
    (hp : ∀ i, ∑ j, v i j = 4*k+2) (hD : 5*R < N) :
    10 * Fintype.card (Vertex N R k) <
      ∑ x, deg (adj (net hk v hp) cap) x := by
  rw [sum_deg, sum_cap, card_vertex]
  have hnk : N * (k - 1) + N = N*k := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hport : N*(4*k+2) = 4*(N*k) + 2*N := by
    simp [Nat.mul_add,Nat.mul_comm,Nat.mul_assoc]
  have hr : R*(Slots N k+1) = R*Slots N k + R := by simp [Nat.mul_add]
  rw [hport, hr]
  omega

end SixReg


open scoped BigOperators

namespace SixReg

section SumHelpers
variable {α β : Type} [Fintype α] [DecidableEq α]

lemma sum_cond_fin {n : ℕ} (x : ℕ) :
    (∑ y : Fin n, if y.val = x then (1 : ℕ) else 0) = if x < n then 1 else 0 := by
  by_cases hx : x < n
  · rw [if_pos hx, Finset.sum_eq_single_of_mem ⟨x,hx⟩ (Finset.mem_univ _)]
    · simp
    · intro y _ hy
      exact if_neg (fun h => hy (Fin.ext h))
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro y _
    by_cases he : y.val = x
    · exact False.elim (hx (by simpa only [he] using y.isLt))
    · exact if_neg he

omit [DecidableEq α] in
lemma sum_ite_le_of_inj (f : α → β) (hi : Function.Injective f) [DecidableEq β]
    (Q : α → Prop) [DecidablePred Q] (y : β) (k : ℕ) :
    (∑ a, if f a = y ∧ Q a then k else 0) ≤ k := by
  classical
  by_cases h : ∃ a, f a = y
  · obtain ⟨a,ha⟩ := h
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · by_cases hQ : Q a <;> simp [ha,hQ]
    · intro b _ hab
      exact if_neg (fun h => hab (hi (h.1.trans ha.symm)))
  · have hzero : (∑ a, if f a = y ∧ Q a then k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      exact if_neg (fun ha => h ⟨a,ha.1⟩)
    exact hzero.le.trans (Nat.zero_le _)
end SumHelpers

lemma sum_pick2 {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (i : α) (f : α → β → ℕ) :
    (∑ a, ∑ b, if a=i then f a b else 0) = ∑ b, f i b := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro a _ ha
    simp [ha]

lemma sum_pick3 {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]
    (i : α) (f : α → β → γ → ℕ) :
    (∑ a, ∑ b, ∑ c, if a=i then f a b c else 0) = ∑ b, ∑ c, f i b c := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro a _ ha
    simp [ha]

section Degrees
variable {N R k : ℕ} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
variable (hP : ∀ i, ∑ j, v i j = 4*k+2)

lemma sum_host (x : Fin k) :
    (∑ p : Port k, if host hk p = x then (1 : ℕ) else 0) =
      4 + (if first hk = x then 1 else 0) + (if last hk = x then 1 else 0) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  have H : (∑ a : Fin k, ∑ _ : Fin 4, if a=x then (1 : ℕ) else 0) = 4 := by
    rw [Finset.sum_comm]
    simp
  change (∑ a : Fin k, ∑ _ : Fin 4, if a=x then (1 : ℕ) else 0) +
    ((if first hk=x then 1 else 0) + (if last hk=x then 1 else 0)) = _
  rw [H, Nat.add_assoc]

lemma sum_left_term (x : Fin k) :
    (∑ a : Fin (k-1), if ltNode a=x then (1 : ℕ) else 0) =
      if last hk=x then 0 else 1 := by
  simp only [Fin.ext_iff,ltNode_val,last_val,sum_cond_fin]
  have hx := x.isLt
  split <;> split <;> omega

lemma sum_right_term (x : Fin k) :
    (∑ a : Fin (k-1), if rtNode a=x then (1 : ℕ) else 0) =
      if first hk=x then 0 else 1 := by
  have hx := x.isLt
  by_cases h : x.val=0
  · have hh : first hk=x := Fin.ext h.symm
    rw [if_pos hh]
    apply Finset.sum_eq_zero
    intro a _
    exact if_neg (fun ha => by have hh := congrArg Fin.val ha; simp at hh; omega)
  · have hh : first hk≠x := fun he => h (congrArg Fin.val he).symm
    rw [if_neg hh]
    let b : Fin (k-1) := ⟨x.val-1,by omega⟩
    have hb : rtNode b=x := Fin.ext (by simp [b]; omega)
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp [hb]
    · intro a _ hab
      exact if_neg (fun ha => hab (Fin.ext (by
        have hs := congrArg Fin.val ha
        simp [b] at hs ⊢
        omega)))

lemma term_deg_rhs (u : Edge N R k → ℕ) (i : Fin N) (x : Fin k) :
    deg (adj (net hk v hP) u) (tv i x) =
       (∑ a : Fin (k-1), if ltNode a=x then u (tEdge i a) else 0) +
       (∑ a : Fin (k-1), if rtNode a=x then u (tEdge i a) else 0) +
       ∑ p : Port k, if host hk p=x then u (pEdge i p) else 0 := by
  classical
  rw [deg_inc]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,net,bSrc,bDst,tv,hv,rv,
    Sum.inl.injEq,Sum.inr_ne_inl,Prod.mk.injEq,
    if_false, zero_add, add_zero, Finset.sum_const_zero, Finset.sum_add_distrib]
  simp only [ite_and, tEdge,pEdge]
  simp only [sum_pick2 i, sum_pick3 i] <;> ac_rfl

lemma term_deg (i : Fin N) (x : Fin k) : deg (adj (net hk v hP) cap) (tv i x) = 6 := by
  rw [term_deg_rhs]
  simp only [tEdge,pEdge,cap,sum_left_term hk,sum_right_term hk,sum_host hk]
  by_cases h₁ : first hk=x <;> by_cases h₂ : last hk=x <;> simp [h₁,h₂]

lemma relay_deg_rhs (u : Edge N R k → ℕ) (j : Fin R) (x : Fin (Slots N k)) :
    deg (adj (net hk v hP) u) (rv j x) = ∑ b : Fin 2, u (hEdge j x b) := by
  classical
  rw [deg_inc]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,net,bSrc,bDst,tv,hv,rv,
    Sum.inr.injEq,Sum.inl_ne_inr,Prod.mk.injEq,
    if_false, zero_add, add_zero, Finset.sum_const_zero]
  simp only [ite_and, hEdge]
  rw [sum_pick3 j, sum_pick2 x]

lemma hold_deg_rhs (u : Edge N R k → ℕ) (j : Fin R) (x : Fin (Slots N k + 1)) :
    deg (adj (net hk v hP) u) (hv j x) =
       (∑ a : Fin (Slots N k), ∑ b : Fin 2,
           if holdNode a b=x then u (hEdge j a b) else 0) +
       ∑ p : Fin N × Port k,
         if (dest v hP p.1 p.2 = j ∧ (slot N k p).castSucc = x)
         then u (pEdge p.1 p.2) else 0 := by
  classical
  rw [deg_inc]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,net,bSrc,bDst,tv,hv,rv,
    Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq,
    if_false, zero_add, add_zero, Finset.sum_const_zero]
  simp only [ite_and, hEdge,pEdge]
  rw [sum_pick3 j]

lemma ambient_max : ∀ x : Vertex N R k, deg (adj (net hk v hP) cap) x ≤ 11 := by
  intro x
  rcases x with ⟨i,x⟩ | (⟨j,x⟩ | ⟨j,x⟩)
  · change deg (adj (net hk v hP) cap) (tv i x) ≤ 11
    rw [term_deg]
    decide
  · change deg (adj (net hk v hP) cap) (hv j x) ≤ 11
    rw [hold_deg_rhs]
    have H : ∀ b : Fin 2,
        (∑ a : Fin (Slots N k), if holdNode a b=x then (5 : ℕ) else 0) ≤ 5 := by
      intro b
      have hh : Function.Injective (fun a : Fin (Slots N k) => holdNode a b) :=
        fun a a' h => Fin.ext (by
          have h' := congrArg Fin.val h
          simp only [holdNode_val] at h'
          omega)
      simpa using sum_ite_le_of_inj (fun a => holdNode a b) hh (fun _ => True) x 5
    have HP : (∑ p : Fin N × Port k,
        if (dest v hP p.1 p.2 = j ∧ (slot N k p).castSucc = x) then (1 : ℕ) else 0) ≤ 1 := by
      classical
      have hinj : Function.Injective (fun p : Fin N × Port k => (slot N k p).castSucc) := by
        intro a b he
        apply (slot N k).injective
        exact Fin.ext (congrArg (fun q : Fin (Slots N k+1) => q.val) he)
      simpa only [and_comm] using
        sum_ite_le_of_inj _ hinj (fun p => dest v hP p.1 p.2 = j) x 1
    simp only [hEdge,pEdge,cap]
    have hh : (∑ a : Fin (Slots N k), ∑ b : Fin 2,
        if holdNode a b=x then (5 : ℕ) else 0) ≤ 10 := by
      rw [Finset.sum_comm,Fin.sum_univ_two]
      exact Nat.add_le_add (H 0) (H 1)
    omega
  · change deg (adj (net hk v hP) cap) (rv j x) ≤ 11
    rw [relay_deg_rhs]
    simp [hEdge,cap]

end Degrees
end SixReg


open scoped BigOperators

namespace SixReg

section Select
variable {N R k : ℕ} (hk : 0 < k) (v : Fin N → Fin R → ℕ)
variable (hP : ∀ i, ∑ j, v i j = 4*k+2)

noncomputable def active (u : Edge N R k → ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => deg (adj (net hk v hP) u) (tv i (first hk)) = 6)

lemma term_pass (u : Edge N R k → ℕ) (hu : ∀ e, u e ≤ cap e)
    (hd : ∀ x, deg (adj (net hk v hP) u) x = 0 ∨ deg (adj (net hk v hP) u) x = 6)
    (i : Fin N) (a : Fin (k-1)) :
    deg (adj (net hk v hP) u) (tv i (ltNode a)) = 6 ↔
    deg (adj (net hk v hP) u) (tv i (rtNode a)) = 6 := by
  let G := net hk v hP
  let b : Edge N R k := tEdge i a
  have hsrc : G.src b = tv i (ltNode a) := rfl
  have hdst : G.dst b = tv i (rtNode a) := rfl
  constructor
  · intro h
    have h' : deg (adj G u) (tv i (ltNode a)) = deg (adj G cap) (tv i (ltNode a)) :=
      h.trans (term_deg hk v hP i (ltNode a)).symm
    have hb : u b = 1 := incident_saturated G cap u hu (Or.inl hsrc) h'
    have hpos := incident_selected G u (Or.inr hdst) (by omega : 0 < u b)
    exact (hd _).resolve_left (Nat.ne_of_gt hpos)
  · intro h
    have h' : deg (adj G u) (tv i (rtNode a)) = deg (adj G cap) (tv i (rtNode a)) :=
      h.trans (term_deg hk v hP i (rtNode a)).symm
    have hb : u b = 1 := incident_saturated G cap u hu (Or.inr hdst) h'
    have hpos := incident_selected G u (Or.inl hsrc) (by omega : 0 < u b)
    exact (hd _).resolve_left (Nat.ne_of_gt hpos)

lemma term_active_iff (u : Edge N R k → ℕ) (hu : ∀ e, u e ≤ cap e)
    (hd : ∀ x, deg (adj (net hk v hP) u) x = 0 ∨ deg (adj (net hk v hP) u) x = 6)
    (i : Fin N) (x : Fin k) :
    deg (adj (net hk v hP) u) (tv i x) = 6 ↔ i ∈ active hk v hP u := by
  classical
  have A : ∀ t (ht : t < k),
      deg (adj (net hk v hP) u) (tv i ⟨t,ht⟩) = 6 ↔
        deg (adj (net hk v hP) u) (tv i (first hk)) = 6 := by
    intro t
    induction t with
    | zero =>
      intro ht
      rfl
    | succ t ih =>
      intro ht
      let a : Fin (k-1) := ⟨t,by omega⟩
      exact (term_pass hk v hP u hu hd i a).symm.trans (ih (by omega))
  have H := A x.val x.isLt
  simpa [active] using H

lemma port_selected (u : Edge N R k → ℕ) (hu : ∀ e, u e ≤ cap e)
    (hd : ∀ x, deg (adj (net hk v hP) u) x = 0 ∨ deg (adj (net hk v hP) u) x = 6)
    (i : Fin N) (p : Port k) :
    u (pEdge i p) = if i ∈ active hk v hP u then 1 else 0 := by
  classical
  let G := net hk v hP
  let x : Vertex N R k := tv i (host hk p)
  let b : Edge N R k := pEdge i p
  have hsrc : G.src b = x := rfl
  by_cases h : i ∈ active hk v hP u
  · rw [if_pos h]
    have heq : deg (adj G u) x = deg (adj G cap) x :=
      ((term_active_iff hk v hP u hu hd i (host hk p)).mpr h).trans
        (term_deg hk v hP i (host hk p)).symm
    exact incident_saturated G cap u hu (Or.inl hsrc) heq
  · rw [if_neg h]
    by_contra hn
    have hx := (hd x).resolve_left (Nat.ne_of_gt
      (incident_selected G u (Or.inl hsrc) (Nat.pos_of_ne_zero hn)))
    exact h ((term_active_iff hk v hP u hu hd i (host hk p)).mp hx)

def at_holds (j : Fin R) : Vertex N R k → Prop
  | .inr (.inl (j',_)) => j'=j
  | _ => False

def at_relays (j : Fin R) : Vertex N R k → Prop
  | .inr (.inr (j',_)) => j'=j
  | _ => False

instance decidableHold (j : Fin R) (x : Vertex N R k) : Decidable (at_holds j x) :=
  match x with
  | .inl _ => isFalse id
  | .inr (.inl (a,_)) => inferInstanceAs (Decidable (a=j))
  | .inr (.inr _) => isFalse id

instance decidableRelay (j : Fin R) (x : Vertex N R k) : Decidable (at_relays j x) :=
  match x with
  | .inl _ => isFalse id
  | .inr (.inl _) => isFalse id
  | .inr (.inr (a,_)) => inferInstanceAs (Decidable (a=j))

noncomputable def heavy_sum (u : Edge N R k → ℕ) (j : Fin R) : ℕ :=
  ∑ a : Fin R × Fin (Slots N k) × Fin 2,
    if a.1=j then u (hEdge a.1 a.2.1 a.2.2) else 0

noncomputable def spoke_sum (u : Edge N R k → ℕ) (j : Fin R) : ℕ :=
  ∑ p : Fin N × Port k, if dest v hP p.1 p.2=j then u (pEdge p.1 p.2) else 0

lemma hub_dvd (u : Edge N R k → ℕ)
    (hd : ∀ x, deg (adj (net hk v hP) u) x = 0 ∨ deg (adj (net hk v hP) u) x = 6)
    (j : Fin R) : 6 ∣ spoke_sum v hP u j := by
  classical
  have hh : 6 ∣ ∑ x : Vertex N R k,
      if at_holds j x then deg (adj (net hk v hP) u) x else 0 := by
    apply Finset.dvd_sum
    intro x _
    split
    · rcases hd x with h | h <;> rw [h] <;> decide
    · decide
  have hr : 6 ∣ ∑ x : Vertex N R k,
      if at_relays j x then deg (adj (net hk v hP) u) x else 0 := by
    apply Finset.dvd_sum
    intro x _
    split
    · rcases hd x with h | h <;> rw [h] <;> decide
    · decide
  have hh_eval : (∑ x : Vertex N R k,
      if at_holds j x then deg (adj (net hk v hP) u) x else 0) =
        heavy_sum u j + spoke_sum v hP u j := by
    rw [sum_deg_on]
    simp [Fintype.sum_sum_type, net,bSrc,bDst,tv,hv,rv,at_holds,decidableHold,heavy_sum,
      spoke_sum,hEdge,pEdge] <;> congr 1 <;> apply Finset.sum_congr rfl <;>
      intro x _ <;> split <;> simp_all
  have hr_eval : (∑ x : Vertex N R k,
      if at_relays j x then deg (adj (net hk v hP) u) x else 0) = heavy_sum u j := by
    rw [sum_deg_on]
    simp [Fintype.sum_sum_type, net,bSrc,bDst,tv,hv,rv,at_relays,decidableRelay,heavy_sum,
      hEdge,pEdge] <;> apply Finset.sum_congr rfl <;> intro x _ <;> split <;> simp_all
  rw [hh_eval] at hh
  rw [hr_eval] at hr
  exact (Nat.dvd_add_iff_right hr).mpr hh

lemma count_dest (i : Fin N) (j : Fin R) :
    (∑ p : Port k, if dest v hP i p=j then (1 : ℕ) else 0) = v i j := by
  classical
  calc
    _ = ∑ b : (Σ j' : Fin R, Fin (v i j')), if b.1=j then (1 : ℕ) else 0 := by
      exact Fintype.sum_equiv (portEquiv v hP i) _ _ fun p => rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      have H (j' : Fin R) : (∑ _ : Fin (v i j'), if j'=j then (1 : ℕ) else 0) =
          if j'=j then v i j' else 0 := by
        by_cases h : j'=j <;> simp [h]
      simp_rw [H]
      exact Fintype.sum_ite_eq' j (v i)

lemma spoke_eq (u : Edge N R k → ℕ) (hu : ∀ e, u e ≤ cap e)
    (hd : ∀ x, deg (adj (net hk v hP) u) x = 0 ∨ deg (adj (net hk v hP) u) x = 6)
    (j : Fin R) :
    spoke_sum v hP u j = ∑ i ∈ active hk v hP u, v i j := by
  classical
  unfold spoke_sum
  have hf : Finset.univ.filter (fun i => i ∈ active hk v hP u) = active hk v hP u := by
    ext i
    simp
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← hf, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [port_selected hk v hP u hu hd]
  by_cases h : i ∈ active hk v hP u
  · simp [h,count_dest v hP i j]
  · simp [h]

lemma no_heavy_after_ports (u : Edge N R k → ℕ) (hu : ∀ e, u e ≤ cap e)
    (hd : ∀ x, deg (adj (net hk v hP) u) x = 0 ∨ deg (adj (net hk v hP) u) x = 6)
    (h0 : ∀ i p, u (pEdge i p) = 0) (j : Fin R) :
    ∀ a b, u (hEdge j a b) = 0 := by
  classical
  have H : ∀ t (ht : t < Slots N k) (b : Fin 2), u (hEdge j ⟨t,ht⟩ b) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht b
      let a : Fin (Slots N k) := ⟨t,ht⟩
      have hPrev : (∑ d : Fin (Slots N k),
          if holdNode d 1 = a.castSucc then u (hEdge j d 1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro d _
        by_cases hd' : holdNode d 1 = a.castSucc
        · rw [if_pos hd']
          have hv' : d.val + 1 = t := congrArg (fun q : Fin (Slots N k+1) => q.val) hd'
          exact ih d.val (by omega) d.isLt 1
        · simp [hd']
      have hNext : (∑ d : Fin (Slots N k),
          if holdNode d 0 = a.castSucc then u (hEdge j d 0) else 0) = u (hEdge j a 0) := by
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
        · have ha : holdNode a 0 = a.castSucc := Fin.ext (by simp)
          simp [ha]
        · intro d _ hd'
          apply if_neg
          intro he
          apply hd'
          have hv' := congrArg Fin.val he
          exact Fin.ext (by simpa only [holdNode_val, Fin.val_zero, Fin.val_castSucc, add_zero] using hv')
      have hh := hd (hv j a.castSucc)
      rw [hold_deg_rhs] at hh
      simp only [h0,ite_self,Finset.sum_const_zero,add_zero] at hh
      rw [Finset.sum_comm,Fin.sum_univ_two,hNext,hPrev,add_zero] at hh
      have hle₀ : u (hEdge j a 0) ≤ 5 := hu _
      have hEdge₀ : u (hEdge j a 0)=0 := by omega
      have hr := hd (rv j a)
      rw [relay_deg_rhs,Fin.sum_univ_two,hEdge₀,zero_add] at hr
      have hle₁ : u (hEdge j a 1) ≤ 5 := hu _
      have hEdge₁ : u (hEdge j a 1)=0 := by omega
      change u (hEdge j a b)=0
      fin_cases b <;> assumption
  intro a b
  exact H a.val a.isLt b

lemma weights_all_zero (u : Edge N R k → ℕ) (hu : ∀ e, u e ≤ cap e)
    (hd : ∀ x, deg (adj (net hk v hP) u) x = 0 ∨ deg (adj (net hk v hP) u) x = 6)
    (hZ : ∀ s : Finset (Fin N), (∀ j, 6 ∣ ∑ i ∈ s, v i j) → s = ∅) :
    ∀ e, u e = 0 := by
  classical
  have hz : active hk v hP u = ∅ := by
    apply hZ
    intro j
    rw [← spoke_eq hk v hP u hu hd j]
    exact hub_dvd hk v hP u hd j
  have h0 : ∀ i p, u (pEdge i p) = 0 := by
    intro i p
    rw [port_selected hk v hP u hu hd, hz]
    simp
  intro e
  rcases e with ⟨i,a⟩ | (⟨j,a,b⟩ | ⟨i,p⟩)
  · change u (tEdge i a)=0
    by_contra hn
    let G := net hk v hP
    have hsrc : G.src (tEdge i a) = tv i (ltNode a) := rfl
    have hpos := incident_selected G u (Or.inl hsrc) (Nat.pos_of_ne_zero hn)
    have hact := (term_active_iff hk v hP u hu hd i (ltNode a)).mp
      ((hd _).resolve_left (Nat.ne_of_gt hpos))
    rw [hz] at hact
    exact Finset.notMem_empty _ hact
  · exact no_heavy_after_ports hk v hP u hu hd h0 j a b
  · exact h0 i p

lemma no_nonzero_subgraph
    (hZ : ∀ s : Finset (Fin N), (∀ j, 6 ∣ ∑ i ∈ s, v i j) → s = ∅)
    (m : Vertex N R k → Vertex N R k → ℕ)
    (hs : ∀ x y, m x y = m y x) (hl : ∀ x y, m x y ≤ adj (net hk v hP) cap x y)
    (hd : ∀ x, deg m x=0 ∨ deg m x=6) : ∀ x y, m x y=0 := by
  obtain ⟨u, hu, rfl⟩ := lift_weights (net hk v hP) cap m hs hl
  have hz := weights_all_zero hk v hP u hu hd hZ
  intro x y
  simp [adj,hz]

end Select

end SixReg


open scoped BigOperators

namespace SixReg

def ExactStatement : Prop :=
  ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ x y, m x y = m y x) →
    (∀ x, m x x = 0) →
    10*n < (∑ x, deg m x) →
    (∀ x, deg m x ≤ 11) →
    ∃ m' : Fin n → Fin n → ℕ, (∀ x y, m' x y = m' y x) ∧
      (∀ x y, m' x y ≤ m x y) ∧
      (∃ x y, 0 < m' x y) ∧
      (∀ x, deg m' x = 0 ∨ deg m' x = 6)

theorem exists_counterexample (N R k : ℕ) (hk : 0 < k)
    (hDensity : 5*R < N) (v : Fin N → Fin R → ℕ)
    (hPort : ∀ i, ∑ j, v i j = 4*k+2)
    (hZero : ∀ s : Finset (Fin N), (∀ j, 6 ∣ ∑ i ∈ s, v i j) → s = ∅) :
    ¬ ExactStatement := by
  classical
  intro statement
  unfold ExactStatement at statement
  let W := Vertex N R k
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G := net hk v hPort
  let A : W → W → ℕ := adj G cap
  let m : Fin (Fintype.card W) → Fin (Fintype.card W) → ℕ :=
    fun i j => A (e.symm i) (e.symm j)
  have hm (x : W) : deg m (e x) = deg A x := by
    unfold deg
    symm
    apply Fintype.sum_equiv e
    intro y
    simp [m]
  have htotal : (∑ i, deg m i) = ∑ x, deg A x := by
    symm
    apply Fintype.sum_equiv e
    intro x
    exact (hm x).symm
  have hsym (i j : Fin (Fintype.card W)) : m i j = m j i := adj_symm G cap _ _
  have hdiag (i : Fin (Fintype.card W)) : m i i = 0 := adj_diag G cap _
  have hsum : 10 * Fintype.card W < ∑ i, deg m i := by
    rw [htotal]
    exact degree_total hk v hPort hDensity
  have hmax (i : Fin (Fintype.card W)) : deg m i ≤ 11 := by
    have hi := hm (e.symm i)
    rw [e.apply_symm_apply] at hi
    rw [hi]
    exact ambient_max hk v hPort (e.symm i)
  obtain ⟨u, hus, hul, ⟨i,j,hpos⟩, hud⟩ :=
    statement (Fintype.card W) m hsym hdiag hsum hmax
  let B : W → W → ℕ := fun x y => u (e x) (e y)
  have hbdeg (x : W) : deg B x = deg u (e x) := by
    unfold deg
    apply Fintype.sum_equiv e
    intro y
    rfl
  have hs (x y : W) : B x y = B y x := hus _ _
  have hl (x y : W) : B x y ≤ A x y := by
    simpa [B,m] using hul (e x) (e y)
  have hd (x : W) : deg B x = 0 ∨ deg B x = 6 := by
    rw [hbdeg]
    exact hud _
  have hz := no_nonzero_subgraph hk v hPort hZero B hs hl hd (e.symm i) (e.symm j)
  have hz' : u i j = 0 := by simpa [B] using hz
  exact (Nat.ne_of_gt hpos) hz'

end SixReg

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469713.main) := by
  change ¬ SixReg.ExactStatement
  exact SixReg.exists_counterexample 456 91 6 (by decide) (by decide)
    C6Seed469713.finalEntry C6Seed469713.final_mass C6Seed469713.final_zero
