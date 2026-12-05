import OMAStatements.S_mo_363248

/-!
Disproof. Take the 16-element loop of octonion units `L = {(q, 0), (0, q) : q ∈ Q₈}` with
`Q₈ = {±1, ±i, ±j, ±k}`; it is closed under products and inverses because `Q₈` is closed under
products, conjugation and negation, and `((i,0)(-j,0))(0,1) ≠ (i,0)((-j,0)(0,1))`. Let
`h = (i, 0)`, `ℓ₀ = (j, 0)` and `x_ℓ = ℓ` for `ℓ ≠ ℓ₀`, `x_{ℓ₀} = (0, 2)` (not in `L`, so the
`x_ℓ` are distinct). For a unit `ℓ`, `ℓ⁻¹ = ℓ̄` and `[h, ℓ̄, ℓ] = 0` (alternativity), so the
sum is the single term `[h, ℓ₀⁻¹, (0,2)] = (0, 4k) ≠ 0`.
-/

namespace OMA.P_mo_363248

open OMA.S_mo_363248

open Classical

noncomputable section


def qmk (a b c d : ℝ) : Quaternion ℝ := ⟨a, b, c, d⟩

@[simp] theorem qmk_re (a b c d : ℝ) : (qmk a b c d).re = a := rfl
@[simp] theorem qmk_imI (a b c d : ℝ) : (qmk a b c d).imI = b := rfl
@[simp] theorem qmk_imJ (a b c d : ℝ) : (qmk a b c d).imJ = c := rfl
@[simp] theorem qmk_imK (a b c d : ℝ) : (qmk a b c d).imK = d := rfl

theorem qmk_eta (q : Quaternion ℝ) : q = qmk q.re q.imI q.imJ q.imK := rfl

theorem qmk_mul (a b c d e f g h : ℝ) : qmk a b c d * qmk e f g h =
    qmk (a*e - b*f - c*g - d*h) (a*f + b*e + c*h - d*g) (a*g - b*h + c*e + d*f)
      (a*h + b*g - c*f + d*e) := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem qmk_star (a b c d : ℝ) : star (qmk a b c d) = qmk a (-b) (-c) (-d) := by
  ext <;> simp

theorem qmk_neg (a b c d : ℝ) : -(qmk a b c d) = qmk (-a) (-b) (-c) (-d) := by
  ext <;> simp

theorem qmk_inj {a b c d e f g h : ℝ} : qmk a b c d = qmk e f g h ↔ a = e ∧ b = f ∧ c = g ∧ d = h := by
  constructor
  · intro H; exact ⟨congrArg QuaternionAlgebra.re H, congrArg QuaternionAlgebra.imI H, congrArg QuaternionAlgebra.imJ H, congrArg QuaternionAlgebra.imK H⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem qmk_normSq (a b c d : ℝ) : Quaternion.normSq (qmk a b c d) = a^2 + b^2 + c^2 + d^2 := by
  simp [Quaternion.normSq_def']

theorem qmk_one : (1 : Quaternion ℝ) = qmk 1 0 0 0 := by
  ext <;> simp [Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
theorem qmk_zero : (0 : Quaternion ℝ) = qmk 0 0 0 0 := by
  ext <;> simp [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero]

open Classical in
noncomputable def Q8 : Finset (Quaternion ℝ) :=
  {qmk 1 0 0 0, qmk (-1) 0 0 0, qmk 0 1 0 0, qmk 0 (-1) 0 0, qmk 0 0 1 0, qmk 0 0 (-1) 0,
    qmk 0 0 0 1, qmk 0 0 0 (-1)}

theorem mem_Q8 {q : Quaternion ℝ} :
    q ∈ Q8 ↔ q = qmk 1 0 0 0 ∨ q = qmk (-1) 0 0 0 ∨ q = qmk 0 1 0 0 ∨ q = qmk 0 (-1) 0 0 ∨
      q = qmk 0 0 1 0 ∨ q = qmk 0 0 (-1) 0 ∨ q = qmk 0 0 0 1 ∨ q = qmk 0 0 0 (-1) := by
  simp [Q8]

theorem Q8_mul : ∀ p ∈ Q8, ∀ q ∈ Q8, p * q ∈ Q8 := by
  intro p hp q hq
  rw [mem_Q8] at hp hq ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [qmk_mul, qmk_inj] <;> norm_num

theorem qmk_add (a b c d e f g h : ℝ) : qmk a b c d + qmk e f g h = qmk (a+e) (b+f) (c+g) (d+h) := by
  ext <;> simp

theorem qmk_sub (a b c d e f g h : ℝ) : qmk a b c d - qmk e f g h = qmk (a-e) (b-f) (c-g) (d-h) := by
  ext <;> simp

theorem Q8_star : ∀ p ∈ Q8, star p ∈ Q8 := by
  intro p hp
  rw [mem_Q8] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [qmk_star, qmk_inj] <;> norm_num

theorem Q8_neg : ∀ p ∈ Q8, -p ∈ Q8 := by
  intro p hp
  rw [mem_Q8] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [qmk_neg, qmk_inj] <;> norm_num

theorem Q8_normSq : ∀ p ∈ Q8, Quaternion.normSq p = 1 := by
  intro p hp
  rw [mem_Q8] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [qmk_normSq] <;> norm_num

/-- The 16-element loop of octonion units `±1, ±e₁, …, ±e₇`. -/
def L16 : Finset Oct := Q8.image (fun q => (q, 0)) ∪ Q8.image (fun q => (0, q))

theorem mem_L16 {a : Oct} : a ∈ L16 ↔ (a.2 = 0 ∧ a.1 ∈ Q8) ∨ (a.1 = 0 ∧ a.2 ∈ Q8) := by
  constructor
  · intro h
    simp only [L16, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl ⟨rfl, hq⟩
    · exact Or.inr ⟨rfl, hq⟩
  · rintro (⟨h2, h1⟩ | ⟨h1, h2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨a.1, h1, by rw [← h2]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a.2, h2, by rw [← h1]⟩)

theorem normSq_L16 : ∀ a ∈ L16, normSq a = 1 := by
  intro a ha
  rcases mem_L16.1 ha with ⟨h2, h1⟩ | ⟨h1, h2⟩
  · simp [normSq, h2, Q8_normSq _ h1]
  · simp [normSq, h1, Q8_normSq _ h2]

theorem inv_eq_conj {a : Oct} (ha : normSq a = 1) : inv a = conj a := by
  simp [inv, ha]

theorem subloop : IsSubloop L16 := by
  refine ⟨?_, ?_, ?_⟩
  · exact mem_L16.2 (Or.inl ⟨rfl, by rw [mem_Q8]; simp [one, qmk_one]⟩)
  · intro a ha
    refine ⟨?_, ?_⟩
    · intro h0
      have := normSq_L16 a ha
      rw [h0] at this
      simp [normSq] at this
    · rw [inv_eq_conj (normSq_L16 a ha)]
      rcases mem_L16.1 ha with ⟨h2, h1⟩ | ⟨h1, h2⟩
      · exact mem_L16.2 (Or.inl ⟨by simp [conj, h2], Q8_star _ h1⟩)
      · exact mem_L16.2 (Or.inr ⟨by simp [conj, h1], Q8_neg _ h2⟩)
  · intro a ha b hb
    rcases mem_L16.1 ha with ⟨a2, a1⟩ | ⟨a1, a2⟩ <;>
    rcases mem_L16.1 hb with ⟨b2, b1⟩ | ⟨b1, b2⟩
    · exact mem_L16.2 (Or.inl ⟨by simp [mul, a2, b2], by simpa [mul, a2, b2] using Q8_mul _ a1 _ b1⟩)
    · exact mem_L16.2 (Or.inr ⟨by simp [mul, a2, b1], by simpa [mul, a2, b1] using Q8_mul _ b2 _ a1⟩)
    · exact mem_L16.2 (Or.inr ⟨by simp [mul, a1, b2],
        by simpa [mul, a1, b2] using Q8_mul _ a2 _ (Q8_star _ b1)⟩)
    · exact mem_L16.2 (Or.inl ⟨by simp [mul, a1, b1],
        by simpa [mul, a1, b1] using Q8_neg _ (Q8_mul _ (Q8_star _ b2) _ a2)⟩)

/-- Right alternativity in the form `[a, b̄, b] = 0`. -/
theorem assoc_conj_self (a b : Oct) : assoc a (conj b) b = 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rw [qmk_eta a1, qmk_eta a2, qmk_eta b1, qmk_eta b2]
  simp only [assoc, mul, conj, qmk_star, qmk_neg, qmk_mul, qmk_add, qmk_sub, qmk_zero,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, qmk_inj]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring

def h0 : Oct := (qmk 0 1 0 0, 0)
def l0 : Oct := (qmk 0 0 1 0, 0)
def x0 : Oct := (0, qmk 2 0 0 0)

theorem h0_mem : h0 ∈ L16 := mem_L16.2 (Or.inl ⟨rfl, by rw [mem_Q8]; simp [h0]⟩)
theorem l0_mem : l0 ∈ L16 := mem_L16.2 (Or.inl ⟨rfl, by rw [mem_Q8]; simp [l0]⟩)

theorem x0_not_mem : x0 ∉ L16 := by
  intro h
  have := normSq_L16 x0 h
  simp only [normSq, x0, qmk_zero, qmk_normSq] at this
  norm_num at this

/-- The key associator: `[e₁, e₂⁻¹, 2ℓ] = 4k ℓ ≠ 0`. -/
theorem key : assoc h0 (inv l0) x0 = (0, qmk 0 0 0 4) := by
  rw [inv_eq_conj (normSq_L16 l0 l0_mem)]
  simp only [assoc, mul, conj, h0, l0, x0, qmk_zero, qmk_star, qmk_neg, qmk_mul, qmk_add, qmk_sub,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, qmk_inj]
  norm_num

/-- The distinct octonions: `x_ℓ = ℓ`, except `x_{ℓ₀} = 2ℓ`. -/
def xs (l : Oct) : Oct := if l = l0 then x0 else l

theorem xs_inj : Set.InjOn xs (L16 : Set Oct) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe] at ha hb
  by_cases hal : a = l0 <;> by_cases hbl : b = l0 <;> simp only [xs, hal, hbl, if_true, if_false] at hab
  · rw [hal, hbl]
  · exact absurd (hab ▸ hb) x0_not_mem
  · exact absurd (hab ▸ ha) x0_not_mem
  · exact hab

theorem sum_eq : ∑ l ∈ L16, assoc h0 (inv l) (xs l) = (0, qmk 0 0 0 4) := by
  rw [Finset.sum_eq_single l0]
  · simp only [xs, if_true]; exact key
  · intro b hb hbl
    simp only [xs, hbl, if_false]
    rw [inv_eq_conj (normSq_L16 b hb)]
    exact assoc_conj_self _ _
  · intro h; exact absurd l0_mem h

theorem disproved : ¬ (∀ (L : Finset Oct), IsSubloop L → NonAssociative L →
      ∀ h ∈ L, ∀ x : Oct → Oct, Set.InjOn x L →
        (L.card : ℝ)⁻¹ • ∑ l ∈ L, assoc h (inv l) (x l) = 0) := by
  intro H
  have hna : NonAssociative L16 := by
    refine ⟨h0, h0_mem, inv l0, subloop.2.1 l0 l0_mem |>.2, (0, qmk 1 0 0 0),
      mem_L16.2 (Or.inr ⟨rfl, by rw [mem_Q8]; simp⟩), ?_⟩
    rw [inv_eq_conj (normSq_L16 l0 l0_mem)]
    simp only [assoc, mul, conj, h0, l0, qmk_zero, qmk_star, qmk_neg, qmk_mul, qmk_add, qmk_sub,
      Ne, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, qmk_inj]
    norm_num
  have := H L16 subloop hna h0 h0_mem xs xs_inj
  rw [sum_eq] at this
  have hc : (L16.card : ℝ) ≠ 0 := by
    have : 0 < L16.card := Finset.card_pos.2 ⟨l0, l0_mem⟩
    positivity
  have h2 := congrArg (fun p : Oct => p.2.imK) this
  simp only [Prod.smul_snd, Prod.snd_zero, qmk_zero, qmk_imK] at h2
  simp [hc] at h2

end

end OMA.P_mo_363248

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363248.main) := by
  exact OMA.P_mo_363248.disproved
