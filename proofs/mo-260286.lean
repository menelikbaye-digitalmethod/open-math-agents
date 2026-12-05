import OMAStatements.S_mo_260286
import Mathlib

-- Credit: @jsnider3

namespace OMAmo260286
open OMA.S_mo_260286 Finset
open scoped Classical BigOperators

lemma cardW (n : ℕ) : Fintype.card (Word n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Word n ⊕ Word n) = _
    rw [Fintype.card_sum, ih, pow_succ]
    omega

variable {p : ℝ} {n : ℕ}

lemma kn (hp : 0 ≤ p) (h1 : p ≤ 1) (t s : Word n) : 0 ≤ channel p n t s := by
  induction n with
  | zero => simp [channel]
  | succ n ih => cases t <;> cases s <;> simp only [channel] <;> exact mul_nonneg (by linarith) (ih ..)

lemma kd (t : Word n) : channel p n t t = p^n := by
  induction n with
  | zero => simp [channel]
  | succ n ih => cases t <;> simp [channel, ih, pow_succ, mul_comm]

lemma kbound (hp : 1/2 < p) (h1 : p ≤ 1) (t s : Word n) :
    channel p n t s ≤ p^n ∧ (t ≠ s → channel p n t s < p^n) := by
  have h0 : 0 < p := by linarith
  induction n with
  | zero => cases t; cases s; simp [channel]
  | succ n ih =>
    rw [pow_succ']
    cases t with
    | inl t =>
      cases s with
      | inl s => exact ⟨mul_le_mul_of_nonneg_left (ih t s).1 h0.le,
          fun h => mul_lt_mul_of_pos_left ((ih t s).2 (fun e => h (congrArg Sum.inl e))) h0⟩
      | inr s =>
        have h := (mul_le_mul_of_nonneg_left (ih t s).1 (sub_nonneg.mpr h1)).trans_lt
          (mul_lt_mul_of_pos_right (show 1-p < p by linarith) (pow_pos h0 n))
        exact ⟨h.le, fun _ => h⟩
    | inr t =>
      cases s with
      | inr s => exact ⟨mul_le_mul_of_nonneg_left (ih t s).1 h0.le,
          fun h => mul_lt_mul_of_pos_left ((ih t s).2 (fun e => h (congrArg Sum.inr e))) h0⟩
      | inl s =>
        have h := (mul_le_mul_of_nonneg_left (ih t s).1 (sub_nonneg.mpr h1)).trans_lt
          (mul_lt_mul_of_pos_right (show 1-p < p by linarith) (pow_pos h0 n))
        exact ⟨h.le, fun _ => h⟩

lemma four {a b c d e f g h : ℝ} (h₁ : a*c ≤ e*g) (h₂ : b*d ≤ f*h)
    (h₃ : 0 ≤ b*d) (h₄ : 0 ≤ e*g) : (a*b)*(c*d) ≤ (e*f)*(g*h) := by
  calc
    _ = (a*c)*(b*d) := mul_mul_mul_comm ..
    _ ≤ _ := mul_le_mul h₁ h₂ h₃ h₄
    _ = _ := mul_mul_mul_comm ..

lemma tri (hp : 1/2 < p) (h1 : p ≤ 1) (b t s : Word n) :
    channel p n b t * channel p n t s ≤ p^n * channel p n b s := by
  have h0 : 0 ≤ p := by linarith
  induction n with
  | zero => simp [channel]
  | succ n ih =>
    cases b <;> cases t <;> cases s <;>
      simp only [channel, pow_succ'] <;>
      apply four _ (ih ..) (mul_nonneg (kn h0 h1 ..) (kn h0 h1 ..)) <;>
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

lemma rows (b : Word n) : ∑ s, channel p n b s = 1 := by
  induction n with
  | zero => simp [Word, channel]
  | succ n ih =>
    cases b <;> rw [Fintype.sum_sum_type] <;> simp [channel, ← mul_sum, ih]

def shift : (n : ℕ) → Word n → Word n → Word n
  | 0, _, _ => ()
  | n+1, .inl b, .inl t | n+1, .inr b, .inr t => .inl (shift n b t)
  | n+1, .inl b, .inr t | n+1, .inr b, .inl t => .inr (shift n b t)

lemma shift_inv (b t : Word n) : shift n b (shift n b t) = t := by
  induction n with
  | zero => cases t; rfl
  | succ n ih => cases b <;> cases t <;> simp [shift, ih]

lemma shift_comm (b t : Word n) : shift n b t = shift n t b := by
  induction n with
  | zero => rfl
  | succ n ih => cases b <;> cases t <;> simp [shift, ih]

lemma shifted (b t : Word n) : channel p n (zero n) (shift n b t) = channel p n b t := by
  induction n with
  | zero => rfl
  | succ n ih => cases b <;> cases t <;> simp [shift, zero, channel, ih]

def transW (b : Word n) : Word n ≃ Word n where
  toFun := shift n b
  invFun := shift n b
  left_inv := shift_inv b
  right_inv := shift_inv b

inductive Adj : (n : ℕ) → Word n → Word n → Prop
  | left {n : ℕ} {x y : Word n} : Adj n x y → Adj (n+1) (.inl x) (.inl y)
  | right {n : ℕ} {x y : Word n} : Adj n x y → Adj (n+1) (.inr x) (.inr y)
  | lr {n : ℕ} (x : Word n) : Adj (n+1) (.inl x) (.inr x)
  | rl {n : ℕ} (x : Word n) : Adj (n+1) (.inr x) (.inl x)

lemma adjK (hp : 1/2 < p) (h1 : p ≤ 1) {x y : Word n} (h : Adj n x y) (t : Word n) :
    (1-p)*channel p n t x ≤ p*channel p n t y := by
  have h0 : 0 ≤ p := by linarith
  induction h with
  | left h ih | right h ih =>
    cases t <;> rename_i t <;> simp only [channel] <;>
      first | simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (ih t) h0
            | simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (ih t) (sub_nonneg.mpr h1)
  | lr x | rl x =>
    cases t <;> simp only [channel, ← mul_assoc] <;>
      apply mul_le_mul_of_nonneg_right _ (kn h0 h1 ..) <;> nlinarith

lemma massSum (A B : Finset (Word n)) :
    menuMass (n := n+1) p (A.disjSum B) = p*menuMass p A + (1-p)*menuMass p B := by
  simp [menuMass, sum_disjSum, zero, channel, mul_sum]

lemma concentrate (f : Word n → ℝ)
    (hf : ∀ x y, Adj n x y → (1-p)*f x ≤ p*f y) (C : Finset (Word n)) :
    ∃ B : Finset (Word n), B.card = C.card ∧ ∑ x ∈ C, f x ≤ menuMass p B * ∑ x, f x := by
  classical
  induction n with
  | zero =>
    use C
    by_cases h : () ∈ C
    · have e : C = {()} := by ext x; cases x; simp [h]
      subst C
      simp [menuMass, Word, channel]
    · have e : C = ∅ := by ext x; cases x; simp [h]
      subst C
      simp [menuMass]
  | succ n ih =>
    obtain ⟨A,hA,eA⟩ := ih (fun x => f (.inl x)) (fun x y h => hf _ _ (.left h)) C.toLeft
    obtain ⟨B,hB,eB⟩ := ih (fun x => f (.inr x)) (fun x y h => hf _ _ (.right h)) C.toRight
    have hl := sum_le_sum (s := univ) (fun x _ => hf _ _ (.lr x))
    have hr := sum_le_sum (s := univ) (fun x _ => hf _ _ (.rl x))
    simp only [← mul_sum] at hl hr
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight, Fintype.sum_sum_type]
    rcases le_total (menuMass p B) (menuMass p A) with h | h
    · refine ⟨A.disjSum B, by rw [card_disjSum,hA,hB,card_toLeft_add_card_toRight], ?_⟩
      rw [massSum]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]
    · refine ⟨B.disjSum A, by rw [card_disjSum,hA,hB,add_comm,card_toLeft_add_card_toRight], ?_⟩
      rw [massSum]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr)]

abbrev score (p : ℝ) (w : MenuWeight n) (g : Decoder n) (C : Finset (Word n)) (s : Word n) :=
  w C (g C s) * channel p n (g C s) s

lemma totalDiag {a} {w : MenuWeight n} (hw : IsMenuLaw a w) :
    ∑ C, ∑ s, w C s * p^n = p^n := by
  rw [sum_comm]
  simp [← sum_mul, hw.uniform, cardW]

lemma errform (w : MenuWeight n) (g : Decoder n) : gradingError p w g =
    ∑ C, ∑ s, if g C s = s then 0 else w C s * p^n + score p w g C s := by
  classical
  unfold gradingError
  congr 1
  funext C
  congr 1
  funext s
  split_ifs with h
  · simp [h]
  · calc
      _ = ∑ t, ((if t = s then w C t * channel p n t s else 0) +
          (if t = g C s then w C t * channel p n t s else 0)) := by
            apply sum_congr rfl
            intro t _
            by_cases e : t = s <;> by_cases d : t = g C s <;> simp_all [eq_comm]
      _ = _ := by simp [sum_add_distrib, kd, score]

lemma errorLower {a} {w : MenuWeight n} (hw : IsMenuLaw a w) (g : Decoder n)
    (hp : 0 ≤ p) : (∑ C, ∑ s, score p w g C s) - p^n ≤ gradingError p w g := by
  rw [← totalDiag (p := p) hw, ← sum_sub_distrib, errform]
  apply sum_le_sum
  intro C _
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  split_ifs with h
  · simp [score,h,kd]
  · linarith [mul_nonneg (hw.nonneg C s) (pow_nonneg hp n)]

lemma errorExact {a} {w : MenuWeight n} (hw : IsMenuLaw a w) (g : Decoder n)
    (hg : ∀ C s, 0 < w C s → g C s = s) :
    gradingError p w g = (∑ C, ∑ s, score p w g C s) - p^n := by
  rw [← totalDiag (p := p) hw, ← sum_sub_distrib, errform]
  apply sum_congr rfl
  intro C _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  split_ifs with h
  · simp [score,h,kd]
  · have hz : w C s = 0 := le_antisymm (le_of_not_gt (fun e => h (hg C s e))) (hw.nonneg ..)
    simp [hz]

lemma lower {a} {H : Finset (Word n)} (ha : H.card = a) (hh : Heaviest p H)
    (hm : 0 < menuMass p H) (hp : 1/2 < p) (h1 : p ≤ 1)
    {w : MenuWeight n} (hw : IsMenuLaw a w) {g : Decoder n} (hg : MenuMAP p w g) :
    p^n / menuMass p H - p^n ≤ gradingError p w g := by
  classical
  have h0 : 0 ≤ p := by linarith
  apply le_trans _ (errorLower hw g h0)
  apply sub_le_sub_right
  apply (div_le_iff₀ hm).2
  rw [mul_comm, mul_sum, ← totalDiag (p := p) hw]
  apply sum_le_sum
  intro C _
  by_cases hc : C.card = a
  · have hs : ∀ x y, Adj n x y → (1-p)*score p w g C x ≤ p*score p w g C y := by
      intro x y had
      calc
        _ = w C (g C x) * ((1-p)*channel p n (g C x) x) := by unfold score; ring
        _ ≤ w C (g C x) * (p*channel p n (g C x) y) :=
          mul_le_mul_of_nonneg_left (adjK hp h1 had _) (hw.nonneg ..)
        _ = p * (w C (g C x) * channel p n (g C x) y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hg ..) h0
    obtain ⟨B,hB,he⟩ := concentrate _ hs C
    calc
      _ = ∑ s ∈ C, w C s * p^n := by
        exact (sum_subset (subset_univ _) (fun s _ hs => by rw [hw.support C s hs, zero_mul])).symm
      _ ≤ ∑ s ∈ C, score p w g C s := sum_le_sum fun s _ => by simpa [kd,score] using hg C s s
      _ ≤ _ := he.trans (mul_le_mul_of_nonneg_right (hh B (hB.trans (hc.trans ha.symm)))
        (sum_nonneg fun s _ => mul_nonneg (hw.nonneg ..) (kn h0 h1 ..)))
  · simp [hw.size C hc, score]

def moved (H : Finset (Word n)) (b : Word n) := H.map (transW b).toEmbedding

lemma memMoved {H : Finset (Word n)} {b t : Word n} :
    t ∈ moved H b ↔ shift n b t ∈ H := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.1 h
    simpa [transW,shift_inv] using hx
  · intro h
    exact mem_map.2 ⟨_, h, shift_inv b t⟩

lemma approximate (H : Finset (Word n)) (hm : 0 < menuMass p H) (hp : 1/2 < p) (h1 : p ≤ 1)
    (d : ℝ) (hd : 0 < d) (R : MenuWeight n → Decoder n)
    (hR : ∀ w, IsMenuLaw H.card w → MenuMAP p w (R w)) :
    ∃ w, IsMenuLaw H.card w ∧ gradingError p w (R w) ≤
      p^n * (1 + (Fintype.card (Word n) : ℝ)*d) / menuMass p H - p^n := by
  classical
  let N : ℝ := Fintype.card (Word n)
  let m := menuMass p H
  have hN : 0 < N := by dsimp [N]; rw [cardW]; positivity
  have hp0 : 0 < p := by linarith
  have hk := kn (n := n) hp0.le h1
  let D := N * (m + H.card*d)
  have hden : 0 < m + H.card*d := add_pos_of_pos_of_nonneg hm (by positivity)
  have hD : 0 < D := mul_pos hN hden
  let U (b t : Word n) := if shift n b t ∈ H then channel p n b t + d else 0
  let S (C : Finset (Word n)) := univ.filter (fun b => moved H b = C)
  let w : MenuWeight n := fun C t => (∑ b ∈ S C, U b t) / D
  have wnon (b t : Word n) : 0 ≤ U b t := by dsimp [U]; split <;> linarith [hk b t]
  have hw : IsMenuLaw H.card w := by
    constructor
    · intro C t
      exact div_nonneg (sum_nonneg fun b _ => wnon b t) hD.le
    · intro C t ht
      have h (b) (hb : b ∈ S C) : U b t = 0 := by
        have e := (mem_filter.1 hb).2
        have hu : shift n b t ∉ H := fun h => ht (e ▸ memMoved.2 h)
        simp [U,hu]
      simp [w,sum_eq_zero h]
    · intro C hc t
      have e : S C = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro b hb
        apply hc
        rw [← (mem_filter.1 hb).2]
        simp [moved]
      simp [w,e]
    · intro t
      have hu : ∑ b, U b t = m + H.card*d := by
        calc
          _ = ∑ x, if x ∈ H then channel p n (zero n) x + d else 0 := by
            apply Fintype.sum_equiv (transW t)
            intro b
            change U b t = if shift n t b ∈ H then channel p n (zero n) (shift n t b) + d else 0
            rw [shift_comm t b, shifted]
          _ = _ := by rw [sum_ite_mem_eq]; simp [sum_add_distrib,menuMass,m]
      change (∑ C, (∑ b ∈ univ.filter (fun b => moved H b = C), U b t) / D) = N⁻¹
      rw [← sum_div, sum_fiberwise, hu]
      dsimp only [D]
      field_simp
  refine ⟨w,hw,?_⟩
  let g := R w
  have hg : MenuMAP p w g := hR w hw
  have ws (C) (t s : Word n) : w C t * channel p n t s =
      (∑ b ∈ S C, U b t * channel p n t s) / D := by
    rw [← sum_mul]; dsimp only [w]; ring
  have ub (b t s : Word n) : U b t * channel p n t s ≤ (channel p n b s + d)*p^n := by
    dsimp only [U]
    split
    · nlinarith [tri hp h1 b t s, mul_le_mul_of_nonneg_left (kbound hp h1 t s).1 hd.le]
    · rw [zero_mul]; exact mul_nonneg (by linarith [hk b s]) (pow_nonneg hp0.le n)
  have strict (b t s : Word n) (hs : shift n b s ∈ H) (hne : t ≠ s) :
      U b t * channel p n t s < U b s * channel p n s s := by
    simp only [U, if_pos hs, kd]
    split
    · nlinarith [tri hp h1 b t s, mul_lt_mul_of_pos_left ((kbound hp h1 t s).2 hne) hd]
    · rw [zero_mul]; exact mul_pos (by linarith [hk b s]) (pow_pos hp0 n)
  have fixes (C s) (hpos : 0 < w C s) : g C s = s := by
    have hs : s ∈ C := by by_contra h; rw [hw.support C s h] at hpos; exact lt_irrefl _ hpos
    have hS : (S C).Nonempty := by
      by_contra! h
      simp [w,h] at hpos
    by_contra h
    have hh := hg C s s
    rw [ws,ws] at hh
    apply (not_lt_of_ge hh)
    apply (div_lt_div_iff_of_pos_right hD).2
    apply sum_lt_sum_of_nonempty hS
    intro b hb
    exact strict _ _ _ (memMoved.1 ((mem_filter.1 hb).2 ▸ hs)) h
  change gradingError p w g ≤ _
  rw [errorExact hw g fixes]
  apply sub_le_sub_right
  calc
    _ ≤ ∑ C, ∑ s, (∑ b ∈ S C, (channel p n b s + d)*p^n) / D := by
      apply sum_le_sum
      intro C _
      apply sum_le_sum
      intro s _
      rw [score,ws]
      exact div_le_div_of_nonneg_right (sum_le_sum fun b _ => ub b _ _) hD.le
    _ = (N * ((1 + N*d)*p^n)) / D := by
      simp_rw [← sum_div]
      congr 1
      rw [sum_comm]
      simp only [S, sum_fiberwise]
      rw [sum_comm]
      simp [← sum_mul,sum_add_distrib,rows,N]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hD hm).2
      dsimp only [D]
      change N * ((1+N*d)*p^n)*m ≤ p^n*(1+N*d)*(N*(m+H.card*d))
      have hpos : 0 ≤ p^n*(1+N*d)*N*(H.card*d) := by positivity
      linarith only [hpos]

lemma heavy {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 2^n) (hp : 1/2 < p) (h1 : p ≤ 1) :
    ∃ H : Finset (Word n), H.card = a ∧ Heaviest p H ∧ 0 < menuMass p H := by
  classical
  have hn : a ≤ (univ : Finset (Word n)).card := by simpa [cardW] using hb
  obtain ⟨B,hz,_,hb'⟩ := exists_subsuperset_card_eq (subset_univ ({zero n} : Finset (Word n)))
    (by simpa using ha) hn
  let L := (univ : Finset (Finset (Word n))).filter (fun C => C.card = a)
  obtain ⟨H,hH,hmax⟩ := L.exists_max_image (menuMass p) ⟨B,by simp [L,hb']⟩
  have hc := (mem_filter.1 hH).2
  have he : Heaviest p H := fun C h => hmax C (by simp [L,h,hc])
  refine ⟨H,hc,he,?_⟩
  have hp0 : 0 < p := by linarith
  have hmass : p^n ≤ menuMass p B := by
    rw [← kd (p := p) (zero n)]
    apply single_le_sum (fun x _ => kn hp0.le h1 (zero n) x)
    exact hz (mem_singleton_self _)
  exact (pow_pos hp0 n).trans_le (hmass.trans (he B (hb'.trans hc.symm)))

end OMAmo260286

theorem OMA.solution : type_of% @OMA.S_mo_260286.main := by
  classical
  intro n a p ha hb hp h1
  obtain ⟨H,hc,he,hm⟩ := OMAmo260286.heavy ha hb hp h1
  refine ⟨H,hc,he,?_⟩
  subst a
  intro R hR
  constructor
  · rintro x ⟨w,hw,rfl⟩
    exact OMAmo260286.lower rfl he hm hp h1 hw (hR w hw)
  · intro x hx
    by_contra! h
    let N : ℝ := Fintype.card (OMA.S_mo_260286.Word n)
    let m := OMA.S_mo_260286.menuMass p H
    have hN : 0 < N := by dsimp [N]; rw [OMAmo260286.cardW]; positivity
    have hpow : 0 < p^n := pow_pos (by linarith) n
    change p^n / m - p^n < x at h
    let d := ((x - (p^n / m - p^n))*m) / (2*p^n*N)
    have hd : 0 < d := div_pos (mul_pos (sub_pos.2 h) hm) (by positivity)
    obtain ⟨w,hw,hw'⟩ := OMAmo260286.approximate H hm hp h1 d hd R hR
    have hle := (hx ⟨w,hw,rfl⟩).trans hw'
    change x ≤ p^n * (1+N*d)/m - p^n at hle
    have heq : p^n * (1+N*d)/m - p^n = (x + (p^n/m - p^n))/2 := by
      dsimp only [d]
      have hm0 : m ≠ 0 := ne_of_gt hm
      field_simp [ne_of_gt hpow, ne_of_gt hN, hm0]
      ring
    linarith
