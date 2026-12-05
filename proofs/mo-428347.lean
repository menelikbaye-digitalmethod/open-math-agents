import OMAStatements.S_mo_428347

-- Problem: Does there exist a finitely generated, torsion group $G$ with a residually finite ascending HNN extension?
-- Upstream: formal-conjectures statements/mo-428347.lean:0 (declaration OMA.S_mo_428347.main)
-- Credit: @samuelkahessay (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# MathOverflow 428347: a residually finite ascending HNN extension of a finitely generated
torsion group

The base group `G` is generated, inside `∏ₙ Perm(Matₙ)` with `Matₙ` the `ZMod 7`-valued matrices
indexed by level `n` of the binary tree, by the row permutations coming from the first Grigorchuk
group and by the translation by the identity matrix. So `G` is `R ⋊ Γ` for `R` the span of `Γ`.
The endomorphism is conjugation by `D(Y) = Y - 2 • Y ∘ u` with `u = a·x`, `x = (a, x)`. It maps
`G` into `G` because `b + c + d - 1 = 2x`. The translation by the identity matrix is not in its
image, because the column supports of the translation parts of `G` stay bounded while `u` acts
with a single cycle on each level. Each level is a finite quotient on which `φ` is induced by
conjugation, which gives residual finiteness of the HNN extension. Torsion of `Γ` is proved by
a length descent on alternating words.
-/


namespace OMA428347

/-! ## The first Grigorchuk group acting on finite binary words -/

inductive L
  | a | b | c | d
  deriving DecidableEq

/-- The generators acting on finite binary words; the head of the list is the top level. -/
def gen : L → List Bool → List Bool
  | _, [] => []
  | .a, β :: t => (!β) :: t
  | .b, false :: t => false :: gen .a t
  | .b, true :: t => true :: gen .c t
  | .c, false :: t => false :: gen .a t
  | .c, true :: t => true :: gen .d t
  | .d, false :: t => false :: t
  | .d, true :: t => true :: gen .b t

@[simp] theorem gen_nil (l : L) : gen l [] = [] := by cases l <;> rfl

theorem gen_gen (l : L) (w : List Bool) : gen l (gen l w) = w := by
  induction w generalizing l with
  | nil => simp
  | cons β t ih => cases l <;> cases β <;> simp [gen, ih]

theorem gen_length (l : L) (w : List Bool) : (gen l w).length = w.length := by
  induction w generalizing l with
  | nil => simp
  | cons β t ih => cases l <;> cases β <;> simp [gen, ih]

def genP (l : L) : Equiv.Perm (List Bool) := Function.Involutive.toPerm (gen l) (gen_gen l)

@[simp] theorem genP_apply (l : L) (w : List Bool) : genP l w = gen l w := rfl

theorem genP_mul_self (l : L) : genP l * genP l = 1 := by
  ext w : 1
  simp [gen_gen]

theorem genP_inv (l : L) : (genP l)⁻¹ = genP l :=
  inv_eq_of_mul_eq_one_right (genP_mul_self l)

def ev (w : List L) : Equiv.Perm (List Bool) := (w.map genP).prod

@[simp] theorem ev_nil : ev [] = 1 := rfl
@[simp] theorem ev_cons (l : L) (w : List L) : ev (l :: w) = genP l * ev w := by simp [ev]
@[simp] theorem ev_append (u v : List L) : ev (u ++ v) = ev u * ev v := by simp [ev]

theorem ev_reverse (w : List L) : (ev w)⁻¹ = ev w.reverse := by
  induction w with
  | nil => simp
  | cons l r ih => simp [mul_inv_rev, ih, genP_inv]

/-! ## Sections of words -/

def outL : L → Bool → Bool
  | .a, β => !β
  | _, β => β

def contrib : L → Bool → List L
  | .a, _ => []
  | .b, false => [.a]
  | .b, true => [.c]
  | .c, false => [.a]
  | .c, true => [.d]
  | .d, false => []
  | .d, true => [.b]

theorem gen_cons (l : L) (β : Bool) (t : List Bool) :
    gen l (β :: t) = outL l β :: ev (contrib l β) t := by
  cases l <;> cases β <;> simp [gen, outL, contrib]

def out : List L → Bool → Bool
  | [], β => β
  | l :: r, β => outL l (out r β)

def sec : List L → Bool → List L
  | [], _ => []
  | l :: r, β => contrib l (out r β) ++ sec r β

theorem ev_apply_cons (w : List L) (β : Bool) (t : List Bool) :
    ev w (β :: t) = out w β :: ev (sec w β) t := by
  induction w generalizing β t with
  | nil => simp [out, sec]
  | cons l r ih => simp [ih, gen_cons, out, sec, Equiv.Perm.mul_apply]

theorem ev_apply_nil (w : List L) : ev w [] = [] := by
  induction w with
  | nil => rfl
  | cons l r ih => simp [ih, Equiv.Perm.mul_apply]

theorem pow_apply_cons (w : List L) (hout : ∀ β, out w β = β) (k : ℕ) (β : Bool)
    (t : List Bool) : (ev w ^ k) (β :: t) = β :: (ev (sec w β) ^ k) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, ev_apply_cons, hout, pow_succ',
      Equiv.Perm.mul_apply]

theorem pow_apply_nil (w : List L) (k : ℕ) : (ev w ^ k) [] = [] := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, ev_apply_nil]

theorem fin_of_sec (w : List L) (hout : ∀ β, out w β = β)
    (h : ∀ β, IsOfFinOrder (ev (sec w β))) : IsOfFinOrder (ev w) := by
  obtain ⟨n0, hn0, e0⟩ := isOfFinOrder_iff_pow_eq_one.mp (h false)
  obtain ⟨n1, hn1, e1⟩ := isOfFinOrder_iff_pow_eq_one.mp (h true)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n0 * n1, Nat.mul_pos hn0 hn1, ?_⟩
  ext z : 1
  cases z with
  | nil => simp [pow_apply_nil]
  | cons β t =>
    rw [pow_apply_cons w hout]
    cases β
    · rw [pow_mul, e0, one_pow]; rfl
    · rw [mul_comm, pow_mul, e1, one_pow]; rfl

/-! ## Alternating words `a x₁ a x₂ ⋯ a xₘ` -/

inductive N
  | b | c | d
  deriving DecidableEq

def N.toL : N → L
  | .b => .b
  | .c => .c
  | .d => .d

theorem N.toL_ne (x : N) : x.toL ≠ .a := by cases x <;> simp [N.toL]

theorem L.eq_toL (l : L) (h : l ≠ .a) : ∃ x : N, l = x.toL := by
  cases l
  · exact absurd rfl h
  · exact ⟨.b, rfl⟩
  · exact ⟨.c, rfl⟩
  · exact ⟨.d, rfl⟩

def F : List N → List L
  | [] => []
  | x :: xs => .a :: x.toL :: F xs

@[simp] theorem F_nil : F [] = [] := rfl
@[simp] theorem F_cons (x : N) (xs : List N) : F (x :: xs) = .a :: x.toL :: F xs := rfl

theorem F_append (u v : List N) : F (u ++ v) = F u ++ F v := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih]

theorem out_append (u v : List L) (β : Bool) : out (u ++ v) β = out u (out v β) := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [out, ih]

theorem sec_append (u v : List L) (β : Bool) :
    sec (u ++ v) β = sec u (out v β) ++ sec v β := by
  induction u with
  | nil => simp [sec]
  | cons l u ih => simp [sec, ih, out_append]

theorem out_not (w : List L) (β : Bool) : out w (!β) = !(out w β) := by
  induction w with
  | nil => rfl
  | cons l r ih => cases l <;> simp [out, ih, outL]

theorem out_F_cons (x : N) (xs : List N) (β : Bool) :
    out (F (x :: xs)) β = !(out (F xs) β) := by
  cases x <;> simp [out, outL, N.toL]

theorem out_F (xs : List N) (β : Bool) :
    out (F xs) β = if Even xs.length then β else !β := by
  induction xs with
  | nil => simp [out]
  | cons x xs ih =>
    rw [out_F_cons, ih, List.length_cons]
    by_cases h : Even xs.length
    · have : ¬ Even (xs.length + 1) := by simpa [Nat.even_add_one] using h
      simp [h, this]
    · have : Even (xs.length + 1) := by simpa [Nat.even_add_one] using h
      simp [h, this]

theorem sec_F_cons (x : N) (xs : List N) (β : Bool) :
    sec (F (x :: xs)) β = contrib x.toL (out (F xs) β) ++ sec (F xs) β := by
  simp [sec, contrib]

/-! ## Weights -/

def wt (f : L → ℕ) (w : List L) : ℕ := (w.map f).sum

@[simp] theorem wt_nil (f : L → ℕ) : wt f [] = 0 := rfl
@[simp] theorem wt_cons (f : L → ℕ) (l : L) (w : List L) : wt f (l :: w) = f l + wt f w := by
  simp [wt]
@[simp] theorem wt_append (f : L → ℕ) (u v : List L) : wt f (u ++ v) = wt f u + wt f v := by
  simp [wt]

theorem length_eq_wt (w : List L) : w.length = wt (fun _ => 1) w := by
  induction w with
  | nil => rfl
  | cons l r ih => simp [ih]; omega

def fμ : L → ℕ
  | .a => 0
  | _ => 1

def fν : L → ℕ
  | .a => 0
  | .b => 2
  | .c => 1
  | .d => 0

def wN : N → ℕ
  | .b => 2
  | .c => 1
  | .d => 0

def νN (xs : List N) : ℕ := (xs.map wN).sum

@[simp] theorem fμ_a : fμ .a = 0 := rfl
@[simp] theorem fμ_toL (x : N) : fμ x.toL = 1 := by cases x <;> rfl
@[simp] theorem fν_a : fν .a = 0 := rfl
@[simp] theorem fν_toL (x : N) : fν x.toL = wN x := by cases x <;> rfl

@[simp] theorem νN_nil : νN [] = 0 := rfl
@[simp] theorem νN_cons (x : N) (xs : List N) : νN (x :: xs) = wN x + νN xs := by simp [νN]

theorem wt_fμ_F (xs : List N) : wt fμ (F xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih, fμ, N.toL] <;> omega

theorem wt_fν_F (xs : List N) : wt fν (F xs) = νN xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih, fν, N.toL, wN]

theorem length_F (xs : List N) : (F xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

theorem pair_sum (f : L → ℕ) (xs : List N) (β : Bool) :
    wt f (sec (F xs) β) + wt f (sec (F xs) (!β)) =
      (xs.map (fun x => wt f (contrib x.toL true) + wt f (contrib x.toL false))).sum := by
  induction xs with
  | nil => simp [sec]
  | cons x xs ih =>
    rw [sec_F_cons, sec_F_cons, out_not, wt_append, wt_append, List.map_cons, List.sum_cons,
      ← ih]
    rcases Bool.eq_false_or_eq_true (out (F xs) β) with h | h <;> simp [h] <;> omega

theorem mu_contrib_true (x : N) : wt fμ (contrib x.toL true) = 1 := by
  cases x <;> rfl

theorem mu_contrib_false (x : N) : wt fμ (contrib x.toL false) = 0 := by
  cases x <;> rfl

theorem mu_sec_even : ∀ (xs : List N) (β : Bool), Even xs.length →
    2 * wt fμ (sec (F xs) β) = xs.length
  | [], β, _ => by simp [sec]
  | [x], β, h => by simp at h
  | x :: y :: zs, β, h => by
    have hz : Even zs.length := by
      simp only [List.length_cons] at h
      simpa [Nat.even_add_one] using h
    have ih := mu_sec_even zs β hz
    rw [sec_F_cons, out_F_cons, sec_F_cons, wt_append, wt_append]
    rcases Bool.eq_false_or_eq_true (out (F zs) β) with h' | h' <;>
      simp only [h', Bool.not_true, Bool.not_false, mu_contrib_true, mu_contrib_false,
        List.length_cons] <;> omega

theorem sec_F_double (xs : List N) (β : Bool) (h : ¬ Even xs.length) :
    sec (F (xs ++ xs)) β = sec (F xs) (!β) ++ sec (F xs) β := by
  rw [F_append, sec_append, out_F, if_neg h]

def lenN : N → ℕ
  | .b => 2
  | .c => 2
  | .d => 1

def twN : N → ℕ
  | .b => 1
  | .c => 0
  | .d => 2

theorem double_mu (xs : List N) (β : Bool) (h : ¬ Even xs.length) :
    wt fμ (sec (F (xs ++ xs)) β) = xs.length := by
  rw [sec_F_double xs β h, wt_append, add_comm, pair_sum]
  simp only [mu_contrib_true, mu_contrib_false]
  simp

theorem double_len (xs : List N) (β : Bool) (h : ¬ Even xs.length) :
    (sec (F (xs ++ xs)) β).length = (xs.map lenN).sum := by
  rw [length_eq_wt, sec_F_double xs β h, wt_append, add_comm, pair_sum]
  congr 1
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

theorem double_nu (xs : List N) (β : Bool) (h : ¬ Even xs.length) :
    wt fν (sec (F (xs ++ xs)) β) = (xs.map twN).sum := by
  rw [sec_F_double xs β h, wt_append, add_comm, pair_sum]
  congr 1
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

theorem lenN_sum (xs : List N) : (xs.map lenN).sum + xs.count .d = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [lenN] <;> omega

theorem twN_lt (xs : List N) (hd : N.d ∉ xs) (hne : xs ≠ []) :
    (xs.map twN).sum < νN xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    have hd' : N.d ∉ xs := fun h => hd (List.mem_cons_of_mem _ h)
    have hx : x ≠ N.d := fun h => hd (h ▸ List.mem_cons_self)
    by_cases hne' : xs = []
    · subst hne'
      cases x <;> simp_all [twN, wN]
    · have := ih hd' hne'
      cases x <;> simp_all [twN, wN] <;> omega

/-! ## Reducing an arbitrary word to an alternating one -/

theorem klein (t : List Bool) :
    gen .b (gen .c t) = gen .d t ∧ gen .c (gen .b t) = gen .d t ∧
    gen .b (gen .d t) = gen .c t ∧ gen .d (gen .b t) = gen .c t ∧
    gen .c (gen .d t) = gen .b t ∧ gen .d (gen .c t) = gen .b t := by
  induction t with
  | nil => simp
  | cons β t ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    cases β <;> simp [gen, gen_gen, h1, h2, h3, h4, h5, h6]

def mergeL : L → L → List L
  | .b, .c => [.d]
  | .c, .b => [.d]
  | .b, .d => [.c]
  | .d, .b => [.c]
  | .c, .d => [.b]
  | .d, .c => [.b]
  | _, _ => []

theorem ev_merge (x y : L) (hx : x ≠ .a) (hy : y ≠ .a) :
    genP x * genP y = ev (mergeL x y) := by
  ext t : 1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := klein t
  cases x <;> cases y <;> simp_all [mergeL, Equiv.Perm.mul_apply, gen_gen]

theorem merge_mu (x y : L) : wt fμ (mergeL x y) ≤ 1 := by
  cases x <;> cases y <;> simp [mergeL, fμ]

theorem merge_len (x y : L) : (mergeL x y).length ≤ 1 := by
  cases x <;> cases y <;> simp [mergeL]

theorem shapes (w : List L) (hAA : ¬ ∃ p q, w = p ++ L.a :: L.a :: q)
    (hXY : ¬ ∃ p q x y, x ≠ L.a ∧ y ≠ L.a ∧ w = p ++ x :: y :: q) :
    (∃ ys, w = F ys) ∨ (∃ ys, w = F ys ++ [L.a]) ∨ (∃ y ys, w = N.toL y :: F ys) ∨
      (∃ y ys, w = N.toL y :: (F ys ++ [L.a])) := by
  induction w with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons l r ih =>
    have hAA' : ¬ ∃ p q, r = p ++ L.a :: L.a :: q := by
      rintro ⟨p, q, rfl⟩; exact hAA ⟨l :: p, q, rfl⟩
    have hXY' : ¬ ∃ p q x y, x ≠ L.a ∧ y ≠ L.a ∧ r = p ++ x :: y :: q := by
      rintro ⟨p, q, x, y, hx, hy, rfl⟩; exact hXY ⟨l :: p, q, x, y, hx, hy, rfl⟩
    by_cases hl : l = L.a
    · subst hl
      rcases ih hAA' hXY' with ⟨ys, rfl⟩ | ⟨ys, rfl⟩ | ⟨y, ys, rfl⟩ | ⟨y, ys, rfl⟩
      · cases ys with
        | nil => exact Or.inr (Or.inl ⟨[], rfl⟩)
        | cons y ys => exact absurd ⟨[], y.toL :: F ys, rfl⟩ hAA
      · cases ys with
        | nil => exact absurd ⟨[], [], rfl⟩ hAA
        | cons y ys => exact absurd ⟨[], y.toL :: (F ys ++ [L.a]), rfl⟩ hAA
      · exact Or.inl ⟨y :: ys, rfl⟩
      · exact Or.inr (Or.inl ⟨y :: ys, rfl⟩)
    · obtain ⟨x, rfl⟩ := L.eq_toL l hl
      rcases ih hAA' hXY' with ⟨ys, rfl⟩ | ⟨ys, rfl⟩ | ⟨y, ys, rfl⟩ | ⟨y, ys, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨x, ys, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, ys, rfl⟩))
      · exact absurd ⟨[], F ys, x.toL, y.toL, x.toL_ne, y.toL_ne, rfl⟩ hXY
      · exact absurd ⟨[], F ys ++ [L.a], x.toL, y.toL, x.toL_ne, y.toL_ne, rfl⟩ hXY

theorem isOfFinOrder_genP (l : L) : IsOfFinOrder (genP l) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by rw [pow_two, genP_mul_self]⟩

/-- The admissible alternating words for a word `w`. -/
def Cond (w : List L) (ys : List N) : Prop :=
  ys.length ≤ wt fμ w ∧
    (ys.length = wt fμ w → νN ys = wt fν w ∧ 2 * wt fμ w ≤ w.length)

theorem cond_of_lt {w w' : List L} (h : wt fμ w' < wt fμ w) {ys : List N} (hc : Cond w' ys) :
    Cond w ys := by
  obtain ⟨h1, _⟩ := hc
  exact ⟨by omega, fun h' => by omega⟩

theorem cond_of_eq {w w' : List L} (hμ : wt fμ w' = wt fμ w) (hν : wt fν w' = wt fν w)
    (hl : w'.length ≤ w.length) {ys : List N} (hc : Cond w' ys) : Cond w ys := by
  obtain ⟨h1, h2⟩ := hc
  refine ⟨by omega, fun h' => ?_⟩
  obtain ⟨h3, h4⟩ := h2 (by omega)
  exact ⟨by omega, by omega⟩

theorem conj_fin {x y : Equiv.Perm (List Bool)} (c : Equiv.Perm (List Bool))
    (h : c * x * c⁻¹ = y) (hx : IsOfFinOrder x) : IsOfFinOrder y :=
  IsConj.isOfFinOrder (isConj_iff.mpr ⟨c, h⟩) hx

theorem red_aux : ∀ (n : ℕ) (w : List L), w.length < n →
    (∀ ys, Cond w ys → IsOfFinOrder (ev (F ys))) → IsOfFinOrder (ev w) := by
  intro n
  induction n with
  | zero => intro w h; omega
  | succ n ih =>
    intro w hw hP
    by_cases hAA : ∃ p q, w = p ++ L.a :: L.a :: q
    · obtain ⟨p, q, rfl⟩ := hAA
      have e : ev (p ++ L.a :: L.a :: q) = ev (p ++ q) := by
        simp only [ev_append, ev_cons]
        rw [← mul_assoc (genP L.a), genP_mul_self, one_mul]
      rw [e]
      refine ih (p ++ q) (by simp at hw ⊢; omega) (fun ys hc => hP ys ?_)
      exact cond_of_eq (by simp) (by simp) (by simp; omega) hc
    by_cases hXY : ∃ p q x y, x ≠ L.a ∧ y ≠ L.a ∧ w = p ++ x :: y :: q
    · obtain ⟨p, q, x, y, hx, hy, rfl⟩ := hXY
      have e : ev (p ++ x :: y :: q) = ev (p ++ mergeL x y ++ q) := by
        simp only [ev_append, ev_cons]
        rw [← ev_merge x y hx hy]
        group
      rw [e]
      have hm := merge_mu x y
      have hl := merge_len x y
      refine ih _ (by simp at hw ⊢; omega) (fun ys hc => hP ys (cond_of_lt ?_ hc))
      have hx' : fμ x = 1 := by cases x <;> simp_all [fμ]
      have hy' : fμ y = 1 := by cases y <;> simp_all [fμ]
      simp only [wt_append, wt_cons]
      omega
    rcases shapes w hAA hXY with ⟨ys, rfl⟩ | ⟨ys, rfl⟩ | ⟨y, ys, rfl⟩ | ⟨y, ys, rfl⟩
    · exact hP ys ⟨by rw [wt_fμ_F], fun _ => ⟨by rw [wt_fν_F], by rw [wt_fμ_F, length_F]⟩⟩
    · cases ys with
      | nil => simpa using isOfFinOrder_genP L.a
      | cons y ys =>
        have e : genP L.a * ev (y.toL :: F ys) * (genP L.a)⁻¹ = ev (F (y :: ys) ++ [L.a]) := by
          simp [genP_inv, mul_assoc]
        refine conj_fin _ e (ih _ ?_ (fun zs hc => hP zs (cond_of_eq ?_ ?_ ?_ hc)))
        · simp [length_F] at hw ⊢; omega
        · simp [fμ]
        · simp [fν]
        · simp [length_F]
    · by_cases hys : ys = []
      · subst hys
        simpa using isOfFinOrder_genP y.toL
      obtain ⟨ys', z, rfl⟩ : ∃ ys' z, ys = ys' ++ [z] :=
        ⟨ys.dropLast, ys.getLast hys, (List.dropLast_append_getLast hys).symm⟩
      have e : genP y.toL * ev (F ys' ++ [L.a] ++ mergeL z.toL y.toL) * (genP y.toL)⁻¹ =
          ev (y.toL :: F (ys' ++ [z])) := by
        rw [ev_append, ← ev_merge z.toL y.toL z.toL_ne y.toL_ne, F_append]
        simp only [ev_append, ev_cons, F_cons, F_nil, ev_nil, genP_inv, mul_one, mul_assoc,
          genP_mul_self]
      have hm := merge_mu z.toL y.toL
      have hlm := merge_len z.toL y.toL
      refine conj_fin _ e (ih _ ?_ (fun zs hc => hP zs (cond_of_lt ?_ hc)))
      · simp only [List.length_append, List.length_cons, List.length_nil, length_F, F_append]
          at hw ⊢
        omega
      · simp only [F_append, wt_append, wt_cons, wt_nil, wt_fμ_F, fμ_a, fμ_toL,
          List.length_cons, List.length_nil]
        omega
    · have e : genP L.a * ev (F (y :: ys)) * (genP L.a)⁻¹ = ev (y.toL :: (F ys ++ [L.a])) := by
        simp [genP_inv, ← mul_assoc, genP_mul_self]
      refine conj_fin _ e (hP (y :: ys) ⟨?_, fun _ => ⟨?_, ?_⟩⟩)
      · simp [wt_fμ_F]
      · simp [wt_fν_F]
      · simp [wt_fμ_F, length_F]; omega

/-! ## Every element of the Grigorchuk group has finite order -/

def M (xs : List N) : ℕ := xs.length ^ 2 + νN xs

theorem νN_le (xs : List N) : νN xs ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases x <;> simp [wN] <;> omega

theorem M_lt_of_length_lt {ys xs : List N} (h : ys.length < xs.length) : M ys < M xs := by
  have h1 := νN_le ys
  have h2 : (ys.length + 1) ^ 2 ≤ xs.length ^ 2 := Nat.pow_le_pow_left h 2
  unfold M
  nlinarith

theorem main_aux : ∀ (n : ℕ) (xs : List N), M xs < n → IsOfFinOrder (ev (F xs)) := by
  intro n
  induction n with
  | zero => intro xs h; omega
  | succ n ih =>
    intro xs hxs
    have IH : ∀ ys, M ys < M xs → IsOfFinOrder (ev (F ys)) := fun ys h => ih ys (by omega)
    by_cases he : Even xs.length
    · by_cases hne : xs = []
      · subst hne
        simp
      · have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
        apply fin_of_sec (F xs) (fun β => by rw [out_F, if_pos he])
        intro β
        refine red_aux _ _ (Nat.lt_succ_self _) (fun ys hc => IH ys (M_lt_of_length_lt ?_))
        have h1 := hc.1
        have h2 := mu_sec_even xs β he
        omega
    · have hne : xs ≠ [] := by rintro rfl; simp at he
      have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
      have h2 : IsOfFinOrder (ev (F (xs ++ xs))) := by
        apply fin_of_sec (F (xs ++ xs)) (fun β => by
          rw [out_F, if_pos (by rw [List.length_append]; exact Even.add_self _)])
        intro β
        refine red_aux _ _ (Nat.lt_succ_self _) (fun ys hc => IH ys ?_)
        obtain ⟨h1, h3⟩ := hc
        rw [double_mu xs β he] at h1 h3
        rcases Nat.lt_or_ge ys.length xs.length with hl | hl
        · exact M_lt_of_length_lt hl
        · have heq : ys.length = xs.length := le_antisymm h1 hl
          obtain ⟨h4, h5⟩ := h3 heq
          rw [double_nu xs β he] at h4
          rw [double_len xs β he] at h5
          have hc := lenN_sum xs
          have hd : N.d ∉ xs := by
            intro hmem
            have := List.count_pos_iff.mpr hmem
            omega
          have := twN_lt xs hd hne
          unfold M
          rw [heq, h4]
          omega
      rw [F_append, ev_append, ← pow_two] at h2
      exact (isOfFinOrder_pow.mp h2).resolve_right (by norm_num)

theorem ev_fin (w : List L) : IsOfFinOrder (ev w) :=
  red_aux (w.length + 1) w (Nat.lt_succ_self _)
    (fun ys _ => main_aux (M ys + 1) ys (Nat.lt_succ_self _))




/-! ## The tree automorphism `x = (a, x)` and the element `u = a x` -/

def xf : List Bool → List Bool
  | [] => []
  | false :: t => false :: gen .a t
  | true :: t => true :: xf t

theorem xf_xf (w : List Bool) : xf (xf w) = w := by
  induction w with
  | nil => rfl
  | cons β t ih => cases β <;> simp [xf, gen_gen, ih]

theorem xf_length (w : List Bool) : (xf w).length = w.length := by
  induction w with
  | nil => rfl
  | cons β t ih => cases β <;> simp [xf, gen_length, ih]

def xP : Equiv.Perm (List Bool) := Function.Involutive.toPerm xf xf_xf

@[simp] theorem xP_apply (w : List Bool) : xP w = xf w := rfl

theorem xP_mul_self : xP * xP = 1 := by
  ext w : 1
  simp [xf_xf]

/-- At every vertex two of `b, c, d` act as `x` and the third trivially, or all four act trivially. -/
theorem bcd_x (z : List Bool) :
    (gen .b z = xf z ∧ gen .c z = xf z ∧ gen .d z = z) ∨
    (gen .b z = xf z ∧ gen .c z = z ∧ gen .d z = xf z) ∨
    (gen .b z = z ∧ gen .c z = xf z ∧ gen .d z = xf z) ∨
    (xf z = z ∧ gen .b z = z ∧ gen .c z = z ∧ gen .d z = z) := by
  induction z with
  | nil => simp [xf]
  | cons β t ih =>
    cases β
    · left; simp [gen, xf]
    · rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
      · right; left; simp [gen, xf, h1, h2, h3]
      · right; right; left; simp [gen, xf, h1, h2, h3]
      · left; simp [gen, xf, h1, h2, h3]
      · right; right; right; simp [gen, xf, h0, h1, h2, h3]

def uP : Equiv.Perm (List Bool) := genP .a * xP

theorem uP_false (t : List Bool) : uP (false :: t) = true :: gen .a t := by
  simp [uP, Equiv.Perm.mul_apply, xf, gen]

theorem uP_true (t : List Bool) : uP (true :: t) = false :: xf t := by
  simp [uP, Equiv.Perm.mul_apply, xf, gen]

theorem uP_nil_pow (k : ℕ) : (uP ^ k) [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [uP, Equiv.Perm.mul_apply, xf]

theorem uP_sq_true (t : List Bool) : (uP ^ 2) (true :: t) = true :: uP t := by
  rw [pow_two, Equiv.Perm.mul_apply, uP_true, uP_false]
  rfl

theorem uP_sq_false (t : List Bool) :
    (uP ^ 2) (false :: t) = false :: (xP * uP * xP) t := by
  rw [pow_two, Equiv.Perm.mul_apply, uP_false, uP_true]
  simp [uP, Equiv.Perm.mul_apply, xf_xf]

theorem xP_inv : xP⁻¹ = xP := inv_eq_of_mul_eq_one_right xP_mul_self

theorem uP_pow_even (β : Bool) (t : List Bool) (j : ℕ) :
    (uP ^ (2 * j)) (β :: t) = β :: ((if β then uP else xP * uP * xP) ^ j) t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply]
    cases β
    · rw [uP_sq_false, ih, pow_succ, Equiv.Perm.mul_apply]
      rfl
    · rw [uP_sq_true, ih, pow_succ, Equiv.Perm.mul_apply]
      rfl

theorem uP_orbit : ∀ (n : ℕ) (z : List Bool), z.length = n → ∀ k : ℕ,
    (uP ^ k) z = z ↔ 2 ^ n ∣ k := by
  intro n
  induction n with
  | zero =>
    intro z hz k
    rw [List.length_eq_zero_iff] at hz
    subst hz
    simp [uP_nil_pow]
  | succ n ih =>
    intro z hz k
    obtain ⟨β, t, rfl⟩ : ∃ β t, z = β :: t := by
      cases z with
      | nil => simp at hz
      | cons β t => exact ⟨β, t, rfl⟩
    have ht : t.length = n := by simpa using hz
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [uP_pow_even, List.cons.injEq, pow_succ, mul_comm (2 ^ n) 2,
        Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)]
      cases β
      · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
        rw [show xP * uP * xP = xP * uP * xP⁻¹ by rw [xP_inv], conj_pow, xP_inv,
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih (xP t) (by simp [xf_length, ht]) j]
        constructor
        · intro h
          have h' := congrArg xf h
          simpa [xf_xf] using h'
        · intro h
          rw [h]
          simp [xf_xf]
      · simp only [↓reduceIte, true_and]
        exact ih t ht j
    · have hodd : ¬ 2 ^ (n + 1) ∣ 2 * j + 1 := by
        intro h
        have : 2 ∣ 2 * j + 1 := (dvd_pow_self 2 (Nat.succ_ne_zero n)).trans h
        omega
      simp only [hodd, iff_false]
      rw [pow_succ, Equiv.Perm.mul_apply]
      cases β
      · rw [uP_false, uP_pow_even]; simp
      · rw [uP_true, uP_pow_even]; simp

/-! ## Levels of the tree -/

abbrev X (n : ℕ) := {l : List Bool // l.length = n}

instance (n : ℕ) : Fintype (X n) := inferInstanceAs (Fintype (List.Vector Bool n))

def lvl (n : ℕ) (f : List Bool → List Bool) (hf : ∀ w, (f w).length = w.length) : X n → X n :=
  fun z => ⟨f z.1, (hf z.1).trans z.2⟩

def levelGen (n : ℕ) (l : L) : Equiv.Perm (X n) :=
  Function.Involutive.toPerm (lvl n (gen l) (gen_length l)) (fun z => Subtype.ext (gen_gen l z.1))

def levelX (n : ℕ) : Equiv.Perm (X n) :=
  Function.Involutive.toPerm (lvl n xf xf_length) (fun z => Subtype.ext (xf_xf z.1))

def levelU (n : ℕ) : Equiv.Perm (X n) := levelGen n .a * levelX n

def levelEv (n : ℕ) (w : List L) : Equiv.Perm (X n) := (w.map (levelGen n)).prod

@[simp] theorem levelGen_val (n : ℕ) (l : L) (z : X n) : (levelGen n l z).1 = gen l z.1 := rfl

theorem levelEv_val (n : ℕ) (w : List L) (z : X n) : (levelEv n w z).1 = ev w z.1 := by
  induction w with
  | nil => rfl
  | cons l r ih => simp [levelEv, Equiv.Perm.mul_apply] at ih ⊢; rw [ih]

@[simp] theorem levelEv_nil (n : ℕ) : levelEv n [] = 1 := rfl

@[simp] theorem levelEv_cons (n : ℕ) (l : L) (w : List L) :
    levelEv n (l :: w) = levelGen n l * levelEv n w := by simp [levelEv]

@[simp] theorem levelEv_append (n : ℕ) (u v : List L) :
    levelEv n (u ++ v) = levelEv n u * levelEv n v := by simp [levelEv]

theorem levelGen_mul_self (n : ℕ) (l : L) : levelGen n l * levelGen n l = 1 := by
  ext z : 1
  apply Subtype.ext
  simp [Equiv.Perm.mul_apply, gen_gen]

theorem levelEv_inv (n : ℕ) (w : List L) : (levelEv n w)⁻¹ = levelEv n w.reverse := by
  induction w with
  | nil => simp
  | cons l r ih =>
    simp [mul_inv_rev, ih, inv_eq_of_mul_eq_one_right (levelGen_mul_self n l)]

theorem levelU_val (n : ℕ) (z : X n) : (levelU n z).1 = uP z.1 := rfl

theorem levelU_pow_val (n k : ℕ) (z : X n) : ((levelU n ^ k) z).1 = (uP ^ k) z.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, levelU_val, ih, pow_succ',
      Equiv.Perm.mul_apply]

theorem levelU_orbit (n : ℕ) (z : X n) (k : ℕ) : (levelU n ^ k) z = z ↔ 2 ^ n ∣ k := by
  rw [← uP_orbit n z.1 z.2 k, Subtype.ext_iff, levelU_pow_val]

theorem levelEv_pow_one (w : List L) (k : ℕ) (hk : ev w ^ k = 1) (n : ℕ) :
    levelEv n w ^ k = 1 := by
  have key : ∀ (j : ℕ) (z : X n), ((levelEv n w ^ j) z).1 = (ev w ^ j) z.1 := by
    intro j z
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, levelEv_val, ih, pow_succ',
        Equiv.Perm.mul_apply]
  ext z : 1
  apply Subtype.ext
  rw [key, hk]
  rfl

/-! ## Matrices over `ZMod 7` on each level -/

abbrev Y (n : ℕ) := X n → X n → ZMod 7

def rowAct {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) : Y n := fun w z => R (σ⁻¹ w) z

@[simp] theorem rowAct_apply {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) (w z : X n) :
    rowAct σ R w z = R (σ⁻¹ w) z := rfl

theorem rowAct_mul {n : ℕ} (σ τ : Equiv.Perm (X n)) (R : Y n) :
    rowAct (σ * τ) R = rowAct σ (rowAct τ R) := by
  funext w z
  simp [mul_inv_rev, Equiv.Perm.mul_apply]

@[simp] theorem rowAct_one {n : ℕ} (R : Y n) : rowAct 1 R = R := rfl

theorem rowAct_add {n : ℕ} (σ : Equiv.Perm (X n)) (R R' : Y n) :
    rowAct σ (R + R') = rowAct σ R + rowAct σ R' := rfl

theorem rowAct_neg {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) :
    rowAct σ (-R) = -rowAct σ R := rfl

theorem rowAct_sub {n : ℕ} (σ : Equiv.Perm (X n)) (R R' : Y n) :
    rowAct σ (R - R') = rowAct σ R - rowAct σ R' := rfl

@[simp] theorem rowAct_zero {n : ℕ} (σ : Equiv.Perm (X n)) : rowAct σ (0 : Y n) = 0 := rfl

theorem rowAct_inv_self {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) :
    rowAct σ (rowAct σ⁻¹ R) = R := by
  rw [← rowAct_mul, mul_inv_cancel, rowAct_one]

theorem rowAct_self_inv {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) :
    rowAct σ⁻¹ (rowAct σ R) = R := by
  rw [← rowAct_mul, inv_mul_cancel, rowAct_one]

def A {n : ℕ} (σ : Equiv.Perm (X n)) : Equiv.Perm (Y n) where
  toFun := rowAct σ
  invFun := rowAct σ⁻¹
  left_inv R := rowAct_self_inv σ R
  right_inv R := rowAct_inv_self σ R

@[simp] theorem A_apply {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) : A σ R = rowAct σ R := rfl

theorem A_inv_apply {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) : (A σ)⁻¹ R = rowAct σ⁻¹ R := rfl

theorem A_mul {n : ℕ} (σ τ : Equiv.Perm (X n)) : A (σ * τ) = A σ * A τ := by
  ext R : 1
  simp [Equiv.Perm.mul_apply, rowAct_mul]

theorem A_one {n : ℕ} : A (1 : Equiv.Perm (X n)) = 1 := by
  ext R : 1
  rfl

def oneM (n : ℕ) : Y n := fun w z => if w = z then 1 else 0

def Dfun (n : ℕ) (R : Y n) : Y n := fun w z => R w z - 2 * R w (levelU n z)

theorem Dfun_add (n : ℕ) (R R' : Y n) : Dfun n (R + R') = Dfun n R + Dfun n R' := by
  funext w z
  simp [Dfun]
  ring

theorem Dfun_sub (n : ℕ) (R R' : Y n) : Dfun n (R - R') = Dfun n R - Dfun n R' := by
  funext w z
  simp [Dfun]
  ring

@[simp] theorem Dfun_zero (n : ℕ) : Dfun n 0 = 0 := by
  funext w z
  simp [Dfun]

theorem Dfun_rowAct (n : ℕ) (σ : Equiv.Perm (X n)) (R : Y n) :
    Dfun n (rowAct σ R) = rowAct σ (Dfun n R) := rfl

theorem two_pow_two_pow (n : ℕ) : (2 : ZMod 7) ^ (2 ^ n) = 2 ∨ (2 : ZMod 7) ^ (2 ^ n) = 4 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

theorem one_sub_two_pow_ne (n : ℕ) : (1 : ZMod 7) - 2 ^ (2 ^ n) ≠ 0 := by
  rcases two_pow_two_pow n with h | h <;> rw [h] <;> decide

theorem zmod7_cancel : ∀ c y : ZMod 7, c ≠ 0 → c * y = 0 → y = 0 := by decide

theorem two_pow_ne_zero (i : ℕ) : (2 : ZMod 7) ^ i ≠ 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    intro h
    rw [pow_succ] at h
    exact ih (zmod7_cancel 2 _ (by decide) (by rw [mul_comm]; exact h))

theorem Dfun_iter (n : ℕ) (R : Y n) (hR : ∀ w z, R w z = 2 * R w (levelU n z)) (k : ℕ)
    (w z : X n) : R w z = 2 ^ k * R w ((levelU n ^ k) z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [ih, hR, pow_succ (2 : ZMod 7) k, pow_succ' (levelU n) k, Equiv.Perm.mul_apply]
    ring

theorem Dfun_injective (n : ℕ) : Function.Injective (Dfun n) := by
  intro R R' h
  have h0 : Dfun n (R - R') = 0 := by rw [Dfun_sub, h, sub_self]
  have hR : ∀ w z, (R - R') w z = 2 * (R - R') w (levelU n z) := by
    intro w z
    have := congrFun (congrFun h0 w) z
    simp only [Dfun, Pi.zero_apply] at this
    exact sub_eq_zero.mp this
  have key : R - R' = 0 := by
    funext w z
    have e := Dfun_iter n (R - R') hR (2 ^ n) w z
    rw [(levelU_orbit n z (2 ^ n)).mpr dvd_rfl] at e
    have e2 : ((1 : ZMod 7) - 2 ^ (2 ^ n)) * (R - R') w z = 0 := by
      rw [sub_mul, one_mul, ← e, sub_self]
    exact zmod7_cancel _ _ (one_sub_two_pow_ne n) e2
  exact sub_eq_zero.mp key

noncomputable def D (n : ℕ) : Equiv.Perm (Y n) :=
  Equiv.ofBijective (Dfun n) (Finite.injective_iff_bijective.mp (Dfun_injective n))

@[simp] theorem D_apply (n : ℕ) (R : Y n) : D n R = Dfun n R := rfl

/-! ## The ambient residually finite group and the base group `G` -/

abbrev Amb := ∀ n : ℕ, Equiv.Perm (Y n)

def gA (l : L) : Amb := fun n => A (levelGen n l)

def gE (w : List L) : Amb := fun n => A (levelEv n w)

def gT : Amb := fun n => Equiv.addRight (oneM n)

noncomputable def gD : Amb := fun n => D n

def S : Set Amb := {gA .a, gA .b, gA .c, gA .d, gT}

def G : Subgroup Amb := Subgroup.closure S

theorem gA_mem (l : L) : gA l ∈ G := by
  apply Subgroup.subset_closure
  cases l <;> simp [S]

theorem gT_mem : gT ∈ G := Subgroup.subset_closure (by simp [S])

theorem gE_mem (w : List L) : gE w ∈ G := by
  induction w with
  | nil =>
    have : gE [] = 1 := by funext n; exact A_one
    rw [this]; exact G.one_mem
  | cons l r ih =>
    have : gE (l :: r) = gA l * gE r := by
      funext n
      simp only [gE, gA, levelEv_cons, A_mul, Pi.mul_apply]
    rw [this]; exact G.mul_mem (gA_mem l) ih

/-! ### Every element of `G` is affine, with linear part from the Grigorchuk group -/

def supp {n : ℕ} (R : Y n) (z : X n) : Finset (X n) := Finset.univ.filter (fun x => R x z ≠ 0)

theorem supp_add_card {n : ℕ} (R R' : Y n) (z : X n) :
    (supp (R + R') z).card ≤ (supp R z).card + (supp R' z).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Pi.add_apply] at hx ⊢
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  exact hx (by rw [hc.1, hc.2, add_zero])

theorem supp_rowAct_card {n : ℕ} (σ : Equiv.Perm (X n)) (R : Y n) (z : X n) :
    (supp (rowAct σ R) z).card = (supp R z).card := by
  apply Finset.card_equiv (σ⁻¹ : Equiv.Perm (X n))
  intro x
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem supp_neg_card {n : ℕ} (R : Y n) (z : X n) : (supp (-R) z).card = (supp R z).card := by
  simp [supp]

theorem supp_oneM_card (n : ℕ) (z : X n) : (supp (oneM n) z).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have key : ∀ v ∈ supp (oneM n) z, v = z := by
    intro v hv
    by_contra h
    simp [supp, oneM, h] at hv
  intro x hx y hy
  rw [key x hx, key y hy]

theorem supp_zero_card {n : ℕ} (z : X n) : (supp (0 : Y n) z).card = 0 := by
  simp [supp]

def Aff (F : Amb) : Prop :=
  ∃ (w : List L) (r : ∀ n, Y n) (s : ℕ),
    (∀ n R, F n R = rowAct (levelEv n w) R + r n) ∧ ∀ n z, (supp (r n) z).card ≤ s

theorem aff_gA (l : L) : Aff (gA l) :=
  ⟨[l], fun _ => 0, 0, fun n R => by simp [gA], fun n z => by rw [supp_zero_card]⟩

theorem aff_gT : Aff gT :=
  ⟨[], fun n => oneM n, 1, fun n R => by simp [gT], fun n z => supp_oneM_card n z⟩

theorem aff_of_mem {F : Amb} (hF : F ∈ G) : Aff F := by
  induction hF using Subgroup.closure_induction with
  | mem x hx =>
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [aff_gA _, aff_gA _, aff_gA _, aff_gA _, aff_gT]
  | one => exact ⟨[], fun _ => 0, 0, fun n R => by simp, fun n z => by rw [supp_zero_card]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w, r, s, hxR, hxs⟩ := hx
    obtain ⟨w', r', s', hyR, hys⟩ := hy
    refine ⟨w ++ w', fun n => rowAct (levelEv n w) (r' n) + r n, s' + s, fun n R => ?_,
      fun n z => ?_⟩
    · rw [Pi.mul_apply, Equiv.Perm.mul_apply, hyR, hxR, rowAct_add, levelEv_append, rowAct_mul,
        add_assoc]
    · refine (supp_add_card _ _ z).trans ?_
      rw [supp_rowAct_card]
      exact Nat.add_le_add (hys n z) (hxs n z)
  | inv x _ hx =>
    obtain ⟨w, r, s, hxR, hxs⟩ := hx
    refine ⟨w.reverse, fun n => -rowAct (levelEv n w)⁻¹ (r n), s, fun n R => ?_,
      fun n z => ?_⟩
    · rw [Pi.inv_apply, Equiv.Perm.inv_eq_iff_eq, hxR, ← levelEv_inv, rowAct_add,
        rowAct_neg, rowAct_inv_self, rowAct_inv_self]
      abel
    · rw [supp_neg_card, supp_rowAct_card]
      exact hxs n z

/-! ### Torsion -/

theorem nsmul_seven {n : ℕ} (R : Y n) : 7 • R = 0 := by
  funext w z
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  have : ((7 : ℕ) : ZMod 7) = 0 := ZMod.natCast_self 7
  rw [this, zero_mul]

theorem isOfFinOrder_of_mem {F : Amb} (hF : F ∈ G) : IsOfFinOrder F := by
  obtain ⟨w, r, s, hFR, -⟩ := aff_of_mem hF
  obtain ⟨l, hl, hwl⟩ := isOfFinOrder_iff_pow_eq_one.mp (ev_fin w)
  have hpow : ∀ k : ℕ, ∃ c : ∀ n, Y n, ∀ n R, (F ^ k) n R = rowAct (levelEv n w ^ k) R + c n := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 0, fun n R => by simp⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨fun n => rowAct (levelEv n w) (c n) + r n, fun n R => ?_⟩
      rw [pow_succ', Pi.mul_apply, Equiv.Perm.mul_apply, hc, hFR, rowAct_add, ← rowAct_mul,
        ← pow_succ', add_assoc]
  obtain ⟨c, hc⟩ := hpow l
  have htr : ∀ n R, (F ^ l) n R = R + c n := by
    intro n R
    rw [hc, levelEv_pow_one w l hwl n, rowAct_one]
  have hj : ∀ j : ℕ, ∀ n R, ((F ^ l) ^ j) n R = R + j • c n := by
    intro j
    induction j with
    | zero => intro n R; simp
    | succ j ih =>
      intro n R
      rw [pow_succ', Pi.mul_apply, Equiv.Perm.mul_apply, ih, htr, succ_nsmul]
      abel
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨l * 7, by omega, ?_⟩
  funext n
  ext R : 1
  rw [pow_mul, hj, nsmul_seven, add_zero]
  rfl

/-! ### The endomorphism: conjugation by `D` -/

theorem gD_gA (l : L) : gD * gA l * gD⁻¹ = gA l := by
  rw [mul_inv_eq_iff_eq_mul]
  funext n
  ext R : 1
  simp only [Pi.mul_apply, Equiv.Perm.mul_apply, gD, gA, D_apply, A_apply, Dfun_rowAct]

def conjT (w : List L) : Amb := gE w * gT * (gE w)⁻¹

theorem conjT_apply (w : List L) (n : ℕ) (R : Y n) :
    conjT w n R = R + rowAct (levelEv n w) (oneM n) := by
  simp only [conjT, Pi.mul_apply, Pi.inv_apply, Equiv.Perm.mul_apply, gE, gT, A_inv_apply,
    Equiv.coe_addRight, A_apply, rowAct_add, rowAct_inv_self]

theorem conjT_inv_apply (w : List L) (n : ℕ) (R : Y n) :
    (conjT w)⁻¹ n R = R - rowAct (levelEv n w) (oneM n) := by
  rw [Pi.inv_apply, Equiv.Perm.inv_eq_iff_eq, conjT_apply, sub_add_cancel]

theorem conjT_mem (w : List L) : conjT w ∈ G :=
  G.mul_mem (G.mul_mem (gE_mem w) gT_mem) (G.inv_mem (gE_mem w))

def gV : Amb :=
  gT * conjT [.a] * (conjT [.a, .b])⁻¹ * (conjT [.a, .c])⁻¹ * (conjT [.a, .d])⁻¹

theorem gV_mem : gV ∈ G := by
  unfold gV
  refine G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem gT_mem (conjT_mem _)) ?_) ?_) ?_ <;>
    exact G.inv_mem (conjT_mem _)

theorem rowAct_oneM (n : ℕ) (σ : Equiv.Perm (X n)) (x z : X n) :
    rowAct σ (oneM n) x z = if x = σ z then 1 else 0 := by
  simp only [rowAct_apply, oneM]
  congr 1
  apply propext
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [h]; simp

theorem key_identity (n : ℕ) :
    Dfun n (oneM n) = oneM n + rowAct (levelEv n [.a]) (oneM n)
      - rowAct (levelEv n [.a, .b]) (oneM n) - rowAct (levelEv n [.a, .c]) (oneM n)
      - rowAct (levelEv n [.a, .d]) (oneM n) := by
  funext x z
  simp only [Pi.add_apply, Pi.sub_apply, rowAct_oneM, Dfun, levelEv_cons, levelEv_nil, mul_one,
    Equiv.Perm.mul_apply]
  simp only [oneM]
  have hu : levelU n z = levelGen n .a (levelX n z) := rfl
  rw [hu]
  have e1 : ∀ v : X n, (x = levelGen n .a v) ↔ (x.1 = gen .a v.1) := by
    intro v; rw [Subtype.ext_iff]; rfl
  have hx : (levelX n z).1 = xf z.1 := rfl
  simp only [e1, levelGen_val, hx]
  rcases bcd_x z.1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  all_goals
    simp only [h1, h2, h3]
    try simp only [h0]
    split_ifs <;> ring

theorem gD_gT : gD * gT * gD⁻¹ = gV := by
  rw [mul_inv_eq_iff_eq_mul]
  funext n
  ext R : 1
  simp only [gV, Pi.mul_apply, Equiv.Perm.mul_apply, conjT_inv_apply, conjT_apply]
  simp only [gD, gT, D_apply, Equiv.coe_addRight, Dfun_add, key_identity]
  abel

theorem conj_mem {F : Amb} (hF : F ∈ G) : gD * F * gD⁻¹ ∈ G := by
  have : G ≤ G.comap (MulAut.conj gD).toMonoidHom := by
    rw [G, Subgroup.closure_le]
    intro s hs
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    simp only [Subgroup.coe_comap, Set.mem_preimage, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, SetLike.mem_coe]
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · rw [gD_gA]; exact gA_mem _
    · rw [gD_gA]; exact gA_mem _
    · rw [gD_gA]; exact gA_mem _
    · rw [gD_gA]; exact gA_mem _
    · rw [gD_gT]; exact gV_mem
  exact this hF

noncomputable def φ : G →* G where
  toFun x := ⟨gD * x * gD⁻¹, conj_mem x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    change gD * ((x : Amb) * y) * gD⁻¹ = (gD * x * gD⁻¹) * (gD * y * gD⁻¹)
    group)

theorem φ_val (x : G) : (φ x : Amb) = gD * x * gD⁻¹ := rfl

theorem φ_injective : Function.Injective φ := by
  intro x y h
  have h' := congrArg Subtype.val h
  simp only [φ_val] at h'
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h'))

/-! ### `φ` is not surjective -/

theorem big_col (n : ℕ) (R : Y n) (h : Dfun n R = oneM n) (z : X n) :
    2 ^ n ≤ (supp R z).card := by
  have hR : ∀ x y, R x y = (if x = y then 1 else 0) + 2 * R x (levelU n y) := by
    intro x y
    have := congrFun (congrFun h x) y
    simp only [Dfun, oneM] at this
    rw [← this]; ring
  have iter : ∀ (k : ℕ) (x : X n), R x z =
      (∑ j ∈ Finset.range k, 2 ^ j * (if x = (levelU n ^ j) z then 1 else 0)) +
        2 ^ k * R x ((levelU n ^ k) z) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, Finset.sum_range_succ, hR x ((levelU n ^ k) z), pow_succ' (levelU n) k,
        Equiv.Perm.mul_apply, pow_succ]
      ring
  have hinj : ∀ i j, i < 2 ^ n → j < 2 ^ n → (levelU n ^ i) z = (levelU n ^ j) z → i = j := by
    intro i j hi hj hij
    wlog hle : i ≤ j generalizing i j
    · exact (this j i hj hi hij.symm (by omega)).symm
    have e : (levelU n ^ (j - i)) ((levelU n ^ i) z) = (levelU n ^ i) z := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hij]
    rw [levelU_orbit] at e
    have := Nat.eq_zero_of_dvd_of_lt e (by omega)
    omega
  have hmem : ∀ i < 2 ^ n, (levelU n ^ i) z ∈ supp R z := by
    intro i hi
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    have e := iter (2 ^ n) ((levelU n ^ i) z)
    rw [(levelU_orbit n z (2 ^ n)).mpr dvd_rfl, h0, mul_zero, add_zero] at e
    rw [Finset.sum_eq_single i] at e
    · simp only [↓reduceIte, mul_one] at e
      exact two_pow_ne_zero i e.symm
    · intro j hj hji
      rw [if_neg]
      · ring
      · intro hc
        exact hji (hinj i j hi (Finset.mem_range.mp hj) hc).symm
    · intro hi'
      exact absurd (Finset.mem_range.mpr hi) hi'
  calc 2 ^ n = ((Finset.range (2 ^ n)).image (fun i => (levelU n ^ i) z)).card := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj hij
        exact hinj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    _ ≤ (supp R z).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact hmem i (Finset.mem_range.mp hi)

theorem φ_not_surjective : ¬ Function.Surjective φ := by
  intro hs
  obtain ⟨x, hx⟩ := hs ⟨gT, gT_mem⟩
  have h1 : gD * (x : Amb) * gD⁻¹ = gT := by
    have := congrArg Subtype.val hx
    rwa [φ_val] at this
  have h2 : gD * (x : Amb) = gT * gD := by rw [← h1, inv_mul_cancel_right]
  obtain ⟨w, r, s, hxR, hxs⟩ := aff_of_mem x.2
  have h3 := congrArg (fun F : Amb => F s 0) h2
  simp only [Pi.mul_apply, Equiv.Perm.mul_apply, gD, gT, D_apply, Dfun_zero,
    Equiv.coe_addRight, zero_add] at h3
  rw [hxR, rowAct_zero, zero_add] at h3
  have h4 := big_col s (r s) h3 ⟨List.replicate s false, List.length_replicate⟩
  have h5 := hxs s ⟨List.replicate s false, List.length_replicate⟩
  have h6 : s < 2 ^ s := Nat.lt_two_pow_self
  omega


/-! ## Residual finiteness of the ascending HNN extension -/

section HNN

open HNNExtension

variable {H : Type} [Group H] {B : Subgroup H} (e : (⊤ : Subgroup H) ≃* B)

theorem hnn_move (k : ℕ) (g : H) :
    ∃ b : H, (t : HNNExtension H ⊤ B e) ^ k * of g = of b * (t : HNNExtension H ⊤ B e) ^ k := by
  induction k with
  | zero => exact ⟨g, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    let z : (⊤ : Subgroup H) := ⟨b, trivial⟩
    refine ⟨e z, ?_⟩
    rw [pow_succ', mul_assoc, hb, ← mul_assoc, t_mul_of (φ := e) z, mul_assoc]

theorem hnn_normal (x : HNNExtension H ⊤ B e) :
    ∃ i j : ℕ, ∃ g : H, (t : HNNExtension H ⊤ B e) ^ i * x = of g * (t : HNNExtension H ⊤ B e) ^ j := by
  induction x using HNNExtension.induction_on with
  | of g => exact ⟨0, 0, g, by simp⟩
  | t => exact ⟨0, 1, 1, by simp⟩
  | mul x y hx hy =>
    obtain ⟨i, j, g, hg⟩ := hx
    obtain ⟨k, l, h, hh⟩ := hy
    obtain ⟨u, hu⟩ := hnn_move e k g
    obtain ⟨v, hv⟩ := hnn_move e j h
    refine ⟨k + i, j + l, u * v, ?_⟩
    calc
      (t : HNNExtension H ⊤ B e) ^ (k + i) * (x * y)
          = (t : HNNExtension H ⊤ B e) ^ k * ((t : HNNExtension H ⊤ B e) ^ i * x) * y := by
            rw [pow_add]; group
      _ = ((t : HNNExtension H ⊤ B e) ^ k * of g) * (t : HNNExtension H ⊤ B e) ^ j * y := by
            rw [hg]; group
      _ = of u * ((t : HNNExtension H ⊤ B e) ^ (k + j) * y) := by
            rw [hu, pow_add]; group
      _ = of u * ((t : HNNExtension H ⊤ B e) ^ j * ((t : HNNExtension H ⊤ B e) ^ k * y)) := by
            rw [Nat.add_comm k j, pow_add]; group
      _ = of u * ((t : HNNExtension H ⊤ B e) ^ j * of h) * (t : HNNExtension H ⊤ B e) ^ l := by
            rw [hh]; group
      _ = of (u * v) * (t : HNNExtension H ⊤ B e) ^ (j + l) := by
            rw [hv, map_mul, pow_add]; group
  | inv x hx =>
    obtain ⟨i, j, g, hg⟩ := hx
    refine ⟨j, i, g⁻¹, ?_⟩
    have he : (t : HNNExtension H ⊤ B e) ^ j = (of g)⁻¹ * ((t : HNNExtension H ⊤ B e) ^ i * x) := by
      rw [hg]; group
    rw [he, map_inv]
    group

theorem hnn_rf
    (sep : ∀ g : H, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : H →* Q)
      (s : Q), (∀ a : (⊤ : Subgroup H), s * f a = f (e a : H) * s) ∧ f g ≠ 1) :
    ∀ x : HNNExtension H ⊤ B e, x ≠ 1 →
      ∃ N : Subgroup (HNNExtension H ⊤ B e), N.Normal ∧ N.FiniteIndex ∧ x ∉ N := by
  intro x hx
  obtain ⟨i, j, g, eq⟩ := hnn_normal e x
  by_cases hij : i = j
  · subst j
    have hg : g ≠ 1 := by
      intro hg
      subst g
      simp at eq
      exact hx eq
    obtain ⟨Q, _, _, f, s, hs, hf⟩ := sep g hg
    let F := HNNExtension.lift f s hs
    refine ⟨F.ker, inferInstance, inferInstance, ?_⟩
    intro hk
    change F x = 1 at hk
    have he := congrArg F eq
    simp only [map_mul, map_pow, hk, mul_one, F, lift_t, lift_of] at he
    exact hf (by simpa using (mul_right_cancel (b := s ^ i) (a := f g) (c := 1)
      (by simpa using he.symm)))
  · let n := max i j + 1
    let s : Multiplicative (ZMod n) := Multiplicative.ofAdd 1
    let f : H →* Multiplicative (ZMod n) := 1
    have hs (a : (⊤ : Subgroup H)) : s * f a = f (e a : H) * s := by simp [f]
    let F := HNNExtension.lift f s hs
    have : NeZero n := ⟨by dsimp [n]; omega⟩
    refine ⟨F.ker, inferInstance, inferInstance, ?_⟩
    intro hk
    change F x = 1 at hk
    have he := congrArg F eq
    simp only [map_mul, map_pow, hk, mul_one, F, lift_t, lift_of, f, MonoidHom.one_apply,
      one_mul] at he
    have hz := congrArg Multiplicative.toAdd he
    simp [s] at hz
    have hi : i < n := by dsimp [n]; omega
    have hj : j < n := by dsimp [n]; omega
    exact hij (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
      using congrArg ZMod.val hz)

end HNN

/-- The level-`n` quotients separate `G`, and conjugation by `D n` implements `φ` on them. -/
theorem sep_G : ∀ g : G, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G →* Q)
    (s : Q), (∀ a : (⊤ : Subgroup G),
      s * f a = f ((Subgroup.topEquiv.trans (MonoidHom.ofInjective φ_injective)) a : G) * s) ∧
      f g ≠ 1 := by
  intro g hg
  have hg' : (g : Amb) ≠ 1 := fun h => hg (Subtype.ext h)
  obtain ⟨n, hn⟩ : ∃ n, (g : Amb) n ≠ 1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hg' (funext h)
  refine ⟨Equiv.Perm (Y n), inferInstance, inferInstance,
    (Pi.evalMonoidHom (fun n => Equiv.Perm (Y n)) n).comp G.subtype, D n, fun a => ?_, hn⟩
  change D n * ((a : G) : Amb) n = (gD * ((a : G) : Amb) * gD⁻¹) n * D n
  simp only [Pi.mul_apply, Pi.inv_apply, gD]
  group

end OMA428347

theorem OMA.solution : type_of% @OMA.S_mo_428347.main := by
  refine ⟨↥OMA428347.G, inferInstance, OMA428347.φ, OMA428347.φ_injective, ?_, ?_,
    OMA428347.φ_not_surjective, ?_⟩
  · have : Finite (OMA428347.S : Set OMA428347.Amb) := by
      simp only [OMA428347.S]
      infer_instance
    exact Group.closure_finite_fg OMA428347.S
  · intro g
    exact (Function.Injective.isOfFinOrder_iff (f := OMA428347.G.subtype)
      OMA428347.G.subtype_injective).mp (OMA428347.isOfFinOrder_of_mem g.2)
  · exact OMA428347.hnn_rf _ OMA428347.sep_G
