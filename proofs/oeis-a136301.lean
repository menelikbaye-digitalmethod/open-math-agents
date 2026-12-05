-- Credit: @Cameron-Lyons
import OMAStatements.S_oeis_a136301

open Finset hiding card card_equiv equivOfCardEq sum_sigma card_subtype card_sigma
open OMA.S_oeis_a136301 Equiv Option Fintype
open Fin hiding lt_def
open scoped Classical Nat

def S : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | n + 1, m + 1 => (m + 1) * S n (m + 1) + S n m
  | _, _ => 0

lemma z : ∀ {n m}, n < m → S n m = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, _ + 1, h => by simp [S, z (Nat.lt_of_succ_lt_succ h), z (Nat.lt_of_succ_lt h)]

lemma q (k : ℕ) : ∀ m, ∑ i ∈ range k, k.choose i * S i m = (m + 1) * S k (m + 1) := by
  induction k with
  | zero => simp [S]
  | succ k I =>
    intro m; rw [sum_range_succ']
    simp_rw [Nat.choose_succ_succ, add_mul, sum_add_distrib, add_assoc]
    have h := (sum_range_succ (fun i => k.choose i * S i m) k).symm.trans (sum_range_succ' _ k)
    simp [I] at h; rw [Nat.choose_zero_right, one_mul, ← h]
    rcases m with _ | m
    · simp [S]
    · dsimp [S]; simp_rw [mul_add, mul_left_comm _ (m + 1), sum_add_distrib, ← mul_sum, I]; ring

lemma t (k m : ℕ) :
    ∑ j ∈ range (k + 1), (k + if 0 < j then 1 else 0).choose (j + 1) * S (k - j) m =
      m * S k m + (m + 1) ^ 2 * S k (m + 1) := by
  have h (j) : (k + if 0 < j then 1 else 0).choose (j + 1) =
      k.choose (j + 1) + if 0 < j then k.choose j else 0 := by
    rcases j <;> simp [Nat.choose_succ_succ]; omega
  have r (g : ℕ → ℕ) : ∑ j ∈ range k, k.choose (j + 1) * g (k - 1 - j) = ∑ i ∈ range k, k.choose i * g i := by
    rw [← sum_range_reflect]; refine sum_congr rfl fun i u => ?_; have := mem_range.mp u
    rw [show k - 1 - i + 1 = k - i by omega, show k - 1 - (k - 1 - i) = i by omega, Nat.choose_symm (by omega)]
  simp_rw [h, add_mul, sum_add_distrib]
  rw [show ∑ j ∈ range (k + 1), k.choose (j + 1) * S (k - j) m = ∑ i ∈ range k, k.choose i * S (i + 1) m by
      simp only [sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero, ← r fun i => S (i + 1) m]
      exact sum_congr rfl fun _ _ => by grind,
    show ∑ j ∈ range (k + 1), _ = (m + 1) * S k (m + 1) by
      simp only [sum_range_succ', lt_irrefl, ↓reduceIte, zero_mul, add_zero, ← q, ← r fun i => S i m]
      exact sum_congr rfl fun _ _ => by grind]
  rcases m with _ | m
  · simp [S]
  · dsimp [S]; simp_rw [mul_add, mul_left_comm _ (m + 1), sum_add_distrib, ← mul_sum, q]; ring

lemma f (n : ℕ) : ∀ k, A n k = ∑ m ∈ range (n + 1), m ! ^ 2 * S n m * S k m := by
  induction n with
  | zero => rintro (_ | _) <;> simp [A, S]
  | succ n I =>
    intro k; simp only [A, I, mul_sum]; rw [sum_comm]
    simp_rw [mul_left_comm _ (_ ! ^ 2 * S n _), ← mul_sum, t]
    have e (m) : m ! ^ 2 * S n m * (m * S k m + (m + 1) ^ 2 * S k (m + 1)) =
        m ! ^ 2 * m * S n m * S k m + (m + 1)! ^ 2 * S n m * S k (m + 1) := by rw [Nat.factorial_succ]; ring
    simp_rw [e, sum_add_distrib]
    rw [show ∑ m ∈ range (n + 1), m ! ^ 2 * m * S n m * S k m =
        ∑ m ∈ range (n + 1), (m + 1)! ^ 2 * (m + 1) * S n (m + 1) * S k (m + 1) by
      rw [sum_range_succ' _ n, sum_range_succ _ n, z (Nat.lt_succ_self n)]; simp,
      ← sum_add_distrib, sum_range_succ' _ (n + 1)]
    simp [S]; exact sum_congr rfl fun _ _ => by ring

abbrev R (k) := {g : Fin k → Option (Fin k) // (∀ x y, g x = some y → x < y) ∧ ∀ a b y, g a = some y → g b = some y → a = b}
abbrev U {k} (r : R k) := {x // r.1 x = none}
abbrev C {k} (r : R k) := {y // ¬∃ x, r.1 x = some y}
noncomputable def d {k} (r : R k) (m) := if card (U r) = m then 1 else 0

lemma c {k} (r : R k) : card (C r) = card (U r) := by
  refine (card_compl_eq_card_compl _ (r.1 · ≠ none) ?_).trans (card_congr (subtypeEquivRight fun _ => not_not))
  have e (y) : ite (∃ x, r.1 x = some y) 1 0 = ∑ x, ite (r.1 x = some y) 1 0 := by
    convert (sum_ite_eq_ite_exists _ (fun a b => r.2.2 a b y) 1).symm
  simp_rw [card_subtype, card_filter, e]; rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_; rcases r.1 x <;> simp

def E {k} (p : Σ r : R k, Option (C r)) : R (k + 1) :=
  ⟨cons (p.2.map (·.1.succ)) fun x => (p.1.1 x).map succ,
    fun x _ h => by cases x using Fin.cases <;> simp only [cons_zero, cons_succ, map_eq_some_iff] at h <;> grind [Fin.lt_def, val_zero],
    fun a b _ g h => by
      cases a using Fin.cases <;> cases b using Fin.cases <;> simp only [cons_zero, cons_succ, map_eq_some_iff] at g h <;> grind [succ_inj]⟩

lemma b (k) : Function.Bijective (@E k) := by
  refine ⟨fun ⟨a, x⟩ ⟨g, y⟩ e => ?_, fun r => ?_⟩
  · have h := Subtype.ext_iff.mp e; simp only [E, cons_inj] at h
    obtain rfl : a = g := Subtype.ext (funext fun i => map_injective (succ_injective _) (congrFun h.2 i))
    exact congrArg (Sigma.mk a) (map_injective (fun _ _ e => Subtype.ext (succ_inj.mp e)) h.1)
  · let w : Fin (k + 1) → Option (Fin k) := Fin.cases none some
    have g {o v} : o.bind w = some v ↔ o = some v.succ := by
      rcases o with _ | y; · simp
      cases y using Fin.cases <;> simp [w]; grind
    have m (i) : ((r.1 i).bind w).map succ = r.1 i := by
      rcases h : r.1 i with _ | y; · rfl
      cases y using Fin.cases <;> [exact (not_lt_zero _ (r.2.1 _ _ h)).elim; rfl]
    let p : R k := ⟨fun x => (r.1 x.succ).bind w,
      fun _ _ h => succ_lt_succ_iff.mp (r.2.1 _ _ (g.mp h)),
      fun _ _ _ h₁ h₂ => succ_inj.mp (r.2.2 _ _ _ (g.mp h₁) (g.mp h₂))⟩
    refine ⟨⟨p, ((r.1 0).bind w).pmap Subtype.mk fun _ _ ⟨_, _⟩ => by grind⟩, Subtype.ext (funext fun i => ?_)⟩
    cases i using Fin.cases <;> simp [E, p, map_pmap, m]

lemma u {k} (p : Σ r : R k, Option (C r)) : card (U (E p)) = card (U p.1) + p.2.elim 1 fun _ => 0 := by
  rw [card_subtype, card_subtype, card_filter, card_filter, sum_univ_succ]
  simp only [E, cons_zero, cons_succ, map_eq_none_iff]; cases p.2 <;> simp [add_comm]

lemma s (k : ℕ) : ∀ m, ∑ r : R k, d r m = S k m := by
  induction k with
  | zero =>
    have : Unique (R 0) := ⟨⟨elim0, by simp, by simp⟩, fun _ => Subtype.ext (funext fun x => x.elim0)⟩
    rintro (_ | _) <;> simp [S, d, Finset.univ_unique]
  | succ k I =>
    intro m
    rw [← Fintype.sum_bijective E (b k) _ _ fun _ => rfl, sum_sigma]
    have h (r : R k) : ∑ o : Option (C r), d (E ⟨r, o⟩) m =
        (if card (U r) + 1 = m then 1 else 0) + card (U r) * d r m := by
      rw [sum_option]; simp only [d, u, Option.elim_none, Option.elim_some, add_zero, Finset.sum_const, card_univ, smul_eq_mul, ← c r]
    simp_rw [h]
    rcases m with _ | m
    · simp [S, d]
    · rw [S, ← I, ← I, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_; dsimp [d]; split_ifs <;> omega

abbrev V (k N) :=
  {τ : Perm (Fin k ⊕ Fin N) // (∀ x y, τ (.inl x) = .inl y → x < y) ∧ ∀ x y, τ (.inr x) = .inr y → x < y}

def L {k N} (τ : V k N) : R k :=
  ⟨fun x => (τ.1 (.inl x)).getLeft?, by grind [Sum.getLeft?_eq_some_iff, τ.1.injective]⟩

def W {k N} (τ : V k N) : V N k :=
  ⟨(sumComm _ _).permCongr τ.1, by
    refine ⟨fun y _ => ?_, fun x _ => ?_⟩ <;> [cases h : τ.1 (.inr y); cases h : τ.1 (.inl x)] <;>
      simp [permCongr_apply, h] <;> grind⟩

lemma X {k N} (τ : V k N) : ∃ e : U (L τ) ≃ C (L (W τ)), ∀ x, τ.1 (.inl x.1) = .inr (e x).1 := by
  have h (x : U (L τ)) : ∃ y : C (L (W τ)), τ.1 (.inl x.1) = .inr y.1 := by
    rcases e : τ.1 (.inl x.1) with _ | y; · have := x.2; simp [L, e] at this
    exact ⟨⟨y, fun ⟨_, g⟩ => by simp [L, W, permCongr_apply] at g; grind [τ.1.injective]⟩, rfl⟩
  choose g hg using h
  refine ⟨ofBijective g ⟨fun _ _ _ => by grind [τ.1.injective], fun y => ?_⟩, hg⟩
  rcases e : τ.1.symm (.inr y.1) with x | v <;> have h := τ.1.eq_symm_apply.mp e.symm
  · exact ⟨⟨x, by simp [L, h]⟩, by grind⟩
  · exact (y.2 ⟨v, by simp [L, W, permCongr_apply, h]⟩).elim

def M {k N} {r : R k} {p : R N} (e : U r ≃ C p) (x : Fin k) : Fin k ⊕ Fin N :=
  match h : r.1 x with | some a => .inl a | none => .inr (e ⟨x, h⟩).1

def F {k N} {a : R k} {b : R N} (p : U a ≃ C b) (r : U b ≃ C a) :=
  Sum.elim (M p) (Sum.swap ∘ M r)

noncomputable def B {k N} : (Σ (a : R k) (b : R N), (U a ≃ C b) × (U b ≃ C a)) → V k N
  | ⟨a, b, p, r⟩ =>
    have i : Function.Injective (F p r) := by
      rintro (_ | _) (_ | _) e <;> dsimp [F, M] at e <;> grind [p.injective, r.injective]
    ⟨ofBijective _ (Finite.injective_iff_bijective.mp i),
      by simp only [ofBijective_apply, F, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, M]; grind⟩

lemma v (k N) : Function.Bijective (@B k N) := by
  refine ⟨fun ⟨a, b, p, r⟩ ⟨a', b', p', r'⟩ e => ?_, fun τ => ?_⟩
  · have h (i) : F p r i = F p' r' i := congrFun (congrArg (fun x : V k N => (x.1 : _ → _)) e) i
    have l (x) := h (.inl x); have w (y) := h (.inr y); dsimp [F, M] at l w
    obtain rfl : a = a' := Subtype.ext <| funext fun x => by have := l x; grind
    obtain rfl : b = b' := Subtype.ext <| funext fun y => by have := w y; grind
    congr 2; exact Prod.ext (Equiv.ext fun ⟨x, _⟩ => by have := l x; grind)
      (Equiv.ext fun ⟨y, _⟩ => by have := w y; grind)
  · obtain ⟨p, g⟩ := X τ; obtain ⟨r', w⟩ := X (W τ)
    let r : U (L (W τ)) ≃ C (L τ) := r'.trans (subtypeEquivRight fun _ => by simp [L, W, permCongr_apply])
    refine ⟨⟨L τ, L (W τ), p, r⟩, Subtype.ext (Equiv.ext fun i => ?_)⟩
    change F _ _ i = τ.1 i
    rcases i with x | y <;> dsimp [F, M] <;> split <;> rename_i h
    · exact (Sum.getLeft?_eq_some_iff.mp h).symm
    · simpa using (g ⟨x, h⟩).symm
    · simpa [W, permCongr_apply] using (congrArg (sumComm _ _) (Sum.getLeft?_eq_some_iff.mp h)).symm
    · change Sum.inl (r' ⟨y, h⟩).1 = _
      simpa [W, permCongr_apply] using (congrArg (sumComm _ _) (w ⟨y, h⟩)).symm

set_option synthInstance.maxSize 512 in
lemma G (k N) : card (V k N) = A N k := by
  rw [← card_of_bijective (v k N), card_sigma]
  simp_rw [card_sigma, card_prod]
  have h (a : R k) (g : R N) : card (U a ≃ C g) * card (U g ≃ C a) =
      ∑ m ∈ range (N + 1), m ! ^ 2 * d g m * d a m := by
    rw [Finset.sum_eq_single (card (U g))]
    · dsimp [d]; simp only [↓reduceIte, mul_one]; split_ifs with e
      · rw [card_equiv (equivOfCardEq (by rw [e, c])), card_equiv (equivOfCardEq (by rw [c, e])), e, sq, mul_one]
      · have : IsEmpty (U a ≃ C g) := ⟨fun p => e ((card_congr p).trans (c g))⟩; simp [Fintype.card_eq_zero]
    · grind [d]
    · intro e; exact (e (mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_subtype_le (g.1 · = none))))).elim
  simp_rw [h]; conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm, f]; refine sum_congr rfl fun m _ => ?_
  simp_rw [← sum_mul]; rw [← mul_sum, ← mul_sum, s, s]

theorem OMA.solution : type_of% @OMA.S_oeis_a136301.main := by
  intro n k _; rw [← G k (n + 1)]; unfold H; rw [← card_coe]
  obtain ⟨g, _⟩ : ∃ g : Fin k ⊕ Fin (n + 1) ≃ Fin (n + k + 1),
      ∀ i, (g i).1 = match i with | .inl x => x.1 | .inr y => k + (n - y.1) :=
    ⟨(sumCongr (.refl _) revPerm).trans (finSumFinEquiv.trans (finCongr (by omega))),
      by rintro (_ | _) <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, revPerm_apply, val_rev]⟩
  refine (card_congr ((Equiv.inv (Perm (Fin (n + k + 1)))).subtypeEquiv
    (q := fun τ => (∀ i, τ i ≠ i) ∧ ∀ i, τ i < i ↔ k ≤ i.1) fun σ => ?_)).trans
    (card_congr (g.permCongr.subtypeEquiv fun _ => ?_).symm)
  · have h (i) : (∃ u < i, σ u = i) ↔ σ⁻¹ i < i :=
      ⟨fun ⟨u, h, e⟩ => by simpa [← e] using h, fun h => ⟨σ⁻¹ i, h, by simp⟩⟩
    simp only [mem_filter, mem_univ, true_and, Equiv.inv_apply, h, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    simp_rw [ne_eq, @eq_comm _ (σ _), ← Perm.inv_eq_iff_eq]
    exact and_congr_right fun _ => by grind [Fin.lt_def, Fin.ext_iff]
  · have e (p : Fin (n + k + 1) → Prop) : (∀ i, p i) ↔ ∀ x, p (g x) :=
      ⟨fun h _ => h _, fun h i => g.apply_symm_apply i ▸ h _⟩
    rw [e, e]; simp only [permCongr_apply, symm_apply_apply]
    grind [Fin.lt_def, Fin.ext_iff, g.injective]
