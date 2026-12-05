import OMAStatements.S_oeis_a245873
import Mathlib

namespace Pair245873
open Finset
/-- number of surjective arrays onto `Fin k` with the property `Q` -/
def cnt (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) : ℕ :=
  (univ.filter fun y : Fin m → Fin k => Function.Surjective y ∧ Q (fun i => (y i).val)).card

theorem fib (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y))
    (S : Finset (Fin N)) :
    cnt m Q S.card =
    ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
      fun x => univ.image x = S).card := by
  have hlt : ∀ a b : Fin S.card,
      ((S.orderEmbOfFin rfl a : Fin N).val < (S.orderEmbOfFin rfl b : Fin N).val) ↔
        a.val < b.val := by
    intro a b
    show (S.orderEmbOfFin rfl a) < (S.orderEmbOfFin rfl b) ↔ a < b
    exact OrderEmbedding.lt_iff_lt _
  unfold cnt
  refine Finset.card_bij (fun y _ i => S.orderEmbOfFin rfl (y i)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨-, hsurj, hq⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (hQ (fun i => ((S.orderEmbOfFin rfl (y i) : Fin N)).val) (fun i => (y i).val)
        (fun i j => hlt (y i) (y j))).2 hq
    · ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (y i)
      · intro hs
        have h2 : s ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hs
        obtain ⟨j, rfl⟩ := h2
        obtain ⟨i, rfl⟩ := hsurj j
        exact ⟨i, rfl⟩
  · intro y1 _ y2 _ h
    funext i
    exact (S.orderEmbOfFin rfl).injective (congrFun h i)
  · intro x hx
    obtain ⟨hx1, himg⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hq⟩ := Finset.mem_filter.1 hx1
    have hmem : ∀ i, ∃ j, S.orderEmbOfFin rfl j = x i := by
      intro i
      have h1 : x i ∈ S := by
        rw [← himg]; exact Finset.mem_image_of_mem x (Finset.mem_univ i)
      have h2 : x i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h1
      exact h2
    choose y hy using hmem
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, funext hy⟩
    · intro j
      have h1 : S.orderEmbOfFin rfl j ∈ univ.image x := by
        rw [himg]; exact Finset.orderEmbOfFin_mem S rfl j
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
      exact ⟨i, (S.orderEmbOfFin rfl).injective ((hy i).trans hi)⟩
    · refine (hQ (fun i => (x i).val) (fun i => (y i).val) (fun i j => ?_)).1 hq
      have h3 := hlt (y i) (y j)
      rw [hy i, hy j] at h3
      exact h3

/-- an order-pattern property is counted by a sum of binomials -/
theorem pattern_count (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y)) :
    (univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).card =
      ∑ k ∈ range (N + 1), N.choose k * cnt m Q k := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin m → Fin N => univ.image x)
    (s := univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val))
    (t := (univ : Finset (Fin N)).powerset)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.subset_univ _)))
  rw [h1]
  have h2 : ∀ S ∈ (univ : Finset (Fin N)).powerset,
      ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
        fun x => univ.image x = S).card = cnt m Q S.card :=
    fun S _ => (fib m N Q hQ S).symm
  rw [Finset.sum_congr rfl h2, Finset.sum_powerset_apply_card]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem cnt_zero (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) (hk : m < k) :
    cnt m Q k = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro y - ⟨hs, -⟩
  have h := Fintype.card_le_of_surjective y hs
  simp only [Fintype.card_fin] at h
  omega


/-- a plain sum `f 0 + ... + f (k - 1)`, cheap for the kernel to evaluate -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_eq (f : ℕ → ℕ) (k : ℕ) : sumTo f k = ∑ a ∈ range k, f a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- number of lists of `m` values below `k` passing the test `B`, by direct recursion -/
def cntL : (m : ℕ) → (k : ℕ) → (B : List ℕ → Bool) → ℕ
  | 0, _, B => cond (B []) 1 0
  | m + 1, k, B => sumTo (fun a => cntL m k (fun l => B (a :: l))) k

theorem linkL : ∀ (m k : ℕ) (B : List ℕ → Bool),
    (univ.filter fun x : Fin m → Fin k => B (List.ofFn fun i => (x i).val) = true).card =
      cntL m k B
  | 0, k, B => by
    cases h : B [] <;> simp [cntL, h]
  | m + 1, k, B => by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Fin k => x 0)
      (t := univ) (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    have hf : ∀ b : Fin k,
        (filter (fun x => x 0 = b)
          (univ.filter fun x : Fin (m + 1) → Fin k =>
            B (List.ofFn fun i => (x i).val) = true)).card =
        cntL m k (fun l => B (b.val :: l)) := by
      intro b
      rw [← linkL m k (fun l => B (b.val :: l))]
      refine Finset.card_bij (fun x _ => fun i => x i.succ) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx0⟩ := Finset.mem_filter.1 hx
        obtain ⟨-, hp⟩ := Finset.mem_filter.1 hx1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [List.ofFn_succ, hx0] at hp
        exact hp
      · intro x1 h1 x2 h2 h
        have a1 := (Finset.mem_filter.1 h1).2
        have a2 := (Finset.mem_filter.1 h2).2
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact a1.trans a2.symm
        · exact congrFun h j
      · intro t ht
        obtain ⟨-, hp⟩ := Finset.mem_filter.1 ht
        refine ⟨Fin.cons b t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [List.ofFn_succ]
          simpa using hp
        · simp
        · funext i
          simp
    rw [Finset.sum_congr rfl (fun b _ => hf b)]
    show _ = sumTo _ k
    rw [sumTo_eq,
      ← Fin.sum_univ_eq_sum_range (fun a => cntL m k (fun l => B (a :: l))) k]


theorem sumTo_congr (f g : ℕ → ℕ) (k : ℕ) (h : ∀ a, a < k → f a = g a) : sumTo f k = sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show sumTo f k + f k = sumTo g k + g k
    rw [ih (fun a ha => h a (Nat.lt_succ_of_lt ha)), h k (Nat.lt_succ_self k)]

theorem sumTo_zero (k : ℕ) : sumTo (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ihk => show sumTo (fun _ => 0) k + 0 = 0; rw [ihk]

theorem cntL_false (m k : ℕ) : cntL m k (fun _ => false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show sumTo (fun _ => cntL m k (fun _ => false)) k = 0
    rw [ih]
    exact sumTo_zero k

/-- the window condition, for a relation between positions -/
def GW (r : Fin 6 → Fin 6 → Prop) : Prop :=
  (r 0 1 ∨ r 0 2 ∨ r 1 2) ∧
  (r 1 2 ∨ r 1 3 ∨ r 2 3) ∧
  (r 2 3 ∨ r 2 4 ∨ r 3 4) ∧
  (r 3 4 ∨ r 3 5 ∨ r 4 5)

theorem GW_congr {r r' : Fin 6 → Fin 6 → Prop} (h : ∀ p q, r p q ↔ r' p q) : GW r ↔ GW r' := by
  unfold GW
  simp only [h]

instance GW_dec (r : Fin 6 → Fin 6 → Prop) [DecidableRel r] : Decidable (GW r) := by
  unfold GW
  infer_instance

/-- the count for `N` values (so the pair total is `N - 1`) -/
def K (N : ℕ) : ℕ :=
  (univ.filter fun x : Fin 6 → Fin N => GW (fun p q => (x p).val + (x q).val + 1 = N)).card

theorem exW (P : ℕ → ℕ → Prop) : (∃ s < 3, ∃ t < 3, s < t ∧ P s t) ↔ P 0 1 ∨ P 0 2 ∨ P 1 2 := by
  constructor
  · rintro ⟨s, hs, t, ht, hst, e⟩
    interval_cases s <;> interval_cases t <;> first | omega | tauto
  · rintro (h | h | h)
    · exact ⟨0, by norm_num, 1, by norm_num, by norm_num, h⟩
    · exact ⟨0, by norm_num, 2, by norm_num, by norm_num, h⟩
    · exact ⟨1, by norm_num, 2, by norm_num, by norm_num, h⟩

theorem allW (P : ℕ → Prop) : (∀ i < 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h
    exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)⟩
  · intro h i hi
    interval_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem goodGW {n : ℕ} (x : Fin 6 → Fin (n + 1)) :
    OMA.S_oeis_a245873.good x = true ↔ GW (fun p q => (x p).val + (x q).val + 1 = n + 1) := by
  unfold OMA.S_oeis_a245873.good
  rw [decide_eq_true_eq]
  refine (allW _).trans ?_
  simp only [exW]
  have g0_0 : OMA.S_oeis_a245873.get x (0 + 0) = (x 0).val := rfl
  have g0_1 : OMA.S_oeis_a245873.get x (0 + 1) = (x 1).val := rfl
  have g0_2 : OMA.S_oeis_a245873.get x (0 + 2) = (x 2).val := rfl
  have g1_0 : OMA.S_oeis_a245873.get x (1 + 0) = (x 1).val := rfl
  have g1_1 : OMA.S_oeis_a245873.get x (1 + 1) = (x 2).val := rfl
  have g1_2 : OMA.S_oeis_a245873.get x (1 + 2) = (x 3).val := rfl
  have g2_0 : OMA.S_oeis_a245873.get x (2 + 0) = (x 2).val := rfl
  have g2_1 : OMA.S_oeis_a245873.get x (2 + 1) = (x 3).val := rfl
  have g2_2 : OMA.S_oeis_a245873.get x (2 + 2) = (x 4).val := rfl
  have g3_0 : OMA.S_oeis_a245873.get x (3 + 0) = (x 3).val := rfl
  have g3_1 : OMA.S_oeis_a245873.get x (3 + 1) = (x 4).val := rfl
  have g3_2 : OMA.S_oeis_a245873.get x (3 + 2) = (x 5).val := rfl
  simp only [g0_0, g0_1, g0_2, g1_0, g1_1, g1_2, g2_0, g2_1, g2_2, g3_0, g3_1, g3_2]
  unfold GW
  simp only [Nat.add_right_cancel_iff]

theorem a_eq (n : ℕ) : OMA.S_oeis_a245873.a n = ((K (n + 1) : ℕ) : ℤ) := by
  unfold OMA.S_oeis_a245873.a K
  exact congrArg (fun s : Finset (Fin 6 → Fin (n + 1)) => (s.card : ℤ))
    (Finset.filter_congr (fun x _ => goodGW x))

/-- side of a value: 0 = low, 1 = the middle, 2 = high -/
def sg (N v : ℕ) : ℕ := if 2 * v + 1 < N then 0 else if 2 * v + 1 = N then 1 else 2

theorem sg_lt (N v : ℕ) : sg N v < 3 := by
  unfold sg
  split_ifs <;> omega

/-- the class of a value: the smaller of `v` and its partner -/
def lw (N v : ℕ) : ℕ := if 2 * v + 1 < N then v else N - 1 - v

/-- the value with side `t` and class `yv` -/
def natv (t C N yv : ℕ) : ℕ := if t = 0 then yv else if t = 1 then C else N - 1 - yv

/-- "the two entries total `N - 1`", in terms of sides and classes -/
def rel (t : Fin 6 → ℕ) (y : Fin 6 → ℕ) (p q : Fin 6) : Prop :=
  (t p = 1 ∧ t q = 1) ∨ ((t p = 0 ∧ t q = 2 ∨ t p = 2 ∧ t q = 0) ∧ y p = y q)

instance rel_dec (t : Fin 6 → ℕ) (y : Fin 6 → ℕ) : DecidableRel (rel t y) := fun p q => by
  unfold rel
  infer_instance

/-- the condition on the classes, for a fixed side pattern `t`; middle entries copy entry `i0` -/
def Q (t : Fin 6 → ℕ) (i0 : Fin 6) (y : Fin 6 → ℕ) : Prop :=
  GW (rel t y) ∧ ∀ i, t i = 1 → y i = y i0

instance Q_dec (t : Fin 6 → ℕ) (i0 : Fin 6) : DecidablePred (Q t i0) := fun y => by
  unfold Q
  infer_instance

theorem hQ (t : Fin 6 → ℕ) (i0 : Fin 6) (x y : Fin 6 → ℕ) (h : ∀ i j, x i < x j ↔ y i < y j) :
    Q t i0 x ↔ Q t i0 y := by
  have he : ∀ i j, x i = x j ↔ y i = y j := fun i j => by
    have h1 := h i j
    have h2 := h j i
    omega
  have hr : ∀ p q, rel t x p q ↔ rel t y p q := fun p q => by
    unfold rel
    rw [he]
  unfold Q
  exact and_congr (GW_congr hr) (forall_congr' fun i => imp_congr_right fun _ => he i i0)

/-- the side pattern of an array -/
def keyf (N : ℕ) (x : Fin 6 → Fin N) : Fin 6 → Fin 3 := fun i => ⟨sg N (x i).val, sg_lt N _⟩

theorem K_fib (N : ℕ) : K N = ∑ s : Fin 6 → Fin 3,
    ((univ.filter fun x : Fin 6 → Fin N => GW (fun p q => (x p).val + (x q).val + 1 = N)).filter
      fun x => keyf N x = s).card := by
  unfold K
  exact Finset.card_eq_sum_card_fiberwise (f := keyf N) (t := univ)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))

theorem fiber (N C : ℕ) (hN : N = 2 * C ∨ N = 2 * C + 1) (s : Fin 6 → Fin 3) (i0 : Fin 6)
    (h0 : (s i0).val ≠ 1) (hadm : ∀ i, (s i).val = 1 → N = 2 * C + 1) :
    ((univ.filter fun x : Fin 6 → Fin N => GW (fun p q => (x p).val + (x q).val + 1 = N)).filter
      fun x => keyf N x = s).card =
    (univ.filter fun y : Fin 6 → Fin C => Q (fun i => (s i).val) i0 (fun i => (y i).val)).card := by
  symm
  have hs3 : ∀ i, (s i).val < 3 := fun i => (s i).isLt
  have hmid : ∀ i, (s i).val ≠ 1 ∨ N = 2 * C + 1 := fun i => by
    by_cases h : (s i).val = 1
    · exact Or.inr (hadm i h)
    · exact Or.inl h
  have hlt : ∀ (y : Fin 6 → Fin C) (i : Fin 6), natv (s i).val C N (y i).val < N := by
    intro y i
    have b1 := (y i).isLt
    unfold natv
    split_ifs <;> omega
  refine Finset.card_bij (fun y _ i => (⟨natv (s i).val C N (y i).val, hlt y i⟩ : Fin N)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨-, hq⟩ := Finset.mem_filter.1 hy
    unfold Q at hq
    have hgw := hq.1
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · refine (GW_congr fun p q => ?_).2 hgw
      show natv (s p).val C N (y p).val + natv (s q).val C N (y q).val + 1 = N ↔
        ((s p).val = 1 ∧ (s q).val = 1) ∨
          (((s p).val = 0 ∧ (s q).val = 2 ∨ (s p).val = 2 ∧ (s q).val = 0) ∧ (y p).val = (y q).val)
      have b1 := (y p).isLt
      have b2 := (y q).isLt
      have b3 := hs3 p
      have b4 := hs3 q
      have b5 := hmid p
      have b6 := hmid q
      unfold natv
      split_ifs <;> omega
    · funext i
      apply Fin.ext
      show sg N (natv (s i).val C N (y i).val) = (s i).val
      have b1 := (y i).isLt
      have b3 := hs3 i
      have b5 := hmid i
      unfold sg natv
      split_ifs <;> omega
  · intro y1 hy1 y2 hy2 h
    obtain ⟨-, hq1⟩ := Finset.mem_filter.1 hy1
    obtain ⟨-, hq2⟩ := Finset.mem_filter.1 hy2
    unfold Q at hq1 hq2
    have hv : ∀ i, natv (s i).val C N (y1 i).val = natv (s i).val C N (y2 i).val :=
      fun i => congrArg Fin.val (congrFun h i)
    have hnm : ∀ i, (s i).val ≠ 1 → (y1 i).val = (y2 i).val := by
      intro i hi
      have e := hv i
      have b1 := (y1 i).isLt
      have b2 := (y2 i).isLt
      have b3 := hs3 i
      unfold natv at e
      split_ifs at e <;> omega
    funext i
    apply Fin.ext
    by_cases hi : (s i).val = 1
    · have a1 : (y1 i).val = (y1 i0).val := hq1.2 i hi
      have a2 : (y2 i).val = (y2 i0).val := hq2.2 i hi
      have a3 := hnm i0 h0
      omega
    · exact hnm i hi
  · intro x hx
    obtain ⟨hx1, hsx⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hgw⟩ := Finset.mem_filter.1 hx1
    have hsg : ∀ i, sg N (x i).val = (s i).val := fun i => congrArg Fin.val (congrFun hsx i)
    have hxl : ∀ i, (x i).val < N := fun i => (x i).isLt
    have hyl : ∀ i, (if (s i).val = 1 then lw N (x i0).val else lw N (x i).val) < C := by
      intro i
      have h1 := hsg i
      have h2 := hsg i0
      have b1 := hxl i
      have b2 := hxl i0
      have b3 := hs3 i
      have b5 := hmid i
      unfold sg at h1 h2
      unfold lw
      split_ifs at h1 h2 ⊢ <;> omega
    refine ⟨fun i => ⟨if (s i).val = 1 then lw N (x i0).val else lw N (x i).val, hyl i⟩, ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      unfold Q
      refine ⟨?_, ?_⟩
      · refine (GW_congr fun p q => ?_).1 hgw
        show (x p).val + (x q).val + 1 = N ↔
          ((s p).val = 1 ∧ (s q).val = 1) ∨
            (((s p).val = 0 ∧ (s q).val = 2 ∨ (s p).val = 2 ∧ (s q).val = 0) ∧
              (if (s p).val = 1 then lw N (x i0).val else lw N (x p).val) =
                (if (s q).val = 1 then lw N (x i0).val else lw N (x q).val))
        have h1 := hsg p
        have h2 := hsg q
        have h3 := hsg i0
        have b1 := hxl p
        have b2 := hxl q
        have b3 := hxl i0
        have b4 := hs3 p
        have b5 := hs3 q
        unfold sg at h1 h2 h3
        unfold lw
        split_ifs at h1 h2 h3 ⊢ <;> omega
      · intro i hi
        show (if (s i).val = 1 then lw N (x i0).val else lw N (x i).val) =
          (if (s i0).val = 1 then lw N (x i0).val else lw N (x i0).val)
        rw [if_pos hi, if_neg h0]
    · funext i
      apply Fin.ext
      show natv (s i).val C N (if (s i).val = 1 then lw N (x i0).val else lw N (x i).val) = (x i).val
      have h1 := hsg i
      have h3 := hsg i0
      have b1 := hxl i
      have b2 := hxl i0
      have b3 := hs3 i
      have b5 := hmid i
      unfold sg at h1 h3
      unfold natv lw
      split_ifs at h1 h3 ⊢ <;> omega

/-- an entry that is not the middle (when there is one) -/
noncomputable def i0f (s : Fin 6 → Fin 3) : Fin 6 := if h : ∃ i, (s i).val ≠ 1 then h.choose else 0

theorem i0f_spec (s : Fin 6 → Fin 3) (h : ∃ i, (s i).val ≠ 1) : (s (i0f s)).val ≠ 1 := by
  unfold i0f
  rw [dif_pos h]
  exact h.choose_spec

/-- the count of class arrays for the side pattern `s` -/
noncomputable def cy (C : ℕ) (s : Fin 6 → Fin 3) : ℕ :=
  (univ.filter fun y : Fin 6 → Fin C => Q (fun i => (s i).val) (i0f s) (fun i => (y i).val)).card

theorem K_even (C : ℕ) : K (2 * C) =
    ∑ s ∈ (univ.filter fun s : Fin 6 → Fin 3 => ∀ i, (s i).val ≠ 1), cy C s := by
  rw [K_fib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · exact fiber (2 * C) C (Or.inl rfl) s (i0f s) (i0f_spec s ⟨0, hs 0⟩) (fun i hi => absurd hi (hs i))
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    apply hs
    intro i hi
    have h1 : sg (2 * C) (x i).val = (s i).val := congrArg Fin.val (congrFun hx i)
    unfold sg at h1
    split_ifs at h1 <;> omega

theorem add_congr' {a b c d : ℕ} (h1 : a = c) (h2 : b = d) : a + b = c + d := h1 ▸ h2 ▸ rfl

theorem K_odd (C : ℕ) : K (2 * C + 1) =
    (∑ s ∈ (univ.filter fun s : Fin 6 → Fin 3 => ∃ i, (s i).val ≠ 1), cy C s) + 1 := by
  rw [K_fib]
  refine (Finset.sum_filter_add_sum_filter_not univ (fun s : Fin 6 → Fin 3 => ∃ i, (s i).val ≠ 1) _).symm.trans ?_
  refine add_congr' ?_ ?_
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := (Finset.mem_filter.1 hs).2
    exact fiber (2 * C + 1) C (Or.inr rfl) s (i0f s) (i0f_spec s hs') (fun _ _ => rfl)
  · rw [Finset.sum_eq_single (fun _ => (1 : Fin 3))]
    · have hc : ∀ x : Fin 6 → Fin (2 * C + 1), keyf (2 * C + 1) x = (fun _ => (1 : Fin 3)) →
          ∀ i, (x i).val = C := by
        intro x hx i
        have h1 : sg (2 * C + 1) (x i).val = 1 := congrArg Fin.val (congrFun hx i)
        unfold sg at h1
        split_ifs at h1 <;> omega
      rw [Finset.card_eq_one]
      refine ⟨fun _ => ⟨C, by omega⟩, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hx⟩
        funext i
        exact Fin.ext (hc x hx i)
      · rintro rfl
        refine ⟨?_, ?_⟩
        · unfold GW
          refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;> (show C + C + 1 = 2 * C + 1; omega)
        · funext i
          apply Fin.ext
          show sg (2 * C + 1) C = 1
          unfold sg
          split_ifs <;> omega
    · intro s hs hne
      exfalso
      apply hne
      funext i
      have h2 := (Finset.mem_filter.1 hs).2
      apply Fin.ext
      by_contra hcn
      exact h2 ⟨i, hcn⟩
    · intro h
      exfalso
      apply h
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨i, hi⟩
      exact hi rfl

noncomputable def F0 (k : ℕ) : ℕ :=
  ∑ s ∈ (univ.filter fun s : Fin 6 → Fin 3 => ∀ i, (s i).val ≠ 1), cnt 6 (Q (fun i => (s i).val) (i0f s)) k

noncomputable def F1 (k : ℕ) : ℕ :=
  ∑ s ∈ (univ.filter fun s : Fin 6 → Fin 3 => ∃ i, (s i).val ≠ 1), cnt 6 (Q (fun i => (s i).val) (i0f s)) k

theorem cy_eq (C : ℕ) (s : Fin 6 → Fin 3) :
    cy C s = ∑ k ∈ range (C + 1), C.choose k * cnt 6 (Q (fun i => (s i).val) (i0f s)) k :=
  pattern_count 6 C _ (hQ _ _)

theorem KE (C : ℕ) : K (2 * C) = ∑ k ∈ range (C + 1), C.choose k * F0 k := by
  rw [K_even]
  unfold F0
  simp only [cy_eq, Finset.mul_sum]
  exact Finset.sum_comm

theorem KO (C : ℕ) : K (2 * C + 1) = (∑ k ∈ range (C + 1), C.choose k * F1 k) + 1 := by
  rw [K_odd]
  unfold F1
  simp only [cy_eq, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem F0_zero (k : ℕ) (hk : 6 < k) : F0 k = 0 :=
  Finset.sum_eq_zero fun s _ => cnt_zero 6 _ k hk

theorem F1_zero (k : ℕ) (hk : 6 < k) : F1 k = 0 :=
  Finset.sum_eq_zero fun s _ => cnt_zero 6 _ k hk

theorem nbeq (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- some pair of the window totals `N - 1` -/
def hit (N w0 w1 w2 : ℕ) : Bool :=
  (Nat.beq (w0 + w1 + 1) N || (Nat.beq (w0 + w2 + 1) N || Nat.beq (w1 + w2 + 1) N))

theorem hit_iff (N w0 w1 w2 : ℕ) : hit N w0 w1 w2 = true ↔ w0 + w1 + 1 = N ∨ w0 + w2 + 1 = N ∨ w1 + w2 + 1 = N := by
  unfold hit
  simp only [Bool.or_eq_true, nbeq]

/-- the window is forbidden -/
def bad (N w0 w1 w2 : ℕ) : Bool := !(hit N w0 w1 w2)

theorem bad_iff (N w0 w1 w2 : ℕ) : bad N w0 w1 w2 = false ↔ (w0 + w1 + 1 = N ∨ w0 + w2 + 1 = N ∨ w1 + w2 + 1 = N) := by
  unfold bad
  rw [Bool.not_eq_false', hit_iff]

def R : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | N, s0, s1, d :: t => !(bad N s0 s1 d) && R N s1 d t

def B0 (N : ℕ) : List ℕ → Bool
  | s0 :: s1 :: t => R N s0 s1 t
  | _ => true

def mkT (k : ℕ) (f : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range k).map fun s0 => (List.range k).map fun s1 => f s0 s1

def look (T : List (List ℕ)) (s0 s1 : ℕ) : ℕ := ((T.getD s0 []).getD s1 0)

theorem look_mkT (k : ℕ) (f : ℕ → ℕ → ℕ) (s0 s1 : ℕ) (hs0 : s0 < k) (hs1 : s1 < k) :
    look (mkT k f) s0 s1 = f s0 s1 := by
  simp [look, mkT, List.getD_eq_getElem?_getD, hs0, hs1]

def tab (N k : ℕ) : ℕ → List (List ℕ)
  | 0 => mkT k fun _ _ => 1
  | m + 1 => mkT k fun s0 s1 => sumTo (fun d => cond (bad N s0 s1 d) 0 (look (tab N k m) s1 d)) k

theorem dp (N k : ℕ) : ∀ (m s0 s1 : ℕ), s0 < k → s1 < k →
    cntL m k (R N s0 s1) = look (tab N k m) s0 s1
  | 0, s0, s1, hs0, hs1 => by
    rw [show tab N k 0 = mkT k fun _ _ => 1 from rfl, look_mkT k _ s0 s1 hs0 hs1]
    rfl
  | m + 1, s0, s1, hs0, hs1 => by
    rw [show tab N k (m + 1) = mkT k fun s0 s1 =>
      sumTo (fun d => cond (bad N s0 s1 d) 0 (look (tab N k m) s1 d)) k from rfl,
      look_mkT k _ s0 s1 hs0 hs1]
    show sumTo (fun d => cntL m k (fun t => R N s0 s1 (d :: t))) k = _
    refine sumTo_congr _ _ k (fun d hd => ?_)
    show cntL m k (fun t => !(bad N s0 s1 d) && R N s1 d t) = _
    cases bad N s0 s1 d
    · show cntL m k (fun t => R N s1 d t) = look (tab N k m) s1 d
      exact dp N k m s1 d hs1 hd
    · exact cntL_false m k

def tot (N k m : ℕ) : ℕ :=
  sumTo (fun s0 => sumTo (fun s1 => look (tab N k m) s0 s1) k) k

theorem cnt_total (N m k : ℕ) : cntL (m + 2) k (B0 N) = tot N k m := by
  show sumTo (fun s0 => sumTo (fun s1 => cntL m k (fun t => R N s0 s1 t)) k) k = _
  exact sumTo_congr _ _ k (fun s0 hs0 => sumTo_congr _ _ k (fun s1 hs1 => dp N k m s0 s1 hs0 hs1))

theorem hQB (N : ℕ) (x : Fin 6 → ℕ) : GW (fun p q => x p + x q + 1 = N) ↔ B0 N (List.ofFn x) = true := by
  have e : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    rfl
  rw [e]
  simp only [B0, R, Bool.and_eq_true, Bool.not_eq_true', bad_iff, and_true]
  exact Iff.rfl

theorem Kt (N : ℕ) : K N = tot N N 4 := by
  rw [← cnt_total N 4 N, ← linkL]
  unfold K
  exact congrArg Finset.card (Finset.filter_congr fun x _ => hQB N _)

theorem A0 : tot 0 0 4 = 0 := by decide +kernel
theorem A1 : tot 1 1 4 = 1 := by decide +kernel
theorem A2 : tot 2 2 4 = 26 := by decide +kernel
theorem A3 : tot 3 3 4 = 239 := by decide +kernel
theorem A4 : tot 4 4 4 = 676 := by decide +kernel
theorem A5 : tot 5 5 4 = 1629 := by decide +kernel
theorem A6 : tot 6 6 4 = 3102 := by decide +kernel
theorem A7 : tot 7 7 4 = 5515 := by decide +kernel
theorem A8 : tot 8 8 4 = 8840 := by decide +kernel
theorem A9 : tot 9 9 4 = 13625 := by decide +kernel
theorem A10 : tot 10 10 4 = 19810 := by decide +kernel
theorem A11 : tot 11 11 4 = 28071 := by decide +kernel
theorem A12 : tot 12 12 4 = 38316 := by decide +kernel
theorem A13 : tot 13 13 4 = 51349 := by decide +kernel

theorem cgE0 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C) = ∑ k ∈ range (C + 1), C.choose k * f k) : f 0 = 0 := by
  have h := hf 0
  rw [show K (2 * 0) = 0 from (Kt 0).trans A0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, show Nat.choose 0 0 = 1 from by decide] at h
  omega

theorem cgE1 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C) = ∑ k ∈ range (C + 1), C.choose k * f k) : f 1 = 26 := by
  have h := hf 1
  rw [show K (2 * 1) = 26 from (Kt 2).trans A2] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgE0 f hf, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide] at h
  omega

theorem cgE2 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C) = ∑ k ∈ range (C + 1), C.choose k * f k) : f 2 = 624 := by
  have h := hf 2
  rw [show K (2 * 2) = 676 from (Kt 4).trans A4] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgE0 f hf, cgE1 f hf, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide] at h
  omega

theorem cgE3 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C) = ∑ k ∈ range (C + 1), C.choose k * f k) : f 3 = 1152 := by
  have h := hf 3
  rw [show K (2 * 3) = 3102 from (Kt 6).trans A6] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgE0 f hf, cgE1 f hf, cgE2 f hf, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide] at h
  omega

theorem cgE4 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C) = ∑ k ∈ range (C + 1), C.choose k * f k) : f 4 = 384 := by
  have h := hf 4
  rw [show K (2 * 4) = 8840 from (Kt 8).trans A8] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgE0 f hf, cgE1 f hf, cgE2 f hf, cgE3 f hf, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide] at h
  omega

theorem cgE5 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C) = ∑ k ∈ range (C + 1), C.choose k * f k) : f 5 = 0 := by
  have h := hf 5
  rw [show K (2 * 5) = 19810 from (Kt 10).trans A10] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgE0 f hf, cgE1 f hf, cgE2 f hf, cgE3 f hf, cgE4 f hf, show Nat.choose 5 0 = 1 from by decide, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide, show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide] at h
  omega

theorem cgE6 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C) = ∑ k ∈ range (C + 1), C.choose k * f k) : f 6 = 0 := by
  have h := hf 6
  rw [show K (2 * 6) = 38316 from (Kt 12).trans A12] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgE0 f hf, cgE1 f hf, cgE2 f hf, cgE3 f hf, cgE4 f hf, cgE5 f hf, show Nat.choose 6 0 = 1 from by decide, show Nat.choose 6 1 = 6 from by decide, show Nat.choose 6 2 = 15 from by decide, show Nat.choose 6 3 = 20 from by decide, show Nat.choose 6 4 = 15 from by decide, show Nat.choose 6 5 = 6 from by decide, show Nat.choose 6 6 = 1 from by decide] at h
  omega

theorem KE_sum (C : ℕ) : K (2 * C) = C.choose 0 * 0 + C.choose 1 * 26 + C.choose 2 * 624 + C.choose 3 * 1152 + C.choose 4 * 384 + C.choose 5 * 0 + C.choose 6 * 0 := by
  rw [KE]
  have e1 : ∑ k ∈ range (C + 1), C.choose k * F0 k =
      ∑ k ∈ range (C + 8), C.choose k * F0 k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : C < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.zero_mul]
  have e2 : ∑ k ∈ range 7, C.choose k * F0 k =
      ∑ k ∈ range (C + 8), C.choose k * F0 k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : 6 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [F0_zero k hk', Nat.mul_zero]
  rw [e1, ← e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgE0 F0 KE, cgE1 F0 KE, cgE2 F0 KE, cgE3 F0 KE, cgE4 F0 KE, cgE5 F0 KE, cgE6 F0 KE]
  ring

theorem cgO0 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C + 1) = (∑ k ∈ range (C + 1), C.choose k * f k) + 1) : f 0 = 0 := by
  have h := hf 0
  rw [show K (2 * 0 + 1) = 1 from (Kt 1).trans A1] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, show Nat.choose 0 0 = 1 from by decide] at h
  omega

theorem cgO1 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C + 1) = (∑ k ∈ range (C + 1), C.choose k * f k) + 1) : f 1 = 238 := by
  have h := hf 1
  rw [show K (2 * 1 + 1) = 239 from (Kt 3).trans A3] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgO0 f hf, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide] at h
  omega

theorem cgO2 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C + 1) = (∑ k ∈ range (C + 1), C.choose k * f k) + 1) : f 2 = 1152 := by
  have h := hf 2
  rw [show K (2 * 2 + 1) = 1629 from (Kt 5).trans A5] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgO0 f hf, cgO1 f hf, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide] at h
  omega

theorem cgO3 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C + 1) = (∑ k ∈ range (C + 1), C.choose k * f k) + 1) : f 3 = 1344 := by
  have h := hf 3
  rw [show K (2 * 3 + 1) = 5515 from (Kt 7).trans A7] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgO0 f hf, cgO1 f hf, cgO2 f hf, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide] at h
  omega

theorem cgO4 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C + 1) = (∑ k ∈ range (C + 1), C.choose k * f k) + 1) : f 4 = 384 := by
  have h := hf 4
  rw [show K (2 * 4 + 1) = 13625 from (Kt 9).trans A9] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgO0 f hf, cgO1 f hf, cgO2 f hf, cgO3 f hf, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide] at h
  omega

theorem cgO5 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C + 1) = (∑ k ∈ range (C + 1), C.choose k * f k) + 1) : f 5 = 0 := by
  have h := hf 5
  rw [show K (2 * 5 + 1) = 28071 from (Kt 11).trans A11] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgO0 f hf, cgO1 f hf, cgO2 f hf, cgO3 f hf, cgO4 f hf, show Nat.choose 5 0 = 1 from by decide, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide, show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide] at h
  omega

theorem cgO6 (f : ℕ → ℕ) (hf : ∀ C, K (2 * C + 1) = (∑ k ∈ range (C + 1), C.choose k * f k) + 1) : f 6 = 0 := by
  have h := hf 6
  rw [show K (2 * 6 + 1) = 51349 from (Kt 13).trans A13] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgO0 f hf, cgO1 f hf, cgO2 f hf, cgO3 f hf, cgO4 f hf, cgO5 f hf, show Nat.choose 6 0 = 1 from by decide, show Nat.choose 6 1 = 6 from by decide, show Nat.choose 6 2 = 15 from by decide, show Nat.choose 6 3 = 20 from by decide, show Nat.choose 6 4 = 15 from by decide, show Nat.choose 6 5 = 6 from by decide, show Nat.choose 6 6 = 1 from by decide] at h
  omega

theorem KO_sum (C : ℕ) : K (2 * C + 1) = C.choose 0 * 0 + C.choose 1 * 238 + C.choose 2 * 1152 + C.choose 3 * 1344 + C.choose 4 * 384 + C.choose 5 * 0 + C.choose 6 * 0 + 1 := by
  rw [KO]
  have e1 : ∑ k ∈ range (C + 1), C.choose k * F1 k =
      ∑ k ∈ range (C + 8), C.choose k * F1 k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : C < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.zero_mul]
  have e2 : ∑ k ∈ range 7, C.choose k * F1 k =
      ∑ k ∈ range (C + 8), C.choose k * F1 k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : 6 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [F1_zero k hk', Nat.mul_zero]
  rw [e1, ← e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cgO0 F1 KO, cgO1 F1 KO, cgO2 F1 KO, cgO3 F1 KO, cgO4 F1 KO, cgO5 F1 KO, cgO6 F1 KO]
  ring

theorem ch1 (N : ℕ) : (1 : ℤ) * (N.choose 1 : ℤ) = N := by
  rw [Nat.choose_one_right, one_mul]

theorem ch2 (N : ℕ) : 2 * (N.choose 2 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 2 = N.choose 1 + N.choose 2 := Nat.choose_succ_succ' N 1
    have h1 := ch1 N
    rw [e]
    push_cast
    linarith

theorem ch3 (N : ℕ) : 6 * (N.choose 3 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 3 = N.choose 2 + N.choose 3 := Nat.choose_succ_succ' N 2
    have h1 := ch2 N
    rw [e]
    push_cast
    linarith

theorem ch4 (N : ℕ) : 24 * (N.choose 4 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 4 = N.choose 3 + N.choose 4 := Nat.choose_succ_succ' N 3
    have h1 := ch3 N
    rw [e]
    push_cast
    linarith

theorem ch5 (N : ℕ) : 120 * (N.choose 5 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 5 = N.choose 4 + N.choose 5 := Nat.choose_succ_succ' N 4
    have h1 := ch4 N
    rw [e]
    push_cast
    linarith

theorem ch6 (N : ℕ) : 720 * (N.choose 6 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 6 = N.choose 5 + N.choose 6 := Nat.choose_succ_succ' N 5
    have h1 := ch5 N
    rw [e]
    push_cast
    linarith


theorem hFE (C : ℕ) : 720 * ((K (2 * C) : ℕ) : ℤ) =
    0 + 18720 * ((C : ℤ)) + 224640 * ((C : ℤ) * ((C : ℤ) - 1)) + 138240 * ((C : ℤ) * ((C : ℤ) - 1) * ((C : ℤ) - 2)) + 11520 * ((C : ℤ) * ((C : ℤ) - 1) * ((C : ℤ) - 2) * ((C : ℤ) - 3)) + 0 * ((C : ℤ) * ((C : ℤ) - 1) * ((C : ℤ) - 2) * ((C : ℤ) - 3) * ((C : ℤ) - 4)) + 0 * ((C : ℤ) * ((C : ℤ) - 1) * ((C : ℤ) - 2) * ((C : ℤ) - 3) * ((C : ℤ) - 4) * ((C : ℤ) - 5)) := by
  have ha : ((K (2 * C) : ℕ) : ℤ) = (C.choose 0 : ℤ) * 0 + (C.choose 1 : ℤ) * 26 + (C.choose 2 : ℤ) * 624 + (C.choose 3 : ℤ) * 1152 + (C.choose 4 : ℤ) * 384 + (C.choose 5 : ℤ) * 0 + (C.choose 6 : ℤ) * 0 := by
    rw [KE_sum]
    push_cast
    ring
  have h0 : (C.choose 0 : ℤ) = 1 := by simp
  linear_combination 720 * ha + 0 * h0 + 18720 * ch1 C + 224640 * ch2 C + 138240 * ch3 C + 11520 * ch4 C + 0 * ch5 C + 0 * ch6 C

theorem hFO (C : ℕ) : 720 * ((K (2 * C + 1) : ℕ) : ℤ) =
    720 + 171360 * ((C : ℤ)) + 414720 * ((C : ℤ) * ((C : ℤ) - 1)) + 161280 * ((C : ℤ) * ((C : ℤ) - 1) * ((C : ℤ) - 2)) + 11520 * ((C : ℤ) * ((C : ℤ) - 1) * ((C : ℤ) - 2) * ((C : ℤ) - 3)) + 0 * ((C : ℤ) * ((C : ℤ) - 1) * ((C : ℤ) - 2) * ((C : ℤ) - 3) * ((C : ℤ) - 4)) + 0 * ((C : ℤ) * ((C : ℤ) - 1) * ((C : ℤ) - 2) * ((C : ℤ) - 3) * ((C : ℤ) - 4) * ((C : ℤ) - 5)) := by
  have ha : ((K (2 * C + 1) : ℕ) : ℤ) = (C.choose 0 : ℤ) * 0 + (C.choose 1 : ℤ) * 238 + (C.choose 2 : ℤ) * 1152 + (C.choose 3 : ℤ) * 1344 + (C.choose 4 : ℤ) * 384 + (C.choose 5 : ℤ) * 0 + (C.choose 6 : ℤ) * 0 + 1 := by
    rw [KO_sum]
    push_cast
    ring
  have h0 : (C.choose 0 : ℤ) = 1 := by simp
  linear_combination 720 * ha + 0 * h0 + 171360 * ch1 C + 414720 * ch2 C + 161280 * ch3 C + 11520 * ch4 C + 0 * ch5 C + 0 * ch6 C

/-- the coefficients of the generating function -/
noncomputable def bq (n : ℕ) : ℚ := if n < 1 then 0 else (OMA.S_oeis_a245873.a n : ℚ)

theorem bodd (c : ℕ) : bq (2 * c + 1) = (-8) + (-3) * (2 * (c : ℚ) + 1) + (20) * (2 * (c : ℚ) + 1) ^ 2 + (16) * (2 * (c : ℚ) + 1) ^ 3 + (1) * (2 * (c : ℚ) + 1) ^ 4 := by
  unfold bq
  rw [if_neg (by omega), a_eq, show 2 * c + 1 + 1 = 2 * (c + 1) from by ring]
  have h' := congrArg (Int.cast : ℤ → ℚ) (hFE (c + 1))
  push_cast at h' ⊢
  linear_combination (1 / 720 : ℚ) * h'

theorem beven (c : ℕ) : bq (2 * c + 2) = (1) + (7) * (2 * (c : ℚ) + 2) + (20) * (2 * (c : ℚ) + 2) ^ 2 + (16) * (2 * (c : ℚ) + 2) ^ 3 + (1) * (2 * (c : ℚ) + 2) ^ 4 := by
  unfold bq
  rw [if_neg (by omega), a_eq, show 2 * c + 2 + 1 = 2 * (c + 1) + 1 from by ring]
  have h' := congrArg (Int.cast : ℤ → ℚ) (hFO (c + 1))
  push_cast at h' ⊢
  linear_combination (1 / 720 : ℚ) * h'

theorem bq0 : bq 0 = 0 := if_pos (by norm_num)
theorem bq1 : bq 1 = 26 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, bodd 0]
  norm_num
theorem bq2 : bq 2 = 239 := by
  rw [show (2 : ℕ) = 2 * 0 + 2 from rfl, beven 0]
  norm_num
theorem bq3 : bq 3 = 676 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, bodd 1]
  norm_num
theorem bq4 : bq 4 = 1629 := by
  rw [show (4 : ℕ) = 2 * 1 + 2 from rfl, beven 1]
  norm_num
theorem bq5 : bq 5 = 3102 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, bodd 2]
  norm_num
theorem bq6 : bq 6 = 5515 := by
  rw [show (6 : ℕ) = 2 * 2 + 2 from rfl, beven 2]
  norm_num
theorem bq7 : bq 7 = 8840 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 from rfl, bodd 3]
  norm_num

theorem key (n : ℕ) : bq n
      + (-3) * (if 1 ≤ n then bq (n - 1) else 0)
      + (1) * (if 2 ≤ n then bq (n - 2) else 0)
      + (5) * (if 3 ≤ n then bq (n - 3) else 0)
      + (-5) * (if 4 ≤ n then bq (n - 4) else 0)
      + (-1) * (if 5 ≤ n then bq (n - 5) else 0)
      + (3) * (if 6 ≤ n then bq (n - 6) else 0)
      + (-1) * (if 7 ≤ n then bq (n - 7) else 0)
      = (26) * (if n = 1 then 1 else 0) + (161) * (if n = 2 then 1 else 0) + (-15) * (if n = 3 then 1 else 0) + (-30) * (if n = 4 then 1 else 0) + (-44) * (if n = 5 then 1 else 0) + (-3) * (if n = 6 then 1 else 0) + (1) * (if n = 7 then 1 else 0) := by
  by_cases hn : n < 8
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    · norm_num [bq0]
    · norm_num [bq1, bq0]
    · norm_num [bq2, bq1, bq0]
    · norm_num [bq3, bq2, bq1, bq0]
    · norm_num [bq4, bq3, bq2, bq1, bq0]
    · norm_num [bq5, bq4, bq3, bq2, bq1, bq0]
    · norm_num [bq6, bq5, bq4, bq3, bq2, bq1, bq0]
    · norm_num [bq7, bq6, bq5, bq4, bq3, bq2, bq1, bq0]
  · obtain ⟨c, hc⟩ : ∃ c, n = 2 * c + 8 ∨ n = 2 * c + 9 := ⟨(n - 8) / 2, by omega⟩
    rcases hc with rfl | rfl
    · simp only [if_pos (show 1 ≤ 2 * c + 8 by omega), if_pos (show 2 ≤ 2 * c + 8 by omega), if_pos (show 3 ≤ 2 * c + 8 by omega), if_pos (show 4 ≤ 2 * c + 8 by omega), if_pos (show 5 ≤ 2 * c + 8 by omega), if_pos (show 6 ≤ 2 * c + 8 by omega), if_pos (show 7 ≤ 2 * c + 8 by omega), if_neg (show ¬2 * c + 8 = 1 by omega), if_neg (show ¬2 * c + 8 = 2 by omega), if_neg (show ¬2 * c + 8 = 3 by omega), if_neg (show ¬2 * c + 8 = 4 by omega), if_neg (show ¬2 * c + 8 = 5 by omega), if_neg (show ¬2 * c + 8 = 6 by omega), if_neg (show ¬2 * c + 8 = 7 by omega)]
      rw [show 2 * c + 8 - 1 = 2 * (c + 3) + 1 from by omega, bodd (c + 3), show 2 * c + 8 - 2 = 2 * (c + 2) + 2 from by omega, beven (c + 2), show 2 * c + 8 - 3 = 2 * (c + 2) + 1 from by omega, bodd (c + 2), show 2 * c + 8 - 4 = 2 * (c + 1) + 2 from by omega, beven (c + 1), show 2 * c + 8 - 5 = 2 * (c + 1) + 1 from by omega, bodd (c + 1), show 2 * c + 8 - 6 = 2 * (c + 0) + 2 from by omega, beven (c + 0), show 2 * c + 8 - 7 = 2 * (c + 0) + 1 from by omega, bodd (c + 0), show 2 * c + 8 = 2 * (c + 3) + 2 from by omega, beven (c + 3)]
      push_cast
      ring
    · simp only [if_pos (show 1 ≤ 2 * c + 9 by omega), if_pos (show 2 ≤ 2 * c + 9 by omega), if_pos (show 3 ≤ 2 * c + 9 by omega), if_pos (show 4 ≤ 2 * c + 9 by omega), if_pos (show 5 ≤ 2 * c + 9 by omega), if_pos (show 6 ≤ 2 * c + 9 by omega), if_pos (show 7 ≤ 2 * c + 9 by omega), if_neg (show ¬2 * c + 9 = 1 by omega), if_neg (show ¬2 * c + 9 = 2 by omega), if_neg (show ¬2 * c + 9 = 3 by omega), if_neg (show ¬2 * c + 9 = 4 by omega), if_neg (show ¬2 * c + 9 = 5 by omega), if_neg (show ¬2 * c + 9 = 6 by omega), if_neg (show ¬2 * c + 9 = 7 by omega)]
      rw [show 2 * c + 9 - 1 = 2 * (c + 3) + 2 from by omega, beven (c + 3), show 2 * c + 9 - 2 = 2 * (c + 3) + 1 from by omega, bodd (c + 3), show 2 * c + 9 - 3 = 2 * (c + 2) + 2 from by omega, beven (c + 2), show 2 * c + 9 - 4 = 2 * (c + 2) + 1 from by omega, bodd (c + 2), show 2 * c + 9 - 5 = 2 * (c + 1) + 2 from by omega, beven (c + 1), show 2 * c + 9 - 6 = 2 * (c + 1) + 1 from by omega, bodd (c + 1), show 2 * c + 9 - 7 = 2 * (c + 0) + 2 from by omega, beven (c + 0), show 2 * c + 9 = 2 * (c + 4) + 1 from by omega, bodd (c + 4)]
      push_cast
      ring

end Pair245873

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a245873.main := by
  refine ⟨?_, ?_, ?_⟩
  · show PowerSeries.mk Pair245873.bq * ((1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) ^ 2 : PowerSeries ℚ) = PowerSeries.X * (26 + 161 * PowerSeries.X - 15 * PowerSeries.X ^ 2 - 30 * PowerSeries.X ^ 3 - 44 * PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6)
    have km44 : (PowerSeries.C (-44 : ℚ) : PowerSeries ℚ) = (-44 : PowerSeries ℚ) := by
      rw [map_neg]
      first
        | exact congrArg Neg.neg (map_ofNat _ _)
        | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
        | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 44)
        | norm_num
    have km30 : (PowerSeries.C (-30 : ℚ) : PowerSeries ℚ) = (-30 : PowerSeries ℚ) := by
      rw [map_neg]
      first
        | exact congrArg Neg.neg (map_ofNat _ _)
        | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
        | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 30)
        | norm_num
    have km15 : (PowerSeries.C (-15 : ℚ) : PowerSeries ℚ) = (-15 : PowerSeries ℚ) := by
      rw [map_neg]
      first
        | exact congrArg Neg.neg (map_ofNat _ _)
        | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
        | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 15)
        | norm_num
    have km5 : (PowerSeries.C (-5 : ℚ) : PowerSeries ℚ) = (-5 : PowerSeries ℚ) := by
      rw [map_neg]
      first
        | exact congrArg Neg.neg (map_ofNat _ _)
        | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
        | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 5)
        | norm_num
    have km3 : (PowerSeries.C (-3 : ℚ) : PowerSeries ℚ) = (-3 : PowerSeries ℚ) := by
      rw [map_neg]
      first
        | exact congrArg Neg.neg (map_ofNat _ _)
        | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
        | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 3)
        | norm_num
    have km1 : (PowerSeries.C (-1 : ℚ) : PowerSeries ℚ) = (-1 : PowerSeries ℚ) := by simp
    have k1 : (PowerSeries.C (1 : ℚ) : PowerSeries ℚ) = (1 : PowerSeries ℚ) := by simp
    have k3 : (PowerSeries.C (3 : ℚ) : PowerSeries ℚ) = (3 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 3
        | norm_num
    have k5 : (PowerSeries.C (5 : ℚ) : PowerSeries ℚ) = (5 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 5
        | norm_num
    have k26 : (PowerSeries.C (26 : ℚ) : PowerSeries ℚ) = (26 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 26
        | norm_num
    have k161 : (PowerSeries.C (161 : ℚ) : PowerSeries ℚ) = (161 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 161
        | norm_num
    have el : PowerSeries.mk Pair245873.bq * ((1 - PowerSeries.X) ^ 5 * (1 + PowerSeries.X) ^ 2 : PowerSeries ℚ)
        = PowerSeries.C (1 : ℚ) * PowerSeries.mk Pair245873.bq
        + PowerSeries.C (-3 : ℚ) * (PowerSeries.mk Pair245873.bq * PowerSeries.X ^ 1)
        + PowerSeries.C (1 : ℚ) * (PowerSeries.mk Pair245873.bq * PowerSeries.X ^ 2)
        + PowerSeries.C (5 : ℚ) * (PowerSeries.mk Pair245873.bq * PowerSeries.X ^ 3)
        + PowerSeries.C (-5 : ℚ) * (PowerSeries.mk Pair245873.bq * PowerSeries.X ^ 4)
        + PowerSeries.C (-1 : ℚ) * (PowerSeries.mk Pair245873.bq * PowerSeries.X ^ 5)
        + PowerSeries.C (3 : ℚ) * (PowerSeries.mk Pair245873.bq * PowerSeries.X ^ 6)
        + PowerSeries.C (-1 : ℚ) * (PowerSeries.mk Pair245873.bq * PowerSeries.X ^ 7) := by
      simp only [km44, km30, km15, km5, km3, km1, k1, k3, k5, k26, k161]
      ring
    have er : (PowerSeries.X * (26 + 161 * PowerSeries.X - 15 * PowerSeries.X ^ 2 - 30 * PowerSeries.X ^ 3 - 44 * PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6) : PowerSeries ℚ)
        = PowerSeries.C (26 : ℚ) * PowerSeries.X ^ 1 + PowerSeries.C (161 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (-15 : ℚ) * PowerSeries.X ^ 3 + PowerSeries.C (-30 : ℚ) * PowerSeries.X ^ 4 + PowerSeries.C (-44 : ℚ) * PowerSeries.X ^ 5 + PowerSeries.C (-3 : ℚ) * PowerSeries.X ^ 6 + PowerSeries.C (1 : ℚ) * PowerSeries.X ^ 7 := by
      simp only [km44, km30, km15, km5, km3, km1, k1, k3, k5, k26, k161]
      ring
    rw [el, er]
    ext n
    simp only [map_add, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    linear_combination Pair245873.key n
  · intro n hn hp
    obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c + 2 := by
      obtain ⟨k, hk⟩ := hp
      exact ⟨k - 1, by omega⟩
    have h := Pair245873.beven c
    unfold Pair245873.bq at h
    rw [if_neg (by omega)] at h
    rw [h]
    push_cast
    ring
  · intro n hn hp
    obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c + 1 := by
      obtain ⟨k, hk⟩ := hp
      exact ⟨k, by omega⟩
    have h := Pair245873.bodd c
    unfold Pair245873.bq at h
    rw [if_neg (by omega)] at h
    rw [h]
    push_cast
    ring
