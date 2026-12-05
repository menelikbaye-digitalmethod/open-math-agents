import OMAStatements.S_oeis_a200789
import Mathlib



namespace Mine.S_oeis_a200789

/-- `a n` = number of arrays `x : Fin 7 → Fin (n + 1)` with no three successive positions
`i, j, k` such that `x i < x j < x k`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 7 → Fin (n + 1))).filter fun x =>
    ∀ i j k : Fin 7, i.val + 1 = j.val → j.val + 1 = k.val → ¬(x i < x j ∧ x j < x k)).card

/-- The closed form and Colin Barker's conjectures for A200789: the closed form, the linear
recurrence for `n > 8`, and the g.f.
`x*(128 + 767*x + 960*x^2 + 123*x^3 + 60*x^4 - 28*x^5 + 8*x^6 - x^7) / (1 - x)^8`. -/
def MainProp : Prop :=
    (∀ n : ℕ, 5040 * (a n : ℤ) =
      2017 * (n : ℤ) ^ 7 + 19978 * (n : ℤ) ^ 6 + 80626 * (n : ℤ) ^ 5 + 169960 * (n : ℤ) ^ 4 + 199213 * (n : ℤ) ^ 3 + 127582 * (n : ℤ) ^ 2 + 40704 * (n : ℤ) + 5040) ∧
    (∀ n : ℕ, 8 < n →
      (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) ∧
    (1 - PowerSeries.X) ^ 8 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.X * (128 + 767 * PowerSeries.X + 960 * PowerSeries.X ^ 2 + 123 * PowerSeries.X ^ 3 + 60 * PowerSeries.X ^ 4 - 28 * PowerSeries.X ^ 5 + 8 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7)


end Mine.S_oeis_a200789


namespace A200789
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


/-- the pattern condition, written out -/
def Q (x : Fin 7 → ℕ) : Prop :=
  ¬(x 0 < x 1 ∧ x 1 < x 2) ∧ ¬(x 1 < x 2 ∧ x 2 < x 3) ∧ ¬(x 2 < x 3 ∧ x 3 < x 4) ∧ ¬(x 3 < x 4 ∧ x 4 < x 5) ∧ ¬(x 4 < x 5 ∧ x 5 < x 6)

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

theorem hQ (x y : Fin 7 → ℕ) (h : ∀ i j, x i < x j ↔ y i < y j) : Q x ↔ Q y := by
  unfold Q
  rw [h 0 1, h 1 2, h 2 3, h 3 4, h 4 5, h 5 6]

theorem tri (x : Fin 7 → ℕ) (a b c : Fin 7) (hab : a.val + 1 = b.val)
    (hbc : b.val + 1 = c.val) (i j k : Fin 7) (hi : i.val = a.val) (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) (h : ¬(x a < x b ∧ x b < x c)) : ¬(x i < x j ∧ x j < x k) := by
  have ei : i = a := Fin.ext hi
  have ej : j = b := Fin.ext (by omega)
  have ek : k = c := Fin.ext (by omega)
  rw [ei, ej, ek]; exact h

theorem char (n : ℕ) (x : Fin 7 → Fin (n + 1)) :
    (∀ i j k : Fin 7, i.val + 1 = j.val → j.val + 1 = k.val → ¬(x i < x j ∧ x j < x k)) ↔
      Q (fun i => (x i).val) := by
  constructor
  · intro h
    exact ⟨h 0 1 2 rfl rfl, h 1 2 3 rfl rfl, h 2 3 4 rfl rfl, h 3 4 5 rfl rfl, h 4 5 6 rfl rfl⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i j k hij hjk
    have hk := k.isLt
    have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
    rcases hi3 with h | h | h | h | h
    · exact tri (fun i => (x i).val) 0 1 2 rfl rfl i j k h hij hjk h0
    · exact tri (fun i => (x i).val) 1 2 3 rfl rfl i j k h hij hjk h1
    · exact tri (fun i => (x i).val) 2 3 4 rfl rfl i j k h hij hjk h2
    · exact tri (fun i => (x i).val) 3 4 5 rfl rfl i j k h hij hjk h3
    · exact tri (fun i => (x i).val) 4 5 6 rfl rfl i j k h hij hjk h4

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

/-- a forbidden step: into `c` from `b`, where `u` says the step into `b` was a rise -/
def bad (u : Bool) (b c : ℕ) : Bool := u && decide (b < c)

/-- the flag after stepping from `b` to `c` -/
def nxt (b c : ℕ) : Bool := decide (b < c)

/-- which lists of values are still allowed after an element `b`, where `u` records whether the
step into `b` was a rise -/
def R : ℕ → Bool → List ℕ → Bool
  | _, _, [] => true
  | b, u, c :: t => !(bad u b c) && R c (nxt b c) t

/-- the test on a whole list -/
def B0 : List ℕ → Bool
  | [] => true
  | a :: t => R a false t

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

theorem getD_map_range (f : ℕ → ℕ) (k b : ℕ) (hb : b < k) :
    ((List.range k).map f).getD b 0 = f b := by
  simp [List.getD_eq_getElem?_getD, hb]

/-- the table of counts, one row for each value of the flag -/
def tab (k : ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ((List.range k).map (fun _ => 1), (List.range k).map (fun _ => 1))
  | m + 1 =>
    ((List.range k).map (fun b =>
        sumTo (fun c => cond (bad false b c) 0
          ((cond (nxt b c) (tab k m).2 (tab k m).1).getD c 0)) k),
     (List.range k).map (fun b =>
        sumTo (fun c => cond (bad true b c) 0
          ((cond (nxt b c) (tab k m).2 (tab k m).1).getD c 0)) k))

def look (T : List ℕ × List ℕ) (b : ℕ) (u : Bool) : ℕ := (cond u T.2 T.1).getD b 0

theorem look_zero (k b : ℕ) (u : Bool) (hb : b < k) : look (tab k 0) b u = 1 := by
  cases u
  · exact getD_map_range (fun _ => 1) k b hb
  · exact getD_map_range (fun _ => 1) k b hb

theorem look_succ (k m b : ℕ) (u : Bool) (hb : b < k) : look (tab k (m + 1)) b u =
    sumTo (fun c => cond (bad u b c) 0 (look (tab k m) c (nxt b c))) k := by
  cases u
  · exact getD_map_range (fun b => sumTo (fun c => cond (bad false b c) 0
      ((cond (nxt b c) (tab k m).2 (tab k m).1).getD c 0)) k) k b hb
  · exact getD_map_range (fun b => sumTo (fun c => cond (bad true b c) 0
      ((cond (nxt b c) (tab k m).2 (tab k m).1).getD c 0)) k) k b hb

theorem dp (k : ℕ) : ∀ (m b : ℕ) (u : Bool), b < k → cntL m k (R b u) = look (tab k m) b u
  | 0, b, u, hb => by
    rw [look_zero k b u hb]
    rfl
  | m + 1, b, u, hb => by
    rw [look_succ k m b u hb]
    show sumTo (fun c => cntL m k (fun t => R b u (c :: t))) k = _
    refine sumTo_congr _ _ k (fun c hc => ?_)
    show cntL m k (fun t => !(bad u b c) && R c (nxt b c) t) = _
    cases bad u b c
    · show cntL m k (fun t => R c (nxt b c) t) = look (tab k m) c (nxt b c)
      exact dp k m c (nxt b c) hc
    · exact cntL_false m k

theorem cnt_total (m k : ℕ) :
    cntL (m + 1) k B0 = sumTo (fun a => look (tab k m) a false) k := by
  show sumTo (fun a => cntL m k (fun t => R a false t)) k = _
  exact sumTo_congr _ _ k (fun a ha => dp k m a false ha)

theorem hQB (x : Fin 7 → ℕ) : Q x ↔ B0 (List.ofFn x) = true := by
  have e : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    rfl
  rw [e]
  simp [Q, B0, R, bad, nxt]
  try omega

theorem linkQ (k : ℕ) :
    (univ.filter fun x : Fin 7 → Fin k => Q (fun i => (x i).val)).card = cntL 7 k B0 := by
  rw [← linkL]
  exact congrArg Finset.card (Finset.filter_congr fun x _ => hQB _)

theorem cnt_totalQ (k : ℕ) :
    cntL 7 k B0 = sumTo (fun a => look (tab k 6) a false) k :=
  cnt_total 6 k

/-- `f` has the binomial moments of the pattern count. -/
def IsMoments (f : ℕ → ℕ) : Prop :=
  ∀ N, cntL 7 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j

theorem hfQ : IsMoments (cnt 7 Q) :=
  fun N => (linkQ N).symm.trans (pattern_count 7 N Q hQ)

theorem A0 : sumTo (fun a => look (tab 0 6) a false) 0 = 0 := by decide +kernel
theorem A1 : sumTo (fun a => look (tab 1 6) a false) 1 = 1 := by decide +kernel
theorem A2 : sumTo (fun a => look (tab 2 6) a false) 2 = 128 := by decide +kernel
theorem A3 : sumTo (fun a => look (tab 3 6) a false) 3 = 1791 := by decide +kernel
theorem A4 : sumTo (fun a => look (tab 4 6) a false) 4 = 11704 := by decide +kernel
theorem A5 : sumTo (fun a => look (tab 5 6) a false) 5 = 50775 := by decide +kernel
theorem A6 : sumTo (fun a => look (tab 6 6) a false) 6 = 169884 := by decide +kernel
theorem A7 : sumTo (fun a => look (tab 7 6) a false) 7 = 474566 := by decide +kernel

theorem cg0 (f : ℕ → ℕ) (hf : IsMoments f) : f 0 = 0 := by
  have h := hf 0
  rw [cnt_totalQ 0, A0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, show Nat.choose 0 0 = 1 from by decide] at h
  omega

theorem c0 : cnt 7 Q 0 = 0 :=
  cg0 (cnt 7 Q) hfQ

theorem cg1 (f : ℕ → ℕ) (hf : IsMoments f) : f 1 = 1 := by
  have h := hf 1
  rw [cnt_totalQ 1, A1] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide] at h
  omega

theorem c1 : cnt 7 Q 1 = 1 :=
  cg1 (cnt 7 Q) hfQ

theorem cg2 (f : ℕ → ℕ) (hf : IsMoments f) : f 2 = 126 := by
  have h := hf 2
  rw [cnt_totalQ 2, A2] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide] at h
  omega

theorem c2 : cnt 7 Q 2 = 126 :=
  cg2 (cnt 7 Q) hfQ

theorem cg3 (f : ℕ → ℕ) (hf : IsMoments f) : f 3 = 1410 := by
  have h := hf 3
  rw [cnt_totalQ 3, A3] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide] at h
  omega

theorem c3 : cnt 7 Q 3 = 1410 :=
  cg3 (cnt 7 Q) hfQ

theorem cg4 (f : ℕ → ℕ) (hf : IsMoments f) : f 4 = 5304 := by
  have h := hf 4
  rw [cnt_totalQ 4, A4] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide] at h
  omega

theorem c4 : cnt 7 Q 4 = 5304 :=
  cg4 (cnt 7 Q) hfQ

theorem cg5 (f : ℕ → ℕ) (hf : IsMoments f) : f 5 = 8890 := by
  have h := hf 5
  rw [cnt_totalQ 5, A5] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, show Nat.choose 5 0 = 1 from by decide, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide, show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide] at h
  omega

theorem c5 : cnt 7 Q 5 = 8890 :=
  cg5 (cnt 7 Q) hfQ

theorem cg6 (f : ℕ → ℕ) (hf : IsMoments f) : f 6 = 6888 := by
  have h := hf 6
  rw [cnt_totalQ 6, A6] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, show Nat.choose 6 0 = 1 from by decide, show Nat.choose 6 1 = 6 from by decide, show Nat.choose 6 2 = 15 from by decide, show Nat.choose 6 3 = 20 from by decide, show Nat.choose 6 4 = 15 from by decide, show Nat.choose 6 5 = 6 from by decide, show Nat.choose 6 6 = 1 from by decide] at h
  omega

theorem c6 : cnt 7 Q 6 = 6888 :=
  cg6 (cnt 7 Q) hfQ

theorem cg7 (f : ℕ → ℕ) (hf : IsMoments f) : f 7 = 2017 := by
  have h := hf 7
  rw [cnt_totalQ 7, A7] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, show Nat.choose 7 0 = 1 from by decide, show Nat.choose 7 1 = 7 from by decide, show Nat.choose 7 2 = 21 from by decide, show Nat.choose 7 3 = 35 from by decide, show Nat.choose 7 4 = 35 from by decide, show Nat.choose 7 5 = 21 from by decide, show Nat.choose 7 6 = 7 from by decide, show Nat.choose 7 7 = 1 from by decide] at h
  omega

theorem c7 : cnt 7 Q 7 = 2017 :=
  cg7 (cnt 7 Q) hfQ

theorem a_sum (n : ℕ) : Mine.S_oeis_a200789.a n =
    (n + 1).choose 1 * 1 + (n + 1).choose 2 * 126 + (n + 1).choose 3 * 1410 + (n + 1).choose 4 * 5304 + (n + 1).choose 5 * 8890 + (n + 1).choose 6 * 6888 + (n + 1).choose 7 * 2017 := by
  have h : Mine.S_oeis_a200789.a n =
      (univ.filter fun x : Fin 7 → Fin (n + 1) => Q (fun i => (x i).val)).card := by
    unfold Mine.S_oeis_a200789.a
    exact congrArg Finset.card (Finset.filter_congr (fun x _ => char n x))
  rw [h, pattern_count 7 (n + 1) Q hQ]
  have e1 : ∑ k ∈ range (n + 1 + 1), (n + 1).choose k * cnt 7 Q k =
      ∑ k ∈ range (n + 10), (n + 1).choose k * cnt 7 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : n + 1 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.zero_mul]
  have e2 : ∑ k ∈ range 8, (n + 1).choose k * cnt 7 Q k =
      ∑ k ∈ range (n + 10), (n + 1).choose k * cnt 7 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : 7 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [cnt_zero 7 Q k hk', Nat.mul_zero]
  rw [e1, ← e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7]
  ring

theorem ch (k N : ℕ) : (k.factorial : ℤ) * (N.choose k : ℤ) =
    ∏ i ∈ Finset.range k, ((N : ℤ) - i) := by
  by_cases h : k ≤ N
  · rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi =>
      Nat.cast_sub (le_trans (Finset.mem_range.1 hi).le h)
  · have h' : N < k := not_le.mp h
    rw [Nat.choose_eq_zero_of_lt h', Nat.cast_zero, mul_zero,
      Finset.prod_eq_zero (Finset.mem_range.2 h') (by simp)]

theorem hF (n : ℕ) : 5040 * (Mine.S_oeis_a200789.a n : ℤ) =
    5040 * (((n : ℤ) + 1)) + 317520 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 1184400 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 1113840 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 373380 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 48216 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) + 2017 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6)) := by
  have ha : (Mine.S_oeis_a200789.a n : ℤ) =
      ((n + 1).choose 1 : ℤ) * 1 + ((n + 1).choose 2 : ℤ) * 126 + ((n + 1).choose 3 : ℤ) * 1410 + ((n + 1).choose 4 : ℤ) * 5304 + ((n + 1).choose 5 : ℤ) * 8890 + ((n + 1).choose 6 : ℤ) * 6888 + ((n + 1).choose 7 : ℤ) * 2017 := by
    rw [a_sum]
    push_cast
    ring
  have h1 : 1 * ((n + 1).choose 1 : ℤ) = ((n : ℤ) + 1) := by
    simpa [Finset.prod_range_succ, Nat.factorial] using ch 1 (n + 1)
  have h2 : 2 * ((n + 1).choose 2 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) := by
    simpa [Finset.prod_range_succ, Nat.factorial] using ch 2 (n + 1)
  have h3 : 6 * ((n + 1).choose 3 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) := by
    simpa [Finset.prod_range_succ, Nat.factorial] using ch 3 (n + 1)
  have h4 : 24 * ((n + 1).choose 4 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) := by
    simpa [Finset.prod_range_succ, Nat.factorial] using ch 4 (n + 1)
  have h5 : 120 * ((n + 1).choose 5 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) := by
    simpa [Finset.prod_range_succ, Nat.factorial] using ch 5 (n + 1)
  have h6 : 720 * ((n + 1).choose 6 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) := by
    simpa [Finset.prod_range_succ, Nat.factorial] using ch 6 (n + 1)
  have h7 : 5040 * ((n + 1).choose 7 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) := by
    simpa [Finset.prod_range_succ, Nat.factorial] using ch 7 (n + 1)
  linear_combination 5040 * ha + 5040 * h1 + 317520 * h2 + 1184400 * h3 + 1113840 * h4 + 373380 * h5 + 48216 * h6 + 2017 * h7

theorem a_val (n : ℕ) (v : ℤ)
    (h : 5040 * (((n : ℤ) + 1)) + 317520 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 1184400 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 1113840 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 373380 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 48216 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) + 2017 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6)) = 5040 * v) :
    (Mine.S_oeis_a200789.a n : ℤ) = v := by
  have := hF n
  linarith

/-- the coefficients of the entry's generating function (offset 1) -/
def b (n : ℕ) : ℤ := if n = 0 then (0 : ℤ) else (Mine.S_oeis_a200789.a n : ℤ)

end A200789

theorem Mine.sol : Mine.S_oeis_a200789.MainProp := by
  unfold Mine.S_oeis_a200789.MainProp
  have hrec : ∀ n : ℕ, 8 < n →
      (Mine.S_oeis_a200789.a n : ℤ) = 8 * Mine.S_oeis_a200789.a (n - 1) - 28 * Mine.S_oeis_a200789.a (n - 2) + 56 * Mine.S_oeis_a200789.a (n - 3) - 70 * Mine.S_oeis_a200789.a (n - 4) + 56 * Mine.S_oeis_a200789.a (n - 5) - 28 * Mine.S_oeis_a200789.a (n - 6) + 8 * Mine.S_oeis_a200789.a (n - 7) - Mine.S_oeis_a200789.a (n - 8) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 9 := ⟨n - 9, by omega⟩
    have e1 : j + 9 - 1 = j + 8 := by omega
    have e2 : j + 9 - 2 = j + 7 := by omega
    have e3 : j + 9 - 3 = j + 6 := by omega
    have e4 : j + 9 - 4 = j + 5 := by omega
    have e5 : j + 9 - 5 = j + 4 := by omega
    have e6 : j + 9 - 6 = j + 3 := by omega
    have e7 : j + 9 - 7 = j + 2 := by omega
    have e8 : j + 9 - 8 = j + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    have g0 := A200789.hF (j + 9)
    have g1 := A200789.hF (j + 8)
    have g2 := A200789.hF (j + 7)
    have g3 := A200789.hF (j + 6)
    have g4 := A200789.hF (j + 5)
    have g5 := A200789.hF (j + 4)
    have g6 := A200789.hF (j + 3)
    have g7 := A200789.hF (j + 2)
    have g8 := A200789.hF (j + 1)
    push_cast at g0 g1 g2 g3 g4 g5 g6 g7 g8
    have keyF : 5040 * (Mine.S_oeis_a200789.a (j + 9) : ℤ) =
        5040 * (8 * (Mine.S_oeis_a200789.a (j + 8) : ℤ) - 28 * (Mine.S_oeis_a200789.a (j + 7) : ℤ) + 56 * (Mine.S_oeis_a200789.a (j + 6) : ℤ) - 70 * (Mine.S_oeis_a200789.a (j + 5) : ℤ) + 56 * (Mine.S_oeis_a200789.a (j + 4) : ℤ) - 28 * (Mine.S_oeis_a200789.a (j + 3) : ℤ) + 8 * (Mine.S_oeis_a200789.a (j + 2) : ℤ) - (Mine.S_oeis_a200789.a (j + 1) : ℤ)) := by
      linear_combination g0 - 8 * g1 + 28 * g2 - 56 * g3 + 70 * g4 - 56 * g5 + 28 * g6 - 8 * g7 + g8
    linarith
  have hcf : ∀ n : ℕ, 5040 * (Mine.S_oeis_a200789.a n : ℤ) =
      2017 * (n : ℤ) ^ 7 + 19978 * (n : ℤ) ^ 6 + 80626 * (n : ℤ) ^ 5 + 169960 * (n : ℤ) ^ 4 + 199213 * (n : ℤ) ^ 3 + 127582 * (n : ℤ) ^ 2 + 40704 * (n : ℤ) + 5040 := by
    intro n
    linear_combination A200789.hF n
  refine ⟨hcf, hrec, ?_⟩
  have v1 : (Mine.S_oeis_a200789.a 1 : ℤ) = 128 := A200789.a_val 1 128 (by norm_num)
  have v2 : (Mine.S_oeis_a200789.a 2 : ℤ) = 1791 := A200789.a_val 2 1791 (by norm_num)
  have v3 : (Mine.S_oeis_a200789.a 3 : ℤ) = 11704 := A200789.a_val 3 11704 (by norm_num)
  have v4 : (Mine.S_oeis_a200789.a 4 : ℤ) = 50775 := A200789.a_val 4 50775 (by norm_num)
  have v5 : (Mine.S_oeis_a200789.a 5 : ℤ) = 169884 := A200789.a_val 5 169884 (by norm_num)
  have v6 : (Mine.S_oeis_a200789.a 6 : ℤ) = 474566 := A200789.a_val 6 474566 (by norm_num)
  have v7 : (Mine.S_oeis_a200789.a 7 : ℤ) = 1160616 := A200789.a_val 7 1160616 (by norm_num)
  have v8 : (Mine.S_oeis_a200789.a 8 : ℤ) = 2562633 := A200789.a_val 8 2562633 (by norm_num)
  have hb : ∀ m : ℕ, 0 < m → A200789.b m = (Mine.S_oeis_a200789.a m : ℤ) :=
    fun m hm => if_neg (by omega)
  have key : ∀ n : ℕ, A200789.b n
      - 8 * (if 1 ≤ n then A200789.b (n - 1) else 0)
      + 28 * (if 2 ≤ n then A200789.b (n - 2) else 0)
      - 56 * (if 3 ≤ n then A200789.b (n - 3) else 0)
      + 70 * (if 4 ≤ n then A200789.b (n - 4) else 0)
      - 56 * (if 5 ≤ n then A200789.b (n - 5) else 0)
      + 28 * (if 6 ≤ n then A200789.b (n - 6) else 0)
      - 8 * (if 7 ≤ n then A200789.b (n - 7) else 0)
      + (if 8 ≤ n then A200789.b (n - 8) else 0)
      = 128 * (if n = 1 then 1 else 0) + 767 * (if n = 2 then 1 else 0) + 960 * (if n = 3 then 1 else 0) + 123 * (if n = 4 then 1 else 0) + 60 * (if n = 5 then 1 else 0) - 28 * (if n = 6 then 1 else 0) + 8 * (if n = 7 then 1 else 0) - (if n = 8 then 1 else 0) := by
    intro n
    by_cases hn : n < 9
    · interval_cases n <;> simp [A200789.b, v1, v2, v3, v4, v5, v6, v7, v8]
    · have h := hrec n (by omega)
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        hb n (by omega), hb (n - 1) (by omega), hb (n - 2) (by omega), hb (n - 3) (by omega), hb (n - 4) (by omega), hb (n - 5) (by omega), hb (n - 6) (by omega), hb (n - 7) (by omega), hb (n - 8) (by omega), h]
      ring
  have k8 : (PowerSeries.C (8 : ℤ)) = 8 := map_ofNat _ 8
  have k28 : (PowerSeries.C (28 : ℤ)) = 28 := map_ofNat _ 28
  have k56 : (PowerSeries.C (56 : ℤ)) = 56 := map_ofNat _ 56
  have k60 : (PowerSeries.C (60 : ℤ)) = 60 := map_ofNat _ 60
  have k70 : (PowerSeries.C (70 : ℤ)) = 70 := map_ofNat _ 70
  have k123 : (PowerSeries.C (123 : ℤ)) = 123 := map_ofNat _ 123
  have k128 : (PowerSeries.C (128 : ℤ)) = 128 := map_ofNat _ 128
  have k767 : (PowerSeries.C (767 : ℤ)) = 767 := map_ofNat _ 767
  have k960 : (PowerSeries.C (960 : ℤ)) = 960 := map_ofNat _ 960
  show (1 - PowerSeries.X) ^ 8 * PowerSeries.mk A200789.b =
      PowerSeries.X * (128 + 767 * PowerSeries.X + 960 * PowerSeries.X ^ 2 + 123 * PowerSeries.X ^ 3 + 60 * PowerSeries.X ^ 4 - 28 * PowerSeries.X ^ 5 + 8 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7)
  have el : (1 - PowerSeries.X) ^ 8 * PowerSeries.mk A200789.b
      = PowerSeries.mk A200789.b
        - PowerSeries.C (8 : ℤ) * (PowerSeries.mk A200789.b * PowerSeries.X ^ 1)
        + PowerSeries.C (28 : ℤ) * (PowerSeries.mk A200789.b * PowerSeries.X ^ 2)
        - PowerSeries.C (56 : ℤ) * (PowerSeries.mk A200789.b * PowerSeries.X ^ 3)
        + PowerSeries.C (70 : ℤ) * (PowerSeries.mk A200789.b * PowerSeries.X ^ 4)
        - PowerSeries.C (56 : ℤ) * (PowerSeries.mk A200789.b * PowerSeries.X ^ 5)
        + PowerSeries.C (28 : ℤ) * (PowerSeries.mk A200789.b * PowerSeries.X ^ 6)
        - PowerSeries.C (8 : ℤ) * (PowerSeries.mk A200789.b * PowerSeries.X ^ 7)
        + PowerSeries.mk A200789.b * PowerSeries.X ^ 8 := by
    rw [k8, k28, k56, k70]
    ring
  have er : (PowerSeries.X : PowerSeries ℤ) * (128 + 767 * PowerSeries.X + 960 * PowerSeries.X ^ 2 + 123 * PowerSeries.X ^ 3 + 60 * PowerSeries.X ^ 4 - 28 * PowerSeries.X ^ 5 + 8 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7)
      = PowerSeries.C (128 : ℤ) * PowerSeries.X ^ 1 + PowerSeries.C (767 : ℤ) * PowerSeries.X ^ 2 + PowerSeries.C (960 : ℤ) * PowerSeries.X ^ 3 + PowerSeries.C (123 : ℤ) * PowerSeries.X ^ 4 + PowerSeries.C (60 : ℤ) * PowerSeries.X ^ 5 - PowerSeries.C (28 : ℤ) * PowerSeries.X ^ 6 + PowerSeries.C (8 : ℤ) * PowerSeries.X ^ 7 - PowerSeries.X ^ 8 := by
    rw [k8, k28, k60, k123, k128, k767, k960]
    ring
  rw [el, er]
  ext n
  have hC : ∀ (k : ℕ) (c : ℤ) (m : ℕ),
      (if k ≤ m then (if m - k = 0 then c else 0) else 0) = c * (if m = k then 1 else 0) := by
    intro k c m
    split_ifs <;> omega
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_C, hC]
  exact key n


theorem Mine.bridge (n : ℕ) (hn : n ≠ 0) : OMA.S_oeis_a200789.a n = Mine.S_oeis_a200789.a n := by
  unfold OMA.S_oeis_a200789.a Mine.S_oeis_a200789.a
  rw [if_neg hn]
  refine Fintype.card_of_subtype _ (fun x => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, OMA.S_oeis_a200789.isValid]
  constructor
  · intro h i
    exact h _ _ _ rfl rfl
  · intro h i j k hij hjk
    have h1 : i.val + 1 < 7 := by omega
    have h2 : i.val + 2 < 7 := by omega
    have ej : j = ⟨i.val + 1, h1⟩ := Fin.ext (by simp only []; omega)
    have ek : k = ⟨i.val + 2, h2⟩ := Fin.ext (by simp only []; omega)
    subst ej
    subst ek
    exact h ⟨i.val, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a200789.main := by
  have hm : Mine.S_oeis_a200789.MainProp := Mine.sol
  unfold Mine.S_oeis_a200789.MainProp at hm
  obtain ⟨hcf, hrec, hgf⟩ := hm
  have e : ∀ k : ℕ, k ≠ 0 → (OMA.S_oeis_a200789.a k : ℤ) = (Mine.S_oeis_a200789.a k : ℤ) := fun k hk => by rw [Mine.bridge k hk]
  have hmk : PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (Mine.S_oeis_a200789.a n : ℤ)) =
      PowerSeries.mk fun n => (OMA.S_oeis_a200789.a n : ℚ) := by
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn
      simp [OMA.S_oeis_a200789.a]
    · rw [if_neg hn, Mine.bridge n hn]
      simp
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hgf
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, PowerSeries.map_X, hmk] at h
  refine ⟨by linear_combination h, ?_, ?_⟩
  · intro n hn
    rw [e n (by omega), e (n - 1) (by omega), e (n - 2) (by omega), e (n - 3) (by omega), e (n - 4) (by omega), e (n - 5) (by omega), e (n - 6) (by omega), e (n - 7) (by omega), e (n - 8) (by omega)]
    exact hrec n hn
  · intro n hn
    have h1 := hcf n
    rw [← e n (by omega)] at h1
    have h2 : (5040 : ℚ) * (OMA.S_oeis_a200789.a n : ℚ) = ((5040 * (OMA.S_oeis_a200789.a n : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [eq_div_iff (by norm_num), mul_comm, h2, h1]
    push_cast
    ring
