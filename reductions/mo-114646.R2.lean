import OMAStatements.S_mo_114646

-- Reduction mo-114646.R2 of Intersecting family of triangulations
-- Credit: @julianibarz

namespace OMA.R_mo_114646_R2
open OMA.S_mo_114646
open Finset
open scoped BigOperators

/-- The classical Catalan enumeration of convex polygon triangulations, in upper-bound
form (Stanley, Catalan Numbers, Cambridge University Press, 2015). -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ S : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ S, IsTriangulation n T) → S.card ≤ catalan (n - 2)


/-- The remaining case is a maximal intersecting family that has no cover within the
Catalan budget by classes prescribed by one or two diagonals. In particular a
family with a common diagonal belongs to a single such class within the budget. -/
def H2 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ S : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ S, IsTriangulation n T) →
    (∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) →
    (∀ T, IsTriangulation n T → (∀ U ∈ S, (T ∩ U).Nonempty) → T ∈ S) →
    (¬ ∃ (A : Finset (ℕ × ℕ)) (B : Finset (Finset (ℕ × ℕ))),
      (∀ D ∈ B, D.card = 2) ∧
      (∀ T ∈ S, (T ∩ A).Nonempty ∨ ∃ D ∈ B, D ⊆ T) ∧
      (∑ d ∈ A, catalan (d.2 - d.1 - 1) * catalan (n - (d.2 - d.1) - 1)) +
        B.card * catalan (n - 4) ≤ catalan (n - 3)) →
    S.card ≤ catalan (n - 3)

section

/-- The order-preserving relabeling of a subpolygon reflects crossings. -/
private lemma cross_of_compress {V : Set ℕ} {f : ℕ → ℕ} (hf : StrictMonoOn f V)
    {d e : ℕ × ℕ} (hd₁ : d.1 ∈ V) (hd₂ : d.2 ∈ V)
    (he₁ : e.1 ∈ V) (he₂ : e.2 ∈ V) :
    Cross (f d.1, f d.2) (f e.1, f e.2) → Cross d e := by
  intro h
  have reflect {x y : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hxy : f x < f y) : x < y := by
    by_contra! h'
    exact (not_le_of_gt hxy) (hf.monotoneOn hy hx h')
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact Or.inl ⟨reflect hd₁ he₁ h₁, reflect he₁ hd₂ h₂, reflect hd₂ he₂ h₃⟩
  · exact Or.inr ⟨reflect he₁ hd₁ h₁, reflect hd₁ he₂ h₂, reflect he₂ hd₂ h₃⟩

/-- Label each compatible diagonal by its side of the cut and its local coordinates. -/
private lemma cut_labels {n a b : ℕ} (hc : IsDiagonal n (a, b)) :
    let Q : Set (ℕ × ℕ) := {d | IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d}
    ∃ f : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ),
      Set.InjOn f Q ∧
      (∀ d ∈ Q, ∀ x,
        (f d = Sum.inl x → IsDiagonal (b - a + 1) x) ∧
        (f d = Sum.inr x → IsDiagonal (n - (b - a - 1)) x)) ∧
      (∀ d ∈ Q, ∀ e ∈ Q, ¬ Cross d e → ∀ x y,
        (f d = Sum.inl x → f e = Sum.inl y → ¬ Cross x y) ∧
        (f d = Sum.inr x → f e = Sum.inr y → ¬ Cross x y)) := by
  dsimp only
  obtain ⟨hab, hbn, hab', hwrap⟩ := hc
  change a < b at hab
  change b < n at hbn
  change a + 1 ≠ b at hab'
  change ¬ (a = 0 ∧ b = n - 1) at hwrap
  let I : Set ℕ := {x | a ≤ x}
  let O : Set ℕ := {x | x ≤ a ∨ b ≤ x}
  let g (x : ℕ) := x - a
  let j (x : ℕ) := if x ≤ a then x else x - (b - a - 1)
  let f (d : ℕ × ℕ) : (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
    if a ≤ d.1 ∧ d.2 ≤ b then .inl (g d.1, g d.2) else .inr (j d.1, j d.2)
  have hgi : StrictMonoOn g I := by
    intro x hx y _ hxy
    change a ≤ x at hx
    dsimp [g]
    omega
  have hjo : StrictMonoOn j O := by
    intro x hx y hy hxy
    change x ≤ a ∨ b ≤ x at hx
    change y ≤ a ∨ b ≤ y at hy
    dsimp [j]
    split_ifs <;> omega
  have outside {d : ℕ × ℕ} (hdiag : IsDiagonal n d) (hncr : ¬ Cross (a, b) d)
      (h : ¬ (a ≤ d.1 ∧ d.2 ≤ b)) : d.1 ∈ O ∧ d.2 ∈ O := by
    have hxy := hdiag.1
    change ¬ ((a < d.1 ∧ d.1 < b ∧ b < d.2) ∨
      (d.1 < a ∧ a < d.2 ∧ d.2 < b)) at hncr
    change (d.1 ≤ a ∨ b ≤ d.1) ∧ (d.2 ≤ a ∨ b ≤ d.2)
    omega
  have left_vertices {d : ℕ × ℕ} (hd : IsDiagonal n d)
      (h : a ≤ d.1 ∧ d.2 ≤ b) : d.1 ∈ I ∧ d.2 ∈ I :=
    ⟨h.1, h.1.trans hd.1.le⟩
  have left_diagonal {d : ℕ × ℕ} (hd : IsDiagonal n d) (hne : d ≠ (a, b))
      (h : a ≤ d.1 ∧ d.2 ≤ b) : IsDiagonal (b - a + 1) (g d.1, g d.2) := by
    rcases d with ⟨x, y⟩
    simp only [IsDiagonal] at hd ⊢
    dsimp [g] at h ⊢
    simp only [ne_eq, Prod.mk.injEq] at hne
    omega
  have right_diagonal {d : ℕ × ℕ} (hd : IsDiagonal n d) (hne : d ≠ (a, b))
      (h : d.1 ∈ O ∧ d.2 ∈ O) : IsDiagonal (n - (b - a - 1)) (j d.1, j d.2) := by
    rcases d with ⟨x, y⟩
    simp only [IsDiagonal] at hd ⊢
    change (x ≤ a ∨ b ≤ x) ∧ (y ≤ a ∨ b ≤ y) at h
    simp only [ne_eq, Prod.mk.injEq] at hne
    dsimp [j]
    split_ifs <;> omega
  refine ⟨f, ?_, ?_, ?_⟩
  · intro d hd e he heq
    obtain ⟨hdd, _, hdc⟩ := hd
    obtain ⟨hed, _, hec⟩ := he
    by_cases hdl : a ≤ d.1 ∧ d.2 ≤ b <;> by_cases hel : a ≤ e.1 ∧ e.2 ≤ b
    · simp only [f, if_pos hdl, if_pos hel, Sum.inl.injEq, Prod.mk.injEq] at heq
      obtain ⟨hd₁, hd₂⟩ := left_vertices hdd hdl
      obtain ⟨he₁, he₂⟩ := left_vertices hed hel
      exact Prod.ext (hgi.injOn hd₁ he₁ heq.1) (hgi.injOn hd₂ he₂ heq.2)
    · simp [f, hdl, hel] at heq
    · simp [f, hdl, hel] at heq
    · simp only [f, if_neg hdl, if_neg hel, Sum.inr.injEq, Prod.mk.injEq] at heq
      obtain ⟨hd₁, hd₂⟩ := outside hdd hdc hdl
      obtain ⟨he₁, he₂⟩ := outside hed hec hel
      exact Prod.ext (hjo.injOn hd₁ he₁ heq.1) (hjo.injOn hd₂ he₂ heq.2)
  · rintro d ⟨hdd, hdne, hdc⟩ x
    by_cases hdl : a ≤ d.1 ∧ d.2 ≤ b
    · simp only [f, if_pos hdl, Sum.inl.injEq, Sum.inl_ne_inr, false_implies, and_true]
      rintro rfl
      exact left_diagonal hdd hdne hdl
    · simp only [f, if_neg hdl, Sum.inr.injEq, Sum.inr_ne_inl, false_implies, true_and]
      rintro rfl
      exact right_diagonal hdd hdne (outside hdd hdc hdl)
  · rintro d ⟨hdd, _, hdc⟩ e ⟨hed, _, hec⟩ hnc x y
    by_cases hdl : a ≤ d.1 ∧ d.2 ≤ b <;> by_cases hel : a ≤ e.1 ∧ e.2 ≤ b
    · simp only [f, if_pos hdl, if_pos hel, Sum.inl.injEq, Sum.inl_ne_inr, false_implies,
        and_true]
      rintro rfl rfl h
      obtain ⟨hd₁, hd₂⟩ := left_vertices hdd hdl
      obtain ⟨he₁, he₂⟩ := left_vertices hed hel
      exact hnc (cross_of_compress hgi hd₁ hd₂ he₁ he₂ h)
    · simp [f, hdl, hel]
    · simp [f, hdl, hel]
    · simp only [f, if_neg hdl, if_neg hel, Sum.inr.injEq, Sum.inr_ne_inl, false_implies,
        true_and]
      rintro rfl rfl h
      obtain ⟨hd₁, hd₂⟩ := outside hdd hdc hdl
      obtain ⟨he₁, he₂⟩ := outside hed hec hel
      exact hnc (cross_of_compress hjo hd₁ hd₂ he₁ he₂ h)

private lemma cut_sets {n a b : ℕ} (hc : IsDiagonal n (a, b)) :
    let Q : Set (ℕ × ℕ) := {d | IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d}
    let P (T : Finset (ℕ × ℕ)) := (↑(T.erase (a, b)) : Set (ℕ × ℕ)) ⊆ Q
    ∃ f : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ),
      (∀ T, P T → (∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e) →
        let U := (T.erase (a, b)).image f
        U.card = (T.erase (a, b)).card ∧
        (∀ d ∈ U.toLeft, IsDiagonal (b - a + 1) d) ∧
        (∀ d ∈ U.toLeft, ∀ e ∈ U.toLeft, ¬ Cross d e) ∧
        (∀ d ∈ U.toRight, IsDiagonal (n - (b - a - 1)) d) ∧
        (∀ d ∈ U.toRight, ∀ e ∈ U.toRight, ¬ Cross d e)) ∧
      (∀ T U, P T → P U →
        (T.erase (a, b)).image f = (U.erase (a, b)).image f →
        T.erase (a, b) = U.erase (a, b)) := by
  obtain ⟨f, hinj, hdiag, hcr⟩ := cut_labels hc
  refine ⟨f, ?_, ?_⟩
  · intro T hT hnc
    dsimp only
    have left {d} (hd : d ∈ ((T.erase (a, b)).image f).toLeft) :=
      mem_image.mp (mem_toLeft.mp hd)
    have right {d} (hd : d ∈ ((T.erase (a, b)).image f).toRight) :=
      mem_image.mp (mem_toRight.mp hd)
    refine ⟨card_image_of_injOn (fun _ hd _ he => hinj (hT hd) (hT he)), ?_, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨x, hx, heq⟩ := left hd
      exact (hdiag x (hT hx) d).1 heq
    · intro d hd e he
      obtain ⟨x, hx, hx'⟩ := left hd
      obtain ⟨y, hy, hy'⟩ := left he
      exact (hcr x (hT hx) y (hT hy) (hnc x (mem_of_mem_erase hx) y
        (mem_of_mem_erase hy)) d e).1 hx' hy'
    · intro d hd
      obtain ⟨x, hx, heq⟩ := right hd
      exact (hdiag x (hT hx) d).2 heq
    · intro d hd e he
      obtain ⟨x, hx, hx'⟩ := right hd
      obtain ⟨y, hy, hy'⟩ := right he
      exact (hcr x (hT hx) y (hT hy) (hnc x (mem_of_mem_erase hx) y
        (mem_of_mem_erase hy)) d e).2 hx' hy'
  · intro T U hT hU heq
    have sub {T U : Finset (ℕ × ℕ)}
        (hT : ∀ d ∈ T, IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d)
        (hU : ∀ d ∈ U, IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d)
        (h : T.image f ⊆ U.image f) : T ⊆ U := by
      intro d hd
      obtain ⟨e, he, heq⟩ := mem_image.mp (h (mem_image_of_mem f hd))
      have hde := hinj (hU e he) (hT d hd) heq
      rwa [hde] at he
    exact Subset.antisymm
      (sub (fun _ hd => hT hd) (fun _ hd => hU hd) heq.le)
      (sub (fun _ hd => hU hd) (fun _ hd => hT hd) heq.ge)

private lemma cut_sizes {n a b : ℕ} (hc : IsDiagonal n (a, b)) :
    3 ≤ b - a + 1 ∧ b - a + 1 < n ∧ 3 ≤ n - (b - a - 1) ∧
    n - (b - a - 1) < n ∧ (b - a + 1) + (n - (b - a - 1)) = n + 2 := by
  simp only [IsDiagonal] at hc
  omega

/-- A noncrossing set of diagonals has at most the cardinality of a triangulation. -/
private lemma partial_bound (n : ℕ) (T : Finset (ℕ × ℕ))
    (hD : ∀ d ∈ T, IsDiagonal n d) (hC : ∀ d ∈ T, ∀ e ∈ T, ¬ Cross d e) :
    T.card ≤ n - 3 := by
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases h : T.Nonempty
    · obtain ⟨⟨a, b⟩, hcT⟩ := h
      have hc := hD _ hcT
      obtain ⟨_, hl, _, hr, hsum⟩ := cut_sizes hc
      obtain ⟨f, hsplit, _⟩ := cut_sets hc
      let U := (T.erase (a, b)).image f
      have hP : (↑(T.erase (a, b)) : Set (ℕ × ℕ)) ⊆
          {d | IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d} := by
        intro d hd
        exact ⟨hD d (mem_of_mem_erase hd), ne_of_mem_erase hd,
          hC _ hcT d (mem_of_mem_erase hd)⟩
      obtain ⟨hcard, hld, hlc, hrd, hrc⟩ := hsplit T hP hC
      have hleft := ih _ hl U.toLeft hld hlc
      have hright := ih _ hr U.toRight hrd hrc
      have htotal : U.toLeft.card + U.toRight.card + 1 = T.card := by
        rw [card_toLeft_add_card_toRight, hcard, card_erase_add_one hcT]
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]

/-- The two induced triangulations together determine the original triangulation. -/
private lemma cut_family {n a b : ℕ} {S : Finset (Finset (ℕ × ℕ))}
    (hc : IsDiagonal n (a, b)) (hS : ∀ T ∈ S, IsTriangulation n T ∧ (a, b) ∈ T) :
    ∃ f : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ),
      let L := fun T : Finset (ℕ × ℕ) => ((T.erase (a, b)).image f).toLeft
      let R := fun T : Finset (ℕ × ℕ) => ((T.erase (a, b)).image f).toRight
      S.card ≤ (S.image L).card * (S.image R).card ∧
      (∀ T ∈ S.image L, IsTriangulation (b - a + 1) T) ∧
      (∀ T ∈ S.image R, IsTriangulation (n - (b - a - 1)) T) := by
  obtain ⟨f, hsplit, hrecover⟩ := cut_sets hc
  refine ⟨f, ?_⟩
  dsimp only
  have hP {T} (hT : T ∈ S) : (↑(T.erase (a, b)) : Set (ℕ × ℕ)) ⊆
      {d | IsDiagonal n d ∧ d ≠ (a, b) ∧ ¬ Cross (a, b) d} := by
    intro d hd
    obtain ⟨⟨_, hdiag, hnc⟩, hcut⟩ := hS T hT
    exact ⟨hdiag d (mem_of_mem_erase hd), ne_of_mem_erase hd,
      hnc _ hcut d (mem_of_mem_erase hd)⟩
  let L := fun T : Finset (ℕ × ℕ) => ((T.erase (a, b)).image f).toLeft
  let R := fun T : Finset (ℕ × ℕ) => ((T.erase (a, b)).image f).toRight
  have local_tri {T} (hT : T ∈ S) :
      IsTriangulation (b - a + 1) (L T) ∧
      IsTriangulation (n - (b - a - 1)) (R T) := by
    obtain ⟨⟨hcard, _, hnc⟩, hcut⟩ := hS T hT
    obtain ⟨hs, hld, hlc, hrd, hrc⟩ := hsplit T (hP hT) hnc
    have hL := partial_bound _ _ hld hlc
    have hR := partial_bound _ _ hrd hrc
    have htotal : (L T).card + (R T).card + 1 = T.card := by
      dsimp only [L, R]
      rw [card_toLeft_add_card_toRight, hs, card_erase_add_one hcut]
    change (L T).card ≤ b - a + 1 - 3 at hL
    change (R T).card ≤ n - (b - a - 1) - 3 at hR
    obtain ⟨_, _, _, _, hsum⟩ := cut_sizes hc
    exact ⟨⟨by omega, hld, hlc⟩, ⟨by omega, hrd, hrc⟩⟩
  change S.card ≤ (S.image L).card * (S.image R).card ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← card_product]
    apply card_le_card_of_injOn (fun T => (L T, R T))
    · intro T hT
      exact mem_product.mpr ⟨mem_image_of_mem _ hT, mem_image_of_mem _ hT⟩
    · intro T hT U hU hEq
      have hLeft : L T = L U := congrArg Prod.fst hEq
      have hRight : R T = R U := congrArg Prod.snd hEq
      have hm : (T.erase (a, b)).image f = (U.erase (a, b)).image f := by
        calc
          _ = (L T).disjSum (R T) := toLeft_disjSum_toRight.symm
          _ = (L U).disjSum (R U) := by rw [hLeft, hRight]
          _ = _ := toLeft_disjSum_toRight
      have hErase := hrecover T U (hP hT) (hP hU) hm
      calc
        T = insert (a, b) (T.erase (a, b)) := (insert_erase (hS T hT).2).symm
        _ = insert (a, b) (U.erase (a, b)) := by rw [hErase]
        _ = U := insert_erase (hS U hU).2
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hT
    exact (local_tri hU).1
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hT
    exact (local_tri hU).2

private lemma catalan_step (m : ℕ) : (m + 2) * catalan (m + 1) = (4 * m + 2) * catalan m := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ m)
  rw [succ_mul_catalan_eq_centralBinom (m + 1), Nat.succ_mul_centralBinom_succ,
    ← succ_mul_catalan_eq_centralBinom m]
  simp only [Nat.succ_eq_add_one]
  ring

private lemma catalan_ratio_mono {a b k : ℕ} (hab : a ≤ b)
    (h : k * catalan a ≤ catalan b) : k * catalan (a + 1) ≤ catalan (b + 1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (a + 2) * (b + 2) by positivity)
  calc
    (a + 2) * (b + 2) * (k * catalan (a + 1)) =
        (b + 2) * k * ((a + 2) * catalan (a + 1)) := by ring
    _ = ((b + 2) * (4 * a + 2)) * (k * catalan a) := by rw [catalan_step]; ring
    _ ≤ ((a + 2) * (4 * b + 2)) * catalan b := by
      refine Nat.mul_le_mul ?_ h
      nlinarith only [hab]
    _ = (a + 2) * ((b + 2) * catalan (b + 1)) := by rw [catalan_step]; ring
    _ = (a + 2) * (b + 2) * catalan (b + 1) := by ring

private lemma catalan_mul_positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    catalan a * catalan b ≤ catalan (a + b - 1) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  clear hb
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1).succ - 1 = (a + b.succ - 1) + 1 by omega]
    exact catalan_ratio_mono (by omega) ih

private lemma count_one (h1 : H1) {n : ℕ} {d : ℕ × ℕ}
    {S : Finset (Finset (ℕ × ℕ))} (hS : ∀ T ∈ S, IsTriangulation n T ∧ d ∈ T) :
    S.card ≤ catalan (d.2 - d.1 - 1) * catalan (n - (d.2 - d.1) - 1) := by
  by_cases h : S.Nonempty
  · obtain ⟨a, b⟩ := d
    obtain ⟨T, hT⟩ := h
    have hc := (hS T hT).1.2.1 _ (hS T hT).2
    obtain ⟨f, hcard, hL, hR⟩ := cut_family hc hS
    obtain ⟨hl, _, hr, _, _⟩ := cut_sizes hc
    have h := hcard.trans (Nat.mul_le_mul (h1 _ hl _ hL) (h1 _ hr _ hR))
    have hl' : b - a + 1 - 2 = b - a - 1 := by omega
    have hr' : n - (b - a - 1) - 2 = n - (b - a) - 1 := by omega
    simpa only [hl', hr'] using h
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma cut_weight_le {n : ℕ} {d : ℕ × ℕ} (hd : IsDiagonal n d) :
    catalan (d.2 - d.1 - 1) * catalan (n - (d.2 - d.1) - 1) ≤ catalan (n - 3) := by
  obtain ⟨a, b⟩ := d
  obtain ⟨hl, _, hr, _, hsum⟩ := cut_sizes hd
  have h := catalan_mul_positive (a := b - a - 1) (b := n - (b - a) - 1)
    (by omega) (by omega)
  rwa [show b - a - 1 + (n - (b - a) - 1) - 1 = n - 3 by omega] at h

private lemma count_on_one_side (h1 : H1) {n m k : ℕ}
    {X Y : Finset (Finset (ℕ × ℕ))} {d : ℕ × ℕ}
    (hm : 3 ≤ m) (hk : 3 ≤ k) (hsize : m + k = n + 2)
    (hX : ∀ T ∈ X, IsTriangulation m T ∧ d ∈ T)
    (hY : ∀ T ∈ Y, IsTriangulation k T) :
    X.card * Y.card ≤ catalan (n - 4) := by
  by_cases h : X.Nonempty
  · obtain ⟨T, hT⟩ := h
    have hd := (hX T hT).1.2.1 _ (hX T hT).2
    have hm4 : 4 ≤ m := by
      have := card_pos.mpr ⟨d, (hX T hT).2⟩
      have := (hX T hT).1.1
      omega
    calc
      X.card * Y.card ≤ catalan (m - 3) * catalan (k - 2) :=
        Nat.mul_le_mul ((count_one h1 hX).trans (cut_weight_le hd)) (h1 k hk Y hY)
      _ ≤ catalan (m - 3 + (k - 2) - 1) := catalan_mul_positive (by omega) (by omega)
      _ = catalan (n - 4) := by congr 1; omega
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma count_two (h1 : H1) {n : ℕ} {D : Finset (ℕ × ℕ)}
    {S : Finset (Finset (ℕ × ℕ))} (hD : D.card = 2)
    (hS : ∀ T ∈ S, IsTriangulation n T ∧ D ⊆ T) :
    S.card ≤ catalan (n - 4) := by
  by_cases h : S.Nonempty
  · obtain ⟨⟨a, b⟩, e, hne, rfl⟩ := card_eq_two.mp hD
    have hcT {T} (hT : T ∈ S) : (a, b) ∈ T := (hS T hT).2 (by simp)
    obtain ⟨T, hT⟩ := h
    have hc := (hS T hT).1.2.1 _ (hcT hT)
    obtain ⟨f, hcard, hL, hR⟩ := cut_family hc (fun T hT => ⟨(hS T hT).1, hcT hT⟩)
    obtain ⟨hl, _, hr, _, hsize⟩ := cut_sizes hc
    have hem {T} (hT : T ∈ S) : f e ∈ (T.erase (a, b)).image f :=
      mem_image_of_mem _ (mem_erase.mpr ⟨Ne.symm hne, (hS T hT).2 (by simp)⟩)
    apply hcard.trans
    cases he : f e with
    | inl d =>
      apply count_on_one_side (d := d) h1 hl hr hsize _ hR
      intro U hU
      refine ⟨hL U hU, ?_⟩
      obtain ⟨V, hV, rfl⟩ := mem_image.mp hU
      exact mem_toLeft.mpr (he ▸ hem hV)
    | inr d =>
      rw [Nat.mul_comm]
      apply count_on_one_side (d := d) h1 hr hl (by omega) _ hL
      intro U hU
      refine ⟨hR U hU, ?_⟩
      obtain ⟨V, hV, rfl⟩ := mem_image.mp hU
      exact mem_toRight.mpr (he ▸ hem hV)
  · simp [not_nonempty_iff_eq_empty.mp h]

private lemma five_common {S : Finset (Finset (ℕ × ℕ))} (hne : S.Nonempty)
    (hS : ∀ T ∈ S, IsTriangulation 5 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    ∃ d, ∀ T ∈ S, d ∈ T := by
  classical
  by_contra! hnone
  obtain ⟨A, hA⟩ := hne
  have hAcard : A.card = 2 := (hS A hA).1
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hAcard
  obtain ⟨B, hB, haB⟩ := hnone a
  obtain ⟨C, hC, hbC⟩ := hnone b
  have hit {T : Finset (ℕ × ℕ)} (hT : T ∈ S) : a ∈ T ∨ b ∈ T := by
    obtain ⟨d, hd⟩ := hinter {a, b} hA T hT
    obtain ⟨hdA, hdT⟩ := mem_inter.mp hd
    simpa only [mem_insert, mem_singleton] using
      (show d = a ∨ d = b by simpa only [mem_insert, mem_singleton] using hdA).imp
        (fun h => h ▸ hdT) (fun h => h ▸ hdT)
  have hbB := (hit hB).resolve_left haB
  have haC := (hit hC).resolve_right hbC
  obtain ⟨c, hc⟩ := hinter B hB C hC
  obtain ⟨hcB, hcC⟩ := mem_inter.mp hc
  have hac : a ≠ c := fun h => haB (h.symm ▸ hcB)
  have hbc : b ≠ c := fun h => hbC (h.symm ▸ hcC)
  have had := (hS C hC).2.1 a haC
  have hbd := (hS B hB).2.1 b hbB
  have hcd := (hS B hB).2.1 c hcB
  have hAB := (hS {a, b} hA).2.2
  have hABC : ({a, b, c} : Finset (ℕ × ℕ)).card ≤ 5 - 3 := by
    apply partial_bound
    · intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact had
      · exact hbd
      · exact hcd
    · intro d hd e he
      simp only [mem_insert, mem_singleton] at hd he
      have haA : a ∈ ({a, b} : Finset (ℕ × ℕ)) := by simp
      have hbA : b ∈ ({a, b} : Finset (ℕ × ℕ)) := by simp
      have hBC := (hS B hB).2.2
      have hCC := (hS C hC).2.2
      rcases hd with hd | hd | hd <;> rcases he with he | he | he <;> subst d <;> subst e
      · exact hAB a haA a haA
      · exact hAB a haA b hbA
      · exact hCC a haC c hcC
      · exact hAB b hbA a haA
      · exact hAB b hbA b hbA
      · exact hBC b hbB c hcB
      · exact hCC c hcC a haC
      · exact hBC c hcB b hbB
      · exact hBC c hcB c hcB
  simp [card_insert_of_notMem, hab, hac, hbc] at hABC

private lemma five_bound (h1 : H1) {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation 5 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    S.card ≤ catalan (5 - 3) := by
  by_cases hne : S.Nonempty
  · obtain ⟨d, hd⟩ := five_common hne hS hinter
    obtain ⟨T, hT⟩ := hne
    exact (count_one h1 (fun U hU => ⟨hS U hU, hd U hU⟩)).trans
      (cut_weight_le ((hS T hT).2.1 d (hd T hT)))
  · simp [not_nonempty_iff_eq_empty.mp hne]

private lemma extend_to_maximal {n : ℕ} (hn : 4 ≤ n)
    {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation n T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    ∃ M : Finset (Finset (ℕ × ℕ)), S ⊆ M ∧
      (∀ T ∈ M, IsTriangulation n T) ∧
      (∀ T ∈ M, ∀ U ∈ M, (T ∩ U).Nonempty) ∧
      (∀ T, IsTriangulation n T → (∀ U ∈ M, (T ∩ U).Nonempty) → T ∈ M) := by
  classical
  let P := ((range n) ×ˢ (range n)).powerset
  have bounded (T) (hT : IsTriangulation n T) : T ∈ P := by
    apply mem_powerset.mpr
    intro d hd
    have h := hT.2.1 d hd
    exact mem_product.mpr ⟨mem_range.mpr (h.1.trans h.2.1), mem_range.mpr h.2.1⟩
  let F := P.powerset.filter (fun M =>
    S ⊆ M ∧ (∀ T ∈ M, IsTriangulation n T) ∧
      (∀ T ∈ M, ∀ U ∈ M, (T ∩ U).Nonempty))
  have hSF : S ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (fun T hT => bounded T (hS T hT)),
      Subset.rfl, hS, hinter⟩
  obtain ⟨M, hMF, hmax⟩ := exists_max_image F card ⟨S, hSF⟩
  obtain ⟨hMP, hSM, hM, hMM⟩ := mem_filter.mp hMF
  refine ⟨M, hSM, hM, hMM, ?_⟩
  intro T hT hTM
  by_contra hnot
  have hTT : (T ∩ T).Nonempty := by
    rw [inter_self]
    exact card_pos.mp (by have := hT.1; omega)
  have hnew : insert T M ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr ?_, hSM.trans (subset_insert _ _), ?_, ?_⟩
    · exact insert_subset_iff.mpr ⟨bounded T hT, mem_powerset.mp hMP⟩
    · intro U hU
      rcases mem_insert.mp hU with rfl | hU
      · exact hT
      · exact hM _ hU
    · intro U hU V hV
      rcases mem_insert.mp hU with rfl | hUM
      · rcases mem_insert.mp hV with rfl | hVM
        · exact hTT
        · exact hTM _ hVM
      · rcases mem_insert.mp hV with rfl | hVM
        · rw [inter_comm]
          exact hTM _ hUM
        · exact hMM _ hUM _ hVM
  have hle := hmax _ hnew
  rw [card_insert_of_notMem hnot] at hle
  omega

private lemma four_bound {S : Finset (Finset (ℕ × ℕ))}
    (hS : ∀ T ∈ S, IsTriangulation 4 T)
    (hinter : ∀ T ∈ S, ∀ U ∈ S, (T ∩ U).Nonempty) :
    S.card ≤ catalan (4 - 3) := by
  rw [show 4 - 3 = 1 by omega, catalan_one]
  apply card_le_one.mpr
  intro T hT U hU
  obtain ⟨d, hd⟩ := hinter T hT U hU
  have hTd : {d} ⊆ T := singleton_subset_iff.mpr (mem_inter.mp hd).1
  have hUd : {d} ⊆ U := singleton_subset_iff.mpr (mem_inter.mp hd).2
  have eqT := eq_of_subset_of_card_le hTd (by simpa using (hS T hT).1.le)
  have eqU := eq_of_subset_of_card_le hUd (by simpa using (hS U hU).1.le)
  exact eqT.symm.trans eqU

private lemma cover_bound (h1 : H1) {n : ℕ}
    {S : Finset (Finset (ℕ × ℕ))} (hS : ∀ T ∈ S, IsTriangulation n T)
    {A : Finset (ℕ × ℕ)} {B : Finset (Finset (ℕ × ℕ))}
    (hpairs : ∀ D ∈ B, D.card = 2)
    (hcover : ∀ T ∈ S, (T ∩ A).Nonempty ∨ ∃ D ∈ B, D ⊆ T) :
    S.card ≤
      (∑ d ∈ A, catalan (d.2 - d.1 - 1) * catalan (n - (d.2 - d.1) - 1)) +
        B.card * catalan (n - 4) := by
  let F (d : ℕ × ℕ) := S.filter (fun T => d ∈ T)
  let G (D : Finset (ℕ × ℕ)) := S.filter (fun T => D ⊆ T)
  have hsub : S ⊆ A.biUnion F ∪ B.biUnion G := by
    intro T hT
    rcases hcover T hT with ⟨d, hd⟩ | ⟨D, hDB, hDT⟩
    · obtain ⟨hdT, hdA⟩ := mem_inter.mp hd
      exact mem_union_left _ (mem_biUnion.mpr ⟨d, hdA, mem_filter.mpr ⟨hT, hdT⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨D, hDB, mem_filter.mpr ⟨hT, hDT⟩⟩)
  have hF (d : ℕ × ℕ) :
      (F d).card ≤ catalan (d.2 - d.1 - 1) * catalan (n - (d.2 - d.1) - 1) := by
    apply count_one h1
    intro T hT
    exact ⟨hS T (mem_filter.mp hT).1, (mem_filter.mp hT).2⟩
  have hG (D : Finset (ℕ × ℕ)) (hD : D ∈ B) : (G D).card ≤ catalan (n - 4) := by
    apply count_two h1 (hpairs D hD)
    intro T hT
    exact ⟨hS T (mem_filter.mp hT).1, (mem_filter.mp hT).2⟩
  calc
    S.card ≤ (A.biUnion F ∪ B.biUnion G).card := card_le_card hsub
    _ ≤ (A.biUnion F).card + (B.biUnion G).card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add
      (card_biUnion_le.trans (sum_le_sum (fun d _ => hF d)))
      (card_biUnion_le_card_mul _ _ _ hG)

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_114646.main := by
  intro h1 h2 n hn S hS hinter
  by_cases hn6 : 6 ≤ n
  · obtain ⟨M, hSM, hM, hMM, hmax⟩ := extend_to_maximal hn hS hinter
    apply (card_le_card hSM).trans
    by_cases hc : ∃ (A : Finset (ℕ × ℕ)) (B : Finset (Finset (ℕ × ℕ))),
      (∀ D ∈ B, D.card = 2) ∧
      (∀ T ∈ M, (T ∩ A).Nonempty ∨ ∃ D ∈ B, D ⊆ T) ∧
      (∑ d ∈ A, catalan (d.2 - d.1 - 1) * catalan (n - (d.2 - d.1) - 1)) +
        B.card * catalan (n - 4) ≤ catalan (n - 3)
    · obtain ⟨A, B, hpairs, hcover, hcost⟩ := hc
      exact (cover_bound h1 hM hpairs hcover).trans hcost
    · exact h2 n hn6 M hM hMM hmax hc
  · have hnCases : n = 4 ∨ n = 5 := by omega
    rcases hnCases with rfl | rfl
    · exact four_bound hS hinter
    · exact five_bound h1 hS hinter

end OMA.R_mo_114646_R2
