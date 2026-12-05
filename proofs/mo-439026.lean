import OMAStatements.S_mo_439026

open FreeGroup OMA.S_mo_439026

private theorem inv_mk_cons_mul_mk_cons {α : Type} (a : α × Bool) (x y : List (α × Bool)) :
    (mk (a :: x))⁻¹ * mk (a :: y) = (mk x)⁻¹ * mk y := by
  change (mk [a] * mk x)⁻¹ * (mk [a] * mk y) = (mk x)⁻¹ * mk y
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

section

variable {α : Type} [DecidableEq α]

private theorem norm_inv_mk_mul_mk_of_head_ne {x y : List (α × Bool)}
    (hx : IsReduced x) (hy : IsReduced y) (hne : x.head? ≠ y.head?) :
    FreeGroup.norm ((mk x)⁻¹ * mk y) = x.length + y.length := by
  have hxinv : IsReduced (invRev x) := by
    refine isReduced_iff_not_step.mpr (fun z hz => ?_)
    exact (isReduced_iff_not_step.mp hx _) (by simpa only [invRev_invRev] using hz.invRev)
  have hxy : IsReduced (invRev x ++ y) := by
    refine List.IsChain.append hxinv hy ?_
    cases x with
    | nil => simp
    | cons a x =>
      intro b hb c hc hab
      have hb' : (a.1, !a.2) = b := by simpa [invRev] using hb
      subst b
      apply Bool.not_eq.mpr
      intro hsign
      have heq : a = c := Prod.ext hab hsign
      exact hne (heq ▸ hc.symm)
  rw [inv_mk, mul_mk, FreeGroup.norm, toWord_mk, hxy.reduce_eq,
    List.length_append, invRev_length]

/-- A vertex at least as deep as both neighbors can be skipped without increasing the edge bound. -/
private theorem word_shortcut {x y z : List (α × Bool)}
    (hx : IsReduced x) (hy : IsReduced y) (hz : IsReduced z)
    (hxy : x.length ≤ y.length) (hzy : z.length ≤ y.length) :
    FreeGroup.norm ((mk x)⁻¹ * mk z) ≤
      max (FreeGroup.norm ((mk x)⁻¹ * mk y)) (FreeGroup.norm ((mk y)⁻¹ * mk z)) := by
  induction y generalizing x z with
  | nil =>
    have ex : x = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hxy)
    have ez : z = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hzy)
    simp [ex, ez]
  | cons a y ih =>
    have hbound : FreeGroup.norm ((mk x)⁻¹ * mk z) ≤ x.length + z.length := by
      rw [inv_mk, mul_mk]
      simpa only [List.length_append, invRev_length] using
        (norm_mk_le (L₁ := invRev x ++ z))
    by_cases hxa : x.head? = some a
    · by_cases hza : z.head? = some a
      · obtain ⟨x, rfl⟩ := List.head?_eq_some_iff.mp hxa
        obtain ⟨z, rfl⟩ := List.head?_eq_some_iff.mp hza
        simpa only [inv_mk_cons_mul_mk_cons, List.tail_cons] using ih (List.IsChain.tail hx)
          (List.IsChain.tail hy) (List.IsChain.tail hz)
          (Nat.le_of_succ_le_succ hxy) (Nat.le_of_succ_le_succ hzy)
      · refine hbound.trans (le_max_of_le_right ?_)
        rw [norm_inv_mk_mul_mk_of_head_ne hy hz (Ne.symm hza)]
        exact Nat.add_le_add_right hxy _
    · refine hbound.trans (le_max_of_le_left ?_)
      rw [norm_inv_mk_mul_mk_of_head_ne hx hy hxa]
      exact Nat.add_le_add_left hzy _

private theorem norm_shortcut {x y z : FreeGroup α}
    (hxy : FreeGroup.norm x ≤ FreeGroup.norm y) (hzy : FreeGroup.norm z ≤ FreeGroup.norm y) :
    FreeGroup.norm (x⁻¹ * z) ≤ max (FreeGroup.norm (x⁻¹ * y)) (FreeGroup.norm (y⁻¹ * z)) := by
  simpa only [mk_toWord] using
    word_shortcut isReduced_toWord isReduced_toWord isReduced_toWord hxy hzy

private inductive BallWalk (n : ℕ) (f : FreeGroup α → ℝ) :
    ℕ → FreeGroup α → FreeGroup α → ℝ → Prop where
  | nil (x : FreeGroup α) : BallWalk n f 0 x x 0
  | cons {x y z : FreeGroup α} {k : ℕ} {c : ℝ} :
      FreeGroup.norm (x⁻¹ * y) ≤ n → BallWalk n f k y z c →
      BallWalk n f (k + 1) x z (f (x⁻¹ * y) + c)

variable {n : ℕ} {f : FreeGroup α → ℝ}

private theorem ball_triangle (hf : IsPartialNorm {g : FreeGroup α | FreeGroup.norm g ≤ n} f)
    {x y z : FreeGroup α} (hxy : FreeGroup.norm (x⁻¹ * y) ≤ n)
    (hyz : FreeGroup.norm (y⁻¹ * z) ≤ n) (hxz : FreeGroup.norm (x⁻¹ * z) ≤ n) :
    f (x⁻¹ * z) ≤ f (x⁻¹ * y) + f (y⁻¹ * z) := by
  have heq : (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z := by
    simp only [mul_assoc, mul_inv_cancel_left]
  simpa only [heq] using hf.2.2.2 _ hxy _ hyz
    (show FreeGroup.norm ((x⁻¹ * y) * (y⁻¹ * z)) ≤ n by rwa [heq])

/-- After a nondecreasing first step, a descent allows a shortcut without increasing the cost. -/
private theorem BallWalk.shorter_of_descent
    (hf : IsPartialNorm {g : FreeGroup α | FreeGroup.norm g ≤ n} f)
    {a b z : FreeGroup α} {k : ℕ} {c : ℝ} (p : BallWalk n f k b z c)
    (hab : FreeGroup.norm (a⁻¹ * b) ≤ n) (hab' : FreeGroup.norm a ≤ FreeGroup.norm b)
    (hend : FreeGroup.norm z < FreeGroup.norm b) :
    ∃ c', c' ≤ f (a⁻¹ * b) + c ∧ BallWalk n f k a z c' := by
  induction p generalizing a with
  | nil => exact False.elim ((lt_irrefl _) hend)
  | @cons x y z k cost hxy p ih =>
    by_cases h : FreeGroup.norm y ≤ FreeGroup.norm x
    · have hskip : FreeGroup.norm (a⁻¹ * y) ≤ n :=
        (norm_shortcut hab' h).trans (max_le hab hxy)
      refine ⟨_, ?_, .cons hskip p⟩
      rw [← add_assoc]
      exact add_le_add_left (ball_triangle hf hab hxy hskip) _
    · have hlt : FreeGroup.norm x < FreeGroup.norm y := lt_of_not_ge h
      obtain ⟨c', hc', p'⟩ := ih hxy hlt.le (hend.trans hlt)
      exact ⟨_, add_le_add_right hc' _, .cons hab p'⟩

/-- A walk between points in the ball costs at least the increase in the partial norm. -/
private theorem BallWalk.le_add_cost
    (hf : IsPartialNorm {g : FreeGroup α | FreeGroup.norm g ≤ n} f)
    {x y : FreeGroup α} {k : ℕ} {c : ℝ} (p : BallWalk n f k x y c)
    (hx : FreeGroup.norm x ≤ n) (hy : FreeGroup.norm y ≤ n) : f y ≤ f x + c := by
  induction k using Nat.strong_induction_on generalizing x y c with
  | h k ih =>
    cases p with
    | nil => simp
    | @cons x z y k cost hxz path =>
      by_cases hz : FreeGroup.norm z ≤ n
      · have hfront : f z ≤ f x + f (x⁻¹ * z) := by
          simpa only [mul_inv_cancel_left] using hf.2.2.2 x hx (x⁻¹ * z) hxz
            (show FreeGroup.norm (x * (x⁻¹ * z)) ≤ n by rwa [mul_inv_cancel_left])
        have hrest := ih k (Nat.lt_succ_self k) path hz hy
        refine hrest.trans ?_
        rw [← add_assoc]
        exact add_le_add_left hfront _
      · have hnz : n < FreeGroup.norm z := lt_of_not_ge hz
        obtain ⟨c', hc', path'⟩ := path.shorter_of_descent hf hxz (hx.trans hnz.le) (hy.trans_lt hnz)
        exact (ih k (Nat.lt_succ_self k) path' hx hy).trans (add_le_add_right hc' _)

private theorem BallWalk.single {x y : FreeGroup α} (h : FreeGroup.norm (x⁻¹ * y) ≤ n) :
    BallWalk n f 1 x y (f (x⁻¹ * y)) := by
  simpa only [add_zero] using BallWalk.cons (f := f) h (.nil y)

private theorem BallWalk.append {x y z : FreeGroup α} {k l : ℕ} {a b : ℝ}
    (p : BallWalk n f k x y a) (q : BallWalk n f l y z b) :
    BallWalk n f (l + k) x z (a + b) := by
  induction p with
  | nil => simpa only [Nat.add_zero, zero_add] using q
  | cons hxy _ ih => simpa only [add_assoc] using BallWalk.cons hxy (ih q)

private theorem BallWalk.translate {x y : FreeGroup α} {k : ℕ} {c : ℝ}
    (p : BallWalk n f k x y c) (g : FreeGroup α) : BallWalk n f k (g * x) (g * y) c := by
  induction p with
  | nil => exact .nil _
  | @cons x y z k c hxy _ ih =>
    have heq : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    have h : FreeGroup.norm ((g * x)⁻¹ * (g * y)) ≤ n := by rwa [heq]
    simpa only [heq] using BallWalk.cons h ih

private theorem BallWalk.exists_from_one (hn : 1 ≤ n) (x : FreeGroup α) :
    ∃ k c, BallWalk n f k 1 x c := by
  rw [← mk_toWord (x := x)]
  induction x.toWord with
  | nil => exact ⟨0, 0, .nil 1⟩
  | cons a w ih =>
    obtain ⟨k, c, p⟩ := ih
    have ha : FreeGroup.norm ((1 : FreeGroup α)⁻¹ * mk [a]) ≤ n := by
      simpa only [inv_one, one_mul] using (norm_mk_le (L₁ := [a])).trans hn
    have p' : BallWalk n f k (mk [a]) (mk (a :: w)) c := by
      simpa only [mul_one, mul_mk, List.singleton_append] using p.translate (mk [a])
    exact ⟨k + 1, _, .cons ha p'⟩

private theorem BallWalk.nonneg (hf : ∀ g, FreeGroup.norm g ≤ n → 0 ≤ f g)
    {x y : FreeGroup α} {k : ℕ} {c : ℝ} (p : BallWalk n f k x y c) : 0 ≤ c := by
  induction p with
  | nil => exact le_rfl
  | cons hxy _ ih => exact add_nonneg (hf _ hxy) ih

private theorem BallWalk.reverse (hs : ∀ g, FreeGroup.norm g ≤ n → f g⁻¹ = f g)
    {x y : FreeGroup α} {k : ℕ} {c : ℝ} (p : BallWalk n f k x y c) : BallWalk n f k y x c := by
  induction p with
  | nil x => exact .nil x
  | @cons x y z k c hxy _ ih =>
    have heq : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by simp only [mul_inv_rev, inv_inv]
    have hrev : FreeGroup.norm (y⁻¹ * x) ≤ n := by rwa [heq, norm_inv_eq]
    simpa only [Nat.one_add, heq, hs _ hxy, add_comm c] using
      ih.append (BallWalk.single (f := f) hrev)

end

theorem OMA.solution : type_of% @OMA.S_mo_439026.main := by
  intro α _ n
  have h1 : FreeGroup.norm (1 : FreeGroup α) ≤ n := by
    simp only [FreeGroup.norm_one, Nat.zero_le]
  refine ⟨h1, ?_, ?_⟩
  · intro g hg
    change FreeGroup.norm g⁻¹ ≤ n
    rwa [norm_inv_eq]
  intro f hf
  by_cases hn : n = 0
  · subst n
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, rfl, fun _ => rfl, fun _ _ => by simp⟩, ?_⟩
    intro g hg
    have hg' : g = 1 := norm_eq_zero.mp (Nat.eq_zero_of_le_zero hg)
    simpa only [hg'] using hf.2.1.symm
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  -- The extension is the infimum of the costs of walks from the identity.
  let costs (g : FreeGroup α) : Set ℝ := {c | ∃ k, BallWalk n f k 1 g c}
  let N (g : FreeGroup α) : ℝ := sInf (costs g)
  have hnonempty (g : FreeGroup α) : (costs g).Nonempty := by
    obtain ⟨k, c, p⟩ := BallWalk.exists_from_one (f := f) hn' g
    exact ⟨c, k, p⟩
  have hnonneg {g : FreeGroup α} {c : ℝ} (hc : c ∈ costs g) : 0 ≤ c := by
    obtain ⟨k, p⟩ := hc
    exact p.nonneg hf.1
  have hbdd (g : FreeGroup α) : BddBelow (costs g) := ⟨0, fun _ hc => hnonneg hc⟩
  have hagree (g : FreeGroup α) (hg : FreeGroup.norm g ≤ n) : N g = f g := by
    apply le_antisymm
    · have hstep : FreeGroup.norm ((1 : FreeGroup α)⁻¹ * g) ≤ n := by
        simpa only [inv_one, one_mul] using hg
      exact csInf_le (hbdd g)
        ⟨1, by simpa only [inv_one, one_mul] using BallWalk.single (f := f) hstep⟩
    · refine le_csInf (hnonempty g) ?_
      rintro c ⟨k, p⟩
      simpa only [hf.2.1, zero_add] using p.le_add_cost hf h1 hg
  have hcost_inv (g : FreeGroup α) {c : ℝ} (hc : c ∈ costs g) : c ∈ costs g⁻¹ := by
    obtain ⟨k, p⟩ := hc
    exact ⟨k, by simpa only [inv_mul_cancel, mul_one] using (p.reverse hf.2.2.1).translate g⁻¹⟩
  refine ⟨N, ⟨?_, ?_, ?_, ?_⟩, hagree⟩
  · intro g
    exact le_csInf (hnonempty g) fun _ hc => hnonneg hc
  · exact (hagree 1 h1).trans hf.2.1
  · intro g
    apply congrArg sInf
    ext c
    exact ⟨fun hc => by simpa only [inv_inv] using hcost_inv g⁻¹ hc, hcost_inv g⟩
  · intro g h
    have hcost_mul {a b : ℝ} (ha : a ∈ costs g) (hb : b ∈ costs h) :
        a + b ∈ costs (g * h) := by
      obtain ⟨k, p⟩ := ha
      obtain ⟨l, q⟩ := hb
      have q' : BallWalk n f l g (g * h) b := by simpa only [mul_one] using q.translate g
      exact ⟨_, p.append q'⟩
    apply sub_le_iff_le_add.mp
    refine le_csInf (hnonempty g) ?_
    intro a ha
    apply sub_le_iff_le_add.mpr
    rw [add_comm a (N h)]
    apply sub_le_iff_le_add.mp
    refine le_csInf (hnonempty h) ?_
    intro b hb
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm b a] using
      (csInf_le (hbdd (g * h)) (hcost_mul ha hb)))
