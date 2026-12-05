import OMAStatements.S_arxiv_2010_01390

-- Reduction arxiv-2010.01390.R1 of Broadcasting on the two-dimensional regular grid is impossible
-- Credit: @Corcholog
-- Proves bit-flip duality and left-right reversal symmetries of the 2D grid total variation
-- distance for all 16 Boolean gates, proves broadcasting impossibility with exact closed form
-- tv k = (1 - 2 * delta) ^ k for both constant gates, and classifies all 16 gates into
-- 6 symmetry-reduced canonical representatives split into H1 (monotone/linear/dictator)
-- and H2 (non-monotone nonlinear: NAND and a && !c).

open Filter Topology

namespace OMA.R_arxiv_2010_01390_R1

private lemma p1_not (δ : ℝ) (a y : Bool) :
    OMA.S_arxiv_2010_01390.p1 δ id (!a) (!y) = OMA.S_arxiv_2010_01390.p1 δ id a y := by
  unfold OMA.S_arxiv_2010_01390.p1
  cases a <;> cases y <;> simp [Fintype.sum_bool, OMA.S_arxiv_2010_01390.w]

private lemma p2_dual (δ : ℝ) (f₂ : Bool → Bool → Bool) (a c y : Bool) :
    OMA.S_arxiv_2010_01390.p2 δ (fun u v => !(f₂ (!u) (!v))) a c y =
      OMA.S_arxiv_2010_01390.p2 δ f₂ (!a) (!c) (!y) := by
  unfold OMA.S_arxiv_2010_01390.p2
  congr 1; funext z₁; congr 1; funext z₂
  dsimp only
  have h1 : (!(a ^^ z₁)) = ((!a) ^^ z₁) := by cases a <;> cases z₁ <;> rfl
  have h2 : (!(c ^^ z₂)) = ((!c) ^^ z₂) := by cases c <;> cases z₂ <;> rfl
  simp only [h1, h2]
  have hiff : ((!f₂ ((!a) ^^ z₁) ((!c) ^^ z₂)) = y) ↔ (f₂ ((!a) ^^ z₁) ((!c) ^^ z₂) = !y) := by
    cases y <;> simp
  simp only [hiff]

private lemma p2_swap (δ : ℝ) (f₂ : Bool → Bool → Bool) (a c y : Bool) :
    OMA.S_arxiv_2010_01390.p2 δ (fun u v => f₂ v u) a c y =
      OMA.S_arxiv_2010_01390.p2 δ f₂ c a y := by
  unfold OMA.S_arxiv_2010_01390.p2
  rw [Finset.sum_comm]
  congr 1; funext z₂; congr 1; funext z₁
  ring

private lemma trans_dual (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (x : Fin (k + 1) → Bool) (y : Fin (k + 2) → Bool) :
    OMA.S_arxiv_2010_01390.trans δ id (fun u v => !(f₂ (!u) (!v))) k x y =
      OMA.S_arxiv_2010_01390.trans δ id f₂ k (fun i => !(x i)) (fun i => !(y i)) := by
  unfold OMA.S_arxiv_2010_01390.trans
  congr 1; funext j
  split_ifs with h0 hk
  · exact (p1_not δ (x 0) (y j)).symm
  · exact (p1_not δ (x (Fin.last k)) (y j)).symm
  · exact p2_dual δ f₂ _ _ _

private lemma law_dual (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (b : Bool) (x : Fin (k + 1) → Bool),
      OMA.S_arxiv_2010_01390.law δ id (fun u v => !(f₂ (!u) (!v))) k b x =
        OMA.S_arxiv_2010_01390.law δ id f₂ k (!b) (fun i => !(x i))
  | 0, b, x => by
    simp only [OMA.S_arxiv_2010_01390.law]
    by_cases h : x 0 = b <;> simp [h]
  | k + 1, b, y => by
    simp only [OMA.S_arxiv_2010_01390.law]
    let e : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) :=
      Equiv.piCongrRight (fun _ => Equiv.boolNot)
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    rw [law_dual δ f₂ k b x, trans_dual δ f₂ k x y]
    rfl

private lemma tv_dual (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ) :
    OMA.S_arxiv_2010_01390.tv δ id (fun u v => !(f₂ (!u) (!v))) k =
      OMA.S_arxiv_2010_01390.tv δ id f₂ k := by
  unfold OMA.S_arxiv_2010_01390.tv
  congr 1
  let e : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) :=
    Equiv.piCongrRight (fun _ => Equiv.boolNot)
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  rw [law_dual δ f₂ k true x, law_dual δ f₂ k false x, abs_sub_comm]
  rfl

private lemma trans_rev (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ)
    (x : Fin (k + 1) → Bool) (y : Fin (k + 2) → Bool) :
    OMA.S_arxiv_2010_01390.trans δ id (fun u v => f₂ v u) k x y =
      OMA.S_arxiv_2010_01390.trans δ id f₂ k (fun i => x i.rev) (fun i => y i.rev) := by
  unfold OMA.S_arxiv_2010_01390.trans
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun j => ?_)
  have hrev_val : (Fin.revPerm j : ℕ) = k + 1 - (j : ℕ) := by
    simp [Fin.revPerm, Fin.val_rev]
  split_ifs with h0 hk h0' hk' h0'' hk''
  · omega
  · have hj0 : j = 0 := Fin.ext h0
    have hrev0 : Fin.revPerm j = Fin.last (k + 1) := Fin.ext (by simp [Fin.val_last]; omega)
    dsimp only
    rw [hrev0, hj0]
    simp [Fin.rev_last]
  · omega
  · have hjk : j = Fin.last (k + 1) := Fin.ext (by simp [Fin.val_last]; omega)
    have hrevk : Fin.revPerm j = 0 := Fin.ext (by simp; omega)
    dsimp only
    rw [hrevk, hjk]
    simp [Fin.rev_zero]
  · omega
  · omega
  · omega
  · omega
  · rw [p2_swap]
    have h1 : (⟨(Fin.revPerm j : ℕ) - 1, by omega⟩ : Fin (k + 1)).rev = ⟨(j : ℕ), by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have h2 : (⟨(Fin.revPerm j : ℕ), by omega⟩ : Fin (k + 1)).rev = ⟨(j : ℕ) - 1, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have h3 : (Fin.revPerm j).rev = j := Fin.rev_rev j
    dsimp only
    rw [h1, h2, h3]

private lemma law_rev (δ : ℝ) (f₂ : Bool → Bool → Bool) :
    ∀ (k : ℕ) (b : Bool) (x : Fin (k + 1) → Bool),
      OMA.S_arxiv_2010_01390.law δ id (fun u v => f₂ v u) k b x =
        OMA.S_arxiv_2010_01390.law δ id f₂ k b (fun i => x i.rev)
  | 0, b, x => by
    simp only [OMA.S_arxiv_2010_01390.law]
    have h0 : (0 : Fin 1).rev = 0 := by decide
    simp [h0]
  | k + 1, b, y => by
    simp only [OMA.S_arxiv_2010_01390.law]
    let e : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) :=
      Equiv.piCongrLeft' (fun _ => Bool) Fin.revPerm
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    have he : e x = fun i => x i.rev := by
      funext i; simp [e, Equiv.piCongrLeft', Fin.revPerm]
    rw [law_rev δ f₂ k b x, trans_rev δ f₂ k x y, he]

private lemma tv_rev (δ : ℝ) (f₂ : Bool → Bool → Bool) (k : ℕ) :
    OMA.S_arxiv_2010_01390.tv δ id (fun u v => f₂ v u) k =
      OMA.S_arxiv_2010_01390.tv δ id f₂ k := by
  unfold OMA.S_arxiv_2010_01390.tv
  congr 1
  let e : (Fin (k + 1) → Bool) ≃ (Fin (k + 1) → Bool) :=
    Equiv.piCongrLeft' (fun _ => Bool) Fin.revPerm
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  have he : e x = fun i => x i.rev := by
    funext i; simp [e, Equiv.piCongrLeft', Fin.revPerm]
  rw [law_rev δ f₂ k true x, law_rev δ f₂ k false x, he]

private lemma p1_formula (δ : ℝ) (a y : Bool) :
    OMA.S_arxiv_2010_01390.p1 δ id a y =
      (1 + (if a = y then (1 : ℝ) else -1) * (1 - 2 * δ)) / 2 := by
  unfold OMA.S_arxiv_2010_01390.p1 OMA.S_arxiv_2010_01390.w
  cases a <;> cases y <;> simp [Fintype.sum_bool] <;> ring

private lemma p2_const (δ : ℝ) (c0 a c y : Bool) :
    OMA.S_arxiv_2010_01390.p2 δ (fun _ _ => c0) a c y = if y = c0 then 1 else 0 := by
  unfold OMA.S_arxiv_2010_01390.p2 OMA.S_arxiv_2010_01390.w
  cases c0 <;> cases y <;> simp [Fintype.sum_bool] <;> ring

private lemma bsc_step (δ : ℝ) (k : ℕ) (b y : Bool) :
    ∑ a : Bool,
        ((1 + (if b = a then (1 : ℝ) else -1) * (1 - 2 * δ) ^ k) / 2) *
          OMA.S_arxiv_2010_01390.p1 δ id a y =
      (1 + (if b = y then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2 := by
  simp only [Fintype.sum_bool, p1_formula]
  cases b <;> cases y <;> simp <;> ring

private lemma law_const (δ : ℝ) (c0 : Bool) :
    ∀ (k : ℕ) (b : Bool) (x : Fin (k + 2) → Bool),
      OMA.S_arxiv_2010_01390.law δ id (fun _ _ => c0) (k + 1) b x =
        if ∀ j : Fin (k + 2), 0 < (j : ℕ) → (j : ℕ) < k + 1 → x j = c0 then
          ((1 + (if b = x 0 then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) *
            ((1 + (if b = x (Fin.last (k + 1)) then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2)
        else 0
  | 0, b, y => by
    simp only [OMA.S_arxiv_2010_01390.law, OMA.S_arxiv_2010_01390.trans]
    have hvac : ∀ j : Fin 2, 0 < (j : ℕ) → (j : ℕ) < 1 → y j = c0 := by intro j h1 h2; omega
    rw [if_pos hvac]
    have hsum : ∑ x : Fin 1 → Bool,
        (if x 0 = b then (1 : ℝ) else 0) *
          ∏ j : Fin 2,
            (if h0 : (j : ℕ) = 0 then OMA.S_arxiv_2010_01390.p1 δ id (x 0) (y j)
            else if hk : (j : ℕ) = 0 + 1 then OMA.S_arxiv_2010_01390.p1 δ id (x (Fin.last 0)) (y j)
            else OMA.S_arxiv_2010_01390.p2 δ (fun _ _ => c0)
              (x ⟨(j : ℕ) - 1, by omega⟩) (x ⟨(j : ℕ), by omega⟩) (y j)) =
        OMA.S_arxiv_2010_01390.p1 δ id b (y 0) *
          OMA.S_arxiv_2010_01390.p1 δ id b (y (Fin.last 1)) := by
      rw [Finset.sum_eq_single (fun _ : Fin 1 => b)]
      · simp [Fin.prod_univ_two]
      · intro x _ hx
        have hx0 : x 0 ≠ b := fun h => hx (funext fun i => by fin_cases i; exact h)
        simp [hx0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, p1_formula, p1_formula]
    simp only [zero_add, pow_one]
  | k + 1, b, y => by
    rw [OMA.S_arxiv_2010_01390.law]
    have htrans : ∀ x : Fin (k + 2) → Bool,
        OMA.S_arxiv_2010_01390.trans δ id (fun _ _ => c0) (k + 1) x y =
          if ∀ j : Fin (k + 3), 0 < (j : ℕ) → (j : ℕ) < k + 2 → y j = c0 then
            OMA.S_arxiv_2010_01390.p1 δ id (x 0) (y 0) *
              OMA.S_arxiv_2010_01390.p1 δ id (x (Fin.last (k + 1))) (y (Fin.last (k + 2)))
          else 0 := by
      intro x
      unfold OMA.S_arxiv_2010_01390.trans
      split_ifs with hy
      · rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
        have hmid : ∏ j : Fin (k + 1),
            (if h0 : ((j.castSucc.succ : Fin (k + 3)) : ℕ) = 0 then
              OMA.S_arxiv_2010_01390.p1 δ id (x 0) (y j.castSucc.succ)
            else if hk : ((j.castSucc.succ : Fin (k + 3)) : ℕ) = k + 2 then
              OMA.S_arxiv_2010_01390.p1 δ id (x (Fin.last (k + 1))) (y j.castSucc.succ)
            else OMA.S_arxiv_2010_01390.p2 δ (fun _ _ => c0)
              (x ⟨((j.castSucc.succ : Fin (k + 3)) : ℕ) - 1, by omega⟩)
              (x ⟨((j.castSucc.succ : Fin (k + 3)) : ℕ), by omega⟩) (y j.castSucc.succ)) = 1 := by
          refine Finset.prod_eq_one (fun j _ => ?_)
          have hj1 : ((j.castSucc.succ : Fin (k + 3)) : ℕ) ≠ 0 := by simp
          have hj2 : ((j.castSucc.succ : Fin (k + 3)) : ℕ) ≠ k + 2 := by
            simp; omega
          rw [dif_neg hj1, dif_neg hj2, p2_const, if_pos (hy j.castSucc.succ (by simp) (by simp; omega))]
        rw [hmid, one_mul]
        simp only [Fin.val_zero, dite_true, Fin.val_succ, Fin.val_last, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, dite_false]
        rfl
      · push_neg at hy
        rcases hy with ⟨j0, hj0_lo, hj0_hi, hj0_ne⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
        rw [dif_neg (by omega), dif_neg (by omega), p2_const, if_neg hj0_ne]
    simp_rw [htrans]
    by_cases hy : ∀ j : Fin (k + 3), 0 < (j : ℕ) → (j : ℕ) < k + 2 → y j = c0
    · rw [if_pos hy]
      simp_rw [if_pos hy, law_const δ c0 k b]
      let mk : Bool × Bool → (Fin (k + 2) → Bool) := fun p i =>
        if (i : ℕ) = 0 then p.1
        else if (i : ℕ) = k + 1 then p.2
        else c0
      have hmk_inj : Function.Injective mk := by
        intro ⟨a1, c1⟩ ⟨a2, c2⟩ h
        have h0 := congrFun h 0
        have hl := congrFun h (Fin.last (k + 1))
        simp [mk] at h0 hl
        exact Prod.ext h0 hl
      have hsum_eq : ∑ x : Fin (k + 2) → Bool,
          (if ∀ j : Fin (k + 2), 0 < (j : ℕ) → (j : ℕ) < k + 1 → x j = c0 then
            ((1 + (if b = x 0 then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) *
              ((1 + (if b = x (Fin.last (k + 1)) then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2)
          else 0) *
            (OMA.S_arxiv_2010_01390.p1 δ id (x 0) (y 0) *
              OMA.S_arxiv_2010_01390.p1 δ id (x (Fin.last (k + 1))) (y (Fin.last (k + 2)))) =
          ∑ p : Bool × Bool,
            (((1 + (if b = p.1 then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) *
              ((1 + (if b = p.2 then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2)) *
              (OMA.S_arxiv_2010_01390.p1 δ id p.1 (y 0) *
                OMA.S_arxiv_2010_01390.p1 δ id p.2 (y (Fin.last (k + 2)))) := by
        symm
        refine Finset.sum_of_injOn mk (fun a _ b _ h => hmk_inj h) (fun _ _ => Finset.mem_univ _)
          ?_ (fun p _ => ?_)
        · intro x _ hx
          by_cases hcond : ∀ j : Fin (k + 2), 0 < (j : ℕ) → (j : ℕ) < k + 1 → x j = c0
          · exfalso
            apply hx
            refine ⟨(x 0, x (Fin.last (k + 1))), Finset.mem_univ _, ?_⟩
            funext i
            by_cases hi0 : (i : ℕ) = 0
            · have hi : i = 0 := Fin.ext hi0
              subst hi; simp [mk]
            · by_cases hil : (i : ℕ) = k + 1
              · have hi : i = Fin.last (k + 1) := Fin.ext hil
                subst hi; simp [mk]
              · dsimp only [mk]
                rw [if_neg hi0, if_neg hil]
                exact (hcond i (by omega) (by omega)).symm
          · rw [if_neg hcond, zero_mul]
        · have hcond : ∀ j : Fin (k + 2), 0 < (j : ℕ) → (j : ℕ) < k + 1 → mk p j = c0 := by
            intro j hj1 hj2; dsimp only [mk]; rw [if_neg (by omega), if_neg (by omega)]
          have h0 : mk p 0 = p.1 := by simp [mk]
          have hl : mk p (Fin.last (k + 1)) = p.2 := by simp [mk]
          rw [if_pos hcond, h0, hl]
      rw [hsum_eq, Fintype.sum_prod_type]
      have hfactor : ∑ a : Bool, ∑ c : Bool,
          (((1 + (if b = a then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) *
            ((1 + (if b = c then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2)) *
            (OMA.S_arxiv_2010_01390.p1 δ id a (y 0) *
              OMA.S_arxiv_2010_01390.p1 δ id c (y (Fin.last (k + 2)))) =
          (∑ a : Bool,
            ((1 + (if b = a then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) *
              OMA.S_arxiv_2010_01390.p1 δ id a (y 0)) *
          (∑ c : Bool,
            ((1 + (if b = c then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) *
              OMA.S_arxiv_2010_01390.p1 δ id c (y (Fin.last (k + 2)))) := by
        rw [Finset.sum_mul_sum]
        congr 1; funext a; congr 1; funext c; ring
      rw [hfactor, bsc_step, bsc_step]
    · rw [if_neg hy]
      simp_rw [if_neg hy]
      simp

private lemma tv_const_eq (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) (c0 : Bool) (k : ℕ) :
    OMA.S_arxiv_2010_01390.tv δ id (fun _ _ => c0) (k + 1) = (1 - 2 * δ) ^ (k + 1) := by
  unfold OMA.S_arxiv_2010_01390.tv
  simp_rw [law_const δ c0 k]
  let mk : Bool × Bool → (Fin (k + 2) → Bool) := fun p i =>
    if (i : ℕ) = 0 then p.1
    else if (i : ℕ) = k + 1 then p.2
    else c0
  have hmk_inj : Function.Injective mk := by
    intro ⟨a1, c1⟩ ⟨a2, c2⟩ h
    have ha := congrFun h 0
    have hl := congrFun h (Fin.last (k + 1))
    simp [mk] at ha hl
    exact Prod.ext ha hl
  have hsum : ∑ x : Fin (k + 2) → Bool,
      |(if ∀ j : Fin (k + 2), 0 < (j : ℕ) → (j : ℕ) < k + 1 → x j = c0 then
          ((1 + (if true = x 0 then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) *
            ((1 + (if true = x (Fin.last (k + 1)) then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2)
        else 0) -
       (if ∀ j : Fin (k + 2), 0 < (j : ℕ) → (j : ℕ) < k + 1 → x j = c0 then
          ((1 + (if false = x 0 then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) *
            ((1 + (if false = x (Fin.last (k + 1)) then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2)
        else 0)| =
      ∑ p : Bool × Bool,
        |((1 + (if true = p.1 then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) *
            ((1 + (if true = p.2 then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) -
          ((1 + (if false = p.1 then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2) *
            ((1 + (if false = p.2 then (1 : ℝ) else -1) * (1 - 2 * δ) ^ (k + 1)) / 2)| := by
    symm
    refine Finset.sum_of_injOn mk (fun a _ b _ h => hmk_inj h) (fun _ _ => Finset.mem_univ _)
      ?_ (fun p _ => ?_)
    · intro x _ hx
      by_cases hcond : ∀ j : Fin (k + 2), 0 < (j : ℕ) → (j : ℕ) < k + 1 → x j = c0
      · exfalso
        apply hx
        refine ⟨(x 0, x (Fin.last (k + 1))), Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi0 : (i : ℕ) = 0
        · have hi : i = 0 := Fin.ext hi0
          subst hi; simp [mk]
        · by_cases hil : (i : ℕ) = k + 1
          · have hi : i = Fin.last (k + 1) := Fin.ext hil
            subst hi; simp [mk]
          · dsimp only [mk]
            rw [if_neg hi0, if_neg hil]
            exact (hcond i (by omega) (by omega)).symm
      · rw [if_neg hcond, if_neg hcond, sub_self, abs_zero]
    · have hcond : ∀ j : Fin (k + 2), 0 < (j : ℕ) → (j : ℕ) < k + 1 → mk p j = c0 := by
        intro j hj1 hj2; dsimp only [mk]; rw [if_neg (by omega), if_neg (by omega)]
      have ha : mk p 0 = p.1 := by simp [mk]
      have hl : mk p (Fin.last (k + 1)) = p.2 := by simp [mk]
      rw [if_pos hcond, if_pos hcond, ha, hl]
  rw [hsum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hr : 0 ≤ (1 - 2 * δ) ^ (k + 1) := pow_nonneg (by linarith) _
  have h11 : ((1 + 1 * (1 - 2 * δ) ^ (k + 1)) / 2) * ((1 + 1 * (1 - 2 * δ) ^ (k + 1)) / 2) -
      ((1 + -1 * (1 - 2 * δ) ^ (k + 1)) / 2) * ((1 + -1 * (1 - 2 * δ) ^ (k + 1)) / 2) =
      (1 - 2 * δ) ^ (k + 1) := by ring
  have h00 : ((1 + -1 * (1 - 2 * δ) ^ (k + 1)) / 2) * ((1 + -1 * (1 - 2 * δ) ^ (k + 1)) / 2) -
      ((1 + 1 * (1 - 2 * δ) ^ (k + 1)) / 2) * ((1 + 1 * (1 - 2 * δ) ^ (k + 1)) / 2) =
      -((1 - 2 * δ) ^ (k + 1)) := by ring
  have h10 : ((1 + 1 * (1 - 2 * δ) ^ (k + 1)) / 2) * ((1 + -1 * (1 - 2 * δ) ^ (k + 1)) / 2) -
      ((1 + -1 * (1 - 2 * δ) ^ (k + 1)) / 2) * ((1 + 1 * (1 - 2 * δ) ^ (k + 1)) / 2) = 0 := by ring
  have h01 : ((1 + -1 * (1 - 2 * δ) ^ (k + 1)) / 2) * ((1 + 1 * (1 - 2 * δ) ^ (k + 1)) / 2) -
      ((1 + 1 * (1 - 2 * δ) ^ (k + 1)) / 2) * ((1 + -1 * (1 - 2 * δ) ^ (k + 1)) / 2) = 0 := by ring
  simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, h11, h00, h10, h01,
    abs_neg, abs_zero, abs_of_nonneg hr]
  ring

private lemma tendsto_const (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) (c0 : Bool) :
    Tendsto (OMA.S_arxiv_2010_01390.tv δ id (fun _ _ => c0)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have heq : (fun k : ℕ => OMA.S_arxiv_2010_01390.tv δ id (fun _ _ => c0) (k + 1)) =
      fun k : ℕ => (1 - 2 * δ) ^ (k + 1) := by
    funext k
    exact tv_const_eq δ h0 h1 c0 k
  rw [heq, tendsto_add_atTop_iff_nat 1]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

def H1 : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
    Tendsto (OMA.S_arxiv_2010_01390.tv δ id (fun a c => a && c)) atTop (𝓝 0) ∧
    Tendsto (OMA.S_arxiv_2010_01390.tv δ id (fun a c => a ^^ c)) atTop (𝓝 0) ∧
    Tendsto (OMA.S_arxiv_2010_01390.tv δ id (fun a _ => a)) atTop (𝓝 0) ∧
    Tendsto (OMA.S_arxiv_2010_01390.tv δ id (fun a _ => !a)) atTop (𝓝 0)

def H2 : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
    Tendsto (OMA.S_arxiv_2010_01390.tv δ id (fun a c => !(a && c))) atTop (𝓝 0) ∧
    Tendsto (OMA.S_arxiv_2010_01390.tv δ id (fun a c => a && !c)) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_01390.main := by
  intro h1 h2 δ h0 h1' f₂
  obtain ⟨hand, hxor, hdict, hantidict⟩ := h1 δ h0 h1'
  obtain ⟨hnand, himp⟩ := h2 δ h0 h1'
  cases h00 : f₂ false false <;> cases h01 : f₂ false true <;>
    cases h10 : f₂ true false <;> cases h11 : f₂ true true
  · have hf : f₂ = fun _ _ => false := by funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]; exact tendsto_const δ h0 h1' false
  · have hf : f₂ = fun a c => a && c := by funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]; exact hand
  · have hf : f₂ = fun a c => a && !c := by funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]; exact himp
  · have hf : f₂ = fun a _ => a := by funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]; exact hdict
  · have hf : f₂ = fun a c => (fun u v => u && !v) c a := by
      funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]
    have htv : OMA.S_arxiv_2010_01390.tv δ id (fun a c => (fun u v => u && !v) c a) =
        OMA.S_arxiv_2010_01390.tv δ id (fun u v => u && !v) := by
      funext k; exact tv_rev δ (fun u v => u && !v) k
    rw [htv]; exact himp
  · have hf : f₂ = fun a c => (fun u _ => u) c a := by
      funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]
    have htv : OMA.S_arxiv_2010_01390.tv δ id (fun a c => (fun u _ => u) c a) =
        OMA.S_arxiv_2010_01390.tv δ id (fun u _ => u) := by
      funext k; exact tv_rev δ (fun u _ => u) k
    rw [htv]; exact hdict
  · have hf : f₂ = fun a c => a ^^ c := by funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]; exact hxor
  · have hf : f₂ = fun a c => !((fun u v => u && v) (!a) (!c)) := by
      funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]
    have htv : OMA.S_arxiv_2010_01390.tv δ id (fun a c => !((fun u v => u && v) (!a) (!c))) =
        OMA.S_arxiv_2010_01390.tv δ id (fun u v => u && v) := by
      funext k; exact tv_dual δ (fun u v => u && v) k
    rw [htv]; exact hand
  · have hf : f₂ = fun a c => !((fun u v => !(u && v)) (!a) (!c)) := by
      funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]
    have htv : OMA.S_arxiv_2010_01390.tv δ id (fun a c => !((fun u v => !(u && v)) (!a) (!c))) =
        OMA.S_arxiv_2010_01390.tv δ id (fun u v => !(u && v)) := by
      funext k; exact tv_dual δ (fun u v => !(u && v)) k
    rw [htv]; exact hnand
  · have hf : f₂ = fun a c => !((fun u v => u ^^ v) (!a) (!c)) := by
      funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]
    have htv : OMA.S_arxiv_2010_01390.tv δ id (fun a c => !((fun u v => u ^^ v) (!a) (!c))) =
        OMA.S_arxiv_2010_01390.tv δ id (fun u v => u ^^ v) := by
      funext k; exact tv_dual δ (fun u v => u ^^ v) k
    rw [htv]; exact hxor
  · have hf : f₂ = fun a c => (fun u _ => !u) c a := by
      funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]
    have htv : OMA.S_arxiv_2010_01390.tv δ id (fun a c => (fun u _ => !u) c a) =
        OMA.S_arxiv_2010_01390.tv δ id (fun u _ => !u) := by
      funext k; exact tv_rev δ (fun u _ => !u) k
    rw [htv]; exact hantidict
  · have hf : f₂ = fun a c => !((fun u v => u && !v) (!a) (!c)) := by
      funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]
    have htv : OMA.S_arxiv_2010_01390.tv δ id (fun a c => !((fun u v => u && !v) (!a) (!c))) =
        OMA.S_arxiv_2010_01390.tv δ id (fun u v => u && !v) := by
      funext k; exact tv_dual δ (fun u v => u && !v) k
    rw [htv]; exact himp
  · have hf : f₂ = fun a _ => !a := by funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]; exact hantidict
  · have hf : f₂ = fun a c => !((fun u v => (fun p q => p && !q) v u) (!a) (!c)) := by
      funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]
    have htv : OMA.S_arxiv_2010_01390.tv δ id
          (fun a c => !((fun u v => (fun p q => p && !q) v u) (!a) (!c))) =
        OMA.S_arxiv_2010_01390.tv δ id (fun p q => p && !q) := by
      funext k
      rw [tv_dual δ (fun u v => (fun p q => p && !q) v u) k,
        tv_rev δ (fun p q => p && !q) k]
    rw [htv]; exact himp
  · have hf : f₂ = fun a c => !(a && c) := by funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]; exact hnand
  · have hf : f₂ = fun _ _ => true := by funext a c; cases a <;> cases c <;> simp [h00, h01, h10, h11]
    rw [hf]; exact tendsto_const δ h0 h1' true

end OMA.R_arxiv_2010_01390_R1
