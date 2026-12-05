import OMAStatements.S_mo_207918

-- Problem: mo-207918 (statement written in this run, statements/mo-207918.lean)
-- Credit: @julianibarz

namespace OMA.Disproof_mo_207918

open Pointwise

section Norm

variable {G : Type} [AddCommGroup G]

def takeFirst : ℕ → List (Option G) → List (Option G) × G
  | 0, w => (w, 0)
  | _ + 1, [] => ([], 0)
  | _ + 1, some g :: t => (some 0 :: t, g)
  | r + 1, none :: t =>
    let p := takeFirst r t
    (none :: p.1, p.2)

def consNorm (k : ℕ) : Option G → List (Option G) → List (Option G)
  | none, w => none :: w
  | some a, w =>
    let p := takeFirst k w
    some (a + p.2) :: p.1

def norm (k : ℕ) : List (Option G) → List (Option G)
  | [] => []
  | s :: t => consNorm k s (norm k t)

def skel (w : List (Option G)) : List Bool :=
  w.map Option.isSome

def reaches (k : ℕ) : ℕ → List Bool → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | r + 1, false :: s => reaches k r s
  | _ + 1, true :: s => reaches k k s

lemma takeFirst_nil (r : ℕ) : takeFirst (G := G) r [] = ([], 0) := by
  cases r <;> rfl

lemma takeFirst_skel (r : ℕ) (w : List (Option G)) :
    skel (takeFirst r w).1 = skel w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    cases w with
    | nil => rfl
    | cons s t =>
      cases s with
      | none =>
        change false :: skel (takeFirst r t).1 = false :: skel t
        rw [ih t]
      | some g =>
        rfl

lemma takeFirst_length (r : ℕ) (w : List (Option G)) :
    (takeFirst r w).1.length = w.length := by
  have h := congrArg List.length (takeFirst_skel (G := G) r w)
  simpa [skel] using h

lemma norm_skel (k : ℕ) (w : List (Option G)) :
    skel (norm k w) = skel w := by
  induction w with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | none =>
      change false :: skel (norm k t) = false :: skel t
      rw [ih]
    | some a =>
      change true :: skel (takeFirst k (norm k t)).1 = true :: skel t
      rw [takeFirst_skel, ih]

lemma norm_length (k : ℕ) (w : List (Option G)) :
    (norm k w).length = w.length := by
  have h := congrArg List.length (norm_skel (G := G) k w)
  simpa [skel] using h

lemma takeFirst_injective (r : ℕ) :
    Function.Injective (takeFirst (G := G) r) := by
  induction r with
  | zero =>
    intro w₁ w₂ h
    simpa [takeFirst] using h
  | succ r ih =>
    intro w₁ w₂ h
    cases w₁ with
    | nil =>
      cases w₂ with
      | nil => rfl
      | cons s₂ t₂ =>
        cases s₂ <;> simp [takeFirst] at h
    | cons s₁ t₁ =>
      cases w₂ with
      | nil =>
        cases s₁ <;> simp [takeFirst] at h
      | cons s₂ t₂ =>
        cases s₁ <;> cases s₂ <;> simp [takeFirst] at h
        · have ht : takeFirst r t₁ = takeFirst r t₂ := Prod.ext h.1 h.2
          rw [ih ht]
        · rw [h.1, h.2]

lemma consNorm_injective (k : ℕ) (s : Option G) :
    Function.Injective (consNorm (G := G) k s) := by
  cases s with
  | none =>
    intro w₁ w₂ h
    simpa [consNorm] using h
  | some a =>
    intro w₁ w₂ h
    simp [consNorm] at h
    exact takeFirst_injective k (Prod.ext h.2 h.1)

lemma takeFirst_eq_self_of_snd_eq_zero (r : ℕ) (w : List (Option G))
    (h : (takeFirst r w).2 = 0) : (takeFirst r w).1 = w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    cases w with
    | nil => rfl
    | cons s t =>
      cases s with
      | none =>
        simp [takeFirst] at h ⊢
        exact ih t h
      | some g =>
        simp [takeFirst] at h ⊢
        exact h.symm

lemma takeFirst_takeFirst (r : ℕ) (w : List (Option G)) :
    takeFirst r (takeFirst r w).1 = ((takeFirst r w).1, 0) := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    cases w with
    | nil => rfl
    | cons s t =>
      cases s with
      | none =>
        simp [takeFirst, ih t]
      | some g =>
        simp [takeFirst]

lemma norm_some_eq_self_iff (k : ℕ) (a : G) (t : List (Option G)) :
    norm k (some a :: t) = some a :: t ↔ norm k t = t ∧ (takeFirst k t).2 = 0 := by
  constructor
  · intro h
    simp [norm, consNorm] at h
    have h2 : (takeFirst k (norm k t)).2 = 0 := h.1
    have h1 : (takeFirst k (norm k t)).1 = norm k t :=
      takeFirst_eq_self_of_snd_eq_zero k (norm k t) h2
    have ht : norm k t = t := h1.symm.trans h.2
    refine ⟨ht, ?_⟩
    rw [← ht]
    exact h2
  · rintro ⟨ht, h2⟩
    have h1 : (takeFirst k t).1 = t := takeFirst_eq_self_of_snd_eq_zero k t h2
    simp [norm, consNorm, ht, h1, h2]

lemma norm_takeFirst_of_norm (k r : ℕ) (w : List (Option G)) (hw : norm k w = w) :
    norm k (takeFirst r w).1 = (takeFirst r w).1 := by
  induction r generalizing w with
  | zero => exact hw
  | succ r ih =>
    cases w with
    | nil => rfl
    | cons s t =>
      cases s with
      | none =>
        simp [norm, consNorm] at hw
        simp [takeFirst, norm, consNorm]
        exact ih t hw
      | some a =>
        have h := (norm_some_eq_self_iff k a t).mp hw
        simp [takeFirst]
        exact (norm_some_eq_self_iff k 0 t).mpr h

lemma norm_norm (k : ℕ) (w : List (Option G)) :
    norm k (norm k w) = norm k w := by
  induction w with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | none =>
      simp [norm, consNorm, ih]
    | some a =>
      simp only [norm, consNorm]
      have hw1 : norm k (takeFirst k (norm k t)).1 = (takeFirst k (norm k t)).1 :=
        norm_takeFirst_of_norm k k (norm k t) ih
      have hw2 : (takeFirst k (takeFirst k (norm k t)).1).2 = 0 := by
        rw [takeFirst_takeFirst]
      exact (norm_some_eq_self_iff k _ _).mpr ⟨hw1, hw2⟩

lemma norm_append_norm (k : ℕ) (u v : List (Option G)) :
    norm k (u ++ norm k v) = norm k (u ++ v) := by
  induction u with
  | nil => exact norm_norm k v
  | cons s t ih =>
    simp [norm, ih]

lemma consNorm_takeFirst_append (k r : ℕ) (w v : List (Option G)) :
    (takeFirst r (norm k ((takeFirst r w).1 ++ v))).1 = (takeFirst r (norm k (w ++ v))).1 ∧
    (takeFirst r w).2 + (takeFirst r (norm k ((takeFirst r w).1 ++ v))).2 =
      (takeFirst r (norm k (w ++ v))).2 := by
  induction r generalizing w with
  | zero =>
    simp [takeFirst]
  | succ r ih =>
    cases w with
    | nil =>
      simp [takeFirst]
    | cons s t =>
      cases s with
      | none =>
        have h := ih t
        refine ⟨?_, ?_⟩
        · change none :: (takeFirst r (norm k ((takeFirst r t).1 ++ v))).1 =
            none :: (takeFirst r (norm k (t ++ v))).1
          rw [h.1]
        · exact h.2
      | some g =>
        simp [takeFirst, norm, consNorm]

lemma norm_norm_append (k : ℕ) (u v : List (Option G)) :
    norm k (norm k u ++ v) = norm k (u ++ v) := by
  induction u with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | none =>
      simp [norm, consNorm, ih]
    | some a =>
      simp only [norm, consNorm, List.cons_append]
      rw [← ih]
      have h := consNorm_takeFirst_append k k (norm k t) v
      congr 1
      · rw [add_assoc, h.2]
      · exact h.1

lemma norm_left_cancel_step (k : ℕ) (s : Option G) (w₁ w₂ : List (Option G))
    (h : norm k (s :: w₁) = norm k (s :: w₂)) : norm k w₁ = norm k w₂ :=
  consNorm_injective k s h

lemma norm_left_cancel (k : ℕ) (u w₁ w₂ : List (Option G))
    (h : norm k (u ++ w₁) = norm k (u ++ w₂)) : norm k w₁ = norm k w₂ := by
  induction u with
  | nil => simpa using h
  | cons s t ih =>
    exact ih (norm_left_cancel_step k s _ _ h)

lemma takeFirst_append_none (r : ℕ) (w : List (Option G)) :
    takeFirst r (w ++ [none]) = ((takeFirst r w).1 ++ [none], (takeFirst r w).2) := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    cases w with
    | nil =>
      simp [takeFirst, takeFirst_nil]
    | cons s t =>
      cases s with
      | none =>
        simp [takeFirst, ih t]
      | some g =>
        simp [takeFirst]

lemma norm_append_none (k : ℕ) (w : List (Option G)) :
    norm k (w ++ [none]) = norm k w ++ [none] := by
  induction w with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | none =>
      simp [norm, consNorm, ih]
    | some a =>
      simp [norm, consNorm, ih, takeFirst_append_none]

lemma takeFirst_norm_append_some (k : ℕ) (c : G) (t : List (Option G)) (r : ℕ) :
    (takeFirst r (norm k (t ++ [some c]))).2 =
      (takeFirst r (norm k t)).2 + if reaches k r (skel t) then c else 0 := by
  induction t generalizing r with
  | nil =>
    cases r with
    | zero => simp [takeFirst, norm, reaches, skel]
    | succ r => simp [takeFirst, norm, consNorm, reaches, skel, takeFirst_nil]
  | cons s t ih =>
    cases r with
    | zero => simp [takeFirst, reaches]
    | succ r =>
      cases s with
      | none =>
        change (takeFirst r (norm k (t ++ [some c]))).2 =
          (takeFirst r (norm k t)).2 + if reaches k r (skel t) then c else 0
        exact ih r
      | some a =>
        change a + (takeFirst k (norm k (t ++ [some c]))).2 =
          (a + (takeFirst k (norm k t)).2) + if reaches k k (skel t) then c else 0
        rw [ih k, add_assoc]

lemma norm_right_cancel_some_of_norm (k : ℕ) (c : G) (w₁ w₂ : List (Option G))
    (hw₁ : norm k w₁ = w₁) (hw₂ : norm k w₂ = w₂)
    (h : norm k (w₁ ++ [some c]) = norm k (w₂ ++ [some c])) : w₁ = w₂ := by
  have hskel : skel w₁ = skel w₂ := by
    have hs := congrArg skel h
    rw [norm_skel, norm_skel] at hs
    simp only [skel, List.map_append] at hs
    exact List.append_cancel_right hs
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp [skel] at hskel
  | cons s₁ t₁ ih =>
    cases w₂ with
    | nil => simp [skel] at hskel
    | cons s₂ t₂ =>
      cases s₁ with
      | none =>
        cases s₂ with
        | none =>
          simp [norm, consNorm] at hw₁ hw₂ h
          have hskel' : skel t₁ = skel t₂ := (List.cons.inj hskel).2
          rw [ih t₂ hw₁ hw₂ h hskel']
        | some _ => simp [skel] at hskel
      | some a₁ =>
        cases s₂ with
        | none => simp [skel] at hskel
        | some a₂ =>
          have hskel' : skel t₁ = skel t₂ := (List.cons.inj hskel).2
          have ht₁ := (norm_some_eq_self_iff k a₁ t₁).mp hw₁
          have ht₂ := (norm_some_eq_self_iff k a₂ t₂).mp hw₂
          simp [norm, consNorm] at h
          have hg₁ : (takeFirst k (norm k (t₁ ++ [some c]))).2 =
              if reaches k k (skel t₁) then c else 0 := by
            rw [takeFirst_norm_append_some, ht₁.1, ht₁.2, zero_add]
          have hg₂ : (takeFirst k (norm k (t₂ ++ [some c]))).2 =
              if reaches k k (skel t₂) then c else 0 := by
            rw [takeFirst_norm_append_some, ht₂.1, ht₂.2, zero_add]
          have hg : (takeFirst k (norm k (t₁ ++ [some c]))).2 =
              (takeFirst k (norm k (t₂ ++ [some c]))).2 := by
            rw [hg₁, hg₂, hskel']
          have ha : a₁ = a₂ := by
            have h1 := h.1
            rw [hg] at h1
            exact add_right_cancel h1
          have htf : norm k (t₁ ++ [some c]) = norm k (t₂ ++ [some c]) :=
            takeFirst_injective k (Prod.ext h.2 hg)
          rw [ha, ih t₂ ht₁.1 ht₂.1 htf hskel']

lemma norm_right_cancel_step (k : ℕ) (s : Option G) (w₁ w₂ : List (Option G))
    (h : norm k (w₁ ++ [s]) = norm k (w₂ ++ [s])) : norm k w₁ = norm k w₂ := by
  cases s with
  | none =>
    simp [norm_append_none] at h
    exact h
  | some c =>
    rw [← norm_norm_append k w₁ [some c], ← norm_norm_append k w₂ [some c]] at h
    exact norm_right_cancel_some_of_norm k c _ _ (norm_norm k w₁) (norm_norm k w₂) h

lemma norm_right_cancel (k : ℕ) (u w₁ w₂ : List (Option G))
    (h : norm k (w₁ ++ u) = norm k (w₂ ++ u)) : norm k w₁ = norm k w₂ := by
  induction u using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton u s ih =>
    rw [← List.append_assoc, ← List.append_assoc] at h
    exact ih (norm_right_cancel_step k s _ _ h)

end Norm

structure NormWord (k : ℕ) (G : Type) [AddCommGroup G] where
  val : List (Option G)
  isNorm : norm k val = val

namespace NormWord

variable {k : ℕ} {G : Type} [AddCommGroup G]

lemma ext {x y : NormWord k G} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : Mul (NormWord k G) where
  mul x y := ⟨norm k (x.val ++ y.val), norm_norm k _⟩

instance : Semigroup (NormWord k G) where
  mul_assoc x y z := by
    apply ext
    change norm k (norm k (x.val ++ y.val) ++ z.val) =
      norm k (x.val ++ norm k (y.val ++ z.val))
    rw [norm_norm_append, norm_append_norm, List.append_assoc]

instance : IsCancelMul (NormWord k G) where
  mul_left_cancel x y z h := by
    apply ext
    have hv : norm k (x.val ++ y.val) = norm k (x.val ++ z.val) := congrArg val h
    have hc := norm_left_cancel k x.val y.val z.val hv
    rwa [y.isNorm, z.isNorm] at hc
  mul_right_cancel x y z h := by
    apply ext
    have hv : norm k (y.val ++ x.val) = norm k (z.val ++ x.val) := congrArg val h
    have hc := norm_right_cancel k x.val y.val z.val hv
    rwa [y.isNorm, z.isNorm] at hc

def genX (k : ℕ) (G : Type) [AddCommGroup G] : NormWord k G :=
  ⟨[none], rfl⟩

def genB (k : ℕ) {G : Type} [AddCommGroup G] (a : G) : NormWord k G :=
  ⟨[some a], by simp [norm, consNorm, takeFirst_nil]⟩

def genSet (k : ℕ) (G : Type) [AddCommGroup G] : Set (NormWord k G) :=
  {genX k G} ∪ Set.range (genB k (G := G))

lemma prodSet_length {r : ℕ} {w : NormWord k G}
    (hw : w ∈ OMA.S_mo_207918.prodSet (genSet k G) r) : w.val.length = r + 1 := by
  induction r generalizing w with
  | zero =>
    rcases hw with rfl | ⟨a, rfl⟩ <;> rfl
  | succ r ih =>
    rcases Set.mem_mul.mp hw with ⟨u, hu, v, hv, rfl⟩
    change (norm k (u.val ++ v.val)).length = r + 2
    rw [norm_length, List.length_append, ih hu]
    rcases hv with rfl | ⟨a, rfl⟩ <;> simp [genX, genB]

lemma all_zero_of_takeFirst_zero (r : ℕ) (t : List (Option G))
    (ht : norm k t = t) (hlen : t.length ≤ r) (hr : r ≤ k)
    (h0 : (takeFirst r t).2 = 0) :
    ∀ x ∈ t, x = none ∨ x = some 0 := by
  induction t generalizing r with
  | nil =>
    intro x hx; cases hx
  | cons s t ih =>
    cases r with
    | zero => simp at hlen
    | succ r =>
      cases s with
      | none =>
        simp [norm, consNorm] at ht
        simp [takeFirst] at h0
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact ih r ht (Nat.le_of_succ_le_succ hlen) (Nat.le_of_succ_le hr) h0 x hx
      | some b =>
        simp [takeFirst] at h0
        subst h0
        have hst := (norm_some_eq_self_iff k 0 t).mp ht
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr rfl
        · have hlen' : t.length ≤ k := le_trans (Nat.le_of_succ_le_succ hlen) (Nat.le_of_succ_le hr)
          exact ih k hst.1 hlen' le_rfl hst.2 x hx

def firstVal : List (Option G) → G
  | [] => 0
  | none :: t => firstVal t
  | some a :: _ => a

lemma eq_of_skel_all_zero {t₁ t₂ : List (Option G)}
    (hskel : skel t₁ = skel t₂)
    (hz₁ : ∀ x ∈ t₁, x = none ∨ x = some 0)
    (hz₂ : ∀ x ∈ t₂, x = none ∨ x = some 0) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | nil =>
    cases t₂ with
    | nil => rfl
    | cons _ _ => simp [skel] at hskel
  | cons u₁ r₁ ih =>
    cases t₂ with
    | nil => simp [skel] at hskel
    | cons u₂ r₂ =>
      have hhead : u₁.isSome = u₂.isSome := (List.cons.inj hskel).1
      have htail : skel r₁ = skel r₂ := (List.cons.inj hskel).2
      have hu₁ := hz₁ u₁ List.mem_cons_self
      have hu₂ := hz₂ u₂ List.mem_cons_self
      have hu : u₁ = u₂ := by
        rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;> simp at hhead ⊢
      rw [hu]
      congr 1
      exact ih htail
        (fun x hx => hz₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx => hz₂ x (List.mem_cons_of_mem _ hx))

lemma eq_of_skel_firstVal_short {w₁ w₂ : List (Option G)}
    (hw₁ : norm k w₁ = w₁) (hw₂ : norm k w₂ = w₂)
    (hlen₁ : w₁.length ≤ k) (hlen₂ : w₂.length ≤ k)
    (hskel : skel w₁ = skel w₂) (hval : firstVal w₁ = firstVal w₂) :
    w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp [skel] at hskel
  | cons s₁ t₁ ih =>
    cases w₂ with
    | nil => simp [skel] at hskel
    | cons s₂ t₂ =>
      cases s₁ with
      | none =>
        cases s₂ with
        | none =>
          simp [norm, consNorm] at hw₁ hw₂
          have hskel' : skel t₁ = skel t₂ := (List.cons.inj hskel).2
          simp [firstVal] at hval
          have h1 : t₁.length ≤ k := Nat.le_of_succ_le hlen₁
          have h2 : t₂.length ≤ k := Nat.le_of_succ_le hlen₂
          rw [ih hw₁ hw₂ h1 h2 hskel' hval]
        | some _ => simp [skel] at hskel
      | some a₁ =>
        cases s₂ with
        | none => simp [skel] at hskel
        | some a₂ =>
          simp [firstVal] at hval
          subst hval
          have hskel' : skel t₁ = skel t₂ := (List.cons.inj hskel).2
          have ht₁ := (norm_some_eq_self_iff k a₁ t₁).mp hw₁
          have ht₂ := (norm_some_eq_self_iff k a₁ t₂).mp hw₂
          have hz₁ := all_zero_of_takeFirst_zero (k := k) k t₁ ht₁.1 (Nat.le_of_succ_le hlen₁) le_rfl ht₁.2
          have hz₂ := all_zero_of_takeFirst_zero (k := k) k t₂ ht₂.1 (Nat.le_of_succ_le hlen₂) le_rfl ht₂.2
          rw [eq_of_skel_all_zero hskel' hz₁ hz₂]

lemma takeFirst_replicate_none (r : ℕ) (t : List (Option G)) :
    takeFirst r (List.replicate r none ++ t) = (List.replicate r none ++ t, 0) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [List.replicate_succ, takeFirst, ih]

lemma norm_replicate_none_append (k r : ℕ) (t : List (Option G)) :
    norm k (List.replicate r none ++ t) = List.replicate r none ++ norm k t := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [List.replicate_succ, norm, consNorm, ih]

lemma norm_pair_word (k : ℕ) (a b : G) :
    norm k (some a :: (List.replicate k none ++ [some b])) =
      some a :: (List.replicate k none ++ [some b]) := by
  have hb : norm k [some b] = [some b] := by simp [norm, consNorm, takeFirst_nil]
  rw [norm, consNorm, norm_replicate_none_append, hb, takeFirst_replicate_none, add_zero]

def mulGenX (k : ℕ) (G : Type) [AddCommGroup G] : ℕ → NormWord k G → NormWord k G
  | 0, x => x
  | r + 1, x => mulGenX k G r x * genX k G

lemma mulGenX_val (k r : ℕ) (x : NormWord k G) :
    (mulGenX k G r x).val = norm k (x.val ++ List.replicate r none) := by
  induction r with
  | zero =>
    simpa [mulGenX] using x.isNorm.symm
  | succ r ih =>
    change norm k ((mulGenX k G r x).val ++ [none]) = norm k (x.val ++ List.replicate (r + 1) none)
    rw [ih, norm_norm_append, List.append_assoc, List.replicate_succ']

lemma mulGenX_mem_prodSet (k r : ℕ) (x : NormWord k G) (hx : x ∈ genSet k G) :
    mulGenX k G r x ∈ OMA.S_mo_207918.prodSet (genSet k G) r := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    exact Set.mul_mem_mul ih (Or.inl rfl)

def pairElem (k : ℕ) {G : Type} [AddCommGroup G] (p : G × G) : NormWord k G :=
  mulGenX k G k (genB k p.1) * genB k p.2

lemma pairElem_val (k : ℕ) (p : G × G) :
    (pairElem k p).val = some p.1 :: (List.replicate k none ++ [some p.2]) := by
  change norm k ((mulGenX k G k (genB k p.1)).val ++ [some p.2]) = _
  rw [mulGenX_val, norm_norm_append]
  simpa [genB] using norm_pair_word k p.1 p.2

lemma pairElem_injective (k : ℕ) :
    Function.Injective (pairElem k (G := G)) := by
  intro p₁ p₂ h
  have hv := congrArg val h
  rw [pairElem_val, pairElem_val] at hv
  have h1 : p₁.1 = p₂.1 := by
    have := List.cons.inj hv
    exact Option.some.inj this.1
  have h2 : p₁.2 = p₂.2 := by
    have := (List.cons.inj hv).2
    have := List.append_cancel_left this
    exact Option.some.inj (List.cons.inj this).1
  exact Prod.ext h1 h2

lemma pairElem_mem_prodSet (k : ℕ) (p : G × G) :
    pairElem k p ∈ OMA.S_mo_207918.prodSet (genSet k G) (k + 1) := by
  exact Set.mul_mem_mul (mulGenX_mem_prodSet k k (genB k p.1) (Or.inr ⟨p.1, rfl⟩))
    (Or.inr ⟨p.2, rfl⟩)

lemma genSet_finite [Finite G] (k : ℕ) : (genSet k G).Finite :=
  (Set.finite_singleton _).union (Set.finite_range _)

lemma genSet_nonempty (k : ℕ) : (genSet k G).Nonempty :=
  ⟨genX k G, Or.inl rfl⟩

lemma genB_injective (k : ℕ) : Function.Injective (genB k (G := G)) := by
  intro a b h
  have hv := congrArg val h
  simpa [genB] using hv

lemma genX_not_mem_range_genB (k : ℕ) : genX k G ∉ Set.range (genB k (G := G)) := by
  rintro ⟨a, ha⟩
  have hv := congrArg val ha
  simp [genX, genB] at hv

lemma genSet_ncard [Fintype G] (k : ℕ) : (genSet k G).ncard = Fintype.card G + 1 := by
  unfold genSet
  rw [Set.singleton_union, Set.ncard_insert_of_notMem (genX_not_mem_range_genB k) (Set.finite_range _)]
  rw [Set.ncard_range_of_injective (genB_injective k), Nat.card_eq_fintype_card]

lemma prodSet_k_ncard_le [Fintype G] {k : ℕ} (hk : 1 ≤ k) :
    (OMA.S_mo_207918.prodSet (genSet k G) (k - 1)).ncard ≤ 2 ^ k * Fintype.card G := by
  let S_k := OMA.S_mo_207918.prodSet (genSet k G) (k - 1)
  have hfin : S_k.Finite := by
    have hrec : ∀ r, (OMA.S_mo_207918.prodSet (genSet k G) r).Finite := by
      intro r
      induction r with
      | zero => exact genSet_finite k
      | succ r ih => exact ih.mul (genSet_finite k)
    exact hrec (k - 1)
  let f : S_k → (Fin k → Bool) × G := fun w =>
    (fun i => (w.1.val.get ⟨i.1, by
      have hlen := prodSet_length w.2
      omega⟩).isSome,
     firstVal w.1.val)
  have hf : Function.Injective f := by
    intro w₁ w₂ heq
    apply Subtype.ext
    apply ext
    have hlen₁ : w₁.1.val.length = k := by
      have h := prodSet_length w₁.2; omega
    have hlen₂ : w₂.1.val.length = k := by
      have h := prodSet_length w₂.2; omega
    have hskel : skel w₁.1.val = skel w₂.1.val := by
      apply List.ext_getElem
      · simp [skel, hlen₁, hlen₂]
      · intro i hi₁ hi₂
        have hi : i < k := by simpa [skel, hlen₁] using hi₁
        have hf1 := congrFun (congrArg Prod.fst heq) ⟨i, hi⟩
        simpa [f, skel] using hf1
    have hval : firstVal w₁.1.val = firstVal w₂.1.val := congrArg Prod.snd heq
    exact eq_of_skel_firstVal_short w₁.1.isNorm w₂.1.isNorm
      (le_of_eq hlen₁) (le_of_eq hlen₂) hskel hval
  let : Fintype S_k := hfin.fintype
  have hcard : Fintype.card S_k ≤ Fintype.card ((Fin k → Bool) × G) :=
    Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have hnc : S_k.ncard = Fintype.card S_k := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rwa [← hnc] at hcard

lemma prodSet_k_add_one_ncard_ge [Fintype G] (k : ℕ) :
    (Fintype.card G) ^ 2 ≤ (OMA.S_mo_207918.prodSet (genSet k G) (k + 1)).ncard := by
  have hfin : (OMA.S_mo_207918.prodSet (genSet k G) (k + 1)).Finite := by
    have hrec : ∀ r, (OMA.S_mo_207918.prodSet (genSet k G) r).Finite := by
      intro r
      induction r with
      | zero => exact genSet_finite k
      | succ r ih => exact ih.mul (genSet_finite k)
    exact hrec (k + 1)
  have hsub : Set.range (pairElem k (G := G)) ⊆
      OMA.S_mo_207918.prodSet (genSet k G) (k + 1) := by
    rintro _ ⟨p, rfl⟩
    exact pairElem_mem_prodSet k p
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_range_of_injective (pairElem_injective k), Nat.card_eq_fintype_card,
    Fintype.card_prod, ← sq] at hle
  exact hle

end NormWord

end OMA.Disproof_mo_207918

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207918.main) := by
  rintro ⟨k, c, hk, hmain⟩
  let B : ℕ := 2 ^ (k * c * (k + 2))
  let m : ℕ := 2 * B
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by norm_num)
  have hm : 0 < m := by omega
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hineq := hmain (OMA.Disproof_mo_207918.NormWord k (ZMod m))
    (OMA.Disproof_mo_207918.NormWord.genSet k (ZMod m))
    (OMA.Disproof_mo_207918.NormWord.genSet_finite k)
    (OMA.Disproof_mo_207918.NormWord.genSet_nonempty k)
    (k + 2) (by omega)
  have hA : (OMA.Disproof_mo_207918.NormWord.genSet k (ZMod m)).ncard = m + 1 := by
    rw [OMA.Disproof_mo_207918.NormWord.genSet_ncard, ZMod.card]
  have hAk : (OMA.S_mo_207918.prodSet (OMA.Disproof_mo_207918.NormWord.genSet k (ZMod m)) (k - 1)).ncard
      ≤ 2 ^ k * (m + 1) := by
    have h := OMA.Disproof_mo_207918.NormWord.prodSet_k_ncard_le (G := ZMod m) hk
    rw [ZMod.card] at h
    exact le_trans h (Nat.mul_le_mul_left _ (Nat.le_succ m))
  have hAn : m ^ 2 ≤
      (OMA.S_mo_207918.prodSet (OMA.Disproof_mo_207918.NormWord.genSet k (ZMod m)) (k + 1)).ncard := by
    have h := OMA.Disproof_mo_207918.NormWord.prodSet_k_add_one_ncard_ge (G := ZMod m) k
    rwa [ZMod.card] at h
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub, hA] at hineq
  have h1 : m ^ 2 * (m + 1) ^ (c * (k + 2)) ≤ (2 ^ k * (m + 1)) ^ (c * (k + 2)) * (m + 1) := by
    calc m ^ 2 * (m + 1) ^ (c * (k + 2))
        ≤ (OMA.S_mo_207918.prodSet (OMA.Disproof_mo_207918.NormWord.genSet k (ZMod m)) (k + 1)).ncard
            * (m + 1) ^ (c * (k + 2)) := Nat.mul_le_mul_right _ hAn
      _ ≤ (OMA.S_mo_207918.prodSet (OMA.Disproof_mo_207918.NormWord.genSet k (ZMod m)) (k - 1)).ncard
            ^ (c * (k + 2)) * (m + 1) := hineq
      _ ≤ (2 ^ k * (m + 1)) ^ (c * (k + 2)) * (m + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hAk _)
  have hrhs : (2 ^ k * (m + 1)) ^ (c * (k + 2)) * (m + 1) =
      (B * (m + 1)) * (m + 1) ^ (c * (k + 2)) := by
    rw [mul_pow, ← pow_mul]
    have hpow : 2 ^ (k * (c * (k + 2))) = B := by dsimp [B]; rw [mul_assoc]
    rw [hpow]
    ring
  rw [hrhs] at h1
  have h2 : m ^ 2 ≤ B * (m + 1) :=
    Nat.le_of_mul_le_mul_right h1 (Nat.pos_of_ne_zero (by positivity))
  have h3 : m ^ 2 = 4 * B * B := by dsimp [m]; ring
  have h4 : B * (m + 1) = 2 * B * B + B := by dsimp [m]; ring
  rw [h3, h4] at h2
  nlinarith
