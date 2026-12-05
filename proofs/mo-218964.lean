import OMAStatements.S_mo_218964

universe u

namespace ZetaAux

open OMA.S_mo_218964

section
variable {A : Type u}

def blk (n : ℕ) (d : A) (i : ℕ) (w : List A) : Fin n → A := fun j => w.getD (i + j) d

def red (n : ℕ) (f : (Fin n → A) → A) (d : A) (i : ℕ) (w : List A) : List A :=
  w.take i ++ f (blk n d i w) :: w.drop (i + n)

lemma red_length (n : ℕ) (f : (Fin n → A) → A) (d : A) (i : ℕ) (w : List A)
    (h : i + n ≤ w.length) : (red n f d i w).length = w.length + 1 - n := by
  simp [red]
  omega

def ev (n : ℕ) (f : (Fin n → A) → A) (d : A) (hn : 2 ≤ n) (w : List A) : A :=
  if _h : n ≤ w.length then ev n f d hn (red n f d 0 w) else w.headD d
termination_by w.length
decreasing_by
  simp only [red, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

lemma ev_of_le (n : ℕ) (f : (Fin n → A) → A) (d : A) (hn : 2 ≤ n) (w : List A)
    (h : n ≤ w.length) : ev n f d hn w = ev n f d hn (red n f d 0 w) := by
  conv_lhs => rw [ev]
  rw [dif_pos h]

lemma ev_single (n : ℕ) (f : (Fin n → A) → A) (d : A) (hn : 2 ≤ n) (a : A) :
    ev n f d hn [a] = a := by
  rw [ev, dif_neg (by simp; omega)]
  rfl

lemma get_red (n : ℕ) (f : (Fin n → A) → A) (d : A) (i : ℕ) (w : List A)
    (hi : i + n ≤ w.length) (k : ℕ) :
    (red n f d i w)[k]? = if k < i then w[k]? else if k = i then some (f (blk n d i w))
      else w[k + n - 1]? := by
  unfold red
  have ht : (w.take i).length = i := by simp; omega
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by omega), List.getElem?_take]
    simp [h1]
  · subst h2
    rw [List.getElem?_append_right (by omega), ht]
    simp
  · rw [List.getElem?_append_right (by omega), ht, List.getElem?_cons]
    rw [if_neg (by omega), List.getElem?_drop]
    congr 1
    omega

lemma getD_eq (w : List A) (d : A) (k : ℕ) : w.getD k d = (w[k]?).getD d := by
  simp [List.getD_eq_getElem?_getD]

lemma blk_red_low (n : ℕ) (f : (Fin n → A) → A) (d : A) (i : ℕ) (w : List A)
    (hi : i + n ≤ w.length) (hin : n ≤ i) : blk n d 0 (red n f d i w) = blk n d 0 w := by
  funext l
  have := l.isLt
  simp only [blk, getD_eq]
  rw [get_red n f d i w hi, if_pos (by omega)]

lemma blk_red0_high (n : ℕ) (f : (Fin n → A) → A) (d : A) (j : ℕ) (w : List A)
    (hw : n ≤ w.length) (hj : 1 ≤ j) :
    blk n d j (red n f d 0 w) = blk n d (j + n - 1) w := by
  funext l
  simp only [blk, getD_eq]
  rw [get_red n f d 0 w (by omega), if_neg (by omega), if_neg (by omega)]
  congr 2
  omega

lemma red_comm (n : ℕ) (f : (Fin n → A) → A) (d : A) (hn : 2 ≤ n) (i : ℕ) (w : List A)
    (hi : i + n ≤ w.length) (hin : n ≤ i) :
    red n f d 0 (red n f d i w) = red n f d (i - (n - 1)) (red n f d 0 w) := by
  have l1 := red_length n f d i w hi
  have l0 := red_length n f d 0 w (by omega)
  apply List.ext_getElem?
  intro k
  rw [get_red n f d 0 (red n f d i w) (by omega),
    get_red n f d (i - (n - 1)) (red n f d 0 w) (by omega),
    blk_red_low n f d i w hi hin, blk_red0_high n f d _ w (by omega) (by omega)]
  have e : i - (n - 1) + n - 1 = i := by omega
  rw [e]
  by_cases hk0 : k = 0
  · subst hk0
    rw [if_neg (by omega), if_pos rfl, if_pos (by omega), get_red n f d 0 w (by omega),
      if_neg (by omega), if_pos rfl]
  · rw [if_neg (by omega), if_neg hk0, get_red n f d i w hi]
    by_cases hk1 : k < i - (n - 1)
    · rw [if_pos (by omega), if_pos hk1, get_red n f d 0 w (by omega), if_neg (by omega),
        if_neg hk0]
    · by_cases hk2 : k = i - (n - 1)
      · rw [if_neg (by omega), if_pos (by omega), if_neg hk1, if_pos hk2]
      · rw [if_neg (by omega), if_neg (by omega), if_neg hk1, if_neg hk2,
          get_red n f d 0 w (by omega), if_neg (by omega), if_neg (by omega)]

lemma blk_red_eq_replace (n : ℕ) (f : (Fin n → A) → A) (d : A) (j : ℕ) (w : List A)
    (hw : 2 * n - 1 ≤ w.length) (hj : j < n) :
    blk n d 0 (red n f d j w) =
      replaceBlock n j (fun k : Fin (2 * n - 1) => w.getD k d)
        (f (block n j (fun k : Fin (2 * n - 1) => w.getD k d) hj)) := by
  funext l
  have := l.isLt
  simp only [blk, replaceBlock, getD_eq, zero_add]
  rw [get_red n f d j w (by omega)]
  split_ifs with h1 h2
  · rfl
  · simp only [Option.getD_some]
    congr 1
  · rfl

lemma red_assoc (n : ℕ) (f : (Fin n → A) → A) (d : A) (hn : 2 ≤ n) (hf : IsNarySemigroup n f)
    (i : ℕ) (w : List A) (hw : 2 * n - 1 ≤ w.length) (hi : i < n) :
    red n f d 0 (red n f d i w) = red n f d 0 (red n f d 0 w) := by
  have l1 := red_length n f d i w (by omega)
  have l0 := red_length n f d 0 w (by omega)
  apply List.ext_getElem?
  intro k
  rw [get_red n f d 0 (red n f d i w) (by omega), get_red n f d 0 (red n f d 0 w) (by omega)]
  have hk : ¬ k < 0 := by omega
  rw [if_neg hk, if_neg hk]
  by_cases hk0 : k = 0
  · rw [if_pos hk0, if_pos hk0, blk_red_eq_replace n f d i w hw hi,
      blk_red_eq_replace n f d 0 w hw (by omega), hf]
  · rw [if_neg hk0, if_neg hk0, get_red n f d i w (by omega), get_red n f d 0 w (by omega),
      if_neg (show ¬ (k + n - 1 < i) by omega), if_neg (show ¬ (k + n - 1 = i) by omega),
      if_neg (show ¬ (k + n - 1 < 0) by omega), if_neg (show ¬ (k + n - 1 = 0) by omega)]

lemma long_enough (n : ℕ) (hn : 2 ≤ n) (L : ℕ) (hmod : L % (n - 1) = 1 % (n - 1))
    (hL : n + 1 ≤ L) : 2 * n - 1 ≤ L := by
  by_contra hcon
  have h1 := Nat.mod_eq_sub_mod (show n - 1 ≤ L by omega)
  have h2 : 1 % (n - 1) = 1 ∨ n - 1 = 1 := by
    rcases (show n - 1 = 1 ∨ 2 ≤ n - 1 by omega) with h | h
    · right; exact h
    · left; exact Nat.mod_eq_of_lt (by omega)
  rcases (show L - (n - 1) < n - 1 ∨ L - (n - 1) = n - 1 by omega) with h | h
  · rw [Nat.mod_eq_of_lt h] at h1
    rcases h2 with h2 | h2
    · omega
    · rw [h2] at hmod h1; simp at hmod h1; omega
  · rw [h, Nat.mod_self] at h1
    rcases h2 with h2 | h2
    · omega
    · omega

lemma ev_red (n : ℕ) (f : (Fin n → A) → A) (d : A) (hn : 2 ≤ n) (hf : IsNarySemigroup n f) :
    ∀ (L : ℕ) (w : List A), w.length = L → w.length % (n - 1) = 1 % (n - 1) →
      ∀ i, i + n ≤ w.length → ev n f d hn (red n f d i w) = ev n f d hn w := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro w hL hmod i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [ev_of_le n f d hn w (by omega)]
  by_cases hin : n ≤ i
  · have l1 := red_length n f d i w hi
    have l0 := red_length n f d 0 w (by omega)
    rw [ev_of_le n f d hn (red n f d i w) (by omega), red_comm n f d hn i w hi hin,
      ev_of_le n f d hn w (by omega)]
    have hmod0 : (red n f d 0 w).length % (n - 1) = 1 % (n - 1) := by
      rw [l0, ← hmod]
      have : w.length + 1 - n = w.length - (n - 1) := by omega
      rw [this, ← Nat.mod_eq_sub_mod (by omega)]
    exact ih _ (by omega) (red n f d 0 w) rfl hmod0 _ (by omega)
  · have hw := long_enough n hn w.length hmod (by omega)
    have l1 := red_length n f d i w hi
    have l0 := red_length n f d 0 w (by omega)
    rw [ev_of_le n f d hn (red n f d i w) (by omega), red_assoc n f d hn hf i w hw (by omega),
      ← ev_of_le n f d hn (red n f d 0 w) (by omega), ← ev_of_le n f d hn w (by omega)]

lemma red_ctx (n : ℕ) (f : (Fin n → A) → A) (d : A) (u v : List A) (x : Fin n → A) :
    red n f d u.length (u ++ List.ofFn x ++ v) = u ++ f x :: v := by
  have hb : blk n d u.length (u ++ List.ofFn x ++ v) = x := by
    funext l
    simp only [blk, getD_eq]
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp)]
    simp
  unfold red
  rw [hb]
  simp

lemma ev_ctx (n : ℕ) (f : (Fin n → A) → A) (d : A) (hn : 2 ≤ n) (hf : IsNarySemigroup n f)
    (u v : List A) (x : Fin n → A)
    (hmod : (u.length + n + v.length) % (n - 1) = 1 % (n - 1)) :
    ev n f d hn (u ++ List.ofFn x ++ v) = ev n f d hn (u ++ f x :: v) := by
  rw [← red_ctx n f d u v x]
  refine (ev_red n f d hn hf _ _ rfl ?_ _ ?_).symm
  · simpa [Nat.add_assoc] using hmod
  · simp

def toL (w : FreeSemigroup A) : List A := w.head :: w.tail

lemma toL_mul (w z : FreeSemigroup A) : toL (w * z) = toL w ++ toL z := by
  simp [toL, FreeSemigroup.head_mul, FreeSemigroup.tail_mul]

lemma mod_ctx {m a b : ℕ} (h : a % m = b % m) (p q : ℕ) : (p + a + q) % m = (p + b + q) % m :=
  Nat.ModEq.add_right q (Nat.ModEq.add_left p h)

def cg (n : ℕ) (f : (Fin n → A) → A) (d : A) (hn : 2 ≤ n) : Con (FreeSemigroup A) where
  r w z := (toL w).length % (n - 1) = (toL z).length % (n - 1) ∧
    ∀ u v : List A, (u.length + (toL w).length + v.length) % (n - 1) = 1 % (n - 1) →
      ev n f d hn (u ++ toL w ++ v) = ev n f d hn (u ++ toL z ++ v)
  iseqv := by
    refine ⟨fun w => ⟨rfl, fun u v _ => rfl⟩, fun {w z} h => ⟨h.1.symm, fun u v hm => ?_⟩,
      fun {w z y} h1 h2 => ⟨h1.1.trans h2.1, fun u v hm => ?_⟩⟩
    · refine (h.2 u v ?_).symm
      rw [mod_ctx h.1 u.length v.length]
      exact hm
    · rw [h1.2 u v hm]
      refine h2.2 u v ?_
      rw [← mod_ctx h1.1 u.length v.length]
      exact hm
  mul' := by
    intro w x y z h1 h2
    simp only [toL_mul, List.length_append]
    refine ⟨Nat.ModEq.add h1.1 h2.1, fun u v hm => ?_⟩
    have e1 : u ++ (toL w ++ toL y) ++ v = u ++ toL w ++ (toL y ++ v) := by simp
    have e2 : u ++ toL x ++ (toL y ++ v) = (u ++ toL x) ++ toL y ++ v := by simp
    have e3 : (u ++ toL x) ++ toL z ++ v = u ++ (toL x ++ toL z) ++ v := by simp
    rw [e1, h1.2 u (toL y ++ v) ?_, e2, h2.2 (u ++ toL x) v ?_, e3]
    · have := mod_ctx h1.1 u.length ((toL y).length + v.length)
      have e4 : u.length + (toL w).length + ((toL y).length + v.length) =
          u.length + ((toL w).length + (toL y).length) + v.length := by omega
      have e5 : u.length + (toL x).length + ((toL y).length + v.length) =
          (u ++ toL x).length + (toL y).length + v.length := by simp; omega
      rw [← e5, ← this, e4]
      exact hm
    · simp only [List.length_append]
      have e4 : u.length + (toL w).length + ((toL y).length + v.length) =
          u.length + ((toL w).length + (toL y).length) + v.length := by omega
      rw [e4]
      exact hm

lemma cg_iff (n : ℕ) (f : (Fin n → A) → A) (d : A) (hn : 2 ≤ n) (w z : FreeSemigroup A) :
    cg n f d hn w z ↔ ((toL w).length % (n - 1) = (toL z).length % (n - 1) ∧
    ∀ u v : List A, (u.length + (toL w).length + v.length) % (n - 1) = 1 % (n - 1) →
      ev n f d hn (u ++ toL w ++ v) = ev n f d hn (u ++ toL z ++ v)) := Iff.rfl

lemma foldl_eq (n : ℕ) (f : (Fin n → A) → A) (d : A) (hn : 2 ≤ n) (l : List A) :
    ∀ z : FreeSemigroup A,
      (l.map (fun a => ((FreeSemigroup.of a : FreeSemigroup A) : (cg n f d hn).Quotient))).foldl
        (· * ·) (z : (cg n f d hn).Quotient) =
        ((⟨z.head, z.tail ++ l⟩ : FreeSemigroup A) : (cg n f d hn).Quotient) := by
  induction l with
  | nil => intro z; simp
  | cons b l ih =>
    intro z
    simp only [List.map_cons, List.foldl_cons]
    rw [← Con.coe_mul, ih]
    simp [FreeSemigroup.of]

end

end ZetaAux

open ZetaAux in
theorem OMA.solution : type_of% @OMA.S_mo_218964.main := by
  intro n hn A f hf
  rcases isEmpty_or_nonempty A with hA | hA
  · exact ⟨PUnit, inferInstance, fun a => isEmptyElim a, fun a => isEmptyElim a,
      fun x => isEmptyElim (x ⟨0, by omega⟩)⟩
  obtain ⟨d⟩ := hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨(cg (m + 1) f d hn).Quotient, inferInstance,
    fun a => ((FreeSemigroup.of a : FreeSemigroup A) : (cg (m + 1) f d hn).Quotient), ?_, ?_⟩
  · intro a b hab
    have h1 := ((cg_iff _ _ _ _ _ _).1 ((Con.eq _).1 hab)).2 [] [] (by simp [toL, FreeSemigroup.of])
    simpa [toL, FreeSemigroup.of, ev_single] using h1
  · intro x
    rw [foldl_eq (m + 1) f d hn _ (FreeSemigroup.of (x ⟨0, by omega⟩))]
    apply (Con.eq _).2
    have ht : toL (⟨(FreeSemigroup.of (x ⟨0, by omega⟩)).head,
        (FreeSemigroup.of (x ⟨0, by omega⟩)).tail ++ (List.ofFn x).tail⟩ : FreeSemigroup A) =
        List.ofFn x := by
      simp [toL, FreeSemigroup.of, List.ofFn_succ]
    have hs : toL (FreeSemigroup.of (f x)) = [f x] := rfl
    rw [cg_iff, ht, hs]
    refine ⟨by simp, fun u v hm => ?_⟩
    have := ev_ctx (m + 1) f d hn hf u v x ?_
    · simpa using this.symm
    · simp only [List.length_singleton] at hm
      have e : u.length + (m + 1) + v.length = (u.length + 1 + v.length) + (m + 1 - 1) := by omega
      rw [e, Nat.add_mod_right]
      exact hm
