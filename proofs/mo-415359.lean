import OMAStatements.S_mo_415359
import Mathlib

def OMA.BB : ℕ := 2 ^ 58

def OMA.mask (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => if d = w then OMA.BB ^ (2 ^ w) - 1 else OMA.mask w d * (1 + OMA.BB ^ (2 ^ d))

def OMA.mulx (m w N : ℕ) : ℕ := (N &&& OMA.mask w m) <<< (58 * 2 ^ w)

def OMA.mulx' (m w N : ℕ) : ℕ := if w < m then OMA.mulx m w N else N

def OMA.sumNE : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: l => a + OMA.sumNE (b :: l)

def OMA.stepL (adj : ℕ → ℕ → Bool) (n : ℕ) (st : List ℕ) : List ℕ :=
  (List.range n).map fun w =>
    OMA.mulx' (n - 1) w
      (OMA.sumNE (((List.range n).filter (fun v => adj w v)).map fun v => st.getD v 0))

def OMA.initL (n : ℕ) : List ℕ := (List.range n).map fun w => OMA.mulx' (n - 1) w 1

def OMA.countL (adj : ℕ → ℕ → Bool) (n : ℕ) : ℕ :=
  (((OMA.stepL adj n)^[n - 1] (OMA.initL n)).map
    fun N => N / OMA.BB ^ (2 ^ (n - 1) - 1)).sum

def OMA.adjP (v w : ℕ) : Bool := Nat.testBit 199410 ((w + 19 - v) % 19)

def OMA.adjC (v w : ℕ) : Bool := Nat.testBit 1022 ((w + 19 - v) % 19)

theorem OMA.BB_eq : OMA.BB = 2 ^ 58 := rfl

theorem OMA.BB_pow (d : ℕ) : OMA.BB ^ (2 ^ d) = 2 ^ (58 * 2 ^ d) := by
  rw [OMA.BB_eq, ← pow_mul]

theorem OMA.BB_pow_succ (d : ℕ) :
    OMA.BB ^ (2 ^ (d + 1)) = OMA.BB ^ (2 ^ d) * OMA.BB ^ (2 ^ d) := by
  rw [pow_succ, pow_mul, sq]

theorem OMA.BB_pow_pos (d : ℕ) : 0 < OMA.BB ^ (2 ^ d) := by
  rw [OMA.BB_eq]; positivity

def OMA.packA : ℕ → ((ℕ → Bool) → ℕ) → (ℕ → Bool) → ℕ
  | 0, g, b => g b
  | d + 1, g, b => OMA.packA d g (Function.update b d false) +
      OMA.BB ^ (2 ^ d) * OMA.packA d g (Function.update b d true)

def OMA.X (w : ℕ) (g : (ℕ → Bool) → ℕ) : (ℕ → Bool) → ℕ :=
  fun c => if c w then g (Function.update c w false) else 0

theorem OMA.packA_zero (d : ℕ) : ∀ b, OMA.packA d (fun _ => 0) b = 0 := by
  induction d with
  | zero => intro b; rfl
  | succ d ih => intro b; simp [OMA.packA, ih]

theorem OMA.packA_add (d : ℕ) (g h : (ℕ → Bool) → ℕ) :
    ∀ b, OMA.packA d (fun c => g c + h c) b = OMA.packA d g b + OMA.packA d h b := by
  induction d with
  | zero => intro b; rfl
  | succ d ih => intro b; simp only [OMA.packA, ih]; ring

theorem OMA.packA_sum (d : ℕ) (L : List ℕ) (f : ℕ → (ℕ → Bool) → ℕ) (b : ℕ → Bool) :
    OMA.packA d (fun c => (L.map fun v => f v c).sum) b =
      (L.map fun v => OMA.packA d (f v) b).sum := by
  induction L with
  | nil => simp [OMA.packA_zero]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [OMA.packA_add, ih]

theorem OMA.packA_ite (d : ℕ) (p : Bool) (g : (ℕ → Bool) → ℕ) (b : ℕ → Bool) :
    OMA.packA d (fun c => if p then g c else 0) b = if p then OMA.packA d g b else 0 := by
  cases p <;> simp [OMA.packA_zero]

theorem OMA.packA_congr (d : ℕ) (g h : (ℕ → Bool) → ℕ) :
    ∀ b, (∀ c, (∀ i, d ≤ i → c i = b i) → g c = h c) →
      OMA.packA d g b = OMA.packA d h b := by
  induction d with
  | zero => intro b H; exact H b (fun _ _ => rfl)
  | succ d ih =>
    intro b H
    simp only [OMA.packA]
    have e0 := ih (Function.update b d false) (by
      intro c hc
      apply H
      intro i hi
      rw [hc i (by omega), Function.update_of_ne (by omega)])
    have e1 := ih (Function.update b d true) (by
      intro c hc
      apply H
      intro i hi
      rw [hc i (by omega), Function.update_of_ne (by omega)])
    rw [e0, e1]

theorem OMA.packA_lt (d : ℕ) (g : (ℕ → Bool) → ℕ) (hg : ∀ c, g c < OMA.BB) :
    ∀ b, OMA.packA d g b < OMA.BB ^ (2 ^ d) := by
  induction d with
  | zero => intro b; simpa [OMA.packA] using hg b
  | succ d ih =>
    intro b
    have h1 := ih (Function.update b d false)
    have h2 := ih (Function.update b d true)
    rw [OMA.BB_pow_succ]
    simp only [OMA.packA]
    calc OMA.packA d g (Function.update b d false) +
          OMA.BB ^ (2 ^ d) * OMA.packA d g (Function.update b d true)
        < OMA.BB ^ (2 ^ d) + OMA.BB ^ (2 ^ d) * OMA.packA d g (Function.update b d true) :=
          Nat.add_lt_add_right h1 _
      _ = OMA.BB ^ (2 ^ d) * (OMA.packA d g (Function.update b d true) + 1) := by ring
      _ ≤ OMA.BB ^ (2 ^ d) * OMA.BB ^ (2 ^ d) := Nat.mul_le_mul_left _ h2

theorem OMA.mask_lt (w d : ℕ) : OMA.mask w d < OMA.BB ^ (2 ^ d) := by
  induction d with
  | zero => exact OMA.BB_pow_pos 0
  | succ d ih =>
    rw [OMA.BB_pow_succ]
    simp only [OMA.mask]
    have hpos := OMA.BB_pow_pos d
    split_ifs with h
    · calc OMA.BB ^ (2 ^ w) - 1 < OMA.BB ^ (2 ^ d) := by subst h; omega
        _ ≤ OMA.BB ^ (2 ^ d) * OMA.BB ^ (2 ^ d) := Nat.le_mul_of_pos_left _ hpos
    · nlinarith [ih, hpos]

theorem OMA.land_split (K a b c e : ℕ) (ha : a < 2 ^ K) (hc : c < 2 ^ K) :
    (a + 2 ^ K * b) &&& (c + 2 ^ K * e) = (a &&& c) + 2 ^ K * (b &&& e) := by
  have hac : a &&& c < 2 ^ K := Nat.and_lt_two_pow a hc
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.add_comm a, Nat.add_comm c, Nat.add_comm (a &&& c),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hac]
  split_ifs <;> simp [Nat.testBit_and]


theorem OMA.restrict_false (g : (ℕ → Bool) → ℕ) (d : ℕ) (b : ℕ → Bool) :
    OMA.packA d (fun c => if c d then 0 else g c) (Function.update b d false) =
      OMA.packA d g (Function.update b d false) := by
  apply OMA.packA_congr
  intro c hc
  have h : c d = false := by rw [hc d le_rfl]; simp
  simp [h]

theorem OMA.restrict_true (g : (ℕ → Bool) → ℕ) (d : ℕ) (b : ℕ → Bool) :
    OMA.packA d (fun c => if c d then 0 else g c) (Function.update b d true) = 0 := by
  rw [OMA.packA_congr d _ (fun _ => 0), OMA.packA_zero]
  intro c hc
  have h : c d = true := by rw [hc d le_rfl]; simp
  simp [h]

theorem OMA.packA_mask (w : ℕ) (g : (ℕ → Bool) → ℕ) (hg : ∀ c, g c < OMA.BB) (d : ℕ) :
    w < d → ∀ b, OMA.packA d g b &&& OMA.mask w d =
      OMA.packA d (fun c => if c w then 0 else g c) b := by
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro hw b
    have hlo := OMA.packA_lt d g hg (Function.update b d false)
    simp only [OMA.packA, OMA.mask]
    by_cases hdw : d = w
    · subst hdw
      rw [if_pos rfl, OMA.restrict_false, OMA.restrict_true, OMA.BB_pow,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mul_zero, Nat.add_zero,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      rw [← OMA.BB_pow]; exact hlo
    · rw [if_neg hdw]
      have hw' : w < d := by omega
      have hm := OMA.mask_lt w d
      rw [← ih hw' (Function.update b d false), ← ih hw' (Function.update b d true)]
      rw [OMA.BB_pow] at hlo hm ⊢
      rw [show OMA.mask w d * (1 + 2 ^ (58 * 2 ^ d)) =
        OMA.mask w d + 2 ^ (58 * 2 ^ d) * OMA.mask w d by ring]
      exact OMA.land_split _ _ _ _ _ hlo hm

theorem OMA.packA_update (g : (ℕ → Bool) → ℕ) (w : ℕ) (x : Bool) (d : ℕ) :
    d ≤ w → ∀ b, OMA.packA d (fun c => g (Function.update c w x)) b =
      OMA.packA d g (Function.update b w x) := by
  induction d with
  | zero => intro _ b; rfl
  | succ d ih =>
    intro hw b
    have hne : d ≠ w := by omega
    simp only [OMA.packA]
    rw [ih (by omega), ih (by omega), Function.update_comm hne false x b,
      Function.update_comm hne true x b]

theorem OMA.packA_shift (w : ℕ) (g : (ℕ → Bool) → ℕ) (d : ℕ) :
    w < d → ∀ b, OMA.packA d (fun c => if c w then 0 else g c) b * OMA.BB ^ (2 ^ w) =
      OMA.packA d (OMA.X w g) b := by
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro hw b
    simp only [OMA.packA]
    by_cases hdw : d = w
    · subst hdw
      have f0 : OMA.packA d (OMA.X d g) (Function.update b d false) = 0 := by
        rw [OMA.packA_congr d _ (fun _ => 0), OMA.packA_zero]
        intro c hc
        have h : c d = false := by rw [hc d le_rfl]; simp
        simp [OMA.X, h]
      have f1 : OMA.packA d (OMA.X d g) (Function.update b d true) =
          OMA.packA d g (Function.update b d false) := by
        rw [OMA.packA_congr d _ (fun c => g (Function.update c d false)),
          OMA.packA_update g d false d le_rfl, Function.update_idem]
        intro c hc
        have h : c d = true := by rw [hc d le_rfl]; simp
        simp [OMA.X, h]
      rw [OMA.restrict_false, OMA.restrict_true, f0, f1]; ring
    · have hw' : w < d := by omega
      rw [← ih hw' (Function.update b d false), ← ih hw' (Function.update b d true)]
      ring

theorem OMA.packA_top (g : (ℕ → Bool) → ℕ) (hg : ∀ c, g c < OMA.BB) (d : ℕ) :
    ∀ b, OMA.packA d g b / OMA.BB ^ (2 ^ d - 1) =
      g (fun i => if i < d then true else b i) := by
  induction d with
  | zero => intro b; simp [OMA.packA]
  | succ d ih =>
    intro b
    have hlo := OMA.packA_lt d g hg (Function.update b d false)
    have hpos := OMA.BB_pow_pos d
    have he : OMA.BB ^ (2 ^ (d + 1) - 1) = OMA.BB ^ (2 ^ d) * OMA.BB ^ (2 ^ d - 1) := by
      rw [← pow_add]; congr 1
      have : 0 < 2 ^ d := by positivity
      rw [pow_succ]; omega
    simp only [OMA.packA]
    rw [he, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo,
      Nat.zero_add, ih]
    congr 1
    funext i
    by_cases h1 : i < d
    · simp [h1, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = d
      · subst h2; simp
      · have h3 : ¬ i < d + 1 := by omega
        simp [h1, h3, Function.update_of_ne h2]

theorem OMA.mulx_packA (n w : ℕ) (hw : w < n) (g : (ℕ → Bool) → ℕ)
    (hg : ∀ c, g c < OMA.BB) (b : ℕ → Bool) :
    OMA.mulx n w (OMA.packA n g b) = OMA.packA n (OMA.X w g) b := by
  unfold OMA.mulx
  rw [Nat.shiftLeft_eq, ← OMA.BB_pow, OMA.packA_mask w g hg n hw b, OMA.packA_shift w g n hw b]

def OMA.X' (m w : ℕ) (g : (ℕ → Bool) → ℕ) : (ℕ → Bool) → ℕ :=
  if w < m then OMA.X w g else g

def OMA.ebase (m : ℕ) : (ℕ → Bool) → ℕ :=
  fun c => if ∀ i < m, c i = false then 1 else 0

theorem OMA.packA_ebase (m d : ℕ) : d ≤ m → ∀ b, OMA.packA d (OMA.ebase m) b =
    if (∀ i, d ≤ i → i < m → b i = false) then 1 else 0 := by
  induction d with
  | zero =>
    intro _ b
    simp [OMA.packA, OMA.ebase]
  | succ d ih =>
    intro hd b
    have hd' : d ≤ m := by omega
    simp only [OMA.packA]
    rw [ih hd' (Function.update b d false), ih hd' (Function.update b d true)]
    have h2 : ¬ (∀ i, d ≤ i → i < m → Function.update b d true i = false) := by
      intro h
      have h3 := h d le_rfl (by omega)
      simp at h3
    rw [if_neg h2, Nat.mul_zero, Nat.add_zero]
    have h1 : (∀ i, d ≤ i → i < m → Function.update b d false i = false) ↔
        (∀ i, d + 1 ≤ i → i < m → b i = false) := by
      constructor
      · intro h i hi him
        have h3 := h i (by omega) him
        rwa [Function.update_of_ne (by omega)] at h3
      · intro h i hi him
        by_cases hid : i = d
        · subst hid; simp
        · rw [Function.update_of_ne hid]
          exact h i (by omega) him
    by_cases h3 : (∀ i, d + 1 ≤ i → i < m → b i = false)
    · rw [if_pos h3, if_pos (h1.mpr h3)]
    · rw [if_neg h3, if_neg (fun h => h3 (h1.mp h))]

theorem OMA.ebase_le (m : ℕ) (c : ℕ → Bool) : OMA.ebase m c ≤ 1 := by
  unfold OMA.ebase
  split_ifs <;> omega

theorem OMA.mulx'_packA (m w : ℕ) (g : (ℕ → Bool) → ℕ) (hg : ∀ c, g c < OMA.BB)
    (b : ℕ → Bool) :
    OMA.mulx' m w (OMA.packA m g b) = OMA.packA m (OMA.X' m w g) b := by
  unfold OMA.mulx' OMA.X'
  split_ifs with h
  · exact OMA.mulx_packA m w h g hg b
  · rfl

theorem OMA.X_le (w : ℕ) (g : (ℕ → Bool) → ℕ) (bd : ℕ) (hg : ∀ c, g c ≤ bd) (c : ℕ → Bool) :
    OMA.X w g c ≤ bd := by
  unfold OMA.X
  split_ifs
  · exact hg _
  · exact Nat.zero_le _

theorem OMA.X'_le (m w : ℕ) (g : (ℕ → Bool) → ℕ) (bd : ℕ) (hg : ∀ c, g c ≤ bd)
    (c : ℕ → Bool) : OMA.X' m w g c ≤ bd := by
  unfold OMA.X'
  split_ifs
  · exact OMA.X_le w g bd hg c
  · exact hg c

theorem OMA.sum_zero {α : Type} (L : List α) : (L.map fun _ => (0 : ℕ)).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem OMA.X'_sum {α : Type} (m w : ℕ) (L : List α) (f : α → (ℕ → Bool) → ℕ)
    (c : ℕ → Bool) :
    OMA.X' m w (fun c => (L.map fun v => f v c).sum) c =
      (L.map fun v => OMA.X' m w (f v) c).sum := by
  unfold OMA.X'
  split_ifs with h
  · unfold OMA.X
    by_cases hc : c w = true
    · simp [hc]
    · simp [hc, OMA.sum_zero]
  · rfl

theorem OMA.sum_le_len {α : Type} (L : List α) (f : α → ℕ) (bd : ℕ)
    (hf : ∀ v ∈ L, f v ≤ bd) : (L.map f).sum ≤ L.length * bd := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hf a (List.mem_cons.mpr (Or.inl rfl))
    have h2 := ih (fun v hv => hf v (List.mem_cons_of_mem _ hv))
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem OMA.sumNE_eq : ∀ l : List ℕ, OMA.sumNE l = l.sum
  | [] => rfl
  | [a] => by simp [OMA.sumNE]
  | a :: b :: l => by
    rw [OMA.sumNE, OMA.sumNE_eq (b :: l)]
    simp [List.sum_cons]

def OMA.G (adj : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → (ℕ → Bool) → ℕ
  | 0, w => OMA.X' (n - 1) w (OMA.ebase (n - 1))
  | k + 1, w => OMA.X' (n - 1) w (fun c =>
      (((List.range n).filter (fun v => adj w v)).map fun v => OMA.G adj n k v c).sum)

def OMA.Nf (adj : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, w => OMA.mulx' (n - 1) w 1
  | k + 1, w => OMA.mulx' (n - 1) w
      (OMA.sumNE (((List.range n).filter (fun v => adj w v)).map fun v => OMA.Nf adj n k v))

theorem OMA.G_le (adj : ℕ → ℕ → Bool) (n D : ℕ)
    (hD : ∀ w, w < n → ((List.range n).filter (fun v => adj w v)).length ≤ D) (k : ℕ) :
    ∀ w, w < n → ∀ c, OMA.G adj n k w c ≤ D ^ k := by
  induction k with
  | zero =>
    intro w _ c
    simp only [OMA.G, pow_zero]
    exact OMA.X'_le _ w _ 1 (OMA.ebase_le _) c
  | succ k ih =>
    intro w hw c
    simp only [OMA.G]
    apply OMA.X'_le
    intro c'
    calc (((List.range n).filter (fun v => adj w v)).map fun v => OMA.G adj n k v c').sum
        ≤ ((List.range n).filter (fun v => adj w v)).length * D ^ k :=
          OMA.sum_le_len _ _ _ (fun v hv =>
            ih v (List.mem_range.mp (List.mem_filter.mp hv).1) c')
      _ ≤ D * D ^ k := Nat.mul_le_mul_right _ (hD w hw)
      _ = D ^ (k + 1) := by ring

theorem OMA.Nf_eq (adj : ℕ → ℕ → Bool) (n D : ℕ) (hD1 : 1 ≤ D)
    (hD : ∀ w, w < n → ((List.range n).filter (fun v => adj w v)).length ≤ D)
    (hB : D ^ (n - 1) < OMA.BB) (k : ℕ) :
    k < n → ∀ w, w < n →
      OMA.Nf adj n k w = OMA.packA (n - 1) (OMA.G adj n k w) (fun _ => false) := by
  induction k with
  | zero =>
    intro _ w _
    simp only [OMA.Nf, OMA.G]
    have e1 : OMA.packA (n - 1) (OMA.ebase (n - 1)) (fun _ => false) = 1 := by
      rw [OMA.packA_ebase (n - 1) (n - 1) le_rfl, if_pos (fun _ _ _ => rfl)]
    have h1 : (1 : ℕ) < OMA.BB := by rw [OMA.BB_eq]; norm_num
    have e2 := OMA.mulx'_packA (n - 1) w (OMA.ebase (n - 1))
      (fun c => lt_of_le_of_lt (OMA.ebase_le _ c) h1) (fun _ => false)
    rw [e1] at e2
    exact e2
  | succ k ih =>
    intro hk w hw
    have hk' : k < n := by omega
    simp only [OMA.Nf, OMA.G]
    rw [OMA.sumNE_eq]
    have e : (((List.range n).filter (fun v => adj w v)).map fun v => OMA.Nf adj n k v) =
        (((List.range n).filter (fun v => adj w v)).map fun v =>
          OMA.packA (n - 1) (OMA.G adj n k v) (fun _ => false)) := by
      apply List.map_congr_left
      intro v hv
      exact ih hk' v (List.mem_range.mp (List.mem_filter.mp hv).1)
    rw [e, ← OMA.packA_sum (n - 1) _ (fun v => OMA.G adj n k v)]
    apply OMA.mulx'_packA
    intro c
    calc (((List.range n).filter (fun v => adj w v)).map fun v => OMA.G adj n k v c).sum
        ≤ ((List.range n).filter (fun v => adj w v)).length * D ^ k :=
          OMA.sum_le_len _ _ _ (fun v hv =>
            OMA.G_le adj n D hD k v (List.mem_range.mp (List.mem_filter.mp hv).1) c)
      _ ≤ D * D ^ k := Nat.mul_le_mul_right _ (hD w hw)
      _ = D ^ (k + 1) := by ring
      _ ≤ D ^ (n - 1) := Nat.pow_le_pow_right hD1 (by omega)
      _ < OMA.BB := hB

theorem OMA.getD_map_range (n : ℕ) (f : ℕ → ℕ) (v : ℕ) (hv : v < n) :
    ((List.range n).map f).getD v 0 = f v := by
  rw [List.getD_eq_getElem _ _ (by simp [hv])]
  simp

theorem OMA.iter_eq (adj : ℕ → ℕ → Bool) (n : ℕ) (k : ℕ) :
    (OMA.stepL adj n)^[k] (OMA.initL n) = (List.range n).map (OMA.Nf adj n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold OMA.stepL
    apply List.map_congr_left
    intro w _
    simp only [OMA.Nf]
    have e : (((List.range n).filter (fun v => adj w v)).map fun v =>
          ((List.range n).map (OMA.Nf adj n k)).getD v 0) =
        (((List.range n).filter (fun v => adj w v)).map fun v => OMA.Nf adj n k v) := by
      apply List.map_congr_left
      intro v hv
      rw [OMA.getD_map_range n _ v (List.mem_range.mp (List.mem_filter.mp hv).1)]
    rw [e]

theorem OMA.countL_eq (adj : ℕ → ℕ → Bool) (n D : ℕ) (hn : 1 ≤ n) (hD1 : 1 ≤ D)
    (hD : ∀ w, w < n → ((List.range n).filter (fun v => adj w v)).length ≤ D)
    (hB : D ^ (n - 1) < OMA.BB) :
    OMA.countL adj n = ((List.range n).map fun w =>
      OMA.G adj n (n - 1) w (fun i => if i < n - 1 then true else false)).sum := by
  unfold OMA.countL
  rw [OMA.iter_eq, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have hw' := List.mem_range.mp hw
  show OMA.Nf adj n (n - 1) w / OMA.BB ^ (2 ^ (n - 1) - 1) = _
  rw [OMA.Nf_eq adj n D hD1 hD hB (n - 1) (by omega) w hw', OMA.packA_top]
  intro c
  exact lt_of_le_of_lt (OMA.G_le adj n D hD (n - 1) w hw' c) hB

def OMA.walks (adj : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, w => [[w]]
  | k + 1, w => ((List.range n).filter (fun v => adj w v)).flatMap
      (fun v => (OMA.walks adj n k v).map (fun l => w :: l))

theorem OMA.sum_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → ℕ) :
    ((L.flatMap f).map g).sum = (L.map (fun v => ((f v).map g).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, ih]

theorem OMA.length_filter_eq_sum {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map (fun l => if p l then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases hp : p a = true
    · simp [List.filter_cons, hp, ih]; omega
    · simp [List.filter_cons, hp, ih]

theorem OMA.mem_walks (adj : ℕ → ℕ → Bool) (n : ℕ) (k : ℕ) :
    ∀ w l, l ∈ OMA.walks adj n k w ↔
      (l.length = k + 1 ∧ l.getD 0 0 = w ∧
        ∀ i, i + 1 < l.length →
          (adj (l.getD i 0) (l.getD (i + 1) 0) = true ∧ l.getD (i + 1) 0 < n)) := by
  induction k with
  | zero =>
    intro w l
    simp only [OMA.walks, List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨rfl, rfl, ?_⟩
      intro i hi
      simp at hi
    · rintro ⟨hlen, h0, _⟩
      rcases l with _ | ⟨a, l⟩
      · simp at hlen
      · have hl : l = [] := by simpa using hlen
        subst hl
        simp at h0
        rw [h0]
  | succ k ih =>
    intro w l
    simp only [OMA.walks, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨v, ⟨hv, hadj⟩, l', hl', rfl⟩
      obtain ⟨hlen, h0, hch⟩ := (ih v l').mp hl'
      refine ⟨by simp [hlen], rfl, ?_⟩
      intro i hi
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [h0]
        exact ⟨hadj, hv⟩
      | succ j =>
        simp only [List.getD_cons_succ]
        apply hch
        simp at hi
        omega
    · rintro ⟨hlen, h0, hch⟩
      rcases l with _ | ⟨a, l'⟩
      · simp at hlen
      · simp only [List.getD_cons_zero] at h0
        subst h0
        have hlen' : l'.length = k + 1 := by simpa using hlen
        have h00 := hch 0 (by simp; omega)
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h00
        refine ⟨l'.getD 0 0, ⟨h00.2, h00.1⟩, l', ?_, rfl⟩
        rw [ih]
        refine ⟨hlen', rfl, ?_⟩
        intro i hi
        have h2 := hch (i + 1) (by simp; omega)
        simpa only [List.getD_cons_succ] using h2


def OMA.Phi (m : ℕ) : List ℕ → (ℕ → Bool) → ℕ
  | [] => OMA.ebase m
  | w :: l => OMA.X' m w (OMA.Phi m l)

theorem OMA.G_eq_walks (adj : ℕ → ℕ → Bool) (n : ℕ) (k : ℕ) :
    ∀ w c, OMA.G adj n k w c =
      ((OMA.walks adj n k w).map (fun l => OMA.Phi (n - 1) l c)).sum := by
  induction k with
  | zero => intro w c; simp [OMA.G, OMA.walks, OMA.Phi]
  | succ k ih =>
    intro w c
    simp only [OMA.G, OMA.walks]
    rw [OMA.sum_flatMap, OMA.X'_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    have e : OMA.G adj n k v =
        fun c => ((OMA.walks adj n k v).map (fun l => OMA.Phi (n - 1) l c)).sum :=
      funext (ih v)
    rw [e, OMA.X'_sum, List.map_map]
    rfl

theorem OMA.Phi_eq (m : ℕ) (l : List ℕ) :
    ∀ c, OMA.Phi m l c =
      if ((l.filter (fun x => decide (x < m))).Nodup ∧ (∀ x ∈ l, x < m → c x = true) ∧
        (∀ i, i < m → c i = true → i ∈ l)) then 1 else 0 := by
  induction l with
  | nil =>
    intro c
    simp only [OMA.Phi, OMA.ebase]
    by_cases h : ∀ i < m, c i = false
    · have h2 : ((([] : List ℕ).filter (fun x => decide (x < m))).Nodup ∧
          (∀ x ∈ ([] : List ℕ), x < m → c x = true) ∧
          (∀ i, i < m → c i = true → i ∈ ([] : List ℕ))) := by
        refine ⟨by simp, by simp, ?_⟩
        intro i hi hci
        rw [h i hi] at hci
        exact absurd hci (by simp)
      rw [if_pos h, if_pos h2]
    · have h2 : ¬ ((([] : List ℕ).filter (fun x => decide (x < m))).Nodup ∧
          (∀ x ∈ ([] : List ℕ), x < m → c x = true) ∧
          (∀ i, i < m → c i = true → i ∈ ([] : List ℕ))) := by
        rintro ⟨_, _, h3⟩
        apply h
        intro i hi
        by_contra hc
        have hci : c i = true := by simpa using hc
        exact absurd (h3 i hi hci) (by simp)
      rw [if_neg h, if_neg h2]
  | cons w l ih =>
    intro c
    by_cases hw : w < m
    · have hf : (w :: l).filter (fun x => decide (x < m)) =
          w :: l.filter (fun x => decide (x < m)) := by
        simp [List.filter_cons, hw]
      have key : (c w = true ∧ ((l.filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ l, x < m → Function.update c w false x = true) ∧
            (∀ i, i < m → Function.update c w false i = true → i ∈ l))) ↔
          (((w :: l).filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ w :: l, x < m → c x = true) ∧
            (∀ i, i < m → c i = true → i ∈ w :: l)) := by
        rw [hf]
        constructor
        · rintro ⟨hcw, hn, hx, hcov⟩
          have hwl : w ∉ l := fun h => by simpa using hx w h hw
          refine ⟨List.nodup_cons.mpr ⟨fun h => hwl (List.mem_filter.mp h).1, hn⟩, ?_, ?_⟩
          · intro x hxm hxlt
            rcases List.mem_cons.mp hxm with rfl | hxl
            · exact hcw
            · have hne : x ≠ w := fun h => hwl (h ▸ hxl)
              have h2 := hx x hxl hxlt
              rwa [Function.update_of_ne hne] at h2
          · intro i hi hci
            by_cases hiw : i = w
            · exact List.mem_cons.mpr (Or.inl hiw)
            · have h2 : Function.update c w false i = true := by
                rw [Function.update_of_ne hiw]; exact hci
              exact List.mem_cons_of_mem _ (hcov i hi h2)
        · rintro ⟨hn, hx, hcov⟩
          obtain ⟨hwl, hn'⟩ := List.nodup_cons.mp hn
          refine ⟨hx w (List.mem_cons.mpr (Or.inl rfl)) hw, hn', ?_, ?_⟩
          · intro x hxl hxlt
            have hne : x ≠ w := fun h =>
              hwl (List.mem_filter.mpr ⟨h ▸ hxl, by simpa using hw⟩)
            rw [Function.update_of_ne hne]
            exact hx x (List.mem_cons_of_mem _ hxl) hxlt
          · intro i hi hci
            have hiw : i ≠ w := by
              intro h
              subst h
              simp at hci
            rw [Function.update_of_ne hiw] at hci
            rcases List.mem_cons.mp (hcov i hi hci) with h | h
            · exact absurd h hiw
            · exact h
      have hstep : OMA.Phi m (w :: l) c =
          if c w = true then OMA.Phi m l (Function.update c w false) else 0 := by
        simp [OMA.Phi, OMA.X', OMA.X, hw]
      rw [hstep, ih]
      by_cases h : (((w :: l).filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ w :: l, x < m → c x = true) ∧ (∀ i, i < m → c i = true → i ∈ w :: l))
      · obtain ⟨h1, h2⟩ := key.mpr h
        rw [if_pos h, if_pos h1, if_pos h2]
      · rw [if_neg h]
        by_cases h1 : c w = true
        · rw [if_pos h1, if_neg (fun h2 => h (key.mp ⟨h1, h2⟩))]
        · rw [if_neg h1]
    · have hstep : OMA.Phi m (w :: l) c = OMA.Phi m l c := by
        simp [OMA.Phi, OMA.X', hw]
      have hf : (w :: l).filter (fun x => decide (x < m)) =
          l.filter (fun x => decide (x < m)) := by
        simp [List.filter_cons, hw]
      rw [hstep, ih, hf]
      have key : ((l.filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ l, x < m → c x = true) ∧ (∀ i, i < m → c i = true → i ∈ l)) ↔
          ((l.filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ w :: l, x < m → c x = true) ∧
            (∀ i, i < m → c i = true → i ∈ w :: l)) := by
        constructor
        · rintro ⟨hn, hx, hcov⟩
          refine ⟨hn, ?_, fun i hi hci => List.mem_cons_of_mem _ (hcov i hi hci)⟩
          intro x hxm hxlt
          rcases List.mem_cons.mp hxm with rfl | hxl
          · exact absurd hxlt hw
          · exact hx x hxl hxlt
        · rintro ⟨hn, hx, hcov⟩
          refine ⟨hn, fun x hxl hxlt => hx x (List.mem_cons_of_mem _ hxl) hxlt, ?_⟩
          intro i hi hci
          rcases List.mem_cons.mp (hcov i hi hci) with h | h
          · exact absurd (h ▸ hi) hw
          · exact h
      by_cases h : ((l.filter (fun x => decide (x < m))).Nodup ∧
            (∀ x ∈ w :: l, x < m → c x = true) ∧ (∀ i, i < m → c i = true → i ∈ w :: l))
      · rw [if_pos h, if_pos (key.mpr h)]
      · rw [if_neg h, if_neg (fun h2 => h (key.mp h2))]

theorem OMA.nodup_iff (n : ℕ) (l : List ℕ) (hlen : l.length = n) (hlt : ∀ x ∈ l, x < n) :
    ((l.filter (fun x => decide (x < n - 1))).Nodup ∧
      (∀ x ∈ l, x < n - 1 → (if x < n - 1 then true else false) = true) ∧
      (∀ i, i < n - 1 → (if i < n - 1 then true else false) = true → i ∈ l)) ↔ l.Nodup := by
  constructor
  · rintro ⟨hnd, _, hcov⟩
    have hcov' : ∀ i, i < n - 1 → i ∈ l := fun i hi => hcov i hi (by simp [hi])
    have h1 : n - 1 ≤ (l.filter (fun x => decide (x < n - 1))).length := by
      have hsub : Finset.range (n - 1) ⊆
          (l.filter (fun x => decide (x < n - 1))).toFinset := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨hcov' i hi, by simpa using hi⟩
      calc n - 1 = (Finset.range (n - 1)).card := (Finset.card_range _).symm
        _ ≤ (l.filter (fun x => decide (x < n - 1))).toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ (l.filter (fun x => decide (x < n - 1))).length := List.toFinset_card_le _
    have h2 := List.length_eq_length_filter_add (l := l) (fun x => decide (x < n - 1))
    have h3 : (l.filter (fun x => !decide (x < n - 1))).length ≤ 1 := by omega
    rw [List.nodup_iff_count_le_one]
    intro a
    by_cases ha : a < n - 1
    · have h4 := List.nodup_iff_count_le_one.mp hnd a
      rwa [List.count_filter (by simpa using ha)] at h4
    · calc l.count a = (l.filter (fun x => !decide (x < n - 1))).count a := by
            rw [List.count_filter (by simpa using ha)]
        _ ≤ (l.filter (fun x => !decide (x < n - 1))).length := List.count_le_length
        _ ≤ 1 := h3
  · intro hnd
    refine ⟨hnd.filter _, fun x _ hx => by simp [hx], ?_⟩
    intro i hi _
    have hsub : l.toFinset ⊆ Finset.range n := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_range.mpr (hlt x hx)
    have hcard : (Finset.range n).card ≤ l.toFinset.card := by
      rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hmem : i ∈ l.toFinset := by
      rw [heq]
      exact Finset.mem_range.mpr (by omega)
    exact List.mem_toFinset.mp hmem

theorem OMA.walks_nodup (adj : ℕ → ℕ → Bool) (n : ℕ) (k : ℕ) :
    ∀ w, (OMA.walks adj n k w).Nodup := by
  induction k with
  | zero => intro w; simp [OMA.walks]
  | succ k ih =>
    intro w
    simp only [OMA.walks]
    rw [List.nodup_flatMap]
    constructor
    · intro v _
      exact (ih v).map (fun a b h => by simpa using h)
    · have hnd : ((List.range n).filter (fun v => adj w v)).Nodup :=
        (List.nodup_range (n := n)).filter _
      refine List.Pairwise.imp ?_ hnd
      intro a b hab l h1 h2
      rw [List.mem_map] at h1 h2
      obtain ⟨l1, hl1, rfl⟩ := h1
      obtain ⟨l2, hl2, he⟩ := h2
      have h3 : l2 = l1 := by simpa using he
      subst h3
      exact hab (((OMA.mem_walks adj n k a l2).mp hl1).2.1.symm.trans
        ((OMA.mem_walks adj n k b l2).mp hl2).2.1)

def OMA.Wall (adj : ℕ → ℕ → Bool) (n : ℕ) : List (List ℕ) :=
  (List.range n).flatMap (OMA.walks adj n (n - 1))

theorem OMA.mem_Wall (adj : ℕ → ℕ → Bool) (n : ℕ) (hn : 1 ≤ n) (l : List ℕ) :
    l ∈ OMA.Wall adj n ↔ (l.length = n ∧ l.getD 0 0 < n ∧
      ∀ i, i + 1 < l.length →
        (adj (l.getD i 0) (l.getD (i + 1) 0) = true ∧ l.getD (i + 1) 0 < n)) := by
  unfold OMA.Wall
  simp only [List.mem_flatMap, List.mem_range, OMA.mem_walks]
  have e : n - 1 + 1 = n := by omega
  rw [e]
  constructor
  · rintro ⟨w, hw, hlen, h0, hch⟩
    exact ⟨hlen, by rw [h0]; exact hw, hch⟩
  · rintro ⟨hlen, h0, hch⟩
    exact ⟨_, h0, hlen, rfl, hch⟩

theorem OMA.Wall_nodup (adj : ℕ → ℕ → Bool) (n : ℕ) : (OMA.Wall adj n).Nodup := by
  unfold OMA.Wall
  rw [List.nodup_flatMap]
  constructor
  · intro w _
    exact OMA.walks_nodup adj n _ w
  · refine List.Pairwise.imp ?_ (List.nodup_range (n := n))
    intro a b hab l h1 h2
    exact hab (((OMA.mem_walks adj n _ a l).mp h1).2.1.symm.trans
      ((OMA.mem_walks adj n _ b l).mp h2).2.1)

theorem OMA.card_eq (n : ℕ) (hn : 1 ≤ n) (T : Fin n → Fin n → Prop) (adj : ℕ → ℕ → Bool)
    (hT : ∀ x y : Fin n, T x y ↔ adj x y = true) :
    Nat.card {σ : Equiv.Perm (Fin n) //
        ∀ (k : ℕ) (h : k + 1 < n), T (σ ⟨k, by omega⟩) (σ ⟨k + 1, h⟩)} =
      ((OMA.Wall adj n).filter (fun l => decide l.Nodup)).length := by
  have hLnd : ((OMA.Wall adj n).filter (fun l => decide l.Nodup)).Nodup :=
    (OMA.Wall_nodup adj n).filter _
  have hmem : ∀ l, l ∈ (OMA.Wall adj n).filter (fun l => decide l.Nodup) ↔
      (l ∈ OMA.Wall adj n ∧ l.Nodup) := by
    intro l
    simp [List.mem_filter]
  let ψ : {σ : Equiv.Perm (Fin n) //
        ∀ (k : ℕ) (h : k + 1 < n), T (σ ⟨k, by omega⟩) (σ ⟨k + 1, h⟩)} →
      {l // l ∈ (OMA.Wall adj n).filter (fun l => decide l.Nodup)} :=
    fun σ => ⟨List.ofFn (fun i : Fin n => ((σ.1 i : Fin n) : ℕ)), by
      rw [hmem, OMA.mem_Wall adj n hn]
      refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp
      · intro i hi
        have hi' : i + 1 < n := by simpa using hi
        rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getD_eq_getElem _ _ (by simp; omega)]
        simp only [List.getElem_ofFn]
        exact ⟨(hT _ _).mp (σ.2 i hi'), Fin.is_lt _⟩
      · rw [List.nodup_ofFn]
        exact Fin.val_injective.comp σ.1.injective⟩
  have hψ : Function.Bijective ψ := by
    constructor
    · intro σ τ h
      have h' := congrArg Subtype.val h
      have h'' : (fun i : Fin n => ((σ.1 i : Fin n) : ℕ)) =
          (fun i : Fin n => ((τ.1 i : Fin n) : ℕ)) := List.ofFn_injective h'
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply Fin.ext
      exact congrFun h'' i
    · rintro ⟨l, hl⟩
      have hl' := hl
      rw [hmem, OMA.mem_Wall adj n hn] at hl'
      obtain ⟨⟨hlen, h0, hch⟩, hnd⟩ := hl'
      have hlt : ∀ i, i < n → l.getD i 0 < n := by
        intro i hi
        cases i with
        | zero => exact h0
        | succ j => exact (hch j (by omega)).2
      let f : Fin n → Fin n := fun i => ⟨l.getD i 0, hlt i i.2⟩
      have hf : Function.Injective f := by
        intro i j hij
        have h1 : l.getD i 0 = l.getD j 0 := congrArg Fin.val hij
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
      have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf
      refine ⟨⟨Equiv.ofBijective f hbij, ?_⟩, ?_⟩
      · intro k h
        rw [hT]
        exact (hch k (by omega)).1
      · apply Subtype.ext
        show List.ofFn (fun i : Fin n => ((Equiv.ofBijective f hbij i : Fin n) : ℕ)) = l
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2
          simp only [List.getElem_ofFn, Equiv.ofBijective_apply]
          show l.getD i 0 = l[i]
          rw [List.getD_eq_getElem]
  rw [Nat.card_congr (Equiv.ofBijective ψ hψ),
    Nat.card_congr (List.Nodup.getEquiv _ hLnd).symm, Nat.card_fin]


theorem OMA.ham_eq (n D : ℕ) (hn : 1 ≤ n) (hD1 : 1 ≤ D) (T : Fin n → Fin n → Prop)
    (adj : ℕ → ℕ → Bool) (hT : ∀ x y : Fin n, T x y ↔ adj x y = true)
    (hD : ∀ w, w < n → ((List.range n).filter (fun v => adj w v)).length ≤ D)
    (hB : D ^ (n - 1) < OMA.BB) :
    OMA.S_mo_415359.hamPaths T = OMA.countL adj n := by
  unfold OMA.S_mo_415359.hamPaths
  rw [OMA.card_eq n hn T adj hT, OMA.countL_eq adj n D hn hD1 hD hB,
    OMA.length_filter_eq_sum]
  unfold OMA.Wall
  rw [OMA.sum_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  rw [OMA.G_eq_walks]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  rw [OMA.Phi_eq]
  obtain ⟨hlen, h0, hch⟩ := (OMA.mem_walks adj n (n - 1) w l).mp hl
  have hlen' : l.length = n := by omega
  have hlt : ∀ x ∈ l, x < n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have e := List.getD_eq_getElem l 0 hi
    cases i with
    | zero => rw [← e, h0]; exact List.mem_range.mp hw
    | succ j => rw [← e]; exact (hch j hi).2
  have hiff := OMA.nodup_iff n l hlen' hlt
  by_cases hnd : l.Nodup
  · have h1 : decide l.Nodup = true := decide_eq_true hnd
    rw [if_pos h1, if_pos (hiff.mpr hnd)]
  · have h1 : ¬ (decide l.Nodup = true) := by simpa using hnd
    rw [if_neg h1, if_neg (fun h => hnd (hiff.mp h))]

theorem OMA.tPC : OMA.countL OMA.adjP 19 = 1172695746915 ∧
    OMA.countL OMA.adjC 19 = 1184212824763 := ⟨by decide +kernel, by decide +kernel⟩

theorem OMA.degP :
    ∀ w, w < 19 → ((List.range 19).filter (fun v => OMA.adjP w v)).length ≤ 9 := by
  decide +kernel

theorem OMA.degC :
    ∀ w, w < 19 → ((List.range 19).filter (fun v => OMA.adjC w v)).length ≤ 9 := by
  decide +kernel

theorem OMA.paley_adj :
    ∀ x y : Fin 19, OMA.S_mo_415359.paley 19 x y ↔ OMA.adjP x y = true := by
  unfold OMA.S_mo_415359.paley
  decide +kernel

theorem OMA.circ_tournament :
    OMA.S_mo_415359.IsTournament (fun x y : Fin 19 => OMA.adjC x y = true) := by
  unfold OMA.S_mo_415359.IsTournament
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415359.main) := by
  intro h
  have h1 := h 19 (by norm_num) (by norm_num) (fun x y : Fin 19 => OMA.adjC x y = true)
    OMA.circ_tournament
  rw [OMA.ham_eq 19 9 (by norm_num) (by norm_num) _ OMA.adjC (fun _ _ => Iff.rfl)
      OMA.degC (by rw [OMA.BB_eq]; norm_num),
    OMA.ham_eq 19 9 (by norm_num) (by norm_num) _ OMA.adjP OMA.paley_adj
      OMA.degP (by rw [OMA.BB_eq]; norm_num),
    OMA.tPC.2, OMA.tPC.1] at h1
  omega
