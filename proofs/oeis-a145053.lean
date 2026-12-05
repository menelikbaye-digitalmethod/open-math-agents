import OMAStatements.S_oeis_a145053

namespace OMA.P145053
open OMA.S_oeis_a145053

def GoodS (s n : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j, (n ≤ i ∨ n ≤ j) → f i j = 0) ∧
    ∀ i j, i + 3 ≤ n → j + 3 ≤ n →
      ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, f (i + di) (j + dj) = s

def Hp (n : ℕ) (f : ℕ → ℕ → ℕ) : Prop := ∀ i j, j + 3 < n → f i (j + 3) = f i j
def Vp (n : ℕ) (f : ℕ → ℕ → ℕ) : Prop := ∀ i j, i + 3 < n → f (i + 3) j = f i j
def tr (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun i j => f j i

lemma win (f : ℕ → ℕ → ℕ) (i j : ℕ) :
    ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, f (i + di) (j + dj) =
      f i j + f i (j + 1) + f i (j + 2) + (f (i + 1) j + f (i + 1) (j + 1) + f (i + 1) (j + 2)) +
        (f (i + 2) j + f (i + 2) (j + 1) + f (i + 2) (j + 2)) := by
  simp [Finset.sum_range_succ, add_assoc]

lemma good_iff (n : ℕ) (f : ℕ → ℕ → ℕ) : Good n f ↔ GoodS 2 n f := Iff.rfl

lemma tr_tr (f : ℕ → ℕ → ℕ) : tr (tr f) = f := rfl

lemma tr_good {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) : GoodS s n (tr f) := by
  refine ⟨fun i j hij => h.1 j i (Or.symm hij), fun i j hi hj => ?_⟩
  have := h.2 j i hj hi
  rw [win] at this ⊢
  simp only [tr]
  omega

lemma tr_hp {n : ℕ} {f : ℕ → ℕ → ℕ} : Hp n (tr f) ↔ Vp n f := by
  constructor
  · intro h i j hi; exact h j i hi
  · intro h i j hj; exact h j i hj

lemma tr_vp {n : ℕ} {f : ℕ → ℕ → ℕ} : Vp n (tr f) ↔ Hp n f := by
  constructor
  · intro h i j hi; exact h j i hi
  · intro h i j hj; exact h j i hj

/-- Each cell lies in a window, so it is bounded by the window sum. -/
lemma cell_le {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) (hn : 3 ≤ n) (i j : ℕ) :
    f i j ≤ s := by
  by_cases hin : i < n ∧ j < n
  · obtain ⟨hi, hj⟩ := hin
    have hw := h.2 (min i (n - 3)) (min j (n - 3)) (by omega) (by omega)
    have e1 : i = min i (n - 3) + (i - min i (n - 3)) := by omega
    have e2 : j = min j (n - 3) + (j - min j (n - 3)) := by omega
    have d1 : i - min i (n - 3) < 3 := by omega
    have d2 : j - min j (n - 3) < 3 := by omega
    have h1 : f i j ≤ ∑ dj ∈ Finset.range 3, f i (min j (n - 3) + dj) := by
      conv_lhs => rw [e2]
      exact Finset.single_le_sum (f := fun dj => f i (min j (n - 3) + dj))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 d2)
    have h2 : ∑ dj ∈ Finset.range 3, f i (min j (n - 3) + dj) ≤
        ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, f (min i (n - 3) + di) (min j (n - 3) + dj) := by
      conv_lhs => rw [e1]
      exact Finset.single_le_sum (f := fun di => ∑ dj ∈ Finset.range 3,
        f (min i (n - 3) + di) (min j (n - 3) + dj)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 d1)
    omega
  · rw [h.1 i j (by omega)]; omega

lemma rowtrip {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) (i j : ℕ) (hi : i + 4 ≤ n)
    (hj : j + 3 ≤ n) :
    f i j + f i (j + 1) + f i (j + 2) = f (i + 3) j + f (i + 3) (j + 1) + f (i + 3) (j + 2) := by
  have h1 := h.2 i j (by omega) hj
  have h2 := h.2 (i + 1) j (by omega) hj
  rw [win] at h1 h2
  simp only [show i + 1 + 1 = i + 2 by ring, show i + 1 + 2 = i + 3 by ring] at h2
  omega

lemma mixed {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) (i j : ℕ) (hi : i + 3 < n)
    (hj : j + 3 < n) : f i (j + 3) + f (i + 3) j = f i j + f (i + 3) (j + 3) := by
  have h1 := rowtrip h i j (by omega) (by omega)
  have h2 := rowtrip h i (j + 1) (by omega) (by omega)
  rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] at h2
  linarith

end OMA.P145053

namespace OMA.P145053
open OMA.S_oeis_a145053

lemma hp_mod {n : ℕ} {f : ℕ → ℕ → ℕ} (h : Hp n f) (i : ℕ) :
    ∀ t j, j + 3 * t < n → f i (j + 3 * t) = f i j := by
  intro t
  induction t with
  | zero => intro j _; simp
  | succ t ih =>
    intro j hj
    rw [show j + 3 * (t + 1) = (j + 3 * t) + 3 by ring, h i _ (by omega), ih j (by omega)]

lemma hp_eq {n : ℕ} {f : ℕ → ℕ → ℕ} (h : Hp n f) (i j j' : ℕ) (hj : j < n) (hj' : j' < n)
    (hm : j % 3 = j' % 3) : f i j = f i j' := by
  rcases le_total j j' with hle | hle
  · obtain ⟨t, ht⟩ : ∃ t, j' = j + 3 * t := ⟨(j' - j) / 3, by omega⟩
    subst ht; exact (hp_mod h i t j hj').symm
  · obtain ⟨t, ht⟩ : ∃ t, j = j' + 3 * t := ⟨(j - j') / 3, by omega⟩
    subst ht; exact hp_mod h i t j' hj

lemma vp_eq {n : ℕ} {f : ℕ → ℕ → ℕ} (h : Vp n f) (i i' j : ℕ) (hi : i < n) (hi' : i' < n)
    (hm : i % 3 = i' % 3) : f i j = f i' j :=
  hp_eq (f := tr f) (tr_hp.2 h) j i i' hi hi' hm

lemma mixed_gen {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) (i : ℕ) (hi : i + 3 < n) :
    ∀ t j, j + 3 * t < n → f i (j + 3 * t) + f (i + 3) j = f i j + f (i + 3) (j + 3 * t) := by
  intro t
  induction t with
  | zero => intro j _; simp
  | succ t ih =>
    intro j hj
    have h1 := ih j (by omega)
    have h2 := mixed h i (j + 3 * t) hi (by omega)
    rw [show j + 3 * (t + 1) = (j + 3 * t) + 3 by ring]
    omega

lemma mixed_eq {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) (i j j' : ℕ) (hi : i + 3 < n)
    (hj : j < n) (hj' : j' < n) (hm : j % 3 = j' % 3) :
    f i j' + f (i + 3) j = f i j + f (i + 3) j' := by
  rcases le_total j j' with hle | hle
  · obtain ⟨t, ht⟩ : ∃ t, j' = j + 3 * t := ⟨(j' - j) / 3, by omega⟩
    subst ht; exact mixed_gen h i hi t j hj'
  · obtain ⟨t, ht⟩ : ∃ t, j = j' + 3 * t := ⟨(j - j') / 3, by omega⟩
    subst ht; have := mixed_gen h i hi t j' hj; omega

/-- The minimum of row `i` over the columns congruent to `j` mod 3. -/
noncomputable def Pm (n : ℕ) (f : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i < n ∧ j < n then sInf {v | ∃ j', j' < n ∧ j' % 3 = j % 3 ∧ v = f i j'} else 0

noncomputable def Qm (n : ℕ) (f : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ := f i j - Pm n f i j

lemma Pm_le {n : ℕ} {f : ℕ → ℕ → ℕ} {i j : ℕ} (hi : i < n) (hj : j < n) (j' : ℕ) (hj' : j' < n)
    (hm : j' % 3 = j % 3) : Pm n f i j ≤ f i j' := by
  unfold Pm; rw [if_pos ⟨hi, hj⟩]
  exact Nat.sInf_le ⟨j', hj', hm, rfl⟩

lemma Pm_attain {n : ℕ} {f : ℕ → ℕ → ℕ} {i j : ℕ} (hi : i < n) (hj : j < n) :
    ∃ j', j' < n ∧ j' % 3 = j % 3 ∧ Pm n f i j = f i j' := by
  unfold Pm; rw [if_pos ⟨hi, hj⟩]
  exact Nat.sInf_mem (s := {v | ∃ j', j' < n ∧ j' % 3 = j % 3 ∧ v = f i j'}) ⟨f i j, j, hj, rfl, rfl⟩

lemma Pm_le_self {n : ℕ} {f : ℕ → ℕ → ℕ} (i j : ℕ) : Pm n f i j ≤ f i j := by
  by_cases h : i < n ∧ j < n
  · exact Pm_le h.1 h.2 j h.2 rfl
  · unfold Pm; rw [if_neg h]; omega

lemma Pm_hp (n : ℕ) (f : ℕ → ℕ → ℕ) : Hp n (Pm n f) := by
  intro i j hj
  unfold Pm
  by_cases hi : i < n
  · rw [if_pos ⟨hi, hj⟩, if_pos ⟨hi, by omega⟩, show (j + 3) % 3 = j % 3 by omega]
  · rw [if_neg (by omega), if_neg (by omega)]

lemma Qm_vp {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) : Vp n (Qm n f) := by
  intro i j hi
  unfold Qm
  by_cases hj : j < n
  · obtain ⟨j1, hj1, hm1, ha⟩ := Pm_attain (f := f) (i := i) (by omega) hj
    obtain ⟨j2, hj2, hm2, hb⟩ := Pm_attain (f := f) (i := i + 3) hi hj
    have m1 := mixed_eq h i j j1 hi hj hj1 hm1.symm
    have m2 := mixed_eq h i j j2 hi hj hj2 hm2.symm
    have l1 := Pm_le (f := f) (i := i + 3) hi hj j1 hj1 hm1
    have l2 := Pm_le (f := f) (i := i) (by omega) hj j2 hj2 hm2
    have l3 := Pm_le_self (n := n) (f := f) i j
    have l4 := Pm_le_self (n := n) (f := f) (i + 3) j
    omega
  · have e1 := h.1 i j (Or.inr (by omega))
    have e2 := h.1 (i + 3) j (Or.inr (by omega))
    have l3 := Pm_le_self (n := n) (f := f) i j
    have l4 := Pm_le_self (n := n) (f := f) (i + 3) j
    omega

lemma f_eq_PQ (n : ℕ) (f : ℕ → ℕ → ℕ) : f = fun i j => Pm n f i j + Qm n f i j := by
  funext i j; unfold Qm; have := Pm_le_self (n := n) (f := f) i j; omega

lemma hp_row (n : ℕ) (g : ℕ → ℕ → ℕ) (hg : Hp n g) (x : ℕ) :
    ∀ j, j + 3 ≤ n → g x j + g x (j + 1) + g x (j + 2) = g x 0 + g x 1 + g x 2 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have := ih (by omega)
    have h3 := hg x j (by omega)
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring]
    omega

lemma hp_win {n : ℕ} {g : ℕ → ℕ → ℕ} (hg : Hp n g) (i j : ℕ) (hj : j + 3 ≤ n) :
    ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, g (i + di) (j + dj) =
      ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, g (i + di) (0 + dj) := by
  rw [win, win]
  have a := hp_row n g hg i j hj
  have b := hp_row n g hg (i + 1) j hj
  have c := hp_row n g hg (i + 2) j hj
  simp only [zero_add]
  omega

lemma vp_win {n : ℕ} {g : ℕ → ℕ → ℕ} (hg : Vp n g) (i j : ℕ) (hi : i + 3 ≤ n) :
    ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, g (i + di) (j + dj) =
      ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, g (0 + di) (j + dj) := by
  rw [win, win]
  have a := hp_row n (tr g) (tr_hp.2 hg) j i hi
  have b := hp_row n (tr g) (tr_hp.2 hg) (j + 1) i hi
  have c := hp_row n (tr g) (tr_hp.2 hg) (j + 2) i hi
  simp only [tr] at a b c
  simp only [zero_add]
  omega

lemma zero_of_good0 {n : ℕ} {g : ℕ → ℕ → ℕ} (h : GoodS 0 n g) (hn : 3 ≤ n) : g = fun _ _ => 0 := by
  funext i j; have := cell_le h hn i j; omega

lemma hp_add {n : ℕ} {a b : ℕ → ℕ → ℕ} (ha : Hp n a) (hb : Hp n b) :
    Hp n (fun i j => a i j + b i j) := fun i j hj => by simp only [ha i j hj, hb i j hj]

lemma vp_add {n : ℕ} {a b : ℕ → ℕ → ℕ} (ha : Vp n a) (hb : Vp n b) :
    Vp n (fun i j => a i j + b i j) := fun i j hi => by simp only [ha i j hi, hb i j hi]

lemma sum_add_win (a b : ℕ → ℕ → ℕ) (i j : ℕ) :
    ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, (a (i + di) (j + dj) + b (i + di) (j + dj)) =
      ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, a (i + di) (j + dj) +
        ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, b (i + di) (j + dj) := by
  simp only [Finset.sum_add_distrib]

lemma Pm_supp {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) (i j : ℕ) (hij : n ≤ i ∨ n ≤ j) :
    Pm n f i j = 0 := by
  have h1 := Pm_le_self (n := n) (f := f) i j; have h2 := h.1 i j hij; omega

lemma Qm_supp {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) (i j : ℕ) (hij : n ≤ i ∨ n ≤ j) :
    Qm n f i j = 0 := by
  unfold Qm; have h2 := h.1 i j hij; omega

theorem struct_thm {n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS 2 n f) (hn : 3 ≤ n) (hH : ¬ Hp n f)
    (hV : ¬ Vp n f) :
    (GoodS 1 n (Pm n f) ∧ Hp n (Pm n f) ∧ ¬ Vp n (Pm n f)) ∧
      (GoodS 1 n (Qm n f) ∧ Vp n (Qm n f) ∧ ¬ Hp n (Qm n f)) ∧
        f = fun i j => Pm n f i j + Qm n f i j := by
  have hPQ := f_eq_PQ n f
  have hP := Pm_hp n f
  have hQ := Qm_vp h
  set P := Pm n f
  set Q := Qm n f
  have suppP : ∀ i j, (n ≤ i ∨ n ≤ j) → P i j = 0 := fun i j hij => Pm_supp h i j hij
  have suppQ : ∀ i j, (n ≤ i ∨ n ≤ j) → Q i j = 0 := fun i j hij => Qm_supp h i j hij
  have key : ∀ i j, i + 3 ≤ n → j + 3 ≤ n →
      (∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, P (i + di) (0 + dj)) +
        (∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, Q (0 + di) (j + dj)) = 2 := by
    intro i j hi hj
    rw [← hp_win hP i j hj, ← vp_win hQ i j hi, ← sum_add_win]
    have := h.2 i j hi hj
    rw [hPQ] at this
    exact this
  set X := ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, P (0 + di) (0 + dj)
  set Y := ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, Q (0 + di) (0 + dj)
  have hXY : X + Y = 2 := key 0 0 (by omega) (by omega)
  have gP : GoodS X n P := ⟨suppP, fun i j hi hj => by
    rw [hp_win hP i j hj]; have := key i 0 hi (by omega); omega⟩
  have gQ : GoodS Y n Q := ⟨suppQ, fun i j hi hj => by
    rw [vp_win hQ i j hi]; have := key 0 j (by omega) hj; omega⟩
  have hX1 : X = 1 := by
    by_contra hne
    rcases (by omega : X = 0 ∨ X = 2) with h0 | h2
    · rw [h0] at gP
      have := zero_of_good0 gP hn
      apply hV
      rw [hPQ, this]; simpa using hQ
    · have hY : Y = 0 := by omega
      rw [hY] at gQ
      have := zero_of_good0 gQ hn
      apply hH
      rw [hPQ, this]; simpa using hP
  have hY1 : Y = 1 := by omega
  refine ⟨⟨hX1 ▸ gP, hP, fun hv => hV ?_⟩, ⟨hY1 ▸ gQ, hQ, fun hh => hH ?_⟩, hPQ⟩
  · rw [hPQ]; exact vp_add hv hQ
  · rw [hPQ]; exact hp_add hP hh

end OMA.P145053

namespace OMA.P145053
open OMA.S_oeis_a145053

lemma two_le_win (g : ℕ → ℕ → ℕ) (A B a b c d : ℕ) (ha : a < 3) (hb : b < 3) (hc : c < 3)
    (hd : d < 3) (hne : a ≠ c ∨ b ≠ d) :
    g (A + a) (B + b) + g (A + c) (B + d) ≤
      ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, g (A + di) (B + dj) := by
  rw [← Finset.sum_product (f := fun p : ℕ × ℕ => g (A + p.1) (B + p.2))]
  have hp : (a, b) ≠ (c, d) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have hsub : ({(a, b), (c, d)} : Finset (ℕ × ℕ)) ⊆ Finset.range 3 ×ˢ Finset.range 3 := by
    intro p hp'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl <;> simp [Finset.mem_product] <;> omega
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ × ℕ => g (A + p.1) (B + p.2)) (fun _ _ _ => Nat.zero_le _)
  rwa [Finset.sum_pair hp] at this

lemma exists_zero {n : ℕ} {Q : ℕ → ℕ → ℕ} (hQ : GoodS 1 n Q) (hV : Vp n Q) (hH : ¬ Hp n Q)
    (hn : 3 ≤ n) (i j : ℕ) (hi : i < n) (hj : j < n) :
    ∃ j', j' < n ∧ j' % 3 = j % 3 ∧ Q i j' = 0 := by
  by_contra hall
  push Not at hall
  apply hH
  have hone : ∀ x y, x < n → y < n → x % 3 = i % 3 → y % 3 = j % 3 → Q x y = 1 := by
    intro x y hx hy hxm hym
    have e := vp_eq hV x i y hx hi hxm
    have := hall y hy hym
    have := cell_le hQ hn x y
    omega
  have hzero : ∀ x y, x < n → y < n → ¬ (x % 3 = i % 3 ∧ y % 3 = j % 3) → Q x y = 0 := by
    intro x y hx hy hxy
    set A := min x (n - 3)
    set B := min y (n - 3)
    have hw := hQ.2 A B (by omega) (by omega)
    set dx := (i % 3 + 3 - A % 3) % 3
    set dy := (j % 3 + 3 - B % 3) % 3
    have h1 := hone (A + dx) (B + dy) (by omega) (by omega) (by omega) (by omega)
    have h2 := two_le_win Q A B (x - A) (y - B) dx dy (by omega) (by omega) (by omega) (by omega)
      (by
        by_contra hc
        push Not at hc
        apply hxy
        constructor <;> omega)
    rw [show A + (x - A) = x by omega, show B + (y - B) = y by omega] at h2
    omega
  intro x y hy
  by_cases hx : x < n
  · by_cases hc : x % 3 = i % 3 ∧ y % 3 = j % 3
    · rw [hone x y hx (by omega) hc.1 hc.2, hone x (y + 3) hx hy hc.1 (by omega)]
    · rw [hzero x y hx (by omega) hc, hzero x (y + 3) hx hy (by omega)]
  · rw [hQ.1 x y (Or.inl (by omega)), hQ.1 x (y + 3) (Or.inl (by omega))]

lemma unique_P {n : ℕ} {P Q : ℕ → ℕ → ℕ} (hP : GoodS 1 n P) (hPh : Hp n P) (hQ : GoodS 1 n Q)
    (hV : Vp n Q) (hH : ¬ Hp n Q) (hn : 3 ≤ n) :
    P = Pm n (fun i j => P i j + Q i j) := by
  funext i j
  by_cases hin : i < n ∧ j < n
  · obtain ⟨hi, hj⟩ := hin
    obtain ⟨j1, hj1, hm1, ha⟩ := Pm_attain (f := fun i j => P i j + Q i j) hi hj
    obtain ⟨j2, hj2, hm2, hz⟩ := exists_zero hQ hV hH hn i j hi hj
    have l := Pm_le (f := fun i j => P i j + Q i j) hi hj j2 hj2 hm2
    have e1 := hp_eq hPh i j j1 hj hj1 hm1.symm
    have e2 := hp_eq hPh i j j2 hj hj2 hm2.symm

    omega
  · rw [hP.1 i j (by omega)]
    unfold Pm; rw [if_neg hin]

lemma add_good {s t n : ℕ} {P Q : ℕ → ℕ → ℕ} (hP : GoodS s n P) (hQ : GoodS t n Q) :
    GoodS (s + t) n (fun i j => P i j + Q i j) := by
  refine ⟨fun i j hij => by simp [hP.1 i j hij, hQ.1 i j hij], fun i j hi hj => ?_⟩
  rw [sum_add_win, hP.2 i j hi hj, hQ.2 i j hi hj]

lemma add_not_hp {n : ℕ} {P Q : ℕ → ℕ → ℕ} (hPh : Hp n P) (hH : ¬ Hp n Q) :
    ¬ Hp n (fun i j => P i j + Q i j) := by
  intro h; apply hH; intro i j hj
  have := h i j hj; have := hPh i j hj; simp only at *; omega

lemma add_not_vp {n : ℕ} {P Q : ℕ → ℕ → ℕ} (hV : ¬ Vp n P) (hQv : Vp n Q) :
    ¬ Vp n (fun i j => P i j + Q i j) := by
  intro h; apply hV; intro i j hi
  have := h i j hi; have := hQv i j hi; simp only at *; omega

end OMA.P145053

namespace OMA.P145053
open OMA.S_oeis_a145053
open Classical

def rowT (t : ℕ) : Finset (Fin 3 → Fin 3) := Finset.univ.filter (fun v => ∑ b, (v b : ℕ) = t)

lemma rowT0 : (rowT 0).card = 1 := by decide
lemma rowT1 : (rowT 1).card = 3 := by decide
lemma rowT2 : (rowT 2).card = 6 := by decide

def CS (s : ℕ) : Finset (Fin 3 → Fin 3) := Finset.univ.filter (fun c => ∑ r, (c r : ℕ) = s)

def m3 (i : ℕ) : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩

noncomputable def emb (n : ℕ) (x : Fin n → Fin 3 → Fin 3) : ℕ → ℕ → ℕ :=
  fun i j => if h : i < n ∧ j < n then (x ⟨i, h.1⟩ (m3 j) : ℕ) else 0

noncomputable def rs (n : ℕ) (x : Fin n → Fin 3 → Fin 3) (i : ℕ) : ℕ :=
  if h : i < n then ∑ b, (x ⟨i, h⟩ b : ℕ) else 0

def Xc (n : ℕ) (c : Fin 3 → Fin 3) : Finset (Fin n → Fin 3 → Fin 3) :=
  Fintype.piFinset (fun i : Fin n => rowT (c (m3 i.1)))

def Xall (n s : ℕ) : Finset (Fin n → Fin 3 → Fin 3) := (CS s).biUnion (Xc n)

lemma m3_add3 (j : ℕ) : m3 (j + 3) = m3 j := Fin.ext (by simp [m3])

lemma sum3 (v : Fin 3 → ℕ) (j : ℕ) : v (m3 j) + v (m3 (j + 1)) + v (m3 (j + 2)) = ∑ b, v b := by
  rw [Fin.sum_univ_three]
  have h : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases h with h | h | h
  · rw [show m3 j = 0 from Fin.ext (by simp [m3, h]), show m3 (j + 1) = 1 from Fin.ext (by simp [m3]; omega),
      show m3 (j + 2) = 2 from Fin.ext (by simp [m3]; omega)]
  · rw [show m3 j = 1 from Fin.ext (by simp [m3, h]), show m3 (j + 1) = 2 from Fin.ext (by simp [m3]; omega),
      show m3 (j + 2) = 0 from Fin.ext (by simp [m3]; omega)]; ring
  · rw [show m3 j = 2 from Fin.ext (by simp [m3, h]), show m3 (j + 1) = 0 from Fin.ext (by simp [m3]; omega),
      show m3 (j + 2) = 1 from Fin.ext (by simp [m3]; omega)]; ring

lemma emb_row (n : ℕ) (x : Fin n → Fin 3 → Fin 3) (i j : ℕ) (hj : j + 3 ≤ n) :
    emb n x i j + emb n x i (j + 1) + emb n x i (j + 2) = rs n x i := by
  unfold emb rs
  by_cases hi : i < n
  · rw [dif_pos ⟨hi, by omega⟩, dif_pos ⟨hi, by omega⟩, dif_pos ⟨hi, by omega⟩, dif_pos hi]
    exact sum3 (fun b => (x ⟨i, hi⟩ b : ℕ)) j
  · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg hi]

lemma emb_win (n : ℕ) (x : Fin n → Fin 3 → Fin 3) (i j : ℕ) (hj : j + 3 ≤ n) :
    ∑ di ∈ Finset.range 3, ∑ dj ∈ Finset.range 3, emb n x (i + di) (j + dj) =
      rs n x i + rs n x (i + 1) + rs n x (i + 2) := by
  rw [win, emb_row n x i j hj, emb_row n x (i + 1) j hj, emb_row n x (i + 2) j hj]

lemma emb_hp (n : ℕ) (x : Fin n → Fin 3 → Fin 3) : Hp n (emb n x) := by
  intro i j hj
  unfold emb
  by_cases hi : i < n
  · rw [dif_pos ⟨hi, hj⟩, dif_pos ⟨hi, by omega⟩, m3_add3]
  · rw [dif_neg (by omega), dif_neg (by omega)]

lemma emb_supp (n : ℕ) (x : Fin n → Fin 3 → Fin 3) (i j : ℕ) (h : n ≤ i ∨ n ≤ j) :
    emb n x i j = 0 := by
  unfold emb; rw [dif_neg (by omega)]

lemma mem_Xc {n : ℕ} {c : Fin 3 → Fin 3} {x : Fin n → Fin 3 → Fin 3} :
    x ∈ Xc n c ↔ ∀ i : Fin n, ∑ b, (x i b : ℕ) = c (m3 i.1) := by
  simp [Xc, Fintype.mem_piFinset, rowT]

lemma rs_of_Xc {n : ℕ} {c : Fin 3 → Fin 3} {x : Fin n → Fin 3 → Fin 3} (hx : x ∈ Xc n c) (i : ℕ)
    (hi : i < n) : rs n x i = c (m3 i) := by
  unfold rs; rw [dif_pos hi]; exact mem_Xc.1 hx ⟨i, hi⟩

lemma emb_good {n s : ℕ} {c : Fin 3 → Fin 3} (hc : c ∈ CS s) {x : Fin n → Fin 3 → Fin 3}
    (hx : x ∈ Xc n c) : GoodS s n (emb n x) := by
  refine ⟨emb_supp n x, fun i j hi hj => ?_⟩
  rw [emb_win n x i j hj, rs_of_Xc hx i (by omega), rs_of_Xc hx (i + 1) (by omega),
    rs_of_Xc hx (i + 2) (by omega)]
  rw [sum3 (fun r => (c r : ℕ)) i]
  simpa [CS] using hc

lemma emb_inj {n : ℕ} (hn : 3 ≤ n) : Function.Injective (emb n) := by
  intro x y hxy
  funext i b
  have := congrFun (congrFun hxy i.1) b.1
  unfold emb at this
  rw [dif_pos ⟨i.2, by omega⟩, dif_pos ⟨i.2, by omega⟩] at this
  have hb : m3 b.1 = b := Fin.ext (by simp [m3, Nat.mod_eq_of_lt b.2])
  rw [hb] at this
  exact Fin.ext this

end OMA.P145053

namespace OMA.P145053
open OMA.S_oeis_a145053
open Classical

lemma row_le {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) (hn : 3 ≤ n) (i : ℕ) (hi : i < n) :
    f i 0 + f i 1 + f i 2 ≤ s := by
  have hw := h.2 (min i (n - 3)) 0 (by omega) (by omega)
  rw [win] at hw
  have hd : i = min i (n - 3) ∨ i = min i (n - 3) + 1 ∨ i = min i (n - 3) + 2 := by omega
  simp only [zero_add] at hw
  rcases hd with hd | hd | hd <;> rw [hd] <;> omega

lemma row_period {s n : ℕ} {f : ℕ → ℕ → ℕ} (h : GoodS s n f) (hn : 3 ≤ n) :
    ∀ i, i < n → f i 0 + f i 1 + f i 2 = f (i % 3) 0 + f (i % 3) 1 + f (i % 3) 2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases h3 : i < 3
    · rw [Nat.mod_eq_of_lt h3]
    · have e := ih (i - 3) (by omega) (by omega)
      have r := rowtrip h (i - 3) 0 (by omega) (by omega)
      rw [show i - 3 + 3 = i by omega] at r
      rw [show i % 3 = (i - 3) % 3 by omega]
      simp only [zero_add] at r
      omega

lemma HS_param {s n : ℕ} (hn : 3 ≤ n) (hs : s ≤ 2) {f : ℕ → ℕ → ℕ} (h : GoodS s n f)
    (hH : Hp n f) : ∃ c ∈ CS s, ∃ x ∈ Xc n c, emb n x = f ∧ ∀ (i : Fin n) (b : Fin 3),
      (x i b : ℕ) = f i b := by
  let x : Fin n → Fin 3 → Fin 3 := fun i b => ⟨f i b, by have := cell_le h hn i b; omega⟩
  have hrs : ∀ i : ℕ, (hi : i < n) → ∑ b, (x ⟨i, hi⟩ b : ℕ) = f i 0 + f i 1 + f i 2 := by
    intro i hi; simp [x, Fin.sum_univ_three]
  let c : Fin 3 → Fin 3 := fun r => ⟨f r 0 + f r 1 + f r 2,
    by have := row_le h hn r (by omega); omega⟩
  refine ⟨c, ?_, x, ?_, ?_, fun i b => rfl⟩
  · simp only [CS, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three, c]
    have := h.2 0 0 (by omega) (by omega)
    rw [win] at this
    simpa using this
  · rw [mem_Xc]
    intro i
    rw [hrs i.1 i.2, row_period h hn i.1 i.2]
    simp [c, m3]
  · funext i j
    unfold emb
    by_cases hij : i < n ∧ j < n
    · rw [dif_pos hij]
      show f i (j % 3) = f i j
      exact hp_eq hH i (j % 3) j (by omega) hij.2 (by omega)
    · rw [dif_neg hij, h.1 i j (by omega)]

lemma HS_eq {s n : ℕ} (hn : 3 ≤ n) (hs : s ≤ 2) :
    {f | GoodS s n f ∧ Hp n f} = emb n '' (↑(Xall n s) : Set (Fin n → Fin 3 → Fin 3)) := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Xall, Finset.mem_biUnion]
  constructor
  · rintro ⟨h, hH⟩
    obtain ⟨c, hc, x, hx, he, -⟩ := HS_param hn hs h hH
    exact ⟨x, ⟨c, hc, hx⟩, he⟩
  · rintro ⟨x, ⟨c, hc, hx⟩, rfl⟩
    exact ⟨emb_good hc hx, emb_hp n x⟩

lemma Xall_card {s n : ℕ} (hn : 3 ≤ n) :
    (Xall n s).card = ∑ c ∈ CS s, ∏ i : Fin n, (rowT (c (m3 i.1))).card := by
  unfold Xall
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro c _; simp [Xc, Fintype.card_piFinset]
  · intro c _ c' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    apply hne
    funext r
    have e1 := mem_Xc.1 hx ⟨r.1, by omega⟩
    have e2 := mem_Xc.1 hx' ⟨r.1, by omega⟩
    have hr : m3 r.1 = r := Fin.ext (by simp [m3, Nat.mod_eq_of_lt r.2])
    rw [hr] at e1 e2
    exact Fin.ext (by omega)

theorem HS_card {s n : ℕ} (hn : 3 ≤ n) (hs : s ≤ 2) :
    Set.ncard {f | GoodS s n f ∧ Hp n f} = ∑ c ∈ CS s, ∏ i : Fin n, (rowT (c (m3 i.1))).card := by
  rw [HS_eq hn hs, Set.ncard_image_of_injective _ (emb_inj hn), Set.ncard_coe_finset, Xall_card hn]

end OMA.P145053

namespace OMA.P145053
open OMA.S_oeis_a145053
open Classical

def extn (n : ℕ) (y : Fin 3 → Fin 3 → Fin 3) : Fin n → Fin 3 → Fin 3 := fun i => y (m3 i.1)

lemma m3_fin (r : Fin 3) : m3 r.1 = r := Fin.ext (by simp [m3, Nat.mod_eq_of_lt r.2])
lemma m3_m3 (i : ℕ) : m3 (m3 i).1 = m3 i := m3_fin _

lemma HV_eq {s n : ℕ} (hn : 3 ≤ n) (hs : s ≤ 2) :
    {f | GoodS s n f ∧ Hp n f ∧ Vp n f} =
      (fun y => emb n (extn n y)) '' (↑(Xall 3 s) : Set (Fin 3 → Fin 3 → Fin 3)) := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Xall, Finset.mem_biUnion]
  constructor
  · rintro ⟨h, hH, hV⟩
    obtain ⟨c, hc, x, hx, he, hv⟩ := HS_param hn hs h hH
    refine ⟨fun r => x ⟨r.1, by omega⟩, ⟨c, hc, ?_⟩, ?_⟩
    · rw [mem_Xc]; intro r
      have := mem_Xc.1 hx ⟨r.1, by omega⟩
      simpa using this
    · rw [← he]; congr 1
      funext i b
      apply Fin.ext
      simp only [extn]
      rw [hv, hv]
      exact (vp_eq hV i.1 (m3 i.1).1 b.1 i.2 (by simp [m3]; omega) (by simp [m3])).symm
  · rintro ⟨y, ⟨c, hc, hy⟩, rfl⟩
    have hx : extn n y ∈ Xc n c := by
      rw [mem_Xc]; intro i
      have := mem_Xc.1 hy (m3 i.1)
      rw [m3_m3] at this
      simpa [extn] using this
    refine ⟨emb_good hc hx, emb_hp n _, fun i j hi => ?_⟩
    unfold emb
    by_cases hj : j < n
    · rw [dif_pos ⟨hi, hj⟩, dif_pos ⟨by omega, hj⟩]
      simp [extn, m3_add3]
    · rw [dif_neg (by omega), dif_neg (by omega)]

lemma extn_inj {n : ℕ} (hn : 3 ≤ n) : Function.Injective (fun y => emb n (extn n y)) := by
  intro y y' h
  have h2 := emb_inj hn h
  funext r
  have := congrFun h2 ⟨r.1, by omega⟩
  simpa [extn, m3_fin] using this

theorem HV_card {s n : ℕ} (hn : 3 ≤ n) (hs : s ≤ 2) :
    Set.ncard {f | GoodS s n f ∧ Hp n f ∧ Vp n f} =
      ∑ c ∈ CS s, ∏ i : Fin 3, (rowT (c (m3 i.1))).card := by
  rw [HV_eq hn hs, Set.ncard_image_of_injective _ (extn_inj hn), Set.ncard_coe_finset,
    Xall_card (le_refl 3)]

lemma HS_finite {s n : ℕ} (hn : 3 ≤ n) (hs : s ≤ 2) : Set.Finite {f | GoodS s n f ∧ Hp n f} := by
  rw [HS_eq hn hs]; exact Set.Finite.image _ (Finset.finite_toSet _)

lemma tr_inj : Function.Injective tr := fun a b h => by rw [← tr_tr a, h, tr_tr]

lemma VS_eq (s n : ℕ) : {f | GoodS s n f ∧ Vp n f} = tr '' {f | GoodS s n f ∧ Hp n f} := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨h, hV⟩; exact ⟨tr f, ⟨tr_good h, tr_hp.2 hV⟩, tr_tr f⟩
  · rintro ⟨g, ⟨h, hH⟩, rfl⟩; exact ⟨tr_good h, tr_hp.1 (by rw [tr_tr]; exact hH)⟩

lemma A_eq (n : ℕ) : {P | GoodS 1 n P ∧ Hp n P ∧ ¬ Vp n P} =
    {f | GoodS 1 n f ∧ Hp n f} \ {f | GoodS 1 n f ∧ Hp n f ∧ Vp n f} := by
  ext f; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; tauto

lemma B_eq (n : ℕ) : {Q | GoodS 1 n Q ∧ Vp n Q ∧ ¬ Hp n Q} =
    tr '' {P | GoodS 1 n P ∧ Hp n P ∧ ¬ Vp n P} := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨h, hV, hH⟩
    exact ⟨tr f, ⟨tr_good h, tr_hp.2 hV, fun hv => hH (tr_vp.1 hv)⟩, tr_tr f⟩
  · rintro ⟨g, ⟨h, hH, hV⟩, rfl⟩
    exact ⟨tr_good h, tr_vp.2 hH, fun hh => hV (tr_hp.1 hh)⟩

end OMA.P145053

namespace OMA.P145053
open OMA.S_oeis_a145053
open Classical

theorem total {n : ℕ} (hn : 3 ≤ n) :
    Set.ncard {f | GoodS 2 n f} + Set.ncard {f | GoodS 2 n f ∧ Hp n f ∧ Vp n f} =
      2 * Set.ncard {f | GoodS 2 n f ∧ Hp n f} +
        (Set.ncard {P | GoodS 1 n P ∧ Hp n P ∧ ¬ Vp n P}) ^ 2 ∧
    Set.ncard {P | GoodS 1 n P ∧ Hp n P ∧ ¬ Vp n P} +
        Set.ncard {f | GoodS 1 n f ∧ Hp n f ∧ Vp n f} = Set.ncard {f | GoodS 1 n f ∧ Hp n f} := by
  set H2 := {f | GoodS 2 n f ∧ Hp n f}
  set V2 := {f | GoodS 2 n f ∧ Vp n f}
  set HV2 := {f | GoodS 2 n f ∧ Hp n f ∧ Vp n f}
  set H1 := {f | GoodS 1 n f ∧ Hp n f}
  set HV1 := {f | GoodS 1 n f ∧ Hp n f ∧ Vp n f}
  set A := {P | GoodS 1 n P ∧ Hp n P ∧ ¬ Vp n P}
  set B := {Q | GoodS 1 n Q ∧ Vp n Q ∧ ¬ Hp n Q}
  set E := (fun p : (ℕ → ℕ → ℕ) × (ℕ → ℕ → ℕ) => fun i j => p.1 i j + p.2 i j) '' (A ×ˢ B)
  have hVeq : V2 = tr '' H2 := VS_eq 2 n
  have hBeq : B = tr '' A := B_eq n
  have fH2 : H2.Finite := HS_finite hn (by norm_num)
  have fH1 : H1.Finite := HS_finite hn (by norm_num)
  have fV2 : V2.Finite := by rw [hVeq]; exact fH2.image _
  have fA : A.Finite := fH1.subset (fun f hf => ⟨hf.1, hf.2.1⟩)
  have fB : B.Finite := by rw [hBeq]; exact fA.image _
  have fE : E.Finite := (fA.prod fB).image _
  have hS : {f | GoodS 2 n f} = (H2 ∪ V2) ∪ E := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      by_cases hH : Hp n f
      · exact Or.inl (Or.inl ⟨h, hH⟩)
      by_cases hV : Vp n f
      · exact Or.inl (Or.inr ⟨h, hV⟩)
      obtain ⟨hP, hQ, he⟩ := struct_thm h hn hH hV
      exact Or.inr ⟨(Pm n f, Qm n f), ⟨hP, hQ⟩, he.symm⟩
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨⟨P, Q⟩, ⟨hP, hQ⟩, rfl⟩)
      · exact h
      · exact h
      · exact add_good hP.1 hQ.1
  have hdisj : Disjoint (H2 ∪ V2) E := by
    rw [Set.disjoint_left]
    rintro f hf ⟨⟨P, Q⟩, ⟨hP, hQ⟩, rfl⟩
    rcases hf with ⟨-, hH⟩ | ⟨-, hV⟩
    · exact add_not_hp hP.2.1 hQ.2.2 hH
    · exact add_not_vp hP.2.2 hQ.2.1 hV
  have hinter : H2 ∩ V2 = HV2 := by
    ext f; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, H2, V2, HV2]; tauto
  have hV2 : V2.ncard = H2.ncard := by rw [hVeq]; exact Set.ncard_image_of_injective _ tr_inj
  have hB : B.ncard = A.ncard := by rw [hBeq]; exact Set.ncard_image_of_injective _ tr_inj
  have hinj : Set.InjOn (fun p : (ℕ → ℕ → ℕ) × (ℕ → ℕ → ℕ) => fun i j => p.1 i j + p.2 i j)
      (A ×ˢ B) := by
    rintro ⟨P, Q⟩ ⟨hP, hQ⟩ ⟨P', Q'⟩ ⟨hP', hQ'⟩ heq
    change P ∈ A at hP
    change Q ∈ B at hQ
    change P' ∈ A at hP'
    change Q' ∈ B at hQ'
    change (fun i j => P i j + Q i j) = (fun i j => P' i j + Q' i j) at heq
    have e1 := unique_P hP.1 hP.2.1 hQ.1 hQ.2.1 hQ.2.2 hn
    have e2 := unique_P hP'.1 hP'.2.1 hQ'.1 hQ'.2.1 hQ'.2.2 hn
    have hPP : P = P' := by rw [e1, e2, heq]
    subst hPP
    have : Q = Q' := by
      funext i j; have := congrFun (congrFun heq i) j; omega
    rw [this]
  have hE : E.ncard = A.ncard * A.ncard := by
    rw [hinj.ncard_image, Set.ncard_prod, hB]
  have hU := Set.ncard_union_add_ncard_inter H2 V2 fH2 fV2
  have hSU := Set.ncard_union_eq hdisj (fH2.union fV2) fE
  have hAd : A = H1 \ HV1 := A_eq n
  have hsub : HV1 ⊆ H1 := fun f hf => ⟨hf.1, hf.2.1⟩
  have hd := Set.ncard_sdiff_add_ncard_of_subset hsub fH1
  refine ⟨?_, ?_⟩
  · rw [hinter, hV2] at hU
    rw [hS, hSU, hE, sq]
    omega
  · rw [hAd]; exact hd

end OMA.P145053

namespace OMA.P145053
open OMA.S_oeis_a145053
open Classical

lemma CS2_eq : CS 2 = {![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![1,0,1], ![0,1,1]} := by decide
lemma CS1_eq : CS 1 = {![1,0,0], ![0,1,0], ![0,0,1]} := by decide

lemma prod_3k (g : ℕ → ℕ) (hg : ∀ i, g (i + 3) = g i) (k : ℕ) :
    ∏ i ∈ Finset.range (3 * k), g i = (g 0 * g 1 * g 2) ^ k := by
  have hper : ∀ q t, g (3 * q + t) = g t := by
    intro q; induction q with
    | zero => intro t; simp
    | succ q ih => intro t; rw [show 3 * (q + 1) + t = (3 * q + t) + 3 by ring, hg, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, show 3 * k + 1 + 1 = 3 * k + 2 by ring, hper, hper,
      show 3 * k = 3 * k + 0 by ring, hper, pow_succ]
    ring

noncomputable def G (c : Fin 3 → Fin 3) (i : ℕ) : ℕ := (rowT (c (m3 i))).card

lemma G_per (c : Fin 3 → Fin 3) (i : ℕ) : G c (i + 3) = G c i := by simp [G, m3_add3]

lemma pc0 (c : Fin 3 → Fin 3) (k : ℕ) :
    ∏ i : Fin (3 * k), (rowT (c (m3 i.1))).card = (G c 0 * G c 1 * G c 2) ^ k := by
  rw [Fin.prod_univ_eq_prod_range (fun i => (rowT (c (m3 i))).card) (3 * k)]
  exact prod_3k (G c) (G_per c) k

lemma pc1 (c : Fin 3 → Fin 3) (k : ℕ) :
    ∏ i : Fin (3 * k + 1), (rowT (c (m3 i.1))).card = (G c 0 * G c 1 * G c 2) ^ k * G c 0 := by
  rw [Fin.prod_univ_eq_prod_range (fun i => (rowT (c (m3 i))).card) (3 * k + 1),
    Finset.prod_range_succ]
  change (∏ i ∈ Finset.range (3 * k), G c i) * G c (3 * k) = _
  rw [prod_3k (G c) (G_per c) k]
  congr 1
  simp [G, m3]

lemma pc2 (c : Fin 3 → Fin 3) (k : ℕ) :
    ∏ i : Fin (3 * k + 2), (rowT (c (m3 i.1))).card =
      (G c 0 * G c 1 * G c 2) ^ k * G c 0 * G c 1 := by
  rw [Fin.prod_univ_eq_prod_range (fun i => (rowT (c (m3 i))).card) (3 * k + 2),
    Finset.prod_range_succ, Finset.prod_range_succ]
  change (∏ i ∈ Finset.range (3 * k), G c i) * G c (3 * k) * G c (3 * k + 1) = _
  rw [prod_3k (G c) (G_per c) k]
  have e0 : G c (3 * k) = G c 0 := by simp [G, m3]
  have e1 : G c (3 * k + 1) = G c 1 := by
    simp only [G]; congr 3; apply Fin.ext; simp [m3]
  rw [e0, e1]

end OMA.P145053

namespace OMA.P145053
open OMA.S_oeis_a145053
open Classical

lemma Gv1 : G ![2,0,0] 0 = 6 ∧ G ![2,0,0] 1 = 1 ∧ G ![2,0,0] 2 = 1 := by decide
lemma Gv2 : G ![0,2,0] 0 = 1 ∧ G ![0,2,0] 1 = 6 ∧ G ![0,2,0] 2 = 1 := by decide
lemma Gv3 : G ![0,0,2] 0 = 1 ∧ G ![0,0,2] 1 = 1 ∧ G ![0,0,2] 2 = 6 := by decide
lemma Gv4 : G ![1,1,0] 0 = 3 ∧ G ![1,1,0] 1 = 3 ∧ G ![1,1,0] 2 = 1 := by decide
lemma Gv5 : G ![1,0,1] 0 = 3 ∧ G ![1,0,1] 1 = 1 ∧ G ![1,0,1] 2 = 3 := by decide
lemma Gv6 : G ![0,1,1] 0 = 1 ∧ G ![0,1,1] 1 = 3 ∧ G ![0,1,1] 2 = 3 := by decide
lemma Gw1 : G ![1,0,0] 0 = 3 ∧ G ![1,0,0] 1 = 1 ∧ G ![1,0,0] 2 = 1 := by decide
lemma Gw2 : G ![0,1,0] 0 = 1 ∧ G ![0,1,0] 1 = 3 ∧ G ![0,1,0] 2 = 1 := by decide
lemma Gw3 : G ![0,0,1] 0 = 1 ∧ G ![0,0,1] 1 = 1 ∧ G ![0,0,1] 2 = 3 := by decide

lemma sum_CS2 (F : (Fin 3 → Fin 3) → ℕ) : ∑ c ∈ CS 2, F c =
    F ![2,0,0] + F ![0,2,0] + F ![0,0,2] + F ![1,1,0] + F ![1,0,1] + F ![0,1,1] := by
  rw [CS2_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

lemma sum_CS1 (F : (Fin 3 → Fin 3) → ℕ) : ∑ c ∈ CS 1, F c = F ![1,0,0] + F ![0,1,0] + F ![0,0,1] := by
  rw [CS1_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma H2_0 (k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {f | GoodS 2 (3 * k) f ∧ Hp (3 * k) f} = 3 * 6 ^ k + 3 * 9 ^ k := by
  rw [HS_card (by omega) (by norm_num), sum_CS2]
  simp only [pc0]
  rw [Gv1.1, Gv1.2.1, Gv1.2.2, Gv2.1, Gv2.2.1, Gv2.2.2, Gv3.1, Gv3.2.1, Gv3.2.2,
    Gv4.1, Gv4.2.1, Gv4.2.2, Gv5.1, Gv5.2.1, Gv5.2.2, Gv6.1, Gv6.2.1, Gv6.2.2]
  ring

lemma H2_1 (k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {f | GoodS 2 (3 * k + 1) f ∧ Hp (3 * k + 1) f} = 8 * 6 ^ k + 7 * 9 ^ k := by
  rw [HS_card (by omega) (by norm_num), sum_CS2]
  simp only [pc1]
  rw [Gv1.1, Gv1.2.1, Gv1.2.2, Gv2.1, Gv2.2.1, Gv2.2.2, Gv3.1, Gv3.2.1, Gv3.2.2,
    Gv4.1, Gv4.2.1, Gv4.2.2, Gv5.1, Gv5.2.1, Gv5.2.2, Gv6.1, Gv6.2.1, Gv6.2.2]
  ring

lemma H2_2 (k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {f | GoodS 2 (3 * k + 2) f ∧ Hp (3 * k + 2) f} = 13 * 6 ^ k + 15 * 9 ^ k := by
  rw [HS_card (by omega) (by norm_num), sum_CS2]
  simp only [pc2]
  rw [Gv1.1, Gv1.2.1, Gv1.2.2, Gv2.1, Gv2.2.1, Gv2.2.2, Gv3.1, Gv3.2.1, Gv3.2.2,
    Gv4.1, Gv4.2.1, Gv4.2.2, Gv5.1, Gv5.2.1, Gv5.2.2, Gv6.1, Gv6.2.1, Gv6.2.2]
  ring

lemma H1_0 (k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {f | GoodS 1 (3 * k) f ∧ Hp (3 * k) f} = 3 * 3 ^ k := by
  rw [HS_card (by omega) (by norm_num), sum_CS1]
  simp only [pc0]
  rw [Gw1.1, Gw1.2.1, Gw1.2.2, Gw2.1, Gw2.2.1, Gw2.2.2, Gw3.1, Gw3.2.1, Gw3.2.2]
  ring

lemma H1_1 (k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {f | GoodS 1 (3 * k + 1) f ∧ Hp (3 * k + 1) f} = 5 * 3 ^ k := by
  rw [HS_card (by omega) (by norm_num), sum_CS1]
  simp only [pc1]
  rw [Gw1.1, Gw1.2.1, Gw1.2.2, Gw2.1, Gw2.2.1, Gw2.2.2, Gw3.1, Gw3.2.1, Gw3.2.2]
  ring

lemma H1_2 (k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {f | GoodS 1 (3 * k + 2) f ∧ Hp (3 * k + 2) f} = 7 * 3 ^ k := by
  rw [HS_card (by omega) (by norm_num), sum_CS1]
  simp only [pc2]
  rw [Gw1.1, Gw1.2.1, Gw1.2.2, Gw2.1, Gw2.2.1, Gw2.2.2, Gw3.1, Gw3.2.1, Gw3.2.2]
  ring

lemma HV2_val {n : ℕ} (hn : 3 ≤ n) : Set.ncard {f | GoodS 2 n f ∧ Hp n f ∧ Vp n f} = 45 := by
  rw [HV_card hn (by norm_num), sum_CS2]
  have := pc0 ![2,0,0] 1
  simp only [Fin.prod_univ_three] at *
  decide

lemma HV1_val {n : ℕ} (hn : 3 ≤ n) : Set.ncard {f | GoodS 1 n f ∧ Hp n f ∧ Vp n f} = 9 := by
  rw [HV_card hn (by norm_num), sum_CS1]
  simp only [Fin.prod_univ_three]
  decide

end OMA.P145053

namespace OMA.P145053
open OMA.S_oeis_a145053
open Classical

lemma Nval (n : ℕ) (hn : 3 ≤ n) :
    (Set.ncard {f : ℕ → ℕ → ℕ | Good n f} : ℚ) =
      2 * (Set.ncard {f | GoodS 2 n f ∧ Hp n f} : ℚ) - 45 +
        ((Set.ncard {f | GoodS 1 n f ∧ Hp n f} : ℚ) - 9) ^ 2 := by
  obtain ⟨t1, t2⟩ := total hn
  rw [HV2_val hn] at t1
  rw [HV1_val hn] at t2
  have hS : {f : ℕ → ℕ → ℕ | Good n f} = {f | GoodS 2 n f} := rfl
  rw [hS]
  have t1' : (Set.ncard {f | GoodS 2 n f} : ℚ) + 45 =
      2 * (Set.ncard {f | GoodS 2 n f ∧ Hp n f} : ℚ) +
        (Set.ncard {P | GoodS 1 n P ∧ Hp n P ∧ ¬ Vp n P} : ℚ) ^ 2 := by exact_mod_cast t1
  have t2' : (Set.ncard {P | GoodS 1 n P ∧ Hp n P ∧ ¬ Vp n P} : ℚ) + 9 =
      (Set.ncard {f | GoodS 1 n f ∧ Hp n f} : ℚ) := by exact_mod_cast t2
  rw [← t2']
  linarith

end OMA.P145053

open OMA.S_oeis_a145053 in
theorem OMA.solution : type_of% @OMA.S_oeis_a145053.main := by
  intro k hk
  have e1 : (9 : ℚ) ^ k = 9 * 9 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e2 : ((3 : ℚ) ^ k) ^ 2 = 9 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  unfold a
  have n0 := OMA.P145053.Nval (3 * k) (by omega)
  have n1 := OMA.P145053.Nval (3 * k + 1) (by omega)
  have n2 := OMA.P145053.Nval (3 * k + 2) (by omega)
  have n3 := OMA.P145053.Nval (3 * (k + 1)) (by omega)
  rw [OMA.P145053.H2_0 k hk, OMA.P145053.H1_0 k hk] at n0
  rw [OMA.P145053.H2_1 k hk, OMA.P145053.H1_1 k hk] at n1
  rw [OMA.P145053.H2_2 k hk, OMA.P145053.H1_2 k hk] at n2
  rw [OMA.P145053.H2_0 (k + 1) (by omega), OMA.P145053.H1_0 (k + 1) (by omega)] at n3
  rw [show 3 * (k + 1) = 3 * k + 3 by ring] at n3
  push_cast at n0 n1 n2 n3
  rw [n0, n1, n2, n3]
  constructor
  · linear_combination (16 / 3 : ℚ) * e1 + (8 / 3 : ℚ) * e2
  · rw [pow_succ, pow_succ, pow_succ]
    linear_combination (16 / 3 : ℚ) * e1 + (8 / 3 : ℚ) * e2

-- The statement statements/oeis-a145053.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
